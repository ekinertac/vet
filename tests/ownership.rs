// Compile errors of ownership: who owns a value, when it is gone, and which words a
// program needs (C016, C017, C018, and the part of C021 that needs types). And random
// programs, which find a rule that is missing and memory that is freed wrongly.
// `docs/plan-ownership.md` has the rules (O1 to O13) and the names of the test rows.
//
// Calls `vet::types::check_types`, and `tests/common` for the random programs, which run
// in both engines. The chosen programs that are right are in `tests/lists.rs`.
//
// - `HELPERS` stands after each program with a mistake, so line 1 is the first line of
//   the test.
// - `random_program` writes programs. To add forms, write a `Group` and add it to
//   `GROUPS` and `FORMS`. If a form can hide a mistake, add its shape to `SHAPES`. A
//   new owned type also needs a row in `owned_type`, a choice in `any_type`, a contract
//   in `part_clause`, and its parts in `PARTS`.
// - Only native code can lose or reuse memory, and only if the text owns some. So most
//   random texts are made when the program runs, and literals are rare.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::ops::Range;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use common::*;
use vet::inputs::Rng;
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::stack::on_big_stack;
use vet::typed::{Func, Hold, Program, TyId, BOOL, INT, TEXT, UNIT};
use vet::types::check_types;

const HELPERS: &str = "\
error E {
  A,
  B,
}
fn eat(take t: Text) -> Int {
  return len(t);
}
fn show(read t: Text) -> Int {
  return len(t);
}
fn mix(read a: Text, n: Int) -> Int {
  return len(a) + n;
}
fn give(take a: Text, n: Int) -> Int {
  return len(a) + n;
}
fn same(take t: Text) -> Text {
  return take t;
}
fn make() -> Text {
  return to_text(12);
}
fn risky(n: Int) -> Text
  errors E
{
  if n > 0 {
    fail E.A;
  }
  return \"ok\";
}
";

fn check(text: &str) -> Vec<Report> {
    let text = format!("{text}{HELPERS}");
    let ast = parse(&Source::new("t.vet", &text)).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{text}"));
    check_types(&ast).err().unwrap_or_default()
}

fn ok(text: &str) {
    let r = check(text);
    assert!(r.is_empty(), "expected no errors, got {r:#?}\n{text}");
}

/// The only report: code, line, whole message and whole fix.
fn one(text: &str, code: &str, line: u32, message: &str, fix: &str) {
    let r = check(text);
    assert_eq!(r.len(), 1, "expected one report, got {r:#?}\n{text}");
    let at = Source::new("t.vet", text).line_col(r[0].at.start).0;
    assert_eq!((r[0].code, at, r[0].message.as_str(), r[0].fix.as_deref().unwrap_or("")), (code, line, message, fix), "\n{text}");
}

/// A function with `var t`, `n` and `ok`, whose body starts on line 2.
fn body(text: &str) -> String {
    format!("fn f(n: Int, ok: Bool) -> Int {{ var t = make();\n{text}\n}}\n")
}

const NOT_COPIED: &str = "`t` is owned, so it is not copied here";
const TAKE_OR_COPY: &str = "write `take t` to give it away, or `copy(t)`";

// ---------------------------------------------------------------- C016

/// Each position of O2 that gives a value away. Later tasks add rows.
#[test]
fn each_giving_position_needs_a_word() {
    for (position, rest) in [
        ("let u = #;", "return len(u);"),
        ("var u = #;", "u = \"\"; return len(u);"),
        ("var u = \"\"; u = #;", "return len(u);"),
        ("let u = eat(#);", "return u;"),
        ("let u = give(#, 1);", "return u;"),
        ("let u = match ok { true => #, false => \"\" };", "return len(u);"),
        ("let u = len(match ok { true => \"\", false => # });", "return u;"),
        ("let u = risky(n) catch { E.A => #, _ => \"\" };", "return len(u);"),
        ("t = #;", "return len(t);"),
    ] {
        let program = |word: &str| body(&format!("  {}\n  {rest}", position.replace('#', word)));
        one(&program("t"), "C016", 2, NOT_COPIED, TAKE_OR_COPY);
        ok(&program("take t"));
        ok(&program("copy(t)"));
        ok(&program("make()"));
        ok(&program("\"a\""));
    }
    let program = |word: &str| format!("fn f() -> Text {{\n  let t = make();\n  return {word};\n}}\n");
    one(&program("t"), "C016", 3, NOT_COPIED, TAKE_OR_COPY);
    ok(&program("take t"));
    ok(&program("copy(t)"));
}

/// `take` cannot work there, so the fix names only `copy`.
#[test]
fn borrowed_values_can_only_be_copied() {
    one("fn f(read t: Text) -> Text {\n  return t;\n}\n", "C016", 2, NOT_COPIED, "write `copy(t)`");
    one("fn f(take t: Text) -> Int\n  requires eat(t) > 0\n{\n  return eat(take t);\n}\n", "C016", 2, NOT_COPIED, "write `copy(t)`");
    one("fn f() -> Text\n  ensures eat(result) > 0\n{\n  return \"a\";\n}\n", "C016", 2, "`result` is owned, so it is not copied here", "write `copy(result)`");
    ok("fn f(take t: Text) -> Text\n  requires eat(copy(t)) > 0\n  ensures eat(copy(result)) > 0\n{\n  return take t;\n}\n");
}

#[test]
fn looking_needs_no_word() {
    ok(&body("  let u = copy(t);\n  let same_text = t == u && u != \"a\";\n  if same_text || show(t) + show(\"a\") > len(t) {\n    return mix(t, len(t));\n  }\n  return len(u);"));
    ok("fn f(read t: Text)\n  effects Console\n{\n  print(t);\n  print(make());\n  print(\"a\");\n}\n");
}

#[test]
fn plain_values_need_no_word() {
    ok("struct P { x: Int }\nfn f(p: P, a: [P; 2]) -> P {\n  let q = p;\n  let b = a;\n  var c = b[0];\n  c = q;\n  return c;\n}\n");
}

// ---------------------------------------------------------------- C017

#[test]
fn taken_values_are_gone() {
    let after = |use_it: &str| body(&format!("  let a = eat(take t);\n  {use_it}\n  return a;"));
    let fix = "write `copy(t)` on line 2, or give `t` a new value first";
    for use_it in ["let b = len(t);", "let b = eat(take t);", "let b = t == \"a\";", "let b = copy(t);", "let b = show(t);"] {
        one(&after(use_it), "C017", 3, "`t` was taken on line 2", fix);
    }
    ok(&after("t = \"b\"; let b = eat(take t);"));
    // One mistake gives one report.
    one(&after("let b = len(t) + len(t); let c = len(t);"), "C017", 3, "`t` was taken on line 2", fix);
    // Only a `var` can get a new value.
    one("fn f(take t: Text) -> Int {\n  let a = eat(take t);\n  return a + len(t);\n}\n", "C017", 3, "`t` was taken on line 2", "write `copy(t)` on line 2");
}

#[test]
fn taken_twice_in_one_call() {
    let two = "fn two(take a: Text, take b: Text) -> Int {\n  return len(a) + len(b);\n}\n";
    one(&format!("{}{two}", body("  return two(take t, take t);")), "C017", 2, "`t` was taken on line 2", "write `copy(t)` on line 2, or give `t` a new value first");
    ok(&format!("{}{two}", body("  return two(copy(t), take t);")));
}

#[test]
fn taken_in_one_branch_is_gone_after_it() {
    let gone = "`t` was taken on line 3";
    let fix = "write `copy(t)` on line 3, or give `t` a new value first";
    one(&body("  if ok {\n    let a = eat(take t);\n  }\n  return len(t);"), "C017", 5, gone, fix);
    one(&body("  if ok {\n    let a = eat(take t);\n  } else {\n    let a = len(t);\n  }\n  return len(t);"), "C017", 7, gone, fix);
    one(&body("  match n { 1 => {\n    let a = eat(take t);\n  } _ => { } }\n  return len(t);"), "C017", 5, gone, fix);
    one(&body("  let a = match n {\n    1 => eat(take t),\n    _ => 0,\n  };\n  return len(t);"), "C017", 6, gone, fix);
    one(&body("  let a = risky(n) catch {\n    E.A => same(take t),\n    _ => \"\",\n  };\n  return len(t);"), "C017", 6, gone, fix);
    // A way that never arrives does not count.
    ok(&body("  if ok {\n    return eat(take t);\n  }\n  return len(t);"));
    ok(&body("  if ok {\n    let a = eat(take t);\n    t = \"b\";\n  }\n  return len(t);"));
    ok(&body("  match n { 1 => {\n    return eat(take t);\n  } _ => { } }\n  return len(t);"));
}

#[test]
fn taken_in_the_right_side_of_and() {
    let fix = "write `copy(t)` on line 2, or give `t` a new value first";
    for op in ["&&", "||"] {
        one(&body(&format!("  let a = ok {op} eat(take t) > 0;\n  return len(t);")), "C017", 3, "`t` was taken on line 2", fix);
        ok(&body(&format!("  let a = ok {op} eat(take t) > 0;\n  return n;")));
    }
}

#[test]
fn take_in_a_loop_needs_a_new_value() {
    let gone = "`t` may be gone: an earlier round of this loop takes it on line 3";
    let fix = "write `copy(t)` on line 3, or give `t` a new value first";
    one(&body("  for i in 0..n {\n    let a = eat(take t);\n  }\n  return 1;"), "C017", 3, gone, fix);
    one(&body("  while ok {\n    let a = eat(take t);\n  }\n  return 1;"), "C017", 3, gone, fix);
    one(&body("  while ok {\n    if eat(take t) > 0 {\n      t = \"\";\n    }\n  }\n  return 1;"), "C017", 3, gone, fix);
    one(&body("  while\n    eat(take t) > 0 {\n  }\n  return 1;"), "C017", 3, gone, fix);
    // Two loops, one mistake.
    one(&body("  while ok { while ok {\n    let a = eat(take t);\n  } }\n  return 1;"), "C017", 3, gone, fix);
    ok(&body("  for i in 0..n {\n    let a = eat(take t);\n    t = \"b\";\n  }\n  return len(t);"));
    ok(&body("  while eat(take t) > 0 {\n    t = make();\n  }\n  return 1;"));
    // A variable of the loop body is new in each round.
    ok(&body("  for i in 0..n {\n    let u = make();\n    let a = eat(take u);\n  }\n  return len(t);"));
    ok(&body("  let a = eat(take t);\n  while ok {\n    t = make();\n    let b = eat(take t);\n  }\n  return a;"));
    one(&body("  while eat(take t) > 0 {\n    t = make();\n  }\n  return len(t);"), "C017", 5, "`t` was taken on line 2", "write `copy(t)` on line 2, or give `t` a new value first");
}

#[test]
fn take_then_break_is_fine() {
    ok(&body("  while true {\n    let a = eat(take t);\n    break;\n  }\n  return 1;"));
    ok(&body("  for i in 0..n {\n    if i == 3 {\n      let a = eat(take t);\n      break;\n    }\n  }\n  return 1;"));
    one(&body("  while true {\n    let a = eat(take t);\n    break;\n  }\n  return len(t);"), "C017", 6, "`t` was taken on line 3", "write `copy(t)` on line 3, or give `t` a new value first");
}

#[test]
fn take_then_continue_is_c017() {
    let gone = "`t` may be gone: an earlier round of this loop takes it on line 4, and the `continue` on line 5 starts the next round without a new value";
    one(&body("  for i in 0..n {\n    if i == 3 {\n      let a = eat(take t);\n      continue;\n    }\n  }\n  return 1;"), "C017", 4, gone, "write `copy(t)` on line 4, or give `t` a new value first");
    ok(&body("  for i in 0..n {\n    if i == 3 {\n      let a = eat(take t);\n      t = \"\";\n      continue;\n    }\n  }\n  return len(t);"));
    // The new value is there, but one way does not reach it.
    let gone = "`t` may be gone: an earlier round of this loop takes it on line 3, and the `continue` on line 5 starts the next round without a new value";
    one(&body("  while ok {\n    let a = eat(take t);\n    if a > 3 {\n      continue;\n    }\n    t = make();\n  }\n  return len(t);"), "C017", 3, gone, "write `copy(t)` on line 3, or give `t` a new value first");
}

#[test]
fn code_after_an_endless_loop_is_not_reached() {
    ok(&body("  while true {\n    if ok {\n      return eat(take t);\n    }\n  }\n  return len(t);"));
    ok(&body("  return eat(take t);\n  return len(t);"));
    // The only way out is the `break`, and `t` has a value there (row P2).
    ok(&body("  let a = eat(take t);\n  while true {\n    t = make();\n    if len(t) == 0 {\n      break;\n    }\n    let b = eat(take t);\n  }\n  return len(t);"));
    one(&body("  while ok {\n    if n > 0 {\n      return eat(take t);\n    }\n    let a = eat(take t);\n    break;\n  }\n  return len(t);"), "C017", 9, "`t` was taken on line 6", "write `copy(t)` on line 6, or give `t` a new value first");
}

// ---------------------------------------------------------------- C018

/// Row H1d, and the same at other depths and places.
#[test]
fn look_and_take_in_one_call() {
    let overlap = "`take t` and `t` overlap in this call";
    one(&body("  return mix(t, eat(take t));"), "C018", 2, overlap, "write `eat(copy(t))`");
    one(&body("  return mix(t,\n    n + give(take t, 1) * 2);"), "C018", 3, overlap, "write `give(copy(t), 1)`");
    one(&body("  return mix(t, match ok { true => eat(take t), false => 0 });"), "C018", 2, overlap, "write `eat(copy(t))`");
    // A call over several lines: the fix has the layout of one line.
    one(&body("  return mix(t, eat(\n    take t));"), "C018", 3, overlap, "write `eat(copy(t))`");
    one(&body("  return mix(t, give( // why\n    take t,\n    len(\"( )\")\n      + 1,\n  ));"), "C018", 3, overlap, "write `give(copy(t), len(\"( )\") + 1)`");
    let both = "fn both(take a: Text, read b: Text) -> Int {\n  return len(a) + len(b);\n}\n";
    // In this order the value is gone, and the reason is the same.
    one(&format!("{}{both}", body("  return both(take t, t);")), "C018", 2, overlap, "write `both(copy(t), t)`");
    ok(&format!("{}{both}", body("  let u = make();\n  return both(take t, u);")));
    // A number is ready when its turn comes, and an inner call has ended.
    ok(&body("  return len(t) + eat(take t);"));
    ok(&body("  return give(copy(t), show(t)) + give(\"a\", eat(take t));"));
}

#[test]
fn look_and_take_around_an_operator() {
    let overlap = "`take t` and `t` overlap in this comparison";
    one(&body("  if t == same(take t) {\n  }\n  return 1;"), "C018", 2, overlap, "write `same(copy(t))`");
    one(&body("  if same(take t) != t {\n  }\n  return 1;"), "C018", 2, overlap, "write `same(copy(t))`");
    ok(&body("  if t == same(copy(t)) {\n  }\n  return 1;"));
}

// ---------------------------------------------------------------- C021

#[test]
fn take_where_a_look_is_enough() {
    let message = |who: &str| format!("`{who}` only looks at `t`, so `take` would throw it away");
    for (use_it, who) in [
        ("len(take t)", "len"),
        ("show(take t)", "show"),
        ("mix(take t, 1)", "mix"),
        ("len(copy(take t))", "copy"),
        ("match \"a\" == take t { true => 1, false => 0 }", "=="),
        ("match take t != \"a\" { true => 1, false => 0 }", "!="),
    ] {
        one(&body(&format!("  return {use_it};")), "C021", 2, &message(who), "remove `take`");
    }
    one("fn f(take t: Text)\n  effects Console\n{\n  print(take t);\n}\n", "C021", 4, &message("print"), "remove `take`");
}

#[test]
fn only_an_owner_can_give_away() {
    let fix = "write `copy(t)`, or declare the parameter with `take`";
    one("fn f(read t: Text) -> Int {\n  return eat(take t);\n}\n", "C021", 2, "`t` belongs to the caller", fix);
    ok("fn f(take t: Text) -> Int {\n  return eat(take t);\n}\n");
}

#[test]
fn plain_values_take_no_words() {
    let plain = "`n` is plain, so it is copied";
    one(&body("  return take n;"), "C021", 2, plain, "remove `take`");
    one(&body("  return copy(n);"), "C021", 2, plain, "remove `copy`");
    one("struct P { x: Int }\nfn f(p: P) -> Int {\n  return take p.x;\n}\n", "C021", 3, "`p.x` is plain, so it is copied", "remove `take`");
    one("fn f(a: Int,\n  read n: Int) -> Int {\n  return n + a;\n}\n", "C021", 2, plain, "remove `read`");
    one("fn f(a: Int,\n  take n: [Int; 2]) -> Int {\n  return n[0] + a;\n}\n", "C021", 2, plain, "remove `take`");
}

#[test]
fn owned_parameters_need_a_mode() {
    let fix = "write `read t: ..` to look, `edit` to change it, or `take` to own it";
    one("fn f(n: Int,\n  t: Text) -> Int {\n  return len(t) + n;\n}\n", "C021", 2, "the owned parameter `t` needs a mode", fix);
}

// ---------------------------------------------------------------- contracts and names

#[test]
fn contract_cannot_take() {
    let program = |clause: &str| format!("fn f(take t: Text) -> Int\n  {clause}\n{{\n  return eat(take t);\n}}\n");
    let message = "a contract cannot change a value";
    one(&program("requires eat(take t) > 0"), "C012", 2, message, "write `copy(t)`");
    one(&program("ensures eat(take t) > 0"), "C012", 2, message, "write `copy(t)`");
    ok(&program("requires eat(copy(t)) > 0"));
    let gone = "`t` is gone when `ensures` is checked, because the function takes it";
    one(&program("ensures len(t) > 0"), "C017", 2, gone, "write this check into `requires`");
    // `requires` has no `result`, so that advice would lead to C002.
    let compared = "declare `t` with `read`, or remove `t` from this `ensures`: a taken value cannot be compared with `result`";
    one(&program("ensures len(t) == result"), "C017", 2, gone, compared);
    one(&program("ensures len(t) > 0 && (true || result > 1)"), "C017", 2, gone, compared);
    // Each clause for itself.
    one(&program("ensures result > 0\n  ensures len(t) > 0"), "C017", 3, gone, "write this check into `requires`");
    ok("fn f(read t: Text) -> Int\n  ensures len(t) == result\n{\n  return len(t);\n}\n");
}

#[test]
fn parameters_cannot_change() {
    one("fn f(take t: Text) {\n  t = \"a\";\n}\n", "C009", 2, "`t` is a parameter, so it cannot change", "write `var new_t = take t;`");
    one("fn f(read t: Text) {\n  t = \"a\";\n}\n", "C009", 2, "`t` is a parameter, so it cannot change", "copy it first: `var new_t = copy(t);`");
}

/// The checks of ownership also run on a program with other mistakes, but not in a
/// function that has one.
#[test]
fn other_mistakes_do_not_hide_these() {
    let r = check("fn f(read t: Text) -> Text {\n  return t;\n}\nfn g() -> Int {\n  return missing;\n}\nfn h(read t: Text) -> Text {\n  let a = missing;\n  return t;\n}\n");
    let codes: Vec<_> = r.iter().map(|r| r.code).collect();
    assert_eq!(codes, ["C016", "C002", "C002"], "{r:#?}");
}

// ---------------------------------------------------------------- text inside other types

/// Types that hold a text, and functions for them. Stands after the program, as
/// `HELPERS` does.
const TYPES: &str = "\
struct User {
  name: Text,
  age: Int,
}
enum State {
  Empty,
  Sized { size: Int },
  Named { name: Text },
  Both { name: Text, size: Int },
}
struct Load {
  state: State,
  note: Text,
  sizes: [Int; 2],
}
error Bad {
  Named { name: Text },
  Sized { size: Int },
}
fn make_user() -> User {
  return User { name: make(), age: 1 };
}
fn make_state() -> State {
  return State.Named { name: make() };
}
fn make_load() -> Load {
  return Load { state: make_state(), note: make(), sizes: [1, 2] };
}
fn eat_user(take u: User) -> Int {
  return u.age;
}
fn eat_state(take s: State) -> Int {
  return 1;
}
fn eat_load(take l: Load) -> Int {
  return 1;
}
fn eat_names(take a: [Text; 3]) -> Int {
  return 1;
}
fn join(take a: [Text; 3]) -> Text {
  return copy(a[0]);
}
fn look_and_eat(read t: Text, take a: [Text; 3]) -> Int {
  return len(t);
}
fn bad(n: Int) -> Int
  errors Bad
{
  if n > 0 {
    fail Bad.Named { name: make() };
  }
  return n;
}
";

/// A function with `var u: User`, `var s: State`, `var l: Load`, `var a: [Text; 3]`, `n`
/// and `ok`. Its body starts on line 2.
fn typed(text: &str) -> String {
    let start = "var u = make_user(); var s = make_state(); var l = make_load(); var a = [make(), make(), make()];";
    format!("fn f(n: Int, ok: Bool) -> Int {{ {start}\n{text}\n}}\n{TYPES}")
}

fn is_owned(what: &str) -> String {
    format!("`{what}` is owned, so it is not copied here")
}

/// The positions of O2 that keep a value, with a part of a variable.
#[test]
fn text_in_a_field_is_not_copied() {
    for position in [
        "let x = #;",
        "var x = #; x = \"\";",
        "let x = eat(#);",
        "u.name = #;",
        "a[1] = #;",
        "let x = User { name: #, age: 1 };",
        "let x = State.Named { name: # };",
        "let x = [#, \"\"];",
        "let x = [\"\", #];",
        "let x = match ok { true => #, false => \"\" };",
        "let x = risky(n) catch { _ => # };",
    ] {
        let program = |word: &str| typed(&format!("  {}\n  return 1;", position.replace('#', word)));
        for place in ["l.note", "u.name"] {
            one(&program(place), "C016", 2, &is_owned(place), &format!("write `copy({place})`"));
            ok(&program(&format!("copy({place})")));
        }
        ok(&program("make()"));
    }
    one(&typed("  let x = l.state;\n  return 1;"), "C016", 2, &is_owned("l.state"), "write `copy(l.state)`");
    one(&typed("  let x = u;\n  return 1;"), "C016", 2, &is_owned("u"), "write `take u` to give it away, or `copy(u)`");
    one(&format!("fn f(read u: User) -> Text {{\n  return u.name;\n}}\n{TYPES}"), "C016", 2, &is_owned("u.name"), "write `copy(u.name)`");
    one(&format!("fn f() -> User\n  ensures eat(result.name) > 0\n{{\n  return make_user();\n}}\n{TYPES}"), "C016", 2, &is_owned("result.name"), "write `copy(result.name)`");
    // Looking needs no word, and a plain field is copied.
    ok(&typed("  let x = u.age + l.sizes[0] + len(u.name) + show(l.note) + mix(u.name, len(l.note));\n  if u.name == l.note || u == make_user() || s != l.state {\n  }\n  return x;"));
}

#[test]
fn element_of_an_array_can_only_be_copied() {
    one(&typed("  let x = a[0];\n  return 1;"), "C016", 2, &is_owned("a[0]"), "write `copy(a[0])`");
    one(&typed("  let x = [take u];\n  let y = x[0].name;\n  return 1;"), "C016", 3, &is_owned("x[0].name"), "write `copy(x[0].name)`");
    ok(&typed("  let x = copy(a[n]);\n  a[n] = take x;\n  let b = take a;\n  return len(b) + len(b[1]);"));
}

/// Until `take` of one field exists.
#[test]
fn a_part_cannot_be_taken() {
    let part = |place: &str, of: &str| format!("`{place}` is a part of `{of}`, and `take` moves only a whole variable");
    one(&typed("  let x = take u.name;\n  return 1;"), "C021", 2, &part("u.name", "u"), "write `copy(u.name)`");
    one(&typed("  match take l.state {\n    _ => {\n    }\n  }\n  return 1;"), "C021", 2, &part("l.state", "l"), "write `copy(l.state)`");
    one(&typed("  return len(take u.name);"), "C021", 2, "`len` only looks at `u.name`, so `take` would throw it away", "remove `take`");
    one(&typed("  let x = take State.Empty;\n  return 1;"), "C021", 2, "`State.Empty` is a new value, so it needs no `take`", "remove `take`");
    one(&typed("  return take u.age;"), "C021", 2, "`u.age` is plain, so it is copied", "remove `take`");
}

#[test]
fn repeated_text_is_c003() {
    let message = "an owned value cannot be repeated";
    for value in ["make()", "\"a\"", "copy(u.name)", "make_user()", "[make(), make()]"] {
        one(&typed(&format!("  let x = [{value}; 3];\n  return 1;")), "C003", 2, message, "write each element");
    }
}

/// Also when the declaration comes after its use, and through an array.
#[test]
fn a_type_that_holds_an_owned_one_is_owned() {
    let program = |word: &str| format!("fn f({word}o: Outer) -> Int {{\n  return len(o.rows);\n}}\nstruct Outer {{\n  rows: [Middle; 2],\n}}\nstruct Middle {{\n  inner: Inner,\n}}\nenum Inner {{\n  Plain,\n  Owned {{ user: User }},\n}}\n{TYPES}");
    one(&program(""), "C021", 1, "the owned parameter `o` needs a mode", "write `read o: ..` to look, `edit` to change it, or `take` to own it");
    ok(&program("read "));
    ok(&program("take "));
}

#[test]
fn struct_contains_itself() {
    let fix = "keep the values in an array and store an `Int` index here";
    one("fn f(read n: Node) -> Int {\n  return len(n.name);\n}\nstruct Node {\n  name: Text,\n  next: Node,\n}\n", "C013", 6, "`Node` contains itself: Node -> Node", fix);
    one("fn f(read b: B) {\n}\nstruct A {\n  b: [B; 2],\n}\nstruct B {\n  a: A,\n  t: Text,\n}\n", "C013", 7, "`A` contains itself: A -> B -> A", fix);
}

/// Row H3a, and the same with an element.
#[test]
fn part_of_a_made_value_is_not_kept() {
    one(&typed("  let x = make_user().name;\n  return 1;"), "C016", 2, &is_owned("make_user().name"), "write `copy(make_user().name)`");
    one(&typed("  let x = eat([make(), make()][1]);\n  return 1;"), "C016", 2, &is_owned("[make(), make()][1]"), "write `copy([make(), make()][1])`");
    ok(&typed("  let x = make_user().age + len(make_user().name) + show(make_load().note);\n  let y = copy(make_user().name);\n  return x;"));
}

/// The fix needs no `take`, so it also works where the variable is used again. Each line
/// has the statement, the part, and the fix.
#[test]
fn part_of_a_taken_variable_is_not_kept() {
    for (statement, part, fix) in [
        ("let x = #;", "(take l).state", "copy(l.state)"),
        ("let x = eat(#);", "((take l).note)", "copy(l.note)"),
        ("let x = #;", "(take a)[len(u.name)]", "copy(a[len(u.name)])"),
        // One mistake, also when the target is in the same variable.
        ("u.name = #;", "(take u).name", "copy(u.name)"),
        ("a[0] = #;", "(take a)[1]", "copy(a[1])"),
        ("users[0].name = #;", "(take users)[1].name", "copy(users[1].name)"),
        ("a[0] = join([#, \"\", \"\"]);", "(take a)[1]", "copy(a[1])"),
    ] {
        let program = |value: &str| typed(&format!("  var users = [make_user(), make_user()];\n  {}\n  return 1;", statement.replace('#', value)));
        let shown = part.strip_prefix('(').and_then(|p| p.strip_suffix(')')).filter(|_| part.starts_with("((")).unwrap_or(part);
        one(&program(part), "C016", 3, &is_owned(shown), &format!("write `{fix}`"));
        ok(&program(fix));
    }
    // The variable is gone already: that is the first mistake.
    one(&typed("  let old = take u;\n  let x = (take u).name;\n  return 1;"), "C017", 3, "`u` was taken on line 2", "write `copy(u)` on line 2, or give `u` a new value first");
}

/// Row H1f.
#[test]
fn look_at_a_part_and_take_the_whole() {
    one(&typed("  return look_and_eat(a[0], take a);"), "C018", 2, "`take a` and `a[0]` overlap in this call", "write `look_and_eat(a[0], copy(a))`");
    one(&typed("  return mix(u.name, eat_user(take u));"), "C018", 2, "`take u` and `u.name` overlap in this call", "write `eat_user(copy(u))`");
    one(&typed("  if a[1] == join(take a) {\n  }\n  return 1;"), "C018", 2, "`take a` and `a[1]` overlap in this comparison", "write `join(copy(a))`");
    one(&typed("  if join(take a) != a[n] {\n  }\n  return 1;"), "C018", 2, "`take a` and `a[n]` overlap in this comparison", "write `join(copy(a))`");
    // A plain part is copied when its turn comes.
    ok(&typed("  return u.age + eat_user(take u);"));
    ok(&typed("  return mix(l.note, eat_user(take u));"));
    one(&typed("  return eat_user(take u) + u.age;"), "C017", 2, "`u` was taken on line 2", "write `copy(u)` on line 2, or give `u` a new value first");
}

/// Rows H6b, and an index that takes away what it stands in.
#[test]
fn take_inside_a_place() {
    let target = "`take a` and `a[0]` overlap in this assignment";
    one(&typed("  a[0] = join(take a);\n  return 1;"), "C018", 2, target, "write `join(copy(a))`");
    one(&typed("  l.sizes[0] = eat_load(take l);\n  return 1;"), "C018", 2, "`take l` and `l.sizes[0]` overlap in this assignment", "write `eat_load(copy(l))`");
    let index = "`take a` and `a` overlap in this index";
    one(&typed("  return len(a[eat_names(take a)]);"), "C018", 2, index, "write `eat_names(copy(a))`");
    one(&typed("  a[eat_names(take a)] = \"\";\n  return 1;"), "C018", 2, index, "write `eat_names(copy(a))`");
    one(&typed("  return l.sizes[eat_load(take l)];"), "C018", 2, "`take l` and `l.sizes` overlap in this index", "write `eat_load(copy(l))`");
    ok(&typed("  a[eat_user(take u)] = \"\";\n  return len(a[eat_load(take l)]);"));
}

/// Row H7a: the other fields have no value either.
#[test]
fn a_field_needs_the_whole() {
    let fix = "write `copy(u)` on line 2, or give `u` a new value first";
    let gone = "`u` was taken on line 2";
    for use_it in ["u.name = \"\";", "u.age = 1;", "let x = u.age;", "let x = len(u.name);", "let x = copy(u.name);", "let x = u.name;"] {
        one(&typed(&format!("  let old = take u;\n  {use_it}\n  return 1;")), "C017", 3, gone, fix);
    }
    one(&typed("  u.age = eat_user(take u);\n  return 1;"), "C017", 2, gone, fix);
    ok(&typed("  let old = take u;\n  u = User { name: \"\", age: old.age };\n  u.name = \"b\";\n  return u.age;"));
    one(&format!("fn f(take u: User) -> Int\n  ensures u.age > 0\n{{\n  return 1;\n}}\n{TYPES}"), "C017", 2, "`u` is gone when `ensures` is checked, because the function takes it", "write this check into `requires`");
}

// ---------------------------------------------------------------- names of a pattern

/// A `match` as a statement. The `match` is on line 2 and `inside` on line 4.
fn case(on: &str, pattern: &str, inside: &str) -> String {
    typed(&format!("  match {on} {{\n    State.{pattern} => {{\n      {inside}\n    }}\n    _ => {{\n    }}\n  }}\n  return 1;"))
}

/// The same as a value. All of it is on line 2.
fn value_case(on: &str, pattern: &str, value: &str) -> String {
    typed(&format!("  let x = match {on} {{ State.{pattern} => {value}, _ => 0 }};\n  return x;"))
}

/// Row H3d too: the names look into the value of a variable, or into one that ends
/// after the `match`.
#[test]
fn match_on_a_place_looks() {
    let message = "`name` looks into another value, so it cannot be given away";
    for on in ["s", "l.state", "make_load().state", "[make_state(), make_state()][0]"] {
        for pattern in ["Named { name }", "Both { name, size }"] {
            one(&case(on, pattern, "let x = eat(take name);"), "C021", 4, message, "write `copy(name)`");
            one(&case(on, pattern, "let x = name;"), "C016", 4, &is_owned("name"), "write `copy(name)`");
            one(&value_case(on, pattern, "eat(take name)"), "C021", 2, message, "write `copy(name)`");
            ok(&case(on, pattern, "let x = eat(copy(name)) + len(name);"));
            ok(&value_case(on, pattern, "eat(copy(name)) + len(name)"));
        }
    }
    // The variable keeps its value.
    ok(&typed("  match s {\n    State.Named { name } => {\n      let x = len(name);\n    }\n    _ => {\n    }\n  }\n  return eat_state(take s);"));
}

/// Row N3: a made value belongs to the case.
#[test]
fn match_on_a_made_value_owns() {
    for on in ["make_state()", "take s", "copy(l.state)", "(State.Named { name: make() })", "(match ok { true => make_state(), false => State.Empty })"] {
        ok(&case(on, "Named { name }", "let x = eat(take name);"));
        ok(&value_case(on, "Both { name, size }", "eat(take name) + size"));
        one(&case(on, "Named { name }", "let x = name;"), "C016", 4, &is_owned("name"), "write `take name` to give it away, or `copy(name)`");
        one(&case(on, "Named { name }", "let x = eat(take name) + len(name);"), "C017", 4, "`name` was taken on line 4", "write `copy(name)` on line 4");
    }
    one(&typed("  match take s {\n    _ => {\n    }\n  }\n  return eat_state(take s);"), "C017", 6, "`s` was taken on line 2", "write `copy(s)` on line 2, or give `s` a new value first");
    ok(&case("take s", "Named { name }", "s = State.Named { name: take name };"));
    ok(&typed("  return bad(n) catch { Bad.Named { name } => eat(take name), Bad.Sized { size } => size };"));
}

#[test]
fn match_with_an_owned_name_keeps_its_value() {
    let message = "`s` cannot change while the `match` on line 2 reads it";
    one(&case("s", "Named { name }", "s = State.Empty;"), "C018", 4, message, "write `match copy(s)`, or `match take s` if nothing uses `s` after it");
    one(&case("s", "Named { name }", "let x = eat_state(take s);"), "C018", 4, message, "write `eat_state(copy(s))`");
    one(&case("s", "Named { name }", "let x = take s;"), "C018", 4, message, "write `copy(s)`");
    one(&value_case("s", "Named { name }", "eat_state(take s) + len(name)"), "C018", 2, message, "write `eat_state(copy(s))`");
    // Only the call inside the case is part of the fix.
    one(&typed("  return mix(\"\", match s { State.Named { name } => match ok { true => len(name), false => eat_state(take s) }, _ => 0 });"), "C018", 2, message, "write `eat_state(copy(s))`");
    // Parts: only `copy` can work.
    let part = "`l.state` cannot change while the `match` on line 2 reads it";
    one(&case("l.state", "Named { name }", "l.state = State.Empty;"), "C018", 4, part, "write `match copy(l.state)`");
    let whole = "`l` cannot change while the `match` on line 2 reads `l.state`";
    one(&case("l.state", "Named { name }", "l = make_load();"), "C018", 4, whole, "write `match copy(l.state)`");
    one(&case("l.state", "Named { name }", "let x = eat_load(take l);"), "C018", 4, whole, "write `eat_load(copy(l))`");
    let rows = |inside: &str| typed(&format!("  var rows = [make_load(), make_load()]; match rows[0].state {{\n    State.Named {{ name }} => {{\n      {inside}\n    }}\n    _ => {{\n    }}\n  }}\n  return 1;"));
    one(&rows("rows[1].state = State.Empty;"), "C018", 4, "`rows[1].state` cannot change while the `match` on line 2 reads `rows[0].state`", "write `match copy(rows[0].state)`");
    // Other fields do not overlap, and after the `match` all is allowed.
    ok(&rows("rows[1].note = \"\"; rows[0].sizes[1] = 5;"));
    ok(&case("l.state", "Named { name }", "l.note = copy(name);"));
    ok(&typed("  match s {\n    State.Named { name } => {\n    }\n    _ => {\n      s = State.Empty;\n    }\n  }\n  s = State.Empty;\n  return 1;"));
}

/// `match take s` comes first only if `s` has a value again after each case.
#[test]
fn a_change_inside_a_match_gets_a_fix_that_works() {
    let program = |on: &str, named: &str, rest: &str| {
        typed(&format!("  match {on} {{\n    State.Named {{ name }} => {{\n      {named}\n    }}\n    _ => {{\n      {rest}\n    }}\n  }}\n  return eat_state(take s);\n}}\nfn next(take s: State, n: Int) -> State {{\n  return take s;"))
    };
    let message = "`s` cannot change while the `match` on line 2 reads it";
    let (take, copy) = ("write `match take s` or `match copy(s)`", "write `match copy(s)`, or `match take s` if nothing uses `s` after it");
    let empty = "s = State.Empty;";
    let named = "s = State.Named { name: copy(name) };";
    for (named, rest, fix) in [
        (named, empty, take),
        (named, "return 5;", take),
        (named, "let x = len(u.name); s = make_state(); let y = eat_state(copy(s));", take),
        (named, "", copy),
        (named, "if ok {\n        s = State.Empty;\n      }", copy),
        // `s` is used before its new value.
        (named, "let x = eat_state(copy(s)); s = State.Empty;", copy),
        (named, "if s == State.Empty {\n      }\n      s = State.Empty;", copy),
        (named, "s = next(copy(s), 1);", copy),
        (named, "return eat_state(copy(s));", copy),
    ] {
        one(&program("s", named, rest), "C018", 4, message, fix);
        ok(&program("copy(s)", named, rest));
        if fix == take {
            ok(&program("take s", named, rest));
        }
    }
    // The new value takes the old one: one mistake, and only a copy corrects it.
    for change in ["s = next(take s, len(name));", "s = next(next(take s, 1), len(name));"] {
        one(&program("s", change, empty), "C018", 4, message, "write `match copy(s)`");
        ok(&program("copy(s)", change, empty));
    }
    // Another target: the call gets the copy.
    one(&program("s", "u.age = eat_state(take s);", empty), "C018", 4, message, "write `eat_state(copy(s))`");
}

/// Through a second `match`: `inner` looks into `outer`, which looks into `w`.
#[test]
fn names_of_names_look_into_the_same_value() {
    let program = |inside: &str| format!("enum Wrap {{\n  Some {{ outer: State }},\n  None,\n}}\nfn f(take first: Wrap) -> Int {{\n  var w = take first;\n  match w {{\n    Wrap.Some {{ outer }} => {{\n      match outer {{\n        State.Named {{ name }} => {{\n          {inside}\n        }}\n        _ => {{\n        }}\n      }}\n    }}\n    _ => {{\n    }}\n  }}\n  return 1;\n}}\n{TYPES}");
    one(&program("w = Wrap.None;"), "C018", 11, "`w` cannot change while the `match` on line 7 reads it", "write `match copy(w)`, or `match take w` if nothing uses `w` after it");
    one(&program("let x = take outer;"), "C021", 11, "`outer` looks into another value, so it cannot be given away", "write `copy(outer)`");
}

/// Plain fields are copied at the start of the case.
#[test]
fn match_with_plain_names_does_not() {
    ok(&case("s", "Sized { size }", "s = State.Sized { size: size + 1 };"));
    ok(&case("s", "Both { size }", "let x = eat_state(take s) + size; s = State.Empty;"));
    ok(&value_case("s", "Sized { size }", "eat_state(take s) + size"));
    ok(&case("s", "Empty", "s = make_state();"));
}

/// Nothing reads `name` after the value has left.
#[test]
fn a_whole_value_can_leave_its_match() {
    ok(&format!("fn f(take s: State) -> State {{\n  match s {{\n    State.Named {{ name }} => {{\n      if len(name) > 3 {{\n        return take s;\n      }}\n    }}\n    _ => {{\n    }}\n  }}\n  return State.Empty;\n}}\n{TYPES}"));
    let message = "`s` cannot change while the `match` on line 2 reads it";
    one(&case("s", "Named { name }", "return eat_state(take s);"), "C018", 4, message, "write `eat_state(copy(s))`");
}

/// Without step 9 of task A2, `return` and `fail` both need the word.
#[test]
fn fail_follows_return() {
    let program = |word: &str| format!("fn f(take problem: Bad) -> Int\n  errors Bad\n{{\n  fail {word};\n}}\n{TYPES}");
    one(&program("problem"), "C016", 4, &is_owned("problem"), "write `take problem` to give it away, or `copy(problem)`");
    ok(&program("take problem"));
    ok(&program("copy(problem)"));
    ok(&program("Bad.Named { name: make() }"));
}

// ---------------------------------------------------------------- random programs: the forms

/// The groups of forms that a random program can have. A later task switches its group
/// on in `FORMS` and adds it to `GROUPS`.
#[derive(Clone, Copy)]
#[allow(dead_code)] // The groups without forms are for tasks A5 to A9.
struct Forms {
    texts: bool,
    fields: bool,
    edit: bool,
    parts: bool,
    options: bool,
    lists: bool,
    loops: bool,
}

const FORMS: Forms = Forms { texts: true, fields: true, edit: false, parts: false, options: false, lists: false, loops: false };

/// Writes one form. The number says how many levels can still go inside it. `None`
/// means that the form does not fit here. Then nothing has changed.
type Form = fn(&mut Writer, u32) -> Option<String>;

/// The forms of one group. The first number of a form is its weight, and the second
/// one the levels that it needs. A type is the type of the value.
struct Group {
    is_on: fn(&Forms) -> bool,
    statements: &'static [(u64, u32, Form)],
    /// For a position that keeps the value. A plain value has forms only here.
    gives: &'static [(TyId, u64, u32, Form)],
    /// For a position that only looks at an owned value.
    looks: &'static [(TyId, u64, u32, Form)],
}

/// Each list needs a form of level 0 that always fits, for each type.
const GROUPS: &[Group] = &[TEXTS, FIELDS];

const TEXTS: Group = Group {
    is_on: |f| f.texts,
    statements: &[
        (2, 0, Writer::print),
        (5, 0, Writer::declare),
        (5, 0, Writer::assign),
        (3, 0, Writer::call_alone),
        (3, 0, Writer::jump),
        (1, 0, Writer::overlap),
        (3, 1, Writer::if_else),
        (1, 1, Writer::match_block),
        (2, 1, Writer::while_loop),
        (2, 1, Writer::for_loop),
    ],
    gives: &[
        (TEXT, 2, 0, |w, _| Some(format!("to_text({})", w.give(INT, 0)))),
        (TEXT, 6, 0, |w, _| w.take(TEXT)),
        (TEXT, 2, 0, |w, depth| Some(w.copy(TEXT, depth))),
        (TEXT, 1, 0, |_, _| Some("\"ab\"".to_string())),
        (TEXT, 6, 1, |w, depth| w.call(TEXT, depth, false)),
        (TEXT, 1, 1, |w, depth| Some(w.match_value(TEXT, depth))),
        (INT, 2, 0, |w, _| Some(w.rng.below(5).to_string())),
        (INT, 3, 0, |w, _| w.name_of(INT)),
        (INT, 2, 0, |w, depth| Some(format!("len({})", w.look(TEXT, depth.saturating_sub(1))))),
        (INT, 6, 1, |w, depth| w.call(INT, depth, false)),
        (INT, 1, 1, |w, depth| Some(w.match_value(INT, depth))),
        (INT, 2, 1, |w, depth| Some(w.operator(INT, &["+", "-"], depth))),
        (BOOL, 3, 0, |w, depth| Some(w.operator(INT, &["<", ">", "==", "!="], depth))),
        (BOOL, 3, 0, |w, depth| Some(w.operator(TEXT, &["==", "!="], depth))),
        (BOOL, 1, 1, |w, depth| Some(format!("!({})", w.give(BOOL, depth - 1)))),
        (BOOL, 3, 1, |w, depth| Some(w.and_or(depth))),
    ],
    looks: &[
        (TEXT, 6, 0, |w, _| w.name_of(TEXT)),
        (TEXT, 1, 0, |_, _| Some("\"abc\"".to_string())),
        (TEXT, 1, 0, |w, _| Some(format!("to_text({})", w.give(INT, 0)))),
        (TEXT, 3, 1, |w, depth| w.call(TEXT, depth, false)),
        (TEXT, 1, 1, |w, depth| Some(w.match_value(TEXT, depth))),
    ],
};

// The types of `FIELD_TOOLS`. `written` checks the numbers.
const USER: TyId = 6;
const STATE: TyId = 7;
const BOX: TyId = 8;
/// After `[State; 2]`, which stands first.
const NAMES: TyId = 10;

/// Values with texts inside, and paths into them.
const FIELDS: Group = Group {
    is_on: |f| f.fields,
    statements: &[(6, 0, Writer::assign_part), (1, 0, Writer::renew_from_part),(3, 1, Writer::match_state), (1, 0, Writer::part_and_take), (1, 0, Writer::change_and_read)],
    gives: &[
        (USER, 2, 0, |w, _| Some(w.made(USER))),
        (USER, 6, 0, |w, _| w.take(USER)),
        (USER, 2, 0, |w, depth| Some(w.copy(USER, depth))),
        (USER, 4, 1, |w, depth| Some(w.literal("User", &[("name", TEXT), ("age", INT), ("nick", TEXT)], depth))),
        (USER, 5, 1, |w, depth| w.call(USER, depth, false)),
        (USER, 1, 1, |w, depth| Some(w.match_value(USER, depth))),
        (USER, 2, 1, |w, depth| w.state_value(USER, depth)),
        (STATE, 2, 0, |w, _| Some(w.made(STATE))),
        (STATE, 1, 0, |_, _| Some("State.Empty".to_string())),
        (STATE, 6, 0, |w, _| w.take(STATE)),
        (STATE, 2, 0, |w, depth| Some(w.copy(STATE, depth))),
        (STATE, 2, 1, |w, depth| Some(w.literal("State.Named", &[("name", TEXT), ("size", INT)], depth))),
        (STATE, 2, 1, |w, depth| Some(w.literal("State.Full", &[("user", USER), ("note", TEXT)], depth))),
        (STATE, 3, 1, |w, depth| w.call(STATE, depth, false)),
        (BOX, 2, 0, |w, _| Some(w.made(BOX))),
        (BOX, 6, 0, |w, _| w.take(BOX)),
        (BOX, 1, 0, |w, depth| Some(w.copy(BOX, depth))),
        (BOX, 2, 1, |w, depth| Some(w.box_literal(depth))),
        (BOX, 3, 1, |w, depth| w.call(BOX, depth, false)),
        (NAMES, 2, 0, |w, _| Some(w.made(NAMES))),
        (NAMES, 6, 0, |w, _| w.take(NAMES)),
        (NAMES, 1, 0, |w, depth| Some(w.copy(NAMES, depth))),
        (NAMES, 3, 1, |w, depth| Some(w.two(TEXT, depth))),
        (NAMES, 3, 1, |w, depth| w.call(NAMES, depth, false)),
        (TEXT, 3, 1, |w, depth| w.state_value(TEXT, depth)),
        (INT, 3, 0, |w, _| w.part(INT)),
        (INT, 1, 1, |w, depth| w.state_value(INT, depth)),
        (BOOL, 1, 0, |w, depth| Some(w.operator(USER, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(STATE, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(BOX, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(NAMES, &["==", "!="], depth))),
    ],
    looks: &[
        (TEXT, 6, 0, |w, _| w.part(TEXT)),
        (TEXT, 1, 1, |w, depth| w.state_value(TEXT, depth)),
        (USER, 6, 0, |w, _| w.name_of(USER)),
        (USER, 4, 0, |w, _| w.part(USER)),
        (USER, 1, 0, |w, _| Some(w.made(USER))),
        (USER, 1, 1, |w, depth| w.call(USER, depth, false)),
        (STATE, 6, 0, |w, _| w.name_of(STATE)),
        (STATE, 4, 0, |w, _| w.part(STATE)),
        (STATE, 1, 0, |w, _| Some(w.made(STATE))),
        (STATE, 1, 1, |w, depth| w.call(STATE, depth, false)),
        (BOX, 6, 0, |w, _| w.name_of(BOX)),
        (BOX, 1, 0, |w, _| Some(w.made(BOX))),
        (NAMES, 6, 0, |w, _| w.name_of(NAMES)),
        (NAMES, 1, 0, |w, _| Some(w.made(NAMES))),
        (NAMES, 1, 1, |w, depth| Some(w.two(TEXT, depth))),
    ],
};

/// The way from a value with parts to a part: both types, and the steps. `[]` stands for
/// an index.
const PARTS: [(TyId, TyId, &str); 9] = [
    (USER, TEXT, ".name"),
    (USER, TEXT, ".nick"),
    (USER, INT, ".age"),
    (BOX, USER, ".user"),
    (BOX, STATE, ".states[]"),
    (BOX, TEXT, ".user.nick"),
    (BOX, INT, ".user.age"),
    (NAMES, TEXT, "[]"),
    (NAMES, TEXT, "[]"),
];

/// What the writer needs for each owned type: its name, a function that makes a value
/// from an Int, and one that prints all its texts.
fn owned_type(ty: TyId) -> (&'static str, &'static str, &'static str) {
    match ty {
        TEXT => ("Text", "to_text", "print"),
        USER => ("User", "make_user", "show_user"),
        STATE => ("State", "make_state", "show_state"),
        BOX => ("Box", "make_box", "show_box"),
        NAMES => ("[Text; 2]", "make_names", "show_names"),
        _ => unreachable!("no owned type"),
    }
}

/// Follows `TOOLS` in each program.
const FIELD_TOOLS: &str = "\
struct User {
  name: Text,
  age: Int,
  nick: Text,
}
enum State {
  Empty,
  Named { name: Text, size: Int },
  Full { user: User, note: Text },
}
struct Box {
  user: User,
  states: [State; 2],
}
fn place(n: Int) -> Int {
  return match n % 2 {
    0 => 0,
    _ => 1,
  };
}
fn make_user(n: Int) -> User {
  return User { name: to_text(n), age: n % 100, nick: to_text(n + 1) };
}
fn make_state(n: Int) -> State {
  return match n % 3 {
    0 => State.Named { name: to_text(n), size: n % 100 },
    1 => State.Full { user: make_user(n), note: to_text(n) },
    _ => State.Empty,
  };
}
fn make_box(n: Int) -> Box {
  return Box { user: make_user(n), states: [make_state(n), make_state(n + 1)] };
}
fn make_names(n: Int) -> [Text; 2] {
  return [to_text(n), to_text(n + 10)];
}
fn show_user(read u: User) -> Int
  effects Console
{
  print(u.name);
  print(u.nick);
  return u.age;
}
fn show_state(read s: State) -> Int
  effects Console
{
  match s {
    State.Empty => {
      print(\"empty\");
    }
    State.Named { name, size } => {
      print(name);
      return size;
    }
    State.Full { user, note } => {
      print(note);
      return show_user(user);
    }
  }
  return 0;
}
fn show_box(read b: Box) -> Int
  effects Console
{
  return show_user(b.user) + show_state(b.states[0]) + show_state(b.states[1]);
}
fn show_names(read all: [Text; 2]) -> Int
  effects Console
{
  print(all[0]);
  print(all[1]);
  return len(all[0]);
}
fn rename(take u: User, take t: Text) -> User {
  var now = take u;
  now.name = take t;
  return take now;
}
fn unpack(take s: State) -> Text {
  return match take s {
    State.Named { name } => take name,
    State.Full { user, note } => longer(take note, user.nick),
    _ => copy(\"none\"),
  };
}
fn owner(take s: State, read other: User) -> User {
  match take s {
    State.Full { user } => {
      return take user;
    }
    _ => {
    }
  }
  return copy(other);
}
fn put(take b: Box, take s: State, n: Int) -> Box {
  var now = take b;
  now.states[place(n)] = take s;
  return take now;
}
fn older(take u: User, n: Int) -> Int {
  return u.age + len(u.name) + n % 10;
}
fn fresh_name(take u: User) -> Text {
  return copy(u.name);
}
fn eat_names(take all: [Text; 2]) -> Int {
  return place(len(all[0]));
}
fn fresh_word(take all: [Text; 2]) -> Text {
  return copy(all[1]);
}
fn fresh_user(take b: Box) -> User {
  return copy(b.user);
}
fn fresh_state(take b: Box) -> State {
  return copy(b.states[0]);
}
fn risky_user(take u: User, n: Int) -> User
  errors E
{
  if n % 4 == 1 {
    fail E.Named { name: copy(u.nick) };
  }
  return take u;
}
fn risky_state(read s: State, take t: Text) -> State
  errors E
{
  if s == State.Empty {
    let problem = E.Named { name: take t };
    fail take problem;
  }
  return copy(s);
}
";

/// The start of each random program.
fn all_tools() -> String {
    format!("{TOOLS}{FIELD_TOOLS}")
}

/// Functions that each random program can call. Their texts own memory, and `show`,
/// `mixed` and `longer` read the bytes: only then a text that ended too early is seen.
const TOOLS: &str = "\
error E {
  Stop { at: Int },
  Full,
  Named { name: Text },
}
fn make_text(n: Int) -> Text {
  return to_text(n);
}
fn same(take t: Text) -> Text {
  return take t;
}
fn again(read t: Text) -> Text {
  return copy(t);
}
fn fresh(take t: Text) -> Text {
  return copy(t);
}
fn eat(take t: Text) -> Int {
  return len(t);
}
fn drop_it(take t: Text) {
}
fn show(read t: Text) -> Int
  effects Console
{
  print(t);
  return len(t);
}
fn both(take a: Text, take b: Text) -> Int {
  return len(a) + 2 * len(b);
}
fn mixed(read a: Text, take b: Text) -> Int
  effects Console
{
  print(a);
  print(b);
  return len(a) + 2 * len(b);
}
fn longer(take a: Text, read b: Text) -> Text {
  if len(a) >= len(b) && a != b {
    return take a;
  }
  return copy(b);
}
fn risky(n: Int) -> Text
  errors E
{
  if n % 3 == 2 {
    fail E.Stop { at: n };
  }
  return to_text(n);
}
fn risky_eat(take t: Text, n: Int) -> Int
  errors E
{
  if n % 4 == 3 {
    fail E.Full;
  }
  if n % 4 == 2 {
    fail E.Named { name: take t };
  }
  return n % 10 + len(t);
}
";

// ---------------------------------------------------------------- random programs: the writer

/// Stands before a word that the program needs: a `take` or `copy` of an owned place in
/// a position that gives. `Written` removes it.
const NEEDED: char = '\u{1}';

/// One in this many choices breaks a rule. More would leave too few programs that the
/// checker accepts, and without mistakes a rule that is missing in the checker would
/// never be seen. The number follows the size of the programs: with the parts, each has
/// more choices.
const MISTAKES: u64 = 280;

/// Levels of blocks inside a function.
const BLOCKS: u32 = 3;

/// Shapes in which mistakes were found or missed before. The test counts the programs
/// that have them.
const SHAPES: [&str; 15] = [
    "a new value from a part of the old one",
    "a `?` while a literal waits",
    "a new value for a part",
    "a `match` that looks into a variable",
    "a case that gives its name away",
    "a case that keeps its name",
    "a `catch` with an owned name",
    "a call with a `take` as an argument",
    "a variable used twice in a statement",
    "a `?` while an argument waits",
    "a value from a round of a loop",
    "a value from a round before a `continue`",
    "a normal end frees what a `break` took",
    "a `break` frees what the normal end took",
    "a way of an expression frees what another took",
];

/// A random program, and what the writer knows about it.
struct Written {
    text: String,
    /// The text to replace, and what stays of it, to forget one word.
    needed: Vec<(Range<usize>, String)>,
    shapes: BTreeSet<&'static str>,
}

impl Written {
    fn new(marked: &str, shapes: BTreeSet<&'static str>) -> Written {
        let (mut text, mut needed) = (String::new(), vec![]);
        for (i, part) in marked.split(NEEDED).enumerate() {
            let at = text.len();
            text.push_str(part);
            if i == 0 {
                continue;
            }
            if part.starts_with("take ") {
                needed.push((at..at + 5, String::new()));
            } else {
                let inside = part.strip_prefix("copy(").expect("the mark is before `take` or `copy`");
                // A path can have a call inside, as in `copy(x1[place(n)])`.
                let mut open = 1;
                let end = inside.find(|c| {
                    open += i32::from(c == '(') - i32::from(c == ')');
                    open == 0
                });
                // Without an end, another mark is inside. Then this word stays.
                if let Some(end) = end {
                    needed.push((at..at + end + 6, inside[..end].to_string()));
                }
            }
        }
        Written { text, needed, shapes }
    }
}

#[derive(Clone)]
struct Sig {
    name: String,
    /// The type, and whether the function only looks.
    params: Vec<(TyId, bool)>,
    ret: TyId,
    fails: bool,
    prints: bool,
}

struct Var {
    name: String,
    ty: TyId,
    can_take: bool,
    can_change: bool,
}

/// What the writer believes at one point: the variables without a value, as indexes
/// into `Writer::vars`, and whether the point is never reached.
#[derive(Clone, Default)]
struct Ways {
    gone: BTreeSet<usize>,
    dead: bool,
}

impl Ways {
    fn dead() -> Ways {
        Ways { gone: BTreeSet::new(), dead: true }
    }

    fn join(ways: &[Ways]) -> Ways {
        let arrive: Vec<&Ways> = ways.iter().filter(|w| !w.dead).collect();
        Ways { gone: arrive.iter().flat_map(|w| &w.gone).copied().collect(), dead: arrive.is_empty() }
    }
}

struct OpenLoop {
    /// Before the first round, and how many variables there were.
    entry: Ways,
    height: usize,
    breaks: Vec<Ways>,
}

/// Writes a random program. It knows roughly which variables have a value, because it
/// prints them, and because a program with random moves is almost never right. The
/// checker has the last word: at each choice the writer can ignore what it knows.
struct Writer {
    rng: Rng,
    forms: Forms,
    sigs: Vec<Sig>,
    names: usize,
    shapes: BTreeSet<&'static str>,
    // The function that is written now.
    vars: Vec<Var>,
    ways: Ways,
    loops: Vec<OpenLoop>,
    ret: TyId,
    can_fail: bool,
    fails: bool,
    prints: bool,
    // The statement that is written now.
    /// Variables that it uses already. They are chosen often.
    near: Vec<usize>,
    /// Variables that a call or comparison around this point looks at.
    looked: Vec<usize>,
    /// How many arguments with an owned value wait for their call.
    waiting: usize,
    /// How many owned parts wait for the end of their literal.
    building: usize,
    /// Variables that a name of a case around this point looks into.
    locked: Vec<usize>,
}

/// A program with four functions and `main`, after `all_tools`. It parses, its types are
/// right, and it ends without a bug, but it can break the rules of ownership.
fn random_program(rng: &mut Rng, forms: &Forms) -> String {
    written(rng, forms).text
}

fn written(rng: &mut Rng, forms: &Forms) -> Written {
    static SIGS: OnceLock<Vec<Sig>> = OnceLock::new();
    let sigs = SIGS.get_or_init(|| {
        let tools = program(&Source::new("t.vet", &all_tools()));
        for ty in [USER, STATE, BOX, NAMES] {
            assert_eq!(tools.type_name(ty), owned_type(ty).0, "the constants of the types are wrong");
        }
        let sig = |f: &Func| Sig {
            name: f.name.clone(),
            params: f.params.iter().map(|p| (p.ty, p.hold == Hold::Look)).collect(),
            ret: f.ret,
            fails: !f.errors.is_empty(),
            prints: f.uses_console,
        };
        tools.funcs.iter().map(sig).collect()
    });
    let mut w = Writer {
        rng: Rng::new(rng.next()),
        forms: *forms,
        sigs: sigs.clone(),
        names: 0,
        shapes: BTreeSet::new(),
        vars: vec![],
        ways: Ways::default(),
        loops: vec![],
        ret: UNIT,
        can_fail: false,
        fails: false,
        prints: false,
        near: vec![],
        looked: vec![],
        waiting: 0,
        building: 0,
        locked: vec![],
    };
    let functions: String = (0..4).map(|i| w.function(i)).collect();
    let main = w.main();
    Written::new(&format!("{}{functions}{main}", all_tools()), w.shapes)
}

impl Writer {
    // ------------------------------------------------------------ choices

    fn one_in(&mut self, n: u64) -> bool {
        self.rng.below(n) == 0
    }

    fn mistake(&mut self) -> bool {
        self.one_in(MISTAKES)
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.rng.below(items.len() as u64) as usize]
    }

    fn form(&mut self, depth: u32, forms: Vec<(u64, u32, Form)>) -> String {
        let forms: Vec<_> = forms.into_iter().filter(|f| f.1 <= depth).collect();
        let all: u64 = forms.iter().map(|f| f.0).sum();
        loop {
            let mut at = self.rng.below(all);
            let chosen = forms.iter().find(|f| {
                let here = at < f.0;
                at = at.saturating_sub(f.0);
                here
            });
            if let Some(text) = chosen.expect("the weights cover `at`").2(self, depth) {
                return text;
            }
        }
    }

    fn groups(&self) -> impl Iterator<Item = &'static Group> {
        let forms = self.forms;
        GROUPS.iter().filter(move |g| (g.is_on)(&forms))
    }

    fn give(&mut self, ty: TyId, depth: u32) -> String {
        let forms = self.groups().flat_map(|g| g.gives).filter(|f| f.0 == ty).map(|f| (f.1, f.2, f.3)).collect();
        self.form(depth, forms)
    }

    fn look(&mut self, ty: TyId, depth: u32) -> String {
        // A `take` where a look is enough.
        if self.mistake() {
            if let Some(i) = self.variable(ty, false) {
                return format!("take {}", self.vars[i].name);
            }
        }
        let forms = self.groups().flat_map(|g| g.looks).filter(|f| f.0 == ty).map(|f| (f.1, f.2, f.3)).collect();
        self.form(depth, forms)
    }

    /// A variable for a use. Half of the time it is one that the statement uses already,
    /// because most rules are about two uses at the same time.
    fn variable(&mut self, ty: TyId, to_take: bool) -> Option<usize> {
        let mistake = self.mistake();
        let mut fit: Vec<usize> = (0..self.vars.len())
            .filter(|i| self.vars[*i].ty == ty && (!to_take || self.vars[*i].can_take))
            .filter(|i| mistake || !self.ways.gone.contains(i))
            .collect();
        // The rule about overlap needs its own mistakes, or the test would miss its loss.
        if to_take && !self.one_in(6) {
            fit.retain(|i| !self.looked.contains(i));
        }
        if to_take && !self.one_in(20) {
            fit.retain(|i| !self.locked.contains(i));
        }
        let near: Vec<usize> = fit.iter().copied().filter(|i| self.near.contains(i)).collect();
        if !near.is_empty() && self.one_in(2) {
            self.shapes.insert("a variable used twice in a statement");
            fit = near;
        }
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        self.near.push(i);
        Some(i)
    }

    fn name_of(&mut self, ty: TyId) -> Option<String> {
        self.variable(ty, false).map(|i| self.vars[i].name.clone())
    }

    /// Remembers that a call or an operator looks at this operand, if it is a variable or
    /// a part of one.
    fn looks_at(&mut self, operand: &str) {
        self.looked.extend(self.root(operand));
    }

    /// The variable at the start of a path.
    fn root(&self, path: &str) -> Option<usize> {
        let name = path.split(['.', '[']).next();
        self.vars.iter().position(|v| Some(v.name.as_str()) == name)
    }

    fn is_visible(&self, name: &str) -> bool {
        self.vars.iter().any(|v| v.name == name)
    }

    /// The type of a new variable, parameter or result: mostly an owned one.
    fn any_type(&mut self) -> TyId {
        let with_parts = self.forms.fields && self.one_in(2);
        if with_parts { self.pick(&[USER, STATE, BOX, NAMES]) } else { self.pick(&[TEXT, TEXT, INT]) }
    }

    fn new_variable(&mut self, ty: TyId, can_change: bool) -> String {
        self.names += 1;
        let name = format!("x{}", self.names);
        self.vars.push(Var { name: name.clone(), ty, can_take: true, can_change });
        name
    }

    // ------------------------------------------------------------ expressions

    fn take(&mut self, ty: TyId) -> Option<String> {
        let i = self.variable(ty, true)?;
        // In a loop, only a way out can follow, so it is rare.
        let is_outer = self.loops.last().is_some_and(|l| i < l.height);
        if is_outer && !self.vars[i].can_change && !self.one_in(3) {
            return None;
        }
        if !self.ways.dead {
            self.ways.gone.insert(i);
        }
        let name = &self.vars[i].name;
        let word = format!("{NEEDED}take {name}");
        let bare = name.clone();
        Some(if self.mistake() { bare } else { word })
    }

    fn copy(&mut self, ty: TyId, depth: u32) -> String {
        let looked = self.look(ty, depth.saturating_sub(1));
        // Only a part of a new value starts with a parenthesis.
        let is_place = self.root(&looked).is_some() || looked.starts_with('(');
        let mark = if is_place { NEEDED.to_string() } else { String::new() };
        format!("{mark}copy({looked})")
    }

    /// A call that gives this type, with its error handled. With `takes`, a `take` of a
    /// variable stands somewhere in its arguments, if the writer finds one.
    fn call(&mut self, ty: TyId, depth: u32, takes: bool) -> Option<String> {
        let fit: Vec<usize> = (0..self.sigs.len())
            .filter(|i| self.sigs[*i].ret == ty && (!takes || self.sigs[*i].params.iter().any(|(ty, looks)| *ty != INT && !looks)))
            .collect();
        if fit.is_empty() {
            return None;
        }
        // The functions of the program come last and are rarer: they do much more work.
        let chosen = self.pick(&fit).min(self.pick(&fit));
        let sig = self.sigs[chosen].clone();
        self.prints |= sig.prints;
        let looked = self.looked.len();
        let waiting = self.waiting;
        let mut args = vec![];
        for (ty, looks) in &sig.params {
            let arg = self.argument(*ty, *looks, depth);
            if *looks {
                self.looks_at(&arg);
            }
            // A value that this statement owns is a call or a `take`. A name and a
            // literal have no parenthesis and no space.
            if *ty != INT && arg.contains(['(', ' ']) {
                self.waiting += 1;
            }
            args.push(arg);
        }
        self.looked.truncate(looked);
        self.waiting = waiting;
        let call = format!("{}({})", sig.name, args.join(", "));
        Some(if sig.fails { self.handled(call, ty, depth) } else { call })
    }

    fn argument(&mut self, ty: TyId, looks: bool, depth: u32) -> String {
        let below = depth.saturating_sub(1);
        if depth > 0 && self.one_in(3) {
            if let Some(call) = self.call(ty, below, true) {
                if call.contains("take ") {
                    self.shapes.insert("a call with a `take` as an argument");
                }
                return call;
            }
        }
        if looks { self.look(ty, below) } else { self.give(ty, below) }
    }

    fn handled(&mut self, call: String, ty: TyId, depth: u32) -> String {
        if self.can_fail && !self.one_in(3) {
            self.fails = true;
            if self.waiting > 0 {
                self.shapes.insert("a `?` while an argument waits");
            }
            if self.building > 0 {
                self.shapes.insert("a `?` while a literal waits");
            }
            return format!("{call}?");
        }
        let before = self.ways.clone();
        let mut ways = vec![before.clone()];
        let mut arms = String::new();
        // A pattern cannot use a name that is visible.
        if !self.vars.iter().any(|v| v.name == "at") {
            self.vars.push(Var { name: "at".to_string(), ty: INT, can_take: false, can_change: false });
            arms = format!("E.Stop {{ at }} => {}, ", self.case(ty, depth));
            ways.push(std::mem::replace(&mut self.ways, before.clone()));
            self.vars.pop();
            let at = self.vars.len();
            self.near.retain(|i| *i != at);
        }
        if self.forms.fields && !self.is_visible("name") && !self.one_in(3) {
            self.shapes.insert("a `catch` with an owned name");
            let value = self.with_names(&[("name", TEXT)], true, |w| w.case(ty, depth));
            arms.push_str(&format!("E.Named {{ name }} => {value}, "));
            ways.push(std::mem::replace(&mut self.ways, before));
        }
        arms.push_str(&format!("_ => {},", self.case(ty, depth)));
        ways.push(self.ways.clone());
        self.meet(&ways);
        format!("{call} catch {{ {arms} }}")
    }

    /// The value of one case. After a call without a result it is such a call too.
    fn case(&mut self, ty: TyId, depth: u32) -> String {
        let below = depth.saturating_sub(1);
        if ty == UNIT { format!("drop_it({})", self.give(TEXT, below)) } else { self.give(ty, below) }
    }

    /// Several ways through an expression end here.
    fn meet(&mut self, ways: &[Ways]) {
        self.ways = Ways::join(ways);
        if ways.iter().any(|w| !w.dead && w.gone != self.ways.gone) {
            self.shapes.insert("a way of an expression frees what another took");
        }
    }

    fn match_value(&mut self, ty: TyId, depth: u32) -> String {
        let on = self.give(INT, depth - 1);
        let before = self.ways.clone();
        let first = self.give(ty, depth - 1);
        let after = std::mem::replace(&mut self.ways, before);
        let other = self.give(ty, depth - 1);
        self.meet(&[after, self.ways.clone()]);
        format!("match ({on}) {{ 1 => {first}, _ => {other}, }}")
    }

    fn operator(&mut self, ty: TyId, signs: &[&str], depth: u32) -> String {
        let below = depth.saturating_sub(1);
        let looked = self.looked.len();
        let mut sides = [String::new(), String::new()];
        for side in &mut sides {
            *side = if ty == INT { self.give(ty, below) } else { self.look(ty, below) };
            if ty != INT {
                self.looks_at(side);
            }
        }
        self.looked.truncate(looked);
        format!("({}) {} ({})", sides[0], self.pick(signs), sides[1])
    }

    fn and_or(&mut self, depth: u32) -> String {
        let left = self.give(BOOL, depth - 1);
        let skips = self.ways.clone();
        let right = self.give(BOOL, depth - 1);
        self.meet(&[skips, self.ways.clone()]);
        format!("({left}) {} ({right})", self.pick(&["&&", "||"]))
    }

    // ------------------------------------------------------------ values with parts

    /// A new value that needs no variable.
    fn made(&mut self, ty: TyId) -> String {
        format!("{}({})", owned_type(ty).1, self.give(INT, 0))
    }

    /// A field or an element, mostly of a variable, and sometimes of a new value.
    fn part(&mut self, ty: TyId) -> Option<String> {
        let fit: Vec<_> = PARTS.iter().filter(|p| p.1 == ty).collect();
        let (whole, _, steps) = *self.pick(&fit);
        let base = match self.rng.below(12) {
            0 => self.taken_base(whole)?,
            1 | 2 => format!("({})", self.call(whole, 1, false)?),
            _ => self.name_of(whole)?,
        };
        Some(self.path(&base, steps))
    }

    /// `(take x)` before a field. Without the word it is right too, so it has no mark.
    fn taken_base(&mut self, ty: TyId) -> Option<String> {
        let taken = self.take(ty)?;
        Some(format!("({})", taken.strip_prefix(NEEDED).unwrap_or(&taken)))
    }

    /// `x = f((take x).name);`: the variable gets a new value while a part of the old one
    /// is still in use.
    fn renew_from_part(&mut self, _: u32) -> Option<String> {
        let fit: Vec<usize> = (0..self.vars.len())
            .filter(|i| matches!(self.vars[*i].ty, USER | NAMES) && self.vars[*i].can_change)
            .filter(|i| !self.ways.gone.contains(i) && !self.locked.contains(i))
            .collect();
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        self.shapes.insert("a new value from a part of the old one");
        let x = &self.vars[i].name;
        Some(match self.vars[i].ty {
            USER => format!("{x} = make_user(len((take {x}).name));\n"),
            _ => format!("{x} = [copy((take {x})[1]), \"\"];\n"),
        })
    }

    fn path(&mut self, base: &str, steps: &str) -> String {
        let Some((before, after)) = steps.split_once("[]") else { return format!("{base}{steps}") };
        let looked = self.looked.len();
        self.looks_at(base);
        let index = match self.rng.below(3) {
            0 => format!("place({})", self.give(INT, 1)),
            n => (n - 1).to_string(),
        };
        self.looked.truncate(looked);
        format!("{base}{before}[{index}]{after}")
    }

    /// A struct or a variant, with its fields in any order.
    fn literal(&mut self, name: &str, fields: &[(&str, TyId)], depth: u32) -> String {
        let mut fields = fields.to_vec();
        let first = self.rng.below(fields.len() as u64) as usize;
        fields.rotate_left(first);
        let (waiting, building) = (self.waiting, self.building);
        let mut out = vec![];
        for (field, ty) in fields {
            let value = self.small_part(ty, depth - 1);
            out.push(format!("{field}: {value}"));
            self.building += usize::from(ty != INT);
        }
        (self.waiting, self.building) = (waiting, building);
        format!("{name} {{ {} }}", out.join(", "))
    }

    fn small_part(&mut self, ty: TyId, depth: u32) -> String {
        let value = self.give(ty, depth);
        if ty == INT { format!("({value}) % 100") } else { value }
    }

    fn two(&mut self, ty: TyId, depth: u32) -> String {
        let building = self.building;
        let first = self.give(ty, depth - 1);
        self.building += 1;
        let second = self.give(ty, depth - 1);
        self.building = building;
        format!("[{first}, {second}]")
    }

    fn box_literal(&mut self, depth: u32) -> String {
        let building = self.building;
        let user = self.give(USER, depth - 1);
        self.building += 1;
        let states = self.two(STATE, depth);
        self.building = building;
        format!("Box {{ user: {user}, states: {states} }}")
    }

    /// `x.name = value;`. The value can read `x`, but not take it.
    fn assign_part(&mut self, _: u32) -> Option<String> {
        let free = !self.one_in(20);
        let fit: Vec<usize> = (0..self.vars.len())
            .filter(|i| self.vars[*i].can_change && PARTS.iter().any(|p| p.0 == self.vars[*i].ty))
            .filter(|i| !self.ways.gone.contains(i) && !(free && self.locked.contains(i)))
            .collect();
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        let parts: Vec<_> = PARTS.iter().filter(|p| p.0 == self.vars[i].ty).collect();
        let (_, ty, steps) = *self.pick(&parts);
        self.near.push(i);
        self.looked.push(i);
        let name = self.vars[i].name.clone();
        let place = self.path(&name, steps);
        let value = self.small_part(ty, 2);
        self.looked.pop();
        self.shapes.insert("a new value for a part");
        Some(format!("{place} = {value};\n"))
    }

    /// `overlap` for a part: `x.name == fresh_name(take x)`. The function gives an equal
    /// value in new memory, so a part that is read after its end shows.
    fn part_and_take(&mut self, _: u32) -> Option<String> {
        if !self.one_in(8) {
            return None;
        }
        let height = self.loops.last().map_or(0, |l| l.height);
        let fit: Vec<usize> = (0..self.vars.len())
            .filter(|i| matches!(self.vars[*i].ty, USER | BOX | NAMES) && self.vars[*i].can_take)
            .filter(|i| !self.ways.gone.contains(i) && !self.locked.contains(i) && (*i >= height || self.vars[*i].can_change))
            .collect();
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        let name = self.vars[i].name.clone();
        let (steps, function) = match self.vars[i].ty {
            USER => (".name", "fresh_name"),
            BOX => self.pick(&[(".user", "fresh_user"), (".states[0]", "fresh_state")]),
            _ => ("[1]", "fresh_word"),
        };
        let takes_in_index = self.vars[i].ty == NAMES && self.one_in(2);
        if !self.ways.dead {
            self.ways.gone.insert(i);
        }
        self.prints = true;
        if takes_in_index {
            return Some(format!("print({name}[eat_names(take {name})]);\n"));
        }
        Some(format!("print({name}{steps} == {function}(take {name}));\n"))
    }

    /// Changes a variable while a name of a case looks into it, and then reads the name.
    /// The checker must always refuse it.
    fn change_and_read(&mut self, _: u32) -> Option<String> {
        if !self.one_in(4) {
            return None;
        }
        let i = *self.locked.last()?;
        let name = self.vars.iter().position(|v| ["name", "user", "note"].contains(&v.name.as_str()) && !v.can_take)?;
        if !self.vars[i].can_change {
            return None;
        }
        self.prints = true;
        let show = owned_type(self.vars[name].ty).2;
        Some(format!("{}{show}({});\n", self.renew(i), self.vars[name].name))
    }

    /// Runs `write` with the names of a pattern.
    fn with_names(&mut self, names: &[(&str, TyId)], owns: bool, write: impl FnOnce(&mut Self) -> String) -> String {
        let height = self.vars.len();
        self.vars.extend(names.iter().map(|(name, ty)| Var { name: name.to_string(), ty: *ty, can_take: owns && *ty != INT, can_change: false }));
        let out = write(self);
        if owns && !self.ways.dead {
            let is_gone = (height..self.vars.len()).any(|i| self.ways.gone.contains(&i));
            self.shapes.insert(if is_gone { "a case that gives its name away" } else { "a case that keeps its name" });
        }
        self.close(height);
        out
    }

    /// `match` on a state: what it is on, and its cases. The cases own the parts, or look
    /// into a variable or a temporary.
    fn on_state(&mut self, write: &dyn Fn(&mut Self) -> String) -> Option<(String, Vec<(String, String)>, Vec<Ways>)> {
        if ["name", "size", "user", "note"].iter().any(|n| self.is_visible(n)) {
            return None;
        }
        let owns = self.one_in(2);
        let on = if owns {
            self.give(STATE, 1)
        } else if self.one_in(3) {
            self.part(STATE)?
        } else {
            self.name_of(STATE)?
        };
        // Without the word, the `match` would only look, and that can be right too.
        let on = on.strip_prefix(NEEDED).unwrap_or(&on).to_string();
        let locked = self.locked.len();
        if let (false, Some(i)) = (owns, self.root(&on)) {
            self.locked.push(i);
            self.shapes.insert("a `match` that looks into a variable");
        }
        let named: &[(&str, TyId)] = if self.one_in(3) { &[("size", INT), ("name", TEXT)] } else { &[("name", TEXT)] };
        let full: &[(&str, TyId)] = match self.rng.below(3) {
            0 => &[("user", USER)],
            1 => &[("note", TEXT)],
            _ => &[("user", USER), ("note", TEXT)],
        };
        let before = self.ways.clone();
        let (mut cases, mut ways) = (vec![], vec![]);
        for (variant, names) in [("State.Named", named), ("State.Full", full), ("_", &[])] {
            // `_` then stands for this one too.
            if !names.is_empty() && self.one_in(5) {
                continue;
            }
            self.ways = before.clone();
            let body = if names.is_empty() { write(self) } else { self.with_names(names, owns, |w| write(w)) };
            ways.push(self.ways.clone());
            let names: Vec<&str> = names.iter().map(|n| n.0).collect();
            cases.push((if names.is_empty() { variant.to_string() } else { format!("{variant} {{ {} }}", names.join(", ")) }, body));
        }
        self.locked.truncate(locked);
        Some((on, cases, ways))
    }

    fn match_state(&mut self, depth: u32) -> Option<String> {
        let (on, cases, ways) = self.on_state(&|w| w.block(depth - 1))?;
        self.ways = Ways::join(&ways);
        let cases: String = cases.iter().map(|(pattern, body)| format!("{pattern} => {{\n{body}}}\n")).collect();
        Some(format!("match ({on}) {{\n{cases}}}\n"))
    }

    fn state_value(&mut self, ty: TyId, depth: u32) -> Option<String> {
        let (on, cases, ways) = self.on_state(&|w| w.give(ty, depth - 1))?;
        self.meet(&ways);
        let cases: String = cases.iter().map(|(pattern, value)| format!("{pattern} => {value}, ")).collect();
        Some(format!("match ({on}) {{ {cases}}}"))
    }

    /// A contract that looks at the parts of a value, for each type with parts.
    fn part_clause(ty: TyId, name: &str) -> String {
        match ty {
            USER => format!("copy({name}).nick == {name}.nick && {name} == copy({name})"),
            STATE => format!("match {name} {{ State.Named {{ name }} => name == copy(name), State.Full {{ user, note }} => user.name == copy(user).name || note == \"\", _ => {name} == State.Empty }}"),
            BOX => format!("match copy({name}.states[0]) {{ State.Full {{ user }} => len(user.name) > 0 || len({name}.user.nick) >= 0, _ => {name}.user == copy({name}.user) }}"),
            _ => format!("{name}[0] == copy({name})[0]"),
        }
    }

    // ------------------------------------------------------------ statements

    /// The statements of a block, whose variables are still in scope after it.
    fn statements(&mut self, depth: u32) -> String {
        let mut out = String::new();
        for _ in 0..1 + self.rng.below(3) {
            out.push_str(&self.statement(depth));
            // Code that is never reached must be harmless too.
            if self.ways.dead && !self.one_in(20) {
                break;
            }
        }
        // What this way took, and what the next round has no value for.
        let owes = self.loops.last().is_some_and(|l| self.ways.gone.iter().any(|i| *i < l.height && !l.entry.gone.contains(i)));
        if owes && self.one_in(2) {
            out.push_str(&self.leave());
        }
        out
    }

    fn statement(&mut self, depth: u32) -> String {
        self.near.clear();
        let forms = self.groups().flat_map(|g| g.statements).copied().collect();
        self.form(depth, forms)
    }

    fn close(&mut self, height: usize) {
        self.vars.truncate(height);
        self.near.retain(|i| *i < height);
        self.ways.gone.retain(|i| *i < height);
    }

    fn block(&mut self, depth: u32) -> String {
        let height = self.vars.len();
        let out = self.statements(depth);
        self.close(height);
        out
    }

    fn print(&mut self, _: u32) -> Option<String> {
        self.prints = true;
        let ty = self.pick(&[TEXT, TEXT, INT]);
        let value = if ty == INT { self.give(INT, 2) } else { self.look(ty, 2) };
        Some(format!("print({value});\n"))
    }

    fn declare(&mut self, _: u32) -> Option<String> {
        let ty = self.any_type();
        let value = self.small(ty);
        let can_change = !self.one_in(3);
        let name = self.new_variable(ty, can_change);
        Some(format!("{} {name} = {value};\n", if can_change { "var" } else { "let" }))
    }

    /// A value for a variable. A number stays small, or a loop could make it too large.
    fn small(&mut self, ty: TyId) -> String {
        let value = self.give(ty, 3);
        if ty == INT { format!("({value}) % 100") } else { value }
    }

    fn assign(&mut self, _: u32) -> Option<String> {
        let free = !self.one_in(20);
        let mut fit: Vec<usize> = (0..self.vars.len()).filter(|i| self.vars[*i].can_change && !(free && self.locked.contains(i))).collect();
        let gone: Vec<usize> = fit.iter().copied().filter(|i| self.ways.gone.contains(i)).collect();
        if !gone.is_empty() && self.one_in(2) {
            fit = gone;
        }
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        self.near.push(i);
        let value = self.small(self.vars[i].ty);
        self.ways.gone.remove(&i);
        Some(format!("{} = {value};\n", self.vars[i].name))
    }

    fn call_alone(&mut self, _: u32) -> Option<String> {
        let ty = self.pick(&[TEXT, INT, UNIT]);
        self.call(ty, 3, false).map(|call| format!("{call};\n"))
    }

    /// Always breaks the rule about operands (O8.2). `==` reads bytes only if the
    /// lengths are equal, and `fresh` gives equal bytes in new memory. Without this form
    /// the loss of the rule is almost never seen.
    fn overlap(&mut self, _: u32) -> Option<String> {
        if !self.one_in(10) {
            return None;
        }
        // A `take` of an outer variable would break a second rule, which hides this one.
        let inside = self.loops.last().map_or(0, |l| l.height);
        let fit: Vec<usize> = (inside..self.vars.len())
            .filter(|i| self.vars[*i].ty == TEXT && self.vars[*i].can_take && !self.ways.gone.contains(i))
            .collect();
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        if !self.ways.dead {
            self.ways.gone.insert(i);
        }
        self.prints = true;
        let name = &self.vars[i].name;
        Some(format!("if {name} == fresh(take {name}) {{\nprint(1);\n}}\n"))
    }

    fn if_else(&mut self, depth: u32) -> Option<String> {
        let cond = self.give(BOOL, 2);
        let before = self.ways.clone();
        let then = self.block(depth - 1);
        let after = std::mem::replace(&mut self.ways, before);
        let otherwise = if self.one_in(2) { format!(" else {{\n{}}}", self.block(depth - 1)) } else { String::new() };
        self.ways = Ways::join(&[after, self.ways.clone()]);
        Some(format!("if {cond} {{\n{then}}}{otherwise}\n"))
    }

    fn match_block(&mut self, depth: u32) -> Option<String> {
        let on = self.give(INT, 2);
        let before = self.ways.clone();
        let first = self.block(depth - 1);
        let after = std::mem::replace(&mut self.ways, before);
        let other = self.block(depth - 1);
        self.ways = Ways::join(&[after, self.ways.clone()]);
        Some(format!("match ({on}) {{\n1 => {{\n{first}}}\n_ => {{\n{other}}}\n}}\n"))
    }

    // ------------------------------------------------------------ loops and ways out

    fn while_loop(&mut self, depth: u32) -> Option<String> {
        let i = self.new_variable(INT, false);
        self.loops.push(OpenLoop { entry: self.ways.clone(), height: self.vars.len(), breaks: vec![] });
        // The body counts first, so a `continue` cannot make the loop endless.
        let (cond, normal, start) = match self.rng.below(3) {
            0 => {
                self.loops.last_mut().expect("a loop is open").breaks.push(self.ways.clone());
                ("true".to_string(), Ways::dead(), format!("{i} = {i} + 1;\nif {i} > 3 {{\nbreak;\n}}\n"))
            }
            kind => {
                let skips = self.ways.clone();
                let cond = self.give(BOOL, 2);
                let cond = if kind == 1 {
                    format!("({cond}) && {i} < 3")
                } else {
                    self.ways = Ways::join(&[skips, self.ways.clone()]);
                    format!("{i} < 3 && ({cond})")
                };
                (cond, self.ways.clone(), format!("{i} = {i} + 1;\n"))
            }
        };
        let body = self.rounds(depth, normal);
        Some(format!("var {i} = 0;\nwhile {cond} {{\n{start}{body}}}\n"))
    }

    fn for_loop(&mut self, depth: u32) -> Option<String> {
        let (start, end) = (self.give(INT, 1), self.give(INT, 1));
        let height = self.vars.len();
        self.loops.push(OpenLoop { entry: self.ways.clone(), height, breaks: vec![] });
        let i = self.new_variable(INT, false);
        let body = self.rounds(depth, self.ways.clone());
        self.close(height);
        Some(format!("for {i} in ({start}) % 2..({end}) % 4 {{\n{body}}}\n"))
    }

    /// The body of a loop. `normal` is what the writer knows at the normal end.
    fn rounds(&mut self, depth: u32, normal: Ways) -> String {
        let height = self.vars.len();
        let mut out = self.statements(depth - 1);
        out.push_str(&self.repair("a value from a round of a loop"));
        self.close(height);
        let breaks = self.loops.pop().expect("a loop is open").breaks;
        let joined = Ways::join(&[&[normal.clone()], &breaks[..]].concat());
        if !normal.dead && normal.gone != joined.gone {
            self.shapes.insert("a normal end frees what a `break` took");
        }
        if breaks.iter().any(|b| b.gone != joined.gone) {
            self.shapes.insert("a `break` frees what the normal end took");
        }
        self.ways = joined;
        out
    }

    /// The next round needs the values that this one took: gives new ones, or leaves.
    fn repair(&mut self, shape: &'static str) -> String {
        let open = self.loops.last().expect("a loop is open");
        let (entry, height) = (open.entry.gone.clone(), open.height);
        if !self.ways.dead && entry.iter().any(|i| !self.ways.gone.contains(i)) {
            self.shapes.insert(shape);
        }
        let mut out = String::new();
        for i in self.ways.gone.clone() {
            // More mistakes than elsewhere: many of them are refused for another reason,
            // so the loss of C017 for an earlier round would be seen too rarely.
            if i >= height || entry.contains(&i) || self.one_in(20) {
                continue;
            }
            if !self.vars[i].can_change {
                return out + &self.leave();
            }
            out.push_str(&self.renew(i));
        }
        out
    }

    /// Gives a new value to a variable that has none.
    fn renew(&mut self, i: usize) -> String {
        let number = self.give(INT, 0);
        self.ways.gone.remove(&i);
        format!("{} = {}({number});\n", self.vars[i].name, owned_type(self.vars[i].ty).1)
    }

    /// A way out of the loop or of the function.
    fn leave(&mut self) -> String {
        let height = self.loops.last().map_or(0, |l| l.height);
        if self.loops.is_empty() || self.one_in(4) {
            return self.leave_function();
        }
        let mut now = std::mem::replace(&mut self.ways, Ways::dead());
        now.gone.retain(|i| *i < height);
        self.loops.last_mut().expect("checked").breaks.push(now);
        "break;\n".to_string()
    }

    fn jump(&mut self, depth: u32) -> Option<String> {
        // Outside of a block it ends the function, so most functions would be short.
        if depth == BLOCKS && !self.one_in(6) {
            return None;
        }
        if self.can_fail && self.one_in(4) {
            self.fails = true;
            let error = if self.one_in(3) {
                "E.Full".to_string()
            } else if self.forms.fields && self.one_in(2) {
                self.literal("E.Named", &[("name", TEXT)], 2)
            } else {
                format!("E.Stop {{ at: {} }}", self.give(INT, 2))
            };
            self.ways = Ways::dead();
            return Some(format!("fail {error};\n"));
        }
        if self.loops.is_empty() || self.one_in(3) {
            return Some(self.leave());
        }
        // A variable that was gone before the loop often gets a value just before.
        let gone = self.loops.last().expect("checked").entry.gone.clone();
        let mut out = String::new();
        for i in gone {
            if self.ways.gone.contains(&i) && self.vars[i].can_change && !self.one_in(3) {
                out.push_str(&self.renew(i));
            }
        }
        out.push_str(&self.repair("a value from a round before a `continue`"));
        if !self.ways.dead {
            out.push_str("continue;\n");
            self.ways = Ways::dead();
        }
        Some(out)
    }

    /// Prints all variables that have a value, so each of them must still be right.
    fn leave_function(&mut self) -> String {
        let mut out = String::new();
        for i in 0..self.vars.len() {
            if !self.ways.gone.contains(&i) {
                self.prints = true;
                let show = if self.vars[i].ty == INT { "print" } else { owned_type(self.vars[i].ty).2 };
                out.push_str(&format!("{show}({});\n", self.vars[i].name));
            }
        }
        let value = if self.ret == UNIT { String::new() } else { format!(" {}", self.returned()) };
        self.ways = Ways::dead();
        format!("{out}return{value};\n")
    }

    /// The value of a `return`. The plan has an open question: `return x;` without
    /// `take`. The word is not marked as needed here, so an answer changes only this.
    fn returned(&mut self) -> String {
        // The whole variable can leave, also when a case looks into it.
        let whole = self.locked.iter().copied().find(|i| self.vars[*i].ty == self.ret && self.vars[*i].can_take && !self.ways.gone.contains(i));
        if let (Some(i), true) = (whole, self.one_in(2)) {
            return format!("take {}", self.vars[i].name);
        }
        let value = self.give(self.ret, 2);
        value.strip_prefix(NEEDED).unwrap_or(&value).to_string()
    }

    // ------------------------------------------------------------ functions

    fn function(&mut self, number: usize) -> String {
        let name = format!("f{number}");
        self.vars.clear();
        self.ways = Ways::default();
        self.ret = if self.one_in(4) { UNIT } else { self.any_type() };
        self.can_fail = !self.one_in(3);
        (self.fails, self.prints) = (false, false);
        let mut params = vec!["n: Int".to_string()];
        self.vars.push(Var { name: "n".to_string(), ty: INT, can_take: false, can_change: false });
        for name in ["a", "b", "c"].into_iter().take(1 + self.rng.below(3) as usize) {
            let looks = self.one_in(3);
            let ty = Some(self.any_type()).filter(|ty| *ty != INT).unwrap_or(TEXT);
            params.push(format!("{} {name}: {}", if looks { "read" } else { "take" }, owned_type(ty).0));
            self.vars.push(Var { name: name.to_string(), ty, can_take: !looks, can_change: false });
        }
        let types = self.vars.iter().map(|v| (v.ty, v.ty != INT && !v.can_take)).collect();
        let clauses = if self.one_in(3) { self.clauses() } else { String::new() };
        let mut body: String = (0..2).map(|_| self.declare(0).expect("it always fits")).collect();
        while !self.ways.dead && body.lines().count() < 12 {
            body.push_str(&self.statement(BLOCKS));
        }
        if !self.ways.dead {
            self.near.clear();
            body.push_str(&self.leave_function());
        } else if self.ret != UNIT && !self.ends(&body) {
            body.push_str(&self.leave_function());
        }
        let public = if clauses.is_empty() { "" } else { "pub " };
        let ret = match self.ret {
            UNIT => String::new(),
            INT => " -> Int".to_string(),
            ty => format!(" -> {}", owned_type(ty).0),
        };
        let effects = if self.prints { "  effects Console\n" } else { "" };
        let errors = if self.fails { "  errors E\n" } else { "" };
        self.sigs.push(Sig { name: name.clone(), params: types, ret: self.ret, fails: self.fails, prints: self.prints });
        format!("{public}fn {name}({}){ret}\n{effects}{errors}{clauses}{{\n{body}}}\n", params.join(", "))
    }

    /// Whether the last statement leaves, so that nothing must follow it.
    fn ends(&self, body: &str) -> bool {
        body.lines().last().is_some_and(|l| l.starts_with("return") || l.starts_with("fail"))
    }

    /// Contracts that hold and make texts. Native programs check them, also on each way
    /// out. A `take` parameter is gone in `ensures`.
    fn clauses(&mut self) -> String {
        let looked = self.vars.iter().find(|v| v.ty == TEXT && !v.can_take).map(|v| v.name.clone());
        let mut out = "  requires len(make_text(n)) > 0 && to_text(n) != \"x\"\n".to_string();
        if let Some(name) = looked {
            out.push_str(&format!("  ensures {name} == again({name}) || len(copy({name})) < 0\n"));
        }
        for v in self.vars.iter().filter(|v| v.ty != INT && v.ty != TEXT) {
            let word = if v.can_take { "requires" } else { "ensures" };
            let clause = format!("  {word} {}\n", Writer::part_clause(v.ty, &v.name));
            if v.can_take { out.insert_str(0, &clause) } else { out.push_str(&clause) }
        }
        out.push_str(&match self.ret {
            TEXT => "  ensures len(result) < 0 || again(result) == result\n".to_string(),
            INT => "  ensures to_text(result) == make_text(result)\n".to_string(),
            UNIT => "  ensures eat(to_text(n)) > 0\n".to_string(),
            ty => format!("  ensures {}\n", Writer::part_clause(ty, "result")),
        });
        out
    }

    /// Calls each function with four numbers, and prints the results.
    fn main(&mut self) -> String {
        let mut body = "let t = make_text(1234);\nfor k in 0..4 {\n".to_string();
        for sig in self.sigs.iter().filter(|s| s.name.starts_with('f')) {
            let args: Vec<String> = sig.params.iter().enumerate().map(|(i, p)| match (*p, i % 2) {
                ((INT, _), _) => "k".to_string(),
                ((TEXT, true), 0) => "t".to_string(),
                ((TEXT, true), _) => "make_text(k * 7)".to_string(),
                ((TEXT, _), 0) => "to_text(k)".to_string(),
                ((TEXT, _), _) => "copy(\"abcd\")".to_string(),
                ((ty, _), i) => format!("{}(k + {i})", owned_type(ty).1),
            }).collect();
            let other = match sig.ret {
                TEXT => "make_text(77)".to_string(),
                INT => "-1".to_string(),
                UNIT => "drop_it(make_text(7))".to_string(),
                ty => format!("{}(7)", owned_type(ty).1),
            };
            let catch = if sig.fails { format!(" catch {{ _ => {other}, }}") } else { String::new() };
            let call = format!("{}({}){catch}", sig.name, args.join(", "));
            body.push_str(&match sig.ret {
                UNIT => format!("{call};\n"),
                INT => format!("print({call});\n"),
                ty => format!("{}({call});\n", owned_type(ty).2),
            });
        }
        format!("fn main()\n  effects Console\n{{\n{body}}}\nprint(t);\n}}\n")
    }
}

// ---------------------------------------------------------------- random programs: the tests

/// Programs in one native program. A build costs much more than a run.
const BATCH: usize = 50;

/// A batch needs far less than a second, also with the sanitizers.
const TIME_LIMIT: Duration = Duration::from_secs(30);

/// `None` if the checker refuses the program. `name` says which one it is.
fn accepted(text: &str, name: &str) -> Option<Program> {
    let ast = parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("{name} does not parse: {r:?}\n{text}"));
    let checked = catch_unwind(AssertUnwindSafe(|| check_types(&ast))).unwrap_or_else(|_| panic!("the checker panics for {name}\n{text}"));
    match checked {
        Ok(p) => Some(p),
        Err(reports) => {
            let other = reports.iter().find(|r| !matches!(r.code, "C016" | "C017" | "C018" | "C021"));
            assert!(other.is_none(), "{name} breaks a rule that is not about ownership: {other:?}\n{text}");
            None
        }
    }
}

/// The number in a variable of the environment.
fn setting(name: &str, normal: u64) -> u64 {
    std::env::var(name).map_or(normal, |n| n.parse().unwrap_or_else(|_| panic!("{name} is not a number")))
}

/// `text` with other names for its functions, so that many programs fit into one.
/// Without `all_tools`, which they share.
fn renamed(text: &str, number: usize) -> String {
    let mut own = text.strip_prefix(&all_tools()).expect("each program starts with the tools").to_string();
    for name in ["f0", "f1", "f2", "f3", "main"] {
        own = own.replace(&format!("{name}("), &format!("p{number}_{name}("));
    }
    own
}

/// Output, errors and exit code. The code is `None` after a signal.
type End = (String, String, Option<i32>);

/// Runs a native program. Wrong code can run forever or print without end, so this ends
/// it after some time, or when it prints much more than `expected` bytes. The output
/// goes to files in `dir`, because a full pipe would stop the program.
fn run_limited(exe: &Path, args: &[String], dir: &Path, expected: usize) -> End {
    let (out, err) = (dir.join("out"), dir.join("err"));
    let file = |path: &Path| File::create(path).expect("writable");
    let mut child = Command::new(exe).args(args).stdout(file(&out)).stderr(file(&err)).spawn().expect("the program starts");
    let start = Instant::now();
    let mut stopped = "";
    let status = loop {
        if let Some(status) = child.try_wait().expect("the program is a child") {
            break status;
        }
        let printed = std::fs::metadata(&out).expect("the file exists").len() as usize;
        if start.elapsed() > TIME_LIMIT {
            stopped = "stopped by the test: it runs too long\n";
        } else if printed > expected + 1_000_000 {
            stopped = "stopped by the test: it prints too much\n";
        }
        if !stopped.is_empty() {
            let _ = child.kill();
            break child.wait().expect("the program is a child");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    // Freed memory can hold bytes that are no UTF-8.
    let read = |path: &Path| String::from_utf8_lossy(&std::fs::read(path).expect("readable")).into_owned();
    (read(&out), read(&err) + stopped, status.code())
}

/// The first line of the output that is different, and how the native program ended.
fn difference(got: &End, want: &str) -> String {
    let (native, right): (Vec<&str>, Vec<&str>) = (got.0.lines().collect(), want.lines().collect());
    let line = (0..native.len().max(right.len())).find(|i| native.get(*i) != right.get(*i));
    let output = match line {
        Some(i) => format!("line {} of the output: native code prints {:?}, the interpreter {:?}", i + 1, native.get(i), right.get(i)),
        None => "the output is the same".to_string(),
    };
    format!("{output}\nexit code of the native program: {:?}\n{}", got.2, got.1)
}

/// Writes `BATCH` accepted programs and runs them in both engines. Returns how many
/// programs it wrote for that.
fn random_batch(seed: u64) -> usize {
    let mut rng = Rng::new(seed);
    let (mut texts, mut outputs, mut written) = (vec![], vec![], 0);
    while texts.len() < BATCH {
        written += 1;
        assert!(written < 100 * BATCH, "only {} of {written} programs are accepted", texts.len());
        let text = random_program(&mut rng, &FORMS);
        let name = format!("seed {seed}, written program {written}");
        let Some(p) = accepted(&text, &name) else { continue };
        let src = Source::new("t.vet", &text);
        let run = || expected(&strip(&p), &src, index_of(&p, "main"), vec![], 300_000);
        let end = catch_unwind(AssertUnwindSafe(run)).unwrap_or_else(|_| panic!("the interpreter panics for {name}\n{text}"));
        // Calls inside loops inside calls can take too many steps.
        let Some((out, err, status)) = end else { continue };
        assert_eq!((err.as_str(), status), ("", 0), "{name} ends with a bug, so nothing shows its other mistakes\n{text}");
        texts.push(text);
        outputs.push(out);
    }
    let all: String = texts.iter().enumerate().map(|(i, t)| renamed(t, i)).collect();
    let src = Source::new("t.vet", &format!("{}{all}fn main() {{\n}}\n", all_tools()));
    let names: Vec<String> = (0..BATCH).map(|i| format!("p{i}_main")).collect();
    let dir = folder(&format!("random-{seed}"));
    let exe = dir.join("t");
    // `-O3` takes most of the time. A wrong free shows without it, and a few batches are
    // enough for the mistakes that show only in optimized code.
    let speed = if seed % 5 == 0 { "" } else { "-O0" };
    build_cases(&src, &names, &(0..BATCH).collect::<Vec<_>>(), &exe, speed).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
    let is_good = |got: &End, want: &str| got.0 == want && got.1.is_empty() && got.2 == Some(0);
    let want: String = outputs.iter().enumerate().map(|(i, out)| format!("{i}\n{out}")).collect();
    let got = run_limited(&exe, &[], &dir, want.len());
    if !is_good(&got, &want) {
        for (i, out) in outputs.iter().enumerate() {
            let got = run_limited(&exe, &[i.to_string()], &dir, out.len());
            assert!(is_good(&got, out), "seed {seed}, program {i} of the batch: the engines differ\n{}\n{}", difference(&got, out), texts[i]);
        }
        panic!("seed {seed}: the programs are right alone, but not together\n{}", difference(&got, &want));
    }
    let _ = std::fs::remove_dir_all(dir);
    written
}

/// The checker must refuse each program that breaks a rule, and what it accepts must
/// neither lose nor reuse memory. `VET_ROUNDS` sets how many batches of 50 programs run,
/// and `VET_SEED` where they start. Long runs by hand use both, and the sanitizers:
///
///   VET_SEED=1000 VET_ROUNDS=40 VET_CFLAGS=".." cargo test --test ownership random_programs
#[test]
fn random_programs_agree_and_free_everything() {
    let start = setting("VET_SEED", 0);
    let seeds: Vec<u64> = (start..start + setting("VET_ROUNDS", 10)).collect();
    let written = AtomicUsize::new(0);
    for_all(&seeds, |seed| {
        let _core = Core::take();
        let n = on_big_stack(|| random_batch(*seed)).expect("a thread");
        written.fetch_add(n, Ordering::Relaxed);
    });
    let (ran, written) = (seeds.len() * BATCH, written.into_inner());
    println!("{ran} programs ran, {}% of {written}", 100 * ran / written);
    assert!(5 * ran >= written, "less than 20% are accepted: {ran} of {written}");
}

/// Each word that the writer calls needed must be needed. Also counts the shapes, so a
/// change of the generator cannot lose one without notice.
#[test]
fn wrong_programs_are_refused_for_a_reason() {
    const PROGRAMS: usize = 200;
    const SEED: u64 = 7;
    on_big_stack(|| {
        let mut rng = Rng::new(SEED);
        let mut shapes: BTreeMap<&str, usize> = SHAPES.iter().map(|s| (*s, 0)).collect();
        let (mut found, mut changed, mut tried) = (0, 0, 0);
        while found < PROGRAMS {
            tried += 1;
            assert!(tried < 100 * PROGRAMS, "only {found} of {tried} programs are accepted");
            let w = written(&mut rng, &FORMS);
            if accepted(&w.text, &format!("seed {SEED}, written program {tried}")).is_none() {
                continue;
            }
            found += 1;
            for shape in &w.shapes {
                *shapes.get_mut(shape).expect("a shape of the list") += 1;
            }
            for (range, rest) in &w.needed {
                let mut text = w.text.clone();
                text.replace_range(range.clone(), rest);
                let ast = parse(&Source::new("t.vet", &text)).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{text}"));
                let reports = check_types(&ast).err().unwrap_or_default();
                let near = &w.text[range.start - 20..range.end + 20];
                assert!(reports.iter().any(|r| matches!(r.code, "C016" | "C021")), "accepted without the word in `{near}`: {reports:?}\n{}", w.text);
                changed += 1;
            }
        }
        println!("{changed} changed programs are refused. Of {PROGRAMS} programs have: {shapes:#?}");
        for (shape, count) in shapes {
            assert!(20 * count >= PROGRAMS, "only {count} of {PROGRAMS} programs have {shape}");
        }
    })
    .expect("a thread");
}
