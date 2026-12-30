// Compile errors of ownership: who owns a value, when it is gone, who can change it, and
// which words a program needs (C016, C017, C018, the part of C021 that needs types, and
// C003, C009 and C012 for `edit`). The mistakes with lists, also those with the form of
// another language. And random programs, which find a rule that is missing and memory that
// is freed wrongly.
// `docs/plan-ownership.md` has the rules (O1 to O13) and the names of the test rows.
//
// Calls `vet::types::check_types`, and `tests/common` for the random programs, which run
// in both engines. The chosen programs that are right are in `tests/lists.rs`.
//
// - `HELPERS` stands after each program with a mistake, so line 1 is the first line of
//   the test.
// - `written` writes programs. To add forms, write a `Group` and add it to `GROUPS` and
//   `FORMS`. If a form can hide a mistake, add its shape to `SHAPES`. A form that breaks a
//   rule in each program goes into `Writer::broken`, so the loss of the rule shows also
//   where no output changes. A new type also needs a row in `owned_type`, a choice in
//   `any_type`, a contract in `part_clause`, and its parts in `PARTS`.
// - Each list in a random program has at least two elements at each point, so that 0, 1
//   and `place(n)` are always right indexes. A new form or tool must keep that.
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
use vet::typed::{Func, Hold, Program, TyId, BOOL, FLOAT, INT, TEXT, UNIT};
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
  return t;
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
    let src = Source::new("t.vet", &text);
    let ast = parse(&src).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{text}"));
    // With the texts that a user sees.
    check_types(&ast).err().unwrap_or_default().into_iter().map(|r| with_lines(r, &src)).collect()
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
}

/// Row F4. Nothing can use the variable after a `return`, so the word would say nothing.
#[test]
fn return_needs_no_take() {
    let program = |before: &str, value: &str| format!("fn f(take t: Text, ok: Bool) -> Text {{\n  {before}\n  return {value};\n}}\n");
    ok(&program("", "t"));
    ok(&program("", "copy(t)"));
    ok(&program("let u = take t;", "u"));
    ok(&program("for c in t {\n    return t;\n  }", "\"\""));
    ok(&program("if ok {\n    return t;\n  }", "t"));
    one(&program("", "take t"), "C021", 3, "`return` gives `t` away, so it needs no `take`", "remove `take`");
    one(&program("let u = take t;", "t"), "C017", 3, "`t` was taken on line 2", "write `copy(t)` on line 2");
    // Only the whole value of the `return`.
    one(&program("", "match ok { true => t, false => \"\" }"), "C016", 3, NOT_COPIED, TAKE_OR_COPY);
    ok(&program("", "match ok { true => take t, false => \"\" }"));
    // The caller has the variable back after an `edit`, so it cannot leave.
    one("fn f(edit t: Text) -> Text {\n  return t;\n}\n", "C016", 2, NOT_COPIED, "write `copy(t)`");
    // In both engines the names that look into the value are never read again.
    ok(&typed("  return 1;\n}\nfn g(take s: State) -> State {\n  match s {\n    State.Named { name } => {\n      if len(name) > 3 {\n        return s;\n      }\n    }\n    _ => {\n    }\n  }\n  match take s {\n    State.Both { name } => {\n      return State.Named { name: take name };\n    }\n    _ => {\n    }\n  }\n  return State.Empty;"));
    ok(&typed("  return 1;\n}\nfn g(take s: State) -> Text {\n  match take s {\n    State.Named { name } => {\n      return name;\n    }\n    _ => {\n    }\n  }\n  return \"\";"));
    one(&typed("  return 1;\n}\nfn g(take s: State) -> Text {\n  match s {\n    State.Named { name } => {\n      return name;\n    }\n    _ => {\n    }\n  }\n  return \"\";"), "C016", 7, &is_owned("name"), "write `copy(name)`");
}

/// `take` cannot work there, so the fix names only `copy`.
#[test]
fn borrowed_values_can_only_be_copied() {
    one("fn f(read t: Text) -> Text {\n  return t;\n}\n", "C016", 2, NOT_COPIED, "write `copy(t)`");
    one("fn f(take t: Text) -> Int\n  requires eat(t) > 0\n{\n  return eat(take t);\n}\n", "C016", 2, NOT_COPIED, "write `copy(t)`");
    one("fn f() -> Text\n  ensures eat(result) > 0\n{\n  return \"a\";\n}\n", "C016", 2, "`result` is owned, so it is not copied here", "write `copy(result)`");
    ok("fn f(take t: Text) -> Text\n  requires eat(copy(t)) > 0\n  ensures eat(copy(result)) > 0\n{\n  return t;\n}\n");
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
    ok("fn f(read t: Text) -> Int\n  ensures len(t) == result\n{\n  return len(t);\n}\n");
}

/// The fix of each report is text to write instead of what the report points at, so here it
/// is also written.
#[test]
fn take_parameter_in_ensures_names_old() {
    let program = |clause: &str| format!("fn f(take t: Text, take u: User, take xs: List<Text>) -> Int\n  {clause}\n{{\n  return eat(take t);\n}}\n{TYPES}");
    let gone = |name: &str| format!("`{name}` is gone when `ensures` is checked, because the function takes it");
    let cases = [
        ("len(t) > 0", "t", "old(len(t))", "old(len(t)) > 0"),
        ("len(t) == result", "t", "old(len(t))", "old(len(t)) == result"),
        ("t == \"a\"", "t", "old(copy(t))", "old(copy(t)) == \"a\""),
        ("copy(t) == \"a\"", "t", "old(copy(t))", "old(copy(t)) == \"a\""),
        ("show(t) > result", "t", "old(copy(t))", "show(old(copy(t))) > result"),
        ("t[0..result] == \"a\"", "t", "old(copy(t))", "old(copy(t))[0..result] == \"a\""),
        ("result > 0\n  ensures len(t) > 0", "t", "old(len(t))", "result > 0\n  ensures old(len(t)) > 0"),
        ("u.age > result", "u", "old(u.age)", "old(u.age) > result"),
        ("len(u.name) > result", "u", "old(len(u.name))", "old(len(u.name)) > result"),
        ("len(xs[result]) > 0", "xs", "old(copy(xs))", "len(old(copy(xs))[result]) > 0"),
        ("len(xs[old(len(xs)) - 1]) > 0", "xs", "old(copy(xs))", "len(old(copy(xs))[old(len(xs)) - 1]) > 0"),
    ];
    for (wrong, name, fix, right) in cases {
        let line = 2 + wrong.matches('\n').count() as u32;
        one(&program(&format!("ensures {wrong}")), "C017", line, &gone(name), &format!("write `{fix}`"));
        ok(&program(&format!("ensures {right}")));
    }
}

// ---------------------------------------------------------------- old

/// A function with `edit t`, `edit xs`, `read u`, `n` and a result. The clause is on line 2.
fn with_old(clause: &str) -> String {
    format!("fn f(edit t: Text, edit xs: List<Int>, read u: User, n: Int) -> Int\n  {clause}\n{{\n  return n;\n}}\n{TYPES}")
}

#[test]
fn old_outside_ensures() {
    let message = "`old` is only known in `ensures`";
    let same = "remove the word `old`: `requires` is checked at the start, so each value is the old one";
    one(&with_old("requires old(n) > 0"), "C002", 2, message, same);
    one(&with_old("requires len(t) > 0 && old(len(t)) > 1"), "C002", 2, message, same);
    one(&with_old("example f(edit \"a\", edit list [1], make_user(), old(n)) == 1"), "C002", 2, message, "write a value, because an example chooses its own inputs");
    let kept = "store the value in a `let` before it changes, and use that name here";
    one("fn f(edit t: Text) -> Int {\n  t = \"\";\n  return old(len(t));\n}\n", "C002", 3, message, kept);
    // A mistake inside has its own report.
    let r = check("fn f() -> Int {\n  return old(nope);\n}\n");
    assert_eq!(r.iter().map(|r| r.message.as_str()).collect::<Vec<_>>(), [message, "unknown name `nope`"], "{r:#?}");
    // The name of a value is no contract.
    one(&body("  let old = take t;\n  return old(n);"), "C003", 3, "`old` is not a function", "");
    let named = |name: &str| with_old(&format!("ensures match xs[0] == 1 {{ true => true, false => match (Option.Some {{ value: 1 }}) {{ Option.Some {{ value: {name} }} => {name} == old(n), Option.None => false }} }}"));
    one(&named("old"), "C003", 2, "`old` is not a function", "rename the variable `old`, because `old(..)` is the value from before the body");
    ok(&named("other"));
    // The calls keep the old name otherwise.
    let function = "fn old(n: Int) -> Int {\n  return n;\n}\nfn f() -> Int {\n  return old(1);\n}\n";
    one(function, "C010", 1, "`old` is reserved for contracts, so a function cannot have this name", "choose another name, and use it in each call too");
}

#[test]
fn old_of_an_owned_path_needs_copy() {
    for (path, line) in [("t", "=="), ("u.name", "=="), ("t[0..1]", "==")] {
        one(&with_old(&format!("ensures old({path}) {line} \"a\"")), "C016", 2, &is_owned(path), &format!("write `old(copy({path}))`"));
        ok(&with_old(&format!("ensures old(copy({path})) {line} \"a\"")));
    }
    one(&with_old("ensures old(xs) == xs"), "C016", 2, &is_owned("xs"), "write `old(copy(xs))`");
    // A part inside is no operand of `old`.
    let part = "ensures old(match u.name { \"a\" => t, _ => \"b\" }) == \"a\"";
    one(&with_old(part), "C016", 2, &is_owned("t"), "write `copy(t)`");
    ok(&with_old("ensures old(match u.name { \"a\" => copy(t), _ => \"b\" }) == \"a\""));
    // Made values and plain ones need nothing.
    ok(&with_old("ensures old(to_text(n)) == t && old(n) == n && old(xs[0] + 1) == xs[0] && old(u.age) == u.age && old(t == u.name)"));
    let array = "fn f(edit a: [Int; 3], take b: [Text; 2])\n  ensures old(a) == a && old(b[1] == \"\") && old(a)[0] == 1\n{\n}\n";
    ok(array);
    one("fn f(edit a: [Int; 3])\n  ensures old(a[0..2]) == a[0..2]\n{\n}\n", "C016", 2, &is_owned("a[0..2]"), "write `old(copy(a[0..2]))`");
    // `T` can be owned.
    let generic = |old: &str| format!("fn f<T>(edit a: T, take b: T)\n  ensures looks({old})\n{{\n}}\nfn looks<T>(read a: T) -> Bool {{\n  return true;\n}}\n");
    let message = "`b` has the type `T`, which can be an owned type, so it is not copied here";
    one(&generic("old(b)"), "C016", 2, message, "write `old(copy(b))`");
    one(&generic("b"), "C017", 2, "`b` is gone when `ensures` is checked, because the function takes it", "write `old(copy(b))`");
    ok(&generic("old(copy(b))"));
}

#[test]
fn old_cannot_use_result_or_a_pattern_name() {
    let only = "use only parameters inside `old(..)`";
    one(&with_old("ensures old(result) == 1"), "C002", 2, "`old(..)` is calculated before the body, so it cannot use `result`", only);
    one(&with_old("ensures old(xs[result] + 1) == 1"), "C002", 2, "`old(..)` is calculated before the body, so it cannot use `result`", only);
    let named = |inside: &str| with_old(&format!("ensures match (Option.Some {{ value: n }}) {{ Option.Some {{ value }} => {inside}, Option.None => false }}"));
    one(&named("old(value) == 1"), "C002", 2, "`old(..)` is calculated before the body, so it cannot use `value` of a pattern around it", only);
    ok(&named("old(n) == value"));
    // A name of a pattern inside is fine, and so is `result` next to `old`.
    ok(&with_old("ensures old(match (Option.Some { value: n }) { Option.Some { value } => value, Option.None => 0 }) == result"));
    let nested = "`old` cannot stand inside another `old`";
    one(&with_old("ensures old(old(n)) == 1"), "C002", 2, nested, "remove the inner `old`");
    one(&with_old("ensures old(n + old(len(t))) == 1"), "C002", 2, nested, "remove the inner `old`");
}

#[test]
fn old_takes_one_value() {
    one(&with_old("ensures old() == 1"), "C003", 2, "`old` takes 1 argument, found 0", "write `old(value)`");
    one(&with_old("ensures old(n, n) == 1"), "C003", 2, "`old` takes 1 argument, found 2", "write `old(value)`");
    one(&with_old("ensures old(n) == \"a\""), "C003", 2, "`==` needs the same type on both sides, found `Int` and `Text`", "write `'a'` if `old(n)` is the number of a character");
    // A mistake inside is one mistake, also when the type around it is known.
    one(&with_old("ensures old(len(nope)) == 1"), "C002", 2, "unknown name `nope`", "");
    one(&with_old("ensures old(print(n)) == 1"), "C012", 2, "a contract cannot call `print`, because it has the effect `Console`", "");
    one(&with_old("ensures old(edit n) == 1"), "C012", 2, "a contract cannot change a value", "");
    one(&with_old("ensures old(match (Option.Some { value: n }) { Option.Some { value } => value }) == 1"), "C004", 2, "this `match` misses `Option.None`", "add `Option.None => ..`, or `_ => ..` for all other cases");
    // Forms of other languages.
    let form = "the value from before the body is `old(..)`, with the value between the parentheses";
    one(&with_old("ensures before(n) == 1"), "C002", 2, "unknown function `before`", form);
    one(&with_old("ensures old.n == 1"), "C002", 2, "unknown name `old`", form);
    one(&with_old("requires before(n) == 1"), "C002", 2, "unknown function `before`", "");
    // The word is free for names of values.
    ok("fn f(n: Int) -> Int {\n  let old = n;\n  return old;\n}\n");
    for text in ["fn old(n: Int) -> Int {\n  return n;\n}\nfn f(n: Int) -> Int\n  ensures old(n) == 1\n{\n  return old(n);\n}\n", "fn f(old: Int) -> Int\n  ensures old(old) == 1\n{\n  return old;\n}\n"] {
        let r = check(text);
        assert_eq!((r.len(), r[0].code), (1, "C010"), "{r:#?}");
    }
}

#[test]
fn parameters_cannot_change() {
    one("fn f(take t: Text) {\n  t = \"a\";\n}\n", "C009", 2, "`t` is a parameter, so it cannot change", "write `var new_t = take t;`");
    one("fn f(read t: Text) {\n  t = \"a\";\n}\n", "C009", 2, "`t` is a parameter, so it cannot change", "declare `edit t: Text` to change it for the caller, or copy it first: `var new_t = copy(t);`");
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
            one(&program(place), "C016", 2, &is_owned(place), &format!("write `take {place}` to give it away, or `copy({place})`"));
            ok(&program(&format!("take {place}")));
            ok(&program(&format!("copy({place})")));
        }
        ok(&program("make()"));
    }
    one(&typed("  let x = l.state;\n  return 1;"), "C016", 2, &is_owned("l.state"), "write `take l.state` to give it away, or `copy(l.state)`");
    // The caller has an `edit` parameter back after the call, so a field cannot leave.
    one(&with_edits("fn f(edit l: Load) -> Text {\n  return l.note;\n}\n"), "C016", 2, &is_owned("l.note"), "write `copy(l.note)`");
    // In a contract nothing can be given away.
    one(&format!("fn f(take u: User) -> Int\n  requires eat(u.name) > 0\n{{\n  return eat_user(take u);\n}}\n{TYPES}"), "C016", 2, &is_owned("u.name"), "write `copy(u.name)`");
    // An element cannot be taken, and so no field of one.
    one(&edits("  let x = users[0].name;"), "C016", 3, &is_owned("users[0].name"), "write `copy(users[0].name)`");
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

/// Rows H7b and N4, and the other ways to take a field and to give it a value again.
#[test]
fn one_field_can_be_taken() {
    ok(&typed("  let old = take u.name;\n  u.name = \"\";\n  return u.age + eat_user(take u);"));
    ok(&typed("  l = Load { state: take l.state, note: \"\", sizes: l.sizes };\n  return eat_load(take l);"));
    ok(&typed("  l.note = take u.name;\n  u.name = take l.note;\n  l.note = same(take u.name);\n  l.note = take l.note;\n  return len(l.note) + u.age;"));
    // The other fields stay, also plain ones, and the whole gets a value again too.
    ok(&typed("  let old = take l.state;\n  l.note = same(take l.note);\n  l.sizes[0] = l.sizes[1] + len(l.note);\n  append(edit l.note, \"a\");\n  u.age = 3;\n  l = make_load();\n  return eat_state(take l.state) + eat(take l.note);"));
    ok(&typed("  match take l.state {\n    State.Named { name } => {\n      l.state = State.Named { name: take name };\n    }\n    _ => {\n      l.state = State.Empty;\n    }\n  }\n  return eat_load(take l);"));
    ok(&typed("  let x = match take l.state { State.Named { name } => take name, _ => take l.note };\n  return len(x) + l.sizes[0];"));
    ok(&typed("  while eat(take l.note) > 0 {\n    if ok {\n      return 0;\n    }\n    l.note = \"\";\n  }\n  l.note = \"\";\n  return eat_load(take l);"));
    ok(&typed("  if ok && eat(take u.name) > 0 {\n    u.name = \"\";\n  }\n  return u.age;"));
    ok(&typed("  let x = risky(n) catch { E.A => take u.name, _ => take l.note };\n  return len(x);"));
    ok(&format!("fn f(take l: Load) -> Text {{\n  match l.state {{\n    State.Named {{ name }} => {{\n      if len(name) > 1 {{\n        return take l.note;\n      }}\n    }}\n    _ => {{\n    }}\n  }}\n  return take l.note;\n}}\n{TYPES}"));
    // A plain field needs no word, and a look needs none either.
    one(&typed("  let x = take u.age;\n  return 1;"), "C021", 2, "`u.age` is plain, so it is copied", "remove `take`");
    // The path stays whole in each message.
    let gone = "`l.state` was taken on line 2";
    let fix = "write `copy(l.state)` on line 2, or give `l.state` a new value first";
    for use_it in ["let x = copy(l.state);", "let x = take l.state;", "match l.state { _ => { } }", "let x = l.state;", "let x = l.state == s;"] {
        one(&typed(&format!("  let old = take l.state;\n  {use_it}\n  return 1;")), "C017", 3, gone, fix);
    }
    one(&typed("  l.note = \"\";\n  for i in 0..n {\n    let x = eat(take l.note);\n  }\n  return 1;"), "C017", 4, "`l.note` may be gone: an earlier round of this loop takes it on line 4", "write `copy(l.note)` on line 4, or give `l.note` a new value first");
    ok(&typed("  for i in 0..n {\n    let x = eat(take l.note);\n    l.note = \"\";\n  }\n  return 1;"));
    // A parameter can give a field away, but it cannot get a new one.
    ok(&format!("fn f(take l: Load) -> Text {{\n  let x = take l.state;\n  return take l.note;\n}}\n{TYPES}"));
    one(&format!("fn f(take l: Load) -> Int {{\n  let x = take l.note;\n  return len(l.note);\n}}\n{TYPES}"), "C017", 3, "`l.note` was taken on line 2", "write `copy(l.note)` on line 2");
}

/// O3: after `take l.state`, only the other fields can be used.
#[test]
fn a_whole_struct_needs_all_fields() {
    let partly = "`l` is not whole: `l.state` was taken on line 2";
    let fix = "write `copy(l.state)` on line 2, or give `l.state` a new value first";
    for use_it in ["let x = take l;", "let x = copy(l);", "let x = eat_load(take l);", "let x = l == make_load();", "let x = [take l];"] {
        one(&typed(&format!("  let old = take l.state;\n  {use_it}\n  return 1;")), "C017", 3, partly, fix);
        ok(&typed(&format!("  let old = take l.state;\n  l.state = State.Empty;\n  {use_it}\n  return 1;")));
        ok(&typed(&format!("  let old = take l.state;\n  l = make_load();\n  {use_it}\n  return 1;")));
    }
    one(&edits("  let old = take l.state;\n  let x = change_load(edit l);"), "C017", 4, "`l` is not whole: `l.state` was taken on line 3", "write `copy(l.state)` on line 3, or give `l.state` a new value first");
    // On one way only.
    one(&typed("  if ok { let old = take l.state; }\n  return eat_load(take l);"), "C017", 3, partly, fix);
    // Two levels.
    let nest = |text: &str| typed(&format!("  var h = House {{ first: make_user(), load: make_load() }};\n{text}\n  return 1;")) + "struct House { first: User, load: Load }\nfn eat_house(take h: House) {\n}\n";
    ok(&nest("  let a1 = take h.load.note;\n  let a2 = take h.first; let a3 = take h.load.state;\n  h.load = make_load(); h.first = make_user(); eat_house(take h);"));
    ok(&nest("  let a1 = take h.load.note; h.load.note = \"\"; let a2 = take h.load; let y = h.first.age;"));
    one(&nest("  let a1 = take h.load.note;\n  let a2 = take h.load;"), "C017", 4, "`h.load` is not whole: `h.load.note` was taken on line 3", "write `copy(h.load.note)` on line 3, or give `h.load.note` a new value first");
    let below = ("`h.load` was taken on line 3", "write `copy(h.load)` on line 3, or give `h.load` a new value first");
    one(&nest("  let a1 = take h.load;\n  h.load.note = \"\";"), "C017", 4, below.0, below.1);
    one(&nest("  let a1 = take h.load;\n  h.load.sizes[0] = 1;"), "C017", 4, below.0, below.1);
    one(&nest("  let a1 = take h.load;\n  let y = h.load.sizes[0];"), "C017", 4, below.0, below.1);
    // One way takes a field of what the other way takes.
    one(&nest("  if ok { let a1 = take h.load; } else { let a2 = take h.load.note; }\n  h.load.note = \"\";"), "C017", 4, below.0, below.1);
    // The value of an assignment takes what is around its target.
    one(&nest("  let y = 1;\n  h.load.note = to_text(eat_load(take h.load));"), "C017", 4, "`h.load` was taken on line 4", "write `copy(h.load)` on line 4, or give `h.load` a new value first");
}

/// Only a whole variable leaves without `take`, so a value inside an `Option` needs it.
#[test]
fn take_goes_into_an_option() {
    let program = |body: &str| format!("fn f(take t: Text, take l: Load) -> Option<Text> {{\n{body}\n}}\nfn g(take l: Load, take o: Option<Load>) -> Option<Load> {{\n  let x = take l.note;\n  return Option.Some {{ value: take l }};\n}}\n{TYPES}");
    let only = |body: &str| program(body).replace("  let x = take l.note;\n", "");
    one(&only("  return Option.Some { value: t };"), "C016", 2, NOT_COPIED, TAKE_OR_COPY);
    ok(&only("  return Option.Some { value: take t };"));
    ok(&only("  let some = Option.Some { value: take l.note }; return some;"));
    one(&program("  return Option.None;"), "C017", 6, "`l` is not whole: `l.note` was taken on line 5", "write `copy(l.note)` on line 5");
    // A case that only looks cannot give a field away.
    let case = |on: &str, word: &str| format!("fn f(take o: Option<Load>) -> Text {{\n  return match {on} {{ Option.Some {{ value }} => {word}, Option.None => \"\" }};\n}}\n{TYPES}");
    ok(&case("take o", "take value.note"));
    ok(&case("o", "copy(value.note)"));
    one(&case("o", "take value.note"), "C021", 2, "`value` looks into another value, so it cannot be given away", "write `copy(value.note)`, or `match take o` on line 2 if nothing uses `o` after it");
}

/// Before the loop only a field is gone. A round that ends without the whole value leaves
/// less than that, so the next round has nothing that its assignment could complete.
#[test]
fn a_round_that_takes_the_whole_leaves_no_field() {
    let program = |renew: &str| typed(&format!("  let q = take l.note;\n  for i in 0..3 {{\n    l.note = to_text(i);\n    let x = eat_load(take l);{renew}\n  }}\n  return 1;"));
    one(&program(""), "C017", 5, "`l` may be gone: an earlier round of this loop takes it on line 5", "write `copy(l)` on line 5, or give `l` a new value first");
    ok(&program("\n    l = make_load();"));
}

/// O8 with a field that leaves.
#[test]
fn a_taken_field_overlaps() {
    one(&typed("  return mix(u.name, eat(take u.name));"), "C018", 2, "`take u.name` and `u.name` overlap in this call", "write `eat(copy(u.name))`");
    ok(&typed("  return mix(u.name, eat(copy(u.name)));"));
    one(&edits("  let x = pair_up(l, eat(take l.note));").replace("pair_up", "mix_load").replace("fn bump(", "fn mix_load(read l: Load, n: Int) -> Int {\n  return n;\n}\nfn bump("), "C018", 3, "`take l.note` and `l` overlap in this call", "write `eat(copy(l.note))`");
    // A call of a built-in function is a nested call too, so the fix has only that one.
    one(&typed("  return mix(u.name, len(match ok { true => take u.name, false => \"\" }));"), "C018", 2, "`take u.name` and `u.name` overlap in this call", "write `len(match ok { true => copy(u.name), false => \"\" })`");
    ok(&typed("  return mix(u.name, len(match ok { true => copy(u.name), false => \"\" }));"));
    one(&edits("  grow(edit l.note, same(take l.note));"), "C018", 3, "`take l.note` and `edit l.note` overlap in this call", "write `same(copy(l.note))`");
    ok(&edits("  grow(edit l.note, same(take u.name)); let x = mix(l.note, eat_state(take l.state)) + l.sizes[eat_user(make_user())];"));
    one(&case("l.state", "Named { name }", "let x = take l.state;"), "C018", 4, "`l.state` cannot change while the `match` on line 2 reads it", "write `copy(l.state)`");
    ok(&case("l.state", "Named { name }", "let x = take l.note;"));
}

/// The parser refuses `take` of an element.
#[test]
fn a_field_of_another_owner_cannot_be_taken() {
    one(&format!("fn f(read u: User) -> Text {{\n  return take u.name;\n}}\n{TYPES}"), "C021", 2, "`u` belongs to the caller", "write `copy(u.name)`, or declare the parameter with `take`");
    let inner = "enum Deep {\n  Some { user: User },\n  None,\n}\n";
    let deep = |word: &str| format!("{inner}fn f(take d: Deep) -> Text {{\n  match {word}d {{\n    Deep.Some {{ user }} => {{\n      return take user.name;\n    }}\n    _ => {{\n    }}\n  }}\n  return \"\";\n}}\n{TYPES}");
    ok(&deep("take "));
    one(&deep(""), "C021", 8, "`user` looks into another value, so it cannot be given away", "write `copy(user.name)`, or `match take d` on line 6 if nothing uses `d` after it");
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
    let fix = "keep the values in a list and store an `Int` index here";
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
    one(&format!("fn f(take u: User) -> Int\n  ensures u.age > 0\n{{\n  return 1;\n}}\n{TYPES}"), "C017", 2, "`u` is gone when `ensures` is checked, because the function takes it", "write `old(u.age)`");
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
        // The next test has the `match` that owns.
        let more = if ["s", "l.state"].contains(&on) { format!(", or `match take {on}` on line 2 if nothing uses `{on}` after it") } else { String::new() };
        let fix = &format!("write `copy(name)`{more}");
        for pattern in ["Named { name }", "Both { name, size }"] {
            one(&case(on, pattern, "let x = eat(take name);"), "C021", 4, message, fix);
            one(&case(on, pattern, "let x = name;"), "C016", 4, &is_owned("name"), "write `copy(name)`");
            one(&value_case(on, pattern, "eat(take name)"), "C021", 2, message, fix);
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
    // A field can be taken too, but an element cannot.
    let part = "`l.state` cannot change while the `match` on line 2 reads it";
    let both = "write `match copy(l.state)`, or `match take l.state` if nothing uses `l.state` after it";
    one(&case("l.state", "Named { name }", "l.state = State.Empty;"), "C018", 4, part, both);
    let whole = "`l` cannot change while the `match` on line 2 reads `l.state`";
    one(&case("l.state", "Named { name }", "l = make_load();"), "C018", 4, whole, both);
    for on in ["take l.state", "copy(l.state)"] {
        ok(&case(on, "Named { name }", "l.state = State.Empty;"));
        ok(&case(on, "Named { name }", "l = make_load();"));
    }
    // The new value uses `l`, so after a `take` it could miss a part.
    one(&case("l.state", "Named { name }", "l.state = State.Named { name: copy(l.note) };"), "C018", 4, part, "write `match copy(l.state)`");
    one(&with_edits("fn f(edit l: Load) {\n  match l.state {\n    State.Named { name } => {\n      l.state = State.Empty;\n    }\n    _ => {\n    }\n  }\n}\n"), "C018", 4, part, "write `match copy(l.state)`");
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
        typed(&format!("  match {on} {{\n    State.Named {{ name }} => {{\n      {named}\n    }}\n    _ => {{\n      {rest}\n    }}\n  }}\n  return eat_state(take s);\n}}\nfn next(take s: State, n: Int) -> State {{\n  return s;"))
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
    one(&program("let x = take outer;"), "C021", 11, "`outer` looks into another value, so it cannot be given away", "write `copy(outer)`, or `match take w` on line 7 if nothing uses `w` after it");
    // `outer` itself cannot be taken, so the inner `match` cannot take it.
    one(&program("let x = take name;"), "C021", 11, "`name` looks into another value, so it cannot be given away", "write `copy(name)`");
}

/// The second fix of a `take` in a case of a variable that the function owns.
#[test]
fn a_case_can_own_the_value_of_a_variable() {
    let program = |hold: &str, on: &str| format!("fn f({hold} o: Option<Text>) -> Text {{\n  return match {on} {{\n    Option.Some {{ value }} => take value,\n    Option.None => \"\",\n  }};\n}}\n");
    let message = "`value` looks into another value, so it cannot be given away";
    one(&program("take", "o"), "C021", 3, message, "write `copy(value)`, or `match take o` on line 2 if nothing uses `o` after it");
    ok(&program("take", "take o"));
    for hold in ["read", "edit"] {
        one(&program(hold, "o"), "C021", 3, message, "write `copy(value)`");
    }
}

/// The rules follow the new name of a field, and the reports and fixes write it.
#[test]
fn a_field_with_another_name_keeps_its_rules() {
    let looks = "`x` looks into another value, so it cannot be given away";
    let both = "Both { size: n1, name: x }";
    one(&case("s", both, "let y = eat(take x);"), "C021", 4, looks, "write `copy(x)`, or `match take s` on line 2 if nothing uses `s` after it");
    ok(&case("s", both, "let y = eat(copy(x)) + n1;"));
    ok(&case("take s", both, "let y = eat(take x) + n1;"));
    one(&case("s", both, "let y = x;"), "C016", 4, &is_owned("x"), "write `copy(x)`");
    one(&case("take s", both, "let y = x;"), "C016", 4, &is_owned("x"), "write `take x` to give it away, or `copy(x)`");
    ok(&case("take s", both, "let y = take x;"));
    one(&case("take s", both, "let y = take x; let z = len(x);"), "C017", 4, "`x` was taken on line 4", "write `copy(x)` on line 4");
    one(&case("s", both, "s = State.Empty; let y = len(x);"), "C018", 4, "`s` cannot change while the `match` on line 2 reads it", "write `match copy(s)`, or `match take s` if nothing uses `s` after it");
    // Plain names look at nothing.
    ok(&case("s", "Both { size: x }", "s = State.Sized { size: x };"));
    // A case that owns a part of its value, and a `match` inside it.
    let nested = |inner: &str| format!("fn f(take o: Option<Option<Text>>) -> Text {{\n  return match take o {{\n    Option.Some {{ value }} => match {inner}value {{ Option.Some {{ value: x }} => take x, _ => \"\" }},\n    _ => \"\",\n  }};\n}}\n");
    ok(&nested("take "));
    one(&nested(""), "C021", 3, looks, "write `copy(x)`, or `match take value` on line 3 if nothing uses `value` after it");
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
    ok(&format!("fn f(take s: State) -> State {{\n  match s {{\n    State.Named {{ name }} => {{\n      if len(name) > 3 {{\n        return s;\n      }}\n    }}\n    _ => {{\n    }}\n  }}\n  return State.Empty;\n}}\n{TYPES}"));
    let message = "`s` cannot change while the `match` on line 2 reads it";
    one(&case("s", "Named { name }", "return eat_state(take s);"), "C018", 4, message, "write `eat_state(copy(s))`");
}

#[test]
fn fail_follows_return() {
    let program = |word: &str| format!("fn f(take problem: Bad) -> Int\n  errors Bad\n{{\n  fail {word};\n}}\n{TYPES}");
    one(&program("take problem"), "C021", 4, "`fail` gives `problem` away, so it needs no `take`", "remove `take`");
    ok(&program("problem"));
    ok(&program("copy(problem)"));
    one(&program("problem").replace("take problem", "read problem"), "C016", 4, &is_owned("problem"), "write `copy(problem)`");
    ok(&program("Bad.Named { name: make() }"));
}

// ---------------------------------------------------------------- `edit`

/// Functions that change a value. Stands after the program, with `TYPES`.
const EDITS: &str = "\
fn bump(edit n: Int) -> Int {
  n = n + 1;
  return n;
}
fn cut(edit t: Text) -> Int {
  let old = len(t);
  t = \"\";
  return old;
}
fn grow(edit t: Text, read more: Text) {
  append(edit t, more);
}
fn two(edit a: Int, edit b: Int) {
  a = b;
}
fn pay(edit a: User, edit b: User, n: Int) {
  a.age = b.age - n;
}
fn change(edit xs: [Int; 3]) -> Int {
  xs[0] = xs[1];
  return xs[2];
}
fn sum(a: [Int; 3], n: Int) -> Int {
  return a[0] + n;
}
fn all(edit xs: [Int; 3], x: Int, n: Int) -> Int {
  xs[0] = x + n;
  return n;
}
fn trim(edit t: Text, n: Int) {
  t = to_text(n);
}
fn next_state(edit s: State) -> Int {
  s = State.Empty;
  return 1;
}
fn cut_names(edit a: [Text; 3]) -> Int {
  a[0] = \"\";
  return 0;
}
fn change_load(edit l: Load) -> Int {
  l.note = \"\";
  return 0;
}
fn add(take t: Text) -> Text
  errors E
{
  if len(t) > 9 {
    fail E.A;
  }
  return t;
}
fn next(n: Int) -> Int
  errors E
{
  if n > 9 {
    fail E.B;
  }
  return n;
}
";

/// `typed` with `var n2`, `var xs: [Int; 3]`, `var users: [User; 2]` and `EDITS`.
fn edits(text: &str) -> String {
    typed(&format!("  var n2 = n; var xs = [n, 2, 3]; var users = [make_user(), make_user()];\n{text}\n  return 1;")) + EDITS
}

/// A program that begins with a function of its own.
fn with_edits(text: &str) -> String {
    format!("{text}{TYPES}{EDITS}")
}

const LET_FIRST: &str = "store the inner result in a `let` first";

#[test]
fn edit_needs_a_var() {
    ok(&edits("  let x = bump(edit n2) + bump(edit xs[1]) + bump(edit u.age) + bump(edit users[n].age) + cut(edit users[0].name) + cut(edit a[2]);"));
    ok(&with_edits("fn f(edit t: Text, edit n: Int, edit l: Load) -> Int {\n  grow(edit t, \"a\");\n  return bump(edit n) + bump(edit l.sizes[n]) + cut(edit l.note);\n}\n"));
    one(&edits("  let x = 1;\n  let y = bump(edit x);"), "C009", 4, "`x` is declared with `let`, so it cannot change", "write `var x` on line 3");
    // A copy alone would change nothing for the caller, and that is the usual aim.
    one(&edits("  let x = bump(edit n);"), "C009", 3, "`n` is a parameter, so it cannot change", "declare `edit n: Int` to change it for the caller, or copy it first: `var new_n = n;`");
    one("fn fill(board: [Int; 4]) {\n  board[0] = 1;\n}\n", "C009", 2, "`board` is a parameter, so it cannot change", "declare `edit board: [Int; 4]` to change it for the caller, or copy it first: `var new_board = board;`");
    // Row F3: this costs nothing.
    one(&with_edits("fn f(take out: Text) -> Int {\n  return cut(edit out);\n}\n"), "C009", 2, "`out` is a parameter, so it cannot change", "write `var new_out = take out;`");
    one(&with_edits("fn f(read out: Load) -> Int {\n  return cut(edit out.note);\n}\n"), "C009", 2, "`out` is a parameter, so it cannot change", "declare `edit out: Load` to change it for the caller, or copy it first: `var new_out = copy(out);`");
    // The word is the first mistake, and with `edit` nothing else is wrong.
    one("fn f(t: Text) {\n  t = \"a\";\n  append(edit t, \"b\");\n}\n", "C021", 1, "the owned parameter `t` needs a mode", "write `read t: ..` to look, `edit` to change it, or `take` to own it");
    one("fn f(read n: Int) {\n  n = 1;\n}\n", "C021", 1, "`n` is plain, so it is copied", "remove `read`");
    let made = "this value is temporary, so a change of it has no effect";
    // The parser refuses the values that do not begin with a name.
    for value in ["make_user().age", "bump(edit n2)", "make_load().sizes[0]"] {
        one(&edits(&format!("  let x = bump(edit {value});")), "C009", 3, made, "store it in a `var` first");
    }
    one(&edits("  match s {\n    State.Named { name } => {\n      let x = cut(edit name);\n    }\n    _ => {\n    }\n  }"), "C009", 5, "`name` is set by a loop or a pattern, so it cannot change", "copy it first: `var new_name = copy(name);`");
}

#[test]
fn edit_is_repeated_in_the_call() {
    one(&edits("  let x = bump(n2);"), "C021", 3, "`bump` changes `n2`", "write `edit n2`");
    one(&edits("  let x = cut(a[n]);"), "C021", 3, "`cut` changes `a[n]`", "write `edit a[n]`");
    one(&edits("  grow(u.name, \"a\");"), "C021", 3, "`grow` changes `u.name`", "write `edit u.name`");
    one(&edits("  let x = cut(take t2);").replace("var n2", "var t2 = \"\"; var n2"), "C021", 3, "`cut` changes `t2`", "write `edit t2`");
    one(&edits("  append(l.note, \"a\");"), "C021", 3, "`append` changes `l.note`", "write `edit l.note`");
    one(&edits("  let x = bump(5);"), "C021", 3, "`bump` changes `5`", "store it in a `var` first, and pass that with `edit`");
    one(&edits("  let x = mix(edit u.name, 1);"), "C021", 3, "`mix` does not change `u.name`", "remove `edit`");
    one(&edits("  let x = sum(edit xs, 1);"), "C021", 3, "`sum` does not change `xs`", "remove `edit`");
    one(&edits("  let x = len(edit u.name);"), "C021", 3, "`len` does not change `u.name`", "remove `edit`");
    one(&edits("  grow(edit u.name, edit l.note);"), "C021", 3, "`grow` does not change `l.note`", "remove `edit`");
    one(&edits("  append(edit u.name, edit l.note);"), "C021", 3, "`append` does not change `l.note`", "remove `edit`");
    one(&edits("  let x = eat_user(edit u);"), "C021", 3, "`eat_user` takes `u`, and does not change it for the caller", "write `take u` to give it away, or `copy(u)`");
    one(&edits("  let x = eat(edit u.name);"), "C021", 3, "`eat` takes `u.name`, and does not change it for the caller", "write `take u.name` to give it away, or `copy(u.name)`");
    ok(&edits("  let x = eat(take u.name);"));
    one(&edits("  let x = eat(edit users[0].name);"), "C021", 3, "`eat` takes `users[0].name`, and does not change it for the caller", "write `copy(users[0].name)`");
    // A wrong word is the first mistake, so an overlap waits.
    one(&edits("  let x = mix(edit u.name, len(u.name));"), "C021", 3, "`mix` does not change `u.name`", "remove `edit`");
}

#[test]
fn append_checks_its_arguments() {
    ok(&edits("  append(edit u.name, \"a\"); append(edit a[0], a[1] ); ").replace("a[1] )", "u.name)"));
    one(&edits("  append(edit n2, \"a\");"), "C003", 3, "expected `Text`, found `Int`", "");
    one(&edits("  append(edit u.name, 5);"), "C003", 3, "expected `Text`, found `Int`", "write `to_text(5)`");
    one(&edits("  append(edit u.name);"), "C003", 3, "`append` takes 2 arguments, found 1", "write `append(edit text, more)`");
    one(&edits("  let x = append(edit u.name, \"a\");"), "C003", 3, "this gives no value, because the function has no result type", "");
    one(&edits("  append(edit u.name, take u2);").replace("var n2", "var u2 = \"\"; var n2"), "C021", 3, "`append` only looks at `u2`, so `take` would throw it away", "remove `take`");
    for (text, fix) in [
        ("u.name = u.name + l.note;", "write `append(edit u.name, l.note)`"),
        // Here `append` alone would change `u.name`, or do only a part of the work.
        ("let x = u.name + l.note;", "write `var joined = copy(u.name); append(edit joined, l.note);` and use `joined`"),
        ("l.note = u.name + l.note;", "write `var joined = copy(u.name); append(edit joined, l.note);` and use `joined`"),
        // One report for all the texts, with one `joined`.
        ("u.name = u.name + l.note + \"!\";", "write `var joined = copy(u.name); append(edit joined, l.note); append(edit joined, \"!\");` and use `joined`"),
        ("let x = make() + u.name + \"-\" + l.note;", "write `var joined = make(); append(edit joined, u.name); append(edit joined, \"-\"); append(edit joined, l.note);` and use `joined`"),
        ("u.name = to_text(len(u.name + l.note));", "write `var joined = copy(u.name); append(edit joined, l.note);` and use `joined`"),
        // A made value needs no `copy`.
        ("let x = \"a\" + u.name;", "write `var joined = \"a\"; append(edit joined, u.name);` and use `joined`"),
        ("let x = make() + u.name;", "write `var joined = make(); append(edit joined, u.name);` and use `joined`"),
    ] {
        one(&edits(&format!("  {text}")), "C003", 3, "`+` works on `Int` and `Float`, not on `Text`", fix);
    }
}

/// Rows H1c and H1g, and the other parts of O8.1.
#[test]
fn edit_overlaps_another_argument() {
    for (call, message, fix) in [
        // H1c, H1a.
        ("append(edit u.name, u.name);", "`edit u.name` and `u.name` overlap in this call", "store `copy(u.name)` in a `let` first"),
        ("grow(edit u.name, u.name);", "`edit u.name` and `u.name` overlap in this call", "store `copy(u.name)` in a `let` first"),
        ("trim(edit x, eat(take x));", "`take x` and `edit x` overlap in this call", "write `eat(copy(x))`"),
        // The function looks at `x` before the change, so the inner result cannot come first.
        ("let y = mix(x, cut(edit x));", "`edit x` and `x` overlap in this call", "store `copy(x)` in a `let` first"),
        ("let y = mix(u.name, change_user(edit u));", "`edit u` and `u.name` overlap in this call", "store `copy(u.name)` in a `let` first"),
        ("let y = mix_last(cut(edit x), x);", "`edit x` and `x` overlap in this call", LET_FIRST),
        // For `edit` the type does not matter.
        ("two(edit n2, edit n2);", "`edit n2` and `edit n2` overlap in this call", "use two different variables"),
        ("pay(edit u, edit u, 5);", "`edit u` and `edit u` overlap in this call", "use two different variables"),
        ("let y = plus(edit xs[0], bump(edit xs[1]));", "`edit xs[1]` and `edit xs[0]` overlap in this call", LET_FIRST),
        ("let y = plus(edit xs[0], change(edit xs));", "`edit xs` and `edit xs[0]` overlap in this call", LET_FIRST),
        ("trim(edit users[0].name, cut(edit users[1].name));", "`edit users[1].name` and `edit users[0].name` overlap in this call", LET_FIRST),
        // The nested call is right, and the look is the mistake.
        ("let y = three(edit x, x, cut(edit x));", "`edit x` and `x` overlap in this call", "store `copy(x)` in a `let` first"),
        ("let y = three_last(cut(edit x), x, edit x);", "`edit x` and `x` overlap in this call", LET_FIRST),
        // A copy before the call would have the value from before `cut`.
        ("let y = three_middle(edit x, cut(edit x), x);", "`edit x` and `x` overlap in this call", LET_FIRST),
        ("let y = three_middle(edit u.name, change_user(edit u), u.name);", "`edit u` and `u.name` overlap in this call", LET_FIRST),
        // The next report, after that fix.
        ("let r = cut(edit x); let y = three_middle(edit x, r, x);", "`edit x` and `x` overlap in this call", "store `copy(x)` in a `let` first"),
        ("trim(edit x, cut(edit x) + eat(take x));", "`take x` and `edit x` overlap in this call", "write `eat(copy(x))`"),
        ("trim(edit u.name, eat_user(take u));", "`take u` and `edit u.name` overlap in this call", "write `eat_user(copy(u))`"),
        // Two elements.
        ("pay(edit users[0], edit users[1], 5);", "`edit users[1]` and `edit users[0]` overlap in this call", "pass `edit users` and both indexes, or use `swap(edit users, 0, 1)`"),
        ("two(edit xs[n], edit xs[1]);", "`edit xs[1]` and `edit xs[n]` overlap in this call", "pass `edit xs` and both indexes"),
        ("two(edit l.sizes[0], edit l.sizes[1]);", "`edit l.sizes[1]` and `edit l.sizes[0]` overlap in this call", "pass `edit l.sizes` and both indexes"),
        ("let y = load_and(edit l, edit l.sizes[1]);", "`edit l.sizes[1]` and `edit l` overlap in this call", "pass `edit l` once"),
    ] {
        one(&(edits(&format!("  var x = make();\n  {call}")) + TWO_USES), "C018", 4, message, fix);
    }
}

/// Functions that get a value with `edit` and something else from the same value.
const TWO_USES: &str = "\
fn mix_last(n: Int, read t: Text) -> Int {
  return n + len(t);
}
fn change_user(edit u: User) -> Int {
  u.age = 1;
  return 1;
}
fn plus(edit a: Int, b: Int) -> Int {
  a = b;
  return b;
}
fn plus_first(b: Int, edit a: Int) -> Int {
  a = b;
  return b;
}
fn load_and(edit l: Load, edit n: Int) -> Int {
  l.note = \"\";
  n = 1;
  return n;
}
fn three(edit t: Text, read more: Text, n: Int) -> Int {
  append(edit t, more);
  return n;
}
fn three_middle(edit t: Text, n: Int, read more: Text) -> Int {
  append(edit t, more);
  return n;
}
fn three_last(n: Int, read more: Text, edit t: Text) -> Int {
  append(edit t, more);
  return n;
}
";

/// Issue 49 and row H1c: a nested call that edits the same value is over before the outer
/// call gets it.
#[test]
fn a_nested_call_can_edit_the_same_value() {
    for call in [
        "let y = plus(edit n2, bump(edit n2));",
        "let y = plus(edit n2, bump(edit n2) + bump(edit n2));",
        "let y = plus_first(bump(edit n2), edit n2);",
        "let y = plus(edit n2, plus(edit n2, bump(edit n2)));",
        "let y = all(edit xs, xs[0], bump(edit xs[0]));",
        "let y = all(edit xs, change(edit xs), xs[1]);",
        "trim(edit x, cut(edit x));",
        "trim(edit x, len(x) + cut(edit x) + len(x));",
        "push(edit x, 'a' + cut(edit x));",
        "append(edit x, to_text(cut(edit x)));",
        "append(edit u.name, to_text(change_user(edit u)));",
        "pay(edit u, edit users[0], cut(edit u.name));",
        "let y = three(edit x, copy(x), cut(edit x));",
        "let r = cut(edit x); let c = copy(x); let y = three_middle(edit x, r, c);",
        "let r = change_user(edit u); let c = copy(u.name); let y = three_middle(edit u.name, r, c);",
        "let y = plus(edit n2, match bump(edit n2) { 1 => 2, _ => bump(edit n2) });",
        // The index of the other place is a nested call.
        "two(edit n2, edit xs[bump(edit n2)]);",
    ] {
        ok(&(edits(&format!("  var x = make();\n  {call}")) + TWO_USES));
    }
    ok(&with_edits("fn f(edit t: Text, edit n: Int) {\n  trim(edit t, cut(edit t) + bump(edit n));\n  push(edit t, bump(edit n) + bump(edit n));\n}\n"));
}

#[test]
fn edit_overlaps_an_operand() {
    let more = "fn cut_and_give(edit t: Text) -> Text {\n  t = \"\";\n  return \"\";\n}\n";
    // `cut_and_give` in a `let` first would compare with the new value.
    for (comparison, fix) in [("u.name == cut_and_give(edit u.name)", "store `copy(u.name)` in a `let` first"), ("cut_and_give(edit u.name) == u.name", LET_FIRST)] {
        one(&(edits(&format!("  let x = {comparison};")) + more), "C018", 3, "`edit u.name` and `u.name` overlap in this comparison", fix);
    }
    // A plain operand is read when its turn comes.
    ok(&edits("  let x = n2 + bump(edit n2); let y = u.age == bump(edit u.age); let z = len(u.name) + cut(edit u.name);"));
}

#[test]
fn edit_inside_a_place() {
    let index = |a: &str, b: &str| format!("`edit {a}` and `{b}` overlap in this index");
    one(&edits("  let x = xs[change(edit xs)];"), "C018", 3, &index("xs", "xs"), LET_FIRST);
    one(&edits("  let x = xs[bump(edit xs[0])];"), "C018", 3, &index("xs[0]", "xs"), LET_FIRST);
    one(&edits("  xs[change(edit xs)] = 1;"), "C018", 3, &index("xs", "xs"), LET_FIRST);
    one(&edits("  let x = bump(edit xs[change(edit xs)]);"), "C018", 3, &index("xs", "xs"), LET_FIRST);
    one(&edits("  let x = cut(edit a[cut_names(edit a)]);"), "C018", 3, &index("a", "a"), LET_FIRST);
    let target = |a: &str, b: &str| format!("`edit {a}` and `{b}` overlap in this assignment");
    one(&edits("  xs[0] = change(edit xs);"), "C018", 3, &target("xs", "xs[0]"), LET_FIRST);
    one(&edits("  l.sizes[0] = change_load(edit l);"), "C018", 3, &target("l", "l.sizes[0]"), LET_FIRST);
    one(&edits("  a[0] = to_text(cut_names(edit a));"), "C018", 3, &target("a", "a[0]"), LET_FIRST);
    // A field is found after the value. An index is read before it.
    ok(&edits("  u.age = bump(edit u.age); l.sizes[n2] = bump(edit n2); xs[0] = bump(edit l.sizes[0]);"));
    ok(&edits("  let x = xs[bump(edit l.sizes[0])] + l.sizes[cut(edit l.note)];"));
}

/// Row N13 of the plan is in `tests/lists.rs`. Here: a name of a pattern looks into the
/// value that changes.
#[test]
fn edit_inside_a_match() {
    let message = "`s` cannot change while the `match` on line 2 reads it";
    let program = |text: &str| text.to_string() + EDITS;
    one(&program(&case("s", "Named { name }", "let x = next_state(edit s);")), "C018", 4, message, "write `match copy(s)`");
    one(&program(&value_case("s", "Named { name }", "next_state(edit s) + len(name)")), "C018", 2, message, "write `match copy(s)`");
    one(&program(&case("l.state", "Named { name }", "let x = change_load(edit l);")), "C018", 4, "`l` cannot change while the `match` on line 2 reads `l.state`", "write `match copy(l.state)`");
    ok(&program(&case("copy(s)", "Named { name }", "let x = next_state(edit s);")));
    ok(&program(&case("s", "Sized { size }", "let x = next_state(edit s);")));
    ok(&program(&case("l.state", "Named { name }", "let x = cut(edit l.note); append(edit l.note, name);")));
}

#[test]
fn different_fields_do_not_overlap() {
    ok(&edits("  grow(edit u.name, l.note); grow(edit l.note, u.name); two(edit u.age, edit n2); two(edit l.sizes[0], edit u.age);"));
    ok(&with_edits("struct Pair {\n  a: Text,\n  b: Text,\n  n: Int,\n}\nfn f(edit p: Pair) -> Int {\n  append(edit p.a, p.b);\n  grow(edit p.b, p.a);\n  return mix(p.a, cut(edit p.b)) + mix(p.b, bump(edit p.n));\n}\n"));
}

#[test]
fn elements_overlap_and_their_fields_do_not() {
    ok(&edits("  append(edit users[0].name, to_text(users[0].age)); two(edit users[0].age, edit l.sizes[1]);"));
    ok(&with_edits("struct Pair {\n  a: Text,\n  b: Text,\n}\nfn f(edit ps: [Pair; 2]) {\n  append(edit ps[0].a, ps[1].b);\n}\n"));
    one(&edits("  append(edit users[0].name, users[1].name);"), "C018", 3, "`edit users[0].name` and `users[1].name` overlap in this call", "store `copy(users[1].name)` in a `let` first");
    one(&edits("  append(edit a[0], a[1]);"), "C018", 3, "`edit a[0]` and `a[1]` overlap in this call", "store `copy(a[1])` in a `let` first");
}

/// A plain value is copied when its turn comes. Row N11 is in `tests/lists.rs`.
#[test]
fn plain_arguments_do_not_overlap() {
    ok(&edits("  let x = all(edit xs, xs[0], len(xs)); let y = sum(xs, change(edit xs)); let z = bump(edit n2) + bump(edit n2);"));
    ok(&with_edits("fn g(edit a: [Int; 3], b: [Int; 3], c: [Int; 3]) {\n  a = b;\n  a[1] = c[1];\n}\nfn f(edit xs: [Int; 3]) {\n  g(edit xs, xs, xs);\n}\n"));
    ok(&edits("  trim(edit u.name, len(u.name)); trim(edit u.name, u.age);"));
}

/// O4, with rows F5 and N10.
#[test]
fn edit_parameter_is_complete_at_each_way_out() {
    let program = |rest: &str| {
        let errors = if rest.contains("?") || rest.contains("fail") { "errors E" } else { "" };
        with_edits(&format!("fn f(edit t: Text, n: Int) -> Int\n  {errors}\n{{\n  {rest}\n}}\n"))
    };
    let fix = |line: u32| format!("write `copy(t)` on line {line}, or give `t` a new value first");
    one(&program("let x = eat(take t);\n  return x;"), "C017", 5, "`t` has no value at this `return`", &fix(4));
    one(&program("return eat(take t) + next(n)?;"), "C017", 4, "`t` has no value at this `?`", "calculate `next(n)?` in a `let` before the `take`");
    one(&program("if n > 0 {\n    let x = eat(take t);\n    fail E.A;\n  }\n  return next(n)?;"), "C017", 6, "`t` has no value at this `fail`", &fix(5));
    one(&program("let x = eat(take t);\n  let y = next(n)?;\n  t = \"\";\n  return x + y;"), "C017", 5, "`t` has no value at this `?`", &fix(4));
    // F5 and N10.
    one(&program("t = add(take t)?;\n  return 1;"), "C017", 4, "`t` has no value at this `?`", "pass `edit t`, so that it keeps a value after an error");
    one(&program("let x = give(take t, next(n)?);\n  t = \"\";\n  return x;"), "C017", 4, "`t` has no value at this `?`", "calculate `next(n)?` in a `let` before the `take`");
    ok(&program("let y = next(n)?;\n  let x = give(take t, y);\n  t = \"\";\n  return x;"));
    ok(&program("t = add(take t) catch {\n    _ => \"\",\n  };\n  return 1;"));
    ok(&program("t = same(take t);\n  t = same(same(take t));\n  let old = take t;\n  t = \"\";\n  if n > 0 {\n    let more = take t;\n    t = take old;\n    return eat(take more);\n  }\n  return 1;"));
    // The same with a field: O4 names the path.
    let program = |rest: &str| with_edits(&format!("fn f(edit l: Load, n: Int) -> Int\n  errors E\n{{\n  {rest}\n}}\n"));
    one(&program("l.note = add(take l.note)?;\n  return 1;"), "C017", 4, "`l.note` has no value at this `?`", "pass `edit l.note`, so that it keeps a value after an error");
    one(&program("let x = give(take l.note, next(n)?);\n  l.note = \"\";\n  return x;"), "C017", 4, "`l.note` has no value at this `?`", "calculate `next(n)?` in a `let` before the `take`");
    ok(&program("let y = next(n)?;\n  let x = give(take l.note, y);\n  l.note = \"\";\n  return x;"));
    ok(&program("let x = give(take l.note, n);\n  l = make_load();\n  return x + next(n)?;"));
    one(&program("let x = eat(take l.note);\n  return next(x)?;"), "C017", 5, "`l.note` has no value at this `?`", "write `copy(l.note)` on line 4, or give `l.note` a new value first");
    ok(&with_edits("fn f(take first: Load) -> Int\n  errors E\n{\n  var l = take first;\n  l.note = add(take l.note)?;\n  return give(take l.note, next(1)?);\n}\n"));
    // The end of the body, and a way that never arrives there.
    one(&with_edits("fn f(edit t: Text) {\n  let x = eat(take t);\n}\n"), "C017", 2, "`t` has no value at the end of `f`", &fix(2));
    ok(&with_edits("fn f(edit t: Text, ok: Bool) {\n  while true {\n    let x = eat(take t);\n    t = make();\n    if ok {\n      return;\n    }\n  }\n}\n"));
    one(&with_edits("fn f(edit t: Text) -> Text {\n  return take t;\n}\n"), "C017", 2, "`t` has no value at this `return`", &fix(2));
    one(&with_edits("fn f(edit t: Text, ok: Bool) {\n  if ok {\n    let x = eat(take t);\n  }\n}\n"), "C017", 3, "`t` has no value at the end of `f`", &fix(3));
    // A variable of the function can stay without a value.
    ok(&with_edits("fn f(take first: Text) -> Int\n  errors E\n{\n  var t = take first;\n  t = add(take t)?;\n  return give(take t, next(1)?);\n}\n"));
    one(&with_edits("fn f(edit l: Load) {\n  let x = take l.note;\n}\n"), "C017", 2, "`l.note` has no value at the end of `f`", "write `copy(l.note)` on line 2, or give `l.note` a new value first");
    one(&with_edits("fn f(edit t: Text) -> Text {\n  return t;\n}\n"), "C016", 2, NOT_COPIED, "write `copy(t)`");
}

/// Row F1: the change of the caller's variable after a `take`.
#[test]
fn edit_needs_a_value() {
    one(&edits("  let old = take u;\n  let x = cut(edit u.name);"), "C017", 4, "`u` was taken on line 3", "write `copy(u)` on line 3, or give `u` a new value first");
    one(&edits("  let old = take u; let x = bump(edit u.age);"), "C017", 3, "`u` was taken on line 3", "write `copy(u)` on line 3, or give `u` a new value first");
    ok(&edits("  let old = take u; u = take users[0];").replace("take users[0]", "make_user(); let x = cut(edit u.name)"));
}

#[test]
fn contract_cannot_edit() {
    let program = |clause: &str| with_edits(&format!("fn f(edit n: Int, edit t: Text) -> Int\n  {clause}\n{{\n  t = \"\";\n  return bump(edit n);\n}}\n"));
    let message = "a contract cannot change a value";
    for clause in ["requires bump(edit n) > 0", "ensures bump(edit n) > 0", "ensures cut(edit t) > 0", "requires eat(take t) > 0"] {
        let fix = if clause.contains("take") { "write `copy(t)`" } else { "" };
        one(&program(clause), "C012", 2, message, fix);
    }
    one(&program("requires append(edit t, \"\")"), "C012", 2, message, "");
    one(&program("requires grow(edit t, \"\")"), "C012", 2, message, "");
    one(&program("requires bump(n) > 0"), "C012", 2, "a contract cannot call `bump`, because it changes `n`", "");
    one(&program("requires append(t, \"a\")"), "C012", 2, "a contract cannot call `append`, because it changes `t`", "");
    // `ensures` reads the new value.
    ok(&program("requires n > 0 && len(t) > 0\n  ensures n == result && len(t) == 0"));
}

#[test]
fn example_edits_a_made_value() {
    let program = |clause: &str| with_edits(&format!("fn f(edit n: Int, edit t: Text)\n  {clause}\n{{\n  t = \"\";\n  n = 1;\n}}\nfn g(edit xs: [Int; 2]) -> Int\n  example g(edit [2, 1]) == 1\n{{\n  return xs[1];\n}}\n"));
    ok(&program("example f(edit -5, edit \"a\")"));
    ok(&program("example f(edit bump(edit 5), edit make_user().name)").replace("make_user().name", "copy(make_user().name)"));
    ok(&program("example append(edit \"a\", \"b\")"));
    one(&program("example f(edit n, edit \"a\")"), "C002", 2, "an `example` cannot read the parameter `n`", "write a value, because an example chooses its own inputs");
    one(&program("example f(5, edit \"a\")"), "C021", 2, "`f` changes `5`", "write `edit 5`");
    one(&program("example 5"), "C003", 2, "expected `Bool`, found `Int`", "");
    one(&program("example f(edit 1, edit make_user().name)"), "C016", 2, &is_owned("make_user().name"), "write `copy(make_user().name)`");
}

/// The fix for the part that stays without a word corrects both, so it is the only one.
#[test]
fn a_part_of_a_taken_value_gets_one_report() {
    one(&typed("  return mix(u.name, eat((take u).name));"), "C016", 2, &is_owned("(take u).name"), "write `copy(u.name)`");
    one(&typed("  if u.name == same((take u).name) {\n  }\n  return 1;"), "C016", 2, &is_owned("(take u).name"), "write `copy(u.name)`");
    ok(&typed("  return mix(u.name, eat(copy(u.name)));"));
    // The `take` works where a look is enough, so this one is an overlap.
    one(&typed("  return mix(u.name, show((take u).name));"), "C018", 2, "`take u` and `u.name` overlap in this call", "write `show((copy(u)).name)`");
}

/// `return x;` in `Hold::Edit` and the rules about jumps work as for a variable.
#[test]
fn edit_parameters_in_loops_and_cases() {
    let program = |rest: &str| with_edits(&format!("fn f(edit s: State, edit t: Text, n: Int) {{\n  {rest}\n}}\n"));
    ok(&program("for i in 0..n {\n    if i == 3 {\n      let x = eat(take t);\n      t = \"\";\n      break;\n    }\n    append(edit t, \"a\");\n  }"));
    one(&program("for i in 0..n {\n    if i == 3 {\n      let x = eat(take t);\n      break;\n    }\n  }"), "C017", 4, "`t` has no value at the end of `f`", "write `copy(t)` on line 4, or give `t` a new value first");
    ok(&program("while eat(take t) > 0 {\n    t = \"\";\n  }\n  t = \"b\";"));
    ok(&program("match take s {\n    State.Named { name } => {\n      s = State.Named { name: take name };\n    }\n    _ => {\n      s = State.Empty;\n    }\n  }"));
    one(&program("match s {\n    State.Named { name } => {\n      s = State.Empty;\n    }\n    _ => {\n    }\n  }"), "C018", 4, "`s` cannot change while the `match` on line 2 reads it", "write `match copy(s)`");
}

// ---------------------------------------------------------------- parts of a text and `for`

/// O9: a part is a view, so no position keeps it. Each fix gives a program that is right.
#[test]
fn a_part_is_not_stored() {
    for (position, rest) in [
        ("let u = #;", "return len(u);"),
        ("var u = \"\"; u = #;", "return len(u);"),
        ("let u = eat(#);", "return u;"),
        ("let u = match ok { true => #, false => \"\" };", "return len(u);"),
        ("let u = risky(n) catch { _ => # };", "return len(u);"),
        ("let u = [#, \"\"];", "return len(u);"),
        ("t = #;", "return len(t);"),
    ] {
        let program = |word: &str| body(&format!("  {}\n  {rest}", position.replace('#', word)));
        for (part, copy) in [("t[0..n]", "t[0..n]"), ("make()[0..1]", "make()[0..1]"), ("\"abc\"[1..2]", "\"abc\"[1..2]"), ("(take t)[0..1]", "t[0..1]")] {
            one(&program(part), "C016", 2, &is_owned(part), &format!("write `copy({copy})`"));
            ok(&program(&format!("copy({copy})")));
        }
    }
    one("fn f(read t: Text) -> Text {\n  return t[0..1];\n}\n", "C016", 2, &is_owned("t[0..1]"), "write `copy(t[0..1])`");
    one(&typed("  let x = User { name: u.name[0..1], age: 1 };\n  return 1;"), "C016", 2, &is_owned("u.name[0..1]"), "write `copy(u.name[0..1])`");
    // Each position that looks accepts it.
    ok(&typed("  let x = len(u.name[0..1]) + show(a[n][0..n]) + byte_at(l.note[0..1], 0) + mix(make()[0..1], 1);\n  for c in u.name[0..1] {\n  }\n  if u.name[0..1] == a[0][0..1] || \"\"[0..0] != u.name {\n  }\n  return x;"));
}

/// O8.4. Row I3 is in `tests/lists.rs`: after the loop, all is allowed.
#[test]
fn text_cannot_change_in_its_own_loop() {
    let message = "`t` cannot change while the `for` on line 2 reads it";
    let program = |on: &str, inside: &str| with_edits(&body(&format!("  for c in {on} {{\n    {inside}\n  }}\n  return 1;")));
    for (inside, fix) in [
        ("append(edit t, \"x\");", "loop over `copy(t)`"),
        ("let x = cut(edit t);", "loop over `copy(t)`"),
        ("t = \"\";", "loop over `copy(t)`"),
        ("t = same(take t);", "loop over `copy(t)`"),
        ("if c == 'x' {\n      t = \"\";\n    }", "loop over `copy(t)`"),
    ] {
        let line = if inside.contains("if c") { 4 } else { 3 };
        one(&program("t", inside), "C018", line, message, fix);
        ok(&program("copy(t)", inside));
        let part = "`t` cannot change while the `for` on line 2 reads `t[0..n]`";
        one(&program("t[0..n]", inside), "C018", line, part, "loop over `copy(t[0..n])`");
        ok(&program("copy(t[0..n])", inside));
    }
    one(&program("t", "let x = eat(take t);\n    break;"), "C018", 3, message, "write `eat(copy(t))`");
    ok(&program("t", "let x = eat(copy(t));\n    break;"));
    // The whole variable can leave the function, because nothing reads it after that.
    ok("fn f(take t: Text) -> Text {\n  for c in t {\n    return t;\n  }\n  return \"\";\n}\n");
    one("fn f(take t: Text) -> Int {\n  for c in t {\n    return eat(take t);\n  }\n  return 1;\n}\n", "C018", 3, message, "write `eat(copy(t))`");
    // Other values, the value after the loop, and a loop that has no variable.
    ok(&program("t", "var u = copy(t);\n    append(edit u, t);"));
    ok(&body("  for c in t {\n  }\n  append(edit t, \"x\"); t = make(); return eat(take t);"));
    ok(&program("(take t)[0..1]", "t = make();"));
    ok(&program("same(take t)", "t = make();"));
    // Through a name of a pattern, and in a field.
    ok(&typed("  for c in u.name {\n    append(edit l.note, u.name); u.age = c;\n  }\n  return 1;"));
    one(&typed("  for c in u.name {\n    u = make_user();\n  }\n  return 1;"), "C018", 3, "`u` cannot change while the `for` on line 2 reads `u.name`", "loop over `copy(u.name)`");
    one(&typed("  for c in a[0] {\n    a[1] = \"\";\n  }\n  return 1;"), "C018", 3, "`a[1]` cannot change while the `for` on line 2 reads `a[0]`", "loop over `copy(a[0])`");
    one(&case("s", "Named { name }", "for c in name { s = State.Empty; }"), "C018", 4, "`s` cannot change while the `match` on line 2 reads it", "write `match copy(s)`, or `match take s` if nothing uses `s` after it");
    one(&case("take s", "Named { name }", "for c in name { let x = eat(take name); }"), "C018", 4, "`name` cannot change while the `for` on line 4 reads it", "write `eat(copy(name))`");
}

#[test]
fn loops_only_look_at_a_text() {
    one(&body("  for c in take t {\n  }\n  return 1;"), "C021", 2, "`for` only looks at `t`, so `take` would throw it away", "remove `take`");
    ok(&body("  for c in t {\n  }\n  return len(t);"));
    one(&body("  for c in t {\n    c = 1;\n  }\n  return 1;"), "C009", 3, "`c` is set by a loop or a pattern, so it cannot change", "copy it first: `var new_c = c;`");
    one(&body("  let x = eat(take t);\n  for c in t {\n  }\n  return 1;"), "C017", 3, "`t` was taken on line 2", "write `copy(t)` on line 2, or give `t` a new value first");
    let goes_over = "`for` goes over a list, an array, a text or a range such as `0..10`, not over";
    one(&body("  for i in n {\n  }\n  return 1;"), "C003", 2, &format!("{goes_over} `Int`"), "write `0..n`");
    one(&body("  for i in len(t) {\n  }\n  return 1;"), "C003", 2, &format!("{goes_over} `Int`"), "write `0..len(t)`");
    one(&body("  for i in ok {\n  }\n  return 1;"), "C003", 2, &format!("{goes_over} `Bool`"), "");
    // One mistake gives one report.
    one(&body("  for c in tt {\n    let x = c + 1;\n  }\n  return 1;"), "C002", 2, "unknown name `tt`", "");
    // The states of a loop are the ones of each loop.
    let gone = "`t` may be gone: an earlier round of this loop takes it on line 3";
    one(&body("  for c in make() {\n    let a = eat(take t);\n  }\n  return 1;"), "C017", 3, gone, "write `copy(t)` on line 3, or give `t` a new value first");
    ok(&body("  for c in make() {\n    let a = eat(take t);\n    t = \"b\";\n  }\n  return len(t);"));
    one("fn f(read t: Text) -> Int {\n  for c in t {\n    return c;\n  }\n}\n", "C011", 1, "`f` can reach its end without a `return`", "add a `return` after the last loop");
}

/// What agents write from other languages. Each fix leads to a program that is right.
#[test]
fn text_has_no_index() {
    let elements = "only an array or a list has elements, found `Text`";
    let byte = "write `byte_at(t, n)` for a byte, or `t[n..n + 1]` for a part";
    one(&body("  let x = t[n];\n  return x;"), "C003", 2, elements, byte);
    ok(&body("  let x = byte_at(t, n);\n  return x;"));
    one(&body("  if t[n] == \"a\" {\n  }\n  return 1;"), "C003", 2, elements, byte);
    ok(&body("  if t[n..n + 1] == \"a\" {\n  }\n  return 1;"));
    one(&body("  if byte_at(t, n) == \"a\" {\n  }\n  return 1;"), "C003", 2, "`==` needs the same type on both sides, found `Int` and `Text`", "write `'a'`");
    ok(&body("  if byte_at(t, n) == 'a' {\n  }\n  return 1;"));
    // A byte is never a character of two bytes.
    one(&body("  if byte_at(t, n + 1) == \"é\" {\n  }\n  return 1;"), "C003", 2, "`==` needs the same type on both sides, found `Int` and `Text`", "loop over whole characters with `for c in t`, and compare `c` with `'é'`");
    ok(&body("  for c in t {\n    if c == 'é' {\n    }\n  }\n  return 1;"));
    // The fix has the index once, because an `edit` in it runs once.
    let bump = |line: &str| with_edits(&body(&format!("  var k = 0;\n  {line}\n  return k;")));
    one(&bump("let x = t[bump(edit k)];"), "C003", 3, elements, "write `byte_at(t, bump(edit k))`");
    ok(&bump("let x = byte_at(t, bump(edit k));"));
    for (literal, fix) in [("\"a\"", "write `'a'`"), ("\"é\"", "write `'é'`"), ("\"'\"", "write `'\\''`"), ("\"\\n\"", "write `'\\n'`"), ("\"ab\"", "compare it with one character, such as `'a'`"), ("t[0..1]", "compare it with one character, such as `'a'`")] {
        let program = |other: &str| body(&format!("  for c in make() {{\n    if c == {other} {{\n    }}\n  }}\n  return 1;"));
        one(&program(literal), "C003", 3, "`==` needs the same type on both sides, found `Int` and `Text`", fix);
        if let Some(right) = fix.strip_prefix("write `").and_then(|f| f.strip_suffix('`')) {
            ok(&program(right));
        }
    }
    let minus = "`-` needs the same type on both sides, found `Int` and `Text`";
    one(&body("  let x = 5 - \"0\";\n  return x;"), "C003", 2, minus, "");
    one(&body("  let x = n - \"0\";\n  return x;"), "C003", 2, minus, "write `'0'` if `n` is the number of a character");
    one(&body("  let x = byte_at(t, 0) - \"0\";\n  return x;"), "C003", 2, minus, "write `'0'`");
    ok(&body("  let x = byte_at(t, 0) - '0';\n  return x;"));
    // `to_text` gives the number of a character, so it is no fix.
    one(&body("  append(edit t, 'a');\n  return 1;"), "C003", 2, "expected `Text`, found `Int`", "write `\"a\"`");
    let each = |line: &str| body(&format!("  var u = \"\";\n  for c in t {{\n    {line}\n  }}\n  return 1;"));
    one(&each("append(edit u, c);"), "C003", 4, "expected `Text`, found `Int`", "write `push(edit u, c)`");
    ok(&each("push(edit u, c);"));
    let number = "`c` is the number of a character. For its text, write `var text = \"\"; push(edit text, c);` and use `text`";
    one(&each("u = c;"), "C003", 4, "expected `Text`, found `Int`", number);
    ok(&each("var text = \"\"; push(edit text, c); u = take text;"));
    // A byte is not always a character.
    let byte = "`b` is a byte. For the text of a character, count the bytes in `at` and copy the part `[at..next]`";
    one(&body("  let b = byte_at(t, 0);\n  append(edit t, b);\n  return 1;"), "C003", 3, "expected `Text`, found `Int`", byte);
    one(&body("  append(edit t, n);\n  return 1;"), "C003", 2, "expected `Text`, found `Int`", "write `to_text(n)`");
    // As a target.
    let target = "a text changes only as a whole: build the new one with `append` and parts, and assign that";
    one(&body("  t[n] = 'x';\n  return 1;"), "C003", 2, elements, target);
    // The arguments of `byte_at`.
    one(&body("  return byte_at(t);"), "C003", 2, "`byte_at` takes 2 arguments, found 1", "write `byte_at(text, i)`");
    one(&body("  return byte_at(n, 0);"), "C003", 2, "`byte_at` takes a text first, not `Int`", "");
    one(&body("  return byte_at(t, \"a\");"), "C003", 2, "expected `Int`, found `Text`", "write `'a'`");
    one(&body("  return byte_at(take t, 0);"), "C021", 2, "`byte_at` only looks at `t`, so `take` would throw it away", "remove `take`");
    one(&body("  return len(t[0..ok]);"), "C003", 2, "expected `Int`, found `Bool`", "");
    one(&body("  return len(n[0..1]);"), "C003", 2, "only an array, a list or a text has parts, found `Int`", "");
}

#[test]
fn text_part_cannot_be_edited() {
    let message = "`t[0..1]` is a part of a text, so it cannot change";
    let fix = "store `copy(t[0..1])` in a `var` first, and pass that with `edit`";
    for call in ["append(edit t[0..1], \"a\");", "let x = cut(edit t[0..1]);"] {
        one(&with_edits(&body(&format!("  {call}\n  return 1;"))), "C021", 2, message, fix);
    }
    one(&body("  append(t[0..1], \"a\");\n  return 1;"), "C021", 2, "`append` changes `t[0..1]`", fix);
    ok(&body("  var part = copy(t[0..1]); append(edit part, \"a\");\n  return 1;"));
}

#[test]
fn push_checks_its_arguments() {
    let line = |line: &str| body(&format!("  {line}\n  return 1;"));
    ok(&line("push(edit t, 'a'); push(edit t, n); push(edit t, len(t)); push(edit t, byte_at(t, 0));"));
    one(&line("push(edit t);"), "C003", 2, "`push` takes 2 arguments, found 1", "write `push(edit items, value)`, or `push(edit text, c)`");
    one(&line("push(edit n2, 'a');").replace("  push", "  var n2 = 1; push"), "C003", 2, "`push` takes a list or a text first, not `Int`", "");
    one(&line("push(edit xs, 5);").replace("  push", "  var xs = [1, 2]; push"), "C003", 2, "`push` takes a list or a text first, not `[Int; 2]`", "an array keeps its length: make it a list, such as `list [1, 2]`");
    one(&line("push(edit t, \"é\");"), "C003", 2, "expected `Int`, found `Text`", "write `'é'`");
    ok(&line("push(edit t, 'é');"));
    // A text of another length is no character.
    one(&line("push(edit t, \"ab\");"), "C003", 2, "expected `Int`, found `Text`", "write `append(edit t, \"ab\")`");
    ok(&line("append(edit t, \"ab\");"));
    one(&line("push(edit t, u);").replace("  push", "  let u = to_text(n); push"), "C003", 2, "expected `Int`, found `Text`", "write `append(edit t, u)`");
    ok(&line("append(edit t, u);").replace("  append", "  let u = to_text(n); append"));
    one(&line("push(edit t, true);"), "C003", 2, "expected `Int`, found `Bool`", "");
    one(&line("push(t, 'a');"), "C021", 2, "`push` changes `t`", "write `edit t`");
    one(&line("push(edit t[0..1], 'a');"), "C021", 2, "`t[0..1]` is a part of a text, so it cannot change", "store `copy(t[0..1])` in a `var` first, and pass that with `edit`");
    one(&line("push(edit t, eat(take t));"), "C018", 2, "`take t` and `edit t` overlap in this call", "write `eat(copy(t))`");
    ok(&line("push(edit t, eat(copy(t)));"));
    one(&line("let x = push(edit t, 'a');"), "C003", 2, "this gives no value, because the function has no result type", "");
    one("fn f(edit t: Text)\n  requires push(t, 'a')\n{\n}\n", "C012", 2, "a contract cannot call `push`, because it changes `t`", "");
}

#[test]
fn text_match_needs_a_default() {
    let cases = |on: &str, cases: &str| body(&format!("  let x = match {on} {{ {cases} }};\n  return x;"));
    let fix = "add `_ => ..` for all other texts";
    one(&cases("t", "\"a\" => 1, \"b\" => 2"), "C004", 2, "this `match` misses `_`", fix);
    one(&cases("t[0..1]", "\"a\" => 1"), "C004", 2, "this `match` misses `_`", fix);
    one(&body("  match t { \"a\" => { } }\n  return 1;"), "C004", 2, "this `match` misses `_`", "add `_ => { .. }` for all other texts");
    ok(&cases("t", "\"a\" => 1, _ => 2"));
    one(&cases("t", "\"a\" => 1, \"b\" => 2, \"a\" => 3, _ => 4"), "C010", 2, "the case `\"a\"` appears twice", "remove one of the two cases");
    // Other patterns.
    one(&cases("t", "'a' => 1, _ => 2"), "C003", 2, "this `match` is on `Text`, but the case is a character, which is an `Int`", "write `\"a\"`");
    one(&cases("t", "1 => 1, _ => 2"), "C003", 2, "this `match` is on `Text`, but the case is a number", "");
    one(&cases("n", "\"a\" => 1, _ => 2"), "C003", 2, "this `match` is on `Int`, but the case is a text", "write `'a'`");
    one(&cases("1.0", "1 => 1, _ => 2"), "C003", 2, "`match` works on `Int`, `Bool`, texts, enums and errors, not on `Float`", "");
}

/// A `match` on a text only looks at it, and has no names that look into it.
#[test]
fn text_match_looks_or_takes() {
    let line = |line: &str| body(&format!("  {line}\n  return 1;"));
    for right in [
        "match t { \"a\" => { t = \"b\"; } \"b\" => { append(edit t, \"c\"); } _ => { let u = take t; } }",
        "match t[0..1] { \"a\" => { t = \"\"; } _ => { push(edit t, 'c'); } }",
        "match take t { \"a\" => { t = \"b\"; } _ => { } }",
        "let x = match t { \"a\" => eat(take t), _ => 0 };",
        "match t { \"a\" => { let u = take t; } _ => { } }",
        "match (take t)[0..1] { \"a\" => { t = \"b\"; } _ => { } }",
        "let u = match take t { \"a\" => \"b\", _ => \"c\" };",
    ] {
        ok(&line(right));
    }
    one(&line("match take t { \"a\" => { print_it(t); } _ => { } }").replace("print_it(t)", "let x = len(t)"), "C017", 2, "`t` was taken on line 2", "write `copy(t)` on line 2, or give `t` a new value first");
    one(&line("let x = mix(t, match take t { \"a\" => 1, _ => 2 });"), "C018", 2, "`take t` and `t` overlap in this call", "write `mix(t, match copy(t) { \"a\" => 1, _ => 2 })`");
}

/// O8.3, and rows H1h and H1g: a part is a look at its text, wherever it stands.
#[test]
fn end_of_a_part_changes_the_text() {
    let inside = |change: &str, of: &str| format!("`{change}` and `{of}` overlap in this part");
    let program = |text: &str| with_edits(&body(&format!("  {text}\n  return 1;")));
    one(&program("let x = len(t[0..cut(edit t)]);"), "C018", 2, &inside("edit t", "t"), LET_FIRST);
    one(&program("let x = len(t[cut(edit t)..2]);"), "C018", 2, &inside("edit t", "t"), LET_FIRST);
    one(&program("let x = len(t[0..eat(take t)]);"), "C018", 2, &inside("take t", "t"), "write `eat(copy(t))`");
    one(&program("for c in t[0..cut(edit t)] { }"), "C018", 2, &inside("edit t", "t"), LET_FIRST);
    one(&program("let x = copy(t[0..cut(edit t)]);"), "C018", 2, &inside("edit t", "t"), LET_FIRST);
    // Where the part itself needs a copy, a mistake in its ends comes first.
    one(&program("let x = t[0..cut(edit t)];"), "C018", 2, &inside("edit t", "t"), LET_FIRST);
    one(&program("var u = make(); let n1 = eat(take u); let x = t[0..len(u)];"), "C017", 2, "`u` was taken on line 2", "write `copy(u)` on line 2, or give `u` a new value first");
    // A change in the end of a part of `take t` counts for the other arguments.
    let r = check(&format!("{}fn both(take a: Text, read b: Text) -> Int {{\n  return len(b);\n}}\n", program("var u = make(); let x = both((take t)[0..cut(edit u)], u);")));
    assert_eq!(r.iter().map(|r| (r.code, r.message.as_str())).collect::<Vec<_>>(), [("C016", "`(take t)[0..cut(edit u)]` is owned, so it is not copied here"), ("C018", "`edit u` and `u` overlap in this call")], "{r:#?}");
    // The variable is gone before the end reads it.
    one(&program("let x = len((take t)[0..len(t)]);"), "C017", 2, "`t` was taken on line 2", "write `copy(t)` on line 2, or give `t` a new value first");
    // H1h: the fix copies only the part.
    let store = "store `copy(t[0..2])` in a `let` first";
    one(&program("append(edit t, t[0..2]);"), "C018", 2, "`edit t` and `t[0..2]` overlap in this call", store);
    ok(&program("let part = copy(t[0..2]); append(edit t, part);"));
    one(&program("let x = mix(t[0..2], cut(edit t));"), "C018", 2, "`edit t` and `t[0..2]` overlap in this call", store);
    one(&program("let x = mix(t[0..2], eat(take t));"), "C018", 2, "`take t` and `t[0..2]` overlap in this call", "write `eat(copy(t))`");
    one(&program("let x = byte_at(t[0..2], cut(edit t));"), "C018", 2, "`edit t` and `t[0..2]` overlap in this call", store);
    one(&program("let x = byte_at(t, cut(edit t));"), "C018", 2, "`edit t` and `t` overlap in this call", "store `copy(t)` in a `let` first");
    one(&program("if t[0..2] == same(take t) { }"), "C018", 2, "`take t` and `t[0..2]` overlap in this comparison", "write `same(copy(t))`");
    one(&(edits("  append(edit a[0], a[1][0..1]);")), "C018", 3, "`edit a[0]` and `a[1][0..1]` overlap in this call", "store `copy(a[1][0..1])` in a `let` first");
    // The part has its report, and a mistake in its end too.
    let two = check(&program("append(edit t, t[0..eat(n)]);"));
    assert_eq!(two.iter().map(|r| r.code).collect::<Vec<_>>(), ["C018", "C003"], "{two:#?}");
    // Two parts, plain ends, and other variables.
    ok(&program("let x = mix(t[0..1], len(t[1..2])); var k = 0; let y = len(t[k..bump(edit k)]);"));
    ok(&edits("  let x = len(u.name[0..bump(edit u.age)]) + len(u.name[0..cut(edit l.note)]); append(edit u.name, l.note[0..1]);"));
    // A `take` for a part that is kept: one mistake, and the fix corrects it.
    one(&program("let x = mix(t, eat((take t)[0..1]));"), "C016", 2, &is_owned("(take t)[0..1]"), "write `copy(t[0..1])`");
}

/// Methods and signs of other languages. `check` cannot show these, because the parser
/// refuses them.
#[test]
fn methods_and_references_get_a_vet_form() {
    let fix_of = |line: &str| {
        let text = body(&format!("  {line}\n  return 1;"));
        let r = parse(&Source::new("t.vet", &text)).expect_err("a syntax error");
        (r[0].code, r[0].fix.clone().unwrap_or_default())
    };
    for (wrong, fix, right) in [
        ("let x = t.len();", "write `len(t)`", "let x = len(t);"),
        ("let x = t.length();", "write `len(t)`", "let x = len(t);"),
        ("for c in t.chars() { }", "write `for c in t`: a loop over a text gives its characters", "for c in t { }"),
        ("for c in t.bytes() { }", "loop over `0..len(t)` and use `byte_at(t, i)`", "for i in 0..len(t) { let c = byte_at(t, i); }"),
        ("let x = copy(t.clone());", "write `copy(t)`", "let x = copy(t);"),
        ("t.push_str(\"a\");", "write `append(edit t, \"a\")`", "append(edit t, \"a\");"),
        ("t.push('a');", "write `push(edit t, 'a')`", "push(edit t, 'a');"),
        ("if t.is_empty() { }", "write `len(t) == 0`", "if len(t) == 0 { }"),
        ("let x = t.find('a');", "", ""),
        ("let x = show(&t[0..1]);", "remove the `&`: a part is not copied. To keep it, write `copy(..)`", "let x = show(t[0..1]);"),
        ("let x = show(&t);", "remove the `&`: Vet has no references, and a call never copies a text or a list", ""),
        ("let x = show(t[1..]);", "write `t[1..len(t)]`", "let x = show(t[1..len(t)]);"),
        ("let x = show(t[..1]);", "write `t[0..1]`", "let x = show(t[0..1]);"),
    ] {
        assert_eq!(fix_of(wrong), ("C001", fix.to_string()), "{wrong}");
        if !right.is_empty() {
            ok(&body(&format!("  {right}\n  return 1;")));
        }
    }
}

// ---------------------------------------------------------------- lists

/// A program with `var xs: List<Int>`, `var us: List<User>`, `var ss: List<Text>` and
/// `var b: Bag`, whose body starts on line 2.
fn lists(text: &str) -> String {
    let start = "var xs = list [n, 2, 3]; var us = list [make_user(), make_user()]; var ss = list [make(), make()]; var b = make_bag();";
    format!("fn f(n: Int, ok: Bool) -> Int errors E {{ {start} if ok {{ fail E.B; }}\n{text}\n  return 1;\n}}\n{TYPES}{LIST_TOOLS}")
}

const LIST_TOOLS: &str = "\
struct Bag {
  rows: List<User>,
  sizes: List<Int>,
}
fn make_bag() -> Bag {
  return Bag { rows: list [make_user()], sizes: list<Int> [] };
}
fn cut(edit xs: List<User>) -> Int {
  xs = list<User> [];
  return 1;
}
fn grow(edit xs: List<Int>) -> Int {
  push(edit xs, 1);
  return 0;
}
fn pop_one(edit xs: List<Int>) -> Int
  errors E
{
  match pop(edit xs) {
    Option.Some { value } => {
      return value;
    }
    Option.None => {
      fail E.A;
    }
  }
}
fn rename(edit t: Text, n: Int) {
  t = to_text(n);
}
fn set(edit n: Int, m: Int) {
  n = m;
}
fn trade(edit a: Int, edit b: Int) {
  a = b;
}
fn eat_list(take xs: List<Int>) -> Int {
  return len(xs);
}
fn eat_users(take xs: List<User>) -> Int {
  return len(xs);
}
fn look(read u: User, n: Int) -> Int {
  return u.age + n;
}
fn count(read xs: List<Int>) -> Int {
  return len(xs);
}
fn rows(read all: List<List<Int>>) -> Int {
  return len(all);
}
fn zero(edit items: [Int]) {
  for i in 0..len(items) {
    items[i] = 0;
  }
}
fn count_users(read us: List<User>) -> Int {
  return len(us);
}
";

/// Rows H1b, H2d, H6a, H6b, and the same mistakes in a field. Each fix compiles.
#[test]
fn a_change_moves_the_list() {
    for (wrong, message, fix, right) in [
        // H1b: the outer place has an index, and the inner call can free the element.
        ("rename(edit us[0].name, cut(edit us));", "`edit us` and `edit us[0].name` overlap in this call", LET_FIRST, "let k = cut(edit us); rename(edit us[0].name, k);"),
        ("rename(edit b.rows[0].name, cut(edit b.rows));", "`edit b.rows` and `edit b.rows[0].name` overlap in this call", LET_FIRST, "let k = cut(edit b.rows); rename(edit b.rows[0].name, k);"),
        ("set(edit xs[0], grow(edit xs));", "`edit xs` and `edit xs[0]` overlap in this call", LET_FIRST, "let k = grow(edit xs); set(edit xs[0], k);"),
        ("set(edit xs[0], remove(edit xs, 1));", "`edit xs` and `edit xs[0]` overlap in this call", LET_FIRST, "let k = remove(edit xs, 1); set(edit xs[0], k);"),
        ("set(edit b.sizes[0], pop_one(edit b.sizes)?);", "`edit b.sizes` and `edit b.sizes[0]` overlap in this call", LET_FIRST, "let k = pop_one(edit b.sizes)?; set(edit b.sizes[0], k);"),
        // H2d.
        ("let k = look(us[0], eat_users(take us));", "`take us` and `us[0]` overlap in this call", "write `eat_users(copy(us))`", "let k = look(us[0], eat_users(copy(us)));"),
        ("let k = look(us[0], cut(edit us));", "`edit us` and `us[0]` overlap in this call", "store `copy(us[0])` in a `let` first", "let u = copy(us[0]); let k = look(u, cut(edit us));"),
        // H6a.
        ("let k = xs[grow(edit xs)];", "`edit xs` and `xs` overlap in this index", LET_FIRST, "let i = grow(edit xs); let k = xs[i];"),
        ("xs[remove(edit xs, 0)] = 5;", "`edit xs` and `xs` overlap in this index", LET_FIRST, "let i = remove(edit xs, 0); xs[i] = 5;"),
        // H6b, also with plain elements: the index is checked before the value.
        ("us[0] = remove(edit us, 0);", "`edit us` and `us[0]` overlap in this assignment", LET_FIRST, "let u = remove(edit us, 0); us[0] = take u;"),
        ("xs[0] = remove(edit xs, 0);", "`edit xs` and `xs[0]` overlap in this assignment", LET_FIRST, "let k = remove(edit xs, 0); xs[0] = k;"),
        ("xs[0] = pop_one(edit xs)?;", "`edit xs` and `xs[0]` overlap in this assignment", LET_FIRST, "let k = pop_one(edit xs)?; xs[0] = k;"),
        // The change is in an index of the other argument, or deeper in the same path.
        ("trade(edit xs[0], edit b.sizes[grow(edit xs)]);", "`edit xs` and `edit xs[0]` overlap in this call", LET_FIRST, "let i = grow(edit xs); trade(edit xs[0], edit b.sizes[i]);"),
        ("trade(edit b.sizes[grow(edit xs)], edit xs[0]);", "`edit xs` and `edit xs[0]` overlap in this call", LET_FIRST, "let i = grow(edit xs); trade(edit b.sizes[i], edit xs[0]);"),
        ("let k = len(b.rows[cut(edit b.rows)].name);", "`edit b.rows` and `b.rows` overlap in this index", LET_FIRST, "let i = cut(edit b.rows); let k = len(b.rows[i].name);"),
        ("rename(edit us[cut(edit us)].name, 1);", "`edit us` and `us` overlap in this index", LET_FIRST, "let i = cut(edit us); rename(edit us[i].name, 1);"),
        ("push(edit xs, eat_list(take xs));", "`take xs` and `edit xs` overlap in this call", "write `eat_list(copy(xs))`", "push(edit xs, eat_list(copy(xs)));"),
    ] {
        one(&lists(&format!("  {wrong}")), "C018", 2, message, fix);
        ok(&lists(&format!("  {right}")));
    }
}

/// The inner result in a `let` runs before the whole statement. So an earlier part that reads
/// what the inner `edit` changes needs a `let` before it, or it would see the new value.
/// `tests/check.rs` runs such fixes (`a_fix_for_an_overlap_keeps_the_order`).
#[test]
fn an_earlier_read_is_stored_too() {
    let both = |first: &str| format!("store {first} and the inner result in a `let` each, in this order");
    for (wrong, fix, right) in [
        ("xs[0] = xs[1] + grow(edit xs);", both("`xs[1]`"), "let a = xs[1]; let k = grow(edit xs); xs[0] = a + k;"),
        ("xs[0] = xs[1] * 2 + count(xs) + grow(edit xs);", both("`xs[1] * 2 + count(xs)`"), "let a = xs[1] * 2 + count(xs); let k = grow(edit xs); xs[0] = a + k;"),
        ("let k = xs[1] + xs[grow(edit xs)];", both("`xs[1]`"), "let a = xs[1]; let i = grow(edit xs); let k = a + xs[i];"),
        ("xs[xs[0]] = grow(edit xs);", both("`xs[0]`"), "let i = xs[0]; let k = grow(edit xs); xs[i] = k;"),
        ("set(edit xs[0], xs[1] + grow(edit xs));", both("`xs[1]`"), "let a = xs[1]; let k = grow(edit xs); set(edit xs[0], a + k);"),
        ("set(edit xs[xs[1]], grow(edit xs));", both("`xs[1]`"), "let i = xs[1]; let k = grow(edit xs); set(edit xs[i], k);"),
        ("xs[0] = count(copy(xs)) + pop_one(edit xs)?;", both("`count(copy(xs))`"), "let a = count(copy(xs)); let k = pop_one(edit xs)?; xs[0] = a + k;"),
        // Another variable that both change or read, and three values.
        ("xs[0] = len(b.sizes) + trade_first(edit xs, edit b.sizes);", both("`len(b.sizes)`"), "let a = len(b.sizes); let k = trade_first(edit xs, edit b.sizes); xs[0] = a + k;"),
        ("xs[n] = list [xs[0], n, grow(edit xs)][1];", both("`xs[0]`"), "let a = xs[0]; let k = grow(edit xs); xs[n] = list [a, n, k][1];"),
        // What reads another variable, or is a constant, can stay.
        ("xs[0] = n * 2 + len(b.sizes) + grow(edit xs);", LET_FIRST.to_string(), "let k = grow(edit xs); xs[0] = n * 2 + len(b.sizes) + k;"),
        ("xs[0] = grow(edit xs) + xs[1];", LET_FIRST.to_string(), "let k = grow(edit xs); xs[0] = k + xs[1];"),
        // An earlier change, before the copy of a look.
        ("let k = grow(edit xs) + sum(xs, grow(edit xs));", "store `grow(edit xs)` and `copy(xs)` in a `let` each, in this order".to_string(), "let a = grow(edit xs); let ys = copy(xs); let k = a + sum(ys, grow(edit xs));"),
        // The part runs only sometimes, and the earlier one always.
        (
            "xs[0] = xs[1] + match n { 1 => grow(edit xs), _ => 0 };",
            "store `xs[1]` in a `let` first, then the inner result in a `let` inside an `if`, so that it runs only when it runs now".to_string(),
            "let a = xs[1]; var k = 0; if n == 1 { let j = grow(edit xs); k = j; } xs[0] = a + k;",
        ),
        (
            "while xs[1] + match n { 1 => xs[grow(edit xs)], _ => 0 } < 5 { }",
            "use `while true {`, store `xs[1]` in a `let` at the start of the body, then the inner result in a `let` inside an `if`, so that it runs only when it runs now, and `break` when the condition is false".to_string(),
            "while true { let a = xs[1]; var k = 0; if n == 1 { let i = grow(edit xs); k = xs[i]; } if a + k >= 5 { break; } }",
        ),
        // The part before `&&` is the condition of that `if`.
        ("let is_two = xs[1] == 1 && xs[grow(edit xs)] == 2;", "store the inner result in a `let` inside an `if`, so that it runs only when it runs now".to_string(), "var is_two = false; if xs[1] == 1 { let i = grow(edit xs); is_two = xs[i] == 2; }"),
    ] {
        let tools = "fn trade_first(edit a: List<Int>, edit b: List<Int>) -> Int {\n  push(edit a, len(b));\n  push(edit b, 1);\n  return 1;\n}\nfn sum(read xs: List<Int>, n: Int) -> Int {\n  return len(xs) + n;\n}\n";
        let r = check(&(lists(&format!("  {wrong}")) + tools));
        assert_eq!(r.iter().map(|r| (r.code, r.fix.as_deref())).collect::<Vec<_>>(), [("C018", Some(fix.as_str()))], "{wrong}: {r:#?}");
        ok(&(lists(&format!("  {right}")) + tools));
    }
}

/// A `match` or a loop holds the list as long as a name of it can still look into it. A
/// case without such a name can change it.
#[test]
fn a_list_stays_while_a_name_looks_into_it() {
    let enums = "enum Item {\n  Named { name: Text, size: Int },\n  Empty,\n}\n";
    let program = |body: &str| lists(&format!("  var items = list [Item.Named {{ name: make(), size: 1 }}, Item.Empty];\n  match items[0] {{\n    {body}\n    _ => {{\n    }}\n  }}")) + enums;
    for change in ["push(edit items, Item.Empty);", "pop(edit items);", "items[1] = Item.Empty;", "items = list<Item> [];", "let k = take items;"] {
        let r = check(&program(&format!("Item.Named {{ name }} => {{ {change} let l = len(name); }}")));
        assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C018"], "{change}: {r:#?}");
        ok(&program(&format!("Item.Named {{ size }} => {{ {change} let l = size; }}")));
    }
    let wrong = program("Item.Named { name } => { push(edit items, Item.Empty); }");
    let r = check(&wrong);
    assert_eq!((r[0].code, r[0].fix.as_deref()), ("C018", Some("write `match copy(items[0])`")));
    ok(&wrong.replace("match items[0]", "match copy(items[0])"));
}

/// The exception of O8.1 for lists: the outer place has only fields, so the outer call gets
/// the list after the nested call. A value that the call copies does not overlap either.
#[test]
fn a_nested_call_changes_the_same_list() {
    for right in [
        "push(edit xs, pop_one(edit xs)?);",
        "push(edit b.sizes, pop_one(edit b.sizes)?);",
        "push(edit xs, remove(edit xs, 0));",
        "push(edit us, remove(edit us, 0));",
        "push(edit xs, match pop(edit xs) { Option.Some { value } => value, Option.None => 0 });",
        "insert(edit xs, remove(edit xs, 0), remove(edit xs, 0));",
        "push(edit b.sizes, grow(edit b.sizes) + 1);",
        "push(edit xs, xs[0]);",
        "insert(edit xs, len(xs) - 1, 5);",
        "push(edit us, copy(us[0]));",
        "set(edit xs[0], len(xs));",
    ] {
        ok(&lists(&format!("  {right}")));
    }
}

/// Row H3b and O1: an owned element stays in its list.
#[test]
fn owned_element_is_not_copied() {
    for (wrong, what, right) in [
        ("let u = us[0];", "us[0]", "let u = copy(us[0]);"),
        ("us[0] = us[1];", "us[1]", "us[0] = copy(us[1]);"),
        ("push(edit us, us[0]);", "us[0]", "push(edit us, copy(us[0]));"),
        ("insert(edit us, 0, us[1]);", "us[1]", "insert(edit us, 0, copy(us[1]));"),
        ("let l = list [ss[0]];", "ss[0]", "let l = list [copy(ss[0])];"),
        ("let t = b.rows[0].name;", "b.rows[0].name", "let t = copy(b.rows[0].name);"),
        ("let b2 = Bag { rows: b.rows, sizes: xs };", "", ""),
    ] {
        let program = lists(&format!("  {wrong}"));
        if what.is_empty() {
            assert_eq!(check(&program).iter().map(|r| (r.code, r.fix.as_deref().unwrap_or(""))).collect::<Vec<_>>(), [
                ("C016", "write `take b.rows` to give it away, or `copy(b.rows)`"),
                ("C016", "write `take xs` to give it away, or `copy(xs)`"),
            ]);
            continue;
        }
        one(&program, "C016", 2, &is_owned(what), &format!("write `copy({what})`"));
        ok(&lists(&format!("  {right}")));
    }
    // H3b: a made list ends with the statement, so its element needs a copy too.
    one(&lists("  let u = list [make_user()][0];"), "C016", 2, &is_owned("list [make_user()][0]"), "write `copy(list [make_user()][0])`");
    ok(&lists("  let u = copy(list [make_user()][0]);"));
    // Nothing can be taken out of a list, because its place would have no value.
    let r = parse(&Source::new("t.vet", &lists("  let u = take us[0];"))).expect_err("a wrong `take`");
    assert_eq!((r[0].code, r[0].fix.as_deref()), ("C021", Some("write `copy(us[0])`, or `remove(edit us, 0)` if `us` is a list")));
    ok(&lists("  let u = remove(edit us, 0);"));
}

/// The first report of a program, also if it is a syntax error.
fn first(text: &str) -> (&'static str, String) {
    let r = parse(&Source::new("t.vet", text)).err().unwrap_or_else(|| check(text));
    r.first().map_or(("", String::new()), |r| (r.code, r.fix.clone().unwrap_or_default()))
}

/// What an agent writes from Rust, Python and JavaScript, and what it must write here. The
/// last column follows the fix, and it compiles.
#[test]
fn lists_from_other_languages() {
    let empty = "write `list<Int> []` with the right type for an empty list";
    let mut wrong_fixes = vec![];
    for (wrong, code, fix, right) in [
        ("var v = [];", "C001", empty, "var v = list<Int> []; push(edit v, 1);"),
        // After this fix, the next report is the one of `var v = [];`.
        ("var v: List<Int> = [];", "C001", "remove `: Type`", "var v = list<Int> []; push(edit v, 1);"),
        ("var v = vec![];", "C001", empty, "var v = list<Int> []; push(edit v, 1);"),
        ("var v = Vec::new();", "C001", empty, "var v = list<Int> []; push(edit v, 1);"),
        ("var v = List::new();", "C001", empty, "var v = list<Int> []; push(edit v, 1);"),
        ("var v = Vec::with_capacity(10);", "C001", empty, "var v = list<Int> []; push(edit v, 1);"),
        ("var v = Vec<Int>::new();", "C001", "write `list<Int> []`", "var v = list<Int> []; push(edit v, 1);"),
        ("let v = vec![1, 2];", "C001", "write `list [1, 2]`", "let v = list [1, 2]; let k = len(v);"),
        ("let v = vec!(1, n);", "C001", "write `list [1, n]`", "let v = list [1, n]; let k = len(v);"),
        ("xs = [1, 2];", "C003", "write `list [1, 2]`", "xs = list [1, 2];"),
        ("if xs == [1, 2] { }", "C003", "write `list [1, 2]`", "if xs == list [1, 2] { }"),
        ("if [1, 2] != xs { }", "C003", "write `list [1, 2]`", "if list [1, 2] != xs { }"),
        ("let a = [1, 2]; if a == list [1, 2] { }", "C003", "write `[1, 2]`", "let a = [1, 2]; if a == [1, 2] { }"),
        ("let a = [1, 2]; if a == xs { }", "C003", "write `a[0..len(a)]`", "let a = [1, 2]; if a[0..len(a)] == xs { }"),
        ("var a = [1, 2]; a = list [3, 4];", "C003", "write `[3, 4]`", "var a = [1, 2]; a = [3, 4];"),
        ("let k = count([1, 2]);", "C003", "write `list [1, 2]`", "let k = count(list [1, 2]);"),
        ("let a = [1, 2]; let k = count(a);", "C003", "write `a[0..len(a)]`", "let a = [1, 2]; let k = count(a[0..len(a)]);"),
        ("let a = [make(), make()]; ss = a;", "C003", "write `copy(a[0..len(a)])`", "let a = [make(), make()]; ss = copy(a[0..len(a)]);"),
        ("xs.push(4);", "C001", "write `push(edit xs, 4)`", "push(edit xs, 4);"),
        ("b.sizes.push(n + 1);", "C001", "write `push(edit b.sizes, n + 1)`", "push(edit b.sizes, n + 1);"),
        ("let k = xs.len();", "C001", "write `len(xs)`", "let k = len(xs);"),
        ("let k = xs.length();", "C001", "write `len(xs)`", "let k = len(xs);"),
        ("let k = xs.pop();", "C001", "write `pop(edit xs)`", "let k = pop(edit xs);"),
        ("let k = xs.pop(0);", "C001", "write `remove(edit xs, 0)`", "let k = remove(edit xs, 0);"),
        ("let k = xs.remove(0);", "C001", "write `remove(edit xs, 0)`", "let k = remove(edit xs, 0);"),
        ("xs.insert(0, n);", "C001", "write `insert(edit xs, 0, n)`", "insert(edit xs, 0, n);"),
        ("var ws = list [make()]; insert(edit ws, \"a\", 0);", "C003", "write `insert(edit ws, 0, \"a\")`", "var ws = list [make()]; insert(edit ws, 0, \"a\");"),
        ("var fs = list [1.5]; insert(edit fs, 2.0, len(fs));", "C003", "write `insert(edit fs, len(fs), 2.0)`", "var fs = list [1.5]; insert(edit fs, len(fs), 2.0);"),
        ("var fs = list [1.5]; insert(edit fs, 0, 2);", "C003", "write `2.0`", "var fs = list [1.5]; insert(edit fs, 0, 2.0);"),
        ("var fs = list [1.5]; remove(edit fs, 0.0);", "C003", "write `0`", "var fs = list [1.5]; remove(edit fs, 0);"),
        ("if xs.is_empty() { }", "C001", "write `len(xs) == 0`", "if len(xs) == 0 { }"),
        ("if !xs.is_empty() { }", "C001", "write `(len(xs) == 0)`", "if !(len(xs) == 0) { }"),
        ("let k = xs.get(n);", "C001", "write `xs[n]`, after a check that `n` is less than `len(xs)`", "if n >= 0 && n < len(xs) { let k = xs[n]; }"),
        ("let v = xs.clone();", "C001", "write `copy(xs)`", "let v = copy(xs); let k = len(v);"),
        ("let k = count(&xs);", "C001", "remove the `&`: Vet has no references, and a call never copies a text or a list", "let k = count(xs);"),
        ("append(edit xs, 2);", "C003", "write `push(edit xs, 2)`", "push(edit xs, 2);"),
        ("append(xs, n + 1);", "C003", "write `push(edit xs, n + 1)`", "push(edit xs, n + 1);"),
        ("append(edit b.sizes, xs[0]);", "C003", "write `push(edit b.sizes, xs[0])`", "push(edit b.sizes, xs[0]);"),
        ("append(edit xs, b.sizes);", "C003", "write `for i in 0..len(b.sizes) { push(edit xs, b.sizes[i]); }`", "for i in 0..len(b.sizes) { push(edit xs, b.sizes[i]); }"),
        ("append(edit xs, xs);", "C003", "write `for i in 0..len(xs) { push(edit xs, xs[i]); }`", "for i in 0..len(xs) { push(edit xs, xs[i]); }"),
        ("append(edit xs, list [3, 4]);", "C003", "write `let items = list [3, 4];` and `for i in 0..len(items) { push(edit xs, items[i]); }`", "let items = list [3, 4]; for i in 0..len(items) { push(edit xs, items[i]); }"),
        ("append(edit xs, [3, 4]);", "C003", "write `let items = [3, 4];` and `for i in 0..len(items) { push(edit xs, items[i]); }`", "let items = [3, 4]; for i in 0..len(items) { push(edit xs, items[i]); }"),
        ("for i in 0..2 { append(edit xs, b.sizes); }", "C003", "write `for x in 0..len(b.sizes) { push(edit xs, b.sizes[x]); }`", "for i in 0..2 { for x in 0..len(b.sizes) { push(edit xs, b.sizes[x]); } }"),
        ("append(edit ss, make());", "C003", "write `push(edit ss, make())`", "push(edit ss, make());"),
        ("append(edit ss, ss[0]);", "C003", "write `push(edit ss, copy(ss[0]))`", "push(edit ss, copy(ss[0]));"),
        ("let t = make(); append(edit ss, t);", "C003", "write `push(edit ss, copy(t))`", "let t = make(); push(edit ss, copy(t));"),
        ("let t = make(); append(edit ss, take t);", "C003", "write `push(edit ss, take t)`", "let t = make(); push(edit ss, take t);"),
        ("let more = list [make()]; append(edit ss, more);", "C003", "write `for i in 0..len(more) { push(edit ss, copy(more[i])); }`", "let more = list [make()]; for i in 0..len(more) { push(edit ss, copy(more[i])); }"),
        ("let more = list [make()]; append(edit ss, take more);", "C003", "write `for i in 0..len(more) { push(edit ss, copy(more[i])); }`", "let more = list [make()]; for i in 0..len(more) { push(edit ss, copy(more[i])); }"),
        ("var fs = list [1.5]; append(edit fs, 2);", "C003", "write `push(edit fs, 2)`", "var fs = list [1.5]; push(edit fs, 2.0);"),
        ("let v = List [1, n];", "C001", "write `list [1, n]`", "let v = list [1, n]; let k = len(v);"),
        ("var v = List [];", "C001", empty, "var v = list<Int> []; push(edit v, 1);"),
        ("var v = List<Int> {};", "C001", "write `list<Int> []`", "var v = list<Int> []; push(edit v, 1);"),
        ("var v = Vec<Int> {};", "C001", "write `list<Int> []`", "var v = list<Int> []; push(edit v, 1);"),
        ("var v = List {};", "C001", empty, "var v = list<Int> []; push(edit v, 1);"),
        ("let k = rows(list [[1], [2]]);", "C003", "write `list [list [1], list [2]]`", "let k = rows(list [list [1], list [2]]);"),
        ("let k = rows(list [[1], [2, 3], xs]);", "C003", "write `list [list [1], list [2, 3], xs]`", "let k = rows(list [list [1], list [2, 3], copy(xs)]);"),
        ("let k = rows([[1], [2]]);", "C003", "write `list [list [1], list [2]]`", "let k = rows(list [list [1], list [2]]);"),
        ("let k = rows(list [[], [2]]);", "C001", empty, "let k = rows(list [list<Int> [], list [2]]);"),
        ("push(xs, 4);", "C021", "write `edit xs`", "push(edit xs, 4);"),
        ("push(take xs, 4);", "C021", "write `edit xs`", "push(edit xs, 4);"),
        ("push(edit xs);", "C003", "write `push(edit items, value)`, or `push(edit text, c)`", "push(edit xs, 1);"),
        ("var a = [1, 2]; push(edit a, 3);", "C003", "an array keeps its length: make it a list, such as `list [1, 2]`", "var a = list [1, 2]; push(edit a, 3);"),
    ] {
        let got = first(&lists(&format!("  {wrong}")));
        if got != (code, fix.to_string()) {
            wrong_fixes.push(format!("{wrong}\n   got {got:?}\n  want {:?}", (code, fix)));
        }
        let r = first(&lists(&format!("  {right}")));
        if !r.0.is_empty() {
            wrong_fixes.push(format!("the right form `{right}` gives {r:?}"));
        }
    }
    assert!(wrong_fixes.is_empty(), "{}", wrong_fixes.join("\n"));
    // The types of a function.
    for (wrong, code, fix, right) in [
        ("read v: Vec<Int>", "C002", "write `List<Int>`", "read v: List<Int>"),
        ("read v: [Int]", "C001", "write `List<Int>`", "read v: List<Int>"),
        ("v: List<Int>", "C021", "write `read v: ..` to look, `edit` to change it, or `take` to own it", "read v: List<Int>"),
        // Then the report is the one of the row above.
        ("v: &List<Int>", "C001", "remove the `&`: Vet has no references, and a call never copies a text or a list", "read v: List<Int>"),
    ] {
        let program = |param: &str| format!("fn f({param}) -> Int {{\n  return len(v);\n}}\n");
        assert_eq!(first(&program(wrong)), (code, fix.to_string()), "{wrong}");
        ok(&program(right));
    }
}

/// The forms of other languages for a loop over elements and for a part. As above, the last
/// column follows the fix, and it compiles.
#[test]
fn loops_and_parts_from_other_languages() {
    let mut wrong_fixes = vec![];
    for (wrong, code, fix, right) in [
        ("for x in &xs { set(edit n2, x); }", "C001", "remove the `&`: a loop only looks at its value", "for x in xs { set(edit n2, x); }"),
        ("for x in &mut xs[a[0]..n] { set(edit x, 1); }", "C001", "loop over `a[0]..n` and change `xs[i]`", "for i in a[0]..n { set(edit xs[i], 1); }"),
        ("var g = list [xs]; for i in 0..1 { for x in &mut g[i] { set(edit x, 1); } }", "C001", "loop over `0..len(g[i])` and change `g[i][j]`", "var g = list [copy(xs)]; for i in 0..1 { for j in 0..len(g[i]) { set(edit g[i][j], 1); } }"),
        ("for x in &mut make_all() { }", "C001", "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`", "for x in list [1] { }"),
        ("for x in &xs[1..3] { set(edit n2, x); }", "C001", "remove the `&`: a part is not copied. To keep it, write `copy(..)`", "for x in xs[1..3] { set(edit n2, x); }"),
        ("for x in &mut xs { set(edit x, 1); }", "C001", "loop over `0..len(xs)` and change `xs[i]`", "for i in 0..len(xs) { set(edit xs[i], 1); }"),
        ("for u in &mut b.rows { u.age = 1; }", "C001", "loop over `0..len(b.rows)` and change `b.rows[i]`", "for i in 0..len(b.rows) { b.rows[i].age = 1; }"),
        ("for x in &mut xs[1..n] { set(edit x, 1); }", "C001", "loop over `1..n` and change `xs[i]`", "for i in 1..n { set(edit xs[i], 1); }"),
        ("for x in xs.iter() { set(edit n2, x); }", "C001", "write `for x in xs`: a loop needs no iterator", "for x in xs { set(edit n2, x); }"),
        ("for u in b.rows.iter() { set(edit n2, u.age); }", "C001", "write `for u in b.rows`: a loop needs no iterator", "for u in b.rows { set(edit n2, u.age); }"),
        ("for x in xs[1..3].iter() { }", "C001", "write `for x in xs[1..3]`: a loop needs no iterator", "for x in xs[1..3] { }"),
        ("for x in xs.into_iter() { }", "C001", "write `for x in xs`: a loop needs no iterator", "for x in xs { }"),
        ("for x in xs.iter_mut() { set(edit x, 1); }", "C001", "loop over `0..len(xs)` and use `xs[i]`", "for i in 0..len(xs) { set(edit xs[i], 1); }"),
        ("for x in xs.iter().rev() { set(edit n2, x); }", "C001", "write `for i in 0..len(xs)`, and use `xs[len(xs) - 1 - i]` for `x`", "for i in 0..len(xs) { set(edit n2, xs[len(xs) - 1 - i]); }"),
        ("var g = list [xs]; for i in 0..1 { for x in g[i].iter().rev() { } }", "C001", "write `for j in 0..len(g[i])`, and use `g[i][len(g[i]) - 1 - j]` for `x`", "var g = list [copy(xs)]; for i in 0..1 { for j in 0..len(g[i]) { let x = g[i][len(g[i]) - 1 - j]; } }"),
        ("var g = list [xs]; for i in 0..1 { for x in g[i].iter_mut() { set(edit x, 1); } }", "C001", "loop over `0..len(g[i])` and use `g[i][j]`", "var g = list [copy(xs)]; for i in 0..1 { for j in 0..len(g[i]) { set(edit g[i][j], 1); } }"),
        ("for x in xs.iter_mut().rev() { set(edit x, 1); }", "C001", "write `for i in 0..len(xs)`, and use `xs[len(xs) - 1 - i]` for `x`", "for i in 0..len(xs) { set(edit xs[len(xs) - 1 - i], 1); }"),
        ("let k = xs.iter().rev().max();", "C001", "write `for i in 0..len(xs)`, and use `xs[len(xs) - 1 - i]`, and do the rest in the loop", "var k = 0; for i in 0..len(xs) { if xs[len(xs) - 1 - i] > k { k = xs[len(xs) - 1 - i]; } }"),
        ("for x in xs[1..n].iter().rev() { }", "C001", "write `for i in 0..len(xs[1..n])`, and use `xs[n - 1 - i]` for `x`", "for i in 0..len(xs[1..n]) { let x = xs[n - 1 - i]; }"),
        ("for x in make_all().iter().rev() { }", "C001", "store the list in a `let` first. Then write `for i in 0..len(..)`, and use an index from the end for `x`", "let all = list [1]; for i in 0..len(all) { let x = all[len(all) - 1 - i]; }"),
        ("for i in (0..3).rev() { set(edit n2, i); }", "C001", "write `for j in 0..3`, and use `3 - 1 - j` for `i`", "for j in 0..3 { set(edit n2, 3 - 1 - j); }"),
        ("for i in (1..n).rev() { }", "C001", "write `for j in 1..n`, and use `1 + n - 1 - j` for `i`", "for j in 1..n { let i = 1 + n - 1 - j; }"),
        ("for i in (0..=n).rev() { }", "C001", "write `for j in 0..n + 1`, and use `n - j` for `i`", "for j in 0..n + 1 { let i = n - j; }"),
        ("for i in (0..n) { }", "C001", "write `for i in 0..n`", "for i in 0..n { }"),
        ("for x in xs.iter().skip(1) { }", "C001", "Vet has no iterators: loop with `for x in xs`, and do the rest in the loop", "for x in xs { }"),
        ("let k = xs.iter().sum();", "C001", "Vet has no iterators: loop with `for item in xs`, and do the rest in the loop", "var k = 0; for item in xs { k = k + item; }"),
        ("for (i, x) in xs.iter().enumerate() { set(edit n2, i + x); }", "C001", "write `for i in 0..len(xs)`, and use `xs[i]` for `x`", "for i in 0..len(xs) { set(edit n2, i + xs[i]); }"),
        ("for (i, u) in b.rows.iter().enumerate() { set(edit n2, i + len(u.name)); }", "C001", "write `for i in 0..len(b.rows)`, and use `b.rows[i]` for `u`", "for i in 0..len(b.rows) { set(edit n2, i + len(b.rows[i].name)); }"),
        ("for (i, x) in xs[1..3].iter().enumerate() { }", "C001", "write `for i in 0..len(xs[1..3])`, and use `xs[1 + i]` for `x`", "for i in 0..len(xs[1..3]) { let x = xs[1 + i]; }"),
        ("for i, x in enumerate(xs) { set(edit n2, i + x); }", "C001", "write `for i in 0..len(xs)`, and use `xs[i]` for `x`", "for i in 0..len(xs) { set(edit n2, i + xs[i]); }"),
        ("for (i, x) in make_all().iter().enumerate() { }", "C001", "store the list in a `let` first. Then write `for i in 0..len(..)`, and use an index for `x`", "let all = list [1]; for i in 0..len(all) { let x = all[i]; }"),
        ("for c in us[0].name.chars().rev() { }", "C001", "start with `var items = list<Int> [];`, write `for c in us[0].name { push(edit items, c); }`, and read `items` from its end", "var items = list<Int> []; for c in us[0].name { push(edit items, c); } for i in 0..len(items) { let c = items[len(items) - 1 - i]; }"),
        ("for c in us[0].name.bytes().rev() { }", "C001", "loop over `0..len(us[0].name)` and use `byte_at(us[0].name, len(us[0].name) - 1 - i)`", "for i in 0..len(us[0].name) { let c = byte_at(us[0].name, len(us[0].name) - 1 - i); }"),
        ("for (i, c) in us[0].name.chars().rev().enumerate() { }", "C001", "write `for c in us[0].name`, and count `i` in a `var`. Then do in the loop what `rev` does", "var i = 0; for c in us[0].name { i = i + 1; }"),
        ("for (i, c) in us[0].name.chars().enumerate() { }", "C001", "write `for c in us[0].name`, and count `i` in a `var`", "var i = 0; for c in us[0].name { i = i + 1; }"),
        ("for (i, c) in us[0].name.bytes().enumerate() { }", "C001", "write `for i in 0..len(us[0].name)`, and use `byte_at(us[0].name, i)` for `c`", "for i in 0..len(us[0].name) { let c = byte_at(us[0].name, i); }"),
        ("for (i, x) in xs.iter().enumerate().skip(1) { set(edit n2, i + x); }", "C001", "write `for i in 0..len(xs)`, and use `xs[i]` for `x`. Then do in the loop what `skip` does", "for i in 0..len(xs) { if i >= 1 { set(edit n2, i + xs[i]); } }"),
        ("for (i, x) in xs.iter().rev().enumerate() { }", "C001", "write `for i in 0..len(xs)`, and use `xs[i]` for `x`. Then do in the loop what `rev` does", "for i in 0..len(xs) { let x = xs[len(xs) - 1 - i]; }"),
        ("for (i, _) in xs.iter().enumerate() { }", "C001", "write `for i in 0..len(xs)`", "for i in 0..len(xs) { }"),
        ("for (_, x) in xs.iter().enumerate() { }", "C001", "write `for x in xs`", "for x in xs { }"),
        ("for i, x in enumerate(xs, 1) { }", "C001", "write `for i in 0..len(xs)`, and use `xs[i]` for `x`, and `i + 1` for `i`", "for i in 0..len(xs) { let x = xs[i]; let k = i + 1; }"),
        ("for (a1, b1) in xs.iter().zip(b.sizes.iter()) { set(edit n2, a1 + b1); }", "C001", "write `for i in 0..len(xs) { if i >= len(b.sizes) { break; } .. }`, and use `xs[i]` for `a1` and `b.sizes[i]` for `b1`", "for i in 0..len(xs) { if i >= len(b.sizes) { break; } set(edit n2, xs[i] + b.sizes[i]); }"),
        ("for a1, b1 in zip(xs, b.sizes) { }", "C001", "write `for i in 0..len(xs) { if i >= len(b.sizes) { break; } .. }`, and use `xs[i]` for `a1` and `b.sizes[i]` for `b1`", "for i in 0..len(xs) { if i >= len(b.sizes) { break; } let k = xs[i] + b.sizes[i]; }"),
        ("for (a1, b1) in make_all().iter().zip(xs) { }", "C001", "store both lists in a `let` each, and use one index for `a1` and `b1`", "let all = list [1]; for i in 0..len(all) { if i >= len(xs) { break; } let k = all[i] + xs[i]; }"),
        // Without a right form, there is no fix.
        ("for i in (0..).rev() { }", "C001", "", ""),
        ("for i in (..) { }", "C001", "", ""),
        ("for (x in ", "C001", "", ""),
        ("for (x of ) { }", "C001", "", ""),
        ("for x: Int in xs { }", "C001", "write `for x in xs`: the type follows from the value", "for x in xs { }"),
        ("for (x in xs) { }", "C001", "write `for x in xs`", "for x in xs { }"),
        ("for x of xs { }", "C001", "write `for x in xs`", "for x in xs { }"),
        ("for (const x of xs) { }", "C001", "write `for x in xs`", "for x in xs { }"),
        ("let k = count(xs[1:3]);", "C001", "write `xs[1..3]`", "let k = count(xs[1..3]);"),
        ("let k = count(xs[1:]);", "C001", "write `xs[1..len(xs)]`", "let k = count(xs[1..len(xs)]);"),
        ("let k = count(xs[:n]);", "C001", "write `xs[0..n]`", "let k = count(xs[0..n]);"),
        ("for (a, b) in pairs { }", "C001","a loop has one name: write `for item in pairs`, and read the parts from `item`", "for item in us { let k = item.age; }"),
        ("for i in 0..xs.len() { }", "C001", "write `len(xs)`", "for i in 0..len(xs) { }"),
        ("let k = count(&xs[1..3]);", "C001", "remove the `&`: a part is not copied. To keep it, write `copy(..)`", "let k = count(xs[1..3]);"),
        ("let k = count(xs[1..]);", "C001", "write `xs[1..len(xs)]`", "let k = count(xs[1..len(xs)]);"),
        ("let k = count(xs[..n]);", "C001", "write `xs[0..n]`", "let k = count(xs[0..n]);"),
        ("let k = count(xs[..]);", "C001", "write `xs[0..len(xs)]`", "let k = count(xs[0..len(xs)]);"),
        ("let k = count(xs[1..=2]);", "C001", "write `1..3`: the end is behind the last one", "let k = count(xs[1..3]);"),
        ("let k = count(xs[..=n]);", "C001", "write `0..n + 1`: the end is behind the last one", "let k = count(xs[0..n + 1]);"),
        ("let k = count(xs[1..=n - 1]);", "C001", "write `1..n - 1 + 1`: the end is behind the last one", "let k = count(xs[1..n - 1 + 1]);"),
        ("for i in 1..=n { }", "C001", "write `1..n + 1`: the end is behind the last one", "for i in 1..n + 1 { }"),
        ("for t in take ts { let l = len(t); }", "C021", "remove `take`", "for t in ts { let l = len(t); }"),
        ("for x in n { }", "C003", "write `0..n`", "for x in 0..n { }"),
        ("for x in us[0] { }", "C003", "", ""),
        ("for w in take ss { let l = len(w); }", "C021", "remove `take`", "for w in ss { let l = len(w); }"),
        ("let part = xs[0..2];", "C016", "write `copy(xs[0..2])`", "let part = copy(xs[0..2]); let k = len(part);"),
        ("let part = a[0..2];", "C016", "write `copy(a[0..2])`", "let part = copy(a[0..2]); let k = len(part);"),
        ("let k = eat_list(xs[0..2]);", "C016", "write `copy(xs[0..2])`", "let k = eat_list(copy(xs[0..2]));"),
        ("let k = eat_list(take xs[0..2]);", "C021", "write `copy(xs[0..2])`", "let k = eat_list(copy(xs[0..2]));"),
        ("let k = xs[0..2][1];", "C001", "read from the whole value, or store `copy(xs[0..2])` in a `let` first", "let part = copy(xs[0..2]); let k = part[1];"),
        ("xs[0..1] = list [4];", "C001", "change its elements one by one, or build a new value and assign it to the whole variable", "xs = list [4, xs[1]];"),
        ("let k = us[0].age[0..1];", "C003", "", ""),
    ] {
        let program = |line: &str| lists(&format!("  var n2 = 0; var a = [1, 2, 3]; let ts = [make(), make()];\n  {line}")) + "fn fixed() -> [Int; 3] {\n  return [1, 2, 3];\n}\n";
        let got = first(&program(wrong));
        if got != (code, fix.to_string()) {
            wrong_fixes.push(format!("{wrong}\n   got {got:?}\n  want {:?}", (code, fix)));
        }
        let r = first(&program(right));
        if !r.0.is_empty() {
            wrong_fixes.push(format!("the right form `{right}` gives {r:?}"));
        }
    }
    assert!(wrong_fixes.is_empty(), "{}", wrong_fixes.join("\n"));
}

// ---------------------------------------------------------------- loops over elements, parts of lists

const USE_INDEX: &str = "loop over `0..len(xs)` and use the index";

/// O8.4: growth and an end of the list free what the loop reads, and an index loop does
/// what is meant if the list only grows. If it can get shorter, a copy does.
#[test]
fn list_cannot_change_in_its_own_loop() {
    let program = |on: &str, name: &str, inside: &str| lists(&format!("  var a = [1, 2, 3]; var bags = list [make_bag()];\n  for {name} in {on} {{\n    {inside}\n  }}"));
    let copy =|of: &str| format!("loop over `copy({of})`");
    let index = |of: &str| format!("loop over `0..len({of})` and use the index");
    // What the loop is over, the change, the place that changes, the fix, and the loop after it.
    for (on, inside, changed, fix, right) in [
        ("xs", "push(edit xs, x);", "xs", USE_INDEX.to_string(), "for i in 0..len(xs) { push(edit xs, xs[i]); }"),
        ("xs", "xs[0] = x;", "xs[0]", USE_INDEX.to_string(), "for i in 0..len(xs) { xs[0] = xs[i]; }"),
        ("xs", "set(edit xs[0], x);", "xs[0]", USE_INDEX.to_string(), "for i in 0..len(xs) { set(edit xs[0], xs[i]); }"),
        ("xs", "push(edit b.sizes, grow(edit xs));", "xs", copy("xs"), "for x in copy(xs) { push(edit b.sizes, grow(edit xs)); }"),
        ("xs", "pop(edit xs);", "xs", copy("xs"), "for x in copy(xs) { pop(edit xs); }"),
        ("xs", "remove(edit xs, 0);", "xs", copy("xs"), "for x in copy(xs) { remove(edit xs, 0); }"),
        ("xs", "insert(edit xs, 0, x);", "xs", copy("xs"), "for x in copy(xs) { insert(edit xs, 0, x); }"),
        ("xs", "xs = list [x];", "xs", copy("xs"), "for x in copy(xs) { xs = list [x]; }"),
        ("xs", "if grow(edit xs) > x { }", "xs", copy("xs"), "for x in copy(xs) { if grow(edit xs) > x { } }"),
        ("xs", "while pop_one(edit xs)? > x { }", "xs", copy("xs"), "for x in copy(xs) { while pop_one(edit xs)? > x { } }"),
        ("us", "rename(edit us[0].name, 1);", "us[0].name", index("us"), "for i in 0..len(us) { rename(edit us[0].name, 1); }"),
        ("us", "us[0].age = x.age;", "us[0].age", index("us"), "for i in 0..len(us) { us[0].age = us[i].age; }"),
        ("us", "push(edit us, make_user());", "us", index("us"), "for i in 0..len(us) { push(edit us, make_user()); }"),
        ("us", "for t in ss { let k = cut(edit us); }", "us", copy("us"), "for x in copy(us) { for t in ss { let k = cut(edit us); } }"),
        ("b.rows", "push(edit b.rows, copy(x));", "b.rows", index("b.rows"), "for i in 0..len(b.rows) { push(edit b.rows, copy(b.rows[i])); }"),
        ("b.rows", "b = make_bag();", "b", copy("b.rows"), "for x in copy(b.rows) { b = make_bag(); }"),
        ("us[0].name", "us = list<User> [];", "us", copy("us[0].name"), "for x in copy(us[0].name) { us = list<User> []; }"),
        // With `n` too large, a loop over `0..n` would first change the list, or never stop
        // with the R003 of the part.
        ("xs[0..n]", "push(edit xs, x);", "xs", copy("xs[0..n]"), "for x in copy(xs[0..n]) { push(edit xs, x); }"),
        ("xs[0..n]", "pop(edit xs);", "xs", copy("xs[0..n]"), "for x in copy(xs[0..n]) { pop(edit xs); }"),
        ("a[1..3]", "a[0] = x;", "a[0]", copy("a[1..3]"), "for x in copy(a[1..3]) { a[0] = x; }"),
        ("a", "a[0] = x;", "a[0]", index("a"), "for i in 0..len(a) { a[0] = a[i]; }"),
        ("a", "swap(edit a, 0, x);", "a", index("a"), "for i in 0..len(a) { swap(edit a, 0, a[i]); }"),
        // A plain array has no `copy`.
        ("a", "a = [x, x, x];", "a", "store `a` in a `let` before the loop, and loop over that".to_string(), "let all = a; for x in all { a = [x, x, x]; }"),
        ("xs", "swap(edit xs, 0, x);", "xs", USE_INDEX.to_string(), "for i in 0..len(xs) { swap(edit xs, 0, xs[i]); }"),
        ("xs", "zero(edit xs[0..1]);", "xs[0..1]", USE_INDEX.to_string(), "for i in 0..len(xs) { zero(edit xs[0..1]); }"),
        ("xs", "zero(edit xs);", "xs", USE_INDEX.to_string(), "for i in 0..len(xs) { zero(edit xs); }"),
        // Three steps and more.
        ("bags[0].rows", "push(edit bags[0].rows, make_user());", "bags[0].rows", index("bags[0].rows"), "for i in 0..len(bags[0].rows) { push(edit bags[0].rows, make_user()); }"),
        ("bags[0].rows", "bags[0].rows[0].age = 1;", "bags[0].rows[0].age", index("bags[0].rows"), "for i in 0..len(bags[0].rows) { bags[0].rows[0].age = 1; }"),
        ("bags[0].rows[0].name", "rename(edit bags[0].rows[0].name, 1);", "bags[0].rows[0].name", copy("bags[0].rows[0].name"), "for c in copy(bags[0].rows[0].name) { rename(edit bags[0].rows[0].name, 1); }"),
        ("a[1..3]", "a = [x, x, x];", "a", copy("a[1..3]"), "for x in copy(a[1..3]) { a = [x, x, x]; }"),
    ] {
        let what = if changed == on { "it".to_string() } else { format!("`{on}`") };
        one(&program(on, "x", inside), "C018", 4, &format!("`{changed}` cannot change while the `for` on line 3 reads {what}"), &fix);
        ok(&lists(&format!("  var a = [1, 2, 3]; var bags = list [make_bag()];\n  {right}")));
    }
    // One loop gets one fix: with a `pop` in the loop, an index is wrong for the `push` too.
    for inside in ["push(edit xs, x);\n    pop(edit xs);", "if x > 1 {\n      pop(edit xs);\n    }\n    xs[0] = x;", "if grow(edit xs) > 1 { }\n    push(edit xs, 1);"] {
        let r = check(&program("xs", "x", inside));
        assert_eq!(r.iter().map(|r| (r.code, r.fix.clone().unwrap_or_default())).collect::<Vec<_>>(), vec![("C018", copy("xs")); r.len()], "{inside}");
        assert!(r.len() >= 2, "{inside}: {r:#?}");
        ok(&program("copy(xs)", "x", inside));
    }
    let take =|inside: &str| program("us", "x", inside);
    one(&take("let k = eat_users(take us);\n    break;"), "C018", 4, "`us` cannot change while the `for` on line 3 reads it", "write `eat_users(copy(us))`");
    ok(&take("let k = eat_users(copy(us));\n    break;"));
    // Row N9: the name and the list go into one call.
    let pair = "fn pair(x: Int, take xs: List<Int>) -> Int {\n  return x + len(xs);\n}\n";
    let n9 = |list: &str| format!("fn f(take xs: List<Int>) -> Int {{\n  for x in xs {{\n    return pair(x, {list});\n  }}\n  return 1;\n}}\n{pair}");
    one(&n9("take xs"), "C018", 3, "`xs` cannot change while the `for` on line 2 reads it", "write `pair(x, copy(xs))`");
    ok(&n9("copy(xs)"));
    // Through a name of a loop or a pattern that looks into the list.
    one(&lists("  var grid = list [list [1], list [2]];\n  for row in grid {\n    for x in row {\n      push(edit grid, list [x]);\n    }\n  }"), "C018", 5, "`grid` cannot change while the `for` on line 3 reads it", &index("grid"));
    ok(&lists("  var grid = list [list [1], list [2]];\n  for j in 0..len(grid) {\n    for x in copy(grid[j]) {\n      push(edit grid, list [x]);\n    }\n  }"));
}

/// The loop protects only what it reads, and only as long as it runs.
#[test]
fn an_other_field_can_change_in_the_loop() {
    ok(&lists("  for u in b.rows {\n    push(edit b.sizes, u.age); push(edit xs, len(u.name)); push(edit us, copy(u));\n  }\n  push(edit b.rows, make_user()); b = make_bag();"));
    ok(&lists("  for u in copy(b.rows) {\n    b = make_bag();\n  }\n  for u in (take b.rows)[0..1] {\n    b.rows = list<User> [];\n  }"));
    ok(&lists("  for x in xs {\n    if x == n {\n      return x;\n    }\n  }\n  xs = list<Int> []; let k = eat_list(take xs);"));
    // The whole variable can leave the function, because nothing reads it after that.
    ok("fn f(take xs: List<Int>, key: Int) -> List<Int> {\n  for x in xs {\n    if x == key {\n      return xs;\n    }\n  }\n  return xs;\n}\n");
    ok(&typed("  for k in l.sizes[0..2] {\n    append(edit l.note, to_text(k)); l.state = State.Empty;\n  }\n  return 1;"));
}

/// The name of an element never changes, and an owned one only looks (O7).
#[test]
fn the_name_of_an_element_only_looks() {
    let set = |name: &str| format!("`{name}` is set by a loop or a pattern, so it cannot change");
    // Row F2. Each fix leads to a program that compiles and changes the list.
    for (wrong, name, fix, right) in [
        ("for p in us { p.age = 0; }", "p", "loop over `0..len(us)` and change `us[i].age`", "for i in 0..len(us) { us[i].age = 0; }"),
        ("for x in xs { x = x + 1; }", "x", "loop over `0..len(xs)` and change `xs[i]`", "for i in 0..len(xs) { xs[i] = xs[i] + 1; }"),
        ("for t in ss { append(edit t, \"!\"); }", "t", "loop over `0..len(ss)` and change `ss[i]`", "for i in 0..len(ss) { append(edit ss[i], \"!\"); }"),
        ("for u in b.rows { rename(edit u.name, 1); }", "u", "loop over `0..len(b.rows)` and change `b.rows[i].name`", "for i in 0..len(b.rows) { rename(edit b.rows[i].name, 1); }"),
        ("for x in xs[1..n] { x = 0; }", "x", "loop over `1..n` and change `xs[i]`", "for i in 1..n { xs[i] = 0; }"),
        ("for x in a[0..3] { x = 0; }", "x", "loop over `0..3` and change `a[i]`", "for i in 0..3 { a[i] = 0; }"),
        ("for i in 0..2 { for x in xs { x = i; } }", "x", "loop over `0..len(xs)` and change `xs[y]`", "for i in 0..2 { for y in 0..len(xs) { xs[y] = i; } }"),
        ("let ls = list [1]; for x in ls { x = 0; }", "x", "write `var ls` on line 2, loop over `0..len(ls)` and change `ls[i]`", "var ls = list [1]; for i in 0..len(ls) { ls[i] = 0; }"),
        // Nobody can change these, so a copy is what is left.
        ("for u in list [make_user()] { u.age = 1; }", "u", "copy it first: `var new_u = copy(u);`", "for u in list [make_user()] { var new_u = copy(u); new_u.age = 1; }"),
        ("for x in copy(xs) { x = 1; }", "x", "copy it first: `var new_x = x;`", "for x in copy(xs) { var new_x = x; new_x = 1; }"),
        // In a list of lists, the first fix leads to the second report.
        ("var g = list [list [1]]; for row in g { for x in row { x = 0; } }", "x", "loop over `0..len(row)` and change `row[i]`", "var g = list [list [1]]; for row in g { for i in 0..len(row) { let k = row[i]; } }"),
        ("var g = list [list [1]]; for row in g { for i in 0..len(row) { row[i] = 0; } }", "row", "loop over `0..len(g)` and change `g[x][i]`", "var g = list [list [1]]; for x in 0..len(g) { for i in 0..len(g[x]) { g[x][i] = 0; } }"),
    ] {
        let program = |line: &str| lists(&format!("  var a = [1, 2, 3]; {line}"));
        one(&program(wrong), "C009", 2, &set(name), fix);
        ok(&program(right));
    }
    // A parameter: the caller must see the change.
    let param = |mode: &str, body: &str| format!("fn f({mode} us: List<User>) -> Int {{\n  {body}\n  return 1;\n}}\n{TYPES}");
    one(&param("read", "for u in us { u.age = 1; }"), "C009", 2, &set("u"), "declare `edit us: List<User>`, loop over `0..len(us)` and change `us[i].age`");
    ok(&param("edit", "for i in 0..len(us) { us[i].age = 1; }"));
    // The caller has given this list away, but the function can still return it.
    let own = |body: &str| format!("fn f(take us: List<User>, take b: Bag, a: [Int; 3]) -> List<User> {{\n  {body}\n}}\n{TYPES}{LIST_TOOLS}");
    for (wrong, name, fix, right) in [
        ("for u in us { u.age = 1; } return us;", "u", "write `var new_us = take us;`, loop over `0..len(new_us)` and change `new_us[i].age`", "var new_us = take us; for i in 0..len(new_us) { new_us[i].age = 1; } return new_us;"),
        ("for u in us[1..len(us)] { u.age = 1; } return us;", "u", "write `var new_us = take us;`, loop over `1..len(new_us)` and change `new_us[i].age`", "var new_us = take us; for i in 1..len(new_us) { new_us[i].age = 1; } return new_us;"),
        ("for u in b.rows { u.age = 1; } return take b.rows;", "u", "write `var new_b = take b;`, loop over `0..len(new_b.rows)` and change `new_b.rows[i].age`", "var new_b = take b; for i in 0..len(new_b.rows) { new_b.rows[i].age = 1; } return take new_b.rows;"),
        ("for x in a[0..3] { x = 1; } return us;", "x", "declare `edit a: [Int; 3]` to change it for the caller, or write `var new_a = a;`, loop over `0..3` and change `new_a[i]`", "var new_a = a; for i in 0..3 { new_a[i] = 1; } return us;"),
    ] {
        one(&own(wrong), "C009", 2, &set(name), fix);
        ok(&own(right));
    }
    // An owned element only looks, and a plain one is a copy.
    one(&lists("  for u in us { let v = u; }"), "C016", 2, &is_owned("u"), "write `copy(u)`");
    one(&lists("  for u in us { let v = u.name; }"), "C016", 2, &is_owned("u.name"), "write `copy(u.name)`");
    one(&lists("  for u in us { let k = eat_user(take u); }"), "C021", 2, "`u` looks into another value, so it cannot be given away", "write `copy(u)`");
    one(&lists("  for u in us { let k = eat(take u.name); }"), "C021", 2, "`u` looks into another value, so it cannot be given away", "write `copy(u.name)`");
    one(&lists("  for x in xs { let k = take x; }"), "C021", 2, "`x` is plain, so it is copied", "remove `take`");
    ok(&lists("  for u in us { let v = copy(u); let k = eat_user(copy(u)); let l = eat(copy(u.name)); let c = count_users(us); }\n  for x in xs { let k = x; set(edit b.sizes[0], x); }"));
    // Only the name of a loop over a text is a character.
    one(&lists("  for x in xs { let k = len(x); }"), "C003", 2, "`len` takes an array, a list or a text, not `Int`", "");
    one(&lists("  for x in xs { let k = eat(x); }"), "C003", 2, "expected `Text`, found `Int`", "write `to_text(x)`");
}

/// O9: a part looks at its list, so nobody can change it, and only a copy can be kept.
#[test]
fn list_part_cannot_be_edited() {
    let program = |line: &str| lists(&format!("  var a = [1, 2, 3];\n  {line}"));
    // The change of a copy does not reach the list, so the fix first names the way that does.
    let keep = |part: &str| format!("if `grow` keeps the length, declare `edit xs: [Int]` in it. If not, store `copy({part})` in a `var` first, and pass that with `edit`");
    let store = |part: &str| format!("store `copy({part})` in a `var` first, and pass that with `edit`");
    for (wrong, part, what, fix, right) in [
        ("let k = grow(edit xs[0..2]);", "xs[0..2]", "a list", keep("xs[0..2]"), "var part = copy(xs[0..2]); let k = grow(edit part);"),
        ("let k = grow(edit a[0..2]);", "a[0..2]", "an array", keep("a[0..2]"), "var part = copy(a[0..2]); let k = grow(edit part);"),
        ("push(edit b.sizes[0..n], 1);", "b.sizes[0..n]", "a list", store("b.sizes[0..n]"), "var part = copy(b.sizes[0..n]); push(edit part, 1);"),
    ] {
        one(&program(wrong), "C021", 3, &format!("`{part}` is a part of {what}, so its length cannot change"), &fix);
        ok(&program(right));
    }
    one(&program("push(xs[0..2], 1);"), "C021", 3, "`push` changes `xs[0..2]`", "store `copy(xs[0..2])` in a `var` first, and pass that with `edit`");
    one(&program("let k = count(xs[0..true]);"), "C003", 3, "expected `Int`, found `Bool`", "");
    one(&program("let k = count(n[0..1]);"), "C003", 3, "only an array, a list or a text has parts, found `Int`", "");
}

/// O8 for parts, also of plain arrays, because a part points to their elements.
#[test]
fn a_change_ends_a_part_of_a_list() {
    let store = |part: &str| format!("store `copy({part})` in a `let` first");
    let tools = "fn both(read xs: List<Int>, n: Int) -> Int {\n  return len(xs) + n;\n}\nfn reset(edit a: [Int; 3]) -> Int {\n  a = [0, 0, 0];\n  return 1;\n}\nfn add_all(edit xs: List<Int>, read more: List<Int>) {\n  for x in more {\n    push(edit xs, x);\n  }\n}\nfn reset_and(edit a: [Int; 3], read xs: List<Int>) -> Int {\n  a = [0, 0, 0];\n  return len(xs);\n}\n";
    for (wrong, message, fix, right) in [
        // The second form of row H6a.
        ("let k = count(xs[0..grow(edit xs)]);", "`edit xs` and `xs` overlap in this part", LET_FIRST.to_string(), "let n1 = grow(edit xs); let k = count(xs[0..n1]);"),
        ("let k = count(xs[grow(edit xs)..1]);", "`edit xs` and `xs` overlap in this part", LET_FIRST.to_string(), "let n1 = grow(edit xs); let k = count(xs[n1..1]);"),
        ("let k = count(a[0..reset(edit a)]);", "`edit a` and `a` overlap in this part", LET_FIRST.to_string(), "let n1 = reset(edit a); let k = count(a[0..n1]);"),
        ("for x in xs[0..grow(edit xs)] { }", "`edit xs` and `xs` overlap in this part", LET_FIRST.to_string(), "let n1 = grow(edit xs); for x in xs[0..n1] { }"),
        ("for x in a[0..reset(edit a)] { }", "`edit a` and `a` overlap in this part", LET_FIRST.to_string(), "let n1 = reset(edit a); for x in a[0..n1] { }"),
        ("let k = both(xs[0..2], grow(edit xs));", "`edit xs` and `xs[0..2]` overlap in this call", store("xs[0..2]"), "let part = copy(xs[0..2]); let k = both(part, grow(edit xs));"),
        ("let k = both(a[0..2], reset(edit a));", "`edit a` and `a[0..2]` overlap in this call", store("a[0..2]"), "let part = copy(a[0..2]); let k = both(part, reset(edit a));"),
        ("let k = both(xs[0..2], eat_list(take xs));", "`take xs` and `xs[0..2]` overlap in this call", "write `eat_list(copy(xs))`".to_string(), "let k = both(xs[0..2], eat_list(copy(xs)));"),
        ("add_all(edit xs, xs[0..1]);", "`edit xs` and `xs[0..1]` overlap in this call", store("xs[0..1]"), "let part = copy(xs[0..1]); add_all(edit xs, part);"),
        ("let k = reset_and(edit a, a[0..2]);", "`edit a` and `a[0..2]` overlap in this call", store("a[0..2]"), "let part = copy(a[0..2]); let k = reset_and(edit a, part);"),
        ("if xs[0..1] == list [grow(edit xs)] { }", "`edit xs` and `xs[0..1]` overlap in this comparison", LET_FIRST.to_string(), "let n1 = grow(edit xs); if xs[0..1] == list [n1] { }"),
    ] {
        let program = |line: &str| lists(&format!("  var a = [1, 2, 3];\n  {line}")) + tools;
        let r = check(&program(wrong));
        assert_eq!(r.iter().map(|r| (r.code, r.message.as_str())).collect::<Vec<_>>(), [("C018", message)], "{wrong}");
        // The fix for a comparison can name either side.
        if !wrong.starts_with("if ") {
            assert_eq!(r[0].fix.as_deref(), Some(fix.as_str()), "{wrong}");
        }
        ok(&program(right));
    }
}

/// C003, row F2: an array is not a list, and its part is. Each fix keeps the position in
/// mind: only a copy can be kept.
#[test]
fn array_for_a_list() {
    let program = |line: &str| lists(&format!("  let board = [1, 2, 3]; let ws = [make(), make()];\n  {line}")) + "fn fixed() -> [Int; 3] {\n  return [1, 2, 3];\n}\n";
    let expected = "expected `List<Int>`, found `[Int; 3]`";
    let stored = "write `let items = fixed();` before it, and `items[0..len(items)]` here";
    for (wrong, message, fix, right) in [
        ("let k = count(board);", expected, "write `board[0..len(board)]`", "let k = count(board[0..len(board)]);"),
        ("let k = eat_list(board);", expected, "write `copy(board[0..len(board)])`", "let k = eat_list(copy(board[0..len(board)]));"),
        ("xs = board;", expected, "write `copy(board[0..len(board)])`", "xs = copy(board[0..len(board)]);"),
        ("ss = ws;", "expected `List<Text>`, found `[Text; 2]`", "write `copy(ws[0..len(ws)])`", "ss = copy(ws[0..len(ws)]);"),
        ("if xs == board { }", "`==` compares two values of one type, found `List<Int>` and `[Int; 3]`", "write `board[0..len(board)]`", "if xs == board[0..len(board)] { }"),
        ("if board == xs { }", "`==` compares two values of one type, found `[Int; 3]` and `List<Int>`", "write `board[0..len(board)]`", "if board[0..len(board)] == xs { }"),
        ("let k = count(fixed());", expected, stored, "let items = fixed(); let k = count(items[0..len(items)]);"),
        ("let k = count([1, 2, 3]);", expected, "write `list [1, 2, 3]`", "let k = count(list [1, 2, 3]);"),
    ] {
        let r = check(&program(wrong));
        assert_eq!(r.len(), 1, "{wrong}: {r:#?}");
        if !message.starts_with("`==`") {
            assert_eq!(r[0].message, message, "{wrong}");
        }
        assert_eq!((r[0].code, r[0].fix.as_deref()), ("C003", Some(fix)), "{wrong}");
        ok(&program(right));
    }
}

/// C019. The place that wants the value can give the type.
#[test]
fn empty_list_needs_a_type() {
    let fix = "write `list<Int> []` with the right type";
    for wrong in ["let v = list [];", "let k = len(list []);", "let v = list [list []];"] {
        one(&lists(&format!("  {wrong}")), "C019", 2, "the element type of this list is not known", fix);
    }
    for right in [
        "let v = list<Int> []; let k = len(v);",
        "let k = count(list []);",
        "xs = list [];",
        "b = Bag { rows: list [], sizes: list [] };",
        "push(edit b.sizes, len(list<Text> []));",
        "let v = list [list [1], list []]; let k = len(v);",
        "let is_same = xs == list [];",
    ] {
        ok(&lists(&format!("  {right}")));
    }
    ok("fn none() -> List<Text> {\n  return list [];\n}\n");
    ok("fn none() -> Option<List<Text>> {\n  return Option.Some { value: list [] };\n}\n");
}

/// O13. A list of the type itself has no fixed depth, and the fix leads to a program.
#[test]
fn struct_contains_itself_through_a_list() {
    let fix = "keep the values in a list and store an `Int` index here";
    for (text, line) in [
        ("struct Node {\n  next: List<Node>,\n}\n", 2),
        ("struct Node {\n  next: Option<List<Node>>,\n}\n", 2),
        ("struct Node {\n  next: List<[Node; 2]>,\n}\n", 2),
        ("enum Tree {\n  Leaf,\n  Branch { parts: List<Tree> },\n}\n", 3),
        ("struct A {\n  b: List<B>,\n}\nstruct B {\n  a: List<A>,\n}\n", 5),
    ] {
        let r = check(text);
        assert_eq!(r.len(), 1, "{r:#?}");
        let at = Source::new("t.vet", text).line_col(r[0].at.start).0;
        assert_eq!((r[0].code, at, r[0].fix.as_deref()), ("C013", line, Some(fix)), "{text}");
    }
    ok("struct Node {\n  next: List<Int>,\n}\nstruct Tree {\n  nodes: List<Node>,\n}\nfn add(edit t: Tree, parent: Int) {\n  push(edit t.nodes, Node { next: list [] });\n  push(edit t.nodes[parent].next, len(t.nodes) - 1);\n}\n");
}

/// Functions with a run, for the tests of this part.
const RUN_TOOLS: &str = "\
fn two(edit a: [Int], edit b: [Int]) {
  a[0] = b[0];
}
fn replace<T>(edit x: T, take next: T) {
  x = take next;
}
fn add_word(edit all: List<Text>) {
  push(edit all, make());
}
fn turn<T>(edit items: [T]) {
  for i in 0..len(items) / 2 {
    swap(edit items, i, len(items) - 1 - i);
  }
}
";

fn run_program(text: &str) -> String {
    format!("{text}{TYPES}{LIST_TOOLS}{RUN_TOOLS}")
}

/// O9: the elements of a run can change, and its length cannot.
#[test]
fn fixed_length() {
    let program = |line: &str| run_program(&format!("fn f(edit items: [Int], n: Int) -> Int {{\n  {line}\n  return n;\n}}\n"));
    let list = "declare `edit items: List<Int>`";
    let one_of = |callee: &str, param: &str| format!("if `{callee}` keeps the length, declare `edit {param}: [Int]` in it. If not, declare `edit items: List<Int>`");
    for (wrong, fix) in [
        ("push(edit items, 1);", list.to_string()),
        ("let k = pop(edit items);", list.to_string()),
        ("insert(edit items, 0, 1);", list.to_string()),
        ("let k = remove(edit items, 0);", list.to_string()),
        ("items = list [1];", "change its elements, such as `items[0]`, or declare `edit items: List<Int>`".to_string()),
        ("let k = grow(edit items);", one_of("grow", "xs")),
        ("replace(edit items, list [1]);", list.to_string()),
        ("if n > 0 { let k = 1 + grow(edit items); }", one_of("grow", "xs")),
    ] {
        one(&program(wrong), "C021", 2, "`items` has a fixed length here", &fix);
        let right = wrong.to_string();
        ok(&run_program(&format!("fn f(edit items: List<Int>, n: Int) -> Int {{\n  {right}\n  return n;\n}}\n")));
    }
    // Without `edit`, the report is the usual one, and its fix leads to the one above.
    one(&program("push(items, 1);"), "C021", 2, "`push` changes `items`", "write `edit items`");
    one(&program("let k = eat_list(take items);"), "C021", 2, "`items` belongs to the caller", "write `copy(items)`");
    one(&program("let k = eat_list(items);"), "C016", 2, &is_owned("items"), "write `copy(items)`");
    for right in [
        "items[0] = 1; items[n] = items[n] + 1; set(edit items[1], 2);",
        "zero(edit items); zero(edit items[0..n]); swap(edit items, 0, n); turn(edit items[1..len(items)]);",
        "let k = count(items) + count(items[0..1]) + len(items); let part = copy(items); let j = eat_list(copy(items));",
        "for x in items { let k = x; } for x in items[0..n] { let k = x; }",
        "replace(edit items[0], 4); if items == list [1] { return items[0]; }",
    ] {
        ok(&program(right));
    }
    // Elements that own memory, also in a list of lists: only the outer length is fixed.
    let nested = |line: &str| run_program(&format!("fn f(edit items: [List<Int>], edit us: [User]) {{\n  {line}\n}}\n"));
    ok(&nested("push(edit items[0], 1); items[1] = list [2]; us[0] = make_user(); rename(edit us[0].name, 2); zero(edit items[0][0..1]);"));
    one(&nested("let u = us[0];"), "C016", 2, &is_owned("us[0]"), "write `copy(us[0])`");
    // A generic run.
    one(&run_program("fn f<T>(edit items: [T], take x: T) {\n  push(edit items, take x);\n}\n"), "C021", 2, "`items` has a fixed length here", "declare `edit items: List<T>`");
}

/// The type `[T]` stands only directly behind an `edit` parameter.
#[test]
fn run_only_for_edit() {
    let run = |elem: &str| format!("`[{elem}]` has no length, so only an `edit` parameter can have this type");
    let want = |elem: &str| format!("write `List<{elem}>`");
    for (wrong, elem) in [
        ("fn f(read v: [Int]) {\n}\n", "Int"),
        ("fn f(v: [Int]) {\n}\n", "Int"),
        ("fn f(take v: [Text]) {\n}\n", "Text"),
        ("fn f() -> [Int] {\n}\n", "Int"),
        ("struct S {\n  v: [Int],\n}\n", "Int"),
        ("enum S {\n  A { v: [List<Int>] },\n}\n", "List<Int>"),
        ("fn f(edit v: List<[Int]>) {\n}\n", "Int"),
        ("fn f(edit v: [[Int]]) {\n}\n", "Int"),
        ("fn f(edit v: [[Int]; 3]) {\n}\n", "Int"),
        ("fn f<T>(edit v: Option<[T]>) {\n}\n", "T"),
        ("fn f() {\n  let v = list<[Int]> [];\n}\n", "Int"),
    ] {
        let r = parse(&Source::new("t.vet", wrong)).err().unwrap_or_default();
        assert_eq!(r.iter().map(|r| (r.code, r.message.clone(), r.fix.clone())).collect::<Vec<_>>(), [("C001", run(elem), Some(want(elem)))], "{wrong}");
    }
    ok("fn f(edit v: [Int], edit w: [List<Text>], edit x: [[Int; 3]]) {\n}\n");
    // A length must be a number.
    for (wrong, fix) in [
        ("fn f(edit v: [Int; n]) {\n}\n", "write `[Int]` for any length"),
        ("fn f(v: [Int; n]) {\n}\n", "write `List<Int>` for any length"),
        ("fn f(n: Int) {\n  let v = [0; n];\n}\n", "write `list [0; n]`"),
        ("fn f(n: Int) {\n  let v = [n + 1; n * 2 + 1];\n}\n", "write `list [n + 1; n * 2 + 1]`"),
        ("fn f(n: Int) {\n  let v = [0; len(a[0..2])];\n}\n", "write `list [0; len(a[0..2])]`"),
    ] {
        assert_eq!(first(wrong), ("C001", fix.to_string()), "{wrong}");
    }
}

/// What can go to a run, and the words for what cannot.
#[test]
fn arguments_for_a_run() {
    let program = |line: &str| run_program(&format!("fn f(n: Int, a0: [Int; 3], take c0: List<List<Int>>, take b0: Bag) {{\n  var a = a0; var c = take c0; var b = take b0; var xs = list [1]; var ts = [make(), make()]; var t = make(); let k0 = list [1];\n  {line}\n}}\n"));
    for right in [
        "zero(edit a); zero(edit a[0..2]); zero(edit xs); zero(edit xs[n..len(xs)]); zero(edit c[0]); zero(edit c[n][0..1]); zero(edit b.sizes); zero(edit b.sizes[0..n]);",
        "turn(edit a); turn(edit ts); turn(edit ts[0..1]); turn(edit c); turn(edit c[0]); turn(edit b.rows); turn(edit xs[0..1]);",
        "swap(edit a, 0, n); swap(edit ts, 0, 1); swap(edit c, n, n); swap(edit c[0], 0, 1); swap(edit xs[0..n], 0, 1); swap(edit b.rows, 0, len(b.rows) - 1);",
        "zero(edit xs[xs[0]..len(xs)]); swap(edit xs, xs[0], count(xs)); two(edit xs, edit a); two(edit b.sizes, edit c[0]);",
    ] {
        ok(&program(right));
    }
    for (wrong, code, message, fix) in [
        ("zero(xs);", "C021", "`zero` changes `xs`", "write `edit xs`"),
        ("zero(a[0..2]);", "C021", "`zero` changes `a[0..2]`", "write `edit a[0..2]`"),
        ("swap(xs, 0, 1);", "C021", "`swap` changes `xs`", "write `edit xs`"),
        ("swap(a[0..n], 0, 1);", "C021", "`swap` changes `a[0..n]`", "write `edit a[0..n]`"),
        ("zero(edit k0);", "C009", "`k0` is declared with `let`, so it cannot change", "write `var k0` on line 2"),
        ("zero(edit k0[0..1]);", "C009", "`k0` is declared with `let`, so it cannot change", "write `var k0` on line 2"),
        ("zero(edit a0[0..1]);", "C009", "`a0` is a parameter, so it cannot change", "declare `edit a0: [Int; 3]` to change it for the caller, or copy it first: `var new_a0 = a0;`"),
        ("swap(edit k0, 0, 0);", "C009", "`k0` is declared with `let`, so it cannot change", "write `var k0` on line 2"),
        ("zero(edit ts);", "C003", "expected `[Int]`, found `[Text; 2]`", ""),
        ("zero(edit c);", "C003", "expected `[Int]`, found `List<List<Int>>`", ""),
        ("zero(edit c[0..1]);", "C003", "expected `[Int]`, found `List<List<Int>>`", ""),
        ("zero(edit t);", "C003", "expected `[Int]`, found `Text`", ""),
        ("turn(edit t);", "C003", "expected `[T]`, found `Text`", ""),
        ("zero(edit t[0..1]);", "C021", "`t[0..1]` is a part of a text, so it cannot change", "store `copy(t[0..1])` in a `var` first, and pass that with `edit`"),
        ("append(edit t[0..1], t);", "C021", "`t[0..1]` is a part of a text, so it cannot change", "store `copy(t[0..1])` in a `var` first, and pass that with `edit`"),
        ("swap(edit t, 0, 1);", "C003", "`swap` takes a list or an array, not `Text`", ""),
        ("swap(edit xs, 0);", "C003", "`swap` takes 3 arguments, found 2", "write `swap(edit items, i, j)`"),
        ("swap(edit xs[0], edit xs[n + 1]);", "C003", "`swap` takes 3 arguments, found 2", "write `swap(edit xs, 0, n + 1)`"),
        ("swap(edit xs, 0, true);", "C003", "expected `Int`, found `Bool`", ""),
        ("let k = swap(edit xs, 0, 1);", "C003", "this gives no value, because the function has no result type", ""),
    ] {
        let r = parse(&Source::new("t.vet", &program(wrong))).err().unwrap_or_else(|| check(&program(wrong)));
        assert_eq!(r.first().map(|r| (r.code, r.message.as_str(), r.fix.as_deref().unwrap_or(""))), Some((code, message, fix)), "{wrong}: {r:#?}");
    }
}

/// A second report about a part would lead to a copy, and then the change is lost.
#[test]
fn an_edited_part_without_a_known_parameter_gets_one_report() {
    let program = |line: &str| {
        let more = "fn below(edit xs: [Int], lo: Int) {\n  xs[0] = lo;\n}\nfn swap_all<T>(edit xs: [T], lo: Int) {\n}\n";
        lists(&format!("  var a = [1, 2, 3];\n  {line}")) + more
    };
    for part in ["a[0..2]", "xs[0..2]", "b.sizes[0..n]", "a", "xs"] {
        for (wrong, code, message, fix) in [
            ("below(edit PART);", "C003", "`below` takes 2 arguments, found 1", "the signature is `below(edit xs: [Int], lo: Int)`"),
            ("swap_all(edit PART);", "C003", "`swap_all` takes 2 arguments, found 1", "the signature is `swap_all(edit xs: [T], lo: Int)`"),
            ("belov(edit PART, 1);", "C002", "unknown function `belov`", "did you mean `below`?"),
            ("swap(edit PART, 0);", "C003", "`swap` takes 3 arguments, found 2", "write `swap(edit items, i, j)`"),
        ] {
            one(&program(&wrong.replace("PART", part)), code, 3, message, fix);
        }
    }
    // The type of the parameter is the mistake.
    let r = check("fn g(edit x: Nope) {\n}\nfn f() {\n  var a = [1, 2];\n  g(edit a[0..1]);\n}\n");
    assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C002"], "{r:#?}");
}

/// The fix for an `edit` that the parameter does not want, or for a value that it does not take.
#[test]
fn edit_for_another_parameter() {
    let program = |line: &str| {
        let more = "fn any<T>(read xs: List<T>) -> Int {\n  return len(xs);\n}\nfn more<T>(edit xs: List<T>) {\n}\nfn says(read t: Text) {\n}\n";
        lists(&format!("  var a = [1, 2, 3]; var t = make();\n  {line}")) + more
    };
    let keep = |name: &str, elem: &str, copy: &str| format!("if `{name}` keeps the length, declare `edit xs: [{elem}]` in it. If not, store `copy({copy})` in a `var` first, and pass that with `edit`");
    for (wrong, code, message, fix, right) in [
        ("let k = grow(edit a);", "C003", "expected `List<Int>`, found `[Int; 3]`", keep("grow", "Int", "a[0..len(a)]"), "var part = copy(a[0..len(a)]); let k = grow(edit part);"),
        ("more(edit a);", "C003", "expected `List<T>`, found `[Int; 3]`", keep("more", "T", "a[0..len(a)]"), "var part = copy(a[0..len(a)]); more(edit part);"),
        ("let k = count(edit a[0..2]);", "C021", "`count` does not change `a[0..2]`", "remove `edit`".to_string(), "let k = count(a[0..2]);"),
        ("let k = count(edit xs[0..2]);", "C021", "`count` does not change `xs[0..2]`", "remove `edit`".to_string(), "let k = count(xs[0..2]);"),
        ("let k = any(edit a[0..2]);", "C021", "`any` does not change `a[0..2]`", "remove `edit`".to_string(), "let k = any(a[0..2]);"),
        ("says(edit t[0..1]);", "C021", "`says` does not change `t[0..1]`", "remove `edit`".to_string(), "says(t[0..1]);"),
        ("let k = len(edit xs[0..2]);", "C021", "`len` does not change `xs[0..2]`", "remove `edit`".to_string(), "let k = len(xs[0..2]);"),
        ("let k = byte_at(edit t[0..1], 0);", "C021", "`byte_at` does not change `t[0..1]`", "remove `edit`".to_string(), "let k = byte_at(t[0..1], 0);"),
        ("append(edit t, edit ss[0][0..1]);", "C021", "`append` does not change `ss[0][0..1]`", "remove `edit`".to_string(), "append(edit t, ss[0][0..1]);"),
        ("let k = eat_list(edit a[0..2]);", "C021", "`eat_list` takes `a[0..2]`, and does not change it for the caller", "write `copy(a[0..2])`".to_string(), "let k = eat_list(copy(a[0..2]));"),
        ("let k = eat_list(edit a);", "C003", "expected `List<Int>`, found `[Int; 3]`", String::new(),"let k = eat_list(copy(a[0..len(a)]));"),
    ] {
        one(&program(wrong), code, 3, message, &fix);
        ok(&program(right));
    }
    // Two mistakes, and the first fix corrects both.
    let r = check(&program("let k = count(edit a);"));
    assert_eq!(r.iter().map(|r| (r.code, r.fix.as_deref().unwrap_or(""))).collect::<Vec<_>>(), [("C003", "write `a[0..len(a)]`"), ("C021", "remove `edit`")]);
    ok(&program("let k = count(a[0..len(a)]);"));
    // The C003 is the only report for a run where another type is wanted.
    let run = |param: &str, elem: &str| format!("fn g(edit cells: {param}) {{\n}}\nfn f(edit items: [{elem}]) {{\n  g(edit items);\n}}\n");
    one(&run("[Int; 3]", "Int"), "C003", 4, "expected `[Int; 3]`, found `List<Int>`", "");
    one(&run("List<Text>", "Int"), "C003", 4, "expected `List<Text>`, found `List<Int>`", "");
}

/// O8: two parts of one list always count as the same bytes.
#[test]
fn two_parts_overlap() {
    let program = |line: &str| lists(&format!("  var a = [1, 2, 3];\n  {line}")) + RUN_TOOLS;
    let both = |of: &str| format!("pass `edit {of}` once, and tell the function where the parts are");
    for (wrong, message, fix) in [
        ("two(edit xs[0..2], edit xs[2..4]);", "`edit xs[2..4]` and `edit xs[0..2]` overlap in this call", both("xs")),
        ("two(edit a[0..1], edit a[1..3]);", "`edit a[1..3]` and `edit a[0..1]` overlap in this call", both("a")),
        ("two(edit b.sizes[0..n], edit b.sizes);", "`edit b.sizes` and `edit b.sizes[0..n]` overlap in this call", "pass `edit b.sizes` once".to_string()),
        ("two(edit xs, edit xs);", "`edit xs` and `edit xs` overlap in this call", "use two different variables".to_string()),
        ("replace(edit us[0], edit us[1]);", "`edit us[1]` and `edit us[0]` overlap in this call", "pass `edit us` and both indexes, or use `swap(edit us, 0, 1)`".to_string()),
        ("trade(edit xs[0], edit xs[n]);", "`edit xs[n]` and `edit xs[0]` overlap in this call", "pass `edit xs` and both indexes".to_string()),
    ] {
        // The second parameter of `replace` is no `edit`, so this row has another function.
        let text = program(&wrong.replace("replace(", "exchange(")) + "fn exchange<T>(edit x: T, edit y: T) {\n}\n";
        one(&text, "C018", 3, message, &fix);
    }
    // A look at the list next to its change.
    let cut = "fn cut_by(edit items: [Int], read by: List<Int>) {\n}\n";
    one(&(program("cut_by(edit xs[0..1], xs[1..2]);") + cut), "C018", 3, "`edit xs[0..1]` and `xs[1..2]` overlap in this call", "store `copy(xs[1..2])` in a `let` first");
    one(&(program("cut_by(edit xs[0..1], xs);") + cut), "C018", 3, "`edit xs[0..1]` and `xs` overlap in this call", "store `copy(xs)` in a `let` first");
}

/// O8.3: the ends are read first, and the list must stay where it is.
#[test]
fn bounds_of_an_edited_part_change_the_list() {
    let program = |line: &str| lists(&format!("  var a = [1, 2, 3];\n  {line}")) + "fn first_of(edit a: [Int]) -> Int {\n  return a[0];\n}\nfn fill(edit items: [Int], n: Int) {\n  items[0] = n;\n}\n";
    // The whole list is lent only after the other arguments.
    ok(&program("fill(edit xs, grow(edit xs)); swap(edit xs, 0, grow(edit xs));"));
    for (wrong, message, right) in [
        ("zero(edit xs[0..grow(edit xs)]);", "`edit xs` and `xs` overlap in this part", "let k = grow(edit xs); zero(edit xs[0..k]);"),
        ("zero(edit xs[remove(edit xs, 0)..1]);", "`edit xs` and `xs` overlap in this part", "let k = remove(edit xs, 0); zero(edit xs[k..1]);"),
        ("zero(edit a[0..first_of(edit a)]);", "`edit a` and `a` overlap in this part", "let k = first_of(edit a); zero(edit a[0..k]);"),
        ("fill(edit xs[0..1], grow(edit xs));", "`edit xs` and `edit xs[0..1]` overlap in this call", "let k = grow(edit xs); fill(edit xs[0..1], k);"),
        ("swap(edit xs[0..1], 0, grow(edit xs));", "`edit xs` and `edit xs[0..1]` overlap in this call", "let k = grow(edit xs); swap(edit xs[0..1], 0, k);"),
        ("swap(edit xs, 0, eat_list(take xs));", "`take xs` and `edit xs` overlap in this call", "let k = eat_list(copy(xs)); swap(edit xs, 0, k);"),
    ] {
        let r = check(&program(wrong));
        assert_eq!(r.iter().map(|r| (r.code, r.message.as_str())).collect::<Vec<_>>(), [("C018", message)], "{wrong}");
        if !wrong.contains("take") {
            assert_eq!(r[0].fix.as_deref(), Some(LET_FIRST), "{wrong}");
        }
        ok(&program(right));
    }
}

/// O2: `list [x; n]` copies a plain value. An owned one gets a loop, which the fix names with
/// the type and a free name.
#[test]
fn repeat_of_an_owned_value() {
    let message = "an owned value cannot be repeated";
    for (wrong, fix, right) in [
        ("let v = list [make(); 3];", "write `var items = list<Text> [];` and `for i in 0..3 { push(edit items, make()); }` before it, and use `items`", "var items = list<Text> []; for i in 0..3 { push(edit items, make()); }"),
        ("ss = list [\"a\"; n + 1];", "write `var items = list<Text> [];` and `for i in 0..n + 1 { push(edit items, \"a\"); }` before it, and use `items`", "var items = list<Text> []; for i in 0..n + 1 { push(edit items, \"a\"); } ss = take items;"),
        ("let v = list [ss[0]; n];", "write `var items = list<Text> [];` and `for i in 0..n { push(edit items, copy(ss[0])); }` before it, and use `items`", "var items = list<Text> []; for i in 0..n { push(edit items, copy(ss[0])); }"),
        ("let t = make(); let v = list [take t; n];", "write `var items = list<Text> [];` and `for i in 0..n { push(edit items, copy(t)); }` before it, and use `items`", "let t = make(); var items = list<Text> []; for i in 0..n { push(edit items, copy(t)); }"),
        ("let items = 1; let v = list [list [0; n]; n];", "write `var x = list<List<Int>> [];` and `for i in 0..n { push(edit x, list [0; n]); }` before it, and use `x`", "let items = 1; var x = list<List<Int>> []; for i in 0..n { push(edit x, list [0; n]); }"),
    ] {
        one(&lists(&format!("  {wrong}")), "C003", 2, message, fix);
        ok(&lists(&format!("  {right}")));
    }
    for right in ["let v = list [0; n]; let w = list<Int> [n; len(v)]; xs = list [1; 0];", "let v = list [[0; 3]; n]; let k = count(list [2; n]);", "for x in list [n; 3] { }", "var g = list [Option.Some { value: 1 }; n]; g[0] = Option.None;"] {
        ok(&lists(&format!("  {right}")));
    }
    one(&lists("  let v = list [0; true];"), "C003", 2, "expected `Int`, found `Bool`", "");
    one(&lists("  xs = list [true; n];"), "C003", 2, "expected `List<Int>`, found `List<Bool>`", "");
    one("fn f<T>(read x: T, n: Int) -> List<T> {\n  return list [x; n];\n}\n", "C003", 2, message, "write `var items = list<T> [];` and `for i in 0..n { push(edit items, copy(x)); }` before it, and use `items`");
}

/// What an agent writes for these forms from Rust, Python, Go and C++. The last column
/// follows the fix, and it compiles.
#[test]
fn runs_from_other_languages() {
    let mut wrong_fixes = vec![];
    for (wrong, code, fix, right) in [
        ("zero(&mut xs[0..n]);", "C001", "write `edit xs[0..n]`", "zero(edit xs[0..n]);"),
        ("zero(&mut xs);", "C001", "write `edit xs`", "zero(edit xs);"),
        ("zero(edit xs[..n]);", "C001", "write `xs[0..n]`", "zero(edit xs[0..n]);"),
        ("zero(edit xs[1..]);", "C001", "write `xs[1..len(xs)]`", "zero(edit xs[1..len(xs)]);"),
        ("zero(edit xs[..]);", "C001", "write `xs[0..len(xs)]`", "zero(edit xs[0..len(xs)]);"),
        ("zero(edit xs[1:n]);", "C001", "write `xs[1..n]`", "zero(edit xs[1..n]);"),
        ("xs.swap(0, n);", "C001", "write `swap(edit xs, 0, n)`", "swap(edit xs, 0, n);"),
        ("b.rows.swap(0, 1);", "C001", "write `swap(edit b.rows, 0, 1)`", "swap(edit b.rows, 0, 1);"),
        ("xs[0], xs[n + 1] = xs[n + 1], xs[0];", "C001", "write `swap(edit xs, 0, n + 1)`", "swap(edit xs, 0, n + 1);"),
        ("b.rows[0], b.rows[1] = b.rows[1], b.rows[0];", "C001", "write `swap(edit b.rows, 0, 1)`", "swap(edit b.rows, 0, 1);"),
        ("(xs[0], xs[1]) = (xs[1], xs[0]);", "C001", "write `swap(edit xs, 0, 1)`", "swap(edit xs, 0, 1);"),
        ("xs.swapAt(0, n);", "C001", "write `swap(edit xs, 0, n)`", "swap(edit xs, 0, n);"),
        ("[xs[0], xs[1]] = [xs[1], xs[0]];", "C001", "write `swap(edit xs, 0, 1)`", "swap(edit xs, 0, 1);"),
        ("[xs[0], n] = [n, xs[0]];", "C001", "write one assignment for each, and store a value that is needed later in a `let` first", "xs[0] = n;"),
        ("xs[0], xs[1] = xs[1], xs[2];", "C001", "write one assignment for each, and store a value that is needed later in a `let` first", "let k = xs[2]; xs[0] = xs[1]; xs[1] = k;"),
        ("swap(&mut xs[0], &mut xs[1]);", "C001", "write `edit xs[0]`", "swap(edit xs, 0, 1);"),
        ("let part = edit xs[0..2];", "C021", "write `edit xs[0..2]` as an argument of a call, or change `xs` by its indexes", "zero(edit xs[0..2]);"),
        ("var part = &mut xs[0..2];", "C001", "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`", "zero(edit xs[0..2]);"),
        ("let v = vec![0; n];", "C001", "write `list [0; n]`", "let v = list [0; n];"),
        ("let v = vec!(0; n);", "C001", "write `list [0; n]`", "let v = list [0; n];"),
        ("let v = List [0; n];", "C001", "write `list [0; n]`", "let v = list [0; n];"),
        ("let v = [0; n];", "C001", "write `list [0; n]`", "let v = list [0; n];"),
        ("xs = [n; 4];", "C003", "write `list [n; 4]`", "xs = list [n; 4];"),
        ("let k = count([0; 4]);", "C003", "write `list [0; 4]`", "let k = count(list [0; 4]);"),
    ] {
        let got = first(&lists(&format!("  {wrong}")));
        if got != (code, fix.to_string()) {
            wrong_fixes.push(format!("{wrong}\n   got {got:?}\n  want {:?}", (code, fix)));
        }
        let r = first(&lists(&format!("  {right}")));
        if !r.0.is_empty() {
            wrong_fixes.push(format!("the right form `{right}` gives {r:?}"));
        }
    }
    assert!(wrong_fixes.is_empty(), "{}", wrong_fixes.join("\n"));
    assert_eq!(first("fn f(items: &mut [Int]) {\n  items[0] = 1;\n}\n"), ("C001", "write `edit items: [Int]`".to_string()));
    assert_eq!(first("fn f(items: &[Int]) {\n}\n"), ("C001", "remove the `&`: Vet has no references, and a call never copies a text or a list".to_string()));
}

/// The words before the first argument of the functions that change a list.
#[test]
fn list_functions_need_edit() {
    for (wrong, code, message, fix, right) in [
        ("push(xs, 4);", "C021", "`push` changes `xs`", "write `edit xs`", "push(edit xs, 4);"),
        ("pop(b.sizes);", "C021", "`pop` changes `b.sizes`", "write `edit b.sizes`", "pop(edit b.sizes);"),
        ("insert(xs, 0, 4);", "C021", "`insert` changes `xs`", "write `edit xs`", "insert(edit xs, 0, 4);"),
        ("let k = remove(xs, 0);", "C021", "`remove` changes `xs`", "write `edit xs`", "let k = remove(edit xs, 0);"),
        ("let k = len(edit xs);", "C021", "`len` does not change `xs`", "remove `edit`", "let k = len(xs);"),
    ] {
        one(&lists(&format!("  {wrong}")), code, 2, message, fix);
        ok(&lists(&format!("  {right}")));
    }
    one(&lists("  let ys = list [1];\n  push(edit ys, 2);"), "C009", 3, "`ys` is declared with `let`, so it cannot change", "write `var ys` on line 2");
}

/// A list that was taken is gone, also after only one way.
#[test]
fn a_taken_list_is_gone() {
    one(&lists("  let k = eat_list(take xs);\n  push(edit xs, 1);"), "C017", 3, "`xs` was taken on line 2", "write `copy(xs)` on line 2, or give `xs` a new value first");
    ok(&lists("  let k = eat_list(copy(xs));\n  push(edit xs, 1);"));
    ok(&lists("  let k = eat_list(take xs);\n  xs = list<Int> [];\n  push(edit xs, 1);"));
}

// ---------------------------------------------------------------- random programs: the forms

/// The groups of forms that a random program can have.
#[derive(Clone, Copy)]
struct Forms {
    texts: bool,
    fields: bool,
    edit: bool,
    parts: bool,
    options: bool,
    lists: bool,
    loops: bool,
    generics: bool,
    runs: bool,
    /// Only in clauses, so it has no `Group`.
    olds: bool,
}

const FORMS: Forms = Forms { texts: true, fields: true, edit: true, parts: true, options: true, lists: true, loops: true, generics: true, runs: true, olds: true };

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
const GROUPS: &[Group] = &[TEXTS, FIELDS, EDIT, CUTS, OPTIONS, LISTS, LOOPS, GENERICS, RUNS];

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
        (TEXT, 1, 0, |w, _| Some(w.pick(&["\"ab\"", "WORD"]).to_string())),
        (TEXT, 6, 1, |w, depth| w.call(TEXT, depth, false)),
        (TEXT, 1, 1, |w, depth| Some(w.match_value(TEXT, depth))),
        (INT, 2, 0, |w, _| Some(w.pick(&["0", "1", "2", "3", "4", "TWO"]).to_string())),
        (INT, 3, 0, |w, _| w.name_of(INT)),
        (INT, 2, 0, |w, depth| Some(format!("len({})", w.look(TEXT, depth.saturating_sub(1))))),
        (INT, 6, 1, |w, depth| w.call(INT, depth, false)),
        (INT, 1, 1, |w, depth| Some(w.match_value(INT, depth))),
        (INT, 2, 1, |w, depth| Some(w.operator(INT, &["+", "-"], depth))),
        (BOOL, 3, 0, |w, depth| Some(w.operator(INT, &["<", ">", "==", "!="], depth))),
        (BOOL, 3, 0, |w, depth| Some(w.operator(TEXT, &["==", "!=", "<", ">="], depth))),
        (BOOL, 1, 1, |w, depth| Some(format!("!({})", w.give(BOOL, depth - 1)))),
        (BOOL, 3, 1, |w, depth| Some(w.and_or(depth))),
    ],
    looks: &[
        (TEXT, 6, 0, |w, _| w.name_of(TEXT)),
        (TEXT, 1, 0, |w, _| Some(w.pick(&["\"abc\"", "WORD"]).to_string())),
        (TEXT, 1, 0, |w, _| Some(format!("to_text({})", w.give(INT, 0)))),
        (TEXT, 3, 1, |w, depth| w.call(TEXT, depth, false)),
        (TEXT, 1, 1, |w, depth| Some(w.match_value(TEXT, depth))),
    ],
};

// The types of the tools: the declared ones, then those that they use, in the order of the
// text. `written` checks the numbers.
const USER: TyId = 6;
const STATE: TyId = 7;
const BOX: TyId = 8;
const BIG: TyId = 9;
const PACK: TyId = 10;
const CARD: TyId = 11;
const SHOP: TyId = 12;
// 13 is `[State; 2]`.
/// `Option<Text>`
const MAYBE: TyId = 14;
/// `Option<Int>`, which is plain.
const COUNT: TyId = 15;
/// `List<Text>`
const WORDS: TyId = 16;
/// `List<Pack>`, whose elements have a text, a plain part and an enum.
const PACKS: TyId = 17;
// Then the types with type parameters, as they are declared.
const NAMES: TyId = 25;
/// `List<Big>`, whose elements are plain and have 40 bytes.
const BIGS: TyId = 26;
/// `Pair<Text, Int>`
const DUO: TyId = 28;
/// `Pair<Int, Int>`, which is plain.
const SPAN: TyId = 29;
/// `Either<Text, Int>`
const SIDE: TyId = 30;
/// `Tray<Pair<Text, Int>>`, with a list of pairs.
const TRAY: TyId = 31;

/// Values with texts inside, and paths into them.
const FIELDS: Group = Group {
    is_on: |f| f.fields,
    statements: &[(6, 0, Writer::assign_part), (1, 0, Writer::renew_from_part),(3, 1, Writer::match_state), (1, 0, Writer::part_and_take), (1, 0, Writer::take_and_use), (2, 0, Writer::change_and_read)],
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

/// Changes of a variable inside an expression or by a function. The functions of
/// `EDIT_TOOLS` come into the programs through `Writer::call`.
const EDIT: Group = Group {
    is_on: |f| f.edit,
    statements: &[
        (3, 0, Writer::append_to),
        (3, 0, Writer::read_then_edit),
        (2, 0, Writer::edit_and_look),
        (4, 0, Writer::fill_big),
    ],
    gives: &[
        (BIG, 2, 0, |w, _| Some(w.made(BIG))),
        (BIG, 6, 0, |w, _| w.name_of(BIG)),
        (BIG, 3, 0, |w, _| w.part(BIG)),
        (BIG, 3, 1, |w, depth| Some(w.literal("Big", &[("a", INT), ("b", INT), ("c", INT), ("d", INT), ("e", INT)], depth))),
        (BIG, 3, 1, |w, depth| w.call(BIG, depth, false)),
        (BIG, 1, 1, |w, depth| Some(w.match_value(BIG, depth))),
        (PACK, 2, 0, |w, _| Some(w.made(PACK))),
        (PACK, 6, 0, |w, _| w.take(PACK)),
        (PACK, 1, 0, |w, depth| Some(w.copy(PACK, depth))),
        (PACK, 3, 1, |w, depth| Some(w.literal("Pack", &[("note", TEXT), ("big", BIG), ("mood", STATE)], depth))),
        (PACK, 3, 1, |w, depth| w.call(PACK, depth, false)),
        (BOOL, 1, 0, |w, depth| Some(w.operator(BIG, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(PACK, &["==", "!="], depth))),
    ],
    looks: &[
        (PACK, 6, 0, |w, _| w.name_of(PACK)),
        (PACK, 1, 0, |w, _| Some(w.made(PACK))),
    ],
};

/// Parts of a text and loops over one. Nobody owns a part, so each mistake here reads
/// memory that somebody else has freed or changed.
const CUTS: Group = Group {
    is_on: |f| f.parts,
    statements: &[
        (3, 1, Writer::for_text),
        (2, 0, Writer::renew_from_cut),
        (1, 0, Writer::cut_and_change),
        (1, 0, Writer::cut_and_take),
        (2, 1, Writer::match_text),
    ],
    gives: &[
        (TEXT, 1, 1, |w, depth| w.text_value(TEXT, depth)),
        (INT, 1, 1, |w, depth| w.text_value(INT, depth)),
        (TEXT, 3, 0, |w, _| Some(format!("make_mixed({})", w.give(INT, 0)))),
        (INT, 1, 0, Writer::byte),
    ],
    looks: &[(TEXT, 5, 0, Writer::cut)],
};

/// Values that can be missing. The fields of an `Option` go in and out only through a
/// literal and a `match`.
const OPTIONS: Group = Group {
    is_on: |f| f.options,
    statements: &[(3, 1, Writer::match_option), (2, 0, Writer::renew_from_inside)],
    gives: &[
        (MAYBE, 2, 0, |w, _| Some(w.made(MAYBE))),
        (MAYBE, 2, 0, |w, _| Some(w.none("Text"))),
        (MAYBE, 6, 0, |w, _| w.take(MAYBE)),
        (MAYBE, 2, 0, |w, depth| Some(w.copy(MAYBE, depth))),
        (MAYBE, 5, 1, |w, depth| Some(w.literal("Option.Some", &[("value", TEXT)], depth))),
        (MAYBE, 4, 1, |w, depth| w.call(MAYBE, depth, false)),
        (MAYBE, 1, 1, |w, depth| Some(w.match_value(MAYBE, depth))),
        (MAYBE, 2, 1, |w, depth| w.option_value(MAYBE, depth)),
        (COUNT, 2, 0, |w, _| Some(w.made(COUNT))),
        (COUNT, 2, 0, |w, _| Some(w.none("Int"))),
        (COUNT, 4, 0, |w, _| w.name_of(COUNT)),
        (COUNT, 3, 0, |w, _| w.part(COUNT)),
        (COUNT, 3, 1, |w, depth| Some(w.literal("Option.Some", &[("value", INT)], depth))),
        (COUNT, 3, 1, |w, depth| w.call(COUNT, depth, false)),
        (CARD, 2, 0, |w, _| Some(w.made(CARD))),
        (CARD, 6, 0, |w, _| w.take(CARD)),
        (CARD, 1, 0, |w, depth| Some(w.copy(CARD, depth))),
        (CARD, 4, 1, |w, depth| Some(w.literal("Card", &[("title", MAYBE), ("size", COUNT), ("name", TEXT)], depth))),
        (CARD, 3, 1, |w, depth| w.call(CARD, depth, false)),
        (TEXT, 3, 1, |w, depth| w.option_value(TEXT, depth)),
        (INT, 2, 1, |w, depth| w.option_value(INT, depth)),
        (BOOL, 1, 0, |w, depth| Some(w.operator(MAYBE, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(COUNT, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(CARD, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(format!("({}) != Option.None", w.look(MAYBE, depth.saturating_sub(1))))),
    ],
    looks: &[
        (TEXT, 1, 1, |w, depth| w.option_value(TEXT, depth)),
        (MAYBE, 6, 0, |w, _| w.name_of(MAYBE)),
        (MAYBE, 3, 0, |w, _| w.part(MAYBE)),
        (MAYBE, 1, 0, |w, _| Some(w.made(MAYBE))),
        (MAYBE, 2, 1, |w, depth| Some(w.literal("Option.Some", &[("value", TEXT)], depth))),
        (MAYBE, 1, 1, |w, depth| w.call(MAYBE, depth, false)),
        (CARD, 6, 0, |w, _| w.name_of(CARD)),
        (CARD, 1, 0, |w, _| Some(w.made(CARD))),
    ],
};

/// Lists, whose elements move when the list grows and end when it ends. Each list has at
/// least two elements at each point where a form can use it, so an index of an array is
/// right for a list too.
const LISTS: Group = Group {
    is_on: |f| f.lists,
    statements: &[
        (4, 0, Writer::add_to_list),
        (4, 0, Writer::change_list),
        (6, 0, Writer::read_then_change_list),
        (3, 0, Writer::change_and_look_at_list),
    ],
    gives: &[
        (WORDS, 2, 0, |w, _| Some(w.made(WORDS))),
        (WORDS, 6, 0, |w, _| w.take(WORDS)),
        (WORDS, 1, 0, |w, depth| Some(w.copy(WORDS, depth))),
        (WORDS, 3, 1, |w, depth| Some(format!("list {}", w.two(TEXT, depth)))),
        (WORDS, 3, 1, |w, depth| w.call(WORDS, depth, false)),
        (WORDS, 1, 1, |w, depth| Some(w.match_value(WORDS, depth))),
        (BIGS, 2, 0, |w, _| Some(w.made(BIGS))),
        (BIGS, 6, 0, |w, _| w.take(BIGS)),
        (BIGS, 1, 0, |w, depth| Some(w.copy(BIGS, depth))),
        (BIGS, 3, 1, |w, depth| Some(format!("list {}", w.two(BIG, depth)))),
        (BIGS, 3, 1, |w, depth| w.call(BIGS, depth, false)),
        (PACKS, 2, 0, |w, _| Some(w.made(PACKS))),
        (PACKS, 6, 0, |w, _| w.take(PACKS)),
        (PACKS, 1, 0, |w, depth| Some(w.copy(PACKS, depth))),
        (PACKS, 3, 1, |w, depth| Some(format!("list {}", w.two(PACK, depth)))),
        (PACKS, 3, 1, |w, depth| w.call(PACKS, depth, false)),
        (SHOP, 2, 0, |w, _| Some(w.made(SHOP))),
        (SHOP, 6, 0, |w, _| w.take(SHOP)),
        (SHOP, 1, 0, |w, depth| Some(w.copy(SHOP, depth))),
        (SHOP, 3, 1, |w, depth| Some(w.literal("Shop", &[("words", WORDS), ("packs", PACKS), ("note", TEXT)], depth))),
        (SHOP, 3, 1, |w, depth| w.call(SHOP, depth, false)),
        (INT, 1, 0, |w, depth| Some(format!("len({})", w.look(WORDS, depth.saturating_sub(1))))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(WORDS, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(BIGS, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(PACKS, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(SHOP, &["==", "!="], depth))),
    ],
    looks: &[
        (WORDS, 6, 0, |w, _| w.name_of(WORDS)),
        (WORDS, 3, 0, |w, _| w.part(WORDS)),
        (WORDS, 1, 0, |w, _| Some(w.made(WORDS))),
        (WORDS, 1, 1, |w, depth| Some(format!("list {}", w.two(TEXT, depth)))),
        (BIGS, 6, 0, |w, _| w.name_of(BIGS)),
        (BIGS, 1, 0, |w, _| Some(w.made(BIGS))),
        (BIGS, 1, 1, |w, depth| w.call(BIGS, depth, false)),
        (PACKS, 6, 0, |w, _| w.name_of(PACKS)),
        (PACKS, 3, 0, |w, _| w.part(PACKS)),
        (PACKS, 1, 0, |w, _| Some(w.made(PACKS))),
        (PACK, 3, 0, |w, _| w.part(PACK)),
        (SHOP, 6, 0, |w, _| w.name_of(SHOP)),
        (SHOP, 1, 0, |w, _| Some(w.made(SHOP))),
    ],
};

/// Parts of lists and arrays, and loops over elements. As for texts, nobody owns a part,
/// and here the owner can also move the elements while somebody looks at them.
const LOOPS: Group = Group {
    is_on: |f| f.loops,
    statements: &[
        (4, 1, Writer::for_elements),
        (2, 0, Writer::renew_from_slice),
        (2, 0, Writer::loop_and_change),
        (1, 0, Writer::loop_and_take),
    ],
    gives: &[(INT, 1, 0, |w, _| w.slice(BIGS, true).map(|s| format!("sum_bigs({s})")))],
    looks: &[
        (WORDS, 5, 0, |w, _| w.slice(WORDS, false)),
        (BIGS, 4, 0, |w, _| w.slice(BIGS, false)),
        (PACKS, 4, 0, |w, _| w.slice(PACKS, false)),
    ],
};

/// Parts that a function changes, `swap`, `list [x; n]` and loops over arrays. An edited part
/// points into the list, so each mistake writes to memory that has moved or ended.
const RUNS: Group = Group {
    is_on: |f| f.runs,
    statements: &[(5, 0, Writer::change_run), (1, 0, Writer::break_run)],
    gives: &[],
    looks: &[],
};

/// Types with type parameters. The same declaration gives an owned and a plain type.
const GENERICS: Group = Group {
    is_on: |f| f.generics,
    statements: &[(2, 1, Writer::match_side)],
    gives: &[
        (DUO, 2, 0, |w, _| Some(w.made(DUO))),
        (DUO, 6, 0, |w, _| w.take(DUO)),
        (DUO, 1, 0, |w, depth| Some(w.copy(DUO, depth))),
        (DUO, 6, 1, |w, depth| Some(w.generic(DUO, "", &[("first", TEXT), ("second", INT)], depth))),
        (DUO, 3, 1, |w, depth| w.call(DUO, depth, false)),
        (DUO, 1, 1, |w, depth| Some(w.match_value(DUO, depth))),
        (SPAN, 2, 0, |w, _| Some(w.made(SPAN))),
        (SPAN, 4, 0, |w, _| w.name_of(SPAN)),
        (SPAN, 4, 1, |w, depth| Some(w.generic(SPAN, "", &[("first", INT), ("second", INT)], depth))),
        (SPAN, 2, 1, |w, depth| w.call(SPAN, depth, false)),
        (SIDE, 2, 0, |w, _| Some(w.made(SIDE))),
        (SIDE, 6, 0, |w, _| w.take(SIDE)),
        (SIDE, 1, 0, |w, depth| Some(w.copy(SIDE, depth))),
        (SIDE, 3, 1, |w, depth| Some(w.generic(SIDE, ".Left", &[("word", TEXT)], depth))),
        (SIDE, 3, 1, |w, depth| Some(w.generic(SIDE, ".Right", &[("number", INT), ("pair", DUO)], depth))),
        (SIDE, 3, 1, |w, depth| w.call(SIDE, depth, false)),
        (TRAY, 2, 0, |w, _| Some(w.made(TRAY))),
        (TRAY, 6, 0, |w, _| w.take(TRAY)),
        (TRAY, 1, 0, |w, depth| Some(w.copy(TRAY, depth))),
        (TRAY, 3, 1, |w, depth| Some(w.tray_literal(depth))),
        (TRAY, 2, 1, |w, depth| w.call(TRAY, depth, false)),
        (TEXT, 1, 1, |w, depth| w.side_value(TEXT, depth)),
        (INT, 1, 1, |w, depth| w.side_value(INT, depth)),
        (BOOL, 1, 0, |w, depth| Some(w.operator(DUO, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(SPAN, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(SIDE, &["==", "!="], depth))),
        (BOOL, 1, 0, |w, depth| Some(w.operator(TRAY, &["==", "!="], depth))),
    ],
    looks: &[
        (TEXT, 1, 1, |w, depth| w.side_value(TEXT, depth)),
        (DUO, 6, 0, |w, _| w.name_of(DUO)),
        (DUO, 3, 0, |w, _| w.part(DUO)),
        (DUO, 1, 0, |w, _| Some(w.made(DUO))),
        (SIDE, 6, 0, |w, _| w.name_of(SIDE)),
        (SIDE, 1, 0, |w, _| Some(w.made(SIDE))),
        (TRAY, 6, 0, |w, _| w.name_of(TRAY)),
        (TRAY, 1, 0, |w, _| Some(w.made(TRAY))),
    ],
};

/// The way from a value with parts to a part: both types, and the steps. `[]` stands for
/// an index.
const PARTS: [(TyId, TyId, &str); 40] = [
    (DUO, TEXT, ".first"),
    (DUO, INT, ".second"),
    (SPAN, INT, ".first"),
    (SPAN, INT, ".second"),
    (TRAY, DUO, ".top"),
    (TRAY, DUO, ".items[]"),
    (TRAY, TEXT, ".items[].first"),
    (WORDS, TEXT, "[]"),
    (WORDS, TEXT, "[]"),
    (BIGS, BIG, "[]"),
    (BIGS, INT, "[].a"),
    (PACKS, PACK, "[]"),
    (PACKS, TEXT, "[].note"),
    (PACKS, STATE, "[].mood"),
    (PACKS, BIG, "[].big"),
    (PACKS, INT, "[].big.c"),
    (SHOP, WORDS, ".words"),
    (SHOP, PACKS, ".packs"),
    (SHOP, TEXT, ".note"),
    (SHOP, TEXT, ".words[]"),
    (SHOP, STATE, ".packs[].mood"),
    (CARD, MAYBE, ".title"),
    (CARD, MAYBE, ".title"),
    (CARD, COUNT, ".size"),
    (CARD, TEXT, ".name"),
    (BIG, INT, ".a"),
    (BIG, INT, ".e"),
    (PACK, TEXT, ".note"),
    (PACK, STATE, ".mood"),
    (PACK, BIG, ".big"),
    (PACK, INT, ".big.c"),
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

/// The steps to each part of the type that `take` can move out of a variable.
fn fields_to_take(ty: TyId) -> impl Iterator<Item = (TyId, &'static str)> {
    PARTS.iter().filter(move |p| p.0 == ty && !is_plain(p.1) && !p.2.contains('[')).map(|p| (p.1, p.2))
}

/// What the writer needs for each type except Int: its name, a function that makes a
/// value from an Int, and one that prints all its parts.
fn owned_type(ty: TyId) -> (&'static str, &'static str, &'static str) {
    match ty {
        TEXT => ("Text", "to_text", "print"),
        USER => ("User", "make_user", "show_user"),
        STATE => ("State", "make_state", "show_state"),
        BOX => ("Box", "make_box", "show_box"),
        NAMES => ("[Text; 2]", "make_names", "show_names"),
        BIG => ("Big", "make_big", "show_big"),
        PACK => ("Pack", "make_pack", "show_pack"),
        CARD => ("Card", "make_card", "show_card"),
        MAYBE => ("Option<Text>", "make_maybe", "show_maybe"),
        COUNT => ("Option<Int>", "make_count", "show_count"),
        WORDS => ("List<Text>", "make_words", "show_words"),
        BIGS => ("List<Big>", "make_bigs", "show_bigs"),
        PACKS => ("List<Pack>", "make_packs", "show_packs"),
        SHOP => ("Shop", "make_shop", "show_shop"),
        DUO => ("Pair<Text, Int>", "make_duo", "show_duo"),
        SPAN => ("Pair<Int, Int>", "make_span", "show_span"),
        SIDE => ("Either<Text, Int>", "make_side", "show_side"),
        TRAY => ("Tray<Pair<Text, Int>>", "make_tray", "show_tray"),
        _ => unreachable!("a type without tools"),
    }
}

/// These have no `take`, `copy` or `read`.
fn is_plain(ty: TyId) -> bool {
    matches!(ty, INT | BIG | COUNT | SPAN)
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
  return now;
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
      return user;
    }
    _ => {
    }
  }
  return copy(other);
}
fn put(take b: Box, take s: State, n: Int) -> Box {
  var now = take b;
  now.states[place(n)] = take s;
  return now;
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
  return u;
}
fn risky_state(read s: State, take t: Text) -> State
  errors E
{
  if s == State.Empty {
    let problem = E.Named { name: take t };
    fail problem;
  }
  return copy(s);
}
";

/// Functions that change values of their caller, after `FIELD_TOOLS`. `Big` has 40 bytes,
/// so C passes it as a pointer. Those with a second argument change the first one and then
/// print or return the other one, and `renewed` and its sisters give the old value in new
/// memory: only then two names for one value are seen.
const EDIT_TOOLS: &str = "\
struct Big {
  a: Int,
  b: Int,
  c: Int,
  d: Int,
  e: Int,
}
struct Pack {
  note: Text,
  big: Big,
  mood: State,
}
fn make_big(n: Int) -> Big {
  return Big { a: n % 100, b: 1, c: 2, d: n % 7, e: 5 };
}
fn make_pack(n: Int) -> Pack {
  return Pack { note: to_text(n), big: make_big(n + 1), mood: make_state(n) };
}
fn show_big(b: Big) -> Int
  effects Console
{
  print(b.a);
  print(b.b * 1000000 + b.c * 10000 + b.d * 100 + b.e);
  return b.a;
}
fn show_pack(read p: Pack) -> Int
  effects Console
{
  print(p.note);
  return show_big(p.big) + show_state(p.mood);
}
fn bump(edit n: Int) -> Int {
  n = (n + 1) % 100;
  return n;
}
fn trade(edit a: Int, edit b: Int) -> Int {
  let kept = a;
  a = b;
  b = kept;
  return a * 2 % 100 + b % 100;
}
fn bump_big(edit b: Big) -> Int {
  b.a = (b.a + 1) % 100;
  b.e = (b.e + b.a) % 100;
  return b.e;
}
fn turned(edit b: Big) -> Big {
  let was = b;
  b = Big { a: was.e, b: was.d, c: was.c, d: was.b, e: was.a };
  return was;
}
fn big_before(edit b: Big, was: Big) -> Int {
  b.a = (b.a + 1) % 100;
  return was.a * 100 + b.a;
}
fn big_after(was: Big, edit b: Big) -> Int {
  b.a = (b.a + 1) % 100;
  return was.a * 100 + b.a;
}
fn sum_big(b: Big, n: Int) -> Int {
  return b.a % 100 + b.e % 100 + n % 100;
}
fn renewed(edit t: Text) -> Text {
  let was = take t;
  t = to_text(len(was) + 100);
  return was;
}
fn grow(edit t: Text, read more: Text) -> Int
  effects Console
{
  if len(t) > 60 {
    t = to_text(len(more));
  }
  append(edit t, \"+\");
  print(more);
  append(edit t, more);
  return len(t);
}
fn cut(read more: Text, edit t: Text) -> Int
  effects Console
{
  t = to_text(len(t));
  append(edit t, \"-\");
  print(more);
  return len(more);
}
fn two(edit a: Text, edit b: Text)
  effects Console
{
  a = to_text(len(b));
  print(b);
  append(edit b, a);
  print(a);
}
fn risky_grow(edit t: Text, n: Int) -> Int
  errors E
{
  t = to_text(n);
  if n % 3 == 1 {
    fail E.Stop { at: n };
  }
  append(edit t, \"!\");
  return len(t);
}
fn risky_number(n: Int) -> Int
  errors E
{
  if n % 2 == 0 {
    fail E.Full;
  }
  return n % 100;
}
fn mix_in(edit n: Int, more: Int) -> Int {
  n = (n * 3 + more) % 100;
  return n;
}
fn risky_big(edit b: Big, n: Int) -> Int
  errors E
{
  b = Big { a: 77, b: risky_number(n)?, c: 3, d: 4, e: 5 };
  return b.b;
}
fn renewed_user(edit u: User) -> User {
  let was = copy(u);
  u.name = to_text(len(u.nick) + 200);
  u.age = (u.age + 1) % 100;
  return was;
}
fn age_up(edit u: User, read t: Text) -> Int
  effects Console
{
  u.age = (u.age + 1) % 100;
  u.nick = to_text(u.age);
  print(t);
  return u.age;
}
fn next_state(edit s: State) -> Text {
  let was = match s {
    State.Empty => \"empty\",
    State.Named { name } => copy(name),
    State.Full { note } => copy(note),
  };
  s = make_state(len(was));
  return was;
}
fn swapped(edit s: State, take other: State) -> State {
  let was = take s;
  s = take other;
  return was;
}
fn renewed_names(edit all: [Text; 2]) -> [Text; 2] {
  let was = take all;
  all = make_names(len(was[0]) + 300);
  return was;
}
fn change_names(edit all: [Text; 2]) -> Int {
  all[1] = to_text(len(all[0]) + 400);
  all[0] = \"\";
  return 1;
}
fn change_box(edit b: Box, n: Int) -> Text {
  bump(edit b.user.age);
  let was = next_state(edit b.states[place(n)]);
  b.user.name = copy(was);
  return was;
}
fn change_pack(edit p: Pack) -> Int {
  p.note = to_text(p.big.a);
  p.big.c = 9;
  return bump_big(edit p.big);
}
";

/// Functions for parts, after `EDIT_TOOLS`. `make_mixed` gives characters of 1 to 4 bytes,
/// and `border` a place where a text can be cut. `shorten` and `eat_start` give a start that
/// is right for each text, also after they have changed or freed it.
const CUT_TOOLS: &str = "\
fn make_mixed(n: Int) -> Text {
  var t = match n % 4 {
    0 => copy(\"aé€😀\"),
    1 => copy(\"😀\"),
    2 => copy(\"é\"),
    _ => copy(\"€z\"),
  };
  append(edit t, to_text(n));
  return t;
}
fn letter(n: Int) -> Int {
  return match n % 4 {
    0 => 'a',
    1 => 'é',
    2 => '€',
    _ => '😀',
  };
}
fn border(read t: Text, n: Int) -> Int {
  var at = n % 8;
  if at < 0 {
    at = 0;
  }
  while at < len(t) && byte_at(t, at) / 64 == 2 {
    at = at + 1;
  }
  if at > len(t) {
    return len(t);
  }
  return at;
}
fn spell(read t: Text) -> Int
  effects Console
{
  var n = 0;
  for c in t {
    print(c);
    n = n + 1;
  }
  return n;
}
fn wrapped(read t: Text) -> Text {
  var out = copy(\"[é\");
  if len(t) < 60 {
    append(edit out, t);
  }
  append(edit out, \"]\");
  return out;
}
fn shorten(edit t: Text) -> Int {
  t = make_mixed(len(t));
  return 0;
}
fn eat_start(take t: Text) -> Int {
  return 0;
}
";

/// Functions for values that can be missing, after `CUT_TOOLS`. `emptied` gives the old
/// value in new memory, and `nested` moves its value through two levels.
const OPTION_TOOLS: &str = "\
struct Card {
  title: Option<Text>,
  size: Option<Int>,
  name: Text,
}
fn make_maybe(n: Int) -> Option<Text> {
  if n % 4 == 3 {
    return Option.None;
  }
  return Option.Some { value: to_text(n) };
}
fn make_count(n: Int) -> Option<Int> {
  return match n % 4 {
    2 => Option.None,
    _ => Option.Some { value: n % 100 },
  };
}
fn make_card(n: Int) -> Card {
  return Card { title: make_maybe(n), size: make_count(n), name: to_text(n + 1) };
}
fn show_maybe(read o: Option<Text>) -> Int
  effects Console
{
  match o {
    Option.Some { value } => {
      print(value);
      return len(value);
    }
    Option.None => {
      print(\"none\");
    }
  }
  return 0;
}
fn show_count(o: Option<Int>) -> Int
  effects Console
{
  let n = match o {
    Option.Some { value } => value,
    Option.None => -7,
  };
  print(n);
  return n;
}
fn show_card(read c: Card) -> Int
  effects Console
{
  print(c.name);
  return show_maybe(c.title) + show_count(c.size);
}
fn or_else(take o: Option<Text>, take other: Text) -> Text {
  return match take o {
    Option.Some { value } => take value,
    Option.None => take other,
  };
}
fn first_of(take a: Option<Text>, read b: Option<Text>) -> Option<Text> {
  if a != Option.None {
    return a;
  }
  return copy(b);
}
fn nested(take o: Option<Text>) -> Option<Text> {
  let twice = Option<Option<Text>>.Some { value: take o };
  return match take twice {
    Option.Some { value } => take value,
    Option.None => Option.None,
  };
}
fn emptied(edit o: Option<Text>) -> Option<Text> {
  let was = copy(o);
  o = Option.None;
  return was;
}
fn count_up(edit o: Option<Int>) -> Int {
  match o {
    Option.Some { value } => {
      o = Option.Some { value: (value + 1) % 100 };
      return value;
    }
    Option.None => {
      o = Option.Some { value: 0 };
    }
  }
  return -1;
}
fn retitled(edit c: Card, take t: Text) -> Option<Text> {
  let was = copy(c.title);
  c.title = Option.Some { value: take t };
  count_up(edit c.size);
  return was;
}
fn risky_maybe(take o: Option<Text>, n: Int) -> Option<Text>
  errors E
{
  if n % 4 == 1 {
    fail E.Named { name: or_else(take o, \"gone\") };
  }
  return Option.Some { value: risky(n)? };
}
";

/// Functions for lists, after `OPTION_TOOLS`. Each leaves at least two elements. `reset_`
/// and `eat_` give an index that is right for each list, after they have ended the old
/// list and used its memory for other values.
const GROWING_TOOLS: &str = "\
struct Shop {
  words: List<Text>,
  packs: List<Pack>,
  note: Text,
}
fn make_words(n: Int) -> List<Text> {
  return list [to_text(n), to_text(n + 20)];
}
fn make_bigs(n: Int) -> List<Big> {
  var all = list<Big> [];
  for i in 0..2 + place(n) {
    push(edit all, make_big(n + i));
  }
  return all;
}
fn make_packs(n: Int) -> List<Pack> {
  return list [make_pack(n), make_pack(n + 1)];
}
fn make_shop(n: Int) -> Shop {
  return Shop { words: make_words(n), packs: make_packs(n), note: to_text(n) };
}
fn show_words(read all: List<Text>) -> Int
  effects Console
{
  for i in 0..len(all) {
    print(all[i]);
  }
  return len(all);
}
fn show_bigs(read all: List<Big>) -> Int
  effects Console
{
  for i in 0..len(all) {
    show_big(all[i]);
  }
  return len(all);
}
fn show_packs(read all: List<Pack>) -> Int
  effects Console
{
  for i in 0..len(all) {
    show_pack(all[i]);
  }
  return len(all);
}
fn show_shop(read s: Shop) -> Int
  effects Console
{
  print(s.note);
  return show_words(s.words) + show_packs(s.packs);
}
fn add_word(edit all: List<Text>, take t: Text) -> Int {
  if len(all) > 8 {
    all = make_words(len(t));
  }
  push(edit all, take t);
  return len(all);
}
fn pull_word(edit all: List<Text>) -> Text {
  let was = remove(edit all, 0);
  all = make_words(len(was) + 50);
  return was;
}
fn reset_words(edit all: List<Text>) -> Int {
  all = make_words(len(all) + 60);
  return 0;
}
fn renewed_words(edit all: List<Text>) -> List<Text> {
  let was = copy(all);
  all = make_words(len(was) + 70);
  return was;
}
fn drop_words(take all: List<Text>) {
}
fn eat_words(take all: List<Text>) -> Int {
  drop_words(take all);
  let other = make_words(88);
  return place(len(other[0]));
}
fn fresh_first(take all: List<Text>) -> Text {
  return copy(all[0]);
}
fn risky_words(edit all: List<Text>, n: Int) -> Int
  errors E
{
  if len(all) > 8 {
    pop(edit all);
  }
  push(edit all, risky(n)?);
  insert(edit all, place(n), risky(n + 1)?);
  return len(all);
}
fn risky_list(n: Int) -> List<Text>
  errors E
{
  return list [risky(n)?, to_text(n), risky(n + 1)?];
}
fn add_big(edit all: List<Big>, b: Big) -> Int {
  push(edit all, b);
  if len(all) > 8 {
    all = make_bigs(b.a);
  }
  return len(all);
}
fn pull_big(edit all: List<Big>) -> Big {
  let was = remove(edit all, 0);
  all = make_bigs(was.a + 1);
  return was;
}
fn reset_bigs(edit all: List<Big>) -> Int {
  all = make_bigs(len(all) + 40);
  return 0;
}
fn drop_bigs(take all: List<Big>) {
}
fn eat_bigs(take all: List<Big>) -> Int {
  drop_bigs(take all);
  let other = make_bigs(55);
  return place(other[0].a);
}
fn last_big(take all: List<Big>) -> Big {
  return all[len(all) - 1];
}
fn last_number(take all: List<Big>) -> Int {
  return all[len(all) - 1].a;
}
fn last_length(take all: List<Text>) -> Int {
  return len(all[len(all) - 1]);
}
fn big_and(b: Big, take all: List<Big>) -> Int {
  drop_bigs(take all);
  let other = make_bigs(56);
  return b.a * 100 + b.e + other[0].a;
}
fn big_or(b: Big, edit all: List<Big>) -> Int {
  all[0].a = 7;
  all[1].a = 8;
  all = make_bigs(57);
  return b.a * 100 + b.e;
}
fn add_pack(edit all: List<Pack>, take p: Pack) -> Int {
  if len(all) > 8 {
    all = make_packs(p.big.a);
  }
  push(edit all, take p);
  return len(all);
}
fn pull_pack(edit all: List<Pack>) -> Pack {
  let was = remove(edit all, 0);
  all = make_packs(len(was.note) + 80);
  return was;
}
fn reset_packs(edit all: List<Pack>) -> Int {
  all = make_packs(len(all) + 60);
  return 0;
}
fn drop_packs(take all: List<Pack>) {
}
fn eat_packs(take all: List<Pack>) -> Int {
  drop_packs(take all);
  let other = make_packs(66);
  return place(other[0].big.a);
}
fn sell(edit s: Shop, n: Int) -> Text {
  push(edit s.words, to_text(n));
  let was = remove(edit s.words, place(n));
  s.packs[0].note = copy(was);
  push(edit s.packs, remove(edit s.packs, 0));
  return was;
}
";

/// Functions for parts of lists and loops over elements, after `GROWING_TOOLS`. The `pair_`
/// ones end the list `all` and use its memory again, and then read `some`.
const LOOP_TOOLS: &str = "\
fn sum_bigs(read all: List<Big>) -> Int {
  var sum = 0;
  for b in all {
    sum = (sum + b.a + b.e) % 1000;
  }
  return sum;
}
fn joined(read all: List<Text>) -> Text {
  var out = \"\";
  for t in all {
    if len(out) + len(t) > 40 {
      break;
    }
    append(edit out, t);
  }
  return out;
}
fn named_like(read all: List<Pack>, n: Int) -> Text
  errors E
{
  for p in all {
    if p.big.a % 4 == n {
      return copy(p.note);
    }
    let t = risky(p.big.b)?;
  }
  return to_text(n);
}
fn pair_words(read some: List<Text>, edit all: List<Text>) -> Int
  effects Console
{
  all = make_words(len(some) + 90);
  return show_words(some);
}
fn pair_bigs(read some: List<Big>, edit all: List<Big>) -> Int
  effects Console
{
  all = make_bigs(len(some) + 90);
  return show_bigs(some);
}
fn pair_packs(read some: List<Pack>, edit all: List<Pack>) -> Int
  effects Console
{
  all = make_packs(len(some) + 90);
  return show_packs(some);
}
fn two_bigs(n: Int) -> [Big; 2] {
  return [make_big(n), make_big(n + 1)];
}
fn pair_two(read some: List<Big>, edit all: [Big; 2]) -> Int
  effects Console
{
  all = two_bigs(len(some) + 90);
  return show_bigs(some);
}
fn show_words_and(read some: List<Text>, n: Int) -> Int
  effects Console
{
  return show_words(some) + n;
}
fn show_bigs_and(read some: List<Big>, n: Int) -> Int
  effects Console
{
  return show_bigs(some) + n;
}
fn show_packs_and(read some: List<Pack>, n: Int) -> Int
  effects Console
{
  return show_packs(some) + n;
}
";

/// Functions for types with type parameters, after `LOOP_TOOLS`. A tray has at least two
/// items. `trade_all` makes the copies of `traded` that the programs call. `traded` reads
/// `next` after it changed `x`, and takes `other` on one way only. `raise_all` does the same
/// for `raised`, which compares. Its copy for `Float` runs only there, because the programs
/// have no variable with this type.
const GENERIC_TOOLS: &str = "\
struct Pair<A, B> {
  first: A,
  second: B,
}
enum Either<L, R> {
  Left { word: L },
  Right { number: R, pair: Pair<L, R> },
}
struct Tray<T> {
  items: List<T>,
  top: T,
}
fn make_duo(n: Int) -> Pair<Text, Int> {
  return Pair { first: to_text(n), second: n % 100 };
}
fn make_span(n: Int) -> Pair<Int, Int> {
  let pair = Pair { first: n % 100, second: n % 7 };
  return pair;
}
fn make_side(n: Int) -> Either<Text, Int> {
  if n % 3 == 0 {
    return Either.Right { number: n % 100, pair: make_duo(n) };
  }
  return Either.Left { word: to_text(n) };
}
fn make_tray(n: Int) -> Tray<Pair<Text, Int>> {
  let tray = Tray { items: list [make_duo(n), make_duo(n + 1)], top: make_duo(n + 2) };
  return tray;
}
fn show_duo(read p: Pair<Text, Int>) -> Int
  effects Console
{
  print(p.first);
  return p.second;
}
fn show_span(p: Pair<Int, Int>) -> Int
  effects Console
{
  print(p.first * 1000 + p.second);
  return p.first;
}
fn show_side(read s: Either<Text, Int>) -> Int
  effects Console
{
  match s {
    Either.Left { word } => {
      print(word);
    }
    Either.Right { number, pair } => {
      return number + show_duo(pair);
    }
  }
  return 1;
}
fn show_tray(read t: Tray<Pair<Text, Int>>) -> Int
  effects Console
{
  for p in t.items {
    show_duo(p);
  }
  return show_duo(t.top);
}
fn renewed_duo(edit p: Pair<Text, Int>) -> Pair<Text, Int> {
  let was = copy(p);
  p.first = to_text(p.second + 500);
  return was;
}
fn relabel(take p: Pair<Text, Int>, take t: Text) -> Pair<Text, Int> {
  var now = take p;
  now.first = take t;
  return now;
}
fn risky_duo(read t: Text, n: Int) -> Pair<Text, Int>
  errors E
{
  return Pair { first: copy(t), second: risky_number(n)? };
}
fn turned_span(edit p: Pair<Int, Int>) -> Pair<Int, Int> {
  let was = p;
  p = Pair { first: was.second, second: was.first };
  return was;
}
fn word_of(take s: Either<Text, Int>) -> Text {
  return match take s {
    Either.Left { word } => take word,
    Either.Right { pair } => take pair.first,
  };
}
fn turned_side(edit s: Either<Text, Int>) -> Either<Text, Int> {
  let was = take s;
  s = match was {
    Either.Left { word } => Either.Right { number: len(word), pair: Pair { first: copy(word), second: 1 } },
    Either.Right { number } => Either.Left { word: to_text(number) },
  };
  return was;
}
fn pull_duo(edit t: Tray<Pair<Text, Int>>) -> Pair<Text, Int> {
  let was = remove(edit t.items, 0);
  push(edit t.items, make_duo(len(was.first) + 90));
  return was;
}
fn stack_duo(edit t: Tray<Pair<Text, Int>>, take p: Pair<Text, Int>) -> Int {
  if len(t.items) > 8 {
    t = make_tray(p.second);
  }
  push(edit t.items, take p);
  return len(t.items);
}
fn top_of(take t: Tray<Pair<Text, Int>>) -> Pair<Text, Int> {
  return take t.top;
}
fn traded<T>(edit x: T, read next: T, take other: T, n: Int) -> T {
  let was = take x;
  if n % 2 == 0 {
    x = take other;
  } else {
    x = copy(was);
  }
  if n % 3 == 0 {
    x = copy(next);
  }
  return was;
}
fn trade_all(n: Int) -> Int {
  var number = n;
  traded(edit number, 1, 2, n);
  var word = to_text(n);
  traded(edit word, \"b\", \"c\", n);
  var big = make_big(n);
  traded(edit big, big, big, n);
  var duo = make_duo(n);
  traded(edit duo, make_duo(1), make_duo(2), n);
  return number;
}
fn raised<T>(edit best: T, read next: T, take other: T) -> T
  where T: Order
{
  if best < next {
    best = copy(next);
  }
  if other >= best && other != next {
    let was = take best;
    best = take other;
    return was;
  }
  return other;
}
fn raise_all(n: Int) -> Int {
  var number = n % 100;
  let least = raised(edit number, 7, 50 - number);
  var word = to_text(n);
  let first = raised(edit word, \"3\", to_text(least));
  var half = to_float(number) * 0.5;
  let low = raised(edit half, 2.5, to_float(len(first)));
  return number + len(word) + to_int(half + low);
}
";

/// Functions with a run, for `change_run` and `break_run`. `Writer::call` does not know them,
/// because it has no argument for a run, and so none of them may print.
const CHANGED_TOOLS: &str = "\
fn turn<T>(edit items: [T]) {
  for i in 0..len(items) / 2 {
    swap(edit items, i, len(items) - 1 - i);
  }
}
fn shifted<T>(edit items: [T], take x: T) -> T {
  let was = copy(items[0]);
  for i in 1..len(items) {
    swap(edit items, i - 1, i);
  }
  items[len(items) - 1] = take x;
  return was;
}
fn stopped<T>(edit items: [T], n: Int) -> Int
  errors E
{
  for i in 0..len(items) {
    items[i] = copy(items[(i + n) % len(items)]);
    turn(edit items[0..i + 1]);
    if i == n % 4 {
      fail E.Stop { at: i };
    }
  }
  return len(items);
}
fn first_from<T>(edit items: [T], n: Int, read all: List<T>) -> Int {
  items[0] = copy(all[len(all) - 1]);
  return n + len(items);
}
fn both_runs<T>(edit a: [T], edit b: [T]) {
  a[0] = copy(b[0]);
}
";

/// The start of each random program. All of it is `pub`, because a random function can be `pub`
/// too, and then its signature and its `requires` can name only such things.
fn all_tools() -> String {
    let tools = format!("{TOOLS}{FIELD_TOOLS}{EDIT_TOOLS}{CUT_TOOLS}{OPTION_TOOLS}{GROWING_TOOLS}{LOOP_TOOLS}{GENERIC_TOOLS}{CHANGED_TOOLS}");
    let begins = |line: &str| ["const ", "struct ", "enum ", "error ", "fn "].iter().any(|word| line.starts_with(word));
    tools.split_inclusive('\n').map(|line| if begins(line) { format!("pub {line}") } else { line.to_string() }).collect()
}

/// Functions that each random program can call. Their texts own memory, and `show`,
/// `mixed` and `longer` read the bytes: only then a text that ended too early is seen.
const TOOLS: &str = "\
const TWO = FOUR / 2;
const FOUR = 7 - 3;
const WORD = \"ab\";
error E {
  Stop { at: Int },
  Full,
  Named { name: Text },
}
fn make_text(n: Int) -> Text {
  return to_text(n);
}
fn same(take t: Text) -> Text {
  return t;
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
    return a;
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
/// a position that gives, or an `edit`. `Written` removes it.
const NEEDED: char = '\u{1}';

/// One in this many choices breaks a rule. More would leave too few programs that the
/// checker accepts, and without mistakes a rule that is missing in the checker would
/// never be seen. The number follows the size of the programs: with the parts, each has
/// more choices.
const MISTAKES: u64 = 400;

/// Levels of blocks inside a function.
const BLOCKS: u32 = 3;

/// Shapes in which mistakes were found or missed before. The test counts the programs
/// that have them.
const SHAPES: [&str; 74] = [
    "a part of a list that a function changes",
    "a part of an array that a function changes",
    "a `swap`",
    "a list of one value many times",
    "a loop over an array",
    "a failing case",
    "a failing case while another value waits",
    "a case with several variants",
    "a function with `where`",
    "a plain old value",
    "an old value of what the function changes",
    "an old value of what the function takes or looks at",
    "an old value that only `vet check` has",
    "an old value that an error ends",
    "a function with type parameters that gets an Int",
    "a function with type parameters that gets a plain struct",
    "a function with type parameters that gets an owned type",
    "a type with parameters that gets its types from its fields",
    "a type with parameters that gets its types from its position",
    "a type with parameters that has its types between `<` and `>`",
    "a case that owns the inside of an enum with type parameters",
    "a struct of 40 bytes that is read before an `edit` of its list",
    "a field of a made value",
    "a field with another name",
    "a field with another name inside a case with its own name",
    "a part of a list",
    "a part of an array",
    "a part of a new list",
    "a new list from a part of the old one",
    "a loop over the elements of a variable",
    "a loop over a new list",
    "another way out of a loop over a new list",
    "a `push` to a list",
    "a list that a statement uses twice",
    "an element that is read before its list ends",
    "a nested `edit` of what the outer call edits",
    "a `match` on a text",
    "a `match` on a part of a text",
    "a `match` on a text that it takes",
    "a new `Option` from the inside of the old one",
    "an `Option.None` that gets its type from its position",
    "a case that owns the value of an `Option`",
    "a `push`",
    "a `take` of a field",
    "a `match` on a field that it takes",
    "a look at what a `take` of a field left",
    "a new value for a field that is gone",
    "a new value for a variable that lost a field",
    "a part of a variable",
    "a part of a new text",
    "a new text from a part of the old one",
    "a loop over a variable",
    "a loop over a new text",
    "another way out of a loop over a new text",
    "an `edit` of a variable that the statement uses",
    "an `edit` of a part",
    "a call with an `edit` as an argument",
    "a plain value that is read before an `edit`",
    "a value with a `?` for an `edit` parameter",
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
    /// Statements that break O8 in each program. The loss of some parts of the rule
    /// changes no output today: both engines find an element of an array after they have
    /// its index. With lists, they would read memory that is gone.
    broken: Vec<String>,
}

impl Written {
    fn new(marked: &str, shapes: BTreeSet<&'static str>, broken: Vec<String>) -> Written {
        let (mut text, mut needed) = (String::new(), vec![]);
        for (i, part) in marked.split(NEEDED).enumerate() {
            let at = text.len();
            text.push_str(part);
            if i == 0 {
                continue;
            }
            if part.starts_with("take ") || part.starts_with("edit ") {
                needed.push((at..at + 5, String::new()));
            } else {
                let inside = part.strip_prefix("copy(").expect("the mark is before `take`, `edit` or `copy`");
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
        Written { text, needed, shapes, broken }
    }
}

#[derive(Clone)]
struct Sig {
    name: String,
    params: Vec<(TyId, Hold)>,
    ret: TyId,
    fails: bool,
    prints: bool,
}

struct Var {
    name: String,
    ty: TyId,
    can_take: bool,
    can_change: bool,
    /// An `edit` parameter. It must have a value at each way out of the function.
    is_edit: bool,
}

/// What the writer believes at one point: the variables and fields without a value, and
/// whether the point is never reached. A path is an index into `Writer::vars` and the
/// steps to the field, which are empty for the whole variable. No path is inside another.
#[derive(Clone, Default)]
struct Ways {
    gone: BTreeSet<(usize, &'static str)>,
    dead: bool,
}

impl Ways {
    fn dead() -> Ways {
        Ways { gone: BTreeSet::new(), dead: true }
    }

    fn join(ways: &[Ways]) -> Ways {
        let arrive: Vec<&Ways> = ways.iter().filter(|w| !w.dead).collect();
        let all: BTreeSet<(usize, &'static str)> = arrive.iter().flat_map(|w| &w.gone).copied().collect();
        let is_inside = |g: &(usize, &str)| all.iter().any(|h| h != g && h.0 == g.0 && g.1.starts_with(h.1));
        Ways { gone: all.iter().filter(|g| !is_inside(g)).copied().collect(), dead: arrive.is_empty() }
    }

    /// Whether this part of the variable is there. Without steps: the whole one.
    fn has(&self, i: usize, steps: &str) -> bool {
        !self.gone.iter().any(|g| g.0 == i && (g.1.starts_with(steps) || steps.starts_with(g.1)))
    }

    fn take(&mut self, i: usize, steps: &'static str) {
        if !self.dead {
            self.gone.insert((i, steps));
        }
    }

    /// This part has a new value.
    fn restore(&mut self, i: usize, steps: &str) {
        self.gone.retain(|g| g.0 != i || !g.1.starts_with(steps));
    }
}

/// What a `match` is on, each pattern with its case, and what is gone after each case.
type Cases = (String, Vec<(String, String)>, Vec<Ways>);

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
    broken: Vec<String>,
    // The function that is written now.
    vars: Vec<Var>,
    ways: Ways,
    loops: Vec<OpenLoop>,
    ret: TyId,
    can_fail: bool,
    fails: bool,
    // The statement that is written now.
    /// Variables that it uses already. They are chosen often.
    near: Vec<usize>,
    /// Variables that a call or comparison around this point looks at.
    looked: Vec<usize>,
    /// Variables that a call around this point has as `edit`. Nothing owned can look at
    /// them, but a plain part can still be read.
    /// Each with whether its place has no index: then a nested call can edit it too.
    held: Vec<(usize, bool)>,
    /// How many of these belong to calls around the one that is written now.
    outer: usize,
    /// Variables that get a new value for a field: their `edit` is right, and `take` not.
    /// All `edit` parameters, while the values of a way out are written.
    kept: Vec<usize>,
    /// The field that gets a new value: a `take` of it is right.
    target: Option<(usize, &'static str)>,
    /// How many arguments with an owned value wait for their call.
    waiting: usize,
    /// How many owned parts wait for the end of their literal.
    building: usize,
    /// Variables that a `match` around this point looks into. Not each case has a name.
    locked: Vec<usize>,
    /// Each owned name that looks into a variable, and that variable.
    views: Vec<(usize, usize)>,
    /// Whether the position gives an `Option.None` its type.
    has_type: bool,
}

/// A program with four functions and `main`, after `all_tools`. It parses, its types are
/// right, and it ends without a bug, but it can break the rules of ownership.
fn written(rng: &mut Rng, forms: &Forms) -> Written {
    static SIGS: OnceLock<Vec<Sig>> = OnceLock::new();
    let sigs = SIGS.get_or_init(|| {
        let tools = program(&Source::new("t.vet", &all_tools()));
        for ty in [USER, STATE, BOX, NAMES, BIG, PACK, CARD, MAYBE, COUNT, WORDS, BIGS, PACKS, SHOP, DUO, SPAN, SIDE, TRAY] {
            assert_eq!(tools.type_name(ty), owned_type(ty).0, "the constants of the types are wrong");
        }
        // Also a copy has no `read` for a plain type, as if somebody wrote it for that type.
        assert!(tools.funcs.iter().flat_map(|f| &f.params).all(|p| p.hold != Hold::Look || tools.is_owned(p.ty)));
        let sig = |f: &Func| Sig {
            name: f.name.clone(),
            params: f.params.iter().map(|p| (p.ty, p.hold)).collect(),
            ret: f.ret,
            fails: !f.errors.is_empty(),
            prints: f.uses_console,
        };
        // `call_inside` prefers early functions. At the end, where the program has them, the
        // copies would be rare, and at the start they would be in most programs.
        let (copies, declared): (Vec<&Func>, Vec<&Func>) = tools.funcs.iter().filter(|f| f.params.iter().all(|p| p.hold != Hold::EditRun)).partition(|f| !f.type_args.is_empty());
        let copies: Vec<&Func> = copies.into_iter().filter(|f| f.type_args != [FLOAT]).collect();
        let types = |name: &str| copies.iter().filter(|f| f.name == name).map(|f| f.type_args.as_slice()).collect::<BTreeSet<&[TyId]>>();
        assert_eq!(types("traded"), [&[INT][..], &[TEXT], &[BIG], &[DUO]].into());
        assert_eq!(types("raised"), [&[INT][..], &[TEXT]].into());
        let (early, late) = declared.split_at(declared.len() / 2);
        early.iter().chain(&copies).chain(late).map(|f| sig(f)).collect()
    });
    let mut w = Writer {
        rng: Rng::new(rng.next()),
        forms: *forms,
        sigs: sigs.clone(),
        names: 0,
        shapes: BTreeSet::new(),
        broken: vec![],
        vars: vec![],
        ways: Ways::default(),
        loops: vec![],
        ret: UNIT,
        can_fail: false,
        fails: false,
        near: vec![],
        looked: vec![],
        held: vec![],
        outer: 0,
        kept: vec![],
        target: None,
        waiting: 0,
        building: 0,
        locked: vec![],
        views: vec![],
        has_type: true,
    };
    let functions: String = (0..4).map(|i| w.function(i)).collect();
    let main = w.main();
    Written::new(&format!("{}{functions}{main}", all_tools()), w.shapes, w.broken)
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
        self.variable_with(ty, "", to_take)
    }

    /// The same for a use of the part that these steps lead to.
    fn variable_with(&mut self, ty: TyId, steps: &str, to_take: bool) -> Option<usize> {
        let mistake = self.mistake();
        let mut fit: Vec<usize> = (0..self.vars.len())
            .filter(|i| self.vars[*i].ty == ty && (!to_take || self.vars[*i].can_take))
            .filter(|i| mistake || self.ways.has(*i, steps))
            .collect();
        // The rule about overlap needs its own mistakes, or the test would miss its loss.
        if to_take && !self.one_in(10) {
            fit.retain(|i| !self.looked.contains(i));
        }
        if !is_plain(ty) && !self.held.is_empty() && !self.one_in(40) {
            fit.retain(|i| self.held.iter().all(|h| h.0 != *i));
        }
        // `x.name = same(take x.name);` is right, and with `take x` it is not.
        if to_take && !self.one_in(20) {
            fit.retain(|i| !self.kept.contains(i) || self.target.is_some_and(|t| t.0 == *i && (steps.starts_with(t.1) || !t.1.starts_with(steps))));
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
        if self.forms.generics && self.one_in(6) {
            return self.pick(&[DUO, DUO, SPAN, SIDE, TRAY]);
        }
        if self.forms.lists && self.one_in(3) {
            return self.pick(&[WORDS, BIGS, PACKS, SHOP]);
        }
        if self.forms.options && self.one_in(4) {
            return self.pick(&[MAYBE, MAYBE, COUNT, CARD]);
        }
        let with_parts = self.forms.fields && self.one_in(2);
        match (with_parts, self.forms.edit) {
            (true, true) => self.pick(&[USER, STATE, BOX, NAMES, PACK]),
            (true, false) => self.pick(&[USER, STATE, BOX, NAMES]),
            (false, true) => self.pick(&[TEXT, TEXT, INT, BIG]),
            (false, false) => self.pick(&[TEXT, TEXT, INT]),
        }
    }

    fn new_variable(&mut self, ty: TyId, can_change: bool) -> String {
        self.names += 1;
        let name = format!("x{}", self.names);
        self.vars.push(Var { name: name.clone(), ty, can_take: true, can_change, is_edit: false });
        name
    }

    // ------------------------------------------------------------ expressions

    /// `take x`, or `take x.name`.
    fn take(&mut self, ty: TyId) -> Option<String> {
        let fields: Vec<_> = PARTS.iter().filter(|p| p.1 == ty && fields_to_take(p.0).any(|f| f.1 == p.2)).map(|p| (p.0, p.2)).collect();
        let (of, steps) = if self.forms.fields && !fields.is_empty() && self.one_in(3) { self.pick(&fields) } else { (ty, "") };
        let i = self.variable_with(of, steps, true)?;
        // In a loop, only a way out can follow, so it is rare.
        let is_outer = self.loops.last().is_some_and(|l| i < l.height);
        if is_outer && !self.vars[i].can_change && !self.one_in(3) {
            return None;
        }
        if !steps.is_empty() {
            self.shapes.insert("a `take` of a field");
        }
        self.ways.take(i, steps);
        let place = format!("{}{steps}", self.vars[i].name);
        Some(if self.mistake() { place } else { format!("{NEEDED}take {place}") })
    }

    fn copy(&mut self, ty: TyId, depth: u32) -> String {
        let looked = self.look(ty, depth.saturating_sub(1));
        // Only a field, an element or a part of a new value starts with a parenthesis. A look
        // at a text ends with a bracket only if it is an element or a part.
        let is_place = self.root(&looked).is_some() || looked.starts_with('(') || ty == TEXT && looked.ends_with(']');
        let mark = if is_place { NEEDED.to_string() } else { String::new() };
        format!("{mark}copy({looked})")
    }

    /// The variables that `edit` can stand before, each with the steps to a part of the
    /// type. Without `free`, also those that the rules forbid at this point.
    fn editable(&self, ty: TyId, free: bool) -> Vec<(usize, &'static str)> {
        let is_held = |i: usize| self.held.iter().enumerate().any(|(n, h)| h.0 == i && !(h.1 && n < self.outer));
        let is_free = |i: usize| !free || !self.looked.contains(&i) && !self.locked.contains(&i) && !is_held(i);
        let mut fit = vec![];
        for (i, v) in self.vars.iter().enumerate().filter(|(i, v)| v.can_change && is_free(*i)) {
            if v.ty == ty {
                fit.push((i, ""));
            }
            fit.extend(PARTS.iter().filter(|p| p.0 == v.ty && p.1 == ty).map(|p| (i, p.2)));
        }
        fit.retain(|f| !free || self.ways.has(f.0, f.1));
        fit
    }

    /// An `edit` argument. `call` has checked that one exists.
    fn edited(&mut self, ty: TyId) -> String {
        let free = !self.one_in(20);
        let mut fit = self.editable(ty, free);
        if fit.is_empty() {
            fit = self.editable(ty, false);
        }
        let near: Vec<_> = fit.iter().copied().filter(|f| self.near.contains(&f.0)).collect();
        if !near.is_empty() && !self.one_in(3) {
            self.shapes.insert("an `edit` of a variable that the statement uses");
            fit = near;
        }
        let (i, steps) = self.pick(&fit);
        self.near.push(i);
        let name = self.vars[i].name.clone();
        let place = self.path(&name, steps);
        if !steps.is_empty() {
            self.shapes.insert("an `edit` of a part");
        }
        if self.held.iter().take(self.outer).any(|h| *h == (i, true)) {
            self.shapes.insert("a nested `edit` of what the outer call edits");
        }
        self.held.push((i, !steps.contains('[')));
        format!("{NEEDED}edit {place}")
    }

    /// A call that gives this type, with its error handled. With `takes`, a `take` or
    /// `edit` of a variable stands somewhere in its arguments, if the writer finds one.
    fn call(&mut self, ty: TyId, depth: u32, takes: bool) -> Option<String> {
        let outer = std::mem::replace(&mut self.outer, self.held.len());
        let call = self.call_inside(ty, depth, takes);
        self.outer = outer;
        call
    }

    /// `call`, after it has marked where its own `edit` arguments begin.
    fn call_inside(&mut self, ty: TyId, depth: u32, takes: bool) -> Option<String> {
        let is_change = |(ty, hold): &(TyId, Hold)| *hold == Hold::Edit || *hold == Hold::Own && !is_plain(*ty);
        let fit: Vec<usize> = (0..self.sigs.len())
            .filter(|i| self.sigs[*i].ret == ty && (!takes || self.sigs[*i].params.iter().any(is_change)))
            .filter(|i| {
                // Each `edit` needs a variable of its own.
                let edits: Vec<TyId> = self.sigs[*i].params.iter().filter(|p| p.1 == Hold::Edit).map(|p| p.0).collect();
                let has_variables = |ty: &TyId| self.editable(*ty, true).iter().map(|f| f.0).collect::<BTreeSet<_>>().len() >= edits.len();
                edits.is_empty() || self.forms.edit && edits.iter().all(has_variables)
            })
            .collect();
        if fit.is_empty() {
            return None;
        }
        // The functions of the program come last and are rarer: they do much more work.
        let chosen = self.pick(&fit).min(self.pick(&fit));
        let sig = self.sigs[chosen].clone();
        let (looked, held) = (self.looked.len(), self.held.len());
        let waiting = self.waiting;
        let has_type = std::mem::replace(&mut self.has_type, true);
        let mut args = vec![];
        for (ty, hold) in &sig.params {
            if *hold == Hold::Edit {
                let arg = self.edited(*ty);
                args.push(arg);
                continue;
            }
            let arg = self.argument(*ty, *hold == Hold::Look, depth);
            if *hold == Hold::Look {
                self.looks_at(&arg);
            }
            // A value that this statement owns is a call or a `take`. A name and a
            // literal have no parenthesis and no space.
            if !is_plain(*ty) && arg.contains(['(', ' ']) {
                self.waiting += 1;
            }
            args.push(arg);
        }
        self.looked.truncate(looked);
        self.held.truncate(held);
        self.waiting = waiting;
        self.has_type = has_type;
        if sig.name == "traded" {
            self.shapes.insert(match ty {
                INT => "a function with type parameters that gets an Int",
                BIG => "a function with type parameters that gets a plain struct",
                _ => "a function with type parameters that gets an owned type",
            });
        }
        if sig.name == "raised" {
            self.shapes.insert("a function with `where`");
        }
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
                if call.contains("edit ") {
                    self.shapes.insert("a call with an `edit` as an argument");
                }
                return call;
            }
        }
        if looks { self.look(ty, below) } else { self.give(ty, below) }
    }

    fn handled(&mut self, call: String, ty: TyId, depth: u32) -> String {
        // A `?` can leave, and then each `edit` parameter needs a value.
        let owes = self.ways.gone.iter().any(|g| self.vars[g.0].is_edit) && !self.one_in(20);
        if self.can_fail && !owes && !self.one_in(3) {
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
            self.vars.push(Var { name: "at".to_string(), ty: INT, can_take: false, can_change: false, is_edit: false });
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
        let last = match self.failing() {
            Some(fail) => fail,
            None => self.case(ty, depth),
        };
        let pattern = if ways.len() == 1 && self.one_in(2) { "E.Stop | E.Full | E.Named" } else { "_" };
        arms.push_str(&format!("{pattern} => {last},"));
        ways.push(self.ways.clone());
        self.meet(&ways);
        format!("{call} catch {{ {arms} }}")
    }

    /// The value of one case. After a call without a result it is such a call too.
    fn case(&mut self, ty: TyId, depth: u32) -> String {
        let below = depth.saturating_sub(1);
        if ty == UNIT { format!("drop_it({})", self.give(TEXT, below)) } else { self.give(ty, below) }
    }

    /// A `fail` as the value of a case, sometimes. It leaves from the middle of an
    /// expression, as a `?` does.
    fn failing(&mut self) -> Option<String> {
        let owes = self.ways.gone.iter().any(|g| self.vars[g.0].is_edit);
        if !self.can_fail || owes || !self.one_in(4) {
            return None;
        }
        self.fails = true;
        self.shapes.insert("a failing case");
        if self.waiting + self.building > 0 {
            self.shapes.insert("a failing case while another value waits");
        }
        let error = if self.forms.fields && self.one_in(2) { self.literal("E.Named", &[("name", TEXT)], 1) } else { self.pick(&["E.Full", "E.Stop { at: TWO }"]).to_string() };
        self.ways = Ways::dead();
        Some(format!("fail {error}"))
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
        let other = match self.failing() {
            Some(fail) => fail,
            None => self.give(ty, depth - 1),
        };
        self.meet(&[after, self.ways.clone()]);
        let numbers = self.pick(&["1", "1 | 3", "TWO | 0", "FOUR | 1 | -2"]);
        // Which case fails must not matter for the type.
        if other.starts_with("fail ") && self.one_in(2) {
            return format!("match ({on}) {{ 0 | 5 => {other}, _ => {first}, }}");
        }
        format!("match ({on}) {{ {numbers} => {first}, _ => {other}, }}")
    }

    fn operator(&mut self, ty: TyId, signs: &[&str], depth: u32) -> String {
        let below = depth.saturating_sub(1);
        let looked = self.looked.len();
        let mut sides = [String::new(), String::new()];
        let has_type = self.has_type;
        for (i, side) in sides.iter_mut().enumerate() {
            // The type goes from the left side to the right one.
            self.has_type = i == 1;
            *side =if is_plain(ty) { self.give(ty, below) } else { self.look(ty, below) };
            if !is_plain(ty) {
                self.looks_at(side);
            }
        }
        self.looked.truncate(looked);
        self.has_type = has_type;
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
        if fit.is_empty() {
            return None;
        }
        let (whole, _, steps) = *self.pick(&fit);
        // A plain part is read at once, so `f(edit x, x.age)` is right.
        let held = if is_plain(ty) { std::mem::take(&mut self.held) } else { self.held.clone() };
        let base = match self.rng.below(12) {
            0 if !is_plain(whole) => self.taken_base(whole),
            1 | 2 => self.call(whole, 1, false).map(|call| {
                if steps.starts_with('.') {
                    self.shapes.insert("a field of a made value");
                }
                format!("({call})")
            }),
            _ => self.variable_with(whole, steps, false).map(|i| {
                if !self.ways.has(i, "") {
                    self.shapes.insert("a look at what a `take` of a field left");
                }
                self.vars[i].name.clone()
            }),
        };
        self.held = held;
        Some(self.path(&base?, steps))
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
            .filter(|i| self.ways.has(*i, "") && !self.locked.contains(i))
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
        let has_type = std::mem::replace(&mut self.has_type, true);
        let mut out = vec![];
        for (field, ty) in fields {
            let value = self.small_part(ty, depth - 1);
            out.push(format!("{field}: {value}"));
            self.building += usize::from(!is_plain(ty));
        }
        (self.waiting, self.building) = (waiting, building);
        self.has_type = has_type;
        format!("{name} {{ {} }}", out.join(", "))
    }

    /// A literal of a type with type parameters. `variant` starts with a point.
    fn generic(&mut self, ty: TyId, variant: &str, fields: &[(&str, TyId)], depth: u32) -> String {
        let whole = owned_type(ty).0;
        let name = whole.split('<').next().expect("a name");
        // `Either.Left` does not fix the other type.
        let is_fixed = self.has_type || variant != ".Left";
        let name = if !is_fixed || self.one_in(3) {
            self.shapes.insert("a type with parameters that has its types between `<` and `>`");
            whole
        } else {
            self.shapes.insert(if self.has_type { "a type with parameters that gets its types from its position" } else { "a type with parameters that gets its types from its fields" });
            name
        };
        self.literal(&format!("{name}{variant}"), fields, depth)
    }

    fn tray_literal(&mut self, depth: u32) -> String {
        let building = self.building;
        let items = self.two(DUO, depth);
        self.building += 1;
        let top = self.give(DUO, depth - 1);
        self.building = building;
        format!("Tray {{ items: list {items}, top: {top} }}")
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

    /// `x.name = value;`. The value can read `x`. If the target has no index, it can also
    /// edit `x`, and take the target or another field, but not `x`.
    fn assign_part(&mut self, _: u32) -> Option<String> {
        let free = !self.one_in(20);
        // The field itself can be gone, but nothing around it, and no element.
        let can_get = |i: usize, steps: &str| !self.ways.gone.iter().any(|g| g.0 == i && steps.starts_with(g.1) && (g.1 != steps || steps.contains('[')));
        let mut fit: Vec<_> = (0..self.vars.len())
            .filter(|i| self.vars[*i].can_change && !(free && self.locked.contains(i)))
            .flat_map(|i| PARTS.iter().map(move |p| (i, p)))
            .filter(|(i, p)| p.0 == self.vars[*i].ty && can_get(*i, p.2))
            .map(|(i, p)| (i, p.1, p.2))
            .collect();
        let gone: Vec<_> = fit.iter().copied().filter(|f| !self.ways.has(f.0, f.2)).collect();
        if !gone.is_empty() && self.one_in(2) {
            fit = gone;
        }
        if fit.is_empty() {
            return None;
        }
        let (i, ty, steps) = self.pick(&fit);
        self.near.push(i);
        let name = self.vars[i].name.clone();
        let place = self.path(&name, steps);
        let has_index = place.contains('[');
        let list = if has_index { &mut self.looked } else { &mut self.kept };
        list.push(i);
        self.target = (!has_index).then_some((i, steps));
        let value = self.small_part(ty, 2);
        self.target = None;
        let list = if has_index { &mut self.looked } else { &mut self.kept };
        list.pop();
        if !self.ways.has(i, steps) {
            self.shapes.insert("a new value for a field that is gone");
        }
        self.ways.restore(i, steps);
        self.shapes.insert("a new value for a part");
        Some(format!("{place} = {value};\n"))
    }

    /// Takes a field and then uses it, or the whole variable, or the field on one way. The
    /// checker must always refuse it, but not after a `return`, where nothing is gone.
    fn take_and_use(&mut self, _: u32) -> Option<String> {
        if self.ways.dead || !self.one_in(8) {
            return None;
        }
        let height = self.loops.last().map_or(0, |l| l.height);
        let fit: Vec<_> = (height..self.vars.len())
            .filter(|i| self.vars[*i].can_take && !self.locked.contains(i))
            .flat_map(|i| fields_to_take(self.vars[i].ty).map(move |f| (i, f.0, f.1)))
            .filter(|f| self.ways.has(f.0, f.2))
            .collect();
        if fit.is_empty() {
            return None;
        }
        let (i, ty, steps) = self.pick(&fit);
        self.ways.take(i, steps);
        self.names += 1;
        let (x, taken) = (&self.vars[i].name, format!("x{}", self.names));
        let (show, show_all) = (owned_type(ty).2, owned_type(self.vars[i].ty).2);
        // The new texts of `both` use the memory that ends with the block.
        let text = match self.rng.below(5) {
            _ if ty == TEXT && self.names % 3 == 0 => format!("print({x}{steps} == fresh(take {x}{steps}));\n"),
            0 => format!("if true {{\nlet {taken} = take {x}{steps};\n}}\nboth(to_text(98765), to_text(87654));\n{show}({x}{steps});\n"),
            1 => format!("if true {{\nlet {taken} = take {x}{steps};\n}}\nboth(to_text(98765), to_text(87654));\n{show_all}({x});\n"),
            2 => format!("let {taken} = take {x}{steps};\nlet y{taken} = take {x};\n"),
            3 => format!("let {taken} = take {x};\nlet y{taken} = take {x}{steps};\n"),
            _ => format!("if len(to_text({x} == copy({x}))) == 4 {{\nlet {taken} = take {x}{steps};\n}}\nlet y{taken} = take {x}{steps};\n"),
        };
        self.broken.push(text.clone());
        Some(text)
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
            .filter(|i| self.ways.has(*i, "") && !self.locked.contains(i) && (*i >= height || self.vars[*i].can_change))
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
        self.ways.take(i, "");
        if takes_in_index {
            return Some(format!("print({name}[eat_names(take {name})]);\n"));
        }
        Some(format!("print({name}{steps} == {function}(take {name}));\n"))
    }

    /// Changes a variable while a name of a case looks into it, and then reads the name.
    /// The checker must always refuse it.
    fn change_and_read(&mut self, _: u32) -> Option<String> {
        let (name, i) = *self.views.last()?;
        if !self.vars[i].can_change {
            return None;
        }
        let show = owned_type(self.vars[name].ty).2;
        let variable = &self.vars[i];
        let change = match variable.ty {
            STATE if self.forms.edit && self.rng.below(2) == 0 => format!("next_state(edit {});\n", variable.name),
            BOX if self.forms.edit && self.rng.below(2) == 0 => format!("change_box(edit {0}, 0);\nchange_box(edit {0}, 1);\n", variable.name),
            // The list moves, and nothing in it changes.
            PACKS | SHOP if self.rng.below(2) == 0 => {
                let steps = if variable.ty == SHOP { ".packs" } else { "" };
                format!("for k in 0..9 {{\npush(edit {}{steps}, make_pack(k));\n}}\n", variable.name)
            }
            _ => self.renew(i, ""),
        };
        // The new texts of `both` use the memory that the change has freed.
        let text = format!("{change}both(to_text(98765), to_text(87654));\n{show}({});\n", self.vars[name].name);
        self.broken.push(text.clone());
        Some(text)
    }

    // ------------------------------------------------------------ `edit`

    fn append_to(&mut self, _: u32) -> Option<String> {
        if self.editable(TEXT, true).is_empty() {
            return None;
        }
        let held = self.held.len();
        let place = self.edited(TEXT);
        if self.one_in(3) {
            let number = self.give(INT, 2);
            self.held.truncate(held);
            self.shapes.insert("a `push`");
            return Some(format!("push({place}, letter({number}));\n"));
        }
        let more = self.look(TEXT, 2);
        self.held.truncate(held);
        Some(format!("append({place}, {more});\n"))
    }

    /// A plain variable that is read before an `edit` of it in the same expression: with
    /// the old value (O10). Accepted, so a value that is read too late shows.
    fn read_then_edit(&mut self, _: u32) -> Option<String> {
        let ty = self.pick(&[INT, BIG]);
        let fit: Vec<_> = self.editable(ty, true).into_iter().filter(|f| !f.1.contains('[')).collect();
        if fit.is_empty() {
            return None;
        }
        self.shapes.insert("a plain value that is read before an `edit`");
        let (i, steps) = self.pick(&fit);
        let x = format!("{}{steps}", self.vars[i].name);
        let form = self.rng.below(7);
        let text = match (ty, form) {
            (INT, 0) => format!("print({x} + bump(edit {x}) * {x});\n"),
            (INT, 1) => format!("for k in {x}..bump(edit {x}) + 1 {{\nprint(k);\n}}\n"),
            (INT, 2) => format!("for k in [{x}, bump(edit {x}), {x}][1]..{x} + 2 {{\nprint(k);\n}}\n"),
            (INT, 3) => format!("{x} = {x} - bump(edit {x});\n"),
            (INT, 4) => format!("print([{x}, bump(edit {x}), {x}][0]);\n"),
            (INT, 5) if self.forms.parts => format!("{x} = {x} % 4 + 3;\nprint(\"0123456789\"[{x}..bump(edit {x}) + 1]);\n"),
            (INT, _) => format!("print({x} != bump(edit {x}));\n"),
            (_, 0) => format!("print(sum_big({x}, bump_big(edit {x})));\n"),
            (_, 1) => format!("print(big_before(edit {x}, {x}));\n"),
            (_, 2) => format!("print(big_after({x}, edit {x}));\n"),
            (_, 3) => format!("print({x} == turned(edit {x}));\n"),
            (_, 4) => format!("{x} = Big {{ a: {x}.e, b: bump_big(edit {x}), c: 1, d: {x}.a, e: 2 }};\n"),
            _ => format!("{x} = turned(edit {x});\nprint({x}.a);\n"),
        };
        Some(text)
    }

    /// Always breaks O8 with an `edit`: two arguments, two operands, or an index of the
    /// variable that changes. `change_and_read` has the form for a `match`.
    fn edit_and_look(&mut self, _: u32) -> Option<String> {
        if !self.one_in(14) {
            return None;
        }
        // A nested `edit` next to an outer place with an index. Only this form shows the
        // loss of that part of the rule, so it needs its own share.
        let has_index = self.one_in(4);
        let ty = if has_index { NAMES } else if self.forms.options && self.one_in(4) { MAYBE } else { self.pick(&[TEXT, TEXT, NAMES, NAMES, USER]) };
        let fit = self.editable(ty, true);
        let fit: Vec<_> = fit.into_iter().filter(|f| !f.1.contains('[')).collect();
        if fit.is_empty() {
            return None;
        }
        let (i, steps) = self.pick(&fit);
        let x = format!("{}{steps}", self.vars[i].name);
        let text = match (ty, self.rng.below(6)) {
            _ if has_index => format!("print(grow(edit {x}[0], renewed(edit {x}[1])));\n"),
            (TEXT, 0) => format!("print(grow(edit {x}, {x}));\n"),
            (TEXT, 1) => format!("print(cut({x}, edit {x}));\n"),
            (TEXT, 2) => format!("two(edit {x}, edit {x});\n"),
            (TEXT, 3) => format!("print(show({x}) + mixed({x}, renewed(edit {x})));\n"),
            (TEXT, 4) => format!("push(edit {x}, letter(eat(take {x})));\n{x} = \"\";\n"),
            (TEXT, _) => format!("print({x} == renewed(edit {x}));\n"),
            (MAYBE, _) => format!("print({x} == emptied(edit {x}));\n"),
            (USER, 0) => format!("print(age_up(edit {x}, {x}.nick));\n"),
            (USER, _) => format!("print({x} == renewed_user(edit {x}));\n"),
            (_, 0) => format!("print({x}[change_names(edit {x})]);\n"),
            (_, 1) => format!("{x}[change_names(edit {x})] = \"new\";\n"),
            (_, 2) => format!("print(cut({x}[0], edit {x}[1]));\n"),
            (_, 3 | 4) => format!("{x}[0] = renewed(edit {x}[1]);\n"),
            _ => format!("print({x} == renewed_names(edit {x}));\n"),
        };
        self.broken.push(text.clone());
        Some(text)
    }

    // ------------------------------------------------------------ lists

    /// A list in a variable or a field that can change now, and its type.
    fn list_to_change(&mut self) -> Option<(usize, &'static str, TyId)> {
        let ty = self.pick(&[WORDS, BIGS, BIGS, PACKS]);
        let fit = self.editable(ty, true);
        if fit.is_empty() {
            return None;
        }
        let (i, steps) = self.pick(&fit);
        Some((i, steps, ty))
    }

    /// `push` or `insert` with any value, which can change the same list in a call.
    fn add_to_list(&mut self, _: u32) -> Option<String> {
        let (ty, elem) = self.pick(&[(WORDS, TEXT), (BIGS, BIG), (PACKS, PACK)]);
        if self.editable(ty, true).is_empty() {
            return None;
        }
        self.shapes.insert("a `push` to a list");
        let held = self.held.len();
        let place = self.edited(ty);
        let start = if self.one_in(3) { format!("insert({place}, place({})", self.give(INT, 1)) } else { format!("push({place}") };
        let value = self.small_part(elem, 2);
        self.held.truncate(held);
        Some(format!("{start}, {value});\n"))
    }

    /// Changes of a list in which the list is used twice, all accepted.
    fn change_list(&mut self, _: u32) -> Option<String> {
        let (i, steps, ty) = self.list_to_change()?;
        self.shapes.insert("a list that a statement uses twice");
        let elem = match ty {
            WORDS => TEXT,
            BIGS => BIG,
            _ => PACK,
        };
        let x = format!("{}{steps}", self.vars[i].name);
        let (_, make, show) = owned_type(elem);
        let copied = |at: &str| if is_plain(elem) { format!("{x}[{at}]") } else { format!("copy({x}[{at}])") };
        let number = self.rng.below(50);
        let text = match self.rng.below(9) {
            0 => format!("push(edit {x}, remove(edit {x}, 0));\n"),
            1 => format!("push(edit {x}, {});\nremove(edit {x}, 0);\n", copied("1")),
            2 => format!("insert(edit {x}, len({x}) - 1, {make}({number}));\npop(edit {x});\n"),
            3 => format!("insert(edit {x}, 1, remove(edit {x}, 0));\n"),
            4 => format!("{x}[1] = {};\n{show}({x}[1]);\n", copied("0")),
            5 => format!("push(edit {x}, {make}({number}));\n{show}(remove(edit {x}, 0));\n"),
            6 => format!("{x} = list [{}, {}];\n", copied("1"), copied("0")),
            7 => {
                let name = self.name_of_field("value");
                let take = if is_plain(elem) { "" } else { "take " };
                let field = if name == "value" { String::new() } else { "value: ".to_string() };
                format!("match pop(edit {x}) {{\nOption.Some {{ {field}{name} }} => {{\n{show}({name});\npush(edit {x}, {take}{name});\n}}\nOption.None => {{\n}}\n}}\n")
            }
            // Longer than each block that the list had before.
            _ => format!("for k in 0..9 {{\npush(edit {x}, {make}(k));\n}}\nwhile len({x}) > 3 {{\npop(edit {x});\n}}\n"),
        };
        Some(text)
    }

    /// A plain value from a list, before a later part of the statement ends, moves or
    /// changes the list (O10). Accepted, so an element that is read too late shows.
    fn read_then_change_list(&mut self, _: u32) -> Option<String> {
        let (x, ty, word) = if self.one_in(2) {
            let (i, steps, ty) = self.list_to_change()?;
            (format!("{}{steps}", self.vars[i].name), ty, "edit")
        } else {
            let (i, steps, ty) = self.list_to_take()?;
            (format!("{}{steps}", self.vars[i].name), ty, "take")
        };
        self.shapes.insert("an element that is read before its list ends");
        let ends = |list: &str| format!("{}_{list}({word} {x})", if word == "take" { "eat" } else { "reset" });
        let big = if word == "take" { format!("last_big(take {x})") } else { format!("pull_big(edit {x})") };
        let form = self.rng.below(match ty {
            WORDS => 2,
            PACKS => 3,
            _ => 9,
        });
        if word == "edit" && ty == BIGS && (1..=5).contains(&form) {
            self.shapes.insert("a struct of 40 bytes that is read before an `edit` of its list");
        }
        Some(match ty {
            WORDS => match form {
                0 => format!("print(len({x}[0]) + {});\n", ends("words")),
                _ => format!("print(len({x}) + {});\n", ends("words")),
            },
            PACKS => match form {
                0 if !self.is_visible("size") => format!("print(match {x}[0].mood {{ State.Named {{ size }} => size + {}, _ => 0, }});\n", ends("packs")),
                1 => format!("print({x}[1].big.a + {});\n", ends("packs")),
                _ => format!("print(sum_big({x}[0].big, {}));\n", ends("packs")),
            },
            _ => match form {
                0 => format!("print({x}[0].a + {});\n", ends("bigs")),
                1 if word == "take" => format!("print(big_and({x}[1], take {x}));\n"),
                1 => format!("print(big_or({x}[1], edit {x}));\n"),
                2 => format!("print(sum_big({x}[0], {}));\n", ends("bigs")),
                3 => format!("print({x}[0] == {big});\n"),
                4 => format!("show_big([{x}[0], {big}][0]);\n"),
                5 => format!("show_bigs(list [{x}[1], {big}]);\n"),
                6 => format!("show_big(Big {{ a: {x}[0].a, b: {x}[1].a, c: {}, d: 1, e: 2 }});\n", ends("bigs")),
                7 => format!("for k in {x}[0].e..{} + 6 {{\nprint(k);\n}}\n", ends("bigs")),
                _ => format!("show_big({big});\n"),
            },
        })
    }

    /// A list for a form with a `take`. It is then gone. As in `text_to_take`, a variable
    /// from outside of the loop would break a second rule.
    fn list_to_take(&mut self) -> Option<(usize, &'static str, TyId)> {
        let inside = self.loops.last().map_or(0, |l| l.height);
        let ty = self.pick(&[WORDS, BIGS, PACKS]);
        let fit: Vec<_> = (inside..self.vars.len())
            .filter(|i| self.vars[*i].can_take && !self.locked.contains(i))
            .flat_map(|i| std::iter::once((self.vars[i].ty, "")).chain(fields_to_take(self.vars[i].ty)).map(move |f| (i, f)))
            .filter(|(i, f)| f.0 == ty && self.ways.has(*i, f.1))
            .map(|(i, f)| (i, f.1))
            .collect();
        if fit.is_empty() {
            return None;
        }
        let (i, steps) = self.pick(&fit);
        self.ways.take(i, steps);
        Some((i, steps, ty))
    }

    /// Always breaks O1 or O8: the list moves or ends while an element of it is in use.
    fn change_and_look_at_list(&mut self, _: u32) -> Option<String> {
        if !self.one_in(5) {
            return None;
        }
        // Only this form shows the loss of the rule for a `take`.
        let text = if self.one_in(4) {
            let (i, steps, ty) = self.list_to_take()?;
            let x = format!("{}{steps}", self.vars[i].name);
            match (ty, self.rng.below(3)) {
                (WORDS, 0) => format!("print({x}[0] == fresh_first(take {x}));\n"),
                (WORDS, 1) => format!("print(mixed({x}[0], fresh_first(take {x})));\n"),
                (WORDS, _) => format!("print({x}[eat_words(take {x})]);\n"),
                (BIGS, _) => format!("show_big({x}[eat_bigs(take {x})]);\n"),
                _ => format!("print({x}[eat_packs(take {x})].note);\n"),
            }
        } else {
            let (i, steps, ty) = self.list_to_change()?;
            let x = format!("{}{steps}", self.vars[i].name);
            self.names += 1;
            let new = format!("x{}", self.names);
            match (ty, self.rng.below(9)) {
                // The outer place has an index, and the nested call ends the element.
                (WORDS, 0) => format!("print(grow(edit {x}[1], pull_word(edit {x})));\n"),
                (WORDS, 1) => format!("print(grow(edit {x}[1], remove(edit {x}, 0)));\n"),
                (WORDS, 2) => format!("print(mixed({x}[0], pull_word(edit {x})));\n"),
                (WORDS, 3) => format!("print({x}[0] == pull_word(edit {x}));\n"),
                (WORDS, 4) => format!("print({x}[reset_words(edit {x})]);\n"),
                (WORDS, 5) => format!("{x}[1] = pull_word(edit {x});\n"),
                (WORDS, 6) => format!("let {new} = {x}[0];\nprint({new});\n"),
                (WORDS, 7) => format!("push(edit {x}, {x}[0]);\n"),
                (WORDS, _) => format!("two(edit {x}[0], edit {x}[1]);\n"),
                (BIGS, 0 | 1) => format!("{x}[1] = pull_big(edit {x});\n"),
                (BIGS, 2 | 3) => format!("print(mix_in(edit {x}[0].a, reset_bigs(edit {x})));\n"),
                (BIGS, 4 | 5) => format!("print(bump_big(edit {x}[reset_bigs(edit {x})]));\n"),
                (BIGS, 6 | 7) => format!("print(big_before(edit {x}[0], pull_big(edit {x})));\n"),
                (BIGS, _) => format!("print(trade(edit {x}[0].a, edit {x}[1].a));\n"),
                (_, 0 | 1) => format!("print(grow(edit {x}[1].note, fresh(to_text(reset_packs(edit {x})))));\n"),
                (_, 2 | 3) => format!("print(mixed({x}[0].note, to_text(reset_packs(edit {x}))));\n"),
                (_, 4) => format!("{x}[1].note = to_text(reset_packs(edit {x}));\n"),
                (_, 5) => format!("let {new} = {x}[0].mood;\nshow_state({new});\n"),
                (_, 6) => format!("print({x}[0] == pull_pack(edit {x}));\n"),
                (_, _) => format!("print(change_pack(edit {x}[reset_packs(edit {x})]));\n"),
            }
        };
        self.broken.push(text.clone());
        Some(text)
    }

    // ------------------------------------------------------------ parts of a list, loops over elements

    /// A part of a list or an array. With `any` it can have fewer than two elements, which a
    /// copy or a function cannot get.
    fn slice(&mut self, ty: TyId, any: bool) -> Option<String> {
        let range = if any { self.pick(&["0..2", "1..2", "0..1", "1..1"]) } else { "0..2" };
        if self.one_in(4) {
            let base = match self.rng.below(5) {
                0 => format!("({})", self.call(ty, 1, false)?),
                1 => self.taken_base(ty)?,
                2 if ty == WORDS => self.taken_base(NAMES)?,
                3 if ty == WORDS => self.made(NAMES),
                // Native code points into this array, and the interpreter copies it.
                2 | 3 if ty == BIGS => format!("two_bigs({})", self.give(INT, 0)),
                _ => self.made(ty),
            };
            self.shapes.insert("a part of a new list");
            return Some(format!("{base}[{range}]"));
        }
        let base = match self.rng.below(3) {
            0 if ty == WORDS => {
                let array = self.name_of(NAMES)?;
                self.shapes.insert("a part of an array");
                array
            }
            1 if ty != BIGS => self.part(ty)?,
            _ => self.name_of(ty)?,
        };
        // The ends name the list again, so it must be a place that does nothing.
        let Some(root) = self.root(&base).filter(|_| !base.contains('(')) else { return Some(format!("{base}[{range}]")) };
        self.shapes.insert("a part of a list");
        Some(match self.rng.below(3) {
            0 => format!("{base}[len({base}) - 2..len({base})]"),
            1 if any => {
                self.looked.push(root);
                let start = format!("place({})", self.give(INT, 1));
                self.looked.pop();
                format!("{base}[{start}..len({base})]")
            }
            _ => format!("{base}[{range}]"),
        })
    }

    /// The loop looks at a variable or a part of one, or owns a list that each way out must
    /// free. An owned element only looks too, so nobody can take it.
    fn for_elements(&mut self, depth: u32) -> Option<String> {
        let (ty, elem) = self.pick(&[(WORDS, TEXT), (BIGS, BIG), (PACKS, PACK)]);
        let on = if self.one_in(2) { self.slice(ty, true)? } else { self.look(ty, 1) };
        let (locked, views) = (self.locked.len(), self.views.len());
        let root = self.root(&on);
        self.locked.extend(root);
        let is_new = root.is_none() && (on.contains('(') || on.starts_with("list"));
        if root.is_some() || is_new {
            self.shapes.insert(if is_new { "a loop over a new list" } else { "a loop over the elements of a variable" });
        }
        let height = self.vars.len();
        self.loops.push(OpenLoop { entry: self.ways.clone(), height, breaks: vec![] });
        let x = self.new_variable(elem, false);
        if !is_plain(elem) {
            self.vars[height].can_take = false;
            // `change_and_read` can change only the other list of a `Shop`, which is right.
            self.views.extend(root.filter(|_| !on.contains(".words")).map(|r| (height, r)));
        }
        let shown = if self.one_in(3) { String::new() } else { format!("{}({x});\n", owned_type(elem).2) };
        let body = self.rounds(depth, self.ways.clone());
        self.close(height);
        self.locked.truncate(locked);
        self.views.truncate(views);
        if is_new && ["break;", "continue;", "return", "?", "fail "].iter().any(|way| body.contains(way)) {
            self.shapes.insert("another way out of a loop over a new list");
        }
        Some(format!("for {x} in ({on}) {{\n{shown}{body}}}\n"))
    }

    /// New elements for a list from a part or a copy of it, all accepted.
    fn renew_from_slice(&mut self, _: u32) -> Option<String> {
        if self.one_in(5) {
            self.names += 2;
            let (q, z) = (format!("x{}", self.names - 1), format!("x{}", self.names));
            let n = self.rng.below(50);
            return Some(format!("var {q} = two_bigs({n});\nfor {z} in {q}[place({n})..2] {{\nshow_big({z});\n}}\n{q}[1] = {q}[0];\nshow_bigs({q}[0..2]);\n"));
        }
        let (i, steps, ty) = self.list_to_change()?;
        self.shapes.insert("a new list from a part of the old one");
        let x = format!("{}{steps}", self.vars[i].name);
        self.names += 1;
        let z = format!("x{}", self.names);
        let item = |place: &str| if ty == BIGS { place.to_string() } else { format!("copy({place})") };
        let less = format!("while len({x}) > 3 {{\npop(edit {x});\n}}\n");
        Some(match self.rng.below(5) {
            0 if steps.is_empty() => format!("{x} = copy((take {x})[0..2]);\n"),
            1 => format!("{x} = copy({x}[len({x}) - 2..len({x})]);\n"),
            2 => format!("for {z} in copy({x}) {{\npush(edit {x}, {});\n}}\n{less}", item(&z)),
            3 => format!("for {z} in 0..len({x}) {{\npush(edit {x}, {});\n}}\n{less}", item(&format!("{x}[{z}]"))),
            _ => format!("{x} = copy({x}[0..2]);\n"),
        })
    }

    /// Always breaks O7, O8 or O9: a list moves or ends while a loop or a part looks at it,
    /// the name of an element changes, or nobody owns what a variable keeps.
    fn loop_and_change(&mut self, _: u32) -> Option<String> {
        if !self.one_in(4) {
            return None;
        }
        // A plain array owns nothing, but a part of it points into it.
        if self.one_in(8) {
            self.names += 1;
            let q = format!("x{}", self.names);
            let text = match self.rng.below(3) {
                0 => format!("var {q} = two_bigs(3);\nfor z in {q}[0..2] {{\n{q}[1] = make_big(5);\nshow_big(z);\n}}\n"),
                1 => format!("var {q} = two_bigs(3);\nfor z in {q}[0..2] {{\n{q} = two_bigs(5);\nshow_big(z);\n}}\n"),
                _ => format!("var {q} = two_bigs(3);\nprint(pair_two({q}[0..2], edit {q}));\n"),
            };
            self.broken.push(text.clone());
            return Some(text);
        }
        if self.one_in(6) {
            let fit: Vec<usize> = self.editable(NAMES, true).iter().filter(|f| f.1.is_empty()).map(|f| f.0).collect();
            if fit.is_empty() {
                return None;
            }
            let i = self.pick(&fit);
            let x = &self.vars[i].name;
            let text = match self.rng.below(3) {
                0 => format!("for z in {x}[0..2] {{\n{x}[1] = to_text(5);\nprint(z);\n}}\n"),
                1 => format!("for z in {x}[0..2] {{\n{x} = make_names(5);\nprint(z);\n}}\n"),
                _ => format!("push(edit {x}[0..2], to_text(5));\n"),
            };
            self.broken.push(text.clone());
            return Some(text);
        }
        let (i, steps, ty) = self.list_to_change()?;
        let x = format!("{}{steps}", self.vars[i].name);
        let (list, elem) = match ty {
            WORDS => ("words", TEXT),
            BIGS => ("bigs", BIG),
            _ => ("packs", PACK),
        };
        let (_, make, show) = owned_type(elem);
        self.names += 1;
        let new = format!("x{}", self.names);
        // What the body does with the list before the next element is read.
        let inside = |on: &str, change: &str| format!("for z in {on} {{\n{change}{show}(z);\n}}\n");
        let part = format!("{x}[0..2]");
        let text = match self.rng.below(19) {
            0 => inside(&x, &format!("push(edit {x}, {make}(5));\n")),
            1 => inside(&x, &format!("{x} = make_{list}(5);\n")),
            2 => inside(&x, &format!("print(reset_{list}(edit {x}));\n")),
            3 => inside(&x, &format!("while reset_{list}(edit {x}) > 5 {{\n}}\n")),
            4 => inside(&x, &format!("{x}[1] = {make}(5);\n")),
            5 => inside(&x, &format!("pop(edit {x});\npush(edit {x}, {make}(6));\n")),
            6 => inside(&part, &format!("{x} = make_{list}(5);\n")),
            7 => inside(&part, &format!("push(edit {x}, {make}(5));\n")),
            8 | 17 => inside(&x, &format!("z = {make}(5);\n")),
            9 if ty != BIGS => inside(&x, &format!("let {new} = z;\n{show}({new});\n")),
            10 => format!("let {new} = {part};\n"),
            11 => format!("{x} = {part};\n"),
            12 => format!("print(pair_{list}({part}, edit {x}));\n"),
            13 => format!("show_{list}({x}[0..reset_{list}(edit {x}) + 2]);\n"),
            14 => format!("push(edit {part}, {make}(5));\n"),
            // The `break` leaves only one mistake: no round finds the name without a value.
            15 | 16 if ty != BIGS => format!("for z in {x} {{\nlet {new} = take z;\n{show}({new});\nbreak;\n}}\n"),
            _ if ty == PACKS && !self.is_visible("name") => inside(&x, &format!("match z.mood {{\nState.Named {{ name }} => {{\n{x} = make_packs(5);\nprint(name);\n}}\n_ => {{\n}}\n}}\n")),
            _ => format!("for z in {x}[reset_{list}(edit {x})..2] {{\n{show}(z);\n}}\n"),
        };
        self.broken.push(text.clone());
        Some(text)
    }

    /// The same with a `take`.
    fn loop_and_take(&mut self, _: u32) -> Option<String> {
        if !self.one_in(5) {
            return None;
        }
        let (i, steps, ty) = self.list_to_take()?;
        let x = format!("{}{steps}", self.vars[i].name);
        let (list, show) = match ty {
            WORDS => ("words", "print"),
            BIGS => ("bigs", "show_big"),
            _ => ("packs", "show_pack"),
        };
        let text = match self.rng.below(5) {
            0 => format!("for z in {x} {{\nprint(eat_{list}(take {x}));\n{show}(z);\nbreak;\n}}\n"),
            1 => format!("for z in {x}[0..2] {{\nprint(eat_{list}(take {x}));\n{show}(z);\nbreak;\n}}\n"),
            2 => format!("for z in take {x} {{\n{show}(z);\n}}\n"),
            3 => format!("print(show_{list}_and({x}[0..2], eat_{list}(take {x})));\n"),
            _ => format!("show_{list}({x}[0..eat_{list}(take {x})]);\n"),
        };
        self.broken.push(text.clone());
        Some(text)
    }

    // ------------------------------------------------------------ runs

    /// An array of two in a variable that can change now, or a new one, with the statement
    /// that makes it. Then the type of the elements.
    fn array_to_change(&mut self) -> (String, String, TyId) {
        let fit = self.editable(NAMES, true);
        if fit.is_empty() || self.one_in(3) {
            self.names += 1;
            let q = format!("x{}", self.names);
            return (format!("var {q} = two_bigs({});\n", self.rng.below(50)), q, BIG);
        }
        let (i, steps) = self.pick(&fit);
        (String::new(), format!("{}{steps}", self.vars[i].name), TEXT)
    }

    /// Changes of a list or an array in place, all accepted.
    fn change_run(&mut self, _: u32) -> Option<String> {
        self.names += 1;
        let z = format!("x{}", self.names);
        let number = self.rng.below(50);
        if self.one_in(3) {
            let (make, a, elem) = self.array_to_change();
            let (_, new, show) = owned_type(elem);
            let form = self.rng.below(5);
            self.shapes.insert(match form {
                0 | 1 => "a loop over an array",
                2 => "a `swap`",
                _ => "a part of an array that a function changes",
            });
            return Some(make + &match form {
                0 => format!("for {z} in {a} {{\n{show}({z});\n}}\n"),
                1 => format!("for {z} in {} {{\n{show}({z});\n}}\n", if elem == BIG { format!("two_bigs({number})") } else { format!("make_names({number})") }),
                2 => format!("swap(edit {a}, 1, 0);\n{show}({a}[0]);\n"),
                3 => format!("turn(edit {a});\n{show}(shifted(edit {a}[place({number})..2], {new}({number})));\n"),
                _ => format!("print(stopped(edit {a}[0..2], {number}) catch {{\n_ => 7,\n}});\n{show}({a}[1]);\n"),
            });
        }
        let (i, steps, ty) = self.list_to_change()?;
        let (list, elem) = match ty {
            WORDS => ("words", TEXT),
            BIGS => ("bigs", BIG),
            _ => ("packs", PACK),
        };
        let x = format!("{}{steps}", self.vars[i].name);
        let (_, new, show) = owned_type(elem);
        let form = self.rng.below(12);
        self.shapes.insert(match form {
            0..=2 => "a `swap`",
            3 | 9.. => "a list of one value many times",
            _ => "a part of a list that a function changes",
        });
        Some(match form {
            0 => format!("swap(edit {x}, 0, len({x}) - 1);\n{show}({x}[0]);\n"),
            // The whole list is found after the indexes.
            1 => format!("swap(edit {x}, 1, reset_{list}(edit {x}));\n{show}({x}[1]);\n"),
            2 => format!("swap(edit {x}[len({x}) - 2..len({x})], 1, 0);\n"),
            3 | 9.. if ty == BIGS => format!("{x} = list [{x}[1]; len({x})];\n"),
            3 | 9.. => format!("var {z} = list [make_big({number}); 3];\nswap(edit {z}, 0, 2);\nshow_bigs({z});\n"),
            4 => format!("turn(edit {x});\n{show}({x}[0]);\n"),
            5 => format!("{show}(shifted(edit {x}[len({x}) - 2..len({x})], {new}({number})));\n"),
            6 if ty == BIGS => format!("print(first_from(edit {x}[0..1], {x}[0].a, make_bigs({number})));\n"),
            // The nested call gives the list other memory before the run points into it.
            6 => format!("print(first_from(edit {x}, reset_{list}(edit {x}), make_{list}({number})));\n"),
            7 => format!("print(stopped(edit {x}, {number}) catch {{\n_ => 7,\n}});\npush(edit {x}, {new}({number}));\npop(edit {x});\n"),
            _ => format!("turn(edit {x}[1..1]);\nprint(stopped(edit {x}[1..len({x})], {number}) catch {{\n_ => 7,\n}});\n"),
        })
    }

    /// Always breaks O7 or O8: a list or an array moves, ends or changes while a run or a loop
    /// points into it.
    fn break_run(&mut self, _: u32) -> Option<String> {
        if !self.one_in(4) {
            return None;
        }
        let text = if self.one_in(4) {
            let (make, a, elem) = self.array_to_change();
            let (_, new, show) = owned_type(elem);
            make + &match self.rng.below(3) {
                0 => format!("for z in {a} {{\n{a}[1] = {new}(5);\n{show}(z);\n}}\n"),
                1 => format!("for z in {a} {{\nswap(edit {a}, 0, 1);\n{show}(z);\n}}\n"),
                _ => format!("both_runs(edit {a}[0..1], edit {a}[1..2]);\n"),
            }
        } else {
            let (i, steps, ty) = self.list_to_change()?;
            let x = format!("{}{steps}", self.vars[i].name);
            let (list, elem) = match ty {
                WORDS => ("words", TEXT),
                BIGS => ("bigs", BIG),
                _ => ("packs", PACK),
            };
            let show = owned_type(elem).2;
            match self.rng.below(7) {
                0 => format!("both_runs(edit {x}[0..1], edit {x}[1..2]);\n"),
                1 => format!("turn(edit {x}[0..reset_{list}(edit {x}) + 2]);\n"),
                2 => format!("print(first_from(edit {x}[0..1], 1, {x}));\n"),
                3 => format!("print(first_from(edit {x}[0..1], reset_{list}(edit {x}), make_{list}(3)));\n"),
                4 => format!("swap(edit {x}[0..2], 1, reset_{list}(edit {x}));\n"),
                5 => format!("for z in {x} {{\nturn(edit {x}[0..2]);\n{show}(z);\n}}\n"),
                _ => format!("both_runs(edit {x}, edit {x});\n"),
            }
        };
        self.broken.push(text.clone());
        Some(text)
    }

    // ------------------------------------------------------------ parts of a text

    /// A part, in a position that looks. Its ends are borders of characters and in order.
    fn cut(&mut self, depth: u32) -> Option<String> {
        let below = depth.saturating_sub(1);
        if self.one_in(4) {
            self.shapes.insert("a part of a new text");
            // Only the first bytes of these are known.
            return Some(match self.rng.below(4) {
                0 => format!("to_text({})[0..1]", self.give(INT, below)),
                1 => format!("wrapped({})[1..3]", self.look(TEXT, below)),
                2 => format!("({})[0..0]", self.call(TEXT, 1, false)?),
                _ => format!("{}[0..0]", self.taken_base(TEXT)?),
            });
        }
        let base = if self.one_in(3) { self.part(TEXT)? } else { self.name_of(TEXT)? };
        // The ends name the text again, so it must be a place that does nothing.
        let Some(root) = self.root(&base).filter(|_| !base.contains('(')) else { return Some(format!("{base}[0..0]")) };
        self.shapes.insert("a part of a variable");
        if self.one_in(5) {
            return Some(format!("{base}[border({base}, 1)..border({base}, 5)]"));
        }
        self.looked.push(root);
        let border = format!("border({base}, {})", self.give(INT, below));
        self.looked.pop();
        Some(if self.one_in(2) { format!("{base}[0..{border}]") } else { format!("{base}[{border}..len({base})]") })
    }

    fn byte(&mut self, _: u32) -> Option<String> {
        let x = self.name_of(TEXT)?;
        Some(format!("match (len({x})) {{ 0 => 0, _ => byte_at({x}, len({x}) - 1), }}"))
    }

    /// `x = copy((take x)[1..3]);`: as `renew_from_part`.
    fn renew_from_cut(&mut self, _: u32) -> Option<String> {
        let fit: Vec<_> = self.editable(TEXT, true).into_iter().filter(|f| !f.1.contains('[')).collect();
        if fit.is_empty() {
            return None;
        }
        self.shapes.insert("a new text from a part of the old one");
        let (i, steps) = self.pick(&fit);
        let x = format!("{}{steps}", self.vars[i].name);
        let form = if steps.is_empty() { self.rng.below(3) } else { 2 };
        Some(match form {
            0 => format!("{x} = wrapped({x});\n{x} = copy((take {x})[1..3]);\n"),
            1 => format!("{x} = wrapped((take {x})[0..0]);\n"),
            _ => format!("{x} = copy({x}[0..border({x}, 5)]);\n"),
        })
    }

    /// Always breaks O7, O8 or O9: a character of a loop changes, the text of a part
    /// changes while the part is in use, or nobody owns what a variable keeps.
    fn cut_and_change(&mut self, _: u32) -> Option<String> {
        if !self.one_in(8) {
            return None;
        }
        let fit: Vec<_> = self.editable(TEXT, true).into_iter().filter(|f| !f.1.contains('[')).collect();
        if fit.is_empty() {
            return None;
        }
        let (i, steps) = self.pick(&fit);
        let x = format!("{}{steps}", self.vars[i].name);
        let part = format!("{x}[0..border({x}, 5)]");
        // The new texts of `both` use the memory that the change has freed.
        let reuse = "both(to_text(98765), to_text(87654));\n";
        let text = match self.rng.below(13) {
            0 => format!("print(grow(edit {x}, {part}));\n"),
            1 => format!("print(cut({part}, edit {x}));\n"),
            2 => format!("append(edit {x}, {part});\n"),
            3 => format!("print({part} == renewed(edit {x}));\n"),
            4 => format!("print({x}[0..shorten(edit {x})]);\n"),
            5 => format!("print({x}[shorten(edit {x})..border({x}, 5)]);\n"),
            6 => format!("print(byte_at({part}, shorten(edit {x})));\n"),
            7 => format!("for z in {x} {{\nprint(z);\nappend(edit {x}, \"and €\");\n{reuse}}}\n"),
            8 => format!("for z in {part} {{\nprint(z);\n{x} = make_mixed(z);\n{reuse}}}\n"),
            9 => format!("for z in {part} {{\nprint(z);\nshorten(edit {x});\n{reuse}}}\n"),
            10 => format!("{x} = {part};\n"),
            11 => format!("for z in {part} {{\nz = 1;\nprint(z);\n}}\n"),
            _ => {
                self.names += 1;
                format!("let x{} = {part};\n", self.names)
            }
        };
        self.broken.push(text.clone());
        Some(text)
    }

    /// The same with a `take`, which only a whole variable can have.
    fn cut_and_take(&mut self, _: u32) -> Option<String> {
        if !self.one_in(12) {
            return None;
        }
        let i = self.text_to_take()?;
        let x = &self.vars[i].name;
        let part = format!("{x}[0..border({x}, 5)]");
        let text = match self.rng.below(5) {
            0 => format!("print({part} == fresh(take {x}));\n"),
            // A `for` only looks (O7).
            3 => format!("for z in take {x} {{\nprint(z);\n}}\n"),
            1 => format!("print(mixed({part}, fresh(take {x})));\n"),
            2 => format!("print({x}[0..eat_start(take {x})]);\n"),
            _ => format!("for z in {part} {{\nprint(z);\nboth(take {x}, to_text(z));\nbreak;\n}}\n"),
        };
        self.broken.push(text.clone());
        Some(text)
    }

    /// The loop looks at a variable, or owns a text that each way out must free.
    fn for_text(&mut self, depth: u32) -> Option<String> {
        // Short texts, or the program would take too many steps.
        let on = if self.one_in(2) { self.cut(1)? } else { self.look(TEXT, 1) };
        let locked = self.locked.len();
        let root = self.root(&on);
        self.locked.extend(root);
        let is_new = root.is_none() && on.contains('(');
        if root.is_some() || is_new {
            self.shapes.insert(if is_new { "a loop over a new text" } else { "a loop over a variable" });
        }
        let height = self.vars.len();
        self.loops.push(OpenLoop { entry: self.ways.clone(), height, breaks: vec![] });
        let c = self.new_variable(INT, false);
        let body = self.rounds(depth, self.ways.clone());
        self.close(height);
        self.locked.truncate(locked);
        if is_new && ["break;", "continue;", "return", "?", "fail "].iter().any(|way| body.contains(way)) {
            self.shapes.insert("another way out of a loop over a new text");
        }
        Some(format!("for {c} in ({on}) {{\n{body}}}\n"))
    }

    /// A `?` inside a plain value for a variable: if it leaves, nothing has changed. The
    /// caller of a function sees it if the variable is an `edit` parameter.
    fn fill_big(&mut self, _: u32) -> Option<String> {
        let fit: Vec<_> = self.editable(BIG, true).into_iter().filter(|f| self.vars[f.0].is_edit && !f.1.contains('[')).collect();
        let owes = self.ways.gone.iter().any(|g| self.vars[g.0].is_edit);
        if fit.is_empty() || !self.can_fail || owes {
            return None;
        }
        self.shapes.insert("a value with a `?` for an `edit` parameter");
        self.fails = true;
        let (i, steps) = self.pick(&fit);
        let x = format!("{}{steps}", self.vars[i].name);
        Some(format!("{x} = Big {{ a: 98, b: risky_number({})?, c: 97, d: 96, e: 95 }};\n", self.give(INT, 1)))
    }

    /// Runs `write` with the names of a pattern.
    fn with_names(&mut self, names: &[(&str, TyId)], owns: bool, write: impl FnOnce(&mut Self) -> String) -> String {
        let height = self.vars.len();
        self.vars.extend(names.iter().map(|(name, ty)| Var { name: name.to_string(), ty: *ty, can_take: owns && *ty != INT, can_change: false, is_edit: false }));
        let out = write(self);
        if owns && !self.ways.dead {
            let is_gone = self.ways.gone.iter().any(|g| g.0 >= height);
            self.shapes.insert(if is_gone { "a case that gives its name away" } else { "a case that keeps its name" });
        }
        self.close(height);
        out
    }

    /// The name for a field in a pattern: a new one if the own name is visible already, and
    /// sometimes without a reason.
    fn name_of_field(&mut self, field: &str) -> String {
        let is_visible = self.is_visible(field);
        if !is_visible && !self.one_in(4) {
            return field.to_string();
        }
        self.shapes.insert(if is_visible { "a field with another name inside a case with its own name" } else { "a field with another name" });
        self.names += 1;
        format!("x{}", self.names)
    }

    /// `match` on a state: what it is on, and its cases.
    fn on_state(&mut self, write: &dyn Fn(&mut Self) -> String) -> Option<Cases> {
        let named: &[(&str, TyId)] = if self.one_in(3) { &[("size", INT), ("name", TEXT)] } else { &[("name", TEXT)] };
        let full: &[(&str, TyId)] = match self.rng.below(3) {
            0 => &[("user", USER)],
            1 => &[("note", TEXT)],
            _ => &[("user", USER), ("note", TEXT)],
        };
        self.on_variants(STATE, &[("State.Named", named), ("State.Full", full), ("_", &[])], write)
    }

    /// The same for an `Option`.
    fn on_option(&mut self, write: &dyn Fn(&mut Self) -> String) -> Option<Cases> {
        let (ty, inside) = self.pick(&[(MAYBE, TEXT), (MAYBE, TEXT), (COUNT, INT)]);
        let last = self.pick(&["Option.None", "_"]);
        // Without the name, the start of the case frees the value.
        let named = [("value", inside)];
        let names: &[(&str, TyId)] = if self.one_in(4) { &[] } else { &named };
        self.on_variants(ty, &[("Option.Some", names), (last, &[])], write)
    }

    /// The cases own the parts, or look into a variable or a temporary. The last variant
    /// has no names.
    fn on_variants(&mut self, ty: TyId, variants: &[(&str, &[(&str, TyId)])], write: &dyn Fn(&mut Self) -> String) -> Option<Cases> {
        // The parts of a plain value are copies, so nothing is locked.
        let owns = !is_plain(ty) && self.one_in(2);
        let has_type = std::mem::replace(&mut self.has_type, false);
        let on = if owns || is_plain(ty) {
            Some(self.give(ty, 1))
        } else if self.one_in(3) {
            self.part(ty)
        } else {
            self.name_of(ty)
        };
        self.has_type = has_type;
        // Without the word, the `match` would only look, and that can be right too.
        let on = on?.trim_start_matches(NEEDED).to_string();
        if on.starts_with("take ") && on.contains('.') {
            self.shapes.insert("a `match` on a field that it takes");
        }
        let locked = self.locked.len();
        if let (false, false, Some(i)) = (owns, is_plain(ty), self.root(&on)) {
            self.locked.push(i);
            self.shapes.insert("a `match` that looks into a variable");
        }
        let before = self.ways.clone();
        let (mut cases, mut ways, mut skipped) = (vec![], vec![], vec![]);
        for (variant, names) in variants.iter().copied() {
            // `_` then stands for this one too.
            if !names.is_empty() && variants.last().is_some_and(|v| v.0 == "_") && self.one_in(5) {
                skipped.push(variant);
                continue;
            }
            // The last one can also name what is left.
            let several = if ty == STATE { "State.Empty" } else if ty == SIDE { "Either.Left" } else { "Option.None" };
            let several = skipped.iter().copied().chain([several]).collect::<Vec<_>>().join(" | ");
            let variant = if variant == "_" && self.one_in(2) { several.as_str() } else { variant };
            if variant.contains(" | ") {
                self.shapes.insert("a case with several variants");
            }
            if owns && variant == "Option.Some" {
                self.shapes.insert("a case that owns the value of an `Option`");
            }
            if owns && variant.starts_with("Either") {
                self.shapes.insert("a case that owns the inside of an enum with type parameters");
            }
            self.ways = before.clone();
            let views = self.views.len();
            if let (false, Some(i), Some(n)) = (owns, self.root(&on), names.iter().position(|n| n.1 != INT)) {
                self.views.push((self.vars.len() + n, i));
            }
            let bound: Vec<(&str, String, TyId)> = names.iter().map(|(field, ty)| (*field, self.name_of_field(field), *ty)).collect();
            let locals: Vec<(&str, TyId)> = bound.iter().map(|(_, name, ty)| (name.as_str(), *ty)).collect();
            let body = if names.is_empty() { write(self) } else { self.with_names(&locals, owns, |w| write(w)) };
            self.views.truncate(views);
            ways.push(self.ways.clone());
            let names: Vec<String> = bound.iter().map(|(field, name, _)| if field == name { name.clone() } else { format!("{field}: {name}") }).collect();
            cases.push((if names.is_empty() { variant.to_string() } else { format!("{variant} {{ {} }}", names.join(", ")) }, body));
        }
        self.locked.truncate(locked);
        Some((on, cases, ways))
    }

    /// Nothing is locked, because no name looks into the text: each case can change it.
    fn on_text(&mut self, write: &dyn Fn(&mut Self) -> String) -> Cases {
        let has_type = std::mem::replace(&mut self.has_type, false);
        let on = if self.one_in(2) { self.give(TEXT, 1) } else { self.look(TEXT, 1) };
        self.has_type = has_type;
        // Without the word, the `match` would only look, and that can be right too.
        let on = on.trim_start_matches(NEEDED).to_string();
        self.shapes.insert(match (on.starts_with("take "), on.ends_with(']')) {
            (true, _) => "a `match` on a text that it takes",
            (_, true) => "a `match` on a part of a text",
            _ => "a `match` on a text",
        });
        let before = self.ways.clone();
        let (mut cases, mut ways) = (vec![], vec![]);
        // Most texts of these programs are short and have only digits.
        for (at, texts) in [["0", "1", "2"], ["3", "-", "ab"], ["", "4", "10"], ["_"; 3]].iter().enumerate() {
            if at < 3 && self.one_in(2) {
                continue;
            }
            self.ways = before.clone();
            let body = write(self);
            ways.push(self.ways.clone());
            let text = self.pick(texts);
            cases.push((
                match at {
                    3 => text.to_string(),
                    1 if text != "ab" => format!("\"{text}\" | WORD"),
                    0 if text != "2" => format!("\"{text}\" | \"2\""),
                    _ => format!("\"{text}\""),
                },
                body,
            ));
        }
        (on, cases, ways)
    }

    fn match_text(&mut self, depth: u32) -> Option<String> {
        let found = self.on_text(&|w| w.block(depth - 1));
        Some(self.with_blocks(found))
    }

    fn text_value(&mut self, ty: TyId, depth: u32) -> Option<String> {
        let found = self.on_text(&|w| w.give(ty, depth - 1));
        Some(self.with_values(found))
    }

    fn match_state(&mut self, depth: u32) -> Option<String> {
        let found = self.on_state(&|w| w.block(depth - 1))?;
        Some(self.with_blocks(found))
    }

    fn state_value(&mut self, ty: TyId, depth: u32) -> Option<String> {
        let found = self.on_state(&|w| w.give(ty, depth - 1))?;
        Some(self.with_values(found))
    }

    fn match_option(&mut self, depth: u32) -> Option<String> {
        let found = self.on_option(&|w| w.block(depth - 1))?;
        Some(self.with_blocks(found))
    }

    fn option_value(&mut self, ty: TyId, depth: u32) -> Option<String> {
        let found = self.on_option(&|w| w.give(ty, depth - 1))?;
        Some(self.with_values(found))
    }

    fn on_side(&mut self, write: &dyn Fn(&mut Self) -> String) -> Option<Cases> {
        let right: &[(&str, TyId)] = self.pick(&[&[("pair", DUO)], &[("number", INT), ("pair", DUO)]]);
        let last = self.pick(&["Either.Left", "_"]);
        self.on_variants(SIDE, &[("Either.Right", right), (last, &[])], write)
    }

    fn match_side(&mut self, depth: u32) -> Option<String> {
        let found = self.on_side(&|w| w.block(depth - 1))?;
        Some(self.with_blocks(found))
    }

    fn side_value(&mut self, ty: TyId, depth: u32) -> Option<String> {
        let found = self.on_side(&|w| w.give(ty, depth - 1))?;
        Some(self.with_values(found))
    }

    fn with_blocks(&mut self, (on, cases, ways): Cases) -> String {
        self.ways = Ways::join(&ways);
        let cases: String = cases.iter().map(|(pattern, body)| format!("{pattern} => {{\n{body}}}\n")).collect();
        format!("match ({on}) {{\n{cases}}}\n")
    }

    fn with_values(&mut self, (on, cases, ways): Cases) -> String {
        self.meet(&ways);
        let cases: String = cases.iter().map(|(pattern, value)| format!("{pattern} => {value}, ")).collect();
        format!("match ({on}) {{ {cases}}}")
    }

    fn none(&mut self, inside: &str) -> String {
        if self.has_type && !self.one_in(4) {
            self.shapes.insert("an `Option.None` that gets its type from its position");
            return "Option.None".to_string();
        }
        format!("Option<{inside}>.None")
    }

    /// `x` gets a new value while a case owns or reads the inside of the old one.
    fn renew_from_inside(&mut self, _: u32) -> Option<String> {
        if self.is_visible("value") {
            return None;
        }
        let fit: Vec<_> = self.editable(MAYBE, true).into_iter().filter(|f| self.vars[f.0].can_take).collect();
        if fit.is_empty() {
            return None;
        }
        self.shapes.insert("a new `Option` from the inside of the old one");
        let (i, steps) = self.pick(&fit);
        let x = format!("{}{steps}", self.vars[i].name);
        if self.one_in(5) {
            return Some(format!("{x} = match {x} {{ Option.Some {{ value }} => Option.Some {{ value: longer(\"inside\", value) }}, _ => Option.None, }};\n"));
        }
        // Not `give`: it can write a `?`, and not each form has a place for the number.
        let number = self.rng.below(5);
        Some(match self.rng.below(5) {
            0 => format!("{x} = match take {x} {{ Option.Some {{ value }} => Option.Some {{ value: longer(take value, \"inside\") }}, _ => Option.None, }};\n"),
            1 => format!("{x} = Option.Some {{ value: match take {x} {{ Option.Some {{ value }} => take value, Option.None => \"none\", }} }};\n"),
            2 => format!("{x} = nested(first_of(take {x}, make_maybe({number})));\n"),
            3 => {
                format!("match take {x} {{\nOption.Some {{ value }} => {{\n{x} = make_maybe({number});\nprint(value);\n}}\n_ => {{\n{x} = Option.None;\n}}\n}}\n")
            }
            _ => {
                format!("match take {x} {{\nOption.Some {{ value }} => {{\n{x} = Option.Some {{ value: take value }};\n}}\nOption.None => {{\n{x} = make_maybe({number});\n}}\n}}\nshow_maybe({x});\n")
            }
        })
    }

    /// A contract that looks at the parts of a value, for each type with parts.
    fn part_clause(ty: TyId, name: &str) -> String {
        match ty {
            USER => format!("copy({name}).nick == {name}.nick && {name} == copy({name})"),
            STATE => format!("match {name} {{ State.Named {{ name }} => name == copy(name), State.Full {{ user, note }} => user.name == copy(user).name || note == \"\", _ => {name} == State.Empty }}"),
            BOX => format!("match copy({name}.states[0]) {{ State.Full {{ user }} => len(user.name) > 0 || len({name}.user.nick) >= 0, _ => {name}.user == copy({name}.user) }}"),
            MAYBE => format!("match {name} {{ Option.Some {{ value }} => value == copy(value), Option.None => copy({name}) == Option.None }}"),
            COUNT => format!("match {name} {{ Option.Some {{ value }} => {name} == (Option.Some {{ value: value }}), Option.None => {name} == Option.None }}"),
            CARD => format!("copy({name}).title == {name}.title && {name}.size == {name}.size"),
            BIG => format!("{name}.a == {name}.a && {name} == {name}"),
            PACK => format!("copy({name}).big == {name}.big && {name}.note == copy({name}.note)"),
            BIGS => format!("copy({name})[1] == {name}[1] && list [{name}[0], {name}[1]][0].a == {name}[0].a"),
            PACKS => format!("match {name}[0].mood {{ State.Named {{ name }} => name == copy({name})[0].note || len({name}) > 0, _ => copy({name}) == {name} }}"),
            SHOP => format!("copy({name}).words == {name}.words && {name}.packs[1] == copy({name}.packs)[1]"),
            DUO => format!("copy({name}).first == {name}.first && {name} == (Pair {{ first: copy({name}.first), second: {name}.second }})"),
            SPAN => format!("{name} == (Pair {{ first: {name}.first, second: {name}.second }})"),
            SIDE => format!("match {name} {{ Either.Left {{ word }} => word == copy(word), Either.Right {{ pair }} => pair == copy(pair) }}"),
            TRAY => format!("copy({name}).items[1] == {name}.items[1] && {name}.top == copy({name}.top)"),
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
        let owes = self.loops.last().is_some_and(|l| self.ways.gone.iter().any(|g| g.0 < l.height && !l.entry.gone.contains(g)));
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
        self.ways.gone.retain(|g| g.0 < height);
    }

    fn block(&mut self, depth: u32) -> String {
        let height = self.vars.len();
        let out = self.statements(depth);
        self.close(height);
        out
    }

    fn print(&mut self, _: u32) -> Option<String> {
        let ty = self.pick(&[TEXT, TEXT, INT]);
        let value = if ty == INT { self.give(INT, 2) } else { self.look(ty, 2) };
        Some(format!("print({value});\n"))
    }

    fn declare(&mut self, _: u32) -> Option<String> {
        let ty = self.any_type();
        self.has_type = false;
        let value = self.small(ty);
        self.has_type = true;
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
        let gone: Vec<usize> = fit.iter().copied().filter(|i| !self.ways.has(*i, "")).collect();
        if !gone.is_empty() && self.one_in(2) {
            fit = gone;
        }
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        self.near.push(i);
        let value = self.small(self.vars[i].ty);
        if self.ways.gone.iter().any(|g| g.0 == i && !g.1.is_empty()) {
            self.shapes.insert("a new value for a variable that lost a field");
        }
        self.ways.restore(i, "");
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
        let i = self.text_to_take()?;
        let name = &self.vars[i].name;
        Some(format!("if {name} == fresh(take {name}) {{\nprint(1);\n}}\n"))
    }

    /// A text variable for a form that breaks O8 with a `take`. The variable is then gone.
    /// A `take` of an outer variable would break a second rule, which hides the first one.
    fn text_to_take(&mut self) -> Option<usize> {
        let inside = self.loops.last().map_or(0, |l| l.height);
        let fit: Vec<usize> = (inside..self.vars.len())
            .filter(|i| self.vars[*i].ty == TEXT && self.vars[*i].can_take && self.ways.has(*i, ""))
            .collect();
        if fit.is_empty() {
            return None;
        }
        let i = self.pick(&fit);
        self.ways.take(i, "");
        Some(i)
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
        for (i, steps) in self.ways.gone.clone() {
            // More mistakes than elsewhere: many of them are refused for another reason,
            // so the loss of C017 for an earlier round would be seen too rarely.
            let is_known = entry.iter().any(|g| g.0 == i && steps.starts_with(g.1));
            if i >= height || is_known || self.ways.has(i, steps) || self.one_in(20) {
                continue;
            }
            if !self.vars[i].can_change {
                return out + &self.leave();
            }
            out.push_str(&self.renew(i, steps));
        }
        out
    }

    /// Gives a new value to a variable or a field that has none. Sometimes the whole
    /// variable gets one because of a field.
    fn renew(&mut self, i: usize, steps: &'static str) -> String {
        let steps = if self.one_in(3) { "" } else { steps };
        let number = self.give(INT, 0);
        self.ways.restore(i, steps);
        let ty = fields_to_take(self.vars[i].ty).find(|f| f.1 == steps).map_or(self.vars[i].ty, |f| f.0);
        format!("{}{steps} = {}({number});\n", self.vars[i].name, owned_type(ty).1)
    }

    /// A way out of the loop or of the function.
    fn leave(&mut self) -> String {
        let height = self.loops.last().map_or(0, |l| l.height);
        if self.loops.is_empty() || self.one_in(4) {
            return self.leave_function();
        }
        let mut now = std::mem::replace(&mut self.ways, Ways::dead());
        now.gone.retain(|g| g.0 < height);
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
            let ready = self.ready_to_leave();
            let error = if self.one_in(3) {
                "E.Full".to_string()
            } else if self.forms.fields && self.one_in(2) {
                self.literal("E.Named", &[("name", TEXT)], 2)
            } else {
                format!("E.Stop {{ at: {} }}", self.give(INT, 2))
            };
            self.ways = Ways::dead();
            self.kept.clear();
            if self.one_in(3) {
                self.names += 1;
                return Some(format!("{ready}let x{n} = {error};\nfail x{n};\n", n = self.names));
            }
            return Some(format!("{ready}fail {error};\n"));
        }
        if self.loops.is_empty() || self.one_in(3) {
            return Some(self.leave());
        }
        // A variable that was gone before the loop often gets a value just before.
        let gone = self.loops.last().expect("checked").entry.gone.clone();
        let mut out = String::new();
        for (i, steps) in gone {
            if self.ways.gone.contains(&(i, steps)) && self.vars[i].can_change && !self.one_in(3) {
                out.push_str(&self.renew(i, steps));
            }
        }
        out.push_str(&self.repair("a value from a round before a `continue`"));
        if !self.ways.dead {
            out.push_str("continue;\n");
            self.ways = Ways::dead();
        }
        Some(out)
    }

    /// Before a way out: new values for the `edit` parameters that have none. The rest of
    /// the statement does not take them, until `kept` is empty again.
    fn ready_to_leave(&mut self) -> String {
        let mut out = String::new();
        for i in 0..self.vars.len() {
            if self.vars[i].is_edit {
                for (_, steps) in self.ways.gone.clone().into_iter().filter(|g| g.0 == i) {
                    if !self.ways.has(i, steps) && !self.one_in(40) {
                        out.push_str(&self.renew(i, steps));
                    }
                }
                self.kept.push(i);
            }
        }
        out
    }

    /// Prints all variables that have a value, and what is left of the others, so each of
    /// them must still be right.
    fn leave_function(&mut self) -> String {
        let mut out = self.ready_to_leave();
        for i in 0..self.vars.len() {
            let parts = PARTS.iter().filter(|p| p.0 == self.vars[i].ty && !p.2.contains('[')).map(|p| (p.1, p.2));
            let shown: Vec<_> = if self.ways.has(i, "") { vec![(self.vars[i].ty, "")] } else { parts.filter(|p| self.ways.has(i, p.1)).collect() };
            for (ty, steps) in shown {
                let show = if ty == INT { "print" } else { owned_type(ty).2 };
                out.push_str(&format!("{show}({}{steps});\n", self.vars[i].name));
            }
        }
        let value = if self.ret == UNIT { String::new() } else { format!(" {}", self.returned()) };
        self.ways = Ways::dead();
        self.kept.clear();
        format!("{out}return{value};\n")
    }

    /// The value of a `return`. A whole variable needs no `take` there, and also no `copy`
    /// if the function owns it, so that word is not marked as needed.
    fn returned(&mut self) -> String {
        // The whole variable can leave, also when a case looks into it.
        let whole = self.locked.iter().copied().find(|i| self.vars[*i].ty == self.ret && self.vars[*i].can_take && self.ways.has(*i, "") && !self.kept.contains(i));
        if let (Some(i), true) = (whole, self.one_in(2)) {
            return self.vars[i].name.clone();
        }
        let value = self.give(self.ret, 2);
        let word = value.strip_prefix(NEEDED).unwrap_or(&value);
        match word.strip_prefix("take ") {
            Some(name) if self.is_visible(name) && !self.mistake() => name.to_string(),
            // A field needs the word.
            Some(place) if place.contains('.') => value,
            _ => word.to_string(),
        }
    }

    // ------------------------------------------------------------ functions

    fn function(&mut self, number: usize) -> String {
        let name = format!("f{number}");
        self.vars.clear();
        self.ways = Ways::default();
        self.ret = if self.one_in(4) { UNIT } else { self.any_type() };
        self.can_fail = !self.one_in(3);
        self.fails = false;
        let mut params = vec!["n: Int".to_string()];
        self.vars.push(Var { name: "n".to_string(), ty: INT, can_take: false, can_change: false, is_edit: false });
        let mut types = vec![(INT, Hold::Own)];
        for name in ["a", "b", "c"].into_iter().take(1 + self.rng.below(3) as usize) {
            let hold = if self.forms.edit && self.one_in(3) { Hold::Edit } else { self.pick(&[Hold::Look, Hold::Own, Hold::Own]) };
            let ty = Some(self.any_type()).filter(|ty| *ty != INT || hold == Hold::Edit).unwrap_or(TEXT);
            let hold = if is_plain(ty) && hold == Hold::Look { Hold::Own } else { hold };
            let word = match hold {
                Hold::Edit | Hold::EditRun => "edit ",
                _ if is_plain(ty) => "",
                Hold::Look => "read ",
                Hold::Own => "take ",
            };
            params.push(format!("{word}{name}: {}", if ty == INT { "Int" } else { owned_type(ty).0 }));
            let is_edit = hold == Hold::Edit;
            self.vars.push(Var { name: name.to_string(), ty, can_take: hold != Hold::Look && !is_plain(ty), can_change: is_edit, is_edit });
            types.push((ty, hold));
        }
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
        // Read from the finished text, because a form can be written and then not used.
        let mut words = body.split('(').filter_map(|part| part.rsplit(|c: char| !c.is_alphanumeric() && c != '_').next());
        let prints = words.any(|w| w == "print" || self.sigs.iter().any(|s| s.prints && s.name == w));
        let effects = if prints { "  effects Console\n" } else { "" };
        let errors = if self.fails { "  errors E\n" } else { "" };
        if self.fails && clauses.contains("  ensures") && clauses.contains(&format!("old({NEEDED}copy(")) {
            self.shapes.insert("an old value that an error ends");
        }
        self.sigs.push(Sig { name: name.clone(), params: types, ret: self.ret, fails: self.fails, prints });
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
            if self.forms.parts {
                out.push_str(&format!("  ensures {name}[0..border({name}, n)] == again({name}[0..border({name}, n)])\n"));
            }
        }
        for v in self.vars.iter().filter(|v| v.ty != INT && v.ty != TEXT) {
            // An `edit` parameter is there at the end, with its new value.
            let is_first = v.can_take && !v.is_edit;
            let word = if is_first { "requires" } else { "ensures" };
            let clause = format!("  {word} {}\n", Writer::part_clause(v.ty, &v.name));
            if is_first { out.insert_str(0, &clause) } else { out.push_str(&clause) }
        }
        out.push_str(&match self.ret {
            TEXT => "  ensures len(result) < 0 || again(result) == result\n".to_string(),
            INT => "  ensures to_text(result) == make_text(result)\n".to_string(),
            UNIT => "  ensures eat(to_text(n)) > 0\n".to_string(),
            ty => format!("  ensures {}\n", Writer::part_clause(ty, "result")),
        });
        if self.forms.olds {
            for i in 0..self.vars.len() {
                out.push_str(&self.old_clause(i));
            }
        }
        out
    }

    /// A clause about the value that a parameter had before the body, for each second one. It
    /// reads the whole value, so freed memory shows. A `debug` clause has no value in native
    /// code, but each way out by an error lists it.
    fn old_clause(&mut self, i: usize) -> String {
        if self.one_in(2) {
            return String::new();
        }
        let Var { ref name, ty, can_take, is_edit, .. } = self.vars[i];
        let name = name.clone();
        let old = if is_plain(ty) { format!("old({name})") } else { format!("old({NEEDED}copy({name}))") };
        // Only a parameter that nothing can change or take has the same value after the body.
        let clause = match ty {
            _ if !can_take && !is_edit => format!("{old} == {name}"),
            INT => format!("to_text({old}) == make_text({old})"),
            TEXT => format!("again({old}) == {old} && old(len({name})) == len({old})"),
            ty => Writer::part_clause(ty, &old),
        };
        let debug = if self.one_in(5) { "debug " } else { "" };
        self.shapes.insert(match (is_plain(ty), debug, is_edit) {
            (_, "debug ", _) => "an old value that only `vet check` has",
            (true, ..) => "a plain old value",
            (_, _, true) => "an old value of what the function changes",
            _ => "an old value of what the function takes or looks at",
        });
        format!("  {debug}ensures {clause}\n")
    }

    /// Calls each function with four numbers, and prints the results.
    fn main(&mut self) -> String {
        let mut body = "let t = make_text(1234);\nfor k in 0..4 {\n".to_string();
        for sig in self.sigs.iter().filter(|s| s.name.starts_with('f')) {
            // What an `edit` parameter left there is printed too, also after an error.
            let (mut before, mut after) = (String::new(), String::new());
            for (i, (ty, _)) in sig.params.iter().enumerate().filter(|(_, p)| p.1 == Hold::Edit) {
                let name = format!("{}_{i}", sig.name);
                let (value, show) = if *ty == INT { (format!("k + {i}"), "print") } else { (format!("{}(k + {i})", owned_type(*ty).1), owned_type(*ty).2) };
                before.push_str(&format!("var {name} = {value};\n"));
                after.push_str(&format!("{show}({name});\n"));
            }
            body.push_str(&before);
            let args: Vec<String> = sig.params.iter().enumerate().map(|(i, p)| match (*p, i % 2) {
                ((_, Hold::Edit), _) => format!("edit {}_{i}", sig.name),
                ((INT, _), _) => "k".to_string(),
                ((TEXT, Hold::Look), 0) => "t".to_string(),
                ((TEXT, Hold::Look), _) => "make_mixed(k * 7)".to_string(),
                ((TEXT, _), 0) => "make_mixed(k)".to_string(),
                ((TEXT, _), _) => "copy(\"a😀cd\")".to_string(),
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
            body.push_str(&after);
        }
        format!("fn main()\n  effects Console\n{{\n{body}}}\nprint(t);\n}}\n")
    }
}

// ---------------------------------------------------------------- random programs: the tests

/// Programs in one native program. A build costs much more than a run, but Clang needs one
/// core for each, so a few large ones would leave cores without work.
const BATCH: usize = 10;

/// A batch needs far less than a second, also with the sanitizers.
const TIME_LIMIT: Duration = Duration::from_secs(30);

/// `None` if the checker refuses the program. `name` says which one it is.
fn accepted(text: &str, name: &str) -> Option<Program> {
    let ast = parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("{name} does not parse: {r:?}\n{text}"));
    let checked = catch_unwind(AssertUnwindSafe(|| check_types(&ast))).unwrap_or_else(|_| panic!("the checker panics for {name}\n{text}"));
    match checked {
        Ok(p) => Some(p),
        Err(reports) => {
            // `cut_and_change` changes the character `z` of a loop (O7).
            let is_expected = |r: &Report| matches!(r.code, "C016" | "C017" | "C018" | "C021") || r.message.starts_with("`z` is set by a loop");
            let other = reports.iter().find(|r| !is_expected(r));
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
        let Written { text, broken, .. } = self::written(&mut rng, &FORMS);
        let name = format!("seed {seed}, written program {written}");
        let Some(p) = accepted(&text, &name) else { continue };
        assert!(broken.is_empty(), "{name} is accepted, although this breaks O7, O8 or O9:\n{}\n{text}", broken.join("\n"));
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
    // enough for the mistakes that show only in optimized code. Clang uses the last `-O`,
    // and this one comes after `VET_CFLAGS`, so it must not replace the level of the user.
    let has_level = flags().split_whitespace().any(|f| f.starts_with("-O"));
    let speed = if seed % 25 == 0 || has_level { "" } else { "-O0" };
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
/// neither lose nor reuse memory. `VET_ROUNDS` sets how many batches of 10 programs run,
/// and `VET_SEED` where they start. The normal 40 are enough for `cargo test`: with one of 15
/// rules about overlap, early reads or frees switched off, at least 4 of them failed, and 200
/// take about a minute. Long runs by hand use both, and the sanitizers:
///
///   VET_SEED=1000 VET_ROUNDS=200 VET_CFLAGS=".." cargo test --test ownership random_programs
///
/// With `-O3` in `VET_CFLAGS`, Clang optimizes each batch, and not only one in 25.
#[test]
fn random_programs_agree_and_free_everything() {
    let start = setting("VET_SEED", 0);
    let seeds: Vec<u64> = (start..start + setting("VET_ROUNDS", 40)).collect();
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
    const PROGRAMS: usize = 140;
    const SEED: u64 = 8;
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
