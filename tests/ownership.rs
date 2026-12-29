// Compile errors of ownership: who owns a value, when it is gone, and which words a
// program needs (C016, C017, C018, and the part of C021 that needs types).
// `docs/plan-ownership.md` has the rules (O1 to O13) and the names of the test rows.
//
// Calls `vet::types::check_types`. The programs that are right run in both engines in
// `tests/lists.rs`.
//
// `HELPERS` stands after each program, so line 1 is the first line of the test.

use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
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
    let gone = "`t` may be gone: an earlier round of this loop takes it on line 4";
    one(&body("  for i in 0..n {\n    if i == 3 {\n      let a = eat(take t);\n      continue;\n    }\n  }\n  return 1;"), "C017", 4, gone, "write `copy(t)` on line 4, or give `t` a new value first");
    ok(&body("  for i in 0..n {\n    if i == 3 {\n      let a = eat(take t);\n      t = \"\";\n      continue;\n    }\n  }\n  return len(t);"));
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
