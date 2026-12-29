// Tests for values that own memory: programs that move, copy, look at and free them
// must do the same in both engines, and native programs must free everything once.
//
// Uses `tests/common`. Two tools find memory errors here: `VET_COUNT` makes a native
// program that loses memory exit with 102, and `VET_CFLAGS` with the sanitizers finds
// memory that is used or freed after its end:
//
//   VET_CFLAGS="-fsanitize=undefined,address -fno-sanitize-recover=all" cargo test --test lists
//
// - A literal owns no memory in C, so these programs make their texts with `to_text`
//   or `copy`, or the tools could not see a mistake.
// - A program that stops with a bug does not free its memory, so the interesting ways
//   end normally.
// - Names such as H2a and N5 are rows of the tables in `docs/plan-ownership.md`.
// `tests/ownership.rs` has the programs that the checker refuses.

mod common;

use common::*;
use vet::inputs::Rng;
use vet::lexer::Source;
use vet::parser::parse;
use vet::types::check_types;

/// Functions that most programs here use.
const TOOLS: &str = "\
error E {
  Stop { at: Int },
}

fn make_text(n: Int) -> Text {
  return to_text(n);
}

fn eat(take t: Text) -> Int {
  return len(t);
}

fn show(read t: Text) -> Int {
  return len(t);
}

fn same(take t: Text) -> Text {
  return take t;
}

fn both(take a: Text, take b: Text) -> Int {
  return len(a) * 10 + len(b);
}

fn risky(n: Int) -> Text
  errors E
{
  if n > 2 {
    fail E.Stop { at: n };
  }
  return to_text(n * 100);
}

";

/// Output of a program that ends normally in both engines. It has the functions of
/// `TOOLS`, then `functions`, then `main` with this body.
fn prints(name: &str, functions: &str, body: &str) -> String {
    let (out, err) = assert_same(name, &format!("{TOOLS}{functions}{}", main_with(body)));
    assert_eq!(err, "", "{name}");
    out
}

#[test]
fn text_moves_and_copies() {
    let out = prints(
        "moves",
        "fn swap_them(take a: Text, take b: Text) -> Text {\n  var x = take a;\n  var y = take b;\n  let z = take x;\n  x = take y;\n  y = take z;\n  print_two(x, y);\n  return take x;\n}\n\
         fn print_two(read a: Text, read b: Text)\n  effects Console\n{\n  print(a);\n  print(b);\n}\n"
            .replace("-> Text {\n  var x", "-> Text\n  effects Console\n{\n  var x")
            .as_str(),
        "  let a = to_text(12);\n  let b = copy(a);\n  print(a);\n  let c = take a;\n  print(b);\n  print(c);\n  \
         print(swap_them(take b, to_text(3.5)));\n  print(same(same(copy(c))));\n  var d = to_text(true);\n  d = copy(d);\n  \
         d = same(take d);\n  d = take d;\n  print(d);\n  d = \"literal\";\n  print(d);\n  d = to_text(-7);\n  print(len(d));\n  \
         print(copy(\"é\"));\n  print(len(\"é\"));\n  print(len(copy(\"\")));\n  print(c);",
    );
    assert_eq!(out, "12\n12\n12\n3.5\n12\n3.5\n12\ntrue\nliteral\n2\né\n2\n0\n12\n");
}

/// One function that leaves in each way, with a variable of the function, one of the
/// loop, and one that is gone on some ways.
#[test]
fn text_is_freed_on_every_way_out() {
    let ways = "fn ways(way: Int) -> Text\n  errors E\n{\n  let kept = to_text(way);\n  let given = to_text(way + 50);\n  var n = 0;\n  \
        while n < 3 {\n    n = n + 1;\n    let inner = to_text(n * 1000);\n    if way == 1 {\n      return take inner;\n    }\n    \
        if way == 2 {\n      fail E.Stop { at: len(inner) };\n    }\n    if way == 3 {\n      let got = risky(n + 1)?;\n      n = n + len(got) - 3;\n    }\n    \
        if way == 4 {\n      let late = copy(inner);\n      n = n + show(late);\n      break;\n    }\n    if way == 5 {\n      let late = copy(inner);\n      \
        if show(late) == 4 {\n        continue;\n      }\n    }\n    n = n + eat(take inner) - 4;\n  }\n  \
        if n > 2 && way != 6 {\n    n = n + eat(take given);\n  }\n  return to_text(n + len(kept));\n}\n";
    let out = prints(
        "ways",
        ways,
        "  for way in 0..7 {\n    let t = ways(way) catch {\n      E.Stop { at } => to_text(at),\n    };\n    print(t);\n  }",
    );
    // Way 3 fails at the second round, with 3.
    assert_eq!(out, "6\n1000\n4\n3\n8\n6\n4\n");
}

/// The variable is gone before the loop, so a round that gave it a value frees it at
/// its end, and also at a `continue`.
#[test]
fn a_value_from_a_round_ends_with_it() {
    let start = "  var t = make_text(1);\n  print(eat(take t));\n  for i in 0..3 {\n    t = make_text(i);\n";
    assert_eq!(prints("round-end", "", &format!("{start}    print(t);\n  }}")), "1\n0\n1\n2\n");
    let body = format!("{start}    if i < 5 {{\n      continue;\n    }}\n    print(t);\n  }}");
    assert_eq!(prints("round-continue", "", &body), "1\n");
}

#[test]
fn text_is_freed_with_ensures() {
    let checked = "pub fn checked(take t: Text, way: Int) -> Text\n  errors E\n  ensures len(result) == len(to_text(way)) || result == copy(result)\n{\n  \
        let other = to_text(way);\n  if way == 1 {\n    return take t;\n  }\n  if way == 2 {\n    return risky(way)?;\n  }\n  if way == 3 {\n    return risky(way)?;\n  }\n  \
        return take other;\n}\n\
        pub fn quiet(take t: Text, way: Int)\n  ensures way < 5\n{\n  if way == 1 {\n    return;\n  }\n  let gone = take t;\n}\n";
    let out = prints(
        "ensures",
        checked,
        "  for way in 0..4 {\n    print(checked(to_text(77), way) catch {\n      E.Stop { at } => to_text(at + 1000),\n    });\n    quiet(to_text(way), way);\n  }",
    );
    assert_eq!(out, "0\n77\n200\n1003\n");
}

#[test]
fn temporaries_in_conditions() {
    let out = prints(
        "conditions",
        "fn is_ok(read t: Text) -> Bool {\n  return len(t) > 1;\n}\n",
        "  var n = 0;\n  while len(make_text(n)) < 2 {\n    n = n + 3;\n    if len(make_text(n)) == 1 && is_ok(make_text(n + 5)) {\n      continue;\n    }\n    \
         if n > 100 {\n      break;\n    }\n  }\n  print(n);\n  if is_ok(make_text(5)) || is_ok(make_text(55)) {\n    print(1);\n  } else if is_ok(make_text(7)) {\n    print(2);\n  }\n  \
         if is_ok(make_text(5)) {\n    print(3);\n  } else if is_ok(make_text(77)) {\n    print(4);\n  }\n  \
         for i in len(make_text(1))..len(make_text(1000)) {\n    if i == 2 {\n      continue;\n    }\n    print(i);\n  }\n  \
         for i in 0..len(make_text(1000)) {\n    if i == 1 {\n      break;\n    }\n    print(i);\n  }\n  \
         match len(make_text(123)) {\n    3 => {\n      print(make_text(33));\n    }\n    _ => {\n    }\n  }\n  \
         match make_text(8) == \"8\" {\n    true => {\n      print(8);\n    }\n    false => {\n    }\n  }\n  \
         print(!is_ok(make_text(1)));\n  let both_ok = is_ok(make_text(1)) && is_ok(make_text(11)) || is_ok(make_text(12));\n  print(both_ok);",
    );
    assert_eq!(out, "12\n1\n4\n1\n3\n0\n33\n8\ntrue\ntrue\n");
}

/// A `return` and a `fail` inside a statement that still has temporaries.
#[test]
fn a_way_out_frees_what_is_around_it() {
    let functions = "fn inside(n: Int) -> Int\n  errors E\n{\n  match len(make_text(n)) {\n    1 => {\n      return eat(make_text(n));\n    }\n    \
        2 => {\n      fail E.Stop { at: eat(make_text(n)) };\n    }\n    _ => {\n      print_it(risky(n)?);\n    }\n  }\n  return 9;\n}\n\
        fn print_it(read t: Text) {\n}\n\
        fn in_a_loop(n: Int) -> Int {\n  for i in 0..len(make_text(n)) {\n    match make_text(i) == make_text(1) {\n      true => {\n        \
        for j in 0..len(make_text(n)) {\n          if j == 1 {\n            break;\n          }\n          if n > 500 {\n            return len(make_text(j));\n          }\n        }\n        \
        break;\n      }\n      false => {\n        continue;\n      }\n    }\n  }\n  return 7;\n}\n";
    let out = prints(
        "around",
        functions,
        "  for i in 0..3 {\n    let n = match i {\n      0 => 5,\n      1 => 55,\n      _ => 555,\n    };\n    print(inside(n) catch {\n      E.Stop { at } => 0 - at,\n    });\n    print(in_a_loop(n));\n  }",
    );
    assert_eq!(out, "1\n7\n-2\n7\n-555\n1\n");
}

#[test]
fn unused_results_are_freed() {
    let out = prints(
        "unused",
        "fn all() -> Int\n  errors E\n{\n  risky(1)?;\n  risky(2)?;\n  risky(3)?;\n  return 1;\n}\n",
        "  make_text(1);\n  same(make_text(2));\n  copy(\"abc\");\n  to_text(5);\n  let t = make_text(6);\n  copy(t);\n  same(copy(t));\n  \
         risky(1) catch {\n    E.Stop { at } => to_text(at),\n  };\n  risky(4) catch {\n    E.Stop { at } => to_text(at),\n  };\n  \
         print(all() catch {\n    E.Stop { at } => at,\n  });\n  print(t);",
    );
    assert_eq!(out, "3\n6\n");
}

#[test]
fn text_equality() {
    let out = prints(
        "equality",
        "fn equal(read a: Text, read b: Text) -> Bool {\n  return a == b && !(a != b);\n}\n",
        "  let a = make_text(12);\n  print(a == \"12\");\n  print(a == \"1\");\n  print(\"13\" != a);\n  print(a == a);\n  print(a == copy(a));\n  \
         print(make_text(1) == make_text(1));\n  print(\"\" == \"\");\n  print(equal(\"\", copy(\"\")));\n  print(equal(a, a));\n  print(equal(\"a\", \"á\"));\n  \
         print(\"a b\" == \"a c\");",
    );
    assert_eq!(out, "true\nfalse\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\nfalse\nfalse\n");
}

/// A value of a `match` or `catch` that gives a variable away on some ways only.
#[test]
fn values_from_cases() {
    let out = prints(
        "cases",
        "fn pick(take a: Text, take b: Text, n: Int) -> Text {\n  return match n {\n    0 => take a,\n    1 => take b,\n    2 => same(take a),\n    3 => copy(b),\n    _ => \"none\",\n  };\n}\n\
         fn or_else(take other: Text, n: Int) -> Text {\n  let t = risky(n) catch {\n    E.Stop { at } => take other,\n  };\n  return take t;\n}\n\
         fn give_and_try(take t: Text, n: Int) -> Int\n  errors E\n{\n  let k = both(take t, risky(n)?);\n  return k;\n}\n",
        "  for n in 0..5 {\n    print(pick(to_text(10), to_text(20), n));\n    print(or_else(to_text(30), n));\n    \
         print(give_and_try(to_text(n), n) catch {\n      E.Stop { at } => at,\n    });\n  }",
    );
    assert_eq!(out, "10\n0\n11\n20\n100\n13\n10\n200\n13\n20\n30\n3\nnone\n30\n4\n");
}

/// The right side of `&&` runs on one way only, and takes a variable there.
#[test]
fn take_in_the_right_side() {
    let out = prints(
        "right-side",
        "fn right(take t: Text, ok: Bool) -> Int {\n  if ok && eat(take t) > 1 {\n    return 1;\n  }\n  return 0;\n}\n\
         fn right_or(take t: Text, ok: Bool) -> Bool {\n  return ok || eat(take t) > 1;\n}\n",
        "  print(right(to_text(10), true));\n  print(right(to_text(10), false));\n  print(right(to_text(1), true));\n  \
         print(right_or(to_text(10), true));\n  print(right_or(to_text(10), false));\n  print(right_or(to_text(1), false));",
    );
    assert_eq!(out, "1\n0\n0\ntrue\ntrue\nfalse\n");
}

/// The rows of the tables in the plan that both engines must accept.
#[test]
fn rows_of_the_plan() {
    let out = prints(
        "h2a",
        "fn f(take t: Text) -> Int {\n  return len(t) + eat(take t);\n}\nfn g(take t: Text) -> Int {\n  return both(to_text(len(t)), take t);\n}\n",
        "  print(f(to_text(12345)));\n  print(g(to_text(12345)));",
    );
    assert_eq!(out, "10\n15\n");
    let out = prints(
        "h8",
        "fn f(n: Int, k: Int) -> Int\n  effects Console\n{\n  let t = to_text(k);\n  var i = 0;\n  while i < n {\n    if i == k {\n      print(eat(take t));\n      break;\n    }\n    i = i + 1;\n  }\n  return i;\n}\n",
        "  print(f(3, 1));\n  print(f(3, 5));\n  print(f(0, 0));",
    );
    assert_eq!(out, "1\n1\n3\n0\n");
    let out = prints(
        "h10a",
        "fn f(ok: Bool) -> Int {\n  if ok && len(make_text(1)) > 0 {\n    return 1;\n  }\n  return 0;\n}\n",
        "  print(f(false));\n  print(f(true));",
    );
    assert_eq!(out, "0\n1\n");
    let out = prints(
        "h10b",
        "fn f(n: Int) -> Int\n  errors E\n{\n  var i = 0;\n  var sum = 0;\n  while i < n {\n    sum = sum + both(make_text(i), risky(i)?);\n    i = i + 1;\n  }\n  return sum;\n}\n",
        "  print(f(2) catch {\n    E.Stop { at } => at,\n  });\n  print(f(9) catch {\n    E.Stop { at } => at,\n  });",
    );
    assert_eq!(out, "24\n3\n");
    let loops = "fn f(stop: Bool, rounds: Int) -> Int {\n  var t = make_text(5);\n  var n = 0;\n  while eat(take t) > 0 {\n    n = n + 1;\n";
    let out = prints(
        "n5",
        &format!("{loops}    if stop {{\n      break;\n    }}\n    t = if_more(n, rounds);\n  }}\n  return n;\n}}\nfn if_more(n: Int, rounds: Int) -> Text {{\n  if n < rounds {{\n    return to_text(n);\n  }}\n  return \"\";\n}}\n"),
        "  print(f(true, 5));\n  print(f(false, 5));",
    );
    assert_eq!(out, "1\n5\n");
    let out = prints(
        "n6",
        &format!("{loops}    t = if_more(n, rounds);\n    if stop {{\n      break;\n    }}\n  }}\n  return n;\n}}\nfn if_more(n: Int, rounds: Int) -> Text {{\n  if n < rounds {{\n    return to_text(n);\n  }}\n  return copy(\"\");\n}}\n"),
        "  print(f(true, 5));\n  print(f(false, 5));",
    );
    assert_eq!(out, "1\n5\n");
    let out = prints(
        "n7",
        "pub fn f(n: Int) -> Int\n  requires len(to_text(n)) < 5\n  requires to_text(n) != to_text(5) && len(to_text(n)) > 0\n{\n  return n;\n}\n",
        "  print(f(1234));\n  print(f(-123));",
    );
    assert_eq!(out, "1234\n-123\n");
    let err = report(
        "n7-bug",
        &format!("pub fn f(n: Int) -> Int\n  requires len(to_text(n)) < 5\n{{\n  return n;\n}}\n{}", main_with("  print(f(12345));")),
    );
    assert!(err.starts_with("error R012: contract broken: len(to_text(n)) < 5\n"), "{err}");
    let out = prints(
        "p2",
        "fn next(n: Int) -> Text {\n  if n > 3 {\n    return copy(\"\");\n  }\n  return to_text(n);\n}\n\
         fn f(take first: Text)\n  effects Console\n{\n  var line = take first;\n  var n = 0;\n  print(eat(take line));\n  while true {\n    n = n + 1;\n    line = next(n);\n    \
         if len(line) == 0 {\n      break;\n    }\n    print(eat(take line));\n  }\n  print(line);\n}\n",
        "  f(to_text(1000));",
    );
    assert_eq!(out, "4\n1\n1\n1\n\n");
}

/// The report of a contract that is broken by this text, which is a Vet literal.
fn report_of(name: &str, literal: &str) -> String {
    let code = format!(
        "pub fn f(take t: Text) -> Int\n  requires t == \"no\"\n{{\n  return 1;\n}}\n{}",
        main_with(&format!("  let t = copy({literal});\n  print(f(take t));"))
    );
    let err = report(name, &code);
    let line = err.lines().find(|l| l.contains("value  ")).unwrap_or_else(|| panic!("no value in {err}"));
    line.trim_start().trim_start_matches("value").trim_start().to_string()
}

#[test]
fn values_of_a_text_in_a_report() {
    for (name, literal, shown) in [
        ("report-plain", "\"ab c\"".to_string(), "t = \"ab c\"".to_string()),
        ("report-empty", "\"\"".to_string(), "t = \"\"".to_string()),
        ("report-escapes", r#""a\n\t\"\\b""#.to_string(), r#"t = "a\n\t\"\\b""#.to_string()),
        ("report-slashes", "\"a // b\"".to_string(), "t = \"a // b\"".to_string()),
        // Control characters would reach the terminal. C1 has two bytes in UTF-8, and
        // `é` starts with a byte that is near.
        ("report-control", "\"\u{0}\u{1b}[31m\u{7f}\u{80}\u{9b}\u{9f}\u{a0}é\"".to_string(), "t = \"\\u{0}\\u{1b}[31m\\u{7f}\\u{80}\\u{9b}\\u{9f}\u{a0}é\"".to_string()),
        ("report-no-control", r#""\\u{1b}""#.to_string(), r#"t = "\\u{1b}""#.to_string()),
        ("report-60", format!("\"{}\"", "x".repeat(60)), format!("t = \"{}\"", "x".repeat(60))),
        ("report-wide-60", format!("\"{}😀\"", "x".repeat(59)), format!("t = \"{}😀\"", "x".repeat(59))),
    ] {
        assert_eq!(report_of(name, &literal), shown);
    }
    // One character too many: the 60 that fit, also when the last has 4 bytes.
    for (name, start) in [("report-61", "x".repeat(60)), ("report-wide-61", format!("{}😀", "x".repeat(59)))] {
        assert_eq!(report_of(name, &format!("\"{start}é\"")), format!("t = \"{start}\" ... 2 more bytes"));
    }
}

/// A report also shows source text, which can hold such a character in a literal.
#[test]
fn no_part_of_a_report_has_control_characters() {
    let functions = "pub fn f(take t: Text) -> Int\n  requires t == \"\u{1b}[1m\"\n{\n  return 1;\n}\n";
    let bodies = [
        ("source-r012", "  print(f(copy(\"\u{9b}2J\")));"),
        ("source-r002", "  print(1 / (len(\"\u{1b}\") - 1));"),
        ("source-r003", "  let xs = [1, 2];\n  print(xs[len(\"\u{1b}\u{7f}\")]);"),
    ];
    for (name, body) in bodies {
        let err = report(name, &format!("{functions}{}", main_with(body)));
        assert!(!err.contains(|c: char| c.is_control() && c != '\n') && err.contains("\\u{"), "{err:?}");
    }
}

/// A result, and parameters of both modes, in reports of `ensures` and of the body.
#[test]
fn reports_with_texts_match() {
    let err = report(
        "report-result",
        &format!(
            "pub fn f(read a: Text, n: Int) -> Text\n  ensures result == a && len(result) > n\n{{\n  return to_text(n);\n}}\n{}",
            main_with("  print(f(\"7\", 7));")
        ),
    );
    assert!(err.starts_with("error R013: contract broken: result == a && len(result) > n\n") && err.contains("result = \"7\""), "{err}");
    let err = report(
        "report-body",
        &format!("fn f(read a: Text, n: Int) -> Int {{\n  return 10 / (len(a) - n);\n}}\n{}", main_with("  print(f(to_text(12), 2));")),
    );
    assert!(err.starts_with("error R"), "{err}");
}

/// The bug comes after the `take`, so the report must not read the text.
#[test]
fn a_report_reads_no_taken_text() {
    for (name, code, function) in [
        ("taken-r002", "R002", "fn f(take t: Text) -> Int {\n  return len(t) / (eat(take t) - 2);\n}\n"),
        ("taken-r003", "R003", "fn f(take t: Text) -> Int {\n  let xs = [1, 2, 3];\n  return xs[len(t) + eat(take t)];\n}\n"),
        ("taken-r012", "R012", "pub fn g(n: Int, m: Int) -> Int\n  requires n < m\n{\n  return n;\n}\nfn f(take t: Text) -> Int {\n  return g(len(t), eat(take t));\n}\n"),
    ] {
        let err = report(name, &format!("{TOOLS}{function}{}", main_with("  print(f(to_text(12)));")));
        assert!(err.starts_with(&format!("error {code}")) && !err.contains(" t = "), "{err}");
    }
}

/// Writes random functions that make, look at, copy and give away texts, without a
/// thought for the rules. `vars` are the texts in scope, and `loops` the open loops.
struct Writer {
    rng: Rng,
    vars: Vec<String>,
    names: usize,
    loops: usize,
}

impl Writer {
    fn name(&mut self) -> String {
        self.names += 1;
        format!("x{}", self.names)
    }

    /// One of the texts after the first `skip`. `b` and `a` are the first two.
    fn var(&mut self, skip: usize) -> String {
        self.vars[skip + self.rng.below((self.vars.len() - skip) as u64) as usize].clone()
    }

    /// An expression that makes or gives a text.
    fn owned(&mut self, depth: u32) -> String {
        match self.rng.below(if depth == 0 { 4 } else { 10 }) {
            0 => format!("to_text({})", self.int(0)),
            1 | 2 => format!("take {}", self.var(1)),
            3 => "\"ab\"".to_string(),
            4 => format!("copy({})", self.look(depth - 1)),
            5 | 6 => format!("same({})", self.owned(depth - 1)),
            7 => format!("risky({})?", self.int(depth - 1)),
            8 => format!("risky({}) catch {{\n E.Stop {{ at }} => {},\n}}", self.int(depth - 1), self.owned(depth - 1)),
            _ => format!("match {} {{\n 1 => {},\n _ => {},\n}}", self.int(depth - 1), self.owned(depth - 1), self.owned(depth - 1)),
        }
    }

    /// An expression for a position that only looks.
    fn look(&mut self, depth: u32) -> String {
        match self.rng.below(if depth == 0 { 4 } else { 6 }) {
            0..=2 => self.var(0),
            3 => "\"abc\"".to_string(),
            4 => format!("make_text({})", self.int(depth - 1)),
            _ => format!("same({})", self.owned(depth - 1)),
        }
    }

    fn int(&mut self, depth: u32) -> String {
        match self.rng.below(if depth == 0 { 3 } else { 8 }) {
            0 => "n".to_string(),
            1 => self.rng.below(5).to_string(),
            2 => format!("len({})", self.var(0)),
            3 => format!("len({})", self.look(depth - 1)),
            4 => format!("eat({})", self.owned(depth - 1)),
            5 => format!("both({}, {})", self.owned(depth - 1), self.owned(depth - 1)),
            6 => format!("mixed({}, {})", self.look(depth - 1), self.owned(depth - 1)),
            _ => format!("({} + {})", self.int(depth - 1), self.int(depth - 1)),
        }
    }

    fn cond(&mut self, depth: u32) -> String {
        match self.rng.below(if depth == 0 { 2 } else { 6 }) {
            0 => format!("{} > {}", self.int(depth), self.int(depth)),
            1 => format!("{} == {}", self.look(depth), self.look(depth)),
            2 => format!("!({})", self.cond(depth - 1)),
            3 => format!("({}) || ({})", self.cond(depth - 1), self.cond(depth - 1)),
            _ => format!("({}) && ({})", self.cond(depth - 1), self.cond(depth - 1)),
        }
    }

    fn block(&mut self, depth: u32) -> String {
        let scope = self.vars.len();
        let mut out = String::new();
        for _ in 0..1 + self.rng.below(4) {
            let (statement, goes_on) = self.statement(depth);
            out.push_str(&statement);
            if !goes_on {
                break;
            }
        }
        self.vars.truncate(scope);
        out
    }

    /// The statement, and whether code after it can run.
    fn statement(&mut self, depth: u32) -> (String, bool) {
        let kind = self.rng.below(if depth == 0 { 11 } else { 16 });
        let text = match kind {
            0 => format!("print({});\n", self.look(2)),
            1 => format!("print({});\n", self.int(2)),
            2..=4 => format!("{} = {};\n", self.var(2), self.owned(2)),
            5 | 6 => {
                let (value, name) = (self.owned(2), self.name());
                self.vars.push(name.clone());
                format!("var {name} = {value};\n")
            }
            7 => format!("same({});\n", self.owned(1)),
            8 if self.loops > 0 => return ("break;\n".to_string(), false),
            9 if self.loops > 0 => return ("continue;\n".to_string(), false),
            8 | 9 => format!("eat({});\n", self.owned(1)),
            10 if self.rng.below(2) == 0 => return (format!("return {};\n", self.int(2)), false),
            10 => return (format!("fail E.Stop {{ at: {} }};\n", self.int(1)), false),
            11 | 12 => format!("if {} {{\n{}}} else {{\n{}}}\n", self.cond(2), self.block(depth - 1), self.block(depth - 1)),
            13 => format!("match {} {{\n 1 => {{\n{}}}\n _ => {{\n{}}}\n}}\n", self.int(1), self.block(depth - 1), self.block(depth - 1)),
            _ => {
                let i = self.name();
                // It counts first, so that a `continue` cannot make the loop endless.
                let start = if kind == 14 {
                    format!("var {i} = 0;\nwhile {i} < 3 && ({}) {{\n{i} = {i} + 1;\n", self.cond(1))
                } else {
                    format!("for {i} in 0..{} % 4 {{\nprint({i});\n", self.int(1))
                };
                self.loops += 1;
                let body = self.block(depth - 1);
                self.loops -= 1;
                format!("{start}{body}}}\n")
            }
        };
        (text, true)
    }

    fn function(&mut self, name: &str) -> String {
        self.vars = vec!["b".to_string(), "a".to_string(), "c".to_string()];
        let ensures = if self.rng.below(3) == 0 { "  ensures result >= len(b) || len(to_text(result)) > 0\n" } else { "" };
        let body = self.block(3);
        format!("pub fn {name}(take a: Text, read b: Text, n: Int) -> Int\n  effects Console\n  errors E\n{ensures}{{\nvar c = risky(n % 4)?;\nprint(c);\n{body}return {};\n}}\n", self.int(1))
    }
}

/// The checker must refuse each function that breaks a rule, and what it accepts must
/// neither lose nor reuse memory. `VET_ROUNDS` makes the test run longer.
#[test]
fn random_functions_match() {
    const FUNCTIONS: usize = 120;
    let rounds: u64 = std::env::var("VET_ROUNDS").map_or(3, |n| n.parse().expect("a number"));
    let tools = format!("{TOOLS}fn mixed(read a: Text, take b: Text) -> Int {{\n  return len(a) + 10 * len(b);\n}}\n");
    for round in 0..rounds {
        let mut writer = Writer { rng: Rng::new(round), vars: vec![], names: 0, loops: 0 };
        let (mut code, mut calls) = (tools.clone(), String::new());
        let (mut accepted, mut written, mut kept) = (0, 0, 0);
        while accepted < FUNCTIONS {
            let name = format!("f{accepted}");
            let mut function = writer.function(&name);
            written += 1;
            assert!(written < 100 * FUNCTIONS, "only {accepted} of {written} functions are accepted");
            let is_accepted = |function: &str| {
                let ast = parse(&Source::new("t.vet", &format!("{tools}{function}"))).unwrap_or_else(|r| panic!("{r:?}\n{function}"));
                check_types(&ast).is_ok()
            };
            // Most functions take too often. One `take x` after another becomes
            // `copy(x)`, until the rules are kept. So the others stay in odd places.
            let body = function.find('{').expect("a body");
            while !is_accepted(&function) {
                let takes: Vec<usize> = function[body..].match_indices("take ").map(|(i, _)| body + i).collect();
                if takes.is_empty() {
                    break;
                }
                let at = takes[writer.rng.below(takes.len() as u64) as usize];
                let end = at + 5 + function[at + 5..].find(|c: char| !c.is_alphanumeric()).expect("text after the name");
                let copy = format!("copy({})", &function[at + 5..end]);
                function.replace_range(at..end, &copy);
            }
            if !is_accepted(&function) {
                continue;
            }
            accepted += 1;
            kept += function[body..].matches("take ").count();
            code.push_str(&function);
            for n in 0..5 {
                calls.push_str(&format!("  print({name}(to_text({n}), copy(\"abc\"), {n}) catch {{\n    E.Stop {{ at }} => -at,\n  }});\n"));
            }
        }
        println!("round {round}: {accepted} of {written} functions are accepted, with {kept} `take`");
        assert!(kept > FUNCTIONS / 4,"too few functions give a text away: {kept}");
        let (_, err) = assert_same(&format!("random-{round}"), &format!("{code}{}", main_with(&calls)));
        assert_eq!(err, "", "round {round}");
    }
}

/// Only a native program can get R008: the interpreter stops at its step limit.
#[test]
fn no_memory_is_r008() {
    let dir = folder("r008");
    let code = main_with("  let t = \"123456789\";\n  print(1);\n  print(copy(t));\n  print(2);");
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let _core = Core::take();
    let out = vet_command(&dir, &["run", "t.vet"])
        .env("VET_CFLAGS", format!("{} -DVET_LIMIT=8", flags()))
        .output()
        .expect("vet runs");
    assert_eq!((text(&out.stdout).as_str(), out.status.code()), ("1\n", Some(101)));
    let want = "error R008: the program needs more memory than it can get\n  at        t.main, line 6: copy(t)\n";
    assert!(text(&out.stderr).starts_with(want), "{}", text(&out.stderr));
}
