// Tests for three small parts that make programs shorter, from the parser to native code:
// `|` in the patterns of a `match` or `catch`, `fail` as the value of a case, and `const`.
//
// Uses `tests/common`, whose `assert_same` compares the interpreter with native code and
// finds memory that is not freed. Each part has the programs that run, then the wrong
// programs with their fixes. A fix that is code is followed: `fixed` puts it into the
// program and expects no report. `tests/ownership.rs` has the random programs.

mod common;

use common::*;
use vet::format::format;
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::types::check_types;

/// The reports of the parser or, without one, of the checks behind it.
fn reports(code: &str) -> Vec<Report> {
    parse(&Source::new("t.vet", code)).and_then(|ast| check_types(&ast).map(|_| vec![])).unwrap_or_else(|r| r)
}

/// The only report: its code, the source at its place, the message and the fix.
fn wrong(code: &str) -> (&'static str, String, String, String) {
    let r = reports(code);
    assert_eq!(r.len(), 1, "{code}\n{r:#?}");
    let at = code[r[0].at.start as usize..r[0].at.end as usize].to_string();
    (r[0].code, at, r[0].message.clone(), r[0].fix.clone().unwrap_or_default())
}

/// Expects one report whose fix is "write `new`", and that `new` for the text at the
/// place is right.
fn fixed(code: &str, new: &str) -> String {
    let r = reports(code);
    assert_eq!(r.len(), 1, "{code}\n{r:#?}");
    let fix = r[0].fix.clone().unwrap_or_default();
    assert!(fix.starts_with(&format!("write `{new}`")), "{code}\n{fix}");
    let after = format!("{}{new}{}", &code[..r[0].at.start as usize], &code[r[0].at.end as usize..]);
    assert_eq!(reports(&after), [], "{after}");
    after
}

fn formatted(code: &str) -> String {
    format(&parse(&Source::new("t.vet", code)).expect("it parses"))
}

/// The output of `vet check` and its exit code.
fn checked(name: &str, code: &str, more: &[&str]) -> (String, i32) {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let o = vet(&dir, &[&["check", "t.vet"], more].concat());
    assert_eq!(text(&o.stderr), "", "{code}");
    (text(&o.stdout), o.status.code().expect("no signal"))
}

// ---------------------------------------------------------------- `|` in a pattern

const KINDS: &str = "enum Kind {\n  Int,\n  Float,\n  Name { text: Text },\n  Word { text: Text },\n  End,\n}\n";

#[test]
fn several_patterns_of_each_kind() {
    let code = KINDS.to_string()
        + "error Low {
  A { text: Text },
  B,
}
error High {
  C { text: Text },
  D { n: Int },
}
fn number(read k: Kind) -> Bool {
  return match k {
    Kind.Int | Kind.Float => true,
    Kind.Name | Kind.Word | Kind.End => false,
  };
}
fn sign(c: Int) -> Int {
  match c {
    '.' | '[' => {
      return 1;
    }
    -1 | 0 | 9223372036854775807 => {
      return 2;
    }
    _ => {
      return 3;
    }
  }
}
fn flag(b: Bool) -> Int {
  return match b {
    true | false => 7,
  };
}
fn word(read t: Text) -> Int {
  return match t {
    \"a\" | \"bc\" => 1,
    \"\" => 2,
    \"d\" | \"ef\" => 3,
    _ => 4,
  };
}
fn risky(n: Int) -> Int
  errors Low, High
{
  if n == 0 {
    fail Low.A { text: to_text(n) };
  } else if n == 1 {
    fail Low.B;
  } else if n == 2 {
    fail High.C { text: to_text(n) };
  } else if n == 3 {
    fail High.D { n: n };
  }
  return n;
}
fn tame(n: Int) -> Int {
  return risky(n) catch {
    Low.A | High.C | High.D => 100,
    Low.B => 200,
  };
}
"
        + &main_with(
            "  let kinds = [Kind.Int, Kind.Float, Kind.Name { text: to_text(1) }, Kind.Word { text: to_text(2) }, Kind.End];
  for i in 0..len(kinds) {
    print(to_text(number(kinds[i])));
  }
  let results = [sign('.'), sign('['), sign(-1), sign(0), sign(9223372036854775807), sign(5), flag(true), flag(false), word(\"a\"), word(\"bc\"), word(\"\"), word(\"d\"), word(\"ef\"), word(\"x\")];
  var digits = \"\";
  for i in 0..len(results) {
    append(edit digits, to_text(results[i]));
  }
  print(digits);
  for i in 0..5 {
    print(to_text(tame(i)));
  }",
        );
    let (out, err) = assert_same("small_or_each_kind", &code);
    assert_eq!(err, "");
    assert_eq!(out, "true\ntrue\nfalse\nfalse\nfalse\n11222377112334\n100\n200\n100\n100\n4\n");
}

/// The fields of the value have no name, but someone must free them.
#[test]
fn a_taken_value_is_freed_in_a_case_with_several_patterns() {
    let code = KINDS.to_string()
        + "fn make(n: Int) -> Kind {
  return match n {
    0 => Kind.Name { text: to_text(n) },
    1 => Kind.Word { text: to_text(n) },
    _ => Kind.End,
  };
}
fn eat(take k: Kind, take t: Text) -> Text {
  match take k {
    Kind.Name | Kind.Word => {
      return t;
    }
    _ => {
      print_nothing(t);
    }
  }
  return match make(1) {
    Kind.Int | Kind.Word => to_text(5),
    Kind.Name { text } => take text,
    Kind.Float | Kind.End => \"none\",
  };
}
fn print_nothing(read t: Text) {
}
"
        + &main_with("  for i in 0..3 {\n    print(eat(make(i), to_text(i + 10)));\n  }");
    assert_eq!(assert_same("small_or_owned", &code), ("10\n11\n5\n".to_string(), String::new()));
}

#[test]
fn missing_and_repeated_cases_are_found_on_each_side() {
    let f = |cases: &str| format!("{KINDS}fn f(read k: Kind, n: Int, b: Bool) -> Int {{\n  return {cases};\n}}\n");
    let (code, _, message, _) = wrong(&f("match k { Kind.Int | Kind.Float => 1, Kind.Name | Kind.End => 2 }"));
    assert_eq!((code, message.contains("Kind.Word")), ("C004", true), "{message}");
    let (code, _, message, _) = wrong(&f("match b { true | true => 1, _ => 2 }"));
    assert_eq!((code, message.as_str()), ("C010", "the case `true` appears twice"));
    for (cases, twice) in [("1 | 1 => 1, _ => 2", "1"), ("1 | 2 => 1, 3 | 2 => 2, _ => 3", "2"), ("1 => 1, 2 | 1 => 2, _ => 3", "1")] {
        let (code, at, message, _) = wrong(&f(&format!("match n {{ {cases} }}")));
        assert_eq!((code, at.as_str(), message), ("C010", twice, format!("the case `{twice}` appears twice")), "{cases}");
    }
    let (code, _, message, _) = wrong(&f("match k { Kind.Int | Kind.Int => 1, _ => 2 }"));
    assert_eq!((code, message.as_str()), ("C010", "the case `Kind.Int` appears twice"));
    assert_eq!(wrong(&f("match n { _ => 1, 2 | 3 => 2 }")).0, "C010");
    assert_eq!(wrong(&f("match b { true | 1 => 1, _ => 2 }")).0, "C003");
}

#[test]
fn several_patterns_bind_no_names() {
    let f = |cases: &str| format!("{KINDS}fn f(take k: Kind, n: Int) -> Int {{\n  return match {cases};\n}}\n");
    let cases = |first: &str| f(&format!("k {{ {first} => 1, _ => 2 }}"));
    // Without the names the case would not work, so the fix is in words.
    let stmt = "match k { Kind.Name { text } | Kind.Word { text } => { if n > 0 { print(1); } print(text); } _ => { } }";
    for used in [f("k { Kind.Name { text } | Kind.Word { text } => len(text), _ => 2 }"), format!("{KINDS}fn f(take k: Kind, n: Int) {{ {stmt} }}\n")] {
        let (code, _, message, fix) = wrong(&used);
        assert_eq!((code, message.as_str(), fix.as_str()), ("C001", "a case with `|` gives no names", "write one case for each pattern"), "{used}");
    }
    // The name in the next case is another one.
    fixed(&f("k { Kind.Name { text } | Kind.Int => g(1, 2), Kind.Word { text } => len(text), _ => 2 }").replace("g(1, 2)", "3 % 2"), "Kind.Name | Kind.Int");
    fixed(&cases("Kind.Name { text } | Kind.Word { text }"), "Kind.Name | Kind.Word");
    fixed(&cases("Kind.Int | Kind.Name { text: t }"), "Kind.Int | Kind.Name");
    // `_` covers the others.
    fixed(&f("n { 0 => 1, 1 | _ => 2 }"), "_");
    fixed(&f("n { 0 => 1, _ | 1 | 2 => 2 }"), "_");
}

#[test]
fn several_patterns_of_other_languages_have_a_fix() {
    let f = |first: &str| format!("{KINDS}fn f(read k: Kind, n: Int) -> Int {{\n  return match k {{ {first} => 1, _ => 2 }};\n}}\n");
    for between in [", ", " || ", " or "] {
        fixed(&f(&format!("Kind.Int{between}Kind.Float{between}Kind.End")), "Kind.Int | Kind.Float | Kind.End");
    }
    // A name does not fit, so the fix has no code.
    let (code, at, message, fix) = wrong(&f("Kind.Name { text }, Kind.Word { text }"));
    assert_eq!((code, at.as_str(), message.as_str()), ("C001", ",", "the patterns of one case have a `|` between them"));
    assert_eq!(fix, "write a case for each pattern");
    // Swift, Java and C.
    let stmt = |case: &str| format!("fn f(n: Int) {{\n  match n {{\n    {case} {{\n    }}\n    _ => {{\n    }}\n  }}\n}}\n");
    for (case, new) in [("case 1, 2:", "1 | 2 =>"), ("case 1 | 2 =>", "1 | 2 =>"), ("case 1:", "1 =>"), ("case 1 ->", "1 =>")] {
        fixed(&stmt(case), new);
    }
    fixed(&stmt("1 =>").replace("_ =>", "default:"), "_ =>");
    assert_eq!(wrong(&stmt("case x > 1:")).0, "C001");
}

/// The lexer accepts a `|`, so the parser says that it is no operator.
#[test]
fn one_bar_is_no_operator() {
    let or = "for two conditions write `||`; Vet has no operators on bits";
    for line in ["if a | b { }", "let c = a | b;", "g(a | b);", "g(match a { true => a | b, false => b });", "let c = a == b | b;"] {
        let (code, at, message, fix) = wrong(&format!("fn f(a: Bool, b: Bool) {{ {line} }}\nfn g(a: Bool) {{ }}\n"));
        assert_eq!((code, at.as_str(), message.as_str(), fix.as_str()), ("C001", "|", "unexpected character `|`", or), "{line}");
    }
}

#[test]
fn several_patterns_have_one_layout() {
    let code = "fn f(n: Int) -> Int {\n  return match n {\n    1|2   | 'a' => 1,\n    _ => 2,\n  };\n}\n";
    assert_eq!(formatted(code), code.replace("1|2   | 'a'", "1 | 2 | 'a'"));
    // A pattern stays on one line, and a comment inside moves out as in other patterns.
    let long = "fn f(n: Int) -> Int {\n  return match n {\n    1 // one\n    | 2 => 1,\n    _ => 2,\n  };\n}\n";
    let once = formatted(long);
    assert!(once.contains("// one") && once.contains("1 | 2 =>"), "{once}");
    assert_eq!(formatted(&once), once);
}

/// A number of a pattern is a source for inputs also behind a `|`.
#[test]
fn inputs_come_from_each_side() {
    let code = "fn f(n: Int, read t: Text) -> Int {
  let a = match n {
    12345 | 67890 => n - n,
    _ => 1,
  };
  let b = match t {
    \"left\" | \"quite right\" => 0,
    _ => 1,
  };
  return 1 / (a + b);
}
";
    let (out, exit) = checked("small_or_inputs", code, &["--json"]);
    assert!(exit == 1 && out.contains("R002"), "{out}");
    let code = "fn f(n: Int) -> Int {\n  match n {\n    7654321 | 9876543 => {\n      return 1 / (n - n);\n    }\n    _ => {\n    }\n  }\n  return 0;\n}\nfn g(read t: Text) -> Int {\n  match t {\n    \"left\" | \"quite right\" => {\n      return 1 / (len(t) - len(t));\n    }\n    _ => {\n    }\n  }\n  return 0;\n}\n";
    let (out, _) = checked("small_or_inputs_2", code, &["--json"]);
    assert_eq!(out.matches("R002").count(), 2, "{out}");
}

// ---------------------------------------------------------------- `fail` in a case

const ERRORS: &str = "error Bad {
  Empty,
  Word { text: Text },
}
error Outer {
  Wrapped { text: Text, n: Int },
}
fn found(n: Int) -> Option<Text> {
  if n == 0 {
    return Option.None;
  }
  return Option.Some { value: to_text(n) };
}
fn risky(n: Int) -> Text
  errors Bad
{
  return match found(n) {
    Option.None => fail Bad.Empty,
    Option.Some { value } => match value {
      \"1\" => fail Bad.Word { text: take value },
      _ => take value,
    },
  };
}
";

/// The temporaries of the expression around the case, the names of patterns, the caught
/// error and the variables all end on this way out.
#[test]
fn a_failing_case_frees_what_is_alive() {
    let code = ERRORS.to_string()
        + "fn joined(take a: Text, take b: Text, take rest: List<Text>) -> Text {
  var all = take a;
  append(edit all, b);
  for r in rest {
    append(edit all, r);
  }
  return all;
}
fn deep(n: Int, take held: Text) -> Text
  errors Bad, Outer
{
  var local = to_text(n + 100);
  local = joined(to_text(7), risky(n) catch {
    Bad.Empty => fail Outer.Wrapped { text: take held, n: n },
    Bad.Word { text } => match found(n - 1) {
      Option.Some => to_text(n),
      Option.None => fail Outer.Wrapped { text: take text, n: -1 },
    },
  }, list [to_text(8), match n {
    2 | 3 => fail Bad.Word { text: to_text(n) },
    _ => take local,
  }]);
  return local;
}
fn shown(n: Int) -> Text {
  return deep(n, to_text(50)) catch {
    Outer.Wrapped { text, n: m } => joined(take text, to_text(m), list []),
    Bad.Word { text } => take text,
    Bad.Empty => \"empty\",
  };
}
"
        + &main_with("  for i in 0..6 {\n    print(shown(i));\n  }");
    let (out, err) = assert_same("small_fail_frees", &code);
    assert_eq!((out.as_str(), err.as_str()), ("500\n1-1\n2\n3\n748104\n758105\n", ""));
}

/// `old(..)` holds a value until the function ends, also on this way out.
#[test]
fn a_failing_case_in_other_functions() {
    let code = ERRORS.to_string()
        + "fn unwrap<T>(take o: Option<T>) -> T
  errors Bad
{
  return match take o {
    Option.None => fail Bad.Empty,
    Option.Some { value } => take value,
  };
}
fn grow(edit t: Text, n: Int)
  errors Bad
  ensures len(t) >= len(old(copy(t)))
  example grow(edit \"a\", 3) fails Bad.Empty
{
  for i in 0..n {
    append(edit t, match i == 2 {
      true => fail Bad.Empty,
      false => to_text(i),
    });
  }
}
"
        + &main_with(
            "  var t = to_text(5);
  grow(edit t, 2) catch { Bad.Empty | Bad.Word => print(\"no\") };
  print(t);
  grow(edit t, 9) catch { Bad.Empty | Bad.Word => print(\"yes\") };
  print(t);
  print(unwrap(found(4)) catch { _ => \"none\" });
  print(unwrap(found(0)) catch { _ => \"none\" });
  print(to_text(unwrap(Option.Some { value: 2.5 }) catch { _ => 0.0 }));",
        );
    let (out, err) = assert_same("small_fail_other", &code);
    assert_eq!((out.as_str(), err.as_str()), ("501\nyes\n50101\n4\nnone\n2.5\n", ""));
    let (out, exit) = checked("small_fail_other_check", &code, &[]);
    assert_eq!(exit, 0, "{out}");
}

#[test]
fn a_catch_can_only_fail() {
    let code = ERRORS.to_string()
        + "fn other(n: Int) -> Text
  errors Outer
{
  return risky(n) catch {
    Bad.Empty => fail Outer.Wrapped { text: \"\", n: n },
    Bad.Word { text } => fail Outer.Wrapped { text: take text, n: n },
  };
}
"
        + &main_with("  for i in 0..3 {\n    print(other(i) catch { Outer.Wrapped { text } => take text });\n  }");
    assert_eq!(assert_same("small_fail_catch", &code), ("\n1\n2\n".to_string(), String::new()));
}

#[test]
fn the_type_comes_from_the_other_cases() {
    let f = |cases: &str| format!("error E {{\n  A,\n}}\nfn f(n: Int) -> Int\n  errors E\n{{\n  let x = match n {{ {cases} }};\n  return x;\n}}\n");
    for cases in ["1 => fail E.A, _ => 2", "1 => 2, _ => fail E.A", "1 => fail E.A, 2 => fail E.A, 3 => 5, _ => fail E.A"] {
        assert_eq!(reports(&f(cases)), [], "{cases}");
    }
    let (code, at, _, _) = wrong(&f("1 => fail E.A, 2 => 1, _ => \"a\""));
    assert_eq!((code, at.as_str()), ("C003", "\"a\""));
    let (code, _, message, fix) = wrong(&f("1 => fail E.A, _ => fail E.A"));
    assert_eq!((code, message.as_str()), ("C003", "each case of this `match` fails, so it gives no value"));
    assert_eq!(fix, "write the `match` as a statement, with a block for each case");
}

/// All rules for a `fail` stay.
#[test]
fn a_failing_case_has_the_rules_of_fail() {
    let f = |head: &str, value: &str| format!("error E {{\n  A {{ t: Text }},\n}}\nfn f(n: Int, edit t: Text) -> Int{head}{{\n  let x = {value};\n  return x;\n}}\nfn eat(take t: Text, n: Int) -> Int {{\n  return n + len(t);\n}}\n");
    let bad = "match n { 1 => fail E.A { t: \"\" }, _ => 2 }";
    let (code, _, _, fix) = wrong(&f(" ", bad));
    assert_eq!((code, fix.contains("errors E")), ("C005", true), "{fix}");
    let e = "\n  errors E\n";
    assert_eq!(reports(&f(e, bad)), []);
    // The caller gets `t` back.
    assert_eq!(wrong(&f(e, "match n { 1 => fail E.A { t: take t }, _ => 2 }")).0, "C017");
    let (code, _, message, _) = wrong(&f(e, "eat(take t, match n { 1 => fail E.A { t: \"\" }, _ => 2 })"));
    assert_eq!((code, message.as_str()), ("C017", "`t` has no value at this `fail`"));
    assert_eq!(wrong(&f(e, "match n { 1 => fail E.A { t: t }, _ => 2 }")).0, "C016");
    let (code, _, message, _) = wrong(&f(e, "match n { 1 => fail 5, _ => 2 }"));
    assert_eq!((code, message.as_str()), ("C003", "`fail` needs an error, found `Int`"));
    // A variable that only the failing case takes has its value after the `match`.
    let after = "fn g(take t: Text, n: Int) -> Text\n  errors E\n{\n  let x = match n {\n    1 => fail E.A { t: take t },\n    _ => 2,\n  };\n  return t;\n}\n";
    assert_eq!(reports(&(f(e, bad) + after)), []);
}

#[test]
fn contracts_and_examples_cannot_fail() {
    for (clause, name) in [("requires match n { 1 => fail E.A, _ => true }", "contract"), ("ensures match n { 1 => fail E.A, _ => true }", "contract"), ("example match 1 { 1 => fail E.A, _ => true }", "example")] {
        let (code, _, message, fix) = wrong(&format!("error E {{\n  A,\n}}\nfn f(n: Int) -> Int\n  errors E\n  {clause}\n{{\n  if n == 3 {{\n    fail E.A;\n  }}\n  return n;\n}}\n"));
        let article = if name == "example" { "an" } else { "a" };
        assert_eq!((code, message, fix.as_str()), ("C012", format!("{article} {name} cannot fail"), "write a value"), "{clause}");
    }
}

#[test]
fn fail_has_no_other_place_in_an_expression() {
    let f = |body: &str| format!("error E {{\n  A,\n}}\nfn f(n: Int) -> Int\n  errors E\n{{\n  {body}\n}}\n");
    for body in ["return fail E.A;", "let x = 1 + fail E.A;", "return match n { 1 => 1 + fail E.A, _ => 2 };", "return match n { 1 => (fail E.A), _ => 2 };"] {
        let (code, at, message, _) = wrong(&f(body));
        assert_eq!((code, at.as_str(), message.as_str()), ("C001", "fail", "`fail` stands only at the start of a statement or a case"), "{body}");
    }
    for block in ["{ fail E.A; }", "{ fail E.A }"] {
        fixed(&f(&format!("return match n {{ 1 => {block}, _ => 2 }};")), "fail E.A");
    }
    fixed(&f("return match n { 1 => { n + 1 }, 3 => fail E.A, _ => 2 };"), "n + 1");
    // Two statements have no short form.
    assert_eq!(wrong(&f("return match n { 1 => { print(\"\"); fail E.A; }, _ => 2 };")).3, "");
    for word in ["return 1", "break", "continue"] {
        let (code, _, message, fix) = wrong(&f(&format!("return match n {{ 1 => {word}, _ => 2 }};")));
        let first = word.split(' ').next().expect("a word");
        assert_eq!((code, message), ("C001", format!("`{first}` cannot be the value of a case")));
        assert_eq!(fix, format!("give a value here, and write the `{first}` in an `if` or a `match` statement"));
    }
}

#[test]
fn throw_and_panic_have_a_fix() {
    let f = |body: &str| format!("error E {{\n  A,\n}}\nfn f(n: Int) -> Int\n  errors E\n{{\n  {body}\n}}\n");
    for word in ["throw", "raise"] {
        fixed(&f(&format!("return match n {{ 1 => {word} E.A, _ => 2 }};")), "fail");
        fixed(&f(&format!("{word} E.A;")), "fail");
    }
    let (code, _, message, fix) = wrong(&f("return match n { 1 => panic(\"no\"), 3 => fail E.A, _ => 2 };"));
    assert_eq!((code, message.as_str()), ("C002", "unknown function `panic`"));
    assert_eq!(fix, "write `fail` with an error that the caller handles, or `requires` if the caller has the bug");
}

// ---------------------------------------------------------------- `const`

/// Everything means the same as with the value at that place.
#[test]
fn constants_run() {
    let code = "const AREA = WIDTH * HEIGHT + 1;
const WIDTH = 6;
const HEIGHT = -WIDTH / 4 + 'a' - 91;
const LOWEST = -9223372036854775808;
const RATIO = -1.5 * 2.0;
const IS_ON = true;
const QUOTE = '\"';
const HELLO = \"hello\";
const SAME = HELLO;
const N = 3;
struct Pair {
  text: Text,
  board: [Int; N],
}
fn kind(n: Int, read t: Text) -> Int {
  let a = match n {
    WIDTH | HEIGHT => 1,
    LOWEST => 2,
    _ => 3,
  };
  let b = match t {
    HELLO | \"x\" => 10,
    _ => 20,
  };
  let c = match n == N {
    IS_ON => 100,
    false => 200,
  };
  return a + b + c;
}
fn both(take a: Text, read b: Text) -> Text {
  var t = take a;
  append(edit t, b);
  return t;
}
fn limited(n: Int) -> Int
  requires n < AREA
  ensures result != LOWEST
  example limited(AREA - 1) == AREA
{
  return n + 1;
}
"
    .to_string()
        + &main_with(
            "  print(to_text(AREA));
  print(to_text(LOWEST));
  print(to_text(1.0 - RATIO));
  print(both(HELLO, SAME));
  print(HELLO);
  let p = Pair { text: SAME, board: [N; N] };
  let grid = [[0; WIDTH]; N];
  print(to_text(len(grid) * len(grid[0]) + p.board[N - 1]));
  if IS_ON && byte_at(\"\\\"\", 0) == QUOTE && p.text == HELLO {
    print(to_text(kind(6, HELLO) + kind(LOWEST, \"\") + kind(N, \"x\")));
  }
  var t = HELLO;
  append(edit t, HELLO[1..N]);
  print(t);
  for i in 0..N {
    write(to_text(limited(i)));
  }
  print(copy(HELLO));",
        );
    let (out, err) = assert_same("small_const_run", &code);
    assert_eq!(err, "");
    assert_eq!(out, "31\n-9223372036854775808\n4.0\nhellohello\nhello\n21\n546\nhelloel\n123hello\n");
    let (out, exit) = checked("small_const_check", &code, &[]);
    assert_eq!(exit, 0, "{out}");
}

#[test]
fn a_wrong_constant_has_one_report() {
    let f = |value: &str| format!("const LIMIT = {value};\nstruct P {{\n  x: Int,\n}}\nfn f() -> Int {{\n  return 1;\n}}\nfn main() {{\n}}\nconst OTHER = 2;\n");
    let of = "a constant is a number, a character, a text, `true` or `false`, or arithmetic with them and other constants";
    for (value, at) in [("f()", "f()"), ("P { x: 1 }", "P { x: 1 }"), ("[1, 2]", "[1, 2]"), ("list [1]", "list [1]"), ("1 + f()", "f()"), ("1 < 2", "1 < 2"), ("!true", "!true"), ("Option.None", "Option.None"), ("\"a\"[0..1]", "\"a\"[0..1]")] {
        let (code, place, message, fix) = wrong(&f(value));
        assert_eq!((code, place.as_str(), message.as_str(), fix.as_str()), ("C001", at, of, "write a function that returns the value"), "{value}");
    }
    for (value, at, message) in [
        ("9223372036854775807 + 1", "9223372036854775807 + 1", "overflow: this does not fit in an `Int`"),
        // As in a running program.
        ("-9223372036854775808 % -1", "-9223372036854775808 % -1", "overflow: this does not fit in an `Int`"),
        ("-9223372036854775808 / -1", "-9223372036854775808 / -1", "overflow: this does not fit in an `Int`"),
        ("-(-9223372036854775808)","-(-9223372036854775808)", "overflow: this does not fit in an `Int`"),
        ("OTHER * (4611686018427387904)", "OTHER * (4611686018427387904)", "overflow: this does not fit in an `Int`"),
        ("1 + 2 / (OTHER - 2)", "2 / (OTHER - 2)", "division by zero"),
        ("5 % 0", "5 % 0", "division by zero"),
        ("1.0 / 0.0", "1.0 / 0.0", "a constant must be a finite number"),
        ("9223372036854775808", "9223372036854775808", "`9223372036854775808` does not fit an `Int`, which goes from -9223372036854775808 to 9223372036854775807"),
        ("1 + 2.0", "1 + 2.0", "`+` needs two numbers of the same type, found `Int` and `Float`"),
        ("\"a\" + \"b\"", "\"a\" + \"b\"", "`+` needs two numbers of the same type, found `Text` and `Text`"),
        ("-true", "-true", "`-` needs a number, found `Bool`"),
    ] {
        let (code, place, text, _) = wrong(&f(value));
        assert_eq!((code, place.as_str(), text.as_str()), ("C003", at, message), "{value}");
    }
    let (code, at, message, fix) = wrong(&f("OTHR + 1"));
    assert_eq!((code, at.as_str(), message.as_str(), fix.as_str()), ("C002", "OTHR", "unknown constant `OTHR`", "did you mean `OTHER`?"));
    // At the use that closes the circle.
    for (value, at) in [("LIMIT + 1", "LIMIT"), ("AAA", "LIMIT")] {
        let (code, place, message, _) = wrong(&(f(value) + "const AAA = BBB - 1;\nconst BBB = LIMIT;\n"));
        assert_eq!((code, place.as_str(), message), ("C013", at, "the constant `LIMIT` needs its own value".to_string()), "{value}");
    }
}

/// Each constant needs the next one, so the calculation goes as deep as the file is long.
#[test]
fn a_long_chain_of_constants_ends() {
    let mut code: String = (0..200_000).map(|i| format!("const A{i} = A{} + 1;\n", i + 1)).collect();
    code += "const A200000 = 0;\nfn f(n: Int) -> Int\n  example f(1) == 200001\n{\n  return n % 5 + A0;\n}\n";
    let (out, exit) = checked("small_const_chain", &code, &[]);
    assert_eq!(exit, 0, "{out}");
}

/// Capital letters, so nothing can take a constant for a variable or a function, and one
/// name for one thing, so nothing can take it for a type.
#[test]
fn the_name_of_a_constant() {
    let rest = "fn f() -> Int {\n  return 1;\n}\n";
    for (name, new) in [("limit", "LIMIT"), ("maxSize", "MAX_SIZE"), ("Limit", "LIMIT"), ("max_size", "MAX_SIZE"), ("kMaxSize2", "K_MAX_SIZE2"), ("parseURL", "PARSE_URL")] {
        fixed(&format!("const {name} = 1;\n{rest}"), new);
    }
    let twice = |code: &str| {
        let (code, _, message, _) = wrong(code);
        assert_eq!(code, "C010", "{message}");
    };
    twice(&format!("const LIMIT = 1;\nconst LIMIT = 2;\n{rest}"));
    twice(&format!("const URL = 1;\nstruct URL {{\n  x: Int,\n}}\n{rest}"));
    twice(&format!("{rest}const LIMIT = 1;\nfn g(LIMIT: Int) -> Int {{\n  return LIMIT;\n}}\n"));
    twice(&format!("{rest}const LIMIT = 1;\nfn g() -> Int {{\n  let LIMIT = 2;\n  return LIMIT;\n}}\n"));
    twice(&format!("{rest}const T = 1;\nfn g<T>(take x: T) -> T {{\n  return x;\n}}\n"));
    twice(&format!("{rest}const N = 1;\nstruct S {{\n  N: Int,\n}}\nfn g(s: S) -> Int {{\n  return match s.N {{ N => s.N, _ => 2 }};\n}}\nenum E {{\n  A {{ N: Int }},\n}}\nfn h(e: E) -> Int {{\n  return match e {{ E.A {{ N }} => 1 }};\n}}\n"));
}

/// A name in a pattern is always a constant, and never a new variable.
#[test]
fn constants_in_patterns() {
    let f = |cases: &str| format!("const LIMIT = 100;\nconst NAME = \"a\";\nconst HALF = 0.5;\nfn f(n: Int) -> Int {{\n  return match n {{ {cases} }};\n}}\n");
    assert_eq!(reports(&f("LIMIT => 1, _ => 2")), []);
    let (code, at, message, _) = wrong(&f("100 => 1, LIMIT => 3, _ => 2"));
    assert_eq!((code, at.as_str(), message.as_str()), ("C010", "LIMIT", "the case `LIMIT`, which is `100`, appears twice"));
    assert_eq!(wrong(&f("NAME => 1, _ => 2")).0, "C003");
    let (code, at, message, _) = wrong(&f("HALF => 1, _ => 2"));
    assert_eq!((code, at.as_str(), message.as_str()), ("C003", "HALF", "a pattern cannot be a `Float`"));
    let (code, at, _, fix) = wrong(&f("LIMTI => 1, _ => 2"));
    assert_eq!((code, at.as_str(), fix.as_str()), ("C002", "LIMTI", "did you mean `LIMIT`?"));
    // In a field a name is always new, so a constant there would look like a comparison.
    let field = "const LIMIT = 100;\nfn g(o: Option<Int>) -> Int {\n  return match o { Option.Some { value: LIMIT } => 1, _ => 2 };\n}\n";
    let (code, at, _, fix) = wrong(field);
    assert_eq!((code, at.as_str(), fix.as_str()), ("C001", "LIMIT", "write `value`, and use a second `match` on `value` inside the case"));
    // A small name binds nothing and is no constant.
    let (code, at, _, _) = wrong(&f("limit => 1, _ => 2"));
    assert_eq!((code, at.as_str()), ("C001", "=>"));
}

#[test]
fn constants_as_lengths() {
    let f = |value: &str, len: &str| format!("const SIZE = {value};\nfn f(xs: [Int; {len}]) -> Int {{\n  return xs[0];\n}}\nfn g() -> Int {{\n  return f([0; {len}]);\n}}\n");
    assert_eq!(reports(&f("2 * 2", "SIZE")), []);
    for (value, message) in [("0", "an array needs at least one element"), ("-1", "an array needs at least one element"), ("1.5", "the length of an array is an `Int`, and `SIZE` is a `Float`")] {
        let r = reports(&f(value, "SIZE"));
        assert!(r.iter().all(|r| r.message == message) && r.len() == 2, "{r:#?}");
    }
    assert!(reports(&f("4", "SIZ")).iter().all(|r| r.code == "C002" && r.fix.as_deref() == Some("did you mean `SIZE`?")));
    let (code, _, _, fix) = wrong("fn f(v: [Int; N]) {\n}\n");
    assert_eq!((code, fix.as_str()), ("C002", "declare `const N = ..;`, or use a `List` for any length"));
    let r = reports(&f("4", "size"));
    assert_eq!((r[0].code, r[0].message.as_str(), r[0].fix.as_deref()), ("C001", "the length of an array is a number", Some("write `List<Int>` for any length")));
    let r = reports(&f("4", "SIZE + 1"));
    assert_eq!((r[0].code, r[0].fix.as_deref()), ("C001", Some("declare a `const` with this value, and write its name")));
}

#[test]
fn a_constant_cannot_change() {
    let f = |body: &str| format!("const LIMIT = 1;\nconst NAME = \"a\";\nfn f() {{\n  {body}\n}}\nfn more(edit t: Text) {{\n  append(edit t, \"b\");\n}}\nfn eat(take t: Text) {{\n}}\n");
    for body in ["LIMIT = 2;", "more(edit NAME);"] {
        let (code, at, message, fix) = wrong(&f(body));
        assert_eq!((code, message, fix.as_str()), ("C009", format!("`{at}` is a constant, so it cannot change"), "store it in a `var` first"), "{body}");
    }
    fixed(&f("eat(take NAME);"), "NAME");
    let (code, _, message, fix) = wrong(&f("eat(NAME());"));
    assert_eq!((code, message.as_str(), fix.as_str()), ("C003", "`NAME` is not a function", "write `NAME`"));
    let (code, _, _, fix) = wrong(&f("eat(NAEM);"));
    assert_eq!((code, fix.as_str()), ("C002", "did you mean `NAME`?"));
}

#[test]
fn constants_of_other_languages_have_a_fix() {
    let rest = "fn f() -> Int {\n  return LIMIT;\n}\n";
    for wrong in [
        "const LIMIT: Int", "static LIMIT: Int", "const int LIMIT", "static const int LIMIT", "final int LIMIT", "let LIMIT", "var LIMIT", "let limit", "static LIMIT",
        "constexpr int limit", "const limit: Int",
        // Go has the type behind the name.
        "const Limit int", "const LIMIT int64", "var limit int", "const Limit uint8",
    ] {
        fixed(&format!("{wrong} = 1;\n{rest}"), "const LIMIT");
    }
    // The other files still see it.
    for wrong in ["pub const LIMIT: Int", "pub const limit: usize", "public static final int LIMIT", "export const LIMIT: Int", "export let limit"] {
        fixed(&format!("{wrong} = 1;\n{rest}"), "pub const LIMIT");
    }
    assert_eq!(reports(&format!("pub const LIMIT = 1;\n{rest}")), []);
    fixed("const Name string = \"x\";\nfn f(read t: Text) -> Bool {\n  return t == NAME;\n}\n", "const NAME");
    fixed(&format!("const int = 1;\n{}", rest.replace("LIMIT", "INT")), "INT");
    let (code, at, message, _) = wrong("const SIZES: [Int; 2] = [1, 2];\n");
    assert_eq!((code, at.as_str(), message.starts_with("a constant is a number, a character, a text")), ("C001", "const SIZES: [Int; 2]", true));
    let (code, at, _, fix) = wrong("const SIZES: List<Int> = list [1];\n");
    assert_eq!((code, at.as_str(), fix.as_str()), ("C001", "const SIZES: List<Int>", "write a function that returns the value"));
    for ty in ["&str", "&'static str", "string"] {
        fixed(&format!("const NAME: {ty} = \"x\";\nfn f() -> Int {{\n  return 1;\n}}\n"), "const NAME");
    }
    let (_, _, message, _) = wrong("limit = 1;\n");
    assert!(message.contains("`error` or `const`"), "{message}");
    let (code, at, _, fix) = wrong(&format!("#define LIMIT 1\n{rest}"));
    assert_eq!((code, at.as_str(), fix.as_str()), ("C001", "#", "write a constant as `const NAME = value;`"));
    // Inside a function.
    fixed(&"fn f() -> Int {\n  const x = 1;\n  return x;\n}\n".to_string(), "let");
    let (code, _, _, fix) = wrong("fn f() -> Int {\n  const int x = 1;\n  return x;\n}\n");
    assert_eq!((code, fix.as_str()), ("C001", "write `let x = ..`, or move the constant to the top level"));
    // The word is free in other places.
    assert_eq!(reports("fn f(const: Int) -> Int {\n  return const + 1;\n}\n"), []);
}

/// One wrong constant or function hides no report of another one.
#[test]
fn a_constant_starts_again_after_a_mistake() {
    let r = reports("const A = ;\nconst B = 1\nconst C = 5;\nfn f( {\n}\nconst d = 1;\n");
    assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C001"; 4], "{r:#?}");
}

#[test]
fn constants_have_one_layout() {
    let code = "// first\nconst   LIMIT=100;  // one\nconst SIZE = LIMIT*(2+ 1);\n\n// second\nconst NAME = \"a\";\nfn f(xs: [Int; SIZE]) -> Int {\n  return match xs[0] {\n    LIMIT|1 => 1,\n    _ => len([0;SIZE]),\n  };\n}\nconst LAST = -1;\nstruct S {\n  x: Int,\n}\n";
    let want = "// first\nconst LIMIT = 100; // one\nconst SIZE = LIMIT * (2 + 1);\n\n// second\nconst NAME = \"a\";\n\nfn f(xs: [Int; SIZE]) -> Int {\n  return match xs[0] {\n    LIMIT | 1 => 1,\n    _ => len([0; SIZE]),\n  };\n}\n\nconst LAST = -1;\n\nstruct S {\n  x: Int,\n}\n";
    assert_eq!(formatted(code), want);
    assert_eq!(formatted(want), want);
}

/// `x == LIMIT` needs the value as an input, as a literal does.
#[test]
fn inputs_come_from_constants() {
    let code = |a: &str, b: &str, c: &str, top: &str| format!("{top}fn number(n: Int) -> Int {{\n  if n == {a} {{\n    return 1 / (n - {a});\n  }}\n  return 0;\n}}\nfn text(read t: Text) -> Int {{\n  if t == {b} {{\n    return 1 / (len(t) - len(t));\n  }}\n  return 0;\n}}\nfn byte(read t: Text) -> Int {{\n  if len(t) > 2 && byte_at(t, 1) == {c} {{\n    return 1 / (len(t) - len(t));\n  }}\n  return 0;\n}}\n");
    let top = "const LIMIT = 7654321;\nconst WORD = \"needle\";\nconst MARK = '~';\n";
    let (out, exit) = checked("small_const_inputs", &code("LIMIT", "WORD", "MARK", top), &["--json"]);
    assert_eq!((exit, out.matches("R002").count()), (1, 3), "{out}");
    // The same inputs as with the literals.
    let (plain, _) = checked("small_const_inputs_2", &code("7654321", "\"needle\"", "'~'", "\n\n\n"), &["--json"]);
    let replays = |out: &str| out.lines().map(|l| l.split("\"replay\":").nth(1).unwrap_or("").to_string()).collect::<Vec<_>>();
    assert!(replays(&out).iter().filter(|r| !r.is_empty()).count() == 3, "{out}");
    assert_eq!(replays(&out), replays(&plain));
}

#[test]
fn a_report_names_the_constant_and_its_value() {
    let code = "const LIMIT = 9223372036854775807;\npub const SIZE = 3;\nfn f(n: Int) -> Int {\n  return n + LIMIT;\n}\npub fn small(n: Int) -> Int\n  requires n < SIZE\n{\n  return n;\n}\n";
    let err = report("small_const_report", &(code.to_string() + &main_with("  print(to_text(f(1)));")));
    assert!(err.contains("the result of n + LIMIT does not fit") && err.contains("value     n = 1\n  value     LIMIT = 9223372036854775807\n"), "{err}");
    let err = report("small_const_contract", &(code.to_string() + &main_with("  print(to_text(small(5)));")));
    assert!(err.contains("contract broken: n < SIZE") && err.contains("value     n = 5\n  value     SIZE = 3\n"), "{err}");
    let all = "pub const WORD = \"yes\";\npub const HALF = 0.5;\npub const IS_ON = true;\npub fn word(read t: Text, x: Float) -> Int\n  requires (t == WORD) == IS_ON && x > HALF && t != WORD[0..1]\n{\n  return len(t);\n}\n";
    let err = report("small_const_contract_2", &(all.to_string() + &main_with("  print(to_text(word(\"no\", 1.5)));")));
    assert!(err.contains("  value     t = \"no\"\n  value     WORD = \"yes\"\n  value     IS_ON = true\n  value     x = 1.5\n  value     HALF = 0.5\n"), "{err}");
    let (out, _) = checked("small_const_json", code, &["--json"]);
    assert!(out.contains("LIMIT") && out.contains("9223372036854775807"), "{out}");
}

/// The fix for a part or an index compares numbers, and a constant has one.
#[test]
fn a_fix_knows_the_value_of_a_constant() {
    let code = "const FROM = 4;\nconst TO = 2;\nconst MINUS = -1;\nfn f(read t: Text) -> Text {\n  return copy(t[FROM..TO]);\n}\nfn g(read t: Text) -> Int {\n  return byte_at(t, TO);\n}\nfn h(read t: Text) -> Int {\n  return byte_at(t, MINUS);\n}\n";
    let (out, _) = checked("small_const_fix", code, &[]);
    // `TO >= 0` always holds, `FROM <= TO` never does, and `len(t) > MINUS` does not help.
    let fixes: Vec<&str> = out.lines().filter_map(|l| l.strip_prefix("  fix       ")).collect();
    assert_eq!(fixes, ["correct the ends: the start must not be after the end", "check `TO < len(t)` before this access", "use a position from 0"], "{out}");
}

/// C reads `--1.5` as another operator, and `- -1` is right.
#[test]
fn an_operator_before_a_negative_constant() {
    let code = "const NEG = -1.5;\nconst ZERO = -0.0;\nconst MINUS = -7;\nconst LOWEST = -9223372036854775807 - 1;\n".to_string()
        + &main_with("  print(-NEG);\n  print(- -NEG);\n  print(-ZERO);\n  print(ZERO);\n  print(1.0 - NEG);\n  print(NEG - NEG);\n  print(-MINUS);\n  print(1 - MINUS - -MINUS);\n  print(-(LOWEST + 1));\n  print(MINUS % 4);\n  print(NEG < -NEG);\n  let xs = [NEG, ZERO, -NEG, 2.0, NEG];\n  print(xs[0] + xs[2]);\n  print(to_text(NEG));");
    let (out, err) = assert_same("small_const_negative", &code);
    assert_eq!((out.as_str(), err.as_str()), ("1.5\n-1.5\n0.0\n-0.0\n2.5\n0.0\n7\n1\n9223372036854775807\n-3\ntrue\n0.0\n-1.5\n", ""));
    let err = report("small_const_negative_2", &("pub const HALF = 0.5;\npub fn f(x: Float) -> Int\n  requires x > -HALF\n{\n  return 1;\n}\n".to_string() + &main_with("  print(f(-2.0));")));
    assert!(err.contains("value     x = -2.0\n  value     HALF = 0.5\n"), "{err}");
    let err = report("small_const_negative_3", &("const HUGE = 100000000000000000000.0;\n".to_string() + &main_with("  print(to_int(-HUGE));")));
    assert!(err.contains("  value     -HUGE = -1e20\n"), "{err}");
}

/// `to_text(COMMA)` is right for the checker and gives `44`. So a constant that is a
/// character gets the fix of a character in a loop.
#[test]
fn a_character_constant_is_no_number() {
    let f = |line: &str| format!("const COMMA = ',';\nconst SAME = COMMA;\nstruct S {{\n  t: Text,\n}}\nfn eat(read t: Text) {{\n}}\nfn f(read t: Text, edit s: S) -> Text {{\n  {line}\n  return \"\";\n}}\n");
    for line in ["eat(COMMA);", "eat(SAME);", "s.t = COMMA;", "return COMMA;", "let b = t == COMMA;", "let b = COMMA != t;", "let b = S { t: COMMA };"] {
        let (code, _, _, fix) = wrong(&f(line));
        let name = if line.contains("SAME") { "SAME" } else { "COMMA" };
        assert_eq!((code, fix), ("C003", format!("`{name}` is the number of a character. For its text, write `var text = \"\"; push(edit text, {name});` and use `text`")), "{line}");
    }
    let (_, _, _, fix) = wrong(&f("append(edit s.t, COMMA);"));
    assert_eq!(fix, "write `push(edit s.t, COMMA)`");
    for (line, wanted) in [
        ("println!(\"a{}b\", COMMA);", "push(edit"),
        ("println!(\"a{COMMA}b\");", "push(edit"),
        ("printf(\"%c\\n\", COMMA);", "push(edit"),
        ("printf(\"%d\\n\", COMMA);", "print(COMMA)"),
        ("print(\"a\", \"b\", sep=COMMA);", "a,b"),
    ] {
        let code = f(line).replace("-> Text {", "-> Text\n  effects Console\n{");
        let (_, _, _, fix) = wrong(&code);
        assert!(fix.contains(wanted) && !fix.contains("to_text(COMMA)"), "{line}\n{fix}");
    }
    // A text of one character next to the number of one.
    let (_, _, _, fix) = wrong("const SEP = \",\";\nfn f(read t: Text) -> Bool {\n  for c in t {\n    if c == SEP {\n      return true;\n    }\n  }\n  return false;\n}\n");
    assert_eq!(fix, "write `','`");
    let (_, _, _, fix) = wrong("const NAME = \"a\";\nfn f(read t: Text) -> Text {\n  return NAME + t;\n}\n");
    assert!(fix.starts_with("write `var joined = NAME; append(edit joined, t);"), "{fix}");
}

/// No byte is `é`, also under a name and on each side of a `|`.
#[test]
fn a_byte_is_never_a_long_character() {
    let f = |line: &str| format!("const EE = 'é';\nconst DOT = '.';\nfn f(read t: Text) -> Int {{\n  {line}\n  return 0;\n}}\n");
    let message = "a byte is never the character `'é'`, which has 2 bytes";
    for (line, count) in [
        ("if byte_at(t, 0) == EE { }", 1), ("if EE != byte_at(t, 0) { }", 1), ("match byte_at(t, 0) { EE => { } _ => { } }", 1), ("return match byte_at(t, 0) { DOT | EE => 1, _ => 2 };", 1),
        ("match byte_at(t, 0) { '.' | 'é' => { } _ => { } }", 1), ("if byte_at(t, 0) == DOT { }", 0), ("match byte_at(t, 0) { DOT | 'a' => { } _ => { } }", 0),
    ] {
        let r = reports(&f(line));
        assert_eq!(r.iter().filter(|r| r.code == "C003" && r.message == message).count(), count, "{line}\n{r:#?}");
        assert_eq!(r.len(), count, "{line}\n{r:#?}");
    }
    let (_, _, message, _) = wrong("const DOT = '.';\nfn f(n: Int) -> Int {\n  return match n { 46 => 1, DOT => 3, _ => 2 };\n}\n");
    assert_eq!(message, "the case `DOT`, which is `'.'`, appears twice");
}

#[test]
fn a_constant_in_a_list_and_in_prints() {
    let code = "const LIMIT = 3;\n".to_string() + &main_with("  let xs = list [LIMIT; LIMIT];\n  print(len(xs));\n  print(xs[LIMIT - 1]);\n  var n = [0; LIMIT];\n  swap(edit n, 0, LIMIT - 1);\n  print(len(n));");
    let (out, err) = assert_same("small_const_list", &code);
    assert_eq!((out.as_str(), err.as_str()), ("3\n3\n3\n", ""));
    let (code, at, message, fix) = wrong("const LINE = \"a\\n\";\npub fn main()\n  effects Console\n  example main() prints LINE\n{\n  print(\"a\");\n}\n");
    assert_eq!((code, at.as_str(), message.as_str()), ("C001", "LINE", "`prints` needs a text literal, found `LINE`"));
    assert!(fix.contains("quotes") || fix.contains('"'), "{fix}");
    let (out, _) = checked("small_const_swap", "const MINUS = -1;\nfn f(edit xs: List<Int>) {\n  swap(edit xs, 0, MINUS);\n}\nfn g(read xs: List<Int>) -> Int {\n  return xs[MINUS];\n}\n", &[]);
    assert_eq!(out.matches("fix       use a position from 0").count(), 2, "{out}");
}

/// The caller of an `edit` parameter sees the old value after an error, and not the
/// fields that were ready before it.
#[test]
fn a_failing_case_writes_no_half_value() {
    let code = "error E {\n  A,\n}\nstruct P {\n  a: Int,\n  b: Int,\n}\nstruct Q {\n  p: P,\n  xs: [Int; 2],\n}\nfn set(edit p: P, n: Int)\n  errors E\n{\n  p = P { a: 100, b: match n {\n    0 => fail E.A,\n    _ => n,\n  } };\n}\nfn set_all(edit q: Q, n: Int)\n  errors E\n{\n  q.xs = [7, match n {\n    0 => fail E.A,\n    _ => n,\n  }];\n  q.p = P { a: 100, b: match n {\n    1 => fail E.A,\n    _ => n,\n  } };\n}\n".to_string()
        + &main_with("  var p = P { a: 1, b: 2 };\n  set(edit p, 0) catch { E.A => print(\"no\") };\n  print(p.a);\n  set(edit p, 5) catch { E.A => print(\"no\") };\n  print(p.a + p.b);\n  var q = Q { p: P { a: 1, b: 2 }, xs: [3, 4] };\n  set_all(edit q, 0) catch { E.A => print(\"no\") };\n  print(q.xs[0]);\n  set_all(edit q, 1) catch { E.A => print(\"no\") };\n  print(q.xs[0] + q.p.a);");
    let (out, err) = assert_same("small_fail_half", &code);
    assert_eq!((out.as_str(), err.as_str()), ("no\n1\n105\nno\n3\nno\n8\n", ""));
}

/// The fixes for the rest of a statement still know the statement and its order when a
/// case in it fails.
#[test]
fn a_failing_case_keeps_the_fixes_around_it() {
    let f = |line: &str| format!("error E {{\n  A,\n}}\nfn risky() -> Int\n  errors E\n{{\n  fail E.A;\n}}\nfn grow(edit xs: List<Int>) -> Int\n  effects Console\n{{\n  print(len(xs));\n  return 1;\n}}\nfn three(a: Int, take t: Text, b: Int) {{\n}}\nfn f(edit t: Text, n: Int)\n  effects Console\n  errors E\n{{\n  {line}\n  t = \"\";\n  print(t);\n}}\n");
    let (code, _, _, fix) = wrong(&f("three(match n { 0 => fail E.A, _ => 1 }, take t, risky()?);"));
    assert_eq!((code, fix.as_str()), ("C017", "calculate `risky()?` in a `let` before the `take`"));
    let (code, _, _, fix) = wrong(&f("var xs = list [1]; xs[match n { 0 => fail E.A, _ => 0 }] = grow(edit xs);"));
    assert_eq!((code, fix.as_str()), ("C018", "store `match n { 0 => fail E.A, _ => 0 }` and the inner result in a `let` each, in this order"));
}

/// A side that the call cannot fail with.
#[test]
fn a_side_of_a_catch_that_never_comes() {
    let code = "error E {\n  A,\n}\nerror F {\n  B,\n}\nfn risky() -> Int\n  errors E\n{\n  fail E.A;\n}\nfn f() -> Int {\n  return risky() catch { E.A | F.B => 1 };\n}\nfn g() -> Int\n  errors F\n{\n  fail F.B;\n}\nfn h() -> Int {\n  return g() catch { _ => 1 };\n}\n";
    let (code, at, message, _) = wrong(code);
    assert_eq!((code, at.as_str(), message.as_str()), ("C003", "F.B", "`risky` cannot fail with `F`"));
}

/// The texts of one case cost as many steps as those of two.
#[test]
fn several_texts_cost_their_steps() {
    let long = |c: &str| format!("\"{}\"", c.repeat(3000));
    let steps = |cases: &str| {
        let code = format!("fn main() {{\n  let t = {};\n  match t {{\n    {cases}\n    _ => {{\n    }}\n  }}\n}}\n", long("a"));
        let src = Source::new("t.vet", &code);
        let p = program(&src);
        (1..200u64).find(|n| expected(&p, &src, index_of(&p, "main"), vec![], n * 10).is_some()).expect("it ends")
    };
    let one = steps(&format!("{} => {{\n    }}", long("b")));
    let two = steps(&format!("{} | {} => {{\n    }}", long("b"), long("c")));
    assert_eq!(two, steps(&format!("{} => {{\n    }}\n    {} => {{\n    }}", long("b"), long("c"))));
    assert!(two > one, "{one} {two}");
}

#[test]
fn an_example_that_fails_names_no_fields() {
    let code = "error E {\n  A { at: Int },\n}\nfn f(n: Int) -> Int\n  errors E\n  example f(1) fails E.A { at: 3 }\n{\n  fail E.A { at: n };\n}\n";
    let (code, at, message, fix) = wrong(code);
    assert_eq!((code, at.as_str(), message.as_str(), fix.as_str()), ("C001", "{ at: 3 }", "`fails` takes only the variant, without its fields", "write `fails E.A`"));
}

#[test]
fn a_failing_case_has_one_layout() {
    let code = "fn f(n: Int) -> Int\n  errors E\n{\n  return match n {\n    1 => fail   E.A{t:\"a\"}, // one\n    _ => 2,\n  };\n}\n";
    let want = code.replace("fail   E.A{t:\"a\"}", "fail E.A { t: \"a\" }");
    assert_eq!(formatted(code), want);
    assert_eq!(formatted(&want), want);
    let long = format!("fn f(n: Int) -> Int\n  errors E\n{{\n  return match n {{\n    1 => fail E.A {{ t: \"{0}\", u: \"{0}\", v: \"{0}\" }},\n    _ => 2,\n  }};\n}}\n", "x".repeat(30));
    let once = formatted(&long);
    assert!(once.contains("=> fail E.A {\n      t: \""), "{once}");
    assert_eq!(formatted(&once), once);
}
