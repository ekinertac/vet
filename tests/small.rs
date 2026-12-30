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
    let (code, _, message, fix) = wrong(&cases("Kind.Name { text } | Kind.Word { text }"));
    assert_eq!((code, message.as_str()), ("C001", "a case with `|` gives no names"));
    assert_eq!(fix, "write `Kind.Name | Kind.Word`, or a case for each pattern if it uses a name");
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
}
