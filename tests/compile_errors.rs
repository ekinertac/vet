// Tests for the type checker and the rules: each compile error code from C002
// to C015, C019 and C020 with its line, one report per mistake, the fixes, and the facts
// that the typed tree must hold for the interpreter and the C emitter. Also programs
// with changed tokens, which must never stop the checker.
// Calls `vet::types::check_types`; depends on the parser and `vet::typed`.

use vet::inputs::Rng;
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::typed::*;
use vet::types::check_types;

const SAMPLE: &str = "\
struct Range {
  low: Int,
  high: Int,
}

error MathError {
  Empty,
}

pub fn middle(range: Range) -> Int
  errors MathError
  requires range.low >= 0
  ensures result <= range.high
  example middle(Range { low: 2, high: 6 }) == 4
{
  if range.low > range.high {
    fail MathError.Empty;
  }
  return range.low + (range.high - range.low) / 2;
}

pub fn main()
  effects Console
{
  let value = middle(Range { low: 1, high: 9 }) catch {
    MathError.Empty => 0,
  };
  print(value);
}
";

fn check(text: &str) -> Result<Program, Vec<Report>> {
    let ast = parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{text}"));
    check_types(&ast)
}

/// A program without errors. It must not hold any trace of a mistake.
fn ok(text: &str) -> Program {
    let p = check(text).unwrap_or_else(|r| panic!("expected no errors, got {r:#?}\n{text}"));
    assert!(p.exprs.iter().all(|e| e.ty != UNKNOWN && !matches!(e.kind, TExprKind::Hole(_))), "a hole in\n{text}");
    p
}

fn errs(text: &str) -> Vec<Report> {
    match check(text) {
        Ok(_) => panic!("expected errors in\n{text}"),
        Err(r) => r,
    }
}

/// Code and line of every report, in the order given.
fn codes(text: &str) -> Vec<(&'static str, u32)> {
    let src = Source::new("t.vet", text);
    match check(text) {
        Ok(_) => vec![],
        Err(r) => r.iter().map(|r| (r.code, src.line_col(r.at.start).0)).collect(),
    }
}

/// The only report of a program with one mistake.
fn one(text: &str, code: &str, line: u32) -> Report {
    let r = errs(text);
    assert_eq!(codes(text), vec![(code, line)], "{r:#?}\n{text}");
    r.into_iter().next().unwrap()
}

/// The only report of a program with one mistake; its fix contains `fix`.
fn one_fix(text: &str, code: &str, line: u32, fix: &str) {
    let r = one(text, code, line);
    let got = r.fix.clone().unwrap_or_default();
    assert!(got.contains(fix), "fix `{got}` does not contain `{fix}`");
}

/// Body of a function with an Int parameter `n`, starting on line 2.
fn body(text: &str) -> String {
    format!("fn f(n: Int) {{\n{text}\n}}\n")
}

// ---------------------------------------------------------------- one per code

#[test]
fn c002_unknown_name() {
    let r = one("fn f() -> Int {\n  return 1 +\n    abc;\n}\n", "C002", 3);
    assert_eq!(r.func.as_deref(), Some("f"));
    assert_eq!(r.at.end - r.at.start, 3);
    one("fn f(a: Banana) {\n}\n", "C002", 1);
    one(&body("  go(n);"), "C002", 2);
    one("struct P { x: Int }\nfn f(p: P) -> Int {\n  return p.wrong;\n}\n", "C002", 3);
    one("enum E { A }\nfn f() -> E {\n  return E.Zebra;\n}\n", "C002", 3);
    one("struct P { x: Int }\nfn f() -> P {\n  return P { x: 1, wrong: 2 };\n}\n", "C002", 3);
    one("fn f()\n  errors Nothing\n{\n}\n", "C002", 2);
}

#[test]
fn c003_wrong_type() {
    one(&body("  let a = n + 1.5;"), "C003", 2);
    one(&body("  let a = 1;\n  if a {\n  }"), "C003", 3);
    one(&body("  while n {\n  }"), "C003", 2);
    one(&body("  for i in 0..1.5 {\n  }"), "C003", 2);
    one(&body("  let a = [1, true];"), "C003", 2);
    one(&body("  let a = [1, 2];\n  let b = a[true];"), "C003", 3);
    one(&body("  let b = n[0];"), "C003", 2);
    one(&body("  let b = n.x;"), "C003", 2);
    one(&body("  let b = !n;"), "C003", 2);
    one(&body("  let b = -true;"), "C003", 2);
    one(&body("  let b = true < false;"), "C003", 2);
    one(&body("  let b = n && true;"), "C003", 2);
    one(&body("  var a = 1;\n  a = true;"), "C003", 3);
    one("fn f() -> Int {\n  return true;\n}\n", "C003", 2);
    one("fn f() -> Int {\n  return;\n}\n", "C003", 2);
    one(&body("  return n;"), "C003", 2);
    one("fn g(a: Int) {\n}\nfn f() {\n  g(true);\n}\n", "C003", 4);
    one("fn g(a: Int) {\n}\nfn f() {\n  g();\n}\n", "C003", 4);
    one("fn g(a: Int) {\n}\nfn f() {\n  let x = g(1);\n}\n", "C003", 4);
    one("struct P { x: Int, y: Int }\nfn f() -> P {\n  return P { x: 1 };\n}\n", "C003", 3);
    one("struct P { x: Int }\nfn f() -> P {\n  return P { x: true };\n}\n", "C003", 3);
    one("fn f(n: Int)\n  requires n\n{\n}\n", "C003", 2);
}

#[test]
fn c004_missing_case() {
    one("enum E { A, B }\nfn f(e: E) -> Int {\n  return match e {\n    E.A => 1,\n  };\n}\n", "C004", 3);
    one("enum E { A, B }\nfn f(e: E) {\n  match e {\n    E.A => { }\n  }\n}\n", "C004", 3);
    one("error E { A, B }\nfn g()\n  errors E\n{\n  fail E.A;\n}\nfn f() {\n  g() catch { E.A => g2() };\n}\nfn g2() {\n}\n", "C004", 8);
}

#[test]
fn c005_error_not_declared() {
    one_fix("error E { A }\nfn f() {\n  fail E.A;\n}\n", "C005", 3, "errors E");
    one_fix("error E { A }\nerror F { B }\nfn g()\n  errors E\n{\n  fail E.A;\n}\nfn f(b: Bool)\n  errors F\n{\n  if b {\n    fail F.B;\n  }\n  g()?;\n}\n", "C005", 14, "errors F, E");
}

#[test]
fn c006_error_not_handled() {
    one_fix("error E { A }\nfn g()\n  errors E\n{\n  fail E.A;\n}\nfn f() {\n  g();\n}\n", "C006", 8, "catch { E.A => .. }");
}

#[test]
fn c007_effect_not_declared() {
    one_fix("fn f() {\n  print(1);\n}\n", "C007", 2, "effects Console");
    one("fn g()\n  effects Console\n{\n  print(1);\n}\nfn f() {\n  g();\n}\n", "C007", 7);
}

#[test]
fn c008_declared_but_never_used() {
    one_fix("fn f()\n  effects Console\n{\n}\n", "C008", 2, "remove `effects Console`");
    one_fix("error E { A }\nfn f()\n  errors E\n{\n}\n", "C008", 3, "remove `errors E`");
    one_fix("error E { A }\nerror F { B }\nfn f()\n  errors E, F\n{\n  fail F.B;\n}\n", "C008", 4, "`errors F`");
}

#[test]
fn c009_assignment_to_let() {
    one_fix(&body("  let a = 1;\n  a = 2;"), "C009", 3, "var a");
    one(&body("  n = 2;"), "C009", 2);
    one(&body("  for i in 0..3 {\n    i = 2;\n  }"), "C009", 3);
    one(&body("  let a = [1, 2];\n  a[0] = 2;"), "C009", 3);
    one("struct P { x: Int }\nfn f(p: P) {\n  p.x = 2;\n}\n", "C009", 3);
    one("struct P { x: Int }\nfn g() -> P {\n  return P { x: 1 };\n}\nfn f() {\n  g().x = 2;\n}\n", "C009", 6);
}

#[test]
fn c010_name_already_used() {
    one(&body("  let a = 1;\n  let a = 2;"), "C010", 3);
    one(&body("  let n = 1;"), "C010", 2);
    one(&body("  let a = 1;\n  if true {\n    let a = 2;\n  }"), "C010", 4);
    one(&body("  let len = 1;"), "C010", 2);
    one(&body("  let f = 1;"), "C010", 2);
    one("fn f(a: Int, a: Int) {\n}\n", "C010", 1);
    one("struct P { x: Int,\n x: Int }\n", "C010", 2);
    one("enum E { A,\n A }\n", "C010", 2);
    one("enum E { A { x: Int,\n x: Int } }\n", "C010", 2);
    one("fn f() {\n}\nfn f() {\n}\n", "C010", 3);
    one("struct P { x: Int }\nenum P { A }\n", "C010", 2);
    one("struct Int { x: Bool }\n", "C010", 1);
    one("fn print() {\n}\n", "C010", 1);
    one("fn f(result: Int) {\n}\n", "C010", 1);
    one("struct P { x: Int }\nfn f() -> P {\n  return P { x: 1, x: 2 };\n}\n", "C010", 3);
    one("error E { A }\nfn f()\n  errors E, E\n{\n  fail E.A;\n}\n", "C010", 3);
}

#[test]
fn c010_covers_repeated_cases() {
    let m = |arms: &str| format!("enum E {{ A {{ x: Int }}, B }}\nfn f(e: E, n: Int, b: Bool) {{\n{arms}\n}}\n");
    one(&m("match e {\n E.A => { }\n E.B => { }\n E.A => { }\n}"), "C010", 6);
    one(&m("match n {\n 1 => { }\n 1 => { }\n _ => { }\n}"), "C010", 5);
    one(&m("match n {\n 0 => { }\n -0 => { }\n _ => { }\n}"), "C010", 5);
    one(&m("match b {\n true => { }\n false => { }\n true => { }\n}"), "C010", 6);
    one(&m("match n {\n _ => { }\n 1 => { }\n}"), "C010", 5);
    one(&m("match e {\n E.A { x, x } => { }\n E.B => { }\n}"), "C010", 4);
    one(&m("let x = 1;\nmatch e {\n E.A { x } => { }\n E.B => { }\n}"), "C010", 5);
}

#[test]
fn c011_path_without_return() {
    one("fn f(b: Bool) -> Int {\n  if b {\n    return 1;\n  }\n}\n", "C011", 1);
    one("fn f() -> Int {\n}\n", "C011", 1);
    one("fn f() -> Int {\n  while true {\n    break;\n  }\n}\n", "C011", 1);
    one("fn f(b: Bool) -> Int {\n  while b {\n    return 1;\n  }\n}\n", "C011", 1);
    one("fn f(b: Bool) -> Int {\n  match b {\n    true => { return 1; }\n    false => { }\n  }\n}\n", "C011", 1);
}

/// Every text says where a `return` goes, and with one at that place it compiles.
#[test]
fn c011_says_where_the_return_goes() {
    for (body, fix) in [
        ("", "add a `return` at the end of the body"),
        ("  let a = 1;\n", "add a `return` at the end of the body"),
        ("  if b {\n    return 1;\n  }\n", "add a `return` after the last `if`"),
        ("  if b {\n    return 1;\n  } else {\n    let a = 1;\n  }\n", "add a `return` after the last `if`"),
        ("  while b {\n    return 1;\n  }\n", "add a `return` after the last loop"),
        ("  while true {\n    break;\n  }\n", "add a `return` after the last loop"),
        ("  for i in 0..3 {\n    if i == 2 {\n      return 1;\n    }\n  }\n", "add a `return` after the last loop"),
        ("  match b {\n    true => {\n      return 1;\n    }\n    false => {\n    }\n  }\n", "add a `return` after the last `match`"),
    ] {
        let text = |end: &str| format!("fn f(b: Bool) -> Int {{\n{body}{end}}}\n");
        assert_eq!(one(&text(""), "C011", 1).fix.as_deref(), Some(fix), "{body}");
        ok(&text("  return 0;\n"));
    }
}

/// `%` works only on `Int`, so the advice must not lead to `Float`.
#[test]
fn remainder_with_a_float_is_converted_to_int() {
    let f = |sum: &str| format!("fn f(n: Int, x: Float) -> Int {{\n  return {sum};\n}}\n");
    for (wrong, old, new) in [("n % 2.0", "2.0", "2"), ("n % 2.5", "2.5", "to_int(2.5)"), ("n % 0.000001", "0.000001", "to_int(0.000001)"),
        // Vet has no exponents, so a large number has all its digits.
        ("n % 10000000000000000000.0", "10000000000000000000.0", "to_int(10000000000000000000.0)"),("n % x", "x", "to_int(x)"), ("x % n", "x", "to_int(x)")] {
        let fix = one(&f(wrong), "C003", 2).fix;
        assert_eq!(fix, Some(format!("write `{new}`")), "{wrong}");
        ok(&f(&wrong.replace(old, new)));
    }
    // `..` stands for a longer expression.
    one_fix(&f("(x + 1.0) % n"), "C003", 2, "write `to_int(..)`");
    ok(&f("to_int(x + 1.0) % n"));
    // The other operators still go to `Float`.
    one_fix(&f("to_int(n * x)"), "C003", 2, "write `to_float(n)`");
}

#[test]
fn c012_contract_with_effects() {
    let g = "fn g(n: Int) -> Bool\n  effects Console\n{\n  print(n);\n  return true;\n}\n";
    one(&format!("{g}fn f(n: Int)\n  requires g(n)\n{{\n}}\n"), "C012", 8);
    one(&format!("{g}fn f(n: Int)\n  example g(1)\n{{\n}}\n"), "C012", 8);
    one("fn f(n: Int)\n  requires print(n)\n{\n}\n", "C012", 2);
    let h = "error E { A }\nfn h(n: Int) -> Bool\n  errors E\n{\n  fail E.A;\n}\n";
    one(&format!("{h}fn f(n: Int)\n  requires h(n)\n{{\n}}\n"), "C012", 8);
    one(&format!("{h}fn f(n: Int)\n  ensures h(n)?\n{{\n}}\n"), "C012", 8);
    one(&format!("{h}fn f(n: Int)\n  requires h(n) catch {{ E.A => true }}\n{{\n}}\n"), "C012", 8);
    one_fix(&format!("{h}fn f(n: Int)\n  example h(1)?\n{{\n}}\n"), "C012", 8, "remove the `?`");
}

#[test]
fn c013_recursive_type() {
    let r = one("struct Node { value: Int,\n next: Node }\n", "C013", 2);
    assert!(r.message.contains("Node"), "{}", r.message);
    let r = one("struct A { b: B }\nstruct B { c: [C; 2] }\nenum C { None,\n Some { a: A } }\n", "C013", 4);
    assert!(r.message.contains("A -> B -> C -> A"), "{}", r.message);
    one("error E { A { e: E } }\n", "C013", 1);
    // Two fields with the same mistake, and a user of the bad type.
    one("struct Tree { left: Tree, right: Tree }\nstruct Uses { t: Tree }\nfn f(t: Tree) {\n}\n", "C013", 1);
}

#[test]
fn c013_too_large() {
    ok("fn f(a: [Int; 131072]) {\n}\n");
    one("fn f(a: [Int; 131073]) {\n}\n", "C013", 1);
    one("struct Big {\n a: [Int; 100000],\n b: [Int; 100000] }\nfn f(b: Big) {\n}\n", "C013", 1);
    one("struct Big {\n a: Int,\n b: [Int; 200000] }\nfn f(b: Big) {\n}\n", "C013", 3);
    one(&body("  let a = [0; 200000];"), "C013", 2);
    one(&body("  let a = [[0; 1000]; 1000];"), "C013", 2);
    // 2^64 elements in total: a size that wraps around would look like 0.
    one("fn f(a: [[[[Int; 65536]; 65536]; 65536]; 65536]) {\n}\n", "C013", 1);
    one("fn f(a: [Int; 18446744073709551615]) {\n}\n", "C013", 1);
}

#[test]
fn c015_bad_main() {
    one("fn main(a: Int) {\n}\n", "C015", 1);
    one("error E { A }\nfn main()\n  errors E\n{\n}\n", "C015", 2);
    ok("fn main() {\n}\n");
    ok("pub fn main() {\n}\n");
    let right = ["read args: List<Text>", "read input: Text", "read args: List<Text>, read input: Text", "read input: Text, read args: List<Text>"];
    for params in right {
        ok(&format!("fn main({params}) {{\n}}\n"));
        ok(&format!("fn main({params}) -> Int {{\n  return 0;\n}}\n"));
    }
    one("fn main() -> Int {\n}\n", "C011", 1);
}

/// A wrong part of `main` with one report, its fix, and the part that the fix asks for.
#[test]
fn c015_fixes_can_be_applied() {
    let args = "read args: List<Text>";
    let input = "read input: Text";
    for (wrong, right) in [
        ("args: Vec<String>", args),
        ("args: List<Text>", args),
        ("read args: List<String>", args),
        ("edit args: List<Text>", args),
        ("take args: List<Text>", args),
        ("args: [Text; 2]", args),
        ("read argv: List<Text>", args),
        ("input: String", input),
        ("input: Text", input),
        ("take input: Text", input),
        ("read input: List<Text>", input),
        ("read stdin: Text", input),
    ] {
        let program = |param: &str| format!("fn main({param}) {{\n}}\n");
        let fix = one(&program(wrong), "C015", 1).fix.expect("a fix");
        let form = fix.strip_prefix("write `").and_then(|f| f.split('`').next()).unwrap_or_else(|| panic!("no form in `{fix}`"));
        assert_eq!(form, right, "for `{wrong}`");
        ok(&program(form));
    }
    // A new name is a second change, so the fix says it.
    one_fix("fn main(read stdin: Text) {\n  let n = len(stdin);\n}\n", "C015", 1, "use the name `input`");
    // No parameter of `main` is left for these.
    for text in [
        "fn main(argc: Int, read args: List<Text>) {\n}\n",
        "fn main(read args: List<Text>, read files: List<Text>) {\n}\n",
        "fn main(read input: Text, flag: Bool) {\n}\n",
    ] {
        one_fix(text, "C015", 1, "remove");
    }
    for ret in ["ExitCode", "Bool", "i32", "Option<Int>"] {
        one_fix(&format!("fn main() -> {ret} {{\n}}\n"), "C015", 1, "write `-> Int`");
    }
    // The unknown type is still reported where it is not a part of `main`.
    for ty in ["Vec<String>", "String"] {
        assert_eq!(codes(&format!("fn main(args: {ty}) {{\n}}\nfn f(read t: {ty}) {{\n}}\n")), vec![("C015", 1), ("C002", 3)]);
    }
}

/// `path: Text` can mean an argument or the content of the input, and the type does not tell.
#[test]
fn an_unknown_parameter_of_main_gets_both_forms() {
    for param in ["path: Text", "read path: Text", "path: String", "n: Int", "read files: List<Text>"] {
        let fix = one(&format!("fn main({param}) {{\n}}\n"), "C015", 1).fix.expect("a fix");
        for part in ["`read args: List<Text>` for the arguments", "`read input: Text` for the content of the standard input"] {
            assert!(fix.contains(part), "{param}: {fix}");
        }
    }
    ok("fn main(read args: List<Text>, read input: Text) {\n  let path = copy(args[0]);\n}\n");
    // A second one cannot get a name that the first one can take.
    let two = errs("fn main(read a: Text, read b: Text) {\n  let n = len(a) + len(b);\n}\n");
    let fixes: Vec<&str> = two.iter().map(|r| r.fix.as_deref().unwrap_or("")).collect();
    assert!(fixes.len() == 2 && fixes[0].starts_with("write ") && fixes[1].starts_with("remove `b`"), "{fixes:?}");
    let two = errs("fn main(read argv: List<Text>, read arguments: List<Text>) {\n}\n");
    assert!(two.len() == 2 && two[1].fix.as_deref().is_some_and(|f| f.starts_with("remove `arguments`")), "{two:?}");
    one_fix("fn main(read args: List<Text>, read args: List<Text>) {\n}\n", "C010", 1, "remove this parameter");
}

/// `main` needs the names, so the other item gets a new one.
#[test]
fn the_parameters_of_main_keep_their_names() {
    let main = "fn main(read args: List<Text>, read input: Text) {\n}\n";
    for (item, renamed, what) in [
        ("fn input() {\n}\n", "fn read_it() {\n}\n", "input"),
        ("struct args {\n  a: Int,\n}\n", "struct Arguments {\n  a: Int,\n}\n", "args"),
        ("enum input {\n  A,\n}\n", "enum Input {\n  A,\n}\n", "input"),
    ] {
        let line = item.lines().count() as u32 + 1;
        one_fix(&format!("{item}{main}"), "C010", line, &format!("rename `{what}` on line 1"));
        ok(&format!("{renamed}{main}"));
    }
    // Any other function can take another name.
    one_fix("fn input() {\n}\nfn f(input: Int) {\n}\n", "C010", 3, "choose another name");
}

/// In C, Python and Node, `argv` starts with the program, and in Node also with `node`. A fix
/// that gives only the new name would move each argument by one, without a report.
#[test]
fn foreign_arguments_name_the_new_index() {
    let argv = "`argv[1]` is `args[0]`";
    // In `argc < 2`, only this gives the same answer.
    let argc = "`argc` is `len(args) + 1`";
    one_fix("fn main(read argv: List<Text>) {\n  let a = copy(argv[1]);\n}\n", "C015", 1, argv);
    ok("fn main(read args: List<Text>) {\n  let a = copy(args[0]);\n}\n");
    one_fix("fn main(argc: Int, read args: List<Text>) {\n  let n = argc;\n}\n", "C015", 1, argc);
    let both = errs("fn main(argc: Int, argv: List<Text>) {\n}\n");
    assert!(both.len() == 2 && both[0].fix.as_ref().is_some_and(|f| f.contains(argc)) && both[1].fix.as_ref().is_some_and(|f| f.contains(argv)), "{both:?}");
    for params in ["", "read args: List<Text>"] {
        for (value, fix) in [("argv[1]", argv), ("argc", argc), ("sys.argv[1]", "`sys.argv[1]` is `args[0]`"), ("process.argv[2]", "`process.argv[2]` is `args[0]`"), ("os.Args[1]", "`os.Args[1]` is `args[0]`")] {
            let text = format!("fn main({params}) {{\n  let a = {value};\n}}\n");
            let got = one(&text, "C002", 2).fix.expect("a fix");
            // Only a `main` without the parameter must get it.
            assert!(got.contains(fix) && got.contains("give `main` the parameter") == params.is_empty(), "{value}: {got}");
        }
    }
    ok("fn main(read args: List<Text>) {\n  let a = len(args) + 1 < 2;\n}\n");
}

/// `main` can already have the result, and then only the `return` is missing.
#[test]
fn exit_becomes_a_return() {
    one_fix("fn main() -> Int {\n  exit(3);\n  return 0;\n}\n", "C002", 2, "write `return 3;`");
    ok("fn main() -> Int {\n  if true {\n    return 3;\n  }\n  return 0;\n}\n");
    let far = one("fn f() {\n  exit(3);\n}\nfn main() -> Int {\n  return 0;\n}\n", "C002", 2).fix.expect("a fix");
    assert!(far.contains("give the code to `main`") && far.contains("`return 3;`"), "{far}");
    one_fix("fn main() {\n  exit(3);\n}\n", "C002", 2, "`-> Int`");
}

/// Nobody checks the caller of `main`, so `vet check` would only skip the inputs that break
/// the program.
#[test]
fn main_with_input_has_no_requires() {
    for clause in ["requires", "debug requires"] {
        one_fix(&format!("fn main(read args: List<Text>) -> Int\n  {clause} len(args) > 0\n{{\n  return 0;\n}}\n"), "C015", 2, "check `len(args) > 0` with `if`");
    }
    ok("fn main(read args: List<Text>) -> Int\n  ensures result <= 1\n  example main(list [\"a\"]) == 0\n{\n  return 0;\n}\n");
}

/// An example of `main` can print, because `vet check` hides it. Other examples cannot.
#[test]
fn an_example_can_call_main() {
    ok("fn main(read input: Text) -> Int\n  effects Console\n  example main(\"\") == 0\n{\n  print(input);\n  return 0;\n}\n");
    ok("fn main()\n  effects Console\n  example main()\n{\n  print(1);\n}\n");
    one("fn show()\n  effects Console\n  example show()\n{\n  print(1);\n}\n", "C012", 3);
    one("fn main() -> Int\n  effects Console\n  ensures main() == 0\n{\n  print(1);\n  return 0;\n}\n", "C012", 3);
}

/// Calls of other languages that read the arguments or the input, or end the program.
#[test]
fn foreign_input_names_the_parameters_of_main() {
    for (value, fix) in [
        ("args()", "`read args: List<Text>`"),
        ("argv", "`read args: List<Text>`"),
        ("args", "`read args: List<Text>`"),
        ("read_line()", "`read input: Text`"),
        ("input()", "`read input: Text`"),
        ("stdin", "`read input: Text`"),
        ("exit(1)", "`-> Int`"),
    ] {
        one_fix(&format!("fn main() {{\n  let a = {value};\n}}\n"), "C002", 2, fix);
    }
    one_fix("fn main(read args: List<Text>) {\n  let n = len(args());\n}\n", "C003", 2, "write `args`");
    one_fix("fn main() {\n  return 1;\n}\n", "C003", 2, "`-> Int`");
    one_fix("fn main() -> Int {\n  return;\n}\n", "C003", 2, "`return 0;`");
}

/// `main` cannot have the other modes, so no fix may ask for them.
#[test]
fn fixes_keep_the_parameters_of_main() {
    let start = "fn eat(take t: Text) {\n}\nfn main(read input: Text) {\n";
    for (line, code) in [("eat(take input);", "C021"), ("append(edit input, \"a\");", "C009")] {
        let fix = one(&format!("{start}  {line}\n}}\n"), code, 4).fix.expect("a fix");
        assert!(fix.contains("copy(input)") && !fix.contains("declare"), "{fix}");
    }
}

// ---------------------------------------------------------------- required by name

#[test]
fn similar_name_fix() {
    one_fix(&body("  let total = 1;\n  let b = totl;"), "C002", 3, "`total`");
    one_fix("struct Range { low: Int }\nfn f(r: Rnage) {\n}\n", "C002", 2, "`Range`");
    one_fix("struct Range { low: Int }\nfn f(r: Range) -> Int {\n  return r.lwo;\n}\n", "C002", 3, "`low`");
    one_fix("enum Color { Red, Green }\nfn f() -> Color {\n  return Color.Gren;\n}\n", "C002", 3, "`Green`");
    one_fix("fn f()\n  effects console\n{\n  print(1);\n}\n", "C002", 2, "`Console`");
    one_fix("fn f()\n  effects Console\n{\n  prnt(1);\n}\n", "C002", 4, "`print`");
    one_fix("fn f(a: i64) {\n}\n", "C002", 1, "`Int`");
    // Nothing is close, so there is no guess.
    assert_eq!(one(&body("  let b = zzzzzz;"), "C002", 2).fix, None);
}

#[test]
fn missing_cases_are_listed() {
    let r = one("enum Color { Red, Green, Blue }\nfn f(c: Color) {\n  match c {\n    Color.Green => { }\n  }\n}\n", "C004", 3);
    assert!(r.message.contains("`Color.Red`, `Color.Blue`"), "{}", r.message);
    assert!(!r.message.contains("Green"), "{}", r.message);
    let r = one("fn f(b: Bool) {\n  match b {\n    true => { }\n  }\n}\n", "C004", 2);
    assert!(r.message.contains("`false`"), "{}", r.message);
    let r = one("fn f(n: Int) {\n  match n {\n    1 => { }\n  }\n}\n", "C004", 2);
    assert!(r.fix.unwrap().contains("`_ => { .. }`"));
}

#[test]
fn infinite_while_needs_no_return() {
    ok("fn f() -> Int {\n  while true {\n  }\n}\n");
    ok("fn f(n: Int) -> Int {\n  while true {\n    if n > 1 {\n      return 1;\n    }\n  }\n}\n");
    // The `break` belongs to the inner loop.
    ok("fn f() -> Int {\n  while true {\n    while true {\n      break;\n    }\n  }\n}\n");
}

#[test]
fn spec_sample_is_clean() {
    ok(SAMPLE);
}

#[test]
fn many_errors_in_one_run() {
    let text = "\
fn a() -> Int {
}
fn b() {
  let x = 1 + true;
  let y = nope;
  print(1);
}
fn c(a1: Wrong) {
  a1 = 2;
}
enum E { A, A }
";
    assert_eq!(codes(text), vec![("C011", 1), ("C003", 4), ("C002", 5), ("C007", 6), ("C002", 8), ("C009", 9), ("C010", 11)]);
}

// ---------------------------------------------------------------- one mistake, one report

#[test]
fn unknown_types_stay_silent() {
    one(&body("  var a = nope;\n  let b = a + 1.5;\n  let c = b[0].x;\n  if a {\n  }\n  a.go = 1;"), "C002", 2);
}

#[test]
fn unknown_value_in_a_let_still_declares_the_local() {
    one(&body("  var a = nope;\n  a = 1;\n  a = true;"), "C002", 2);
}

#[test]
fn arguments_of_an_unknown_call_are_checked() {
    assert_eq!(codes(&body("  go(1 + true,\n nope);")), vec![("C002", 2), ("C003", 2), ("C002", 3)]);
}

#[test]
fn the_same_unknown_name_is_reported_once() {
    one(&body("  let a = totl;\n  let b = totl;"), "C002", 2);
    one("fn f(a: Rnge) {\n}\nfn g(a: Rnge) {\n}\n", "C002", 1);
}

#[test]
fn a_wrong_name_does_not_make_a_declaration_unused() {
    one("fn f()\n  effects Console\n{\n  log(1);\n}\n", "C002", 4);
    one("error E { A }\nfn f()\n  errors E\n{\n  fail E.B;\n}\n", "C002", 5);
    one("error E { A }\nfn f()\n  errors Ee\n{\n  fail E.A;\n}\n", "C002", 3);
    one("error E { A }\nfn g()\n  errors Ee\n{\n  fail E.A;\n}\nfn f()\n  errors E\n{\n  g()?;\n}\n", "C002", 3);
}

#[test]
fn calls_inside_a_wrong_expression_still_count_as_used() {
    let g = "error E { A }\nstruct P { x: Int }\nfn g() -> Int\n  errors E\n{\n  fail E.A;\n}\nfn f(p: P)\n  errors E\n{\n";
    one(&format!("{g}  let q = P {{ y: g()? }};\n}}\n"), "C002", 11);
    one(&format!("{g}  let q = P {{ x: 1, x: g()? }};\n}}\n"), "C010", 11);
    one(&format!("{g}  var q = p;\n  q.y[g()?] = 1;\n}}\n"), "C002", 12);
    one(&format!("{g}  let q = len([1], g()?);\n}}\n"), "C003", 11);
}

/// `g` can fail with `E`. The next line is line 6.
const FAILING_G: &str = "error E { A, B }\nfn g() -> Int\n  errors E\n{ fail E.A; }\n\n";

#[test]
fn a_forgotten_question_mark_is_not_an_unused_error() {
    one_fix(&format!("{FAILING_G}fn f() -> Int\n  errors E\n{{\n  return g();\n}}\n"), "C006", 9, "add `?`");
    // The callers of `f` are right too, because `f` will declare the error.
    one(&format!("{FAILING_G}fn f() -> Int {{\n  return g();\n}}\nfn h() -> Int\n  errors E\n{{\n  return f()?;\n}}\n"), "C006", 7);
    // A call of itself still proves nothing.
    assert_eq!(codes("error E { A }\nfn f()\n  errors E\n{\n  f();\n}\n"), vec![("C008", 3), ("C006", 5)]);
}

#[test]
fn a_hole_keeps_its_children() {
    one("error E { A }\nfn g(n: Int) -> Int\n  effects Console\n  errors E\n  example g(1) fails E.A\n{\n  print(n);\n  fail E.A;\n}\n", "C012", 5);
    let f = |ret: &str, body: &str| format!("{FAILING_G}enum C {{ Red {{ x: Int }} }}\nstruct P {{ x: Int }}\nfn f(p: P, n: Int) -> {ret}\n  errors E\n{{\n{body}\n}}\n");
    one(&f("C", "  return C.Rad { x: g()? };"), "C002", 11);
    one(&f("Float", "  return sqrt(2.0) catch { _ => g()? };"), "C003", 11);
    // Every other place that gives up on an expression.
    one(&f("Int", "  return nope(g()?);"), "C002", 11);
    one(&f("Int", "  return len([1], g()?);"), "C003", 11);
    one(&f("Int", "  return [0; 2][g()?].x;"), "C003", 11);
    one(&f("Int", "  return g()?.x;"), "C003", 11);
    one(&f("Int", "  return n[g()?];"), "C003", 11);
    one(&f("Int", "  return n catch { _ => g()? };"), "C003", 11);
    one(&f("Int", "  return match g()? { };"), "C004", 11);
    one(&f("Int", "  let a = [g()?; 200000];\n  return 1;"), "C013", 11);
    one(&f("Int", "  let a = Q { x: g()? };\n  return 1;"), "C002", 11);
    one(&f("Int", "  match to_float(g()?) { _ => { } }\n  return 1;"), "C003", 11);
    one(&f("Int", "  nope[g()?] = 1;\n  return 1;"), "C002", 11);
    one(&f("Int", "  fail 5;"), "C003", 11);
}

#[test]
fn mistakes_inside_a_hole_are_still_reported() {
    let text = format!("{FAILING_G}fn f() {{\n  nope[g()] = 1;\n  nope2(g());\n}}\n");
    assert_eq!(codes(&text), vec![("C002", 7), ("C006", 7), ("C002", 8), ("C006", 8)]);
}

#[test]
fn a_repeated_name_suggests_var_only_for_a_let() {
    one_fix(&body("  let a = 1;\n  let a = 2;"), "C010", 3, "`a = ..`");
    for text in ["  let len = 1;", "  let n = 1;"] {
        assert_eq!(one(&body(text), "C010", 2).fix.as_deref(), Some("choose another name"));
    }
}

#[test]
fn a_missing_value_is_named_as_such() {
    let r = one("error E { A }\nfn g() -> Int\n  errors E\n{\n  fail E.A;\n}\nfn h() {\n}\nfn f() -> Int {\n  return g() catch { E.A => h() };\n}\n", "C003", 10);
    assert_eq!(r.message, "expected `Int`, but this gives no value");
}

#[test]
fn a_wrong_pattern_is_not_also_a_missing_case() {
    one("enum E { Red, Blue }\nfn f(e: E) {\n  match e {\n    E.Rad => { }\n    E.Blue => { }\n  }\n}\n", "C002", 4);
}

#[test]
fn a_missing_clause_is_reported_once() {
    one("fn f() {\n  print(1);\n  print(2);\n}\n", "C007", 2);
    one("error E { A, B }\nfn f(b: Bool) {\n  if b {\n    fail E.A;\n  }\n  fail E.B;\n}\n", "C005", 4);
    one(&body("  let a = 1;\n  a = 2;\n  a = 3;"), "C009", 3);
}

#[test]
fn a_missing_clause_does_not_break_the_callers() {
    // `g` forgot its clause. The caller is right, so it gets no report.
    one("fn g() {\n  print(1);\n}\nfn f()\n  effects Console\n{\n  g();\n}\n", "C007", 2);
    one("error E { A }\nfn g() {\n  fail E.A;\n}\nfn f()\n  errors E\n{\n  g()?;\n}\n", "C005", 3);
    one("error E { A }\nfn g() {\n  fail E.A;\n}\nfn f() {\n  g() catch { E.A => h() };\n}\nfn h() {\n}\n", "C005", 3);
}

#[test]
fn a_missing_case_is_not_also_a_missing_return() {
    one("enum E { A, B }\nfn f(e: E) -> Int {\n  match e {\n    E.A => { return 1; }\n  }\n}\n", "C004", 3);
}

// ---------------------------------------------------------------- calls that can fail

const G: &str = "error E { A { code: Int }, B }\nerror F { C }\nfn g(n: Int) -> Int\n  errors E, F\n{\n  if n > 1 { fail E.A { code: n }; }\n  if n > 0 { fail E.B; }\n  fail F.C;\n}\n";

#[test]
fn catch_covers_every_error_type() {
    ok(&format!("{G}fn f() -> Int {{\n  return g(1) catch {{ E.A {{ code }} => code, E.B => 1, F.C => 2 }};\n}}\n"));
    ok(&format!("{G}fn f() -> Int {{\n  return g(1) catch {{ E.A => 0, _ => 2 }};\n}}\n"));
    let r = one(&format!("{G}fn f() -> Int {{\n  return g(1) catch {{ E.A => 0 }};\n}}\n"), "C004", 11);
    assert!(r.message.contains("`E.B`, `F.C`"), "{}", r.message);
}

#[test]
fn errors_are_handled_at_the_call() {
    ok(&format!("{G}fn f() -> Int\n  errors E, F\n{{\n  return g(1)? + g(2)?;\n}}\n"));
    one(&format!("{G}fn f() -> Int\n  errors E, F\n{{\n  return (g(1)? + g(2)?)?;\n}}\n"), "C003", 13);
    one(&format!("{G}fn f() -> Int\n  errors E, F\n{{\n  return g(g(1))?;\n}}\n"), "C006", 13);
}

#[test]
fn question_mark_and_catch_need_a_call_that_can_fail() {
    one("fn g() {\n}\nfn f() {\n  g()?;\n}\n", "C003", 4);
    one("fn g() -> Int {\n  return 1;\n}\nfn f() -> Int {\n  return g() catch { _ => 1 };\n}\n", "C003", 5);
    one("fn f() -> Float {\n  return sqrt(2.0)?;\n}\n", "C003", 2);
    one("fn f(n: Int) -> Int {\n  return n?;\n}\n", "C003", 2);
}

#[test]
fn catch_cases_must_be_errors_of_the_call() {
    one("error E { A }\nerror F { C }\nfn g()\n  errors E\n{\n  fail E.A;\n}\nfn f() {\n  g() catch {\n E.A => h(),\n F.C => h() };\n}\nfn h() {\n}\n", "C003", 11);
    one("error E { A }\nfn g()\n  errors E\n{\n  fail E.A;\n}\nfn f() {\n  g() catch {\n 1 => h(),\n _ => h() };\n}\nfn h() {\n}\n", "C003", 9);
}

#[test]
fn used_only_through_callees_counts_as_used() {
    ok("fn g()\n  effects Console\n{\n  print(1);\n}\nfn f()\n  effects Console\n{\n  g();\n}\n");
    ok("error E { A }\nfn g()\n  errors E\n{\n  fail E.A;\n}\nfn f()\n  errors E\n{\n  g()?;\n}\n");
    // A handled error does not leave the function.
    one("error E { A }\nfn g()\n  errors E\n{\n  fail E.A;\n}\nfn f()\n  errors E\n{\n  g() catch { E.A => h() };\n}\nfn h() {\n}\n", "C008", 8);
    // A function that only calls itself never prints.
    one("fn f()\n  effects Console\n{\n  f();\n}\n", "C008", 2);
}

// ---------------------------------------------------------------- contracts and examples

#[test]
fn result_is_only_for_ensures() {
    ok("fn f(n: Int) -> Int\n  ensures result == n\n{\n  return n;\n}\n");
    one("fn f(n: Int) -> Int\n  requires result == n\n{\n  return n;\n}\n", "C002", 2);
    one("fn f(n: Int) -> Int {\n  return result;\n}\n", "C002", 2);
    one("fn f(n: Int)\n  ensures result == n\n{\n}\n", "C003", 2);
    ok("fn f(n: Int) -> Int {\n  var result = 0;\n  result = n;\n  return result;\n}\n");
}

#[test]
fn a_pattern_cannot_shadow_result_in_ensures() {
    let e = "enum E { A { result: Int }, B }\n";
    one_fix(&format!("{e}fn f(e: E) -> E\n  ensures match result {{ E.A {{ result }} => result > 0, E.B => true }}\n{{\n  return e;\n}}\n"), "C010", 3, "write `result: x`, and use `x` for this field in the case");
    ok(&format!("{e}fn f(e: E) -> E\n  ensures match result {{ E.A {{ result: x }} => x > 0, E.B => true }}\n{{\n  return e;\n}}\n"));
    // `result` means nothing in a body or in `requires`, so there it is free.
    ok(&format!("{e}fn f(e: E) -> Int\n  requires match e {{ E.A {{ result }} => result > 0, E.B => true }}\n{{\n  return match e {{ E.A {{ result }} => result, E.B => 0 }};\n}}\n"));
}

/// A field under another name: each kind of `match` and `catch`, and the facts of the tree.
#[test]
fn a_pattern_binds_a_field_under_another_name() {
    let p = ok("enum E {\n  A { size: Int, name: Text },\n  B,\n}\nerror F {\n  C { size: Int },\n}\nfn g(n: Int) -> Int\n  errors F\n{\n  fail F.C { size: n };\n}\nfn size(take e: E, n: Int) -> Int {\n  \
        let a = g(n) catch { F.C { size: m } => m };\n  let b = match e { E.A { name: size1, size: s } => s + len(size1), E.B => 0 };\n  match take e {\n    E.A { size: n1, name } => {\n      return n1 + len(name);\n    }\n    E.B => {\n    }\n  }\n  return a + b;\n}\n");
    let f = &p.funcs[1];
    let named: Vec<_> = f.locals.iter().map(|l| (l.name.as_str(), l.ty)).collect();
    assert_eq!(named[2..], [("m", INT), ("a", INT), ("size1", TEXT), ("s", INT), ("b", INT), ("n1", INT), ("name", TEXT)]);
    let at = f.locals[4].span;
    assert_eq!(&p.text[at.start as usize..at.end as usize], "size1");
    // The new name is the only one, and nobody can change it.
    let o = |inside: &str| format!("fn f(o: Option<Int>) -> Int {{\n  match o {{\n    Option.Some {{ value: x }} => {{\n      {inside}\n    }}\n    _ => {{\n    }}\n  }}\n  return 0;\n}}\n");
    ok(&o("return x;"));
    one(&o("return value;"), "C002", 4);
    one_fix(&o("x = 1;"), "C009", 4, "`var new_x = x;`");
    one(&o("let x = 1;"), "C010", 4);
}

/// Each row is what comes before the function `f`, its parameter besides `e`, the two
/// names of the pattern, the message, the fix, and the pattern after the fix.
#[test]
fn a_name_in_a_pattern_must_be_new() {
    let around = |before: &str, param: &str, pattern: &str, x: &str| {
        format!("enum E {{ A {{ size: Int, count: Int }}, B }} {before}\nfn f(e: E{param}) -> Int {{\n  return match e {{\n    E.A {{ {pattern} }} => {x},\n    E.B => 0,\n  }};\n}}\n")
    };
    let both = |field: &str, x: &str| format!("write `{field}: {x}`, and use `{x}` for this field in the case");
    for (before, param, pattern, line, name, fix, right, x) in [
        // Issue 17: a function has the name of the field.
        ("fn size() { }", "", "size", 1, "size", both("size", "x"), "size: x", "x"),
        ("struct x { a: Int }", "", "size: x", 1, "x", both("size", "y"), "size: y", "y"),
        ("", ", size: Int", "count, size", 2, "size", both("size", "x"), "count, size: x", "x"),
        ("", ", n: Int", "size: n", 2, "n", both("size", "x"), "size: x", "x"),
        // One pattern cannot bind a name two times. The word `x` is in the function.
        ("", "", "size: x, count: x", 4, "x", both("count", "y"), "size: x, count: y", "x + y"),
        ("", "", "size: count, count", 4, "count", both("count", "x"), "size: count, count: x", "x"),
    ] {
        let r = one(&around(before, param, pattern, "1"), "C010", 4);
        assert_eq!((r.message.as_str(), r.fix.as_deref()), (format!("the name `{name}` is already used on line {line}").as_str(), Some(fix.as_str())), "{pattern}");
        ok(&around(before, param, right, x));
    }
    let r = one(&around("", "", "size: len", "1"), "C010", 4);
    assert_eq!((r.message.as_str(), r.fix), ("`len` is the name of a built-in function", Some(both("size", "x"))));
    // Two mistakes in one function get two names, so both fixes work together.
    let r = errs(&around("", ", size: Int, count: Int", "size, count", "size"));
    assert_eq!(r.iter().map(|r| r.fix.clone().unwrap()).collect::<Vec<_>>(), [both("size", "x"), both("count", "y")]);
    ok(&around("", ", size: Int, count: Int", "size: x, count: y", "x + y"));
    // The field counts, not the name.
    let r = one(&around("", "", "size: a, size: b", "a + b"), "C010", 4);
    assert_eq!(r.message, "the field `size` appears twice");
    one(&around("", "", "width: a", "a"), "C002", 4);
}

/// The only field of a pattern has an unknown name, so the writer wanted a new name or a
/// test. Each fix gives a program that compiles, and each mistake has one report.
#[test]
fn an_unknown_field_can_be_a_new_name() {
    let around = |before: &str, pattern: &str, inside: &str| {
        format!("enum Kind {{ Red, Blue {{ size: Int }}, Pair {{ a: Int, b: Int }} }}\nfn f(o: Option<Option<Int>>, k: Kind, q: Int) {{\n{before}match o {{ Option.Some {{ value }} => {{ }} _ => {{ }} }}\n  match {pattern} => {{ {inside} }} _ => {{ }} }}\n}}\n")
    };
    let second = "write `value`, and use a second `match` on `value` inside the case";
    let none = "match value { Option.None => { } _ => { } }";
    for (before, wrong, fix, right, inside) in [
        ("", "o { Option.Some { it }", "write `value: it`", "o { Option.Some { value: it }", "if it == Option.None { }"),
        ("", "o { Option.Some { wrong: it }", "write `value: it`", "o { Option.Some { value: it }", "if it == Option.None { }"),
        ("", "o { Option.Some { None }", second, "o { Option.Some { value }", none),
        ("", "o { Option.Some { nil }", second, "o { Option.Some { value }", none),
        ("", "o { Option.Some { X }", second, "o { Option.Some { value }", none),
        ("", "o { Option.Some { Kind }", second, "o { Option.Some { value }", none),
        ("", "k { Kind.Blue { None }", "write `size`, and use a second `match` on `size` inside the case", "k { Kind.Blue { size }", "match size { 1 => { } _ => { } }"),
        // The name for the fix is used already.
        ("", "o { Option.Some { q }", "write `value: x`, and use `x` for `q`", "o { Option.Some { value: x }", "if x == Option.None { }"),
        ("", "k { Kind.Blue { len }", "write `size: x`, and use `x` for `len`", "k { Kind.Blue { size: x }", "if x == q { }"),
        ("let size = 1;\n", "k { Kind.Blue { None }", "write `size: x`, and use a second `match` on `x` inside the case", "k { Kind.Blue { size: x }", "match x { 1 => { } _ => { } }"),
        // With more fields, nobody knows which one the writer means.
        ("", "o { Option.Some { value: it, extra: y }", "the fields are `value`", "o { Option.Some { value: it }", ""),
        ("", "o { Option.Some { extra: y, value: it }", "the fields are `value`", "o { Option.Some { value: it }", ""),
        ("", "k { Kind.Pair { q }", "the fields are `a`, `b`", "k { Kind.Pair { a }", ""),
    ] {
        let text = around(before, wrong, "");
        let r = errs(&text);
        assert_eq!(r.iter().map(|r| (r.code, r.fix.as_deref().unwrap())).collect::<Vec<_>>(), [("C002", fix)], "{text}");
        ok(&around(before, right, inside));
    }
}

/// Each report needs a free name, and the search for it does not start again each time.
#[test]
fn many_used_names_in_one_function_are_fast() {
    let case = "  match o { Option.Some { value } => { } _ => { } }\n";
    let get = "  g(o);\n";
    let start = std::time::Instant::now();
    let r = errs(&format!("fn g(n: Int) {{\n}}\nfn f(o: Option<Int>, value: Int) {{\n{}{}}}\n", case.repeat(4_000), get.repeat(4_000)));
    assert_eq!(r.len(), 8_000);
    assert_eq!(r[3_999].fix.as_deref(), Some("write `value: x3997`, and use `x3997` for this field in the case"));
    // With a new search for each report this took 68 seconds.
    assert!(start.elapsed().as_secs() < 5, "{:?}", start.elapsed());
}

/// The proposed name is free for the whole case, also behind the pattern.
#[test]
fn nested_options_get_new_names() {
    let program = |b: &str, c: &str, sum: &str| {
        format!("fn f(a: Option<Int>, b: Option<Int>, c: Option<Int>) -> Int {{\n  match a {{\n    Option.Some {{ value }} => {{\n      match b {{\n        Option.Some {{ {b} }} => {{\n          return match c {{\n            Option.Some {{ {c} }} => {sum},\n            _ => 0,\n          }};\n        }}\n        _ => {{\n          let y = 1;\n        }}\n      }}\n    }}\n    _ => {{\n    }}\n  }}\n  return 0;\n}}\n")
    };
    let r = errs(&program("value", "value", "value"));
    let found: Vec<_> = r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref().unwrap())).collect();
    assert_eq!(found, [
        ("C010", "the name `value` is already used on line 3", "write `value: x`, and use `x` for this field in the case"),
        ("C010", "the name `value` is already used on line 5", "write `value: z`, and use `z` for this field in the case"),
    ]);
    ok(&program("value: x", "value: z", "value + x + z"));
}

#[test]
fn examples_can_fail_and_expect_errors() {
    let p = ok("error E { A, B }\nfn f(n: Int) -> Int\n  errors E\n  example f(1) == 1\n  example f(0) fails E.B\n{\n  if n == 0 { fail E.B; }\n  return n;\n}\n");
    let ex = &p.funcs[0].examples;
    assert_eq!(ex[0].fails, None);
    assert_eq!(ex[1].fails, Some((p.enums[0].ty, 1)));
    one("error E { A }\nfn f(n: Int) -> Int\n  example f(1) fails E.A\n{\n  return n;\n}\n", "C005", 3);
    one("enum E { A }\nfn f(n: Int) -> Int\n  example f(1) fails E.A\n{\n  return n;\n}\n", "C003", 3);
    one("fn f(n: Int) -> Int\n  example f(1)\n{\n  return n;\n}\n", "C003", 2);
}

#[test]
fn examples_cannot_read_parameters() {
    let r = one("fn f(n: Int) -> Int\n  example f(n) == 1\n{\n  return n;\n}\n", "C002", 2);
    assert!(r.message.contains("example"), "{}", r.message);
}

#[test]
fn contracts_can_call_pure_functions() {
    ok("fn even(n: Int) -> Bool {\n  return n % 2 == 0;\n}\nfn f(n: Int)\n  requires even(n) && len([1]) == 1\n{\n}\n");
}

// ---------------------------------------------------------------- numbers, text and other choices

#[test]
fn int_literal_range() {
    let p = ok("fn f() -> Int {\n  return -9223372036854775808;\n}\n");
    let TStmtKind::Return { value: Some(e), .. } = p.stmts[p.funcs[0].body[0] as usize].kind else { panic!() };
    assert!(matches!(p.exprs[e as usize].kind, TExprKind::Int(i64::MIN)));
    ok("fn f() -> Int {\n  return 9223372036854775807;\n}\n");
    one("fn f() -> Int {\n  return 9223372036854775808;\n}\n", "C003", 2);
    one("fn f() -> Int {\n  return 0 - 9223372036854775808;\n}\n", "C003", 2);
    one("fn f() -> Int {\n  return -9223372036854775809;\n}\n", "C003", 2);
    one("fn f(n: Int) {\n  match n {\n    9223372036854775808 => { }\n    _ => { }\n  }\n}\n", "C003", 3);
    ok("fn f(n: Int) {\n  match n {\n    -9223372036854775808 => { }\n    _ => { }\n  }\n}\n");
}

#[test]
fn text_types() {
    ok("fn f(read a: Text) -> Text\n  effects Console\n{\n  print(\"hi\");\n  print(a);\n  let b = \"hi\";\n  let n = len(b) + len(\"hi\");\n  return to_text(n);\n}\n");
    one(&body("  let a = \"a\" == 1;"), "C003", 2);
    one(&body("  let a = \"a\" + \"b\";"), "C003", 2);
    ok(&body("  let a = \"a\" < \"b\" && \"a\" >= \"b\"[0..1];"));
    let r = one(&body("  let a = true < false;"), "C003", 2);
    assert_eq!(r.message, "`<` works on `Int`, `Float` and `Text`, not on `Bool`");
    one(&body("  let a = \"a\"[0];"), "C003", 2);
    one(&body("  let a = to_text(\"a\");"), "C003", 2);
    one(&body("  let a = to_text([n]);"), "C003", 2);
    one(&body("  if \"a\" {\n  }"), "C003", 2);
    one_fix("fn f(n: Int) -> Text {\n  return n;\n}\n", "C003", 2, "write `to_text(n)`");
    one_fix(&body("  let a = n + 1 == \"5\";"), "C003", 2, "write `to_text(n + 1)`");
    one_fix("fn f(read t: Text) -> Int {\n  return t.len;\n}\n", "C003", 2, "write `len(t)`");
    one_fix("fn f(read t: String) {\n}\n", "C002", 1, "write `Text`");
    one_fix("fn f(read t: Text, take u: Text, n: Int) {\n}\nfn g() {\n  f(\"a\");\n}\n", "C003", 4, "the signature is `f(read t: Text, take u: Text, n: Int)`");
}

#[test]
fn builtin_signatures() {
    ok("fn f(n: Int, x: Float) -> Float {\n  let a = to_int(x) + len([1, 2]);\n  return sqrt(to_float(n + a));\n}\n");
    one_fix(&body("  let a = sqrt(n);"), "C003", 2, "to_float(n)");
    one(&body("  let a = len(n);"), "C003", 2);
    one("fn f()\n  effects Console\n{\n  print([1]);\n}\n", "C003", 4);
    one("fn f()\n  effects Console\n{\n  print(1, 2);\n}\n", "C003", 4);
    one_fix(&body("  let a = n * 1.5;"), "C003", 2, "to_float(n)");
    one("fn f(x: Float) -> Float {\n  return x % 2.0;\n}\n", "C003", 2);
}

#[test]
fn equality_works_on_all_values() {
    ok("struct P { x: Int }\nenum E { A { x: Int }, B }\nfn f(p: P, e: E, a: [P; 2]) -> Bool {\n  return p == P { x: 1 } && e != E.B && a == [p, p];\n}\n");
    one("struct P { x: Int }\nfn f(p: P) -> Bool {\n  return p < p;\n}\n", "C003", 3);
}

#[test]
fn break_needs_a_loop() {
    one(&body("  break;"), "C001", 2);
    one(&body("  while true {\n  }\n  continue;"), "C001", 4);
}

#[test]
fn variants_need_their_fields() {
    let e = "enum S { Dot, Circle { r: Float } }\n";
    one(&format!("{e}fn f() -> S {{\n  return S.Circle;\n}}\n"), "C003", 3);
    one(&format!("{e}fn f() -> S {{\n  return S.Dot {{ r: 1.0 }};\n}}\n"), "C002", 3);
    one(&format!("{e}fn f() -> S {{\n  return S.Dot {{ }};\n}}\n"), "C001", 3);
}

#[test]
fn names_used_as_the_wrong_kind_of_thing() {
    let r = one("struct P { x: Int }\nfn f() -> P {\n  return P(1);\n}\n", "C003", 3);
    assert!(r.fix.unwrap().contains("P { x: .. }"));
    one("struct P { x: Int }\nfn f() {\n  let a = P;\n}\n", "C003", 3);
    one("fn g() {\n}\nfn f() {\n  let a = g;\n}\n", "C003", 4);
    one(&body("  let a = 1;\n  a(1);"), "C003", 3);
    one("fn g() {\n}\nfn f(a: g) {\n}\n", "C003", 3);
    one("enum E { A }\nfn f()\n  errors E\n{\n}\n", "C003", 3);
    one("enum E { A }\nfn f() {\n  fail E.A;\n}\n", "C003", 3);
}

#[test]
fn empty_match_value_has_no_type() {
    one("enum E { A }\nfn f(e: E) {\n  let x = match e { };\n}\n", "C004", 3);
}

#[test]
fn sibling_blocks_can_reuse_a_name() {
    ok(&body("  for i in 0..n {\n    let a = i;\n  }\n  for i in 0..n {\n    let a = true;\n  }\n  let a = 1.0;"));
}

/// `n` structs, each inside the one before it. The last holds an Int, so the
/// first has `n + 1` levels.
fn struct_chain(n: usize) -> String {
    let mut text = String::new();
    for i in 1..n {
        text.push_str(&format!("struct S{i} {{ next: S{} }}\n", i + 1));
    }
    text + &format!("struct S{n} {{ x: Int }}\n")
}

/// `n` arrays, each inside the next, so the last has `n + 1` levels.
fn array_chain(n: usize) -> String {
    let mut text = "fn f() {\n  let a0 = [1];\n".to_string();
    for i in 1..n {
        text.push_str(&format!("  let a{i} = [a{}];\n", i - 1));
    }
    text + "}\n"
}

#[test]
fn types_have_at_most_200_levels() {
    ok(&struct_chain(199));
    let r = one(&struct_chain(200), "C013", 1);
    assert!(r.message.contains("200 levels"), "{}", r.message);
    // Only the first type that is too deep, and no stack overflow.
    one(&struct_chain(50_000), "C013", 49_801);
    ok(&array_chain(199));
    one(&array_chain(200), "C013", 201);
    one(&array_chain(5_000), "C013", 201);
    // Arrays and declared types count together.
    one(&format!("{}fn f(a: [S1; 1]) {{\n}}\n", struct_chain(199)), "C013", 200);
    one(&format!("{}enum E {{ A {{ s: S1 }} }}\n", struct_chain(199)), "C013", 200);
}

#[test]
fn reports_are_sorted_by_position() {
    let r = errs("fn f() {\n  print(1);\n  let a = nope;\n}\nstruct P { x: Nope2 }\n");
    let at: Vec<u32> = r.iter().map(|r| r.at.start).collect();
    let mut sorted = at.clone();
    sorted.sort();
    assert_eq!(at, sorted);
    assert_eq!(r.len(), 3);
}

// ---------------------------------------------------------------- the typed tree

#[test]
fn typed_tree_keeps_source_order_and_field_numbers() {
    let p = ok("struct P { x: Int, y: Bool }\nfn f() -> P {\n  return P { y: true, x: 1 };\n}\n");
    let TStmtKind::Return { value: Some(e), .. } = p.stmts[p.funcs[0].body[0] as usize].kind else { panic!() };
    let TExprKind::Struct { id: 0, fields } = &p.exprs[e as usize].kind else { panic!() };
    assert_eq!(fields.iter().map(|f| f.field).collect::<Vec<_>>(), vec![1, 0]);
    assert_eq!(p.exprs[e as usize].ty, p.structs[0].ty);
}

#[test]
fn typed_tree_resolves_places_and_locals() {
    let text = "struct P { x: Int, y: [Int; 3] }\nfn f(n: Int, q: P) {\n  var p = q;\n  p.y[n] = 7;\n}\n";
    let p = ok(text);
    let f = &p.funcs[0];
    assert_eq!(f.params.len(), 2);
    assert_eq!(f.locals.iter().map(|l| l.name.as_str()).collect::<Vec<_>>(), vec!["n", "q", "p"]);
    let TStmtKind::Assign { place, .. } = &p.stmts[f.body[1] as usize].kind else { panic!() };
    assert_eq!(place.local, 2);
    assert!(matches!(place.steps[0].kind, StepKind::Field(1)));
    assert!(matches!(place.steps[1].kind, StepKind::Index(_)));
    assert_eq!(place.steps[1].ty, INT);
    let s = place.steps[1].span;
    assert_eq!(&text[s.start as usize..s.end as usize], "p.y[n]");
}

/// The name `swap` is reserved for a later version: one report, and no panic.
#[test]
fn a_reserved_function_is_refused() {
    for text in ["fn f(edit a: List<Int>) {\n  swap(edit a, 0, 1);\n}\n", "fn f(edit a: List<Int>, n: Int) {\n  swap(edit a, 0, 1);\n  let b = copy(a[0..n]);\n}\n"] {
        let r = errs(text);
        assert_eq!(r.len(), 1, "{r:#?}\n{text}");
        assert_eq!((r[0].code, r[0].message.as_str(), Source::new("t.vet", text).line_col(r[0].at.start).0), ("C001", "this version of Vet has no function `swap` yet", 2), "{text}");
        // The whole command: exit code 1, and the later stages do not run.
        let file = std::env::temp_dir().join(format!("vet-new-forms-{}.vet", std::process::id()));
        std::fs::write(&file, text).expect("writable");
        for command in ["check", "run"] {
            assert_eq!(vet::cli::run(vec![command.to_string(), file.to_str().expect("UTF-8").to_string()]), 1, "{command}\n{text}");
        }
        std::fs::remove_file(&file).expect("removable");
    }
    // One report for the function, not for each call.
    one("fn f(edit a: List<Int>) {\n  swap(edit a, 0, 1);\n  swap(edit a, 1, 2);\n}\n", "C001", 2);
}

/// The mistakes inside a refused form still get their reports, and calls in it count.
#[test]
fn refused_forms_keep_their_parts() {
    assert_eq!(codes("fn f() {\n  swap(\n    b, 1, 2);\n}\n"), [("C001", 2), ("C002", 3)]);
    assert_eq!(codes("fn f(a: Int) {\n  let b = len(a[0..\n    true]);\n}\n"), [("C003", 2), ("C003", 3)]);
    assert_eq!(codes("fn f() {\n  for x in [1] {\n    y = 1;\n  }\n}\n"), [("C003", 2), ("C002", 3)]);
    // The name has the type of the elements, so the body can have mistakes of its own.
    assert_eq!(codes("fn f() {\n  for x in [1] {\n    let y = x + 1;\n  }\n}\n"), [("C003", 2)]);
    assert_eq!(codes("fn f() {\n  for x in [1] {\n    let y = x && true;\n  }\n}\n"), [("C003", 2), ("C003", 3)]);
    let program = "error E {\n  A,\n}\nfn g() -> Int\n  errors E\n{\n  fail E.A;\n}\nfn f() -> Int\n  errors E\n{\n  return take(g()?);\n}\nfn take(n: Int) -> Int {\n  return n;\n}\n";
    ok(program);
    one(&program.replace("take(g()?)", "swap(g()?)"), "C001", 12);
}

#[test]
fn only_generic_types_take_types() {
    let types = "enum Color { Red }\nstruct P { x: Int }\n";
    for (wrong, fix, right) in [
        ("fn f(a: Int<Int>) {\n}\n", "write `Int`", "fn f(a: Int) {\n}\n"),
        ("fn f(a: Color<Int>) {\n}\n", "write `Color`", "fn f(a: Color) {\n}\n"),
        ("fn f(a: P<Int, Bool>) {\n}\n", "write `P`", "fn f(a: P) {\n}\n"),
        ("fn f() -> Color {\n  return Color<Int>.Red;\n}\n", "write `Color.Red`", "fn f() -> Color {\n  return Color.Red;\n}\n"),
    ] {
        let r = errs(&format!("{types}{wrong}"));
        assert_eq!((r.len(), r[0].code, r[0].fix.as_deref()), (1, "C003", Some(fix)), "{r:#?}\n{wrong}");
        ok(&format!("{types}{right}"));
    }
    one("fn f(a: Pear<Int>) {\n}\n", "C002", 1);
}

// ---------------------------------------------------------------- generic types

const PAIR: &str = "struct Pair<A, B> { a: A, b: B }\nenum Either<A, B> { Left { value: A }, Right { value: B }, Neither }\n";

/// The type of the local `name` in the first function of a program with `PAIR`.
fn type_of(name: &str, functions: &str) -> String {
    let p = ok(&format!("{PAIR}{functions}"));
    let local = p.funcs[0].locals.iter().find(|l| l.name == name).unwrap_or_else(|| panic!("no `{name}` in\n{functions}"));
    p.type_name(local.ty)
}

/// Rows of a statement in a function, its only report, and the statement after the fix,
/// which must compile.
fn generic_fixes(rows: &[(&str, &str, &str, &str, &str)]) {
    let around = |s: &str| format!("{PAIR}struct Point {{ x: Int }}\nfn use(p: Pair<Int, Int>) {{\n}}\nfn f(n: Int, take t: Text, p: Pair<Int, Bool>) {{\n{s}\n}}\n");
    for (wrong, code, message, fix, right) in rows {
        let text = around(wrong);
        let r = parse(&Source::new("t.vet", &text)).and_then(|ast| check_types(&ast)).expect_err(wrong);
        assert_eq!(r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref().unwrap_or(""))).collect::<Vec<_>>(), [(*code, *message, *fix)], "{wrong}");
        ok(&around(right));
    }
}

#[test]
fn pair_infers_its_types_from_its_fields() {
    let in_f = |s: &str| format!("fn f(n: Int, take t: Text) {{\n  {s}\n}}\n");
    for (value, ty) in [
        ("Pair { a: n, b: 1.5 }", "Pair<Int, Float>"),
        ("Pair { b: n, a: take t }", "Pair<Text, Int>"),
        ("Pair { a: Pair { a: 1, b: true }, b: [n; 2] }", "Pair<Pair<Int, Bool>, [Int; 2]>"),
        ("Pair { a: list [n], b: Option.Some { value: n } }", "Pair<List<Int>, Option<Int>>"),
        ("Either<Int, Text>.Left { value: 1 }", "Either<Int, Text>"),
    ] {
        assert_eq!(type_of("x", &in_f(&format!("let x = {value};"))), ty, "{value}");
    }
    // The position comes first, then the fields from the left to the right.
    ok(&format!("{PAIR}fn f() -> Pair<Option<Int>, List<Text>> {{\n  return Pair {{ a: Option.None, b: list [] }};\n}}\n"));
    ok(&format!("{PAIR}fn f(n: Int) -> Either<Int, Text> {{\n  if n > 1 {{\n    return Either.Neither;\n  }}\n  return Either.Left {{ value: 1 }};\n}}\n"));
    let same = "struct Same<T> { a: T, b: T, more: List<T> }\n";
    ok(&format!("{same}fn f() {{\n  let x = Same {{ a: Option<Int>.None, b: Option.None, more: list [] }};\n}}\n"));
    // A second type for the same `T`.
    let r = one(&format!("{same}fn f() {{\n  let x = Same {{ a: 1, b: \"\",\n    more: list [2] }};\n}}\n"), "C003", 3);
    assert_eq!(r.message, "expected `Int`, found `Text`");
}

#[test]
fn pair_with_types() {
    assert_eq!(type_of("x", "fn f() {\n  let x = Pair<Int, Bool> { a: 1, b: true };\n}\n"), "Pair<Int, Bool>");
    generic_fixes(&[
        ("  let x = Pair<Int, Bool> { a: 1, b: 2.0 };", "C003", "expected `Bool`, found `Float`", "", "  let x = Pair<Int, Bool> { a: 1, b: 2.0 > 1.0 };"),
        ("  use(Pair { a: 1, b: 2.0 });", "C003", "expected `Int`, found `Float`", "write `2`", "  use(Pair { a: 1, b: 2 });"),
        ("  let x = Pair<Int> { a: 1, b: 2 };", "C003", "`Pair` needs 2 types, found 1", "write `Pair<Int, Int>` with the right types", "  let x = Pair<Int, Int> { a: 1, b: 2 };"),
        ("  let x = Point<Int> { x: 1 };", "C003", "`Point` takes no types", "remove `<Int>`", "  let x = Point { x: 1 };"),
    ]);
}

/// Each fix is followed to the letter, because a wrong one costs an agent more than none.
#[test]
fn mistakes_with_generic_values_have_right_fixes() {
    generic_fixes(&[
        ("let x = Pair { a: 1 };", "C003", "`Pair` needs the field `b`", "write `Pair { a: .., b: .. }`", "let x = Pair { a: 1, b: 2 };"),
        ("let x = Pair<Int, Bool> { a: 1 };", "C003", "`Pair` needs the field `b`", "write `Pair<Int, Bool> { a: .., b: .. }`", "let x = Pair<Int, Bool> { a: 1, b: true };"),
        ("let x = Either<Int, Bool>.Left;", "C003", "`Either.Left` needs the field `value`", "write `Either<Int, Bool>.Left { value: .. }`", "let x = Either<Int, Bool>.Left { value: 1 };"),
        ("let x = Pair { a: 1, c: 2 };", "C002", "`Pair` has no field `c`", "the fields are `a`, `b`", "let x = Pair { a: 1, b: 2 };"),
        ("let x = Pair;", "C003", "`Pair` is a type, not a value", "write `Pair { a: .., b: .. }`", "let x = Pair { a: 1, b: 2 };"),
        ("let x = Pair(1, true);", "C003", "`Pair` is a struct, not a function", "write `Pair { a: .., b: .. }`", "let x = Pair { a: 1, b: true };"),
        ("let x = Either;", "C003", "`Either` is a type, not a value", "name a variant, for example `Either.Left`", "let x = Either<Int, Int>.Left { value: 1 };"),
        ("let x = Either { value: 1 };", "C003", "`Either` is not a struct", "name a variant, for example `Either.Left`", "let x = Either<Int, Int>.Left { value: 1 };"),
        ("let x = Either.Left { value: 1 };", "C019", "the type of `Either.Left` is not known here", "write `Either<Int, Int>.Left` with the right types", "let x = Either<Int, Int>.Left { value: 1 };"),
        ("let x = Either.Right { value: take t };", "C019", "the type of `Either.Right` is not known here", "write `Either<Int, Text>.Right` with the right types", "let x = Either<Int, Text>.Right { value: take t };"),
        ("let x = Either.Neither;", "C019", "the type of `Either.Neither` is not known here", "write `Either<Int, Int>.Neither` with the right types", "let x = Either<Int, Int>.Neither;"),
        // The braces are a second mistake, and the fix for the first one has none.
        ("let x = Either.Neither {};", "C019", "the type of `Either.Neither` is not known here", "write `Either<Int, Int>.Neither` with the right types", "let x = Either<Int, Int>.Neither;"),
        ("let x = Either<Int, Int>.Neither {};", "C001", "`Either.Neither` has no fields, so it has no braces", "write `Either<Int, Int>.Neither`", "let x = Either<Int, Int>.Neither;"),
        ("let x = Pair { a: Option.None, b: 2 };", "C019", "the type of `Option.None` is not known here", "write `Option<Int>.None` with the right type", "let x = Pair { a: Option<Int>.None, b: 2 };"),
        ("let x = Pair { a: missing, b: 2 };", "C002", "unknown name `missing`", "", "let x = Pair { a: 1, b: 2 };"),
        ("let x = Par { a: 1, b: 2 };", "C002", "unknown type `Par`", "did you mean `Pair`?", "let x = Pair { a: 1, b: 2 };"),
        ("let x = p.c;", "C002", "`Pair<Int, Bool>` has no field `c`", "the fields are `a`, `b`", "let x = p.b;"),
        ("let x = p == (Pair { a: 1, b: 2 });", "C003", "expected `Bool`, found `Int`", "", "let x = p == (Pair { a: 1, b: true });"),
        ("match n {\n  Either.Neither => { }\n  _ => { }\n}", "C003", "this `match` is on `Int`, but the case is a variant of `Either`", "", "match n {\n  1 => { }\n  _ => { }\n}"),
        // Rust, Go and TypeScript.
        ("let x = Pair::<Int, Bool> { a: 1, b: true };", "C001", "Vet has no `::`", "write `Pair<Int, Bool>`", "let x = Pair<Int, Bool> { a: 1, b: true };"),
        ("let x = Pair[Int, Bool] { a: 1, b: true };", "C001", "the types of a type stand between `<` and `>`", "write `Pair<Int, Bool>`", "let x = Pair<Int, Bool> { a: 1, b: true };"),
        ("let x = Either::<Int, Bool>::Left { value: 1 };", "C001", "Vet has no `::`", "write `Either<Int, Bool>.Left`", "let x = Either<Int, Bool>.Left { value: 1 };"),
        ("let x = Either<Int, Bool>::Neither;", "C001", "Vet has no `::`", "write `Either<Int, Bool>.Neither`", "let x = Either<Int, Bool>.Neither;"),
        ("use::<Int>(Pair { a: 1, b: 2 });", "C001", "Vet has no `::`", "remove `::<Int>`: the types follow from the arguments", "use(Pair { a: 1, b: 2 });"),
        ("let e = Either<Int, Bool>.Neither;\nmatch e {\n  Either::<Int, Bool>::Neither => { }\n  _ => { }\n}", "C001", "no types stand here: they follow from the value", "write `Either.Neither`", "let e = Either<Int, Bool>.Neither;\nmatch e {\n  Either.Neither => { }\n  _ => { }\n}"),
        ("let e = Either<Int, Bool>.Neither;\nmatch e {\n  Either<Int, Bool>.Left { value } => { }\n  _ => { }\n}", "C001", "no types stand here: they follow from the value", "write `Either.Left`", "let e = Either<Int, Bool>.Neither;\nmatch e {\n  Either.Left { value } => { }\n  _ => { }\n}"),
        // As for each literal in the head of a block.
        ("if p == Pair<Int, Bool> { a: 1, b: true } { }", "C001", "a struct literal here needs parentheses, because `{` starts a block", "wrap the literal in parentheses: `(Name { field: value })`", "if p == (Pair<Int, Bool> { a: 1, b: true }) { }"),
    ]);
    // Where only an error can stand, no types make the value right.
    for (function, message) in [
        ("fn f() errors E { fail Either.Neither; }", "`fail` needs an error, found `Either.Neither`"),
        ("fn f() errors E { fail Either.Left { value: 1 }; }", "`fail` needs an error, found `Either.Left { value: 1 }`"),
        ("fn f() errors E { fail Either<Int, Int>.Neither; }", "`fail` needs an error, found `Either<Int, Int>`"),
        ("fn f() errors E { fail Pair { a: 1, b: 2 }; }", "`fail` needs an error, found `Pair<Int, Int>`"),
        ("fn f() errors E example f() fails Either.Neither { fail E.A; }", "`Either` is an enum, not an error"),
        ("fn f() errors Pair { }", "`Pair` is not an error"),
    ] {
        let text = format!("{PAIR}error E {{ A }}\n{function}\n");
        assert_eq!(one(&text, "C003", 4).message, message, "{function}");
    }
    // A type without fields in the head of a block, and the literal in each head.
    let in_head = |head: &str| {
        let text = format!("{PAIR}fn f(p: Pair<Int, Bool>) {{ {head} }}\n");
        let r = parse(&Source::new("t.vet", &text)).expect_err(head);
        assert_eq!((r.len(), r[0].code), (1, "C001"), "{head}: {r:#?}");
        r[0].message.clone()
    };
    for head in ["if p == Pair<Int, Bool> { }", "while Pair<Int, Bool> { }"] {
        assert_eq!(in_head(head), "`Pair<Int, Bool>` is a type, not a value", "{head}");
    }
    for head in ["while p == Pair<Int, Bool> { a: 1, b: true } { }", "match Pair<Int, Bool> { a: 1, b: true } { _ => { } }", "for i in 0..Pair<Int, Bool> { a: 1, b: true }.a { }"] {
        assert_eq!(in_head(head), "a struct literal here needs parentheses, because `{` starts a block", "{head}");
    }
    // Comparisons are no types.
    let compare = "let a = n < n && n > (n);\n  let b = [n < n, n > n];\n  let c = Pair { a: n < n, b: n > n };\n  if n < n { }\n  while n > n { }";
    ok(&format!("{PAIR}fn f(n: Int) {{\n  {compare}\n}}\n"));
}

/// The declarations that agents know from Rust, Go and TypeScript.
#[test]
fn declarations_of_other_languages_have_right_fixes() {
    let more = "struct S<A> { a: A }\n";
    for (wrong, message, fix, right) in [
        ("struct P<T: Copy> { a: T }", "a type parameter is only a name", "write `<T>`", "struct P<T> { a: T }"),
        ("struct P<T: Copy + Into<Int>, U = Int> { a: T, b: U }", "a type parameter is only a name", "write `<T, U>`", "struct P<T, U> { a: T, b: U }"),
        ("struct P<T: Ord> { a: T }", "a type parameter is only a name", "write `<T>`", "struct P<T> { a: T }"),
        ("struct P<T> where T: Copy { a: T }", "only a function has `where`", "remove `where T: Copy`", "struct P<T> { a: T }"),
        ("enum P<T> where T: Order { A { a: T } }", "only a function has `where`", "remove `where T: Order`", "enum P<T> { A { a: T } }"),
        ("struct P[T, U] { a: T, b: U }", "type parameters stand between `<` and `>`", "write `<T, U>`", "struct P<T, U> { a: T, b: U }"),
        ("struct P<> { a: Int }", "`<>` needs at least one type parameter", "remove `<>`", "struct P { a: Int }"),
        ("error P<T> { A { value: T } }", "an `error` has no type parameters", "remove `<T>`, and give each field a type such as `Int` or `Text`", "error P { A { value: Int } }"),
        ("struct P { a: S::<Int> }", "Vet has no `::`", "write `S<Int>`", "struct P { a: S<Int> }"),
        ("struct P { a: S[Int] }", "Vet has no type of the form `S[Int]`", "write `S<Int>`", "struct P { a: S<Int> }"),
        ("struct P { a: Int[] }", "Vet has no type of the form `Int[]`", "write `List<Int>`", "struct P { a: List<Int> }"),
        ("struct P { a: Int[3] }", "Vet has no type of the form `Int[3]`", "write `[Int; 3]`", "struct P { a: [Int; 3] }"),
        // A length with a name. `Int<N>` would lead to `Int`: one number and no array.
        ("struct P { a: Int[N] }", "Vet has no type of the form `Int[N]`", "an array is `[Int; 3]`, and its length is a number", "struct P { a: [Int; 3] }"),
        ("struct P { a: Int[n + 1] }", "no `[` can follow a type", "an array is `[Int; 3]`, and its length is a number", "struct P { a: [Int; 3] }"),
        ("enum C { Red } struct P { a: C[Int] }", "Vet has no type of the form `C[Int]`", "an array is `[C; 3]`, and its length is a number", "enum C { Red } struct P { a: [C; 3] }"),
        ("struct Vector { x: Int } struct P { a: Vector[N] }", "Vet has no type of the form `Vector[N]`", "an array is `[Vector; 3]`, and its length is a number", "struct Vector { x: Int } struct P { a: [Vector; 3] }"),
        ("struct P<T> { a: T[N] }", "Vet has no type of the form `T[N]`", "an array is `[T; 3]`, and its length is a number", "struct P<T> { a: [T; 3] }"),
        ("struct P { a: S<Int>[N] }", "Vet has no type of the form `S<Int>[N]`", "an array is `[S<Int>; 3]`, and its length is a number", "struct P { a: [S<Int>; 3] }"),
        ("struct P { a: List[Int] }", "Vet has no type of the form `List[Int]`", "write `List<Int>`", "struct P { a: List<Int> }"),
        ("struct P { a: Option[Int] }", "Vet has no type of the form `Option[Int]`", "write `Option<Int>`", "struct P { a: Option<Int> }"),
        ("struct P { a: Optional[Int] }", "Vet has no type of the form `Optional[Int]`", "write `Option<Int>`", "struct P { a: Option<Int> }"),
        ("struct P { a: Array[Int] }", "Vet has no type of the form `Array[Int]`", "write `List<Int>`", "struct P { a: List<Int> }"),
        ("struct P<A, B,> { a: A, b: B }", "no `,` stands before the `>` of type parameters", "write `<A, B>`", "struct P<A, B> { a: A, b: B }"),
        ("struct P<\n  A,\n> { a: A }", "no `,` stands before the `>` of type parameters", "write `<A>`", "struct P<A> { a: A }"),
        ("impl<A> S<A> { }", "expected `fn`, `struct`, `enum` or `error`, found `impl`", "Vet has no `impl`: write each function at the top level, with the value as a parameter", "fn first(s: S<Int>) -> Int { return s.a; }"),
    ] {
        let r = parse(&Source::new("t.vet", &format!("{more}{wrong}\n"))).expect_err(wrong);
        assert_eq!((r[0].code, r[0].message.as_str(), r[0].fix.as_deref()), ("C001", message, Some(fix)), "{wrong}");
        assert_eq!(r.len(), 1, "{r:#?}");
        ok(&format!("{more}{right}\n"));
    }
    for (wrong, code, message) in [
        ("struct P<T> { a: T<Int> }", "C003", "`T` takes no types"),
        ("struct P<Int> { a: Int }", "C010", "`Int` is the name of a built-in type"),
        ("struct P<S> { a: S }", "C010", "the name `S` is already used on line 1"),
        ("struct P<T, T> { a: T }", "C010", "the type parameter `T` appears twice"),
        ("struct P<T> { a: U, b: T }", "C002", "unknown type `U`"),
        ("fn f(a: T) { }", "C002", "unknown type `T`"),
        ("fn f(a: S) { }", "C003", "`S` needs one type, found 0"),
        ("enum Option<T> { None, Some { value: T } }", "C010", "`Option` is the name of a built-in type"),
    ] {
        assert_eq!(one(&format!("{more}{wrong}\n"), code, 2).message, message, "{wrong}");
    }
    // A field without the types of its type. A C019 would lead to a type without `T`.
    let two = "struct D<A, B> { a: A, b: B }";
    for (wrong, message, fix, right) in [
        ("struct Q<T> { p: S }", "`S` needs one type, found 0", "write `S<T>` with the right type", "struct Q<T> { p: S<T> }"),
        ("struct Q<T> { p: [List; 2] }", "`List` needs one type, found 0", "write `List<T>` with the right type", "struct Q<T> { p: [List<T>; 2] }"),
        ("struct Q<T> { p: List<Option> }", "`Option` needs one type, found 0", "write `Option<T>` with the right type", "struct Q<T> { p: List<Option<T>> }"),
        ("struct Q<T, U> { p: D }", "`D` needs 2 types, found 0", "write `D<T, U>` with the right types", "struct Q<T, U> { p: D<T, U> }"),
        ("struct Q<T, U> { p: D<T> }", "`D` needs 2 types, found 1", "write `D<T, U>` with the right types", "struct Q<T, U> { p: D<T, U> }"),
        ("struct Q<T> { p: D }", "`D` needs 2 types, found 0", "write `D<T, T>` with the right types", "struct Q<T> { p: D<T, T> }"),
        ("struct Q { p: S }", "`S` needs one type, found 0", "write `S<Int>` with the right type", "struct Q { p: S<Int> }"),
    ] {
        let r = one(&format!("{more}{two} {wrong}\nfn f(n: Int) {{\n}}\n"), "C003", 2);
        assert_eq!((r.message.as_str(), r.fix.as_deref()), (message, Some(fix)), "{wrong}");
        ok(&format!("{more}{two} {right}\n"));
    }
    // After the declarations no parameter has a meaning.
    let r = one(&format!("{more}struct Q<T> {{ p: T }}\nfn f(a: S) {{ }}\n"), "C003", 3);
    assert_eq!(r.fix.as_deref(), Some("write `S<Int>` with the right type"));
}

/// The types that a field fixes, when the field wants more than a parameter alone.
#[test]
fn a_field_that_does_not_fit_shows_what_is_known() {
    let types = "struct One<T> { v: T }\nstruct Two<T> { v: T }\nstruct W<T> { a: One<T>, n: T }\nstruct Same<T> { p: Pair<T, T> }\n\
                 struct L<T> { a: [T; 2] }\nstruct Q<A, B> { first: A, p: Pair<A, B> }\nstruct Tray<T> { all: List<T> }\nstruct May<T> { it: Option<T>, n: Int }\n";
    let around = |s: &str| format!("{PAIR}{types}fn f(n: Int) {{\n  let x = {s};\n}}\n");
    for (wrong, message, fix, right) in [
        ("W { a: Two { v: 1 }, n: 2 }", "expected `One<T>`, found `Two<Int>`", "", "W { a: One { v: 1 }, n: 2 }"),
        ("Same { p: Pair { a: 1, b: \"\" } }", "expected `Pair<T, T>`, found `Pair<Int, Text>`", "", "Same { p: Pair { a: 1, b: 2 } }"),
        ("L { a: [1, 2, 3] }", "expected `[T; 2]`, found `[Int; 3]`", "", "L { a: [1, 2] }"),
        ("Q { first: 1, p: Pair { a: true, b: 2 } }", "expected `Pair<Int, B>`, found `Pair<Bool, Int>`", "", "Q { first: 1, p: Pair { a: 1, b: 2 } }"),
        ("Q { first: 1, p: 2 }", "expected `Pair<Int, B>`, found `Int`", "", "Q { first: 1, p: Pair { a: 1, b: 2 } }"),
        // The value fixes the type, so the fix can name the right form.
        ("Tray { all: [1, 2] }", "expected `List<Int>`, found `[Int; 2]`", "write `list [1, 2]`", "Tray { all: list [1, 2] }"),
        ("May { it: 1, n: 2 }", "expected `Option<Int>`, found `Int`", "write `Option.Some { value: 1 }`", "May { it: Option.Some { value: 1 }, n: 2 }"),
    ] {
        let r = one(&around(wrong), "C003", 12);
        assert_eq!((r.message.as_str(), r.fix.as_deref().unwrap_or("")), (message, fix), "{wrong}");
        ok(&around(right));
    }
}

/// A mistake that hides the wanted type is the only report: no value can follow from it.
#[test]
fn a_mistake_hides_the_types_that_follow_from_it() {
    for (function, line) in [
        ("fn f() -> Nope { return Either.Neither; }", 3),
        ("fn f() -> Pair<Int, Nope> { return Pair { a: Option.None, b: Either.Neither }; }", 3),
        ("fn f(e: Nope) { }\nfn g() { f(Either.Left { value: 1 }); }", 3),
        ("struct H { e: Nope }\nfn g() { let h = H { e: Either.Neither }; }", 3),
    ] {
        one(&format!("{PAIR}{function}\n"), "C002", line);
    }
}

/// A name that ends with `..` is no type, so no fix shows it, and two equal texts say why.
#[test]
fn a_type_with_a_cut_name_is_in_no_fix() {
    let long = "N".repeat(210);
    let types = format!("{PAIR}struct {long} {{ x: Int }}\nfn use(p: Pair<{long}, Int>) {{\n}}\n");
    let cut = format!("Pair<{}..>", "N".repeat(200));
    let r = one(&format!("{types}fn f(p: Pair<{long}, Bool>) {{\n  use(p);\n}}\n"), "C003", 7);
    assert_eq!((r.message, r.fix), (format!("expected `{cut}`, found `{cut}`, and the types differ after the `..`"), None));
    let r = one(&format!("{types}fn f(p: Pair<{long}, Bool>, q: Pair<{long}, Int>) {{\n  let same = p == q;\n}}\n"), "C003", 7);
    assert_eq!(r.message, format!("`==` needs the same type on both sides, found `{cut}` and `{cut}`, and the types differ after the `..`"));
    let r = one(&format!("{types}fn f(p: Pair<{long}, Bool>) {{\n  let x = Either.Left {{ value: p }};\n}}\n"), "C019", 7);
    assert_eq!((r.message.as_str(), r.fix), ("the type of `Either.Left` is not known here", None));
    // A long name that is whole stays in the fix.
    let r = one(&format!("{types}fn f(p: {long}) {{\n  let x = Either.Left {{ value: p }};\n}}\n"), "C019", 7);
    assert_eq!(r.fix, Some(format!("write `Either<{long}, Int>.Left` with the right types")));
}

/// O1 for a type with parameters: its contents decide.
#[test]
fn a_generic_type_is_owned_if_it_holds_something_owned() {
    let types = format!("{PAIR}struct Tray<T> {{ all: List<T>, last: T }}\n");
    for (ty, is_owned) in [
        ("Pair<Int, Int>", false),
        ("Pair<Int, Text>", true),
        ("Pair<Pair<Int, Bool>, [Float; 2]>", false),
        ("Pair<Int, Pair<Int, List<Int>>>", true),
        ("[Either<Int, Pair<Int, Int>>; 2]", false),
        ("Either<Int, Option<Text>>", true),
        ("Option<Pair<Int, Int>>", false),
        ("Tray<Int>", true),
    ] {
        let program = |word: &str, back: &str| format!("{types}fn f({word}x: {ty}) -> {ty} {{\n  let y = {back};\n  return y;\n}}\n");
        // Types in the fields of a declaration get their answer in another way.
        let inside = |word: &str| format!("fn f({word}x: Holder) -> Int {{\n  return 1;\n}}\nstruct Holder {{ x: {ty} }}\n{types}");
        if is_owned {
            ok(&program("take ", "take x"));
            ok(&program("read ", "copy(x)"));
            ok(&inside("read "));
            assert_eq!(errs(&program("", "x"))[0].code, "C021", "{ty}");
            assert_eq!(errs(&program("take ", "x"))[0].code, "C016", "{ty}");
            assert_eq!(errs(&inside(""))[0].code, "C021", "{ty}");
        } else {
            ok(&program("", "x"));
            ok(&inside(""));
            assert_eq!(errs(&program("read ", "x"))[0].code, "C021", "{ty}");
            assert_eq!(errs(&program("", "copy(x)"))[0].code, "C021", "{ty}");
            assert_eq!(errs(&inside("read "))[0].code, "C021", "{ty}");
        }
    }
}

/// Each program here would need far more memory or time than there is, or a deep stack.
#[test]
fn generic_types_have_limits() {
    let start = std::time::Instant::now();
    let used = |types: &str, ty: &str| format!("{types}\nfn f(read x: {ty}) -> Int {{\n  return 1;\n}}\n");
    let nested = |name: &str, levels: usize| format!("{}Int{}", format!("{name}<").repeat(levels), ">".repeat(levels));
    let twice = "struct P<T> { a: List<T>, b: List<T> }";
    ok(&used(twice, &nested("P", 95)));
    let r = one(&used(twice, &nested("P", 120)), "C013", 2);
    assert_eq!(r.message, "this type has more than 200 levels of types inside each other");
    // A type that is too large, also when only a list has it.
    let large = "struct P<T> { a: [T; 1000], b: Int }\nstruct Behind<T> { a: List<P<P<T>>>, b: Option<T> }";
    for ty in ["P<P<Int>>", "List<P<P<Int>>>", "Behind<Int>", "Option<Behind<Int>>"] {
        let r = one(&used(large, ty), "C013", 3);
        assert_eq!(r.message, "`P<P<Int>>` is larger than 1 MiB, the limit for one type", "{ty}");
    }
    ok(&used(large, "Behind<Bool>").replace("[T; 1000]", "[T; 100]"));
    // Large for each type, so the declaration has the report, and its uses have none.
    one(&used("struct P<T> { a: [[T; 65536]; 65536] }", "List<P<Int>>"), "C013", 1);
    // Two types for each one of the level before.
    let mut doubled = "struct X<T> { a: List<T> }\nstruct Y<T> { a: List<T>, n: Int }\nstruct L0<T> { a: T }\n".to_string();
    // The text of a type that has each type twice.
    let mut long = "struct Q<A, B> { a: List<A>, b: List<B> }\nstruct L0<T> { a: T }\n".to_string();
    for i in 1..=30 {
        doubled.push_str(&format!("struct L{i}<T> {{ a: L{0}<X<T>>, b: L{0}<Y<T>> }}\n", i - 1));
        long.push_str(&format!("struct L{i}<T> {{ a: L{}<Q<T, T>> }}\n", i - 1));
    }
    let r = errs(&used(&doubled, "L30<Int>"));
    assert_eq!((r.len(), r[0].code, r[0].message.as_str()), (1, "C013", "the program needs more than 10000 types that are made from types with parameters"));
    let p = ok(&used(&long, "L30<Int>"));
    let longest = p.structs.iter().map(|s| s.name.as_str()).max_by_key(|n| n.len()).unwrap();
    assert!(longest.len() < 210 && longest.ends_with("..>"), "{longest}");
    assert!(start.elapsed() < std::time::Duration::from_secs(10), "{:?}", start.elapsed());
}

#[test]
fn unused_type_parameter() {
    for (wrong, line, name, remove, right, used) in [
        ("struct S<T,\n  U> { a: T }\n", 2, "U", "write `<T>`", "struct S<T> { a: T }\n", "struct S<T, U> { a: T, b: U }\n"),
        ("struct S<A, T, B> { a: A, b: B }\n", 1, "T", "write `<A, B>`", "struct S<A, B> { a: A, b: B }\n", "struct S<A, T, B> { a: A, b: B, t: T }\n"),
        ("enum E<T> { A { n: Int }, B }\n", 1, "T", "remove `<T>`", "enum E { A { n: Int }, B }\n", "enum E<T> { A { n: T }, B }\n"),
    ] {
        let r = one(wrong, "C019", line);
        assert_eq!((r.message, r.fix), (format!("no field uses the type parameter `{name}`"), Some(format!("{remove}, or use `{name}` as the type of a field"))));
        ok(right);
        ok(used);
    }
    // One mistake gives one report, also when the type is used.
    one("struct S<T, U> { a: T }\nfn f(s: S<Int, Text>) -> Int {\n  let x = S { a: 1 };\n  return x.a;\n}\n", "C019", 1);
    ok("struct S<T, U> { a: List<[T; 2]>, b: Option<U> }\n");
}

/// Never a hang and never a stack overflow, on whatever way the type comes back.
#[test]
fn endless_type_is_c013() {
    let fix = "keep the values in a list and store an `Int` index here";
    for (types, path) in [
        ("struct A<T> { next: Option<A<Option<T>>> }", "`A` contains itself: A -> A"),
        ("struct A<T> { value: T, next: A<T> }", "`A` contains itself: A -> A"),
        ("struct A<T> { b: B<List<T>> } struct B<T> { a: Option<A<T>> }", "`A` contains itself: A -> B -> A"),
        ("struct A<T> { all: List<A<[T; 2]>> }", "`A` contains itself: A -> A"),
        ("enum A<T> { End { value: T }, More { a: Box<A<T>> } } struct Box<T> { x: T }", "`A` contains itself: A -> A"),
        ("struct S { a: Box<S> } struct Box<T> { x: T }", "`S` contains itself: S -> S"),
        ("struct Box<T> { x: T, s: S } struct S { a: Box<Int> }", "`Box` contains itself: Box -> S -> Box"),
    ] {
        // The report stays the only one when the type is used.
        let name = path.split('`').nth(1).unwrap();
        let ty = if name == "S" { "S".to_string() } else { format!("{name}<Int>") };
        for used in [String::new(), format!("struct Other {{ x: Option<{ty}> }}\nfn f(a: {ty}, read b: List<{ty}>) -> Int {{\n  let d = a;\n  return len(b);\n}}\n")] {
            let r = one(&format!("{types}\n{used}"), "C013", 1);
            assert_eq!((r.message.as_str(), r.fix.as_deref()), (path, Some(fix)), "{types}");
        }
    }
}

#[test]
fn error_has_no_type_parameters() {
    let r = parse(&Source::new("t.vet", "error E<T> { A { value: T } }")).expect_err("no parse");
    assert_eq!((r.len(), r[0].code, r[0].message.as_str()), (1, "C001", "an `error` has no type parameters"));
}

// ---------------------------------------------------------------- generic functions

/// Calls with several types, so that a report cannot come once for each of them.
const CALLS: &str = "fn calls() {\n  f(1);\n  f(\"a\");\n  f(1.5);\n  f(list [1]);\n}\n";

/// Rows of a program, its only report, and the program after the fix, which must compile.
/// The report is on line 1.
fn function_fixes(rows: &[(&str, &str, &str, &str, &str)]) {
    for (wrong, code, message, fix, right) in rows {
        let text = |program: &str| format!("{}\n{PAIR}", program.replace('\n', " "));
        let src = Source::new("t.vet", &text(wrong));
        let r = parse(&src).and_then(|ast| check_types(&ast)).expect_err(wrong);
        assert_eq!(r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref().unwrap_or(""), src.line_col(r.at.start).0)).collect::<Vec<_>>(), [(*code, *message, *fix, 1)], "{wrong}");
        ok(&text(right));
    }
}

/// O1 for a `T`. The reports are the same without a call, and with calls that use `Int`.
#[test]
fn t_is_owned_in_the_body() {
    let x = "`x` has the type `T`, which can be an owned type, so it is not copied here";
    let take = "write `take x` to give it away, or `copy(x)`";
    for (body, message, fix, right) in [
        ("fn f<T>(take x: T) { let a = x; }", x, take, "fn f<T>(take x: T) { let a = take x; }"),
        ("fn f<T>(read x: T) { let a = x; }", x, "write `copy(x)`", "fn f<T>(read x: T) { let a = copy(x); }"),
        ("fn f<T>(read x: T) -> T { return x; }", x, "write `copy(x)`", "fn f<T>(read x: T) -> T { return copy(x); }"),
        ("fn f<T>(take x: T) { let a = Pair { a: x, b: 1 }; }", x, take, "fn f<T>(take x: T) { let a = Pair { a: take x, b: 1 }; }"),
        ("fn f<T>(take x: T) { f(x); }", x, take, "fn f<T>(take x: T) { f(take x); }"),
        ("fn f<T>(read x: T) { let p = Pair { a: copy(x), b: 1 }; let q = p; }", "`p` has the type `Pair<T, Int>`, which can be an owned type, so it is not copied here", "write `take p` to give it away, or `copy(p)`", "fn f<T>(read x: T) { let p = Pair { a: copy(x), b: 1 }; let q = take p; }"),
        // Always owned, so this one does not depend on `T`.
        ("fn f<T>(read x: T) { let p = list [copy(x)]; let q = p; }", "`p` is owned, so it is not copied here", "write `take p` to give it away, or `copy(p)`", "fn f<T>(read x: T) { let p = list [copy(x)]; let q = copy(p); }"),
        ("fn f<T>(read x: T) { let p = Pair { a: copy(x), b: \"\" }; let q = p; }", "`p` is owned, so it is not copied here", "write `take p` to give it away, or `copy(p)`", "fn f<T>(read x: T) { let p = Pair { a: copy(x), b: \"\" }; let q = copy(p); }"),
    ] {
        for calls in ["", CALLS, "fn calls() {\n  f(1);\n}\n"] {
            function_fixes(&[(&format!("{body} {calls}"), "C016", message, fix, &format!("{right} {calls}"))]);
        }
    }
    let left = "fn f<T>(read left: List<T>, edit out: List<T>) { for i in 0..len(left) { push(edit out, #); } } fn g() { var a = list [1]; f(list [2], edit a); }";
    function_fixes(&[(&left.replace('#', "left[i]"), "C016", "`left[i]` has the type `T`, which can be an owned type, so it is not copied here", "write `copy(left[i])`", &left.replace('#', "copy(left[i])"))]);
    function_fixes(&[
        ("fn f<T>(x: T) { } fn g() { f(1); }", "C021", "`x` has the type `T`, which can be an owned type, so it needs a mode", "write `read x: ..` to look, `edit` to change it, or `take` to own it", "fn f<T>(read x: T) { } fn g() { f(1); }"),
        ("fn f<T>(x: Option<T>) { } fn g() { f(Option.Some { value: 1 }); }", "C021", "`x` has the type `Option<T>`, which can be an owned type, so it needs a mode", "write `read x: ..` to look, `edit` to change it, or `take` to own it", "fn f<T>(read x: Option<T>) { }"),
        ("fn f<T>(x: List<T>) { }", "C021", "the owned parameter `x` needs a mode", "write `read x: ..` to look, `edit` to change it, or `take` to own it", "fn f<T>(read x: List<T>) { }"),
        ("fn f<T>(take x: T) { let a = take x; let b = take x; } fn g() { f(1); }", "C017", "`x` was taken on line 1", "write `copy(x)` on line 1", "fn f<T>(take x: T) { let a = copy(x); let b = take x; }"),
        ("fn f<T>(edit x: T) { let a = take x; } fn g() { var n = 1; f(edit n); }", "C017", "`x` has no value at the end of `f`", "write `copy(x)` on line 1, or give `x` a new value first", "fn f<T>(edit x: T) { let a = copy(x); }"),
    ]);
}

/// The caller knows its type, so there the words follow from it and not from `T`.
#[test]
fn a_call_uses_the_words_of_its_own_type() {
    let around = |s: &str| format!("fn f(n: Int, take t: Text) {{ var m = n; var u = take t; {s} }} fn eat<T>(take x: T) {{ }} fn look<T>(read x: T) {{ }} fn change<T>(edit x: T) {{ }}");
    for right in ["eat(n); look(n); change(edit m);", "eat(take u);", "eat(copy(u)); look(u); change(edit u);", "eat(\"a\"); eat(5); look(list [1]);"] {
        ok(&around(right));
    }
    for (wrong, code, message, fix, right) in [
        ("eat(take n);", "C021", "`n` is plain, so it is copied", "remove `take`", "eat(n);"),
        ("eat(copy(n));", "C021", "`n` is plain, so it is copied", "remove `copy`", "eat(n);"),
        ("eat(edit m);", "C021", "`eat` does not change `m`", "remove `edit`", "eat(m);"),
        ("eat(edit u);", "C021", "`eat` takes `u`, and does not change it for the caller", "write `take u` to give it away, or `copy(u)`", "eat(take u);"),
        ("look(take n);", "C021", "`n` is plain, so it is copied", "remove `take`", "look(n);"),
        ("look(take u);", "C021", "`look` only looks at `u`, so `take` would throw it away", "remove `take`", "look(u);"),
        ("eat(u);", "C016", "`u` is owned, so it is not copied here", "write `take u` to give it away, or `copy(u)`", "eat(take u);"),
        ("change(m);", "C021", "`change` changes `m`", "write `edit m`", "change(edit m);"),
        ("eat();", "C003", "`eat` takes 1 argument, found 0", "the signature is `eat(take x: T)`", "eat(1);"),
    ] {
        function_fixes(&[(&around(wrong), code, message, fix, &around(right))]);
    }
}

/// T2 for a call: the arguments decide from the left to the right.
#[test]
fn arguments_give_the_types() {
    let tools = "fn id<T>(take x: T) -> T {\n  return x;\n}\nfn both<T>(take a: T, take b: T) -> List<T> {\n  return list [take a, take b];\n}\nfn pair<A, B>(take a: A, take b: B) -> Pair<A, B> {\n  return Pair { a: take a, b: take b };\n}\n\
                 fn first<T>(read xs: List<T>) -> Option<T> {\n  return Option.Some { value: copy(xs[0]) };\n}\nfn whole<T>(read x: Option<T>, read y: T) -> Pair<Option<T>, List<T>> {\n  return Pair { a: copy(x), b: list [copy(y)] };\n}\n";
    for (value, ty) in [
        ("id(1)", "Int"),
        ("id(id(\"a\"))", "Text"),
        ("id(id(pair(1, true)))", "Pair<Int, Bool>"),
        ("both(1, 2)", "List<Int>"),
        ("both(list [1], list [])", "List<List<Int>>"),
        ("both(Option.Some { value: 1 }, Option.None)", "List<Option<Int>>"),
        ("pair(pair(1, \"a\"), list [2.5])", "Pair<Pair<Int, Text>, List<Float>>"),
        ("first(list [1, 2])", "Option<Int>"),
        ("first(list [Pair { a: 1, b: 2 }])", "Option<Pair<Int, Int>>"),
        ("whole(Option.Some { value: 1 }, 2)", "Pair<Option<Int>, List<Int>>"),
        ("whole(first(list [\"a\"]), \"b\")", "Pair<Option<Text>, List<Text>>"),
        ("id([1, 2, 3])", "[Int; 3]"),
    ] {
        assert_eq!(type_of("x", &format!("fn f() {{\n  let x = {value};\n}}\n{tools}")), ty, "{value}");
    }
    // The position of the call helps where the arguments alone have no type.
    ok(&format!("{PAIR}{tools}fn f() -> List<Int> {{\n  return id(list []);\n}}\nfn g() -> Pair<Option<Int>, List<Text>> {{\n  return pair(Option.None, list []);\n}}\nfn h(take xs: List<Text>) {{\n}}\nfn i() {{\n  h(id(list []));\n  var x = 1.5;\n  x = id(2.5);\n}}\n"));
    // The same names in both functions, in another order.
    ok(&format!("{PAIR}{tools}fn turned<A, B>(take a: A, take b: B) -> Pair<B, A> {{\n  return pair(take b, take a);\n}}\nfn again<B, A>(take a: A, take b: B, n: Int) -> Pair<A, B> {{\n  if n > 0 {{\n    return again(take a, take b, n - 1);\n  }}\n  return turned(take b, take a);\n}}\nfn f() -> Pair<Int, Text> {{\n  return again(1, \"a\", 3);\n}}\n"));
    ok("fn f<A, B>(take a: A, take b: B, n: Int) {\n  if n > 0 {\n    f(take b, take a, n - 1);\n  }\n}\nfn g() {\n  f(1, \"a\", 3);\n}\n");
}

/// C003 for a second type, and C019 where nothing gives a type.
#[test]
fn one_type_for_one_name() {
    let around = |s: &str| format!("fn f(n: Int, x: Float, take t: Text, o: Option<Int>) {{ {s} }} fn both<T>(take a: T, take b: T) {{ }} fn put<T>(edit to: List<T>, take x: T) {{ }} fn look<T>(read xs: List<T>) {{ }} fn maybe<T>(read x: Option<T>) {{ }} fn pairs<A, B>(take a: A, take p: Pair<A, B>) {{ }} fn id<T>(take x: T) -> T {{ return x; }}");
    let int = "an earlier argument makes `T` = `Int`";
    for (wrong, code, message, fix, right) in [
        ("both(n, take t);", "C003", format!("expected `Int`, found `Text`: {int}"), "", "both(n, n);"),
        // A character is a number, so `'a'` would compile and mean something else.
        ("both(n, \"a\");", "C003", format!("expected `Int`, found `Text`: {int}"), "", "both(n, 2);"),
        ("both(x, n);", "C003", "expected `Float`, found `Int`: an earlier argument makes `T` = `Float`".to_string(), "write `to_float(n)`", "both(x, to_float(n));"),
        ("both(o, n);", "C003", "expected `Option<Int>`, found `Int`: an earlier argument makes `T` = `Option<Int>`".to_string(), "write `Option.Some { value: n }`", "both(o, Option.Some { value: n });"),
        ("var xs = list [1]; put(edit xs, take t);", "C003", format!("expected `Int`, found `Text`: {int}"), "", "var xs = list [1]; put(edit xs, 2);"),
        ("pairs(n, Pair { a: take t, b: 1 });", "C003", "expected `Pair<Int, B>`, found `Pair<Text, Int>`: an earlier argument makes `A` = `Int`".to_string(), "", "pairs(n, Pair { a: 1, b: 1 });"),
        ("look(n);", "C003", "expected `List<T>`, found `Int`".to_string(), "", "look(list [n]);"),
        ("look([1, 2]);", "C003", "expected `List<Int>`, found `[Int; 2]`".to_string(), "write `list [1, 2]`", "look(list [1, 2]);"),
        ("let a = [1, 2]; look(a);", "C003", "expected `List<Int>`, found `[Int; 2]`".to_string(), "write `a[0..len(a)]`", "let a = [1, 2]; look(a[0..len(a)]);"),
        ("maybe(n);", "C003", "expected `Option<Int>`, found `Int`".to_string(), "write `Option.Some { value: n }`", "maybe(Option.Some { value: n });"),
        ("look(list []);", "C019", "the element type of this list is not known".to_string(), "write `list<Int> []` with the right type", "look(list<Int> []);"),
        ("both(list [], list [1]);", "C019", "the element type of this list is not known".to_string(), "write `list<Int> []` with the right type", "both(list<Int> [], list [1]);"),
        ("maybe(Option.None);", "C019", NO_TYPE.to_string(), WITH_TYPE, "maybe(Option<Int>.None);"),
        ("let a = id(Option.None);", "C019", NO_TYPE.to_string(), WITH_TYPE, "let a = id(Option<Int>.None);"),
        ("var m = 1; m = id(\"a\");", "C003", "expected `Int`, found `Text`".to_string(), "", "var m = 1; m = id(2);"),
        ("both(missing, 1);", "C002", "unknown name `missing`".to_string(), "", "both(2, 1);"),
        ("look(missing);", "C002", "unknown name `missing`".to_string(), "", "look(list [1]);"),
    ] {
        function_fixes(&[(&around(wrong), code, &message, fix, &around(right))]);
    }
}

/// An earlier value and no declaration gave the `Int`. So `to_int(2.5)` and `'a'` would
/// compile and calculate with a number that nobody asked for.
#[test]
fn an_earlier_value_is_no_reason_to_round() {
    let around = |s: &str| {
        format!("struct Two<T> {{ a: T, b: T, n: Int }} struct Plain {{ n: Int }} fn pick<T>(take a: T, take b: T, first: Bool) -> T {{ if first {{ return a; }} return b; }} fn int(n: Int) -> Int {{ return n; }} fn f(n: Int, x: Float, ok: Bool) {{ {s} }}")
    };
    let found = "expected `Int`, found `Float`";
    let one = "write `1.0` instead of the earlier `1`";
    for (wrong, message, fix, right) in [
        ("let a = pick(1, 2.5, false);", "expected `Int`, found `Float`: an earlier argument makes `T` = `Int`", one, "let a = pick(1.0, 2.5, false);"),
        ("let a = pick(-1, 2.0, false);", "expected `Int`, found `Float`: an earlier argument makes `T` = `Int`", "write `-1.0` instead of the earlier `-1`", "let a = pick(-1.0, 2.0, false);"),
        ("let a = pick(n, x, false);", "expected `Int`, found `Float`: an earlier argument makes `T` = `Int`", "", "let a = pick(to_float(n), x, false);"),
        ("let a = pick(list [1], list [2.5], ok);", "expected `List<Int>`, found `List<Float>`: an earlier argument makes `T` = `List<Int>`", "","let a = pick(list [1.0], list [2.5], ok);"),
        ("let a = [1, 2.5];", found, one, "let a = [1.0, 2.5];"),
        ("let a = [1, -x];", found, one, "let a = [1.0, -x];"),
        ("let a = list [1, 2.5];", found, one, "let a = list [1.0, 2.5];"),
        ("let a = [[1], [2.5]];", "expected `[Int; 1]`, found `[Float; 1]`", "","let a = [[1.0], [2.5]];"),
        ("let a = [1, \"a\"];", "expected `Int`, found `Text`", "", "let a = [\"1\", \"a\"];"),
        ("let a = Two { a: 1, b: 2.5, n: 3 };", found, one, "let a = Two { a: 1.0, b: 2.5, n: 3 };"),
        ("let a = Two { n: 3, a: n, b: 2.5 };", found, "", "let a = Two { n: 3, a: to_float(n), b: 2.5 };"),
        ("let a = [Two { a: 1, b: 2, n: 3 }, Two { a: 2.5, b: 2, n: 3 }];", found, "", "let a = [Two { a: 1.0, b: 2.0, n: 3 }, Two { a: 2.5, b: 2.0, n: 3 }];"),
        ("let a = match ok { true => 1, false => 2.5 };", found, one, "let a = match ok { true => 1.0, false => 2.5 };"),
        // The other direction loses nothing.
        ("let a = [2.5, 1];", "expected `Float`, found `Int`", "write `1.0`", "let a = [2.5, 1.0];"),
        ("let a = pick(x, n, ok);", "expected `Float`, found `Int`: an earlier argument makes `T` = `Float`", "write `to_float(n)`", "let a = pick(x, to_float(n), ok);"),
        // Here somebody declared the `Int`.
        ("let a = [1, int(2.5)];", found, "write `to_int(2.5)`", "let a = [1, int(to_int(2.5))];"),
        ("let a = pick(1, int(x), ok);", found, "write `to_int(x)`", "let a = pick(1, int(to_int(x)), ok);"),
        ("let a = [Plain { n: 1 }, Plain { n: 2.5 }];", found, "write `to_int(2.5)`", "let a = [Plain { n: 1 }, Plain { n: to_int(2.5) }];"),
        ("let a = list<Int> [1, 2.5];", found, "write `to_int(2.5)`", "let a = list<Int> [1, to_int(2.5)];"),
        ("let a = Two { a: 1, b: 2, n: 2.5 };", found, "write `to_int(2.5)`", "let a = Two { a: 1, b: 2, n: to_int(2.5) };"),
        ("let a = [1, [2, 3][x]];", found, "write `to_int(x)`", "let a = [1, [2, 3][to_int(x)]];"),
        ("var a = 1; a = 2.5;", found, "write `to_int(2.5)`", "var a = 1; a = to_int(2.5);"),
    ] {
        function_fixes(&[(&around(wrong), "C003", message, fix, &around(right))]);
    }
    // The position wants numbers of the type `Float`, so the first one is wrong.
    let takes = |s: &str| format!("fn takes(a: [Float; 2]) {{ }} fn f() {{ takes({s}); }}");
    let r = parse(&Source::new("t.vet", &takes("[1, 2.5]"))).and_then(|ast| check_types(&ast)).expect_err("a mistake");
    assert_eq!(r.iter().filter_map(|r| r.fix.as_deref()).collect::<Vec<_>>(), [one], "{r:#?}");
    ok(&takes("[1.0, 2.5]"));
}

/// The position gives no type, and in a body with a `T` the value usually needs it.
#[test]
fn an_empty_value_in_a_generic_body_names_the_parameter() {
    let list = "the element type of this list is not known";
    function_fixes(&[
        ("fn f<T>(read x: T) -> List<T> { var out = list []; push(edit out, copy(x)); return out; }", "C019", list, "write `list<T> []` with the right type", "fn f<T>(read x: T) -> List<T> { var out = list<T> []; push(edit out, copy(x)); return out; }"),
        ("fn f<Key, V>(read x: Key, read y: V) { let a = list []; }", "C019", list, "write `list<Key> []` with the right type", "fn f<Key, V>(read x: Key, read y: V) { let a = list<Key> []; }"),
        ("fn f<T>(read x: T) { let a = Option.None; }", "C019", NO_TYPE, "write `Option<T>.None` with the right type", "fn f<T>(read x: T) { let a = Option<T>.None; }"),
        ("fn g<T>(read x: T) { } fn f(n: Int) { let a = list []; }", "C019", list, "write `list<Int> []` with the right type", "fn g<T>(read x: T) { } fn f(n: Int) { let a = list<Int> []; }"),
    ]);
}

/// The other arguments of a call with a mistake are still checked, but nobody knows which
/// type they need.
#[test]
fn arguments_of_a_wrong_call() {
    let two = |call: &str| format!("fn two<T>(read a: T, read b: List<T>) {{ }} fn f(n: Int) {{ {call} }}");
    function_fixes(&[
        (&two("two(Option.None);"), "C003", "`two` takes 2 arguments, found 1", "the signature is `two(read a: T, read b: List<T>)`", &two("two(n, list [1]);")),
        (&two("two(n, list [], list []);"), "C003", "`two` takes 2 arguments, found 3", "the signature is `two(read a: T, read b: List<T>)`", &two("two(n, list []);")),
        (&two("two(missing, list []);"), "C002", "unknown name `missing`", "", &two("two(n, list []);")),
        (&two("let p = Pair { a: missing, b: list [] };"), "C002", "unknown name `missing`", "", &two("let p = Pair { a: n, b: list<Int> [] };")),
    ]);
    // The mistake is in the function, so its calls have no report for `list []`.
    function_fixes(&[(
        "fn f<T>(read x: List<Int>) { } fn g() { f(list []); }", "C019", "no parameter of `f` uses the type parameter `T`",
        "remove `<T>`, or use `T` as the type of a parameter", "fn f(read x: List<Int>) { } fn g() { f(list []); }",
    )]);
    let wrong = two("two(missing, list [1 + true]);");
    let r = parse(&Source::new("t.vet", &wrong)).and_then(|ast| check_types(&ast)).expect_err("two mistakes");
    assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C002", "C003"], "{r:#?}");
}

#[test]
fn a_local_cannot_have_the_name_of_a_type_parameter() {
    let message = "`T` is a type parameter of this function";
    let other = "choose another name";
    function_fixes(&[
        ("fn f<T>(read x: T) { let T = 5; }", "C010", message, other, "fn f<T>(read x: T) { let t = 5; }"),
        ("fn f<T>(read x: T, T: Int) { }", "C010", message, other, "fn f<T>(read x: T, t: Int) { }"),
        ("fn f<T>(read x: T) { for T in 0..3 { } }", "C010", message, other, "fn f<T>(read x: T) { for t in 0..3 { } }"),
    ]);
    // In another function `T` is a free name.
    ok("fn f<T>(read x: T) { } fn g() { let T = 5; }");
}

/// T1, and names that another thing has.
#[test]
fn each_type_parameter_is_in_a_parameter() {
    function_fixes(&[
        ("fn f<T>(n: Int) { }", "C019", "no parameter of `f` uses the type parameter `T`", "remove `<T>`, or use `T` as the type of a parameter", "fn f(n: Int) { }"),
        ("fn f<T>() { } fn g() { f(); }", "C019", "no parameter of `f` uses the type parameter `T`", "remove `<T>`, or use `T` as the type of a parameter", "fn f<T>(read x: T) { }"),
        ("fn f<A, T, B>(read a: A, read b: List<[B; 2]>) { }", "C019", "no parameter of `f` uses the type parameter `T`", "write `<A, B>`, or use `T` as the type of a parameter", "fn f<A, B>(read a: A, read b: List<[B; 2]>) { }"),
        // Without `<T>` these would need another type too, so the fix has no code.
        ("fn f<T>() -> List<T> { return list []; } fn g() -> List<Int> { return f(); }", "C019", "no parameter of `f` uses the type parameter `T`", "a call never names types, so `T` must follow from an argument: use `T` as the type of a parameter, or write the right type for each `T` and remove `<T>`", "fn f() -> List<Int> { return list []; } fn g() -> List<Int> { return f(); }"),
        ("fn f<T>(n: Int) { let xs = list<T> []; }", "C019", "no parameter of `f` uses the type parameter `T`", "a call never names types, so `T` must follow from an argument: use `T` as the type of a parameter, or write the right type for each `T` and remove `<T>`", "fn f(n: Int) { let xs = list<Int> []; }"),
        ("fn f<T, T>(read x: T) { }", "C010", "the type parameter `T` appears twice", "choose another name", "fn f<T, U>(read x: T, read y: U) { }"),
        ("fn f<Int>(read x: Int) { }", "C010", "`Int` is the name of a built-in type", "choose another name", "fn f<T>(read x: T) { }"),
        // The name has two meanings, so no place that uses it has a report of its own.
        ("fn f<Int>(read a: Int) -> Int { let b = 1 + a; return 5; }", "C010", "`Int` is the name of a built-in type", "choose another name", "fn f<T>(read a: T) -> Int { let b = 1; return 5; }"),
        ("fn f<g>(read a: g) { } fn g() { f(1); }", "C010", "the name `g` is already used on line 1", "choose another name", "fn f<T>(read a: T) { } fn g() { f(1); }"),
        ("fn f<T>(read x: List) { } fn g() { f(list [1]); }", "C003", "`List` needs one type, found 0", "write `List<T>` with the right type", "fn f<T>(read x: List<T>) { } fn g() { f(list [1]); }"),
        ("fn f<T>(read x: T) { } fn g(read x: T) { }", "C002", "unknown type `T`", "", "fn f<T>(read x: T) { } fn g<T>(read x: T) { }"),
        ("fn f<T>(read x: T<Int>) { }", "C003", "`T` takes no types", "write `T`", "fn f<T>(read x: T) { }"),
        ("fn f<T>(read x: T) { let y = T; }", "C003", "`T` is a type, not a value", "", "fn f<T>(read x: T) { let y = copy(x); }"),
        ("fn f<T>(read x: T) { let y = T { a: 1 }; }", "C003", "`T` can be any type, so no literal makes a value of it", "take the value as a parameter", "fn f<T>(read x: T) { }"),
    ]);
    let r = one(&format!("{PAIR}fn f<Pair>(read x: Pair) {{ }}\n"), "C010", 3);
    assert_eq!(r.message, "the name `Pair` is already used on line 1");
    ok("fn f<T>(read x: T) {\n  let y = list<T> [];\n  let z = Option<T>.None;\n}\n");
}

#[test]
fn main_has_no_type_parameters() {
    function_fixes(&[
        ("fn main<T>() { }", "C015", "`main` cannot have type parameters", "remove `<T>`", "fn main() { }"),
        ("pub fn main<A, B>(read args: List<Text>) -> Int { return 0; }", "C015", "`main` cannot have type parameters", "remove `<A, B>`", "pub fn main(read args: List<Text>) -> Int { return 0; }"),
    ]);
    assert_eq!(codes("fn main<T>(read x: T) {\n}\n"), [("C015", 1), ("C015", 1)]);
}

/// A `T` can be any type, so only the caller can print it.
#[test]
fn print_of_t_is_c003() {
    let print = "`T` can be any type: let the caller make the text and pass it as another parameter, such as `read shown: Text`";
    let around = |s: &str| format!("fn f<T>(read x: T, read y: T, read o: Option<T>, read xs: List<T>, n: Int) effects Console {{ {s} print(n); }} fn g() effects Console {{ f(1, 2, Option.None, list [], 3); }}");
    let takes = |name: &str, what: &str, ty: &str| format!("`{name}` takes {what}, not `{ty}`");
    let printable = "an `Int`, a `Float`, a `Bool` or a text";
    for (wrong, message, fix) in [
        ("print(x);", takes("print", printable, "T"), print),
        ("write(x);", takes("write", printable, "T"), print),
        ("print_error(x);", takes("print_error", printable, "T"), print),
        ("let s = to_text(x);", takes("to_text", "an `Int`, a `Float` or a `Bool`", "T"), print),
        ("print(xs[0]);", takes("print", printable, "T"), print),
        ("print(len(x));", takes("len", "an array, a list or a text", "T"), ""),
        // No `where` makes these right.
        ("let b = x == 1;", "`==` needs the same type on both sides, found `T` and `Int`".to_string(), "`T` can be any type: compare with another `T`, such as a parameter `read other: T`"),
        ("let b = 1 == x;", "`==` needs the same type on both sides, found `Int` and `T`".to_string(), "`T` can be any type: compare with another `T`, such as a parameter `read other: T`"),
        ("let b = xs < xs;", "`<` works on `Int`, `Float` and `Text`, not on `List<T>`".to_string(), ""),
        ("let b = x + y;", "`+` works on `Int` and `Float`, not on `T`".to_string(), ""),
        ("match x { _ => { } }", "`match` works on `Int`, `Bool`, texts, enums and errors, not on `T`".to_string(), ""),
        ("let b = x.a;", "`T` has no fields".to_string(), ""),
        ("for a in x { }", "`for` goes over a list, a text or a range such as `0..10`, not over `T`".to_string(), ""),
        ("let b = [x; 3];", "an owned value cannot be repeated".to_string(), "write each element"),
    ] {
        function_fixes(&[(&around(wrong), "C003", &message, fix, &around(""))]);
    }
    // `!= Option.None` needs a type with `==`, so a `match` tells whether there is a value.
    let is_some = "write `match o { Option.None => false, _ => true }`";
    let equal = |op: &str| format!("`{op}` on `Option<T>` needs `Equal` for `T`");
    for (wrong, code, message, fix, right) in [
        ("if o { }", "C003", "expected `Bool`, found `Option<T>`".to_string(), is_some, "if match o { Option.None => false, _ => true } { }"),
        ("let b = !o;", "C003", "expected `Bool`, found `Option<T>`".to_string(), is_some, "let b = !match o { Option.None => false, _ => true };"),
        ("let b = n > 0 && !o;", "C003", "expected `Bool`, found `Option<T>`".to_string(), is_some, "let b = n > 0 && !match o { Option.None => false, _ => true };"),
        ("let b = o != Option.None && n > 0;", "C020", equal("!="), is_some, "let b = match o { Option.None => false, _ => true } && n > 0;"),
        ("let b = o == Option.None;", "C020", equal("=="), "write `match o { Option.None => true, _ => false }`", "let b = match o { Option.None => true, _ => false };"),
        ("let b = o != Option.None;", "C020", equal("!="), is_some, "let b = match o { Option.None => false, _ => true };"),
    ] {
        function_fixes(&[(&around(wrong), code, &message, fix, &around(right))]);
    }
    // With the ability, the comparison is right.
    ok(&format!("{}{PAIR}", around("let b = o == Option.None || Option.Some { value: copy(x) } != o;").replace("n: Int)", "n: Int) where T: Equal")));
}

/// `f` with these clauses and this body, and calls that fit each ability.
fn comparing(clauses: &str, body: &str) -> String {
    format!("fn f<T, U>(read x: T, read y: T, read u: U, read xs: List<T>, read p: Pair<T, U>) -> Bool {clauses} {{ {body} }} fn g() {{ let a = f(1, 2, \"a\", list [3], Pair {{ a: 1, b: \"a\" }}); }}")
}

/// T3 and row P3: the report has the whole `where` line that the function needs, so its
/// first fix is also the last one.
#[test]
fn c020_gives_the_where_line() {
    let add = |line: &str| format!("add `{line}` to the signature of `f`");
    let t_equal = add("where T: Equal");
    let t_order = add("where T: Order");
    for (body, message, fix, line) in [
        ("return x == y;", "`==` on `T` needs `Equal`", &t_equal, "where T: Equal"),
        ("return x != y;", "`!=` on `T` needs `Equal`", &t_equal, "where T: Equal"),
        ("return x < y;", "`<` on `T` needs `Order`", &t_order, "where T: Order"),
        ("return x >= xs[0];", "`>=` on `T` needs `Order`", &t_order, "where T: Order"),
        ("return xs == xs;", "`==` on `List<T>` needs `Equal` for `T`", &t_equal, "where T: Equal"),
        ("return xs[0..1] == xs;", "`==` on `List<T>` needs `Equal` for `T`", &t_equal, "where T: Equal"),
        ("return Option.Some { value: copy(x) } == Option.Some { value: copy(y) };", "`==` on `Option<T>` needs `Equal` for `T`", &t_equal, "where T: Equal"),
        ("return p == p;", "`==` on `Pair<T, U>` needs `Equal` for `T` and `U`", &add("where T: Equal, U: Equal"), "where T: Equal, U: Equal"),
        ("return [copy(u)] == [copy(u)];", "`==` on `[U; 1]` needs `Equal` for `U`", &add("where U: Equal"), "where U: Equal"),
        // The strongest need of all places.
        ("let a = x == y; let b = xs == xs; return x < y;", "`<` on `T` needs `Order`", &t_order, "where T: Order"),
        ("let a = x < y; let b = x > y; return x == y;", "`<` on `T` needs `Order`", &t_order, "where T: Order"),
    ] {
        function_fixes(&[(&comparing("", body), "C020", message, fix, &comparing(line, body))]);
    }
    // Two type parameters are two mistakes with one line for both.
    let both = "return x < y && u == u;";
    let r = errs(&format!("{}{PAIR}", comparing("", both)));
    let fix = add("where T: Order, U: Equal");
    assert_eq!(r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref())).collect::<Vec<_>>(), [("C020", "`<` on `T` needs `Order`", Some(fix.as_str())), ("C020", "`==` on `U` needs `Equal`", Some(fix.as_str()))]);
    ok(&format!("{}{PAIR}", comparing("where T: Order, U: Equal", both)));
    // A line that is there changes, and all other clauses follow it.
    let less = "return x < y;";
    for (before, fix, after) in [
        ("where T: Equal", "write `where T: Order` instead of `where T: Equal`", "where T: Order"),
        ("where U: Order", "write `where U: Order, T: Order` instead of `where U: Order`", "where U: Order, T: Order"),
        ("where U: Equal, T: Equal requires len(xs) > 0", "write `where U: Equal, T: Order` instead of `where U: Equal, T: Equal`", "where U: Equal, T: Order requires len(xs) > 0"),
        ("debug requires len(xs) > 0", "add `where T: Order` to the signature of `f`, before its other clauses", "where T: Order debug requires len(xs) > 0"),
    ] {
        function_fixes(&[(&comparing(before, less), "C020", "`<` on `T` needs `Order`", fix, &comparing(after, less))]);
    }
    // `Order` gives `==` too, and a clause can compare.
    ok(&format!("{}{PAIR}", comparing("where T: Order requires x == y ensures result == (x <= y) && xs == xs", less)));
    function_fixes(&[(&comparing("ensures x == y", "return true;"), "C020", "`==` on `T` needs `Equal`", "add `where T: Equal` to the signature of `f`, before its other clauses", &comparing("where T: Equal ensures x == y", "return true;"))]);
    // A side without a type can be right, so its own report is the only one.
    for unknown in ["missing < x", "x < missing", "missing == x", "xs != missing"] {
        one(&format!("fn f<T>(read x: T, read xs: List<T>) -> Bool {{\n  return {unknown};\n}}\n"), "C002", 2);
    }
    // Two functions with the same name for a type parameter have nothing to do with each other.
    let r = one("fn f<T>(read x: T) -> Bool\n  where T: Order\n{\n  return x < x;\n}\nfn g<T>(read x: T) -> Bool {\n  return x < x;\n}\n", "C020", 7);
    assert_eq!((r.func.as_deref(), r.fix.as_deref()), (Some("g"), Some("add `where T: Order` to the signature of `g`")));
}

/// A call needs what the called function needs, from the types of its own function.
#[test]
fn c020_at_a_call() {
    let tools = "fn most<T>(read xs: List<T>) -> T where T: Order { return copy(xs[0]); } fn same<A, B>(read a: A, read b: B, read c: B) -> Bool where B: Equal { return b == c; } ";
    let f = |clauses: &str, body: &str| format!("{tools}fn f<T, U>(read xs: List<T>, read x: T, read u: U) {clauses} {{ {body} }} fn g() {{ f(list [1], 2, \"a\"); }}");
    let add = |line: &str| format!("add `{line}` to the signature of `f`");
    for (body, message, fix, line) in [
        ("let a = most(xs);", "`most` needs `Order` for `T`", add("where T: Order"), "where T: Order"),
        ("let a = most(list [copy(u)]);", "`most` needs `Order` for `T`, which is `U` here", add("where U: Order"), "where U: Order"),
        ("let a = same(1, x, x);", "`same` needs `Equal` for `B`, which is `T` here", add("where T: Equal"), "where T: Equal"),
        ("let a = same(1, xs, xs);", "`same` needs `Equal` for `B`, which is `List<T>` here", add("where T: Equal"), "where T: Equal"),
        ("let a = same(x, u, u);", "`same` needs `Equal` for `B`, which is `U` here", add("where U: Equal"), "where U: Equal"),
        ("let a = same(x, Pair { a: copy(x), b: copy(u) }, Pair { a: copy(x), b: copy(u) });", "`same` needs `Equal` for `B`, which is `Pair<T, U>` here", add("where T: Equal, U: Equal"), "where T: Equal, U: Equal"),
    ] {
        function_fixes(&[(&f("", body), "C020", message, &fix, &f(line, body))]);
    }
    function_fixes(&[(&f("where T: Equal", "let a = most(xs);"), "C020", "`most` needs `Order` for `T`", "write `where T: Order` instead of `where T: Equal`", &f("where T: Order", "let a = most(xs);"))]);
    ok(&format!("{}{PAIR}", f("where T: Order", "let a = same(1, x, x) && x == most(xs);")));
    // Each type has `Equal`.
    ok(&format!("{tools}fn g() {{ let a = same(1, Pair {{ a: 1, b: list [\"a\"] }}, Pair {{ a: 1, b: list [\"b\"] }}) || same(1, true, false) || same(1, [1.5], [1.5]); let b = most(list [1]); let c = most(list [1.5]); let d = most(list [\"a\"]); }}{PAIR}"));
    // A function that calls itself.
    ok("fn f<T>(take x: T, n: Int) -> Bool where T: Order { if n > 0 { return f(copy(x), n - 1); } return x < x; }");
    // Before the function that it calls.
    one("fn f<T>(read x: T) -> Bool {\n  return g(x);\n}\nfn g<U>(read x: U) -> Bool\n  where U: Order\n{\n  return x < x;\n}\n", "C020", 2);
}

/// Only `Int`, `Float` and `Text` have an order, and no `where` gives one to another type.
#[test]
fn a_type_without_an_order_is_c020() {
    let types = "enum Kind { A, B } struct Item { name: List<Int>, price: Int } struct Box { kind: Kind }\n";
    let most = "fn most<T>(read xs: List<T>) -> T where T: Order { return copy(xs[0]); }\n";
    let decide = "decide there which value comes first";
    for (value, ty, how) in [
        ("Item { name: list [], price: 1 }", "Item", "compare a field there, such as `price`"),
        ("Box { kind: Kind.A }", "Box", decide),
        ("Kind.A", "Kind", decide),
        ("true", "Bool", decide),
        ("list [1]", "List<Int>", decide),
        ("Option.Some { value: 1 }", "Option<Int>", decide),
    ] {
        let r = one(&format!("{types}{most}fn g() {{\n  let a = most(list [{value}]);\n}}\n"), "C020", 4);
        let fix = format!("only `Int`, `Float` and `Text` have an order: write a function such as `most` for `{ty}`, and {how}");
        assert_eq!((r.message, r.fix), (format!("`most` needs `Order` for `T`, but `{ty}` has none"), Some(fix)));
    }
    // Also a list of a `T` with an order, and in an example.
    let r = one(&format!("{most}fn g<T>(read xs: List<T>)\n  where T: Order\n{{\n  let a = most(list [copy(xs)]);\n}}\n"), "C020", 5);
    assert_eq!(r.message, "`most` needs `Order` for `T`, but `List<T>` has none");
    one("fn most<T>(read xs: List<T>) -> T\n  where T: Order\n  example most(list [true]) == true\n{\n  return copy(xs[0]);\n}\n", "C020", 3);
    // A mistake in the argument is one mistake.
    one(&format!("{most}fn g() {{\n  let a = most(missing);\n}}\n"), "C002", 3);
}

/// The strongest ability stays, because `Order` also gives `==`.
#[test]
fn one_ability_for_one_name() {
    let f = |clause: &str| format!("fn f<T, U>(read x: T, read y: U) {clause} {{ }}");
    let message = "`T` appears twice in this `where`: one name has one ability";
    for (wrong, right) in [
        ("where T: Equal, T: Order", "where T: Order"),
        ("where T: Order, T: Equal", "where T: Order"),
        ("where T: Equal, U: Equal, T: Equal", "where T: Equal, U: Equal"),
    ] {
        function_fixes(&[(&f(wrong), "C010", message, &format!("write `{right}`"), &f(right))]);
    }
}

/// What agents write for an ability. Each fix is the whole line, and it compiles.
#[test]
fn abilities_of_other_languages_have_right_fixes() {
    let f = |clause: &str| format!("fn f<T, U>(read x: T, read y: U) {clause} {{ }}");
    let order = "write `where T: Order`";
    let equal = "write `where T: Equal`";
    let unknown = |name: &str| format!("unknown ability `{name}`");
    for (wrong, code, message, fix, right) in [
        ("where T: Ord", "C002", unknown("Ord"), order, "where T: Order"),
        ("where T: PartialOrd", "C002", unknown("PartialOrd"), order, "where T: Order"),
        ("where T: Comparable", "C002", unknown("Comparable"), order, "where T: Order"),
        ("where T: Eq", "C002", unknown("Eq"), equal, "where T: Equal"),
        ("where T: comparable", "C002", unknown("comparable"), equal, "where T: Equal"),
        ("where T: Copy", "C002", unknown("Copy"), "remove `where T: Copy`", ""),
        ("where T: Display", "C002", unknown("Display"), "remove `where T: Display`, and let the caller make the text of a `T`", ""),
        ("where T: Copy, U: Eq", "C002", unknown("Copy"), "write `where U: Equal`", "where U: Equal"),
        ("where T: Ord, U: Equal requires true", "C002", unknown("Ord"), "write `where T: Order, U: Equal`", "where T: Order, U: Equal requires true"),
        ("where T: PartialOrd + Clone", "C001", "a type parameter has one ability".to_string(), order, "where T: Order"),
        ("where T: Clone + Copy", "C001", "a type parameter has one ability".to_string(), "remove `where T: Clone + Copy`", ""),
        ("where T: Equal + Order, U: Eq + Hash", "C001", "a type parameter has one ability".to_string(), "write `where T: Order, U: Equal`", "where T: Order, U: Equal"),
        ("where T: Comparable<T>", "C001", "an ability is only a name".to_string(), order, "where T: Order"),
        ("where T: cmp.Ordered", "C001", "an ability is only a name".to_string(), order, "where T: Order"),
        ("where T: order", "C002", unknown("order"), order, "where T: Order"),
        ("where T: equal", "C002", unknown("equal"), equal, "where T: Equal"),
        ("where T: Order;", "C001", "no `;` stands in a `where`".to_string(), "remove `;`", "where T: Order"),
        ("where T: Order; requires true", "C001", "no `;` stands in a `where`".to_string(), "remove `;`", "where T: Order requires true"),
        ("where T: Order; U: Order", "C001", "no `;` stands in a `where`".to_string(), "separate the names with `,`: write `,` instead of `;`", "where T: Order, U: Order"),
        ("where T: Order && U: Order", "C001", "no `&&` stands in a `where`".to_string(), "separate the names with `,`: write `,` instead of `&&`", "where T: Order, U: Order"),
        ("where T: Order,", "C001", "no `,` stands at the end of `where`".to_string(), order, "where T: Order"),
        ("where T: Ord, requires true", "C001", "no `,` stands at the end of `where`".to_string(), order, "where T: Order requires true"),
    ] {
        function_fixes(&[(&f(wrong), code, &message, fix, &f(right))]);
    }
    // Nobody knows what the writer means.
    let words = "the abilities are `Equal` for `==`, and `Order` for `==` and `<`: write one of them, such as `where T: Order`";
    for (wrong, code, message) in [("where T: Number", "C002", unknown("Number")), ("where T: Iterator<Int>", "C001", "an ability is only a name".to_string()), ("where T: Fn(Int) -> Int", "C001", "an ability is only a name".to_string())] {
        function_fixes(&[(&f(wrong), code, &message, words, &f(""))]);
    }
    let form = "write the name of a type parameter, `:` and its ability, as in `where T: Order`";
    for (wrong, message) in [
        ("where T Order", "expected `:`, found `Order`"),
        ("where Order<T>", "expected `:`, found `<`"),
        ("where List<T>: Equal", "expected `:`, found `<`"),
        ("where", "expected a name, found `{`"),
        ("where T:", "expected a name, found `{`"),
    ] {
        function_fixes(&[(&f(wrong), "C001", message, form, &f("where T: Order"))]);
    }
    // The body has no second report about the same mistake, and neither has a call.
    let body = |line: &str| format!("fn f<T>(read x: T) -> Bool {line} {{ return x < x && list [copy(x)] == list []; }} fn g() {{ let a = f(true) || f(1); }}");
    for (wrong, fix) in [("where T: Ord", order), ("where T: Copy", "remove `where T: Copy`"), ("where T: Number", words)] {
        let r = errs(&body(wrong));
        assert_eq!((r.len(), r[0].code, r[0].fix.as_deref()), (1, "C002", Some(fix)), "{r:#?}");
    }
}

/// The name in `where` must be a type parameter of this function.
#[test]
fn an_unknown_name_in_where() {
    let unknown = |name: &str| format!("unknown type parameter `{name}`");
    for (wrong, name, fix, right) in [
        ("fn f(n: Int) where T: Order { }", "T", "remove `where T: Order`: `f` has no type parameters", "fn f(n: Int) { }"),
        ("fn f(n: Int) where Int: Order { }", "Int", "remove `where Int: Order`: `f` has no type parameters", "fn f(n: Int) { }"),
        ("fn f(read x: List<T>) where T: Order { }", "T", "write `f<T>`", "fn f<T>(read x: List<T>) where T: Order { }"),
        ("fn f(read k: K, read v: List<V>) where K: Equal, V: Order { }", "K", "write `f<K, V>`", "fn f<K, V>(read k: K, read v: List<V>) where K: Equal, V: Order { }"),
        ("fn f<T>(read x: T, read k: K, read v: V) where K: Equal, T: Equal, V: Order { }", "K", "write `f<T, K, V>`", "fn f<T, K, V>(read x: T, read k: K, read v: V) where K: Equal, T: Equal, V: Order { }"),
        ("fn f<T>(read x: List<T>, read y: U) where U: Order { }", "U","write `f<T, U>`", "fn f<T, U>(read x: List<T>, read y: U) where U: Order { }"),
        ("fn f<T>(read x: T) where U: Order { }", "U", "write `where T: Order`", "fn f<T>(read x: T) where T: Order { }"),
        ("fn f<T>(read x: T, n: Int) where T: Order, Int: Order { }", "Int", "write `where T: Order`", "fn f<T>(read x: T, n: Int) where T: Order { }"),
        ("fn f<T>(read x: T, n: Int) where Int: Order { }", "Int", "remove `where Int: Order`", "fn f<T>(read x: T, n: Int) { }"),
        ("fn f<A, B>(read x: A, read y: B) where U: Order { }", "U", "the type parameters of `f` are `A` and `B`", "fn f<A, B>(read x: A, read y: B) where A: Order { }"),
        ("fn main() where T: Order { }", "T", "remove `where T: Order`: `main` has no type parameters", "fn main() { }"),
    ] {
        function_fixes(&[(wrong, "C002", &unknown(name), fix, right)]);
    }
    // The first mistake has the report, and it does not hide the type of the second one.
    assert_eq!(codes("fn f<T>(read x: T,\n  read y: U)\n  where T: Ord, U: Ord\n{\n}\n"), [("C002", 2), ("C002", 3)]);
    // The body and the calls say nothing about the missing declaration.
    one("fn f(read xs: List<T>) -> T\n  where T: Order\n{\n  if xs[0] < xs[1] {\n    return copy(xs[0]);\n  }\n  return copy(xs[1]);\n}\nfn g() -> Int {\n  return f(list [1, 2]);\n}\n", "C002", 2);
}

/// T5: never a hang, on whatever way the types grow. Each call that makes a type larger and
/// leads back to itself has a report, also when nobody calls the function.
#[test]
fn endless_types_are_c013() {
    let start = std::time::Instant::now();
    let main = "fn main() {\n  f(1);\n}\n";
    for (functions, name, lines) in [
        ("fn f<T>(take x: T) {\n  f(Pair { a: take x, b: 1 });\n}\n", "f", &[2][..]),
        ("fn f<T>(take x: T) {\n  f(Pair { a: copy(x), b: 1 });\n  f(Pair { a: copy(x), b: 1.5 });\n}\n", "f", &[2, 3]),
        ("fn f<T>(take x: T) {\n  f(list [take x]);\n}\n", "f", &[2]),
        ("fn f<T>(take x: T) {\n  f(Option.Some { value: take x });\n}\n", "f", &[2]),
        ("fn f<T>(take x: T) {\n  f([copy(x), take x]);\n}\n", "f", &[2]),
        ("fn f<T>(take x: T) {\n  g(take x);\n}\nfn g<T>(take x: T) {\n  f(Pair { a: 1, b: take x });\n}\n", "g", &[5]),
        ("fn f<T>(take x: T) {\n  g(take x);\n}\nfn g<U>(take x: U) {\n  h(1, take x);\n}\nfn h<A, B>(take a: A, take b: B) {\n  f(Pair { a: take a, b: take b });\n}\n", "h", &[8]),
        ("fn f<T>(take x: T) {\n  let y = wrap(take x);\n}\nfn wrap<T>(take x: T) -> List<T> {\n  let more = wrap(list [copy(x)]);\n  return list [take x];\n}\n", "wrap", &[5]),
        // Only one of two parameters grows, and only every second time.
        ("fn f<A, B>(take a: A, take b: B) {\n  f(list [take b], take a);\n}\nfn g() {\n  f(1, 2);\n}\n", "f", &[2]),
    ] {
        for main in [main, ""] {
            if main.is_empty() || !functions.contains("<A, B>(take a: A, take b: B) {\n  f(list") {
                let r = errs(&format!("{functions}{main}{PAIR}"));
                let src = Source::new("t.vet", functions);
                assert!(r.iter().all(|r| (r.code, r.message.as_str(), r.func.as_deref()) == ("C013", "this call needs endless many types", Some(name))), "{r:#?}");
                assert_eq!(r[0].fix.as_deref(), Some("give this call values of the types that its own function has, or use a loop"));
                assert_eq!(r.iter().map(|r| src.line_col(r.at.start).0).collect::<Vec<_>>(), lines, "{functions}");
            }
        }
    }
    // The types come back, or do not come from the parameter, so there is an end.
    ok("fn f<A, B>(take a: A, take b: B, n: Int) {\n  if n > 0 {\n    f(take b, 1, n - 1);\n    f(list [1], list [2], n - 1);\n  }\n}\nfn main() {\n  f(\"a\", true, 5);\n}\n");
    // Larger on a way that no copy goes twice.
    ok("fn f<T>(take x: T, n: Int) {\n  if n > 0 {\n    f(copy(x), n - 1);\n  }\n  g(list [take x]);\n}\nfn g<T>(take x: T) {\n}\nfn main() {\n  f(\"a\", 5);\n}\n");
    assert!(start.elapsed() < std::time::Duration::from_secs(20), "{:?}", start.elapsed());
}

/// A type that is too large only for the types of one call.
#[test]
fn a_large_type_in_a_copy_has_its_report_at_the_call() {
    let program = "fn f<T>(read x: T) {\n  let a = list<[T; 1000]> [];\n}\nfn g(x: [Int; 200], y: [Bool; 2]) {\n  f(1);\n  f(y);\n  #\n}\n";
    ok(&program.replace('#', ""));
    let r = one(&program.replace('#', "f(x);"), "C013", 7);
    assert_eq!(r.message, "`f` cannot have `T` = `[Int; 200]`: `[[Int; 200]; 1000]` is larger than 1 MiB, the limit for one type");
    assert_eq!((r.func.as_deref(), r.fix.as_deref()), (Some("g"), Some("use at most 655 elements of `[Int; 200]`")));
    // In the signature.
    let r = one("fn f<T>(read x: List<[T; 1000]>) {\n}\nfn g(read x: List<[[Int; 200]; 1000]>) {\n}\n", "C013", 3);
    assert_eq!(r.message, "`[[Int; 200]; 1000]` is larger than 1 MiB, the limit for one type");
    let r = one("fn f<T>(read x: T) -> List<[T; 1000]> {\n  return list [];\n}\nfn g(x: [Int; 200]) {\n  let y = f(x);\n}\n", "C013", 5);
    assert!(r.message.starts_with("`f` cannot have `T` = `[Int; 200]`: "), "{}", r.message);
    // Somebody chose the type in `h`, and not in the functions between.
    let between = "fn a<T>(read x: T) {\n  b(list [copy(x)]);\n}\nfn b<T>(read x: T) {\n  f(x);\n}\nfn f<T>(read x: List<T>) {\n  let more = list<[T; 1000]> [];\n}\nfn h(x: [Int; 200]) {\n  a(1);\n  a(x);\n}\n".replace("b<T>(read x: T)", "b<T>(read x: List<T>)");
    let r = one(&between, "C013", 12);
    assert_eq!(r.message, "`a` cannot have `T` = `[Int; 200]`: `[[Int; 200]; 1000]` is larger than 1 MiB, the limit for one type");
    assert_eq!(r.func.as_deref(), Some("h"));
    // `vet check` runs each function with `Int`, so this type must be possible.
    let r = one("fn f<T>(read x: [T; 200000]) {\n}\n", "C013", 1);
    assert_eq!(r.message, "`f` cannot have `T` = `Int`: `[Int; 200000]` is larger than 1 MiB, the limit for one type");
    // One type is one mistake, in how many functions and calls it ever stands.
    let r = one("fn f<T>(read x: [T; 200000]) {\n  g(x);\n}\nfn g<T>(read x: [T; 200000]) {\n  f(x);\n}\nfn h(read x: List<Int>) {\n}\n", "C013", 1);
    assert_eq!(r.fix.as_deref(), Some("use at most 131072 elements of `Int`"));
    // Without an array, none can be shorter.
    let pairs = |levels: u32, value: &str| format!("fn f0<T>(read x: T) {{\n}}\n{}fn main() {{\n  f{levels}({value});\n}}\n{PAIR}", (1..=levels).map(|i| format!("fn f{i}<T>(read x: T) {{\n  f{}(Pair {{ a: copy(x), b: copy(x) }});\n}}\n", i - 1)).collect::<String>());
    ok(&pairs(17, "1"));
    for (levels, value, fix) in [(18, "1", "use fewer types inside each other, or keep the values in a list"), (17, "[1, 2]", "use shorter arrays")] {
        let r = one(&pairs(levels, value), "C013", 55);
        assert_eq!(r.fix.as_deref(), Some(fix), "{}", r.message);
    }
}

/// The fix is one line, however the writer broke the condition.
#[test]
fn a_where_on_its_own_line() {
    let f = |clause: &str| format!("fn f<T>(read x: T)\n{clause}{{\n}}\n");
    for (clause, code, line, fix) in [
        ("where\n    T: Copy\n", "C002", 3, "remove `where T: Copy`"),
        ("where\n    T: Ord, // to compare\n", "C001", 3, "write `where T: Order`"),
        ("where // to compare\n    T: Clone + Copy\n", "C001", 3, "remove `where T: Clone + Copy`"),
    ] {
        let src = Source::new("t.vet", &f(clause));
        let r = parse(&src).and_then(|ast| check_types(&ast)).expect_err(clause);
        assert_eq!(r.iter().map(|r| (r.code, src.line_col(r.at.start).0, r.fix.as_deref())).collect::<Vec<_>>(), [(code, line, Some(fix))]);
    }
}

/// A number of copies that ends, but doubles with each function.
#[test]
fn copies_have_a_limit() {
    let start = std::time::Instant::now();
    let mut text = "fn f0<T>(read x: T) {\n}\n".to_string();
    for i in 1..=14 {
        text.push_str(&format!("fn f{i}<T>(read x: T) {{\n  f{0}(list [copy(x)]);\n  f{0}([copy(x)]);\n}}\n", i - 1));
    }
    let r = errs(&text);
    assert_eq!((r.len(), r[0].code, r[0].message.as_str()), (1, "C013", "the program needs more than 10000 copies of its functions with type parameters"));
    assert!(start.elapsed() < std::time::Duration::from_secs(10), "{:?}", start.elapsed());
}

/// A function has one `where`, so the abilities in `<..>` go into the one that is there.
#[test]
fn abilities_in_two_places_become_one_where() {
    let f = |params: &str, clauses: &str| format!("fn f<{params}>(read k: K, read v: List<V>) -> Bool {clauses} {{ return true; }}");
    for (params, old, fix, line) in [
        ("K: Eq, V", "where V: Ord", "write `<K, V>`, and write `where K: Equal, V: Order` instead of `where V: Ord`", "where K: Equal, V: Order"),
        ("K: Order, V", "where K: Equal", "write `<K, V>`, and write `where K: Order` instead of `where K: Equal`", "where K: Order"),
        ("K: Equal, V", "where K: Order", "write `<K, V>`", "where K: Order"),
        ("K: Copy, V", "where V: Clone", "write `<K, V>`, and remove `where V: Clone`", ""),
        ("K: Copy, V", "where V: Ord", "write `<K, V>`, and write `where V: Order` instead of `where V: Ord`", "where V: Order"),
    ] {
        for rest in ["", " requires len(v) > 0"] {
            function_fixes(&[(&f(params, &format!("{old}{rest}")), "C001", "a type parameter is only a name", fix, &f("K, V", &format!("{line}{rest}")))]);
        }
    }
    // The `where` of the next function, and a variable with this name, are something else.
    let add = "write `<K, V>`, and add `where K: Order` to the signature, before its other clauses";
    let next = "fn g<T>(read x: T) where T: Equal { }";
    function_fixes(&[(&format!("{} {next}", f("K: Order, V", "")), "C001", "a type parameter is only a name", add, &format!("{} {next}", f("K, V", "where K: Order")))]);
    let g = |params: &str, line: &str| format!("fn f<{params}>(read k: K, where: Int) {line} requires where > 0 {{ }}");
    function_fixes(&[(&g("K: Order", ""), "C001", "a type parameter is only a name", "write `<K>`, and add `where K: Order` to the signature, before its other clauses", &g("K", "where K: Order"))]);
    // Two lines.
    let h = |clauses: &str| f("K, V", clauses);
    for (wrong, fix, right) in [
        ("where K: Equal where K: Order", "write `where K: Order` instead of `where K: Equal`, and remove the later `where K: Order`", "where K: Order"),
        ("where K: Order where K: Equal", "remove the later `where K: Equal`", "where K: Order"),
        ("where K: Order where V: Ord requires true", "write `where K: Order, V: Order` instead of `where K: Order`, and remove the later `where V: Ord`", "where K: Order, V: Order requires true"),
        ("where K: Number where V: Order", "list all names on one `where` line, separated by commas", "where V: Order"),
    ] {
        function_fixes(&[(&h(wrong), "C014", "`where` appears twice", fix, &h(right))]);
    }
}

/// What agents write from Rust, Go, C++, Java and TypeScript.
#[test]
fn generic_functions_of_other_languages_have_right_fixes() {
    let only_name = "a type parameter is only a name";
    let f = "fn f<T>(read x: T) { }";
    function_fixes(&[
        ("fn f<T: Copy>(read x: T) { }", "C001", only_name, "write `<T>`", f),
        ("fn f<T: Ord>(read x: T) { }", "C001", only_name, "write `<T>`, and add `where T: Order` to the signature, before its other clauses", "fn f<T>(read x: T) where T: Order { }"),
        ("fn f<T: Copy + Ord, U>(read x: T, read y: U) { }", "C001", only_name, "write `<T, U>`, and add `where T: Order` to the signature, before its other clauses", "fn f<T, U>(read x: T, read y: U) where T: Order { }"),
        ("fn f<T: Order, U: Equal>(read x: T, read y: U) requires true { }", "C001", only_name, "write `<T, U>`, and add `where T: Order, U: Equal` to the signature, before its other clauses", "fn f<T, U>(read x: T, read y: U) where T: Order, U: Equal requires true { }"),
        ("fn f<T extends Comparable<T>>(read x: T) { }", "C001", only_name, "write `<T>`, and add `where T: Order` to the signature, before its other clauses", "fn f<T>(read x: T) where T: Order { }"),
        ("fn f<T extends Foo>(read x: T) { }", "C001", only_name, "write `<T>`", f),
        ("fn f<T extends Foo<Int>, U>(read x: T, read y: U) { }", "C001", only_name, "write `<T, U>`", "fn f<T, U>(read x: T, read y: U) { }"),
        ("fn f<T = Int>(read x: T) { }", "C001", only_name, "write `<T>`", f),
        ("fn f<typename T>(read x: T) { }", "C001", only_name, "write `<T>`", f),
        ("fn f[T](read x: T) { }", "C001", "type parameters stand between `<` and `>`", "write `<T>`", f),
        ("fn f[T any](read x: T) { }", "C001", "type parameters stand between `<` and `>`", "write `<T>`", f),
        ("fn f[K comparable, V any](read x: K, read y: V) { }", "C001", "type parameters stand between `<` and `>`", "write `<K, V>`, and add `where K: Equal` to the signature, before its other clauses", "fn f<K, V>(read x: K, read y: V) where K: Equal { }"),
        ("fn f[T cmp.Ordered](read x: T) { }", "C001", "type parameters stand between `<` and `>`", "write `<T>`, and add `where T: Order` to the signature, before its other clauses", "fn f<T>(read x: T) where T: Order { }"),
        ("fn f<>(n: Int) { }", "C001", "`<>` needs at least one type parameter", "remove `<>`", "fn f(n: Int) { }"),
        ("fn f<T,>(read x: T) { }", "C001", "no `,` stands before the `>` of type parameters", "write `<T>`", f),
        // A number is no type, so nothing right is known.
        ("fn f<const N: usize>(read x: [Int; N]) { }", "C001", only_name, "", "fn f(x: [Int; 3]) { }"),
        ("template<typename T> fn f(read x: T) { }", "C001", "expected `fn`, `struct`, `enum` or `error`, found `template`", "remove `template<typename T>`, and write the type parameters after the name, as in `fn name<T>(..)`", f),
        ("func f[T any](x T) { }", "C001", "expected `fn`, `struct`, `enum` or `error`, found `func`", "write `fn`", f),
        ("fn f<T> where T: Order (read x: T) { }", "C001", "`where` stands after the result type", "write `where` after the `)` and the result type, before the other clauses", "fn f<T>(read x: T) where T: Order { }"),
        ("fn f<T>(read x: T) { } fn g() { f::<Int>(1); }", "C001", "Vet has no `::`", "remove `::<Int>`: the types follow from the arguments", "fn f<T>(read x: T) { } fn g() { f(1); }"),
        ("fn f<T>(read x: T) { } fn g() { f<Int>(1); }", "C001", "a call does not name types", "remove `<Int>`: the types follow from the arguments", "fn f<T>(read x: T) { } fn g() { f(1); }"),
        ("fn f<T>(read x: T) { } fn g() { let a = f<List<Int>>(list [1]); }", "C001", "a call does not name types", "remove `<List<Int>>`: the types follow from the arguments", "fn f<T>(read x: T) { } fn g() { f(list [1]); }"),
        ("fn f<T>(read x: T) { } fn g() { f[Int](1); }", "C001", "a call does not name types", "remove `[Int]`: the types follow from the arguments", "fn f<T>(read x: T) { } fn g() { f(1); }"),
    ]);
}

/// A function that nobody calls has all its reports, each once.
#[test]
fn a_generic_function_without_a_call_is_checked() {
    let calls = "fn g() -> Int {\n  return f(1, 2) + f(\"a\", 2) + f(1.5, 2);\n}\n";
    let program = "error E {\n  A,\n}\nfn f<T>(read x: T, n: Int) -> Int {\n  let b = x;\n  if n > 1 {\n    fail E.A;\n  }\n}\n";
    for (program, found) in [
        (program.to_string(), vec![("C011", 4), ("C016", 5), ("C005", 7)]),
        // Ownership waits until all names are known.
        (program.replace("= x", "= y"), vec![("C011", 4), ("C002", 5), ("C005", 7)]),
    ] {
        let mut got = codes(&program);
        got.sort_by_key(|c| c.1);
        assert_eq!(got, found);
        assert_eq!(codes(&format!("{program}{calls}")), codes(&program));
    }
}

/// An example has its own types, so `T` has no meaning there.
#[test]
fn an_example_has_no_type_parameters() {
    let f = |arg: &str| format!("fn f<T>(read xs: List<T>, read x: T) -> Int example f({arg}, 1) == 0 {{ return len(xs); }}");
    function_fixes(&[(&f("list<T> []"), "C002", "unknown type `T`", "an example chooses its own types: write one, such as `Int`", &f("list<Int> []"))]);
    function_fixes(&[(&f("[1, 2]"), "C003", "expected `List<Int>`, found `[Int; 2]`", "write `list [1, 2]`", &f("list [1, 2]"))]);
    function_fixes(&[(&f("xs"), "C002", "an `example` cannot read the parameter `xs`", "write a value, because an example chooses its own inputs", &f("list [1]"))]);
}

// ---------------------------------------------------------------- Option

const NO_TYPE: &str = "the type of `Option.None` is not known here";
const WITH_TYPE: &str = "write `Option<Int>.None` with the right type";

/// A row is a statement in a function with these parameters, the only report for it, and
/// the statement after the fix, which must compile.
fn option_fixes(rows: &[(&str, &str, &str, &str, &str)]) {
    let around = |s: &str| {
        format!(
            "struct P {{ x: Int, o: Option<Int> }}\nerror Stop {{ A }}\nfn find(n: Int) -> Option<Int> {{\n  return Option.Some {{ value: n }};\n}}\nfn text(n: Int) -> Option<Text> {{\n  return Option.Some {{ value: to_text(n) }};\n}}\n\
             fn use(o: Option<Int>) {{\n}}\nfn own(take o: Option<Text>) {{\n}}\nfn int(n: Int) {{\n}}\nfn look(read t: Text) {{\n}}\nfn eat(take t: Text) {{\n}}\n\
             fn f(n: Int, b: Bool, opt: Option<Int>, take name: Text, take title: Option<Text>, read seen: Option<Text>) -> Int\n  effects Console\n{{\n  var o = opt;\n  var p = P {{ x: n, o: opt }};\n{s}\n  print(o == p.o);\n  return 1;\n}}\n"
        )
    };
    for (wrong, code, message, fix, right) in rows {
        let text = around(wrong);
        let r = parse(&Source::new("t.vet", &text)).and_then(|ast| check_types(&ast)).expect_err(wrong);
        assert_eq!(r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref().unwrap_or(""))).collect::<Vec<_>>(), [(*code, *message, *fix)], "{wrong}");
        ok(&around(right));
    }
}

#[test]
fn none_gets_its_type_from_its_position() {
    ok("struct P { o: Option<Int> }\nenum E { A { o: Option<Option<Int>> } }\nfn use(o: Option<Int>, n: Int) -> Option<Int>\n  requires o != Option.None\n  ensures result == Option.None || n > 0\n  example use(Option.Some { value: 1 }, 1) == Option.None\n{\n  \
        var a = o;\n  a = Option.None;\n  var p = P { o: Option.None };\n  p.o = Option.None;\n  let e = E.A { o: Option.Some { value: Option.None } };\n  var all = [a, Option.None];\n  all[0] = Option.None;\n  let c = [a; 3];\n  \
        a = match n {\n    0 => Option.None,\n    _ => match n > 1 {\n      true => Option.None,\n      false => o,\n    },\n  };\n  let d = match n {\n    0 => o,\n    _ => Option.None,\n  };\n  \
        if a == Option.None && n > 1 {\n    return use(Option.None, 1);\n  }\n  return Option.None;\n}\n");
    let r = one("fn f() {\n  let a = Option.None;\n}\n", "C019", 2);
    assert_eq!((r.message.as_str(), r.fix.as_deref()), (NO_TYPE, Some(WITH_TYPE)));
    option_fixes(&[
        ("  var best = Option.None;\n  best = opt;", "C019", NO_TYPE, WITH_TYPE, "  var best = Option<Int>.None;\n  best = opt;"),
        ("  let a = Option.Some { value: Option.None };", "C019", NO_TYPE, WITH_TYPE, "  let a = Option.Some { value: Option<Int>.None };"),
        ("  let a = [Option.None, opt, Option.None];", "C019", NO_TYPE, WITH_TYPE, "  let a = [Option<Int>.None, opt, Option.None];"),
        ("  let a = [Option.None, Option.None];", "C019", NO_TYPE, WITH_TYPE, "  let a = [Option<Int>.None, Option.None];"),
        ("  let a = [Option.None; 2];", "C019", NO_TYPE, WITH_TYPE, "  let a = [Option<Int>.None; 2];"),
        // The type goes from the left to the right.
        ("  let a = Option.None == opt;", "C019", NO_TYPE, WITH_TYPE, "  let a = Option<Int>.None == opt;"),
        ("  let a = match n {\n    0 => Option.None,\n    _ => opt,\n  };", "C019", NO_TYPE, WITH_TYPE, "  let a = match n {\n    0 => Option<Int>.None,\n    _ => opt,\n  };"),
    ]);
    // Rust takes the value out of an `Option` with `?`.
    let r = errs("fn find() -> Option<Int> {\n  return Option.None;\n}\nfn f() -> Int {\n  return find()?;\n}\n");
    let fixes: Vec<_> = r.iter().filter_map(|r| r.fix.as_deref()).collect();
    assert_eq!(fixes, ["write `match find() { Option.Some { value } => value, Option.None => .. }`", "remove the `?`"]);
    // One mistake gives one report: these positions have no type because of another one.
    one("fn f(o: Pear) {\n  g(Option.None);\n}\nfn g(o: Pear) {\n}\n", "C002", 1);
    one("fn f() {\n  h(Option.None);\n}\n", "C002", 2);
    one("fn f() {\n  let a = b == Option.None;\n}\n", "C002", 2);
}

#[test]
fn option_needs_one_type() {
    let fix = "write `Option<Int>` with the right type";
    for (ty, found) in [("Option", 0), ("Option<Int, Int>", 2)] {
        let r = one(&format!("fn f(a: {ty}) {{\n}}\n"), "C003", 1);
        assert_eq!((r.message, r.fix.as_deref()), (format!("`Option` needs one type, found {found}"), Some(fix)));
    }
    one("fn f() {\n  let a = Option<Int, Int>.None;\n}\n", "C003", 2);
    one("fn f(a: Option<Pear>) {\n}\n", "C002", 1);
    let p = ok("fn f(a: Option<Int>, b: Option<Int>, c: Option<Option<Int>>) -> Option<Int> {\n  return Option.Some { value: 1 };\n}\n");
    let f = &p.funcs[0];
    assert_eq!((f.params[0].ty, f.params[0].ty), (f.params[1].ty, f.ret));
    assert_eq!((p.enums.len(), p.type_name(f.params[2].ty).as_str()), (2, "Option<Option<Int>>"));
}

/// An old program keeps the numbers of its types.
#[test]
fn option_has_no_number_until_a_program_uses_it() {
    assert!(ok(SAMPLE).enums.len() == 1 && ok("fn f() {\n}\n").types.len() == 5);
}

#[test]
fn type_that_contains_itself_through_option() {
    let r = one("struct Node {\n  size: Int,\n  next: Option<Node>,\n}\n", "C013", 3);
    assert_eq!(r.message, "`Node` contains itself: Node -> Node");
    // Another type uses `Option<Node>` first, and the report is still at the field that must change.
    one("struct Tree {\n  root: Node,\n}\nstruct Row {\n  first: Option<Node>,\n}\nstruct Node {\n  next: [Option<Option<Node>>; 2],\n}\n", "C013", 8);
    let r = one("struct A {\n  b: Option<B>,\n}\nenum B {\n  C { a: Option<A> },\n}\n", "C013", 5);
    assert_eq!(r.message, "`A` contains itself: A -> B -> A");
    // The other limits of a type count too, also for a type that only a value has.
    one("struct S {\n  a: Option<[Int; 131072]>,\n}\n", "C013", 2);
    one("fn f(a: Option<[Int; 131072]>) {\n}\n", "C013", 1);
    // The size of a list does not depend on its elements, but each of them has a limit too.
    one("fn f(read a: List<Option<[Int; 131072]>>) {\n}\n", "C013", 1);
    one("fn f(read a: List<[List<Option<[Int; 131072]>>; 2]>) {\n}\n", "C013", 1);
    one("fn f(a: [Int; 131072]) {\n  let b = Option.Some { value: a };\n}\n", "C013", 2);
    ok("fn f(a: [Int; 131071]) {\n  let b = Option.Some { value: a };\n}\n");
    let deep: String = (1..250).map(|i| format!("  let a{i} = Option.Some {{ value: a{} }};\n", i - 1)).collect();
    one(&format!("fn f(a0: Int) {{\n{deep}}}\n"), "C013", 201);
}

#[test]
fn patterns_of_an_option() {
    let missing = "this `match` misses `Option.None`";
    let add = "add `Option.None => { .. }`, or `_ => { .. }` for all other cases";
    let nested = "write `value: y`, and use `y` for this field in the case";
    option_fixes(&[
        ("  match opt {\n    Option.Some { value } => {\n      int(value);\n    }\n  }", "C004", missing, add, "  match opt {\n    Option.Some { value } => {\n      int(value);\n    }\n    Option.None => {\n    }\n  }"),
        ("  match n {\n    Option.None => {\n    }\n    _ => {\n    }\n  }", "C003", "this `match` is on `Int`, but the case is a variant of `Option`", "", "  match n {\n    0 => {\n    }\n    _ => {\n    }\n  }"),
        ("  match opt {\n    Option.Nothing => {\n    }\n    _ => {\n    }\n  }", "C002", "`Option` has no variant `Nothing`", "the variants are `None`, `Some`", "  match opt {\n    Option.None => {\n    }\n    _ => {\n    }\n  }"),
        ("  match opt {\n    Option.Some { it } => {\n    }\n    _ => {\n    }\n  }", "C002", "`Option.Some` has no field `it`", "write `value: it`", "  match opt {\n    Option.Some { value: it } => {\n    }\n    _ => {\n    }\n  }"),
        ("  match opt {\n    Option.None => {\n    }\n    Option.None => {\n    }\n    _ => {\n    }\n  }", "C010", "the case `Option.None` appears twice", "remove one of the two cases", "  match opt {\n    Option.None => {\n    }\n    _ => {\n    }\n  }"),
        (
            "  match opt {\n    Option.Some { value } => {\n      match find(value) {\n        Option.Some { value } => {\n        }\n        _ => {\n        }\n      }\n    }\n    _ => {\n    }\n  }",
            "C010",
            "the name `value` is already used on line 25",
            nested,
            "  match opt {\n    Option.Some { value } => {\n      match find(value) {\n        Option.Some { value: y } => {\n        }\n        _ => {\n        }\n      }\n    }\n    _ => {\n    }\n  }",
        ),
        (
            "  let value = 1;\n  match opt {\n    Option.Some { value } => {\n    }\n    _ => {\n    }\n  }",
            "C010",
            "the name `value` is already used on line 24",
            nested,
            "  let value = 1;\n  match opt {\n    Option.Some { value: y } => {\n    }\n    _ => {\n    }\n  }",
        ),
    ]);
    // A field of another type can have the name `value` too.
    let program = |inner: &str| format!("enum E {{\n  A {{ value: Int }},\n}}\nfn g(e: E) -> Int {{\n  return match e {{\n    E.A {{ value }} => value,\n  }};\n}}\nfn f(o: Option<E>) -> Int {{\n  return match o {{\n    Option.Some {{ value }} => {inner},\n    _ => 0,\n  }};\n}}\n");
    one_fix(&program("match value { E.A { value } => value }"), "C010", 11, "write `value: x`, and use `x` for this field in the case");
    ok(&program("match value { E.A { value: x } => x }"));
    one("error E {\n  A,\n}\nfn f()\n  errors E\n{\n  fail E.A;\n}\nfn g() {\n  f() catch {\n    Option.None => g(),\n    _ => g(),\n  };\n}\n", "C003", 11);
    one("fn f() -> Int\n  example f() fails Option.None\n{\n  return 1;\n}\n", "C003", 2);
}

/// What agents write from other languages. Each fix gives a program that compiles.
#[test]
fn options_of_other_languages() {
    let get = "write `match opt { Option.Some { value } => value, Option.None => .. }`";
    // The parser does not know the type.
    let unwrap = format!("{get}, and for an owned value write `match take opt` and `take value`");
    let only = "only a function name can be called";
    let missing = "if this can be missing, give it the type `Option<Int>` and write `Option.None`";
    let int = |fix: &'static str| ("C003", "expected `Int`, found `Option<Int>`", fix);
    let wrap = |fix: &'static str| ("C003", "expected `Option<Int>`, found `Int`", fix);
    let (take_out, wrap_n) = (int(get), wrap("write `Option.Some { value: n }`"));
    option_fixes(&[
        ("  o = Some(n);", "C002", "unknown function `Some`", "write `Option.Some { value: n }`", "  o = Option.Some { value: n };"),
        ("  let a = Some(n + 1);", "C002", "unknown function `Some`", "write `Option.Some { value: n + 1 }`", "  let a = Option.Some { value: n + 1 };"),
        ("  if o == Some(n) {\n  }", "C002", "unknown function `Some`", "write `(Option.Some { value: n })`", "  if o == (Option.Some { value: n }) {\n  }"),
        ("  if (o == Some(n)) {\n  }", "C002", "unknown function `Some`", "write `(Option.Some { value: n })`", "  if (o == (Option.Some { value: n })) {\n  }"),
        ("  own(Some(take name));", "C002", "unknown function `Some`", "write `Option.Some { value: take name }`", "  own(Option.Some { value: take name });"),
        ("  own(Some(name));", "C002", "unknown function `Some`", "write `Option.Some { value: take name }`, or `copy(name)` there to keep `name`", "  own(Option.Some { value: take name });"),
        ("  let a = Some { value: n };", "C002", "unknown type `Some`", "write `Option.Some { .. }`", "  let a = Option.Some { value: n };"),
        ("  o = None;", "C002", "unknown name `None`", "write `Option.None`", "  o = Option.None;"),
        ("  o = null;", "C002", "unknown name `null`", "write `Option.None`", "  o = Option.None;"),
        ("  if o == nil {\n  }", "C002", "unknown name `nil`", "write `Option.None`", "  if o == Option.None {\n  }"),
        ("  let a = None;", "C002", "unknown name `None`", WITH_TYPE, "  let a = Option<Int>.None;"),
        ("  int(null);", "C002", "unknown name `null`", missing, "  use(Option.None);"),
        ("  int(Option.None);", "C003", "expected `Int`, found `Option.None`", missing, "  use(Option.None);"),
        // Values without the wrapper, and with one too much.
        ("  o = n;", wrap_n.0, wrap_n.1, wrap_n.2, "  o = Option.Some { value: n };"),
        ("  own(name);", "C003", "expected `Option<Text>`, found `Text`", "write `Option.Some { value: take name }`, or `copy(name)` there to keep `name`", "  own(Option.Some { value: take name });"),
        ("  own(\"a\");", "C003", "expected `Option<Text>`, found `Text`", "write `Option.Some { value: \"a\" }`", "  own(Option.Some { value: \"a\" });"),
        ("  if o == n {\n  }", "C003", "`==` needs the same type on both sides, found `Option<Int>` and `Int`", "write `(Option.Some { value: n })`", "  if o == (Option.Some { value: n }) {\n  }"),
        ("  let a = title == name;", "C003", "`==` needs the same type on both sides, found `Option<Text>` and `Text`", "write `(Option.Some { value: copy(name) })`", "  let a = title == (Option.Some { value: copy(name) });"),
        ("  int(opt);", take_out.0, take_out.1, take_out.2, "  int(match opt { Option.Some { value } => value, Option.None => 0 });"),
        ("  let a = opt + 1;", "C003", "`+` needs the same type on both sides, found `Option<Int>` and `Int`", get, "  let a = match opt { Option.Some { value } => value, Option.None => 0 } + 1;"),
        ("  print(find(1));", "C003", "`print` takes an `Int`, a `Float`, a `Bool` or a text, not `Option<Int>`", "write `match find(1) { Option.Some { value } => value, Option.None => .. }`", "  print(match find(1) { Option.Some { value } => value, Option.None => 0 });"),
        ("  print(title);", "C003", "`print` takes an `Int`, a `Float`, a `Bool` or a text, not `Option<Text>`", "write `match title { Option.Some { value } => copy(value), Option.None => .. }`", "  print(match title { Option.Some { value } => copy(value), Option.None => \"\" });"),
        ("  eat(text(1));", "C003", "expected `Text`, found `Option<Text>`", "write `match text(1) { Option.Some { value } => take value, Option.None => .. }`", "  eat(match text(1) { Option.Some { value } => take value, Option.None => \"\" });"),
        ("  if opt {\n  }", "C003", "expected `Bool`, found `Option<Int>`", "write `opt != Option.None`", "  if opt != Option.None {\n  }"),
        ("  if !opt {\n  }", "C003", "expected `Bool`, found `Option<Int>`", "write `(opt != Option.None)`", "  if !(opt != Option.None) {\n  }"),
        // Methods.
        ("  int(opt.unwrap());", "C001", only, &unwrap, "  int(match opt { Option.Some { value } => value, Option.None => 0 });"),
        ("  int(opt.expect(\"no\"));", "C001", only, &unwrap, "  int(match opt { Option.Some { value } => value, Option.None => 0 });"),
        ("  int(opt.unwrap_or(n + 1));", "C001", only, "write `match opt { Option.Some { value } => value, Option.None => n + 1 }`, and for an owned value write `match take opt` and `take value`", "  int(match opt { Option.Some { value } => value, Option.None => n + 1 });"),
        ("  eat(title.unwrap());", "C001", only, "write `match title { Option.Some { value } => value, Option.None => .. }`, and for an owned value write `match take title` and `take value`", "  eat(match take title { Option.Some { value } => take value, Option.None => \"\" });"),
        ("  eat(text(1).unwrap());", "C001", only, "write `match text(1) { Option.Some { value } => value, Option.None => .. }`, and for an owned value write `take value`", "  eat(match text(1) { Option.Some { value } => take value, Option.None => \"\" });"),
        // Only a whole variable can be taken.
        ("  eat(all[0].unwrap());", "C001", only, "write `match all[0] { Option.Some { value } => value, Option.None => .. }`, and for an owned value write `copy(value)`", "  let all = [take title];\n  eat(match all[0] { Option.Some { value } => copy(value), Option.None => \"\" });"),
        ("  let a = opt.is_some();", "C001", only, "write `opt != Option.None`", "  let a = opt != Option.None;"),
        ("  if title.is_none() && b {\n  }", "C001", only, "write `title == Option.None`", "  if title == Option.None && b {\n  }"),
        ("  if !opt.is_some() {\n  }", "C001", only, "write `(opt != Option.None)`", "  if !(opt != Option.None) {\n  }"),
        ("  let a = opt.is_some() == b;", "C001", only, "write `(opt != Option.None)`", "  let a = (opt != Option.None) == b;"),
        // `::`.
        ("  o = Option::Some(n);", "C001", "Vet has no `::`", "write `Option.Some { value: n }`", "  o = Option.Some { value: n };"),
        ("  if o == Option::Some(find(1) == o) {\n  }", "C001", "Vet has no `::`", "write `(Option.Some { value: find(1) == o })`", "  if o == Option<Int>.None {\n  }"),
        ("  o = Option::None;", "C001", "Vet has no `::`", "write `Option.None`", "  o = Option.None;"),
        ("  let a = opt?;", "C003", "`?` must directly follow a call", get, "  let a = match opt { Option.Some { value } => value, Option.None => 0 };"),
    ]);
}

/// The fix for a needless `Option.Some` takes the literal away and does not match on it.
#[test]
fn option_literals_where_the_value_is_wanted() {
    let not_int = "expected `Int`, found `Option<Int>`";
    let result = "write `n`, or declare the result as `Option<Int>`";
    option_fixes(&[
        ("  if b {\n    return Option.Some { value: n };\n  }", "C003", not_int, result, "  if b {\n    return n;\n  }"),
        ("  if b {\n    return match n {\n      0 => n,\n      _ => Option.Some { value: n },\n    };\n  }", "C003", not_int, result, "  if b {\n    return match n {\n      0 => n,\n      _ => n,\n    };\n  }"),
        // The first case is wrong too, and the position knows the type.
        ("  if b {\n    return match n {\n      0 => Option.Some { value: n },\n      _ => 1,\n    };\n  }", "C003", not_int, result, "  if b {\n    return match n {\n      0 => n,\n      _ => 1,\n    };\n  }"),
        ("  o = match n {\n    0 => n,\n    _ => Option.Some { value: n },\n  };", "C003", "expected `Option<Int>`, found `Int`", "write `Option.Some { value: n }`", "  o = match n {\n    0 => Option.Some { value: n },\n    _ => Option.Some { value: n },\n  };"),
        ("  int(Option.Some { value: n });", "C003", not_int, "write `n`, or declare the parameter as `Option<Int>`", "  int(n);"),
        ("  eat(Option.Some { value: take name });", "C003", "expected `Text`, found `Option<Text>`", "write `take name`, or declare the parameter as `Option<Text>`", "  eat(take name);"),
        ("  let a = match n {\n    0 => n,\n    _ => Option.Some { value: n },\n  };", "C003", not_int, "write `n`", "  let a = match n {\n    0 => n,\n    _ => n,\n  };"),
        ("  p.x = Option<Int>.Some { value: n };", "C003", not_int, "write `n`", "  p.x = n;"),
        ("  print(Option.Some { value: n });", "C003", "`print` takes an `Int`, a `Float`, a `Bool` or a text, not `Option<Int>`", "write `n`", "  print(n);"),
        // Without parentheses the product would be another number.
        ("  let a = Option.Some { value: n + 1 } * 2;", "C003", "`*` needs the same type on both sides, found `Option<Int>` and `Int`", "write `(n + 1)`", "  let a = (n + 1) * 2;"),
    ]);
    ok("fn f(n: Int) -> Option<Int> {\n  return Option.Some { value: n };\n}\nfn g(o: Option<Int>) {\n  g(Option.Some { value: 1 });\n}\n");
}

/// The short form of other languages, for each kind of literal.
#[test]
fn fields_without_a_value() {
    let not = "expected `:`, found";
    let header = "a struct literal here needs parentheses, because `{` starts a block";
    let wrap = "wrap the literal in parentheses: `(Name { field: value })`";
    option_fixes(&[
        ("  let value = n;\n  o = Option.Some { value };", "C001", &format!("{not} `}}`"), "write `value: value`", "  let value = n;\n  o = Option.Some { value: value };"),
        ("  o = Option.Some { n };", "C001", &format!("{not} `}}`"), "write `value: n`", "  o = Option.Some { value: n };"),
        ("  let x = n;\n  p = P { x, o: opt };", "C001", &format!("{not} `,`"), "write `x: x`", "  let x = n;\n  p = P { x: x, o: opt };"),
        ("  let x = n;\n  p = P { o: opt, x };", "C001", &format!("{not} `}}`"), "write `x: x`", "  let x = n;\n  p = P { o: opt, x: x };"),
        ("  if o == Option.Some { n } {\n  }", "C001", header, wrap, "  if o == (Option.Some { value: n }) {\n  }"),
    ]);
    let variant = |field: &str| format!("enum E {{\n  A {{ size: Int }},\n}}\nfn f(size: Int) -> E {{\n  return E.A {{ {field} }};\n}}\n");
    let r = parse(&Source::new("t.vet", &variant("size"))).expect_err("no value");
    assert_eq!(r.iter().map(|r| (r.code, r.fix.as_deref())).collect::<Vec<_>>(), [("C001", Some("write `size: size`"))]);
    ok(&variant("size: size"));
}

/// Without a result type no type for the `Option.None` can help.
#[test]
fn none_where_no_option_can_stand() {
    let program = |result: &str, line: &str| format!("error E {{\n  A,\n}}\nfn f(b: Bool){result}\n  errors E\n{{\n  if b {{\n    fail E.A;\n  }}\n  {line}\n}}\n");
    for none in ["Option.None", "None", "null"] {
        let r = one(&program("", &format!("return {none};")), "C003", 10);
        assert_eq!(r.message, "`f` has no result type, so it cannot return a value");
        assert_eq!(r.fix.as_deref(), Some("write `return;`, or declare the result, such as `-> Option<Int>`"));
        let r = one(&program("", &format!("fail {none};")), "C003", 10);
        assert_eq!((r.message, r.fix), (format!("`fail` needs an error, found `{none}`"), None));
    }
    ok(&program("", "return;"));
    ok(&program(" -> Option<Int>", "return Option.None;"));
    one_fix("fn main() {\n  return None;\n}\n", "C003", 2, "write `return;`");
    ok("fn main() {\n  return;\n}\n");
}

/// Each `None` can need another fix, so one report does not stand for all of them.
#[test]
fn each_none_gets_its_report() {
    let r = errs("fn f(n: Int) -> Option<Int> {\n  let a = None;\n  if n > 0 {\n    return None;\n  }\n  return null;\n}\n");
    let found: Vec<_> = r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref().unwrap_or(""))).collect();
    let right = "write `Option.None`";
    assert_eq!(found, [("C002", "unknown name `None`", WITH_TYPE), ("C002", "unknown name `None`", right), ("C002", "unknown name `null`", right)]);
    ok("fn f(n: Int) -> Option<Int> {\n  let a = Option<Int>.None;\n  if n > 0 {\n    return Option.None;\n  }\n  return Option.None;\n}\n");
    // Another unknown name is one mistake.
    one(&body("  let a = m;\n  let b = m;"), "C002", 2);
}

/// The positions of an `Option.None` that no other test has.
#[test]
fn none_in_calls_of_built_in_functions_and_examples() {
    ok("fn f() -> Option<Text> {\n  return copy(Option.None);\n}\n");
    one_fix("fn f() {\n  let a = copy(Option.None);\n}\n", "C019", 2, WITH_TYPE);
    ok("fn f() {\n  let a = copy(Option<Text>.None);\n}\n");
    ok("fn f(edit o: Option<Int>) -> Int\n  example f(edit Option.None) == 1\n{\n  o = Option.None;\n  return 1;\n}\n");
    one("fn f() {\n  let a = Option<[Int; 131072]>.None;\n}\n", "C013", 2);
    ok("fn f() {\n  let a = Option<[Int; 131071]>.None;\n}\n");
    // The number of arguments is the mistake.
    one("fn f() {\n  let a = len(Option.None, 1);\n}\n", "C003", 2);
}

/// The table of owned types: an array inside an `Option` counts too.
#[test]
fn option_of_an_array_is_owned_like_its_elements() {
    let program = |elem: &str, value: &str| {
        format!("struct S {{\n  all: Option<[{elem}; 2]>,\n}}\nfn f(take o: Option<[{elem}; 2]>, take s: S) {{\n  let a = {value};\n  let b = {value};\n}}\n")
    };
    for value in ["o", "s"] {
        ok(&program("Int", value).replace("take ", ""));
        let r = errs(&program("Text", value));
        assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C016", "C016"], "{value}");
    }
    let r = errs("fn f(take t: Text) {\n  let o = Option.Some { value: [take t] };\n  let a = o;\n}\n");
    assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C016"]);
}

/// The fixes with a `match` where `value` is no free name. The function around the rows has
/// the word `x`, so the first free name is `y`. The parser does not know the visible names:
/// its fix keeps the name of the writer, and the next check gives a free one.
#[test]
fn a_fix_with_a_match_takes_a_free_name() {
    let get = "write `match opt { Option.Some { value: y } => y, Option.None => .. }`";
    let right = "  let value = 1;\n  int(match opt { Option.Some { value: y } => y, Option.None => 0 });";
    let cases = |x: &str| format!("  match opt {{\n    Option.Some {{ value: {x} }} => {{\n      int({x});\n    }}\n    Option.None => {{\n    }}\n  }}");
    option_fixes(&[
        ("  let value = 1;\n  int(opt);", "C003", "expected `Int`, found `Option<Int>`", get, right),
        (&cases("n"), "C010", "the name `n` is already used on line 19", "write `value: y`, and use `y` for this field in the case", &cases("y")),
        (
            "  let value = 1;\n  eat(text(1));",
            "C003",
            "expected `Text`, found `Option<Text>`",
            "write `match text(1) { Option.Some { value: y } => take y, Option.None => .. }`",
            "  let value = 1;\n  eat(match text(1) { Option.Some { value: y } => take y, Option.None => \"\" });",
        ),
    ]);
}

/// The fix keeps the name of the writer, so the case needs no change.
#[test]
fn cases_of_an_option_from_other_languages() {
    let on = |some: &str, none: &str, x: &str| format!("  match opt {{\n    {some} => {{\n      int({x});\n    }}\n    {none} => {{\n    }}\n  }}");
    let not = "a case names the variant as `Type.Variant { field }`";
    let rename = "write `Option.Some { value: x }`";
    // A case that only looks at an owned value needs no `take`.
    let away = |x: &str| format!(". To give an owned `{x}` away, write `match take opt` and `take {x}`");
    let get = "write `match opt { Option.Some { value: x } => { .. } Option.None => { .. } }`";
    let (get, get_value, get_rest) = (
        &format!("{get}{}", away("x")),
        &format!("write `match opt {{ Option.Some {{ value }} => {{ .. }} Option.None => {{ .. }} }}`{}", away("value")),
        &format!("{get} with the rest of the block in the first case{}", away("x")),
    );
    let rows = [
        (on("Some(x)", "None", "x"), not, rename),
        (on("Option.Some(x)", "Option.None", "x"), not, rename),
        (on("Option::Some(x)", "Option::None", "x"), "Vet has no `::`", rename),
        (on("Some(value)", "None", "value"), not, "write `Option.Some { value }`"),
        (on("Some(_)", "_", "1"), not, "write `Option.Some`"),
        (on("Some(1)", "_", "1"), not, "write `Option.Some { value }`, and test `value` inside the case"),
        (on("Option.Some { value }", "None", "value"), not, "write `Option.None`"),
        (on("Option.Some { value }", "null", "value"), not, "write `Option.None`"),
        (on("Option::Some { value: x }", "Option.None", "x"), "Vet has no `::`", rename),
        (on("Option::Some { value: x, }", "Option.None", "x"), "Vet has no `::`", rename),
        (on("Option<Int>.Some { value: x }", "Option.None", "x"), not, rename),
        (on("Option::Some { value: _ }", "_", "1"), "Vet has no `::`", "write `Option.Some`"),
        (on("Option::Some { value: _, }", "_", "1"), "Vet has no `::`", "write `Option.Some`"),
        (on("Option.Some { value: _ }", "_", "1"), "`_` is not a name", "write `Option.Some`"),
        ("  if let Some(x) = opt {\n    int(x);\n  }".to_string(), "Vet has no `if let`", get),
        ("  if let Option::Some(x) = opt {\n    int(x);\n  } else {\n  }".to_string(), "Vet has no `if let`", get),
        ("  if let x = opt {\n    int(x);\n  }".to_string(), "Vet has no `if let`", get),
        ("  if let Some(value) = opt {\n    int(value);\n  }".to_string(), "Vet has no `if let`", get_value),
        ("  let Some(x) = opt else {\n    return 0;\n  };\n  int(x);".to_string(), "Vet has no `let` with a pattern", get_rest),
        ("  if let P.A = p {\n  }".to_string(), "Vet has no `if let`", "write a `match`"),
    ];
    // The body of the case stays as it is.
    let (renamed, short) = (on("Option.Some { value: x }", "Option.None", "x"), on("Option.Some { value }", "Option.None", "value"));
    let right = |fix: &str| if fix.contains("value: x") { renamed.as_str() } else { short.as_str() };
    let rows: Vec<_> = rows.iter().map(|(wrong, message, fix)| (wrong.as_str(), "C001", *message, *fix, right(fix))).collect();
    option_fixes(&rows);
    option_fixes(&[(
        "  while let Some(x) = find(n) {\n    int(x);\n  }",
        "C001",
        "Vet has no `while let`",
        "write `while true { match find(n) { Option.Some { value: x } => { .. } Option.None => { break; } } }`. To give an owned `x` away, write `take x`",
        "  while true {\n    match find(n) {\n      Option.Some { value: x } => {\n        int(x);\n      }\n      Option.None => {\n        break;\n      }\n    }\n  }",
    )]);
    option_fixes(&[(
        "  if let Some(x) = title {\n    eat(take x);\n  }",
        "C001",
        "Vet has no `if let`",
        "write `match title { Option.Some { value: x } => { .. } Option.None => { .. } }`. To give an owned `x` away, write `match take title` and `take x`",
        "  match take title {\n    Option.Some { value: x } => {\n      eat(take x);\n    }\n    Option.None => {\n    }\n  }",
    )]);
}

#[test]
fn option_types_of_other_languages() {
    for (wrong, code, message, fix, right) in [
        ("Int?", "C001", "Vet has no `?` after a type", "write `Option<Int>`", "Option<Int>"),
        ("[Int; 2]?", "C001", "Vet has no `?` after a type", "write `Option<[Int; 2]>`", "Option<[Int; 2]>"),
        ("Option<Int?>", "C001", "Vet has no `?` after a type", "write `Option<Int>`", "Option<Option<Int>>"),
        ("Optional<Int>", "C002", "unknown type `Optional`", "write `Option<Int>`", "Option<Int>"),
        ("Maybe", "C002", "unknown type `Maybe`", "write `Option<..>` with the type of the value", "Option<Int>"),
    ] {
        let of = |ty: &str| format!("struct S {{\n  a: {ty},\n}}\nfn f(a: {ty}) -> {ty} {{\n  return a;\n}}\n");
        let r = parse(&Source::new("t.vet", &of(wrong))).and_then(|ast| check_types(&ast)).expect_err(wrong);
        assert_eq!((r[0].code, r[0].message.as_str(), r[0].fix.as_deref()), (code, message, Some(fix)), "{wrong}");
        ok(&of(right));
    }
}

/// The names of the functions and types that come next, so that no program needs a
/// change then.
#[test]
fn new_names_are_reserved() {
    for name in ["copy", "push", "pop", "insert", "remove", "append", "byte_at", "to_text", "swap"] {
        one(&format!("fn {name}() {{\n}}\n"), "C010", 1);
        one(&format!("fn f({name}: Int) {{\n}}\n"), "C010", 1);
        one(&body(&format!("  let {name} = 1;")), "C010", 2);
        // A field is always behind a point, so its name is free.
        ok(&format!("struct S {{ {name}: Int }}\n"));
    }
    for name in ["List", "Option"] {
        one(&format!("struct {name} {{ x: Int }}\n"), "C010", 1);
        one(&format!("enum {name} {{ A }}\n"), "C010", 1);
    }
    one("fn old() {\n}\n", "C010", 1);
    one("fn f(old: Int) {\n}\n", "C010", 1);
    ok("enum E { A { old: Int } }\nfn f(e: E) -> Int {\n  let old = 1;\n  return old;\n}\nfn g(e: E) -> Int {\n  return match e {\n    E.A { old } => old,\n  };\n}\n");
    // No advice to use a function that does not exist yet.
    assert_eq!(one(&body("  swpa(n);"), "C002", 2).fix, None);
}

/// The question whether a name is a byte must end, also when a `let` names itself.
#[test]
fn a_let_that_names_itself_is_unknown() {
    one(&body("  let b = b;\n  if b == 'a' {\n  }"), "C002", 2);
    one(&body("  let b = b;\n  match b {\n    'a' => { }\n    _ => { }\n  }"), "C002", 2);
    one(&body("  let a = b;\n  let b = a;\n  if a == 'a' {\n  }"), "C002", 2);
}

const CHARACTERS: &str = "fn f(read t: Text, n: Int) -> Int requires len(t) > n && n >= 0 example f(\"ab\", 1) == 1 { \
    let a = byte_at(t, n); let b = a; let c = b; var count = 0; \
    if a == 'a' || b != 'b' { count = count + 1; } \
    match b { 'a' => { return c; } _ => { } } \
    for d in t { let e = d; if e == 'é' { count = count + c; } } \
    return count; }";

const PARTS: &str = "struct S { name: Text } fn g(edit out: Text, read s: S, take u: Text) -> Text { \
    let first = copy(s.name[0..1]); let next = copy(first); append(edit out, u[0..len(next)]); \
    if next == \"a\" { out = copy(u); } else { append(edit out, to_text(len(u) + 1)); } \
    let b = byte_at(u, 0); let c = b; if c == '-' && next == \"-\" { return u; } return first; }";

const FIELDS: &str = "struct S { a: Text, b: Text } error E { Named { name: Text } } \
    fn f(take s: S, take u: Text, edit n: Int) -> Text errors E { \
    let problem = E.Named { name: take u }; if n > 2 { fail problem; } \
    var whole = take s; for c in whole.b { push(edit whole.a, c); } push(edit whole.b, 'é' + n); if n == 1 { return take whole.a; } \
    let a = take whole.a; whole.a = take a; \
    match whole.a[0..1] { \"a\" => { whole.a = \"\"; } _ => { n = match take whole.a { \"b\" => 1, _ => 2 }; } } \
    add(edit n, add(edit n, n) + n); append(edit whole.b, cut(edit whole.b)); \
    let out = take whole.b; return out; } \
    fn add(edit n: Int, m: Int) -> Int { n = n + m; return n; } fn cut(edit t: Text) -> Text { let old = take t; t = \"\"; return old; }";

const OPTIONS: &str = "struct S { name: Option<Text>, size: Option<Option<Int>> } fn h(n: Int) -> Option<Int> { return Option.Some { value: n }; } \
    fn g(edit out: Option<Text>, read s: S, take u: Option<Text>, n: Int) -> Option<Text> { \
    var a = Option<Int>.None; let b = [h(n), Option.None, a]; a = Option.Some { value: n + 1 }; if a != Option.None && b[0] == a { out = copy(s.name); } \
    match s.size { Option.Some { value } => { a = value; } Option.None => { out = Option.None; } } \
    let c = match a { Option.Some { value } => value, Option.None => n }; \
    return match take u { Option.Some { value } => Option.Some { value: take value }, Option.None => Option.Some { value: to_text(c) } }; }";

const GENERICS: &str = "struct Pair<A, B> { a: A, b: B } enum Either<L, R> { Left { value: L }, Right { value: R, more: List<Pair<L, R>> }, Neither } \
    struct Tray<T> { all: List<T>, top: Pair<T, Option<T>> } struct Plain { p: Pair<Int, [Bool; 2]>, t: Tray<Text> } \
    fn g(read p: Pair<Int, Text>, take t: Tray<Text>, read e: Either<Int, Bool>, n: Int) -> Either<Text, Int> { \
    let a = Pair { a: n, b: Pair { a: true, b: list [n] } }; let b = Pair<Int, Text> { a: 1, b: copy(p.b) }; if b == p { return Either.Neither; } \
    let c = match e { Either.Left { value } => value, Either.Right { more } => len(more), Either.Neither => a.a }; \
    var d = Tray { all: list [n, c], top: Pair { a: c, b: Option.None } }; d.top.b = Option.Some { value: n }; push(edit d.all, d.top.a); \
    let x = Plain { p: Pair { a: c, b: [n < c, n > c] }, t: take t }; if len(x.t.all) > 1 { return Either.Left { value: copy(x.t.top.a) }; } \
    return Either<Text, Int>.Right { value: c, more: list [Pair { a: \"\", b: c }] }; }";

const GENERIC_FUNCTIONS: &str = "struct Pair<A, B> { a: A, b: B } struct Plain { m: Int, n: [Int; 3] } error E { Empty, Full { size: Int } } \
    fn renew<T>(edit x: T, read y: T, take z: T, n: Int) -> T { let was = take x; if n > 0 { x = take z; } else { x = copy(y); } return was; } \
    fn turned<A, B>(take p: Pair<A, B>) -> Pair<B, A> { let q = copy(p); return Pair { a: take p.b, b: copy(q.a) }; } \
    fn found<K, V>(read all: List<Pair<K, V>>, read other: K, i: Int) -> Pair<K, V> errors E { \
    if i >= len(all) { fail E.Full { size: len(all[0..1]) }; } for one in all { if i > 1 { return copy(one); } } return Pair { a: copy(other), b: copy(all[i].b) }; } \
    fn pulled<T>(edit xs: List<T>, take other: T) -> T { let got = match pop(edit xs) { Option.Some { value } => take value, Option.None => take other }; \
    push(edit xs, copy(got)); let old = renew(edit xs[0], got, copy(got), 1); insert(edit xs, 0, take old); return got; } \
    fn both<T>(read x: T, read y: T) -> [T; 2] { let one = found(list [Pair { a: copy(x), b: list [copy(y)] }], y, 0) catch { _ => Pair { a: copy(y), b: list [] } }; \
    let two = turned(Pair { a: 1, b: take one.a }); return [take two.a, copy(y)]; } \
    fn place<T, U>(read xs: List<T>, read x: T, read u: U) -> Int where T: Equal { for i in 0..len(xs) { if xs[i] == x || xs[i..i + 1] != list [copy(x)] || (Option.Some { value: copy(x) }) == Option.None { return i; } } return 0; } \
    fn less<T>(read x: T, read y: T) -> Bool where T: Order { return x < y || x >= y && x == y; } \
    fn after<T>(read xs: List<T>, read x: T) -> Bool where T: Order requires len(xs) > 0 ensures result || less(x, xs[0]) { return less(xs[0], x) || place(xs, x, 1) > 0; } \
    fn main() { var t = \"a\"; var n = 1; var p = Plain { m: 1, n: [1, 2, 3] }; var d = Pair { a: \"b\", b: 2 }; var xs = list [\"x\", copy(t)]; \
    let a = renew(edit t, \"b\", copy(d.a), n); let b = renew(edit n, n, 2, n); let c = renew(edit p, p, p, b); let s = copy(d); let e = renew(edit d, s, copy(s), 1); \
    let f = pulled(edit xs, take t); let g = both(p, c); let h = both(e, d); let i = both(n, b); let j = turned(turned(copy(d))); let k = both(xs, list [take f]); let l = place(xs, \"a\", 1); let m = after(xs, \"b\") || after(list [1], n); }";

/// Programs with up to three tokens replaced, removed, doubled or exchanged, through the
/// whole checker: no panic, no endless search, and each refusal has a report in the text.
/// Of the programs with generic functions, some are still right. There the second round must
/// accept each body that the first one accepts, whatever types the calls give.
/// A stack overflow ends the whole test binary, without a report of this test.
#[test]
fn changed_tokens_never_stop_the_checker() {
    let is_name = |word: &str| word.starts_with(|c: char| c.is_ascii_lowercase());
    // Also the names of variants.
    let is_type = |word: &str| word.starts_with(|c: char| c.is_ascii_uppercase());
    let mut rng = Rng::new(1);
    let (mut checked, mut right) = (0, 0);
    for program in [CHARACTERS, PARTS, OPTIONS, FIELDS, GENERICS, GENERIC_FUNCTIONS] {
        right = 0;
        ok(program);
        let tokens = vet::lexer::lex(&Source::new("t.vet", program)).tokens;
        let words: Vec<&str> = tokens.iter().map(|t| &program[t.span.start as usize..t.span.end as usize]).collect();
        let same = words.join(" ");
        for _ in 0..10_000 {
            let mut words = words.clone();
            for _ in 0..=rng.below(3) {
                let (i, j) = (rng.below(words.len() as u64) as usize, rng.below(words.len() as u64) as usize);
                match rng.below(20) {
                    0 => drop(words.remove(i)),
                    1 => words.insert(i, words[i]),
                    2 => words.swap(i, j),
                    3 => words[i] = words[j],
                    // Often a name for a name, because the others seldom give a program that parses.
                    _ if is_name(words[i]) && is_name(words[j]) || is_type(words[i]) && is_type(words[j]) => words[i] = words[j],
                    _ => {}
                }
            }
            let text = words.join(" ");
            let Ok(ast) = parse(&Source::new("t.vet", &text)) else { continue };
            checked += 1;
            match check_types(&ast) {
                Ok(_) => right += u32::from(text != same),
                Err(r) => assert!(!r.is_empty() && r.iter().all(|r| r.at.start <= r.at.end && r.at.end as usize <= text.len()), "{text}: {r:?}"),
            }
        }
    }
    assert!(checked > 2_000, "only {checked} programs reached the checker");
    assert!(right > 10, "only {right} changed programs with generic functions are right");
}

/// What the first round accepts for an unknown type must be right for each real one: the
/// second round panics otherwise.
#[test]
fn each_type_fits_into_each_generic_body() {
    let functions = &GENERIC_FUNCTIONS[..GENERIC_FUNCTIONS.find("fn main()").expect("it has a main")];
    let values = [
        "1", "1.5", "true", "\"a\"", "[1, 2]", "[true; 3]", "[\"a\", \"b\"]", "list [1]", "list [\"a\"]", "list [list [1.5]]", "Plain { m: 1, n: [1, 2, 3] }",
        "Pair { a: 1, b: true }", "Pair { a: 1, b: \"a\" }", "Pair { a: list [1], b: Plain { m: 1, n: [0; 3] } }", "Option.Some { value: 1 }", "Option.Some { value: \"a\" }",
        "Option.Some { value: Option.Some { value: list [\"a\"] } }", "[Pair { a: \"a\", b: Option.Some { value: 2 } }]",
    ];
    for x in values {
        for y in values {
            ok(&format!(
                "{functions} fn main() {{ var x = {x}; let y = {y}; let a = renew(edit x, {x}, {x}, 1); let b = turned(Pair {{ a: {x}, b: {y} }}); \
                 let c = found(list [Pair {{ a: {x}, b: {y} }}], {x}, 0) catch {{ _ => Pair {{ a: {x}, b: {y} }} }}; var xs = list [{x}]; let d = pulled(edit xs, {x}); let e = both(x, a); let f = both(b, b); let g = both(c, c); \
                 let h = place(xs, a, d) + place(list [Pair {{ a: {y}, b: {x} }}], b, c); }}"
            ));
        }
    }
    // Only a type with an order gets into a body with `<`, also through another function.
    for x in values {
        let program = format!("{functions} fn main() {{\n  let a = after(list [{x}], {x});\n}}\n");
        if matches!(x, "1" | "1.5" | "\"a\"") { drop(ok(&program)) } else { drop(one(&program, "C020", 2)) }
    }
}

#[test]
fn typed_tree_of_the_sample() {
    let p = ok(SAMPLE);
    let f = &p.funcs[0];
    assert_eq!((f.name.as_str(), f.is_pub, f.ret, f.uses_console), ("middle", true, INT, false));
    assert_eq!(f.errors, vec![0]);
    assert!(p.enums[0].is_error);
    assert_eq!((f.requires.len(), f.ensures.len(), f.examples.len()), (1, 1, 1));
    assert!(p.funcs[1].uses_console);
    let TStmtKind::Let { local: 0, init } = p.stmts[p.funcs[1].body[0] as usize].kind else { panic!() };
    let TExprKind::Catch { call, arms, .. } = &p.exprs[init as usize].kind else { panic!() };
    assert!(matches!(p.exprs[*call as usize].kind, TExprKind::Call { func: 0, .. }));
    assert!(matches!(arms[0].pat.kind, TPatternKind::Variant { id: 0, variant: 0, .. }));
    assert!(p.exprs.iter().all(|e| e.ty != UNKNOWN));
}

#[test]
fn equal_types_have_one_number() {
    let p = ok("fn f(a: [[Int; 2]; 3], b: [[Int; 2]; 3]) -> [Int; 2] {\n  return a[0];\n}\n");
    let f = &p.funcs[0];
    assert_eq!(f.params[0].ty, f.params[1].ty);
    assert_eq!(p.types[f.params[0].ty as usize], Ty::Array { elem: f.ret, len: 3 });
    assert_eq!(p.type_name(f.params[0].ty), "[[Int; 2]; 3]");
}
