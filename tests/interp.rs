// Tests for the interpreter: the output of every program in `programs/ok`, one
// test per runtime bug code with its line and values, value origins, blame,
// step and depth limits, what work on texts and lists costs, and the text form of floats.
// Calls `vet::interp::call` and `vet::value`; depends on the parser, the type
// checker and `vet::stack` for programs that are nested deeply.

use vet::interp::{call, Limits, Outcome, MAX_DEPTH};
use vet::lexer::{Source, Span};
use vet::parser::parse;
use vet::report::{to_text, Created, Report, Severity};
use vet::stack::on_big_stack;
use vet::typed::Program;
use vet::types::check_types;
use vet::value::{float_text, Origin, Value, INPUT};

fn program(text: &str) -> Program {
    let ast = parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{text}"));
    check_types(&ast).unwrap_or_else(|r| panic!("does not check: {r:#?}\n{text}"))
}

fn input(n: i64) -> Value {
    Value::Int(n, Origin { func: INPUT, span: Span { start: 0, end: 0 } })
}

/// Outcome and output of one function, with a step limit that only an endless
/// loop reaches.
fn run_with(text: &str, func: &str, args: Vec<Value>, steps: u64) -> (Outcome, String) {
    let p = program(text);
    let index = p.funcs.iter().position(|f| f.name == func).expect("the function exists") as u32;
    let mut out = String::new();
    let outcome = call(&p, index, args, &Limits { steps, depth: MAX_DEPTH }, &mut out);
    (outcome, out)
}

fn run(text: &str, func: &str, args: Vec<Value>) -> Outcome {
    run_with(text, func, args, 10_000_000).0
}

/// The Int that `f` returns for Int arguments.
fn int(text: &str, args: &[i64]) -> i64 {
    match run(text, "f", args.iter().map(|n| input(*n)).collect()) {
        Outcome::Done(Value::Int(n, _)) => n,
        other => panic!("expected an Int, got {other:?}\n{text}"),
    }
}

/// The bug that `f` stops with, for Int arguments.
fn bug(text: &str, args: &[i64]) -> Report {
    match run(text, "f", args.iter().map(|n| input(*n)).collect()) {
        Outcome::Bug(r) => r,
        other => panic!("expected a bug, got {other:?}\n{text}"),
    }
}

fn line(text: &str, span: Span) -> u32 {
    Source::new("t.vet", text).line_col(span.start).0
}

fn assert_values(r: &Report, expected: &[(&str, &str)]) {
    let got: Vec<(&str, &str)> = r.values.iter().map(|(n, v)| (n.as_str(), v.as_str())).collect();
    assert_eq!(got, expected, "{r:#?}");
}

/// Checks code, line and values of the bug, and returns it.
fn assert_bug(text: &str, args: &[i64], code: &str, at: u32, values: &[(&str, &str)]) -> Report {
    let r = bug(text, args);
    assert_eq!((r.code, line(text, r.at)), (code, at), "{r:#?}\n{text}");
    assert_eq!(r.severity, Severity::Error);
    assert_eq!((&r.fix, &r.replay), (&None, &None), "Task 6 fills these");
    assert_values(&r, values);
    r
}

fn created_line(text: &str, r: &Report) -> u32 {
    match &r.created {
        Some(Created::At { span, .. }) => line(text, *span),
        other => panic!("expected a place, got {other:?}\n{r:#?}"),
    }
}

// ---------------------------------------------------------------- programs

#[test]
fn ok_programs_match_output() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/programs/ok");
    let mut count = 0;
    for entry in std::fs::read_dir(dir).expect("programs/ok exists") {
        let path = entry.expect("a directory entry").path();
        if path.extension().is_some_and(|e| e == "vet") {
            let text = std::fs::read_to_string(&path).expect("readable");
            let expected = std::fs::read_to_string(path.with_extension("out")).expect("an .out file");
            let (outcome, out) = run_with(&text, "main", vec![], 10_000_000);
            assert!(matches!(outcome, Outcome::Done(Value::Unit)), "{}: {outcome:?}", path.display());
            assert_eq!(out, expected, "{}", path.display());
            count += 1;
        }
    }
    assert!(count >= 12, "found only {count} programs in {dir}");
}

// ---------------------------------------------------------------- one per code

#[test]
fn r001_overflow() {
    let text = "fn f(a: Int, b: Int) -> Int {\n  let c = b;\n  return a +\n    c;\n}\n";
    let max = i64::MAX;
    let r = assert_bug(text, &[max, 1], "R001", 3, &[("a", "9223372036854775807"), ("c", "1")]);
    assert_eq!(r.func.as_deref(), Some("f"));
    assert_eq!(r.blame.as_deref(), Some("f"));
    assert_eq!(r.created, Some(Created::Input { func: "f".into(), at: Span { start: 3, end: 4 } }));
    let min = i64::MIN;
    let one = |e: &str| format!("fn f(a: Int) -> Int {{\n  return {e};\n}}\n");
    assert_bug(&one("a - 1"), &[min], "R001", 2, &[("a", "-9223372036854775808")]);
    assert_bug(&one("a * 2"), &[max], "R001", 2, &[("a", "9223372036854775807")]);
    assert_bug(&one("a * a"), &[max], "R001", 2, &[("a", "9223372036854775807")]);
    assert_bug(&one("-a"), &[min], "R001", 2, &[("a", "-9223372036854775808")]);
    assert_bug(&one("a / -1"), &[min], "R001", 2, &[("a", "-9223372036854775808")]);
    assert_bug(&one("a % -1"), &[min], "R001", 2, &[("a", "-9223372036854775808")]);
}

#[test]
fn r002_division_by_zero() {
    let text = "fn f(a: Int, b: Int) -> Int {\n  let low = b - 2;\n  let r = 10 / a;\n  return (a + 1) / (low + 1);\n}\n";
    let r = assert_bug(text, &[4, 1], "R002", 4, &[("a + 1", "5"), ("low + 1", "0")]);
    assert_eq!(created_line(text, &r), 4);
    assert_bug(text, &[0, 1], "R002", 3, &[("a", "0")]);
    let rem = "fn f(a: Int, b: Int) -> Int {\n  let low = b - 2;\n  return a % low;\n}\n";
    let r = assert_bug(rem, &[4, 2], "R002", 3, &[("a", "4"), ("low", "0")]);
    // The divisor broke the rule, not the first operand.
    assert_eq!(created_line(rem, &r), 2);
}

#[test]
fn r003_index_out_of_range() {
    let text = "fn f(i: Int) -> Int {\n  let items = [1, 2, 3];\n  let k = i + 1;\n  return items[k];\n}\n";
    let r = assert_bug(text, &[2], "R003", 4, &[("k", "3"), ("len(items)", "3")]);
    assert_eq!(created_line(text, &r), 3);
    assert_bug(text, &[-2], "R003", 4, &[("k", "-1"), ("len(items)", "3")]);
    assert_eq!(int(text, &[1]), 3);
    let write = "struct S {\n  grid: [[Int; 2]; 3],\n}\nfn f(i: Int) {\n  var s = S { grid: [[0; 2]; 3] };\n  s.grid[1][i] = 10 / 0;\n}\n";
    // The index is checked before the value is computed.
    assert_bug(write, &[2], "R003", 6, &[("i", "2"), ("len(s.grid[1])", "2")]);
    assert_bug(write, &[1], "R002", 6, &[]);
    let literal = "fn f() -> Int {\n  let a = [1, 2];\n  return a[5];\n}\n";
    assert_bug(literal, &[], "R003", 3, &[("len(a)", "2")]);
    // Each name once, or the JSON object has the same key twice.
    let end = "fn f() -> Int {\n  let a = [1, 2];\n  return a[len(a)];\n}\n";
    assert_bug(end, &[], "R003", 3, &[("len(a)", "2")]);
}

#[test]
fn r004_number_cannot_become_int() {
    let text = "fn f(a: Int, b: Int) -> Int {\n  let x = to_float(a) / to_float(b);\n  return to_int(x);\n}\n";
    let r = assert_bug(text, &[0, 0], "R004", 3, &[("x", "nan")]);
    assert_eq!(created_line(text, &r), 2);
    assert_bug(text, &[1, 0], "R004", 3, &[("x", "inf")]);
    assert_bug(text, &[-1, 0], "R004", 3, &[("x", "-inf")]);
    // The highest Int rounds up to 2^63, which is one too large.
    assert_bug(text, &[i64::MAX, 1], "R004", 3, &[("x", "9.223372036854776e18")]);
    assert_eq!(int(text, &[i64::MIN, 1]), i64::MIN);
    // The largest Float below 2^63, and the first one below -2^63.
    assert_eq!(int("fn f() -> Int {\n  return to_int(9223372036854774784.0);\n}\n", &[]), 9223372036854774784);
    assert_bug("fn f() -> Int {\n  return to_int(-9223372036854777856.0);\n}\n", &[], "R004", 2, &[]);
}

#[test]
fn r006_call_depth() {
    let text = "fn f(n: Int) -> Int {\n  if n == 0 {\n    return 0;\n  }\n  return n + f(n - 1);\n}\n";
    let last_ok = MAX_DEPTH as i64 - 1;
    assert_eq!(int(text, &[last_ok]), last_ok * (last_ok + 1) / 2);
    let r = assert_bug(text, &[last_ok + 1], "R006", 5, &[]);
    assert_eq!(r.func.as_deref(), Some("f"));
    assert_eq!(r.blame.as_deref(), Some("f"));
    // `vet check` must reach the depth limit before its step limit.
    let (outcome, _) = run_with(text, "f", vec![input(-1)], 100_000);
    assert!(matches!(outcome, Outcome::Bug(ref r) if r.code == "R006"), "{outcome:?}");
}

const AVERAGE: &str = "\
fn average(total: Int, count: Int) -> Int
  requires count > 0
{
  return total / count;
}

fn f(found: Int, skipped: Int) -> Int {
  let count = found - skipped;
  return average(100, count);
}
";

#[test]
fn r012_requires_broken() {
    let r = assert_bug(AVERAGE, &[3, 3], "R012", 9, &[("count", "0")]);
    assert_eq!(r.message, "contract broken: count > 0");
    assert_eq!(created_line(AVERAGE, &r), 8);
    // The exact layout of the design document.
    let text = to_text(&r, &Source::new("report.vet", AVERAGE));
    let expected = "\
error R012: contract broken: count > 0
  at        report.f, line 9: average(100, count)
  value     count = 0
  created   report.f, line 8: count = found - skipped
  blame     caller
";
    assert_eq!(text, expected);
}

#[test]
fn r013_ensures_broken() {
    let text = "struct R {\n  low: Int,\n  high: Int,\n}\nfn f(a: Int, b: Int) -> Int\n  ensures result >= 0\n  ensures result > r(a, b).low && result != a\n{\n  let sum = a + b;\n  return sum;\n}\nfn r(a: Int, b: Int) -> R {\n  return R { low: a, high: b };\n}\n";
    let r = assert_bug(text, &[3, -5], "R013", 6, &[("result", "-2")]);
    assert_eq!(r.message, "contract broken: result >= 0");
    assert_eq!(created_line(text, &r), 9);
    // Each name once, in the order they appear.
    assert_bug(text, &[3, 0], "R013", 7, &[("result", "3"), ("a", "3"), ("b", "0")]);
}

// ---------------------------------------------------------------- origins

#[test]
fn origin_survives_variables() {
    let text = "fn f(n: Int) -> Int {\n  let a = n;\n  let zero = a - a;\n  let b = zero;\n  let c = b;\n  return a / c;\n}\n";
    let r = assert_bug(text, &[7], "R002", 6, &[("a", "7"), ("c", "0")]);
    assert_eq!(created_line(text, &r), 3);
    // A literal is a source too.
    let text = "fn f() -> Int {\n  let a = 1;\n  let zero = 0;\n  let b = zero;\n  let c = b;\n  return a / c;\n}\n";
    assert_eq!(created_line(text, &bug(text, &[])), 3);
}

#[test]
fn origin_survives_containers_and_calls() {
    let text = "\
struct S {
  items: [Int; 3],
}

enum E {
  Holds { inner: S },
}

fn zero() -> Int {
  return 5 - 5;
}

fn pass(s: S) -> S {
  return s;
}

fn divide(a: Int, s: S) -> Int {
  return a / s.items[1];
}

fn f() -> Int {
  var s = S { items: [1, 2, 3] };
  s.items[1] = zero();
  let e = E.Holds { inner: pass(s) };
  match e {
    E.Holds { inner } => {
      return divide(1, inner);
    }
  }
}
";
    let r = assert_bug(text, &[], "R002", 18, &[("a", "1"), ("s.items[1]", "0")]);
    assert_eq!(created_line(text, &r), 10);
    assert!(matches!(&r.created, Some(Created::At { func, .. }) if func == "zero"), "{r:#?}");
    assert_eq!(r.func.as_deref(), Some("divide"));
}

#[test]
fn origin_of_generated_input() {
    let text = "fn g(n: Int) -> Int {\n  return 1 / n;\n}\nfn f(n: Int) -> Int {\n  return g(n);\n}\n";
    let r = assert_bug(text, &[0], "R002", 2, &[("n", "0")]);
    assert_eq!(r.func.as_deref(), Some("g"));
    // The input was made for `f`, the function that was asked to run.
    assert_eq!(r.created, Some(Created::Input { func: "f".into(), at: Span { start: 43, end: 44 } }));
}

#[test]
fn contract_origin_prefers_a_value_that_is_not_a_literal() {
    let text = "fn g(low: Int, high: Int)\n  requires low < high\n{\n}\nfn f(n: Int) {\n  let low = 5;\n  let high = n - 1;\n  g(low, high);\n}\n";
    let r = assert_bug(text, &[1], "R012", 8, &[("low", "5"), ("high", "0")]);
    assert_eq!(created_line(text, &r), 7);
}

#[test]
fn contract_origin_of_a_whole_array() {
    let head = "fn g(a: [Int; 3])\n  requires a == [0, 0, 0]\n{\n}\nfn f() {\n";
    // Every element was made on one line, so that line made the array.
    let text = format!("{head}  let a = [1, 2, 3];\n  g(a);\n}}\n");
    let r = assert_bug(&text, &[], "R012", 7, &[("a", "[1, 2, 3]")]);
    assert_eq!(created_line(&text, &r), 6);
    // Here no single line did.
    let text = format!("{head}  var a = [1, 2, 3];\n  a[0] = 4;\n  g(a);\n}}\n");
    assert_eq!(assert_bug(&text, &[], "R012", 8, &[("a", "[4, 2, 3]")]).created, None);
}

// ---------------------------------------------------------------- contracts

#[test]
fn requires_blames_caller() {
    let r = bug(AVERAGE, &[3, 3]);
    assert_eq!(r.func.as_deref(), Some("f"));
    assert_eq!(r.blame.as_deref(), Some("caller"));
}

#[test]
fn ensures_blames_function() {
    let text = "fn half(n: Int) -> Int\n  ensures result * 2 == n\n{\n  return n / 2;\n}\nfn f(n: Int) -> Int {\n  return half(n);\n}\n";
    let r = assert_bug(text, &[3], "R013", 2, &[("result", "1"), ("n", "3")]);
    assert_eq!(r.func.as_deref(), Some("half"));
    assert_eq!(r.blame.as_deref(), Some("half"));
}

#[test]
fn own_requires_is_skipped_but_not_in_a_nested_call() {
    let text = "fn f(n: Int) -> Int\n  requires n > 0\n{\n  return f(n - 1);\n}\n";
    assert!(matches!(run(text, "f", vec![input(0)]), Outcome::Skipped));
    assert_bug(text, &[1], "R012", 4, &[("n", "0")]);
}

#[test]
fn debug_contracts_run() {
    let text = "fn f(n: Int) -> Int\n  debug requires n > 0\n  debug ensures result > 5\n{\n  return n;\n}\n";
    assert!(matches!(run(text, "f", vec![input(0)]), Outcome::Skipped));
    assert_bug(text, &[1], "R013", 3, &[("result", "1")]);
}

#[test]
fn a_bug_inside_a_contract_belongs_to_its_function() {
    let text = "fn g(n: Int)\n  requires n + 1 > 0\n{\n}\nfn f(n: Int) {\n  g(n);\n}\n";
    let r = assert_bug(text, &[i64::MAX], "R001", 2, &[("n", "9223372036854775807")]);
    assert_eq!((r.func.as_deref(), r.blame.as_deref()), (Some("g"), Some("g")));
    // Also in the contract of the function that was asked to run.
    let own = "fn f(n: Int)\n  requires n + 1 > 0\n{\n}\n";
    assert_bug(own, &[i64::MAX], "R001", 2, &[("n", "9223372036854775807")]);
    // A contract that breaks the rule of a function it calls is that call's bug.
    let nested = "fn small(n: Int) -> Bool\n  requires n < 100\n{\n  return n < 10;\n}\nfn f(n: Int)\n  requires small(n)\n{\n}\n";
    let r = assert_bug(nested, &[100], "R012", 7, &[("n", "100")]);
    assert_eq!(r.func.as_deref(), Some("f"));
}

#[test]
fn ensures_is_not_checked_after_a_failure() {
    let text = "error E {\n  Bad { n: Int },\n}\nfn f(n: Int) -> Int\n  errors E\n  ensures 1 / n == 0\n{\n  if n == 0 {\n    fail E.Bad { n: n };\n  }\n  return n;\n}\n";
    let p = program(text);
    match run(text, "f", vec![input(0)]) {
        Outcome::Failed(ty, Value::Enum { variant: 0, fields }) => {
            assert_eq!(p.type_name(ty), "E");
            assert!(matches!(fields[..], [Value::Int(0, _)]));
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn contract_values_are_paths_and_long_arrays_are_short() {
    let text = "\
struct P {
  size: Int,
  items: [Int; 100],
}

enum Kind {
  Plain,
  Sized { p: Int },
}

fn g(p: P, kind: Kind)
  requires p.items[p.size] == p.size && p.items == [1; 100] && kind == Kind.Plain
{
}

fn f() {
  g(P { size: 4, items: [0; 100] }, Kind.Sized { p: 2 });
}
";
    let items = "[0, 0, 0, 0, 0, 0, 0, 0, ... 92 more]";
    assert_bug(text, &[], "R012", 17, &[("p.items", items), ("p.size", "4"), ("kind", "Kind.Sized { p: 2 }")]);
}

#[test]
fn names_that_no_arm_bound_are_not_listed() {
    let text = "enum E {\n  A { x: Int },\n  B { y: Int },\n}\nfn g(e: E)\n  requires match e {\n    E.A { x } => x > 0,\n    E.B { y } => y > 0,\n  }\n{\n}\nfn f() {\n  g(E.B { y: 0 });\n}\n";
    assert_bug(text, &[], "R012", 13, &[("e", "E.B { y: 0 }"), ("y", "0")]);
}

// ---------------------------------------------------------------- control flow

#[test]
fn a_caught_failure_keeps_the_pending_operands() {
    let text = "\
error E {
  Bad { code: Int },
}

fn g(n: Int) -> Int
  errors E
{
  var i = 0;
  while true {
    for j in 0..3 {
      if i + j == n {
        fail E.Bad { code: 1 + (2 + n) };
      }
    }
    i = i + 1;
    if i > 5 {
      return 7;
    }
  }
}

fn h(n: Int) -> Int
  errors E
{
  return 1000 + g(g(n)?)?;
}

fn f(n: Int) -> Int {
  let items = [1, h(n) catch {
    E.Bad { code } => code * 10000 + 20 + g(50) catch {
      E.Bad => 0,
    },
  }, 300];
  return items[0] + items[1] + items[2];
}
";
    assert_eq!(int(text, &[4]), 1 + 70000 + 20 + 7 + 300);
    // The inner call returns 7, and then the outer one fails: 7 = 5 + 2.
    assert_eq!(int(text, &[50]), 1 + 100000 + 20 + 7 + 300);
}

#[test]
fn paths_can_start_at_a_call_or_at_result() {
    let text = "\
struct S {
  grid: [[Int; 2]; 2],
}

fn make(a: Int) -> S
  ensures result.grid[a - a][1] == a && len(result.grid[1]) == 2
{
  return S { grid: [[5, a], [6, 7]] };
}

fn f(i: Int, j: Int) -> Int {
  return make(3).grid[i][j] * 10 + len(make(3).grid[i]);
}
";
    assert_eq!(int(text, &[0, 1]), 32);
    assert_eq!(int(text, &[1, 0]), 62);
    assert_bug(text, &[1, 2], "R003", 12, &[("j", "2"), ("len(make(3).grid[i])", "2")]);
    // `len` copies nothing, but an index in its argument is still checked.
    let text = "fn f(i: Int) -> Int {\n  let a = [[1, 2, 3]; 2];\n  return len(a[i]);\n}\n";
    assert_eq!(int(text, &[1]), 3);
    assert_bug(text, &[2], "R003", 3, &[("i", "2"), ("len(a)", "2")]);
}

#[test]
fn break_and_continue_leave_a_match_inside_the_loop() {
    let text = "\
fn f(n: Int) -> Int {
  var sum = 0;
  for i in 0..10 {
    match i {
      2 => {
        continue;
      }
      5 => {
        if n > 0 {
          break;
        }
      }
      _ => {
        sum = sum + i;
      }
    }
    sum = sum + 100;
  }
  return sum;
}
";
    assert_eq!(int(text, &[1]), 1 + 3 + 4 + 400);
    assert_eq!(int(text, &[0]), 1 + 3 + 4 + 6 + 7 + 8 + 9 + 900);
}

#[test]
fn values_with_the_most_levels_work_on_a_small_stack() {
    let mut lines = "  let a1 = [n];\n".to_string();
    for i in 2..=198 {
        lines.push_str(&format!("  let a{i} = [a{}];\n", i - 1));
    }
    let text = format!("fn f(n: Int) -> Int {{\n{lines}  let b = a198;\n  if a198 == b {{\n    return 1;\n  }}\n  return 0;\n}}\n");
    assert_eq!(int(&text, &[5]), 1);
}

// ---------------------------------------------------------------- limits

#[test]
fn endless_loop_is_not_finished() {
    for body in ["while true {\n  }", "var n = 0;\n  while n >= 0 {\n    n = 1 - n;\n  }", "while true {\n    continue;\n  }"] {
        let text = format!("fn f() {{\n  {body}\n}}\n");
        let (outcome, _) = run_with(&text, "f", vec![], 100_000);
        assert!(matches!(outcome, Outcome::NotFinished), "{outcome:?}\n{text}");
    }
    let text = "fn f() {\n  for i in 0..9223372036854775807 {\n  }\n}\n";
    assert!(matches!(run_with(text, "f", vec![], 100_000).0, Outcome::NotFinished));
}

#[test]
fn a_large_copy_costs_steps() {
    // 100 copies of 100,000 elements each: few statements, much time.
    let text = "fn f() {\n  let a = [0; 100000];\n  for i in 0..100 {\n    let b = a;\n  }\n}\n";
    assert!(matches!(run_with(text, "f", vec![], 100_000).0, Outcome::NotFinished));
    // To read or write one element, or to ask for the length, copies nothing.
    let text = "fn f() {\n  var a = [0; 100000];\n  for i in 0..1000 {\n    a[i] = a[i + 1] + len(a);\n  }\n}\n";
    assert!(matches!(run_with(text, "f", vec![], 100_000).0, Outcome::Done(Value::Unit)));
}

/// One step for each character and not for each byte, so the limit counts rounds.
#[test]
fn a_round_over_a_text_costs_one_step() {
    let needs = |text: &str| {
        let code = format!("fn f() {{\n  for c in \"{text}\" {{\n  }}\n}}\n");
        (0..100).find(|steps| matches!(run_with(&code, "f", vec![], *steps).0, Outcome::Done(_))).expect("few steps are enough")
    };
    assert_eq!([needs("a"), needs("abcde"), needs("é€😀ab")].map(|n| n - needs("")), [1, 5, 5]);
}

/// A function that adds to a field of its caller works on the text itself. With a copy
/// for each call, the steps and the time would grow with the square of the rounds. The
/// time is only compared in `--release`, because other tests run at the same time.
#[test]
fn edit_does_not_copy() {
    let text = "struct S {\n  out: Text,\n  n: Int,\n}\nfn add(edit s: S) {\n  append(edit s.out, \"x\");\n}\nfn deep(edit s: S) {\n  add(edit s);\n}\n\
                fn f(rounds: Int) -> Int {\n  var s = S { out: copy(\"\"), n: 0 };\n  for i in 0..rounds {\n    deep(edit s);\n  }\n  return len(s.out);\n}\n";
    let ends = |rounds: i64, steps: u64| match run_with(text, "f", vec![input(rounds)], steps).0 {
        Outcome::Done(v) => {
            assert!(matches!(v, Value::Int(n, _) if n == rounds), "{v:?}");
            true
        }
        Outcome::NotFinished => false,
        other => panic!("{other:?}"),
    };
    const LIMIT: u64 = 10_000_000;
    assert!(ends(40_000, LIMIT));
    let (mut few, mut enough) = (0, LIMIT);
    while enough - few > 1 {
        let middle = (few + enough) / 2;
        if ends(20_000, middle) { enough = middle } else { few = middle }
    }
    assert!(ends(40_000, 2 * enough + 100) && !ends(40_000, 2 * enough - 100), "20,000 rounds need {enough} steps");
    if !cfg!(debug_assertions) {
        assert_not_quadratic(|rounds| assert!(ends(rounds, LIMIT)));
    }
}

/// The time that this thread had a core. Other programs do not count, so a computer with a
/// high load gives nearly the same time.
fn cpu_time() -> std::time::Duration {
    // A `timespec` of a 64-bit system.
    #[repr(C)]
    struct Time {
        seconds: i64,
        nanos: i64,
    }
    extern "C" {
        fn clock_gettime(clock: i32, time: *mut Time) -> i32;
    }
    const THREAD: i32 = if cfg!(target_os = "macos") { 16 } else { 3 };
    let mut t = Time { seconds: 0, nanos: 0 };
    // SAFETY: `t` has the layout that the function fills.
    assert_eq!(unsafe { clock_gettime(THREAD, &mut t) }, 0);
    std::time::Duration::new(t.seconds as u64, t.nanos as u32)
}

/// 40,000 rounds need less than 3 times the work of 20,000. Quadratic work needs 4 times.
fn assert_not_quadratic(run: impl Fn(i64)) {
    let time = |rounds: i64| {
        let start = cpu_time();
        run(rounds);
        cpu_time() - start
    };
    // Both in turns, because a loaded computer can move the thread to a slower core.
    let pairs: Vec<_> = (0..7).map(|_| (time(20_000), time(40_000))).collect();
    let (one, two) = (pairs.iter().map(|p| p.0).min().expect("seven"), pairs.iter().map(|p| p.1).min().expect("seven"));
    assert!(two < 3 * one, "{one:?} and {two:?}: {pairs:?}");
}

/// Nothing keeps a second owner of a list, so no operation copies all elements. Row by row:
/// a call with `read` and with `edit`, an index, and a `match` whose names look into an
/// element, which ends in each way. The time is compared only in `--release`.
#[test]
fn lists_are_not_quadratic() {
    let text = "enum Item {\n  Empty,\n  Named { name: Text, sizes: List<Int> },\n}\nstruct Bag {\n  items: List<Item>,\n  sizes: List<Int>,\n}\n\
        fn count(read items: List<Item>) -> Int {\n  return len(items);\n}\n\
        fn add(edit items: List<Item>, n: Int)\n  requires n == 0 || match items[0] {\n    Item.Named { name, sizes } => len(name) > 0 && len(sizes) > 0,\n    Item.Empty => false,\n  }\n{\n  push(edit items, Item.Empty);\n}\n\
        fn f(rounds: Int) -> Int {\n  var bag = Bag { items: list<Item> [], sizes: list<Int> [] };\n  push(edit bag.items, Item.Named { name: to_text(1), sizes: list<Int> [] });\n  var sum = 0;\n  \
        for i in 0..rounds {\n    match bag.items[0] {\n      Item.Named { name, sizes } => {\n        sum = sum + len(name) + len(sizes) * 0;\n      }\n      Item.Empty => {\n      }\n    }\n    \
        let kept = match bag.items[0] {\n      Item.Named { name, sizes } => len(sizes),\n      Item.Empty => 0,\n    };\n    \
        for k in 0..2 {\n      match bag.items[0] {\n        Item.Named { name, sizes } => {\n          if k == 0 {\n            continue;\n          }\n          break;\n        }\n        Item.Empty => {\n        }\n      }\n    }\n    \
        grow(edit bag.items[0], i);\n    push(edit bag.sizes, i);\n    sum = sum + bag.sizes[i] * 0 + count(bag.items) * 0;\n    add(edit bag.items, i);\n  }\n  return sum;\n}\n\
        fn grow(edit item: Item, i: Int) {\n  match take item {\n    Item.Named { name, sizes } => {\n      var more = take sizes;\n      push(edit more, i);\n      item = Item.Named { name: take name, sizes: take more };\n    }\n    Item.Empty => {\n      item = Item.Empty;\n    }\n  }\n}\n";
    const LIMIT: u64 = 100_000_000;
    let p = program(text);
    let index = p.funcs.iter().position(|f| f.name == "f").expect("`f`") as u32;
    let run = |rounds: i64| {
        let run = vet::interp::call_counted(&p, index, vec![input(rounds)], &Limits { steps: LIMIT, depth: MAX_DEPTH }, &mut String::new());
        assert!(matches!(run.outcome, Outcome::Done(Value::Int(n, _)) if n == rounds), "{:?}", run.outcome);
        run.steps
    };
    let (one, two) = (run(2_000), run(4_000));
    assert!(two < one * 2 + 100, "{one} and {two} steps");
    if !cfg!(debug_assertions) {
        assert_not_quadratic(|rounds| {
            run(rounds);
        });
    }
}

/// `vet check` keeps the arguments of a run to show them, so the first change of a list from
/// outside copies all elements. That one costs steps, and the next one does not.
#[test]
fn a_change_of_a_shared_list_costs_steps() {
    let p = program("fn f(take xs: List<Int>, rounds: Int) {\n  var all = take xs;\n  for i in 0..rounds {\n    push(edit all, i);\n  }\n}\n");
    let steps = |list: Value, rounds: i64| vet::interp::call_counted(&p, 0, vec![list, input(rounds)], &Limits { steps: 1_000_000, depth: MAX_DEPTH }, &mut String::new()).steps;
    let list = || Value::List(vet::value::Items::new(vec![input(1); 100_000]), Origin { func: INPUT, span: Span { start: 0, end: 0 } });
    let kept = list();
    let more = |rounds: i64| steps(kept.clone(), rounds) - steps(list(), rounds);
    assert!(more(1) > 5_000, "{} steps", more(1));
    assert_eq!((more(0), more(10)), (0, more(1)));
}

/// `insert` and `remove` pay for the elements that they move, and `copy` and `==` for all.
#[test]
fn work_on_lists_costs_steps() {
    let run = |body: &str, limit: u64| {
        let text = format!("fn f() {{\n  var xs = list<Int> [];\n  for i in 0..16000 {{\n    push(edit xs, i);\n  }}\n  let ys = copy(xs);\n  for i in 0..100 {{\n    {body}\n  }}\n}}\n");
        run_with(&text, "f", vec![], limit).0
    };
    // 16,000 rounds with a few steps each, and then 100 times 1,000.
    for body in ["insert(edit xs, 0, 1);", "remove(edit xs, 0);", "let v = copy(xs);", "let v = xs == ys;"] {
        assert!(matches!(run(body, 120_000), Outcome::NotFinished), "{body}");
        assert!(matches!(run(body, 200_000), Outcome::Done(_)), "{body}");
    }
    for body in ["insert(edit xs, len(xs), 1);", "remove(edit xs, len(xs) - 1);", "push(edit xs, 1);", "pop(edit xs);", "let v = len(xs) + xs[5];", "xs[7] = i;"] {
        assert!(matches!(run(body, 70_000), Outcome::Done(_)), "{body}");
    }
}

#[test]
fn a_wide_literal_costs_steps() {
    let items = vec!["0"; 1000].join(", ");
    let text = format!("fn f() {{\n  for i in 0..2000 {{\n    let a = [{items}];\n  }}\n}}\n");
    assert!(matches!(run_with(&text, "f", vec![], 100_000).0, Outcome::NotFinished));
}

#[test]
fn a_long_text_costs_steps() {
    let text = format!("fn f()\n  effects Console\n{{\n  while true {{\n    print(\"{}\");\n  }}\n}}\n", "x".repeat(10_000));
    let (outcome, out) = run_with(&text, "f", vec![], 100_000);
    assert!(matches!(outcome, Outcome::NotFinished), "{outcome:?}");
    // One step pays for 16 bytes, so the output cannot fill the memory.
    assert!(out.len() < 100_000 * 17, "{} bytes", out.len());
}

/// Each operation that reads or makes all bytes of a text pays for them.
#[test]
fn work_on_texts_costs_steps() {
    let run = |body: &str| {
        let text = format!("fn f() {{\n  let t = \"{}\";\n  let u = copy(t);\n  for i in 0..100 {{\n    {body}\n  }}\n}}\n", "x".repeat(200_000));
        run_with(&text, "f", vec![], 100_000).0
    };
    for body in ["let v = copy(t);", "let v = t == u;", "if t != u {\n    }"] {
        let outcome = run(body);
        assert!(matches!(outcome, Outcome::NotFinished), "{outcome:?}: {body}");
    }
    // Looking at a text copies nothing.
    assert!(matches!(run("let v = len(t);"), Outcome::Done(Value::Unit)));
}

/// Each case with a text of the same length is one comparison. Another length costs nothing.
#[test]
fn a_match_on_a_text_costs_steps() {
    let run = |cases: &[&str], is_value: bool| {
        let texts = cases.iter().map(|end| "x".repeat(200_000 - 1) + end);
        let (open, close, body, rest) = if is_value { ("let v = match t", ";", "1,", "0,") } else { ("match t", "", "{\n      }", "{\n      }") };
        let cases: String = texts.map(|text| format!("      \"{text}\" => {body}\n")).collect();
        let text = format!("fn f() {{\n  let t = \"{}\";\n  for i in 0..20 {{\n    {open} {{\n{cases}      _ => {rest}\n    }}{close}\n  }}\n}}\n", "x".repeat(200_000));
        run_with(&text, "f", vec![], 100_000).0
    };
    for is_value in [false, true] {
        // 20 rounds of 3,125 steps for each comparison.
        assert!(matches!(run(&["a"], is_value), Outcome::Done(Value::Unit)));
        assert!(matches!(run(&["a", "b"], is_value), Outcome::NotFinished));
        assert!(matches!(run(&["ab", "bc", "cd", "de"], is_value), Outcome::Done(Value::Unit)));
    }
}

/// `append` adds to the bytes in place. After a `match` that looked at the text, the name of
/// the pattern no longer has them, or each `append` would copy the whole text.
#[test]
fn a_look_keeps_no_second_owner() {
    let run = |look: &str| {
        let text = format!(
            "enum State {{\n  Named {{ name: Text }},\n}}\nfn f() -> Int {{\n  var s = State.Named {{ name: \"{}\" }};\n  for i in 0..100 {{\n    {look}\n    \
             match take s {{\n      State.Named {{ name }} => {{\n        var t = take name;\n        append(edit t, \"y\");\n        s = State.Named {{ name: take t }};\n      }}\n    }}\n  }}\n  \
             match s {{\n    State.Named {{ name }} => {{\n      return len(name);\n    }}\n  }}\n}}\n",
            "x".repeat(200_000)
        );
        run_with(&text, "f", vec![], 100_000).0
    };
    let once = |way: &str| format!("while true {{\n      match s {{\n        State.Named {{ name }} => {{\n          {way}\n        }}\n      }}\n    }}");
    for look in [
        String::new(),
        "match s {\n      State.Named { name } => {\n      }\n    }".to_string(),
        "let n = match s {\n      State.Named { name } => len(name),\n    };".to_string(),
        once("break;"),
        format!("for k in 0..2 {{\n      {}\n    }}", "match s {\n        State.Named { name } => {\n          continue;\n        }\n      }"),
    ] {
        let outcome = run(&look);
        assert!(matches!(outcome, Outcome::Done(Value::Int(200_100, _))), "{outcome:?}\n{look}");
    }
}

/// The names of a `requires` are for its report. When the body starts, they are gone.
#[test]
fn a_contract_keeps_no_second_owner() {
    let text = format!(
        "enum State {{\n  Named {{ name: Text }},\n}}\nfn add(edit s: State)\n  requires match s {{\n    State.Named {{ name }} => len(name) > 0,\n  }}\n{{\n  match take s {{\n    State.Named {{ name }} => {{\n      \
         var t = take name;\n      append(edit t, \"y\");\n      s = State.Named {{ name: take t }};\n    }}\n  }}\n}}\nfn f() {{\n  var s = State.Named {{ name: \"{}\" }};\n  for i in 0..100 {{\n    add(edit s);\n  }}\n}}\n",
        "x".repeat(200_000)
    );
    let outcome = run_with(&text, "f", vec![], 100_000).0;
    assert!(matches!(outcome, Outcome::Done(_)), "{outcome:?}");
}

/// `created` is the last `append` that changed the text.
#[test]
fn append_is_the_origin_of_the_text() {
    let text = "fn short(read t: Text)\n  requires len(t) < 2\n{\n}\nfn f() {\n  var t = \"\";\n  append(edit t, \"a\");\n  append(edit t, \"b\");\n  append(edit t, \"\");\n  short(t);\n}\n";
    let r = assert_bug(text, &[], "R012", 10, &[("t", "\"ab\"")]);
    assert_eq!(created_line(text, &r), 8);
}

/// A report writes the source on one line, and `//` in a text is no comment there.
#[test]
fn a_text_with_slashes_stays_in_the_report() {
    let text = "fn f(n: Int) -> Int {\n  return n /\n    (len(\"a // b\") - // a comment\n      len(\"c // d\"));\n}\n";
    let divisor = "len(\"a // b\") - len(\"c // d\")";
    let r = assert_bug(text, &[1], "R002", 2, &[("n", "1"), (divisor, "0")]);
    assert_eq!(r.message, format!("division by zero: n / ({divisor})"));
}

#[test]
fn a_copy_of_nested_values_costs_more_than_one_of_numbers() {
    // Each element needs two allocations of its own.
    let text = "struct S {\n  a: [Int; 1],\n}\nfn f() {\n  let a = [S { a: [0] }; 5000];\n  for i in 0..30 {\n    let b = a;\n  }\n}\n";
    assert!(matches!(run_with(text, "f", vec![], 100_000).0, Outcome::NotFinished));
    let text = "fn f() {\n  let a = [0; 5000];\n  for i in 0..30 {\n    let b = a;\n  }\n}\n";
    assert!(matches!(run_with(text, "f", vec![], 100_000).0, Outcome::Done(Value::Unit)));
}

/// One call sits below many blocks and as many operators as the parser allows.
/// Only the parser and the checker need the big stack. `call` runs on the thread
/// of the test, which has 2 MiB.
#[test]
fn r006_in_the_deepest_nesting() {
    let deepest = |blocks: usize, parens: usize, chain: usize| {
        let open = "if n > 0 {\n".repeat(blocks);
        let close = "}\n".repeat(blocks);
        let inner = format!("f(n){}", " + 1".repeat(chain));
        let value = format!("{}{inner}{}", "-(".repeat(parens), ")".repeat(parens));
        format!("fn f(n: Int) -> Int {{\n{open}return {value};\n{close}return 0;\n}}\n")
    };
    let parses = |text: &str| parse(&Source::new("t.vet", text)).is_ok();
    let programs = on_big_stack(|| {
        // The most levels that still parse, for each shape.
        let most = |make: &dyn Fn(usize) -> String| (1..=200).rev().find(|n| parses(&make(*n))).expect("some depth parses");
        let blocks = most(&|n| deepest(n, 0, 0));
        let parens = most(&|n| deepest(1, n, 0));
        let chain = most(&|n| deepest(1, 0, n));
        let both = most(&|n| deepest(n, 0, chain));
        assert!(blocks > 90 && parens > 90 && chain > 190, "{blocks} {parens} {chain}");
        [deepest(blocks, 0, 0), deepest(1, parens, 0), deepest(1, 0, chain), deepest(both, 0, chain)]
            .map(|text| program(&text))
    })
    .expect("the thread starts");
    for p in programs {
        let outcome = call(&p, 0, vec![input(1)], &Limits { steps: u64::MAX, depth: MAX_DEPTH }, &mut String::new());
        assert!(matches!(outcome, Outcome::Bug(ref r) if r.code == "R006"), "{outcome:?}");
    }
}

// ---------------------------------------------------------------- numbers

#[test]
fn lowest_int_literal() {
    assert_eq!(int("fn f() -> Int {\n  return -9223372036854775808;\n}\n", &[]), i64::MIN);
    let text = "fn f(n: Int) -> Int {\n  match n {\n    -9223372036854775808 => {\n      return 1;\n    }\n    _ => {\n      return 2;\n    }\n  }\n}\n";
    assert_eq!(int(text, &[i64::MIN]), 1);
    assert_eq!(int(text, &[i64::MAX]), 2);
}

#[test]
fn float_text_values() {
    for (f, text) in [
        (1.0, "1.0"),
        (0.1, "0.1"),
        (1e300, "1e300"),
        (-0.0, "-0.0"),
        (0.0, "0.0"),
        (f64::NAN, "nan"),
        (-f64::NAN, "nan"),
        (f64::INFINITY, "inf"),
        (f64::NEG_INFINITY, "-inf"),
        (-1234.5, "-1234.5"),
        (120.0, "120.0"),
        (0.1 + 0.2, "0.30000000000000004"),
        (1.5e-5, "0.000015"),
        (1.5e-6, "1.5e-6"),
        (1e16, "10000000000000000.0"),
        (12345678901234567.0, "12345678901234568.0"),
        (1e17, "1e17"),
        (-1.25e-7, "-1.25e-7"),
        (5e-324, "5e-324"),
        (f64::MAX, "1.7976931348623157e308"),
        (9007199254740993.0, "9007199254740992.0"),
    ] {
        assert_eq!(float_text(f), text);
        assert!(f.is_nan() || float_text(f).parse::<f64>() == Ok(f), "{text} does not read back");
    }
}

#[test]
fn equality_ignores_origins_and_follows_ieee() {
    let at = |n: u32| Origin { func: n, span: Span { start: n, end: n } };
    let list = |f: f64, n: u32| Value::Array(vec![Value::Struct(vec![Value::Float(f, at(n))])]);
    assert!(list(1.5, 1).same(&list(1.5, 2)));
    assert!(list(0.0, 1).same(&list(-0.0, 2)));
    assert!(!list(f64::NAN, 1).same(&list(f64::NAN, 1)));
    let variant = |v: u32| Value::Enum { variant: v, fields: vec![] };
    assert!(variant(1).same(&variant(1)) && !variant(1).same(&variant(2)));
}
