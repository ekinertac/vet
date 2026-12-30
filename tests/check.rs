// Tests for `vet check`: which bugs it finds, what each report says, shrinking,
// replay tokens, notes, exit codes and JSON. Each fix is also applied, for lists too.
// Most tests run the real `vet` binary on a file, because text, exit code and
// the printed replay command are what a user sees. The tests of `vet::inputs`
// call the library.

use std::path::{Path, PathBuf};
use std::process::Command;
use vet::inputs::{decode, draw, encode, shrink, Range, Rng};
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Severity;
use vet::typed::Program;
use vet::types::check_types;
use vet::value::{Value, NOWHERE};
use vet::verify::{verify, CheckOptions};

// ---------------------------------------------------------------- helpers

struct Ran {
    code: i32,
    out: String,
    err: String,
}

/// A folder of its own for each test, with the program as `t.vet`.
fn folder(name: &str, text: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("vet-check-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a temporary folder");
    std::fs::write(dir.join("t.vet"), text).expect("writable");
    dir
}

fn vet(dir: &Path, args: &[&str]) -> Ran {
    // Without remembered results, so that each check runs. `tests/store.rs` tests those.
    let o = Command::new(env!("CARGO_BIN_EXE_vet")).args(args).current_dir(dir).env("VET_CACHE", "").output().expect("vet runs");
    let text = |b: Vec<u8>| String::from_utf8(b).expect("UTF-8");
    Ran { code: o.status.code().expect("no signal"), out: text(o.stdout), err: text(o.stderr) }
}

/// `vet check` with the arguments, on a program in its own folder.
fn check_with(name: &str, text: &str, args: &[&str]) -> Ran {
    let dir = folder(name, text);
    let ran = vet(&dir, &[&["check"], args].concat());
    std::fs::remove_dir_all(&dir).expect("removable");
    ran
}

fn check(name: &str, text: &str) -> Ran {
    check_with(name, text, &["t.vet"])
}

/// Asserts the exit code and that the output has each of these texts.
fn assert_has(r: &Ran, code: i32, texts: &[&str]) {
    for t in texts {
        assert!(r.out.contains(t), "missing {t:?} in:\n{}\n{}", r.out, r.err);
    }
    assert_eq!(r.code, code, "{}\n{}", r.out, r.err);
    assert_eq!(r.err, "");
}

fn count(r: &Ran, word: &str) -> usize {
    r.out.lines().filter(|l| l.starts_with(word)).count()
}

/// The report without its token, which no person can check by reading.
fn without_token(out: &str) -> String {
    let cut = |l: &str| l.split_once("--replay r1_").map_or(l.to_string(), |(a, _)| format!("{a}--replay TOKEN"));
    out.lines().map(cut).collect::<Vec<_>>().join("\n") + "\n"
}

/// The first printed replay command, as arguments of `vet`.
fn replay_args(out: &str) -> Vec<String> {
    let line = out.lines().find_map(|l| l.strip_prefix("  replay    vet ")).unwrap_or_else(|| panic!("no replay line in:\n{out}"));
    line.split(' ').map(str::to_string).collect()
}

fn program(text: &str) -> Program {
    let ast = parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("{r:?}\n{text}"));
    check_types(&ast).unwrap_or_else(|r| panic!("{r:#?}\n{text}"))
}

fn int(n: i64) -> Value {
    Value::Int(n, NOWHERE)
}

fn float(f: f64) -> Value {
    Value::Float(f, NOWHERE)
}

/// Equal text means equal values, also for nan and -0.0.
fn shown(v: &[Value]) -> String {
    format!("{v:?}")
}

// ---------------------------------------------------------------- bugs

#[test]
fn finds_division_by_zero() {
    let r = check("division", "fn share(total: Int, count: Int) -> Int {\n  return total / count;\n}\n");
    assert_eq!(r.code, 1);
    let expected = "\
error R002: division by zero: total / count
  at        t.share, line 2: total / count
  value     total = 0
  value     count = 0
  created   t.share, generated input
  blame     share
  fix       add `requires count != 0` to `share`, or return an error when `count` is 0
  replay    vet check t.share --replay TOKEN
";
    // The lowest Int divided by -1 is the second bug at the same operation. It
    // needs a number beyond 32 bits.
    let first = without_token(&r.out);
    assert!(first.starts_with(expected), "{first}");
    assert_eq!(count(&r, "error"), 1, "{}", r.out);
}

/// The report writes the name that the code uses, and the fix fits the function.
#[test]
fn a_field_with_another_name_in_a_report() {
    let head = "error E {\n  Stop { at: Int },\n}\nfn stop(n: Int) -> Int\n  errors E\n{\n  fail E.Stop { at: n };\n}\n";
    let r = check("renamed", &format!("{head}fn part(o: Option<Int>) -> Int {{\n  return match o {{\n    Option.Some {{ value: count }} => 10 / count,\n    Option.None => 0,\n  }};\n}}\n"));
    let start = "error R002: division by zero: 10 / count\n  at        t.part, line 11: 10 / count\n  value     count = 0\n  value     o = Option.Some { value: 0 }\n  created   t.part, generated input\n";
    assert!(r.out.starts_with(start) && r.out.contains("`count != 0`"), "{}", r.out);
    let r = check("renamed-catch", &format!("{head}fn part() -> Int {{\n  let zero = 0;\n  return stop(zero) catch {{ E.Stop {{ at: line }} => 10 / line }};\n}}\n"));
    assert_has(&r, 1, &["  value     line = 0\n  created   t.part, line 10: zero = 0\n"]);
}

#[test]
fn shrinks_to_smallest() {
    let text = "fn f(n: Int) -> Int {\n  if n > 100 {\n    let zero = 0;\n    return 1 / zero;\n  }\n  return n;\n}\n";
    let r = check("smallest", text);
    assert_has(&r, 1, &["error R002", "  value     n = 101\n", "  created   t.f, line 3: zero = 0\n"]);
    // Far from zero, where single steps would never arrive.
    let r = check("smallest-far", &text.replace("n > 100", "n < -1234567"));
    assert_has(&r, 1, &["  value     n = -1234568\n"]);
    let r = check("smallest-float", "fn f(x: Float) -> Int {\n  if x > 7.25 {\n    let zero = 0;\n    return 1 / zero;\n  }\n  return 0;\n}\n");
    assert_has(&r, 1, &["  value     x = 8.0\n"]);
}

/// Bugs that need a certain text are found, get small, and come back with a replay.
#[test]
fn texts_are_generated_and_shrink() {
    let text = "fn f(take name: Text, read other: Text) -> Int {\n  if len(name) > 3 && name != other {\n    return 1 / (len(name) - len(name));\n  }\n  return 0;\n}\n";
    let dir = folder("texts", text);
    let r = vet(&dir, &["check", "t.vet"]);
    assert_has(&r, 1, &["error R002: division by zero: 1 / (len(name) - len(name))\n", "  value     name = \"", "  blame     f\n"]);
    let name = r.out.lines().find_map(|l| l.strip_prefix("  value     name = ")).expect("the value");
    assert_eq!(name.len(), 6, "4 bytes and two quotes: {name}");
    let args = replay_args(&r.out);
    let again = vet(&dir, &args.iter().map(String::as_str).collect::<Vec<_>>());
    assert_has(&again, 1, &["error R002", &format!("name = {name}\n")]);
    std::fs::remove_dir_all(&dir).expect("removable");
    let r = check("texts-contract", "fn f(read t: Text) -> Int\n  requires len(t) > 0\n{\n  return 10 / len(t);\n}\nfn g(take t: Text) -> Int {\n  return f(t);\n}\n");
    assert_has(&r, 1, &["error R012: contract broken: len(t) > 0\n", "t = \"\"\n", "  blame     caller\n"]);
}

/// The same for a text inside a struct, an enum and an array.
#[test]
fn texts_inside_other_types_are_generated_and_shrink() {
    let types = "pub struct User {\n  name: Text,\n  age: Int,\n}\nenum State {\n  Empty,\n  Named { name: Text, size: Int },\n}\n";
    let body = "  match state {\n    State.Named { name } => {\n      if len(name) > 1 && len(user.name) > 2 && len(words[1]) > 0 {\n        return 1 / (user.age - user.age);\n      }\n    }\n    State.Empty => {\n    }\n  }\n  return 0;\n";
    let text = format!("{types}fn f(take user: User, read state: State, read words: [Text; 2]) -> Int {{\n{body}}}\n");
    let dir = folder("inner-texts", &text);
    let r = vet(&dir, &["check", "t.vet"]);
    // Without its last character, each text would be too short for the bug.
    let sizes: Vec<usize> = ["user = User { name: \"", "state = State.Named { name: \"", "words = [\"\", \""]
        .iter()
        .map(|start| r.out.split_once(start).unwrap_or_else(|| panic!("no {start} in:\n{}", r.out)).1.split('"').next().unwrap().chars().count())
        .collect();
    assert_eq!(sizes, [3, 2, 1], "{}", r.out);
    assert_has(&r, 1, &["error R002: division by zero"]);
    let args = replay_args(&r.out);
    let again = vet(&dir, &args.iter().map(String::as_str).collect::<Vec<_>>());
    assert_has(&again, 1, &["error R002"]);
    let values = |out: &str| out.lines().filter(|l| l.starts_with("  value ") || l.starts_with("  input ")).map(str::to_string).collect::<Vec<_>>();
    assert_eq!(values(&r.out), values(&again.out));
    std::fs::remove_dir_all(&dir).expect("removable");
    let r = check("inner-contract", &format!("{types}pub fn f(read user: User) -> Int\n  requires len(user.name) > 0\n{{\n  return 10 / len(user.name);\n}}\nfn g(take user: User) -> Int {{\n  return f(user);\n}}\n"));
    assert_has(&r, 1, &["error R012: contract broken: len(user.name) > 0\n", "  value     user.name = \"\"\n", "  blame     caller\n"]);
}

/// `None` is the first variant, so it is what a value becomes when the bug does not need
/// it.
#[test]
fn option_is_generated_and_shrinks_to_none() {
    let functions = "struct Row {\n  name: Option<Text>,\n  next: Option<Option<Int>>,\n}\nfn size(read o: Option<Text>) -> Int {\n  return match o {\n    Option.Some { value } => len(value),\n    Option.None => 0,\n  };\n}\n";
    let bug = |parameter: &str, condition: &str| format!("{functions}fn f(read unused: Option<Text>, {parameter}, n: Option<Int>) -> Int {{\n  if {condition} {{\n    return 1 / 0;\n  }}\n  return 0;\n}}\n");
    for (i, (parameter, condition, values)) in [
        ("read a: Option<Text>", "size(a) > 1", ["a = Option.Some { value: \"", "n = Option.None"]),
        ("read a: Option<Text>", "a != Option.None && n != Option.None", ["a = Option.Some { value: \"\" }", "n = Option.Some { value: 0 }"]),
        ("read a: Row", "a.next == (Option.Some { value: Option.None })", ["a = Row { name: Option.None, next: Option.Some { value: Option.None } }", "n = Option.None"]),
        ("read a: Row", "size(a.name) > 0 && a.next != Option.None", ["next: Option.Some { value: Option.None } }", "n = Option.None"]),
    ]
    .iter()
    .enumerate()
    {
        let text = bug(parameter, condition);
        let dir = folder(&format!("option-{i}"), &text);
        let r = vet(&dir, &["check", "t.vet"]);
        assert_has(&r, 1, &["error R002: division by zero", "unused = Option.None", values[0], values[1]]);
        let args = replay_args(&r.out);
        let again = vet(&dir, &args.iter().map(String::as_str).collect::<Vec<_>>());
        assert_has(&again, 1, &["error R002", values[0], values[1]]);
        std::fs::remove_dir_all(&dir).expect("removable");
    }
}

/// Owned and plain copies of one declaration, with the smallest values that keep the bug.
#[test]
fn generic_types_are_generated_and_shrink() {
    let types = "struct Pair<A, B> {\n  a: A,\n  b: B,\n}\nenum Either<A, B> {\n  Left { value: A },\n  Right { value: B },\n}\n";
    for (i, (parameter, condition, value)) in [
        ("p: Pair<Int, Int>", "p.a > 0 && p.a == p.b", "p = Pair { a: 1, b: 1 }"),
        ("p: Pair<Bool, [Int; 2]>", "p.a && p.b[1] < 0", "p = Pair { a: true, b: [0, -1] }"),
        ("read p: Pair<Text, List<Int>>", "p.a != \"\" && len(p.b) == 2", "p = Pair { a: \"a\", b: list [0, 0] }"),
        ("read p: Pair<Int, Pair<Text, Int>>", "p.b.b == 0 - 1", "p = Pair { a: 0, b: Pair { a: \"\", b: -1 } }"),
        ("read p: Either<Text, Int>", "p == (Either.Right { value: 1 })", "p = Either.Right { value: 1 }"),
        ("read p: Option<Either<Int, Pair<Int, Text>>>", "p != Option.None", "p = Option.Some { value: Either.Left { value: 0 } }"),
    ]
    .iter()
    .enumerate()
    {
        let text = format!("{types}fn f(read unused: Pair<Text, Int>, {parameter}) -> Int {{\n  if {condition} {{\n    return 1 / 0;\n  }}\n  return 0;\n}}\n");
        let dir = folder(&format!("generic-{i}"), &text);
        let r = vet(&dir, &["check", "t.vet"]);
        let values = ["error R002: division by zero", "unused = Pair { a: \"\", b: 0 }", value];
        assert_has(&r, 1, &values);
        let args = replay_args(&r.out);
        assert_has(&vet(&dir, &args.iter().map(String::as_str).collect::<Vec<_>>()), 1, &values);
        // The token knows the declaration: another field gives other bytes.
        std::fs::write(dir.join("t.vet"), text.replace("  b: B,", "  b: B,\n  c: Option<A>,")).expect("writable");
        let changed = vet(&dir, &args.iter().map(String::as_str).collect::<Vec<_>>());
        assert_eq!((changed.code, changed.out.as_str()), (2, ""), "{}", changed.err);
        assert!(changed.err.contains("the parameters of `f` changed after this token was made"), "{}", changed.err);
        std::fs::remove_dir_all(&dir).expect("removable");
    }
}

/// One function, one report, also when the program needs three copies of it. The report is
/// the same as that of a program that uses one.
#[test]
fn a_bug_in_a_generic_function_is_reported_once() {
    let f = "pub fn pick<T>(read items: List<T>, i: Int) -> T {\n  return copy(items[i]);\n}\n";
    let calls = |body: &str| format!("{f}fn calls() -> Int {{\n{body}  return 1;\n}}\n");
    let one = check("generic-bug-1", &calls("  let a = pick(list [1, 2], 0);\n"));
    let three = check("generic-bug-3", &calls("  let a = pick(list [1, 2], 0);\n  let b = pick(list [\"a\"], 0);\n  let c = pick(list [list [1]], 0);\n"));
    let none = check("generic-bug-0", &calls(""));
    assert_eq!(one.out, three.out);
    assert_eq!(one.out, none.out);
    assert_has(&three, 1, &["  at        t.pick, line 2: items[i]\n", "  blame     pick\n", "  value     items = list []\n", "  types     checked with `T = Int`\n", "vet check t.pick --replay "]);
    assert_eq!((count(&three, "error R003"), count(&three, "  types ")), (1, 1), "{}", three.out);
    // The bug of a function without type parameters says nothing about types.
    let r = check("generic-bug-caller", &format!("fn id<T>(take x: T) -> T {{\n  return x;\n}}\npub fn bad(n: Int) -> Int {{\n  return id(10 / n);\n}}\n"));
    assert_has(&r, 1, &["error R002", "  blame     bad\n"]);
    assert!(!r.out.contains("  types "), "{}", r.out);
    // Two parameters, as JSON.
    let r = check_with("generic-bug-json", "fn f<K, V>(read k: K, read v: V, n: Int) -> Int {\n  return 10 / n;\n}\n", &["t.vet", "--json"]);
    assert_has(&r, 1, &["\"types\":\"checked with `K = Int`, `V = Int`\"", "\"blame\":\"f\""]);
}

/// `where` changes nothing in how the function runs: `vet check` uses `Int`, and a contract
/// that calls another function with `where` finds the bug.
#[test]
fn a_generic_sort_is_checked_with_int() {
    let program = |sign: &str| {
        format!("fn is_sorted<T>(read items: List<T>) -> Bool\n  where T: Order\n{{\n  for i in 1..len(items) {{\n    if items[i] < items[i - 1] {{\n      return false;\n    }}\n  }}\n  return true;\n}}\n\
                 fn sorted<T>(read items: List<T>) -> List<T>\n  where T: Order\n  ensures is_sorted(result)\n  example sorted(list [\"b\", \"b\"]) == list [\"b\", \"b\"]\n{{\n  var out = list<T> [];\n  for item in items {{\n    var i = len(out);\n    \
                 while i > 0 && item {sign} out[i - 1] {{\n      i = i - 1;\n    }}\n    insert(edit out, i, copy(item));\n  }}\n  return out;\n}}\n")
    };
    let dir = folder("where-sort", &program("<"));
    let r = vet(&dir, &["check", "t.vet"]);
    assert_has(&r, 0, &["checked 2 functions with ", ": no problems (generic functions with `T = Int`)\n"]);
    std::fs::remove_dir_all(&dir).expect("removable");
    let r = check("where-sort-wrong", &program(">"));
    assert_has(&r, 1, &["error R013", "is_sorted(result)", "  value     items = list [", "  types     checked with `T = Int`\n", "  blame     sorted\n"]);
    assert_eq!(count(&r, "error"), 1, "{}", r.out);
}

/// The arguments of a call belong to one copy. `vet check` runs the function with `Int`, so
/// it gets variants of a call with `Int` and none of a call with `Text`.
#[test]
fn a_generic_function_gets_the_arguments_of_its_own_type() {
    // No literal is 7387, so only a call can bring it. The call itself is right.
    let program = |list: &str| {
        format!(
            "fn size<T>(read items: List<T>, key: Int) -> Int {{\n  if key % 83 == 0 && key / 83 == 89 && len(items) != 3 {{\n    return 1 / 0;\n  }}\n  return len(items);\n}}\n\
             fn calls() -> Int\n  example calls() == 3\n{{\n  return size({list}, 83 * 89);\n}}\n"
        )
    };
    let r = check("generic-inputs-int", &program("list [1, 2, 3]"));
    assert_has(&r, 1, &["error R002", "  value     key = 7387\n", "  types     checked with `T = Int`\n"]);
    for (i, list) in ["list [\"a\", \"b\", \"c\"]", "list [list [1], list [2], list [3]]"].into_iter().enumerate() {
        assert_has(&check(&format!("generic-inputs-{i}"), &program(list)), 0, &["no problems"]);
    }
    // The limit in the contract of the called function is a number for the caller, also when
    // the call is one of a copy.
    let program = |value: &str| {
        format!(
            "fn few<T>(read x: T, n: Int) -> Int\n  requires n != 4711\n{{\n  return 1;\n}}\nfn caller(read name: Text, n: Int) -> Int {{\n  return few({value}, n);\n}}\n"
        )
    };
    for (i, value) in ["1", "name"].into_iter().enumerate() {
        let r = check(&format!("generic-limits-{i}"), &program(value));
        assert_has(&r, 1, &["error R012: contract broken: n != 4711", "  value     n = 4711\n"]);
    }
}

/// A contract that a caller breaks is the bug of the caller.
#[test]
fn a_contract_of_a_generic_function_blames_the_caller() {
    let nth = "fn nth<T>(read items: List<T>, i: Int) -> T\n  requires i >= 0\n  requires i < len(items)\n{\n  return copy(items[i]);\n}\n";
    let r = check("generic-requires", &format!("{nth}pub fn second(read words: List<Text>) -> Text {{\n  return nth(words, 1);\n}}\n"));
    assert_has(&r, 1, &["error R012: contract broken: i < len(items)", "  at        t.second, line 8: nth(words, 1)\n", "  blame     caller\n", "  value     words = list []\n"]);
    assert_eq!((count(&r, "error R"), count(&r, "  types ")), (1, 0), "{}", r.out);
    // The caller is generic too, and calls with other types than its own.
    let r = check("generic-caller", &format!("{nth}pub fn second<A>(read items: List<A>) -> List<A> {{\n  return nth(list [copy(items)], 1);\n}}\n"));
    assert_has(&r, 1, &["error R012", "  at        t.second, line 8: nth(", "  types     checked with `A = Int`\n"]);
    assert_eq!(count(&r, "error R"), 1, "{}", r.out);
}

#[test]
fn the_last_line_names_int() {
    let r = check("generic-last", "fn f<T>(read x: T) -> Int {\n  return 1;\n}\nfn g(n: Int) -> Int {\n  return f(n) + f(\"a\") + f(1.5);\n}\n");
    assert_has(&r, 0, &["checked 2 functions with ", ": no problems (generic functions with `T = Int`)\n"]);
    let r = check("generic-last-2", "fn f<T>(read x: T) -> Int {\n  return 1;\n}\nfn g<K, V>(read k: K, read v: V) -> Int {\n  return 1;\n}\nfn h<T>(read x: T) -> Int {\n  return 1;\n}\n");
    assert_has(&r, 0, &["checked 3 functions with ", ": no problems (generic functions with `Int` for each type parameter)\n"]);
    let r = check("generic-last-0", "fn g(n: Int) -> Int {\n  return 1;\n}\n");
    assert_has(&r, 0, &["checked 1 function with 250 inputs: no problems\n"]);
    // Only the functions that this run checks count.
    let dir = folder("generic-last-one", "fn f<T>(read x: T) -> Int {\n  return 1;\n}\nfn g(n: Int) -> Int {\n  return f(n);\n}\n");
    assert_has(&vet(&dir, &["check", "t.g"]), 0, &["checked 1 function with 250 inputs: no problems\n"]);
    assert_has(&vet(&dir, &["check", "t.f", "--examples-only"]), 0, &["checked 1 function with 0 examples and no generated inputs: no problems (generic functions with `T = Int`)\n"]);
    std::fs::remove_dir_all(&dir).expect("removable");
}

/// An example has its own types: they follow from its values, as in each other call. A
/// broken one has one report, also when the function has three copies.
#[test]
fn example_of_a_generic_function_runs_once() {
    let f = |ones: &str| {
        format!("fn first<T>(read items: List<T>, take other: T) -> T\n  example first(list [5, 6], 1) == 5\n  example first(list [\"a\"], \"b\") == \"{ones}\"\n  example first(list<Float> [], 2.5) == 2.5\n{{\n  if len(items) > 0 {{\n    return copy(items[0]);\n  }}\n  return other;\n}}\n\
                 fn calls() -> Int {{\n  let a = first(list [1], 2);\n  let b = first(list [\"x\"], \"y\");\n  let c = first(list [true], false);\n  return a;\n}}\n")
    };
    let r = check("generic-example", &f("a"));
    assert_has(&r, 0, &["checked 2 functions with ", ": no problems (generic functions with `T = Int`)\n"]);
    let r = check_with("generic-example-count", &f("a"), &["t.vet", "--examples-only"]);
    assert_has(&r, 0, &["checked 2 functions with 3 examples and no generated inputs"]);
    let r = check("generic-example-broken", &f("c"));
    assert_has(&r, 1, &["error R014: example broken: first(list [\"a\"], \"b\") == \"c\"", "  at        t.first, line 3"]);
    assert_eq!((count(&r, "error R"), count(&r, "  types ")), (1, 0), "{}", r.out);
}

#[test]
fn replay_of_a_generic_function() {
    let text = "fn f<A, B>(read a: List<A>, take b: B) -> List<B> {\n  if len(a) == 2 {\n    return list [copy(b)][1..3];\n  }\n  return list [take b];\n}\nfn calls() -> Int {\n  return len(f(list [\"a\"], 1.5)) + len(f(list [1.5], \"a\"));\n}\n".replace("return list [copy(b)][1..3]", "let none = copy(list [copy(b)][2]);\n    return list []");
    let dir = folder("generic-replay", &text);
    let r = vet(&dir, &["check", "t.vet"]);
    let has = ["error R003", "  value     a = list [0, 0]\n", "  types     checked with `A = Int`, `B = Int`\n"];
    assert_has(&r, 1, &has);
    let args = replay_args(&r.out);
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    assert_has(&vet(&dir, &args), 1, &has);
    // Another call with other types changes nothing about the token.
    std::fs::write(dir.join("t.vet"), text.replace("len(f(list [1.5], \"a\"))", "len(f(list [true], 2))")).expect("writable");
    assert_has(&vet(&dir, &args), 1, &has);
    assert_has(&vet(&dir, &["check", "t.f"]), 1, &has);
    std::fs::remove_dir_all(&dir).expect("removable");
}

/// Advice about a parameter that the call takes: before the call it is still there.
#[test]
fn a_fix_names_a_text_without_take() {
    let r = check("take-fix", "fn f(take t: Text) -> Int\n  requires len(t) > 0\n{\n  return 10 / len(t);\n}\nfn g(take word: Text) -> Int {\n  return f(take word);\n}\n");
    assert_has(&r, 1, &["error R012"]);
    assert!(!r.out.contains("is `take word`"), "{}", r.out);
}

/// Advice to check `eat(take t)` first would take `t` twice. What reads `t` before the
/// `take` must be stored too, or it comes too late.
#[test]
fn a_fix_repeats_no_take() {
    let tools = "fn eat(take t: Text) -> Int {\n  return len(t);\n}\nfn big(take t: Text) -> Int {\n  return 9223372036854775807 - len(t);\n}\n\
        fn huge(take t: Text) -> Float {\n  return 1.0e0;\n}\nfn less(n: Int, m: Int) -> Int\n  requires n < m\n{\n  return m;\n}\n"
        .replace("1.0e0", "100000000000000000000.0 + to_float(len(t))");
    for (i, (value, code, fix)) in [
        ("7 / eat(take t)", "R002", "store `eat(take t)` in a `let`, and check it before the division"),
        ("len(t) % eat(take t)", "R002", "store `len(t)` and `eat(take t)` in a `let` each, in this order, and check the divisor before the division"),
        ("big(take t) + 9", "R001", "store `big(take t)` in a `let`, and check its size before this operation"),
        ("(len(t) + 9) + big(take t)", "R001", "store `len(t) + 9` and `big(take t)` in a `let` each, in this order, and check their size before this operation"),
        ("[1, 2][eat(take t)]", "R003", "store `eat(take t)` in a `let`, and correct it or check that it is from 0 to 1 before this access"),
        ("to_int(huge(take t))", "R004", "store `huge(take t)` in a `let`, and check that it is a number inside the Int range before `to_int`"),
        ("less(5, eat(take t))", "R012", "store `eat(take t)` (`m`) in a `let`, and check `n < m` before the call, where `n` is `5`"),
        ("less(len(t), eat(take t))", "R012", "store `len(t)` (`n`) and `eat(take t)` (`m`) in a `let` each, in this order, and check `n < m` before the call"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check_with(&format!("no-take-{i}"), &format!("{tools}fn f(take t: Text) -> Int {{\n  return {value};\n}}\n"), &["t.f"]);
        assert_has(&r, 1, &[&format!("error {code}"), &format!("  fix       {fix}\n")]);
    }
}

/// R010 for a parameter, a value from a call and a literal, and the program with the fix.
#[test]
fn a_number_without_a_character() {
    let tools = "fn next(edit n: Int) -> Int\n  requires n < 1000\n{\n  n = n + 1;\n  return n;\n}\n";
    let program = |line: &str| format!("{tools}fn f(n: Int) -> Text\n  requires n < 1000\n{{\n  var m = n;\n  var t = \"\";\n  {line}\n  return t;\n}}\n");
    for (i, (line, fix)) in [
        ("push(edit t, m);", "  fix       check `m` before `push`\n"),
        ("push(edit t, next(edit m));", "  fix       store `next(edit m)` in a `let`, and check it before `push`\n"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check_with(&format!("no-character-{i}"), &program(line), &["t.f"]);
        assert_has(&r, 1, &["error R010: ", " is not the number of a character\n", fix]);
    }
    let r = check("no-character-literal", "fn f() -> Text\n  example f() == \"\"\n{\n  var t = \"\";\n  push(edit t, 55296);\n  return t;\n}\n");
    assert_has(&r, 1, &["error R010: 55296 is not the number of a character, in the example"]);
    assert!(!r.out.contains("  fix ") && !r.out.contains("  created "), "{}", r.out);
    for (i, line) in ["if m >= 0 { push(edit t, m); }", "let k = next(edit m); if k >= 0 { push(edit t, k); }"].into_iter().enumerate() {
        assert_has(&check_with(&format!("no-character-right-{i}"), &program(line), &["t.f"]), 0, &["no problems"]);
    }
}

/// The value of an `edit` parameter can have changed, so a `requires` about the value at
/// the start could be wrong advice, and running an `edit` twice too.
#[test]
fn a_fix_knows_edit() {
    let tools = "fn bump(edit n: Int) -> Int {\n  if n > 1000 || n < -1000 {\n    n = 0;\n  }\n  n = n + 1;\n  return n;\n}\nfn less(n: Int, m: Int) -> Int\n  requires n < m\n{\n  return m;\n}\n";
    for (i, (body, code, fix)) in [
        ("return 7 / n;", "R002", "check `n != 0` before the division"),
        ("n = n / 2;\n  return 7 / n;", "R002", "check `n != 0` before the division"),
        ("return [1, 2][n];", "R003", "correct the index `n`, which must be from 0 to 1, or check it before this access"),
        ("return 7 / bump(edit n);", "R002", "store `bump(edit n)` in a `let`, and check it before the division"),
        ("return n % bump(edit n);", "R002", "store `n` and `bump(edit n)` in a `let` each, in this order, and check the divisor before the division"),
        ("return less(5, bump(edit n));", "R012", "store `bump(edit n)` (`m`) in a `let`, and check `n < m` before the call, where `n` is `5`"),
        ("return less(n, bump(edit n) - 5);", "R012", "store `n` (`n`) and `bump(edit n) - 5` (`m`) in a `let` each, in this order, and check `n < m` before the call"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check_with(&format!("edit-fix-{i}"), &format!("{tools}fn f(edit n: Int) -> Int {{\n  {body}\n}}\n"), &["t.f"]);
        assert_has(&r, 1, &[&format!("error {code}"), &format!("  fix       {fix}\n")]);
        assert!(!r.out.contains("requires n"), "{}", r.out);
    }
}

/// The bug is in a later part of the statement than an `edit` of the same variable. A
/// check before the statement would come too early, so that `edit` goes first. What runs
/// before a stored part is stored too if the order matters.
#[test]
fn a_fix_puts_an_earlier_edit_first() {
    let tools = "fn next(edit n: Int) -> Int {\n  n = 9;\n  return 1;\n}\nfn zero(edit n: Int) -> Int {\n  n = 0;\n  return 1;\n}\nfn most(edit n: Int) -> Int {\n  n = 9223372036854775807;\n  return 1;\n}\n\
        fn less(n: Int, m: Int) -> Int\n  requires n < m\n{\n  return m;\n}\nfn three(a: Int, b: Int, c: Int) -> Int {\n  return a;\n}\n\
        fn small(edit n: Int, m: Int) -> Int\n  requires n < 5\n{\n  return m;\n}\nfn small_last(m: Int, edit n: Int) -> Int\n  requires n < 5\n{\n  return m;\n}\nfn below(edit n: Int, m: Int) -> Int\n  requires n < m\n{\n  return m;\n}\n\
        fn say(n: Int) -> Int\n  effects Console\n{\n  print(n);\n  return n;\n}\nfn loud(take t: Text) -> Int\n  effects Console\n{\n  print(t);\n  return 0;\n}\nfn eat(take t: Text) -> Int {\n  return 0;\n}\n";
    let huge = "100000000000000000000.0";
    let to_int = format!("three(zero(edit n), to_int({huge} + to_float(n)), 1)");
    for (i, (value, code, fix)) in [
        ("next(edit n) + a[n]", "R003", "store `next(edit n)` in a `let` first, then check `n`"),
        ("a[0] + three(1, n + next(edit n), a[n + 1])", "R003", "store `n + next(edit n)` in a `let` first, then check `n + 1`"),
        // `m` does not matter, and `n` before the change does.
        ("three(m, n, next(edit n) + a[n])", "R003", "store `n` and `next(edit n)` in a `let` each, in this order, then check `n`"),
        ("three(a[n - n], a[0], next(edit m)) + 5 / (n - n)", "R002", "check `n - n != 0` before the division"),
        ("zero(edit n) / n", "R002", "store `zero(edit n)` in a `let` first, then check `n != 0`"),
        ("zero(edit n) + 7 % n", "R002", "store `zero(edit n)` in a `let` first, then check `n != 0`"),
        ("most(edit n) * 0 + (n + 1)", "R001", "store `most(edit n) * 0` in a `let` first, then check the size of `n`"),
        (&to_int, "R004", "store `zero(edit n)` in a `let` first, then check that `100000000000000000000.0 + to_float(n)` is a number inside the Int range before `to_int`"),
        ("next(edit n) + less(n, 5)", "R012", "store `next(edit n)` in a `let` first, then check `n < m`, where `m` is `5`"),
        ("next(edit m) + less(m, 5)", "R012", "store `next(edit m)` in a `let` first, then check `n < m`, where `n` is `m` and `m` is `5`"),
        // Issue 49: the outer call gets `n` after the nested one has changed it.
        ("small(edit n, next(edit n))", "R012", "store `next(edit n)` (`m`) in a `let` first, then check `n < 5`"),
        ("small_last(next(edit n), edit n)", "R012", "store `next(edit n)` (`m`) in a `let` first, then check `n < 5`"),
        ("below(edit n, next(edit n))", "R012", "store `next(edit n)` (`m`) in a `let`, and check `n < m` before the call"),
        ("below(edit n, zero(edit m) - 1)", "R012", "store `zero(edit m) - 1` (`m`) in a `let`, and check `n < m` before the call"),
        // Issue 45: these come before the stored part, and it takes what they read, or
        // both print.
        ("len(t) + 7 / eat(take t)", "R002", "store `len(t)` and `eat(take t)` in a `let` each, in this order, and check the divisor before the division"),
        ("say(5) / loud(take t)", "R002", "store `say(5)` and `loud(take t)` in a `let` each, in this order, and check the divisor before the division"),
        ("say(5) + 7 / loud(take t)", "R002", "store `say(5)` and `loud(take t)` in a `let` each, in this order, and check the divisor before the division"),
        ("say(5) + 7 / eat(take t)", "R002", "store `eat(take t)` in a `let`, and check it before the division"),
        ("less(say(5), loud(take t))", "R012", "store `say(5)` (`n`) and `loud(take t)` (`m`) in a `let` each, in this order, and check `n < m` before the call"),
        ("say(5) + less(6, loud(take t))", "R012", "store `say(5)` and `loud(take t)` (`m`) in a `let` each, in this order, and check `n < m` before the call, where `n` is `6`"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check_with(&format!("earlier-edit-{i}"), &format!("{tools}fn f(edit n: Int, edit m: Int, a: [Int; 4], take t: Text) -> Int\n  effects Console\n{{\n  m = 9;\n  n = 0;\n  if false {{\n    print(1);\n  }}\n  return {value};\n}}\n"), &["t.f"]);
        assert_has(&r, 1, &[&format!("error {code}"), &format!("  fix       {fix}\n")]);
    }
    // The place of an assignment runs before the value.
    let r = check("earlier-edit-place", &format!("{tools}fn f(edit a: [Int; 4]) {{\n  var n = 0;\n  a[next(edit n) - 1] = a[n];\n}}\n"));
    assert_has(&r, 1, &["error R003", "  fix       store `next(edit n) - 1` in a `let` first, then check `n`\n"]);
    // An index of an `edit` runs in its turn too. Each row has the value, its fix, and the
    // body after a reader has followed the fix.
    for (i, (value, code, fix, fixed)) in [
        (
            "below(edit a[next(edit n) - 1], n)",
            "R012",
            "store `next(edit n) - 1` in a `let` first, then check `n < m`, where `n` is `a[index]` and `m` is `n`",
            "let index = next(edit n) - 1;\n  if a[index] < n {\n    return below(edit a[index], n);\n  }\n  return 0;",
        ),
        (
            "below(edit a[n], zero(edit n))",
            "R012",
            "store `n` and `zero(edit n)` (`m`) in a `let` each, in this order, and check `n < m` before the call, where `n` is `a[index]`",
            "let index = n;\n  let m = zero(edit n);\n  if a[index] < m {\n    return below(edit a[index], m);\n  }\n  return 0;",
        ),
        (
            "small(edit a[zero(edit n) - 1], 7 / n)",
            "R002",
            "store `zero(edit n) - 1` in a `let` first, then check `n != 0`",
            "let index = zero(edit n) - 1;\n  if n != 0 {\n    return small(edit a[index], 7 / n);\n  }\n  return 0;",
        ),
        // The rule does not use the nested call, and the last argument is not the last to run.
        (
            "middle(edit n, next(edit n), start % 4)",
            "R012",
            "store `next(edit n)` (`x`) in a `let` first, then check `n < m`, where `m` is `start % 4`",
            "let x = next(edit n);\n  if n < start % 4 {\n    return middle(edit n, x, start % 4);\n  }\n  return 0;",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let tools = format!("{tools}fn middle(edit n: Int, x: Int, m: Int) -> Int\n  requires n < m\n{{\n  return x;\n}}\n");
        let program = |body: &str| format!("{tools}fn f(edit a: [Int; 4], start: Int) -> Int\n  example f(edit [1, 1, 1, 1], 1) >= 0\n{{\n  var n = start % 4;\n  if n < 0 {{\n    n = 0;\n  }}\n  {body}\n}}\n");
        let r = check(&format!("edit-index-{i}"), &program(&format!("return {value};")));
        assert_has(&r, 1, &[&format!("error {code}"), &format!("  fix       {fix}\n")]);
        let r = check(&format!("edit-index-fixed-{i}"), &program(fixed));
        assert_eq!(r.code, 0, "{}", r.out);
    }
}

/// A part that does not run once in each case cannot go into a `let` before the statement.
/// Each row has the body with the bug, the fix, and the body after a reader has followed
/// it. The same examples hold for both, so the fix keeps the values.
#[test]
fn a_fix_keeps_when_a_part_runs() {
    let tools = "fn step(edit i: Int) -> Bool {\n  i = i + 1;\n  return i < 10;\n}\nfn next(edit n: Int) -> Int {\n  n = n / 2;\n  return 1;\n}\nfn half(edit n: Int) -> Int {\n  n = n / 2;\n  return n;\n}\n";
    let head = "(ok: Bool, start: Int) -> Int\n";
    let tail = "    return n + 100;\n  }\n  return n + 200;";
    let inside = "inside an `if`, so that it runs only when it runs now";
    let zero = "then check `n != 0`";
    for (i, (code, examples, body, fix, fixed)) in [
        (
            "R002",
            "f(true, 6) == 6; f(false, 6) == 103",
            format!("if ok {{\n    return n;\n  }} else if next(edit n) + 10 / n > 3 {{\n{tail}"),
            format!("write `else {{ if .. }}`, and store `next(edit n)` in a `let` inside that `else`, {zero}"),
            "if ok {\n    return n;\n  } else {\n    let one = next(edit n);\n    if n != 0 {\n      if one + 10 / n > 3 {\n        return n + 100;\n      }\n    }\n  }\n  return n + 200;".to_string(),
        ),
        (
            "R002",
            "f(true, 6) == 6; f(false, 6) == 103",
            format!("if ok {{\n    return n;\n  }} else if 10 / half(edit n) > 2 {{\n{tail}"),
            "write `else { if .. }`, and store `half(edit n)` in a `let` inside that `else`, and check it before the division".to_string(),
            "if ok {\n    return n;\n  } else {\n    let by = half(edit n);\n    if by != 0 {\n      if 10 / by > 2 {\n        return n + 100;\n      }\n    }\n  }\n  return n + 200;".to_string(),
        ),
        (
            "R002",
            "f(true, 6) == 6; f(false, 6) == 103; f(false, -6) == 194",
            format!("if ok {{\n    return n;\n  }} else if start > 0 && next(edit n) + 10 / n > 3 {{\n{tail}"),
            format!("write `else {{ if .. }}`, and store `next(edit n)` in a `let` inside an `if` in that `else`, so that it runs only when it runs now, {zero}"),
            "if ok {\n    return n;\n  } else {\n    if start > 0 {\n      let one = next(edit n);\n      if n != 0 {\n        if one + 10 / n > 3 {\n          return n + 100;\n        }\n      }\n    }\n  }\n  return n + 200;".to_string(),
        ),
        (
            "R002",
            "f(true, 6) == 103; f(false, 6) == 206",
            format!("if ok && next(edit n) + 10 / n > 3 {{\n{tail}"),
            format!("store `next(edit n)` in a `let` {inside}, {zero}"),
            "if ok {\n    let one = next(edit n);\n    if n != 0 && one + 10 / n > 3 {\n      return n + 100;\n    }\n  }\n  return n + 200;".to_string(),
        ),
        (
            "R002",
            "f(true, 6) == 106; f(false, 6) == 103",
            format!("if ok || next(edit n) + 10 / n > 3 {{\n{tail}"),
            format!("store `next(edit n)` in a `let` {inside}, {zero}"),
            "var is_big = ok;\n  if !ok {\n    let one = next(edit n);\n    is_big = n != 0 && one + 10 / n > 3;\n  }\n  if is_big {\n    return n + 100;\n  }\n  return n + 200;".to_string(),
        ),
        (
            "R002",
            "f(true, 6) == 403; f(false, 6) == 706",
            "let x = match ok {\n    true => next(edit n) + 10 / n,\n    false => 7,\n  };\n  return x * 100 + n;".to_string(),
            format!("store `next(edit n)` in a `let` {inside}, {zero}"),
            "var x = 7;\n  if ok {\n    let one = next(edit n);\n    if n != 0 {\n      x = one + 10 / n;\n    }\n  }\n  return x * 100 + n;".to_string(),
        ),
        // The first `next` stays in the condition of the `if`.
        (
            "R002",
            "f(true, 12) == 103",
            format!("if next(edit n) > 0 && next(edit n) + 10 / n > 3 {{\n{tail}"),
            format!("store `next(edit n)` in a `let` {inside}, {zero}"),
            "if next(edit n) > 0 {\n    let one = next(edit n);\n    if n != 0 && one + 10 / n > 3 {\n      return n + 100;\n    }\n  }\n  return n + 200;".to_string(),
        ),
        // The check behind `&&` needs a part that runs always.
        (
            "R003",
            "f(true, 6) == 202",
            "let a = [0, 0, start, 0];\n  n = -1;\n  while step(edit n) && a[n] == 0 {\n    k = k + 1;\n  }\n  return k * 100 + n;".to_string(),
            "use `while true {`, store `step(edit n)` in a `let` at the start of the body, then check `n`, and `break` when the condition is false".to_string(),
            "let a = [0, 0, start, 0];\n  n = -1;\n  while true {\n    let more = step(edit n);\n    if !more || n >= 4 {\n      break;\n    }\n    if a[n] != 0 {\n      break;\n    }\n    k = k + 1;\n  }\n  return k * 100 + n;".to_string(),
        ),
        (
            "R002",
            "f(true, 100) == 312",
            "while k < 3 && next(edit n) + 10 / n > 0 {\n    k = k + 1;\n  }\n  return k * 100 + n;".to_string(),
            format!("use `while true {{`, store `next(edit n)` in a `let` inside an `if` in the body, so that it runs only when it runs now, {zero}, and `break` when the condition is false"),
            "while true {\n    if k >= 3 {\n      break;\n    }\n    let one = next(edit n);\n    if n == 0 {\n      break;\n    }\n    if one + 10 / n <= 0 {\n      break;\n    }\n    k = k + 1;\n  }\n  return k * 100 + n;".to_string(),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let examples: String = examples.split("; ").map(|e| format!("  example {e}\n")).collect();
        let program = |body: &str| format!("{tools}fn f{head}{examples}{{\n  var n = start % 1000;\n  var k = 0;\n  {body}\n}}\n");
        let r = check_with(&format!("when-{i}"), &program(&body), &["t.f"]);
        assert_has(&r, 1, &[&format!("error {code}"), &format!("  fix       {fix}\n")]);
        assert!(!r.out.contains("R014"), "{}", r.out);
        assert_has(&check_with(&format!("when-fixed-{i}"), &program(&fixed), &["t.f"]), 0, &["no problems"]);
    }
}

/// The same for C018. The program before the fix does not compile, so the examples say
/// what its text means: `grow` runs in each round, or only when `ok` lets it.
#[test]
fn a_fix_for_an_overlap_keeps_when_a_part_runs() {
    let tools = "fn grow(edit t: Text) -> Int {\n  append(edit t, \"x\");\n  return len(t);\n}\nfn fits(n: Int, read t: Text) -> Bool {\n  return n < 5 && len(t) < 9;\n}\nfn grew(read t: Text, n: Int) -> Bool {\n  return n > len(t) && n < 5;\n}\n";
    let tail = "    k = 1;\n  }";
    let inner = "the inner result";
    for (i, (examples, body, fix, fixed)) in [
        (
            "f(true) == 45",
            "while fits(grow(edit t), t) {\n    k = k + 1;\n  }".to_string(),
            format!("use `while true {{`, store {inner} in a `let` at the start of the body, and `break` when the condition is false"),
            "while true {\n    let size = grow(edit t);\n    if !fits(size, t) {\n      break;\n    }\n    k = k + 1;\n  }",
        ),
        (
            "f(true) == 45",
            "while grew(t, grow(edit t)) {\n    k = k + 1;\n  }".to_string(),
            "use `while true {`, store `copy(t)` in a `let` at the start of the body, and `break` when the condition is false".to_string(),
            "while true {\n    let old = copy(t);\n    if !grew(old, grow(edit t)) {\n      break;\n    }\n    k = k + 1;\n  }",
        ),
        (
            "f(true) == 0; f(false) == 11",
            format!("if ok {{\n    k = 0;\n  }} else if fits(grow(edit t), t) {{\n{tail}"),
            format!("write `else {{ if .. }}`, and store {inner} in a `let` inside that `else`"),
            "if ok {\n    k = 0;\n  } else {\n    let size = grow(edit t);\n    if fits(size, t) {\n      k = 1;\n    }\n  }",
        ),
        (
            "f(true) == 11; f(false) == 0",
            format!("if ok && fits(grow(edit t), t) {{\n{tail}"),
            format!("store {inner} in a `let` inside an `if`, so that it runs only when it runs now"),
            "if ok {\n    let size = grow(edit t);\n    if fits(size, t) {\n      k = 1;\n    }\n  }",
        ),
        (
            "f(true) == 12; f(false) == 1",
            format!("if grow(edit t) > 0 && ok && grew(t, grow(edit t)) {{\n{tail}"),
            "store `copy(t)` in a `let` inside an `if`, so that it runs only when it runs now".to_string(),
            "if grow(edit t) > 0 && ok {\n    let old = copy(t);\n    if grew(old, grow(edit t)) {\n      k = 1;\n    }\n  }",
        ),
        (
            "f(true) == 11; f(false) == 0",
            "let is_grown = match ok {\n    true => grew(t, grow(edit t)),\n    false => false,\n  };\n  if is_grown {\n    k = 1;\n  }".to_string(),
            "store `copy(t)` in a `let` inside an `if`, so that it runs only when it runs now".to_string(),
            "if ok {\n    let old = copy(t);\n    if grew(old, grow(edit t)) {\n      k = 1;\n    }\n  }",
        ),
        // The end of a part changes the text.
        (
            "f(true) == 45",
            "while len(t[0..grow(edit t)]) < 5 {\n    k = k + 1;\n  }".to_string(),
            format!("use `while true {{`, store {inner} in a `let` at the start of the body, and `break` when the condition is false"),
            "while true {\n    let size = grow(edit t);\n    if len(t[0..size]) >= 5 {\n      break;\n    }\n    k = k + 1;\n  }",
        ),
        (
            "f(true) == 0; f(false) == 11",
            format!("if ok {{\n    k = 0;\n  }} else if t[0..grow(edit t)] == \"x\" {{\n{tail}"),
            format!("write `else {{ if .. }}`, and store {inner} in a `let` inside that `else`"),
            "if ok {\n    k = 0;\n  } else {\n    let size = grow(edit t);\n    if t[0..size] == \"x\" {\n      k = 1;\n    }\n  }",
        ),
        (
            "f(true) == 11; f(false) == 0",
            format!("if ok && t[0..grow(edit t)] == \"x\" {{\n{tail}"),
            format!("store {inner} in a `let` inside an `if`, so that it runs only when it runs now"),
            "if ok {\n    let size = grow(edit t);\n    if t[0..size] == \"x\" {\n      k = 1;\n    }\n  }",
        ),
        // The header of a `for` runs once.
        (
            "f(true) == 11",
            "for c in t[0..grow(edit t)] {\n    k = k + 1;\n  }".to_string(),
            format!("store {inner} in a `let` first"),
            "let size = grow(edit t);\n  for c in t[0..size] {\n    k = k + 1;\n  }",
        ),
        (
            "f(true) == 11; f(false) == 0",
            "for c in t[0..match ok { true => grow(edit t), false => 0 }] {\n    k = k + 1;\n  }".to_string(),
            format!("store {inner} in a `let` inside an `if`, so that it runs only when it runs now"),
            "var end = 0;\n  if ok {\n    let size = grow(edit t);\n    end = size;\n  }\n  for c in t[0..end] {\n    k = k + 1;\n  }",
        ),
        // The part itself is stored: only its bytes are copied.
        (
            "f(true) == 21",
            "append(edit t, \"é\");\n  if grew(t[0..2], grow(edit t)) {\n    k = 2;\n  }\n  t = copy(t[0..0]);\n  append(edit t, \"a\");".to_string(),
            "store `copy(t[0..2])` in a `let` first".to_string(),
            "append(edit t, \"é\");\n  let old = copy(t[0..2]);\n  if grew(old, grow(edit t)) {\n    k = 2;\n  }\n  t = copy(t[0..0]);\n  append(edit t, \"a\");",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let examples: String = examples.split("; ").map(|e| format!("  example {e}\n")).collect();
        let program = |body: &str| format!("{tools}fn f(ok: Bool) -> Int\n{examples}{{\n  var t = \"\";\n  var k = 0;\n  {body}\n  return k * 10 + len(t);\n}}\n");
        assert_has(&check(&format!("overlap-{i}"), &program(&body)), 1, &["error C018", &format!("  fix       {fix}\n")]);
        assert_has(&check(&format!("overlap-fixed-{i}"), &program(fixed)), 0, &["no problems"]);
    }
}

/// The refused program cannot run, so each example has the result that the order of the
/// language gives: from left to right. `cut` makes `m[1]` 0 and gives 5.
#[test]
fn a_fix_for_an_overlap_keeps_the_order() {
    let tools = "fn cut(edit m: List<Int>) -> Int\n  requires len(m) > 1\n{\n  m[1] = 0;\n  return 5;\n}\n";
    let two = "store `m[1]` and the inner result in a `let` each, in this order";
    for (i, (wrong, fix, right, result)) in [
        ("m[0] = m[1] + cut(edit m);", two, "let a = m[1];\n  let b = cut(edit m);\n  m[0] = a + b;", 7),
        ("m[0] = cut(edit m) + m[1];", "store the inner result in a `let` first", "let b = cut(edit m);\n  m[0] = b + m[1];", 5),
        ("m[0] = m[1] + m[cut(edit m) - 4];", two, "let a = m[1];\n  let b = cut(edit m);\n  m[0] = a + m[b - 4];", 2),
        ("m[m[1] - 2] = cut(edit m) + 1;", "store `m[1] - 2` and the inner result in a `let` each, in this order", "let a = m[1] - 2;\n  let b = cut(edit m);\n  m[a] = b + 1;", 6),
        (
            "m[0] = m[1] + match m[1] { 2 => cut(edit m), _ => 0 };",
            "store `m[1]` in a `let` first, then the inner result in a `let` inside an `if`, so that it runs only when it runs now",
            "let a = m[1];\n  var b = 0;\n  if m[1] == 2 {\n    let c = cut(edit m);\n    b = c;\n  }\n  m[0] = a + b;",
            7,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let program = |body: &str| format!("{tools}fn f() -> Int\n  example f() == {result}\n{{\n  var m = list [1, 2, 3];\n  {body}\n  return m[0];\n}}\n");
        assert_has(&check(&format!("order-{i}"), &program(wrong)), 1, &["error C018", &format!("  fix       {fix}\n")]);
        assert_has(&check(&format!("order-fixed-{i}"), &program(right)), 0, &["no problems"]);
    }
}

/// `append` reads the text that it changes, so a right side with the same variable needs
/// a new one. Each chain gets one report, also with parentheses.
#[test]
fn a_fix_for_plus_on_texts_works() {
    let plus = "error C003: `+` works on `Int` and `Float`, not on `Text`";
    let program = |body: &str| format!("fn f(read a: Text) -> Text\n  example f(\"ab\") == \"abxab\"\n{{\n  var s = copy(a);\n  {body}\n  return s;\n}}\n");
    for (i, (body, fix, fixed)) in [
        ("append(edit s, \"x\");\n  s = s + s;", "write `var joined = copy(s); append(edit joined, s);` and use `joined`", ""),
        (
            "s = s + (\"x\" + s);",
            "write `var joined = copy(s); append(edit joined, \"x\"); append(edit joined, s);` and use `joined`",
            "var joined = copy(s);\n  append(edit joined, \"x\");\n  append(edit joined, s);\n  s = take joined;",
        ),
        (
            "s = (a + \"x\") + (\"\" + a);",
            "write `var joined = copy(a); append(edit joined, \"x\"); append(edit joined, \"\"); append(edit joined, a);` and use `joined`",
            "var joined = copy(a);\n  append(edit joined, \"x\");\n  append(edit joined, \"\");\n  append(edit joined, a);\n  s = take joined;",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check(&format!("plus-{i}"), &program(body));
        assert_has(&r, 1, &[plus, &format!("  fix       {fix}\n")]);
        assert_eq!(count(&r, "error"), 1, "{}", r.out);
        if !fixed.is_empty() {
            assert_has(&check(&format!("plus-fixed-{i}"), &program(fixed)), 0, &["no problems"]);
        }
    }
    // A part is a place too, so it is copied, and it is no reason for `append` to itself.
    for (i, (body, fix, fixed)) in [
        ("s = a[0..1] + \"b\" + \"xab\";", "write `var joined = copy(a[0..1]); append(edit joined, \"b\"); append(edit joined, \"xab\");` and use `joined`", "var joined = copy(a[0..1]);\n  append(edit joined, \"b\");\n  append(edit joined, \"xab\");\n  s = take joined;"),
        ("append(edit s, \"x\");\n  s = s + s[0..2];", "write `var joined = copy(s); append(edit joined, s[0..2]);` and use `joined`", "append(edit s, \"x\");\n  var joined = copy(s);\n  append(edit joined, s[0..2]);\n  s = take joined;"),
        ("append(edit s, \"x\");\n  s = s + a[0..2];", "write `append(edit s, a[0..2])`", "append(edit s, \"x\");\n  append(edit s, a[0..2]);"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check(&format!("plus-part-{i}"), &program(body));
        assert_has(&r, 1, &[plus, &format!("  fix       {fix}\n")]);
        let fixed = check(&format!("plus-part-fixed-{i}"), &program(fixed).replace("(read a: Text) -> Text\n", "(read a: Text) -> Text\n  requires len(a) == 2 && byte_at(a, 1) / 64 == 1 && byte_at(a, 0) / 64 < 2\n"));
        assert_has(&fixed, 0, &["no problems"]);
    }
    let twice = "fn f(read a: Text) -> Text\n  example f(\"ab\") == \"abab\"\n{\n  var s = copy(a);\n  var joined = copy(s);\n  append(edit joined, s);\n  s = take joined;\n  return s;\n}\n";
    assert_has(&check("plus-twice", twice), 0, &["no problems"]);
}

/// Bugs of parts and of `byte_at`. Each row has the function with the bug, the fix, and the
/// function after a reader has followed it, which has no problems.
#[test]
fn a_fix_for_a_part_of_a_text_works() {
    let tools = "fn bump(edit n: Int) -> Int {\n  if n > 90 || n < 0 {\n    n = 0;\n  }\n  n = n + 1;\n  return n;\n}\nfn grow(edit t: Text) -> Int {\n  append(edit t, \"x\");\n  return 1;\n}\nfn make(n: Int) -> Text {\n  return to_text(n);\n}\n";
    let border = "while at < len(t) && byte_at(t, at) / 64 == 2 { at = at + 1; }";
    for (i, (program, code, fix, fixed)) in [
        (
            "fn f(read t: Text) -> Int {\n  return byte_at(t, 0);\n}\n",
            "R003",
            "add `requires 0 < len(t)` to `f`, or check it before this access".to_string(),
            "fn f(read t: Text) -> Int\n  requires 0 < len(t)\n{\n  return byte_at(t, 0);\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text, i: Int) -> Int {\n  return byte_at(t, i);\n}\n",
            "R003",
            "add `requires i >= 0 && i < len(t)` to `f`, or check it before this access".to_string(),
            "fn f(read t: Text, i: Int) -> Int\n  requires i >= 0 && i < len(t)\n{\n  return byte_at(t, i);\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text, i: Int) -> Int {\n  let k = i / 2;\n  return byte_at(t, k);\n}\n",
            "R003",
            "check `k >= 0 && k < len(t)` before this access".to_string(),
            "fn f(read t: Text, i: Int) -> Int {\n  let k = i / 2;\n  if k >= 0 && k < len(t) {\n    return byte_at(t, k);\n  }\n  return 0;\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text) -> Int {\n  return byte_at(t, -1);\n}\n",
            "R003",
            "write `len(t) - 1` to count from the end".to_string(),
            "fn f(read t: Text) -> Int\n  requires len(t) > 0\n{\n  return byte_at(t, len(t) - 1);\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text) -> Int {\n  return len(t[0..-1]);\n}\n",
            "R003",
            "write `len(t) - 1` to count from the end".to_string(),
            "fn f(read t: Text) -> Int\n  requires len(t) > 0 && byte_at(t, len(t) - 1) / 64 != 2\n{\n  return len(t[0..len(t) - 1]);\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text) -> Int {\n  return len(t[3..2]);\n}\n",
            "R003",
            "correct the ends: the start must not be after the end".to_string(),
            "fn f(read t: Text) -> Int {\n  return len(t[0..0]);\n}\n".to_string(),
        ),
        (
            "fn f(take t: Text) -> Text {\n  if len(t) > 0 {\n    return copy((take t)[0..90]);\n  }\n  return t;\n}\n",
            "R003",
            "add `requires 90 <= len(t)` to `f`, or check it before this access".to_string(),
            "fn f(take t: Text) -> Text {\n  if 900 <= len(t) {\n    return copy((take t)[0..0]);\n  }\n  return t;\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text, a: Int, b: Int) -> Int {\n  return len(t[a..b]);\n}\n",
            "R003",
            "add `requires a >= 0 && a <= b && b <= len(t)` to `f`, or check it before this access".to_string(),
            "fn border(read t: Text, n: Int) -> Int\n  requires n >= 0 && n <= len(t)\n{\n  var at = n;\n  while at < len(t) && byte_at(t, at) / 64 == 2 {\n    at = at + 1;\n  }\n  return at;\n}\nfn f(read t: Text, a: Int, b: Int) -> Int\n  requires a >= 0 && a <= b && b <= len(t)\n{\n  return len(t[border(t, a)..border(t, b)]);\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text, a: Int) -> Int\n  requires a >= 0\n{\n  return len(t[a..len(t)]);\n}\n",
            "R003",
            "`requires` on line 2 allows `a = 1`, but `a >= 0 && a <= len(t)` must hold here: correct the calculation, or correct that `requires`".to_string(),
            String::new(),
        ),
        (
            "fn f(n: Int) -> Int {\n  return len(make(n)[0..5]);\n}\n",
            "R003",
            "store `make(n)` in a `let` first, then check the length of that text".to_string(),
            "fn f(n: Int) -> Int {\n  let t = make(n);\n  if 5 <= len(t) {\n    return len(t[0..5]);\n  }\n  return 0;\n}\n".to_string(),
        ),
        (
            "fn f(n: Int) -> Int {\n  var k = n;\n  return len(\"abc\"[0..bump(edit k)]);\n}\n",
            "R003",
            "store `bump(edit k)` in a `let`, and check that 0, the start, the end and `len(\"abc\")` are in this order".to_string(),
            "fn f(n: Int) -> Int {\n  var k = n;\n  let end = bump(edit k);\n  if 0 <= end && end <= len(\"abc\") {\n    return len(\"abc\"[0..end]);\n  }\n  return 0;\n}\n".to_string(),
        ),
        (
            "fn f(n: Int) -> Int {\n  var k = n;\n  return byte_at(\"abc\", bump(edit k));\n}\n",
            "R003",
            "store `bump(edit k)` in a `let`, and check that the index is from 0 to `len(\"abc\") - 1`".to_string(),
            "fn f(n: Int) -> Int {\n  var k = n;\n  let i = bump(edit k);\n  if i >= 0 && i <= len(\"abc\") - 1 {\n    return byte_at(\"abc\", i);\n  }\n  return 0;\n}\n".to_string(),
        ),
        // The check of the length must come after the change of the text.
        (
            "fn f(take t: Text) -> Int {\n  var u = take t;\n  return grow(edit u) + byte_at(u, 3);\n}\n",
            "R003",
            "store `grow(edit u)` in a `let` first, then check `3 < len(u)`".to_string(),
            "fn f(take t: Text) -> Int {\n  var u = take t;\n  let one = grow(edit u);\n  if 3 < len(u) {\n    return one + byte_at(u, 3);\n  }\n  return 0;\n}\n".to_string(),
        ),
        // The length is known, the characters are not.
        (
            "fn f(read t: Text) -> Text {\n  if len(t) < 3 {\n    return \"\";\n  }\n  return copy(t[0..3]);\n}\n",
            "R007",
            format!("move the end to the start of a character: write `var at = 3; {border}` first, and cut at `at`"),
            format!("fn f(read t: Text) -> Text {{\n  if len(t) < 3 {{\n    return \"\";\n  }}\n  var at = 3;\n  {border}\n  return copy(t[0..at]);\n}}\n"),
        ),
        (
            "fn f(read t: Text, n: Int) -> Text\n  requires n >= 0 && n < len(t)\n{\n  return copy(t[n..len(t)]);\n}\n",
            "R007",
            format!("move the end to the start of a character: write `var at = n; {border}` first, and cut at `at`"),
            format!("fn f(read t: Text, n: Int) -> Text\n  requires n >= 0 && n < len(t)\n{{\n  var at = n;\n  {border}\n  return copy(t[at..len(t)]);\n}}\n"),
        ),
        (
            "fn f(read t: Text) -> Bool\n  requires len(t) < 2 || t[0..2] != \"ab\"\n{\n  return true;\n}\nfn main() {\n  let x = f(\"€\");\n}\n",
            "R007",
            "a clause cannot search the start of a character, so check bytes with `byte_at`, or first check `!(2 < len(t) && byte_at(t, 2) / 64 == 2)`".to_string(),
            "fn f(read t: Text) -> Bool\n  requires len(t) < 2 || !(2 < len(t) && byte_at(t, 2) / 64 == 2) && t[0..2] != \"ab\"\n{\n  return true;\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text) -> Int\n  example f(\"é\"[0..1]) == 1\n{\n  return len(t);\n}\n",
            "R007",
            "cut the text at the start of a character".to_string(),
            "fn f(read t: Text) -> Int\n  example f(\"é\"[0..2]) == 2\n{\n  return len(t);\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text) -> Int\n  example f(\"ab\"[0..3]) == 1\n{\n  return len(t);\n}\n",
            "R003",
            "correct the example so that `3 <= len(\"ab\")` holds".to_string(),
            String::new(),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check_with(&format!("text-fix-{i}"), &format!("{program}{tools}"), &["t.f"]);
        assert_has(&r, 1, &[&format!("error {code}"), &format!("  fix       {fix}\n")]);
        if !fixed.is_empty() {
            assert_has(&check_with(&format!("text-fixed-{i}"), &format!("{fixed}{tools}"), &["t.f"]), 0, &["no problems"]);
        }
    }
}

/// The loop that moves a cut must run as often as the part. Each row has the function, its
/// fix, and the function after it, whose examples have the right values.
#[test]
fn a_fix_for_a_cut_says_where_it_goes() {
    let tools = "fn bump(edit n: Int) -> Int {\n  if n > 90 || n < 0 {\n    n = 0;\n  }\n  n = n + 1;\n  return n;\n}\n";
    let to = |name: &str, end: &str| format!("var {name} = {end}; while {name} < len(t) && byte_at(t, {name}) / 64 == 2 {{ {name} = {name} + 1; }}");
    for (i, (program, fix, fixed)) in [
        (
            // The start of the part is inside a character only if the text begins with `é`.
            "fn f(read t: Text) -> Int\n  requires len(t) == 0 || byte_at(t, 0) < 128\n{\n  var i = 0;\n  while i + 2 <= len(t) && t[i..i + 2] != \"--\" {\n    i = i + 1;\n  }\n  return i;\n}\n",
            format!("move the end to the start of a character: use `while true {{`, write `{}` inside an `if` in the body, so that it runs only when the part runs now, and cut at `at`, and `break` when the condition is false", to("at", "i + 2")),
            // The next report is about the start, with the name `at2`.
            format!("fn f(read t: Text) -> Int\n  requires len(t) == 0 || byte_at(t, 0) < 128\n  example f(\"aé--\") == 3\n  example f(\"--\") == 0\n  example f(\"a€\") == 3\n{{\n  var i = 0;\n  while true {{\n    if i + 2 > len(t) {{\n      break;\n    }}\n    {}\n    {}\n    if t[at2..at] == \"--\" {{\n      break;\n    }}\n    i = i + 1;\n  }}\n  return i;\n}}\n", to("at", "i + 2"), to("at2", "i")),
        ),
        (
            "fn f(read t: Text) -> Int {\n  var i = 2;\n  while t[0..match (len(t) < 2) { true => 0, false => 2 }] == \"ab\" && i < 4 {\n    i = i + 1;\n  }\n  return i;\n}\n",
            format!("move the end to the start of a character: use `while true {{`, write `{}` at the start of the body, and cut at `at`, and `break` when the condition is false", to("at", "match (len(t) < 2) { true => 0, false => 2 }")),
            format!("fn f(read t: Text) -> Int\n  example f(\"abc\") == 4\n  example f(\"aé\") == 2\n{{\n  var i = 2;\n  while true {{\n    {}\n    if t[0..at] != \"ab\" || i >= 4 {{\n      break;\n    }}\n    i = i + 1;\n  }}\n  return i;\n}}\n", to("at", "match (len(t) < 2) { true => 0, false => 2 }")),
        ),
        (
            "fn f(read t: Text) -> Int {\n  if len(t) < 2 {\n    return 1;\n  } else if t[0..2] == \"ab\" {\n    return 2;\n  }\n  return 3;\n}\n",
            format!("move the end to the start of a character: write `else {{ if .. }}`, and write `{}` inside that `else`, and cut at `at`", to("at", "2")),
            format!("fn f(read t: Text) -> Int\n  example f(\"é\") == 3\n  example f(\"abc\") == 2\n  example f(\"a€\") == 3\n{{\n  if len(t) < 2 {{\n    return 1;\n  }} else {{\n    {}\n    if t[0..at] == \"ab\" {{\n      return 2;\n    }}\n  }}\n  return 3;\n}}\n", to("at", "2")),
        ),
        (
            "fn f(read t: Text) -> Bool {\n  return len(t) >= 2 && t[0..2] == \"ab\";\n}\n",
            format!("move the end to the start of a character: write `{}` inside an `if`, so that it runs only when the part runs now, and cut at `at`", to("at", "2")),
            format!("fn f(read t: Text) -> Bool\n  example f(\"abc\")\n  example f(\"a€\") == false\n  example f(\"a\") == false\n{{\n  if len(t) >= 2 {{\n    {}\n    return t[0..at] == \"ab\";\n  }}\n  return false;\n}}\n", to("at", "2")),
        ),
        // `at` is the name of a parameter.
        (
            "fn f(read t: Text, at: Int) -> Text\n  requires at >= 0 && at <= len(t)\n{\n  return copy(t[0..at]);\n}\n",
            format!("move the end to the start of a character: write `{}` first, and cut at `at2`", to("at2", "at")),
            format!("fn f(read t: Text, at: Int) -> Text\n  requires at >= 0 && at <= len(t)\n  example f(\"a€b\", 2) == \"a€\"\n{{\n  {}\n  return copy(t[0..at2]);\n}}\n", to("at2", "at")),
        ),
        // An end that changes a variable runs once.
        (
            "fn f(read t: Text) -> Int\n  requires len(t) > 1\n{\n  var k = 0;\n  return len(t[0..bump(edit k)]);\n}\n",
            "store `bump(edit k)` in a `let` first, then write `var at = ` and its name, and `while at < len(t) && byte_at(t, at) / 64 == 2 { at = at + 1; }`, and cut at `at`".to_string(),
            format!("fn f(read t: Text) -> Int\n  requires len(t) > 1\n  example f(\"€\") == 3\n{{\n  var k = 0;\n  let end = bump(edit k);\n  {}\n  return len(t[0..at]);\n}}\n", to("at", "end")),
        ),
        // One byte that is compared with a character of one byte needs no part.
        (
            "fn f(read t: Text) -> Int {\n  var i = 0;\n  while i < len(t) && t[i..i + 1] != \" \" {\n    i = i + 1;\n  }\n  return i;\n}\n",
            "write `byte_at(t, i) != ' '`: a character of one byte needs no part".to_string(),
            "fn f(read t: Text) -> Int\n  example f(\"é b\") == 2\n  example f(\"€\") == 3\n{\n  var i = 0;\n  while i < len(t) && byte_at(t, i) != ' ' {\n    i = i + 1;\n  }\n  return i;\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text) -> Bool\n  requires len(t) > 0\n{\n  return \"\\n\" == t[0..1];\n}\n",
            "write `byte_at(t, 0) == '\\n'`: a character of one byte needs no part".to_string(),
            "fn f(read t: Text) -> Bool\n  requires len(t) > 0\n  example f(\"\\né\")\n  example f(\"é\") == false\n{\n  return byte_at(t, 0) == '\\n';\n}\n".to_string(),
        ),
        (
            "fn f(read t: Text) -> Bool\n  requires len(t) == 0 || t[len(t) - 1..len(t)] != \" \"\n{\n  return true;\n}\nfn main() {\n  let x = f(\"é\");\n}\n",
            "write `byte_at(t, len(t) - 1) != ' '`: a character of one byte needs no part".to_string(),
            "fn f(read t: Text) -> Bool\n  requires len(t) == 0 || byte_at(t, len(t) - 1) != ' '\n  example f(\"é\")\n{\n  return true;\n}\n".to_string(),
        ),
        // Twice the same change is no part of one byte. The start at byte 1 is always right
        // behind a character of one byte, so the report is about the end.
        (
            "fn f(read t: Text) -> Bool\n  requires len(t) > 4 && byte_at(t, 0) < 128\n{\n  var k = 0;\n  return t[bump(edit k)..bump(edit k) + 1] == \"a\";\n}\n",
            "store `bump(edit k)` and `bump(edit k) + 1` in a `let` each, in this order, then write `var at = ` and its name, and `while at < len(t) && byte_at(t, at) / 64 == 2 { at = at + 1; }`, and cut at `at`".to_string(),
            String::new(),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check_with(&format!("cut-fix-{i}"), &format!("{program}{tools}"), &["t.f"]);
        assert_has(&r, 1, &["error R007", &format!("  fix       {fix}\n")]);
        if !fixed.is_empty() {
            assert_has(&check_with(&format!("cut-fixed-{i}"), &format!("{fixed}{tools}"), &["t.f"]), 0, &["no problems"]);
        }
    }
}

/// A `requires` from a fix has only conditions that can be false.
#[test]
fn a_fix_leaves_out_what_is_always_true() {
    for (i, (access, fix, fixed)) in [
        ("len(t[i..i])", "add `requires i >= 0 && i <= len(t)` to `f`, or check it before this access", ""),
        ("byte_at(t, len(t) - 1)", "check `len(t) - 1 >= 0` before this access", "fn f(read t: Text, i: Int) -> Int\n  example f(\"ab\", 1) == 'b'\n  example f(\"\", 1) == 0\n{\n  if len(t) - 1 >= 0 {\n    return byte_at(t, len(t) - 1);\n  }\n  return 0;\n}\n"),
        ("byte_at(t, len(t))", "the last index is `len(t) - 1`", "fn f(read t: Text, i: Int) -> Int\n  requires len(t) > 0\n  example f(\"ab\", 1) == 'b'\n{\n  return byte_at(t, len(t) - 1);\n}\n"),
        ("len(t[0..len(t) + 1])", "a part ends at `len(t)` or before it", "fn f(read t: Text, i: Int) -> Int\n  example f(\"é\", 0) == 2\n{\n  return len(t[0..len(t)]);\n}\n"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check(&format!("always-{i}"), &format!("fn f(read t: Text, i: Int) -> Int {{\n  return {access};\n}}\n"));
        assert_has(&r, 1, &["error R003", &format!("  fix       {fix}\n")]);
        if !fixed.is_empty() {
            assert_has(&check(&format!("always-fixed-{i}"), fixed), 0, &["no problems"]);
        }
    }
    let r = check("always-next", "fn f(read t: Text, i: Int) -> Int {\n  return len(t[i..i + 1]);\n}\n");
    assert_has(&r, 1, &["error R003", "  fix       check `i >= 0 && i + 1 <= len(t)` before this access\n"]);
}

/// `byte_at` in a `requires` can be a new bug, so no fix puts it there.
#[test]
fn a_fix_puts_no_byte_into_requires() {
    // With 98 instead of 97, the input "a" helps. So the fix would name a `requires`.
    let r = check("byte-divisor", "fn f(read t: Text) -> Int {\n  if len(t) == 0 {\n    return 0;\n  }\n  return 1 / (byte_at(t, 0) - 98);\n}\n");
    assert_has(&r, 1, &["error R002", "  fix       check `byte_at(t, 0) - 98 != 0` before the division\n"]);
    let fixed = "fn f(read t: Text) -> Int\n  example f(\"c\") == 1\n  example f(\"b\") == 0\n{\n  if len(t) == 0 {\n    return 0;\n  }\n  if byte_at(t, 0) - 98 != 0 {\n    return 1 / (byte_at(t, 0) - 98);\n  }\n  return 0;\n}\n";
    assert_has(&check("byte-divisor-fixed", fixed), 0, &["no problems"]);
}

/// Numbers, characters and texts that meet. A wrong fix here would compile and compare or
/// add something else, so the examples have the values that the reader wanted.
#[test]
fn a_fix_for_a_character_keeps_the_meaning() {
    let sides = |op: &str, l: &str, r: &str| format!("`{op}` needs the same type on both sides, found `{l}` and `{r}`");
    let joined = "example f(\"xb\", 5) == \"-x\"";
    for (i, (expression, message, fix, right, examples)) in [
        ("t[0..1] == 'a'", sides("==", "Text", "Int"), "write `\"a\"`", "t[0..1] == \"a\"", "example f(\"ab\", 5)\n  example f(\"b\", 5) == false"),
        ("t != 'é'", sides("!=", "Text", "Int"), "write `\"é\"`", "t != \"é\"", "example f(\"é\", 5) == false"),
        ("to_text(n) == '5'", sides("==", "Text", "Int"), "write `\"5\"`", "to_text(n) == \"5\"", "example f(\"a\", 5)\n  example f(\"a\", 53) == false"),
        ("n == \"5\"", sides("==", "Int", "Text"), "write `to_text(n)`", "to_text(n) == \"5\"", "example f(\"a\", 5)\n  example f(\"a\", 53) == false"),
        ("5 == \"5\"", sides("==", "Int", "Text"), "write `to_text(5)`", "to_text(5) == \"5\"", "example f(\"a\", 5)"),
        ("n % 10 == \"5\"", sides("==", "Int", "Text"), "write `to_text(n % 10)`", "to_text(n % 10) == \"5\"", "example f(\"a\", 15)\n  example f(\"a\", 53) == false"),
        ("\"-\" != n", sides("!=", "Text", "Int"), "write `to_text(n)`", "\"-\" != to_text(n)", "example f(\"a\", 45)"),
        // The text of a number never is a letter, so only a character can be meant.
        ("n == \"x\"", sides("==", "Int", "Text"), "write `'x'` if `n` is the number of a character", "n == 'x'", "example f(\"a\", 120)"),
        ("byte_at(t, 0) == \"5\"", sides("==", "Int", "Text"), "write `'5'`", "byte_at(t, 0) == '5'", "example f(\"5\", 0)\n  example f(\"6\", 0) == false"),
        ("t[0..1] < 'a'", sides("<", "Text", "Int"), "write `byte_at(t, 0)` for the byte there", "byte_at(t, 0) < 'a'", "example f(\"B\", 0)\n  example f(\"b\", 0) == false"),
        ("byte_at(t, 0) == 'é'", "a byte is never the character `'é'`, which has 2 bytes".to_string(), "loop over whole characters with `for c in t`, and compare `c` with `'é'`", "", ""),
        ("'€' != byte_at(t, n)", "a byte is never the character `'€'`, which has 3 bytes".to_string(), "loop over whole characters with `for c in t`, and compare `c` with `'€'`", "", ""),
        ("match byte_at(t, 0) { 'a' => true, 'é' => true, _ => false }", "a byte is never the character `'é'`, which has 2 bytes".to_string(), "loop over whole characters with `for c in t`, and compare `c` with `'é'`", "", ""),
        ("byte_at(t, 0) == \"é\"", sides("==", "Int", "Text"), "loop over whole characters with `for c in t`, and compare `c` with `'é'`", "", ""),
    ]
    .into_iter()
    .enumerate()
    {
        let program = |clauses: &str, e: &str| format!("fn f(read t: Text, n: Int) -> Bool\n  requires len(t) > 0 && byte_at(t, 0) < 128 || t == \"é\"\n{clauses}{{\n  return {e};\n}}\n");
        let r = check(&format!("char-{i}"), &program("", expression));
        assert_has(&r, 1, &[&format!("error C003: {message}\n"), &format!("  fix       {fix}\n")]);
        assert_eq!(count(&r, "error"), 1, "{}", r.out);
        if !right.is_empty() {
            assert_has(&check(&format!("char-right-{i}"), &program(&format!("  {examples}\n"), right).replace("|| t == \"é\"", if right.contains("\"é\"") { "|| t == \"é\"" } else { "" })), 0, &["no problems"]);
        }
    }
    // A `let` with a byte keeps it, a `var` can get another number. The name `c` is not free.
    let named = |word: &str| format!("fn f(read t: Text) -> Bool\n  requires len(t) > 0\n{{\n  {word} c = byte_at(t, 0);\n  return c == 'é';\n}}\n");
    let r = check("char-let", &named("let"));
    assert_has(&r, 1, &["error C003: a byte is never", "  fix       loop over whole characters with `for character in t`, and compare `character` with `'é'`\n"]);
    assert_has(&check("char-var", &named("var")), 0, &["no problems"]);
    // The fix with the loop.
    let whole = "fn f(read t: Text) -> Bool\n  example f(\"aé\")\n  example f(\"a€\") == false\n{\n  for c in t {\n    if c == 'é' {\n      return true;\n    }\n  }\n  return false;\n}\n";
    assert_has(&check("char-loop", whole), 0, &["no problems"]);
    // `+` joins here, so it never becomes an addition of numbers.
    let number = "`c` is the number of a character. For its text, write `var text = \"\"; push(edit text, c);` and use `text`";
    for (i, (expression, fix)) in [("\"-\" + c", number), ("c + \"-\"", number), ("\"-\" + 'b'", "write `\"b\"`"), ("'b' + \"-\"", "write `\"b\"`"), ("\"-\" + n", "write `to_text(n)`")].into_iter().enumerate() {
        let r = check(&format!("char-plus-{i}"), &format!("fn f(read t: Text, n: Int) -> Text {{\n  for c in t {{\n    return {expression};\n  }}\n  return \"\";\n}}\n"));
        assert_has(&r, 1, &["error C003: `+` needs the same type", &format!("  fix       {fix}\n")]);
    }
    let right = format!("fn f(read t: Text, n: Int) -> Text\n  {joined}\n{{\n  for c in t {{\n    var text = \"\"; push(edit text, c);\n    var joined = \"-\"; append(edit joined, text);\n    return joined;\n  }}\n  return \"\";\n}}\n");
    assert_has(&check("char-plus-right", &right), 0, &["no problems"]);
}

/// Each function with an `edit` parameter gets inputs, and a broken `ensures` shows both
/// values of the parameter. The replay token finds the same bug.
#[test]
fn edit_parameters_get_inputs() {
    let text = "fn half(edit n: Int)\n  ensures n < 50\n{\n  n = n / 2;\n}\n";
    let dir = folder("edit-inputs", text);
    let r = vet(&dir, &["check", "t.vet"]);
    assert_has(&r, 1, &["error R013: contract broken: n < 50\n", "  value     n = 50\n", "  value     n (input of half) = 100\n"]);
    let replay = r.out.lines().find_map(|l| l.strip_prefix("  replay    vet ")).expect("a replay line").to_string();
    let again = vet(&dir, &replay.split(' ').collect::<Vec<_>>());
    assert_has(&again, 1, &["  value     n = 50\n"]);
    std::fs::remove_dir_all(&dir).expect("removable");
    // Here nothing else shows `n`, which is 5 when the bug happens. `m` keeps its value.
    let r = check("edit-input-only", "fn f(edit n: Int, m: Int) -> Int {\n  n = 5;\n  return 1 / (m - m);\n}\n");
    assert_has(&r, 1, &["error R002", "  value     n (input of f) = 0\n", "  value     m = 0\n"]);
    assert!(!r.out.contains("  value     n = "), "{}", r.out);
}

/// A `let` of the part alone is C016, so the fix copies it.
#[test]
fn a_fix_stores_a_copy_of_an_owned_part() {
    let tools = "struct User {\n  name: Text,\n}\nstruct Team {\n  users: [User; 2],\n}\nfn named(read u: User, n: Int) -> Int\n  requires len(u.name) > 0\n{\n  return n;\n}\n\
        fn both(read u: User, n: Int) -> Int\n  requires len(u.name) > n\n{\n  return n;\n}\nfn eat(take t: Team) -> Int {\n  return 0;\n}\n";
    let run = |name: &str, body: &str| check_with(name, &format!("{tools}fn f(take t: Team) -> Int {{\n{body}\n}}\n"), &["t.f"]);
    for (i, (call, fix)) in [
        ("named((take t).users[1], 4)", "store `copy((take t).users[1])` (`u`) in a `let`, and check `len(u.name) > 0` before the call"),
        ("both((take t).users[1], 4)", "store `copy((take t).users[1])` (`u`) in a `let`, and check `len(u.name) > n` before the call, where `n` is `4`"),
        // A made value needs no copy.
        ("named(copy((take t).users[1]), 4)", "store `copy((take t).users[1])` (`u`) in a `let`, and check `len(u.name) > 0` before the call"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = run(&format!("part-{i}"), &format!("  return {call};"));
        assert_has(&r, 1, &["error R012", &format!("  fix       {fix}\n")]);
    }
    let r = run("part-fixed", "  let u = copy((take t).users[1]);\n  if len(u.name) > 0 {\n    return named(u, 4);\n  }\n  return 0;");
    assert_has(&r, 0, &[]);
}

#[test]
fn numbers_that_depend_on_each_other_shrink_together() {
    // One number alone cannot change without losing the bug.
    let r = check("pair", "fn f(a: Int, b: Int) -> Int\n  requires a > 2\n{\n  return 1 / (a - b);\n}\n");
    assert_has(&r, 1, &["  value     a = 3\n  value     b = 3\n"]);
    let text = "\
struct Account {
  balance: Int,
  limit: Int,
}

fn pay(account: Account, amount: Int) -> Int
  requires account.balance >= 0 && account.limit >= 0
  ensures result >= -account.limit
{
  if amount > account.balance + account.limit + 1 {
    return 0;
  }
  return account.balance - amount;
}
";
    let r = check("pair-struct", text);
    assert_has(&r, 1, &["  value     account = Account { balance: 0, limit: 0 }\n  value     amount = 1\n"]);
}

#[test]
fn plain_add_is_warning() {
    let r = check("add", "fn add(a: Int, b: Int) -> Int {\n  return a + b;\n}\n");
    assert_has(&r, 0, &["warning R001: overflow: the result of a + b does not fit in an Int, found only with a number beyond 32 bits", "no errors"]);
    assert_eq!((count(&r, "warning"), count(&r, "error")), (1, 0), "{}", r.out);
}

#[test]
fn overflow_inside_32_bits_is_an_error() {
    let r = check("cube", "fn cube(n: Int) -> Int {\n  return n * n * n;\n}\n");
    assert_has(&r, 1, &["error R001: overflow: the result of n * n * n does not fit in an Int\n", "  value     n = "]);
    // The value printed is the smallest: 2097152 is the cube root of 2^63.
    assert!(r.out.contains("n = 2097152\n") || r.out.contains("n = -2097153\n"), "{}", r.out);
}

#[test]
fn declared_error_is_fine() {
    let text = "error E {\n  Zero,\n}\n\nfn f(n: Int) -> Int\n  errors E\n{\n  if n == 0 {\n    fail E.Zero;\n  }\n  return 100 / n;\n}\n";
    let r = check("declared", text);
    assert_has(&r, 0, &[]);
    assert_eq!(r.out, "checked 1 function with 250 inputs: no problems\n");
}

#[test]
fn uses_literals() {
    let text = |cond: &str| format!("fn f(n: Int) -> Int {{\n  if {cond} {{\n    let zero = 0;\n    return 1 / zero;\n  }}\n  return n;\n}}\n");
    let r = check("literal", &text("n == 48213"));
    assert_has(&r, 1, &["  value     n = 48213\n"]);
    let r = check("literal-near", &text("n - 1 == 48213"));
    assert_has(&r, 1, &["  value     n = 48214\n"]);
    let r = check("literal-wide", &text("n == 8734512098734511"));
    assert_has(&r, 1, &["  value     n = 8734512098734511\n"]);
    let r = check("literal-float", "fn f(x: Float) -> Int {\n  if x == 731.625 {\n    let zero = 0;\n    return 1 / zero;\n  }\n  return 0;\n}\n");
    assert_has(&r, 1, &["  value     x = 731.625\n"]);
    // A pattern is not an expression, but it holds a literal too.
    let r = check("literal-pattern", "fn f(n: Int) -> Int {\n  let zero = 0;\n  return match n {\n    77123 => 1 / zero,\n    _ => 0,\n  };\n}\n");
    assert_has(&r, 1, &["  value     n = 77123\n"]);
}

#[test]
fn finds_an_index_one_past_the_end() {
    let text = "fn get(items: [Int; 40], i: Int) -> Int\n  requires i >= 0 && i <= len(items)\n{\n  return items[i];\n}\n";
    let r = check("index", text);
    assert_has(&r, 1, &[
        "error R003: index 40 is outside an array of length 40\n",
        "  value     i = 40\n",
        "  value     items = [0, 0, 0, 0, 0, 0, 0, 0, ... 32 more]\n",
        "  fix       `requires` on line 2 allows `i = 40`, but the last index is 39: correct the index, or correct that `requires`\n",
    ]);
}

#[test]
fn a_bug_is_reported_once_and_by_its_own_function() {
    // `f` and `h` reach the bug of `g` as well.
    let text = "fn f(n: Int) -> Int {\n  return g(n);\n}\nfn g(n: Int) -> Int {\n  return 1 / n;\n}\nfn h(n: Int) -> Int {\n  return g(n);\n}\n";
    let r = check("once", text);
    assert_has(&r, 1, &["vet check t.g --replay"]);
    assert_eq!(count(&r, "error"), 1, "{}", r.out);
}

#[test]
fn inputs_of_another_function_are_named() {
    // `g` alone is never called with 0, so only `f` can show this bug.
    let text = "fn g(n: Int) -> Int {\n  let k = n * 2 + 1;\n  return inverse(k - 1);\n}\nfn inverse(n: Int) -> Int\n  requires n != 0\n{\n  return 1 / n;\n}\n";
    let r = check("caller", text);
    assert_has(&r, 1, &[
        "error R012: contract broken: n != 0\n",
        "  at        t.g, line 3: inverse(k - 1)\n",
        "  value     n = 0\n",
        "  blame     caller\n",
        // `g` has another `n`, so the advice must not say only `n != 0`.
        "  fix       check `n != 0` before the call, where `n` is `k - 1`\n",
        "  replay    vet check t.g --replay",
    ]);
    // The names that the caller uses too need no explanation.
    let r = check("caller-names", "fn g(low: Int, high: Int, on: Bool)\n  requires low < high\n{\n}\nfn f(a: Int, high: Int) {\n  g(a - 1, high, true);\n}\n");
    assert_has(&r, 1, &["  fix       check `low < high` before the call, where `low` is `a - 1`\n"]);
    let text = "fn loop_to(n: Int, zero: Int) -> Int {\n  if n == 3 {\n    return 1 / zero;\n  }\n  if n > 3 || n < 0 {\n    return 0;\n  }\n  return loop_to(n + 1, 0);\n}\nfn f(size: Int) -> Int {\n  if size == 5 {\n    return loop_to(0, 0);\n  }\n  return 0;\n}\n";
    let r = check_with("caller-only", text, &["t.f"]);
    assert_has(&r, 1, &["  at        t.loop_to, line 3: 1 / zero\n", "  value     zero = 0\n  value     size (input of f) = 5\n"]);
}

#[test]
fn every_bug_of_a_function_is_reported_in_source_order() {
    let text = "fn b(n: Int) -> Int {\n  if n > 5 {\n    return 1 / (n - 7);\n  }\n  return 1 / n;\n}\nfn a(n: Int) -> Int\n  ensures result > n\n{\n  return n;\n}\n";
    let r = check("order", text);
    let heads: Vec<&str> = r.out.lines().filter(|l| l.starts_with("error")).collect();
    assert_eq!(heads, ["error R002: division by zero: 1 / (n - 7)", "error R002: division by zero: 1 / n", "error R013: contract broken: result > n"]);
    assert_eq!(r.code, 1);
}

#[test]
fn number_conversion_and_depth() {
    let r = check("convert", "fn f(a: Int, b: Int) -> Int {\n  return to_int(to_float(a) / to_float(b));\n}\n");
    assert_has(&r, 1, &["error R004: nan does not fit in an Int\n", "  value     a = 0\n  value     b = 0\n"]);
    let r = check("depth", "fn sum(n: Int) -> Int {\n  if n == 0 {\n    return 0;\n  }\n  return n + sum(n - 1);\n}\n");
    assert_has(&r, 1, &["error R006: calls are nested deeper than 10000\n", "  fix       make sure that the calls stop before this depth, or use a loop\n"]);
    assert!(r.out.contains("n = -1\n") || r.out.contains("n (input of sum) = -1\n") || r.out.contains("= 10000\n"), "{}", r.out);
}

#[test]
fn a_generated_float_is_an_ordinary_number() {
    // A nan or a number beyond the Int range would break almost every function
    // that converts a Float, and the report would help nobody.
    let r = check("floats", "fn f(x: Float) -> Int\n  ensures x * x >= 0.0\n{\n  return to_int(x);\n}\n");
    assert_eq!((r.code, r.out.as_str()), (0, "checked 1 function with 250 inputs: no problems\n"));
}

#[test]
fn main_runs_once_and_console_output_is_hidden() {
    let text = "pub fn main()\n  effects Console\n{\n  print(\"hello from the program\");\n  print(12345);\n}\nfn f(n: Int)\n  effects Console\n{\n  print(n);\n}\n";
    let r = check("hidden", text);
    assert_eq!((r.code, r.out.as_str(), r.err.as_str()), (0, "checked 2 functions with 251 inputs: no problems\n", ""));
}

#[test]
fn console_output_is_hidden() {
    let text = "fn f(n: Int) -> Int\n  effects Console\n{\n  print(\"secret\");\n  return 1 / n;\n}\n";
    let r = check("hidden-bug", text);
    assert_has(&r, 1, &["error R002"]);
    assert!(!r.out.contains("secret"), "{}", r.out);
}

// ---------------------------------------------------------------- fixes

#[test]
fn a_fix_is_only_given_when_it_is_true() {
    // A local cannot be part of `requires`.
    let r = check("fix-local", "fn f(a: Int, b: Int) -> Int {\n  let d = a - b;\n  return 10 / d;\n}\n");
    assert_has(&r, 1, &["  fix       check `d != 0` before the division\n"]);
    // `requires a[i] != 0` would be a new bug for the `i` that the body refuses.
    let r = check("fix-index", "fn f(a: [Int; 3], i: Int) -> Int {\n  if i < 0 || i > 2 {\n    return 0;\n  }\n  return 10 / a[i];\n}\n");
    assert_has(&r, 1, &["  fix       check `a[i] != 0` before the division\n"]);
    // Nothing can make this divisor another number.
    let r = check("fix-literal", "fn f() -> Int {\n  return 10 / 0;\n}\n");
    assert_has(&r, 1, &["error R002"]);
    assert!(!r.out.contains("  fix"), "{}", r.out);
    // `return an error` makes no sense inside a contract.
    let r = check("fix-contract", "fn f(n: Int) -> Int\n  requires 100 / n > 3\n{\n  return n;\n}\n");
    assert_has(&r, 1, &["  fix       add `requires n != 0` above this clause\n"]);
    // `len(a)` cannot change, so no `requires` helps.
    let r = check("fix-len", "fn f(a: [Int; 3]) -> Int {\n  return a[len(a)];\n}\n");
    assert_has(&r, 1, &["  fix       use an index from 0 to 2\n"]);
    let r = check("fix-call", "fn g(n: Int)\n  requires n > 0\n{\n}\nfn f() {\n  g(0);\n}\n");
    assert_has(&r, 1, &["  fix       call `g` with arguments for which `n > 0` holds\n"]);
}

/// Ruling P27. The failing value is calculated from a parameter through a local
/// or an operation that `requires` cannot repeat. The `requires` that allows the
/// input is named, and the calculation comes first.
#[test]
fn a_fix_names_the_requires_when_the_value_is_calculated_from_a_parameter() {
    // The index `score / 10` is 10 for the `score` 100 that `requires` allows.
    let bands = "fn band_count(counts: [Int; 10], score: Int) -> Int\n  requires score >= 0 && score <= 100\n{\n  return counts[score / 10];\n}\n";
    let r = check("p27-index", bands);
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `score = 100`, but the last index is 9: correct the index, or correct that `requires`\n"]);
    // `total` and `i` are locals. The limit of `n` is the cause.
    let orderings = "fn orderings(n: Int) -> Int\n  requires n >= 0\n{\n  var total = 1;\n  for i in 1..n + 1 {\n    total = total * i;\n  }\n  return total;\n}\n";
    let r = check("p27-overflow", orderings);
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `n = 21`, but the result does not fit in an Int: correct the calculation, or correct that `requires`\n"]);
    // A divisor from two parameters through a local: both `requires` lines are named.
    let rate = "fn rate(wins: Int, losses: Int) -> Int\n  requires wins >= 0 && losses >= 0\n{\n  let games = wins + losses;\n  return wins * 100 / games;\n}\n";
    let r = check("p27-division", rate);
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `wins = 0` and `losses = 0`, but the divisor must not be 0: correct the divisor, or correct that `requires`\n"]);
}

/// Ruling P27 (addition). A parameter is named only when an experiment shows that
/// it matters: with only this parameter changed to another value that `requires`
/// allows, the same bug goes away. Names in the source are not followed.
#[test]
fn a_parameter_is_named_only_when_changing_it_removes_the_bug() {
    let index_of_k = "  fix       correct the index `k`, which must be from 0 to 2, or check it before this access\n";
    // A branch sets the index to 9 whatever `n` is.
    let r = check("p27-branch-const", "fn f(a: [Int; 3], n: Int, flag: Bool) -> Int\n  requires n >= 0 && n <= 2\n{\n  var k = n;\n  if flag {\n    k = 9;\n  }\n  return a[k];\n}\n");
    assert_has(&r, 1, &[index_of_k]);
    // An assignment overwrites `n`.
    let r = check("p27-overwrite", "fn f(a: [Int; 3], n: Int) -> Int\n  requires n >= 0 && n <= 2\n{\n  var k = n;\n  k = 7;\n  return a[k];\n}\n");
    assert_has(&r, 1, &[index_of_k]);
    // A call that always returns 9.
    let r = check("p27-constant-call", "fn nine(n: Int) -> Int {\n  return 9;\n}\n\nfn f(a: [Int; 3], n: Int) -> Int\n  requires n >= 0 && n <= 2\n{\n  let k = nine(n);\n  return a[k];\n}\n");
    assert_has(&r, 1, &["error R003", "  at        t.f, line 9", index_of_k]);
    // `n * 0` removes `n`: the cause is `d`, which no `requires` limits.
    let r = check("p27-times-zero", "fn f(a: Int, n: Int, d: Int) -> Int\n  requires n >= 1 && n <= 5\n{\n  let q = n * 0 + d;\n  return a / q;\n}\n");
    assert_has(&r, 1, &["  fix       check `q != 0` before the division\n"]);
    // The parameter acts through a call, a branch and a loop bound.
    let r = check("p27-call", "fn half(x: Int) -> Int {\n  return x / 2;\n}\n\nfn f(a: [Int; 3], n: Int) -> Int\n  requires n >= 0 && n <= 9\n{\n  let k = half(n);\n  return a[k];\n}\n");
    assert_has(&r, 1, &["error R003", "  at        t.f, line 9", "  fix       `requires` on line 6 allows `n = 6`, but the last index is 2: correct the index, or correct that `requires`\n"]);
    let r = check("p27-branch", "fn f(a: [Int; 3], n: Int) -> Int\n  requires n >= 0 && n <= 9\n{\n  var k = 0;\n  if n > 4 {\n    k = 3;\n  }\n  return a[k];\n}\n");
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `n = 5`, but the last index is 2: correct the index, or correct that `requires`\n"]);
    let r = check("p27-loop", "fn f(a: [Int; 3], n: Int) -> Int\n  requires n >= 0 && n <= 9\n{\n  var k = 0;\n  for i in 0..n {\n    k = k + 1;\n  }\n  return a[k];\n}\n");
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `n = 3`, but the last index is 2: correct the index, or correct that `requires`\n"]);
    // The replay prints the same text.
    let first = r.out.lines().find(|l| l.starts_with("  fix")).expect("a fix").to_string();
    let token = r.out.lines().find_map(|l| l.strip_prefix("  replay    vet check t.f --replay ")).expect("a replay line").to_string();
    let again = check_with("p27-replay", "fn f(a: [Int; 3], n: Int) -> Int\n  requires n >= 0 && n <= 9\n{\n  var k = 0;\n  for i in 0..n {\n    k = k + 1;\n  }\n  return a[k];\n}\n", &["t.f", "--replay", &token]);
    assert!(again.out.contains(&first), "{}", again.out);
}

/// Ruling P25. A second `requires` would refuse December, and all other months
/// would still give a wrong number of days without any report.
#[test]
fn a_fix_never_hides_the_bug() {
    let days = "\
fn days(month: Int) -> Int
  requires month >= 1 && month <= 12
{
  let t = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
  return t[month];
}
";
    let r = check("hide-days", days);
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `month = 12`, but the last index is 11: correct the index, or correct that `requires`\n"]);
    let r = check("hide-low", "fn f(a: [Int; 3], i: Int) -> Int\n  requires i < 3\n  requires i >= -1\n{\n  return a[i];\n}\n");
    assert_has(&r, 1, &["  fix       `requires` on lines 2 and 3 allow `i = -1`, but the first index is 0: correct the index, or correct the `requires`\n"]);
    let r = check("hide-divide", "fn f(n: Int, count: Int) -> Int\n  requires count >= 0\n{\n  return n / count;\n}\n");
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `count = 0`, but the divisor must not be 0: correct the divisor, or correct that `requires`\n"]);
    let r = check("hide-overflow", "fn f(n: Int) -> Int\n  requires n > 5\n{\n  return n * 5000000000;\n}\n");
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `n = 1844674408`, but the result does not fit in an Int: correct the calculation, or correct that `requires`\n"]);
    // The contract is about another parameter, so a new one is good advice.
    let r = check("hide-other", "fn f(n: Int, count: Int) -> Int\n  requires n >= 0\n{\n  return n / count;\n}\n");
    assert_has(&r, 1, &["  fix       add `requires count != 0` to `f`"]);
    // Through a local (ruling P27): the same text, with the value of the parameter.
    let r = check("hide-local", &days.replace("  return t[month];", "  let k = month;\n  return t[k];"));
    assert_has(&r, 1, &["  fix       `requires` on line 2 allows `month = 12`, but the last index is 11: correct the index, or correct that `requires`\n"]);
    // A local that no parameter feeds has no `requires` to name.
    let r = check("hide-nolocal", "fn f(n: Int) -> Int\n  requires n >= 0\n{\n  let k = 12;\n  let t = [0; 12];\n  return t[k];\n}\n");
    assert_has(&r, 1, &["  fix       correct the index `k`, which must be from 0 to 11, or check it before this access\n"]);
    // Neither `requires` nor a weaker `ensures` comes first.
    let r = check("hide-ensures", "fn f(n: Int) -> Int\n  ensures result > n\n{\n  return n;\n}\n");
    assert_has(&r, 1, &["  fix       correct the body so that `result > n` holds; change this `ensures` only if the rule itself is wrong; if callers must never pass this input, exclude it with a `requires`\n"]);
}

/// The third part of the advice for R013 needs an input that a `requires` can exclude.
#[test]
fn r013_names_a_requires_only_for_parameters() {
    let two = "correct the body so that `result > 0` holds; change this `ensures` only if the rule itself is wrong\n";
    let r = check("ensures-none", "fn f() -> Int\n  ensures result > 0\n{\n  return 0;\n}\n");
    assert_has(&r, 1, &[two]);
    // The input goes to `g`, and the bug is in `f`.
    let r = check("ensures-other", "fn f() -> Int\n  ensures result > 0\n{\n  return 0;\n}\nfn g(n: Int) -> Int {\n  return n + f() - n;\n}\n");
    assert_has(&r, 1, &[two]);
    let r = check("ensures-example", "fn f(n: Int) -> Int\n  ensures result > 0\n  example f(0) == 0\n{\n  return 0;\n}\n");
    assert_has(&r, 1, &[two]);
    // The advice works: an input that callers never pass is excluded, and `f` is right.
    let text = "fn half(n: Int) -> Int\n  ensures result * 2 == n\n{\n  return n / 2;\n}\n";
    assert_has(&check("ensures-odd", text), 1, &["error R013", "if callers must never pass this input, exclude it with a `requires`\n"]);
    assert_has(&check("ensures-even", &text.replace("  ensures", "  requires n % 2 == 0\n  ensures")), 0, &["no problems"]);
}

/// A clause has no place for a check "before the call". Each program is also run
/// with the advice followed.
#[test]
fn r012_in_a_clause_has_advice_for_a_clause() {
    let inverse = "fn inverse(n: Int) -> Int\n  requires n != 0\n{\n  return 100 / n;\n}\n";
    let check = |name: &str, text: &str| check(name, &format!("{inverse}{text}"));
    let clean = |name: &str, text: &str| {
        let r = check(name, text);
        assert_eq!(count(&r, "error"), 0, "{}", r.out);
    };
    let text = "fn f(n: Int) -> Int\n  ensures result == inverse(n)\n{\n  if n == 0 {\n    return 0;\n  }\n  return 100 / n;\n}\n";
    assert_has(&check("clause-same", text), 1, &["  fix       add `requires n != 0` above this clause\n"]);
    clean("clause-same-2", &text.replace("  ensures", "  requires n != 0\n  ensures"));
    let text = "fn f(k: Int) -> Int\n  requires inverse(k) < 1000\n{\n  return 0;\n}\n";
    assert_has(&check("clause-other", text), 1, &["  fix       add a `requires` above this clause so that `n != 0` holds, where `n` is `k`\n"]);
    clean("clause-other-2", &text.replace("  requires", "  requires k != 0\n  requires"));
    // The result is no input, so only the clause itself can check it.
    let text = "fn f(k: Int) -> Int\n  ensures inverse(result) < 1000\n{\n  if k > 5 {\n    return 1;\n  }\n  return 0;\n}\n";
    assert_has(&check("clause-result", text), 1, &["  fix       check `n != 0` before the call in this clause, with `&&` or `||`, where `n` is `result`\n"]);
    clean("clause-result-2", &text.replace("ensures inverse", "ensures result == 0 || inverse"));
    // An earlier `requires` allows the input (ruling P25).
    let text = "fn f(k: Int) -> Int\n  requires k >= 0\n  ensures inverse(k) < 1000\n{\n  return 0;\n}\n";
    assert_has(&check("clause-limited", text), 1, &["  fix       `requires` on line 7 allows `k = 0`, but this call breaks `n != 0`, where `n` is `k`: correct the call, or correct that `requires`\n"]);
    clean("clause-limited-2", &text.replace("k >= 0", "k > 0"));
    let text = "fn zero() -> Int {\n  return 0;\n}\nfn f(k: Int) -> Int\n  example f(1) == inverse(zero())\n{\n  return k;\n}\n";
    assert_has(&check("clause-example", text), 1, &["  fix       call `inverse` with arguments for which `n != 0` holds, where `n` is `zero()`\n"]);
}

// ---------------------------------------------------------------- examples

#[test]
fn broken_example_is_r014() {
    let text = "fn double(n: Int) -> Int\n  example double(2) == 4\n  example double(3) == double(2) + 1\n{\n  return n + 2;\n}\n";
    assert_has(&check("example-ok", text), 0, &["no errors"]);
    let r = check("example", &text.replace("n + 2", "n + 3"));
    assert_eq!((r.code, count(&r, "error")), (1, 1), "{}", r.out);
    let expected = "\
error R014: example broken: double(2) == 4
  at        t.double, line 2: double(2) == 4
  value     double(2) = 5
  created   t.double, line 5: return n + 3
  blame     double
  fix       correct `double`, or the example if it states the wrong result
  replay    vet check t.double
";
    assert!(r.out.starts_with(expected), "{}", r.out);
    let r = check("example-sides", "fn f(n: Int) -> Int\n  example f(1) > f(2)\n  example f(1) != f(1)\n{\n  return n;\n}\n");
    assert_has(&r, 1, &["  value     f(1) = 1\n  value     f(2) = 2\n", "example broken: f(1) != f(1)\n  at        t.f, line 3: f(1) != f(1)\n  value     f(1) = 1\n  created"]);
}

#[test]
fn examples_and_errors() {
    let text = "\
error E {
  Zero,
  Big { size: Int },
}

fn f(n: Int) -> Int
  errors E
  example f(1) == 1
  example f(0) fails E.Zero
  example f(99) fails E.Big
  example f(0) catch { E.Zero => -1, E.Big { size } => size } == -1
  example f(f(1)) == 1
{
  if n == 0 {
    fail E.Zero;
  }
  if n > 9 {
    fail E.Big { size: n };
  }
  return n;
}
";
    assert_eq!(check("fails-ok", text).out, "checked 1 function with 250 inputs: no problems\n");
    let r = check("fails-not", &text.replace("f(1) == 1\n  example f(0)", "f(1) == 1\n  example f(5)"));
    assert_has(&r, 1, &["error R014: example broken: f(5) fails E.Zero\n", "  value     f(5) = 5\n  value     error = none\n"]);
    let r = check("fails-other", &text.replace("f(99) fails E.Big", "f(99) fails E.Zero"));
    assert_has(&r, 1, &["error R014: example broken: f(99) fails E.Zero\n", "  value     error = E.Big { size: 99 }\n"]);
    let r = check("fails-unexpected", &text.replace("f(f(1)) == 1", "f(f(0)) == 1"));
    assert_has(&r, 1, &["error R014: example broken: f(f(0)) == 1\n", "  value     error = E.Zero\n"]);
}

#[test]
fn a_bug_in_an_example_is_that_bug() {
    let text = "fn f(n: Int) -> Int\n  requires n != 5\n  example f(0) == 1\n  example f(5) == 1\n{\n  return 10 / n;\n}\n";
    let r = check("example-bug", text);
    assert_has(&r, 1, &[
        "error R002: division by zero: 10 / n, in the example f(0) == 1\n",
        "error R012: contract broken: n != 5, in the example f(5) == 1\n",
        "  at        t.f, line 4: f(5)\n",
        "  fix       call `f` with arguments for which `n != 5` holds\n",
    ]);
    // The generated inputs find the same division. It has one report.
    assert_eq!(count(&r, "error"), 2, "{}", r.out);
    assert!(!r.out.contains("R014"), "{}", r.out);
    // The command repeats the report of an example.
    let again = check_with("example-bug-again", text, &["t.f"]);
    assert_eq!((again.code, again.out), (1, r.out));
}

// ---------------------------------------------------------------- notes

#[test]
fn unfinished_inputs_are_n001() {
    let r = check("endless", "fn f(n: Int) {\n  while n > 3 {\n  }\n}\nfn g() {\n  while true {\n  }\n}\n");
    assert_has(&r, 0, &[
        "note N001: 20 of ",
        " inputs did not finish in 100000 steps; after the first 10, only small numbers were tried, and 10 more did not finish, so no more were tried; the loop probably never ends\n",
        "note N001: the run did not finish in 100000 steps\n",
        "no errors",
    ]);
    assert_eq!(count(&r, "note"), 2, "{}", r.out);
    // A run without parameters can be a long `main`, so nothing is said about its end.
    assert_eq!(r.out.matches("never ends").count(), 1, "{}", r.out);
    // Small inputs finish here.
    let r = check("endless-large", "fn f(n: Int) {\n  while n > 1000 {\n  }\n}\n");
    assert_has(&r, 0, &["note N001: "]);
    assert!(!r.out.contains("never ends"), "{}", r.out);
}

const DRAW: &str = "\
enum Mode {
  Off,
  Slow,
  Fast,
}

fn draw(mode: Mode, count: Int, gap: Int) -> Int
  requires count >= 0
{
  var s = 0;
  var i = 0;
  while i < count {
    s = s + i % 7;
    i = i + 1;
  }
  return match mode {
    Mode.Off => s,
    Mode.Slow => s / 2,
    Mode.Fast => s / gap,
  };
}
";

/// The seeds from 0 to 49 that find no error. In parallel, because each one takes
/// about 0.2 seconds in a debug build.
fn seeds_without_an_error(text: &str) -> Vec<u64> {
    let p = program(text);
    let found = |seed: &u64| {
        let opts = CheckOptions { file: "t.vet".to_string(), seed: *seed, only: None, replay: None, examples_only: false, jobs: 1 };
        verify(&p, &opts).expect("the options are right").reports.iter().any(|r| r.severity == Severity::Error)
    };
    let found = &found;
    std::thread::scope(|scope| {
        let parts: Vec<_> = (0..5u64).map(|part| scope.spawn(move || (part * 10..part * 10 + 10).filter(|s| !found(s)).collect::<Vec<_>>())).collect();
        parts.into_iter().flat_map(|part| part.join().expect("no panic")).collect()
    })
}

#[test]
fn unfinished_inputs_do_not_hide_an_easy_bug() {
    assert_eq!(seeds_without_an_error(DRAW), Vec::<u64>::new());
    let r = check("draw", &DRAW.replace("s / gap", "s"));
    assert_has(&r, 0, &["note N001: 10 of ", " inputs did not finish in 100000 steps; after the first 10, ", " inputs had small numbers only\n"]);
}

#[test]
fn slow_inputs_leave_work_for_small_ones() {
    // No input is unfinished: a large `count` needs about 90,000 steps.
    let slow = DRAW.replace("while i < count {", "while i < count && i < 11000 {");
    assert_eq!(seeds_without_an_error(&slow), Vec::<u64>::new());
    let r = check("slow-draw", &slow.replace("s / gap", "s"));
    assert_has(&r, 0, &["note N003: only ", " of 250 inputs were tried with numbers of any size, because each run takes many steps; ", " more had small numbers only\n"]);
    assert!(!r.out.contains("N001"), "{}", r.out);
}

/// With `from == to`, the second assignment uses the old balance and creates money.
/// Nothing in the source names the case, so only equal arguments show it.
const TRANSFER: &str = "\
struct Bank {
  cents: [Int; 8],
}

error TransferError {
  BadBank,
  NoAccount,
  BadAmount,
  TooLittle,
}

fn is_valid(bank: Bank) -> Bool {
  for i in 0..len(bank.cents) {
    if bank.cents[i] < 0 || bank.cents[i] > 1000000000000 {
      return false;
    }
  }
  return true;
}

fn has_account(bank: Bank, id: Int) -> Bool {
  return id >= 0 && id < len(bank.cents);
}

fn total(bank: Bank) -> Int
  requires is_valid(bank)
{
  var sum = 0;
  for i in 0..len(bank.cents) {
    sum = sum + bank.cents[i];
  }
  return sum;
}

fn transfer(bank: Bank, from: Int, to: Int, cents: Int) -> Bank
  errors TransferError
  ensures total(result) == total(bank)
{
  if !is_valid(bank) {
    fail TransferError.BadBank;
  }
  if !has_account(bank, from) || !has_account(bank, to) {
    fail TransferError.NoAccount;
  }
  if cents <= 0 {
    fail TransferError.BadAmount;
  }
  if bank.cents[from] < cents {
    fail TransferError.TooLittle;
  }
  let left = bank.cents[from] - cents;
  let right = bank.cents[to] + cents;
  var out = bank;
  out.cents[from] = left;
  out.cents[to] = right;
  return out;
}
";

#[test]
fn a_bug_with_equal_parameters_is_found() {
    // Before the generator repeated numbers, 47 of these 50 seeds missed it.
    let missed = seeds_without_an_error(TRANSFER);
    assert!(missed.len() <= 5, "missed with {} of 50 seeds: {missed:?}", missed.len());
    // Large ids, which small numbers and literals never make equal.
    let ids = "fn f(from: Int, to: Int, cents: Int) -> Int\n  requires from >= 100000 && from <= 999999 && to >= 100000 && to <= 999999\n{\n  return cents / (from - to);\n}\n";
    assert_eq!(seeds_without_an_error(ids), Vec::<u64>::new());
    let fixed = TRANSFER.replace("  if cents <= 0 {", "  if from == to {\n    return bank;\n  }\n  if cents <= 0 {");
    assert_eq!(seeds_without_an_error(&fixed).len(), 50);
}

#[test]
fn a_bug_with_different_parameters_is_still_found() {
    // `requires` refuses most inputs with different numbers and few with equal ones,
    // so equal numbers in all rounds would leave almost no input for this bug.
    let text = "fn f(a: Int, b: Int, c: Int, d: Int) -> Int\n  requires a >= 0 && a < 4 && b >= 0 && b < 4 && c >= 0 && c < 4 && d >= 0 && d < 4\n{\n  if a != b && a != c && a != d && b != c && b != d && c != d {\n    let zero = 0;\n    return 1 / zero;\n  }\n  return 0;\n}\n";
    let missed = seeds_without_an_error(text);
    assert!(missed.len() <= 5, "missed with {} of 50 seeds: {missed:?}", missed.len());
}

/// Tokens in bug reports and notes outlive a change of the generator.
#[test]
fn a_token_of_an_older_version_still_works() {
    let r = check_with("old-token", "fn shelf_count(shelves: [Int; 4], place: Int) -> Int {\n  return shelves[place];\n}\n", &["t.shelf_count", "--replay", "r1_52c30004084548"]);
    assert_has(&r, 1, &["error R003", "  value     place = 4\n", "--replay r1_52c30004084548\n"]);
}

#[test]
fn an_endless_loop_ends_quickly() {
    let start = std::time::Instant::now();
    let r = check("endless-all", "fn f(n: Int) -> Int {\n  while true {\n  }\n  return n;\n}\n");
    assert_has(&r, 0, &["note N001: 20 of 20 inputs did not finish"]);
    // 20 runs take well below a second. The margin is for a busy computer.
    assert!(start.elapsed().as_secs() < 5, "{:?}", start.elapsed());
}

#[test]
fn mostly_skipped_is_n002() {
    let text = "fn f(a: Int, b: Int, c: Int) -> Int\n  requires a == b * 7919 + c * 104729 && a > 1000000 && b > c\n{\n  return a;\n}\n";
    let r = check("skipped", text);
    assert_has(&r, 0, &["note N002: only ", " generated inputs satisfy the `requires` of `f`, so it is not tested well\n", "  at        t.f, line 1: f\n"]);
    let r = check("never", "fn f(a: Int)\n  requires a > 5 && a < 5\n{\n}\n");
    assert_has(&r, 0, &["note N002: none of "]);
}

#[test]
fn ordinary_contracts_do_not_skip_most_inputs() {
    let text = "\
struct Range {
  low: Int,
  high: Int,
}

fn is_sorted(items: [Int; 8]) -> Bool {
  for i in 1..len(items) {
    if items[i - 1] > items[i] {
      return false;
    }
  }
  return true;
}

fn a(range: Range, n: Int)
  requires range.low >= 0 && range.low <= range.high
  requires n >= range.low && n < range.high
{
}

fn b(year: Int, month: Int)
  requires year >= 1583 && year <= 9999
  requires month >= 1 && month <= 12
{
}

fn c(items: [Int; 8], n: Int)
  requires is_sorted(items)
{
}
";
    let r = check("contracts", text);
    assert_has(&r, 0, &["checked 4 functions with ", ": no problems\n"]);
    assert_eq!(r.out.lines().count(), 1, "{}", r.out);
}

#[test]
fn slow_functions_get_fewer_inputs() {
    let slow = "fn f(n: Int) -> Int {\n  var sum = 0;\n  for i in 0..20000 {\n    sum = sum + i % 3;\n  }\n  return sum;\n}\n";
    let r = check("slow", slow);
    assert_has(&r, 0, &["note N003: only ", " of 250 inputs were tried with numbers of any size, because each run takes many steps; "]);
    let large = "fn f(items: [Int; 100000], i: Int) -> Int {\n  return items[i];\n}\n";
    let start = std::time::Instant::now();
    let r = check("large", large);
    assert_has(&r, 1, &["error R003"]);
    let r2 = check("large-ok", &large.replace("items[i]", "items[0]"));
    assert_has(&r2, 0, &["note N003: only ", " of 250 inputs were tried with numbers of any size, because the parameters are large; "]);
    // Minutes without the limit. The margin is for a busy computer.
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
}

// ---------------------------------------------------------------- seeds and replay

const TWO_BUGS: &str = "\
enum Kind {
  Plain,
  Sized { size: Int, scale: Float },
}

fn f(kind: Kind, on: Bool, items: [Int; 5]) -> Int {
  return match kind {
    Kind.Plain => items[0],
    Kind.Sized { size } => 100 / (size - 40),
  };
}

fn add(a: Int, b: Int) -> Int {
  return a + b;
}
";

#[test]
fn same_seed_same_output() {
    let first = check("seed-1", TWO_BUGS);
    assert_eq!(first.code, 1);
    for _ in 0..3 {
        assert_eq!(check("seed-1", TWO_BUGS).out, first.out);
    }
    let seeded = |n: &str| check_with("seed-2", TWO_BUGS, &["t.vet", "--seed", n]).out;
    assert_eq!(seeded("7"), seeded("7"));
    // One function gets the same inputs alone and with the others.
    let alone = check_with("seed-3", TWO_BUGS, &["t.f"]);
    assert!(first.out.starts_with(&alone.out), "{}\n---\n{}", first.out, alone.out);
}

#[test]
fn replay_repeats_bug() {
    let programs = [
        ("two", TWO_BUGS),
        ("plain", "fn f(n: Int) -> Int {\n  return 1 / n;\n}\n"),
        ("no-parameters", "fn f() -> Int {\n  let a = [1, 2];\n  return a[2];\n}\n"),
    ];
    for (name, text) in programs {
        let dir = folder(&format!("replay-{name}"), text);
        let first = vet(&dir, &["check", "t.vet"]);
        let args = replay_args(&first.out);
        let again = vet(&dir, &args.iter().map(String::as_str).collect::<Vec<_>>());
        assert_eq!(again.code, 1, "{}{}", again.out, again.err);
        let report = first.out.split("\n\n").next().expect("a report").trim_end();
        assert_eq!(again.out.trim_end(), report);
        std::fs::remove_dir_all(&dir).expect("removable");
    }
}

#[test]
fn replay_of_a_warning_and_from_another_folder() {
    let dir = folder("replay-folder", "fn add(a: Int, b: Int) -> Int {\n  return a + b;\n}\n");
    std::fs::create_dir_all(dir.join("my programs")).expect("a folder");
    std::fs::rename(dir.join("t.vet"), dir.join("my programs/a.b.vet")).expect("moved");
    let first = vet(&dir, &["check", "my programs/a.b.vet"]);
    assert_has(&first, 0, &["  at        my programs/a.b.add, line 2: a + b\n", "  replay    vet check 'my programs/a.b.add' --replay r1_"]);
    let token = first.out.split("--replay ").nth(1).and_then(|t| t.lines().next()).expect("a token");
    let again = vet(&dir, &["check", "my programs/a.b.add", "--replay", token]);
    assert_has(&again, 0, &["warning R001"]);
    assert_eq!(first.out.split("\n\n").next().map(str::trim_end), Some(again.out.trim_end()));
    std::fs::remove_dir_all(&dir).expect("removable");
}

/// Ruling P26: a token of many thousand characters helps nobody.
#[test]
fn a_long_token_becomes_a_seed() {
    let text = "\
fn all_positive(items: [Int; 300]) -> Bool {
  for i in 0..len(items) {
    if items[i] <= 0 {
      return false;
    }
  }
  return true;
}

fn first(items: [Int; 300], n: Int) -> Int
  requires all_positive(items)
{
  return items[0] / n;
}
";
    let dir = folder("long-token", text);
    for (args, seed) in [(vec!["check", "t.vet"], "0"), (vec!["check", "t.vet", "--seed", "7"], "7")] {
        let first = vet(&dir, &args);
        let line = format!("  replay    vet check t.first --seed {seed}\n");
        assert_has(&first, 1, &["error R002", &line]);
        assert!(first.out.lines().all(|l| l.len() < 300), "{}", first.out);
        let again = replay_args(&first.out);
        let again = vet(&dir, &again.iter().map(String::as_str).collect::<Vec<_>>());
        assert_has(&again, 1, &[first.out.split("\n\n").next().expect("a report").trim_end()]);
    }
    std::fs::remove_dir_all(&dir).expect("removable");
    // Below the limit, the token stays.
    let r = check("short-token", &text.replace("300", "8"));
    assert_has(&r, 1, &["--replay r1_"]);
}

#[test]
fn replay_says_when_the_bug_is_gone() {
    let text = "fn f(n: Int) -> Int {\n  return 1 / n;\n}\n";
    let args = replay_args(&check("gone-1", text).out);
    let args: Vec<&str> = args[1..].iter().map(String::as_str).collect();
    let r = check_with("gone-2", &text.replace("1 / n", "n"), &args);
    assert_has(&r, 0, &["the bug is gone: `f` ends normally with n = 0\n"]);
    let r = check_with("gone-3", &text.replace(" {\n", "\n  requires n != 0\n{\n"), &args);
    assert_has(&r, 0, &["the bug is gone: the `requires` of `f` refuses n = 0\n"]);
    // Not finished is neither the bug nor its end.
    let r = check_with("gone-4", &text.replace("return 1 / n;", "while true {\n  }\n  return n;"), &args);
    assert_has(&r, 0, &["note N001: the run did not finish in 100000 steps\n", "  value     n = 0\n"]);
    assert!(!r.out.contains("gone"), "{}", r.out);
}

#[test]
fn replay_refuses_changed_signature() {
    let text = "struct S {\n  a: Int,\n}\nfn f(s: S) -> Int {\n  return 1 / s.a;\n}\n";
    let args = replay_args(&check("signature-1", text).out);
    let args: Vec<&str> = args[1..].iter().map(String::as_str).collect();
    let changes = [text.replace("s: S", "s: S, b: Int"), text.replace("a: Int,", "a: Int,\n  b: Int,"), text.replace("a: Int,", "a: Int,\n  b: [Bool; 3],")];
    for changed in changes {
        let r = check_with("signature-2", &changed, &args);
        assert_eq!((r.code, r.out.as_str()), (2, ""), "{}", r.err);
        assert!(r.err.contains("the parameters of `f` changed after this token was made"), "{}", r.err);
    }
}

#[test]
fn replay_refuses_bad_tokens() {
    let text = "fn f(a: Int, b: Float, c: [Int; 1000]) -> Int {\n  if a > 70 && b > 1.0 && c[7] > 5 {\n    return 1 / (a - a);\n  }\n  return 0;\n}\n";
    let out = check("bad-1", text).out;
    let token = out.split("--replay ").nth(1).and_then(|t| t.lines().next()).expect("a token").to_string();
    let refused = |t: &str| {
        let r = check_with("bad-2", text, &["t.f", "--replay", t]);
        assert_eq!((r.code, r.out.as_str()), (2, ""), "{t}: {}", r.err);
        assert!(r.err.starts_with("vet: cannot use this replay token: "), "{t}: {}", r.err);
    };
    for n in 0..token.len() {
        refused(&token[..n]);
    }
    for t in [format!("{token}00"), format!("{token}zz"), token.replace("r1_", "r2_"), "r1_é".to_string(), "r1_ffffffffffffffffffffff".to_string()] {
        refused(&t);
    }
    // The same number in capital letters is the same token.
    assert_eq!(check_with("bad-3", text, &["t.f", "--replay", &format!("r1_{}", token[3..].to_uppercase())]).code, 1);
}

#[test]
fn token_round_trip() {
    let text = "\
struct P {
  x: Int,
  on: Bool,
}
enum E {
  A,
  B { p: P, f: Float },
  C { n: Int },
}
fn f(n: Int, x: Float, on: Bool, items: [Int; 20], e: [E; 4], p: P) {
}
fn none() {
}
";
    let p = program(text);
    let zeros = Value::Array(vec![int(0); 20]);
    let point = |n, on| Value::Struct(vec![int(n), Value::Bool(on, NOWHERE)]);
    let a = || Value::Enum { variant: 0, fields: vec![] };
    let b = |n, f| Value::Enum { variant: 1, fields: vec![point(n, true), float(f)] };
    let c = |n| Value::Enum { variant: 2, fields: vec![int(n)] };
    let mut all = vec![vec![int(0), float(0.0), Value::Bool(false, NOWHERE), zeros.clone(), Value::Array(vec![a(), a(), a(), a()]), point(0, false)]];
    for n in [1, -1, 63, 64, -64, -65, 300, i64::MAX, i64::MIN, 1 << 32] {
        for f in [1.5, -0.0, f64::NAN, f64::INFINITY, f64::MIN_POSITIVE] {
            let mut items = vec![int(0); 20];
            items[7] = int(n);
            all.push(vec![int(n), float(f), Value::Bool(true, NOWHERE), Value::Array(items), Value::Array(vec![a(), b(n, f), c(0), b(0, 0.0)]), point(0, n > 0)]);
        }
    }
    let mut rng = Rng::new(1);
    for i in 0..200 {
        let range = if i % 2 == 0 { Range::Small } else { Range::Full };
        all.push(p.funcs[0].params.iter().map(|l| draw(&p, l.ty, range, &mut rng)).collect());
    }
    for args in all {
        let token = encode(&p, 0, &args);
        assert!(token.starts_with("r1_"), "{token}");
        assert_eq!(shown(&decode(&p, 0, &token).unwrap_or_else(|e| panic!("{e}: {token}"))), shown(&args));
    }
    assert_eq!(decode(&p, 1, &encode(&p, 1, &[])).map(|v| v.len()), Ok(0));
    // Zeros at the end take no space.
    let args = |n| vec![int(n), float(0.0), Value::Bool(false, NOWHERE), zeros.clone(), Value::Array(vec![a(), a(), a(), a()]), point(0, false)];
    assert_eq!(encode(&p, 0, &args(5)).len(), encode(&p, 0, &args(0)).len() + 2);
}

// ---------------------------------------------------------------- inputs

#[test]
fn small_inputs_stay_inside_32_bits() {
    let p = program("fn f(n: Int) -> Int {\n  return n - 9223372036854775807 + 2147483647 + 5000;\n}\n");
    let mut rng = Rng::new(3);
    let mut draws = |range| (0..4000).map(|_| if let Value::Int(n, _) = draw(&p, 0, range, &mut rng) { n } else { panic!("an Int") }).collect::<Vec<i64>>();
    let small = draws(Range::Small);
    assert!(small.iter().all(|n| i32::try_from(*n).is_ok()));
    let near_zero = small.iter().filter(|n| (-10..=10).contains(*n)).count();
    assert!((1900..2300).contains(&near_zero), "{near_zero}");
    assert!(small.contains(&5000) && small.contains(&2147483647) && small.iter().any(|n| *n < -1_000_000_000));
    let full = draws(Range::Full);
    for n in [i64::MIN, i64::MAX, i64::MIN + 1, i64::MAX - 1] {
        assert!(full.contains(&n), "{n}");
    }
}

#[test]
fn shrink_is_limited_and_finds_the_smallest() {
    let p = program("enum E {\n  A,\n  B { n: Int },\n  C { n: Int },\n}\nfn f(items: [Int; 50000], e: E, n: Int) {\n}\n");
    let mut items = vec![int(77); 50000];
    items[31234] = int(-900_000);
    let args = vec![Value::Array(items), Value::Enum { variant: 2, fields: vec![int(12)] }, int(i64::MIN)];
    let get = |a: &[Value]| {
        let (Value::Array(items), Value::Enum { variant, fields }, Value::Int(n, _)) = (&a[0], &a[1], &a[2]) else { panic!("types changed") };
        let int = |v: &Value| if let Value::Int(n, _) = v { *n } else { panic!("an Int") };
        (int(&items[31234]), *variant, fields.first().map(int), *n, items.iter().filter(|v| int(v) != 0).count())
    };
    let mut attempts = 0;
    let small = shrink(&p, 0, args, &mut |a| {
        attempts += 1;
        let (item, variant, _, n, _) = get(a);
        item < -1000 && variant > 0 && n < -5_000_000_000
    });
    assert_eq!(get(&small), (-1001, 1, Some(0), -5_000_000_001, 1));
    assert!(attempts <= 500, "{attempts}");
}

// ---------------------------------------------------------------- command line

#[test]
fn check_accepts_json() {
    let r = check_with("json", TWO_BUGS, &["t.vet", "--json"]);
    assert_eq!((r.code, r.err.as_str()), (1, ""));
    // The division, and one overflow warning in each function.
    assert_eq!(r.out.lines().count(), 3, "{}", r.out);
    for line in r.out.lines() {
        assert!(line.starts_with("{\"code\":\"R00") && line.ends_with('}'), "{line}");
        assert!(line.contains("\"replay\":\"vet check t."), "{line}");
    }
    let r = check_with("json-clean", "fn f() {\n}\n", &["--json", "t.vet"]);
    assert_eq!((r.code, r.out.as_str(), r.err.as_str()), (0, "", ""));
    let r = check_with("json-compile", "fn f() {\n  g();\n}\n", &["t.vet", "--json"]);
    assert!(r.code == 1 && r.out.starts_with("{\"code\":\"C002\"") && r.out.lines().count() == 1, "{}", r.out);
}

#[test]
fn compile_errors_come_alone() {
    let r = check("compile", "fn f(n: Int) -> Int {\n  return 1 / n;\n}\nfn g() {\n  h();\n}\n");
    assert_has(&r, 1, &["error C002"]);
    assert!(!r.out.contains("R002"), "{}", r.out);
    let r = check("syntax", "fn f( {\n");
    assert_has(&r, 1, &["error C001"]);
}

#[test]
fn each_command_has_help() {
    let dir = folder("help", "fn f() {\n}\n");
    let full = vet(&dir, &["--help"]);
    assert!(full.out.starts_with("usage: vet check FILE"), "{}", full.out);
    for args in [
        &["-h"][..],
        &["help"],
        &["check", "--help"],
        &["check", "-h"],
        &["run", "--help"],
        &["build", "--help"],
        &["fmt", "--help"],
        &["check", "t.vet", "--help"],
        // Help changes no file, also after options.
        &["fmt", "t.vet", "--help"],
        &["build", "t.vet", "-o", "out", "-h"],
    ] {
        let r = vet(&dir, args);
        assert_eq!((r.code, r.out.as_str(), r.err.as_str()), (0, full.out.as_str(), ""), "{args:?}");
    }
    assert_eq!(std::fs::read_dir(&dir).expect("readable").count(), 1);
    std::fs::remove_dir_all(&dir).expect("removable");
}

#[test]
#[cfg(unix)]
fn an_argument_that_is_not_utf8_is_wrong_usage() {
    use std::os::unix::ffi::OsStrExt;
    let bad = std::ffi::OsStr::from_bytes(b"\xff.vet");
    for command in ["check", "run", "build", "fmt"] {
        let o = Command::new(env!("CARGO_BIN_EXE_vet")).arg(command).arg(bad).output().expect("vet runs");
        let err = String::from_utf8(o.stderr).expect("UTF-8");
        assert_eq!((o.status.code(), o.stdout.len()), (Some(2), 0), "{err}");
        assert!(err.starts_with("vet: an argument is not UTF-8 text: \u{fffd}.vet\nusage: vet check"), "{err}");
    }
}

/// The second agent benchmark compares this mode with the normal one, so nothing may
/// run except the examples: also not `main`, which has no parameters to generate.
#[test]
fn examples_only_runs_no_generated_inputs() {
    let text = "fn f(n: Int) -> Int\n  example f(5) == 2\n{\n  return 10 / n;\n}\nfn main() {\n  let x = f(0);\n}\n";
    let only = |name: &str, text: &str, target: &str| check_with(name, text, &[target, "--examples-only"]);
    assert_has(&check("examples-all", text), 1, &["error R002"]);
    assert_has(&only("examples-only", text,"t.vet"), 0, &["checked 2 functions with 1 example and no generated inputs: no problems\n"]);
    assert_has(&only("examples-main", text,"t.main"), 0, &["checked 1 function with 0 examples and no generated inputs: no problems\n"]);
    let r = only("examples-wrong", &text.replace("== 2", "== 3"), "t.vet");
    assert_has(&r, 1, &["error R014"]);
    assert_eq!(count(&r, "error"), 1, "{}", r.out);
    assert_has(&only("examples-compile", &text.replace("10 / n", "true"), "t.vet"), 1, &["error C003"]);
}

// ---------------------------------------------------------------- jobs

/// Functions with each kind of result. All copies call `share`, also in examples, so
/// many runs reach the same bug and only one report of it may stay. `endless` is slow
/// and comes first, so with several jobs its result arrives late.
fn many_functions() -> String {
    let mut text = "fn endless(n: Int) -> Int {\n  var x = n;\n  while x != 7 {\n    x = x + 0;\n  }\n  return x;\n}\n\
        fn share(total: Int, count: Int) -> Int {\n  return total / count;\n}\n"
        .to_string();
    for i in 0..3 {
        text.push_str(&format!(
            "fn error_{i}(a: Int, b: Int) -> Int\n  example error_{i}(6, 0) == 6\n  example error_{i}(5, 0) == 5\n{{\n  return share(a, b) + 10 / (a - {i});\n}}\n\
             fn warning_{i}(a: Int) -> Int {{\n  return a + {i};\n}}\n\
             fn note_{i}(a: Int, b: Int) -> Int\n  requires a == b * 1000 + 77{i}\n  requires b > 5000\n{{\n  return a;\n}}\n\
             fn fine_{i}(a: Int) -> Bool\n  example fine_{i}({i})\n{{\n  return a == {i};\n}}\n"
        ));
    }
    text
}

#[test]
fn jobs_do_not_change_the_output() {
    let text = many_functions();
    let dir = folder("jobs", &text);
    for extra in [&[][..], &["--json"], &["--examples-only"]] {
        let run = |jobs: &[&str]| {
            let r = vet(&dir, &[&["check", "t.vet"], extra, jobs].concat());
            (r.code, r.out, r.err)
        };
        let one = run(&["--jobs", "1"]);
        assert!(one.0 == 1 && one.2.is_empty(), "{one:?}");
        if extra.is_empty() {
            for kind in ["error R002", "warning R001", "note N001", "note N002"] {
                assert!(one.1.contains(kind), "no {kind} in:\n{}", one.1);
            }
            assert_eq!(one.1.matches("division by zero: total / count").count(), 1, "{}", one.1);
        }
        for jobs in [&["--jobs", "2"][..], &["--jobs", "100"], &[]] {
            assert_eq!(run(jobs), one, "{extra:?} {jobs:?}");
        }
    }
    std::fs::remove_dir_all(&dir).expect("removable");
}

/// A process that ends together with the value, also when a test fails.
struct Running(std::process::Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// How many threads a process has now, as the system sees it.
fn threads(run: &Running) -> usize {
    let id = run.0.id().to_string();
    if cfg!(target_os = "linux") {
        return std::fs::read_dir(format!("/proc/{id}/task")).map_or(0, |tasks| tasks.count());
    }
    let o = Command::new("ps").args(["-M", &id]).output().expect("ps runs");
    // The first line has the names of the columns.
    String::from_utf8_lossy(&o.stdout).lines().count().saturating_sub(1)
}

/// Equal output does not show that several threads work, so this test counts them. It
/// measures no time: each function has so many open additions below each call that all
/// of them together take over a minute in a debug build, and the test looks until
/// every run has its threads. If the test itself is killed, the runs end alone.
#[test]
#[cfg(any(target_os = "macos", target_os = "linux"))]
fn jobs_are_threads() {
    let text: String = (0..8).map(|i| format!("fn f{i}(n: Int) -> Int {{\n  return f{i}(n){};\n}}\n", " + 1".repeat(90))).collect();
    let dir = folder("threads", &text);
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    // The first thread of the process only waits for the one with the big stack.
    let runs: Vec<(Running, usize)> = [(&["--jobs", "1"][..], 1), (&["--jobs", "4"], 4), (&[], cores.min(8))]
        .into_iter()
        .map(|(jobs, workers)| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_vet"));
            command.args(["check", "t.vet"]).args(jobs).current_dir(&dir).env("VET_CACHE", "").stdout(std::process::Stdio::null());
            (Running(command.spawn().expect("vet runs")), workers + 1)
        })
        .collect();
    let start = std::time::Instant::now();
    loop {
        let now: Vec<(usize, usize)> = runs.iter().map(|(run, wanted)| (threads(run), *wanted)).collect();
        assert!(now.iter().all(|(n, wanted)| n <= wanted), "too many threads (found, wanted): {now:?}");
        if now.iter().all(|(n, wanted)| n == wanted) {
            break;
        }
        assert!(start.elapsed().as_secs() < 30, "too few threads (found, wanted): {now:?}");
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    drop(runs);
    std::fs::remove_dir_all(&dir).expect("removable");
}

/// The extra threads have a much smaller stack than the first one. The function is as
/// deep as the parser allows, in its type and in its expression, and has a bug, so
/// also the code that shrinks the input and writes the advice sees the whole depth.
#[test]
fn the_deepest_functions_fit_in_every_thread() {
    let mut text = "struct S0 {\n  n: Int,\n}\n".to_string();
    for i in 1..195 {
        text.push_str(&format!("struct S{i} {{\n  s: S{},\n}}\n", i - 1));
    }
    let fields = |n: usize| ".s".repeat(n) + ".n";
    for i in 0..8 {
        text.push_str(&format!("fn f{i}(s: S194, t: S150) -> Int {{\n  return 7 / t{}{};\n}}\n", fields(150), " + 0".repeat(40)));
        text.push_str(&format!("fn g{i}(a: Int, s: S194) -> Int {{\n  return 7 / ({}a{});\n}}\n", "-(".repeat(90), ")".repeat(90)));
        text.push_str(&format!("fn h{i}(a: Int, s: S194) -> Int {{\n  return 7 / (a{});\n}}\n", " + 0".repeat(190)));
    }
    let run = |jobs| check_with("deep", &text, &["t.vet", "--jobs", jobs]);
    let one = run("1");
    assert_eq!((one.code, count(&one, "error R002")), (1, 24), "{}{}", one.out, one.err);
    assert_eq!(run("8").out, one.out);
}

#[test]
fn wrong_usage_is_exit_2() {
    let text = "fn f(n: Int) {\n}\nfn vet(n: Int) -> Int {\n  return 1 / n;\n}\n";
    let cases: [(&[&str], &str); 16] = [
        (&["t.vet", "--jobs"], "--jobs needs a number from 1"),
        (&["t.vet", "--jobs", "0"], "--jobs needs a number from 1"),
        (&["t.vet", "--jobs", "-1"], "--jobs needs a number from 1"),
        (&["t.vet", "--jobs", "all"], "--jobs needs a number from 1"),
        (&["t.f", "--examples-only", "--replay", "r1_00000000"], "--examples-only runs no replay token"),
        (&[], "check needs one FILE or FILE.FUNCTION"),
        (&["t.vet", "t.vet"], "check needs one FILE or FILE.FUNCTION"),
        (&["t"], "`t` is not a .vet file"),
        (&["none.vet"], "cannot read none.vet"),
        (&["none.f"], "cannot read none.vet"),
        (&["t.nothing"], "t.vet has no function `nothing`"),
        (&["t.vet", "--seed"], "--seed needs a number"),
        (&["t.vet", "--seed", "x"], "--seed needs a number"),
        (&["t.f", "--replay"], "--replay needs a token"),
        (&["t.vet", "--replay", "r1_00000000"], "--replay needs a function"),
        (&["t.f", "--fast"], "unknown option `--fast`"),
    ];
    for (args, message) in cases {
        let r = check_with("usage", text, args);
        assert_eq!((r.code, r.out.as_str()), (2, ""), "{args:?} {}", r.err);
        assert!(r.err.contains(message), "{args:?}: {}", r.err);
    }
    // A function named `vet` looks like the end of a file name.
    let r = check_with("usage-vet", text, &["t.vet.vet"]);
    assert_has(&r, 1, &["  replay    vet check t.vet.vet --replay r1_"]);
    assert_has(&check_with("usage-full", text, &["t.vet.f"]), 0, &["checked 1 function with 250 inputs: no problems\n"]);
}

/// The experiment of ruling P27 changes one number inside a struct. It once changed
/// every later field too, so a `Bool` became an `Int` and the interpreter panicked.
#[test]
fn the_experiment_changes_only_one_field() {
    let text = "struct S {\n  n: Int,\n  on: Bool,\n}\nfn f(s: S) -> Int\n  requires s.n >= 0\n{\n  if s.on {\n    return 10 / s.n;\n  }\n  return 0;\n}\n";
    let r = check("one-field", text);
    assert_has(&r, 1, &["error R002", "  value     s = S { n: 0, on: true }\n", "`requires` on line 6 allows `s.n = 0`"]);
}

/// A program without a new form keeps its inputs, reports and replay tokens, byte for
/// byte. `tests/data/bugs.txt` is from the compiler before `Option` existed, and one number
/// in it changed when the inputs stopped to use the literals of the whole program. Write it
/// again only for a change that is meant to change these reports:
/// `VET_SAVE=1 cargo test --test check same_output`.
#[test]
fn same_output_as_before() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let (bugs, file) = (root.join("programs/bugs"), root.join("tests/data/bugs.txt"));
    let mut names: Vec<String> = std::fs::read_dir(&bugs)
        .expect("programs/bugs exists")
        .map(|e| e.expect("an entry").file_name().into_string().expect("UTF-8"))
        .filter(|n| n.ends_with(".vet"))
        .collect();
    names.sort();
    let mut now = String::new();
    for name in &names {
        let r = vet(&bugs, &["check", name]);
        assert_eq!(r.err, "", "{name}");
        now += &format!("== {name}: exit code {}\n{}", r.code, r.out);
    }
    if std::env::var_os("VET_SAVE").is_some() {
        std::fs::create_dir_all(root.join("tests/data")).expect("writable");
        std::fs::write(&file, &now).expect("writable");
    }
    let before = std::fs::read_to_string(&file).expect("the saved output exists");
    // Programs that came later have no saved output. Those that are saved must be there.
    let parts = |text: &str| text.split("== ").skip(1).map(String::from).collect::<Vec<_>>();
    let (before, now) = (parts(&before), parts(&now));
    assert!(before.len() >= 20, "found only {} saved programs", before.len());
    for old in before {
        let name = old.split(':').next().expect("a name");
        let new = now.iter().find(|n| n.starts_with(&format!("{name}:"))).unwrap_or_else(|| panic!("{name} is gone"));
        assert_eq!(*new, old);
    }
}

/// The fix of a bug with a list, and the program after the fix, which has no error. The
/// functions have `edit xs: List<Int>` and `i: Int` if the row does not begin with `pub`.
#[test]
fn a_fix_for_a_list_works() {
    let tools = "fn head(edit xs: List<Int>) -> Int\n  requires len(xs) > 0\n{\n  return xs[0];\n}\n";
    let whole = |text: &str| {
        let text = if text.starts_with("pub ") { text.to_string() } else { format!("pub fn f(edit xs: List<Int>, i: Int) -> Int {{\n  {text}\n}}\n") };
        let text = if text.contains("head(") { text + tools } else { text };
        if text.contains("zero(") { text + "fn zero(edit items: [Int]) {\n  for i in 0..len(items) {\n    items[i] = 0;\n  }\n}\n" } else { text }
    };
    let mut wrong_rows = vec![];
    for (n, (wrong, code, fix, right)) in [
        ("pub fn f(read xs: List<Int>, i: Int) -> Int {\n  return xs[i];\n}\n", "R003", "add `requires i >= 0 && i < len(xs)` to `f`, or check it before this access", "pub fn f(read xs: List<Int>, i: Int) -> Int\n  requires i >= 0 && i < len(xs)\n{\n  return xs[i];\n}\n"),
        ("pub fn f(read xs: List<Text>) -> Int {\n  return len(xs[0]);\n}\n", "R003", "add `requires 0 < len(xs)` to `f`, or check it before this access", "pub fn f(read xs: List<Text>) -> Int\n  requires 0 < len(xs)\n{\n  return len(xs[0]);\n}\n"),
        ("return xs[i];", "R003", "check `i >= 0 && i < len(xs)` before this access", "if i >= 0 && i < len(xs) { return xs[i]; } return 0;"),
        ("xs[i] = 5; return 0;", "R003", "check `i >= 0 && i < len(xs)` before this access", "if i >= 0 && i < len(xs) { xs[i] = 5; } return 0;"),
        ("insert(edit xs, i, 5); return 0;", "R003", "check `0 <= i && i <= len(xs)` before this access", "if 0 <= i && i <= len(xs) { insert(edit xs, i, 5); } return 0;"),
        ("return remove(edit xs, i);", "R003", "check `i >= 0 && i < len(xs)` before this access", "if i >= 0 && i < len(xs) { return remove(edit xs, i); } return 0;"),
        ("return xs[len(xs) - 1];", "R003", "check `len(xs) - 1 >= 0` before this access", "if len(xs) - 1 >= 0 { return xs[len(xs) - 1]; } return 0;"),
        ("var ys = list [1]; pop(edit ys); return ys[0];", "R003", "check `0 < len(ys)` before this access", "var ys = list [1]; pop(edit ys); if 0 < len(ys) { return ys[0]; } return 0;"),
        ("return list [i, 2][i];", "R003", "store `list [i, 2]` in a `let` first, then check the length of that list", "let ys = list [i, 2]; if i >= 0 && i < len(ys) { return ys[i]; } return 0;"),
        ("pub fn f(i: Int) -> Int {\n  return list [5, 2][i];\n}\n", "R003", "add `requires i >= 0 && i < len(list [5, 2])` to `f`, or check it before this access", "pub fn f(i: Int) -> Int\n  requires i >= 0 && i < len(list [5, 2])\n{\n  return list [5, 2][i];\n}\n"),
        ("return head(edit xs);", "R012", "check `len(xs) > 0` before the call", "if len(xs) > 0 { return head(edit xs); } return 0;"),
        // The index is found once, because it changes a list.
        ("var ys = list [7]; return xs[remove(edit ys, 0)];", "R003", "store `remove(edit ys, 0)` in a `let`, and check that the index is from 0 to `len(xs) - 1`", "var ys = list [7]; let k = remove(edit ys, 0); if k >= 0 && k < len(xs) { return xs[k]; } return 0;"),
        // Parts of lists and arrays.
        ("pub fn f(read xs: List<Int>) -> Int {\n  return len(xs[0..3]);\n}\n", "R003", "add `requires 3 <= len(xs)` to `f`, or check it before this access", "pub fn f(read xs: List<Int>) -> Int\n  requires 3 <= len(xs)\n{\n  return len(xs[0..3]);\n}\n"),
        ("pub fn f(a: [Int; 4], i: Int, j: Int) -> Int {\n  return len(a[i..j]);\n}\n", "R003", "add `requires i >= 0 && i <= j && j <= len(a)` to `f`, or check it before this access", "pub fn f(a: [Int; 4], i: Int, j: Int) -> Int\n  requires i >= 0 && i <= j && j <= len(a)\n{\n  return len(a[i..j]);\n}\n"),
        ("pub fn f(a: [Int; 4]) -> Int {\n  return len(a[0..5]);\n}\n", "R003", "a part ends at `len(a)` or before it", "pub fn f(a: [Int; 4]) -> Int {\n  return len(a[0..len(a)]);\n}\n"),
        ("pub fn f(a: [Int; 3]) -> Int {\n  return len(a[4..len(a)]);\n}\n", "R003", "a part starts at `len(a)` or before it", "pub fn f(a: [Int; 3]) -> Int {\n  return len(a[3..len(a)]);\n}\n"),
        ("pub fn f(a: [Int; 3], n: Int) -> Int {\n  return len(a[4..n]);\n}\n", "R003", "a part starts at `len(a)` or before it", "pub fn f(a: [Int; 3], n: Int) -> Int\n  requires 2 <= n && n <= len(a)\n{\n  return len(a[2..n]);\n}\n"),
        ("pub fn f() -> Int {\n  return len(ar()[0..3]);\n}\nfn ar() -> [Int; 2] {\n  return [1, 2];\n}\n", "R003", "the array has 2 elements, so a part ends at `2` or before it", "pub fn f() -> Int {\n  return len(ar()[0..2]);\n}\nfn ar() -> [Int; 2] {\n  return [1, 2];\n}\n"),
        ("pub fn f() -> Int {\n  return len(ar()[3..3]);\n}\nfn ar() -> [Int; 1] {\n  return [1];\n}\n", "R003", "the array has 1 element, so a part starts at `1` or before it", "pub fn f() -> Int {\n  return len(ar()[1..1]);\n}\nfn ar() -> [Int; 1] {\n  return [1];\n}\n"),
        ("pub fn f(a: [Int; 3], n: Int) -> Int {\n  return len(a[n..3]);\n}\n", "R003", "add `requires n >= 0 && n <= 3` to `f`, or check it before this access", "pub fn f(a: [Int; 3], n: Int) -> Int\n  requires n >= 0 && n <= 3\n{\n  return len(a[n..3]);\n}\n"),
        ("return len([i, 2][0..i]);", "R003", "store `[i, 2]` in a `let` first, then check the length of that array", "let ys = [i, 2]; if i >= 0 && i <= len(ys) { return len(ys[0..i]); } return 0;"),
        ("var n = 0; for x in xs[1..len(xs)] { n = x; } return n;", "R003", "check `1 <= len(xs)` before this access", "var n = 0; if 1 <= len(xs) { for x in xs[1..len(xs)] { n = x; } } return n;"),
        // Parts that a function changes, and `swap`.
        ("zero(edit xs[0..i]); return 0;", "R003", "check `0 <= i && i <= len(xs)` before this access", "if 0 <= i && i <= len(xs) { zero(edit xs[0..i]); } return 0;"),
        ("zero(edit xs[1..len(xs)]); return 0;", "R003", "check `1 <= len(xs)` before this access", "if 1 <= len(xs) { zero(edit xs[1..len(xs)]); } return 0;"),
        ("zero(edit xs[0..-1]); return 0;", "R003", "write `len(xs) - 1` to count from the end", "if len(xs) > 0 { zero(edit xs[0..len(xs) - 1]); } return 0;"),
        ("var a = [1, 2]; zero(edit a[0..3]); return 0;", "R003", "a part ends at `len(a)` or before it", "var a = [1, 2]; zero(edit a[0..len(a)]); return 0;"),
        ("pub fn f(edit a: [Int; 3], i: Int) {\n  zero(edit a[i..3]);\n}\n", "R003", "check `i >= 0 && i <= 3` before this access", "pub fn f(edit a: [Int; 3], i: Int) {\n  if i >= 0 && i <= 3 {\n    zero(edit a[i..3]);\n  }\n}\n"),
        ("pub fn f(edit items: [Int], i: Int) {\n  zero(edit items[i..len(items)]);\n}\n", "R003", "check `i >= 0 && i <= len(items)` before this access", "pub fn f(edit items: [Int], i: Int) {\n  if i >= 0 && i <= len(items) {\n    zero(edit items[i..len(items)]);\n  }\n}\n"),
        ("pub fn f(edit items: [Int], i: Int) {\n  items[i] = 1;\n}\n", "R003", "check `i >= 0 && i < len(items)` before this access", "pub fn f(edit items: [Int], i: Int) {\n  if i >= 0 && i < len(items) {\n    items[i] = 1;\n  }\n}\n"),
        // No `requires` for a run, as for each other `edit` parameter: its value can change first.
        ("pub fn f(edit items: [Int], i: Int) -> Int {\n  return items[i];\n}\n", "R003", "check `i >= 0 && i < len(items)` before this access", "pub fn f(edit items: [Int], i: Int) -> Int {\n  if i >= 0 && i < len(items) {\n    return items[i];\n  }\n  return 0;\n}\n"),
        ("var ys = list [7]; zero(edit xs[0..remove(edit ys, 0)]); return 0;", "R003", "store `remove(edit ys, 0)` in a `let`, and check that 0, the start, the end and `len(xs)` are in this order", "var ys = list [7]; let k = remove(edit ys, 0); if k >= 0 && k <= len(xs) { zero(edit xs[0..k]); } return 0;"),
        ("swap(edit xs, 0, i); return 0;", "R003", "check `0 < len(xs) && i >= 0 && i < len(xs)` before this `swap`", "if 0 < len(xs) && i >= 0 && i < len(xs) { swap(edit xs, 0, i); } return 0;"),
        ("swap(edit xs, 0, -1); return 0;", "R003", "write `len(xs) - 1` to count from the end", "if len(xs) > 0 { swap(edit xs, 0, len(xs) - 1); } return 0;"),
        ("swap(edit xs, 0, len(xs)); return 0;", "R003", "the last index is `len(xs) - 1`", "if len(xs) > 0 { swap(edit xs, 0, len(xs) - 1); } return 0;"),
        ("var a = [1, 2]; swap(edit a, 1, 2); return 0;", "R003", "the last index is `len(a) - 1`", "var a = [1, 2]; swap(edit a, 1, len(a) - 1); return 0;"),
        ("var a = [1, 2]; swap(edit a, 1, i); return 0;", "R003", "check `i >= 0 && i < len(a)` before this `swap`", "var a = [1, 2]; if i >= 0 && i < len(a) { swap(edit a, 1, i); } return 0;"),
        ("var ys = list [7]; swap(edit xs, remove(edit ys, 0), 0); return 0;", "R003", "store `remove(edit ys, 0)` in a `let`, and check that both indexes are from 0 to `len(xs) - 1`", "var ys = list [7]; let k = remove(edit ys, 0); if k >= 0 && k < len(xs) { swap(edit xs, k, 0); } return 0;"),
        // The length of a new list.
        ("pub fn f(n: Int) -> Int {\n  return len(list [0; n]);\n}\n", "R009", "add `requires n >= 0` to `f`, or check `n >= 0` before this list", "pub fn f(n: Int) -> Int\n  requires n >= 0 && n < 1000\n{\n  return len(list [0; n]);\n}\n"),
        ("return len(list [0; len(xs) - 1]);", "R009", "check `len(xs) - 1 >= 0` before this list", "if len(xs) - 1 >= 0 { return len(list [0; len(xs) - 1]); } return 0;"),
        ("return len(list [0; -1]);", "R009", "write a length of 0 or more", "return len(list [0; 0]);"),
        ("pub fn f(n: Int) -> Int\n  requires n < 10\n{\n  return len(list [0; n]);\n}\n", "R009", "`requires` on line 2 allows `n = -1`, but a length must not be below 0: correct the length, or correct that `requires`", "pub fn f(n: Int) -> Int\n  requires n >= 0 && n < 10\n{\n  return len(list [0; n]);\n}\n"),
        ("pub fn f(n: Int) -> Int\n  requires len(list [0; n]) < 9\n{\n  return n;\n}\n", "R009", "add `requires n >= 0` above this clause", "pub fn f(n: Int) -> Int\n  requires n >= 0\n  requires n < 9 && len(list [0; n]) < 9\n{\n  return n;\n}\n"),
        ("var ys = list [-3]; return len(list [0; remove(edit ys, 0)]);", "R009", "store `remove(edit ys, 0)` in a `let`, and check that it is not below 0", "var ys = list [-3]; let k = remove(edit ys, 0); if k >= 0 { return len(list [0; k]); } return 0;"),
        ("var n = 0; for x in xs { n = 9 / x; } return n;", "R002", "check `x != 0` before the division", "var n = 0; for x in xs { if x != 0 { n = 9 / x; } } return n;"),
    ]
    .into_iter()
    .enumerate()
    {
        let r = check_with(&format!("list-fix-{n}"), &whole(wrong), &["t.vet"]);
        let got = r.out.lines().find(|l| l.starts_with("  fix ")).unwrap_or("").trim_start_matches("  fix       ").to_string();
        // A long new list takes too many steps, so a note can come before the error.
        let first = r.out.lines().find(|l| l.starts_with("error")).unwrap_or("");
        if !first.starts_with(&format!("error {code}")) || got != fix {
            wrong_rows.push(format!("{wrong}\n{}", r.out));
        }
        let r = check_with(&format!("list-fixed-{n}"), &whole(right), &["t.vet"]);
        if r.code != 0 {
            wrong_rows.push(format!("after the fix, {right}\n{}{}", r.out, r.err));
        }
    }
    assert!(wrong_rows.is_empty(), "{}", wrong_rows.join("\n"));
}

/// Lists are inputs of a function: empty first, then small, and a list in a report is as
/// short as the bug allows. The token gives the same list again.
#[test]
fn lists_are_generated_and_shrink() {
    let text = "pub struct Cart {\n  names: List<Text>,\n  rows: List<List<Int>>,\n}\n\
        pub fn total(read c: Cart) -> Int\n  ensures result < 3\n{\n  return len(c.names);\n}\n\
        pub fn deep(read c: Cart) -> Bool {\n  for i in 0..len(c.rows) {\n    for k in 0..len(c.rows[i]) {\n      if c.rows[i][k] == 0 && k == 1 {\n        return list [true][5];\n      }\n    }\n  }\n  return false;\n}\n";
    let dir = folder("list-inputs", text);
    let r = vet(&dir, &["check", "t.vet", "--seed", "3"]);
    assert_has(&r, 1, &["  value     c = Cart { names: list [\"\", \"\", \"\"], rows: list [] }\n", "  value     c = Cart { names: list [], rows: list [list [0, 0]] }\n"]);
    let head = |out: &str| out.lines().filter(|l| l.starts_with("error") || l.starts_with("  value")).map(String::from).collect::<Vec<_>>();
    let replays: Vec<&str> = r.out.lines().filter_map(|l| l.strip_prefix("  replay    vet ")).collect();
    let mut again = vec![];
    for replay in replays {
        let r = vet(&dir, &replay.split(' ').collect::<Vec<_>>());
        assert_eq!(r.code, 1, "{}", r.err);
        again.extend(head(&r.out));
    }
    assert_eq!(again, head(&r.out));
    std::fs::remove_dir_all(&dir).expect("removable");
}

/// A function with a run gets lists of each length as its input. A report shows such an input as
/// a list, and its token gives the same list again.
#[test]
fn runs_are_generated_and_shrink() {
    let text = "fn cut(edit items: [Int], n: Int) -> Int\n  ensures len(items) == old(len(items))\n{\n  for i in 0..len(items) {\n    if items[i] == 7 && i == 2 {\n      items[i] = n;\n      return 1 / 0;\n    }\n  }\n  return 0;\n}\n\
        fn first<T>(edit items: [T]) -> T {\n  return copy(items[0]);\n}\n";
    let dir = folder("run-inputs", text);
    let r = vet(&dir, &["check", "t.vet"]);
    // The value at the bug, and the input.
    assert_has(&r, 1, &["error R002", "  value     items (input of cut) = list [0, 0, 7]\n", "error R003: index 0 is outside a list of length 0\n", "  value     items (input of first) = list []\n", "checked with `T = Int`"]);
    let head = |out: &str| out.lines().filter(|l| l.starts_with("error") || l.starts_with("  value")).map(String::from).collect::<Vec<_>>();
    let mut again = vec![];
    for replay in r.out.lines().filter_map(|l| l.strip_prefix("  replay    vet ")) {
        again.extend(head(&vet(&dir, &replay.split(' ').collect::<Vec<_>>()).out));
    }
    assert_eq!(again, head(&r.out));
    // The parameter had the type `List<Int>` before, and its token still works.
    let token = replay_args(&r.out);
    std::fs::write(dir.join("t.vet"), text.replace("items: [Int]", "items: List<Int>")).expect("writable");
    let list = vet(&dir, &token.iter().map(String::as_str).collect::<Vec<_>>());
    assert_has(&list, 1, &["  value     items (input of cut) = list [0, 0, 7]\n"]);
    assert_eq!(replay_args(&list.out), token);
    std::fs::remove_dir_all(&dir).expect("removable");
    // An example gives a run each value that a call can give it.
    let sort = "fn sort<T>(edit items: [T]) -> Int\n  where T: Order\n  ensures len(items) == old(len(items))\n  ensures match len(items) { 0 => true, _ => items[0] <= items[len(items) - 1] }\n  example sort(edit [3, 1, 2]) == 3\n  example sort(edit list [\"b\", \"a\"]) == 2\n  example sort(edit list<Float> []) == 0\n{\n  for i in 0..len(items) {\n    for k in i + 1..len(items) {\n      if items[k] < items[i] {\n        swap(edit items, i, k);\n      }\n    }\n  }\n  return len(items);\n}\n";
    assert_has(&check("run-example", sort), 0, &["no problems"]);
    let r = check("run-example-wrong", &sort.replace("items[k] < items[i]", "items[k] > items[i]"));
    assert_has(&r, 1, &["error R013"]);
    // A bug in a function that got a part: the input is the one of the function that `vet check`
    // called, with its whole list.
    let r = check("run-called", "fn f(edit xs: List<Int>) {\n  if len(xs) > 3 {\n    divide(edit xs[1..3]);\n  }\n}\nfn divide(edit items: [Int]) -> Int\n  requires len(items) > 0\n{\n  items[0] = 1;\n  return 5 / items[1];\n}\n");
    assert_has(&r, 1, &["error R002"]);
}

// ---------------------------------------------------------------- better lists and texts

/// A function that divides by zero exactly when the statements in `body` reach `return 1 / 0;`.
fn bug_in(head: &str, body: &str) -> String {
    format!("fn f({head}\n{{\n{body}\n  return 0;\n}}\n")
}

#[test]
fn finds_the_empty_list() {
    let r = check("empty-list", "fn f(read xs: List<Text>, n: Int) -> Int {\n  return len(xs[0]);\n}\n");
    assert_has(&r, 1, &["error R003", "  value     xs = list []\n", "  value     n = 0\n"]);
}

/// The list must also be longer than a few elements.
#[test]
fn finds_an_index_equal_to_the_length() {
    let head = "read xs: List<Int>, i: Int) -> Int\n  requires len(xs) > 5\n  requires i >= 0 && i <= len(xs)";
    let r = check("index-length", &format!("fn f({head}\n{{\n  return xs[i];\n}}\n"));
    assert_has(&r, 1, &["error R003", "  value     i = 6\n", "  value     xs = list [0, 0, 0, 0, 0, 0]\n"]);
    let r = check("index-length-text", "fn f(read t: Text, i: Int) -> Int\n  requires len(t) > 9\n  requires i >= 0 && i <= len(t)\n{\n  return byte_at(t, i);\n}\n");
    assert_has(&r, 1, &["error R003", "  value     i = 10\n", "  value     t = \"aaaaaaaaaa\"\n"]);
}

/// Texts of a comparison, of a `match`, of another function, and parts of such texts.
#[test]
fn uses_text_literals() {
    let r = check("literal-equal", &bug_in("read name: Text) -> Int", "  if name == \"admin\" {\n    return 1 / 0;\n  }"));
    assert_has(&r, 1, &["error R002", "  value     name = \"admin\"\n"]);
    let r = check("literal-match", &bug_in("read name: Text) -> Int", "  match name {\n    \"add\" => {\n      return 1 / 0;\n    }\n    _ => {}\n  }"));
    assert_has(&r, 1, &["error R002", "  value     name = \"add\"\n"]);
    let r = check("literal-character", &bug_in("read line: Text) -> Int", "  for c in line {\n    if c == '#' {\n      return 1 / 0;\n    }\n  }"));
    assert_has(&r, 1, &["error R002", "  value     line = \"#\"\n"]);
    let other = "fn is_admin(read name: Text) -> Bool {\n  return name == \"admin\";\n}\n";
    let r = check_with("literal-other", &format!("{other}{}", bug_in("read names: List<Text>) -> Int", "  for name in names {\n    if is_admin(name) {\n      return 1 / 0;\n    }\n  }")), &["t.f"]);
    assert_has(&r, 1, &["error R002", "  value     names = list [\"admin\"]\n"]);
    // An option with its value in one argument.
    let r = check("literal-longer", &bug_in("read arg: Text) -> Int", "  if len(arg) > 3 && arg[0..3] == \"-n=\" {\n    return 1 / 0;\n  }"));
    assert_has(&r, 1, &["error R002", "  value     arg = \"-n=a\"\n"]);
}

/// Characters of 2, 3 and 4 bytes.
#[test]
fn finds_text_that_is_not_ascii() {
    for (i, (least, shown)) in [(200, "é"), (3000, "€"), (100000, "😀")].into_iter().enumerate() {
        let r = check(&format!("characters-{i}"), &bug_in("read t: Text) -> Int", &format!("  for c in t {{\n    if c > {least} {{\n      return 1 / 0;\n    }}\n  }}")));
        assert_has(&r, 1, &["error R002"]);
        let t = r.out.lines().find_map(|l| l.strip_prefix("  value     t = ")).expect("the value");
        // The first input that shows the bug can also have a longer character.
        assert!(t.chars().count() == 3 && t.len() >= shown.len() + 2, "{t}");
    }
}

/// A report shows only the elements that the bug needs, wherever they stand.
#[test]
fn shrinks_a_list_to_the_needed_elements() {
    let r = check("list-needed", &bug_in("read xs: List<Int>) -> Int", "  for x in xs {\n    if x == 7 {\n      return 1 / 0;\n    }\n  }"));
    assert_has(&r, 1, &["error R002", "  value     xs = list [7]\n"]);
    let r = check("list-needed-two", &bug_in("read xs: List<Int>) -> Int", "  var n = 0;\n  for x in xs {\n    if x == 7 || x == 9 && n == 1 {\n      n = n + 1;\n    }\n  }\n  if n == 2 {\n    return 1 / 0;\n  }"));
    assert_eq!(r.code, 1, "{}", r.out);
    let xs = r.out.lines().find_map(|l| l.strip_prefix("  value     xs = ")).expect("the value");
    assert!(xs == "list [7, 7]" || xs == "list [7, 9]", "{xs}");
}

/// Without the smaller index, no element before it could go. Two lists of the same length
/// get shorter together, for the same reason.
#[test]
fn shrinks_a_list_and_its_index_together() {
    let r = check("list-index", &bug_in("read xs: List<Int>, i: Int) -> Int\n  requires i >= 0 && i < len(xs)", "  if xs[i] == 7 {\n    return 1 / 0;\n  }"));
    assert_has(&r, 1, &["error R002", "  value     xs = list [7]\n", "  value     i = 0\n"]);
    let r = check("text-index", &bug_in("read t: Text, i: Int) -> Int\n  requires i >= 0 && i < len(t)", "  if byte_at(t, i) == '#' {\n    return 1 / 0;\n  }"));
    assert_has(&r, 1, &["error R002", "  value     t = \"#\"\n", "  value     i = 0\n"]);
    let r = check("list-pair", &bug_in("read xs: List<Int>, read names: List<Text>) -> Int\n  requires len(xs) == len(names)", "  for i in 0..len(xs) {\n    if xs[i] == 7 {\n      return 1 / 0;\n    }\n  }"));
    assert_has(&r, 1, &["error R002", "  value     xs = list [7]\n", "  value     names = list [\"\"]\n"]);
    // The text and the position are fields of one value.
    let cursor = "struct Cursor {\n  at: Int,\n  text: Text,\n}\n";
    let r = check("field-index", &format!("{cursor}{}", bug_in("read c: Cursor) -> Int\n  requires c.at >= 0 && c.at < len(c.text)", "  if byte_at(c.text, c.at) == '#' {\n    return 1 / 0;\n  }")));
    assert_has(&r, 1, &["error R002", "  value     c = Cursor { at: 0, text: \"#\" }\n"]);
}

#[test]
fn shrinks_a_text() {
    let r = check("text-spaces", &bug_in("read t: Text) -> Int", "  var n = 0;\n  for c in t {\n    if c == ' ' {\n      n = n + 1;\n    }\n  }\n  if n > 1 {\n    return 1 / 0;\n  }"));
    assert_has(&r, 1, &["error R002", "  value     t = \"  \"\n"]);
    let r = check("text-any", &bug_in("read t: Text) -> Int", "  if len(t) == 5 {\n    return 1 / 0;\n  }"));
    assert_has(&r, 1, &["error R002", "  value     t = \"aaaaa\"\n"]);
}

/// Texts, lists and `Option` at every place, also the values that `vet check` draws.
#[test]
fn token_round_trip_of_owned_types() {
    let p = program("struct Row {\n  name: Text,\n  tags: List<Text>,\n  next: Option<List<Int>>,\n}\nfn f(read a: Text, read b: List<Row>, take c: [Text; 2], n: Int, edit d: List<List<Float>>) {\n}\n");
    let mut rng = Rng::new(1);
    for i in 0..300 {
        let range = [Range::Small, Range::Full, Range::Tiny][i % 3];
        let args: Vec<Value> = p.funcs[0].params.iter().map(|l| draw(&p, l.ty, range, &mut rng)).collect();
        let token = encode(&p, 0, &args);
        assert!(token.starts_with("r1_"), "{token}");
        assert_eq!(shown(&decode(&p, 0, &token).unwrap_or_else(|e| panic!("{e}: {token}"))), shown(&args));
    }
}

/// A token is input from outside, so its counts are limited.
#[test]
fn token_with_a_huge_length_is_refused() {
    let p = program("fn f(read xs: List<Int>) {\n}\nfn g(read t: Text) {\n}\n");
    let list = |n: usize| [Value::List(vet::value::Items::new(vec![int(1); n]), NOWHERE)];
    let text = |n: usize| [Value::Text(vet::value::Chars::new("a".repeat(n)), NOWHERE)];
    assert!(decode(&p, 0, &encode(&p, 0, &list(10_000))).is_ok() && decode(&p, 1, &encode(&p, 1, &text(10_000))).is_ok());
    for (func, args) in [(0, list(10_001)), (1, text(10_001))] {
        let e = decode(&p, func, &encode(&p, func, &args)).expect_err("too long");
        assert!(e.contains("the limit is 10000"), "{e}");
    }
}

/// The fix is code, so it is applied as it stands.
#[test]
fn fix_for_a_list_index() {
    let program = |clause: &str| format!("fn f(read items: List<Int>, i: Int) -> Int\n{clause}{{\n  return items[i];\n}}\n");
    let r = check("list-index-fix", &program(""));
    assert_has(&r, 1, &["error R003", "  fix       add `requires i >= 0 && i < len(items)` to `f`, or check it before this access\n"]);
    let clause = r.out.split_once("add `").and_then(|(_, rest)| rest.split_once('`')).expect("a clause").0;
    assert_has(&check("list-index-fixed", &program(&format!("  {clause}\n"))), 0, &["no problems"]);
}

/// The line of `created` is the one that put the bad value into the list.
#[test]
fn created_inside_a_list() {
    let r = check("list-created", "fn f(n: Int) -> Int {\n  var xs = list [1, 2];\n  xs[1] = 0;\n  push(edit xs, 5);\n  return n / xs[1];\n}\n");
    assert_has(&r, 1, &["error R002", "  value     xs[1] = 0\n", "  created   t.f, line 3: "]);
}

/// Issue 13: `close` refuses one number, which `read_number` can give only for a text of ten
/// or more digits. The number stands only in the contracts of the two called functions.
#[test]
fn a_limit_in_a_called_contract_is_an_input() {
    let tools = "fn read_number(read text: Text) -> Int\n  ensures result >= 0 && result <= 1000000000\n{\n  var number = 0;\n  for c in text {\n    if c < '0' || c > '9' {\n      return 0;\n    }\n    number = number * 10 + c - '0';\n    if number > 1000000000 {\n      number = 1000000000;\n    }\n  }\n  return number;\n}\n\
        fn close(open: Int) -> Int\n  requires open >= 0 && open < 1000000000\n{\n  return open + 1;\n}\n";
    let r = check("called-contract", &format!("{tools}fn f(read args: List<Text>) -> Int {{\n  var last = 0;\n  for arg in args {{\n    last = close(read_number(arg));\n  }}\n  return last;\n}}\n"));
    assert_has(&r, 1, &["error R012", "open < 1000000000"]);
    // The limit as a number, not as a text.
    let r = check("called-number", &format!("{tools}fn f(read unused: Text, n: Int) -> Int {{\n  if n < 0 {{\n    return 0;\n  }}\n  return close(n % 1000000001);\n}}\n"));
    assert_has(&r, 1, &["error R012", "  value     n = 1000000000\n"]);
    // Also for a function with only numbers, and with the many numbers of another function
    // that it calls.
    let other: String = (1..200).map(|n| format!("    {} => {},\n", n * 101, n * 3001)).collect();
    let other = format!("fn tax(kind: Int) -> Int {{\n  return match kind {{\n{other}    _ => 0,\n  }};\n}}\n");
    let r = check("called-plain", &format!("{other}fn grade(points: Int) -> Int\n  requires points != 48611\n{{\n  return points;\n}}\nfn f(n: Int) -> Int {{\n  return grade(n) - tax(n);\n}}\n"));
    assert_has(&r, 1, &["error R012", "  value     n = 48611\n"]);
    // One refused number, and many other numbers in the program.
    let other: String = (1..60).map(|n| format!("    {} => {},\n", n * 101, n * 3001)).collect();
    let other = format!("fn tax(kind: Int) -> Int {{\n  return match kind {{\n{other}    _ => 0,\n  }};\n}}\n");
    let r = check("called-exact", &format!("{other}fn grade(points: Int) -> Int\n  requires points != 48611\n{{\n  return points;\n}}\nfn f(read unused: Text, n: Int) -> Int {{\n  return grade(n);\n}}\n"));
    assert_has(&r, 1, &["error R012", "  value     n = 48611\n"]);
}

/// A text of single characters is almost never a long number. Without the rule for numbers,
/// 1 seed of 0 to 39 found this, and it was 0.
#[test]
fn texts_hold_numbers() {
    let r = check_with("text-number","fn f(read t: Text) -> Int {\n  var number = 0;\n  for c in t {\n    if c < '0' || c > '9' || number > 1000000000000 {\n      return 0;\n    }\n    number = number * 10 + c - '0';\n  }\n  if number > 200000000000 && number % 10 != number / 10 % 10 {\n    return 1 / 0;\n  }\n  return number;\n}\n", &["t.vet", "--seed", "1"]);
    assert_has(&r, 1, &["error R002", "  value     t = \""]);
}

/// The parameters of one call belong together: a word that is in the line, and texts that
/// differ in one place.
#[test]
fn parameters_share_content() {
    let find = "fn starts_at(read line: Text, read word: Text, at: Int) -> Bool\n  requires at >= 0 && at <= len(line) - len(word)\n{\n  for i in 0..len(word) {\n    if byte_at(line, at + i) != byte_at(word, i) {\n      return false;\n    }\n  }\n  return true;\n}\n";
    // Two different characters at the start, because texts of one character are often equal.
    let word = bug_in("read line: Text, read word: Text) -> Int", "  if len(word) < 4 || byte_at(word, 0) == byte_at(word, 1) {\n    return 0;\n  }\n  for at in 0..len(line) - len(word) + 1 {\n    if starts_at(line, word, at) {\n      return 1 / 0;\n    }\n  }");
    let r = check_with("share-word", &format!("{find}{word}"), &["t.f", "--seed", "1"]);
    assert_has(&r, 1, &["error R002", "  value     word = \""]);
    let near = bug_in("read a: Text, read b: Text) -> Int", "  if len(a) != len(b) || len(a) < 4 {\n    return 0;\n  }\n  var different = 0;\n  for i in 0..len(a) {\n    if byte_at(a, i) != byte_at(b, i) {\n      different = different + 1;\n    }\n  }\n  if different == 1 || different == 2 {\n    return 1 / 0;\n  }");
    let r = check_with("share-near", &near, &["t.f", "--seed", "1"]);
    assert_has(&r, 1, &["error R002", "  value     b = \""]);
}

/// A `requires` that wants order: random elements almost never have it.
#[test]
fn ordered_lists_are_not_skipped() {
    let text = "struct Range {\n  from: Int,\n  to: Int,\n}\nfn is_sorted(read ranges: List<Range>) -> Bool {\n  var before = -1;\n  for range in ranges {\n    if range.from <= before || range.to < range.from {\n      return false;\n    }\n    before = range.to;\n  }\n  return true;\n}\nfn f(read ranges: List<Range>) -> Int\n  requires len(ranges) > 3 && is_sorted(ranges)\n{\n  return 1 / (ranges[3].to - ranges[3].to);\n}\n";
    let r = check("ordered", text);
    assert_has(&r, 1, &["error R002"]);
    assert!(!r.out.contains("N002"), "{}", r.out);
}

/// An `example` shows what a right input looks like, also for a function that it only
/// reaches through a call. `vet check` runs variants of it.
#[test]
fn variants_of_example_inputs() {
    let date = "fn is_date(read t: Text) -> Bool {\n  return len(t) == 10 && byte_at(t, 4) == '-' && byte_at(t, 7) == '-' && byte_at(t, 0) == '2' && byte_at(t, 1) == '0';\n}\n";
    let inner = "fn day(read t: Text) -> Int\n  requires is_date(t)\n{\n  if byte_at(t, 8) != '3' || byte_at(t, 9) != '0' {\n    return 1 / 0;\n  }\n  return byte_at(t, 9);\n}\n";
    let outer = "pub fn first(read rows: List<Text>) -> Int\n  example first(list [\"2026-12-30\"]) == '0'\n{\n  for row in rows {\n    if is_date(row) {\n      return day(row);\n    }\n  }\n  return 0;\n}\n";
    let text = format!("{date}{inner}{outer}");
    let r = check_with("example-variants", &text, &["t.day"]);
    assert_has(&r, 1, &["error R002"]);
    assert!(!r.out.contains("N002"), "{}", r.out);
    // One function alone gets the same inputs as with all the others.
    let all = check("example-variants-all", &text);
    let start = r.out.split("  replay").next().expect("a report");
    assert!(all.out.contains(start), "{}\n{}", r.out, all.out);
    // The value was made for the check, so no line of the program is named for it.
    assert!(!r.out.contains("line 13"), "{}", r.out);
}

/// Only a shorter list removes this bug: one more element keeps it, and `requires` refuses
/// the empty one. So the length matters, and the fix names the `requires` that allows it.
#[test]
fn the_experiment_tries_a_shorter_list() {
    let program = |limit: &str| format!("fn f(read xs: List<Int>) -> Int\n  requires len(xs) > 0{limit}\n{{\n  return list [7][len(xs) - 1];\n}}\n");
    let r = check("shorter-list", &program(""));
    assert_has(&r, 1, &["error R003", "  fix       `requires` on line 2 allows `len(xs) - 1 = 1`, but `len(xs) - 1 >= 0 && len(xs) - 1 < len(list [7])` must hold here: correct the calculation, or correct that `requires`\n"]);
    assert_has(&check("shorter-list-fixed", &program(" && len(xs) - 1 < len(list [7])")), 0, &["no problems"]);
    // `requires` also refuses "a", which the experiment always tries.
    let program = |limit: &str| format!("fn f(read t: Text) -> Int\n  requires len(t) > 1{limit}\n{{\n  return [7, 8][len(t) - 1];\n}}\n");
    let r = check("shorter-text", &program(""));
    assert_has(&r, 1, &["error R003", "  fix       `requires` on line 2 allows `len(t) - 1 = 2`, but the last index is 1: correct the index, or correct that `requires`\n"]);
    assert_has(&check("shorter-text-fixed", &program(" && len(t) < 3")), 0, &["no problems"]);
}

// ---------------------------------------------------------------- old

/// The value of `old(..)` stands in the report under its source text, in a small input that
/// the replay finds again.
#[test]
fn old_is_shown_in_the_report() {
    let text = "fn add(edit items: List<Int>, x: Int)\n  ensures len(items) == old(len(items)) + 1\n{\n  if x == 3 {\n    return;\n  }\n  push(edit items, x);\n}\n";
    let r = check("old-report", text);
    let expected = "\
error R013: contract broken: len(items) == old(len(items)) + 1
  at        t.add, line 2: len(items) == old(len(items)) + 1
  value     items = list []
  value     old(len(items)) = 0
  value     x = 3
  created   t.add, generated input
  blame     add
  fix       correct the body so that `len(items) == old(len(items)) + 1` holds; change this `ensures` only if the rule itself is wrong; if callers must never pass this input, exclude it with a `requires`
  replay    vet check t.add --replay TOKEN
";
    assert!(without_token(&r.out).starts_with(expected), "{}", r.out);
    assert_eq!(r.code, 1);
    let dir = folder("old-report-replay", text);
    let again = vet(&dir, &replay_args(&r.out).iter().map(String::as_str).collect::<Vec<_>>());
    std::fs::remove_dir_all(&dir).expect("removable");
    assert!(without_token(&again.out).starts_with(expected), "{}", again.out);
    // Three elements, because each shorter list is right.
    let text = "fn cut(edit items: List<Int>)\n  ensures len(items) + 1 >= old(len(items))\n{\n  while len(items) > 1 {\n    pop_one(edit items);\n  }\n}\nfn pop_one(edit items: List<Int>) {\n  let last = pop(edit items);\n}\n";
    assert_has(&check("old-shrunk", text), 1, &["error R013", "  value     old(len(items)) = 3\n", "  value     items (input of cut) = list [0, 0, 0]\n"]);
}

/// Row F7: `&&` and `||` do not protect the value inside `old`, so a check beside it, which is
/// the usual fix, does not help.
#[test]
fn a_bug_inside_old_says_when_it_runs() {
    let program = |clauses: &str| format!("fn first(edit xs: List<Int>, d: Int) -> Int\n  {clauses}\n{{\n  if len(xs) == 0 {{\n    return 0;\n  }}\n  return xs[0];\n}}\n");
    let always = "`old(..)` is always calculated, also when `&&`, `||` or a `match` case skips it\n";
    let fix = |of: &str| format!("  fix       make `{of}` safe for each input, or add a `requires`: {always}");
    let index_fix = |of: &str, instead: &str| format!("  fix       make `{of}` safe for each input, add a `requires`, or write `{instead}` instead of `old({of})`: {always}");
    let r = check("old-index", &program("ensures len(xs) == 0 || result == old(xs[0])"));
    assert_has(&r, 1, &["error R003", "  at        t.first, line 2: xs[0]\n", "  blame     first\n", &index_fix("xs[0]", "old(copy(xs))[0]")]);
    assert_eq!(count(&r, "error"), 1, "{}", r.out);
    // All ways of the fix.
    assert_has(&check("old-index-outside", &program("ensures len(xs) == 0 || result == old(copy(xs))[0]")), 0, &["no problems"]);
    // The contract of `pop` has its check in the pattern.
    let last = |element: &str, value: &str| format!("fn last(edit xs: List<{element}>) -> Option<{element}>\n  ensures match result {{ Option.Some {{ value }} => value == {value}, Option.None => old(len(xs)) == 0 }}\n{{\n  return pop(edit xs);\n}}\n");
    for (name, element, wrong) in [("text", "Text", "copy(xs[len(xs) - 1])"), ("int", "Int", "xs[len(xs) - 1]")] {
        let right = "old(copy(xs))[old(len(xs) - 1)]";
        assert_has(&check(&format!("old-pop-{name}"), &last(element, &format!("old({wrong})"))), 1, &["error R003", &index_fix(wrong, right)]);
        assert_has(&check(&format!("old-pop-{name}-right"), &last(element, right)), 0, &["no problems"]);
    }
    // A plain array needs no copy.
    let array = |value: &str| format!("fn f(edit a: [Int; 3], i: Int)\n  ensures i < 0 || i > 2 || a[i] == {value}\n{{\n}}\n");
    assert_has(&check("old-array", &array("old(a[i])")), 1, &[&index_fix("a[i]", "old(a)[old(i)]")]);
    assert_has(&check("old-array-right", &array("old(a)[old(i)]")), 0, &["no problems"]);
    // The arguments of `main` come from outside, so it cannot have a `requires`.
    let r = check("old-main", "fn main(read args: List<Text>)\n  ensures len(args) == 0 || old(6 / len(args)) >= 0\n{\n}\n");
    assert_has(&r, 1, &["error R002", &format!("  fix       make `6 / len(args)` safe for each input: {always}")]);
    // No `requires` helps against calls without end.
    let r = check("old-depth", "fn deep(n: Int) -> Int\n  ensures old(deep(n)) == 0\n{\n  return 0;\n}\n");
    assert_has(&r, 1, &["error R006", "  fix       make sure that the calls stop before this depth, or use a loop\n"]);
    assert_has(&check("old-index-requires", &program("requires len(xs) > 0\n  ensures len(xs) == 0 || result == old(xs[0])")), 0, &["no problems"]);
    assert_has(&check("old-index-safe", &program("ensures result == old(match len(xs) { 0 => 0, _ => xs[0] })")), 0, &["no problems"]);
    let r = check("old-division", &program("ensures d != 0 && old(1 + 6 / d) > 9 || true"));
    assert_has(&r, 1, &["error R002: division by zero: 6 / d\n", &fix("1 + 6 / d")]);
    // The same bug next to `old` has the usual fix.
    let r = check("old-beside", &program("ensures old(d) == d && 6 / d < 9"));
    assert_has(&r, 1, &["error R002", "  fix       add `requires d != 0` above this clause\n"]);
}

#[test]
fn ok_programs_have_no_errors() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut found = 0;
    for entry in std::fs::read_dir(root.join("programs/ok")).expect("programs/ok exists") {
        let path = entry.expect("an entry").path();
        if path.extension().is_some_and(|e| e == "vet") {
            let r = vet(root, &["check", path.to_str().expect("UTF-8")]);
            assert_eq!(r.code, 0, "{}\n{}{}", path.display(), r.out, r.err);
            found += 1;
        }
    }
    assert!(found >= 12, "found only {found} programs");
}
