// Tests for `Month.from(n)`, which gives an `Option<Month>`: what it answers at the ends of each size,
// each place where it can stand, types of other files, its reports, and the inputs that `vet check`
// makes for a function that uses it.
//
// Uses `tests/common`. `limit_call` in `src/limits.rs` checks the call, and `Builtin::From` is its node.
// Related: `tests/limits.rs` has the types with a limit, its random programs and the advice of R019.
// `tests/store_files.rs` has the keys of old results and built parts.
//
// - The expected output of a program comes from this file and not from an engine.
// - `FIXES` applies the code of each fix and runs the program. A new fix text needs a row.

mod common;

use common::*;
use std::fmt::Write as _;
use std::process::Command;
use vet::format::format;
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::types::check_types;

const MONTH: &str = "type Month = Int where self >= 1 && self <= 12;\n\n";

fn check(text: &str) -> Vec<Report> {
    let src = Source::new("t.vet", text);
    let found = match parse(&src) {
        Err(reports) => reports,
        Ok(ast) => check_types(&ast).err().unwrap_or_default(),
    };
    found.into_iter().map(|r| with_lines(r, &src)).collect()
}

fn only(text: &str, want: (&str, &str, &str)) {
    let r = check(text);
    assert_eq!(r.len(), 1, "expected one report, got {r:#?}\n{text}");
    assert_eq!((r[0].code, r[0].message.as_str(), r[0].fix.as_deref().unwrap_or("")), want, "\n{text}");
}

/// Runs the program in the interpreter and in the four kinds of native programs.
fn prints(name: &str, code: &str, want: &str) {
    assert_eq!(assert_same(name, code), (want.to_string(), String::new()), "{code}");
    let dir = folder(&format!("{name}-built"));
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    for args in [&["build", "t.vet", "-o", "t"][..], &["build", "--quick", "t.vet", "-o", "t"]] {
        assert_eq!(end(&vet(&dir, args)), (String::new(), String::new(), 0), "{args:?}");
        assert_eq!(end(&Command::new(dir.join("t")).output().expect("it starts")), (want.to_string(), String::new(), 0), "{args:?}\n{code}");
    }
}

fn literal(n: i64) -> String {
    if n == i64::MIN { "-9223372036854775807 - 1".to_string() } else { n.to_string() }
}

// ---------------------------------------------------------------- the answer

type Limit = (String, Box<dyn Fn(i64) -> bool + Sync>);

/// A limit for both sides of each size in memory, and some that are no range. The second part says
/// the same in Rust.
fn limits() -> Vec<Limit> {
    let ranges = [(0, 255), (0, 256), (-128, 127), (-129, 0), (-1, 127), (200, 255), (0, 65535), (0, 65536), (-32768, 32767), (-32769, 5), (0, 4294967295), (0, 4294967296), (-2147483648, 2147483647), (-2147483649, 7), (0, i64::MAX), (-i64::MAX, 3), (5, 5)];
    let mut out: Vec<Limit> = ranges.into_iter().map(|(low, high)| (format!("self >= {low} && self <= {high}"), Box::new(move |n| (low..=high).contains(&n)) as Box<dyn Fn(i64) -> bool + Sync>)).collect();
    let others: [(&str, fn(i64) -> bool); 10] = [
        ("self != 0", |n| n != 0),
        ("self == 1 || self == 5 || self >= 100", |n| n == 1 || n == 5 || n >= 100),
        ("self % 2 == 0", |n| n % 2 == 0),
        ("!(self > -7 && self < 7) || self == 2", |n| !(-6..=6).contains(&n) || n == 2),
        // An overflow and a division by zero are outside, and the right side can be skipped.
        ("self * self <= 400", |n| n.checked_mul(n).is_some_and(|n| n <= 400)),
        ("self + 9223372036854775800 > 0", |n| n.checked_add(9223372036854775800).is_some_and(|n| n > 0)),
        ("-self > 4", |n| n.checked_neg().is_some_and(|n| n > 4)),
        ("self / -1 > 0", |n| n.checked_div(-1).is_some_and(|n| n > 0)),
        ("100 / self > 20", |n| 100i64.checked_div(n).is_some_and(|n| n > 20)),
        ("self == 0 || 100 / self > 20", |n| n == 0 || 100i64.checked_div(n).is_some_and(|n| n > 20)),
    ];
    out.extend(others.into_iter().map(|(text, holds)| (text.to_string(), Box::new(holds) as Box<dyn Fn(i64) -> bool + Sync>)));
    out
}

const NUMBERS: [i64; 44] = [
    i64::MIN, i64::MIN + 1, -2147483650, -2147483649, -2147483648, -32770, -32769, -32768, -130, -129, -128, -7, -6, -5, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 20, 21, 99, 100, 127, 128, 199, 200, 255, 256, 32767, 32768, 65535, 65536, 65537, 2147483647, 2147483648, 4294967295, 4294967296, i64::MAX,
];

/// Both ends of each size and the numbers beside them, as the direct answer and stored in a list, a
/// field and a map, which have the small form. A number outside must never come back with other bits.
#[test]
fn the_answer_at_each_end() {
    for_all(&limits().into_iter().enumerate().collect::<Vec<_>>(), |(i, (limit, holds))| {
        let mut want = String::new();
        for n in NUMBERS {
            let shown = if holds(n) { n.to_string() } else { "none".to_string() };
            let _ = write!(want, "{shown}\n{}\n", holds(n));
        }
        for n in NUMBERS {
            let _ = writeln!(want, "{}", if holds(n) { n.to_string() } else { "none".to_string() });
        }
        let inside = NUMBERS.into_iter().filter(|n| holds(*n)).count();
        assert!(inside > 0 && inside < NUMBERS.len(), "{limit}");
        let _ = writeln!(want, "{inside}");
        let numbers = NUMBERS.map(literal).join(", ");
        let code = format!("type N = Int where {limit};\n\nstruct Cell {{\n  on: Bool,\n  n: Option<N>,\n}}\n\nfn show(o: Option<N>)\n  effects Console\n{{\n  match o {{\n    Option.Some {{ value }} => {{ print(value); }}\n    Option.None => {{ print(\"none\"); }}\n  }}\n}}\n\n{}", main_with(&format!("  let numbers = list [{numbers}];\n  var all = list<Option<N>> [];\n  var found = map<N, Cell> [];\n  for n in numbers {{\n    let o = N.from(n);\n    show(o);\n    print(N.from(n) != Option.None);\n    push(edit all, o);\n    let cell = Cell {{ on: true, n: N.from(n) }};\n    match cell.n {{\n      Option.Some {{ value }} => {{ insert(edit found, value, cell); }}\n      Option.None => {{ }}\n    }}\n  }}\n  for o in all {{\n    show(o);\n  }}\n  print(len(found));")));
        prints(&format!("ends-{i}"), &code, &want);
    });
}

const WORLD: &str = "type Day = Int where self >= 1 && self <= 31;

struct Date {
  month: Option<Month>,
  year: Int,
}

enum Event {
  At { month: Option<Month> },
  Never,
}

error Bad {
  Low,
}

fn number(n: Int) -> Int {
  return n;
}

fn bump(edit n: Int) -> Int {
  n = n + 1;
  return n;
}

fn or(o: Option<Month>, other: Int) -> Int {
  return match o { Option.Some { value } => value, Option.None => other };
}

fn same<T>(take x: T) -> T {
  return x;
}

fn is_first<T>(read x: T, read y: T) -> Bool where T: Equal {
  return x == y;
}

fn made(n: Int) -> Option<Month> {
  return Month.from(n);
}

fn risky(n: Int) -> Option<Month>
  errors Bad
{
  if n < 0 {
    fail Bad.Low;
  }
  return Month.from(n);
}

fn read_month(n: Int) -> Month
  errors Bad
{
  return match Month.from(n) { Option.Some { value: month } => month, Option.None => fail Bad.Low };
}

fn set(edit o: Option<Month>, n: Int) {
  o = Month.from(n);
}

pub fn half(n: Int) -> Int
  requires Month.from(n) != Option.None || n == 13
  ensures Month.from(result) != Option.None
  ensures Month.from(old(n)) == Month.from(n)
  example half(12) == 6
  example Month.from(13) == Option.None
  example Month.from(12) == (Option.Some { value: 12 })
{
  return n / 2;
}

";

/// Statements with `n`, and what they print for 12 and for 13. They are all places where a value
/// can stand.
const PLACES: [(&str, &str, &str); 41] = [
    ("print(or(Month.from(n), 0));", "12", "0"),
    ("let o = Month.from(n); print(or(o, 0));", "12", "0"),
    ("var o = Month.from(1); o = Month.from(n); print(or(o, 0));", "12", "0"),
    ("print(or(made(n), 0));", "12", "0"),
    ("print(or(same(Month.from(n)), 0));", "12", "0"),
    ("print(is_first(Month.from(n), Month.from(12)));", "true", "false"),
    ("print(or(risky(n) catch { _ => Option.None }, 0));", "12", "0"),
    ("print(or(risky(-1) catch { _ => Month.from(n) }, 0));", "12", "0"),
    ("print(read_month(n) catch { _ => 7 });", "12", "7"),
    ("var o = Option<Month>.None; set(edit o, n); print(or(o, 0));", "12", "0"),
    ("let d = Date { month: Month.from(n), year: 1 }; print(or(d.month, 0) + d.year);", "13", "1"),
    ("var d = Date { month: Option.None, year: 1 }; d.month = Month.from(n); print(or(d.month, 0) + d.year);", "13", "1"),
    ("let e = Event.At { month: Month.from(n) }; match e { Event.At { month } => { print(or(month, 0)); } Event.Never => { } }", "12", "0"),
    ("let a = [Month.from(1), Month.from(n)]; print(or(a[0], 0) + or(a[1], 0));", "13", "1"),
    ("let a = [Month.from(n); 3]; print(or(a[2], 0));", "12", "0"),
    ("var a = list [Month.from(n)]; push(edit a, Month.from(n)); insert(edit a, 0, Month.from(n)); a[1] = Month.from(n); print(or(a[0], 0) + or(a[1], 0) + or(a[2], 0));", "36", "0"),
    ("let a = list [Month.from(n); 3]; print(or(a[2], 0));", "12", "0"),
    ("var m = map<Int, Option<Month>> [1: Month.from(n)]; insert(edit m, 2, Month.from(n)); m[1] = Month.from(n); print(or(m[1], 0) + or(m[2], 0));", "24", "0"),
    ("let o = Option.Some { value: Month.from(n) }; match o { Option.Some { value } => { print(or(value, 0)); } Option.None => { } }", "12", "0"),
    ("match Month.from(n) { Option.Some { value } => { print(value); } Option.None => { print(0); } }", "12", "0"),
    ("print(match Month.from(n) { Option.Some { value } => value + 1, Option.None => 0 });", "13", "0"),
    ("match Month.from(n) { Option.None => { print(0); } _ => { print(1); } }", "1", "0"),
    ("if Month.from(n) == Option.None { print(0); } else if Month.from(n) != Option.None { print(1); }", "1", "0"),
    ("var k = n; while Month.from(k) != Option.None { k = k + 5; } print(k);", "17", "13"),
    ("print(Month.from(n) == (Option.Some { value: 12 }));", "true", "false"),
    ("print((Option.Some { value: Month(12) }) == Month.from(n));", "true", "false"),
    ("print(n == 13 || Month.from(n) != Option.None && n > 3);", "true", "true"),
    // The right side does not run, so the variable stays.
    ("var k = n; print(k == 13 || Month.from(bump(edit k)) == Option.None); print(k);", "true 13", "true 13"),
    ("let b = n == 12; print(or(match b { true => Month.from(n), false => Month.from(3) }, 0));", "12", "3"),
    ("for o in list [Month.from(n), Month.from(2)] { print(or(o, 0)); }", "12 2", "0 2"),
    ("for i in 0..or(Month.from(n), 1) { if i == 0 || i == 11 { print(i); } }", "0 11", "0"),
    ("let a = list [0; 20]; print(a[or(Month.from(n), 3)] + len(a[or(Month.from(n), 3)..20]));", "8", "17"),
    // The argument: a literal, a calculation, a value of the same type, of another one, and a call.
    ("print(or(Month.from(12), 0)); print(or(Month.from(13), 0)); print(or(Month.from(-1), 0));", "12 0 0", "12 0 0"),
    ("print(or(Month.from(n * 2 - 13), 0));", "11", "0"),
    ("let m = Month(n - 1); print(or(Month.from(m), 0) + or(Month.from(m + 1), 0));", "23", "12"),
    ("let d = Day(n); print(or(Month.from(d), 0)); print(or(Month.from(Day(n)), 0));", "12 12", "0 0"),
    ("let all = list<Day> [n]; print(or(Month.from(all[0]), 0));", "12", "0"),
    ("print(or(Month.from(len(list [0; n])), 0));", "12", "0"),
    ("print(or(Month.from(or(Month.from(n), 0)), 5));", "12", "5"),
    // An earlier value keeps the number that the variable had at its turn, also behind an `edit`.
    ("var k = n - 1; let a = [Month.from(k), Month.from(bump(edit k)), Month.from(k)]; print(or(a[0], 0)); print(or(a[1], 0)); print(or(a[2], 0));", "11 12 12", "12 0 0"),
    ("print(half(n));", "6", "6"),
];

#[test]
fn each_place_has_the_answer() {
    let (mut code, mut calls, mut want) = (format!("{MONTH}{WORLD}"), String::new(), String::new());
    for (i, (body, inside, outside)) in PLACES.iter().enumerate() {
        let _ = writeln!(code, "fn place_{i}(n: Int)\n  effects Console\n{{\n  {body}\n}}\n");
        let _ = writeln!(calls, "  print({i});\n  place_{i}(number(12));\n  place_{i}(number(13));");
        let _ = writeln!(want, "{i}\n{}\n{}", inside.replace(' ', "\n"), outside.replace(' ', "\n"));
    }
    code += &main_with(&calls);
    prints("places", &code, &want);
    let dir = folder("places-checked");
    // `half` and the examples have the answer in a contract. The rest must not stop either.
    std::fs::write(dir.join("t.vet"), format!("{MONTH}{WORLD}")).expect("writable");
    let out = text(&vet(&dir, &["check", "t.vet"]).stdout);
    assert!(out.contains("error R013: contract broken: Month.from(result) != Option.None") && out.matches("error").count() == 1 && !out.contains("R019"), "{out}");
}

/// The value has the type of the limit, so an assignment to it is checked as for each other one.
#[test]
fn the_value_is_a_limited_one() {
    let code = format!("{MONTH}fn number(n: Int) -> Int {{\n  return n;\n}}\n\n{}", main_with("  match Month.from(number(12)) {\n    Option.Some { value } => {\n      var m = value;\n      print(m);\n      m = m + 1;\n    }\n    Option.None => { }\n  }"));
    let (out, err) = assert_same("typed", &code);
    assert!(out == "12\n" && err.starts_with("error R019: 13 is outside the limit of `Month`"), "{out}{err}");
}

/// An `Option` of a limited type has one more small part than the number, and no size of its own.
#[test]
fn the_answer_is_small() {
    for (limit, bytes) in [("self >= 0 && self <= 255", 2), ("self >= -129 && self <= 0", 4), ("self >= 0 && self <= 65536", 8), ("self >= 0", 16)] {
        let p = program(&Source::new("t.vet", &format!("type N = Int where {limit};\n\nfn f(n: Int) -> Option<N> {{\n  return N.from(n);\n}}\n")));
        assert_eq!(p.sizes[p.funcs[0].ret as usize], bytes, "{limit}");
        assert!(!p.is_owned(p.funcs[0].ret));
    }
}

// ---------------------------------------------------------------- names and files

/// `from` is no word of the language.
#[test]
fn from_stays_a_name() {
    let start = "type Month = Int where self >= 1 && self <= 12;\n\nstruct Trip {\n  from: Int,\n  to: Int,\n}\n\n";
    let function = "fn from(n: Int) -> Int {\n  return n + 1;\n}\n\n";
    prints("name-function", &format!("{start}{function}{}", main_with("  let trip = Trip { from: 3, to: 4 };\n  print(from(trip.from));\n  print(Month.from(from(trip.to)) == Option.None);")), "4\nfalse\n");
    let variant = "enum Side {\n  from,\n  to,\n}\n\nfn is_from(side: Side) -> Bool {\n  return side == Side.from;\n}\n\n";
    prints("name-variant", &format!("{start}{variant}{}", main_with("  print(is_from(Side.from));\n  print(is_from(Side.to));\n  print(Month.from(13) == Option.None);")), "true\nfalse\ntrue\n");
    let parameter = "fn later(from: Int) -> Option<Month> {\n  return Month.from(from + 1);\n}\n\n";
    prints("name-variable", &format!("{start}{parameter}{}", main_with("  let trip = Trip { from: 12, to: 4 };\n  let from = Month.from(trip.from);\n  print(from == Option.None);\n  print(later(trip.from) == Option.None);")), "false\ntrue\n");
}

#[test]
fn a_type_of_another_file() {
    let dir = folder("files");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).expect("writable");
    write("dates.vet", "const LAST = 12;\n\npub type Month = Int where self >= 1 && self <= LAST;\n\ntype Hidden = Int where self > 0;\n\npub fn from(n: Int) -> Int {\n  return n % 100 * 2;\n}\n\npub fn named(n: Int) -> Int\n  requires Month.from(n) != Option.None\n{\n  return n;\n}\n\npub fn shown(n: Int) -> Int\n  requires Hidden.from(n) != Option.None\n{\n  return n;\n}\n");
    write("main.vet", "use dates;\n\nfn or(o: Option<dates.Month>) -> Int {\n  return match o { Option.Some { value } => value, Option.None => 0 };\n}\n\npub fn main()\n  effects Console\n{\n  print(or(dates.Month.from(dates.from(6))));\n  print(or(dates.Month.from(dates.from(7))));\n}\n");
    let want = ("12\n0\n".to_string(), String::new(), 0);
    for args in [&["run", "main.vet"][..], &["run", "--release", "main.vet"]] {
        assert_eq!(end(&vet(&dir, args)), want);
    }
    for args in [&["build", "main.vet", "-o", "t"][..], &["build", "--quick", "main.vet", "-o", "t"]] {
        assert_eq!(end(&vet(&dir, args)), (String::new(), String::new(), 0), "{args:?}");
        assert_eq!(end(&Command::new(dir.join("t")).output().expect("it starts")), want, "{args:?}");
    }
    assert_eq!(interpreted(&dir, "main.vet", vec![]).expect("it ends"), want);
    assert!(text(&vet(&dir, &["check", "main.vet"]).stdout).ends_with(": no problems\n"));
    let f = |body: &str, wanted: &[&str]| {
        write("user.vet", &format!("use dates;\n\nfn f(n: Int) -> Bool {{\n  return {body};\n}}\n"));
        let out = vet(&dir, &["check", "user.vet"]);
        let out = text(&out.stdout) + &text(&out.stderr);
        assert!(wanted.iter().all(|w| out.contains(w)) && out.matches("error").count() == 1, "{body}\n{out}");
    };
    write("short.vet", "use dates as d;\n\npub fn main()\n  effects Console\n{\n  print(d.Month.from(d.from(6)) != Option.None);\n  print(d.Month.from(d.from(7)) != Option.None);\n}\n");
    assert_eq!(end(&vet(&dir, &["run", "short.vet"])), ("true\nfalse\n".to_string(), String::new(), 0));
    // A `use` line that only this call needs is used.
    write("user.vet", "use dates;\n\nfn f(n: Int) -> Bool {\n  return dates.Month.from(n) != Option.None;\n}\n");
    assert!(text(&vet(&dir, &["check", "user.vet"]).stdout).ends_with(": no problems\n"));
    f("dates.Hidden.from(n) != Option.None", &["error C023", "`pub type Hidden` on line 5"]);
    // A caller must be able to check the contract itself.
    f("dates.shown(n) == n", &["error C023: `dates.shown` shows `Hidden`, which is private in `dates.vet`"]);
    f("dates.named(n) == n", &["error R012", "check `dates.Month.from(n) != Option.None` before the call"]);
    f("dates.Month.try_from(n) != Option.None", &["error C001: only a function name can be called", "fix       write `dates.Month.from(n)`"]);
    f("!dates.Month.is_valid(n)", &["error C001", "fix       write `(dates.Month.from(n) != Option.None)`"]);
    f("dates.Month::from(n) != Option.None", &["error C001: Vet has no `::`", "fix       write `dates.Month.from(n)`"]);
    f("n in dates.Month", &["error C001", "fix       write `dates.Month.from(n) != Option.None`"]);
    f("n is dates.Month", &["error C001: Vet has no `is`", "fix       write `dates.Month.from(n) != Option.None`"]);
    f("dates.Week.from(n) != Option.None", &["error C002: unknown type `dates.Week`"]);
    f("Month.from(n) != Option.None", &["error C002: unknown type `Month`", "fix       write `dates.Month`"]);
    f("match dates.Month(n)? { 1 => true, _ => false }", &["error C003", "fix       write `match dates.Month.from(n) { Option.Some { value } => value, Option.None => .. }`"]);
}

/// The parser sees `geo.Point::new(1)` and does not know whether the type is a limit, a struct or an
/// enum. So no fix may speak of a limit before the type checker has looked.
#[test]
fn another_type_of_another_file_gets_no_fix_for_a_limit() {
    let dir = folder("other-types");
    std::fs::write(dir.join("geo.vet"), "pub struct Point {\n  x: Int,\n}\n\npub enum Kind {\n  A,\n  B,\n}\n\npub type Month = Int where self >= 1 && self <= 12;\n").expect("writable");
    for (body, message, fix) in [
        ("let p = geo.Point::new(1);", "Vet has no `::`", "write `geo.Point { x: .. }`"),
        ("let p = geo.Point::from(1);", "Vet has no `::`", "write `geo.Point { x: .. }`"),
        ("let p = geo.Point.from(1);", "only a function name can be called", "write `geo.Point { x: .. }`"),
        ("let p = geo.Kind::parse(n);", "Vet has no `::`", ""),
        ("let p = geo.Month::new(n);", "Vet has no `::`", "write `geo.Month(n)`, or `geo.Month.from(n)` if the number can be outside the limit"),
        ("let p = geo.Month::try_from(n);", "Vet has no `::`", "write `geo.Month.from(n)`"),
        ("let p = !geo.Month::is_valid(n);", "Vet has no `::`", "write `(geo.Month.from(n) != Option.None)`"),
        ("let p = k is geo.Kind.A;", "", ""),
    ] {
        std::fs::write(dir.join("t.vet"), format!("use geo;\n\nfn f(n: Int, k: geo.Kind) -> Int {{\n  {body}\n  return n;\n}}\n")).expect("writable");
        let out = vet(&dir, &["check", "t.vet"]);
        let out = text(&out.stdout) + &text(&out.stderr);
        assert!(out.matches("error C").count() == 1 && out.contains(&format!("error C001: {message}")), "{body}\n{out}");
        assert!(if fix.is_empty() { !out.contains("  fix ") } else { out.contains(&format!("  fix       {fix}\n")) }, "{body}\n{out}");
    }
}

#[test]
fn it_has_one_form() {
    for (written, want) in [
        ("fn f(n:Int)->Bool{return Month . from( n )==Option.None;}", "fn f(n: Int) -> Bool {\n  return Month.from(n) == Option.None;\n}\n"),
        ("fn f(n:Int)->Bool{return (Month.from((n+1)))!=Option.None;}", "fn f(n: Int) -> Bool {\n  return Month.from(n + 1) != Option.None;\n}\n"),
    ] {
        let once = format(&parse(&Source::new("t.vet", written)).expect("it parses"));
        assert_eq!(once, want);
    }
    let long = format!("fn f(n: Int) -> Option<Month> {{\n  return Month.from({});\n}}\n", (100..130).map(|n| format!("n * {n}")).collect::<Vec<_>>().join(" + "));
    let once = format(&parse(&Source::new("t.vet", &long)).expect("it parses"));
    assert!(once.lines().count() > 3 && once.lines().all(|l| l.len() <= 120), "{once}");
    assert_eq!(format(&parse(&Source::new("t.vet", &once)).expect("it parses")), once);
}

// ---------------------------------------------------------------- reports

/// What an agent writes, the message, the fix, and the output for 12 and 13 after the code of the fix
/// stands in its place. `..` in a fix is for the author, who writes 7 here. The value is printed by
/// the template `print(@)`, or by another one that has `@`.
const FIXES: [(&str, &str, &str, &str, &str); 37] = [
    (SHOWN, "Month.try_from(n)", "only a function name can be called", "write `Month.from(n)`", "12 7"),
    (SHOWN, "Month.try(n)", "only a function name can be called", "write `Month.from(n)`", "12 7"),
    (SHOWN, "Month.parse(n)", "only a function name can be called", "write `Month.from(n)`", "12 7"),
    (SHOWN, "Month::try_from(n)", "Vet has no `::`", "write `Month.from(n)`", "12 7"),
    (SHOWN, "Month::from(n)", "Vet has no `::`", "write `Month.from(n)`", "12 7"),
    ("print(@);", "Month.is_valid(n)", "only a function name can be called", "write `Month.from(n) != Option.None`", "true false"),
    ("print(@);", "Month.contains(n + 1)", "only a function name can be called", "write `Month.from(n + 1) != Option.None`", "false false"),
    ("print(!@);", "Month.contains(n)", "only a function name can be called", "write `(Month.from(n) != Option.None)`", "false true"),
    ("print(@ == true);", "Month.contains(n)", "only a function name can be called", "write `(Month.from(n) != Option.None)`", "true false"),
    ("print(!@);", "Month::is_valid(n)", "Vet has no `::`", "write `(Month.from(n) != Option.None)`", "false true"),
    ("if @ { print(1); } else { print(0); }", "n is Month", "Vet has no `is`", "write `Month.from(n) != Option.None`", "1 0"),
    ("if @ { print(1); } else { print(0); }", "n is not Month", "Vet has no `is`", "write `Month.from(n) == Option.None`", "0 1"),
    ("if @ { print(1); } else { print(0); }", "n in Month", "`in` stands only in a `for`", "write `Month.from(n) != Option.None`", "1 0"),
    ("if @ { print(1); } else { print(0); }", "n not in Month", "`in` stands only in a `for`", "write `Month.from(n) == Option.None`", "0 1"),
    ("print(n > 3 && @);", "n in Month", "`in` stands only in a `for`", "write `Month.from(n) != Option.None`", "true false"),
    ("print(!(@));", "n in Month", "`in` stands only in a `for`", "write `Month.from(n) != Option.None`", "false true"),
    ("print(@);", "Month(n)?", "`?` must directly follow a call", "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`: `Month(n)` cannot fail, and a number outside the limit is a bug", "12 7"),
    ("print(@);", "Month(n) catch { _ => 7 }", "`catch` must directly follow a call", "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`: `Month(n)` cannot fail, and a number outside the limit is a bug", "12 7"),
    ("let value = 1; print(@ + value);", "Month(n)?", "`?` must directly follow a call", "write `match Month.from(n) { Option.Some { value: x } => x, Option.None => .. }`: `Month(n)` cannot fail, and a number outside the limit is a bug", "13 8"),
    ("print(@);", "Month.from(n)?", "`Month.from` cannot fail, so `?` has nothing to handle", "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`", "12 7"),
    ("print(@);", "Month.from(n) catch { _ => 7 }", "`Month.from` cannot fail, so `catch` has nothing to handle", "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`", "12 7"),
    ("print(given(@));", "Month.from(n)", "expected `Month`, found `Option<Month>`", "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`", "12 7"),
    ("print(@ + 1);", "Month.from(n)", "`+` needs the same type on both sides, found `Option<Month>` and `Int`", "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`", "13 8"),
    ("print(1 < @);", "Month.from(n)", "`<` needs the same type on both sides, found `Int` and `Option<Month>`", "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`", "true true"),
    ("if Month.from(n) == @ { print(1); } else { print(0); }", "3", "`==` needs the same type on both sides, found `Option<Month>` and `Int`", "write `(Option.Some { value: Month(3) })`", "0 0"),
    ("print(Month.from(12) == @);", "k", "`==` needs the same type on both sides, found `Option<Month>` and `Int`", "write `Month.from(k)`", "true false"),
    ("print(months(@));", "Day.from(n)", "expected `Option<Month>`, found `Option<Day>`", "write `match Day.from(n) { Option.Some { value: v } => Month.from(v), Option.None => Option<Month>.None }`", "12 7"),
    ("if @ { print(1); } else { print(0); }", "!n in Month", "`in` stands only in a `for`", "write `Month.from(n) == Option.None`", "0 1"),
    ("if @ { print(1); } else { print(0); }", "!n is not Month", "Vet has no `is`", "write `Month.from(n) != Option.None`", "1 0"),
    ("print(@);", "Month.from(n).is_some()", "only a function name can be called", "write `Month.from(n) != Option.None`", "true false"),
    ("print(@);", "Month.from(n).unwrap_or(7)", "only a function name can be called", "write `match Month.from(n) { Option.Some { value } => value, Option.None => 7 }`, and for an owned value write `take value`", "12 7"),
    ("print(ints(@));", "Month.from(n)", "expected `Option<Int>`, found `Option<Month>`", "write `match Month.from(n) { Option.Some { value: v } => Option.Some { value: Int(v) }, Option.None => Option<Int>.None }`", "12 7"),
    ("print(Month.from(@) == Option.None);", "to_float(n)", "expected `Int`, found `Float`", "write `to_int(..)`", ""),
    ("print(@);", "Int.from(Month(3))", "only a function name can be called", "write `Int(Month(3))`", "3 3"),
    ("print(@);", "Text.from(n)", "only a function name can be called", "write `to_text(n)`", "12 13"),
    ("print(@);", "Float.from(n) > 12.5", "only a function name can be called", "write `to_float(n)`", ""),
    (SHOWN, "Month.from(edit n)", "`Month.from` does not change `n`", "remove `edit`", ""),
];

const SHOWN: &str = "print(match @ { Option.Some { value } => Int(value), Option.None => 7 });";

#[test]
fn each_fix_runs_right() {
    let program = |template: &str, x: &str| {
        let line = template.replace('@', x);
        format!("{MONTH}type Day = Int where self >= 1 && self <= 31;\n\nfn months(o: Option<Month>) -> Int {{\n  return match o {{ Option.Some {{ value }} => value, Option.None => 7 }};\n}}\n\nfn given(m: Month) -> Int {{\n  return m;\n}}\n\nfn ints(o: Option<Int>) -> Int {{\n  return match o {{ Option.Some {{ value }} => value, Option.None => 7 }};\n}}\n\nfn show(k: Int)\n  effects Console\n{{\n  var n = k;\n  n = n + 0;\n  {line}\n}}\n\n{}", main_with("  show(12);\n  show(13);"))
    };
    for_all(&FIXES.iter().enumerate().collect::<Vec<_>>(), |(i, (template, written, message, fix, want))| {
        let text = program(template, written);
        let r = check(&text);
        assert!(r.len() == 1 && r[0].message == *message, "{r:#?}\n{text}");
        let found = r[0].fix.as_deref().unwrap_or("");
        assert_eq!(found, *fix, "{text}");
        if want.is_empty() {
            // Not one piece of code in the place of the whole text.
            return;
        }
        let code = found.strip_prefix("write `").and_then(|f| f.split('`').next()).expect("code").replace("..", "7");
        let (out, err) = assert_same(&format!("fix-{i}"), &program(template, &code));
        assert_eq!((out.trim_end().replace('\n', " ").as_str(), err.as_str()), (*want, ""), "{code}");
    });
}

/// The website shows a program with a limit beside its real report.
#[test]
fn the_website_shows_the_report_of_today() {
    let page = std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("site/index.html")).expect("the page");
    let section = page.split("<section id=\"limits\">").nth(1).and_then(|s| s.split("</section>").next()).expect("the section");
    let plain = |html: &str| {
        let text: String = html.split('<').enumerate().map(|(i, part)| if i == 0 { part } else { part.split_once('>').expect("a tag").1 }).collect();
        text.replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")
    };
    let boxes: Vec<String> = section.split("<pre ").skip(1).map(|p| plain(&format!("<pre {}", p.split("</pre>").next().expect("its end")))).collect();
    let [code, report] = &boxes[..] else { panic!("a program and its report: {boxes:?}") };
    let dir = folder("website");
    std::fs::write(dir.join("months.vet"), format!("{code}\n")).expect("writable");
    let out = text(&vet(&dir, &["check", "months.vet"]).stdout);
    // The page sets the labels with a style and not with spaces.
    let without_spaces = |s: &str| s.split_whitespace().collect::<String>();
    assert_eq!(without_spaces(report), without_spaces(&out));
}

/// Both ways are right after `new`, and only the author knows whether the number can be outside.
#[test]
fn a_constructor_has_two_forms() {
    let fix = "write `Month(n)`, or `Month.from(n)` if the number can be outside the limit";
    for (call, message) in [("Month.new(n)", "only a function name can be called"), ("Month::new(n)", "Vet has no `::`")] {
        only(&format!("{MONTH}fn f(n: Int) -> Month {{ return {call}; }}"), ("C001", message, fix));
    }
}

#[test]
fn mistakes_in_the_call() {
    let mistake = |body: &str, code: &str, message: &str, fix: &str| only(&format!("{MONTH}struct Point {{ x: Int }}\nenum Kind {{ A }}\nfn same<T>(take x: T) -> T {{ return x; }}\nfn f(edit n: Int, x: Float, o: Option<Int>) {{ {body} }}"), (code, message, fix));
    let one = "write `Month.from(x)` with one number";
    mistake("let m = Month.from();", "C003", "`Month.from(..)` takes 1 argument, found 0", one);
    mistake("let m = Month.from(n, 2);", "C003", "`Month.from(..)` takes 1 argument, found 2", one);
    mistake("let m = Month.from(edit n);", "C021", "`Month.from` does not change `n`", "remove `edit`");
    mistake("let m = Month.from(x);", "C003", "expected `Int`, found `Float`", "write `to_int(x)`");
    mistake("let m = Month.from(o);", "C003", "expected `Int`, found `Option<Int>`", "write `match o { Option.Some { value } => value, Option.None => .. }`");
    mistake("let m = Month.from(\"3\");", "C003", "expected `Int`, found `Text`", "write `'3'`");
    mistake("let m = Month.from(what);", "C002", "unknown name `what`", "");
    mistake("let m = Mont.from(n);", "C002", "unknown type `Mont`", "did you mean `Month`?");
    mistake("let m = Point.from(n);", "C001", "only a function name can be called", "write `Point { x: .. }`");
    mistake("let m = Kind.from(n);", "C001", "only a function name can be called", "");
    mistake("let m = Bool.from(n);", "C001", "only a function name can be called", "");
    mistake("let m = Month.from(Option.None);", "C003", "expected `Int`, found `Option.None`", "if this can be missing, give it the type `Option<Int>` and write `Option.None`");
    // A mistake in the argument is the only report, whatever stands around the call.
    for around in ["let m = @;", "if @ == Option.None { }", "let k = match @ { Option.Some { value } => value, Option.None => 1 };", "let k = list [@, Month.from(1)];", "let k = same(@);"] {
        for (argument, code) in [("Option.None", "C003"), ("list []", "C019"), ("map []", "C019"), ("null", "C002"), ("nothing()", "C003"), ("same(Option.None)", "C003"),("edit k", "C021")] {
            let r = check(&format!("{MONTH}fn nothing() {{ }}\nfn same<T>(take x: T) -> T {{ return x; }}\nfn f(edit k: Int) {{ {} }}", around.replace('@', &format!("Month.from({argument})")).replace("let k", "let j")));
            assert!(r.len() == 1 && r[0].code == code, "{around} {argument}\n{r:#?}");
        }
    }
    let r = check(&format!("{MONTH}type Other = Int where Month.from(self) > 0;"));
    assert!(r.len() == 1 && r[0].message.starts_with("a limit cannot call a function"), "{r:#?}");
    only(&format!("{MONTH}fn f<T>(take x: T, n: Int) {{ let m = T.from(n); }}"), ("C001", "only a function name can be called", ""));
}

// ---------------------------------------------------------------- generated inputs

fn with_seed(name: &str, code: &str, seed: u64) -> String {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let out = vet(&dir, &["check", "t.vet", "--seed", &seed.to_string()]);
    text(&out.stdout) + &text(&out.stderr)
}

/// A bug behind each of the two answers, with each seed. The last limits have known numbers on one
/// side only through the search for samples.
#[test]
fn the_inputs_reach_both_answers() {
    let limits = ["self >= 1 && self <= 12", "self >= 40000 && self <= 40001", "self == 123456789", "self != 123456789", "self >= 0", "self >= 5000000000 && self < 5000000010", "self % 1000 == 7 && self > 0", "self * self == 1234321 && self > 0", "self / 1000003 == 77 && self % 1000003 == 5 && self >= 77000000 && self <= 77065535", "self * 3 > 60000 && self * 3 < 60100 && self >= 0 && self <= 65535", "self * self < 1000000"];
    for_all(&limits.iter().enumerate().collect::<Vec<_>>(), |(i, limit)| {
        for (k, arms) in ["Option.Some { value } => 1 / (value - value), Option.None => 1", "Option.Some { value } => 1, Option.None => 1 / (n - n)"].iter().enumerate() {
            let code = format!("type A = Int where {limit};\n\nfn f(n: Int) -> Int {{\n  return match A.from(n) {{ {arms} }};\n}}\n");
            for seed in 0..12 {
                let out = with_seed(&format!("both-{i}-{k}-{seed}"), &code, seed);
                assert!(out.contains("error R002"), "{limit}, arm {k}, seed {seed}: {out}");
            }
        }
    });
}

/// The same where the function with the bug does not ask itself, and where the type is in another
/// file. Nearly no number is inside, so only the literals of the limit lead there.
#[test]
fn the_inputs_reach_a_question_far_away() {
    let limit = "pub type A = Int where self == 123456789;\n\npub fn given(n: Int) -> Int\n  requires A.from(n) == Option.None\n{\n  return 1;\n}\n";
    for (i, (main, code)) in [
        ("fn f(n: Int) -> Int {\n  return given(n);\n}\n", "R012"),
        ("fn f(n: Int) -> Int\n  requires A.from(n) != Option.None\n{\n  return 1 / (n - n);\n}\n", "R002"),
        ("fn f(n: Int) -> Int\n  ensures A.from(result) == Option.None\n{\n  return n;\n}\n", "R013"),
        ("fn f(read all: List<Int>) -> Int {\n  for n in all {\n    if A.from(n) != Option.None {\n      return 1 / (n - n);\n    }\n  }\n  return 1;\n}\n", "R002"),
    ].iter().enumerate() {
        for seed in 0..8 {
            let one = with_seed(&format!("far-{i}-{seed}"), &format!("{limit}\n{main}"), seed);
            assert!(one.contains(&format!("error {code}")), "{main}seed {seed}: {one}");
            let dir = folder(&format!("far-files-{i}-{seed}"));
            std::fs::write(dir.join("unit.vet"), limit).expect("writable");
            std::fs::write(dir.join("t.vet"), format!("use unit;\n\n{}", main.replace("given(", "unit.given(").replace("A.from", "unit.A.from"))).expect("writable");
            let two = text(&vet(&dir, &["check", "t.vet", "--seed", &seed.to_string()]).stdout);
            assert!(two.contains(&format!("error {code}")), "{main}seed {seed}: {two}");
        }
    }
}

/// Every number is inside, so the test in C does not look at it. Clang must not complain.
#[test]
fn a_limit_that_each_number_meets() {
    let code = format!("type A = Int where self < 0 || self >= 0;\n\nfn number(n: Int) -> Int {{\n  return n;\n}}\n\n{}", main_with("  print(A.from(number(-5)) != Option.None);\n  print(A.from(number(5)) == (Option.Some { value: 5 }));"));
    prints("each-number", &code, "true\ntrue\n");
}

/// No condition stops the program: `from` has no bug of its own.
#[test]
fn it_never_stops() {
    for (i, (limit, _)) in limits().iter().enumerate() {
        let code = format!("type A = Int where {limit};\n\nfn f(n: Int, read all: List<Int>) -> Int {{\n  var found = 0;\n  for x in all {{\n    if A.from(x) != Option.None {{\n      found = found + 1;\n    }}\n  }}\n  return match A.from(n) {{ Option.Some {{ value }} => found, Option.None => -1 }};\n}}\n");
        let out = with_seed(&format!("never-{i}"), &code, i as u64);
        assert!(out.ends_with(": no problems\n"), "{limit}: {out}");
    }
}
