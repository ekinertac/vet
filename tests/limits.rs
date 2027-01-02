// Tests for limited types, `type Month = Int where self >= 1 && self <= 12;`: their form, their
// messages, the check at each place that stores a number, what `vet check` generates for them, and
// that no old result and no old part of a program outlives a change of a limit.
//
// Uses `tests/common`. `src/limits.rs` has the meaning of a limit and its own tests for the range.
//
// - `PLACES` is the list of all places where a number can get a limited type. A new way to store or
//   to pass a value needs a line there.
// - `random_limits` writes programs that store numbers in all kinds of values, and compares both
//   engines with a plain model in this file. `VET_LIMIT_SEEDS=2000 cargo test --release --test limits
//   random_limits` runs longer.

mod common;

use common::*;
use std::path::Path;
use vet::format::format;
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::types::check_types;

const MONTH: &str = "type Month = Int where self >= 1 && self <= 12;\ntype Day = Int where self >= 1 && self <= 31;\n";

// ---------------------------------------------------------------- the checker

fn check(text: &str) -> Vec<Report> {
    let src = Source::new("t.vet", text);
    let found = match parse(&src) {
        Err(reports) => reports,
        Ok(ast) => check_types(&ast).err().unwrap_or_default(),
    };
    found.into_iter().map(|r| with_lines(r, &src)).collect()
}

fn right(text: &str) {
    let r = check(text);
    assert!(r.is_empty(), "expected no errors, got {r:#?}\n{text}");
}

/// The only report of a program: its code, message and fix.
fn only(text: &str, want: (&str, &str, &str)) {
    let r = check(text);
    assert_eq!(r.len(), 1, "expected one report, got {r:#?}\n{text}");
    assert_eq!((r[0].code, r[0].message.as_str(), r[0].fix.as_deref().unwrap_or("")), want, "\n{text}");
}

fn mistake(functions: &str, message: &str, fix: &str) {
    only(&format!("{MONTH}{functions}"), ("C003", message, fix));
}

#[test]
fn a_limit_has_one_form() {
    for (written, want) in [
        ("type  Month=Int where self>=1&&self<=12 ;", "type Month = Int where self >= 1 && self <= 12;\n"),
        ("pub type Even=Int where (self%2)==0;", "pub type Even = Int where self % 2 == 0;\n"),
        ("type A = Int where self > 0; // why\n\n\ntype B = Int where !(self == 0);", "type A = Int where self > 0; // why\n\ntype B = Int where !(self == 0);\n"),
        ("type A = Int where self > 0;\ntype B = Int where self > 1;\nfn f() { }", "type A = Int where self > 0;\ntype B = Int where self > 1;\n\nfn f() {}\n"),
    ] {
        let once = format(&parse(&Source::new("t.vet", written)).expect("it parses"));
        assert_eq!(once, want);
        assert_eq!(format(&parse(&Source::new("t.vet", &once)).expect("it parses")), once);
    }
    // A condition that is too long for one line.
    let long = format!("type Code = Int where {};\n", (100..115).map(|n| format!("self == {n}")).collect::<Vec<_>>().join(" || "));
    let once = format(&parse(&Source::new("t.vet", &long)).expect("it parses"));
    assert!(once.lines().count() > 1 && once.lines().all(|l| l.len() <= 120), "{once}");
    assert_eq!(format(&parse(&Source::new("t.vet", &once)).expect("it parses")), once);
    right(&once);
}

/// `type` and `self` are words only where a limited type stands.
#[test]
fn the_words_stay_names() {
    right("struct S { type: Int }\nfn type(self: Int) -> Int { return S { type: self }.type; }\nfn f() -> Int { let self = type(1); return self; }");
}

#[test]
fn what_a_limit_can_say() {
    right("const LAST = 12;\nconst IS_NEW = true;\ntype A = Int where self >= 1 && self <= LAST || IS_NEW && self == -LAST * 2;\nfn f() -> A { return -24; }");
    right("type Letter = Int where self >= 'a' && self <= 'z';\nfn f() -> Letter { return 'q'; }");
    right("type Even = Int where self % 2 == 0;\ntype Square = Int where self * self <= 100 && !(self == 0);\nfn f(e: Even) -> Square { return -10; }");
    let example = "self >= 1 && self <= 12";
    for (limit, code, message, fix) in [
        ("Text where self != \"\"", "C003", "only an `Int` can have a limit, not `Text`", "write `Int`. For another type, check the value with `requires` in the functions that take it"),
        ("Int where self > 5 && self < 3", "C003", "no number is inside this limit: self > 5 && self < 3", "write a condition that some number fulfills, such as `self >= 1 && self <= 12`"),
        ("Int where self * self == 3 && self > 0 && self < 9", "C003", "no number is inside this limit: self * self == 3 && self > 0 && self < 9", "write a condition that some number fulfills, such as `self >= 1 && self <= 12`"),
        ("Int where self * self == 1000003", "C003", "no number was found that is inside this limit: self * self == 1000003", "add a range to the condition, such as `self >= 0 && self <= 1000`"),
        ("Int where self > 9223372036854775807", "C003", "no number is inside this limit: self > 9223372036854775807", "write a condition that some number fulfills, such as `self >= 1 && self <= 12`"),
        ("Int where 3 > 2", "C003", "the limit says nothing about the value, which is `self`", &format!("write it with `self`, such as `{example}`")),
        ("Int where self + 1", "C003", "a limit is a condition, found a number", &format!("compare it, such as `{example}`")),
        ("Int where value >= 1", "C002", "unknown name `value`", "write `self` for the value"),
        ("Int where self > 9223372036854775807 + 1", "C003", "overflow: this does not fit in an `Int`", ""),
        ("Int where self / 0 > 1", "C003", "division by zero", ""),
        ("Int where abs(self) > 1", "C003", "a limit cannot call a function: a limit has `self`, numbers, constants, arithmetic, comparisons, `&&`, `||` and `!`", "check this with `requires` in the functions that take the value"),
        ("Int where self > 1.5", "C003", "a limit compares `Int` numbers: a limit has `self`, numbers, constants, arithmetic, comparisons, `&&`, `||` and `!`", "write an `Int`"),
    ] {
        only(&format!("type A = {limit};\nfn abs(n: Int) -> Int {{ return n; }}"), (code, message, fix));
    }
    only("type A = Int where self > 1;\ntype B = A where self > 3;", ("C003", "only an `Int` can have a limit, not `A`", "write `Int`, and the whole limit behind `where`"));
}

/// The name is one of the file, and nothing else can have it.
#[test]
fn a_name_is_declared_once() {
    let r = check("type A = Int where self > 1;\nstruct A { n: Int }");
    assert_eq!((r.len(), r[0].code), (1, "C010"), "{r:#?}");
    let r = check("type Int = Int where self > 1;");
    assert_eq!((r.len(), r[0].code), (1, "C010"), "{r:#?}");
    only(&format!("{MONTH}fn f(m: Mont) {{ }}"), ("C002", "unknown type `Mont`", "did you mean `Month`?"));
}

/// What an agent writes from habit. The last text is the program with the fix.
#[test]
fn habits_of_other_languages() {
    let limit = "self >= 1 && self <= 12";
    let month = format!("type Month = Int where {limit};");
    let f = |ty: &str, body: &str| format!("{month}\nfn f(n: Int, m: Month) -> {ty} {{ return {body}; }}");
    for (written, message, fix, after) in [
        ("type Id = Int;".to_string(), "another name for `Int` checks nothing, so Vet has none", format!("write `type Id = Int where {limit};` with the right limit, or write `Int` where you use `Id`"), format!("type Id = Int where {limit};")),
        ("type Name = Text;".to_string(), "another name for `Text` checks nothing, so Vet has none", "write `Text` where you use `Name`: only an `Int` can have a limit".to_string(), String::new()),
        ("newtype Month = Int;".to_string(), "Vet has no `newtype`", format!("write `{month}` with the right limit"), month.clone()),
        ("typedef Month int;".to_string(), "Vet has no `typedef`", format!("write `{month}` with the right limit"), month.clone()),
        ("struct Month(Int);".to_string(), "each field of a struct has a name", format!("write `{month}` with the right limit"), month.clone()),
        ("pub struct Month(pub i64);".to_string(), "each field of a struct has a name", format!("write `pub {month}` with the right limit"), format!("pub {month}")),
        ("struct Name(Text);".to_string(), "each field of a struct has a name", "write `struct Name { value: Text }`".to_string(), "struct Name { value: Text }".to_string()),
        ("type Month = 1..12;".to_string(), "the type of a number is `Int`, and its limit is a condition", format!("write `{month}`"), month.clone()),
        ("type Month = 1..=12;".to_string(), "the type of a number is `Int`, and its limit is a condition", format!("write `{month}`"), month.clone()),
        ("type Month = Int where self in 1..13;".to_string(), "`in` stands only in a `for`", "write `type Month = Int where self >= 1 && self < 13;`".to_string(), "type Month = Int where self >= 1 && self < 13;".to_string()),
        ("type Month Int where self > 0;".to_string(), "expected `=`, found `Int`", format!("write `{month}` with the right limit"), month.clone()),
        ("type S = struct { a: Int };".to_string(), "`type` is only for an `Int` with a limit", "write `struct S {`".to_string(), "struct S { a: Int }".to_string()),
        ("type S struct { a: Int }".to_string(), "`type` is only for an `Int` with a limit", "write `struct S {`".to_string(), "struct S { a: Int }".to_string()),
        ("type S = { a: Int };".to_string(), "`type` is only for an `Int` with a limit", "write `struct S {`".to_string(), "struct S { a: Int }".to_string()),
        (f("Int", "m as Int"), "Vet has no `as` for a value", "write `Int(m)` for a value with a limit, and `to_int(m)` for a `Float`".to_string(), f("Int", "Int(m)")),
        (f("Month", "n as Month"), "Vet has no `as` for a value", "write `Month(n)`".to_string(), f("Month", "Month(n)")),
        (f("Float", "n as Float"), "Vet has no `as` for a value", "write `to_float(n)`".to_string(), f("Float", "to_float(n)")),
        (f("Month", "Month::new(n + 1)"), "Vet has no `::`", "write `Month(n + 1)`".to_string(), f("Month", "Month(n + 1)")),
        (f("Month", "Month.new(n)"), "only a function name can be called", "write `Month(n)`".to_string(), f("Month", "Month(n)")),
        ("fn f(n: Int where n > 0) { }".to_string(), "a limit belongs to a declared type", "declare `type N = Int where self > 0;` and write `n: N`, or write `requires n > 0` in the signature".to_string(), "type N = Int where self > 0;\nfn f(n: N) { }\nfn g(n: Int) requires n > 0 { }".to_string()),
        ("fn f(the_day: Int where self > 0 && self < 32, b: Int) { }".to_string(), "a limit belongs to a declared type", "declare `type TheDay = Int where self > 0 && self < 32;` and write `the_day: TheDay`, or write `requires the_day > 0 && the_day < 32` in the signature".to_string(), "type TheDay = Int where self > 0 && self < 32;\nfn f(the_day: TheDay, b: Int) { }".to_string()),
        ("fn f() -> Int where self > 0 { return 1; }".to_string(), "a limit belongs to a declared type", "declare `type Result = Int where self > 0;` and write `-> Result`, or write `ensures result > 0` in the signature".to_string(), "type Result = Int where self > 0;\nfn f() -> Result { return 1; }\nfn g() -> Int ensures result > 0 { return 1; }".to_string()),
        ("struct D { month: Int where self > 0 && self < 13, day: Int }".to_string(), "a limit belongs to a declared type", "declare `type Month = Int where self > 0 && self < 13;` and write `month: Month`".to_string(), "type Month = Int where self > 0 && self < 13;\nstruct D { month: Month, day: Int }".to_string()),
        (format!("{month}\nfn f(n: Int) {{ let m: Month = n; }}"), "a local has no type annotation, its type is inferred", "write `let m = Month(n);`".to_string(), format!("{month}\nfn f(n: Int) {{ let m = Month(n); }}")),
        ("export type Month = Int where self > 0;".to_string(), "`pub` alone makes a name visible to other files", "write `pub type Month`".to_string(), "pub type Month = Int where self > 0;".to_string()),
    ] {
        only(&written, ("C001", message, &fix));
        right(&after);
    }
}

/// An `Int` and a limited value, where each of them can stand.
#[test]
fn a_limited_value_is_an_int_where_it_is_read() {
    right(&format!("{MONTH}
fn sum(n: Int) -> Int {{ return n; }}
fn f(m: Month, d: Day, read names: [Text; 13], read by: Map<Int, Int>) -> Int
  requires m < 13 && 5 > d && m + d > 0
  ensures result != m
{{
  let x = m + d * 2 - -m;
  if m == 3 || m < x {{ return sum(m); }}
  let name = copy(names[m]);
  let t = to_text(m);
  let r = to_float(m) * 1.5;
  let k = match m {{ 1 => 10, 2 | 3 => 20, _ => by[m] }};
  match d {{ 1 => {{ return 1; }} _ => {{ }} }}
  for i in m..d {{ return i; }}
  var n = 5;
  n = m;
  return [1, m, n][0] + len(list [0; m]);
}}"));
    // A value of the same type, and of another one on purpose.
    right(&format!("{MONTH}fn f(m: Month, d: Day) -> Month {{ let a = Month(d); let b = Day(m); var c = a; c = m; return Month(c); }}"));
}

#[test]
fn another_limited_type_is_a_mistake() {
    mistake("fn g(d: Day) { }\nfn f(m: Month) { g(m); }", "expected `Day`, found `Month`", "write `Day(m)`");
    mistake("fn f(m: Month) -> Day { return m; }", "expected `Day`, found `Month`", "write `Day(m)`");
    mistake("struct D { day: Day }\nfn f(m: Month) -> D { return D { day: m }; }", "expected `Day`, found `Month`", "write `Day(m)`");
    mistake("fn f(m: Month, take ds: List<Day>) { var all = take ds; push(edit all, m); }", "expected `Day`, found `Month`", "write `Day(m)`");
    mistake("fn f(m: Month, d: Day) -> Bool { return m == d; }", "`==` compares a `Month` with a `Day`", "if the numbers should be compared, write `Int(m) == Int(d)`");
    mistake("fn f(m: Month, d: Day) -> Bool { return m < d; }", "`<` compares a `Month` with a `Day`", "if the numbers should be compared, write `Int(m) < Int(d)`");
    mistake("fn f(m: Month, d: Day) -> [Month; 2] { return [m, d]; }", "expected `Month`, found `Day`", "write `Month(d)`");
    mistake("fn f(b: Bool, m: Month, d: Day) -> Int { return Int(match b { true => m, false => d }); }", "expected `Month`, found `Day`", "write `Month(d)`");
}

#[test]
fn a_number_in_the_source_is_checked_at_once() {
    let outside = |n: i64, near: i64| (format!("{n} is outside the limit of `Month`: self >= 1 && self <= 12"), format!("write a number inside the limit, such as `{near}`, or change the limit"));
    let (message, fix) = outside(13, 12);
    for code in [
        "fn f() -> Month { return 13; }",
        "fn g(m: Month) { }\nfn f() { g(13); }",
        "struct D { month: Month }\nfn f() -> D { return D { month: 13 }; }",
        "fn f() -> List<Month> { return list [1, 13]; }",
        "fn f() -> Int { return len(list<Month> [13; 2]); }",
        "fn f() -> [Month; 2] { return [13; 2]; }",
        "fn f() -> Map<Month, Text> { return map [13: \"\"]; }",
        "fn f() -> Option<Month> { return Option.Some { value: 13 }; }",
        "fn f() -> Month { return Month(13); }",
        "fn f(m: Month) { var n = m; n = 13; }",
        "const LATE = 13;\nfn f() -> Month { return LATE; }",
        "fn f(b: Bool) -> Month { return match b { true => 1, false => 13 }; }",
        "fn g(m: Month) -> Int { return m; }\nfn h() example g(13) == 1 { }",
    ] {
        mistake(code, &message, &fix);
    }
    let (message, fix) = outside(-4, 1);
    mistake("fn f() -> Month { return -4; }", &message, &fix);
    // It only compares, so nothing stores the number.
    right(&format!("{MONTH}fn f(m: Month) -> Bool {{ return m == 13; }}"));
}

/// `List<Month>` is no `List<Int>`: one of both could then get a number that the other refuses.
#[test]
fn values_with_limited_values_inside_are_not_converted() {
    let after = |functions: &str| right(&format!("{MONTH}{functions}"));
    mistake("fn g(read xs: List<Int>) { }\nfn f(read ms: List<Month>) { g(ms); }", "expected `List<Int>`, found `List<Month>`", "copy each number: write `var items = list<Int> [];` and `for x in ms { push(edit items, Int(x)); }` before it, and use `items`");
    after("fn g(read xs: List<Int>) { }\nfn f(read ms: List<Month>) { var items = list<Int> []; for x in ms { push(edit items, Int(x)); } g(items); }");
    mistake("fn g(a: [Month; 3]) { }\nfn f(a: [Int; 3]) { g(a); }", "expected `[Month; 3]`, found `[Int; 3]`", "copy each number: write `var items = [Month(a[0]); 3];` and `for i in 0..3 { items[i] = Month(a[i]); }` before it, and use `items`");
    after("fn g(a: [Month; 3]) { }\nfn f(a: [Int; 3]) { var items = [Month(a[0]); 3]; for i in 0..3 { items[i] = Month(a[i]); } g(items); }");
    mistake("fn f(o: Option<Int>) -> Option<Month> { return o; }", "expected `Option<Month>`, found `Option<Int>`", "write `match o { Option.Some { value: v } => Option.Some { value: Month(v) }, Option.None => Option<Month>.None }`");
    after("fn f(o: Option<Int>) -> Option<Month> { return match o { Option.Some { value: v } => Option.Some { value: Month(v) }, Option.None => Option<Month>.None }; }");
    mistake("fn g(read m: Map<Month, Int>) { }\nfn f(read m: Map<Int, Int>) { g(m); }", "expected `Map<Month, Int>`, found `Map<Int, Int>`", "copy each key and value into a new map in a loop");
}

#[test]
fn an_edit_takes_only_its_own_type() {
    mistake("fn g(edit n: Int) { }\nfn f(edit m: Month) { g(edit m); }", "expected `Int`, found `Month`", "write `var number = Int(m);` before it, `edit number` here, and `m = number;` after it");
    mistake("fn g(edit m: Month) { }\nfn f(edit n: Int) { g(edit n); }", "expected `Month`, found `Int`", "write `var number = Month(n);` before it, `edit number` here, and `n = number;` after it");
    right(&format!("{MONTH}fn g(edit n: Int) {{ }}\nfn f(edit m: Month) {{ var number = Int(m); g(edit number); m = number; }}"));
    right(&format!("{MONTH}fn g(edit m: Month) {{ }}\nfn f(edit n: Int) {{ var number = Month(n); g(edit number); n = number; }}"));
}

#[test]
fn conversions_with_mistakes() {
    mistake("fn f(x: Float) -> Month { return x; }", "expected `Month`, found `Float`", "write `to_int(x)`");
    mistake("fn f(x: Float) -> Month { return Month(x); }", "expected `Int`, found `Float`", "write `to_int(x)`");
    mistake("fn f(m: Month) -> Int { return to_int(m); }", "`to_int` takes a `Float`, and `m` is a whole number already", "write `Int(m)`");
    mistake("fn f(n: Int) -> Int { return Int(n); }", "`n` is already an `Int`", "write `n`");
    mistake("fn f(x: Float) -> Int { return Int(x); }", "`Int` is not a function", "write `to_int(..)`");
    mistake("fn f(m: Month) -> Text { return m; }", "expected `Text`, found `Month`", "write `to_text(m)`");
    mistake("fn f(m: Month) -> Float { return m; }", "expected `Float`, found `Month`", "write `to_float(m)`");
    mistake("fn f(n: Int) -> Option<Month> { return n; }", "expected `Option<Month>`, found `Int`", "write `Option.Some { value: Month(n) }`");
    mistake("fn f() -> Month { return Month(1, 2); }", "`Month(..)` takes 1 argument, found 2", "write `Month(x)` with one number");
    mistake("fn f() -> Int { return len(Month); }", "`Month` is a type, not a value", "write `Month(..)` with the number");
    mistake("fn f() -> Month { return Month { value: 1 }; }", "`Month` is not a struct", "write `Month(..)` with the number");
    only("type Code = Int where self >= 0;\nfn main() -> Code { return 0; }", ("C015", "`main` cannot have the result `Code`", "write `-> Int` for the exit code, from 0 to 255, or remove the result"));
}

/// Equal, ordered, and a key of a map, also inside a struct that is one.
#[test]
fn limited_types_work_as_type_arguments_and_keys() {
    right(&format!("{MONTH}struct Key {{ month: Month, day: Day }}
fn largest<T>(read items: List<T>) -> Option<T> where T: Order {{
  var best = Option<T>.None;
  for x in items {{
    let is_more = match best {{ Option.Some {{ value }} => x > value, Option.None => true }};
    if is_more {{ best = Option.Some {{ value: copy(x) }}; }}
  }}
  return best;
}}
fn has_it<T>(read items: List<T>, read x: T) -> Bool where T: Equal {{
  for y in items {{ if x == y {{ return true; }} }}
  return false;
}}
fn f(read ms: List<Month>, read m: Map<Key, Int>, read n: Map<Month, Text>) -> Int {{
  if has_it(ms, 3) && has(n, 4) {{ return m[Key {{ month: 1, day: 2 }}]; }}
  return match largest(ms) {{ Option.Some {{ value }} => value, Option.None => 0 }};
}}"));
}

// ---------------------------------------------------------------- files

/// Writes the files and returns what `vet check` prints, without `replay` lines.
fn checked(dir: &Path, files: &[(&str, &str)], start: &str) -> String {
    for (name, text) in files {
        std::fs::write(dir.join(name), text).expect("writable");
    }
    let out = vet(dir, &["check", start]);
    text(&out.stdout).lines().filter(|l| !l.starts_with("  replay")).collect::<Vec<_>>().join("\n") + &text(&out.stderr)
}

#[test]
fn a_limited_type_of_another_file() {
    let dir = folder("files");
    let dates = "const LAST = 12;\n\npub type Month = Int where self >= 1 && self <= LAST;\n\ntype Hidden = Int where self > 0;\n\npub fn first() -> Month {\n  return 1;\n}\n";
    let user = "use dates;\n\nfn of(n: Int) -> dates.Month {\n  return n;\n}\n\nfn to(m: dates.Month) -> Int {\n  return dates.Month(Int(m));\n}\n\nfn next() -> Int {\n  var m = dates.first();\n  m = m + 20;\n  return m;\n}\n";
    let out = checked(&dir, &[("dates.vet", dates), ("user.vet", user)], "user.vet");
    assert!(out.contains("error R019: 0 is outside the limit of `dates.Month`: self >= 1 && self <= LAST\n  at        user.of, line 4: n\n"), "{out}");
    assert!(out.contains("error R019: 21 is outside the limit of `dates.Month`: self >= 1 && self <= LAST\n  at        user.next, line 13: m + 20\n"), "{out}");
    assert!(out.contains("fix       `m` is a `dates.Month`, because its first value is one. If it must hold other numbers, start it with `var m = Int(..)`."), "{out}");
    assert_eq!(out.matches("error").count(), 2, "{out}");
    let out = checked(&dir, &[("user.vet", "use dates;\n\nfn f(m: dates.Hidden) -> Int {\n  return m;\n}\n")], "user.vet");
    assert!(out.contains("error C023") && out.contains("pub type Hidden"), "{out}");
    let out = checked(&dir, &[("user.vet", "use dates;\n\nfn f() -> dates.Month {\n  return 13;\n}\n")], "user.vet");
    assert!(out.contains("error C003: 13 is outside the limit of `dates.Month`: self >= 1 && self <= LAST"), "{out}");
}

// ---------------------------------------------------------------- each place that stores a number

const WORLD: &str = "struct Date {
  month: Month,
  year: Int,
}

struct Box {
  month: Option<Month>,
}

enum Event {
  At { month: Month },
  Never,
}

error Bad {
  Wrong { month: Month },
  Other,
}

fn number(n: Int) -> Int {
  return n;
}

fn given(m: Month) -> Int {
  return m;
}

fn made(n: Int) -> Month {
  return n;
}

fn result_or_error(n: Int) -> Month
  errors Bad
{
  if n == 0 {
    fail Bad.Other;
  }
  return n;
}

fn failing(n: Int)
  errors Bad
{
  fail Bad.Wrong { month: n };
}

fn change(edit m: Month, n: Int) {
  m = n;
}

fn second<T>(read a: T, take b: T) -> T {
  return b;
}

fn add<T>(edit items: List<T>, take x: T) {
  push(edit items, take x);
}

fn set_first<T>(edit items: List<T>, take x: T) {
  items[0] = take x;
}
";

/// The statements that store `n`, which is 13, and the text that the report shows. `^` stands for
/// `blame caller`, as for a contract. A builtin has no signature that the author could change, so
/// the function that calls it has the blame, as for an index outside a list. A 12 goes through each of them, and the same statements print nothing.
const PLACES: [(&str, &str); 42] = [
    ("print(given(n));", "^n"),
    ("print(given(n + 0));", "^n + 0"),
    ("print(made(n));", "n"),
    ("print(result_or_error(n) catch { _ => 1 });", "n"),
    ("print(result_or_error(0) catch { _ => n });", "n"),
    ("failing(n) catch { _ => print(0) };", "n"),
    ("let d = Date { month: n, year: 1 }; print(d.month);", "n"),
    ("let e = Event.At { month: n }; match e { Event.At { month } => { print(month); } Event.Never => { } }", "n"),
    ("let b = Box { month: Option.Some { value: n } }; print(b.month == Option.None);", "n"),
    ("let o = Option<Month>.Some { value: n }; print(o == Option.None);", "n"),
    ("var m = Month(1); m = n; print(m);", "n"),
    ("var m = Month(1); m = m + n - 1; print(m);", "m + n - 1"),
    ("var d = Date { month: 1, year: 1 }; d.month = n; print(d.month);", "n"),
    ("var a = [Month(1), 2]; a[1] = n; print(a[1]);", "n"),
    ("var a = list<Month> [1, 2]; a[1] = n; print(a[1]);", "n"),
    ("var a = map<Int, Month> [1: 2]; a[1] = n; print(a[1]);", "n"),
    ("let a = [Month(1), n]; print(a[1]);", "n"),
    ("let a = [Month(n); 3]; print(a[1]);", "Month(n)"),
    ("let a = list<Month> [1, n]; print(a[1]);", "n"),
    ("let a = list<Month> [n; 3]; print(a[1]);", "n"),
    ("let a = map<Month, Int> [n: 1]; print(len(a));", "n"),
    ("let a = map<Int, Month> [1: n]; print(len(a));", "n"),
    ("var a = list<Month> []; push(edit a, n); print(a[0]);", "n"),
    ("var a = list<Month> []; insert(edit a, 0, n); print(a[0]);", "n"),
    ("var a = map<Month, Int> []; insert(edit a, n, 1); print(len(a));", "n"),
    ("var a = map<Int, Month> []; insert(edit a, 1, n); print(len(a));", "n"),
    ("let a = map<Month, Int> [12: 1]; print(has(a, n));", "n"),
    ("let a = map<Month, Int> [12: 1]; print(get(a, n) == Option.None);", "n"),
    ("let a = map<Month, Int> [12: 1]; print(a[n]);", "n"),
    ("var a = map<Month, Int> [12: 1]; a[n] = 2; print(a[12]);", "n"),
    ("var a = map<Month, Int> [12: 1]; remove(edit a, n); print(len(a));", "n"),
    ("var m = Month(1); change(edit m, n); print(m);", "n"),
    ("var d = Date { month: 1, year: 1 }; change(edit d.month, n); print(d.month);", "n"),
    ("let b = n > 0; let m = match b { true => Month(n), false => 1 }; print(m);", "Month(n)"),
    ("let b = n < 0; print(given(match b { true => 1, false => n }));", "n"),
    ("let b = n < 0; let m = match b { true => Month(1), false => n }; print(m);", "n"),
    ("let d = Day(n); print(given(Month(d)));", "Month(d)"),
    ("print(second(Month(1), n));", "^n"),
    ("var a = list<Month> []; add(edit a, n); print(a[0]);", "^n"),
    ("var a = list<Month> [1]; set_first(edit a, n); print(a[0]);", "^n"),
    ("let m = Month(number(n)); print(m);", "Month(number(n))"),
    ("let t = [[Month(1), 2], [3, n]]; print(t[1][1]);", "n"),
];

#[test]
fn each_place_has_its_check() {
    let program = |body: &str, n: i64| format!("{MONTH}{WORLD}\npub fn main()\n  effects Console\n{{\n  let n = number({n});\n  {body}\n}}\n");
    for_all(&PLACES.iter().enumerate().collect::<Vec<_>>(), |(i, (body, at))| {
        let (at, blame) = match at.strip_prefix('^') {
            Some(at) => (at, "  blame     caller\n"),
            None => (*at, "  blame     "),
        };
        let (out, err) = assert_same(&format!("place-{i}"), &program(body, 13));
        assert!(err.starts_with("error R019: 13 is outside the limit of `Month`: self >= 1 && self <= 12\n") && err.contains(&format!(": {at}\n")) && err.contains(blame), "{body}\n{err}");
        // The number is never seen.
        assert!(!out.contains("13"), "{body}\n{out}");
        assert_eq!(blame.contains("caller"), err.contains("blame     caller"), "{body}\n{err}");
        let (_, err) = assert_same(&format!("place-{i}-inside"), &program(body, 12));
        assert_eq!(err, "", "{body}");
    });
}

/// The value is checked when its turn comes, before the next argument runs.
#[test]
fn the_check_runs_in_its_turn() {
    let (out, err) = assert_same("turn", &format!("{MONTH}fn say(n: Int) -> Int\n  effects Console\n{{\n  print(n);\n  return n;\n}}\n\nfn two(a: Month, b: Month, c: Int) -> Int {{\n  return a + b + c;\n}}\n\n{}", main_with("  print(two(say(1), say(20), say(3)));")));
    assert_eq!(out, "1\n20\n");
    assert!(err.contains("  value     say(20) = 20\n"), "{err}");
    // A later argument changes the variable, and the checked number stays the old one.
    let (out, _) = assert_same("old-value", &format!("{MONTH}fn grow(edit n: Int) -> Int {{\n  n = n + 30;\n  return n;\n}}\n\nfn two(a: Month, b: Int) -> Int {{\n  return a * 1000 + b;\n}}\n\n{}", main_with("  var n = 5;\n  print(two(n, grow(edit n)));\n  var d = Day(5);\n  print(d);")));
    assert_eq!(out, "5035\n5\n");
}

/// The C text of a condition decides as `LimitDef::holds` does, also at the ends of an Int and where
/// the condition itself overflows or divides by zero.
#[test]
fn both_engines_decide_the_same() {
    let conditions = [
        "self >= -9223372036854775807 && self < 9223372036854775807",
        "self != 0",
        "self % 3 == 1 || self == 9",
        "self * self < 50",
        "100 / self > 20",
        "self != 0 && 100 / self > 20",
        "self % self == 0",
        "-self > 4",
        "self + 9223372036854775800 > 0",
        "self - 9 > self / 2",
        "!(self > 3 && self < 8) && !(self == 0 || self * 2 == -6)",
        "self / -1 > 0",
        "1 - self * (self - 2) >= 1 || self > 7 == true",
    ];
    let numbers = [i64::MIN, i64::MIN + 1, -100, -8, -7, -5, -4, -3, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 17, 18, 21, 9223372036854775800, i64::MAX - 1, i64::MAX];
    let conditions: Vec<String> = conditions.iter().filter(|c| check(&format!("type A = Int where {c};")).is_empty()).map(|c| c.to_string()).collect();
    assert_eq!(conditions.len(), 12, "only the last one compares a Bool");
    let text = |i: usize, n: i64| format!("type A = Int where {};\n\nfn number(n: Int) -> Int {{\n  return n;\n}}\n\n{}", conditions[i], main_with(&format!("  print(A(number({})));", if n == i64::MIN { "-9223372036854775807 - 1".to_string() } else { n.to_string() })));
    let mut inside = 0;
    for (i, condition) in conditions.iter().enumerate() {
        let declared = format!("type A = Int where {condition};\n");
        let p = program(&Source::new("t.vet", &declared));
        let limit = &p.limits[0];
        // One program for each condition, which stops at no number: `holds` says which are inside.
        let held: Vec<i64> = numbers.iter().copied().filter(|n| limit.holds(*n)).collect();
        inside += held.len();
        assert!(held.iter().all(|n| (limit.low..=limit.high).contains(n)), "{condition}");
        let shown = |n: i64| if n == i64::MIN { "-9223372036854775807 - 1".to_string() } else { n.to_string() };
        let body: Vec<String> = held.iter().map(|n| format!("  print(A(number({})));", shown(*n))).collect();
        let code = format!("{declared}\nfn number(n: Int) -> Int {{\n  return n;\n}}\n\n{}", main_with(&body.join("\n")));
        let (out, err) = assert_same(&format!("same-{i}"), &code);
        assert_eq!((out, err.as_str()), (held.iter().map(|n| format!("{n}\n")).collect::<String>(), ""), "{condition}");
        // And all others stop it.
        let outside: Vec<i64> = numbers.iter().copied().filter(|n| !limit.holds(*n)).collect();
        for_all(&outside.iter().step_by(outside.len() / 4 + 1).collect::<Vec<_>>(), |n| {
            let (_, err) = assert_same(&format!("other-{i}-{n}"), &text(i, **n));
            assert!(err.starts_with(&format!("error R019: {n} is outside the limit of `A`: {condition}\n")), "{err}");
        });
    }
    assert!(inside > 80, "{inside}");
}
