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
        ("Int where self * self == 1000003", "C003", "no number was found that is inside this limit: self * self == 1000003", "add `&& self >= a && self <= b` with a number inside the limit between `a` and `b`, and at most 65535 between them"),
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
    // The advice for a number that was not found: 77000236 is the only one.
    right("type A = Int where self / 1000003 == 77 && self % 1000003 == 5 && self >= 77000000 && self <= 77065535;\nfn f() -> A { return 77000236; }");
    for (word, symbol) in [("and", "&&"), ("or", "||")] {
        only(&format!("type A = Int where self >= 0 {word} self <= 100;"), ("C001", &format!("Vet has no `{word}`"), &format!("write `{symbol}`")));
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
        (f("Month", "Month::new(n + 1)"), "Vet has no `::`", "write `Month(n + 1)`, or `Month.from(n + 1)` if the number can be outside the limit".to_string(), f("Month", "Month(n + 1)")),
        (f("Month", "Month.new(n)"), "only a function name can be called", "write `Month(n)`, or `Month.from(n)` if the number can be outside the limit".to_string(), f("Month", "Month(n)")),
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

/// Each place of the language that wants an `Int` and stores nothing with a limit, in both engines.
#[test]
fn a_limited_value_is_an_index_and_a_length() {
    let functions = "type At = Int where self >= 0 && self <= 2;\n\ntype Letter = Int where self >= 'a' && self <= 'z';\n\nfn bump(edit n: Int) {\n  n = n + 1;\n}\n\nfn size(edit xs: [Int]) -> Int {\n  return len(xs);\n}\n\nfn f(i: At, j: At, letter: Letter) -> Int\n  effects Console\n{\n  var xs = list [1, 2, 3, 4];\n  xs[i] = 5;\n  bump(edit xs[i]);\n  let t = \"abcdef\";\n  print(t[i..i + j]);\n  print(len(xs[i..4]));\n  print(byte_at(t, i));\n  insert(edit xs, i, 7);\n  let gone = remove(edit xs, i);\n  swap(edit xs, i, j);\n  var word = \"\";\n  push(edit word, letter);\n  print(word);\n  push(edit xs, letter);\n  var m = map [1: 2];\n  insert(edit m, i, j);\n  m[i] = j;\n  bump(edit m[i]);\n  print(has(m, i));\n  let zeros = list [0; i];\n  write(i);\n  print_error(i);\n  return size(edit xs[i..3]) + gone + len(zeros);\n}\n\n";
    let (out, err) = assert_same("read", &format!("{functions}{}", main_with("  print(f(At(1), 2, 'q'));")));
    assert_eq!((out.as_str(), err.as_str()), ("bc\n3\n98\nq\ntrue\n110\n", "1\n"));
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
    mistake("fn f(o: Option<Int>) -> Option<Month> { return o; }", "expected `Option<Month>`, found `Option<Int>`", "write `match o { Option.Some { value: v } => Month.from(v), Option.None => Option<Month>.None }`");
    after("fn f(o: Option<Int>) -> Option<Month> { return match o { Option.Some { value: v } => Month.from(v), Option.None => Option<Month>.None }; }");
    // A number that goes back after the call keeps its check, because `Option.None` would lose it.
    mistake("fn g(edit o: Option<Month>) { }\nfn f(edit o: Option<Int>) { g(edit o); }", "expected `Option<Month>`, found `Option<Int>`", "write `var option = match o { Option.Some { value: v } => Option.Some { value: Month(v) }, Option.None => Option<Month>.None };` before it, `edit option` here, and `o = match option { Option.Some { value: v } => Option.Some { value: Int(v) }, Option.None => Option<Int>.None };` after it");
    mistake("fn g(read m: Map<Month, Int>) { }\nfn f(read m: Map<Int, Int>) { g(m); }", "expected `Map<Month, Int>`, found `Map<Int, Int>`", "copy each key and value: write `var items = map<Month, Int> [];` and `for key in m { insert(edit items, Month(key), m[key]); }` before it, and use `items`");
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
    mistake("fn f(n: Int) -> Option<Month> { return n; }", "expected `Option<Month>`, found `Int`", "write `Month.from(n)`");
    mistake("fn f() -> Option<Month> { return 3; }", "expected `Option<Month>`, found `Int`", "write `Option.Some { value: Month(3) }`");
    mistake("fn f(d: Day) -> Option<Month> { return d; }", "expected `Option<Month>`, found `Day`", "write `Month.from(d)`");
    mistake("fn f(m: Month) -> Option<Int> { return m; }", "expected `Option<Int>`, found `Month`", "write `Option.Some { value: Int(m) }`");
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
    // A public function that shows a private type, as for a struct.
    let out = checked(&dir, &[("dates.vet", "type Low = Int where self > 0;\n\npub fn low(n: Low) -> Low {\n  return n;\n}\n"), ("user.vet", "use dates;\n\nfn f() -> Int {\n  return dates.low(3);\n}\n")], "user.vet");
    assert!(out.contains("error C023: `dates.low` shows `Low`, which is private in `dates.vet`"), "{out}");
}

/// `vet build` and `vet build --quick` make a file, and it has the same checks as `vet run`.
#[test]
fn a_built_program_has_the_checks() {
    let dir = folder("built");
    std::fs::write(dir.join("t.vet"), format!("{MONTH}fn next(m: Month) -> Month {{\n  return m + 1;\n}}\n\npub fn main(read args: List<Text>)\n  effects Console\n{{\n  print(next(11 + len(args)));\n}}\n")).expect("writable");
    for quick in [&["--quick"][..], &[]] {
        let made = vet(&dir, &[&["build", "t.vet", "-o", "program"], quick].concat());
        assert!(made.status.success(), "{}", text(&made.stdout));
        let run = |args: &[&str]| end(&std::process::Command::new(dir.join("program")).args(args).output().expect("it starts"));
        assert_eq!(run(&[]), ("12\n".to_string(), String::new(), 0));
        let (out, err, code) = run(&["x"]);
        assert!(out.is_empty() && err.starts_with("error R019: 13 is outside the limit of `Month`: ") && code == 101, "{quick:?}: {out}{err}{code}");
    }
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

fn only<T>(take x: T) -> T {
  return x;
}

fn second_month(n: Int) -> Month {
  return only(n);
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
const PLACES: [(&str, &str); 43] = [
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
    // The type of the result gives `T` its type, and the blame is the same as for `given(n)`.
    ("print(second_month(n));", "^n"),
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

/// A check needs a value, and `edit n` is the place of one. So no place with a check may accept the
/// word, except the parameter that changes the variable. Each `n` of each place gets it once.
#[test]
fn no_place_checks_an_edit() {
    let mut count = 0;
    for (body, _) in PLACES {
        let is_word = |at: usize| !body[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_') && !body[at + 1..].starts_with(|c: char| c.is_alphanumeric() || c == '_');
        for (at, _) in body.match_indices('n').filter(|(at, _)| is_word(*at)) {
            let edited = format!("{}edit n{}", &body[..at], &body[at + 1..]);
            let r = check(&format!("{MONTH}{WORLD}\npub fn main()\n  effects Console\n{{\n  var n = number(13);\n  {edited}\n}}\n"));
            // C009 is for `edit n + 0`, which would change a value that nobody has.
            assert!(r.len() == 1 && matches!(r[0].code, "C001" | "C009" | "C021"), "{edited}\n{r:#?}");
            count += 1;
        }
    }
    assert!(count >= PLACES.len() - 1, "{count}");
}

/// The same for the two conversions, and for each function that only looks at a number. There is
/// one report, as for a variable of the right type.
#[test]
fn an_edit_of_a_value_that_is_only_read() {
    let refused = |functions: &str, name: &str, text: &str| only(&format!("{MONTH}{functions}"), ("C021", &format!("`{name}` does not change `{text}`"), "remove `edit`"));
    for (code, name, text) in [
        ("fn f(edit n: Int) -> Month { return Month(edit n); }", "Month", "n"),
        ("fn f(edit m: Month) -> Month { return Month(edit m); }", "Month", "m"),
        ("fn f(edit m: Month) -> Day { return Day(edit m); }", "Day", "m"),
        ("fn f(edit m: Month) -> Int { return Int(edit m); }", "Int", "m"),
        ("fn f(edit n: Int) -> Int { return Int(edit n); }", "Int", "n"),
        ("fn f(edit ms: [Month; 3]) -> [Int; 3] { return [Int(edit ms[0]); 3]; }", "Int", "ms[0]"),
        ("fn f(edit ms: Map<Int, Month>) -> Int { return Int(edit ms[0]) + 1; }", "Int", "ms[0]"),
        ("fn f(b: Bool, edit n: Int) -> Month { return match b { true => Month(edit n), false => 1 }; }", "Month", "n"),
        ("fn f(edit n: Int) -> Month { return Month((Month(edit n))); }", "Month", "n"),
        ("fn g(a: Int, m: Month) -> Int { return a + m; }\nfn f(edit n: Int) -> Int { return g(77, Month(edit n)); }", "Month", "n"),
        ("fn g(m: Month) -> Int { return m; }\nfn f() example g(Month(edit 12)) == 12 { }", "Month", "12"),
        ("fn g(n: Int) -> Int { return n; }\nfn f() example g(Int(edit Month(3))) == 3 { }", "Int", "Month(3)"),
        ("fn f(edit n: Int) -> Option<Month> { return Month.from(edit n); }", "Month.from", "n"),
        ("fn f(edit d: Day) -> Bool { return Month.from(edit d) == Option.None; }", "Month.from", "d"),
        ("fn f(edit m: Month) -> Text { return to_text(edit m); }", "to_text", "m"),
        ("fn f(edit m: Month) effects Console { print(edit m); }", "print", "m"),
        ("fn f(edit m: Month) -> Float { return to_float(edit m); }", "to_float", "m"),
        ("fn f(edit m: Month) -> Int { return byte_at(\"abc\", edit m); }", "byte_at", "m"),
        ("fn g(m: Month) { }\nfn f(edit n: Int) { g(edit n); }", "g", "n"),
        ("fn g(n: Int) { }\nfn f(edit m: Month) { g(edit m); }", "g", "m"),
        ("fn g(d: Day) { }\nfn f(edit m: Month) { g(edit m); }", "g", "m"),
        ("fn f(edit l: List<Month>, edit n: Int) { push(edit l, edit n); }", "push", "n"),
        ("fn f(edit l: List<Month>, edit m: Month) { insert(edit l, edit m, 2); }", "insert", "m"),
        ("fn f(read all: Map<Month, Int>, edit n: Int) -> Bool { return has(all, edit n); }", "has", "n"),
        ("fn two<T>(read a: T, read b: T) { }\nfn f(edit n: Int) { two(Month(1), edit n); }", "two", "n"),
    ] {
        refused(code, name, text);
    }
    // A contract has its own report for the word.
    for code in ["fn f(edit m: Month) requires Int(edit m) > 0 { }", "fn f(edit n: Int) ensures Month(edit n) > 0 { }"] {
        only(&format!("{MONTH}{code}"), ("C012", "a contract cannot change a value", ""));
    }
}

/// `Option.None` and `list []` have no type of their own. Each form has a report: a hole without one
/// would reach an engine.
#[test]
fn a_conversion_of_a_value_without_a_type() {
    for name in ["Month", "Int", "Month.from"] {
        for (value, code) in [
            ("Option.None", "C003"),
            ("list []", "C019"),
            ("map []", "C019"),
            ("[]", "C001"),
            ("null", "C002"),
            ("what", "C002"),
            ("nothing()", "C003"),
            ("id(Option.None)", "C003"),
            ("copy(Option.None)", "C003"),
            ("match true { true => Option.None, false => 1 }", "C003"),
            ("match true { true => 1, false => list [] }", "C019"),
            ("Month(Option.None)", "C003"),
        ] {
            // The value of `from` is an `Option`, which has no place in the other two.
            let places = if name == "Month.from" { [format!("return match {name}({value}) {{ Option.Some {{ value }} => value, Option.None => 1 }};"), format!("print({name}({value}) == Option.None); return 1;")] } else { [format!("return {name}({value});"), format!("print({name}({value})); return 1;")] };
            for body in places.into_iter().chain([format!("let m = {name}({value}); return 1;")]) {
                let r = check(&format!("{MONTH}fn nothing() {{ }}\nfn id<T>(take x: T) -> T {{ return x; }}\nfn f() -> Int effects Console {{ {body} }}"));
                assert!(r.len() == 1 && r[0].code == code, "{body}\n{r:#?}");
            }
        }
    }
    mistake("fn f() -> Month { return Month(Option.None); }", "expected `Int`, found `Option.None`", "if this can be missing, give it the type `Option<Int>` and write `Option.None`");
    // The position inside gets the wish, and then `Int(..)` is what made it an `Int`.
    let (out, _) = assert_same("wished", &format!("{MONTH}fn id<T>(take x: T) -> T {{\n  return x;\n}}\n\nfn f(b: Bool, m: Month, d: Day) -> Int\n  ensures Int(old(m)) == 3\n{{\n  return Int(match b {{ true => m, false => d }}) * 10 + Int(id(m));\n}}\n\n{}", main_with("  print(f(true, 3, 20));\n  print(f(false, 3, 20));")));
    assert_eq!(out, "33\n203\n");
}

// ---------------------------------------------------------------- fixes

/// The program after the fix of its only report, done word by word. `call` is the text of the call
/// around the argument with the mistake.
fn applied(text: &str, call: &str) -> String {
    applied_of(text, call, 1)
}

/// The same for the first of `count` mistakes.
fn applied_of(text: &str, call: &str, count: usize) -> String {
    let src = Source::new("t.vet", text);
    let r = check_types(&parse(&src).expect("it parses")).expect_err("a mistake");
    assert_eq!(r.len(), count, "{r:#?}\n{text}");
    let (at, fix) = (r[0].at.start as usize..r[0].at.end as usize, r[0].fix.as_deref().expect("a fix"));
    let code = |part: &str| part.split('`').skip(1).step_by(2).map(|c| format!("  {c}\n")).collect::<String>();
    let start = text[..at.start].rfind('\n').expect("a line") + 1;
    let end = at.end + text[at.end..].find('\n').expect("a line");
    let (to, from) = (&text[start..at.start], &text[at.end..end]);
    let (before, argument, after) = if let Some((before, rest)) = fix.split_once(" before it, and use ") {
        (before, rest.trim_matches('`').to_string(), "")
    } else if let Some((before, rest)) = fix.split_once(" before it, and store the result of the call with ") {
        let (argument, back) = rest.split_once(" in a `let`. Then write ").expect("the way back");
        let line = format!("{to}{}{from}", argument.trim_matches('`'));
        let call = call.replace(&text[at.clone()], argument.trim_matches('`'));
        let stored = format!("  let stored = {call};\n{}", code(back.strip_suffix(", and use the result").expect("the end")));
        return format!("{}{}{stored}{}{}", &text[..start], code(before), line.replace(&call, "stored"), &text[end..]);
    } else if let Some((before, rest)) = fix.split_once(" before it, ") {
        let (argument, back) = rest.split_once(" here, and ").expect("the argument");
        (before, argument.trim_matches('`').to_string(), if back.starts_with("use ") { "" } else { back })
    } else {
        ("", fix.strip_prefix("write `").and_then(|f| f.strip_suffix('`')).expect("code").to_string(), "")
    };
    format!("{}{}{to}{argument}{from}\n{}{}", &text[..start], code(before), code(after), &text[end + 1..])
}

/// What each fix for a value with limited values inside does. The program must not only compile:
/// what the function changes must be in the variable of the caller.
#[test]
fn the_fix_for_another_type_keeps_the_change() {
    let functions = "fn bump(edit n: Int) {
  n = n + 1;
}

fn later(edit m: Month) {
  m = m + 1;
}

fn later_day(edit d: Day) {
  d = d + 2;
}

fn bumped(edit n: Int) -> Int {
  n = n + 1;
  return n * 10;
}

fn or_error(edit n: Int) -> Int
  errors Bad
{
  n = n + 1;
  if n > 100 {
    fail Bad.Large;
  }
  return n * 10;
}

error Bad {
  Large,
}

struct Year {
  months: List<Month>,
}

fn sort_down(edit xs: List<Int>) {
  for i in 0..len(xs) {
    for k in i + 1..len(xs) {
      if xs[k] > xs[i] {
        swap(edit xs, i, k);
      }
    }
  }
}

fn grow(edit xs: List<Int>) -> Int {
  push(edit xs, 9);
  return len(xs);
}

fn grow_months(edit xs: List<Month>) {
  push(edit xs, 9);
}

fn first(edit xs: [Int]) {
  xs[0] = 11;
}

fn first_month(edit xs: [Month]) {
  xs[0] = 11;
}

fn three(edit xs: [Int; 3]) {
  xs[2] = xs[0] + xs[1];
}

fn clear(edit o: Option<Int>) {
  o = match o { Option.Some { value } => Option.Some { value: value + 1 }, Option.None => Option.Some { value: 12 } };
}

fn add_key(edit all: Map<Int, Int>) {
  insert(edit all, 5, 6);
  all[1] = 7;
}

fn add_word(edit all: Map<Text, Int>) {
  insert(edit all, \"b\", 6);
  all[\"a\"] = 7;
}

fn add_text(edit all: Map<Int, Text>) {
  insert(edit all, 5, \"new\");
}

fn sum(read xs: List<Int>) -> Int {
  var total = 0;
  for x in xs {
    total = total + x;
  }
  return total;
}

fn sum_months(read xs: List<Month>) -> Int {
  var total = 0;
  for x in xs {
    total = total + x;
  }
  return total;
}

fn sum_three(xs: [Int; 3]) -> Int {
  return xs[0] + xs[1] + xs[2];
}

fn made() -> [Month; 3] {
  return [1, 2, 3];
}

fn some(o: Option<Int>) -> Int {
  return match o { Option.Some { value } => value, Option.None => 0 };
}

fn weighted(read all: Map<Int, Int>) -> Int {
  var out = 0;
  for key in all {
    out = out + key * all[key];
  }
  return out;
}

fn show(read xs: List<Month>)
  effects Console
{
  for x in xs {
    write(x);
    write(\" \");
  }
  print(\"\");
}
";
    // The lines of `main`, the line with the mistake with its call, the lines after it, the output.
    let cases: [(&str, &str, &str, &str, &str); 36] = [
        ("var m = Month(3);", "bump(edit m);", "bump(edit m)", "print(m);", "4\n"),
        ("var n = 3;", "later(edit n);", "later(edit n)", "print(n);", "4\n"),
        ("var m = Month(3);", "later_day(edit m);", "later_day(edit m)", "print(m);", "5\n"),
        ("var m = Month(3);", "let r = bumped(edit m);", "bumped(edit m)", "print(r + m);", "44\n"),
        ("var m = Month(3);", "print(bumped(edit m));", "bumped(edit m)", "print(m);", "40\n4\n"),
        ("var m = Month(3);", "if bumped(edit m) > 30 {", "bumped(edit m)", "print(m); }", "4\n"),
        ("var m = Month(3);", "let r = or_error(edit m) catch { _ => 0 };", "or_error(edit m)", "print(r + m);", "44\n"),
        ("var m = [Month(3), 4];", "bump(edit m[1]);", "bump(edit m[1])", "print(m[1]);", "5\n"),
        ("var m = map<Int, Month> [7: 3];", "bump(edit m[7]);", "bump(edit m[7])", "print(m[7]);", "4\n"),
        ("var ms = list<Month> [3, 12, 7];", "sort_down(edit ms);", "sort_down(edit ms)", "show(ms);", "12 7 3 \n"),
        ("var y = Year { months: list [3, 12, 7] };", "sort_down(edit y.months);", "sort_down(edit y.months)", "show(y.months);", "12 7 3 \n"),
        ("var all = list [list<Month> [1], list<Month> [3, 7]];", "sort_down(edit all[1]);", "sort_down(edit all[1])", "show(all[1]);", "7 3 \n"),
        ("var all = map [5: list<Month> [3, 7]];", "sort_down(edit all[5]);", "sort_down(edit all[5])", "show(all[5]);", "7 3 \n"),
        ("var ms = list<Month> [3];", "let n = grow(edit ms);", "grow(edit ms)", "print(n); show(ms);", "2\n3 9 \n"),
        ("var ms = list<Month> [3];", "print(grow(edit ms));", "grow(edit ms)", "show(ms);", "2\n3 9 \n"),
        ("var ns = [1, 2];", "grow_months(edit ns);", "grow_months(edit ns)", "print(len(ns)); // later", "2\n1 2 9 \n"),
        ("var ms = list<Month> [3, 4];", "first(edit ms);", "first(edit ms)", "show(ms);", "11 4 \n"),
        ("var ms = [Month(3), 4];", "first(edit ms);", "first(edit ms)", "print(ms[0] + ms[1]);", "15\n"),
        ("var ms = list<Month> [3, 4, 5];", "first(edit ms[1..3]);", "first(edit ms[1..3])", "show(ms);", "3 11 5 \n"),
        ("var ms = list<Month> [3, 4, 5]; let k = 2;", "first(edit ms[k..3]);", "first(edit ms[k..3])", "show(ms);", "3 4 11 \n"),
        ("var ms = list<Month> [3, 4, 5];", "first(edit ms[0..2]);", "first(edit ms[0..2])", "show(ms);", "11 4 5 \n"),
        ("var ns = list [3, 4];", "first_month(edit ns);", "first_month(edit ns)", "print(ns[0]);", "11\n"),
        ("var ms = [Month(3), 4, 5];", "three(edit ms);", "three(edit ms)", "print(ms[2]);", "7\n"),
        ("var ms = list<Month> [3, 4, 5];", "three(edit ms);", "three(edit ms)", "show(ms);", "3 4 7 \n"),
        ("var o = Option<Month>.Some { value: 3 };", "clear(edit o);", "clear(edit o)", "print(o == Option.Some { value: 4 });", "true\n"),
        ("var o = Option<Month>.None;", "clear(edit o);", "clear(edit o)", "print(o == Option.Some { value: 12 });", "true\n"),
        ("var m = map<Month, Day> [1: 2];", "add_key(edit m);", "add_key(edit m)", "print(m[1] * 10 + m[5]);", "76\n"),
        ("var m = map<Text, Day> [\"a\": 2];", "add_word(edit m);", "add_word(edit m)", "print(m[\"a\"] * 10 + m[\"b\"]);", "76\n"),
        ("var m = map<Month, Text> [1: \"old\"];", "add_text(edit m);", "add_text(edit m)", "print(m[1]); print(m[5]);", "old\nnew\n"),
        ("let ms = list<Month> [3, 4];", "print(sum(ms));", "sum(ms)", "show(ms);", "7\n3 4 \n"),
        ("let ns = [3, 4];", "print(sum_months(ns));", "sum_months(ns)", "", "7\n"),
        ("let ms = list<Month> [3, 4, 5];", "print(sum(ms[1..3]));", "sum(ms[1..3])", "", "9\n"),
        ("let ms = [Month(3), 4, 5];", "print(sum_three(ms));", "sum_three(ms)", "", "12\n"),
        ("", "print(sum_three(made()));", "sum_three(made())", "", "6\n"),
        ("let o = Option<Month>.Some { value: 3 };", "print(some(o));", "some(o)", "", "3\n"),
        ("let m = map<Month, Day> [2: 3, 4: 5];", "print(weighted(m));", "weighted(m)", "", "26\n"),
    ];
    let cases: Vec<_> = cases.iter().enumerate().collect();
    for_all(&cases, |(i, (before, line, call, after, want))| {
        let text = format!("{MONTH}\n{functions}\n{}", main_with(&format!("  {before}\n  {line}\n  {after}")));
        // Only the fix declares this name, and it takes another one if the text has it already.
        let fixed = applied(&text, call).replace("// later", "\n  show(items);");
        right(&fixed);
        let (out, err) = assert_same(&format!("fixed-{i}"), &fixed);
        assert_eq!((out.as_str(), err.as_str()), (*want, ""), "{fixed}");
    });
}

/// Functions for the tests of fixes that move a part of a statement.
const MOVED: &str = "struct St {
  m: Month,
  k: Month,
}

error Bad {
  A,
}

fn g(edit n: Int) -> Int {
  n = n + 1;
  return n;
}

fn ten(edit n: Int) -> Int {
  n = n + 1;
  return 10;
}

fn add(edit n: Int, k: Int) {
  n = n + k;
}

fn both(edit a: Int, edit b: Int) {
  a = a + 1;
  b = b + 1;
}

fn two(a: Int, b: Int) -> Int {
  return a * 100 + b;
}

fn change(edit xs: List<Month>) -> Int {
  xs[0] = xs[0] + 5;
  return 1;
}

fn sum(read xs: List<Int>) -> Int {
  var total = 0;
  for x in xs {
    total = total + x;
  }
  return total;
}

fn change_pair(edit xs: [Month; 2]) -> Int {
  xs[0] = xs[0] + 5;
  return 1;
}

fn sum_pair(xs: [Int; 2]) -> Int {
  return xs[0] + xs[1];
}

fn risky(k: Int) -> Int
  errors Bad
{
  if k == 1 {
    fail Bad.A;
  }
  return k;
}

fn bad(edit n: Int, k: Int) -> Int
  errors Bad
{
  n = n + 1;
  return risky(k)?;
}

fn say(n: Int) -> Int
  effects Console
{
  print(n);
  return n;
}

fn said(edit n: Int) -> Int
  effects Console
{
  n = n + 1;
  print(\"said\");
  return n;
}

fn show(read xs: List<Month>)
  effects Console
{
  for x in xs {
    print(x);
  }
}
";

/// The program with an `Int` in place of each `Month`. It says what the one with limits must print.
fn without_limits(text: &str) -> String {
    let text = text.replace("Month(1)", "1").replace("Month(3)", "3").replace("ist<Month>", "ist<Int>").replace("[Month;", "[Int;");
    text.replace(": Month,", ": Int,").replace(": Month)", ": Int)")
}

/// These parts of a statement can move, and each fix keeps its code.
#[test]
fn code_where_nothing_else_meets_the_change() {
    let s = "var s = St { m: 3, k: 5 };";
    let ms = "var ms = list<Month> [1, 2, 3]; var i = 0;";
    // The lines before, the statement, its call, the lines after it, and the number of mistakes.
    let cases = [
        (s, "both(edit s.m, edit s.k);", "", "print(two(s.m, s.k));", 2),
        (s, "add(edit s.m, s.k);", "", "print(two(s.m, s.k));", 1),
        (s, "print(s.k * 100 + g(edit s.m));", "g(edit s.m)", "print(two(s.m, s.k));", 1),
        (s, "s.k = g(edit s.m);", "", "print(two(s.m, s.k));", 1),
        ("var m = Month(3);", "print(two(g(edit m), m));", "g(edit m)", "print(m);", 1),
        ("var m = Month(3);", "print(two(say(7), g(edit m)));", "g(edit m)", "print(m);", 1),
        (ms, "print(g(edit ms[i]) + g(edit i));", "g(edit ms[i])", "show(ms);", 1),
        (ms, "var ns = list [0, 0]; ns[i] = 1 + g(edit ms[i]);", "g(edit ms[i])", "print(ns[0]); show(ms);", 1),
        (ms, "print(two(sum(ms), change(edit ms)));", "", "show(ms);", 1),
        (ms, "print(two(g(edit i), sum(ms)));", "", "show(ms);", 1),
    ];
    for_all(&cases.iter().enumerate().collect::<Vec<_>>(), |(i, (before, statement, call, after, count))| {
        let mut text = format!("{MONTH}\n{MOVED}\n{}", main_with(&format!("  {before}\n  {statement}\n  {after}")));
        let (want, _) = assert_same(&format!("moved-int-{i}"), &without_limits(&text));
        for left in (1..=*count).rev() {
            text = applied_of(&text, call, left);
        }
        right(&text);
        assert_eq!(assert_same(&format!("moved-{i}"), &text), (want, String::new()), "{text}");
    });
}

/// The change must reach the caller also if the function ends early, and only if it happened.
#[test]
fn no_code_loses_a_change_at_an_error() {
    // The body, the same after the advice with the line that has the mistake now, its call, the rest.
    let cases = [
        ("let r = bad(edit m, k) catch { Bad.A => fail Bad.A }; return r;", "", "let r = bad(edit m, k) catch { Bad.A => -1 };", "bad(edit m, k)", "if r == -1 { fail Bad.A; } return r;"),
        ("return two(risky(k)?, g(edit m));", "let a = risky(k)?;", "return two(a, g(edit m));", "g(edit m)", ""),
        ("return two(say(k), said(edit m));", "let a = say(k);", "return two(a, said(edit m));", "said(edit m)", ""),
        ("let r = bad(edit m, k) catch { Bad.A => m * 2 }; return r;", "", "let r = bad(edit m, k) catch { Bad.A => -1 };", "bad(edit m, k)", "if r == -1 { return m * 2; } return r;"),
    ];
    for_all(&cases.iter().enumerate().collect::<Vec<_>>(), |(i, (body, first, line, call, rest))| {
        let with = |body: &str| format!("{MONTH}\n{MOVED}\nfn f(edit m: Month, k: Int) -> Int\n  effects Console\n  errors Bad\n{{\n  {body}\n}}\n\n{}", main_with("  for k in 0..3 {\n    var m = Month(3);\n    print(f(edit m, k) catch { Bad.A => 50 });\n    print(m);\n  }"));
        // Each body has the effect and the error that the signature names.
        let with = |body: &str| with(&format!("print(k);\n  if k > 5 {{\n    fail Bad.A;\n  }}\n  {body}"));
        let r = check(&with(body));
        assert!(r.len() == 1 && r[0].fix.as_deref().is_some_and(|f| f.starts_with("first ")), "{body}\n{r:#?}");
        let (want, _) = assert_same(&format!("error-int-{i}"), &without_limits(&with(body)));
        let fixed = applied(&with(&format!("{first}\n  {line}\n  {rest}")), call);
        right(&fixed);
        assert_eq!(assert_same(&format!("error-{i}"), &fixed), (want, String::new()), "{fixed}");
    });
}

/// Issue 114: with copies around the statement, each of these printed another result than the same
/// statement with an `Int`. After the advice, done by hand here, the next fix has code again, and the
/// output is that of the program with an `Int` in place of each `Month`.
#[test]
fn no_code_changes_a_result() {
    // The lines before, the statement, the statements of the advice with the line that has the
    // mistake now, its call, the rest, and the output.
    let (pair, list) = ("var ms = [Month(1), 2];", "var ms = list<Month> [1, 2];");
    let cases: [(&str, &str, &str, &str, &str, &str, &str); 11] = [
        (list, "print(two(change(edit ms), sum(ms)));", "let a = change(edit ms);", "print(two(a, sum(ms)));", "sum(ms)", "show(ms);", "108\n6\n2\n"),
        (list, "print(change(edit ms) * 100 + sum(ms));", "let a = change(edit ms) * 100;", "print(a + sum(ms));", "sum(ms)", "show(ms);", "108\n6\n2\n"),
        (pair, "print(two(change_pair(edit ms), sum_pair(ms)));", "let a = change_pair(edit ms);", "print(two(a, sum_pair(ms)));", "sum_pair(ms)", "", "108\n"),
        (list, "while sum(ms) < 10 { change(edit ms); }", "while true {", "let a = sum(ms);", "sum(ms)", "if a >= 10 { break; } change(edit ms); } show(ms);", "11\n2\n"),
        (list, "if len(ms) > 5 && sum(ms[3..5]) > 0 { print(1); }", "if len(ms) > 5 {", "let a = sum(ms[3..5]);", "sum(ms[3..5])", "if a > 0 { print(1); } } show(ms);", "1\n2\n"),
        ("var ms = list<Month> [1, 2, 3]; var i = 0;", "add(edit ms[i], g(edit i));", "let at = i;", "add(edit ms[at], g(edit i));", "", "show(ms);", "2\n2\n3\n"),
        ("var m = Month(3);", "print(m == g(edit m));", "let a = m;", "let b = g(edit m);", "g(edit m)", "print(a == b);", "false\n"),
        ("var m = Month(3);", "print(m * 100 + g(edit m));", "let a = m * 100;", "let b = g(edit m);", "g(edit m)", "print(a + b);", "304\n"),
        ("var m = Month(1);", "m = ten(edit m);", "", "let b = ten(edit m);", "ten(edit m)", "m = b;", "10\n"),
        ("var ms = list<Month> [1, 2, 3, 4, 5]; var i = 0;", "add(edit ms[g(edit i)], 1);", "let at = g(edit i);", "add(edit ms[at], 1);", "add(edit ms[at], 1)", "show(ms);", "1\n3\n3\n4\n5\n"),
        ("var ms = list<Month> [1, 2, 3]; var i = 0;", "i = g(edit ms[i]);", "", "let b = g(edit ms[i]);", "g(edit ms[i])", "i = b; show(ms);", "2\n2\n3\n"),
    ];
    for_all(&cases.iter().enumerate().collect::<Vec<_>>(), |(i, (before, statement, first, line, call, rest, want))| {
        let with = |body: &str| format!("{MONTH}\n{MOVED}\n{}", main_with(body));
        let after = if rest.contains("show") { "show(ms);" } else { "" };
        let whole = format!("  {before}\n  {statement}\n  {}", if statement.starts_with("m =") { "print(m);" } else { after });
        let r = check(&with(&whole));
        assert!(r.len() == 1 && r[0].fix.as_deref().is_some_and(|f| f.starts_with("first ")), "{whole}\n{r:#?}");
        let plain = without_limits(&with(&whole));
        let (out, _) = assert_same(&format!("issue-114-int-{i}"), &plain);
        assert_eq!(out, *want, "{plain}");
        let rest = if statement.starts_with("m =") { format!("{rest} print(m);") } else { rest.to_string() };
        let fixed = applied(&with(&format!("  {before}\n  {first}\n  {line}\n  {rest}")), call);
        right(&fixed);
        let (out, err) = assert_same(&format!("issue-114-{i}"), &fixed);
        assert_eq!((out.as_str(), err.as_str()), (*want, ""), "{fixed}");
    });
}

/// Where no short code is right, the fix says what to do.
#[test]
fn a_fix_without_code() {
    let declare = "declare `edit ms: List<Month>`, because the function can change the length of its list, and then copy the numbers";
    mistake("fn g(edit xs: List<Int>) { }\nfn f(edit ms: [Month]) { g(edit ms); }", "expected `List<Int>`, found `List<Month>`", declare);
    mistake("fn g(edit d: Month) { }\nfn f() example g(edit Day(13)) { }", "expected `Month`, found `Day`", "write `edit Month(Day(13))`");
    mistake("fn g(edit xs: List<Int>) { }\nfn f() example g(edit list<Month> [1]) { }", "expected `List<Int>`, found `List<Month>`", "write a value of the type `List<Int>`");
    mistake("fn g(read xs: List<Int>) -> Bool { return true; }\nfn f(read ms: List<Month>) requires g(ms) { }", "expected `List<Int>`, found `List<Month>`", "a contract has no place for a copy: write a function that takes a `List<Month>`");
    mistake("fn g(read xs: List<List<Int>>) { }\nfn f(read ms: List<List<Month>>) { g(ms); }", "expected `List<List<Int>>`, found `List<List<Month>>`", "make a new `List<List<Int>>` with `Int(..)` around each number");
    mistake("fn g(edit xs: List<List<Int>>) { }\nfn f(edit ms: List<List<Month>>) { g(edit ms); }", "expected `List<List<Int>>`, found `List<List<Month>>`", "make a new `List<List<Int>>` with `Int(..)` around each number. After the call, copy the numbers back into `ms`");
    // Code before the statement would run once, and the call here runs never or many times.
    let moved = "first move `g(edit m)` into a statement of its own that runs exactly when it runs now, such as `let result = ..;`";
    for body in ["while g(edit m) > 2 { }", "if m > 3 && g(edit m) > 2 { }", "if m > 3 { } else if g(edit m) > 2 { }","let r = match m { 1 => g(edit m), _ => 3 };"] {
        mistake(&format!("fn g(edit n: Int) -> Int {{ return n; }}\nfn f(edit m: Month) {{ {body} }}"), "expected `Int`, found `Month`", moved);
    }
    for body in ["g(edit m)?;", "return g(edit m)?;"] {
        mistake(
            &format!("error Bad {{ Large }}\nfn g(edit n: Int) -> Int errors Bad {{ n = n + 1; if n > 9 {{ fail Bad.Large; }} return n; }}\nfn f(edit m: Month) -> Int errors Bad {{ {body} {} }}", if body.starts_with('g') { "return 1;" } else { "" }),
            "expected `Int`, found `Month`",
            "first handle the error of this call with `catch` and not with `?`, because the change must come back also after an error",
        );
    }
    // Copies around these statements would compile and give another result (`no_code_changes_a_result`).
    let earlier = |call: &str| format!("first store each value of this statement that runs before `{call}` in a `let`, in their order, because one of them must run first");
    let result = "first store the result of this call in a `let`, and assign it in the next statement, because the change comes back after this statement".to_string();
    for (body, fix) in [
        ("return Int(m) == g(edit m);", earlier("g(edit m)")),
        ("return m * 100 + g(edit m) > 0;", earlier("g(edit m)")),
        ("m = g(edit m); return true;", result.clone()),
        ("i = g(edit ms[i]); return true;", result),
        ("return next(edit i) > g(edit ms[i]);", earlier("g(edit ms[i])")),
        ("ns[next(edit i)] = g(edit ms[i]); return true;", earlier("g(edit ms[i])")),
    ] {
        mistake(&format!("fn g(edit n: Int) -> Int {{ n = n % 9 + 1; return n; }}\nfn next(edit n: Int) -> Int {{ n = (n + 1) % 3; return n; }}\nfn f(edit m: Month, edit ms: [Month; 3], edit ns: [Int; 3], edit i: Int) -> Bool {{ {body} }}"), "expected `Int`, found `Month`", &fix);
    }
    mistake("fn g(edit n: Int) { }\nfn next(edit n: Int) -> Int { n = n + 1; return n; }\nfn f(edit ms: [Month; 3], edit i: Int) { g(edit ms[next(edit i)]); }", "expected `Int`, found `Month`", "first store the index in a `let`, because the call in `ms[next(edit i)]` must run only once");
    let r = check(&format!("{MONTH}fn g(edit n: Int) -> Int {{ return n; }}\nfn add(edit n: Int, k: Int) {{ n = n + k; }}\nfn f(edit m: Month) {{ add(edit m, g(edit m)); }}"));
    // The inner call can move. Only the outer one must wait for it.
    assert!(r.len() == 2 && r.iter().filter(|r| r.fix == Some(earlier("add(edit m, g(edit m))"))).count() == 1, "{r:#?}");
    // The same rule for two fixes that are not about limits: here the new code would divide by zero.
    let moved = |part: &str| format!("first move `{part}` into a statement of its own that runs exactly when it runs now, such as `let result = ..;`");
    mistake("fn g(read xs: List<List<Int>>) -> Bool { return len(xs) > 2; }\nfn f(n: Int) -> Bool { return n > 0 && g(list [list [1]; 9 / n]); }", "an owned value cannot be repeated", &moved("g(list [list [1]; 9 / n])"));
    mistake("fn g(read xs: List<Int>) -> Bool { return len(xs) > 2; }\nfn fixed(n: Int) -> [Int; 2] { return [9 / n, 1]; }\nfn f(n: Int) -> Bool { return n > 0 && g(fixed(n)); }", "expected `List<Int>`, found `[Int; 2]`", &moved("fixed(n)"));
    // Two fixes in one function do not declare the same name.
    let r = check(&format!("{MONTH}fn g(edit n: Int) {{ }}\nfn f(edit a: Month, edit b: Month) {{ g(edit a); g(edit b); }}"));
    let fixes: Vec<&str> = r.iter().map(|r| r.fix.as_deref().unwrap_or("")).collect();
    assert_eq!(fixes, ["write `var number = Int(a);` before it, `edit number` here, and `a = number;` after it", "write `var number2 = Int(b);` before it, `edit number2` here, and `b = number2;` after it"]);
}

/// The first value gives its type to the others, and nothing says that the author wanted it.
#[test]
fn values_of_two_limited_types_beside_each_other() {
    let fix = "write `Int(m)` and `Int(d)`, or `Month(d)` if a `Month` is meant";
    for body in ["let n = match b { true => m, false => d };", "let n = list [m, d];", "let n = [m, d];", "let n = map [m: 1, d: 2];", "let n = second(m, d);"] {
        mistake(&format!("fn second<T>(take a: T, take b: T) -> T {{ return b; }}\nfn f(b: Bool, m: Month, d: Day) {{ {body} }}"), if body.contains("second") { "expected `Month`, found `Day`: an earlier argument makes `T` = `Month`" } else { "expected `Month`, found `Day`" }, fix);
    }
    right(&format!("{MONTH}fn f(b: Bool, m: Month, d: Day) -> Int {{ let n = match b {{ true => Int(m), false => Int(d) }}; let all = list [Int(m), Int(d)]; return n + len(all); }}"));
    // Not the value inside the first one, and not a list that gave the type.
    mistake("fn f(m: Month, d: Day) { let n = [[m], [d]]; }", "expected `[Month; 1]`, found `[Day; 1]`", "copy each number: write `let values = [d];`, `var items = [Month(values[0]); 1];` and `for i in 0..1 { items[i] = Month(values[i]); }` before it, and use `items`");
    mistake("fn add<T>(edit items: List<T>, take x: T) { push(edit items, take x); }\nfn f(edit ms: List<Month>, d: Day) { add(edit ms, d); }", "expected `Month`, found `Day`: an earlier argument makes `T` = `Month`", "write `Month(d)`");
}

/// A comparison names the types as they are, and its fix has no needless conversion.
#[test]
fn a_comparison_with_another_type() {
    let message = |a: &str, b: &str| format!("`==` needs the same type on both sides, found `{a}` and `{b}`");
    let wrapped = "write `(Option.Some { value: m })`";
    mistake("fn f(o: Option<Month>, m: Month) -> Bool { return o == m; }", &message("Option<Month>", "Month"), wrapped);
    mistake("fn f(o: Option<Month>, m: Month) -> Bool { return m == o; }", &message("Month", "Option<Month>"), wrapped);
    right(&format!("{MONTH}fn f(o: Option<Month>, m: Month) -> Bool {{ return o == (Option.Some {{ value: m }}); }}"));
    mistake("fn f(x: Float, m: Month) -> Bool { return m == x; }", &message("Month", "Float"), "write `to_float(m)`");
    mistake("fn f(read ms: List<Month>) -> Bool { return list [1, 2] == ms; }", &message("List<Int>", "List<Month>"), "write `ms == list [1, 2]`, so that the numbers have the type of `ms`");
    right(&format!("{MONTH}fn f(read ms: List<Month>) -> Bool {{ return ms == list [1, 2]; }}"));
    mistake("fn f(o: Option<Int>, p: Option<Month>) -> Bool { return p == o; }", &message("Option<Month>", "Option<Int>"), "write `match o { Option.Some { value: v } => Month.from(v), Option.None => Option<Month>.None }`");
    right(&format!("{MONTH}fn f(o: Option<Int>, p: Option<Month>) -> Bool {{ return p == match o {{ Option.Some {{ value: v }} => Month.from(v), Option.None => Option<Month>.None }}; }}"));
    mistake("fn f(read ms: List<Month>, read ns: List<Int>) -> Bool { return ms == ns; }", &message("List<Month>", "List<Int>"), "copy each number: write `var items = list<Month> [];` and `for x in ns { push(edit items, Month(x)); }` before it, and use `items`");
}

/// A number outside the limit is a bug of the program, and no error that it can handle.
#[test]
fn a_conversion_cannot_fail() {
    let fix = "write `match Month.from(n) { Option.Some { value } => value, Option.None => .. }`: `Month(n)` cannot fail, and a number outside the limit is a bug";
    mistake("fn f(n: Int) -> Month { return Month(n) catch { _ => 1 }; }", "`catch` must directly follow a call", fix);
    mistake("fn f(n: Int) -> Month { return Month(n)?; }", "`?` must directly follow a call", fix);
    mistake("fn f(m: Month) -> Int { return Int(m)?; }", "`?` must directly follow a call", "remove the `?`");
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

// ---------------------------------------------------------------- random programs

/// A limit and what it means, written a second time in another language.
const KINDS: [(&str, fn(i64) -> bool); 18] = [
    ("self >= 1 && self <= 12", |n| (1..=12).contains(&n)),
    ("self >= -50 && self < 50", |n| (-50..50).contains(&n)),
    ("self % 3 == 0", |n| n % 3 == 0),
    ("self != 0", |n| n != 0),
    ("self > 0", |n| n > 0),
    ("self == 1 || self == 5 || self >= 100", |n| n == 1 || n == 5 || n >= 100),
    ("self * self <= 400", |n| n.checked_mul(n).is_some_and(|n| n <= 400)),
    ("!(self > -7 && self < 7) || self == 2", |n| !(-6..=6).contains(&n) || n == 2),
    // One for each size in memory, with and without sign, and some that are one number too wide.
    ("self >= 0 && self <= 255", |n| (0..=255).contains(&n)),
    ("self >= -128 && self <= 127", |n| (-128..=127).contains(&n)),
    ("self >= -128 && self <= 128", |n| (-128..=128).contains(&n)),
    ("self >= 0 && self <= 65535 && self % 5 != 1", |n| (0..=65535).contains(&n) && n % 5 != 1),
    ("self >= -32768 && self <= 32767", |n| (-32768..=32767).contains(&n)),
    ("self >= 0 && self <= 65536", |n| (0..=65536).contains(&n)),
    ("self >= 0 && self <= 4294967295", |n| (0..=4294967295).contains(&n)),
    ("self >= -2147483648 && self <= 2147483647", |n| (-2147483648..=2147483647).contains(&n)),
    ("self >= -1 && self <= 4294967295", |n| (-1..=4294967295).contains(&n)),
    ("self >= 200 && self < 256", |n| (200..256).contains(&n)),
];

/// Numbers at the ends of each size in memory. A store that cuts them gives another number.
const ENDS: [i64; 16] = [-2147483648, -2147483647, -32768, -32767, -129, -128, -1, 127, 128, 255, 256, 32767, 65535, 65536, 2147483647, 4294967295];

/// The values of the program, and its text so far. `T0`, `T1` and `T2` are three of `KINDS`. The
/// writer knows each value, so it can choose numbers that mostly fit.
struct World {
    rng: vet::inputs::Rng,
    kinds: [usize; 3],
    n: [i64; 3],
    v: [i64; 3],
    /// A struct with a `T0` and a `T1`.
    s: [i64; 2],
    list: Vec<i64>,
    array: [i64; 3],
    map: Vec<(i64, i64)>,
    option: Option<i64>,
    code: String,
    out: String,
    /// How many checks passed, and the number and type of the one that did not.
    checks: u64,
    bug: Option<(i64, usize)>,
}

impl World {
    fn below(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn holds(&self, t: usize, n: i64) -> bool {
        KINDS[self.kinds[t]].1(n)
    }

    fn near(&self, t: usize, n: i64) -> i64 {
        (0..5000).flat_map(|d| [n + d, n - d]).find(|n| self.holds(t, *n)).expect("a number close to it")
    }

    /// A place to read a number, for a calculation. A large one becomes small, so that no product
    /// overflows.
    fn small_leaf(&mut self) -> (String, i64) {
        let (text, n) = self.leaf();
        if n.abs() > 2000 { (format!("({text} % 1000)"), n % 1000) } else { (text, n) }
    }

    /// A place to read a number, with a limit or without.
    fn leaf(&mut self) -> (String, i64) {
        let i = self.below(3);
        match self.below(9) {
            0 | 1 => (format!("n{i}"), self.n[i]),
            2 => (format!("v{i}"), self.v[i]),
            3 => (format!("Int(v{i})"), self.v[i]),
            4 => if i == 0 { ("s.a".to_string(), self.s[0]) } else { ("s.b".to_string(), self.s[1]) },
            5 if !self.list.is_empty() => {
                let i = self.below(self.list.len());
                (format!("list_0[{i}]"), self.list[i])
            }
            6 => (format!("array[{i}]"), self.array[i]),
            7 => ("match option { Option.Some { value } => Int(value), Option.None => 7 }".to_string(), self.option.unwrap_or(7)),
            _ => ("len(list_0)".to_string(), self.list.len() as i64),
        }
    }

    fn number(&mut self, depth: u32) -> (String, i64) {
        let (a, x) = self.small_leaf();
        if depth == 0 {
            return (a, x);
        }
        let (b, y) = if self.below(3) == 0 { (format!("{}", x.abs() % 9 + 1), x.abs() % 9 + 1) } else { self.number(depth - 1) };
        let (text, n) = match self.below(4) {
            0 => (format!("({a} + {b})"), x + y),
            1 => (format!("({a} - {b})"), x - y),
            2 => (format!("({a} * {b})"), x * y),
            _ => (format!("({b} % 11 + {a})"), y % 11 + x),
        };
        if n.abs() > 2000 { (format!("({text} % 1000)"), n % 1000) } else { (text, n) }
    }

    /// An `Int` that is stored as a `T`: it fits, but for one of 400.
    fn stored(&mut self, t: usize) -> (String, i64) {
        let ends: Vec<i64> = ENDS.into_iter().filter(|n| self.holds(t, *n)).collect();
        if !ends.is_empty() && self.below(4) == 0 {
            let n = ends[self.below(ends.len())];
            self.check(t, n);
            // Not a literal, which would need no check.
            return (format!("number({n})"), n);
        }
        let (text, n) = self.number(2);
        let right = self.near(t, n);
        let (text, n) = match right - n {
            0 => (text, n),
            _ if self.below(400) == 0 => (text, n),
            d if d < 0 => (format!("{text} - {}", -d), right),
            d => (format!("{text} + {d}"), right),
        };
        self.check(t, n);
        (text, n)
    }

    /// An `Int` for `T.from`: often just beside a number that `T` has, and sometimes far away.
    fn any(&mut self, t: usize) -> (String, i64) {
        let n = match self.below(3) {
            0 => return self.number(2),
            1 => ENDS[self.below(ENDS.len())],
            _ => {
                let from = self.below(300) as i64 - 150;
                self.near(t, from) + self.below(3) as i64 - 1
            }
        };
        (format!("number({n})"), n)
    }

    fn check(&mut self, t: usize, n: i64) {
        if self.bug.is_none() {
            if self.holds(t, n) {
                self.checks += 1;
            } else {
                self.bug = Some((n, t));
            }
        }
    }

    fn line(&mut self, text: String) {
        self.code += &format!("  {text}\n");
    }

    fn print(&mut self, n: impl std::fmt::Display) {
        if self.bug.is_none() {
            self.out += &format!("{n}\n");
        }
    }

    /// A variable, field or element with the type `T`, to change it.
    fn place(&mut self, t: usize) -> (String, usize) {
        let i = self.below(3);
        match (t, self.below(3)) {
            (0, 1) => ("s.a".to_string(), 10),
            (0, 2) if !self.list.is_empty() => {
                let i = self.below(self.list.len());
                (format!("list_0[{i}]"), 100 + i)
            }
            (1, 1) => ("s.b".to_string(), 11),
            (1, 2) => (format!("array[{i}]"), 20 + i),
            _ => (format!("v{t}"), t),
        }
    }

    fn set(&mut self, place: usize, n: i64) {
        match place {
            0..=2 => self.v[place] = n,
            10 | 11 => self.s[place - 10] = n,
            20..=22 => self.array[place - 20] = n,
            _ => self.list[place - 100] = n,
        }
    }

    fn statement(&mut self) {
        let (i, t) = (self.below(3), self.below(3));
        match self.below(25) {
            // `T.from` has no check and decides for itself, so the number can be any one.
            21 | 22 => {
                let (e, n) = self.any(t);
                self.line(format!("v{t} = match T{t}.from({e}) {{ Option.Some {{ value }} => value, Option.None => v{t} }};"));
                if self.holds(t, n) {
                    self.v[t] = n;
                }
            }
            23 => {
                let (e, n) = self.any(2);
                self.line(format!("option = T2.from({e});"));
                self.option = self.holds(2, n).then_some(n);
            }
            24 => {
                let (e, n) = if self.below(2) == 0 { (format!("v{i}"), self.v[i]) } else { self.any(t) };
                self.line(format!("print(T{t}.from({e}) != Option.None);"));
                self.print(self.holds(t, n));
            }
            0 | 1 => {
                let (e, n) = self.number(3);
                self.line(format!("n{i} = {e};"));
                self.n[i] = n;
            }
            2..=4 => {
                let (e, n) = self.stored(t);
                let (place, at) = self.place(t);
                self.line(format!("{place} = {e};"));
                self.set(at, n);
            }
            5 | 6 => {
                let (e, n) = self.stored(0);
                if self.list.len() < 9 {
                    self.line(format!("push(edit list_0, {e});"));
                    self.list.push(n);
                } else {
                    self.line(format!("list_0 = list [{e}, v0, list_0[3]];"));
                    self.list = vec![n, self.v[0], self.list[3]];
                }
            }
            7 | 8 => {
                let ((k, key), (v, value)) = (self.stored(1), self.stored(2));
                self.line(format!("insert(edit map_0, {k}, {v});"));
                match self.map.iter_mut().find(|(k, _)| *k == key) {
                    Some(entry) => entry.1 = value,
                    None => self.map.push((key, value)),
                }
            }
            9 => {
                let (e, n) = self.stored(2);
                let is_none = self.below(4) == 0;
                self.line(if is_none { format!("print(take_2({e})); option = Option.None;") } else { format!("option = Option.Some {{ value: {e} }};") });
                if is_none {
                    self.print(n * 2);
                }
                self.option = (!is_none).then_some(n);
            }
            10 => {
                let (e, n) = self.stored(t);
                self.line(format!("print(take_{t}({e}));"));
                self.print(n * 2);
            }
            11 => {
                let (e, n) = self.stored(t);
                self.line(format!("v{t} = give_{t}({e});"));
                self.v[t] = n;
            }
            12 | 13 => {
                let (e, n) = self.stored(t);
                let (place, at) = self.place(t);
                // The number is calculated before the call has the place.
                self.line(format!("n{i} = {e}; set_{t}(edit {place}, n{i});"));
                self.n[i] = n;
                self.set(at, n);
            }
            14 => {
                let ((a, x), (b, y)) = (self.stored(0), self.stored(1));
                self.line(format!("s = S {{ a: {a}, b: {b} }};"));
                self.s = [x, y];
            }
            15 => {
                let (e, n) = self.stored(t);
                self.line(format!("v{t} = same(v{t}, {e});"));
                self.v[t] = n;
            }
            16 => {
                let n = self.v[i];
                if self.holds(t, n) || self.below(20) == 0 {
                    if t != i {
                        self.check(t, n);
                    }
                    self.line(format!("v{t} = T{t}(v{i});"));
                    self.v[t] = n;
                }
            }
            17 => {
                self.line("for key in map_0 { print(key * 1000 + map_0[key]); }".to_string());
                for (k, v) in self.map.clone() {
                    self.print(k * 1000 + v);
                }
                self.line("for item in list_0 { n0 = (n0 + item) % 1000; }".to_string());
                self.n[0] = self.list.iter().fold(self.n[0], |sum, n| (sum + n) % 1000);
            }
            18 => {
                let (e, key) = self.stored(1);
                self.line(format!("match remove(edit map_0, {e}) {{ Option.Some {{ value }} => {{ v2 = value; print(value); }} Option.None => {{ print(\"none\"); }} }}"));
                match self.map.iter().position(|(k, _)| *k == key) {
                    Some(at) => {
                        self.v[2] = self.map.remove(at).1;
                        self.print(self.v[2]);
                    }
                    None => self.print("none"),
                }
            }
            19 => {
                // Only the arm that runs has a check, so the other one can have any number.
                let (limit, is_true) = (self.below(20) as i64, self.n[i]);
                let is_true = is_true > limit;
                let ((other, _), (e, n)) = (self.number(1), self.stored(t));
                let (yes, no) = if is_true { (e, other) } else { (other, e) };
                self.line(format!("v{t} = match n{i} > {limit} {{ true => {yes}, false => {no} }};"));
                self.v[t] = n;
            }
            _ => {
                let (e, n) = self.number(1);
                let fails = n % 2 == 0;
                // Too many programs would end here.
                if !fails && !self.holds(t, n) && self.below(20) > 0 {
                    return;
                }
                let (caught, c) = if fails { self.stored(t) } else { self.number(1) };
                if !fails {
                    self.check(t, n);
                }
                self.line(format!("v{t} = may_{t}({e}) catch {{ Bad.Even => {caught} }};"));
                self.v[t] = if fails { c } else { n };
            }
        }
        if self.below(3) == 0 {
            let (e, n) = self.leaf();
            self.line(format!("print({e});"));
            self.print(n);
        }
    }

    fn all(&mut self) {
        for i in 0..3 {
            self.line(format!("print(n{i}); print(v{i}); print(array[{i}]);"));
            for n in [self.n[i], self.v[i], self.array[i]] {
                self.print(n);
            }
        }
        self.line("print(s.a); print(s.b); print(option == Option.None); for item in list_0 { print(item); } for key in map_0 { print(key); print(map_0[key]); }".to_string());
        let all: Vec<i64> = self.s.to_vec();
        all.iter().for_each(|n| self.print(n));
        self.print(self.option.is_none());
        self.list.clone().iter().for_each(|n| self.print(n));
        self.map.clone().iter().for_each(|(k, v)| {
            self.print(k);
            self.print(v);
        });
    }
}

/// Both engines against the model: the same output up to the first number that does not fit, and
/// then the report with this number. So no number outside its limit is ever printed or used.
#[test]
fn random_limits() {
    let seeds: u64 = std::env::var("VET_LIMIT_SEEDS").map_or(24, |n| n.parse().expect("a number"));
    let (checks, bugs) = (std::sync::atomic::AtomicU64::new(0), std::sync::atomic::AtomicU64::new(0));
    for some in (0..seeds).collect::<Vec<_>>().chunks(64) {
        for_all(some, |seed| {
            let mut rng = vet::inputs::Rng::new(*seed);
            let kinds = [0; 3].map(|_| rng.below(KINDS.len() as u64) as usize);
            let mut w = World { rng, kinds, n: [3, 40, -9], v: [0; 3], s: [0; 2], list: vec![], array: [0; 3], map: vec![], option: None, code: String::new(), out: String::new(), checks: 0, bug: None };
            let first: Vec<i64> = (0..3).map(|t| w.near(t, 0)).collect();
            (w.v, w.s, w.array) = ([first[0], first[1], first[2]], [first[0], first[1]], [first[1]; 3]);
            for _ in 0..180 {
                w.statement();
            }
            w.all();
            let mut code = "error Bad {\n  Even,\n}\n\nstruct S {\n  a: T0,\n  b: T1,\n}\n\nfn same<T>(read one: T, take two: T) -> T {\n  return two;\n}\n\nfn number(n: Int) -> Int {\n  return n;\n}\n".to_string();
            for t in 0..3 {
                code += &format!("\ntype T{t} = Int where {};\n\nfn take_{t}(m: T{t}) -> Int {{\n  return m * 2;\n}}\n\nfn give_{t}(n: Int) -> T{t} {{\n  return n;\n}}\n\nfn set_{t}(edit m: T{t}, n: Int) {{\n  m = n;\n}}\n\nfn may_{t}(n: Int) -> T{t}\n  errors Bad\n{{\n  if n % 2 == 0 {{\n    fail Bad.Even;\n  }}\n  return n;\n}}\n", KINDS[w.kinds[t]].0);
            }
            code += &format!("\n{}", main_with(&format!("  var n0 = number(3); var n1 = number(40); var n2 = number(-9);\n  var v0 = T0({0}); var v1 = T1({1}); var v2 = T2({2});\n  var s = S {{ a: {0}, b: {1} }}; var array = [T1({1}); 3];\n  var list_0 = list<T0> []; var map_0 = map<T1, T2> []; var option = Option<T2>.None;\n{3}", first[0], first[1], first[2], w.code)));
            let (out, err) = assert_same(&format!("random-{seed}"), &code);
            let same = out.lines().zip(w.out.lines()).take_while(|(a, b)| a == b).count();
            assert!(out == w.out, "{code}\nseed {seed}: after {same} lines, the engines print {:?} and the model {:?}\n{err}{:?}", out.lines().nth(same), w.out.lines().nth(same), w.bug);
            match w.bug {
                None => assert_eq!(err, "", "seed {seed}\n{code}"),
                Some((n, t)) => assert!(err.starts_with(&format!("error R019: {n} is outside the limit of `T{t}`: {}\n", KINDS[w.kinds[t]].0)), "seed {seed}: {n}, T{t}\n{err}\n{code}"),
            }
            checks.fetch_add(w.checks, std::sync::atomic::Ordering::Relaxed);
            bugs.fetch_add(u64::from(w.bug.is_some()), std::sync::atomic::Ordering::Relaxed);
        });
    }
    let (checks, bugs) = (checks.into_inner(), bugs.into_inner());
    println!("{checks} numbers inside, {bugs} of {seeds} programs ended with one outside");
    assert!(checks > seeds * 60 && bugs * 10 > seeds && bugs < seeds, "{checks} {bugs}");
}

// ---------------------------------------------------------------- generated inputs

/// What `vet check` prints for a program with one seed, without the `replay` lines.
fn with_seed(name: &str, code: &str, seed: u64) -> String {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let out = vet(&dir, &["check", "t.vet", "--seed", &seed.to_string()]);
    text(&out.stdout) + &text(&out.stderr)
}

/// The body looks for a number outside the limit in each kind of value. None may come, also not
/// while an input gets smaller: the second function always has a bug.
#[test]
fn generated_inputs_stay_inside_the_limit() {
    let limits = [("self >= 1 && self <= 12", "n < 1 || n > 12"), ("self % 6 == 5 && self > -40", "n % 6 != 5 || n <= -40"), ("self == 4 || self == 900 || self < -5000000000", "n != 4 && n != 900 && n >= -5000000000"), ("self > 9223372036854775800", "n <= 9223372036854775800")];
    let values = [
        ("m: A", "see(m);"),
        ("m: [A; 3]", "for n in m { see(n); }"),
        ("read m: List<A>", "for n in m { see(n); }"),
        ("m: S", "see(m.a); for n in m.all { see(n); }"),
        ("m: E", "match m { E.One { a } => { see(a); } E.Two { s } => { see(s.a); } E.Three => { } }"),
        ("m: Option<A>", "match m { Option.Some { value } => { see(value); } Option.None => { } }"),
        ("read m: Map<A, S>", "for n in m { see(n); see(m[n].a); }"),
        ("read m: Map<K, Int>", "for k in m { see(k.a); }"),
        ("read m: List<Option<A>>", "for o in m { match o { Option.Some { value } => { see(value); } Option.None => { } } }"),
        ("edit m: List<A>", "for n in m { see(n); }"),
        ("m: A, o: A", "if m < o { see(m); see(o); }"),
        ("read m: G<A>", "see(m.a); for n in m.more { see(n); }"),
    ];
    let all: Vec<_> = limits.iter().enumerate().flat_map(|(i, limit)| values.iter().enumerate().map(move |(j, value)| (i * 100 + j, limit, value))).collect();
    for_all(&all, |(i, (limit, outside), (param, body))| {
        // `n` stays a name of an Int, so the function itself adds no limit.
        let code = format!("type A = Int where {limit};\n\nstruct S {{\n  a: A,\n  all: [A; 2],\n}}\n\nstruct K {{\n  a: A,\n  on: Bool,\n}}\n\nstruct G<T> {{\n  a: T,\n  more: List<T>,\n}}\n\nenum E {{\n  One {{ a: A }},\n  Two {{ s: S }},\n  Three,\n}}\n\nfn see(n: Int)\n  requires !({outside})\n{{\n}}\n\nfn f({param}) {{\n  {body}\n}}\n\nfn always({param}) -> Int {{\n  {body}\n  return 1 / (2 - 2);\n}}\n");
        for seed in 0..3 {
            let out = with_seed(&format!("inside-{i}-{seed}"), &code, seed);
            assert!(!out.contains("R012") && !out.contains("t.f,") && out.matches("error R002").count() == 1, "{out}\n{code}");
        }
    });
}

/// Here no check can refuse a number outside, so only the generator, the shrinker and the reader of a
/// token keep them away. The reader takes no token with such a number. The example gives inputs that
/// others are made from, to `f` itself and through `caller`.
#[test]
fn an_input_that_nothing_checks_is_still_inside() {
    let shapes = [("m: A", "9"), ("m: [A; 3]", "[9, 8, 7]"), ("read m: List<A>", "list [9, 8]"), ("m: S", "S { a: 9, all: [8, 7] }"), ("m: Option<A>", "Option.Some { value: 9 }"), ("read m: Map<A, S>", "map [9: S { a: 8, all: [7, 9] }]"), ("read m: Map<K, Int>", "map [K { a: 9, on: true }: 3]"), ("read m: G<A>", "G { a: 9, more: list [8] }"), ("edit m: List<A>", "edit list [9, 8]")];
    let types = "type A = Int where self >= 7 && self <= 9;\n\nstruct S {\n  a: A,\n  all: [A; 2],\n}\n\nstruct K {\n  a: A,\n  on: Bool,\n}\n\nstruct G<T> {\n  a: T,\n  more: List<T>,\n}\n\n";
    for_all(&shapes.iter().enumerate().collect::<Vec<_>>(), |(i, (param, value))| {
        for with_example in [false, true] {
            let example = if with_example { format!("\n  example f({value}) == 1") } else { String::new() };
            let caller = match with_example && !value.starts_with("edit") {
                true => format!("\nfn caller(n: Int) -> Int\n  example caller(0) == 1\n{{\n  if n != 0 {{\n    return 1;\n  }}\n  return f({value});\n}}\n"),
                false => String::new(),
            };
            // The bug is always there, but an example must not end with it.
            let code = format!("{types}fn f({param}) -> Int{example}\n{{\n  return 1;\n}}\n{caller}\nfn always({param}) -> Int {{\n  return 1 / (2 - 2);\n}}\n");
            let dir = folder(&format!("unchecked-{i}-{with_example}"));
            std::fs::write(dir.join("t.vet"), &code).expect("writable");
            let out = end(&vet(&dir, &["check", "t.vet"])).0;
            assert!(out.contains("error R002") && out.matches("error").count() == 1, "{out}\n{code}");
            let token = out.split("--replay ").nth(1).and_then(|t| t.split_whitespace().next()).expect("a token");
            let (again, err, _) = end(&vet(&dir, &["check", "t.always", "--replay", token]));
            assert!(again.contains("error R002"), "{again}{err}\n{code}");
            let shown: Vec<&str> = out.lines().filter(|l| l.starts_with("  value     m")).collect();
            assert!(shown.iter().all(|l| !l.contains("a: 0") && !l.contains("m = 0") && !l.contains("[0")), "{out}");
        }
    });
}

/// The ends of a range, the numbers next to them, and the literals of the source come with each seed.
/// The smallest input that has the bug is shown.
#[test]
fn generated_inputs_find_the_ends_and_the_literals() {
    let cases = [
        ("self >= 1 && self <= 12", "10 / (m - 12)", "m = 12"),
        ("self >= 1 && self <= 12", "10 / (m - 1)", "m = 1"),
        ("self >= 1 && self <= 12", "10 / (m - 11)", "m = 11"),
        ("self >= 1 && self <= 12", "10 / (m - 7)", "m = 7"),
        ("self >= 0 && self <= 1000000", "10 / (m - 1000000)", "m = 1000000"),
        ("self >= 0 && self <= 1000000", "10 / (m - 999999)", "m = 999999"),
        ("self >= 0 && self <= 1000000", "10 / (m - 4711)", "m = 4711"),
        ("self >= -500 && self < 70000000000", "10 / (m - 69999999999)", "m = 69999999999"),
        ("self > 20 || self < -20", "10 / (m - 21)", "m = 21"),
        ("self > 20 || self < -20", "10 / (m + 21)", "m = -21"),
        ("self % 2 == 0", "10 / (m - 4)", "m = 4"),
        ("self % 2 == 0", "10 / (m - 4712)", "m = 4712"),
        ("self % 2 == 0 && self > 1000", "10 / (m - 1002)", "m = 1002"),
        ("self * self <= 10000", "10 / (m - 100)", "m = 100"),
        ("self == 3 || self == 17 || self == 5000", "10 / (m - 17)", "m = 17"),
        ("self == 3 || self == 17 || self == 5000", "10 / (m - 5000)", "m = 5000"),
        ("self >= 100 && self <= 200", "10 / (m / 200 - 1)", "m = 200"),
        ("self >= 100 && self <= 200", "10 / (m / 130 - 1)", "m = 130"),
        ("self >= -200 && self <= -100", "10 / (m / -1000)", "m = -100"),
    ];
    for_all(&cases.iter().enumerate().collect::<Vec<_>>(), |(i, (limit, body, want))| {
        let code = format!("type A = Int where {limit};\n\nfn f(m: A) -> Int {{\n  return {body};\n}}\n");
        for seed in 0..8 {
            let out = with_seed(&format!("ends-{i}-{seed}"), &code, seed);
            assert!(out.contains("error R002") && out.contains(&format!("  value     {want}\n")), "seed {seed}: {out}\n{code}");
        }
    });
}

/// Several parameters with one limit are also equal and next to each other, as for an `Int`.
#[test]
fn limited_numbers_relate_to_each_other() {
    for (i, (params, body)) in [("a: A, b: A", "10 / (a - b)"), ("a: A, b: A", "10 / (a - b - 1)"), ("a: A, n: Int", "10 / (a - n)"), ("read items: List<A>, a: A", "10 / (len(items) - a)"), ("read m: Map<A, Int>, a: A", "10 / match has(m, a) { true => 0, false => 1 }")].iter().enumerate() {
        for seed in 0..4 {
            let out = with_seed(&format!("related-{i}-{seed}"), &format!("type A = Int where self >= 0 && self <= 100000;\n\nfn f({params}) -> Int {{\n  return {body};\n}}\n"), seed);
            assert!(out.contains("error R002"), "{params}, seed {seed}: {out}");
        }
    }
}

/// An overflow with numbers that the limit names is a bug and no warning, because its author said
/// that they come. Without an end, it is the same as with an `Int`.
#[test]
fn a_wide_limit_says_that_wide_numbers_come() {
    for (limit, word) in [("self >= 0 && self <= 9000000000000000000", "error"), ("self >= 0", "warning"), ("self != 5", "warning")] {
        let out = with_seed("wide", &format!("type A = Int where {limit};\n\nfn f(m: A) -> Int {{\n  return m * 4;\n}}\n"), 0);
        assert!(out.contains(&format!("{word} R001")), "{limit}: {out}");
    }
    // A short range at an end of an Int: each number of the type gives an overflow.
    for (limit, op) in [("self < -9223372036854775806", "-"), ("self == -9223372036854775808", "-"), ("self > 9223372036854775800", "+")] {
        let out = with_seed("end", &format!("type A = Int where {limit};\n\nfn f(m: A) -> Int {{\n  return m {op} 9;\n}}\n"), 0);
        assert!(out.contains("error R001"), "{limit}: {out}");
    }
    let out = with_seed("narrow", "type A = Int where self >= 0 && self <= 1000000;\n\nfn f(a: A, b: A, c: A) -> Int {\n  return a * b * c;\n}\n", 0);
    assert!(out.ends_with(": no problems\n"), "{out}");
}

/// A token has values for one signature, and the limit is a part of it.
#[test]
fn a_token_belongs_to_the_limit() {
    let dir = folder("token");
    let code = |limit: &str, last: &str| format!("const LAST = {last};\n\ntype A = Int where {limit};\n\nstruct S {{\n  a: A,\n}}\n\nfn f(read all: List<S>) -> Int {{\n  for s in all {{\n    if s.a > 5 {{\n      return 1 / (s.a - s.a);\n    }}\n  }}\n  return 0;\n}}\n");
    let write = |limit: &str, last: &str| std::fs::write(dir.join("t.vet"), code(limit, last)).expect("writable");
    write("self >= 1 && self <= LAST", "12");
    let out = end(&vet(&dir, &["check", "t.vet"])).0;
    assert!(out.contains("  value     all = list [S { a: 6 }]\n"), "{out}");
    let token = out.split("--replay ").nth(1).and_then(|t| t.split_whitespace().next()).expect("a token").to_string();
    let replay = || end(&vet(&dir, &["check", "t.f", "--replay", &token]));
    assert!(replay().0.contains("  value     all = list [S { a: 6 }]\n"));
    for (limit, last) in [("self >= 1 && self < LAST", "12"), ("self >= 1 && self <= LAST", "4"), ("self >= 1 && self <= LAST", "13")] {
        write(limit, last);
        let (out, err, code) = replay();
        assert!(out.is_empty() && err.starts_with("vet: cannot use this replay token: ") && code == 2, "{out}{err}{code}");
    }
}

/// With the advice of the report, nothing is wrong any more.
#[test]
fn the_advice_for_r019_works() {
    let month = "type Month = Int where self >= 1 && self <= 12;\n\n";
    for (i, (code, fix, after)) in [
        (
            "fn f(month: Month) -> Int {\n  var m = month;\n  m = m + 1;\n  return m;\n}\n",
            "`m` is a `Month`, because its first value is one. If it must hold other numbers, start it with `var m = Int(..)`. If not, check the number before this assignment",
            "fn f(month: Month) -> Int {\n  var m = Int(month);\n  m = m + 1;\n  return m;\n}\n",
        ),
        (
            "fn g(m: Month) -> Int {\n  return m;\n}\n\nfn f(n: Int) -> Int {\n  return g(n);\n}\n",
            "declare the parameter as `n: Month`, so that the caller has the check. If the number comes from an input and nobody can promise it, write `match Month.from(n) { .. }` and say in `Option.None` what happens with a number outside the limit",
            "fn g(m: Month) -> Int {\n  return m;\n}\n\nfn f(n: Month) -> Int {\n  return g(n);\n}\n\nfn h(n: Int) -> Int {\n  return match Month.from(n) { Option.Some { value } => g(value), Option.None => 0 };\n}\n",
        ),
        (
            "fn f(n: Int) -> Month {\n  return n + 1;\n}\n",
            "write `match Month.from(n + 1) { .. }` and say in `Option.None` what happens with a number outside the limit, or add a `requires` to `f` that keeps it inside the limit",
            "fn f(n: Int) -> Month\n  requires n >= 0 && n < 12\n{\n  return n + 1;\n}\n",
        ),
        (
            "fn f(n: Int) -> Month {\n  return n % 100 + 1;\n}\n",
            "write `match Month.from(n % 100 + 1) { .. }` and say in `Option.None` what happens with a number outside the limit",
            "fn f(n: Int) -> Month {\n  return match Month.from(n % 100 + 1) { Option.Some { value } => value, Option.None => 12 };\n}\n",
        ),
        (
            "fn f(read all: List<Int>) -> Month {\n  return len(all);\n}\n",
            "write `match Month.from(len(all)) { .. }` and say in `Option.None` what happens with a number outside the limit, or add a `requires` to `f` that keeps it inside the limit",
            "fn f(read all: List<Int>) -> Month\n  requires len(all) > 0 && len(all) <= 12\n{\n  return len(all);\n}\n",
        ),
        (
            "fn two() -> Int {\n  return 20;\n}\n\nfn f() -> Month {\n  return two();\n}\n",
            "write `match Month.from(two()) { .. }` and say in `Option.None` what happens with a number outside the limit",
            "fn two() -> Int {\n  return 20;\n}\n\nfn f() -> Month {\n  return match Month.from(two()) { Option.Some { value } => value, Option.None => 1 };\n}\n",
        ),
        (
            "fn next(edit n: Int) -> Int\n  requires n < 1000000 && n > -1000000\n{\n  n = n + 1;\n  return n;\n}\n\nfn f(edit n: Int) -> Month\n  requires n < 1000 && n > -1000\n{\n  return next(edit n);\n}\n",
            "`requires` on line 11 allows `n = -1`, but `next(edit n)` must be inside the limit of `Month`: correct the number, or correct that `requires`",
            "fn next(edit n: Int) -> Int\n  requires n < 1000000 && n > -1000000\n{\n  n = n + 1;\n  return n;\n}\n\nfn f(edit n: Int) -> Month\n  requires n < 1000 && n > -1000\n{\n  let number = next(edit n);\n  if number < 1 || number > 12 {\n    return 1;\n  }\n  return number;\n}\n",
        ),
        (
            "fn next(edit n: Int) -> Int {\n  n = n % 100 + 1;\n  return n;\n}\n\nfn f(edit n: Int) -> Month {\n  return next(edit n);\n}\n",
            "store `next(edit n)` in a `let`, and ask `Month.from(..)` whether it is inside the limit",
            "fn next(edit n: Int) -> Int {\n  n = n % 100 + 1;\n  return n;\n}\n\nfn f(edit n: Int) -> Month {\n  let number = next(edit n);\n  return match Month.from(number) { Option.Some { value } => value, Option.None => 1 };\n}\n",
        ),
        (
            "fn bump(edit m: Month) {\n  m = m % 12 + 1;\n}\n\nfn f(n: Int) -> Int {\n  var all = map<Int, Month> [];\n  bump(edit all[n]);\n  return len(all);\n}\n",
            "",
            "fn bump(edit m: Month) {\n  m = m % 12 + 1;\n}\n\nfn f(n: Int) -> Int {\n  var all = map<Int, Month> [];\n  if !has(all, n) { insert(edit all, n, 1); }\n  bump(edit all[n]);\n  return len(all);\n}\n",
        ),
    ]
    .iter()
    .enumerate()
    {
        let out = with_seed(&format!("advice-{i}"), &format!("{month}{code}"), 0);
        // The last one is a missing key. Its first value in the advice must be a right one.
        let is_right = if fix.is_empty() { out.contains("error R018") && out.contains("{ insert(edit all, n, 1); }") } else { out.contains("error R019") && out.contains(&format!("  fix       {fix}\n")) };
        assert!(is_right, "{out}");
        let out = with_seed(&format!("advised-{i}"), &format!("{month}{after}"), 0);
        assert!(out.ends_with(": no problems\n"), "{out}");
    }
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
        // `A.from` decides the same for each number, and stops at none.
        let body: Vec<String> = numbers.iter().map(|n| format!("  print(A.from(number({})) != Option.None);", shown(*n))).collect();
        let code = format!("{declared}\nfn number(n: Int) -> Int {{\n  return n;\n}}\n\n{}", main_with(&body.join("\n")));
        let (out, err) = assert_same(&format!("asked-{i}"), &code);
        assert_eq!((out, err.as_str()), (numbers.iter().map(|n| format!("{}\n", limit.holds(*n))).collect::<String>(), ""), "{condition}");
        // And all others stop `A(n)`.
        let outside: Vec<i64> = numbers.iter().copied().filter(|n| !limit.holds(*n)).collect();
        for_all(&outside.iter().step_by(outside.len() / 4 + 1).collect::<Vec<_>>(), |n| {
            let (_, err) = assert_same(&format!("other-{i}-{n}"), &text(i, **n));
            assert!(err.starts_with(&format!("error R019: {n} is outside the limit of `A`: {condition}\n")), "{err}");
        });
    }
    assert!(inside > 80, "{inside}");
}
