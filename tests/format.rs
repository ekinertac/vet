// Tests for the formatter and the `vet fmt` command: the sample layout, parentheses
// (by table and by random expression trees), comments in unusual places, blank
// lines, line width, and the exit codes of `vet fmt`.
// Calls `vet::format::format`, `vet::cli::{run, format_checked}` and the parser;
// the random trees use a small fixed-seed generator, so a failure repeats.
// Most tests use inline text; one loops over `programs/ok` (ruling P6).

use vet::cli::{format_checked, run};
use vet::format::format;
use vet::lexer::{lex, Source};
use vet::parser::{dump, parse};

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

const SAMPLE_ONE_LINE: &str = "struct Range { low: Int, high: Int } error MathError { Empty } pub fn middle(range: Range) -> Int errors MathError requires range.low >= 0 ensures result <= range.high example middle(Range { low: 2, high: 6 }) == 4 { if range.low > range.high { fail MathError.Empty; } return range.low + (range.high - range.low) / 2; } pub fn main() effects Console { let value = middle(Range { low: 1, high: 9 }) catch { MathError.Empty => 0, }; print(value); }";

fn parsed(text: &str) -> vet::ast::Ast {
    parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("expected a parse of:\n{text}\ngot {r:?}"))
}

fn fmt(text: &str) -> String {
    format(&parsed(text))
}

/// Formats, then checks that the result is stable, keeps the tree and keeps
/// every comment.
fn fmt_checked(text: &str) -> String {
    let once = fmt(text);
    assert_eq!(fmt(&once), once, "not stable for:\n{text}\nfirst pass:\n{once}");
    assert_eq!(dump(&parsed(text)), dump(&parsed(&once)), "meaning changed for:\n{text}\n->\n{once}");
    assert_eq!(comments(text), comments(&once), "comments changed for:\n{text}\n->\n{once}");
    once
}

fn assert_fmt(input: &str, expected: &str) {
    assert_eq!(fmt_checked(input), expected, "input:\n{input}");
}

fn comments(text: &str) -> Vec<String> {
    let mut v: Vec<String> =
        lex(&Source::new("t.vet", text)).comments.into_iter().map(|c| c.text.trim_end().to_string()).collect();
    v.sort();
    v
}

/// The formatted form of `let x = <expr>;` as the text between `let x = ` and `;`.
fn expr_fmt(expr: &str) -> String {
    let out = fmt_checked(&format!("fn f() {{ let x = {expr}; }}"));
    let line = out.lines().nth(1).expect("a statement line").trim();
    line.strip_prefix("let x = ").and_then(|s| s.strip_suffix(';')).expect("a let line").to_string()
}

// ---------------------------------------------------------------- layout

#[test]
fn sample_is_unchanged() {
    assert_eq!(fmt_checked(SAMPLE), SAMPLE);
}

#[test]
fn normalizes_layout() {
    assert_eq!(fmt_checked(SAMPLE_ONE_LINE), SAMPLE);
}

#[test]
fn programs_are_formatted_and_keep_their_meaning() {
    for dir in [concat!(env!("CARGO_MANIFEST_DIR"), "/programs/ok"), concat!(env!("CARGO_MANIFEST_DIR"), "/programs/tools")] {
        let mut count = 0;
        for entry in std::fs::read_dir(dir).expect("the folder exists") {
            let path = entry.expect("a directory entry").path();
            if path.extension().is_some_and(|e| e == "vet") {
                let text = std::fs::read_to_string(&path).expect("readable");
                assert_eq!(fmt_checked(&text), text, "{} is not in formatted form", path.display());
                count += 1;
            }
        }
        assert!(count > 0, "no programs found in {dir}");
    }
}

#[test]
fn is_stable() {
    for text in [SAMPLE, SAMPLE_ONE_LINE, STATEMENTS_IN, DECLS_IN] {
        let once = fmt(text);
        assert_eq!(fmt(&once), once);
    }
}

#[test]
fn keeps_meaning() {
    for text in [SAMPLE, SAMPLE_ONE_LINE, STATEMENTS_IN, DECLS_IN] {
        assert_eq!(dump(&parsed(text)), dump(&parsed(&fmt(text))));
    }
}

const STATEMENTS_IN: &str = "fn  f( a:Int,b : Int )->Int{let x=1;var y = [1,2];y[0]=x;if a<b{return 1;}else if a==b{return 2;}else{return 3;}while true{break;}for i in 0..10{continue;}match a{1=>{return 1;}_=>{return 0;}}}";

#[test]
fn formats_every_statement_kind() {
    let expected = "\
fn f(a: Int, b: Int) -> Int {
  let x = 1;
  var y = [1, 2];
  y[0] = x;
  if a < b {
    return 1;
  } else if a == b {
    return 2;
  } else {
    return 3;
  }
  while true {
    break;
  }
  for i in 0..10 {
    continue;
  }
  match a {
    1 => {
      return 1;
    }
    _ => {
      return 0;
    }
  }
}
";
    assert_eq!(fmt_checked(STATEMENTS_IN), expected);
}

const DECLS_IN: &str = "struct  S{a:Int,b:[Int;3]} enum Shape{Circle{radius:Float},Square{side:Float,},None} error E{A,B{code:Int}} pub fn g(){} fn h()->[Int;2]{return [0;2];}";

#[test]
fn formats_declarations() {
    let expected = "\
struct S {
  a: Int,
  b: [Int; 3],
}

enum Shape {
  Circle { radius: Float },
  Square { side: Float },
  None,
}

error E {
  A,
  B { code: Int },
}

pub fn g() {}

fn h() -> [Int; 2] {
  return [0; 2];
}
";
    assert_eq!(fmt_checked(DECLS_IN), expected);
}

const NEW_FORMS: &str = "\
struct Lexed {
  tokens: List<List<Int>>,
  kinds: Pair<Int, [Option<Text>; 3]>,
}

fn first(edit out: List<Int>, take key: Text, read rows: [Int; 2], n: Int) -> Option<Int>
  example first(edit list [1], \"a\", [1, 2], -5) == Option.None
  example first(edit [2, 1], edit -5, edit 'a', edit \"b\") == (Option<Int>.Some { value: 1 })
{
  append(edit out, take key);
  push(edit state.rows[n + 1].names, copy(rows[0..n]));
  return Option<Int>.None;
}

fn lists() {
  let a = list [1, 2];
  let b = list<Int> [];
  let c = list<List<Text>> [list [], list [\"a\"]];
  let d = take state.out;
  let e = (take state).out;
  let f = join(take a)?;
  let g = list [0; n + 1];
  let h = list<[Int; 2]> [[0; 2]; len(a)];
}

fn maps(read m: Map<Text, List<Int>>) {
  let a = map [1: 2, n: m[\"a\"][0]];
  let b = map<Int, Map<Int, Bool>> [];
}

fn sort(edit items: [Int], edit rows: [List<Int>], p: Int) {
  sort(edit items[0..p], edit rows[p + 1..len(rows)], 0);
  swap(edit items, p, p - 1);
}

fn characters(read word: Text) {
  let quote = '\\'';
  let others = ['\"', '\\\\', '\\n', '\\t', '\\r', 'é', ' '];
  print(\"a\\r\\n'\");
  for c in word[a + 1..len(word) - 1] {
    match c {
      'a' => {}
      '\\n' => {}
      _ => {}
    }
  }
  for name in names {
    print(name);
  }
  match word[0..2] {
    \"fn\\r\" => {}
    \"\" => {}
    _ => {}
  }
  let kind = match word {
    \"let\" => 1,
    _ => 2,
  };
}
";

#[test]
fn new_forms_are_canonical() {
    assert_eq!(fmt_checked(NEW_FORMS), NEW_FORMS);
    for (input, expected) in [
        ("list[1,2 ,]", "list [1, 2]"),
        ("list < Int > [ ]", "list<Int> []"),
        ("list[ 0 ;(n+1) ]", "list [0; n + 1]"),
        ("list<Int>[(0);n]", "list<Int> [0; n]"),
        ("g(edit  x[ 0 ..(n) ])", "g(edit x[0..n])"),
        ("Option < Int > . None","Option<Int>.None"),
        ("Option<Int>.Some{value:1}", "Option<Int>.Some { value: 1 }"),
        ("x[ a .. (b + 1) ]", "x[a..b + 1]"),
        ("x[(a)..b.c]", "x[a..b.c]"),
        ("g(edit  x,take   y)", "g(edit x, take y)"),
        ("g(edit(x), edit - 5, (edit)[0])", "g(edit(x), edit - 5, edit[0])"),
        ("(take x).a + (take x)[0] + (take x)", "(take x).a + (take x)[0] + take x"),
        ("(take x)[0..1] == (take x)?", "(take x)[0..1] == take x?"),
        ("(a + b)[0..1]", "(a + b)[0..1]"),
        ("-(take x)", "-take x"),
    ] {
        assert_eq!(expr_fmt(input), expected, "input `{input}`");
    }
    // A field under its own name has one spelling.
    for (input, expected) in [
        ("match o{E.A{a:b ,c,}=>b}", "  let x = match o {\n    E.A { a: b, c } => b,\n  };\n"),
        ("g()catch{E.A{a :a, b: a1}=>a}", "  let x = g() catch {\n    E.A { a, b: a1 } => a,\n  };\n"),
    ] {
        let out = fmt_checked(&format!("fn f() {{ let x = {input}; }}"));
        assert!(out.contains(expected), "{out}");
    }
    let out = fmt_checked("fn f() { match o { E.A { a : b, // why\n c: c } => { } } }");
    assert!(out.contains("    // why\n    E.A { a: b, c } => {}\n"), "{out}");
    let out = fmt_checked("fn f() { for x in (R { a: 1 }).a { } match (Option<Int>.Some { value: 1 }) { _ => { } } }");
    assert!(out.contains("for x in (R { a: 1 }).a {}") && out.contains("match (Option<Int>.Some { value: 1 }) {"), "{out}");
}

const GENERIC_TYPES: &str = "\
struct Pair<A, B> {
  a: A,
  b: B,
}

enum Either<A, B> {
  Left { value: A },
  Right { value: List<Pair<A, B>> },
}

fn use(read p: Pair<Int, List<Text>>, n: Int) -> Pair<Int, Bool>
  example use((Pair<Int, List<Text>> { a: 1, b: list [] }), 2) == (Pair<Int, Bool> { a: 1, b: true })
{
  let e = Either<Int, [Text; 2]>.Left { value: 1 };
  if n < 1 && n > (2 + n) * 2 {
    return Pair<Int, Bool> { a: 1, b: true };
  }
  if e == (Pair<Int, Bool> { a: n, b: true }) {
    return Pair { a: 1, b: n < n };
  }
}
";

#[test]
fn generic_types_parse_and_format() {
    let expected = GENERIC_TYPES.replace("use((Pair<Int, List<Text>> { a: 1, b: list [] }), 2)", "use(Pair<Int, List<Text>> { a: 1, b: list [] }, 2)");
    assert_eq!(fmt_checked(GENERIC_TYPES), expected);
    let tree = dump(&parsed(GENERIC_TYPES));
    for part in [
        "(struct Pair<A, B> (a A) (b B))",
        "(enum Either<A, B> (Left (value A)) (Right (value List<Pair<A, B>>)))",
        "(lit Pair<Int, Bool> (a 1) (b true))",
        "(lit Either<Int, [Text; 2]>.Left (value 1))",
        "(lit Pair (a 1) (b (< n n)))",
    ] {
        assert!(tree.contains(part), "{part} is not in\n{tree}");
    }
    for (input, expected) in [
        ("Pair < Int,Bool > {a : 1,b:true}", "Pair<Int, Bool> { a: 1, b: true }"),
        ("Box<Pair<Int, [Int;2]>>{a: 1}", "Box<Pair<Int, [Int; 2]>> { a: 1 }"),
        ("Box<Int> { a: 1 }.a", "Box<Int> { a: 1 }.a"),
        ("match (Box<Int> { a: 1 }).a { _ => 1 }", "match (Box<Int> { a: 1 }).a {\n    _ => 1,\n  }"),
    ] {
        let out = fmt_checked(&format!("fn f() {{ let x = {input}; }}"));
        assert!(out.contains(&format!("let x = {expected};")), "{input}:\n{out}");
    }
    // A comment between the types goes the way of the one after a name.
    assert_eq!(fmt_checked("struct Pair<A, // first\n B> { a: A, b: B }"), "// first\nstruct Pair<A, B> {\n  a: A,\n  b: B,\n}\n");
}

#[test]
fn generic_functions_parse_and_format() {
    let text = "fn exchange<T>(edit a: T, edit b: T) {}\n\npub fn first<Key, Value>(read all: List<Pair<Key, Value>>, take other: Value) -> Value\n  requires len(all) > 0\n{\n  return other;\n}\n";
    assert_eq!(fmt_checked(text), text);
    let tree = dump(&parsed(text));
    assert!(tree.contains("(fn exchange<T> (") && tree.contains("(fn pub first<Key, Value> ("), "{tree}");
    assert_eq!(fmt_checked("fn f < A,B > (read a:A,read b : B){}"), "fn f<A, B>(read a: A, read b: B) {}\n");
    // The names count for the width of the header.
    let long = "fn combine<FirstType, SecondType>(read first: List<FirstType>, read second: List<SecondType>) {}\n";
    let broken = "fn combine<FirstType, SecondType>(\n  read first: List<FirstType>,\n  read second: List<SecondType>,\n) {}\n";
    assert_eq!(fmt_checked(&long.replace("combine", "combine_with_all_of_them")), broken.replace("combine", "combine_with_all_of_them"));
    // Comments go the way of those in another header.
    assert_eq!(fmt_checked("fn f<A, // first\n B>(read a: A, read b: B) { }"), "// first\nfn f<A, B>(read a: A, read b: B) {}\n");
    assert_eq!(fmt_checked("fn f<A, // first\n B>() // last\n errors E { }"), "// first\nfn f<A, B>() // last\n  errors E\n{}\n");
}

/// One line, indented as the other clauses, and the `{` stands alone.
#[test]
fn where_is_canonical() {
    let text = "fn first<K, V>(read all: List<Pair<K, V>>, read key: K) -> Int\n  where K: Equal\n{\n  return 1;\n}\n\nfn last<K, V>(read key: K, read value: V)\n  where V: Order, K: Equal\n  requires key == key\n{}\n";
    assert_eq!(fmt_checked(text), text);
    assert_eq!(fmt_checked("fn f<A,B>(read a:A,read b:B)where A:Order,B :Equal requires a<a{}"), "fn f<A, B>(read a: A, read b: B)\n  where A: Order, B: Equal\n  requires a < a\n{}\n");
    // Comments go the way of those in another clause.
    assert_eq!(
        fmt_checked("fn f<A, B>(read a: A, read b: B) // header\n  // above\n  where // inside\n    A: Order, // first\n    B: Equal // last\n  // below\n{ }"),
        "fn f<A, B>(read a: A, read b: B) // header\n  // above\n  // inside\n  // first\n  where A: Order, B: Equal // last\n  // below\n{}\n"
    );
}

/// One more token at every place, or one token instead of another. Most results do not
/// parse. The others are forms that nobody wrote down here: each must keep its meaning
/// in the formatter, and the type checker must not panic.
#[test]
fn changed_new_forms_keep_their_meaning() {
    let words = ["edit", "take", "read", "list", "list []", "map", "map [1: 2]", ":", "'a'", "\"a\"", "(", ")", "[", "]", "[0]", "[0..1]", "<", ">", "<Int>", "..", ".", ".x", "-", "?", "x", "5", "{", "}", ",", ";"];
    // Always wrong, as the others: `f` cannot fail, and `missing` has no declaration.
    let function = "fn f<A, B>(read a: A, take b: List<B>) -> A requires len(b) > 0 { return f(a, b)?; } fn g() { missing(); missing(missing); }";
    let tokens = [NEW_FORMS, GENERIC_TYPES, function].map(|forms| lex(&Source::new("t.vet", forms)).tokens.into_iter().map(move |t| (forms, t)));
    let mut count = 0;
    for (forms, t) in tokens.into_iter().flatten() {
        let (from, to) = (t.span.start as usize, t.span.end as usize);
        for word in words {
            for start in [from, to] {
                let text = format!("{} {word} {}", &forms[..start], &forms[to..]);
                if let Ok(tree) = parse(&Source::new("t.vet", &text)) {
                    let once = format(&tree);
                    let again = parse(&Source::new("t.vet", &once)).unwrap_or_else(|r| panic!("does not parse again: {r:?}\n{text}\n->\n{once}"));
                    assert_eq!(dump(&tree), dump(&again), "meaning changed:\n{text}\n->\n{once}");
                    assert_eq!(format(&again), once, "not stable:\n{text}");
                    assert!(vet::types::check_types(&tree).is_err());
                    count += 1;
                }
            }
        }
    }
    assert!(count > 1000, "only {count} programs parse");
}

#[test]
fn long_list_breaks() {
    let input = "fn f() { let a = list<Int> [first_parameter, second_parameter, third_parameter, fourth_parameter_value, fifth_parameter]; let b = list [first_parameter, second_parameter, third_parameter, fourth_parameter_value, fifth_parameter]; add(edit out, list [first_parameter, second_parameter, third_parameter, fourth_parameter_value, fifth]); }";
    let expected = "\
fn f() {
  let a = list<Int> [
    first_parameter,
    second_parameter,
    third_parameter,
    fourth_parameter_value,
    fifth_parameter,
  ];
  let b = list [
    first_parameter,
    second_parameter,
    third_parameter,
    fourth_parameter_value,
    fifth_parameter,
  ];
  add(
    edit out,
    list [first_parameter, second_parameter, third_parameter, fourth_parameter_value, fifth],
  );
}
";
    assert_fmt(input, expected);
    // As an array with a repeated value, it does not break between the value and the number.
    let input = "fn f() { let a = list [some_function(first_parameter, second_parameter, third_parameter_value); some_function_too(first)]; }";
    let expected = "\
fn f() {
  let a = list [some_function(
    first_parameter,
    second_parameter,
    third_parameter_value,
  ); some_function_too(first)];
}
";
    assert_fmt(input, expected);
}

#[test]
fn a_part_breaks_its_long_base() {
    let base = "some_function(first_parameter, second_parameter, third_parameter_value)";
    let input = format!("fn f() {{ let a = {base}[first_parameter..third]; let b = {base}[a..b]; let c = values[{base}..third_parameter]; let d = {base}[{base}..b]; }}");
    let broken = |ind: &str| format!("some_function(\n{ind}  first_parameter,\n{ind}  second_parameter,\n{ind}  third_parameter_value,\n{ind})");
    let expected = format!(
        "fn f() {{\n  let a = {0}[first_parameter..third];\n  let b = {base}[a..b];\n  let c = values[{0}..third_parameter];\n  let d = {0}[{base}..b];\n}}\n",
        broken("  ")
    );
    assert_fmt(&input, &expected);
    assert!(expected.lines().all(|l| l.len() <= 100));
}

#[test]
fn long_parts_and_modes_break() {
    let input = "fn a_long_function_name(edit first_parameter: List<Int>, take second_parameter: Text, read third: Text) { let part = some_function(first_parameter, second_parameter)[first_parameter + second_parameter..third_parameter + fourth]; add(edit some_function_name(first_parameter, second_parameter, third_parameter, fourth_parameter_value)); }";
    let out = fmt_checked(input);
    assert!(out.starts_with("fn a_long_function_name(\n  edit first_parameter: List<Int>,\n  take second_parameter: Text,\n  read third: Text,\n) {\n"), "{out}");
    assert!(out.contains("  add(\n    edit some_function_name(\n      first_parameter,\n"), "{out}");
}

#[test]
fn empty_input_is_empty_output() {
    assert_eq!(fmt(""), "");
    assert_eq!(fmt("  \n\n"), "");
}

// ---------------------------------------------------------------- parentheses

#[test]
fn removes_extra_parens() {
    assert_eq!(expr_fmt("(a * b) + c"), "a * b + c");
    assert_eq!(expr_fmt("((a))"), "a");
    assert_eq!(expr_fmt("(1)"), "1");
    assert_eq!(expr_fmt("(a.b).c"), "a.b.c");
    assert_eq!(expr_fmt("(f())?"), "f()?");
}

#[test]
fn keeps_parens_the_meaning_needs() {
    let table = [
        ("(a - b) - c", "a - b - c"),
        ("a - (b - c)", "a - (b - c)"),
        ("a + (b + c)", "a + (b + c)"),
        ("a / (b * c)", "a / (b * c)"),
        ("(a + b) * c", "(a + b) * c"),
        ("a * (b + c)", "a * (b + c)"),
        ("(a < b) == c", "(a < b) == c"),
        ("a == (b == c)", "a == (b == c)"),
        ("(a && b) && c", "a && b && c"),
        ("a && (b && c)", "a && (b && c)"),
        ("a || (b && c)", "a || b && c"),
        ("(a || b) && c", "(a || b) && c"),
        ("(a < b) && (c < d)", "a < b && c < d"),
        ("-(a + b)", "-(a + b)"),
        ("-(-a)", "--a"),
        ("(-a)", "-a"),
        ("!(a == b)", "!(a == b)"),
        ("(!a) == b", "!a == b"),
        ("a + -b", "a + -b"),
        ("a - (-b)", "a - -b"),
        ("-(1)", "-1"),
        ("(a + b)?", "(a + b)?"),
        ("(-a)?", "(-a)?"),
        ("-(a?)", "-a?"),
        ("(a + b).x", "(a + b).x"),
        ("(-a).x", "(-a).x"),
        ("(a + b)[0]", "(a + b)[0]"),
        ("(a + b) catch {}", "(a + b) catch {}"),
        ("(-a) catch {}", "(-a) catch {}"),
        ("(R { a: 1 }).a", "R { a: 1 }.a"),
    ];
    for (input, expected) in table {
        assert_eq!(expr_fmt(input), expected, "input `{input}`");
    }
}

#[test]
fn prints_literals_in_a_form_the_lexer_reads_back() {
    let table = [
        ("2.50", "2.5"),
        ("3.0", "3.0"),
        ("0.10", "0.1"),
        ("100000000000000000000.0", "100000000000000000000.0"),
        ("0.0000001", "0.0000001"),
        ("123456789012345678901234567890.5", "123456789012345678901234567890.0"),
        ("9223372036854775808", "9223372036854775808"),
        ("[1,2,3]", "[1, 2, 3]"),
        ("[0 ; 100]", "[0; 100]"),
        ("f( 1,2 )", "f(1, 2)"),
        ("R{a:1,b:2}", "R { a: 1, b: 2 }"),
        ("R{}", "R {}"),
        ("a . b", "a.b"),
        ("\"hi\\n\\t\\\"q\\\"\\\\\"", "\"hi\\n\\t\\\"q\\\"\\\\\""),
    ];
    for (input, expected) in table {
        let got = expr_fmt(input);
        // 123456789012345678901234567890.5 has no exact f64, so only check its form.
        if input.starts_with("1234567890123") {
            assert!(got.ends_with(".0") && !got.contains('e'), "{got}");
        } else {
            assert_eq!(got, expected, "input `{input}`");
        }
    }
}

#[test]
fn floats_never_use_an_exponent() {
    for input in ["1.0", "0.5", "1000000000000000000000.0", "0.000000000000001", "1.7976931348623157"] {
        let out = expr_fmt(input);
        assert!(!out.contains('e') && !out.contains('E'), "{out}");
        assert!(out.contains('.'), "{out}");
    }
}

#[test]
fn struct_literals_in_headers_keep_their_parens() {
    let table = [
        ("if (R { a: 1 }).a == 1 { }", "if (R { a: 1 }).a == 1 {}"),
        ("if f(R { a: 1 }) { }", "if f(R { a: 1 }) {}"),
        ("if [R { a: 1 }] == x { }", "if [R { a: 1 }] == x {}"),
        ("if (a + b) == (R { a: 1 }) { }", "if a + b == (R { a: 1 }) {}"),
        ("while x == (R { a: 1 }) { }", "while x == (R { a: 1 }) {}"),
        ("for i in 0..(R { a: 1 }).a { }", "for i in 0..(R { a: 1 }).a {}"),
        ("for i in (R { a: 1 }).a..3 { }", "for i in (R { a: 1 }).a..3 {}"),
        ("match (R { a: 1 }) { _ => { } }", "match (R { a: 1 }) {\n    _ => {}\n  }"),
        ("if x == (E.V { a: 1 }) { }", "if x == (E.V { a: 1 }) {}"),
        ("let y = (R { a: 1 }).a;", "let y = R { a: 1 }.a;"),
    ];
    for (input, expected) in table {
        let out = fmt_checked(&format!("fn f() {{ {input} }}"));
        let body: Vec<&str> = out.lines().skip(1).collect();
        let got = body.iter().take(body.len() - 1).copied().collect::<Vec<_>>().join("\n");
        let want = format!("  {expected}");
        assert_eq!(got, want, "input `{input}`");
    }
}

#[test]
fn struct_literals_in_clauses_keep_their_parens() {
    let out = fmt_checked("fn f() requires (R { a: 1 }).a == 1 { }");
    assert!(out.contains("requires (R { a: 1 }).a == 1"), "{out}");
    let out = fmt_checked("fn f() example g(R { a: 1 }) == 1 { }");
    assert!(out.contains("example g(R { a: 1 }) == 1"), "{out}");
}

// ---------------------------------------------------------------- random trees

struct Rng(u64);

impl Rng {
    fn next(&mut self, n: u64) -> u64 {
        // Knuth's MMIX generator; the high bits are the good ones.
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

const OPS: [&str; 13] = ["||", "&&", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/", "%"];

/// Stands for a variable with the name `edit`, which an example cannot have.
const MARK: &str = "edit_name";

/// A random expression, written with parentheses around every compound part,
/// so it always parses and the tree is exactly what the text says.
/// `take` stands only before a path, and `edit` only in an argument.
fn random_expr(r: &mut Rng, depth: u32) -> String {
    if depth == 0 || r.next(5) == 0 {
        return match r.next(20) {
            // Types and values share these places, and `edit` is a name and a mark.
            16 => "Int".to_string(),
            17 => "Kind".to_string(),
            18 => MARK.to_string(),
            19 => format!("g(({MARK}) - 1, ({MARK})[0])"),
            8 => ["'a'", "'\\n'", "'\\t'", "'\\r'", "'\\\\'", "'\\''", "'\"'", "'é'"][r.next(8) as usize].to_string(),
            9 => "take x".to_string(),
            10 => "take x.f.g".to_string(),
            11 => "Option<Int>.None".to_string(),
            12 => "Pair<List<Int>, [Option<Text>; 2]>.Both".to_string(),
            13 => "list []".to_string(),
            14 => "list<List<Int>> []".to_string(),
            15 => "\"a\\r\\n\"".to_string(),
            0 => r.next(100).to_string(),
            1 => format!("{}.{}", r.next(10), r.next(100)),
            2 => "true".to_string(),
            3 => "false".to_string(),
            4 => "9223372036854775808".to_string(),
            5 => "x".to_string(),
            6 => "y".to_string(),
            _ => "z".to_string(),
        };
    }
    let kind = r.next(17);
    let a = random_expr(r, depth - 1);
    match kind {
        10 => {
            // No `.` or `[` can follow a part, so the caller gets it inside a call.
            let (b, c) = (random_expr(r, depth - 1), random_expr(r, depth - 1));
            format!("g((({a}))[{b}..{c}], x[{b}..{c}] == y)")
        }
        11 => {
            let b = random_expr(r, depth - 1);
            format!("list [{a}, ({b})]")
        }
        12 => match r.next(2) {
            0 => format!("list<[Int; 2]> [{a}]"),
            _ => format!("list [{a}; ({})]", random_expr(r, depth - 1)),
        },
        13 => format!("g(edit x.f[{a}], take y.f, edit x, edit x.g[{a}..y])"),
        14 => format!("g(edit x + ({a}), edit take x, edit edit(x))"),
        15 => format!("(Option<Int>.Some {{ value: {a} }})"),
        0..=4 => {
            let b = random_expr(r, depth - 1);
            let op = OPS[r.next(OPS.len() as u64) as usize];
            format!("(({a}) {op} ({b}))")
        }
        5 => format!("(-({a}))"),
        6 => format!("(!({a}))"),
        7 => format!("(({a})).f"),
        8 => {
            let b = random_expr(r, depth - 1);
            format!("(({a}))[{b}]")
        }
        9 => format!("(({a}))?"),
        _ => {
            let b = random_expr(r, depth - 1);
            format!("g({a}, ({b}))")
        }
    }
}

fn random_wrapped(r: &mut Rng) -> String {
    // Struct literals and `catch` mixed in at the top and as operands.
    let e = random_expr(r, 5);
    match r.next(5) {
        0 => format!("(R {{ a: ({e}), b: 1 }}).a"),
        1 => format!("(({e})) catch {{ E.A => 1, E.B {{ c }} => c, 'a' => 2, \"a\\\"\\r\" => 3, _ => 0, }}"),
        2 => format!("match ({e}) {{ true => 1, _ => 2, }}"),
        _ => e,
    }
}

#[test]
fn random_expressions_keep_their_meaning() {
    let mut r = Rng(20240229);
    let (mut kept, mut refused) = (0, 0);
    for n in 0..900 {
        let marked = random_wrapped(&mut r);
        let example = |e: &str| {
            format!("fn f() example g(match m(1) {{ E.A {{ x, y }} => {e}, _ => h({e}), }}, h() catch {{ E.B {{ z }} => {e}, _ => 2, }}, edit -({e}), edit [{e}, {e}], edit list [{e}]) == ({e}) {{ }}")
        };
        let as_name = marked.replace(MARK, "edit");
        let e = &as_name;
        let contexts = [
            example(&marked.replace(MARK, "x")),
            // Refused, or `edit` has the same meaning after the formatter.
            example(e),
            example(e).replace("{ z }", "{ edit }"),
            format!("fn f() {{ let v = match m {{ E.A {{ edit }} => {e}, _ => h() catch {{ E.B {{ edit }} => g({e}), }}, }}; }}"),
            format!("fn f() {{ let x = {e}; }}"),
            format!("fn f() {{ if {e} {{ }} }}"),
            format!("fn f() {{ while {e} {{ }} }}"),
            format!("fn f() {{ for i in ({e})..({e}) {{ }} }}"),
            format!("fn f() {{ for x in {e} {{ g(x); }} }}"),
            format!("fn f() {{ match {e} {{ _ => {{ return; }} }} }}"),
            format!("fn f() requires {e} {{ return {e}; }}"),
            format!("fn f() {{ g({e}, [{e}; 3]); }}"),
            // Long enough to break lines: a broken header, clauses and statements.
            format!("pub fn f(alpha_parameter: Int, beta_parameter: Int, gamma_parameter: Int, delta_parameter: Int) -> Int errors E requires {e} && {e} ensures {e} example g(x, y) == z {{ let x = h({e}, {e}, {e}); let y = [{e}, {e}, {e}]; if {e} || {e} {{ return {e} + {e}; }} return x; }}"),
        ];
        for text in contexts {
            let tree = match parse(&Source::new("t.vet", &text)) {
                Ok(tree) => tree,
                // Only the two rules about these names can refuse a random expression, and
                // the one about `for x in 10`.
                Err(r) => {
                    let is_known = |m: &str| {
                        m == "`Int` is a type, not a value"
                            || (m.starts_with("in an `example`, `edit`") && text.contains("edit"))
                            || (m.starts_with("`for` needs") && text.contains("for x in"))
                    };
                    assert!(r.iter().all(|r| is_known(&r.message)), "case {n}: {r:?}\n{text}");
                    refused += 1;
                    continue;
                }
            };
            let once = format(&tree);
            let again = parse(&Source::new("t.vet", &once)).unwrap_or_else(|r| panic!("case {n}: formatted text does not parse: {r:?}\n{text}\n->\n{once}"));
            assert_eq!(dump(&tree), dump(&again), "case {n}: meaning changed\n{text}\n->\n{once}");
            assert_eq!(format(&again), once, "case {n}: not stable");
            kept += 1;
        }
    }
    assert!(kept > 8000 && refused > 500, "{kept} kept, {refused} refused");
}

/// Two neighbours of a list that look like `a < A, B > (c)`, with and without
/// parentheses that the formatter removes.
#[test]
fn comparisons_in_a_list_parse_again() {
    let names = ["a", "Int", "Kind", "(Kind)", "[Kind; 2]"];
    let mut kept = 0;
    for a in ["a", "(a)", "x && a", "s.a", "Kind"] {
        for b in names {
            for c in names {
                for d in ["(4 + a) * 2", "4", "(match a { _ => 1, })", "[1]"] {
                    for text in [format!("g({a} < {b}, {c} > {d})"), format!("g(({a} < {b}), ({c} > {d}))"), format!("[({a} < {b}), Kind, {c} > {d}]")] {
                        let text = format!("fn f() {{ let x = {text}; }}");
                        if parse(&Source::new("t.vet", &text)).is_ok() {
                            fmt_checked(&text);
                            kept += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(kept > 900, "only {kept} parse");
}

// ---------------------------------------------------------------- comments

#[test]
fn keeps_comments() {
    let text = "\
// header

fn f() { // open
  let a = 1; // trailing a
  // leading b
  let b = 2;

  // before close
}
// end
";
    assert_fmt(text, text);
}

#[test]
fn comment_inside_an_expression_moves_above_its_statement() {
    assert_fmt(
        "fn f() {\n  let x = a + // inner\n    b;\n}\n",
        "fn f() {\n  // inner\n  let x = a + b;\n}\n",
    );
    assert_fmt("fn f() {\n  g(\n    1, // one\n    2,\n  );\n}\n", "fn f() {\n  // one\n  g(1, 2);\n}\n");
}

#[test]
fn comment_before_else_moves_above_the_if() {
    assert_fmt(
        "fn f() {\n  if a {\n    return;\n  }\n  // before else\n  else {\n    return;\n  }\n}\n",
        "fn f() {\n  // before else\n  if a {\n    return;\n  } else {\n    return;\n  }\n}\n",
    );
    assert_fmt(
        "fn f() {\n  if a {\n    return;\n  } // after then\n  else if b { // in b\n    return;\n  }\n}\n",
        "fn f() {\n  // after then\n  if a {\n    return;\n  } else if b { // in b\n    return;\n  }\n}\n",
    );
}

#[test]
fn comments_between_statement_match_arms_stay() {
    assert_fmt(
        "fn f() {\n  match a {\n    // first\n    1 => { return; } // one\n    // second\n    _ => { }\n  }\n}\n",
        "fn f() {\n  match a {\n    // first\n    1 => {\n      return;\n    } // one\n    // second\n    _ => {}\n  }\n}\n",
    );
}

#[test]
fn comments_between_value_arms_stay() {
    let text = "fn f() {\n  let x = match a {\n    // zero\n    0 => 1, // one\n    // wild\n    _ => 2,\n    // end of arms\n  };\n}\n";
    assert_fmt(text, text);
    let text = "fn f() {\n  let x = g() catch {\n    // empty\n    E.Empty => 0, // zero\n    // rest\n    _ => 1,\n  };\n}\n";
    assert_fmt(text, text);
}

#[test]
fn comments_between_signature_clauses_stay() {
    let text = "fn f(a: Int) -> Int\n  // about errors\n  errors E // on errors\n  // about requires\n  requires a > 0\n{\n  return a;\n}\n";
    assert_fmt(text, text);
}

#[test]
fn comments_in_a_signature_header_move_above_the_function() {
    assert_fmt("fn f(a: Int, // first\n  b: Int) { }\n", "// first\nfn f(a: Int, b: Int) {}\n");
    assert_fmt("fn f // name\n() {}\n", "// name\nfn f() {}\n");
    assert_fmt("fn f() -> Int // result\n  requires true\n{ return 1; }\n", "fn f() -> Int // result\n  requires true\n{\n  return 1;\n}\n");
}

#[test]
fn comments_at_the_end_of_the_file() {
    assert_fmt("fn f() {} // end", "fn f() {} // end\n");
    assert_fmt("fn f() {}\n\n\n// end\n", "fn f() {}\n\n// end\n");
    assert_fmt("// a\n\n\n// b", "// a\n\n// b\n");
    assert_fmt("fn f() {}\n// tight\n", "fn f() {}\n// tight\n");
}

#[test]
fn comments_in_empty_blocks_and_declarations() {
    let text = "fn f() {\n  // only\n}\n";
    assert_fmt(text, text);
    let text = "fn f() { // open only\n}\n";
    assert_fmt(text, text);
    let text = "struct S { // s\n  // a\n  a: Int, // ta\n  b: Int,\n  // end\n}\n";
    assert_fmt(text, text);
    let text = "enum E {\n  // first\n  A, // a\n  B { c: Int }, // b\n}\n";
    assert_fmt(text, text);
}

#[test]
fn no_comment_is_lost_in_unusual_places() {
    let cases = [
        "fn f() {\n  if a { // c1\n    // c2\n  } // c3\n  // c4\n  else { // c5\n  } // c6\n}",
        "fn f() {\n  for i in 0..3 { // c1\n    break; // c2\n  }\n}",
        "fn f() {\n  for i // c1\n  in 0..3 // c2\n  {\n  }\n}",
        "fn f() {\n  match a { // c1\n    E.A { // c2\n      v } => { // c3\n    }\n    _ => {} // c4\n  } // c5\n}",
        "fn f() {\n  let x = g(1, // c1\n    2) catch { // c2\n    E.A => 1, // c3\n    // c4\n  }; // c5\n}",
        "fn f() {\n  let x = match a { _ => // c1\n    1, };\n}",
        "fn f() {\n  let x = [ // c1\n    1, // c2\n    2,\n  ];\n}",
        "fn f() {\n  let x = R { // c1\n    a: 1, // c2\n  };\n}",
        "fn f(a: Int, // c1\n  b: Int, // c2\n) -> Int // c3\n  // c4\n  effects X // c5\n  // c6\n{ // c7\n  return 1; // c8\n  // c9\n} // c10\n// c11",
        "enum E { // c1\n  A { // c2\n    x: Int, // c3\n  }, // c4\n} // c5",
        "// c1\n// c2\n\n\n// c3\nstruct S { a: Int } // c4\n// c5\nstruct T { a: Int }\n// c6",
        "fn f() {\n  return; // c1\n  // c2\n  // c3\n}\n// c4",
        "fn f() {\n  while a // c1\n  {\n    // c2\n  }\n}",
        "fn f() { /* not a comment */ }",
    ];
    for text in cases {
        // The last case holds `/* */`, which is not a comment in Vet: it must not parse.
        let Ok(tree) = parse(&Source::new("t.vet", text)) else {
            assert!(text.contains("/*"), "should parse:\n{text}");
            continue;
        };
        let once = format(&tree);
        assert_eq!(comments(text), comments(&once), "lost a comment:\n{text}\n->\n{once}");
        assert_eq!(fmt(&once), once, "not stable:\n{text}\n->\n{once}");
        assert_eq!(dump(&tree), dump(&parsed(&once)));
    }
}

// ---------------------------------------------------------------- blank lines

#[test]
fn one_blank_line_between_items() {
    assert_fmt("fn a() {}\nfn b() {}\n", "fn a() {}\n\nfn b() {}\n");
    assert_fmt("fn a() {}\n\n\n\n\nfn b() {}\n", "fn a() {}\n\nfn b() {}\n");
    assert_fmt("struct S { a: Int }\nfn b() {}\n", "struct S {\n  a: Int,\n}\n\nfn b() {}\n");
}

#[test]
fn at_most_one_blank_line_between_statements() {
    assert_fmt(
        "fn f() {\n\n\n  let a = 1;\n  let b = 2;\n\n\n\n  let c = 3;\n\n}\n",
        "fn f() {\n  let a = 1;\n  let b = 2;\n\n  let c = 3;\n}\n",
    );
    assert_fmt(
        "fn f() {\n  if a {\n\n    return;\n\n  }\n\n  return;\n}\n",
        "fn f() {\n  if a {\n    return;\n  }\n\n  return;\n}\n",
    );
}

// ---------------------------------------------------------------- width

#[test]
fn long_call_breaks_one_argument_per_line_with_a_trailing_comma() {
    let input = "fn f() { let x = some_function_name(argument_number_one, argument_number_two, argument_number_three, argument_number_four); }";
    let expected = "\
fn f() {
  let x = some_function_name(
    argument_number_one,
    argument_number_two,
    argument_number_three,
    argument_number_four,
  );
}
";
    assert_fmt(input, expected);
}

#[test]
fn long_signature_struct_literal_array_and_binary_break() {
    let input = "pub fn a_function_with_a_long_name(first_parameter: Int, second_parameter: Int, third_parameter: Int, fourth: Int) -> Int { let r = Config { first_field: first_parameter, second_field: second_parameter, third_field: third_parameter }; let a = [first_parameter, second_parameter, third_parameter, fourth_parameter_value, fifth_param, sixth_param]; return first_parameter + second_parameter + third_parameter + fourth + first_parameter + second_parameter; }";
    let expected = "\
pub fn a_function_with_a_long_name(
  first_parameter: Int,
  second_parameter: Int,
  third_parameter: Int,
  fourth: Int,
) -> Int {
  let r = Config {
    first_field: first_parameter,
    second_field: second_parameter,
    third_field: third_parameter,
  };
  let a = [
    first_parameter,
    second_parameter,
    third_parameter,
    fourth_parameter_value,
    fifth_param,
    sixth_param,
  ];
  return first_parameter + second_parameter + third_parameter + fourth + first_parameter
    + second_parameter;
}
";
    assert_fmt(input, expected);
}

/// Output that spans several lines must not look different to the next run:
/// no blank line may appear after a broken header, item, clause or statement.
#[test]
fn multi_line_output_is_stable() {
    let long = "alpha_parameter_name && beta_parameter_name && gamma_parameter_name && delta_parameter_name && epsilon_name";
    let params = "alpha_parameter: Int, beta_parameter: Int, gamma_parameter: Int, delta_parameter: Int, eps_parameter: Int";
    let cases = [
        format!("fn f({params}) -> Int requires {long} {{ return 1; }}"),
        format!("fn f({params}) effects Console {{ return; }}"),
        format!("fn f({params}) {{ return; }}"),
        format!("fn f() -> Int requires {long} ensures {long} example g({long}) == 1 {{ return 1; }}"),
        format!("enum E {{ A {{ alpha_parameter: Int, beta_parameter: Int, gamma_parameter: Int, delta_parameter: Int }}, B }}"),
        format!("fn f() {{ let x = g({long}); let y = 1; }}"),
        format!("fn f() {{ g({long}, {long}); return; }}"),
        format!("fn f() {{ if {long} {{ return; }} else if {long} {{ return; }} return; }}"),
        format!("fn f() {{ let v = g() catch {{ E.A => {long}, _ => 1, }}; return; }}"),
        format!("fn f() {{ let a = [{long}, {long}]; let r = R {{ a: {long}, b: {long} }}; return; }}"),
        format!("fn f() {{ match a {{ 1 => {{ g({long}, {long}); }} _ => {{ }} }} return; }}"),
    ];
    for text in cases {
        let once = fmt_checked(&text);
        assert!(!once.contains("\n\n\n"), "{once}");
        // Blank lines only where the input had none to keep: between items.
        let blanks = once.lines().filter(|l| l.is_empty()).count();
        assert_eq!(blanks, parsed(&text).items.len() - 1, "extra blank line in:\n{once}");
    }
}

#[test]
fn lines_stay_within_100_columns_when_a_break_is_possible() {
    let args: Vec<String> = (0..30).map(|i| format!("argument_{i}")).collect();
    let text = format!("fn f() {{ let x = g({}); if {} {{ }} }}", args.join(", "), args.join(" && "));
    let out = fmt_checked(&text);
    for l in out.lines() {
        assert!(l.chars().count() <= 100, "too wide: {l}");
    }
}

#[test]
fn deeply_nested_input_formats_on_a_big_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(|| {
            let text = format!("fn f() {{ let x = {}a{}; let y = 1{}; }}", "-".repeat(150), "", " + 1".repeat(150));
            let once = fmt(&text);
            assert_eq!(fmt(&once), once);
            let text = format!("fn f() {{ let x = a{}; }}", ".b".repeat(180));
            assert_eq!(fmt(&fmt(&text)), fmt(&text));
        })
        .unwrap();
    handle.join().unwrap();
}

// ---------------------------------------------------------------- vet fmt

fn temp_dir(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("vet-fmt-test-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn args(list: &[&str]) -> Vec<String> {
    list.iter().map(|s| s.to_string()).collect()
}

const MESSY: &str = "fn f(){return;}";
const NEAT: &str = "fn f() {\n  return;\n}\n";

#[test]
fn fmt_writes_the_file() {
    let dir = temp_dir("write");
    let file = dir.join("a.vet");
    std::fs::write(&file, MESSY).unwrap();
    assert_eq!(run(args(&["fmt", file.to_str().unwrap()])), 0);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), NEAT);
    // A second run changes nothing.
    assert_eq!(run(args(&["fmt", file.to_str().unwrap()])), 0);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), NEAT);
}

/// The mark is not in the text that the formatter sees, so a file that has no other
/// difference must still count as changed.
#[test]
fn fmt_removes_a_byte_order_mark() {
    let file = temp_dir("mark").join("a.vet");
    let path = file.to_str().unwrap();
    std::fs::write(&file, format!("\u{feff}{NEAT}")).unwrap();
    assert_eq!(run(args(&["fmt", "--check", path])), 1);
    // With generated inputs it would write into the cache of the user.
    assert_eq!(run(args(&["check", path, "--examples-only"])), 0);
    assert_eq!(run(args(&["fmt", path])), 0);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), NEAT);
    assert_eq!(run(args(&["fmt", "--check", path])), 0);
}

/// Without this a file with old Mac line ends became one comment, and all its
/// functions were gone.
#[test]
fn fmt_refuses_a_file_with_only_cr() {
    let file = temp_dir("cr").join("a.vet");
    let text = "// note\rfn f() {\r}\r";
    std::fs::write(&file, text).unwrap();
    assert_eq!(run(args(&["check", file.to_str().unwrap()])), 1);
    assert_eq!(run(args(&["fmt", file.to_str().unwrap()])), 1);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), text);
}

#[test]
fn fmt_check_reports_without_writing() {
    let dir = temp_dir("check");
    let messy = dir.join("messy.vet");
    let neat = dir.join("neat.vet");
    std::fs::write(&messy, MESSY).unwrap();
    std::fs::write(&neat, NEAT).unwrap();
    assert_eq!(run(args(&["fmt", "--check", neat.to_str().unwrap()])), 0);
    assert_eq!(run(args(&["fmt", "--check", messy.to_str().unwrap()])), 1);
    assert_eq!(std::fs::read_to_string(&messy).unwrap(), MESSY);
    assert_eq!(run(args(&["fmt", "--check", neat.to_str().unwrap(), messy.to_str().unwrap()])), 1);
}

#[test]
fn fmt_leaves_a_file_with_syntax_errors_untouched() {
    let dir = temp_dir("syntax");
    let bad = dir.join("bad.vet");
    let good = dir.join("good.vet");
    std::fs::write(&bad, "fn f( { return; }").unwrap();
    std::fs::write(&good, MESSY).unwrap();
    assert_eq!(run(args(&["fmt", bad.to_str().unwrap(), good.to_str().unwrap()])), 1);
    assert_eq!(std::fs::read_to_string(&bad).unwrap(), "fn f( { return; }");
    // The other file is still formatted.
    assert_eq!(std::fs::read_to_string(&good).unwrap(), NEAT);
    let bytes = dir.join("bytes.vet");
    std::fs::write(&bytes, [0xff, 0xfe, 0x66]).unwrap();
    assert_eq!(run(args(&["fmt", bytes.to_str().unwrap()])), 1);
    assert_eq!(std::fs::read(&bytes).unwrap(), vec![0xff, 0xfe, 0x66]);
}

#[test]
fn fmt_usage_errors_and_unreadable_files_exit_2() {
    let dir = temp_dir("usage");
    assert_eq!(run(args(&[])), 2);
    assert_eq!(run(args(&["fmt"])), 2);
    assert_eq!(run(args(&["fmt", "--check"])), 2);
    assert_eq!(run(args(&["fmt", "--nope", "a.vet"])), 2);
    assert_eq!(run(args(&["nosuchcommand"])), 2);
    let missing = dir.join("missing.vet");
    assert_eq!(run(args(&["fmt", missing.to_str().unwrap()])), 2);
    // An unreadable file does not stop the others, and 2 wins over 1.
    let good = dir.join("good.vet");
    std::fs::write(&good, MESSY).unwrap();
    assert_eq!(run(args(&["fmt", missing.to_str().unwrap(), good.to_str().unwrap()])), 2);
    assert_eq!(std::fs::read_to_string(&good).unwrap(), NEAT);
}

#[test]
fn format_checked_returns_text_or_the_syntax_errors() {
    let ok = format_checked(&Source::new("t.vet", SAMPLE_ONE_LINE)).expect("formats");
    assert_eq!(ok, SAMPLE);
    let err = format_checked(&Source::new("t.vet", "fn f( {")).expect_err("syntax error");
    assert!(err.contains("C001"), "{err}");
}

// ---------------------------------------------------------------- several files

/// Each place where a name of another file can stand.
const WITH_FILES: &str = "use a; pub struct S<T> { x: a.Pair<a.T, T>, y: [Int; a.N] } pub const N = a.M + 1; pub enum K { A { x: a.T } } pub error E { B } pub fn f<T>(x: a.T, edit y: [a.T]) -> List<a.T> where T: Equal errors a.E, E requires a.ok(x) && x.n < a.MAX example f(a.T { n: 1 }) fails a.E.Bad { let k = a.make(edit y, a.K.One)? + a.MAX; let p = a.Option2<Int>.None; let q = a.K.Two { x: [0; a.N] }; match k { a.K.One | a.MAX => { } a.K.Two { x } => { fail a.E.Bad; } _ => { } } return list<a.T> []; }";

#[test]
fn names_of_other_files_have_one_layout() {
    assert_fmt(
        "// about\nuse   lexer ;\n\n\nuse text/words as w;// why\nuse ../common/ids;\npub struct A{x:lexer . Token}\nstruct B { x: w.W }\npub const N=lexer.MAX;\npub error E { X } pub enum K { Y }\nfn f(){}",
        "// about\nuse lexer;\n\nuse text/words as w; // why\nuse ../common/ids;\n\npub struct A {\n  x: lexer.Token,\n}\n\nstruct B {\n  x: w.W,\n}\n\npub const N = lexer.MAX;\n\npub error E {\n  X,\n}\n\npub enum K {\n  Y,\n}\n\nfn f() {}\n",
    );
    let once = fmt_checked(WITH_FILES);
    for part in ["use a;\n", "pub struct S<T> {\n  x: a.Pair<a.T, T>,\n  y: [Int; a.N],\n", "pub const N = a.M + 1;", "  errors a.E, E\n", "  example f(a.T { n: 1 }) fails a.E.Bad\n", "a.Option2<Int>.None", "    a.K.One | a.MAX => {}\n"] {
        assert!(once.contains(part), "{part}\n{once}");
    }
}

// ---------------------------------------------------------------- comment sweep

/// A comment after every single token, one position per run: no position may
/// lose it, change the meaning or make the output unstable.
#[test]
fn a_comment_after_any_token_is_kept() {
    let programs = [
        SAMPLE,
        STATEMENTS_IN,
        DECLS_IN,
        "fn f(a: [Int; 2]) -> Int errors E requires a[0] > -1 example f([1, 2]) fails E.Bad { let x = match a[0] { 1 => 2, _ => 3, }; let y = g(1, 2)? + (x - 3) * 4; let z = R { a: 1, b: -y }; return z.a; }",
        NEW_FORMS,
        "fn f() { let x = g(edit xs, list<Int> [match a { 1 => take b, _ => 'c', }, 2], xs[g() catch { E.A => 1, }..2]); }",
        "fn f() { for i in 0..3 { if !(i < 2) && true { break; } else if i == 1 { continue; } } while false { } match 1 { -5 => { } true => { } E.A { x, y } => { } _ => { } } }",
        WITH_FILES,
    ];
    for text in programs {
        let tokens = lex(&Source::new("t.vet", text)).tokens;
        // A `use` line has no comment inside.
        let uses_end = if text.starts_with("use ") { text.find(';').expect("the end of the line") } else { 0 };
        for (n, t) in tokens.iter().enumerate().filter(|(_, t)| t.span.end as usize > uses_end) {
            let at = t.span.end as usize;
            let mut with = String::new();
            with.push_str(&text[..at]);
            with.push_str(&format!(" // c{n}\n"));
            with.push_str(&text[at..]);
            let once = fmt(&with);
            assert_eq!(comments(&with), comments(&once), "lost a comment after token {n}:\n{with}\n->\n{once}");
            assert_eq!(fmt(&once), once, "not stable after token {n}:\n{with}\n->\n{once}");
            assert_eq!(dump(&parsed(&with)), dump(&parsed(&once)), "meaning changed after token {n}");
        }
    }
}
