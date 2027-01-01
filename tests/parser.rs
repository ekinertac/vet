// Tests for the parser: the spec sample, precedence, the C001 and C014 errors,
// error recovery, nesting limits and the facts the tree must keep.
// Calls `vet::parser::{parse, dump}`; depends on `vet::ast` and `vet::lexer`.

use vet::ast::*;
use vet::lexer::Source;
use vet::parser::{dump, parse};
use vet::report::Report;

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

fn ok(text: &str) -> Ast {
    parse(&Source::new("t.vet", text)).unwrap_or_else(|r| panic!("expected a parse, got {:?}", r))
}

fn errs(text: &str) -> Vec<Report> {
    match parse(&Source::new("t.vet", text)) {
        Ok(_) => panic!("expected errors"),
        Err(r) => r,
    }
}

/// Dump of `text` used as the body of `fn f() { .. }`: the one statement.
fn body_dump(text: &str) -> String {
    let d = dump(&ok(&format!("fn f() {{ {text} }}")));
    // The body ends at the line that holds only `)`.
    d.lines()
        .skip_while(|l| !l.contains("(body"))
        .skip(1)
        .take_while(|l| l.trim() != ")")
        .map(|l| l.trim().to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

/// Dump of a single expression, from `let x = <expr>;`.
fn expr_dump(text: &str) -> String {
    let d = body_dump(&format!("let x = {text};"));
    d.strip_prefix("(let x ").and_then(|s| s.strip_suffix(')')).unwrap_or(&d).to_string()
}

#[test]
fn parses_spec_sample() {
    let ast = ok(SAMPLE);
    assert_eq!(ast.items.len(), 4);
    assert!(matches!(ast.items[0], Item::Struct(_)));
    assert!(matches!(ast.items[1], Item::Error(_)));
    assert!(matches!(ast.items[2], Item::Fn(_)));
    assert!(matches!(ast.items[3], Item::Fn(_)));
}

#[test]
fn precedence() {
    assert_eq!(expr_dump("1 + 2 * 3 < 4 && !a"), "(&& (< (+ 1 (* 2 3)) 4) (! a))");
}

#[test]
fn parentheses_change_the_tree_and_leave_no_node() {
    assert_eq!(expr_dump("(1 + 2) * 3"), "(* (+ 1 2) 3)");
    assert_eq!(expr_dump("((a))"), "a");
}

#[test]
fn comparison_does_not_chain() {
    let r = errs("fn f() { let x = a < b < c; }");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].code, "C001");
    let r = errs("fn f() { let x = a == b != c; }");
    assert_eq!(r[0].code, "C001");
}

#[test]
fn clause_order() {
    let r = errs("fn f() -> Int requires true errors E { return 1; }");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].code, "C014");
    let fix = r[0].fix.as_deref().expect("a fix");
    assert!(fix.contains("effects, errors, requires, ensures, example"), "{fix}");
}

#[test]
fn where_comes_first() {
    let ast = ok("fn f<T, K>(read x: T, read y: K) where T: Equal, K: Order effects Console requires true { }");
    let Item::Fn(f) = &ast.items[0] else { panic!() };
    let Clause::Where { bounds, span } = &f.clauses[0] else { panic!("{:?}", f.clauses[0]) };
    let names: Vec<(&str, &str)> = bounds.iter().map(|(name, ability)| (name.name.as_str(), ability.name.as_str())).collect();
    assert_eq!(names, [("T", "Equal"), ("K", "Order")]);
    assert_eq!(&ast.text[span.start as usize..span.end as usize], "where T: Equal, K: Order");
    assert!(dump(&ast).contains("  (where T: Equal, K: Order)\n  (effects Console)\n"), "{}", dump(&ast));
    let order = "write the clauses in this order: where, effects, errors, requires, ensures, example";
    for (clauses, message, fix) in [
        ("requires true where T: Order", "`where` must not come after `requires`", order),
        ("effects Console where T: Order", "`where` must not come after `effects`", order),
        ("example f(1) where T: Order", "`where` must not come after `example`", order),
        ("where T: Order where K: Equal", "`where` appears twice", "write `where T: Order, K: Equal` instead of `where T: Order`, and remove the later `where K: Equal`"),
    ] {
        let r = errs(&format!("fn f<T, K>(read x: T, read y: K) {clauses} {{ }}"));
        assert_eq!(r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref())).collect::<Vec<_>>(), [("C014", message, Some(fix))], "{clauses}");
    }
    // `where` is a word only in this place.
    ok("struct Order { a: Int } fn where(where: Int) -> Int requires where > 0 { let Equal = where; return where(Equal); }");
}

#[test]
fn clauses_are_kept_in_written_order_with_debug() {
    let ast = ok("fn f(a: Int) -> Int effects Console errors E debug requires a > 0 requires a < 9 ensures true example f(1) == 1 { return a; }");
    let Item::Fn(f) = &ast.items[0] else { panic!() };
    let kinds: Vec<&str> = f
        .clauses
        .iter()
        .map(|c| match c {
            Clause::Where { .. } => "where",
            Clause::Effects { .. } => "effects",
            Clause::Errors { .. } => "errors",
            Clause::Requires { debug: true, .. } => "debug requires",
            Clause::Requires { .. } => "requires",
            Clause::Ensures { .. } => "ensures",
            Clause::Example { .. } => "example",
        })
        .collect();
    assert_eq!(kinds, ["effects", "errors", "debug requires", "requires", "ensures", "example"]);
    assert!(!f.is_pub);
}

#[test]
fn keeps_pub_and_example_fails() {
    let ast = ok("pub fn f() errors E example f() fails E.Bad { fail E.Bad; }");
    let Item::Fn(f) = &ast.items[0] else { panic!() };
    assert!(f.is_pub);
    let Clause::Example { fails: Some(p), .. } = &f.clauses[1] else { panic!("{:?}", f.clauses) };
    assert_eq!((p.ty.name.as_str(), p.variant.name.as_str()), ("E", "Bad"));
}

#[test]
fn struct_literal_in_if_needs_parens() {
    let r = errs("fn f() { if x == R { a: 1 } { } }");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].code, "C001");
    assert!(r[0].message.contains("parenthes"), "{}", r[0].message);
    assert_eq!(body_dump("if x == (R { a: 1 }) { }"), "(if (== x (lit R (a 1))) (then))");
}

#[test]
fn struct_literal_in_clause_needs_parens() {
    assert!(parse(&Source::new("t.vet", "fn f() requires ok { }")).is_ok());
    let ast = ok("fn f() requires (R { a: 1 }).a == 1 { }");
    assert_eq!(ast.items.len(), 1);
}

#[test]
fn reports_two_errors() {
    let r = errs("fn a() { let = 1; }\nfn b() { return +; }\nfn c() { }");
    assert_eq!(r.len(), 2);
    assert!(r.iter().all(|x| x.code == "C001"));
    assert!(r[0].at.start < r[1].at.start);
}

#[test]
fn deep_nesting_is_c001() {
    let r = errs(&format!("fn f() {{ let x = {}1; }}", "(".repeat(10_000)));
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].code, "C001");
}

#[test]
fn nesting_limit_covers_every_recursive_path() {
    let n = 5_000;
    let cases = [
        ("unary", format!("fn f() {{ let x = {}1; }}", "!".repeat(n))),
        ("negation", format!("fn f() {{ let x = {}1; }}", "-".repeat(n))),
        ("brackets", format!("fn f() {{ let x = {}1{}; }}", "[".repeat(n), "]".repeat(n))),
        ("calls", format!("fn f() {{ let x = {}1{}; }}", "g(".repeat(n), ")".repeat(n))),
        ("blocks", format!("fn f() {{ {}{} }}", "while true { ".repeat(n), "}".repeat(n))),
        ("types", format!("fn f(a: {}Int{}) {{ }}", "[".repeat(n), "; 1]".repeat(n))),
        ("else if", format!("fn f() {{ if a {{ }} {} }}", "else if a { } ".repeat(n))),
        ("chain", format!("fn f() {{ let x = a{}; }}", ".b".repeat(n))),
        ("binary chain", format!("fn f() {{ let x = 1{}; }}", " + 1".repeat(n))),
        ("compound assignment", format!("fn f() {{ {}1; }}", "a += ".repeat(n))),
        ("catch", format!("fn f() {{ let x = {}1{}; }}", "g() catch { A.B => ".repeat(n), ",}".repeat(n))),
        ("match", format!("fn f() {{ let x = {}1{}; }}", "match a { _ => ".repeat(n), ",}".repeat(n))),
    ];
    for (name, text) in cases {
        let r = errs(&text);
        assert_eq!(r[0].code, "C001", "{name}");
    }
}

#[test]
fn moderate_nesting_still_parses() {
    ok(&format!("fn f() {{ let x = {}1{}; }}", "(".repeat(100), ")".repeat(100)));
    ok(&format!("fn f() {{ if a {{ }} {} }}", "else if a { } ".repeat(50)));
}

#[test]
fn lowest_int_keeps_its_magnitude() {
    assert_eq!(expr_dump("-9223372036854775808"), "(neg 9223372036854775808)");
    // A bare 9223372036854775808 is refused later, not here.
    assert_eq!(expr_dump("9223372036854775808"), "9223372036854775808");
}

#[test]
fn postfix_forms_parse() {
    assert_eq!(expr_dump("a.b.c"), "(. (. a b) c)");
    assert_eq!(expr_dump("a[i].b"), "(. (idx a i) b)");
    assert_eq!(expr_dump("f(x)?"), "(? (call f x))");
    assert_eq!(expr_dump("f(x) catch { E.A => 1, _ => 2 }"), "(catch (call f x) (arm (E.A) 1) (arm _ 2))");
    assert_eq!(expr_dump("E.V { a: 1 }"), "(lit E.V (a 1))");
}

#[test]
fn enum_variant_is_a_field_access_in_the_tree() {
    let ast = ok("fn f() { let x = Color.Red; }");
    let Item::Fn(f) = &ast.items[0] else { panic!() };
    let StmtKind::Let { init, .. } = &ast.stmts[f.body.stmts[0] as usize].kind else { panic!() };
    let ExprKind::Field { base, name } = &ast.exprs[*init as usize].kind else { panic!() };
    assert!(matches!(&ast.exprs[*base as usize].kind, ExprKind::Name(n) if n == "Color"));
    assert_eq!(name.name, "Red");
}

#[test]
fn arrays_and_statements() {
    assert_eq!(expr_dump("[1, 2]"), "(array 1 2)");
    assert_eq!(expr_dump("[0; 100]"), "(repeat 0 100)");
    assert_eq!(body_dump("a[i].x = 2;"), "(assign (. (idx a i) x) 2)");
    assert_eq!(body_dump("for i in 0..n { break; }"), "(for i 0 n (body (break)))");
    assert_eq!(body_dump("g(1)?;"), "(? (call g 1))");
}

#[test]
fn match_statement_and_value() {
    assert_eq!(
        body_dump("match x { E.A { v } => { return v; } 3 => { } _ => { } }"),
        "(match x (arm (E.A v) (body (return v))) (arm 3 (body)) (arm _ (body)))"
    );
    assert_eq!(expr_dump("match x { true => 1, false => 2, }"), "(match x (arm true 1) (arm false 2))");
}

#[test]
fn else_if_chain() {
    assert_eq!(
        body_dump("if a { } else if b { } else { }"),
        "(if a (then) (else (if b (then) (else))))"
    );
}

#[test]
fn keeps_comments_with_positions() {
    let text = "// top\nfn f() { // end\n  return; }\n";
    let ast = ok(text);
    assert_eq!(ast.comments.len(), 2);
    assert_eq!(ast.comments[0].text, "// top");
    assert_eq!(ast.comments[0].span.start, 0);
    assert_eq!(&text[ast.comments[1].span.start as usize..ast.comments[1].span.end as usize], "// end");
}

#[test]
fn spans_include_parentheses() {
    let text = "fn f() { let x = (a + b) * c; }";
    let ast = ok(text);
    let mul = ast.exprs.iter().find(|e| matches!(e.kind, ExprKind::Binary { op: BinOp::Mul, .. })).unwrap();
    assert_eq!(&text[mul.span.start as usize..mul.span.end as usize], "(a + b) * c");
}

#[test]
fn non_names_cannot_be_called_and_bad_assign_targets_are_refused() {
    assert_eq!(errs("fn f() { let x = a.b(1); }")[0].code, "C001");
    assert_eq!(errs("fn f() { 1 + 2 = 3; }")[0].code, "C001");
    assert_eq!(errs("fn f() { x; }")[0].code, "C001");
}

#[test]
fn syntax_error_points_at_the_bad_token() {
    let text = "fn f() { let x = ; }";
    let r = errs(text);
    assert_eq!(&text[r[0].at.start as usize..r[0].at.end as usize], ";");
}

#[test]
fn unclosed_input_is_c001_not_a_panic() {
    assert_eq!(errs("fn f() {")[0].code, "C001");
    assert_eq!(errs("fn")[0].code, "C001");
    assert_eq!(errs("struct S { a: ")[0].code, "C001");
}

/// Message and fix of each report.
fn messages(text: &str) -> Vec<(String, Option<String>)> {
    errs(text).into_iter().map(|r| (r.message, r.fix)).collect()
}

#[test]
fn a_bad_character_does_not_hide_the_errors_before_it() {
    let bad = "unexpected character `#`";
    let r = errs("fn a() { let = 1; }\nfn b() { return 1 # 2; }\nfn c() { let = 1; }");
    assert_eq!(r.iter().map(|r| r.message.as_str()).collect::<Vec<_>>(), ["expected a name, found `=`", bad]);
    assert!(r[0].at.start < r[1].at.start);
    // Two errors before it, one of them about the order of clauses.
    let r = errs("fn a() requires true effects Console { }\nstruct S { }\nfn b() { # }");
    assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C014", "C001", "C001"]);
    assert_eq!(r[2].message, bad);
    // The error is complete before the bad character that follows at once.
    for text in ["struct S { } #", "fn f(a: [Int; 0 # ]) { }", "fn f() { let a: # Int = 1; }"] {
        let r = errs(text);
        assert_eq!((r.len(), r[1].message.as_str()), (2, bad), "{text}");
    }
}

/// The text ends at the bad character, and no report may be about that end.
#[test]
fn a_bad_character_causes_no_other_report() {
    for text in [
        "# fn f() { }",
        "#",
        "fn f() { return # 1; }",
        "fn f() { }\n#",
        "fn # f() { }",
        "fn f(a: # Int) { }",
        "fn f(a: [Int; 1 # ]) { }",
        "fn f() { a++ # c; }",
        "fn f() { a += b # c; }",
        "fn f() { let a = E # ::A; }",
        "fn f() -> # Int { }",
        "fn f() requires # true { }",
        "fn f() { total # 2; }",
        "fn f() { total.x # 2; }",
        "fn f() { let a = b # c; }",
        "fn f() { let a = b + # c; }",
        "fn f() { a -- # c; }",
        "fn f() { a - # c; }",
        "fn f() { if a # b { } }",
        "fn f() { if a { b # } }",
        "fn f() { if a { b # } else { } }",
        "fn f() { g(1, # 2); }",
        "fn f() { let a = [ # ]; }",
        "fn f() { let a = P { x # : 1 }; }",
        "fn f() { let a = P { # }; }",
        "fn f() { match a { # } }",
        "fn f() { match a { E.A # } }",
        "fn f() { match a { E.A { # } } }",
        "fn f() { match a { 1 => # } }",
        "fn f() { let x = match a { 1 => # }; }",
        "fn f() { g() catch # { }; }",
        "fn f() { for i # in 0..3 { } }",
        "struct S { # }",
        "struct S { a: Int, # }",
        "enum E { # }",
        "enum E { A { # } }",
        "pub # fn f() { }",
        "fn a() { }\nfn b() { }\nfn last() { return 1 # 2; }",
    ] {
        assert_eq!(messages(text), [("unexpected character `#`".to_string(), None)], "{text}");
    }
}

/// The advice for characters of other languages is checked by following it.
#[test]
fn single_and_double_characters_have_a_fix() {
    let and = "for two conditions write `&&`; Vet has no operators on bits";
    let or = "for two conditions write `||`; Vet has no operators on bits";
    for (wrong, fix, right) in [
        ("if a & b { }", and, "if a && b { }"),
        ("if g(a) & b { }", and, "if g(a) && b { }"),
        ("if x[0] & true { }", and, "if x[0] && true { }"),
        ("if a | b { }", or, "if a || b { }"),
        ("g(&a);", "remove the `&`: Vet has no references, and a call never copies a text or a list", "g(a);"),
        // A change that the caller sees is `edit`.
        ("g(&mut a);", "write `edit a`", "g(edit a);"),
        ("g(1, &mut a.b[i + 1], 2);", "write `edit a.b[i + 1]`", "g(1, edit a.b[i + 1], 2);"),
        ("g(h(&mut a[k(1, 2)]));", "write `edit a[k(1, 2)]`", "g(h(edit a[k(1, 2)]));"),
        ("let c = &mut a;", "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`", "let c = a;"),
        ("g(P { x: &mut a });", "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`", "g(P { x: a });"),
        ("let c = &a;", "remove the `&`: Vet has no references, and a call never copies a text or a list", "let c = a;"),
    ] {
        let r = messages(&format!("fn f() {{ {wrong} }}"));
        assert_eq!((r.len(), r[0].1.as_deref()), (1, Some(fix)), "{wrong}: {r:?}");
        ok(&format!("fn f() {{ {right} }}"));
    }
    assert_eq!(messages("fn f(a: &[Int; 3]) { }")[0].1.as_deref(), Some("remove the `&`: Vet has no references, and a call never copies a text or a list"));
    for (wrong, fix) in [
        ("fn f(n: &mut Int) { }", "write `edit n: Int`"),
        ("fn f(a: Int, board: &mut [Int; 3], b: Int) { }", "write `edit board: [Int; 3]`"),
        ("fn f(\n  n: &mut Int\n) { }", "write `edit n: Int`"),
        ("struct S { a: Int, n: &mut Int }", "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`"),
        ("fn f(a: Int) -> &mut Int { }", "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`"),
        ("fn f() { g(&mut ); }", "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`"),
    ] {
        assert_eq!(messages(wrong)[0].1.as_deref(), Some(fix), "{wrong}");
    }
    // A closure is neither.
    assert_eq!(messages("fn f() { g(|x| x + 1); }")[0].1, None);
}

const COLORS: &str = "enum Color { Red, Green }\nenum Shape { Circle { r: Int }, Dot }\n";

/// `::` has a report of its own in every place, with the names of the source.
#[test]
fn double_colon_names_the_form_with_a_point() {
    for (item, fix) in [
        ("fn f(c: Color) -> Int { return match c { Color::Red => 1, Color::Green => 2, }; }", "write `Color.Red`"),
        ("fn f(c: Color) { match c { Color::Red => { } Color::Green => { } } }", "write `Color.Red`"),
        ("fn f() -> Color { return Color::Red; }", "write `Color.Red`"),
        ("fn f() { let c = Color::Red; }", "write `Color.Red`"),
        ("fn f(c: Color) { if c == Color::Red { } }", "write `Color.Red`"),
        ("fn f(c: Color) { while c == Color::Red { } }", "write `Color.Red`"),
        ("fn f() { g(1, Color::Red); }", "write `Color.Red`"),
        ("fn f() { let s = Shape::Circle { r: 1 }; }", "write `Shape.Circle`"),
        ("fn f(s: Shape) { match s { Shape::Circle { r } => { } _ => { } } }", "write `Shape.Circle`"),
        ("fn f(s: Shape) { if true { Shape::Dot; } }", "write `Shape.Dot`"),
        ("fn f(c: colors::Color) { }", "write `Color`"),
        ("fn f() errors E example f() fails Color::Red { }", "write `Color.Red`"),
        ("fn f() -> Color { return colors::Color::Red; }", "write `Color.Red`"),
    ] {
        let r = messages(&format!("{COLORS}{item}"));
        assert_eq!(r, [("Vet has no `::`".to_string(), Some(fix.to_string()))], "{item}");
        // Following the fix at each place gives a program that parses, except for a
        // statement that is only a value.
        if !item.contains("Dot;") {
            ok(&format!("{COLORS}{}", item.replace("colors::", "").replace("::", ".")));
        }
    }
    let r = messages(&format!("{COLORS}fn f() {{ let s = Shape::Circle(1); }}"));
    assert_eq!(r[0].1.as_deref(), Some("write `Shape.Circle { .. }` with the name of each field"));
    // No point makes these right.
    let other = "write a variant as `Type.Variant`, and call a function by its plain name";
    for item in ["fn f() { let a = i64::MAX; }", "fn f() { let a = Int::MAX; }", "fn f() { let c = Color::new(1); }", "fn f() { math::go(1); }"] {
        assert_eq!(messages(item), [("Vet has no `::`".to_string(), Some(other.to_string()))], "{item}");
    }
    // The other meaning of `{ name :` stays.
    assert!(messages("fn f() { if x == R { a: 1 } { } }")[0].0.contains("needs parentheses"));
}

/// Vet has no function that reads arguments or input or that ends the program. `main` has a
/// parameter or a result for each.
#[test]
fn calls_of_the_standard_library_name_the_form_of_main() {
    for (value, form) in [
        ("std::env::args()", "`read args: List<Text>`"),
        ("env::args().collect()", "`read args: List<Text>`"),
        ("std::env::args().nth(1)", "the first argument is `args[0]`"),
        ("std::io::stdin().read_line(1)", "`read input: Text`"),
        ("io::read_to_string(io::stdin())", "`read input: Text`"),
        ("std::process::exit(1)", "`-> Int`"),
        ("process::exit(1)", "`-> Int`"),
        ("ExitCode::from(1)", "`-> Int`"),
        ("ExitCode::SUCCESS", "`-> Int`"),
    ] {
        let r = messages(&format!("fn main() {{ let a = {value}; }}"));
        assert_eq!((r.len(), r[0].0.as_str()), (1, "Vet has no `::`"), "{value}");
        assert!(r[0].1.as_ref().is_some_and(|fix| fix.contains(form)), "{value}: {:?}", r[0].1);
    }
    for (value, form) in [("env.args()", "`read args: List<Text>`"), ("env.args().nth(1)", "the first argument is `args[0]`"), ("os.env.args()", "`read args: List<Text>`"), ("sys.exit(1)", "`return 1;` in `main`"), ("process.exit(1)", "`-> Int`")] {
        let r = messages(&format!("fn main() {{ let a = {value}; }}"));
        assert_eq!((r.len(), r[0].0.as_str()), (1, "only a function name can be called"), "{value}");
        assert!(r[0].1.as_ref().is_some_and(|fix| fix.contains(form)), "{value}: {:?}", r[0].1);
    }
    // A type of the program with such a name is still meant.
    let r = messages("enum ExitCode { SUCCESS, FAILURE }\nfn f() { let a = ExitCode::SUCCESS; }");
    assert_eq!(r[0].1.as_deref(), Some("write `ExitCode.SUCCESS`"));
}

/// The parts of `main` in other languages that do not even parse.
#[test]
fn a_foreign_main_gets_the_right_form() {
    let form = "write `fn main(read args: List<Text>, read input: Text) -> Int` without the parts that you do not need";
    for start in ["fn main() -> Result<(), String>", "fn main() -> ()", "fn main(argc, argv)", "fn main(args: [String])", "fn main(mut args: List<Text>)"] {
        assert_eq!(messages(&format!("{start} {{ }}"))[0].1.as_deref(), Some(form), "{start}");
        assert_eq!(messages(&format!("{start} {{ }}")).len(), 1, "{start}");
    }
    assert_eq!(messages("fn f(argc, argv) { }")[0].1, None);
}

/// `tests/files.rs` has the fixes, which depend on the files on the disk.
#[test]
fn a_file_starts_with_its_use_lines() {
    let ast = ok("// why\nuse lexer;\nuse ../text/words as w; // here\npub struct A { x: lexer.Token }\npub enum B { C }\npub error D { E }\npub const F = w.G;\nfn f() -> Int { return lexer.lex(w.K.One, w.N, x.lexer.y).z; }");
    let d = dump(&ast);
    assert!(d.starts_with("(use lexer)\n(use ../text/words as w)\n(pub struct A (x lexer.Token))\n(pub enum B C)\n(pub error D E)\n(pub const F w.G)\n"), "{d}");
    assert!(d.contains("(call lexer.lex (. w.K One) w.N (. (. x lexer) y))"), "{d}");
    let r = errs("fn f() { }\nuse lexer;\nfn g() { lexer.lex(1); }");
    assert_eq!(r.iter().map(|r| (r.code, r.fix.as_deref())).collect::<Vec<_>>(), [("C014", Some("move `use lexer;` to the top of the file"))]);
    // A name of another file is no new name.
    for (wrong, fix) in [("fn f() { let lexer.x = 1; }", "write only `x`"), ("fn lexer.f() { }", "write only `f`"), ("fn f() { let a = A { lexer.x: 1 }; }", "write only `x`")] {
        assert_eq!(messages(&format!("use lexer;\n{wrong}"))[0].1.as_deref(), Some(fix), "{wrong}");
    }
    // The words are free names in other places.
    ok("fn f(use: Int, import: Int, from: Int) -> Int { let mod = use + from; return mod; }");
}

/// One wrong line hides no report of the others, and its file is known below.
#[test]
fn a_wrong_use_line_is_one_mistake() {
    let r = errs("import lexer\nmod words;\nuse parser;\nfn f() { let a = lexer.lex(words.split(1), parser.parse(2)); }\nfn g() { let = 1; }\n");
    assert_eq!(r.iter().map(|r| (r.code, r.at.start)).collect::<Vec<_>>(), [("C001", 0), ("C001", 13), ("C001", 112)], "{r:#?}");
}

/// Each place takes another form of a name. The third text is the program with the
/// fix applied, and it goes through the type checker.
#[test]
fn double_colon_advice_fits_the_place() {
    let types = "error E { A, B }\nenum Color { Red }\nstruct P { x: Int }\n";
    let general = "write a variant as `Type.Variant`, and call a function by its plain name";
    for (wrong, fix, right) in [
        // `errors` and `effects` take only the name of a type or an effect.
        ("fn g() -> Int errors E::A { fail E.A; }", "write only `E`, one time for all its variants", "fn g() -> Int errors E { fail E.A; }"),
        ("fn g() errors E::A, E::B { fail E.B; }", "write only `E`, one time for all its variants", "fn g() errors E { fail E.B; }"),
        ("fn g() errors errs::E { fail E.A; }", "write only `E`, one time for all its variants", "fn g() errors E { fail E.A; }"),
        ("fn g() errors ::E { fail E.A; }", "write only `E`, one time for all its variants", "fn g() errors E { fail E.A; }"),
        ("fn g() errors ::E::A { fail E.A; }", "write only `E`, one time for all its variants", "fn g() errors E { fail E.A; }"),
        ("fn g() effects std::Console { print(1); }", "write only `Console`", "fn g() effects Console { print(1); }"),
        ("fn g() effects Console::Print { print(1); }", "write only `Console`", "fn g() effects Console { print(1); }"),
        ("fn g() effects ::Console { print(1); }", "write only `Console`", "fn g() effects Console { print(1); }"),
        // A declaration and a field have one name.
        ("enum K { K::One, Two }", "write only `One`", "enum K { One, Two }"),
        ("fn g() { let Color::Red = 1; }", "write only `Red`", "fn g() { let Red = 1; }"),
        // A `::` at the start.
        ("fn g() -> Color { return ::Color::Red; }", "write `Color.Red`", "fn g() -> Color { return Color.Red; }"),
        ("fn g() -> Color { return ::colors::Color::Red; }", "write `Color.Red`", "fn g() -> Color { return Color.Red; }"),
        ("fn g(c: ::Color) { }", "write `Color`", "fn g(c: Color) { }"),
        ("fn g(c: [::Color; 2]) { }", "write `Color`", "fn g(c: [Color; 2]) { }"),
        ("fn g() -> ::colors::Color { return Color.Red; }", "write `Color`", "fn g() -> Color { return Color.Red; }"),
        ("fn g(c: Color) { match c { ::Color::Red => { } } }", "write `Color.Red`", "fn g(c: Color) { match c { Color.Red => { } } }"),
        ("fn g() errors E example g() fails ::E::A { fail E.A; }", "write `E.A`", "fn g() errors E example g() fails E.A { fail E.A; }"),
        ("fn h() { } fn g() { ::h(); }", "write `h`", "fn h() { } fn g() { h(); }"),
        ("fn g() -> P { return ::P { x: 1 }; }", "write `P`", "fn g() -> P { return P { x: 1 }; }"),
        ("fn g() -> Color { return ::Red; }", general, "fn g() -> Color { return Color.Red; }"),
        ("fn g(c: ::Color::Red) { }", "write only the name of the type", "fn g(c: Color) { }"),
    ] {
        assert_eq!(messages(&format!("{types}{wrong}")), [("Vet has no `::`".to_string(), Some(fix.to_string()))], "{wrong}");
        let r = vet::types::check_types(&ok(&format!("{types}{right}")));
        assert!(r.is_ok(), "{right}: {:?}", r.err());
    }
    assert_eq!(messages("fn f() { let a = :: # b; }"), [("unexpected character `#`".to_string(), None)]);
}

#[test]
fn increment_names_the_long_form() {
    for (text, message, fix, right) in [
        ("a++;", "Vet has no `++`", "write `a = a + 1`", "a = a + 1;"),
        ("a--;", "Vet has no `--`", "write `a = a - 1`", "a = a - 1;"),
        ("p.x[i]++;", "Vet has no `++`", "write `p.x[i] = p.x[i] + 1`", "p.x[i] = p.x[i] + 1;"),
        ("if b { a++; }", "Vet has no `++`", "write `a = a + 1`", "if b { a = a + 1; }"),
        ("x[i++] = 2;", "Vet has no `++`", "write `i = i + 1` as a statement of its own", "i = i + 1; x[i] = 2;"),
        ("let b = a--;", "Vet has no `--`", "write `a = a - 1` as a statement of its own", "let b = a; a = a - 1;"),
    ] {
        assert_eq!(messages(&format!("fn f() {{ {text} }}")), [(message.to_string(), Some(fix.to_string()))], "{text}");
        ok(&format!("fn f() {{ {right} }}"));
    }
    assert_eq!(messages("fn f() { 1++; }")[0].1, None);
    // Two signs with a value after them are two operators.
    assert_eq!(expr_dump("a--b"), "(- a (neg b))");
    assert_eq!(expr_dump("a - -1"), "(- a (neg 1))");
}

#[test]
fn empty_source_has_no_items() {
    assert_eq!(ok("").items.len(), 0);
    assert_eq!(ok("// only a comment\n").comments.len(), 1);
}

// ---- owned values, lists and parts

/// Dump of the first line of an item, such as the signature of a function.
fn head_dump(text: &str) -> String {
    dump(&ok(text)).lines().next().unwrap_or("").to_string()
}

#[test]
fn modes_are_not_keywords() {
    assert_eq!(
        head_dump("fn first(edit out: List<Int>, take key: Text, read rows: [Int; 2], n: Int) -> Option<Int> { }"),
        "(fn first ((edit out List<Int>) (take key Text) (read rows [Int; 2]) (n Int)) -> Option<Int>"
    );
    assert_eq!(head_dump("fn read(take: Int) { }"), "(fn read ((take Int))");
    assert_eq!(head_dump("fn f(edit: Int, read: Int) { }"), "(fn f ((edit Int) (read Int))");
    assert_eq!(head_dump("fn f(edit edit: Int, take read: Int) { }"), "(fn f ((edit edit Int) (take read Int))");
    assert_eq!(expr_dump("take(x)"), "(call take x)");
    assert_eq!(expr_dump("edit(x)"), "(call edit x)");
    assert_eq!(expr_dump("f(edit x, take y, copy(z))"), "(call f (edit x) (take y) (call copy z))");
    assert_eq!(expr_dump("f(edit(x), take(y), read(z))"), "(call f (call edit x) (call take y) (call read z))");
    assert_eq!(expr_dump("f(edit - 5)"), "(call f (- edit 5))");
    assert_eq!(expr_dump("f(edit[0], edit, take, read)"), "(call f (idx edit 0) edit take read)");
    assert_eq!(expr_dump("f(edit xs[i].name)"), "(call f (edit (. (idx xs i) name)))");
    assert_eq!(expr_dump("take + read * edit"), "(+ take (* read edit))");
    assert_eq!(expr_dump("where + old"), "(+ where old)");
    assert_eq!(body_dump("take = edit; read.take = 1;"), "(assign take edit) (assign (. read take) 1)");
    ok("struct Order { read: Int, take: Int, where: Int }");
}

#[test]
fn take_is_a_prefix_of_a_path() {
    assert_eq!(expr_dump("take x"), "(take x)");
    assert_eq!(expr_dump("take s.a.b"), "(take (. (. s a) b))");
    assert_eq!(expr_dump("take x + 1"), "(+ (take x) 1)");
    assert_eq!(expr_dump("(take x).a"), "(. (take x) a)");
    assert_eq!(expr_dump("P { a: take a, b: [take b] }"), "(lit P (a (take a)) (b (array (take b))))");
    assert_eq!(body_dump("return take x;"), "(return (take x))");
    assert_eq!(body_dump("match take token { _ => { } }"), "(match (take token) (arm _ (body)))");
    assert_eq!(body_dump("s = f(take s)?;"), "(assign s (? (call f (take s))))");
}

#[test]
fn edit_in_an_example() {
    for (call, tree) in [
        ("f(edit -5)", "(call f (edit (neg 5)))"),
        ("f(edit [1, 2])", "(call f (edit (array 1 2)))"),
        ("f(edit list [1], 5)", "(call f (edit (list 1)) 5)"),
        ("f(edit \"a\")", "(call f (edit \"a\"))"),
        ("f(edit 'a', edit 1, edit 1.5, edit true)", "(call f (edit (char 97)) (edit 1) (edit 1.5) (edit true))"),
        ("f(edit P { a: 1 })", "(call f (edit (lit P (a 1))))"),
        ("f(g(edit -5))", "(call f (call g (edit (neg 5))))"),
        ("f(edit(5))", "(call f (call edit 5))"),
    ] {
        let d = dump(&ok(&format!("fn f() example {call} {{ g(edit - 5); }}")));
        assert!(d.contains(&format!("(example {tree})")), "{call}:\n{d}");
        // The rule ends with the clause.
        assert!(d.contains("(call g (- edit 5))"), "{d}");
    }
}

#[test]
fn list_forms() {
    assert_eq!(expr_dump("list []"), "(list)");
    assert_eq!(expr_dump("list<Int> []"), "(list<Int>)");
    assert_eq!(expr_dump("list [1, 2,]"), "(list 1 2)");
    assert_eq!(expr_dump("list<[Text; 2]> [a]"), "(list<[Text; 2]> a)");
    assert_eq!(expr_dump("list [list [1], list []][0]"), "(idx (list (list 1) (list)) 0)");
    assert_eq!(body_dump("if xs == list [P { a: 1 }] { }"), "(if (== xs (list (lit P (a 1)))) (then))");
    assert_eq!(expr_dump("list [0; n + 1]"), "(listrepeat 0 (+ n 1))");
    assert_eq!(expr_dump("list<Int> [0; 3]"), "(listrepeat<Int> 0 3)");
    assert_eq!(expr_dump("list [list []; f(x)][0]"), "(idx (listrepeat (list) (call f x)) 0)");
    assert_eq!(body_dump("if xs == list [P { a: 1 }; (R { n: 1 }).n] { }"), "(if (== xs (listrepeat (lit P (a 1)) (. (lit R (n 1)) n))) (then))");
    for wrong in ["list [0; n; n]", "list [0; n, n]", "list [0; ]", "list [; n]", "list [0, 1; n]", "list [0; n,]"] {
        assert_c001(&format!("fn f() {{ let a = {wrong}; }}"));
    }
}

/// `[T]` stands only at an `edit` parameter, and `edit` can stand before a part.
#[test]
fn runs() {
    assert_eq!(head_dump("fn f(edit a: [Int], edit b: [List<[Int; 3]>]) { }"), "(fn f ((edit a [Int]) (edit b [List<[Int; 3]>]))");
    assert_eq!(body_dump("sort(edit xs[0..p]);"), "(call sort (edit (part xs 0 p)))");
    assert_eq!(body_dump("sort(edit s.rows[i][p + 1..len(xs)], 1);"), "(call sort (edit (part (idx (. s rows) i) (+ p 1) (call len xs))) 1)");
    assert_eq!(body_dump("swap(edit xs, i, j);"), "(call swap (edit xs) i j)");
}

#[test]
fn nested_type_arguments() {
    assert_eq!(head_dump("fn f(a: List<List<Int>>) { }"), "(fn f ((a List<List<Int>>))");
    assert_eq!(head_dump("struct S { a: Pair<Int, [Option<Text>; 3]> }"), "(struct S (a Pair<Int, [Option<Text>; 3]>))");
    assert_eq!(expr_dump("list<List<List<Int>>> []"), "(list<List<List<Int>>>)");
}

#[test]
fn typed_variant() {
    assert_eq!(expr_dump("Option<Int>.None"), "(. Option<Int> None)");
    assert_eq!(expr_dump("Option<Int>.Some { value: 1 }"), "(lit Option<Int>.Some (value 1))");
    assert_eq!(expr_dump("Pair<Int, List<[Int; 2]>>.Both"), "(. Pair<Int, List<[Int; 2]>> Both)");
    assert_eq!(body_dump("if x == Option<Int>.None { }"), "(if (== x (. Option<Int> None)) (then))");
    let ast = ok("fn f() { let x = Option<Int>.None; }");
    assert!(ast.exprs.iter().any(|e| matches!(&e.kind, ExprKind::TypedName { name, args } if name.name == "Option" && args.len() == 1)));
    // All other `<` stay comparisons.
    assert_eq!(expr_dump("a < b"), "(< a b)");
    assert_eq!(expr_dump("f(a < b, c > d)"), "(call f (< a b) (> c d))");
    assert_eq!(expr_dump("f(a < b, c > (d))"), "(call f (< a b) (> c d))");
    assert_eq!(expr_dump("f(a < B, C > (d))"), "(call f (< a B) (> C d))");
    assert_eq!(expr_dump("f(a < b, c > d.e)"), "(call f (< a b) (> c (. d e)))");
    assert_eq!(expr_dump("a < b && c > d"), "(&& (< a b) (> c d))");
}

#[test]
fn parts() {
    assert_eq!(expr_dump("x[a..b + 1]"), "(part x a (+ b 1))");
    assert_eq!(expr_dump("x[0..len(x)]"), "(part x 0 (call len x))");
    assert_eq!(expr_dump("s.rows[i][1..2]"), "(part (idx (. s rows) i) 1 2)");
    assert_eq!(expr_dump("f(x[a..b])"), "(call f (part x a b))");
    assert_eq!(body_dump("for i in 0..n { }"), "(for i 0 n (body))");
    assert_eq!(body_dump("match s[a..b] { \"fn\" => { } _ => { } }"), "(match (part s a b) (arm \"fn\" (body)) (arm _ (body)))");
}

#[test]
fn for_each() {
    assert_eq!(body_dump("for x in items { f(x); }"), "(each x items (body (call f x)))");
    assert_eq!(body_dump("for c in s.name[1..n] { }"), "(each c (part (. s name) 1 n) (body))");
    assert_eq!(body_dump("for x in list [1] { }"), "(each x (list 1) (body))");
    assert_eq!(body_dump("for i in xs[0]..xs[1] { }"), "(for i (idx xs 0) (idx xs 1) (body))");
}

#[test]
fn character_and_text_patterns() {
    assert_eq!(body_dump("match c { 'a' => { } '\\n' => { } _ => { } }"), "(match c (arm (char 97) (body)) (arm (char 10) (body)) (arm _ (body)))");
    assert_eq!(expr_dump("match w { \"a\" => 1, _ => 2 }"), "(match w (arm \"a\" 1) (arm _ 2))");
    assert_eq!(expr_dump("'a'"), "(char 97)");
}

#[test]
fn a_pattern_can_give_a_field_another_name() {
    assert_eq!(expr_dump("match o { Option.Some { value: x } => x, _ => 0 }"), "(match o (arm (Option.Some (value x)) x) (arm _ 0))");
    assert_eq!(expr_dump("g() catch { E.A { a, b: c, } => c }"), "(catch (call g) (arm (E.A a (b c)) c))");
    // One spelling has one tree.
    assert_eq!(expr_dump("match o { E.A { a: a } => a }"), "(match o (arm (E.A a) a))");
    assert_eq!(body_dump("match o { E.A { a: take, read: edit, c: old } => { } }"), "(match o (arm (E.A (a take) (read edit) (c old)) (body)))");
}

/// After the colon stands only a new name. Each fix gives a program that compiles.
#[test]
fn only_a_name_stands_behind_the_colon_of_a_pattern() {
    let message = "after `value:` a pattern has only a new name";
    let around = |pattern: &str, inside: &str| {
        format!("enum Kind {{ Red, Blue {{ value: Int, size: Int }}, Deep {{ value: Option<Int> }} }} fn f(k: Kind, n: Int) {{ match k {{ Kind.{pattern} => {{ {inside} }} _ => {{ }} }} }}")
    };
    let test = "write `value`, and test `value` inside the case";
    let nested = "write `value`, and use a second `match` on `value` inside the case";
    for (wrong, code, message, fix, right, inside) in [
        ("Blue { value: 1 }", "C001", message, test, "Blue { value }", "if value == 1 { }"),
        ("Blue { value: -1, size }", "C001", message, test, "Blue { value, size }", "if value == -1 { }"),
        ("Blue { value: 'a' }", "C001", message, test, "Blue { value }", "if value == 'a' { }"),
        ("Blue { value: \"a\" }", "C001", message, test, "Blue { value }", "if value == 1 { }"),
        ("Blue { value: true }", "C001", message, test, "Blue { value }", "if value == 1 { }"),
        ("Deep { value: Option.Some { value: x } }", "C001", message, nested, "Deep { value }", "match value { Option.Some { value: x } => { } _ => { } }"),
        ("Deep { value: Some(x) }", "C001", message, nested, "Deep { value }", "match value { Option.Some { value: x } => { } _ => { } }"),
        // As a name it would fit each value, and the case would say something else.
        ("Deep { value: None }", "C001", "`None` reads as a variant: a new name starts with a small letter", nested, "Deep { value }", "match value { Option.None => { } _ => { } }"),
        ("Blue { value: N }", "C001", "`N` reads as a variant: a new name starts with a small letter", nested, "Blue { value }", "match value { 1 => { } _ => { } }"),
        ("Deep { value: null }", "C001", message, nested, "Deep { value }", "match value { Option.None => { } _ => { } }"),
        ("Blue { value: fails }", "C001", message, test, "Blue { value }", "if value == 1 { }"),
        ("Blue { value: _ }", "C001", "`_` is not a name", "write `Kind.Blue`", "Blue", ""),
        ("Blue { value: _, }", "C001", "`_` is not a name", "write `Kind.Blue`", "Blue", ""),
        ("Blue { size, value: _ }", "C001", "`_` is not a name", "remove `value: _`, because a pattern can leave out fields", "Blue { size }", ""),
        ("Blue { value: take x }", "C021", "`take` cannot stand in a pattern", "write `value: x`", "Blue { value: x }", "if x == 1 { }"),
        ("Blue { value: edit value }", "C021", "`edit` cannot stand in a pattern", "write `value`", "Blue { value }", ""),
        ("Deep { value: take None }", "C001", message, nested, "Deep { value }", "match value { Option.None => { } _ => { } }"),
        ("Deep { value: mut Some(x) }", "C001", message, nested, "Deep { value }", "match value { Option.Some { value: x } => { } _ => { } }"),
        ("Blue { value: mut x }", "C001", "`mut` cannot stand in a pattern", "write `value: x`", "Blue { value: x }", ""),
        ("Blue { value: var x }", "C001", "`var` cannot stand in a pattern", "write `value: x`", "Blue { value: x }", ""),
    ] {
        let r = errs(&around(wrong, ""));
        assert_eq!(r.iter().map(|r| (r.code, r.message.as_str(), r.fix.as_deref())).collect::<Vec<_>>(), [(code, message, Some(fix))], "{wrong}");
        let right = around(right, inside);
        let checked = vet::types::check_types(&ok(&right));
        assert!(checked.is_ok(), "{right}: {:?}", checked.err());
    }
    // A field can have such a name, and `vet fmt` writes this as `{ Foo }`.
    let foo = "match o { E.A { Foo: Foo, None: None } => Foo }";
    assert_eq!(expr_dump(foo), "(match o (arm (E.A Foo None) Foo))");
    assert_eq!(messages("fn f() { match o { E.A { a: } => { } } }")[0].0, "expected a name, found `}`");
}

/// Variants with `(..)`, as other languages write them. The declaration gives the names
/// of the fields, also when it comes later.
#[test]
fn a_pattern_with_parentheses_gets_the_names_of_the_fields() {
    let types = "enum Shape { Circle { r: Int }, Box { w: Option<Int>, h: Int }, Dot }";
    let around = |pattern: &str, inside: &str| format!("fn f(s: Shape, n: Int) {{ match s {{ {pattern} => {{ {inside} }} _ => {{ }} }} }} {types}");
    let (double, form) = ("Vet has no `::`", "a case names the variant as `Type.Variant { field }`");
    for (wrong, message, fix, right, inside) in [
        ("Shape::Circle(x)", double, "write `Shape.Circle { r: x }`", "Shape.Circle { r: x }", "if x == 1 { }"),
        ("Shape.Circle(x)", form, "write `Shape.Circle { r: x }`", "Shape.Circle { r: x }", "if x == 1 { }"),
        ("shapes::Shape::Circle(x)", double, "write `Shape.Circle { r: x }`", "Shape.Circle { r: x }", ""),
        ("Shape::Circle(r)", double, "write `Shape.Circle { r }`", "Shape.Circle { r }", "if r == 1 { }"),
        ("Shape::Box(a, b)", double, "write `Shape.Box { w: a, h: b }`", "Shape.Box { w: a, h: b }", "if b == 1 { }"),
        ("Shape::Box(_, h)", double, "write `Shape.Box { h }`", "Shape.Box { h }", ""),
        ("Shape::Box(_, _)", double, "write `Shape.Box`", "Shape.Box", ""),
        ("Shape::Box(a)", double, "write `Shape.Box { .. }` with the name of each field", "Shape.Box { w: a }", ""),
        ("Shape::Circle(1)", double, "write `Shape.Circle { .. }` with the name of each field", "Shape.Circle { r }", ""),
    ] {
        assert_eq!(messages(&around(wrong, "")), [(message.to_string(), Some(fix.to_string()))], "{wrong}");
        let checked = vet::types::check_types(&ok(&around(right, inside)));
        assert!(checked.is_ok(), "{right}: {:?}", checked.err());
    }
    // The fix keeps the name of the writer. If it is used already, the next check gives a free one.
    assert_eq!(messages(&around("Shape::Circle(n)", ""))[0].1.as_deref(), Some("write `Shape.Circle { r: n }`"));
    let r = vet::types::check_types(&ok(&around("Shape.Circle { r: n }", ""))).expect_err("`n` is a parameter");
    assert_eq!(r.iter().map(|r| r.fix.as_deref().unwrap()).collect::<Vec<_>>(), ["write `r: x`, and use `x` for this field in the case"]);
}

#[test]
fn old_is_free_for_locals() {
    assert_eq!(body_dump("let old = copy(prices);"), "(let old (call copy prices))");
    ok("struct S { old: Int }");
    ok("fn f() { match e { E.A { old } => { } } }");
}

/// A program with a mistake, its only report, and the same program after the fix.
fn assert_fixes(code: &str, table: &[(&str, &str, &str, &str)]) {
    for (wrong, message, fix, right) in table {
        let r = errs(wrong);
        assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), [code], "{wrong}: {r:?}");
        assert_eq!((r[0].message.as_str(), r[0].fix.as_deref()), (*message, Some(*fix)), "{wrong}");
        ok(right);
    }
}

#[test]
fn take_needs_a_path() {
    let made = "`take` works on a variable or on a field of one, not on a made value";
    let element = "`take` cannot take an element or a part out of its place";
    assert_fixes("C021", &[
        ("fn f() { let a = take g(); }", made, "remove `take`: a call already gives its value away", "fn f() { let a = g(); }"),
        ("fn f() { let a = take g()?; }", made, "remove `take`: a call already gives its value away", "fn f() { let a = g()?; }"),
        ("fn f() { let a = take load(1).name; }", made, "store the made value in a `let` first", "fn f() { let user = load(1); let a = take user.name; }"),
        ("fn f() { let a = take load()[0]; }", made, "store the made value in a `let` first", "fn f() { let rows = load(); let a = copy(rows[0]); }"),
        ("fn f() { h(take xs[0]); }", element, "write `copy(xs[0])`, or `remove(edit xs, 0)` if `xs` is a list or a map","fn f() { h(copy(xs[0]), remove(edit xs, 0)); }"),
        ("fn f() { h(take s.xs[i + 1]); }", element, "write `copy(s.xs[i + 1])`, or `remove(edit s.xs, i + 1)` if `s.xs` is a list or a map","fn f() { h(copy(s.xs[i + 1]), remove(edit s.xs, i + 1)); }"),
        ("fn f() { h(take xs[0].name); }", element, "write `copy(xs[0].name)`", "fn f() { h(copy(xs[0].name)); }"),
        ("fn f() { h(take t[1..2]); }", element, "write `copy(t[1..2])`", "fn f() { h(copy(t[1..2])); }"),
    ]);
    let text = "fn f() { h(1, take xs[0]); }";
    let at = errs(text)[0].at;
    assert_eq!(&text[at.start as usize..at.end as usize], "take xs[0]");
}

#[test]
fn call_with_types_is_c001() {
    let message = "a call does not name types";
    assert_fixes("C001", &[
        ("fn f() { let a = g<Int>(x); }", message, "remove `<Int>`: the types follow from the arguments", "fn f() { let a = g(x); }"),
        ("fn f() { g<Point>(x); }", message, "remove `<Point>`: the types follow from the arguments", "fn f() { g(x); }"),
        ("fn f() { h(g<Kind, List<Int>>(x)); }", message, "remove `<Kind, List<Int>>`: the types follow from the arguments", "fn f() { h(g(x)); }"),
    ]);
}

#[test]
fn open_part_is_c001() {
    let message = "a part needs both ends";
    assert_fixes("C001", &[
        ("fn f() { g(x[a..]); }", message, "write `x[a..len(x)]`", "fn f() { g(x[a..len(x)]); }"),
        ("fn f() { g(s.x[a + 1..]); }", message, "write `s.x[a + 1..len(s.x)]`", "fn f() { g(s.x[a + 1..len(s.x)]); }"),
        ("fn f() { g(x[..b]); }", message, "write `x[0..b]`", "fn f() { g(x[0..b]); }"),
        ("fn f() { g(x[..]); }", message, "write `x[0..len(x)]`", "fn f() { g(x[0..len(x)]); }"),
        ("fn f() { g(h()[1..]); }", message, "store the value before the `[` in a `let` first, and write its length with `len(..)`", "fn f() { let x = h(); g(x[1..len(x)]); }"),
    ]);
}

#[test]
fn nothing_after_a_part() {
    let message = "nothing can be read from a part";
    let fix = "read from the whole value, or store `copy(x[1..3])` in a `let` first";
    assert_fixes("C001", &[
        ("fn f() { g(x[1..3][0]); }", message, fix, "fn f() { let part = copy(x[1..3]); g(part[0], x[1 + 0]); }"),
        ("fn f() { g(x[1..3][0..1]); }", message, fix, "fn f() { let part = copy(x[1..3]); g(part[0..1]); }"),
        ("fn f() { g((x[1..3])[0]); }", message, fix, "fn f() { let part = copy(x[1..3]); g(part[0]); }"),
        ("fn f() { g(x[1..3].name); }", message, fix, "fn f() { g(x.name); }"),
        ("fn f() { g(x[1..3].len()); }", message, "write `len(x[1..3])`", "fn f() { g(len(x[1..3])); }"),
    ]);
    let fix = "change its elements one by one, or build a new value and assign it to the whole variable";
    assert_fixes("C001", &[("fn f() { x[1..3] = y; }", "cannot assign to this expression", fix, "fn f() { x = y; }")]);
}

#[test]
fn list_as_a_name_is_c001() {
    let (message, fix) = ("expected a name, found `list`", "`list` makes a list; choose another name");
    assert_fixes("C001", &[
        ("fn f() { let list = 1; }", message, fix, "fn f() { let ranks = 1; }"),
        ("fn f(list: Int) { }", message, fix, "fn f(ranks: Int) { }"),
        ("fn f(edit list: Int) { }", message, fix, "fn f(edit ranks: Int) { }"),
        ("fn list() { }", message, fix, "fn ranks() { }"),
        ("struct S { list: Int }", message, fix, "struct S { ranks: Int }"),
        ("fn f() { for list in 0..3 { } }", message, fix, "fn f() { for rank in 0..3 { } }"),
        ("fn f() { g(s.list); }", message, fix, "fn f() { g(s.ranks); }"),
        ("fn f() { g(take list); }", message, fix, "fn f() { g(take ranks); }"),
        ("fn f() { g(edit list); }", "expected `[` or `<` after `list`, found `)`", fix, "fn f() { g(edit ranks); }"),
        ("fn f() { g(list); }", "expected `[` or `<` after `list`, found `)`", fix, "fn f() { g(ranks); }"),
        ("fn f() { list.x = 1; }", "expected `[` or `<` after `list`, found `.`", fix, "fn f() { ranks.x = 1; }"),
        ("fn f(a: list<Int>) { }", "expected a type, found `list`", "write the type as `List<..>`", "fn f(a: List<Int>) { }"),
    ]);
}

/// An example can read the names of its own `match` and `catch` arms, so none of them
/// can be `edit`: `g(edit - 1)` would have two meanings there.
#[test]
fn an_example_reads_no_value_named_edit() {
    let message = "in an `example`, `edit` marks an argument that can change";
    let fix = "write `edit: x`, and use `x` for this field in the case";
    assert_fixes("C001", &[
        (
            "fn f() example g(match mk(3) { E.A { edit } => edit - 1, E.B => 0 }) == 2 { }",
            message,
            fix,
            "fn f() example g(match mk(3) { E.A { edit: x } => x - 1, E.B => 0 }) == 2 { }",
        ),
        (
            "fn f() example g(h() catch { E.A { n: edit, m } => m }) == 2 { }",
            message,
            "write `n: x`, and use `x` for this field in the case",
            "fn f() example g(h() catch { E.A { n: x, m } => m }) == 2 { }",
        ),
    ]);
    let fix = "write `edit` only at the start of an argument, before its value";
    for call in ["1 + edit[0]", "edit - 5", "g((edit) - 1)", "g((edit)[0])", "g(((edit)) - 1)", "g(x + (edit) - 1)", "[(edit)[0]]"] {
        let r = assert_c001(&format!("fn f() example {call} == 1 {{ }}"));
        assert_eq!((r.message.as_str(), r.fix.as_deref()), (message, Some(fix)), "{call}");
    }
    // The programs after this fix.
    ok("fn f() example g(edit [1, 2], edit -5) == 1 { }");
    let text = "fn f() example g(match a { E.A { edit } => 1, }) == 2 { }";
    let at = errs(text)[0].at;
    assert_eq!(&text[at.start as usize..at.end as usize], "edit");
    // A function and a type can have the name, and other names are free.
    ok("fn f() example g(edit(5), (edit)(5), edit.A) == match a { E.A { take, read } => take - read, } { }");
}

/// `f(a < Int, B > (c))` has two readings. The answer comes from the names alone,
/// because the formatter removes parentheses.
#[test]
fn types_in_comparisons_do_not_depend_on_parentheses() {
    let two = "(call g (< a Int) (> c (* (+ 4 a) 2)))";
    for text in ["g((a) < Int, c > (4 + a) * 2)", "g(a < Int, c > (4 + a) * 2)", "g((a < (Int)), ((c) > (4 + a) * 2))"] {
        assert_eq!(expr_dump(text), two, "{text}");
    }
    assert_eq!(expr_dump("g(a < Int, c > (4 + a))"), "(call g (< a Int) (> c (+ 4 a)))");
    assert_eq!(expr_dump("g(a < B, C > (4 + a))"), "(call g (< a B) (> C (+ 4 a)))");
    for text in [
        "g((a) < Kind, Int > (4 + a) * 2)",
        "g(a < (Kind), Int > (4 + a) * 2)",
        "g((a < Kind), (Int > (4 + a) * 2))",
        "[b && a < Int, [Kind; 2], (Kind > (4 + a) * 2) || b]",
        "list [(a < Int), Kind > 4]",
        "g(edit a < Int, (Kind > (4 + a) * 2))",
    ] {
        let r = errs(&format!("fn f() {{ let x = {text}; }}"));
        assert_eq!(r.len(), 1, "{text}");
        assert_eq!((r[0].code, r[0].message.as_str(), r[0].fix.as_deref()), ("C001", "`Int` is a type, not a value", Some("compare with a value")), "{text}");
        // The program after the fix.
        ok(&format!("fn f() {{ let x = {}; }}", text.replace("Int", "limit")));
    }
}

#[test]
fn a_type_before_a_value_names_the_right_form() {
    let double = "Vet has no `::`";
    assert_fixes("C001", &[
        ("fn f() { let a = List<Int> [1, 2]; }", "`List<Int>` is a type, not a value", "write `list<Int> [1, 2]`", "fn f() { let a = list<Int> [1, 2]; }"),
        ("fn f() { let a = List<Int>[]; }", "`List<Int>` is a type, not a value", "write `list<Int> []`", "fn f() { let a = list<Int> []; }"),
        ("fn f() { g(take List<[Int; 2]> [[1, 2]]); }", "`List<[Int; 2]>` is a type, not a value", "write `list<[Int; 2]> [[1, 2]]`", "fn f() { g(list<[Int; 2]> [[1, 2]]); }"),
        ("fn f() { let a = List<Int>::new(); }", double, "write `list<Int> []`", "fn f() { let a = list<Int> []; }"),
        ("fn f() { let a = Option<Int>::None; }", double, "write `Option<Int>.None`", "fn f() { let a = Option<Int>.None; }"),
        ("fn f() { let a = Option<Int>::Some(1); }", double, "write `Option<Int>.Some { value: 1 }`","fn f() { let a = Option<Int>.Some { value: 1 }; }"),
        ("fn f() { let a = Option<Int>::none; }", double, "write a variant as `Type.Variant`, and call a function by its plain name", "fn f() { let a = Option<Int>.None; }"),
    ]);
    // Not a list of two comparisons.
    assert_eq!(expr_dump("g(a < B, C > [1])"), "(call g (< a B) (> C (array 1)))");
}

#[test]
fn a_made_value_needs_no_take() {
    let made = "`take` works on a variable or on a field of one, not on a made value";
    let fix = "remove `take`: a made value needs no `take`";
    let store = "store the made value in a `let` first";
    assert_fixes("C021", &[
        ("fn f() { g(take list [1, 2]); }", made, fix, "fn f() { g(list [1, 2]); }"),
        ("fn f() { g(take list<Int> []); }", made, fix, "fn f() { g(list<Int> []); }"),
        ("fn f() { g(take \"abc\"); }", made, fix, "fn f() { g(\"abc\"); }"),
        ("fn f() { let a = take 'a'; }", made, fix, "fn f() { let a = 'a'; }"),
        ("fn f() { let a = take 5; }", made, fix, "fn f() { let a = 5; }"),
        ("fn f() { let a = take State { a: 1 }; }", made, fix, "fn f() { let a = State { a: 1 }; }"),
        ("fn f() { let a = take E.A { a: 1 }; }", made, fix, "fn f() { let a = E.A { a: 1 }; }"),
        ("fn f() { let a = take Option<Int>.None; }", made, fix, "fn f() { let a = Option<Int>.None; }"),
        ("fn f() { let a = take Option<Int>.Some { value: 1 }; }", made, fix, "fn f() { let a = Option<Int>.Some { value: 1 }; }"),
        ("fn f() { let a = take list [1][0]; }", made, store, "fn f() { let x = list [1]; let a = x[0]; }"),
        ("fn f() { let a = take State { a: 1 }.a; }", made, store, "fn f() { let x = State { a: 1 }; let a = x.a; }"),
        // `{` starts a block here.
        ("fn f() { if x == take State { a: 1 } { } }", made, "remove `take`, and write the made value in parentheses", "fn f() { if x == (State { a: 1 }) { } }"),
        ("fn f() { if x == take Option<Int>.Some { value: 1 } { } }", made, "remove `take`, and write the made value in parentheses", "fn f() { if x == (Option<Int>.Some { value: 1 }) { } }"),
        ("fn f() { for x in take list [1] { } }", made, fix, "fn f() { for x in list [1] { } }"),
    ]);
    assert_eq!(body_dump("match take x { E.A => { } }"), "(match (take x) (arm (E.A) (body)))");
    assert_eq!(body_dump("for x in take s.items { g(x); }"), "(each x (take (. s items)) (body (call g x)))");
}

/// `next()` changes something, so a fix with two calls has another meaning.
#[test]
fn the_fix_of_an_open_part_calls_nothing_twice() {
    let message = "a part needs both ends";
    let store = "store the value before the `[` in a `let` first, and write its length with `len(..)`";
    assert_fixes("C001", &[
        ("fn f() { g(xs[next()][1..]); }", message, store, "fn f() { let x = xs[next()]; g(x[1..len(x)]); }"),
        ("fn f() { g(load().name[1..]); }", message, store, "fn f() { let x = load().name; g(x[1..len(x)]); }"),
        ("fn f() { g(xs[a[next() + 1]].b[..]); }", message, store, "fn f() { let x = xs[a[next() + 1]].b; g(x[0..len(x)]); }"),
        ("fn f() { g(xs[next()][..2]); }", message, "write `xs[next()][0..2]`", "fn f() { g(xs[next()][0..2]); }"),
        ("fn f() { g(h(1), xs[(a + 1) * 2][1..]); }", message, "write `xs[(a + 1) * 2][1..len(xs[(a + 1) * 2])]`", "fn f() { g(h(1), xs[(a + 1) * 2][1..len(xs[(a + 1) * 2])]); }"),
    ]);
}

#[test]
fn modes_in_wrong_places() {
    let read = "`read` stands only before a parameter, and a call has no word for it";
    let edit = "`edit` stands only before a variable in a call";
    let store = "store the value in a `var` first, and write `edit` before its name";
    assert_fixes("C021", &[
        ("fn f() { g(read x); }", read, "remove `read`", "fn f() { g(x); }"),
        ("fn f() { g(1, read \"a\"); }", read, "remove `read`", "fn f() { g(1, \"a\"); }"),
        ("fn f() { let a = read x; }", read, "remove `read`", "fn f() { let a = x; }"),
        ("fn f() { let a = edit x; }", edit, "remove `edit`", "fn f() { let a = x; }"),
        ("fn f() { edit x = 1; }", edit, "remove `edit`", "fn f() { x = 1; }"),
        ("fn f() { g(1 + edit x); }", edit, "remove `edit`", "fn f() { g(1 + x); }"),
        ("fn f() example edit x == 1 { }", edit, "remove `edit`", "fn f() example x == 1 { }"),
        ("fn f() { g(edit 5); }", edit, store, "fn f() { var a = 5; g(edit a); }"),
        ("fn f() { g(edit \"a\"); }", edit, store, "fn f() { var a = \"a\"; g(edit a); }"),
        ("fn f() { g(edit [1, 2]); }", edit, store, "fn f() { var a = [1, 2]; g(edit a); }"),
        ("fn f() { g(edit [0; 3]); }", edit, store, "fn f() { var a = [0; 3]; g(edit a); }"),
        ("fn f() { g(edit list [1, 2]); }", edit, store, "fn f() { var a = list [1, 2]; g(edit a); }"),
        ("fn f() { g(edit list<Int> []); }", edit, store, "fn f() { var a = list<Int> []; g(edit a); }"),
        ("fn f() { g(edit []); }", edit, store, "fn f() { var a = list []; g(edit a); }"),
    ]);
}

#[test]
fn a_variant_is_not_called() {
    let message = "only a function name can be called";
    assert_fixes("C001", &[
        ("fn f() { let a = Option.Some(1); }", message, "write `Option.Some { value: 1 }`", "fn f() { let a = Option.Some { value: 1 }; }"),
        ("fn f() { let a = Option<Int>.Some(g(1) + 2); }", message, "write `Option<Int>.Some { value: g(1) + 2 }`", "fn f() { let a = Option<Int>.Some { value: g(1) + 2 }; }"),
        ("fn f() { if a == Option.Some(1) { } }", message, "write `(Option.Some { value: 1 })`", "fn f() { if a == (Option.Some { value: 1 }) { } }"),
        ("fn f() { let a = Option.None(); }", message, "write `Option.None`", "fn f() { let a = Option.None; }"),
        ("fn f() { let a = Shape.Box(1, 2); }", message, "write `Shape.Box { .. }` with the name of each field", "fn f() { let a = Shape.Box { a: 1, b: 2 }; }"),
    ]);
    assert_eq!(assert_c001("fn f() { xs.sort(1); }").fix, None);
}

#[test]
fn for_over_a_number_shows_the_range() {
    let message = "`for` needs a range or a list, not a number";
    assert_fixes("C001", &[("fn f() { for i in 10 { } }", message, "write `0..10`", "fn f() { for i in 0..10 { } }")]);
}

/// Forms that come later, or never. Each one is a plain syntax error.
#[test]
fn forms_outside_this_grammar_are_c001() {
    for text in [
        "fn f<>(a: Int) { }",
        "fn f<A,>(a: A) { }",
        "fn f<List<A>>(a: A) { }",
        "fn f<A(a: A) { }",
        "fn <A>(a: A) { }",
        "struct S<> { a: Int }",
        "struct S<A,> { a: A }",
        "struct S<List<A>> { a: A }",
        "error E<T> { A { value: T } }",
        "fn f(take a: [Int]) { }",
        "fn f(edit a: List<[Int]>) { }",
        "fn f(edit a: []) { }",
        "fn f(edit a: [Int;]) { }",
        "fn f() { let a = list [0; n; 1]; }",
        "fn f(a: List<>) { }",
        "fn f(a: List<Int,>) { }",
        "fn f(a: List<Int) { }",
        "fn f() { let a = Option<>.None; }",
        "fn f() { take x; }",
        "fn f() { take x = 1; }",
        "fn f() { let a = x[]; }",
        "fn f() { let a = x[1..=2]; }",
        "fn f() { for x items { } }",
        "fn f() { for x in items }",
        "fn f() { match a { -'a' => { } } }",
    ] {
        let r = errs(text);
        assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), ["C001"], "{text}: {r:?}");
    }
    assert_eq!(assert_c001("fn f() { for i in 0, 3 { } }").message, "expected `..` or `{`, found `,`");
    assert!(assert_c001("fn f() { if x == Option<Int>.Some { value: 1 } { } }").message.contains("needs parentheses"));
    ok("fn f() { if x == (Option<Int>.Some { value: 1 }) { } }");
}

const NEW_FORMS: &str = "struct S { rows: List<List<Int>>, name: Option<Text> } \
    fn f(edit out: List<Int>, take key: Text, read s: S, n: Int) -> Option<Int> example f(edit list [1], \"a\", edit -5, edit ['b']) == Option<Int>.None { \
    var a = list<Int> []; let b = list [1, 'c', '\\n', '\\'']; g(edit out, take key, take s.name, copy(b[1..n + 1])); \
    for c in key[0..2] { match c { 'a' => { } _ => { } } } \
    match key { \"let\\r\" => { return Option<Int>.Some { value: 1 }; } _ => { } } return Option.None; } \
    pub fn g<K, V>(take k: K, read v: List<V>) -> Pair<K, V> requires len(v) > 0 { return g(take k, v); } \
    fn h(edit v: [Int], n: Int) { h(edit v[0..n], 1); let z = list [0; n]; swap(edit v, n, 0); }";

/// Every beginning of a program, and every program with one token removed or doubled:
/// no panic, no endless loop, and each refusal has a report.
#[test]
fn broken_new_forms_never_panic() {
    ok(NEW_FORMS);
    let refused = |text: &str| match parse(&Source::new("t.vet", text)) {
        Ok(ast) => {
            let _ = dump(&ast);
        }
        Err(r) => assert!(!r.is_empty() && r.iter().all(|r| r.at.start <= r.at.end && r.at.end as usize <= text.len()), "{text}: {r:?}"),
    };
    for (i, c) in NEW_FORMS.char_indices() {
        refused(&NEW_FORMS[..i]);
        refused(&format!("{}{}", &NEW_FORMS[..i], &NEW_FORMS[i + c.len_utf8()..]));
        refused(&format!("{}\n{}", &NEW_FORMS[..i], &NEW_FORMS[i..]));
    }
    let tokens = vet::lexer::lex(&Source::new("t.vet", NEW_FORMS)).tokens;
    for t in &tokens {
        let (from, to) = (t.span.start as usize, t.span.end as usize);
        refused(&format!("{} {}", &NEW_FORMS[..from], &NEW_FORMS[to..]));
        for other in &tokens {
            let word = &NEW_FORMS[other.span.start as usize..other.span.end as usize];
            refused(&format!("{} {word} {}", &NEW_FORMS[..to], &NEW_FORMS[to..]));
        }
        // A bad character ends the tokens, and no report is about that end.
        let text = format!("{} # {}", &NEW_FORMS[..to], &NEW_FORMS[to..]);
        assert_eq!(messages(&text), [("unexpected character `#`".to_string(), None)], "{text}");
    }
}

#[test]
fn new_forms_have_the_nesting_limit() {
    let n = 5_000;
    for (name, text) in [
        ("lists", format!("fn f() {{ let x = {}1{}; }}", "list [".repeat(n), "]".repeat(n))),
        ("open lists", format!("fn f() {{ let x = {}", "list [".repeat(n))),
        ("types", format!("fn f(a: {}Int{}) {{ }}", "List<".repeat(n), ">".repeat(n))),
        ("types of a list", format!("fn f() {{ let x = list<{}Int{}> []; }}", "List<".repeat(n), ">".repeat(n))),
        ("types of a variant", format!("fn f() {{ let x = {}Int{}.None; }}", "Option<".repeat(n), ">".repeat(n))),
        ("open types of a variant", format!("fn f() {{ let x = {}", "Option<".repeat(n))),
        ("parts", format!("fn f() {{ let x = {}1{}; }}", "a[0..".repeat(n), "]".repeat(n))),
        ("take", format!("fn f() {{ let x = {}1{}; }}", "take a[".repeat(n), "]".repeat(n))),
        ("path of take", format!("fn f() {{ let x = take a{}; }}", ".b".repeat(n))),
        ("edit", format!("fn f() {{ {}1{}; }}", "g(edit a, ".repeat(n), ")".repeat(n))),
        ("each", format!("fn f() {{ {}{} }}", "for x in a { ".repeat(n), "}".repeat(n))),
        ("comparisons", format!("fn f() {{ g({}1 < < ); }}", "a < b, ".repeat(n))),
    ] {
        assert_eq!(errs(&text)[0].code, "C001", "{name}");
    }
}

// ---- Task 2 review: rejected forms and messages

fn assert_c001(text: &str) -> Report {
    let r = errs(text);
    assert_eq!(r[0].code, "C001", "{text}");
    r.into_iter().next().unwrap()
}

/// Agents know these from other languages, so the report says what to write.
#[test]
fn compound_assignment_names_the_long_form() {
    for (text, message, fix) in [
        ("a += 1;", "Vet has no `+=`", "write `a = a + 1`"),
        ("a -= b - 1;", "Vet has no `-=`", "write `a = a - (b - 1)`"),
        ("a[i + 1] *= 2;", "Vet has no `*=`", "write `a[i + 1] = a[i + 1] * 2`"),
        ("p.x /= f(2)?;", "Vet has no `/=`", "write `p.x = p.x / f(2)?`"),
        ("a %= 2;", "Vet has no `%=`", "write `a = a % 2`"),
        ("let b = a += 1;", "Vet has no `+=`", "write `a = a + 1`"),
    ] {
        let r = assert_c001(&format!("fn f() {{ {text} }}"));
        assert_eq!((r.message.as_str(), r.fix.as_deref()), (message, Some(fix)), "{text}");
    }
    // Without a target or a value there is no long form to show.
    for text in ["1 += 1;", "a += ;"] {
        assert_c001(&format!("fn f() {{ {text} }}"));
    }
}

#[test]
fn local_with_type_annotation_is_c001() {
    assert_c001("fn f() { let x: Int = 1; }");
}

#[test]
fn pub_stands_before_a_declaration() {
    for text in ["pub use a;", "pub { }", "pub pub fn f() { }", "fn f() { pub let a = 1; }"] {
        assert_c001(text);
    }
}

#[test]
fn empty_braces_are_c001_on_variants_and_patterns() {
    assert_c001("enum E { A {} }");
    assert_c001("fn f() { match x { E.A {} => { } } }");
}

#[test]
fn empty_array_is_c001() {
    assert_c001("fn f() { let x = []; }");
}

#[test]
fn types_without_values_or_content_are_c001() {
    for text in [
        "fn f(a: [Int; 0]) { }",
        "struct S { a: [[Int; 0]; 2] }",
        "fn f() { let x = [1; 0]; }",
        "enum E { }",
        "error E { }",
        "struct S { }",
    ] {
        let r = errs(text);
        assert_eq!(r.iter().map(|r| r.code).collect::<Vec<_>>(), vec!["C001"], "{text}: {r:?}");
        assert!(r[0].message.contains("at least one"), "{}", r[0].message);
    }
}

#[test]
fn arm_form_must_match_the_kind_of_match() {
    assert_c001("fn f() { let x = match a { _ => { 1 } }; }");
    assert_c001("fn f() { match a { _ => 1, } }");
}

#[test]
fn struct_literal_in_every_header_needs_parens() {
    for text in [
        "fn f() { while x == R { a: 1 } { } }",
        "fn f() { for i in 0..R { a: 1 } { } }",
        "fn f() { for i in R { a: 1 }..3 { } }",
        "fn f() { match R { a: 1 } { _ => { } } }",
    ] {
        let r = assert_c001(text);
        assert!(r.message.contains("parentheses"), "{text}: {}", r.message);
    }
    ok("fn f() { while x == (R { a: 1 }) { } }");
    ok("fn f() { for i in 0..(R { a: 1 }).a { } }");
    ok("fn f() { match (R { a: 1 }) { _ => { } } }");
}

#[test]
fn long_flat_chain_has_its_own_message() {
    for text in [
        format!("fn f() {{ let x = 1{}; }}", " + 1".repeat(5_000)),
        format!("fn f() {{ let x = a{}; }}", ".b".repeat(5_000)),
    ] {
        let r = assert_c001(&text);
        assert!(r.message.contains("chain"), "{}", r.message);
        assert!(!r.message.contains("nested deeper"), "{}", r.message);
    }
}

#[test]
fn types_live_in_an_arena_and_refer_by_index() {
    let ast = ok("fn f(a: [[Int; 2]; 3]) -> Int { return 1; }");
    let Item::Fn(f) = &ast.items[0] else { panic!() };
    let TypeKind::Array { elem, len } = &ast.types[f.params[0].ty as usize].kind else { panic!() };
    assert!(matches!(len, ArrayLen::Number(3)));
    assert!(matches!(ast.types[*elem as usize].kind, TypeKind::Array { len: ArrayLen::Number(2), .. }));
}
