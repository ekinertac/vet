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
fn clauses_are_kept_in_written_order_with_debug() {
    let ast = ok("fn f(a: Int) -> Int effects Console errors E debug requires a > 0 requires a < 9 ensures true example f(1) == 1 { return a; }");
    let Item::Fn(f) = &ast.items[0] else { panic!() };
    let kinds: Vec<&str> = f
        .clauses
        .iter()
        .map(|c| match c {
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

#[test]
fn lexer_error_is_returned_as_one_report() {
    let r = errs("fn f() { let a = #; }");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].code, "C001");
}

#[test]
fn empty_source_has_no_items() {
    assert_eq!(ok("").items.len(), 0);
    assert_eq!(ok("// only a comment\n").comments.len(), 1);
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
fn pub_applies_to_fn_only() {
    assert_c001("pub struct S { a: Int }");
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
    assert_eq!(*len, 3);
    assert!(matches!(ast.types[*elem as usize].kind, TypeKind::Array { len: 2, .. }));
}
