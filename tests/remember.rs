// Tests for what `vet check` needs so that it can remember the result of a function: each
// function knows its own part of the tree, so nothing searches the whole program, its inputs
// do not depend on the rest of the program, and a report keeps places instead of lines.
//
// Related: src/typed.rs (`Func::exprs`), src/verify.rs, src/inputs.rs, src/report.rs, and
// tests/store.rs for the remembered results.

use std::collections::{BTreeMap, HashMap};
use std::path::Path;
use vet::inputs::{Inputs, Literals, Range, Rng};
use vet::lexer::{Source, Span};
use vet::parser::parse;
use vet::report::{line_mark, to_json, to_text, Kept, Report};
use vet::typed::{Func, Program, TExprKind, TStmtKind};
use vet::types::check_types;
use vet::verify::{merge, verify, CheckOptions, Found};

fn program(text: &str) -> Program {
    check_types(&parse(&Source::new("t.vet", text)).expect("it parses")).unwrap_or_else(|r| panic!("{r:#?}"))
}

/// Each program of the repository without a compile error.
fn all_programs() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let folders = ["programs/ok", "programs/bugs", "programs/fixed", "programs/tools", "compiler"];
    let files = folders.iter().flat_map(|f| std::fs::read_dir(root.join(f)).expect("a folder").map(|e| e.expect("readable").path()));
    let mut found: Vec<_> = files.filter(|f| f.extension().is_some_and(|x| x == "vet")).map(|f| (f.display().to_string(), std::fs::read_to_string(&f).expect("UTF-8"))).collect();
    found.sort();
    assert!(found.len() > 70, "{}", found.len());
    found
}

/// The text of a line comes from the table of line starts. A `\r` alone ends no line.
#[test]
fn line_text_is_the_same_as_splitting() {
    for text in ["", "\n", "a", "a\n", "\n\n a\n", "é\nab\r\n\né", "a\rb\r\nc\r"] {
        let src = Source::new("t.vet", text);
        for line in 0..6 {
            let counted = text.split('\n').nth((line as usize).saturating_sub(1)).unwrap_or("");
            assert_eq!(src.line_text(line), counted.strip_suffix('\r').unwrap_or(counted), "{text:?} line {line}");
        }
    }
}

// ---------------------------------------------------------------- the inputs of a function

/// The first inputs of each function, as text. The arguments that it gets from examples are
/// another part of its inputs, and no change of a source text is needed to change them.
fn inputs(p: &Program) -> Vec<String> {
    let literals = Literals::new(p);
    (0..p.declared).map(|func| {
        let mut inputs = Inputs::new(p, &literals, func, &[], Rng::new(5));
        let mut all = String::new();
        for range in [Range::Small, Range::Full, Range::Tiny] {
            for n in 0..40 {
                all.push_str(&format!("{:?}\n", inputs.args(func, range, n % 2 == 0)));
            }
        }
        all
    }).collect()
}

/// One change of a program: what it is, the function that changed, if it was there before, and
/// the new program.
type Change = (&'static str, Option<u32>, Program);

/// A new number, float, character and text in each function that has one, a function more, and
/// one function less.
fn changes(p: &Program, text: &str) -> Vec<Change> {
    let right = |text: String| parse(&Source::new("t.vet", &text)).and_then(|ast| check_types(&ast)).ok();
    let mut all: Vec<Change> = vec![];
    for e in &p.exprs {
        let (from, to) = (e.span.start as usize, e.span.end as usize);
        // The name of a constant begins with a letter: its literal is somewhere else.
        let (what, new) = match (&e.kind, text.as_bytes()[from]) {
            (TExprKind::Int(_), b'\'') => ("character", "'~'".to_string()),
            (TExprKind::Int(n), b'0'..=b'9') => ("number", n.checked_add(77).unwrap_or(0).to_string()),
            (TExprKind::Float(_), b'0'..=b'9') => ("float", "77.25".to_string()),
            (TExprKind::Text(_), b'"') => ("text", "\"zq7\"".to_string()),
            _ => continue,
        };
        let func = p.function_at(e.span);
        if all.iter().any(|(w, f, _)| *w == what && *f == func) {
            continue;
        }
        // For example the length of an array: then the program is not right any more.
        all.extend(right(format!("{}{new}{}", &text[..from], &text[to..])).map(|new| (what, func, new)));
    }
    // A fix wants the name `at` for a new variable. A program can have a variable `at` already.
    let more = |name: &str| right(format!("fn {name}() -> Text {{\n  if 4711.5 > 47.0 && 'Q' == 4712 {{\n    return \"zq8\";\n  }}\n  return \"\";\n}}\n{text}"));
    all.push(("function more", None, more("at").or_else(|| more("zz_at")).expect("a right program")));
    let line = |f: &Func| text[..f.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let mut starts: Vec<usize> = p.funcs[..p.declared as usize].iter().map(line).collect();
    starts.push(text.len());
    let less = |i: usize| Some(("function less", Some(i as u32), right(format!("{}{}", &text[..starts[i]], &text[starts[i + 1]..]))?));
    all.extend((0..p.declared as usize).find_map(less));
    all
}

/// The declared functions that each one calls itself.
fn calls(p: &Program) -> Vec<Vec<u32>> {
    let called = |e: u32| if let TExprKind::Call { func, .. } = p.exprs[e as usize].kind { p.function_at(p.funcs[func as usize].span) } else { None };
    p.funcs[..p.declared as usize].iter().map(|f| f.exprs.clone().filter_map(called).collect()).collect()
}

/// These functions and all that they reach.
fn reached(calls: &[Vec<u32>], from: Vec<u32>) -> Vec<bool> {
    let (mut is_reached, mut open) = (vec![false; calls.len()], from);
    while let Some(f) = open.pop() {
        if !std::mem::replace(&mut is_reached[f as usize], true) {
            open.extend(&calls[f as usize]);
        }
    }
    is_reached
}

fn by_name(p: &Program, of_each: Vec<String>) -> HashMap<String, String> {
    p.funcs.iter().map(|f| f.name.clone()).zip(of_each).collect()
}

/// `alone` has all literals and `no_literal` has none, because then the inputs use others more.
/// `caller` and `other` have literals that these two must not get. Nothing here has an example. `limited` always divides by zero except for 4900,
/// which is no literal, and a changed number of `other` is 4900. `cut` gets a new variable.
const LEAKS: &str = "fn alone(read t: Text, f: Float, n: Int) -> Int {\n  if f > 1.5 && n == 31 && t == \"own\" {\n    return 'k';\n  }\n  return 0;\n}\n\
    fn no_literal(read t: Text, f: Float, n: Int) -> Bool {\n  return f > f && n == len(t);\n}\n\
    fn caller() -> Int {\n  if 5.75 > 2.0 {\n    return alone(\"caller\", 8.125, 901) + 'W';\n  }\n  if no_literal(\"\", 2.0, 1) {\n    return 1;\n  }\n  return 0;\n}\n\
    fn other(read t: Text) -> Int {\n  if t == \"other\" && 6.5 > 3.0 {\n    return 'V';\n  }\n  return 4823;\n}\n\
    fn limited(a: Int) -> Int {\n  if a == 70 * 70 {\n    return 0;\n  }\n  return 10 / (a - a);\n}\n\
    fn cut(read t: Text, n: Int) -> Text\n  requires n >= 0 && n < len(t)\n{\n  return copy(t[n..len(t)]);\n}\n";

fn all_and_leaks() -> Vec<(String, String)> {
    all_programs().into_iter().chain([("leaks".to_string(), LEAKS.to_string())]).collect()
}

/// `vet check` can remember the result of a function only if a change somewhere else leaves
/// its inputs as they were. So they come from the function and from those that it calls.
#[test]
fn a_change_changes_only_the_inputs_of_its_function_and_the_callers() {
    let (mut kinds, mut other_inputs, mut untouched) = (BTreeMap::new(), 0, 0);
    for (name, text) in all_and_leaks() {
        let p = program(&text);
        let before = inputs(&p);
        let calls = calls(&p);
        for (what, func, new) in changes(&p, &text) {
            *kinds.entry(what).or_insert(0) += 1;
            let after = by_name(&new, inputs(&new));
            for (i, before) in before.iter().enumerate() {
                let Some(after) = after.get(&p.funcs[i].name) else { continue };
                if func.is_some_and(|func| i as u32 == func || calls[i].contains(&func)) {
                    other_inputs += u32::from(before != after);
                } else {
                    untouched += 1;
                    assert!(before == after, "{name}: a {what} in {:?} changed the inputs of `{}`", func.map(|f| &p.funcs[f as usize].name), p.funcs[i].name);
                }
            }
        }
    }
    assert!(kinds.len() == 6 && kinds.values().all(|n| *n > 10) && other_inputs > 300 && untouched > 3000, "{kinds:?} {other_inputs} {untouched}");
}

fn found(p: &Program) -> Vec<Found> {
    vet::verify::results(p, &options(), None).expect("right options").0
}

/// The results of each function, before anything looks at the whole program.
fn results(p: &Program) -> Vec<String> {
    let mut all = vec![String::new(); p.declared as usize];
    for f in found(p) {
        all[f.func as usize] += &format!("{:?} {} {} {:#?}\n", f.severity, f.from_example, f.is_own, f.report);
    }
    all
}

/// The same for what the runs find. A caller runs the changed function too. And its examples
/// can give other arguments to each function that they reach.
#[test]
fn a_change_changes_only_the_results_of_its_function_and_the_callers() {
    let (mut other_results, mut untouched) = (0, 0);
    for (name, text) in all_and_leaks() {
        let p = program(&text);
        let before = results(&p);
        let calls = calls(&p);
        let mut tried = vec![];
        for (what, func, new) in changes(&p, &text) {
            // One of each kind is enough for a program, and takes less time.
            if name != "leaks" && tried.contains(&what) {
                continue;
            }
            tried.push(what);
            let runs_it = |i: u32| func.is_some_and(|func| reached(&calls, vec![i])[func as usize]);
            let with_example = (0..p.declared).filter(|i| runs_it(*i) && !p.funcs[*i as usize].examples.is_empty()).collect();
            let gets_others = reached(&calls, with_example);
            let after = by_name(&new, results(&new));
            for (i, before) in before.iter().enumerate() {
                let Some(after) = after.get(&p.funcs[i].name) else { continue };
                if runs_it(i as u32) || gets_others[i] {
                    other_results += u32::from(before != after);
                } else {
                    untouched += u32::from(!before.is_empty());
                    assert_eq!(before, after, "{name}: a {what} in {:?} changed the results of `{}`", func.map(|f| &p.funcs[f as usize].name), p.funcs[i].name);
                }
            }
        }
    }
    assert!(other_results > 20 && untouched > 100, "{other_results} {untouched}");
}

/// A token holds the input, so it does not matter how inputs are drawn now. These are from the
/// compiler that used the literals of the whole program.
#[test]
fn old_tokens_give_the_same_bug() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (name, func, token, code) in [("09_savings", "balance_after", "r1_f77902c801741a1f", "R001"), ("24_insert_sorted", "insert_sorted", "r1_173301018fb8", "R013")] {
        let file = format!("programs/bugs/{name}.vet");
        let p = program(&std::fs::read_to_string(root.join(&file)).expect("readable"));
        let opts = CheckOptions { file, seed: 0, only: Some(func.to_string()), replay: Some(token.to_string()), examples_only: false, jobs: 1 };
        let reports = verify(&p, &opts).expect("a right token").reports;
        assert_eq!(reports.iter().map(|r| r.code).collect::<Vec<_>>(), [code], "{name}");
        assert_eq!(reports[0].replay, Some(format!("vet check programs/bugs/{name}.{func} --replay {token}")));
    }
}

/// A function gets the same arguments from the examples when the program has many others.
#[test]
fn more_functions_leave_the_arguments_from_examples() {
    let long = "abcdefghij".repeat(45);
    let examples: String = (0..12).map(|n| format!("  example f(\"{n}{long}\") == {}\n", 450 + n.to_string().len())).collect();
    let text = format!("fn f(read t: Text) -> Int\n{examples}{{\n  if len(t) > 400 && byte_at(t, 0) == '1' && byte_at(t, 1) == '1' && len(t) != 452 {{\n    return 1 / 0;\n  }}\n  return len(t);\n}}\n");
    let more: String = (0..2000).map(|n| format!("fn g{n}() {{\n}}\n")).collect();
    let alone = checked(&program(&text));
    assert_eq!(alone.len(), 1, "{alone:?}");
    assert_eq!(alone, checked(&program(&format!("{text}{more}"))));
}

// ---------------------------------------------------------------- the places of a report

fn options() -> CheckOptions {
    CheckOptions { file: "t.vet".to_string(), seed: 0, only: None, replay: None, examples_only: false, jobs: 1 }
}

fn checked(p: &Program) -> Vec<Report> {
    verify(p, &options()).expect("right options").reports
}

/// Two callers find the same bug in `g`, and the first one in the source tells of it. Remembered
/// results can come in another order than new ones.
#[test]
fn the_first_function_in_the_source_keeps_its_report() {
    // `g` does not find the bug itself: 4900 is no literal of it.
    let callers = "fn first() -> Int {\n  return g(4900);\n}\nfn second() -> Int {\n  return g(4900) + 1;\n}\nfn g(n: Int) -> Int {\n  return 10 / (n - 70 * 70);\n}\n";
    let mut shared = 0;
    for (name, text) in all_programs().into_iter().chain([("callers".to_string(), callers.to_string())]) {
        let p = program(&text);
        let mut turned = found(&p);
        turned.sort_by_key(|f| std::cmp::Reverse(f.func));
        let count = turned.len();
        let merged = merge(&p, "t.vet", turned);
        shared += count - merged.len();
        assert_eq!(merged, checked(&p), "{name}");
    }
    assert!(shared > 5, "{shared}");
}

/// Two rules on one line are one line in the fix.
#[test]
fn a_fix_names_each_line_once() {
    let fix = |rules: &str| {
        let text = format!("fn f(a: Int) -> Int\n  {rules}\n{{\n  return 10 / a;\n}}\n");
        checked(&program(&text)).remove(0).fix.expect("a fix")
    };
    let first = "fn f(a: Int) -> Int\n  ".len() as u32;
    let second = first + "requires a >= 0\n  ".len() as u32;
    let (one, two) = (fix("requires a >= 0 requires a < 5"), fix("requires a >= 0\n  requires a < 5"));
    assert!(one.starts_with(&format!("`requires` on line {} allows", line_mark(first))), "{one:?}");
    assert!(two.starts_with(&format!("`requires` on lines {} and {} allow", line_mark(first), line_mark(second))), "{two:?}");
}

/// Other code above each function: more lines, and a new function at the start.
fn moved(p: &Program, text: &str) -> String {
    let mut out = "// new\n\nfn zz_new() {\n}\n".to_string();
    let mut from = 0;
    for f in &p.funcs[..p.declared as usize] {
        let line = text[..f.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
        out += &text[from..line];
        out += "// one\n// two\n\n";
        from = line;
    }
    out + &text[from..]
}

/// `vet check` can remember a report only if lines above its functions do not matter. So a
/// kept report of the old text, printed for the new text, is the report of a new check.
#[test]
fn a_kept_report_moves_with_its_functions() {
    let two_rules = "fn f(a: Int, b: Int) -> Int\n  requires a >= 0\n  requires b >= 0 && b < 5\n{\n  return a / b;\n}\n";
    let in_a_call = "fn g(n: Int) -> Int {\n  return 10 / n;\n}\nfn f() -> Int {\n  let zero = 0;\n  return g(zero);\n}\n";
    let (mut count, mut lines) = (0, 0);
    for (name, text) in all_programs().into_iter().chain([("two rules".to_string(), two_rules.to_string()), ("in a call".to_string(), in_a_call.to_string())]) {
        let old = program(&text);
        let new_text = moved(&old, &text);
        let new = program(&new_text);
        let src = Source::new("t.vet", &new_text);
        let starts = new.function_starts();
        let kept: Vec<Report> = checked(&old).into_iter().map(|r| Kept::new(r, &old).report(&starts).expect("the functions are there")).collect();
        let fresh = checked(&new);
        for print in [to_text, to_json] {
            let all = |reports: &[Report]| reports.iter().map(|r| print(r, &src)).collect::<String>();
            assert_eq!(all(&kept), all(&fresh), "{name}");
            lines += all(&kept).matches("`requires` on line").count();
        }
        count += kept.len();
    }
    assert!(count > 60 && lines > 30, "{count} {lines}");
}

/// A function that is gone has no place any more.
#[test]
fn a_kept_report_of_a_removed_function_is_nothing() {
    let p = program("fn f(n: Int) -> Int {\n  return 1 / n;\n}\n");
    let report = checked(&p).remove(0);
    assert_eq!(Kept::new(report, &p).report(&program("fn g() {\n}\n").function_starts()), None);
}

/// Only a mark is a line. A `\r` of the source is always before a `\n`, so it is none.
#[test]
fn only_a_mark_becomes_a_line() {
    let src = Source::new("t.vet", "fn f() {\r\n}\r\n");
    let report = |message: String| Report::error("C001", message, Span { start: 0, end: 2 }, None);
    let first = |message: String| to_text(&report(message), &src).lines().next().expect("a line").to_string();
    assert_eq!(first(format!("on line {} and {}.", line_mark(3), line_mark(10))), "error C001: on line 1 and 2.");
    assert_eq!(first("a\r7".to_string()), "error C001: a\\u{d}7");
    assert_eq!(first("a\r7x\r".to_string()), "error C001: a\\u{d}7x\\u{d}");
    assert_eq!(first(format!("\r\r{}", line_mark(10))), "error C001: \\u{d}\\u{d}2");
}

// ---------------------------------------------------------------- the part of a function

/// `vet check` searches only these ranges for the place of a bug. So whatever is in no range
/// must be something that no search looks for.
#[test]
fn each_function_knows_its_expressions_and_statements() {
    let generic = "fn same<T>(take x: T, n: Int) -> T {\n  let y = n + 1;\n  return x;\n}\nfn f() -> Int {\n  let t = same(\"a\", 2);\n  return same(3, 4) + len(t);\n}\n";
    let mut seen_free = false;
    for (name, text) in all_programs().into_iter().chain([("generic".to_string(), generic.to_string())]) {
        let p = program(&text);
        let mut exprs = vec![false; p.exprs.len()];
        let mut stmts = vec![false; p.stmts.len()];
        for (i, f) in p.funcs.iter().enumerate() {
            let source = p.function_at(f.span).expect("a function");
            assert!(i >= p.declared as usize || source as usize == i, "{name}");
            for e in f.exprs.clone() {
                assert!(!std::mem::replace(&mut exprs[e as usize], true), "{name}: {e} is in two functions");
                assert_eq!(p.function_at(p.exprs[e as usize].span), Some(source), "{name}: {e}");
            }
            for s in f.stmts.clone() {
                assert!(!std::mem::replace(&mut stmts[s as usize], true), "{name}: {s} is in two functions");
                assert_eq!(p.function_at(p.stmts[s as usize].span), Some(source), "{name}: {s}");
            }
        }
        for (e, _) in p.exprs.iter().zip(exprs).filter(|(_, is_known)| !is_known) {
            assert!(matches!(e.kind, TExprKind::Local(_)), "{name}: {e:?} is in no function");
        }
        for (s, _) in p.stmts.iter().zip(stmts).filter(|(_, is_known)| !is_known) {
            assert!(matches!(s.kind, TStmtKind::Free(_)), "{name}: {s:?} is in no function");
            seen_free = true;
        }
    }
    assert!(seen_free, "no program has a value that ends");
}
