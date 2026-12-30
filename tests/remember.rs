// Tests for what `vet check` needs before it can remember the result of a function: each
// function knows its own part of the tree, so nothing searches the whole program.
//
// Related: src/typed.rs (`Func::exprs`), src/verify.rs, src/inputs.rs, src/report.rs.

use std::path::Path;
use vet::lexer::Source;
use vet::parser::parse;
use vet::typed::{Program, TExprKind, TStmtKind};
use vet::types::check_types;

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
