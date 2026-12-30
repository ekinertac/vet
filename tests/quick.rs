// Tests for the C output of large programs: what depends on the whole program.
//
// Calls `emit_c`. The helpers are in `tests/common/mod.rs`.

mod common;

use std::fmt::Write as _;

use common::program;
use vet::emit_c::emit_c;
use vet::inputs::Rng;
use vet::lexer::Source;

/// The functions in the table for R006, each with the line that its row names.
fn recursive_rows(c: &str) -> Vec<(String, usize)> {
    let rows = c.split_once("static const vet_recursive recursive[] = {\n").map_or("", |(_, rest)| rest.split_once("};").expect("the end of the table").0);
    rows.lines()
        .map(|row| {
            let name = row.split('"').nth(1).expect("a name").to_string();
            let line = row.split_once(", line ").expect("a place").1;
            (name, line.split(|c: char| !c.is_ascii_digit()).next().and_then(|n| n.parse().ok()).expect("a line"))
        })
        .collect()
}

/// Random call graphs, against a walk from each function. The table must have exactly the
/// functions that can reach themselves, and the line of the call only if one leads back.
#[test]
fn the_table_of_recursive_functions_is_complete() {
    let mut rng = Rng::new(7);
    let (mut some, mut none, mut several) = (0, 0, 0);
    for _ in 0..300 {
        let count = 1 + (rng.next() % 9) as usize;
        let calls: Vec<Vec<usize>> = (0..count).map(|_| (0..rng.next() % 3).map(|_| (rng.next() % count as u64) as usize).collect()).collect();
        let mut code = String::new();
        let mut lines = vec![vec![]; count];
        let mut line = 1;
        for (f, to) in calls.iter().enumerate() {
            let _ = writeln!(code, "fn f{f}(n: Int) -> Int {{\n  var x = n;");
            for (i, to) in to.iter().enumerate() {
                let _ = writeln!(code, "  x = f{to}(x);");
                lines[f].push(line + 2 + i);
            }
            code += "  return x;\n}\n";
            line += 4 + to.len();
        }
        code += "pub fn main() {\n  let x = f0(1);\n}\n";
        let reaches = |start: usize, end: usize| {
            let (mut seen, mut rest) = (vec![false; count], vec![start]);
            while let Some(f) = rest.pop() {
                if !std::mem::replace(&mut seen[f], true) {
                    rest.extend(&calls[f]);
                }
            }
            seen[end]
        };
        let mut wanted = vec![];
        for f in 0..count {
            let back: Vec<usize> = (0..calls[f].len()).filter(|i| reaches(calls[f][*i], f)).collect();
            match back[..] {
                [] => none += 1,
                [only] => {
                    some += 1;
                    wanted.push((format!("v_f{f}"), lines[f][only]));
                }
                _ => {
                    several += 1;
                    wanted.push((format!("v_f{f}"), lines[f][0] - 2));
                }
            }
        }
        let src = Source::new("t.vet", &code);
        assert_eq!(recursive_rows(&emit_c(&program(&src), &src)), wanted, "{code}");
    }
    assert!(some > 100 && none > 100 && several > 100, "{some} {none} {several}");
}
