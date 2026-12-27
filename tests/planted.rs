// Measures how many planted bugs `vet check` finds, and that the fixed versions
// report no errors.
// `programs/bugs/NN_name.vet` has one realistic bug and names its line in the first
// comment (`// bug: line 12`). `programs/fixed/NN_name.vet` is the same program
// with the bug repaired. The programs were written before the generator was
// tuned for them, so the count is an honest measure.
// A bug counts as found when `vet check --json` prints an error whose line lies in
// the function that holds the named line: a broken `ensures` or an overflow is
// reported inside that function, and a broken `requires` at the call in the caller.
// Related: src/verify.rs (the checker), tests/check.rs (the unit tests of reports).

use std::path::{Path, PathBuf};
use std::process::Command;

fn files(dir: &str) -> Vec<PathBuf> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("programs").join(dir);
    let mut found: Vec<PathBuf> = std::fs::read_dir(&folder)
        .expect("the programs folder exists")
        .map(|e| e.expect("readable").path())
        .filter(|p| p.extension().is_some_and(|x| x == "vet"))
        .collect();
    found.sort();
    found
}

/// The lines of the `error` reports that `vet check --json` prints for a file.
fn error_lines(path: &Path) -> Vec<usize> {
    let out = Command::new(env!("CARGO_BIN_EXE_vet"))
        .args(["check", "--json"])
        .arg(path)
        .output()
        .expect("vet runs");
    let text = String::from_utf8(out.stdout).expect("UTF-8");
    let mut lines = Vec::new();
    for report in text.lines().filter(|l| l.contains("\"severity\":\"error\"")) {
        // The first `"line":` of a report is its own; later ones belong to `created`.
        let after = report.split("\"line\":").nth(1).expect("a line field");
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        lines.push(digits.parse().expect("a number"));
    }
    lines
}

/// The line the first comment of a bug program names.
fn named_line(source: &str) -> usize {
    let first = source.lines().next().expect("a first line");
    first.strip_prefix("// bug: line ").expect("`// bug: line N`").trim().parse().expect("a number")
}

/// The first and last line (1-based) of the function that holds `line`.
fn function_range(source: &str, line: usize) -> (usize, usize) {
    let starts: Vec<usize> = source
        .lines()
        .enumerate()
        .filter(|(_, l)| l.starts_with("fn ") || l.starts_with("pub fn "))
        .map(|(i, _)| i + 1)
        .collect();
    let first = *starts.iter().filter(|s| **s <= line).last().expect("the line is inside a function");
    let end = starts.iter().find(|s| **s > line).map_or(source.lines().count(), |s| s - 1);
    (first, end)
}

#[test]
fn finds_at_least_16_of_20() {
    let bugs = files("bugs");
    assert_eq!(bugs.len(), 20, "20 planted bugs");
    let mut missed = Vec::new();
    for path in &bugs {
        let source = std::fs::read_to_string(path).expect("readable");
        let (from, to) = function_range(&source, named_line(&source));
        if !error_lines(path).iter().any(|l| (from..=to).contains(l)) {
            missed.push(path.file_name().expect("a name").to_string_lossy().into_owned());
        }
    }
    let found = bugs.len() - missed.len();
    println!("found {found} of {}; missed: {missed:?}", bugs.len());
    assert!(found >= 16, "found {found} of 20; missed: {missed:?}");
}

#[test]
fn fixed_versions_are_clean() {
    let fixed = files("fixed");
    assert_eq!(fixed.len(), 20, "20 fixed programs");
    let mut dirty = Vec::new();
    for path in &fixed {
        let lines = error_lines(path);
        if !lines.is_empty() {
            dirty.push(format!("{} at lines {lines:?}", path.display()));
        }
    }
    assert!(dirty.is_empty(), "errors in fixed versions: {dirty:?}");
}
