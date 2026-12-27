// Measures how many planted bugs `vet check` finds, and that the fixed versions
// report no errors.
// `programs/bugs/NN_name.vet` has one realistic bug and names its line in the first
// comment (`// bug: line 12`). `programs/fixed/NN_name.vet` is the same program
// with the bug repaired. The programs were written before the generator was
// tuned for them, so the count is an honest measure.
// A bug counts as found only when `vet check --json` prints an error with the
// expected code (table below) in the function that holds the named line: a broken
// `ensures` or an overflow is reported inside that function, and a broken
// `requires` at the call in the caller. Every run must also be healthy: exit code
// 0 or 1, no panic, no compile error.
// Related: src/verify.rs (the checker), tests/check.rs (the unit tests of reports).

use std::path::{Path, PathBuf};
use std::process::Command;

/// The code each planted bug must be reported with. `20_rare_id` needs one id out
/// of 2^64 and is expected to be missed; the table states the code it would have.
const EXPECTED: [(&str, &str); 20] = [
    ("01_board_cell.vet", "R003"),
    ("02_largest_jump.vet", "R003"),
    ("03_ring_queue.vet", "R003"),
    ("04_score_bands.vet", "R003"),
    ("05_pace.vet", "R002"),
    ("06_win_rate.vet", "R002"),
    ("07_round_robin.vet", "R002"),
    ("08_factorial.vet", "R001"),
    ("09_savings.vet", "R001"),
    ("10_checksum.vet", "R001"),
    ("11_class_average.vet", "R012"),
    ("12_shop_stock.vet", "R012"),
    ("13_calendar.vet", "R012"),
    ("14_discount.vet", "R013"),
    ("15_health.vet", "R013"),
    ("16_smallest.vet", "R013"),
    ("17_withdraw.vet", "R013"),
    ("18_countdown.vet", "R006"),
    ("19_tiles.vet", "R004"),
    ("20_rare_id.vet", "R002"),
];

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

/// Runs `vet check` and returns the exit code and stdout. Fails the test when the
/// run looks like a crash: other exit code, a panic on stderr, or a compile error.
fn run(path: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_vet")).arg("check").args(args).arg(path).output().expect("vet runs");
    let stdout = String::from_utf8(out.stdout).expect("UTF-8");
    let stderr = String::from_utf8(out.stderr).expect("UTF-8");
    let code = out.status.code().expect("no signal");
    let name = path.display();
    assert!(code == 0 || code == 1, "{name}: exit code {code}\n{stderr}");
    assert!(!stderr.contains("panicked"), "{name}: panic\n{stderr}");
    assert!(!stdout.contains("\"code\":\"C") && !stdout.contains("error C0"), "{name}: compile error\n{stdout}");
    (code, stdout)
}

/// The code and line of each `error` report that `vet check --json` prints.
fn errors(path: &Path) -> Vec<(String, usize)> {
    let (_, text) = run(path, &["--json"]);
    let mut found = Vec::new();
    for report in text.lines().filter(|l| l.contains("\"severity\":\"error\"")) {
        let code = report.split("\"code\":\"").nth(1).expect("a code field").split('"').next().expect("a code");
        // The first `"line":` of a report is its own; later ones belong to `created`.
        let after = report.split("\"line\":").nth(1).expect("a line field");
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        found.push((code.to_string(), digits.parse().expect("a number")));
    }
    found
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
        let name = path.file_name().expect("a name").to_string_lossy().into_owned();
        let expected = EXPECTED.iter().find(|(n, _)| *n == name).unwrap_or_else(|| panic!("{name} is not in the table")).1;
        let source = std::fs::read_to_string(path).expect("readable");
        let (from, to) = function_range(&source, named_line(&source));
        if !errors(path).iter().any(|(code, l)| code == expected && (from..=to).contains(l)) {
            missed.push(name);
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
        let (code, text) = run(path, &[]);
        // A summary line with the number of functions proves that the checker ran.
        let summary = text.lines().find(|l| l.starts_with("checked ") && l.contains(" function"));
        if code != 0 || summary.is_none() || !errors(path).is_empty() {
            dirty.push(format!("{}: exit {code}, summary {summary:?}", path.display()));
        }
    }
    assert!(dirty.is_empty(), "problems in fixed versions: {dirty:?}");
}
