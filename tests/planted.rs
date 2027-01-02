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
const EXPECTED: [(&str, &str); 41] = [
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
    // The second set (21 to 32) works on lists and texts. It was written before any of
    // it ran, and no program was tuned for the checker.
    ("21_last_order.vet", "R003"),
    ("22_remove_sold.vet", "R003"),
    ("23_merge.vet", "R013"),
    ("24_insert_sorted.vet", "R013"),
    ("25_mean.vet", "R002"),
    ("26_first_word.vet", "R003"),
    ("27_initial.vet", "R007"),
    ("28_trim.vet", "R003"),
    ("29_unique.vet", "R013"),
    ("30_undo.vet", "R012"),
    ("31_fields.vet", "R013"),
    ("32_move_song.vet", "R003"),
    // The third set (33 to 38) works on maps. It was written before `vet check` could generate
    // a map, and before any of it ran.
    ("33_cart_total.vet", "R018"),
    ("34_count_votes.vet", "R013"),
    ("35_sell.vet", "R013"),
    ("36_recent_files.vet", "R013"),
    ("37_visitors.vet", "R013"),
    ("38_cheapest.vet", "R013"),
    // The fourth set (39 to 41) has types with a limit. It was written after the generator for
    // them, but before any of it ran.
    ("39_due_date.vet", "R019"),
    ("40_lockers.vet", "R019"),
    ("41_night_shift.vet", "R013"),
];

/// Each set: its first program, the first one behind it, and how many bugs `vet check` must find.
/// The first set has the aim of milestone 1. The others have what it finds today, and a later
/// change may only raise it.
const SETS: [(&str, &str, usize); 4] = [("01", "21", 16), ("21", "33", 12), ("33", "39", 6), ("39", "99", 3)];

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
    let out = Command::new(env!("CARGO_BIN_EXE_vet")).arg("check").args(args).arg(path).env("VET_CACHE", "").output().expect("vet runs");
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
fn finds_the_planted_bugs() {
    let bugs = files("bugs");
    assert_eq!(bugs.len(), EXPECTED.len(), "each planted bug is in the table");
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
    for (from, to, least) in SETS {
        let is_in = |name: &str| (from..to).contains(&name);
        let all = EXPECTED.iter().filter(|(name, _)| is_in(name)).count();
        let found = all - missed.iter().filter(|name| is_in(name)).count();
        println!("from {from}: found {found} of {all}");
        assert!(found >= least, "found {found} of {all} from {from} on; missed: {missed:?}");
    }
}

#[test]
fn fixed_versions_are_clean() {
    let fixed = files("fixed");
    assert_eq!(fixed.len(), EXPECTED.len(), "one for each bug");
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
