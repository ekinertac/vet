// Tests that `docs/reference.md` tells the truth: every code block runs through the
// real `vet` binary, and the table of codes holds exactly the codes of the compiler.
// The reference is the only text an agent reads before it writes Vet, so a wrong
// sample costs an attempt in every session.
//
// The label of a block says what it must do:
// - `vet`: a complete file in the canonical layout. `vet check` finds nothing, not
//   even a warning or a note.
// - `output`: what `vet run` prints for the `vet` block before it.
// - `wrong CODE`: a complete file. `vet check` prints errors with this code only.
// - `report`: the exact text of `vet check shelf.vet` for the `wrong` block before it.
// - `text`: not a program and not tested.
// One more test compares the report in `README.md`.
// Depends on: `docs/reference.md`, `README.md`, `programs/bugs/06_win_rate.vet`, the source files in `src/` (for the codes).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Block {
    label: String,
    text: String,
    line: usize,
}

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn reference() -> String {
    std::fs::read_to_string(root().join("docs/reference.md")).expect("docs/reference.md exists")
}

fn blocks() -> Vec<Block> {
    let mut out = vec![];
    let mut open: Option<Block> = None;
    for (n, line) in reference().lines().enumerate() {
        match (&mut open, line.strip_prefix("```")) {
            (None, Some(label)) => open = Some(Block { label: label.to_string(), text: String::new(), line: n + 1 }),
            (Some(_), Some(_)) => out.extend(open.take()),
            (Some(block), None) => block.text.push_str(&format!("{line}\n")),
            (None, None) => {}
        }
    }
    assert!(open.is_none(), "a code block is not closed");
    out
}

/// Exit code and stdout of `vet` for `text`, saved as `shelf.vet` in a new folder.
fn vet(test: &str, text: &str, args: &[&str]) -> (i32, String) {
    let dir = std::env::temp_dir().join(format!("vet-reference-{}-{test}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp folder");
    std::fs::write(dir.join("shelf.vet"), text).expect("write");
    let out = Command::new(env!("CARGO_BIN_EXE_vet")).args(args).arg("shelf.vet").current_dir(&dir).output().expect("vet runs");
    std::fs::remove_dir_all(Path::new(&dir)).expect("remove");
    (out.status.code().expect("no signal"), String::from_utf8(out.stdout).expect("UTF-8"))
}

/// All codes in `text`, such as `C001`.
fn codes(text: &str) -> BTreeSet<String> {
    let c: Vec<char> = text.chars().collect();
    c.windows(4)
        .filter(|w| matches!(w[0], 'C' | 'R' | 'N') && w[1] == '0' && w[2..].iter().all(char::is_ascii_digit))
        .map(|w| w.iter().collect())
        .collect()
}

#[test]
fn reference_samples_compile() {
    let samples: Vec<Block> = blocks().into_iter().filter(|b| b.label == "vet").collect();
    assert!(samples.len() >= 2, "found only {} `vet` blocks", samples.len());
    for b in samples {
        let (code, out) = vet("ok", &b.text, &["check"]);
        assert!(code == 0 && out.contains("no problems"), "the block on line {} has problems:\n{out}", b.line);
        assert_eq!(vet("ok", &b.text, &["fmt", "--check"]).0, 0, "the block on line {} is not formatted", b.line);
    }
}

#[test]
fn reference_outputs_are_real() {
    let all = blocks();
    let mut found = 0;
    for pair in all.windows(2).filter(|p| p[1].label == "output") {
        assert_eq!(pair[0].label, "vet", "the output on line {} has no program before it", pair[1].line);
        assert_eq!(vet("run", &pair[0].text, &["run"]), (0, pair[1].text.clone()), "the output on line {}", pair[1].line);
        found += 1;
    }
    assert!(found > 0, "the first program shows no output");
}

#[test]
fn wrong_samples_give_the_named_code() {
    let wrong: Vec<Block> = blocks().into_iter().filter(|b| b.label.starts_with("wrong")).collect();
    assert!(wrong.len() >= 2, "found only {} `wrong` blocks", wrong.len());
    for b in wrong {
        let want = b.label.strip_prefix("wrong ").expect("`wrong` and a code");
        let (code, out) = vet("wrong", &b.text, &["check", "--json"]);
        let errors: Vec<&str> = out.lines().filter(|l| l.contains("\"severity\":\"error\"")).collect();
        let fits = !errors.is_empty() && errors.iter().all(|l| l.starts_with(&format!("{{\"code\":\"{want}\"")));
        assert!(code == 1 && fits, "the block on line {} does not give only {want}:\n{out}", b.line);
    }
}

#[test]
fn reference_report_is_real() {
    let all = blocks();
    let reports: Vec<_> = all.windows(2).filter(|p| p[1].label == "report").collect();
    assert!(!reports.is_empty(), "the reference shows no report");
    for pair in reports {
        assert_eq!(vet("report", &pair[0].text, &["check"]), (1, pair[1].text.clone()), "the report on line {}", pair[1].line);
    }
}

/// The README shows one report. It must be what a reader gets from the same command.
#[test]
fn readme_report_is_real() {
    let readme = std::fs::read_to_string(root().join("README.md")).expect("README.md exists");
    let file = "programs/bugs/06_win_rate.vet";
    let out = Command::new(env!("CARGO_BIN_EXE_vet")).args(["check", file]).current_dir(root()).output().expect("vet runs");
    let want = format!("```text\n$ target/release/vet check {file}\n{}```\n", String::from_utf8(out.stdout).expect("UTF-8"));
    assert!(readme.contains(&want), "the README does not show this report:\n{want}");
}

#[test]
fn every_label_is_known() {
    for b in blocks() {
        let known = matches!(b.label.as_str(), "vet" | "output" | "report" | "text") || b.label.starts_with("wrong ");
        assert!(known, "the block on line {} has the label `{}`, so nothing tests it", b.line, b.label);
    }
}

/// A new code in the compiler must reach the reference, and no code may be invented.
#[test]
fn all_codes_are_in_the_table() {
    let mut used = BTreeSet::new();
    for file in std::fs::read_dir(root().join("src")).expect("src exists") {
        let text = std::fs::read_to_string(file.expect("readable").path()).expect("UTF-8");
        // Only codes in quotes are printed. Comments also name codes.
        used.extend(text.split('"').filter(|part| part.len() == 4).flat_map(codes));
    }
    let table: String = reference().lines().filter(|l| l.starts_with("| C") || l.starts_with("| R") || l.starts_with("| N")).collect();
    assert_eq!(codes(&table), used);
}

/// The brief limits the reference, because it is a part of every session.
#[test]
fn reference_is_short() {
    let words = reference().split_whitespace().count();
    assert!(words <= 2500, "the reference has {words} words, the limit is 2,500");
}
