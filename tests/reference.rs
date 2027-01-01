// Tests that `docs/reference.md` tells the truth: every code block runs through the
// real `vet` binary, and the table of codes holds exactly the codes of the compiler.
// The reference is the only text an agent reads before it writes Vet, so a wrong
// sample costs an attempt in every session.
//
// The label of a block says what it must do:
// - `vet`: a complete file in the canonical layout. `vet check` finds nothing, not
//   even a warning or a note.
// - `output`: what `vet run` prints for the `vet` block before it.
// - `file PATH`: one file of a program. The blocks that follow each other are one program, the
//   last one starts it, and an `output` block comes after them. `vet check` finds nothing.
// - `wrong CODE`: a complete file. `vet check` prints errors with this code only.
// - `text`: not a program and not tested.
// Other tests compare the report in `README.md`, and the limits in the text with the
// constants in the code.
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
    vet_files(test, &[("shelf.vet", text)], &[args, &["shelf.vet"]].concat())
}

/// The same for a program with several files.
fn vet_files(test: &str, files: &[(&str, &str)], args: &[&str]) -> (i32, String) {
    let dir = std::env::temp_dir().join(format!("vet-reference-{}-{test}", std::process::id()));
    for (name, text) in files {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("temp folder");
        std::fs::write(path, text).expect("write");
    }
    let out = Command::new(env!("CARGO_BIN_EXE_vet")).args(args).current_dir(&dir).env("VET_CACHE", dir.join("cache")).output().expect("vet runs");
    std::fs::remove_dir_all(Path::new(&dir)).expect("remove");
    (out.status.code().expect("no signal"), String::from_utf8(out.stdout).expect("UTF-8"))
}

/// A number such as 131,072.
fn with_commas(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// The numbers in the text come from the code. `vet check` cannot test them, because
/// no sample is so large.
#[test]
fn limits_are_the_ones_of_the_code() {
    let text = reference();
    let bytes = |ty: usize| with_commas(vet::types::MAX_SIZE / ty as u64);
    for expected in [
        format!("stops after {} steps with N001", with_commas(vet::verify::STEPS)),
        format!("R006 at more than {} nested calls", with_commas(vet::interp::MAX_DEPTH as u64)),
        format!("at most {} MiB: {} `Int` or {} `Bool`", vet::types::MAX_SIZE >> 20, bytes(8), bytes(1)),
    ] {
        assert_eq!(text.matches(&expected).count(), 1, "the reference must say: {expected}");
    }
    assert_eq!(with_commas(131_072), "131,072");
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
    for pair in all.windows(2).filter(|p| p[1].label == "output" && !p[0].label.starts_with("file ")) {
        assert_eq!(pair[0].label, "vet", "the output on line {} has no program before it", pair[1].line);
        assert_eq!(vet("run", &pair[0].text, &["run"]), (0, pair[1].text.clone()), "the output on line {}", pair[1].line);
        found += 1;
    }
    assert!(found > 0, "the first program shows no output");
}

/// The program with three files, and what the text says about it.
#[test]
fn the_sample_with_files_is_right() {
    let all = blocks();
    let files: Vec<(&str, &str)> = all.iter().filter_map(|b| Some((b.label.strip_prefix("file ")?, &b.text[..]))).collect();
    let (start, output) = all.windows(2).find(|p| p[0].label.starts_with("file ") && p[1].label == "output").map(|p| (&p[0].label[5..], &p[1].text)).expect("the output of the program");
    assert_eq!((files.len(), start), (3, files[2].0));
    let run = |args: &[&str]| vet_files("files", &files, args);
    let (code, out) = run(&["check", start]);
    assert!(code == 0 && out.starts_with("checked 3 functions in 3 files with ") && out.contains(": no problems"), "{out}");
    assert_eq!(run(&["run", start]), (0, output.clone()));
    let names: Vec<&str> = files.iter().map(|f| f.0).collect();
    assert_eq!(run(&[&["fmt", "--check"], &names[..]].concat()), (0, String::new()));
    let text = reference();
    let one = "tools/lists.last";
    assert!(text.contains(&format!("`vet check {start}` checks all three files, and `vet check {one}` one function")));
    let (code, out) = run(&["check", one]);
    assert!(code == 0 && out.starts_with("checked 1 function with "), "{out}");
    // Each rule of the text, and what a reader gets who breaks it.
    let changed = |file: usize, from: &str, to: &str| {
        let text = files[file].1.replacen(from, to, 1);
        assert_ne!(text, files[file].1, "{from}");
        let mut files = files.clone();
        files[file].1 = &text;
        let (code, out) = vet_files("changed", &files, &["check", start]);
        assert_eq!(code, 1, "{out}");
        out[6..10].to_string()
    };
    assert_eq!(changed(0, "pub const", "const"), "C023");
    assert_eq!(changed(0, "pub struct", "struct"), "C023");
    assert_eq!(changed(1, "pub fn", "use ../main;\n\npub fn"), "C022");
    assert_eq!(changed(2, "money.checked(", "checked("), "C002");
    assert_eq!(changed(2, "let price =", "let money ="), "C010");
}

#[test]
fn wrong_samples_give_the_named_code() {
    let wrong: Vec<Block> = blocks().into_iter().filter(|b| b.label.starts_with("wrong")).collect();
    assert!(!wrong.is_empty(), "found no `wrong` block");
    for b in wrong {
        let want = b.label.strip_prefix("wrong ").expect("`wrong` and a code");
        let (code, out) = vet("wrong", &b.text, &["check", "--json"]);
        let errors: Vec<&str> = out.lines().filter(|l| l.contains("\"severity\":\"error\"")).collect();
        let fits = !errors.is_empty() && errors.iter().all(|l| l.starts_with(&format!("{{\"code\":\"{want}\"")));
        assert!(code == 1 && fits, "the block on line {} does not give only {want}:\n{out}", b.line);
    }
}

/// Forms that agents bring from other languages. The text names each one, and the tool
/// refuses it.
#[test]
fn refused_forms_are_named_and_refused() {
    let types = "enum Kind {\n  A,\n}\n\nstruct Point {\n  x: Int,\n}\n\n";
    let main = |body: &str| format!("{types}pub fn main()\n  effects Console\n{{\n  var x = 1;\n  print(x);\n  {body}\n}}\n");
    let text = reference();
    for (named, body, code) in [
        ("`for _ in", "for _ in 0..3 {\n  }", "C001"),
        ("`let _ =", "let _ = 1;", "C001"),
        ("`Point { x }`", "let p = Point { x };", "C001"),
        ("block alone", "{\n    print(2);\n  }", "C001"),
        ("`;` after a `match` statement", "match Kind.A {\n    Kind.A => {\n    }\n  };", "C001"),
        ("`^`", "print(1 ^ 2);", "C001"),
        ("`<<`", "print(1 << 2);", "C001"),
        ("`+=`", "x += 1;", "C001"),
        ("fail catch list map`", "let list = 1;", "C001"),
        ("fail catch list map`", "let map = 1;", "C001"),
        ("wait_byte get has List Map Option`", "let get = 1;", "C010"),
        ("wait_byte get has List Map Option`", "let has = 1;", "C010"),
        ("no `for key, value in m`", "let m = map [1: 2];\n  for key, value in m {\n  }", "C001"),
        ("`write print_error copy push pop insert", "let write = 1;", "C010"),
        ("For two: `write(a); print(b);`", "print(x, x);", "C003"),
    ] {
        assert!(text.contains(named), "the reference does not name {named}");
        let (exit, out) = vet("refused", &main(body), &["check"]);
        assert!(exit == 1 && out.starts_with(&format!("error {code}")), "{named}:\n{out}");
    }
    assert!(text.contains("parameter named `result`"));
    let (exit, out) = vet("refused", "fn f(result: Int) -> Int {\n  return result;\n}\n", &["check"]);
    assert!(exit == 1 && out.starts_with("error C010"), "{out}");
}

/// A `catch` on a call without a result, and a bug that only `vet check` stops.
#[test]
fn claims_about_catch_and_contracts_are_true() {
    let catch = "error E {\n  A,\n}\n\nfn f(n: Int)\n  errors E\n{\n  if n > 0 {\n    fail E.A;\n  }\n}\n\npub fn main()\n  effects Console\n{\n  f(1) catch {\n    E.A => print(\"empty\"),\n  };\n}\n";
    assert!(reference().contains("On a call without a result, each case is such a call too: `E.A => print(\"empty\"),`"));
    assert_eq!(vet("claims", catch, &["run"]), (0, "empty\n".to_string()));
    assert_eq!(vet("claims", &catch.replace("print(\"empty\")", "0"), &["check"]).0, 1);
    let private = "fn small(n: Int) -> Int\n  requires n < 10\n{\n  return n;\n}\n\npub fn main()\n  effects Console\n{\n  print(small(50));\n}\n";
    assert_eq!(vet("claims", private, &["run"]), (0, "50\n".to_string()));
    let (exit, out) = vet("claims", private, &["check"]);
    assert!(exit == 1 && out.starts_with("error R012"), "{out}");
    assert!(reference().contains("It always stops the run in `vet check`."));
}

/// The text names one value of a report instead of the whole report.
#[test]
fn the_named_value_is_in_the_report() {
    let wrong = blocks().into_iter().find(|b| b.label == "wrong R003").expect("a sample for R003");
    assert!(reference().contains("This gives R003 with `place = 4`."));
    let (code, out) = vet("report", &wrong.text, &["check"]);
    assert!(code == 1 && out.contains("  value     place = 4\n"), "{out}");
}

/// The README shows one report. It must be what a reader gets from the same command.
#[test]
fn readme_report_is_real() {
    let readme = std::fs::read_to_string(root().join("README.md")).expect("README.md exists");
    let file = "programs/bugs/06_win_rate.vet";
    let out = Command::new(env!("CARGO_BIN_EXE_vet")).args(["check", file]).current_dir(root()).env("VET_CACHE", "").output().expect("vet runs");
    let want = format!("```text\n$ target/release/vet check {file}\n{}```\n", String::from_utf8(out.stdout).expect("UTF-8"));
    assert!(readme.contains(&want), "the README does not show this report:\n{want}");
}

#[test]
fn every_label_is_known() {
    for b in blocks() {
        let known = matches!(b.label.as_str(), "vet" | "output" | "text") || b.label.starts_with("wrong ") || b.label.starts_with("file ");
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
    assert!(words <= 4640, "the reference has {words} words, the limit is 4,640");
}
