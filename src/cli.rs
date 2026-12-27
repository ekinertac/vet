// Command line of the `vet` binary: picks the command and returns the exit
// code. Only `vet fmt` exists so far; later tasks add `check`, `run` and `build`.
//
// Called by: `main.rs` (on a thread with a big stack, ruling P8) and tests.
// Depends on: `lexer.rs` (`Source`), `parser.rs` (`parse`, `dump`), `format.rs`
// and `report.rs` (error text).
//
// Exit codes: 0 success, 1 problems found (a syntax error, or `--check` found a
// file that would change), 2 wrong usage or a file that cannot be read or
// written. With several files the worst code wins, and every file is tried.
//
// `vet fmt` never writes a file it has not checked: the new text is made in
// memory, parsed again, and must give the same `dump` and the same comments.
// The write goes to a temporary file in the same directory and is renamed over
// the original, so a crash cannot leave half a file.

use crate::format::format;
use crate::lexer::Source;
use crate::parser::{dump, parse};
use crate::report::to_text;
use std::path::Path;

const USAGE: &str = "usage: vet fmt [--check] FILE...\n  fmt      rewrite each FILE in the one canonical layout\n  --check  change nothing; exit 1 if a file would change";

/// Formatted text of `src`, or the text of the errors that stopped it. An error
/// is either a syntax error in `src` or a formatter result that failed its own
/// check; in both cases there is no text to write.
pub fn format_checked(src: &Source) -> Result<String, String> {
    let ast = parse(src).map_err(|reports| reports.iter().map(|r| to_text(r, src)).collect::<Vec<_>>().join("\n"))?;
    let text = format(&ast);
    let again = parse(&Source::new(&src.name, &text))
        .map_err(|_| format!("vet: internal error: the formatted text of {} does not parse; file not changed", src.name))?;
    let comments = |a: &crate::ast::Ast| {
        let mut v: Vec<String> = a.comments.iter().map(|c| c.text.trim_end().to_string()).collect();
        v.sort();
        v
    };
    if dump(&ast) != dump(&again) || comments(&ast) != comments(&again) {
        return Err(format!("vet: internal error: formatting {} would change its meaning or lose a comment; file not changed", src.name));
    }
    Ok(text)
}

pub fn run(args: Vec<String>) -> i32 {
    match args.first().map(String::as_str) {
        Some("fmt") => fmt_command(&args[1..]),
        Some("-h") | Some("--help") | Some("help") => {
            println!("{USAGE}");
            0
        }
        Some(other) => {
            eprintln!("vet: unknown command `{other}`\n{USAGE}");
            2
        }
        None => {
            eprintln!("{USAGE}");
            2
        }
    }
}

fn fmt_command(args: &[String]) -> i32 {
    let mut check = false;
    let mut files = Vec::new();
    for a in args {
        match a.as_str() {
            "--check" => check = true,
            s if s.starts_with('-') => {
                eprintln!("vet: unknown option `{s}`\n{USAGE}");
                return 2;
            }
            _ => files.push(a.as_str()),
        }
    }
    if files.is_empty() {
        eprintln!("vet: fmt needs at least one file\n{USAGE}");
        return 2;
    }
    let mut worst = 0;
    for path in files {
        worst = worst.max(fmt_file(path, check));
    }
    worst
}

fn fmt_file(path: &str, check: bool) -> i32 {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("vet: cannot read {path}: {e}");
            return 2;
        }
    };
    let src = match Source::from_bytes(path, bytes) {
        Ok(s) => s,
        Err(report) => {
            eprintln!("{}", to_text(&report, &Source::new(path, "")));
            return 1;
        }
    };
    let new = match format_checked(&src) {
        Ok(t) => t,
        Err(message) => {
            eprintln!("{message}");
            return 1;
        }
    };
    if new == src.text {
        return 0;
    }
    if check {
        println!("{path}");
        return 1;
    }
    match write_safely(Path::new(path), &new) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("vet: cannot write {path}: {e}");
            2
        }
    }
}

/// Writes next to the file and renames over it, keeping the permissions. A
/// symbolic link is followed, so the link stays a link.
fn write_safely(path: &Path, text: &str) -> std::io::Result<()> {
    let real = std::fs::canonicalize(path)?;
    let name = real.file_name().map_or("file".to_string(), |n| n.to_string_lossy().into_owned());
    let tmp = real.with_file_name(format!(".{name}.vet-fmt-tmp"));
    let result = std::fs::write(&tmp, text)
        .and_then(|_| std::fs::set_permissions(&tmp, std::fs::metadata(&real)?.permissions()))
        .and_then(|_| std::fs::rename(&tmp, &real));
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}
