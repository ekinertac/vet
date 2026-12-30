// Command line of the `vet` binary: picks the command and returns the exit
// code: `vet check`, `vet run`, `vet build` and `vet fmt`.
//
// Called by: `main.rs` (on a thread with a big stack, ruling P8) and tests.
// Depends on: `lexer.rs` (`Source`), `parser.rs` (`parse`, `dump`), `types.rs`,
// `verify.rs` (the runs of `vet check`), `emit_c.rs` and `native.rs` (`run` and
// `build`), `format.rs` and `report.rs`.
//
// Exit codes: 0 success, 1 problems found (an error report, or `fmt --check`
// found a file that would change), 2 wrong usage, a file that cannot be read or
// written, or no Clang. With several files the worst code wins, and every file is
// tried. After a successful build, `vet run` becomes the program and so has its code.
//
// `vet run` has no options of its own: everything after the file goes to the program, also
// `-h` and bytes that are not UTF-8. So arguments are `OsString` until `run_os` has split them.
//
// `vet run` and `vet build` do not run generated inputs. They print compile errors
// to stderr, because stdout belongs to the program.
//
// `vet check` prints reports to stdout, because they are its result. Warnings and
// notes do not change the exit code. With `--json`, stdout holds one JSON object
// for each report and nothing else, so a clean program prints nothing.
//
// `vet fmt` never writes a file it has not checked: the new text is made in
// memory, parsed again, and must give the same `dump` and the same comments.
// The write goes to a temporary file in the same directory and is renamed over
// the original, so a crash cannot leave half a file.

use crate::emit_c::emit_c;
use crate::format::format;
use crate::lexer::{Source, Span, BYTE_ORDER_MARK};
use crate::native;
use crate::parser::{dump, parse};
use crate::report::{to_json, to_text, Report, Severity};
use crate::typed::Program;
use crate::types::check_types;
use crate::verify::{verify, CheckOptions, Checked};
use std::ffi::OsString;
use std::io::Write;
use std::num::NonZeroUsize;
use std::path::Path;

const USAGE: &str = "\
usage: vet check FILE[.FUNCTION] [--seed N] [--replay TOKEN] [--examples-only] [--json] [--jobs N]
       vet run FILE [ARGUMENT...]
       vet build FILE [-o OUT] [--emit-c]
       vet fmt [--check] FILE...
  check           find compile errors, then run each function with generated inputs
                  `vet check report.build` checks only `build` in report.vet
  --seed N        generate other inputs (default 0)
  --replay TOKEN  run only the input of an earlier report; needs a function
  --examples-only run the examples, and no generated inputs
  --json          print each report as one line of JSON
  --jobs N        check at most N functions at the same time (default: one for
                  each core); the output is the same for every N
  run             build the program, run `main` and return its exit code;
                  a program that stops on a bug exits 101; the program gets
                  every ARGUMENT, also one that starts with `-`
  build           build a native program with Clang
  -o OUT          the file to write (default: the name of FILE without .vet)
  --emit-c        write C text and no program (default OUT ends in .c)
  fmt             rewrite each FILE in the one canonical layout
  --check         change nothing; exit 1 if a file would change";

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

/// `run` for the arguments of the process, which can be any bytes. `vet run` gives the ones
/// after FILE to the program, and a wrong one is reported there, as for a built program.
pub fn run_os(mut args: Vec<OsString>) -> i32 {
    let ours = if args.first().is_some_and(|a| a == "run") { args.len().min(2) } else { args.len() };
    let program_args = args.split_off(ours);
    match args.into_iter().map(OsString::into_string).collect::<Result<Vec<String>, _>>() {
        Ok(args) if args.first().is_some_and(|a| a == "run") => run_command(args.get(1), &program_args),
        Ok(args) => run(args),
        Err(bad) => usage(format!("an argument is not UTF-8 text: {}", bad.to_string_lossy())),
    }
}

pub fn run(args: Vec<String>) -> i32 {
    if args.first().is_some_and(|a| a == "run") {
        return run_os(args.into_iter().map(OsString::from).collect());
    }
    // Also after a command, where people and agents try it first.
    let has_help = args.iter().any(|a| a == "-h" || a == "--help");
    match args.first().map(String::as_str) {
        Some("check" | "build" | "fmt") if has_help => {
            println!("{USAGE}");
            0
        }
        Some("check") => check_command(&args[1..]),
        Some("build") => build_command(&args[1..]),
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

// -------------------------------------------------------------------- check

/// Splits `dir/report.build` into the file `dir/report.vet` and the function
/// `build`. A name that ends in `.vet` is a file.
fn split_target(target: &str) -> Option<(String, Option<String>)> {
    if target.ends_with(".vet") && !target.ends_with(".vet.vet") {
        return Some((target.to_string(), None));
    }
    let (path, func) = target.rsplit_once('.')?;
    // The dot of `../report` belongs to a folder.
    if func.is_empty() || func.contains(['/', '\\']) {
        return None;
    }
    let file = if path.ends_with(".vet") { path.to_string() } else { format!("{path}.vet") };
    Some((file, Some(func.to_string())))
}

fn usage(message: String) -> i32 {
    eprintln!("vet: {message}\n{USAGE}");
    2
}

fn check_command(args: &[String]) -> i32 {
    let (mut json, mut examples_only, mut seed, mut replay, mut jobs) = (false, false, 0, None, None);
    let mut targets = vec![];
    let mut args = args.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--json" => json = true,
            "--examples-only" => examples_only = true,
            "--seed" => match args.next().and_then(|n| n.parse().ok()) {
                Some(n) => seed = n,
                None => return usage("--seed needs a number from 0 to 18446744073709551615".to_string()),
            },
            "--jobs" => match args.next().and_then(|n| n.parse::<NonZeroUsize>().ok()) {
                Some(n) => jobs = Some(n),
                None => return usage("--jobs needs a number from 1".to_string()),
            },
            "--replay" => match args.next() {
                Some(token) => replay = Some(token.clone()),
                None => return usage("--replay needs a token".to_string()),
            },
            s if s.starts_with('-') => return usage(format!("unknown option `{s}`")),
            _ => targets.push(a.as_str()),
        }
    }
    if examples_only && replay.is_some() {
        return usage("--examples-only runs no replay token".to_string());
    }
    let [target] = targets[..] else { return usage("check needs one FILE or FILE.FUNCTION".to_string()) };
    let Some((file, only)) = split_target(target) else {
        return usage(format!("`{target}` is not a .vet file or a function in one"));
    };
    let Some(bytes) = read(&file) else { return 2 };
    let is_replay = replay.is_some();
    // Without a known number of cores, one at a time always works.
    let jobs = jobs.or_else(|| std::thread::available_parallelism().ok()).map_or(1, NonZeroUsize::get);
    let (src, checked) = match Source::from_bytes(&file, bytes) {
        Ok(src) => {
            let checked = parse(&src).and_then(|ast| check_types(&ast)).map(|p| verify(&p, &CheckOptions { file, seed, only, replay, examples_only, jobs }));
            (src, checked)
        }
        Err(report) => (Source::new(&file, ""), Err(vec![report])),
    };
    match checked {
        Ok(Ok(checked)) => {
            print_reports(&checked.reports, &src, json);
            // A replay that finds the bug prints its report and nothing else.
            if checked.gone.is_some() || !is_replay {
                print_end(&checked, examples_only, json);
            }
            exit_code(&checked.reports)
        }
        Ok(Err(message)) => {
            eprintln!("vet: {message}");
            2
        }
        // With compile errors no code runs.
        Err(reports) => {
            print_reports(&reports, &src, json);
            1
        }
    }
}

fn exit_code(reports: &[Report]) -> i32 {
    reports.iter().any(|r| r.severity == Severity::Error) as i32
}

/// A reader such as `head` can close the output early. That is not an error.
fn print(text: &str) {
    let _ = std::io::stdout().write_all(text.as_bytes());
}

fn print_reports(reports: &[Report], src: &Source, json: bool) {
    let texts: Vec<String> = reports.iter().map(|r| if json { to_json(r, src) } else { to_text(r, src) }).collect();
    print(&texts.join(if json { "" } else { "\n" }));
}

/// The last line when there is no error: what was checked, or how a replay ended.
fn print_end(checked: &Checked, examples_only: bool, json: bool) {
    if let Some(gone) = &checked.gone {
        // Not a report, so it does not belong into the JSON lines.
        if json { eprintln!("{gone}") } else { print(&format!("{gone}\n")) }
        return;
    }
    if json || exit_code(&checked.reports) != 0 {
        return;
    }
    let plural = |n: u64, word: &str| format!("{n} {word}{}", if n == 1 { "" } else { "s" });
    let space = if checked.reports.is_empty() { "" } else { "\n" };
    let found = if checked.reports.is_empty() { "no problems" } else { "no errors" };
    let with = match examples_only {
        true => format!("{} and no generated inputs", plural(checked.examples as u64, "example")),
        false => plural(checked.inputs, "input"),
    };
    let types = checked.types.as_ref().map_or(String::new(), |types| format!(" (generic functions with {types})"));
    print(&format!("{space}checked {} with {with}: {found}{types}\n", plural(checked.functions as u64, "function")));
}

/// The bytes of a file, or `None` after a message.
fn read(path: &str) -> Option<Vec<u8>> {
    std::fs::read(path).map_err(|e| eprintln!("vet: cannot read {path}: {e}")).ok()
}

// -------------------------------------------------------------------- run, build

/// `vet run` has no options, so everything after FILE belongs to the program, also `--help`.
fn run_command(file: Option<&String>, program_args: &[OsString]) -> i32 {
    let Some(file) = file else { return usage("run needs a FILE".to_string()) };
    if file == "-h" || file == "--help" {
        println!("{USAGE}");
        return 0;
    }
    if file.starts_with('-') {
        return usage(format!("unknown option `{file}`; the arguments of the program come after FILE"));
    }
    let c = match c_text(file) {
        Ok(c) => c,
        Err(code) => return code,
    };
    // A program that starts takes the place of this process.
    eprintln!("vet: {}", native::run(&c, program_args));
    2
}

fn build_command(args: &[String]) -> i32 {
    let (mut only_c, mut out) = (false, None);
    let mut files = vec![];
    let mut args = args.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--emit-c" => only_c = true,
            "-o" => match args.next() {
                Some(path) => out = Some(path.clone()),
                None => return usage("-o needs a file name".to_string()),
            },
            s if s.starts_with('-') => return usage(format!("unknown option `{s}`")),
            _ => files.push(a),
        }
    }
    let [file] = files[..] else { return usage("build needs one FILE".to_string()) };
    let stem = Path::new(file).file_stem().map_or("program".to_string(), |s| s.to_string_lossy().into_owned());
    let out = out.unwrap_or(if only_c { format!("{stem}.c") } else { stem });
    // A slip such as `-o report.vet` must not destroy the source.
    if let (Ok(a), Ok(b)) = (std::fs::canonicalize(file), std::fs::canonicalize(&out)) {
        if a == b {
            return usage(format!("the output {out} would replace the source"));
        }
    }
    let c = match c_text(file) {
        Ok(c) => c,
        Err(code) => return code,
    };
    let result = if only_c { std::fs::write(&out, c).map_err(|e| format!("cannot write {out}: {e}")) } else { native::build(&c, Path::new(&out)) };
    match result {
        Ok(()) => 0,
        Err(message) => {
            eprintln!("vet: {message}");
            2
        }
    }
}

/// The program in C, or the exit code after a message.
fn c_text(file: &str) -> Result<String, i32> {
    if !file.ends_with(".vet") {
        return Err(usage(format!("`{file}` is not a .vet file")));
    }
    let bytes = read(file).ok_or(2)?;
    let (src, program) = match Source::from_bytes(file, bytes) {
        Ok(src) => {
            let program = parse(&src).and_then(|ast| check_types(&ast)).and_then(has_main);
            (src, program)
        }
        Err(report) => (Source::new(file, ""), Err(vec![report])),
    };
    let program = program.map_err(|reports| {
        let texts: Vec<String> = reports.iter().map(|r| to_text(r, &src)).collect();
        eprint!("{}", texts.join("\n"));
        1
    })?;
    Ok(emit_c(&program, &src))
}

/// Not a rule of the type checker, because `vet check` also takes files that only
/// have functions for others.
fn has_main(p: Program) -> Result<Program, Vec<Report>> {
    if p.funcs.iter().any(|f| f.name == "main") {
        return Ok(p);
    }
    let fix = "add `fn main()`, with `effects Console` if it prints, or use `vet check` for a file without a program".to_string();
    Err(vec![Report::error("C015", "there is no function `main` to run".to_string(), Span { start: 0, end: 0 }, Some(fix))])
}

// -------------------------------------------------------------------- fmt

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
    let Some(bytes) = read(path) else { return 2 };
    // `Source` drops the mark, so the comparison below cannot see it.
    let has_mark = bytes.starts_with(BYTE_ORDER_MARK.as_bytes());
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
    if new == src.text && !has_mark {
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
