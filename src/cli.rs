// Command line of the `vet` binary: picks the command and returns the exit
// code: `vet check`, `vet run`, `vet build` and `vet fmt`.
//
// Called by: `main.rs` (on a thread with a big stack, ruling P8) and tests.
// Depends on: `files.rs` (`load_from`: FILE and all files that it uses), `lexer.rs` (`Source`),
// `parser.rs` (`parse`, `dump`: `vet fmt` needs only the file itself), `types.rs`,
// `verify.rs` (the runs of `vet check`), `remember.rs` (its earlier results), `skip.rs` (the same
// for several files, where only the files that a change reaches are checked), `quick.rs`
// (`run` and `build --quick`), `emit_c.rs` and
// `native.rs` (`run --release` and `build`), `format.rs` and `report.rs`.
//
// Exit codes: 0 success, 1 problems found (an error report, or `fmt --check`
// found a file that would change), 2 wrong usage, a file that cannot be read or
// written, or no Clang. With several files the worst code wins, and every file is
// tried. After a successful build, `vet run` becomes the program and so has its code.
//
// `vet run` has one option, `--release`, and it stands before the file: everything after the file
// goes to the program, also `-h` and bytes that are not UTF-8. So arguments are `OsString` until
// `run_os` has split them.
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

use crate::cache::Cache;
use crate::emit_c::emit_c;
use crate::files::{load_from, read_text, Loading};
use crate::format::format;
use crate::lexer::{Source, BYTE_ORDER_MARK};
use crate::native;
use crate::parser::{dump, parse};
use crate::quick::{self, has_main, Failure};
use crate::remember::{Store, VERSION};
use crate::report::{to_json, to_text, Report, Severity};
use crate::skip;
use crate::typed::Program;
use crate::types::check_types;
use crate::verify::{verify_with, CheckOptions, Checked};
use std::cell::LazyCell;
use std::ffi::OsString;
use std::io::Write;
use std::num::NonZeroUsize;
use std::path::Path;

/// The only option of `vet run`. It stands before FILE.
const RELEASE: &str = "--release";

const USAGE: &str = "\
usage: vet check FILE[.FUNCTION] [--seed N] [--replay TOKEN] [--examples-only] [--json] [--jobs N]
       vet run [--release] FILE [ARGUMENT...]
       vet build FILE [-o OUT] [--quick | --emit-c]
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
                  every ARGUMENT, also one that starts with `-`; only the parts
                  that changed are built again, without optimization
  --release       build with optimization: slower to start, faster to run
  build           build a native program with Clang, with optimization
  --quick         build without optimization, only the parts that changed
  -o OUT          the file to write (default: the name of FILE without .vet)
  --emit-c        write C text and no program (default OUT ends in .c)
  fmt             rewrite each FILE in the one canonical layout
  --check         change nothing; exit 1 if a file would change
work that is done stays in ~/Library/Caches/vet-cache (on Linux ~/.cache/vet-cache),
which you can delete at any time; VET_CACHE names another folder in the place of
~/Library/Caches, or no cache if it is empty; VET_CACHE_MB is the limit in
megabytes (default 200) for all but the program that `vet run` starts";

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
    let ours = match args.first() {
        Some(a) if a == "run" => args.len().min(if args.get(1).is_some_and(|a| a == RELEASE) { 3 } else { 2 }),
        _ => args.len(),
    };
    let program_args = args.split_off(ours);
    match args.into_iter().map(OsString::into_string).collect::<Result<Vec<String>, _>>() {
        Ok(args) if args.first().is_some_and(|a| a == "run") => run_command(&args[1..], &program_args),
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
    // Without a known number of cores, one at a time always works.
    let jobs = jobs.or_else(|| std::thread::available_parallelism().ok()).map_or(1, NonZeroUsize::get);
    let (printed, _) = check_file(CheckOptions { file, seed, only, replay, examples_only, jobs }, json, Cache::open);
    // A reader such as `head` can close the output early. That is not an error.
    let _ = std::io::stdout().write_all(printed.out.as_bytes());
    let _ = std::io::stderr().write_all(printed.err.as_bytes());
    printed.code
}

/// What a command writes, and its exit code.
#[derive(Debug, Default, PartialEq)]
pub struct Printed {
    pub out: String,
    pub err: String,
    pub code: i32,
}

/// What a check did, only for tests: the user never sees that a result was remembered.
#[derive(Debug, Default)]
pub struct Work {
    /// The functions that got generated inputs, by `Program::full_name`.
    pub ran: Vec<String>,
    /// The files that were checked completely. `None` if `skip.rs` skipped nothing.
    pub files: Option<Vec<String>>,
}

/// `vet check` of `opts.file`. `cache` opens the store, and only if this check can use one.
pub fn check_file(opts: CheckOptions, json: bool, cache: impl FnOnce() -> Cache) -> (Printed, Work) {
    let (is_replay, examples_only) = (opts.replay.is_some(), opts.examples_only);
    let file = opts.file.clone();
    let wrong = |message: String| Printed { err: format!("vet: {message}\n"), code: 2, ..Printed::default() };
    let bytes = match std::fs::read(&file) {
        Ok(bytes) => bytes,
        Err(e) => return (wrong(cannot_read(&file, &e)), Work::default()),
    };
    let start = read_text(&file, bytes);
    let mut work = Work::default();
    // These two run no generated inputs that a store could have.
    let has_inputs = !is_replay && !examples_only;
    let cache = LazyCell::new(|| has_inputs.then(cache));
    let open = || cache.as_ref().and_then(|cache| Store::open(cache, VERSION, Path::new(&file)));
    // One file has nothing to skip, and a check of one function does not need all files.
    let can_skip = has_inputs && opts.only.is_none() && !start.is_alone();
    let (src, checked) = match if can_skip { open() } else { None } {
        Some(store) => {
            let answer = skip::check(&opts, start, &store);
            work.files = answer.files;
            (answer.src, answer.found.map(|(checked, ran)| {
                work.ran = ran;
                Ok(checked)
            }))
        }
        None => {
            let (src, ast) = load_from(start);
            let checked = ast.and_then(|ast| check_types(&ast)).map(|p| {
                let store = open();
                let checked = verify_with(&p, &opts, store.as_ref());
                work.ran = store.map_or(vec![], |store| store.ran.take());
                checked
            });
            (src, checked)
        }
    };
    let printed = match checked {
        Ok(Ok(checked)) => {
            let mut printed = Printed { out: texts_of(&checked.reports, &src, json), err: String::new(), code: exit_code(&checked.reports) };
            // A replay that finds the bug prints its report and nothing else.
            if checked.gone.is_some() || !is_replay {
                add_end(&checked, examples_only, json, &mut printed);
            }
            printed
        }
        Ok(Err(message)) => wrong(message),
        // With compile errors no code runs.
        Err(reports) => Printed { out: texts_of(&reports, &src, json), err: String::new(), code: 1 },
    };
    (printed, work)
}

fn exit_code(reports: &[Report]) -> i32 {
    reports.iter().any(|r| r.severity == Severity::Error) as i32
}

fn texts_of(reports: &[Report], src: &Source, json: bool) -> String {
    let texts: Vec<String> = reports.iter().map(|r| if json { to_json(r, src) } else { to_text(r, src) }).collect();
    texts.join(if json { "" } else { "\n" })
}

/// The last line when there is no error: what was checked, or how a replay ended.
fn add_end(checked: &Checked, examples_only: bool, json: bool, printed: &mut Printed) {
    if let Some(gone) = &checked.gone {
        // Not a report, so it does not belong into the JSON lines.
        let place = if json { &mut printed.err } else { &mut printed.out };
        place.push_str(&format!("{gone}\n"));
        return;
    }
    if json || printed.code != 0 {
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
    let files = if checked.files < 2 { String::new() } else { format!(" in {} files", checked.files) };
    printed.out.push_str(&format!("{space}checked {}{files} with {with}: {found}{types}\n", plural(checked.functions as u64, "function")));
}

fn cannot_read(path: &str, e: &std::io::Error) -> String {
    format!("cannot read {path}: {e}")
}

/// The bytes of a file, or `None` after a message.
fn read(path: &str) -> Option<Vec<u8>> {
    std::fs::read(path).map_err(|e| eprintln!("vet: {}", cannot_read(path, &e))).ok()
}

// -------------------------------------------------------------------- run, build

/// `args` ends with FILE. Everything after it belongs to the program, also `--help`.
fn run_command(args: &[String], program_args: &[OsString]) -> i32 {
    let (is_release, file) = match args {
        [first, rest @ ..] if first == RELEASE => (true, rest.first()),
        _ => (false, args.first()),
    };
    let Some(file) = file else { return usage("run needs a FILE".to_string()) };
    if file == "-h" || file == "--help" {
        println!("{USAGE}");
        return 0;
    }
    if file.starts_with('-') {
        return usage(format!("unknown option `{file}`; the arguments of the program come after FILE"));
    }
    // A program that starts takes the place of this process.
    let message = if is_release {
        match program(file) {
            Ok((program, src)) => native::run(&emit_c(&program, &src), program_args),
            Err(code) => return code,
        }
    } else {
        let start = match start_file(file) {
            Ok(start) => start,
            Err(code) => return code,
        };
        match quick::run(start, program_args) {
            Failure::Reports(src, reports) => return print_errors(&reports, &src),
            Failure::Message(message) => message,
        }
    };
    eprintln!("vet: {message}");
    2
}

fn build_command(args: &[String]) -> i32 {
    let (mut only_c, mut is_quick, mut out) = (false, false, None);
    let mut files = vec![];
    let mut args = args.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--emit-c" => only_c = true,
            "--quick" => is_quick = true,
            "-o" => match args.next() {
                Some(path) => out = Some(path.clone()),
                None => return usage("-o needs a file name".to_string()),
            },
            s if s.starts_with('-') => return usage(format!("unknown option `{s}`")),
            _ => files.push(a),
        }
    }
    if only_c && is_quick {
        return usage("--emit-c writes the text of an optimized build, so it does not go with --quick".to_string());
    }
    let [file] = files[..] else { return usage("build needs one FILE".to_string()) };
    let stem = Path::new(file).file_stem().map_or("program".to_string(), |s| s.to_string_lossy().into_owned());
    let out = out.unwrap_or(if only_c { format!("{stem}.c") } else { stem });
    // A slip such as `-o report.vet` must not destroy the source.
    let is_out = |file: &str| matches!((std::fs::canonicalize(file), std::fs::canonicalize(&out)), (Ok(a), Ok(b)) if a == b);
    if is_out(file) {
        return usage(format!("the output {out} would replace the source"));
    }
    let (program, src) = match program(file) {
        Ok(both) => both,
        Err(code) => return code,
    };
    if program.files.iter().any(|f| is_out(&f.name)) {
        return usage(format!("the output {out} would replace a file that {file} uses"));
    }
    let result = match (only_c, is_quick) {
        (true, _) => std::fs::write(&out, emit_c(&program, &src)).map_err(|e| format!("cannot write {out}: {e}")),
        (_, true) => quick::build(&program, &src, Path::new(&out)),
        _ => native::build(&emit_c(&program, &src), Path::new(&out)),
    };
    match result {
        Ok(()) => 0,
        Err(message) => {
            eprintln!("vet: {message}");
            2
        }
    }
}

/// The checked program and its source, or the exit code after a message.
fn program(file: &str) -> Result<(Program, Source), i32> {
    let (src, ast) = load_from(start_file(file)?);
    let program = ast.and_then(|ast| check_types(&ast)).and_then(has_main).map_err(|reports| print_errors(&reports, &src))?;
    Ok((program, src))
}

/// The start file of a program, or the exit code after a message.
fn start_file(file: &str) -> Result<Loading, i32> {
    if !file.ends_with(".vet") {
        return Err(usage(format!("`{file}` is not a .vet file")));
    }
    Ok(read_text(file, read(file).ok_or(2)?))
}

/// Prints compile errors and returns the exit code.
fn print_errors(reports: &[Report], src: &Source) -> i32 {
    let texts: Vec<String> = reports.iter().map(|r| to_text(r, src)).collect();
    eprint!("{}", texts.join("\n"));
    1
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
