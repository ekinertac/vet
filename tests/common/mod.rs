// Helpers for the tests that run a program in both engines: native code must print,
// return and report exactly what the interpreter does.
//
// Used by: `tests/native.rs`, `tests/lists.rs`, `tests/ownership.rs`,
// `tests/main_input.rs` and `tests/output.rs`. `tests/compile_errors.rs` uses `with_lines`.
// Depends on: the `vet` binary, Clang, `sh`, and the stages of the compiler.
//
// - `build` makes a program that `ends` and `sh` run, for tests of its arguments, its input
//   and where its output goes.
// - `assert_same` runs one program in both engines, native code as a quick and as an optimized
//   build, and compares stdout, the bug report on stderr and the exit code.
// - `interpreted` runs a program with several files, for `tests/files.rs` and `tests/blocks.rs`.
// - `build_cases` puts many cases into one native program, for tests with hundreds.
// - Native code has no contracts on private functions and no `debug` contracts.
//   `strip` removes them for the interpreter too, so both engines do the same.
// - Warnings of Clang are errors here (`-Werror`). `VET_COUNT` makes a program that
//   does not free all its memory exit with 102. The variable `VET_CFLAGS` adds flags,
//   for example `-fsanitize=undefined,address -fno-sanitize-recover=all`.

// Each test file is a crate of its own and uses only some of these.
#![allow(dead_code)]

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::{Condvar, Mutex};

use vet::emit_c::emit_c;
use vet::interp::{call_counted, Limits, Outcome, MAX_DEPTH};
use vet::lexer::Source;
use vet::native::build_with;
use vet::parser::parse;
use vet::report::{lines, to_text, Report};
use vet::stack::on_big_stack;
use vet::typed::{ExprId, Program, TExpr, TExprKind, TEXT};
use vet::types::check_types;
use vet::value::Value;

/// Lets only as many builds run as the computer has cores. Cargo runs the tests on
/// as many threads, and some tests start several builds.
struct Cores {
    free: Mutex<Option<usize>>,
    changed: Condvar,
}

static CORES: Cores = Cores { free: Mutex::new(None), changed: Condvar::new() };

pub struct Core;

impl Core {
    pub fn take() -> Core {
        let mut free = CORES.free.lock().expect("no test panics here");
        loop {
            let n = free.get_or_insert_with(|| std::thread::available_parallelism().map_or(4, |n| n.get()));
            if *n > 0 {
                *n -= 1;
                return Core;
            }
            free = CORES.changed.wait(free).expect("no test panics here");
        }
    }
}

impl Drop for Core {
    fn drop(&mut self) {
        if let Some(n) = CORES.free.lock().expect("no test panics here").as_mut() {
            *n += 1;
        }
        CORES.changed.notify_one();
    }
}

pub fn flags() -> String {
    format!("{} -Werror -DVET_COUNT", std::env::var("VET_CFLAGS").unwrap_or_default())
}

pub fn sanitized() -> bool {
    flags().contains("sanitize")
}

/// An empty folder for one test.
pub fn folder(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}-{name}", env!("CARGO_CRATE_NAME")));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("the folder can be made");
    dir
}

pub fn vet_command(dir: &Path, args: &[&str]) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_vet"));
    // Never the cache of the user.
    c.current_dir(dir).args(args).env("VET_CFLAGS", flags()).env("VET_CACHE", dir.join("cache"));
    c
}

pub fn vet(dir: &Path, args: &[&str]) -> Output {
    let _core = Core::take();
    vet_command(dir, args).output().expect("vet runs")
}

pub fn text(bytes: &[u8]) -> String {
    String::from_utf8(bytes.to_vec()).expect("UTF-8")
}

/// Stdout, stderr and the exit code.
pub type End = (String, String, i32);

pub fn end(o: &Output) -> End {
    (text(&o.stdout), text(&o.stderr), o.status.code().expect("no signal"))
}

/// Runs a command with these bytes as its standard input.
pub fn feed(command: &mut Command, input: &[u8]) -> Output {
    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("it starts");
    let mut pipe = child.stdin.take().expect("a pipe");
    std::thread::scope(|s| {
        // A program that reads nothing closes the pipe.
        s.spawn(move || pipe.write_all(input));
        child.wait_with_output().expect("it ends")
    })
}

/// What `tests/data/terminal.py` tells about a program in a pseudo terminal.
#[derive(Debug)]
pub struct Played {
    /// Below 0 for a signal.
    pub code: i32,
    /// The settings of the terminal are again as before the start.
    pub is_same: bool,
    /// Milliseconds that the program used the processor.
    pub processor: f64,
    /// Milliseconds from the last key to the text that followed.
    pub answer: f64,
    pub output: String,
}

/// Runs the command in a pseudo terminal. The header of the script explains the steps. `None`
/// without Python, and then the output of the tests says so.
pub fn play(steps: &[&str], command: &mut Command) -> Option<Played> {
    static HAS_PYTHON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !HAS_PYTHON.get_or_init(|| Command::new("python3").arg("--version").output().is_ok_and(|o| o.status.success())) {
        let _ = writeln!(std::io::stderr(), "SKIPPED: the terminal is not tested without python3");
        return None;
    }
    let mut python = Command::new("python3");
    python.arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/terminal.py")).args(steps).arg("--").arg(command.get_program()).args(command.get_args());
    python.envs(command.get_envs().filter_map(|(name, value)| Some((name, value?))));
    python.current_dir(command.get_current_dir().unwrap_or(Path::new(".")));
    let (out, err, code) = end(&python.output().expect("python3 runs"));
    assert_eq!((code, &err[..]), (0, ""), "{steps:?}");
    let (head, output) = out.split_once("\noutput\n").expect("the output");
    let word = |name: &str| head.lines().find_map(|l| l.strip_prefix(name)).expect("a line for each").trim().to_string();
    let number = |name: &str| word(name).parse::<f64>().expect("a number");
    Some(Played { code: number("code") as i32, is_same: word("settings") == "same", processor: number("processor"), answer: number("answer"), output: output.to_string() })
}

/// Builds the program. `more` are flags for Clang.
pub fn build(name: &str, code: &str, more: &str) -> PathBuf {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let _core = Core::take();
    let made = vet_command(&dir, &["build", "t.vet", "-o", "t"]).env("VET_CFLAGS", format!("{} {more}", flags())).output().expect("vet runs");
    assert_eq!(end(&made), (String::new(), String::new(), 0), "{code}");
    dir.join("t")
}

pub fn ends(program: &Path, args: &[&str], input: &[u8]) -> End {
    end(&feed(Command::new(program).args(args), input))
}

/// Runs a script in the folder of the program.
pub fn sh(program: &Path, script: &str) -> End {
    end(&Command::new("sh").current_dir(program.parent().expect("a folder")).args(["-c", script]).output().expect("sh runs"))
}

pub fn program(src: &Source) -> Program {
    let ast = parse(src).unwrap_or_else(|r| panic!("does not parse: {r:?}\n{}", src.text));
    check_types(&ast).unwrap_or_else(|r| panic!("does not check: {r:#?}\n{}", src.text))
}

/// Removes the contracts that native code does not have.
pub fn strip(p: &Program) -> Program {
    let mut p = p.clone();
    for f in &mut p.funcs {
        let public = f.is_pub;
        // Each way out by an error ends the old values, so the interpreter needs one here. It
        // is a literal, which costs nothing and has no bug.
        for o in f.olds.iter_mut().filter(|o| !public || f.ensures[o.ensures as usize].debug) {
            p.exprs.push(TExpr { kind: TExprKind::Text(String::new()), ty: TEXT, span: f.span });
            o.expr = p.exprs.len() as ExprId - 1;
        }
        f.requires.retain(|c| public && !c.debug);
        f.ensures.retain(|c| public && !c.debug);
    }
    p
}

pub fn index_of(p: &Program, name: &str) -> u32 {
    p.funcs.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("no function {name}")) as u32
}

/// What the interpreter says: stdout, stderr and the exit code of the native
/// program. `None` if it does not finish, or needs more calls than it allows.
pub fn expected(p: &Program, src: &Source, func: u32, args: Vec<Value>, steps: u64) -> Option<(String, String, i32)> {
    let mut out = String::new();
    let run = call_counted(p, func, args, &Limits { steps, depth: MAX_DEPTH }, &mut out);
    match run.outcome {
        // Only the result of `main` is an exit code.
        Outcome::Done(Value::Int(code, _)) if p.funcs[func as usize].name == "main" => Some((out, run.errors, code as i32)),
        Outcome::Done(_) | Outcome::Failed(..) => Some((out, run.errors, 0)),
        Outcome::Bug(r) if r.code == "R006" => None,
        Outcome::Bug(mut r) => {
            // Ruling P29: a native report has no `created` line.
            r.created = None;
            Some((out, run.errors + &to_text(&r, src), 101))
        }
        Outcome::NotFinished => None,
        Outcome::Skipped => panic!("no input is skipped here"),
    }
}

/// What the interpreter does with the program `start` in the folder. The names of the files
/// are absolute here and lose the folder. `None` for a recursion that is too deep.
pub fn interpreted(dir: &Path, start: &str, args: Vec<Value>) -> Option<End> {
    let path = dir.join(start).to_string_lossy().into_owned();
    let bytes = std::fs::read(&path).expect("readable");
    let (out, err, code) = on_big_stack(|| {
        let (src, ast) = vet::files::load(&path, bytes);
        let ast = ast.unwrap_or_else(|r| panic!("does not parse: {r:#?}"));
        let p = strip(&check_types(&ast).unwrap_or_else(|r| panic!("does not check: {r:#?}")));
        expected(&p, &src, p.main().expect("a `main`") as u32, args, 50_000_000)
    }).expect("a thread")?;
    Some((out, err.replace(&format!("{}/", dir.display()), ""), code))
}

/// Runs `work` for every item, each on its own thread. `Core` limits the builds.
pub fn for_all<T: Sync>(items: &[T], work: impl Fn(&T) + Sync) {
    std::thread::scope(|s| {
        let running: Vec<_> = items.iter().map(|item| s.spawn(|| work(item))).collect();
        for r in running {
            if let Err(panic) = r.join() {
                std::panic::resume_unwind(panic);
            }
        }
    });
}

/// Builds many cases into one program, because each build costs much more than a run.
/// `cases` are functions without parameters and result, and the source has a `main`.
/// Without an argument the program runs the cases with the numbers in `batch`, and
/// prints the number before each. With a number as the argument it runs only that case,
/// for the ones that end with a bug: a bug ends the program. `more` are flags for Clang
/// after the usual ones.
pub fn build_cases(src: &Source, cases: &[String], batch: &[usize], exe: &Path, more: &str) -> Result<(), String> {
    let c = emit_c(&program(src), src);
    let (c, _) = c.rsplit_once("int main(void)").expect("the start of the program");
    let names: Vec<String> = cases.iter().map(|name| format!("v_{name}")).collect();
    let batch: String = batch.iter().map(|i| format!("{i}, ")).collect();
    let c = format!(
        "{c}static void (*const cases[])(void) = {{{}}};\nstatic const int batch[] = {{{batch}-1}};\nstatic int only = -1;\n\
         static void selected(void) {{\n  if (only >= 0) {{\n    cases[only]();\n    return;\n  }}\n  for (int i = 0; batch[i] >= 0; i++) {{\n    \
         vet_print_int(batch[i]);\n    cases[batch[i]]();\n  }}\n}}\n\
         int main(int argc, char **argv) {{\n  if (argc > 1) only = atoi(argv[1]);\n  return vet_start(selected);\n}}\n",
        names.join(", "),
    );
    build_with(&c, exe, &format!("{} {more}", flags()))
}

/// `vet run` with each kind of build.
pub const BUILDS: [&[&str]; 2] = [&["run", "t.vet"], &["run", "--release", "t.vet"]];

/// Runs the program with both kinds of `vet run` and compares it with the interpreter. Returns
/// stdout and stderr.
pub fn assert_same(name: &str, code: &str) -> (String, String) {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let src = Source::new("t.vet", code);
    let want = on_big_stack(|| {
        let p = strip(&program(&src));
        expected(&p, &src, index_of(&p, "main"), vec![], 50_000_000).expect("the program finishes")
    })
    .expect("a thread");
    for args in BUILDS {
        let got = vet(&dir, args);
        let got = (text(&got.stdout), text(&got.stderr), got.status.code().expect("no signal"));
        assert_eq!(got, want, "native code of {args:?} and the interpreter differ for {name}:\n{code}");
    }
    (want.0, want.1)
}

pub fn main_with(body: &str) -> String {
    format!("pub fn main()\n  effects Console\n{{\n{body}\n}}\n")
}

/// The report of a program with one bug, for text that is easier to read than a
/// comparison. Also checks that the interpreter agrees.
pub fn report(name: &str, code: &str) -> String {
    let (_, err) = assert_same(name, code);
    assert!(err.starts_with("error R"), "{name} has no bug: {err}");
    err
}

/// The report with the texts that a user sees: the numbers of lines and not their marks.
pub fn with_lines(mut report: Report, src: &Source) -> Report {
    for text in [Some(&mut report.message), report.fix.as_mut()].into_iter().flatten() {
        *text = lines(text, report.at, src);
    }
    report
}
