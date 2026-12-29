// Helpers for the tests that run a program in both engines: native code must print,
// return and report exactly what the interpreter does.
//
// Used by: `tests/native.rs` and `tests/lists.rs`.
// Depends on: the `vet` binary, Clang, and the stages of the compiler.
//
// - `assert_same` runs one program in both engines and compares stdout, the bug
//   report on stderr and the exit code.
// - Native code has no contracts on private functions and no `debug` contracts.
//   `strip` removes them for the interpreter too, so both engines do the same.
// - Warnings of Clang are errors here (`-Werror`). `VET_COUNT` makes a program that
//   does not free all its memory exit with 102. The variable `VET_CFLAGS` adds flags,
//   for example `-fsanitize=undefined,address -fno-sanitize-recover=all`.

// Each test file is a crate of its own and uses only some of these.
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::{Condvar, Mutex};

use vet::interp::{call, Limits, Outcome, MAX_DEPTH};
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::to_text;
use vet::stack::on_big_stack;
use vet::typed::Program;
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
    c.current_dir(dir).args(args).env("VET_CFLAGS", flags());
    c
}

pub fn vet(dir: &Path, args: &[&str]) -> Output {
    let _core = Core::take();
    vet_command(dir, args).output().expect("vet runs")
}

pub fn text(bytes: &[u8]) -> String {
    String::from_utf8(bytes.to_vec()).expect("UTF-8")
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
    match call(p, func, args, &Limits { steps, depth: MAX_DEPTH }, &mut out) {
        Outcome::Done(_) | Outcome::Failed(..) => Some((out, String::new(), 0)),
        Outcome::Bug(r) if r.code == "R006" => None,
        Outcome::Bug(mut r) => {
            // Ruling P29: a native report has no `created` line.
            r.created = None;
            Some((out, to_text(&r, src), 101))
        }
        Outcome::NotFinished => None,
        Outcome::Skipped => panic!("no input is skipped here"),
    }
}

/// Runs the program with `vet run` and compares it with the interpreter. Returns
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
    let got = vet(&dir, &["run", "t.vet"]);
    let got = (text(&got.stdout), text(&got.stderr), got.status.code().expect("no signal"));
    assert_eq!(got, want, "native code and the interpreter differ for {name}:\n{code}");
    (got.0, got.1)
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
