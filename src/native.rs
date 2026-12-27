// Native programs: builds C text with Clang, and runs a program once from a
// temporary folder.
//
// Called by: `cli.rs` for `vet build` and `vet run`, and tests.
// Depends on: the `clang` command in `PATH`. The C text comes from `emit_c.rs`.
//
// Constraints:
// - The variable `VET_CFLAGS` adds flags to Clang, separated by spaces. The tests
//   use it for the sanitizers.
// - The C text goes to Clang through a pipe, so no C file is left behind.
// - Messages here are for a person. The command line prints them after `vet: ` and
//   exits with 2, because the program of the user is not at fault.

use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};

const FLAGS: [&str; 9] = [
    "-std=c11",
    "-O3",
    // Twice the normal limit for the code of a loop with a small fixed count that Clang
    // writes out completely. Values are copied when they are passed or returned, and
    // Clang removes the copies of an array only after such a loop is gone. Clang 17
    // stops too early for a loop over an array of structs; newer ones do not.
    "-mllvm",
    "-unroll-threshold=600",
    // One operation on floats at a time, as in the interpreter.
    "-ffp-contract=off",
    // Without it Clang may remove an endless loop.
    "-fno-finite-loops",
    "-Wall",
    "-Werror=return-type",
    // Vet allows 200 levels of blocks, and one level can be several in C. The normal
    // limit is 256.
    "-fbracket-depth=4096",
];

/// Builds the C text into the program `out`.
pub fn build(c: &str, out: &Path) -> Result<(), String> {
    build_with(c, out, &std::env::var("VET_CFLAGS").unwrap_or_default())
}

/// `build` with these extra flags in place of `VET_CFLAGS`.
pub fn build_with(c: &str, out: &Path, flags: &str) -> Result<(), String> {
    let mut clang = Command::new("clang");
    clang.args(FLAGS).args(["-x", "c", "-", "-o"]).arg(out).args(flags.split_whitespace());
    // Only Linux keeps `sqrt` outside the C library.
    if cfg!(target_os = "linux") {
        clang.args(["-lm", "-pthread", "-ldl"]);
    }
    let mut child = clang.stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::piped()).spawn().map_err(|e| match e.kind() {
        ErrorKind::NotFound => {
            "cannot find Clang, which builds the program. Install it and make sure that `clang` is in PATH (on macOS: xcode-select --install)".to_string()
        }
        _ => format!("cannot start Clang: {e}"),
    })?;
    // Clang reads everything before it prints. If it stops early, its message says
    // more than the error of this write.
    let _ = child.stdin.take().expect("a pipe").write_all(c.as_bytes());
    let end = child.wait_with_output().map_err(|e| format!("cannot wait for Clang: {e}"))?;
    if !end.status.success() {
        return Err(format!("Clang could not build {}:\n{}", out.display(), String::from_utf8_lossy(&end.stderr).trim_end()));
    }
    Ok(())
}

/// A folder that is removed when the value goes away.
struct TempFolder(PathBuf);

impl TempFolder {
    fn new() -> std::io::Result<TempFolder> {
        let base = std::env::temp_dir();
        let mut n = 0;
        loop {
            let path = base.join(format!("vet-run-{}-{n}", std::process::id()));
            let mut folder = std::fs::DirBuilder::new();
            // Other users must not be able to replace the program before it starts.
            #[cfg(unix)]
            std::os::unix::fs::DirBuilderExt::mode(&mut folder, 0o700);
            match folder.create(&path) {
                Ok(()) => return Ok(TempFolder(path)),
                // Left by an earlier process with the same number.
                Err(e) if e.kind() == ErrorKind::AlreadyExists && n < 1000 => n += 1,
                Err(e) => return Err(e),
            }
        }
    }
}

impl Drop for TempFolder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Builds the C text, runs the program with the input and output of this process,
/// and returns its exit code.
pub fn run(c: &str) -> Result<i32, String> {
    let folder = TempFolder::new().map_err(|e| format!("cannot make a temporary folder: {e}"))?;
    let program = folder.0.join("program");
    build(c, &program)?;
    let mut child = Command::new(&program).spawn().map_err(|e| format!("cannot start the program: {e}"))?;
    ignore_interrupt();
    let end = child.wait().map_err(|e| format!("cannot wait for the program: {e}"))?;
    Ok(exit_code(end))
}

/// Ctrl-C goes to this process and to the program. The program ends, and this
/// process must live a moment longer to remove the folder. Called after the start of
/// the program, which would inherit it.
fn ignore_interrupt() {
    #[cfg(unix)]
    {
        extern "C" {
            fn signal(number: i32, handler: usize) -> usize;
        }
        const SIGINT: i32 = 2;
        const SIG_IGN: usize = 1;
        // SAFETY: `signal` is in the C library that `std` links, and `SIG_IGN` runs no
        // code of ours.
        unsafe { signal(SIGINT, SIG_IGN) };
    }
}

/// As a shell does it: 128 plus the number of the signal that ended the program.
fn exit_code(end: ExitStatus) -> i32 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&end) {
        return 128 + signal;
    }
    end.code().unwrap_or(1)
}
