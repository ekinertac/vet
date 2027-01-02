// Native programs: builds C text with Clang, and runs a program once from a
// temporary folder. `vet run` becomes the program (`exec`), so a signal or a time
// limit ends the program too.
//
// Called by: `cli.rs` for `vet build` and `vet run --release`, tests, and `quick.rs`, which starts
// Clang and a linked program with the functions here.
// Depends on: the `clang` command in `PATH`. The C text comes from `emit_c.rs`.
//
// Constraints:
// - The variable `VET_CFLAGS` adds flags to Clang, separated by spaces. The tests
//   use it for the sanitizers.
// - The C text goes to Clang through a pipe, so no C file is left behind.
// - Messages here are for a person. The command line prints them after `vet: ` and
//   exits with 2, because the program of the user is not at fault.

use std::ffi::{OsStr, OsString};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const FLAGS: [&str; 11] = [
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
    // A pointer to a number of another size would change the memory beside it. The emitter never
    // makes one, and with a mistake there, no program is better than a wrong one.
    "-Werror=incompatible-pointer-types",
    "-Werror=pointer-sign",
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
    let mut clang = clang("clang");
    clang.args(FLAGS).args(["-x", "c", "-", "-o"]).arg(out).args(flags.split_whitespace());
    // Only Linux keeps `sqrt` outside the C library.
    if cfg!(target_os = "linux") {
        clang.args(["-lm", "-pthread", "-ldl"]);
    }
    run_clang(clang, c, &format!("Clang could not build {}", out.display())).map(|_| ())
}

/// Clang for this computer. A variable such as `IPHONEOS_DEPLOYMENT_TARGET`, which a build of an
/// app sets, would make it write code for another system. The one of macOS only chooses the
/// oldest version.
pub(crate) fn clang(command: impl AsRef<OsStr>) -> Command {
    let mut clang = Command::new(command);
    for (name, _) in std::env::vars_os() {
        if name != "MACOSX_DEPLOYMENT_TARGET" && name.as_encoded_bytes().ends_with(b"_DEPLOYMENT_TARGET") {
            clang.env_remove(name);
        }
    }
    clang
}

/// Starts Clang with this text as its input. Returns what it wrote to stdout. `problem` is the
/// start of the message if Clang refuses the text.
pub(crate) fn run_clang(mut clang: Command, c: &str, problem: &str) -> Result<Vec<u8>, String> {
    let mut child = clang.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| match e.kind() {
        ErrorKind::NotFound => NO_CLANG.to_string(),
        _ => format!("cannot start Clang: {e}"),
    })?;
    // Clang reads everything before it prints. If it stops early, its message says
    // more than the error of this write.
    let _ = child.stdin.take().expect("a pipe").write_all(c.as_bytes());
    let end = child.wait_with_output().map_err(|e| format!("cannot wait for Clang: {e}"))?;
    if !end.status.success() {
        return Err(format!("{problem}:\n{}", String::from_utf8_lossy(&end.stderr).trim_end()));
    }
    Ok(end.stdout)
}

pub(crate) const NO_CLANG: &str = "cannot find Clang, which builds the program. Install it and make sure that `clang` is in PATH (on macOS: xcode-select --install)";

/// A folder that is removed when the value goes away. After a successful `exec` that
/// never happens, and the program removes the folder itself: see `remove_itself`.
pub(crate) struct TempFolder(pub(crate) PathBuf);

impl TempFolder {
    pub(crate) fn new() -> std::io::Result<TempFolder> {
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

/// Builds the C text and replaces this process with the program. Returns only a message, when
/// that failed.
pub fn run(c: &str, args: &[OsString]) -> String {
    run_from(args, |program, remove| build(&format!("{c}{remove}"), program))
}

/// Lets `build` make a program in a temporary folder and replaces this process with it, so
/// nothing can end the one and leave the other running. `build` gets the path and C code that
/// must be in the program. The program gets `args`, and the standard input of this process.
/// Returns only a message, when that failed.
#[cfg(unix)]
pub(crate) fn run_from(args: &[OsString], build: impl FnOnce(&Path, &str) -> Result<(), String>) -> String {
    let folder = match TempFolder::new() {
        Ok(folder) => folder,
        Err(e) => return format!("cannot make a temporary folder: {e}"),
    };
    let program = folder.0.join("program");
    if let Err(message) = build(&program, &remove_itself(&folder.0, &program)) {
        return message;
    }
    // The program can remove only an empty folder. With `-g`, Clang on macOS also
    // writes a folder `program.dSYM`.
    for other in std::fs::read_dir(&folder.0).into_iter().flatten().flatten().map(|entry| entry.path()).filter(|path| *path != program) {
        let _ = if other.is_dir() { std::fs::remove_dir_all(&other) } else { std::fs::remove_file(&other) };
    }
    let error = std::os::unix::process::CommandExt::exec(Command::new(&program).args(args));
    format!("cannot start the program: {error}")
}

/// The C runtime needs POSIX, so there is no program to run elsewhere.
#[cfg(not(unix))]
pub(crate) fn run_from(_: &[OsString], _: impl FnOnce(&Path, &str) -> Result<(), String>) -> String {
    "`vet run` needs macOS or Linux".to_string()
}

/// C code that removes the program and its folder before `main`. The system keeps a
/// running program after its file has lost its name. The paths are in the code, and
/// not in a variable of the environment, so a program from `vet build` never removes
/// anything. Only a kill during the build or the start leaves the folder behind.
#[cfg(unix)]
fn remove_itself(folder: &Path, program: &Path) -> String {
    // Every byte as a number, because a path can hold quotes or a line end. Always
    // three digits, so a digit that follows is not part of the number.
    let text = |path: &Path| std::os::unix::ffi::OsStrExt::as_bytes(path.as_os_str()).iter().map(|b| format!("\\{b:03o}")).collect::<String>();
    format!("\n__attribute__((constructor)) static void vet_remove_itself(void) {{\n  unlink(\"{}\");\n  rmdir(\"{}\");\n}}\n", text(program), text(folder))
}
