// The quick build for daily work: builds only the parts of a program that changed, without
// optimization, and starts the program without writing it to a file.
//
// Called by: `cli.rs` for `vet run` and `vet build --quick`, and tests.
// Depends on: `parts.rs` for the C text of each part, `cache.rs` for the finished parts,
// `load.rs` to start them, `native.rs` for Clang, and the `clang` command in PATH.
//
// Why there is no normal program file: macOS looks for malware in each new file before it
// runs for the first time. That takes 90 ms when the computer is quiet and more than a second when
// it is busy, for a program of any size. The linker and the signature need 20 to 60 ms more.
// So `load.rs` puts the finished parts into the memory of this process. Where it cannot, on
// another system or with a sanitizer, the parts are linked and run as usual.
//
// Constraints:
// - Checks, contracts, reports and exit codes are those of an optimized build. Only the
//   stack is larger, because code without optimization needs more of it.
// - The key of a part has everything that Clang sees or that changes what it does: the
//   version of Vet, Clang with its path, its version and the time of its file, the flags, the
//   variables in `VARIABLES`, and the text. The text of the runtime is a part too. If `clang` is
//   a script, the Clang that it names in `--version` is in the key too. A script that chooses
//   another one in some other way is not noticed.
// - `VET_CFLAGS` works as for `native.rs`.

use crate::cache::{key, Cache};
use crate::lexer::Source;
use crate::load;
use crate::native::{self, run_clang, run_from, TempFolder, NO_CLANG};
use crate::parallel;
use crate::parts::{parts, runtime_part};
use crate::typed::Program;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

const FLAGS: [&str; 8] = [
    "-std=c11",
    // A variable without a value is a normal one, and not one that several parts can define.
    "-fno-common",
    // These three as in `native.rs`, which explains them.
    "-ffp-contract=off",
    "-fno-finite-loops",
    "-fbracket-depth=4096",
    "-Wall",
    "-Werror=return-type",
    "-c",
];

/// Clang reads these. Some of them can even add flags. `native::clang` removes the ones that
/// choose another system.
const VARIABLES: [&str; 10] = [
    "DEVELOPER_DIR", "SDKROOT", "TOOLCHAINS", "MACOSX_DEPLOYMENT_TARGET", "CPATH", "C_INCLUDE_PATH", "COMPILER_PATH", "GCC_EXEC_PREFIX",
    "CCC_OVERRIDE_OPTIONS", "RC_DEBUG_OPTIONS",
];

/// Where `xcode-select` keeps its choice, as a link.
const CHOICE: &str = "/var/db/xcode_select_link";

/// The program that `vet run` starts with `args`. Returns only a message, when that failed.
pub fn run(p: Program, src: &Source, args: &[OsString]) -> String {
    let objects = match objects(&p, src, &Cache::open(), &flags()) {
        Ok(objects) => objects,
        Err(message) => return message,
    };
    // The program gets the memory of the tree.
    drop(p);
    let objects = match load::run(objects, args) {
        Ok(never) => match never {},
        Err(objects) => objects,
    };
    run_from(args, |program, remove| link(&objects, program, remove))
}

/// Writes the program into the file `out`.
pub fn build(p: &Program, src: &Source, out: &Path) -> Result<(), String> {
    link(&objects(p, src, &Cache::open(), &flags())?, out, "")
}

fn flags() -> String {
    std::env::var("VET_CFLAGS").unwrap_or_default()
}

/// The finished parts of the program, from the cache or from Clang.
pub fn objects(p: &Program, src: &Source, cache: &Cache, flags: &str) -> Result<Vec<Vec<u8>>, String> {
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
    let clang = Clang::find(cache)?;
    let parts = parts(p, src, jobs);
    let done = parallel::map(jobs, parts.len() + 1, |i| match parts.get(i) {
        Some(part) => clang.build(cache, &clang.fast, &part.text, if part.has_large { "-O1" } else { "-O0" }, flags),
        // The headers of the system need the normal command.
        None => clang.build(cache, &clang.command, &runtime_part(), "-O2", flags),
    });
    cache.clean();
    done.into_iter().collect()
}

struct Clang {
    /// For the runtime and the linker, which need the headers and libraries of the system.
    command: PathBuf,
    /// For the other parts.
    fast: PathBuf,
    /// Tells two versions apart.
    id: String,
}

impl Clang {
    fn find(cache: &Cache) -> Result<Clang, String> {
        let paths = std::env::var_os("PATH").unwrap_or_default();
        let command = std::env::split_paths(&paths).filter(|p| !p.as_os_str().is_empty()).map(|p| p.join("clang")).find(|p| p.is_file()).ok_or(NO_CLANG)?;
        let mut id = clang_state(&command, Path::new(CHOICE));
        let asked = key(&[b"clang version", id.as_bytes()]);
        let version = match cache.get(&asked) {
            Some(version) => version,
            None => {
                let out = native::clang(&command).arg("--version").output().map_err(|e| format!("cannot start Clang: {e}"))?;
                if out.status.success() {
                    cache.put(&asked, &out.stdout);
                }
                out.stdout
            }
        };
        let version = String::from_utf8_lossy(&version).into_owned();
        let real = version.lines().find_map(|l| l.strip_prefix("InstalledDir: ")).map(|dir| Path::new(dir).join("clang"));
        // An update of Xcode, or of the Clang behind a script with the name `clang`, changes only
        // the real one.
        id += &format!("{:?}\n{version}", real.as_deref().map(state));
        // A file with settings adds flags.
        for settings in version.lines().filter_map(|l| l.strip_prefix("Configuration file: ")) {
            id += &format!("{}\n", state(Path::new(settings)));
        }
        let fast = real.filter(|real| command == Path::new("/usr/bin/clang") && real.is_file()).unwrap_or_else(|| command.clone());
        Ok(Clang { command, fast, id })
    }

    fn build(&self, cache: &Cache, command: &Path, c: &str, level: &str, flags: &str) -> Result<Vec<u8>, String> {
        let key = object_key(env!("CARGO_PKG_VERSION"), &self.id, &format!("{} {level} {flags}", FLAGS.join(" ")), c);
        if let Some(object) = cache.get(&key) {
            return Ok(object);
        }
        let mut clang = native::clang(command);
        clang.args(FLAGS).arg(level).args(flags.split_whitespace()).args(["-x", "c", "-", "-o", "-"]);
        let object = run_clang(clang, c, "Clang could not build a part of the program")?;
        cache.put(&key, &object);
        Ok(object)
    }
}

/// The name of a finished part in the cache: version of Vet, Clang, all flags, C text.
pub fn object_key(version: &str, clang: &str, flags: &str, c: &str) -> String {
    key(&[b"object", version.as_bytes(), clang.as_bytes(), flags.as_bytes(), c.as_bytes()])
}

/// Everything that can choose another Clang or change what it does, without a start of Clang.
/// The `clang` of macOS only starts another one, and `choice` is a link to that.
pub fn clang_state(command: &Path, choice: &Path) -> String {
    let mut out = format!("{}\n{:?}\n", state(command), std::fs::read_link(choice));
    for name in VARIABLES {
        out += &format!("{name}={:?}\n", std::env::var_os(name));
    }
    out
}

/// The path of a program and what changes when it is replaced.
fn state(program: &Path) -> String {
    let data = program.metadata().ok();
    format!("{} {:?} {:?}", program.display(), data.as_ref().map(|d| d.len()), data.and_then(|d| d.modified().ok()))
}

/// Joins the parts into the program `out`. `more` is C code that it gets too.
fn link(objects: &[Vec<u8>], out: &Path, more: &str) -> Result<(), String> {
    let folder = TempFolder::new().map_err(|e| format!("cannot make a temporary folder: {e}"))?;
    let mut clang = native::clang("clang");
    for (i, object) in objects.iter().enumerate() {
        let path = folder.0.join(format!("{i}.o"));
        std::fs::write(&path, object).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
        clang.arg(path);
    }
    clang.args(["-x", "c", "-", "-o"]).arg(out).args(flags().split_whitespace());
    // Only Linux keeps `sqrt` outside the C library.
    if cfg!(target_os = "linux") {
        clang.args(["-lm", "-pthread", "-ldl"]);
    }
    let more = format!("#include <unistd.h>\n{more}");
    run_clang(clang, &more, &format!("Clang could not build {}", out.display())).map(|_| ())
}
