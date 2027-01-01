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
// To read and join thousands of parts at each start takes longer than all other work. So a
// program with many parts has an image (`load.rs`), and only the parts that are not in it are read.
// The image is used only through the keys of its parts: it can be old, damaged or of another
// program, and then more parts come from elsewhere.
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
use crate::load::{self, Block, IMAGE_PLACE};
use crate::native::{self, run_clang, run_from, TempFolder, NO_CLANG};
use crate::parallel;
use crate::parts::{parts, runtime_part};
use crate::remember::VERSION;
use crate::typed::Program;
use std::collections::HashSet;
use std::convert::Infallible;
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
    let cache = Cache::open();
    let start = p.files.last().map_or(String::new(), |f| f.name.clone());
    match Builder::new(&cache).and_then(|builder| builder.run(p, src, &start, args)) {
        Ok(never) => match never {},
        Err(message) => message,
    }
}

/// Writes the program into the file `out`.
pub fn build(p: &Program, src: &Source, out: &Path) -> Result<(), String> {
    let cache = Cache::open();
    let builder = Builder::new(&cache)?;
    let parts = builder.wanted(p, src);
    let objects = builder.objects(&parts, |_| false);
    cache.clean();
    link(&objects?.into_iter().flatten().collect::<Vec<_>>(), out, "")
}

/// So many parts can be new before a new image is written, or one of 16. Each of them costs about
/// 0.1 ms in each start, and a new image costs the time to link all.
const MOST_OUTSIDE: usize = 64;

/// So many threads read an image. More of them only wait for the memory.
const READERS: usize = 4;

/// A part that the program needs, with its key.
struct Wanted {
    key: u128,
    text: String,
    level: &'static str,
}

/// Makes finished parts, and remembers them.
struct Builder<'c> {
    cache: &'c Cache,
    clang: Clang,
    /// `VET_CFLAGS`.
    flags: String,
    jobs: usize,
}

impl Builder<'_> {
    fn new(cache: &Cache) -> Result<Builder<'_>, String> {
        let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
        Ok(Builder { cache, clang: Clang::find(cache)?, flags: std::env::var("VET_CFLAGS").unwrap_or_default(), jobs })
    }

    fn run(&self, p: Program, src: &Source, start: &str, args: &[OsString]) -> Result<Infallible, String> {
        let name = self.image_name(start);
        let (image, parts) = std::thread::scope(|scope| {
            let image = scope.spawn(|| Block::read(&self.cache.get_file(&name)?, READERS));
            let parts = self.wanted(&p, src);
            (image.join().ok().flatten(), parts)
        });
        // The program gets the memory of the tree.
        drop(p);
        let in_image: HashSet<u128> = image.iter().flat_map(Block::keys).collect();
        let outside = parts.iter().filter(|part| !in_image.contains(&part.key)).count();
        let is_old = outside > MOST_OUTSIDE.max(parts.len() / 16);
        let objects = self.objects(&parts, |key| !is_old && in_image.contains(&key));
        // Also if Clang failed: others are finished, and count.
        self.cache.clean();
        let objects = objects?;
        let keys: HashSet<u128> = parts.iter().map(|part| part.key).collect();
        let more: Vec<(u128, &[u8])> = parts.iter().zip(&objects).filter_map(|(part, object)| Some((part.key, object.as_deref()?))).collect();
        let blocks = if is_old {
            // The new one needs its address.
            drop(image);
            Block::link(&more, IMAGE_PLACE).map(|block| {
                self.keep_image(&name, &block);
                vec![block]
            })
        } else {
            Block::link(&more, 0).map(|block| image.into_iter().chain([block]).collect())
        };
        self.cache.clean();
        drop(more);
        if let Some(never) = blocks.and_then(|blocks| load::run(blocks, |key| keys.contains(&key), args)) {
            match never {}
        }
        // The linker needs all of them.
        let objects = self.objects(&parts, |_| false)?.into_iter().flatten().collect::<Vec<_>>();
        Err(run_from(args, |program, remove| link(&objects, program, remove)))
    }

    /// The name in the cache of the image for the program that starts with this file.
    fn image_name(&self, start: &str) -> String {
        let path = std::fs::canonicalize(start).unwrap_or_default();
        key(&[b"image", VERSION.as_bytes(), self.clang.id.as_bytes(), self.flags.as_bytes(), path.as_os_str().as_encoded_bytes()])
    }

    fn keep_image(&self, name: &str, block: &Block) {
        let Some((head, tables, memory)) = block.as_image() else { return };
        if self.cache.has_room_for(head.len() + tables.len() + memory.len()) {
            self.cache.put_pieces(name, &[&head, tables, memory]);
        }
    }

    /// All parts of a program. The last one is the runtime.
    fn wanted(&self, p: &Program, src: &Source) -> Vec<Wanted> {
        let parts = parts(p, src, self.jobs);
        parallel::map(self.jobs, parts.len() + 1, |i| match parts.get(i) {
            Some(part) => self.part(part.text.clone(), if part.has_large { "-O1" } else { "-O0" }),
            None => self.part(runtime_part(), "-O2"),
        })
    }

    fn part(&self, text: String, level: &'static str) -> Wanted {
        let key = object_key(env!("CARGO_PKG_VERSION"), &self.clang.id, &format!("{} {level} {}", FLAGS.join(" "), self.flags), &text);
        Wanted { key: u128::from_str_radix(&key, 16).expect("32 digits"), text, level }
    }

    /// The finished parts, from the cache or from Clang, and `None` for one that is somewhere else.
    fn objects(&self, parts: &[Wanted], is_elsewhere: impl Fn(u128) -> bool + Sync) -> Result<Vec<Option<Vec<u8>>>, String> {
        parallel::map(self.jobs, parts.len(), |i| if is_elsewhere(parts[i].key) { Ok(None) } else { self.object(&parts[i]).map(Some) }).into_iter().collect()
    }

    fn object(&self, part: &Wanted) -> Result<Vec<u8>, String> {
        let name = format!("{:032x}", part.key);
        if let Some(object) = self.cache.get(&name) {
            return Ok(object);
        }
        // The headers of the system need the normal command.
        let mut clang = native::clang(if part.level == "-O2" { &self.clang.command } else { &self.clang.fast });
        clang.args(FLAGS).arg(part.level).args(self.flags.split_whitespace()).args(["-x", "c", "-", "-o", "-"]);
        let object = run_clang(clang, &part.text, "Clang could not build a part of the program")?;
        self.cache.put(&name, &object);
        Ok(object)
    }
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
    clang.args(["-x", "c", "-", "-o"]).arg(out).args(std::env::var("VET_CFLAGS").unwrap_or_default().split_whitespace());
    // Only Linux keeps `sqrt` outside the C library.
    if cfg!(target_os = "linux") {
        clang.args(["-lm", "-pthread", "-ldl"]);
    }
    let more = format!("#include <unistd.h>\n{more}");
    run_clang(clang, &more, &format!("Clang could not build {}", out.display())).map(|_| ())
}
