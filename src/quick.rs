// The quick build for daily work: builds only the parts of a program that changed, without
// optimization, and starts the program without writing it to a file.
//
// Called by: `cli.rs` for `vet run` and `vet build --quick`, and tests.
// Depends on: `parts.rs` for the C text of each part, `cache.rs` for the finished parts,
// `skip.rs` to look only at the files that a change reaches, `load.rs` to start the parts,
// `native.rs` for Clang, and the `clang` command in PATH.
//
// `vet run` of several files has two ways. The short one (`run_files`) knows most parts only by their
// keys. If one of them is nowhere any more, or is missing for a new image, the long one
// (`Builder::run`) writes all C text again.
// A program of one file, and `vet build --quick`, always take the long one.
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
use crate::files::{load_from, read_text, Loading};
use crate::lexer::{Source, Span};
use crate::load::{self, Block, IMAGE_PLACE};
use crate::native::{self, run_clang, run_from, TempFolder, NO_CLANG};
use crate::parallel;
use crate::parts::{parts, runtime_part, Part};
use crate::remember::{Store, VERSION};
use crate::report::{to_text, Report};
use crate::skip::{make, Maker};
use crate::typed::Program;
use crate::types::check_types;
use crate::verify::CheckOptions;
use std::cell::{Cell, LazyCell, OnceCell};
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

/// Why a program did not start.
pub(crate) enum Failure {
    /// The program has compile errors.
    Reports(Source, Vec<Report>),
    Message(String),
}

/// The program that `vet run` starts with `args`. Returns only if that failed. `start` is the file
/// that the user named.
pub(crate) fn run(start: Loading, args: &[OsString]) -> Failure {
    let cache = Cache::open();
    let (name, is_alone) = (start.name.clone(), start.is_alone());
    // Without Clang, compile errors come first.
    let builder = Builder::new(&cache);
    let store = builder.as_ref().ok().filter(|_| !is_alone).and_then(|builder| builder.store(&name));
    let start = match (&builder, store) {
        (Ok(builder), Some(store)) => match builder.run_files(start, &store, args) {
            Err(Some(failure)) => return failure,
            Ok(never) => match never {},
            // A finished part was damaged, or somebody removed it after we saw it.
            Err(None) => match std::fs::read(&name) {
                Ok(bytes) => read_text(&name, bytes),
                Err(e) => return Failure::Message(format!("cannot read {name}: {e}")),
            },
        },
        _ => start,
    };
    let (src, ast) = load_from(start);
    let p = match ast.and_then(|ast| check_types(&ast)).and_then(has_main) {
        Ok(p) => p,
        Err(reports) => return Failure::Reports(src, reports),
    };
    match builder.and_then(|builder| builder.run(p, &src, &name, args)) {
        Ok(never) => match never {},
        Err(message) => Failure::Message(message),
    }
}

/// Not a rule of the type checker, because `vet check` also takes files that only
/// have functions for others.
pub(crate) fn has_main(p: Program) -> Result<Program, Vec<Report>> {
    if p.main().is_some() {
        return Ok(p);
    }
    let start = p.files.last().map_or(0, |f| f.start);
    let fix = "add `fn main()`, with `effects Console` if it prints, or use `vet check` for a file without a program".to_string();
    Err(vec![Report::error("C015", "there is no function `main` to run".to_string(), Span { start, end: start }, Some(fix))])
}

/// What `vet run` would start, without Clang, for tests: the names of the parts except the runtime, or
/// the text of the compile errors. Also the files that were complete, or `None` if all were. Each
/// part of the index counts as finished.
pub fn names_of_parts(file: &str, cache: &Cache) -> (Result<Vec<String>, String>, Option<Vec<String>>) {
    let start = read_text(file, std::fs::read(file).expect("the file is there"));
    let store = Store::open(cache, "test of the parts", Path::new(file)).expect("a cache");
    let key_of = |part: &Part| u128::from_str_radix(&key(&[part.text.as_bytes(), &[u8::from(part.has_large)]]), 16).expect("32 digits");
    let answer = make(&options(file, 2), start, &store, &Maker { key: &key_of, has: &|_| true });
    let found = match answer.found {
        Ok(made) => {
            made.index.iter().for_each(|index| store.write(index));
            Ok(made.parts.iter().map(|(key, _)| format!("{key:032x}")).collect())
        }
        Err(reports) => Err(reports.iter().map(|r| to_text(r, &answer.src)).collect()),
    };
    (found, answer.files)
}

fn options(file: &str, jobs: usize) -> CheckOptions {
    CheckOptions { file: file.to_string(), seed: 0, only: None, replay: None, examples_only: false, jobs }
}

/// Writes the program into the file `out`.
pub fn build(p: &Program, src: &Source, out: &Path) -> Result<(), String> {
    let cache = Cache::open();
    let builder = Builder::new(&cache)?;
    let parts = builder.wanted(p, src);
    builder.keep(&src.name, &parts);
    let objects = builder.objects(&parts);
    cache.clean();
    link(&objects.map_err(|message| message.expect("each part has its text"))?, out, "")
}

/// So many parts can be new before a new image is written, or one of 16. Each of them costs about
/// 0.1 ms in each start, and a new image costs the time to link all.
const MOST_OUTSIDE: usize = 64;

/// So many threads read an image. More of them only wait for the memory.
const READERS: usize = 4;

/// A part that the program needs, with its key.
struct Wanted {
    key: u128,
    /// The C text and the level of optimization. `None` if nobody wrote the text now, and then only
    /// the cache or the image can have the part.
    c: Option<(String, &'static str)>,
}

impl Wanted {
    fn new(key: u128, part: Option<Part>) -> Wanted {
        Wanted { key, c: part.map(|part| (level(&part), part.text)).map(|(level, text)| (text, level)) }
    }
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
        self.keep(start, &parts);
        self.start(&name, image, parts, || (), args).map_err(|message| message.expect("each part has its text"))
    }

    /// The same for a program of several files. Only the ones that a change reaches are read. The
    /// error is `None` if a part is missing that the index has.
    fn run_files(&self, start: Loading, store: &Store, args: &[OsString]) -> Result<Infallible, Option<Failure>> {
        let (start_name, name) = (start.name.clone(), self.image_name(&start.name));
        let opts = options(&start_name, self.jobs);
        // The thread has no end that somebody waits for: a compile error comes before it.
        let reading = Cell::new(self.cache.get_file(&name).map(|file| std::thread::spawn(move || Block::read(&file, READERS))));
        let read = || reading.take().and_then(|thread| thread.join().ok().flatten());
        let image = OnceCell::new();
        let in_image = LazyCell::new(|| image.get_or_init(read).iter().flat_map(Block::keys).collect::<HashSet<u128>>());
        let has = |key| in_image.contains(&key) || self.cache.get_file(&name_of(key)).is_some();
        let answer = make(&opts, start, store, &Maker { key: &|part| self.key(&part.text, level(part)), has: &has });
        let made = answer.found.map_err(|reports| Failure::Reports(answer.src, reports))?;
        let image = image.into_inner().unwrap_or_else(read);
        let parts: Vec<Wanted> = made.parts.into_iter().map(|(key, part)| Wanted::new(key, part)).chain([self.runtime()]).collect();
        self.keep(&start_name, &parts);
        let write = || made.index.iter().for_each(|index| store.write(index));
        self.start(&name, image, parts, write, args).map_err(|message| message.map(Failure::Message))
    }

    /// Tells the cache what this program needs, before the first new entry: its parts, its image, its
    /// index and the version of Clang. The entries of the parts stay also if the image has them, for
    /// the next image.
    fn keep(&self, start: &str, parts: &[Wanted]) {
        let image = self.image_name(start);
        let index = self.store(start).map(|store| store.name().to_string());
        self.cache.keep(&image, parts.iter().map(|part| name_of(part.key)).chain(index).chain([image.clone(), self.clang.asked.clone()]).collect());
    }

    /// Starts the program of these parts. `meanwhile` runs while Clang works. The error is `None` if
    /// there is a part that is nowhere and has no text, or that is missing for a new image.
    fn start(&self, name: &str, image: Option<Block>, parts: Vec<Wanted>, meanwhile: impl FnOnce(), args: &[OsString]) -> Result<Infallible, Option<String>> {
        let in_image: HashSet<u128> = image.iter().flat_map(Block::keys).collect();
        let outside = parts.iter().filter(|part| !in_image.contains(&part.key)).count();
        let is_old = outside > MOST_OUTSIDE.max(parts.len() / 16);
        let objects = std::thread::scope(|scope| {
            let objects = scope.spawn(|| {
                let object = |i: usize| if !is_old && in_image.contains(&parts[i].key) { Ok(None) } else { self.object(&parts[i]).map(Some) };
                parallel::map(self.jobs, parts.len(), object).into_iter().collect::<Result<Vec<_>, _>>()
            });
            meanwhile();
            objects.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        });
        // Also if Clang failed: others are finished, and count.
        self.cache.clean();
        let objects = objects?;
        let keys: HashSet<u128> = parts.iter().map(|part| part.key).collect();
        let more: Vec<(u128, &[u8])> = parts.iter().zip(&objects).filter_map(|(part, object)| Some((part.key, object.as_deref()?))).collect();
        let blocks = if is_old {
            // The new one needs its address.
            drop(image);
            Block::link(&more, IMAGE_PLACE).map(|block| {
                if let Some((head, tables, memory)) = block.as_image() {
                    self.cache.put_pieces(name, &[&head, tables, memory]);
                }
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
        let objects = self.objects(&parts)?;
        Err(Some(run_from(args, |program, remove| link(&objects, program, remove))))
    }

    /// Where `make` keeps what it knows about the files of this program.
    fn store(&self, start: &str) -> Option<Store<'_>> {
        Store::open(self.cache, &self.index_version(&runtime_part()), Path::new(start))
    }

    /// Everything that changes the keys of parts and is in no file of the program. `VERSION` does not
    /// change with the runtime, and each part includes a piece of it.
    fn index_version(&self, runtime: &str) -> String {
        key(&[b"run", VERSION.as_bytes(), runtime.as_bytes(), self.clang.id.as_bytes(), self.flags.as_bytes()])
    }

    /// The name in the cache of the image for the program that starts with this file.
    fn image_name(&self, start: &str) -> String {
        let path = std::fs::canonicalize(start).unwrap_or_default();
        key(&[b"image", VERSION.as_bytes(), self.clang.id.as_bytes(), self.flags.as_bytes(), path.as_os_str().as_encoded_bytes()])
    }

    /// All parts of a program. The last one is the runtime.
    fn wanted(&self, p: &Program, src: &Source) -> Vec<Wanted> {
        let parts = parts(p, src, self.jobs);
        let keys = parallel::map(self.jobs, parts.len(), |i| self.key(&parts[i].text, level(&parts[i])));
        parts.into_iter().zip(keys).map(|(part, key)| Wanted::new(key, Some(part))).chain([self.runtime()]).collect()
    }

    fn runtime(&self) -> Wanted {
        let text = runtime_part();
        Wanted { key: self.key(&text, RUNTIME), c: Some((text, RUNTIME)) }
    }

    fn key(&self, text: &str, level: &str) -> u128 {
        let key = object_key(env!("CARGO_PKG_VERSION"), &self.clang.id, &format!("{} {level} {}", FLAGS.join(" "), self.flags), text);
        u128::from_str_radix(&key, 16).expect("32 digits")
    }

    /// The finished parts, from the cache or from Clang. The error is `None` as for `object`.
    fn objects(&self, parts: &[Wanted]) -> Result<Vec<Vec<u8>>, Option<String>> {
        parallel::map(self.jobs, parts.len(), |i| self.object(&parts[i])).into_iter().collect()
    }

    /// The error is `None` if the part is not in the cache and has no text.
    fn object(&self, part: &Wanted) -> Result<Vec<u8>, Option<String>> {
        let name = name_of(part.key);
        if let Some(object) = self.cache.get(&name) {
            return Ok(object);
        }
        let (text, level) = part.c.as_ref().ok_or(None)?;
        // The headers of the system need the normal command.
        let mut clang = native::clang(if *level == RUNTIME { &self.clang.command } else { &self.clang.fast });
        clang.args(FLAGS).arg(level).args(self.flags.split_whitespace()).args(["-x", "c", "-", "-o", "-"]);
        let object = run_clang(clang, text, "Clang could not build a part of the program")?;
        self.cache.put(&name, &object);
        Ok(object)
    }
}

/// How much Clang improves a part. `Part::has_large` explains the second one.
const SMALL: &str = "-O0";
const LARGE: &str = "-O1";
const RUNTIME: &str = "-O2";

fn level(part: &Part) -> &'static str {
    if part.has_large { LARGE } else { SMALL }
}

/// The name of a part in the cache.
fn name_of(key: u128) -> String {
    format!("{key:032x}")
}

struct Clang {
    /// For the runtime and the linker, which need the headers and libraries of the system.
    command: PathBuf,
    /// For the other parts.
    fast: PathBuf,
    /// Tells two versions apart.
    id: String,
    /// The name of its version in the cache.
    asked: String,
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
        Ok(Clang { command, fast, id, asked })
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

#[cfg(test)]
mod tests {
    use super::*;

    /// One `vet` has one runtime and gives one text always the same level, so no program shows that
    /// these two count. The next `vet` can differ in both, with the same folder of finished parts.
    #[test]
    fn a_new_runtime_or_level_finds_nothing_old() {
        let cache = Cache::at(None, 0);
        let clang = Clang { command: PathBuf::new(), fast: PathBuf::new(), id: "clang".to_string(), asked: String::new() };
        let builder = Builder { cache: &cache, clang, flags: String::new(), jobs: 1 };
        let mut keys = [SMALL, LARGE, RUNTIME].map(|level| builder.key("int x;", level)).to_vec();
        keys.sort();
        keys.dedup();
        assert_eq!(keys.len(), 3);
        assert_ne!(builder.index_version("one"), builder.index_version("two"));
    }
}
