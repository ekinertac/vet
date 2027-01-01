// Programs with several files: finds the file that each `use` line names, puts the text of all
// files into one `Source`, and parses them into one tree.
//
// Called by: `cli.rs` and `quick.rs` (`load_from`), `skip.rs` (`Files`: a tree with only a part of
// the files, and `declaration`), `uses.rs`, `parser.rs` and `types.rs` (`Near`, for a fix that names a
// file), `report.rs` and the checker (`File`), and tests (`load`).
// Depends on: `uses.rs` for the lines, `lexer.rs` (`Source`), `parser.rs` (the tree of
// each file), `cache.rs` (`hash`), `parallel.rs`.
// Reports C022: a file in `use` is missing, or files use each other in a circle.
//
// Constraints:
// - A used file stands before each file that uses it, in the order of the `use` lines, and the
//   start file is the last one. Reports are sorted by place, so this is their order too.
//   Everything that one file needs has a smaller number, and nothing about a file depends on
//   who uses it. So `skip.rs` can leave out files that did not change.
// - With a store, the text of a file is read only if its `Stamp` is new or if somebody needs the
//   text. The hash of the text must then be the one that the stamp stands for.
// - A `Span` is two numbers in the text of all files together. Each file has a range, and only
//   `Source` turns a place into a file and a line. A program with one file has the same numbers
//   as before.
// - The name of a file is compared with the exact name on the disk: `use lexer;` for a file
//   `Lexer.vet` would work on a Mac and fail on Linux.
// - Two paths to one file, also through a link, are one file.
// - No recursion: a program can have thousands of files in one chain.

use crate::ast::{Ast, Clause, Item};
use crate::cache::hash;
use crate::lexer::{Source, Span};
use crate::parallel;
use crate::parser::{add_tokens, parse_file, read_tokens};
use crate::report::Report;
use crate::types::similar;
use crate::uses::{header, last_part, Line};
use std::collections::{HashMap, HashSet};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicI64, Ordering};
use std::time::SystemTime;

/// A file of the program, for the stages behind the parser.
#[derive(Clone, Debug)]
pub struct File {
    /// The path from the place where the command runs.
    pub name: String,
    /// Where its text begins in the text of the program.
    pub start: u32,
    pub near: Near,
    pub uses: Vec<Use>,
}

impl File {
    /// The path without `.vet`, as the command line takes it before the name of a function.
    pub fn path(&self) -> &str {
        self.name.strip_suffix(".vet").unwrap_or(&self.name)
    }
}

#[derive(Clone, Debug)]
pub struct Use {
    /// The name before the `.`: `words` in `words.split(..)`.
    pub prefix: String,
    pub path: String,
    pub span: Span,
    /// An index into the files. `None` after a mistake, or when nobody looked for it.
    pub file: Option<u32>,
    /// Whether a name such as `words.split` stands somewhere in the file. The parser sets it.
    pub is_used: bool,
}

/// What stands next to a file, for a fix that names another one. It reads the disk only when
/// it is asked, and that happens only for a report.
#[derive(Clone, Debug)]
pub struct Near(Option<PathBuf>);

impl Near {
    /// For a text without a folder.
    pub fn nowhere() -> Near {
        Near(None)
    }

    pub fn is_known(&self) -> bool {
        self.0.is_some()
    }

    /// Whether the file `path.vet` exists with exactly these letters, also if they are capital
    /// letters, which no `use` can have.
    pub fn has(&self, path: &str) -> bool {
        self.0.as_deref().is_some_and(|dir| Folders::default().has(dir, path))
    }
}

/// The names in the folders that were read.
#[derive(Default)]
struct Folders {
    known: HashMap<PathBuf, HashSet<OsString>>,
}

impl Folders {
    fn names(&mut self, dir: &Path) -> &HashSet<OsString> {
        if !self.known.contains_key(dir) {
            let place = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
            let names = std::fs::read_dir(place).map(|all| all.flatten().map(|entry| entry.file_name()).collect()).unwrap_or_default();
            self.known.insert(dir.to_path_buf(), names);
        }
        &self.known[dir]
    }

    /// Whether the file of `use path;` in the folder `dir` exists with exactly this name.
    fn has(&mut self, dir: &Path, path: &str) -> bool {
        self.has_name(dir, path) && dir.join(format!("{path}.vet")).is_file()
    }

    /// The same, but it can also be a folder or a link to nothing.
    fn has_name(&mut self, dir: &Path, path: &str) -> bool {
        let mut dir = dir.to_path_buf();
        let mut parts = path.split('/').peekable();
        while let Some(part) = parts.next() {
            let is_last = parts.peek().is_none();
            let name = if is_last { format!("{part}.vet") } else { part.to_string() };
            if part != ".." && !self.names(&dir).contains(&OsString::from(&name)) {
                return false;
            }
            dir.push(name);
        }
        true
    }
}

/// What the system says about a file. Nobody can set `changed`, so a file with an equal stamp has
/// an equal text, if the stamp was old enough when somebody read it (`settled`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Stamp {
    pub(crate) id: (u64, u64),
    pub(crate) size: u64,
    /// In nanoseconds.
    pub(crate) modified: i64,
    pub(crate) changed: i64,
}

/// How old the last change of a file must be when it is read, in milliseconds. Some disks count
/// time in steps of 2 seconds, and a change in the same step gives an equal stamp. Only tests
/// change it.
#[doc(hidden)]
pub static SETTLED: AtomicI64 = AtomicI64::new(2_000);

/// What an earlier check knows about a text that it read.
#[derive(Clone)]
pub(crate) struct Known {
    /// The text up to the end of the last `use` line.
    pub(crate) head: String,
    pub(crate) hash: u128,
}

/// A file of the program.
pub(crate) struct Loading {
    pub(crate) name: String,
    dir: PathBuf,
    /// `None` if only `known` was asked. Then `fetch` reads it.
    pub(crate) text: Option<String>,
    lines: Vec<Line>,
    /// The file of each line, as an index into `Files::all`.
    pub(crate) found: Vec<Option<usize>>,
    state: State,
    /// Why there is no text: not UTF-8.
    broken: Option<Report>,
    /// The hash of the text, and the stamp if it is enough to know the text again. Only for a check
    /// with a store.
    pub(crate) hash: u128,
    pub(crate) stamp: Option<Stamp>,
}

impl Loading {
    /// The path without `.vet`, as `File::path`.
    pub(crate) fn path(&self) -> &str {
        self.name.strip_suffix(".vet").unwrap_or(&self.name)
    }

    /// The name that each `use` line gives to its file.
    pub(crate) fn prefixes(&self) -> impl Iterator<Item = &str> {
        self.lines.iter().map(Line::prefix)
    }

    /// Everything that `header` reads.
    pub(crate) fn head(&self) -> Option<&str> {
        self.text.as_ref().map(|text| &text[..self.lines.last().map_or(0, |l| l.end)])
    }
}

/// The text that is worth one more thread for its tokens: about 1 ms of work.
const BYTES_FOR_A_THREAD: usize = 100_000;

/// How much of a file goes into the tree.
#[derive(PartialEq)]
pub(crate) enum Want {
    /// Its name and its `use` lines.
    Names,
    /// Also its text and its declarations. A function without type parameters is a stub, if
    /// `short` of its name is not here. Nothing has examples.
    Declarations(HashSet<u32>),
    All,
}

/// 32 bits of a name. Two names can have the same, so it only helps to choose what to do first.
pub(crate) fn short(name: &str) -> u32 {
    name.bytes().fold(0x811c_9dc5, |h, b| (h ^ u32::from(b)).wrapping_mul(0x0100_0193))
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    New,
    /// One of the files that lead to the file that is loaded now.
    Open,
    Done,
}

/// A `use` line without a file. It becomes a report when the place of each file is known.
struct Mistake {
    file: usize,
    line: usize,
    kind: Kind,
}

enum Kind {
    Missing { fix: String },
    Unreadable(String),
    /// The files and lines from the used file back to it.
    Circle(Vec<(usize, usize)>),
}

/// The files of a program, found through their `use` lines.
pub(crate) struct Files<'a> {
    /// In the order of the program when `follow` has ended.
    pub(crate) all: Vec<Loading>,
    /// By path, so that a second `use` of a file asks the disk nothing.
    by_name: HashMap<String, usize>,
    /// By what the disk calls the file, so that a link is no second file.
    by_id: HashMap<FileId, usize>,
    folders: Folders,
    /// The folders and the numbers of `..` behind which a path without the `..` is right.
    short_paths: HashSet<(PathBuf, usize)>,
    /// In the order in which they are finished.
    order: Vec<usize>,
    mistakes: Vec<Mistake>,
    /// Finds a text by its stamp. `None` without a store.
    known: Option<&'a dyn Fn(&Stamp) -> Option<Known>>,
}

#[cfg(unix)]
type FileId = (u64, u64);
#[cfg(not(unix))]
type FileId = PathBuf;

/// What is at a path. The system is asked only once, because that is most of the time for a program
/// with thousands of files.
struct Found {
    id: FileId,
    is_file: bool,
    stamp: Option<Stamp>,
}

#[cfg(unix)]
fn look(path: &Path) -> Option<Found> {
    use std::os::unix::fs::MetadataExt;
    let m = std::fs::metadata(path).ok()?;
    let time = |seconds: i64, more: i64| seconds.saturating_mul(1_000_000_000).saturating_add(more);
    let id = (m.dev(), m.ino());
    Some(Found { id, is_file: m.is_file(), stamp: Some(Stamp { id, size: m.len(), modified: time(m.mtime(), m.mtime_nsec()), changed: time(m.ctime(), m.ctime_nsec()) }) })
}

/// Elsewhere every text is read, because nothing here is surely new after a change.
#[cfg(not(unix))]
fn look(path: &Path) -> Option<Found> {
    let id = std::fs::canonicalize(path).ok()?;
    Some(Found { is_file: id.is_file(), id, stamp: None })
}

fn file_id(path: &Path) -> Option<FileId> {
    look(path).map(|found| found.id)
}

/// Whether the file could not change any more with the same stamp, if it is read from now on.
fn settled(stamp: &Stamp) -> bool {
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |t| t.as_nanos() as i64);
    // A time in the future is never old enough.
    stamp.changed.max(stamp.modified).saturating_add(SETTLED.load(Ordering::Relaxed) * 1_000_000) <= now
}

/// The start file `name` with this text, and every file that it needs. The `Source` has the
/// text of all of them, also after a mistake.
pub fn load(name: &str, bytes: Vec<u8>) -> (Source, Result<Ast, Vec<Report>>) {
    load_from(read_text(name, bytes))
}

pub(crate) fn load_from(start: Loading) -> (Source, Result<Ast, Vec<Report>>) {
    if start.is_alone() {
        return start.parse_alone();
    }
    Files::follow(start, None).parse(&|_| &Want::All, 1)
}

/// The file `name` with these bytes as its text.
pub(crate) fn read_text(name: &str, bytes: Vec<u8>) -> Loading {
    let (text, broken) = match Source::from_bytes(name, bytes) {
        Ok(src) => (src.text, None),
        Err(report) => (String::new(), Some(report)),
    };
    let lines = header(&text);
    loading(name, Some(text), lines, broken)
}

fn loading(name: &str, text: Option<String>, lines: Vec<Line>, broken: Option<Report>) -> Loading {
    let dir = Path::new(name).parent().unwrap_or(Path::new("")).to_path_buf();
    let found = vec![None; lines.len()];
    Loading { name: name.to_string(), dir, text, lines, found, state: State::New, broken, hash: 0, stamp: None }
}

fn hash_of(text: &str) -> u128 {
    hash(&[b"text", text.as_bytes()])
}

impl Loading {
    /// Whether the program is only this file, as most are.
    pub(crate) fn is_alone(&self) -> bool {
        self.broken.is_none() && self.lines.is_empty()
    }

    /// Such a program needs no search and no second copy of the text.
    fn parse_alone(self) -> (Source, Result<Ast, Vec<Report>>) {
        let src = Source::new(&self.name, self.text.as_deref().unwrap_or(""));
        let mut ast = Ast { text: src.text.clone(), ..Ast::default() };
        ast.files.push(File { name: self.name, start: 0, near: Near(Some(self.dir)), uses: vec![] });
        let reports = parse_file(&mut ast, &src);
        (src, if reports.is_empty() { Ok(ast) } else { Err(reports) })
    }
}

impl<'a> Files<'a> {
    /// The start file and every file that it needs.
    pub(crate) fn follow(mut start: Loading, known: Option<&'a dyn Fn(&Stamp) -> Option<Known>>) -> Files<'a> {
        if known.is_some() {
            start.hash = hash_of(start.text.as_deref().unwrap_or(""));
        }
        let name = start.name.clone();
        let mut files = Files { all: vec![start], by_name: HashMap::from([(name.clone(), 0)]), by_id: HashMap::new(), folders: Folders::default(), short_paths: HashSet::new(), order: vec![], mistakes: vec![], known };
        files.by_id.extend(file_id(Path::new(&name)).map(|id| (id, 0)));
        files.search();
        files.sort();
        files
    }

    /// The same search with every text read again, except that of the start file.
    pub(crate) fn again(mut self) -> Files<'a> {
        fn nothing(_: &Stamp) -> Option<Known> {
            None
        }
        let start = self.all.pop().expect("the start file");
        let found = vec![None; start.lines.len()];
        Files::follow(Loading { found, state: State::New, ..start }, Some(&nothing))
    }

    /// Puts the files into the order of the program.
    fn sort(&mut self) {
        let mut numbers = vec![0; self.all.len()];
        for (number, file) in self.order.iter().enumerate() {
            numbers[*file] = number;
        }
        let mut all: Vec<Option<Loading>> = std::mem::take(&mut self.all).into_iter().map(Some).collect();
        self.all = self.order.iter().map(|file| all[*file].take().expect("each file is finished once")).collect();
        self.all.iter_mut().flat_map(|f| &mut f.found).flatten().for_each(|file| *file = numbers[*file]);
        for mistake in &mut self.mistakes {
            mistake.file = numbers[mistake.file];
            if let Kind::Circle(circle) = &mut mistake.kind {
                circle.iter_mut().for_each(|(file, _)| *file = numbers[*file]);
            }
        }
    }

    /// The files whose text a report about a `use` line shows. Empty if all lines are right.
    pub(crate) fn with_mistakes(&self) -> HashSet<usize> {
        let circles = self.mistakes.iter().filter_map(|m| if let Kind::Circle(circle) = &m.kind { Some(circle) } else { None });
        self.mistakes.iter().map(|m| m.file).chain(circles.flatten().map(|(file, _)| *file)).collect()
    }

    /// Reads the text of a file, if it is not here. `false` if it is not the known one any more.
    pub(crate) fn fetch(&mut self, file: usize) -> bool {
        let f = &mut self.all[file];
        if f.text.is_some() {
            return true;
        }
        let text = std::fs::read(&f.name).ok().and_then(|bytes| Source::from_bytes(&f.name, bytes).ok());
        f.text = text.map(|src| src.text).filter(|text| hash_of(text) == f.hash);
        f.text.is_some()
    }

    /// Goes through the `use` lines, always down first.
    fn search(&mut self) {
        // A file and its next line.
        let mut open = vec![(0, 0)];
        self.all[0].state = State::Open;
        while let Some((file, line)) = open.last_mut() {
            let (file, at) = (*file, *line);
            *line += 1;
            if at == self.all[file].lines.len() {
                self.all[file].state = State::Done;
                self.order.push(file);
                open.pop();
                continue;
            }
            let used = match self.find(file, at) {
                Ok(used) => used,
                Err(kind) => {
                    self.mistakes.push(Mistake { file, line: at, kind });
                    continue;
                }
            };
            match self.all[used].state {
                State::New => {
                    self.all[used].state = State::Open;
                    open.push((used, 0));
                }
                State::Open => {
                    let from = open.iter().position(|(f, _)| *f == used).expect("an open file is on the way");
                    let circle = open[from..].iter().map(|(f, next)| (*f, next - 1)).collect();
                    self.mistakes.push(Mistake { file, line: at, kind: Kind::Circle(circle) });
                    continue;
                }
                State::Done => {}
            }
            self.all[file].found[at] = Some(used);
        }
    }

    /// The file of a `use` line, which is read if it is new.
    fn find(&mut self, file: usize, line: usize) -> Result<usize, Kind> {
        let from = &self.all[file];
        let path = &from.lines[line].path;
        let name = shown_path(&from.dir, path, &mut self.short_paths);
        if let Some(known) = self.by_name.get(&name) {
            return Ok(*known);
        }
        // Before the text is read: a change in between gives another stamp the next time.
        let there = Some(&from.dir).filter(|dir| self.folders.has_name(dir, path)).and_then(|_| look(Path::new(&name)));
        let Some(Found { id, stamp, .. }) = there.filter(|there| there.is_file) else {
            return Err(Kind::Missing { fix: self.fix_for_missing(file, line) });
        };
        let found = match self.by_id.get(&id) {
            Some(known) => *known,
            None => {
                let new = self.text_of(&name, stamp).map_err(|e| Kind::Unreadable(format!("cannot read {name}: {e}")))?;
                self.all.push(new);
                self.all.len() - 1
            }
        };
        self.by_name.insert(name, found);
        self.by_id.insert(id, found);
        Ok(found)
    }

    /// The text of a file, or what an earlier check knows about it.
    fn text_of(&self, name: &str, stamp: Option<Stamp>) -> std::io::Result<Loading> {
        let Some(known) = self.known else { return Ok(read_text(name, std::fs::read(name)?)) };
        if let Some(Known { head, hash }) = stamp.as_ref().and_then(known) {
            return Ok(Loading { hash, stamp, ..loading(name, None, header(&head), None) });
        }
        let stamp = stamp.filter(settled);
        let new = read_text(name, std::fs::read(name)?);
        Ok(Loading { hash: hash_of(new.text.as_deref().unwrap_or("")), stamp, ..new })
    }

    /// The name in the folder that is `wanted` with some capital letters.
    fn other_letters(&mut self, dir: &Path, wanted: &str) -> Option<String> {
        self.folders.names(dir).iter().filter_map(|n| n.to_str()).filter(|n| *n != wanted && n.to_lowercase() == wanted).min().map(str::to_string)
    }

    fn fix_for_missing(&mut self, file: usize, line: usize) -> String {
        let path = &self.all[file].lines[line].path.clone()[..];
        let (folder, last) = path.rsplit_once('/').map_or(("", path), |(folder, last)| (folder, last));
        // The first part that is there with other letters, or that is something else.
        let mut dir = self.all[file].dir.clone();
        for part in folder.split('/').filter(|part| !part.is_empty()) {
            if part != ".." && !self.folders.names(&dir).contains(OsStr::new(part)) {
                if let Some(name) = self.other_letters(&dir, part) {
                    return format!("rename the folder `{name}` to `{part}`");
                }
                break;
            }
            dir.push(part);
        }
        let dir = self.all[file].dir.join(folder);
        let wanted = format!("{last}.vet");
        if self.folders.names(&dir).contains(OsStr::new(&wanted)) {
            let place = dir.join(&wanted);
            return if place.is_dir() {
                format!("write a file `{wanted}`: this name is a folder now")
            } else {
                format!("correct the link `{wanted}`: it leads to no file")
            };
        }
        if let Some(name) = self.other_letters(&dir, &wanted) {
            return format!("rename the file `{name}` to `{wanted}`");
        }
        // `use app/lexer;` in a file that is in `app` itself.
        let own = last_part(self.all[file].name.trim_end_matches(".vet")).to_string();
        let from = self.all[file].dir.clone();
        let mut rest = path;
        while let Some((_, shorter)) = rest.split_once('/').filter(|(first, _)| *first != "..") {
            rest = shorter;
            if rest != own && self.folders.has(&from, rest) {
                let line = &self.all[file].lines[line];
                let alias = line.alias.as_ref().map_or(String::new(), |alias| format!(" as {alias}"));
                return format!("write `use {rest}{alias};`: the path begins at the folder of this file");
            }
        }
        let mut names: Vec<String> = self.folders.names(&dir).iter().filter_map(|n| Some(n.to_str()?.strip_suffix(".vet")?.to_string())).collect();
        // The order of a folder depends on the disk.
        names.sort();
        let with_folder = |name: &String| if folder.is_empty() { name.clone() } else { format!("{folder}/{name}") };
        let names: Vec<String> = names.iter().filter(|n| **n != own || !folder.is_empty()).map(with_folder).collect();
        similar(path, names.iter().map(String::as_str)).unwrap_or_else(|| "write this file, or correct the path: it begins at the folder of the file with the `use` line".to_string())
    }

    /// Gives each file its place, and parses the files in this order, each one as far as `want`
    /// says. More than the names needs the text, see `fetch`. At most `jobs` threads read the tokens.
    pub(crate) fn parse<'w>(&self, want: &(dyn Fn(usize) -> &'w Want + Sync), jobs: usize) -> (Source, Result<Ast, Vec<Report>>) {
        let mut src = Source::empty(&self.all.last().expect("the start file").name);
        let (mut parts, mut starts) = (vec![], vec![]);
        for (i, file) in self.all.iter().enumerate() {
            let text = if let Want::Names = want(i) { "" } else { file.text.as_deref().expect("`fetch` has read it") };
            let part = Source::new(&file.name, text);
            starts.push(src.add(&part));
            parts.push(part);
        }
        let all_uses: Vec<Vec<Use>> = self.all.iter().zip(&starts).map(|(f, start)| uses_of(&f.lines, *start)).collect();
        let with_text: Vec<usize> = (0..parts.len()).filter(|i| self.all[*i].broken.is_none() && !matches!(want(*i), Want::Names)).collect();
        // A thread costs more than a short text.
        let jobs = jobs.min(src.text.len() / BYTES_FOR_A_THREAD + 1);
        let mut tokens = parallel::map(jobs, with_text.len(), |n| read_tokens(&parts[with_text[n]], &all_uses[with_text[n]], starts[with_text[n]])).into_iter();
        let mut reports = vec![];
        let mut ast = Ast { text: src.text.clone(), ..Ast::default() };
        for (i, (f, mut uses)) in self.all.iter().zip(all_uses).enumerate() {
            let start = starts[i];
            reports.extend(self.mistakes.iter().filter(|m| m.file == i).map(|m| self.report(m, &starts, &src)));
            for (line, found) in uses.iter_mut().zip(&f.found) {
                line.file = found.map(|f| f as u32);
                if let Want::Names = want(i) {
                    // Nothing stands here, and the file was right when its text was read.
                    (line.span, line.is_used) = (Span { start, end: start }, true);
                }
            }
            ast.files.push(File { name: f.name.clone(), start, near: Near(Some(f.dir.clone())), uses });
            let first = ast.items.len();
            let mut tokens = || tokens.next().expect("one for each text");
            match (&f.broken, want(i)) {
                (Some(report), _) => reports.push(Report { at: Span { start, end: start }, ..report.clone() }),
                (None, Want::Names) => {}
                (None, Want::All) => reports.extend(add_tokens(&mut ast, tokens(), None)),
                (None, Want::Declarations(bodies)) => {
                    reports.extend(add_tokens(&mut ast, tokens(), Some(&|name| bodies.contains(&short(name)))));
                    let Ast { items, stubs, .. } = &mut ast;
                    items[first..].iter_mut().for_each(|item| to_declaration(item, bodies, stubs));
                }
            }
        }
        (src, if reports.is_empty() { Ok(ast) } else { Err(reports) })
    }

    fn report(&self, mistake: &Mistake, starts: &[u32], src: &Source) -> Report {
        let line = &self.all[mistake.file].lines[mistake.line];
        let at = span_of(line, starts[mistake.file]);
        let (message, fix) = match &mistake.kind {
            Kind::Missing { fix } => (format!("there is no file `{}.vet`", line.path), fix.clone()),
            Kind::Unreadable(why) => (why.clone(), "correct the path, or make the file readable".to_string()),
            Kind::Circle(circle) if circle.len() == 1 => ("a file cannot use itself".to_string(), "remove this line, and write the names of this file without a prefix".to_string()),
            Kind::Circle(circle) => {
                // Of a long circle only the start and the end.
                let is_shown = |i: usize| circle.len() <= 8 || i < 3 || i + 3 >= circle.len();
                let mut steps: Vec<String> = circle.iter().enumerate().filter(|(i, _)| is_shown(*i)).map(|(i, (file, line))| {
                    let next = circle[(i + 1) % circle.len()].0;
                    let at = starts[*file] + self.all[*file].lines[*line].start as u32;
                    // No `line_mark`, because nobody remembers this report and each step names its file.
                    format!("{} line {} uses {}", self.all[*file].name, src.line_col(at).0, self.all[next].name)
                }).collect();
                if steps.len() < circle.len() {
                    steps.insert(3, format!("{} more", circle.len() - steps.len()));
                }
                let fix = "move what both need into a third file, or put both into one file".to_string();
                (format!("files use each other in a circle: {}", steps.join(", ")), fix)
            }
        };
        Report::error("C022", message, at, Some(fix))
    }
}

/// The text of a declaration that another file can depend on when it is checked. A call checks the
/// body of a function with type parameters again, so there it is all of the text. The examples are
/// the last clauses (C014).
pub(crate) fn declaration<'t>(ast: &'t Ast, item: &Item) -> &'t str {
    let (start, mut end) = (item.span().start, item.span().end);
    if let Item::Fn(f) = item {
        if f.type_params.is_empty() {
            end = f.clauses.iter().find(|c| matches!(c, Clause::Example { .. })).map_or(f.body.span.start, |c| c.span().start);
        }
    }
    &ast.text[start as usize..end as usize]
}

/// Leaves only the `declaration` in the tree. Nobody runs the examples of this file, so a function
/// with type parameters has none here either.
fn to_declaration(item: &mut Item, bodies: &HashSet<u32>, stubs: &mut HashSet<u32>) {
    let Item::Fn(f) = item else { return };
    f.clauses.retain(|c| !matches!(c, Clause::Example { .. }));
    if f.type_params.is_empty() && !bodies.contains(&short(&f.name.name)) {
        // `add_tokens` has left out the body.
        stubs.insert(f.name.span.start);
    }
}

fn span_of(line: &Line, start: u32) -> Span {
    Span { start: start + line.start as u32, end: start + line.end as u32 }
}

/// The `use` lines of a file that begins at `start`, still without their files.
fn uses_of(lines: &[Line], start: u32) -> Vec<Use> {
    let of = |line: &Line| Use { prefix: line.prefix().to_string(), path: line.path.clone(), span: span_of(line, start), file: None, is_used: false };
    lines.iter().map(of).collect()
}

/// A file that nobody loads: only its own text counts. `parse` uses it for `vet fmt` and tests.
pub fn alone(src: &Source) -> File {
    File { name: src.name.clone(), start: 0, near: Near::nowhere(), uses: uses_of(&header(&src.text), 0) }
}

/// The path of the file that `use path;` in the folder `dir` names, for reports and for the
/// command line. `compiler/../common/ids` becomes `common/ids`, if both are the same file.
/// `known` has the folders where that is so for each file, because nearly each file of a large
/// program has such a line.
fn shown_path(dir: &Path, path: &str, known: &mut HashSet<(PathBuf, usize)>) -> String {
    let raw = dir.join(format!("{path}.vet"));
    if !path.starts_with("..") {
        return raw.to_string_lossy().into_owned();
    }
    let mut short = dir.to_path_buf();
    let (mut rest, mut count) = (path, 0);
    while let Some(more) = rest.strip_prefix("../") {
        // Nothing is known above `..` and above the folder of the command.
        if !short.file_name().is_some_and(|name| name != "..") || !short.pop() {
            short.push("..");
        }
        (rest, count) = (more, count + 1);
    }
    let folder = (dir.to_path_buf(), count);
    let is_known = known.contains(&folder) || {
        let id = |folder: &Path| file_id(if folder.as_os_str().is_empty() { Path::new(".") } else { folder });
        id(&short).is_some_and(|short| Some(short) == id(&dir.join("../".repeat(count)))) && known.insert(folder)
    };
    let short = short.join(format!("{rest}.vet"));
    if is_known {
        return short.to_string_lossy().into_owned();
    }
    // Behind a link to a folder, `..` leads somewhere else.
    let path = if file_id(&short).is_some_and(|id| Some(id) == file_id(&raw)) { short } else { raw };
    path.to_string_lossy().into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `tests/store_files.rs` makes `SETTLED` zero, so it sees nothing of this.
    #[cfg(unix)]
    #[test]
    fn a_stamp_is_only_enough_some_time_after_the_last_change() {
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).expect("after 1970").as_nanos() as i64;
        let ago = |modified: i64, changed: i64| Stamp { id: (1, 2), size: 3, modified: now - modified * 1_000_000, changed: now - changed * 1_000_000 };
        assert!(settled(&ago(60_000, 60_000)));
        for (modified, changed) in [(0, 0), (1_500, 60_000), (60_000, 1_500), (-3_600_000, 60_000), (60_000, -3_600_000)] {
            assert!(!settled(&ago(modified, changed)), "{modified} {changed}");
        }
    }

    /// The `use` lines come from the head alone when the text is not read.
    #[test]
    fn the_head_of_a_text_has_the_same_lines() {
        for text in ["", "fn f() { }\n", "// use a;\nuse b;\n", "use a; // one\nuse b/c as d;\n\n// use e;\nfn f() { }\nuse g;\n", "use a;\nuse b\n;use c;", "\n\n  use a;use b;"] {
            let file = read_text("t.vet", text.into());
            let head = file.head().expect("it has a text");
            let lines = |text: &str| header(text).iter().map(|l| (l.start, l.end, l.path.clone(), l.prefix().to_string())).collect::<Vec<_>>();
            assert_eq!(lines(head), lines(text), "{text:?}");
        }
    }

    /// The text changes after the search asked for its stamp, and before something needs it.
    #[cfg(unix)]
    #[test]
    fn a_text_that_is_not_the_known_one_is_found_again() {
        let dir = std::env::temp_dir().join(format!("vet-files-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("writable");
        for (name, text) in [("a.vet", "pub fn a() { }\n"), ("b.vet", "use a;\n")] {
            std::fs::write(dir.join(name), text).expect("writable");
        }
        let name = dir.join("main.vet").display().to_string();
        std::fs::write(&name, "use b;\n").expect("writable");
        let old = |_: &Stamp| Some(Known { head: String::new(), hash: hash_of("pub fn old() { }\n") });
        let start = || read_text(&name, "use b;\n".into());
        let mut files = Files::follow(start(), Some(&old));
        // The old text of `b.vet` has no `use` line, so `a.vet` is not there yet.
        assert_eq!(files.all.len(), 2);
        // Without a known text, the file is read now. It is so new that it can change once more with
        // the same stamp, so an index must not get that one.
        let new = Files::follow(start(), Some(&|_| None));
        assert!(new.all.len() == 3 && new.all[..2].iter().all(|f| f.text.is_some() && f.stamp.is_none()));
        assert!(!files.fetch(0) && files.fetch(1));
        let files = files.again();
        let texts: Vec<_> = files.all.iter().map(|f| f.text.as_deref().expect("it was read")).collect();
        assert_eq!(texts, ["pub fn a() { }\n", "use a;\n", "use b;\n"]);
        let right = |_: &Stamp| Some(Known { head: String::new(), hash: hash_of("use a;\n") });
        assert!(Files::follow(start(), Some(&right)).fetch(0));
        std::fs::remove_dir_all(&dir).expect("it is there");
    }
}
