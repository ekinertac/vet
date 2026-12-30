// Programs with several files: finds the file that each `use` line names, puts the text of all
// files into one `Source`, and parses them into one tree.
//
// Called by: `cli.rs` (`load`), `uses.rs`, `parser.rs` and `types.rs` (`Near`, for a fix that
// names a file), `report.rs` and the checker (`File`), and tests.
// Depends on: `uses.rs` for the lines, `lexer.rs` (`Source`), `parser.rs` (`parse_file`).
// Reports C022: a file in `use` is missing, or files use each other in a circle.
//
// Constraints:
// - A used file stands before each file that uses it, in the order of the `use` lines, and the
//   start file is the last one. Reports are sorted by place, so this is their order too.
//   Everything that one file needs has a smaller number, and nothing about a file depends on
//   who uses it. A later version can so skip the files that did not change.
// - A `Span` is two numbers in the text of all files together. Each file has a range, and only
//   `Source` turns a place into a file and a line. A program with one file has the same numbers
//   as before.
// - The name of a file is compared with the exact name on the disk: `use lexer;` for a file
//   `Lexer.vet` would work on a Mac and fail on Linux.
// - Two paths to one file, also through a link, are one file.
// - No recursion: a program can have thousands of files in one chain.

use crate::ast::Ast;
use crate::lexer::{Source, Span};
use crate::parser::parse_file;
use crate::report::Report;
use crate::types::similar;
use crate::uses::{header, last_part, Line};
use std::collections::{HashMap, HashSet};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};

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
        dir.is_file()
    }
}

/// A file while the program is loaded.
struct Loading {
    name: String,
    dir: PathBuf,
    text: String,
    lines: Vec<Line>,
    /// The file of each line, as an index into `Loader::files`.
    found: Vec<Option<usize>>,
    state: State,
    /// Why there is no text: not UTF-8.
    broken: Option<Report>,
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

struct Loader {
    files: Vec<Loading>,
    /// By path, so that a second `use` of a file asks the disk nothing.
    by_name: HashMap<String, usize>,
    /// By what the disk calls the file, so that a link is no second file.
    by_id: HashMap<FileId, usize>,
    folders: Folders,
    /// In the order in which they are finished.
    order: Vec<usize>,
    mistakes: Vec<Mistake>,
}

#[cfg(unix)]
type FileId = (u64, u64);
#[cfg(not(unix))]
type FileId = PathBuf;

#[cfg(unix)]
fn file_id(path: &Path) -> Option<FileId> {
    use std::os::unix::fs::MetadataExt;
    std::fs::metadata(path).ok().map(|m| (m.dev(), m.ino()))
}

#[cfg(not(unix))]
fn file_id(path: &Path) -> Option<FileId> {
    std::fs::canonicalize(path).ok()
}

/// The start file `name` with this text, and every file that it needs. The `Source` has the
/// text of all of them, also after a mistake.
pub fn load(name: &str, bytes: Vec<u8>) -> (Source, Result<Ast, Vec<Report>>) {
    let start = read_text(name, bytes);
    if start.broken.is_none() && start.lines.is_empty() {
        // The usual program needs no search and no second copy of the text.
        let src = Source::new(name, &start.text);
        let mut ast = Ast { text: src.text.clone(), ..Ast::default() };
        ast.files.push(File { name: name.to_string(), start: 0, near: Near(Some(start.dir)), uses: vec![] });
        let reports = parse_file(&mut ast, &src);
        return (src, if reports.is_empty() { Ok(ast) } else { Err(reports) });
    }
    let mut loader = Loader { files: vec![start], by_name: HashMap::new(), by_id: HashMap::new(), folders: Folders::default(), order: vec![], mistakes: vec![] };
    loader.by_name.insert(name.to_string(), 0);
    if let Some(id) = file_id(Path::new(name)) {
        loader.by_id.insert(id, 0);
    }
    loader.follow();
    loader.parse()
}

fn read_text(name: &str, bytes: Vec<u8>) -> Loading {
    let (text, broken) = match Source::from_bytes(name, bytes) {
        Ok(src) => (src.text, None),
        Err(report) => (String::new(), Some(report)),
    };
    let lines = header(&text);
    let dir = Path::new(name).parent().unwrap_or(Path::new("")).to_path_buf();
    let found = vec![None; lines.len()];
    Loading { name: name.to_string(), dir, text, lines, found, state: State::New, broken }
}

impl Loader {
    /// Goes through the `use` lines, always down first.
    fn follow(&mut self) {
        // A file and its next line.
        let mut open = vec![(0, 0)];
        self.files[0].state = State::Open;
        while let Some((file, line)) = open.last_mut() {
            let (file, at) = (*file, *line);
            *line += 1;
            if at == self.files[file].lines.len() {
                self.files[file].state = State::Done;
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
            match self.files[used].state {
                State::New => {
                    self.files[used].state = State::Open;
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
            self.files[file].found[at] = Some(used);
        }
    }

    /// The file of a `use` line, which is read if it is new.
    fn find(&mut self, file: usize, line: usize) -> Result<usize, Kind> {
        let from = &self.files[file];
        let path = &from.lines[line].path;
        let name = shown_path(&from.dir, path);
        if let Some(known) = self.by_name.get(&name) {
            return Ok(*known);
        }
        if !self.folders.has(&from.dir, path) {
            return Err(Kind::Missing { fix: self.fix_for_missing(file, line) });
        }
        let bytes = std::fs::read(&name).map_err(|e| Kind::Unreadable(format!("cannot read {name}: {e}")))?;
        let id = file_id(Path::new(&name));
        let found = match id.as_ref().and_then(|id| self.by_id.get(id)) {
            Some(known) => *known,
            None => {
                self.files.push(read_text(&name, bytes));
                self.files.len() - 1
            }
        };
        self.by_name.insert(name, found);
        self.by_id.extend(id.map(|id| (id, found)));
        Ok(found)
    }

    /// The name in the folder that is `wanted` with some capital letters.
    fn other_letters(&mut self, dir: &Path, wanted: &str) -> Option<String> {
        self.folders.names(dir).iter().filter_map(|n| n.to_str()).filter(|n| *n != wanted && n.to_lowercase() == wanted).min().map(str::to_string)
    }

    fn fix_for_missing(&mut self, file: usize, line: usize) -> String {
        let path = &self.files[file].lines[line].path.clone()[..];
        let (folder, last) = path.rsplit_once('/').map_or(("", path), |(folder, last)| (folder, last));
        // The first part that is there with other letters, or that is something else.
        let mut dir = self.files[file].dir.clone();
        for part in folder.split('/').filter(|part| !part.is_empty()) {
            if part != ".." && !self.folders.names(&dir).contains(OsStr::new(part)) {
                if let Some(name) = self.other_letters(&dir, part) {
                    return format!("rename the folder `{name}` to `{part}`");
                }
                break;
            }
            dir.push(part);
        }
        let dir = self.files[file].dir.join(folder);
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
        let own = last_part(self.files[file].name.trim_end_matches(".vet")).to_string();
        let from = self.files[file].dir.clone();
        let mut rest = path;
        while let Some((_, shorter)) = rest.split_once('/').filter(|(first, _)| *first != "..") {
            rest = shorter;
            if rest != own && self.folders.has(&from, rest) {
                let line = &self.files[file].lines[line];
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

    /// Gives each file its place, and parses the files in this order.
    fn parse(mut self) -> (Source, Result<Ast, Vec<Report>>) {
        let mut numbers = vec![0; self.files.len()];
        for (number, file) in self.order.iter().enumerate() {
            numbers[*file] = number as u32;
        }
        let mut src = Source::empty(&self.files[0].name);
        let mut parts = vec![];
        let mut starts = vec![0; self.files.len()];
        for file in &self.order {
            let text = std::mem::take(&mut self.files[*file].text);
            let part = Source::new(&self.files[*file].name, &text);
            starts[*file] = src.add(&part);
            parts.push(part);
        }
        let mut reports = vec![];
        let mut ast = Ast { text: src.text.clone(), ..Ast::default() };
        for (file, part) in self.order.iter().zip(&parts) {
            let start = starts[*file];
            reports.extend(self.mistakes.iter().filter(|m| m.file == *file).map(|m| self.report(m, &starts, &src)));
            let f = &mut self.files[*file];
            let mut uses = uses_of(&f.lines, start);
            for (line, found) in uses.iter_mut().zip(&f.found) {
                line.file = found.map(|f| numbers[f]);
            }
            ast.files.push(File { name: f.name.clone(), start, near: Near(Some(f.dir.clone())), uses });
            match f.broken.take() {
                Some(report) => reports.push(Report { at: Span { start, end: start }, ..report }),
                None => reports.extend(parse_file(&mut ast, part)),
            }
        }
        (src, if reports.is_empty() { Ok(ast) } else { Err(reports) })
    }

    fn report(&self, mistake: &Mistake, starts: &[u32], src: &Source) -> Report {
        let line = &self.files[mistake.file].lines[mistake.line];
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
                    let at = starts[*file] + self.files[*file].lines[*line].start as u32;
                    // No `line_mark`, because nobody remembers this report and each step names its file.
                    format!("{} line {} uses {}", self.files[*file].name, src.line_col(at).0, self.files[next].name)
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
fn shown_path(dir: &Path, path: &str) -> String {
    let raw = dir.join(format!("{path}.vet"));
    if !path.starts_with("..") {
        return raw.to_string_lossy().into_owned();
    }
    let mut short = dir.to_path_buf();
    let mut rest = path;
    while let Some(more) = rest.strip_prefix("../") {
        // Nothing is known above `..` and above the folder of the command.
        if !short.file_name().is_some_and(|name| name != "..") || !short.pop() {
            short.push("..");
        }
        rest = more;
    }
    let short = short.join(format!("{rest}.vet"));
    // Behind a link to a folder, `..` leads somewhere else.
    let path = if file_id(&short).is_some_and(|id| Some(id) == file_id(&raw)) { short } else { raw };
    path.to_string_lossy().into_owned()
}
