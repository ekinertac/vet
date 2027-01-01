// `vet check` and `vet run` of a program with several files that look only at the files that a
// change reaches. The output is the same as without it, byte for byte.
//
// Called by: `cli.rs`, for a usual check of several files with a store (`check`), and `quick.rs`, for
// `vet run` (`make`). `remember.rs` asks for the results in an index (`results_of`).
// Depends on: `files.rs` (the search through the `use` lines, and a tree with only a part of the
// files, and `declaration`), `uses.rs` (the prefixes of an old text), `types.rs`, `verify.rs` (runs
// and `merge_with`), `remember.rs` (behaviour hashes, results and the file of the index), `parts.rs`
// (the C text of the complete files).
// Related: `tests/store_files.rs`. Its random test is the one that finds a wrong result.
//
// How it works: the index describes the last program without compile errors. From it and from the
// files of now, `Plan` makes a small program, and the stages of every other check work on it. All
// files are in it with their names and `use` lines. A file is complete, or it has only declarations
// (`Want`), or no text at all. The results of the other files come from the index.
//
// A file stays out if all of this is true:
// - Its text is the same, and its `use` lines lead to the same paths. A stamp can prove the first
//   one without reading the file (`files.rs`).
// - The declarations of the files that it uses are the same, and the prefixes in them lead to the
//   same files (`OldFile::key`), so its type check gives the same. The text of a function without its
//   body and its examples is a declaration. One with type parameters counts with its body, because
//   each call checks that again.
// - No declaration in it names a changed one, also through others (`Plan::stale`). So each
//   behaviour hash, each argument from an example and each result is the same.
// - If it has reports, the names in them are the same (`names_in_files`).
// - It is not one of those that run each time: with a report from an example, or with a result that
//   has no form in the index.
//
// `vet run` has an index of its own, because the last check and the last run can have seen different
// files. It has the keys of the finished parts of each file in place of results, and they follow from
// less. The body of a function is in no part of another file, so the third point does not count
// before a mistake (`Plan::spread_later`). The code also has texts for reports, with names of types
// that can be in a file far behind. Such a name is a prefix of this file or the path of the type
// (`Program::name_for`), and both are in the first two points. It must never depend on the other
// files behind this one, because nothing here looks at them. But the declarations count with each
// space, and those of a file with type parameters with all its `use` lines (`facts`). And each part
// must still be finished (`Maker`).
//
// Constraints:
// - What comes from the index is compared with a hash of the present text, or it is only a guess
//   that saves time, such as the bodies that a run enters. Which declarations are stale is such a
//   guess too: after the type check the real hashes are compared, and then more files become
//   complete. That never happens after a mistake, so the guess must have each function that can
//   print, fail or wait in another way than before: also one behind a prefix that leads to another
//   file now. A function whose run came to a stub runs again from its start.
// - Each fact that a caller reads in the body of another function must be in the index, because a
//   stub has none: its literals, and whether it waits for keys. The second one changes the inputs
//   of a caller also if no run comes to the stub, and it is an error for a `main` with the input.
// - A complete file is the only one that can have a compile error, because the program of the index
//   had none. What a body does counts for its callers too (`facts` in `rules.rs`), but always on top
//   of what its signature says. So a caller that was right stays right. A new caller can be right only
//   through the body, so a function with another body is never a stub. A message can also name a
//   declaration of a file behind a used one, so after a mistake the small program is made again with
//   those. The index stays as it is then.
// - `None` from `Plan::run` means the slow way, where every file is complete. It is always right,
//   so it is the answer to each doubt and to each rare case.
// - The index is not trusted: each number in it is checked before something is found with it.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

use crate::ast::{Ast, Item};
use crate::cache::hash;
use crate::files::{declaration, short, Files, Known, Loading, Stamp, Want};
use crate::infer::MAX_COPIES;
use crate::inputs::Literals;
use crate::lexer::{one_line, Source};
use crate::parallel;
use crate::parts::{has_marks, parts_of_files, program_part, table_of, Part};
use crate::quick::has_main;
use crate::remember::{
    find_or_run, functions_in, hashes, keys_of, names_in_file, split_index, write_entries, write_number, write_text, Entry, Hashes, Index, Outcome, Reader,
    Store, KEPT,
};
use crate::report::Report;
use crate::typed::Program;
use crate::types::check_and_count;
use crate::uses::{header, Line};
use crate::verify::{merge_with, run_examples, runner, types_in, verify, CheckOptions, Checked, Examples, Found};

/// What a command found.
pub(crate) struct Answer<T> {
    pub(crate) src: Source,
    pub(crate) found: Result<T, Vec<Report>>,
    /// The complete files. `None` after the slow way.
    pub(crate) files: Option<Vec<String>>,
}

/// The check, and the functions that ran.
pub(crate) type Judged = (Checked, Vec<String>);

/// How often the small program can grow before the slow way is shorter.
const MOST_ROUNDS: usize = 20;

/// So many files are read in each check before an index is written only for their stamps.
const MOST_WITHOUT_STAMP: usize = 50;

/// Checks the program that starts with the file `start`.
pub(crate) fn check(opts: &CheckOptions, start: Loading, store: &Store) -> Answer<Judged> {
    let mut fresh = Fresh::new();
    answer(opts, start, store, None, &mut |plan, _, p, copies| plan.judge(p, copies, &mut fresh, store)).unwrap_or_else(|(src, p)| {
        // It cannot happen without stubs. But then the answer without a store is right.
        Answer { src, found: Ok((verify(&p, opts).expect("no function and no token"), vec![])), files: None }
    })
}

/// What `quick.rs` knows about finished parts.
pub(crate) struct Maker<'m> {
    /// The name of the finished part.
    pub(crate) key: &'m (dyn Fn(&Part) -> u128 + Sync),
    /// Whether a part with this key is finished.
    pub(crate) has: &'m dyn Fn(u128) -> bool,
}

/// What the program of `vet run` is made of.
pub(crate) struct Made {
    /// All parts except the runtime, each with its key, and with its text if its file is complete.
    pub(crate) parts: Vec<(u128, Option<Part>)>,
    /// For the store, after `vet run` has used it. `None` if the one there is as good.
    pub(crate) index: Option<Vec<u8>>,
}

/// The parts of the program that starts with the file `start`. `store` has an index only for this.
pub(crate) fn make(opts: &CheckOptions, start: Loading, store: &Store, maker: &Maker) -> Answer<Made> {
    answer(opts, start, store, Some(maker), &mut |plan, src, p, copies| plan.make(src, p, copies, maker)).unwrap_or_else(|_| unreachable!("without stubs, `make` needs no other round"))
}

/// The end of a round: what the command wants to know, or that it needs more files or bodies, or
/// `None` for a doubt.
type Judge<'j, T> = dyn FnMut(&mut Plan, &Source, &Program, [u32; 2]) -> Option<Step<T>> + 'j;

/// The short way, or else the slow way. An error is a program that `judge` did not want on the slow
/// way.
fn answer<T>(opts: &CheckOptions, start: Loading, store: &Store, maker: Option<&Maker>, judge: &mut Judge<T>) -> Result<Answer<T>, (Source, Program)> {
    let bytes = store.read();
    let (section, others) = split_index(&bytes);
    let old = Old::read(section);
    let known = |stamp: &Stamp| old.as_ref()?.known(stamp);
    let mut files = Files::follow(start, Some(&known));
    if old.as_ref().is_some_and(|old| old.seed == opts.seed && old.start == opts.file) {
        if let Some(answer) = Plan::new(opts, old.as_ref(), &others, &mut files, false, maker.is_some()).run(judge) {
            return Ok(answer);
        }
    }
    if !(0..files.all.len()).all(|i| files.fetch(i)) {
        // A file changed since the search, so its `use` lines can be others too.
        files = files.again();
    }
    Plan::new(opts, old.as_ref(), &others, &mut files, true, maker.is_some()).whole(judge)
}

// ---------------------------------------------------------------- the index

/// What the index knows about the files of a program.
struct Old<'a> {
    seed: u64,
    /// The path of the start file as the user wrote it. All others begin with its folder, and the
    /// behaviour hash of an error has its path from there. With another folder, two errors could get
    /// one hash. A link can lead to one start file from two folders.
    start: &'a str,
    /// At most so many copies of types are in the program, and so many of functions. See `Plan::run`.
    copies: [u32; 2],
    /// In the order of the program.
    files: Vec<OldFile<'a>>,
    by_name: HashMap<&'a str, usize>,
    by_stamp: HashMap<Stamp, usize>,
}

/// A file in the index.
struct OldFile<'a> {
    name: &'a str,
    /// See `Known`.
    head: &'a str,
    stamp: Option<Stamp>,
    /// Of the text.
    hash: u128,
    /// The file of each `use` line.
    uses: Vec<usize>,
    /// For each `use` line whether another file can need it: a declaration has its prefix, mostly.
    shown: &'a [u8],
    /// Of the declarations that another file can need.
    declared: u128,
    /// The same with the keys of the files that they name.
    key: u128,
    /// See `names_in_files`.
    names: u128,
    runs_always: bool,
    has_reports: bool,
    functions: u32,
    inputs: u64,
    /// The type parameters of each function that has some.
    types: Vec<Vec<&'a str>>,
    /// The functions that wait for keys (`Func::waits`).
    waiting: Vec<&'a str>,
    /// Only for `vet run`: whether the file has a table, and the keys of its parts.
    parts: &'a [u8],
    items: &'a [u8],
    /// From `items`, which most checks do not need.
    parsed: OnceCell<Option<Vec<OldItem<'a>>>>,
}

/// A declaration in the index.
struct OldItem<'a> {
    name: &'a str,
    /// See `own_hash`.
    own: u64,
    /// The behaviour hash.
    hash: u128,
    names: Vec<Named>,
    /// Only for a function.
    func: Option<OldFunc<'a>>,
}

struct OldFunc<'a> {
    has_examples: bool,
    key: u128,
    /// `None` if it has no form here.
    result: Option<&'a [u8]>,
    /// What its runs entered, also those of its examples.
    entered: Vec<Entered>,
    /// The inputs of a function have the literals of those that it calls (`Literals::write`).
    literals: &'a [u8],
}

/// A name in a declaration: the number of the `use` line, or `OWN`, and `short` of the name.
type Named = (u32, u32);

const OWN: u32 = u32::MAX;

/// A function: `short` of the path of its file and of its name.
type Entered = (u32, u32);

impl<'a> Old<'a> {
    /// `None` if anything in it cannot be right.
    fn read(section: &'a [u8]) -> Option<Old<'a>> {
        let mut r = Reader(section);
        let (seed, start, copies) = (r.long()?, r.str()?, [r.number()?, r.number()?]);
        let files = r.list(OldFile::read)?;
        let is_right = |(i, f): (usize, &OldFile)| f.uses.iter().all(|u| *u < i) && f.uses.len() == f.shown.len();
        if !r.0.is_empty() || !files.iter().enumerate().all(is_right) {
            return None;
        }
        let by_name = files.iter().enumerate().map(|(i, f)| (f.name, i)).collect();
        let by_stamp = files.iter().enumerate().filter_map(|(i, f)| Some((f.stamp?, i))).collect();
        Some(Old { seed, start, copies, files, by_name, by_stamp })
    }

    fn known(&self, stamp: &Stamp) -> Option<Known> {
        let file = &self.files[*self.by_stamp.get(stamp)?];
        Some(Known { head: file.head.to_string(), hash: file.hash })
    }
}

impl<'a> OldFile<'a> {
    fn read(r: &mut Reader<'a>) -> Option<OldFile<'a>> {
        let (name, head) = (r.str()?, r.str()?);
        let stamp = match r.byte()? {
            0 => None,
            _ => Some(Stamp { id: (r.long()?, r.long()?), size: r.long()?, modified: r.long()? as i64, changed: r.long()? as i64 }),
        };
        let hash = r.hash()?;
        let uses = r.list(|r| r.number().map(|u| u as usize))?;
        let shown = r.sized()?;
        let (declared, key, names) = (r.hash()?, r.hash()?, r.hash()?);
        let (runs_always, has_reports) = (r.byte()? != 0, r.byte()? != 0);
        let (functions, inputs) = (r.number()?, r.long()?);
        let types = r.list(|r| r.list(Reader::str))?;
        let waiting = r.list(Reader::str)?;
        let (parts, items) = (r.sized()?, r.sized()?);
        Some(OldFile { name, head, stamp, hash, uses, shown, declared, key, names, runs_always, has_reports, functions, inputs, types, waiting, parts, items, parsed: OnceCell::new() })
    }

    fn items(&self) -> Option<&[OldItem<'a>]> {
        self.parsed.get_or_init(|| {
            let mut r = Reader(self.items);
            let is_right = |(line, _): &Named| *line == OWN || (*line as usize) < self.uses.len();
            let items = r.list(OldItem::read)?;
            (r.0.is_empty() && items.iter().flat_map(|i| &i.names).all(is_right)).then_some(items)
        }).as_deref()
    }

    fn results(&self) -> Vec<Entry<'a>> {
        self.items().unwrap_or_default().iter().filter_map(|i| i.func.as_ref()).filter_map(|f| Some((f.key, f.result?))).collect()
    }

    fn write(&self, out: &mut Vec<u8>) {
        write_text(self.name, out);
        write_text(self.head, out);
        out.push(u8::from(self.stamp.is_some()));
        if let Some(Stamp { id, size, modified, changed }) = self.stamp {
            [id.0, id.1, size, modified as u64, changed as u64].iter().for_each(|n| out.extend(n.to_le_bytes()));
        }
        out.extend(self.hash.to_le_bytes());
        write_number(self.uses.len() as u32, out);
        self.uses.iter().for_each(|u| write_number(*u as u32, out));
        write_bytes(self.shown, out);
        [self.declared, self.key, self.names].iter().for_each(|h| out.extend(h.to_le_bytes()));
        out.extend([u8::from(self.runs_always), u8::from(self.has_reports)]);
        write_number(self.functions, out);
        out.extend(self.inputs.to_le_bytes());
        write_number(self.types.len() as u32, out);
        for list in self.types.iter().chain([&self.waiting]) {
            write_number(list.len() as u32, out);
            list.iter().for_each(|name| write_text(name, out));
        }
        write_bytes(self.parts, out);
        write_bytes(self.items, out);
    }
}

impl<'a> OldItem<'a> {
    fn read(r: &mut Reader<'a>) -> Option<OldItem<'a>> {
        let (name, own, hash) = (r.str()?, r.long()?, r.hash()?);
        let pairs = |r: &mut Reader| r.list(|r| Some((r.number()?, r.number()?)));
        let names = pairs(r)?;
        let func = match r.byte()? {
            0 => None,
            kind => Some(OldFunc { has_examples: kind & 2 != 0, key: r.hash()?, result: (kind & 4 != 0).then_some(r.sized()?), entered: pairs(r)?, literals: r.sized()? }),
        };
        Some(OldItem { name, own, hash, names, func })
    }

    fn write(&self, out: &mut Vec<u8>) {
        write_text(self.name, out);
        out.extend(self.own.to_le_bytes());
        out.extend(self.hash.to_le_bytes());
        write_pairs(&self.names, out);
        let Some(f) = &self.func else { return out.push(0) };
        out.push(1 | u8::from(f.has_examples) << 1 | u8::from(f.result.is_some()) << 2);
        out.extend(f.key.to_le_bytes());
        write_bytes(f.result.unwrap_or_default(), out);
        write_pairs(&f.entered, out);
        write_bytes(f.literals, out);
    }
}

fn write_bytes(bytes: &[u8], out: &mut Vec<u8>) {
    write_number(bytes.len() as u32, out);
    out.extend(bytes);
}

fn write_pairs(pairs: &[(u32, u32)], out: &mut Vec<u8>) {
    write_number(pairs.len() as u32, out);
    for (a, b) in pairs {
        write_number(*a, out);
        write_number(*b, out);
    }
}

/// `OldFile::parts` of a file.
fn write_parts(has_table: bool, keys: &[u128]) -> Vec<u8> {
    std::iter::once(u8::from(has_table)).chain(keys.iter().flat_map(|key| key.to_le_bytes())).collect()
}

fn read_parts(bytes: &[u8]) -> Option<(bool, Vec<u128>)> {
    let (has_table, keys) = bytes.split_first()?;
    let (keys, []) = keys.as_chunks() else { return None };
    Some((*has_table != 0, keys.iter().map(|key| u128::from_le_bytes(*key)).collect()))
}

/// The results in the part of an index that is for files, for a check that does not skip any.
pub(crate) fn results_of(section: &[u8]) -> Vec<Entry<'_>> {
    Old::read(section).map_or(vec![], |old| old.files.iter().flat_map(OldFile::results).collect())
}

// ---------------------------------------------------------------- facts from the text

/// What a file says to the files that use it.
struct Facts {
    /// See `OldFile`.
    declared: u128,
    shown: Vec<u8>,
}

/// The hash that says whether a declaration changed. A function counts with its comments, as in
/// `remember.rs`.
fn own_hash(text: &str, is_function: bool) -> u64 {
    if is_function { hash(&[text.as_bytes()]) as u64 } else { hash(&[one_line(text).as_bytes()]) as u64 }
}

/// The declarations of a file.
fn items_of(ast: &Ast, file: usize) -> impl Iterator<Item = &Item> {
    let end = ast.files.get(file + 1).map_or(u32::MAX, |f| f.start);
    let from = ast.items.partition_point(|i| i.span().start < ast.files[file].start);
    ast.items[from..].iter().take_while(move |i| i.span().start < end).filter(|i| i.name().is_some())
}

/// `is_exact` for the C text of a user, which can have any space of a declaration in a report, the
/// lines inside a function with type parameters, and the names that its file gives to others.
fn facts(ast: &Ast, file: usize, is_exact: bool) -> Facts {
    // How often each word is in the declarations.
    let mut words: HashMap<&str, u32> = HashMap::new();
    for item in items_of(ast, file) {
        declaration(ast, item).split(|c: char| !c.is_ascii_alphanumeric() && c != '_').for_each(|word| *words.entry(word).or_default() += 1);
    }
    // A function without `pub` is nothing for another file, as long as no other declaration has its
    // name: a contract can show it (C023), and a body with type parameters can call it.
    let is_private = |item: &Item| matches!(item, Item::Fn(f) if !f.is_pub && words[&f.name.name[..]] == 1);
    let text = |i| if is_exact { declaration(ast, i).to_string() } else { one_line(declaration(ast, i)) };
    let texts: Vec<String> = items_of(ast, file).filter(|i| !is_private(i)).map(text).collect();
    // A copy of a function with type parameters stands in the code of the user, and it shows its values
    // with the prefixes of this file, whatever the copy is for.
    let has_copies = is_exact && items_of(ast, file).any(|i| matches!(i, Item::Fn(f) if !f.type_params.is_empty()));
    // Here the private ones count too, because their declarations are in the small program.
    let shown = ast.files[file].uses.iter().map(|u| u8::from(has_copies || words.contains_key(&u.prefix[..]))).collect();
    Facts { declared: hash(&texts.iter().map(String::as_bytes).collect::<Vec<_>>()), shown }
}

/// The key of a file with these declarations. Each of `uses` is a `use` line: whether another file can
/// need it, the prefix, and the name and the key of its file. The name is there because two
/// files with the same declarations still have different types.
fn key_of_file<'u>(declared: u128, uses: impl Iterator<Item = (bool, &'u str, &'u str, u128)>) -> u128 {
    let uses: Vec<u8> = uses.filter(|(is_shown, ..)| *is_shown).flat_map(|(_, prefix, name, key)| hash(&[prefix.as_bytes(), name.as_bytes(), &key.to_le_bytes()]).to_le_bytes()).collect();
    hash(&[&declared.to_le_bytes(), &uses])
}

// ---------------------------------------------------------------- the small program

/// The program of now, and what is known about it.
struct Plan<'p, 'a, 'f> {
    opts: &'p CheckOptions,
    old: Option<&'p Old<'a>>,
    /// The results in the index that belong to no file there.
    others: &'p [Entry<'a>],
    files: &'p mut Files<'f>,
    is_whole: bool,
    /// For `make` and not for `judge`.
    is_for_parts: bool,
    /// Whether `spread` has completed the files that reach a changed body.
    is_spread: bool,
    /// For each file with the same text and the same files behind its `use` lines: its place in the
    /// index. In the slow way no file has one.
    same: Vec<Option<usize>>,
    complete: Vec<bool>,
    /// The declarations that changed, or that name one of them: a file and `short` of the name.
    stale: HashSet<(usize, u32)>,
    /// `short` of the functions that are no stubs, for the files that are not complete.
    bodies: Vec<HashSet<u32>>,
    /// For each file the same as in `OldFile`. Empty before `find_changes`.
    facts: Vec<Facts>,
    keys: Vec<u128>,
    names: Vec<u128>,
    /// By `short` of the path.
    by_path: HashMap<u32, usize>,
}

/// The results of earlier rounds by their keys, and what their runs entered.
type Fresh = HashMap<u128, (Vec<u8>, Vec<Entered>)>;

/// The end of a round.
enum Step<T> {
    /// A body was missing, or one more file is complete now.
    Again,
    Done(T),
}

impl<'p, 'a, 'f> Plan<'p, 'a, 'f> {
    fn new(opts: &'p CheckOptions, old: Option<&'p Old<'a>>, others: &'p [Entry<'a>], files: &'p mut Files<'f>, is_whole: bool, is_for_parts: bool) -> Plan<'p, 'a, 'f> {
        let same_as = |f: &Loading| {
            let old = old.filter(|_| !is_whole)?;
            let known = *old.by_name.get(&f.name[..])?;
            let was = &old.files[known];
            let is_same_line = |(now, then): (&Option<usize>, &usize)| now.is_some_and(|now| files.all[now].name == old.files[*then].name);
            (was.hash == f.hash && was.uses.len() == f.found.len() && f.found.iter().zip(&was.uses).all(is_same_line)).then_some(known)
        };
        let same: Vec<Option<usize>> = files.all.iter().map(same_as).collect();
        let by_path = files.all.iter().enumerate().map(|(i, f)| (short(f.path()), i)).collect();
        let bodies = vec![HashSet::new(); same.len()];
        let complete = same.iter().map(Option::is_none).collect();
        Plan { opts, old, others, files, is_whole, is_for_parts, is_spread: false, same, complete, stale: HashSet::new(), bodies, facts: vec![], keys: vec![], names: vec![], by_path }
    }

    /// What the index knows about a file that did not change.
    fn known(&self, file: usize) -> Option<&'p OldFile<'a>> {
        self.same[file].and_then(|i| Some(&self.old?.files[i]))
    }

    /// What it knows about the file with this name, whatever is in it now.
    fn earlier(&self, file: usize) -> Option<&'p OldFile<'a>> {
        let old = self.old?;
        old.by_name.get(&self.files.all[file].name[..]).map(|i| &old.files[*i])
    }

    fn complete_files(&self) -> Vec<String> {
        self.files.all.iter().zip(&self.complete).filter(|(_, c)| **c).map(|(f, _)| f.name.clone()).collect()
    }

    /// The slow way.
    fn whole<T>(mut self, judge: &mut Judge<T>) -> Result<Answer<T>, (Source, Program)> {
        let (src, ast) = self.files.parse(&|_| &Want::All, self.opts.jobs);
        let mut copies = [0; 2];
        let program = ast.and_then(|ast| {
            self.find_changes(&ast);
            check_and_count(&ast, &mut copies)
        });
        let found = match self.with_main(program) {
            Err(reports) => Err(reports),
            Ok(p) => match judge(&mut self, &src, &p, copies) {
                Some(Step::Done(found)) => Ok(found),
                _ => return Err((src, p)),
            },
        };
        Ok(Answer { src, found, files: None })
    }

    /// A program without `main` is an error only for `vet run`. Without the start file, it is the
    /// program of the index, which had one.
    fn with_main(&self, program: Result<Program, Vec<Report>>) -> Result<Program, Vec<Report>> {
        if self.is_for_parts && self.complete.last() == Some(&true) { program.and_then(has_main) } else { program }
    }

    /// `None` if only the slow way is surely right, or if it is shorter.
    fn run<T>(mut self, judge: &mut Judge<T>) -> Option<Answer<T>> {
        let count = self.complete.len();
        if self.complete.iter().filter(|c| **c).count() * 2 > count {
            return None;
        }
        let with_mistakes = self.files.with_mistakes();
        let first: Vec<Want> = (0..count).map(|i| if self.complete[i] || with_mistakes.contains(&i) { Want::All } else { Want::Names }).collect();
        let answer = |plan: &Self, src, found| Some(Answer { src, found, files: Some(plan.complete_files()) });
        match self.parse(&first)? {
            // The other files have no mistake of this kind.
            (src, Err(reports)) => return answer(&self, src, Err(reports)),
            (_, Ok(ast)) => self.find_changes(&ast)?,
        }
        if self.is_for_parts {
            self.complete_reached();
        } else {
            self.spread()?;
            self.guess_bodies()?;
        }
        let mut wrong = HashSet::new();
        for _ in 0..MOST_ROUNDS {
            let want = self.wants(&wrong)?;
            let (src, ast) = self.parse(&want)?;
            let ast = ast.ok()?;
            let mut copies = [0; 2];
            let program = check_and_count(&ast, &mut copies);
            // Each copy of the whole program was there before, or the small program has it too.
            let before = self.old?.copies;
            let copies = [0, 1].map(|i| before[i].saturating_add(copies[i]));
            if copies.iter().any(|count| *count as usize >= MAX_COPIES) {
                return None;
            }
            match self.with_main(program) {
                // A message can depend on all bodies behind a call.
                Err(_) if self.spread_later()? => {}
                Err(reports) => {
                    let file_of = |r: &Report| ast.files.partition_point(|f| f.start <= r.at.start).saturating_sub(1);
                    // C013 is also the limit for all copies of the program.
                    if reports.iter().any(|r| r.code == "C013" || !self.complete[file_of(r)]) {
                        return None;
                    }
                    let now: HashSet<usize> = reports.iter().map(file_of).collect();
                    if now == wrong || self.wants(&now)? == want {
                        return answer(&self, src, Err(reports));
                    }
                    if !wrong.is_empty() {
                        return None;
                    }
                    wrong = now;
                }
                // The mistake came from what was missing here.
                Ok(_) if !wrong.is_empty() => return None,
                Ok(p) => {
                    if let Step::Done(found) = judge(&mut self, &src, &p, copies)? {
                        return answer(&self, src, Ok(found));
                    }
                }
            }
        }
        None
    }

    /// The tree with so much of each file. `None` if a text is another one by now.
    fn parse(&mut self, want: &[Want]) -> Option<(Source, Result<Ast, Vec<Report>>)> {
        let is_there = want.iter().enumerate().all(|(i, want)| matches!(want, Want::Names) || self.files.fetch(i));
        if !is_there {
            return None;
        }
        let (src, mut ast) = self.files.parse(&|i| &want[i], self.opts.jobs);
        if let Ok(ast) = &mut ast {
            for i in (0..want.len()).filter(|i| !self.complete[*i]) {
                let Some(was) = self.known(i).filter(|was| !was.waiting.is_empty()) else { continue };
                ast.waits_elsewhere = true;
                let waiting = |item: &Item| match item {
                    Item::Fn(f) if was.waiting.contains(&&f.name.name[..]) => Some(f.name.span.start),
                    _ => None,
                };
                let places: Vec<u32> = items_of(ast, i).filter_map(waiting).filter(|at| ast.stubs.contains(at)).collect();
                ast.stubs_that_wait.extend(places);
            }
        }
        Some((src, ast))
    }

    /// Compares the files with a new text with the index. `ast` has all of these.
    fn find_changes(&mut self, ast: &Ast) -> Option<()> {
        let (mut keys, mut names, mut all_facts, mut stale): (Vec<u128>, Vec<u128>, Vec<Facts>, _) = (vec![], vec![], vec![], HashSet::new());
        for (i, file) in self.files.all.iter().enumerate() {
            let known = self.known(i);
            let facts = known.map_or_else(|| facts(ast, i, self.is_for_parts), |k| Facts { declared: k.declared, shown: k.shown.to_vec() });
            let found = || file.prefixes().zip(file.found.iter().flatten().copied());
            let key = key_of_file(facts.declared, found().zip(&facts.shown).map(|((prefix, used), shown)| (*shown != 0, prefix, &self.files.all[used].name[..], keys[used])));
            let names_of_file = names_in_file(file.path(), found().map(|(prefix, used)| (prefix, names[used])));
            keys.push(key);
            names.push(names_of_file);
            all_facts.push(facts);
            let Some(was) = self.earlier(i).filter(|_| known.is_none() && !self.is_whole) else { continue };
            let mut now: HashMap<&str, u64> = items_of(ast, i).map(|item| {
                let text = &ast.text[item.span().start as usize..item.span().end as usize];
                (item.name().expect("a declaration"), own_hash(text, matches!(item, Item::Fn(_))))
            }).collect();
            for item in was.items()? {
                if now.remove(item.name) != Some(item.own) {
                    stale.insert((i, short(item.name)));
                }
            }
            stale.extend(now.into_keys().map(|new| (i, short(new))));
        }
        (self.keys, self.names, self.facts, self.stale) = (keys, names, all_facts, stale);
        Some(())
    }

    /// Whether the declarations behind a `use` line are others than in the index.
    fn has_new_key(&self, file: usize, was: &OldFile) -> bool {
        let files = self.old.map_or(&[][..], |old| &old.files);
        self.files.all[file].found.iter().flatten().zip(&was.uses).any(|(now, then)| self.keys[*now] != files[*then].key)
    }

    /// Completes the files with other parts than in the index. A body changes only the parts of its
    /// own file.
    fn complete_reached(&mut self) {
        for i in 0..self.complete.len() {
            let Some(was) = self.known(i) else { continue };
            self.complete[i] |= self.has_new_key(i, was);
        }
    }

    /// For `make`, the first time that it matters which body waits for keys, prints or fails: completes
    /// the files that `judge` has from the start. Whether there are more now.
    fn spread_later(&mut self) -> Option<bool> {
        if !self.is_for_parts || self.is_spread {
            return Some(false);
        }
        self.is_spread = true;
        let before = self.complete.clone();
        self.spread()?;
        Some(self.complete != before)
    }

    /// Finds everything that names a stale declaration, and the files that cannot stay out.
    fn spread(&mut self) -> Option<()> {
        let old = self.old?;
        let mut has_stale = vec![false; self.complete.len()];
        self.stale.iter().for_each(|(file, _)| has_stale[*file] = true);
        for i in 0..self.complete.len() {
            let Some(was) = self.earlier(i) else { continue };
            if self.known(i).is_some() {
                self.complete[i] |= self.has_new_key(i, was) || was.runs_always || was.has_reports && self.names[i] != was.names;
            }
            // `None` for a file that is gone, or that the prefix does not lead to any more: what
            // names it is stale.
            let used: Vec<Option<usize>> = if self.known(i).is_some() {
                self.files.all[i].found.clone()
            } else {
                let now: HashMap<&str, usize> = self.files.all[i].prefixes().zip(&self.files.all[i].found).filter_map(|(prefix, file)| Some((prefix, (*file)?))).collect();
                let lines = header(was.head);
                if lines.len() != was.uses.len() {
                    return None;
                }
                let is_there = |(line, then): (&Line, &usize)| now.get(line.prefix()).copied().filter(|now| self.files.all[*now].name == old.files[*then].name);
                lines.iter().zip(&was.uses).map(is_there).collect()
            };
            if !has_stale[i] && used.iter().all(|u| u.is_some_and(|u| !has_stale[u])) {
                continue;
            }
            let mut users: HashMap<u32, Vec<u32>> = HashMap::new();
            let mut open = vec![];
            for item in was.items()? {
                let name = short(item.name);
                let is_far_stale = item.names.iter().any(|(line, far)| *line != OWN && used[*line as usize].is_none_or(|u| self.stale.contains(&(u, *far))));
                if is_far_stale {
                    self.stale.insert((i, name));
                }
                if self.stale.contains(&(i, name)) {
                    open.push(name);
                }
                item.names.iter().filter(|(line, _)| *line == OWN).for_each(|(_, own)| users.entry(*own).or_default().push(name));
            }
            if open.is_empty() {
                // A new name is in no item of the index, and its file is complete already.
                continue;
            }
            (has_stale[i], self.complete[i]) = (true, true);
            while let Some(name) = open.pop() {
                let more = users.remove(&name).unwrap_or_default();
                open.extend(more.into_iter().filter(|user| self.stale.insert((i, *user))));
            }
        }
        Some(())
    }

    /// Chooses the bodies that the runs of the complete files will need.
    fn guess_bodies(&mut self) -> Option<()> {
        for i in (0..self.complete.len()).filter(|i| self.complete[*i]).collect::<Vec<_>>() {
            let Some(was) = self.earlier(i) else { continue };
            for item in was.items()? {
                let Some(func) = &item.func else { continue };
                if self.stale.contains(&(i, short(item.name))) || func.has_examples || func.result.is_none() {
                    self.add_bodies(&func.entered);
                }
            }
        }
        Some(())
    }

    fn add_bodies(&mut self, entered: &[Entered]) {
        for (path, name) in entered {
            if let Some(file) = self.by_path.get(path) {
                self.bodies[*file].insert(*name);
            }
        }
    }

    /// Whether one of these functions is a stub. Then the next round has its body.
    fn load(&mut self, p: &Program, funcs: impl IntoIterator<Item = u32>) -> Option<bool> {
        let stubs: HashSet<u32> = funcs.into_iter().filter(|f| p.funcs[*f as usize].is_stub).collect();
        let place = |func: &u32| (p.file_at(p.funcs[*func as usize].span.start) as usize, &p.funcs[*func as usize].name[..]);
        // If it was asked for and is not here, another round does not help.
        if stubs.iter().map(place).any(|(file, name)| self.bodies[file].contains(&short(name))) {
            return None;
        }
        for (file, name) in stubs.iter().map(place) {
            self.bodies[file].insert(short(name));
            let func = self.known(file)?.items()?.iter().find(|i| i.name == name)?.func.as_ref()?;
            self.add_bodies(&func.entered);
        }
        Some(!stubs.is_empty())
    }

    /// How much of each file the small program needs. `wrong` are the files with mistakes.
    fn wants(&self, wrong: &HashSet<usize>) -> Option<Vec<Want>> {
        let count = self.complete.len();
        let mut is_needed: Vec<bool> = self.bodies.iter().map(|b| !b.is_empty()).collect();
        let used = |file: usize| self.files.all[file].found.iter().flatten().copied();
        // `names.rs` looks for a name that is missing in a used file also in the files that this
        // one uses, and no message goes further.
        for file in wrong.iter().flat_map(|file| used(*file)).flat_map(used) {
            is_needed[file] = true;
        }
        for i in (0..count).filter(|i| !self.complete[*i]) {
            let Some(was) = self.known(i).filter(|was| was.has_reports) else { continue };
            is_needed[i] = true;
            for result in was.items()?.iter().filter_map(|i| i.func.as_ref()?.result) {
                // The places of a report are in these functions.
                for name in functions_in(result)? {
                    is_needed[*self.by_path.get(&short(name.rsplit_once('.')?.0))?] = true;
                }
            }
        }
        // Each user stands behind the files that it uses.
        for i in (0..count).rev() {
            if self.complete[i] || is_needed[i] {
                for (used, shown) in used(i).zip(&self.facts[i].shown) {
                    is_needed[used] |= self.complete[i] || *shown != 0;
                }
            }
            if !self.complete[i] && !self.bodies[i].is_empty() {
                let with_body = self.known(i)?.items()?.iter().filter(|item| self.bodies[i].contains(&short(item.name)));
                for (line, _) in with_body.flat_map(|item| &item.names).filter(|(line, _)| *line != OWN) {
                    is_needed[self.files.all[i].found[*line as usize]?] = true;
                }
            }
        }
        let want = |i: usize| match (self.complete[i], is_needed[i]) {
            (true, _) => Want::All,
            (false, true) => Want::Declarations(self.bodies[i].clone()),
            (false, false) => Want::Names,
        };
        Some((0..count).map(want).collect())
    }

    /// The behaviour hashes, with those of the index for the files that are not complete.
    fn hashes<'x>(&self, p: &'x Program) -> Option<Hashes<'x>> {
        let mut known = vec![None; p.items.len()];
        let mut of_file: Option<(usize, HashMap<&str, u128>)> = None;
        for ((name, at), known) in p.items.iter().zip(&mut known) {
            let file = p.file_at(at.start) as usize;
            if self.complete[file] {
                continue;
            }
            if of_file.as_ref().is_none_or(|(f, _)| *f != file) {
                of_file = Some((file, self.known(file)?.items()?.iter().map(|i| (i.name, i.hash)).collect()));
            }
            *known = Some(*of_file.as_ref()?.1.get(&name[..])?);
        }
        Some(hashes(p, self.opts.jobs, &|i| known[i]))
    }

    /// The declarations of complete files with another behaviour than in the index that are not
    /// stale yet.
    fn more_stale(&self, p: &Program, hashes: &Hashes) -> Option<Vec<(usize, u32)>> {
        let mut now: HashMap<(usize, &str), u128> = p.items.iter().zip(&hashes.all).map(|((name, at), hash)| ((p.file_at(at.start) as usize, &name[..]), *hash)).collect();
        let mut more = vec![];
        for i in (0..self.complete.len()).filter(|i| self.complete[*i]) {
            let Some(was) = self.earlier(i) else { continue };
            for item in was.items()? {
                let name = (i, short(item.name));
                if now.remove(&(i, item.name)) != Some(item.hash) && !self.stale.contains(&name) {
                    more.push(name);
                }
            }
        }
        Some(more)
    }

    /// Runs the functions of the complete files, and takes the rest from the index.
    fn judge(&mut self, p: &Program, copies: [u32; 2], fresh: &mut Fresh, store: &Store) -> Option<Step<Judged>> {
        let hashes = self.hashes(p)?;
        if !self.is_whole {
            let more = self.more_stale(p, &hashes)?;
            if !more.is_empty() {
                self.stale.extend(more);
                let before = self.complete.clone();
                self.spread()?;
                if self.complete != before {
                    self.guess_bodies()?;
                    return Some(Step::Again);
                }
            }
        }
        let file_of = |func: u32| p.file_at(p.funcs[func as usize].span.start) as usize;
        let funcs: Vec<u32> = (0..p.declared).filter(|f| self.complete[file_of(*f)]).collect();
        let examples = run_examples(p, self.opts, &funcs);
        if self.load(p, examples.entered.iter().flatten().copied())? {
            return Some(Step::Again);
        }
        let keys: Vec<[u128; 2]> = funcs.iter().map(|f| {
            let behaviour = hashes.all[hashes.functions[*f as usize] as usize];
            keys_of(behaviour, self.opts.seed, &examples.calls[*f as usize], Some(self.names[file_of(*f)]))
        }).collect();
        let displaced = self.displaced();
        let of_rounds = fresh.iter().map(|(key, (bytes, _))| (*key, &bytes[..]));
        let index = Index::new(self.others.iter().chain(&displaced).copied().chain(of_rounds).collect());
        let literals = self.literals(p, &funcs)?;
        let outcomes = find_or_run(p, &funcs, &keys, &index, self.opts.jobs, runner(p, self.opts, &examples.calls, || &literals));
        let stubs_of = |o: &Outcome| -> Vec<u32> { o.entered.iter().flatten().copied().filter(|f| p.funcs[*f as usize].is_stub).collect() };
        let missing: Vec<u32> = outcomes.iter().flat_map(stubs_of).collect();
        if !missing.is_empty() {
            // Those that came to no stub are right, and the next round finds them.
            let right = outcomes.into_iter().filter(|o| stubs_of(o).is_empty());
            let right: Vec<_> = right.filter_map(|o| Some((o.key, (o.bytes?.into_owned(), entered_names(p, &o.entered?))))).collect();
            fresh.extend(right);
            return self.load(p, missing).map(|_| Step::Again);
        }
        let ran = |o: &Outcome| o.entered.is_some() || fresh.contains_key(&o.key);
        let names_of_ran = funcs.iter().zip(&outcomes).filter(|(_, o)| ran(o)).map(|(f, _)| p.full_name(&p.funcs[*f as usize]).into_owned()).collect();
        let (checked, index) = {
            let blobs = self.blobs(p, &hashes, &funcs, &examples, &literals, &outcomes, fresh);
            let mut records = self.records(p, &blobs);
            self.add_results(p, &funcs, &examples, &outcomes, &mut records);
            let has_new_result = outcomes.iter().any(|o| ran(o) && o.bytes.is_some());
            let index = (has_new_result || self.has_news()).then(|| {
                let mut out = self.index(&records, copies);
                // The results in the files count too.
                let most = (KEPT - 1) * records.iter().map(|r| r.functions as usize).sum::<usize>();
                let now = outcomes.iter().filter(|o| o.bytes.is_some()).map(|o| o.key).collect();
                write_entries(displaced.iter().chain(self.others).copied(), now, most, &mut out);
                out
            });
            (checked_of(&records), index)
        };
        let mut found = self.found_elsewhere(p)?;
        found.extend(examples.found);
        found.extend(outcomes.into_iter().flat_map(|o| o.result.0));
        let mut missing = vec![];
        let reports = merge_with(p, &self.opts.file, found, &mut missing);
        if self.load(p, missing)? {
            return Some(Step::Again);
        }
        index.iter().for_each(|index| store.write(index));
        Some(Step::Done((Checked { reports, ..checked }, names_of_ran)))
    }

    /// Makes the parts of the complete files, and takes the keys of the others from the index.
    fn make(&mut self, src: &Source, p: &Program, copies: [u32; 2], maker: &Maker) -> Option<Step<Made>> {
        if !self.is_whole && self.has_new_waiting(p) && self.spread_later()? {
            return Some(Step::Again);
        }
        let mut known: Vec<Option<(bool, Vec<u128>)>> = vec![None; self.complete.len()];
        let mut is_missing = false;
        for i in (0..known.len()).filter(|i| !self.complete[*i]).collect::<Vec<_>>() {
            let (has_table, keys) = read_parts(self.known(i)?.parts)?;
            self.complete[i] = !keys.iter().all(|key| (maker.has)(*key));
            is_missing |= self.complete[i];
            known[i] = Some((has_table, keys));
        }
        if is_missing {
            return Some(Step::Again);
        }
        // With the mark of a line in a text of the program, its parts have the real lines.
        let has_marks = has_marks(p, src);
        if !has_marks && !self.is_whole {
            return None;
        }
        let complete: Vec<u32> = (0..known.len()).filter(|i| self.complete[*i]).map(|i| i as u32).collect();
        let mut made = parts_of_files(p, src, self.opts.jobs, &complete, has_marks).into_iter();
        let (mut parts, mut tables, mut blobs) = (vec![], vec![], vec![]);
        for (file, known) in self.files.all.iter().zip(known) {
            let (has_table, keys) = match known {
                Some((has_table, keys)) => {
                    parts.extend(keys.iter().map(|key| (*key, None)));
                    (has_table, keys)
                }
                None => {
                    let of_file = made.next().expect("one for each complete file");
                    let keys: Vec<u128> = parallel::map(self.opts.jobs, of_file.parts.len(), |i| (maker.key)(&of_file.parts[i]));
                    parts.extend(keys.iter().copied().zip(of_file.parts.into_iter().map(Some)));
                    (of_file.table.is_some(), keys)
                }
            };
            tables.extend(has_table.then(|| table_of(file.path())));
            blobs.push(write_parts(has_table, &keys));
        }
        let of_program = program_part(tables.iter().map(String::as_str));
        parts.push(((maker.key)(&of_program), Some(of_program)));
        let index = (has_marks && self.has_news()).then(|| {
            let items = self.names_of_items(p);
            let mut records = self.records(p, &items);
            records.iter_mut().zip(&blobs).for_each(|(record, parts)| record.parts = parts);
            let mut out = self.index(&records, copies);
            write_entries(std::iter::empty(), HashSet::new(), 0, &mut out);
            out
        });
        Some(Step::Done(Made { parts, index }))
    }

    /// Whether a function waits for keys now and did not before, or the other way.
    fn has_new_waiting(&self, p: &Program) -> bool {
        let mut now: Vec<(usize, &str)> = p.funcs[..p.declared as usize].iter().filter(|f| f.waits).map(|f| (p.file_at(f.span.start) as usize, &f.name[..])).collect();
        now.retain(|(file, _)| self.complete[*file]);
        let before = (0..self.complete.len()).filter(|i| self.complete[*i]).filter_map(|i| Some((i, self.earlier(i)?))).flat_map(|(i, was)| was.waiting.iter().map(move |name| (i, *name)));
        now != before.collect::<Vec<_>>()
    }

    /// The literals for the inputs of these functions. A function of a file that is not complete has
    /// no body here, or no examples, and they have literals too.
    fn literals<'x>(&self, p: &'x Program, funcs: &[u32]) -> Option<Literals<'x>>
    where
        'a: 'x,
    {
        let mut literals = Literals::new(p);
        for called in funcs.iter().flat_map(|f| literals.called_by(*f)).collect::<HashSet<_>>() {
            let func = &p.funcs[called as usize];
            let file = p.file_at(func.span.start) as usize;
            if !self.complete[file] {
                let item = self.known(file)?.items()?.iter().find(|i| i.name == func.name)?;
                literals.read(called, item.func.as_ref()?.literals)?;
            }
        }
        Some(literals)
    }

    /// The results in the index whose files are not there any more as they were.
    fn displaced(&self) -> Vec<Entry<'a>> {
        let kept: HashSet<usize> = self.same.iter().zip(&self.complete).filter(|(_, c)| !**c).filter_map(|(same, _)| *same).collect();
        let files = self.old.map_or(&[][..], |old| &old.files);
        files.iter().enumerate().filter(|(i, _)| !kept.contains(i)).flat_map(|(_, f)| f.results()).collect()
    }

    /// What the functions of the other files found.
    fn found_elsewhere(&self, p: &Program) -> Option<Vec<Found>> {
        let with_reports: Vec<_> = (0..self.complete.len()).filter(|i| !self.complete[*i]).filter_map(|i| self.known(i)).filter(|was| was.has_reports).collect();
        if with_reports.is_empty() {
            return Some(vec![]);
        }
        let starts = p.function_starts();
        let numbers: HashMap<_, u32> = (0..p.declared).map(|f| (p.full_name(&p.funcs[f as usize]), f)).collect();
        let mut found = vec![];
        for was in with_reports {
            for item in was.items()? {
                let Some(result) = item.func.as_ref().and_then(|f| f.result) else { continue };
                let name = format!("{}.{}", was.name.strip_suffix(".vet").unwrap_or(was.name), item.name);
                found.extend(Reader(result).result(*numbers.get(&name[..])?, &starts, p.text.len() as u32)?.0);
            }
        }
        Some(found)
    }

    // ------------------------------------------------------------ the new index

    /// Whether the index would be another one, also if no function ran.
    fn has_news(&self) -> bool {
        let has_new_stamp = |i: &usize| self.files.all[*i].stamp.is_some() && self.known(*i).is_some_and(|was| was.stamp != self.files.all[*i].stamp);
        self.same.iter().any(Option::is_none) || (0..self.same.len()).filter(has_new_stamp).count() > MOST_WITHOUT_STAMP
    }

    /// `OldFile::items` of each complete file, and nothing for the others.
    #[allow(clippy::too_many_arguments)]
    fn blobs(&self, p: &Program, hashes: &Hashes, funcs: &[u32], examples: &Examples, literals: &Literals, outcomes: &[Outcome], fresh: &Fresh) -> Vec<Vec<u8>> {
        let mut blobs = vec![vec![]; self.complete.len()];
        let mut counts = vec![0u32; self.complete.len()];
        // The place in `funcs` of each item that is a function.
        let places: HashMap<u32, usize> = funcs.iter().enumerate().map(|(i, f)| (hashes.functions[*f as usize], i)).collect();
        let mut before: HashMap<&str, &OldFunc> = HashMap::new();
        for (i, (name, at)) in p.items.iter().enumerate() {
            let file = p.file_at(at.start) as usize;
            if !self.complete[file] {
                continue;
            }
            if counts[file] == 0 {
                blobs[file].extend([0; 4]);
                let items = self.earlier(file).and_then(OldFile::items).unwrap_or_default();
                before = items.iter().filter_map(|i| Some((i.name, i.func.as_ref()?))).collect();
            }
            counts[file] += 1;
            let of_func = places.get(&(i as u32)).map_or(vec![], |n| literals.write(funcs[*n]));
            let func = places.get(&(i as u32)).map(|n| {
                let o = &outcomes[*n];
                let mut entered = entered_names(p, &examples.entered[*n]);
                entered.extend(match (&o.entered, fresh.get(&o.key)) {
                    (Some(now), _) => entered_names(p, now),
                    (None, Some((_, now))) => now.clone(),
                    // Only the last run knows it.
                    (None, None) => before.get(&name[..]).map_or(vec![], |f| f.entered.clone()),
                });
                entered.sort_unstable();
                entered.dedup();
                OldFunc { has_examples: !p.funcs[funcs[*n] as usize].examples.is_empty(), key: o.key, result: o.bytes.as_deref(), entered, literals: &of_func }
            });
            OldItem {
                name,
                own: own_hash(&p.text[at.start as usize..at.end as usize], func.is_some()),
                hash: hashes.all[i],
                names: named(p, hashes, i, file),
                func,
            }.write(&mut blobs[file]);
        }
        write_counts(&mut blobs, &counts);
        blobs
    }

    /// The same for `make`, which needs to know only what names what, for the next mistake.
    fn names_of_items(&self, p: &Program) -> Vec<Vec<u8>> {
        let mut blobs = vec![vec![]; self.complete.len()];
        let mut counts = vec![0u32; self.complete.len()];
        let complete = &self.complete;
        let hashes = hashes(p, self.opts.jobs, &|i| (!complete[p.file_at(p.items[i].1.start) as usize]).then_some(0));
        let functions: HashSet<u32> = hashes.functions.iter().copied().collect();
        for (i, (name, at)) in p.items.iter().enumerate() {
            let file = p.file_at(at.start) as usize;
            if !self.complete[file] {
                continue;
            }
            if counts[file] == 0 {
                blobs[file].extend([0; 4]);
            }
            counts[file] += 1;
            let own = own_hash(&p.text[at.start as usize..at.end as usize], functions.contains(&(i as u32)));
            OldItem { name, own, hash: 0, names: named(p, &hashes, i, file), func: None }.write(&mut blobs[file]);
        }
        write_counts(&mut blobs, &counts);
        blobs
    }

    /// The files of the next index, without the results.
    fn records<'x>(&'x self, p: &'x Program, blobs: &'x [Vec<u8>]) -> Vec<OldFile<'x>> {
        let mut records: Vec<OldFile<'x>> = (0..self.complete.len()).map(|i| {
            let (file, facts, known) = (&self.files.all[i], &self.facts[i], self.known(i));
            let record = OldFile {
                name: &file.name,
                head: known.map_or_else(|| file.head().unwrap_or_default(), |k| k.head),
                stamp: file.stamp,
                hash: file.hash,
                uses: file.found.iter().flatten().copied().collect(),
                shown: &facts.shown,
                declared: facts.declared,
                key: self.keys[i],
                names: self.names[i],
                runs_always: false,
                has_reports: false,
                functions: 0,
                inputs: 0,
                types: vec![],
                waiting: vec![],
                parts: &[],
                // A file without declarations has no blob.
                items: if blobs[i].is_empty() { &[0; 4] } else { &blobs[i] },
                parsed: OnceCell::new(),
            };
            match known.filter(|_| !self.complete[i]) {
                Some(k) => OldFile { has_reports: k.has_reports, functions: k.functions, inputs: k.inputs, types: k.types.clone(), waiting: k.waiting.clone(), items: k.items, ..record },
                None => record,
            }
        }).collect();
        for f in p.funcs[..p.declared as usize].iter().filter(|f| f.waits) {
            let file = p.file_at(f.span.start) as usize;
            if self.complete[file] {
                records[file].waiting.push(&f.name);
            }
        }
        records
    }

    /// Adds the results of the functions in complete files.
    fn add_results<'x>(&self, p: &'x Program, funcs: &[u32], examples: &Examples, outcomes: &[Outcome], records: &mut [OldFile<'x>]) {
        let file_of = |func: u32| p.file_at(p.funcs[func as usize].span.start) as usize;
        for (func, o) in funcs.iter().zip(outcomes) {
            let (f, record) = (&p.funcs[*func as usize], &mut records[file_of(*func)]);
            record.functions += 1;
            record.inputs += o.result.1;
            record.runs_always |= o.bytes.is_none();
            record.has_reports |= !o.result.0.is_empty();
            if !f.type_params.is_empty() {
                record.types.push(f.type_params.iter().map(String::as_str).collect());
            }
        }
        examples.found.iter().for_each(|f| records[file_of(f.func)].runs_always = true);
    }

    /// The part of the next index that is for files.
    fn index(&self, records: &[OldFile], copies: [u32; 2]) -> Vec<u8> {
        let mut out = vec![0; 4];
        out.extend(self.opts.seed.to_le_bytes());
        write_text(&self.opts.file, &mut out);
        copies.iter().for_each(|count| write_number(*count, &mut out));
        write_number(records.len() as u32, &mut out);
        records.iter().for_each(|r| r.write(&mut out));
        let size = out.len() as u32 - 4;
        out[..4].copy_from_slice(&size.to_le_bytes());
        out
    }
}

/// Everything that an item in this file names.
fn named(p: &Program, hashes: &Hashes, item: usize, file: usize) -> Vec<Named> {
    let uses = &p.files[file].uses;
    let line = |prefix: Option<&str>| prefix.and_then(|prefix| uses.iter().position(|u| u.prefix == prefix)).map_or(OWN, |line| line as u32);
    hashes.named_by(item).map(|(prefix, item)| (line(prefix), short(&p.items[item as usize].0))).collect()
}

/// Writes the number of items before them.
fn write_counts(blobs: &mut [Vec<u8>], counts: &[u32]) {
    for (blob, count) in blobs.iter_mut().zip(counts).filter(|(_, count)| **count > 0) {
        blob[..4].copy_from_slice(&count.to_le_bytes());
    }
}

/// The counts for the last line, without the reports.
fn checked_of(records: &[OldFile]) -> Checked {
    let sum = |count: fn(&OldFile) -> u64| records.iter().map(count).sum::<u64>();
    let lists: Vec<Vec<String>> = records.iter().flat_map(|r| &r.types).map(|list| list.iter().map(|t| t.to_string()).collect()).collect();
    Checked {
        reports: vec![],
        functions: sum(|r| r.functions.into()) as usize,
        files: records.len(),
        // Only a check without generated inputs prints it, and that one does not come here.
        examples: 0,
        inputs: sum(|r| r.inputs),
        types: types_in(lists.iter().map(Vec::as_slice).collect()),
        gone: None,
    }
}

/// The functions as the index has them, each once. A copy for other types counts as the declared one.
fn entered_names(p: &Program, funcs: &[u32]) -> Vec<Entered> {
    let names = funcs.iter().filter_map(|f| p.function_at(p.funcs[*f as usize].span)).map(|f| {
        let func = &p.funcs[f as usize];
        (short(p.path_at(func.span.start)), short(&func.name))
    });
    names.collect::<HashSet<_>>().into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn facts_of(text: &str) -> Facts {
        facts(&parse(&Source::new("t.vet", text)).expect("it parses"), 0, false)
    }

    /// What another file can see of a file, and what it cannot.
    #[test]
    fn a_hash_of_declarations_has_all_that_another_file_can_need() {
        let text = "pub const MAX = 3;\n\npub struct Row {\n  n: Int,\n}\n\npub error Bad {\n  Low,\n}\n\nfn own(n: Int) -> Int {\n  return n;\n}\n\nfn shown(n: Int) -> Bool {\n  return n > 1;\n}\n\npub fn size(n: Int) -> Int\n  requires shown(n)\n  example size(2) == 2\n{\n  return own(n);\n}\n\npub fn first<T>(read items: List<T>) -> Int {\n  return len(items);\n}\n";
        let first = facts_of(text).declared;
        for (old, new, is_same) in [
            ("return own(n)", "return own(n + 1)", true),
            ("size(2) == 2", "size(3) == 3", true),
            ("return n;", "return 2;", true),
            ("fn own(n: Int)", "fn own(m: Int)", true),
            ("  n: Int,", "  n: Int, // new", true),
            ("MAX = 3", "MAX = 4", false),
            ("  n: Int,", "  m: Int,", false),
            ("  Low,", "  High,", false),
            ("fn shown(n: Int)", "fn shown(m: Int)", false),
            ("requires shown(n)", "requires !shown(n)", false),
            ("pub fn size(n: Int)", "pub fn size(take n: Int)", false),
            ("pub fn size", "fn size", false),
            ("return len(items)", "return len(items) + 1", false),
        ] {
            assert!(text.contains(old), "{old}");
            assert_eq!(facts_of(&text.replace(old, new)).declared == first, is_same, "{old} -> {new}");
        }
    }

    /// The key of a file has the keys of the files that its declarations name, and no others.
    #[test]
    fn a_key_has_the_files_that_declarations_name() {
        let key = |shown: bool, prefix: &str, far: u128| key_of_file(1, [(shown, prefix, "far.vet", far)].into_iter());
        assert_ne!(key(true, "a", 2), key_of_file(1, [(true, "a", "other.vet", 2)].into_iter()));
        assert_eq!(key(false, "a", 2), key(false, "b", 3));
        assert_ne!(key(true, "a", 2), key(false, "a", 2));
        assert_ne!(key(true, "a", 2), key(true, "a", 3));
        assert_ne!(key(true, "a", 2), key(true, "b", 2));
        assert_ne!(key_of_file(1, std::iter::empty()), key_of_file(2, std::iter::empty()));
    }

    /// The cache finds damage before this. But an index that is not right must not stop `vet`, and
    /// one that ends too early is none.
    #[test]
    fn a_damaged_index_is_none_or_stops_nothing() {
        let item = |name, func| OldItem { name, own: 1, hash: 2, names: vec![(OWN, 3), (0, 4)], func };
        let func = OldFunc { has_examples: true, key: 5, result: Some(b"ab"), entered: vec![(6, 7)], literals: &[1, 2] };
        let mut items = vec![];
        items.extend(2u32.to_le_bytes());
        item("f", Some(func)).write(&mut items);
        item("S", None).write(&mut items);
        let stamp = Stamp { id: (1, 2), size: 3, modified: -4, changed: 5 };
        let file = |name, uses: Vec<usize>, shown| OldFile { name, head: "use a;", stamp: Some(stamp), hash: 8, uses, shown, declared: 9, key: 10, names: 11, runs_always: true, has_reports: false, functions: 12, inputs: 14, types: vec![vec!["T", "U"]], waiting: vec!["f"], parts: b"cd", items: &items, parsed: OnceCell::new() };
        let mut bytes = vec![];
        bytes.extend(15u64.to_le_bytes());
        write_text("main.vet", &mut bytes);
        [16, 17, 2].iter().for_each(|n| write_number(*n, &mut bytes));
        file("a.vet", vec![], &[]).write(&mut bytes);
        file("main.vet", vec![0], &[1]).write(&mut bytes);

        let old = Old::read(&bytes).expect("it is right");
        assert_eq!((old.seed, old.start, old.copies, old.files.len()), (15, "main.vet", [16, 17], 2));
        let f = &old.files[1];
        assert_eq!((f.name, f.head, f.stamp == Some(stamp), f.hash, &f.uses[..], f.shown), ("main.vet", "use a;", true, 8, &[0][..], &[1][..]));
        assert_eq!((f.declared, f.key, f.names, f.runs_always, f.has_reports), (9, 10, 11, true, false));
        assert_eq!((f.functions, f.inputs, &f.types, &f.waiting, f.parts), (12, 14, &vec![vec!["T", "U"]], &vec!["f"], &b"cd"[..]));
        let items = f.items().expect("they are right");
        let first = items[0].func.as_ref().expect("a function");
        assert_eq!((items[0].name, items[0].own, items[0].hash, &items[0].names[..], items[1].func.is_none()), ("f", 1, 2, &[(OWN, 3), (0, 4)][..], true));
        assert_eq!((first.has_examples, first.key, first.result, &first.entered[..], first.literals), (true, 5, Some(&b"ab"[..]), &[(6, 7)][..], &[1, 2][..]));
        // The `use` line 0 is not there.
        assert!(old.files[0].items().is_none());

        for end in 0..bytes.len() {
            assert!(Old::read(&bytes[..end]).is_none(), "{end}");
            for bit in [1, 0x80] {
                let mut damaged = bytes.clone();
                damaged[end] ^= bit;
                let all = Old::read(&damaged).map_or(0, |old| old.files.iter().map(|f| f.items().map_or(0, <[_]>::len)).sum());
                assert!(all < 1000);
            }
        }
    }
}
