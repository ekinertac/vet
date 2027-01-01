// The results of `vet check` for functions that did not change since an earlier check, so that
// only the others run again. The output is the same as without them, byte for byte.
//
// Called by: `verify.rs`, for the generated inputs of each function. `cli.rs` opens the store.
// Depends on: `cache.rs` for the folder and safe writing, `verify.rs` (`Found`), `report.rs`
// (`Kept`), `typed.rs` (`Program::items`), `files.rs` (`Use`), `parallel.rs`, and `build.rs` for
// the version.
// Related: `tests/store.rs` for one file and `tests/store_files.rs` for several.
//
// What a result depends on, and so what its key holds:
// - The behaviour hash of the function: its text, each type and constant that it names, and the
//   behaviour of each function that it calls. See `behaviours`.
// - The seed, and the arguments that the function got while the examples ran, in their order.
//   The arguments themselves and not the code that made them, so another caller changes
//   nothing if it passes the same.
// - The keys of each run (`keys.rs`). They need no entry of their own, because they follow from
//   the two above: from the seed, and from whether the function reaches `wait_byte` and the
//   numbers in its source and in that of the functions that it calls.
// - The version of Vet, which is in the name of the index.
// - Only for a result with reports of a program with several files: the names that the files give
//   each other, and their paths. See `names_in_files`. A result without a report has no text, so
//   a new `use` line or a moved file runs only the functions with reports again.
//
// What is not remembered: the examples run in each check, because they give those arguments. All
// that looks at the whole program is made new each time from the results: one report for equal
// bugs, their order, the counts and the last line. `Found` says which names and places are open.
//
// Constraints:
// - A dependency too many costs time, and a missing one gives a wrong report. So a function
//   depends on everything whose name stands anywhere in its text, also as the name of a field
//   or in a comment. No stage of the compiler can read a name that is not there.
// - Two files can declare the same name, and a prefix can lead to another file tomorrow. So a
//   name of another file counts with its prefix and with the hash of what stands there now.
// - Nothing from an index is trusted: each count and each place is checked, and an entry that is
//   not right is like one that is missing. `Cache` finds damage of the file before that.
// - There is one index for each start file, because a file for each function would take longer
//   to read than all the rest. Two `vet check` at the same time can lose results of each
//   other, because the last one to write wins. That only costs time.
// - Nothing tells the user that a result was remembered.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::Range;
use std::path::Path;

use crate::cache::{hash, key, Cache};
use crate::lexer::{one_line, Span};
use crate::parallel;
use crate::report::{Created, Kept, Report, Severity};
use crate::typed::Program;
use crate::uses::AT_THE_TOP;
use crate::value::Value;
use crate::verify::Found;

/// Changes with the source of the compiler. See `build.rs`.
pub const VERSION: &str = env!("VET_BUILD");

/// What the generated inputs of one function found, and how many of them ran.
pub type Ran = (Vec<Found>, u64);

// ---------------------------------------------------------------- behaviour

/// A declaration while the hashes are made.
struct Node<'a> {
    /// The hash of what it says itself.
    own: u128,
    /// The declarations of its own file that it names.
    names: Vec<u32>,
    /// Those of other files, with the prefix that it writes. The files can have equal names, so
    /// the hash of `l.step` and `r.step` must say which one is which.
    others: Vec<(&'a str, u32)>,
}

/// What the names in one file mean.
#[derive(Default)]
struct Scope<'a> {
    /// Its declarations, by their places in `Program::items`.
    own: HashMap<&'a str, u32>,
    /// The file of each prefix.
    files: HashMap<&'a str, usize>,
}

/// The first place from `i` on that is no space and no comment. The parser takes both between
/// a prefix and its name.
fn behind_spaces(bytes: &[u8], mut i: usize) -> usize {
    loop {
        match bytes.get(i..).unwrap_or_default() {
            [b' ' | b'\t' | b'\r' | b'\n', ..] => i += 1,
            [b'/', b'/', ..] => i += bytes[i..].iter().take_while(|b| **b != b'\n').count(),
            _ => return i,
        }
    }
}

/// The declared names in a text of the file `file`, each once: those of its own file and, with
/// their prefix, those of others.
fn names<'a>(text: &'a str, file: usize, scopes: &[Scope]) -> (Vec<u32>, Vec<(&'a str, u32)>) {
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let bytes = text.as_bytes();
    let word = |start: usize| &text[start..start + bytes[start..].iter().take_while(|b| is_word(**b)).count()];
    let scope = &scopes[file];
    let (mut found, mut others, mut i) = (vec![], vec![], 0);
    while i < bytes.len() {
        // Only one digit at a time: for the lexer, `1foo` is `1` and `foo`.
        if !is_word(bytes[i]) || bytes[i].is_ascii_digit() {
            i += 1;
            continue;
        }
        let name = word(i);
        i += name.len();
        found.extend(scope.own.get(name));
        // The search goes on directly behind the prefix, so the name also counts as one of its
        // own file. That is one too many, and never one too few.
        if let Some(other) = scope.files.get(name) {
            let dot = behind_spaces(bytes, i);
            if bytes.get(dot) == Some(&b'.') {
                others.extend(scopes[*other].own.get(word(behind_spaces(bytes, dot + 1))).map(|n| (name, *n)));
            }
        }
    }
    found.sort_unstable();
    found.dedup();
    others.sort_unstable();
    others.dedup();
    (found, others)
}

/// The behaviour hash of each declared function: two programs in which it is equal give the same
/// run for the same arguments.
///
/// A type counts without its comments, and a constant with its value, so that not each change
/// there runs all users again. A copy of a function with type parameters needs no entry: its
/// text is that of the declared one, and the types come from its callers.
pub fn behaviours(p: &Program, jobs: usize) -> Vec<u128> {
    // A tree without files is like one file.
    let mut scopes: Vec<Scope> = vec![];
    scopes.resize_with(p.files.len().max(1), Scope::default);
    for (scope, file) in scopes.iter_mut().zip(&p.files) {
        scope.files = file.uses.iter().filter_map(|u| Some((u.prefix.as_str(), u.file? as usize))).collect();
    }
    for (i, (name, at)) in p.items.iter().enumerate() {
        scopes[p.file_at(at.start) as usize].own.insert(name, i as u32);
    }
    let functions: Vec<u32> = p.funcs[..p.declared as usize].iter().map(|f| scopes[p.file_at(f.span.start) as usize].own[f.name.as_str()]).collect();
    let mut is_function = vec![false; p.items.len()];
    functions.iter().for_each(|f| is_function[*f as usize] = true);
    let nodes = parallel::map(jobs, p.items.len(), |i| {
        let (name, at) = &p.items[i];
        let text = &p.text[at.start as usize..at.end as usize];
        if let Some(c) = p.const_named(name, *at) {
            return Node { own: hash(&[b"const", name.as_bytes(), format!("{:?} {}", c.value, c.is_char).as_bytes()]), names: vec![], others: vec![] };
        }
        let (mut names, mut others) = names(text, p.file_at(at.start) as usize, &scopes);
        if is_function[i] {
            return Node { own: hash(&[b"fn", text.as_bytes()]), names, others };
        }
        // A field can have the name of a function, but no type needs one.
        names.retain(|n| !is_function[*n as usize]);
        others.retain(|(_, n)| !is_function[*n as usize]);
        Node { own: hash(&[b"type", one_line(text).as_bytes()]), names, others }
    });
    let all = with_names(&nodes);
    functions.into_iter().map(|f| all[f as usize]).collect()
}

/// For each node one hash of itself and of all that it reaches. Nodes that name each other in a
/// circle have one hash together, and then each its own from that.
///
/// This is Tarjan's search for circles. It gives each one after those that it needs. It has its own
/// stack, because a chain of calls can be as long as the file.
fn with_names(nodes: &[Node]) -> Vec<u128> {
    const NEW: u32 = u32::MAX;
    let mut done = vec![0; nodes.len()];
    // When the search came to each node, and the earliest open one that it reaches.
    let (mut order, mut lowest) = (vec![NEW; nodes.len()], vec![NEW; nodes.len()]);
    let mut is_open = vec![false; nodes.len()];
    let (mut open, mut path, mut count) = (vec![], vec![], 0);
    for first in 0..nodes.len() {
        if order[first] != NEW {
            continue;
        }
        path.push((first, 0));
        while let Some((node, next)) = path.last_mut() {
            let (n, i) = (*node, *next);
            *next += 1;
            if i == 0 {
                (order[n], lowest[n]) = (count, count);
                count += 1;
                is_open[n] = true;
                open.push(n);
            }
            let Node { names, others, .. } = &nodes[n];
            let name = names.get(i).or_else(|| others.get(i - names.len()).map(|(_, name)| name));
            if let Some(name) = name.map(|name| *name as usize) {
                if order[name] == NEW {
                    path.push((name, 0));
                } else if is_open[name] {
                    lowest[n] = lowest[n].min(order[name]);
                }
                continue;
            }
            path.pop();
            if let Some((before, _)) = path.last() {
                lowest[*before] = lowest[*before].min(lowest[n]);
            }
            if lowest[n] == order[n] {
                let from = open.iter().rposition(|m| *m == n).expect("it is open");
                let circle = open.split_off(from);
                // All that these name is done, or it is in the circle and still open.
                finish(nodes, &circle, &is_open, &mut done);
                circle.iter().for_each(|m| is_open[*m] = false);
            }
        }
    }
    done
}

/// Hashes one circle, which is mostly a single node. The hashes are sorted, because the place of
/// a function in the file is no part of what it does. Each one holds its name. A circle is always
/// inside one file, so a prefix means the same for all of it.
fn finish(nodes: &[Node], circle: &[usize], is_open: &[bool], done: &mut [u128]) {
    let bytes = |mut hashes: Vec<u128>| -> Vec<u8> {
        hashes.sort_unstable();
        hashes.dedup();
        hashes.into_iter().flat_map(u128::to_le_bytes).collect()
    };
    let own = bytes(circle.iter().map(|m| nodes[*m].own).collect());
    let others = bytes(circle.iter().flat_map(|m| &nodes[*m].names).map(|n| *n as usize).filter(|n| !is_open[*n]).map(|n| done[n]).collect());
    let far = bytes(circle.iter().flat_map(|m| &nodes[*m].others).map(|(prefix, n)| hash(&[prefix.as_bytes(), &done[*n as usize].to_le_bytes()])).collect());
    let together = hash(&[&own, &others, &far]).to_le_bytes();
    for m in circle {
        done[*m] = hash(&[&together, &nodes[*m].own.to_le_bytes()]);
    }
}

/// For each file a hash of all that the names in a report about its functions depend on: its path as
/// the command shows it, its prefixes, and the same of each file that it uses. A report writes
/// `p.Token`, `part.Token` or `a/part.Token` for one type, and no function says which.
fn names_in_files(p: &Program) -> Vec<u128> {
    let mut all: Vec<u128> = vec![];
    for file in &p.files {
        // A used file stands before its users.
        let uses: Vec<u8> = file.uses.iter().flat_map(|u| hash(&[u.prefix.as_bytes(), &u.file.map_or(0, |f| all[f as usize]).to_le_bytes()]).to_le_bytes()).collect();
        all.push(hash(&[file.path().as_bytes(), &uses]));
    }
    all
}

// ---------------------------------------------------------------- the key

/// The value without the places that made it. `==` of Vet is not enough: -0.0 and 0.0 are
/// different inputs.
fn write_value(v: &Value, out: &mut Vec<u8>) {
    let kind = match v {
        Value::Int(..) => 0,
        Value::Float(..) => 1,
        Value::Bool(..) => 2,
        Value::Text(..) => 3,
        Value::Array(_) => 4,
        Value::List(..) => 5,
        Value::Struct(_) => 6,
        Value::Enum { .. } => 7,
        Value::Unit => 8,
    };
    out.push(kind);
    match v {
        Value::Int(n, _) => out.extend(n.to_le_bytes()),
        Value::Float(f, _) => out.extend(f.to_bits().to_le_bytes()),
        Value::Bool(b, _) => out.push(u8::from(*b)),
        Value::Text(t, _) => write_text(t.as_str(), out),
        Value::Enum { variant, .. } => write_number(*variant, out),
        Value::Array(_) | Value::List(..) | Value::Struct(_) | Value::Unit => {}
    }
    write_number(v.parts().len() as u32, out);
    v.parts().iter().for_each(|part| write_value(part, out));
}

fn key_of(behaviour: u128, seed: u64, calls: &[Vec<Value>]) -> u128 {
    let mut arguments = vec![];
    for call in calls {
        write_number(call.len() as u32, &mut arguments);
        call.iter().for_each(|v| write_value(v, &mut arguments));
    }
    hash(&[&behaviour.to_le_bytes(), &seed.to_le_bytes(), &arguments])
}

// ---------------------------------------------------------------- the form of a result

fn write_number(n: u32, out: &mut Vec<u8>) {
    out.extend(n.to_le_bytes());
}

/// A text of 4 GiB does not fit into the source or into a report.
fn write_text(text: &str, out: &mut Vec<u8>) {
    write_number(text.len() as u32, out);
    out.extend(text.as_bytes());
}

fn write_span(at: &Span, out: &mut Vec<u8>) {
    write_number(at.start, out);
    write_number(at.end, out);
}

fn write_option(text: Option<&str>, out: &mut Vec<u8>) {
    out.push(u8::from(text.is_some()));
    write_text(text.unwrap_or(""), out);
}

/// All codes that a run with a generated input can give. A report holds a text that lives
/// forever, and this is where it comes from.
const CODES: [&str; 16] = ["R001", "R002", "R003", "R004", "R006", "R007", "R009", "R010", "R012", "R013", "R014", "R015", "R017", "N001", "N002", "N003"];

const SEVERITIES: [Severity; 3] = [Severity::Error, Severity::Warning, Severity::Note];

/// `None` for a report that has no form here. Then the function runs in each check.
fn write_result((found, ran): &Ran) -> Option<Vec<u8>> {
    let mut out = ran.to_le_bytes().to_vec();
    write_number(found.len() as u32, &mut out);
    for f in found {
        // Without `..`, so that nobody adds a field and forgets it here.
        let Found { report, severity: _, func: _, from_example, is_own } = f;
        let Kept { report, funcs } = report;
        let Report { code, severity, message, at, func, values, types, created, output, blame, fix, replay } = report;
        debug_assert!(CODES.contains(code), "{code} is not in the list");
        // Only an example has an output to compare, and examples are not remembered.
        // A new `use` line has a name that is free in the whole file, and no key holds that text.
        if *from_example || !output.is_empty() || fix.as_ref().is_some_and(|fix| fix.contains(AT_THE_TOP)) {
            return None;
        }
        out.push(CODES.iter().position(|c| c == code)? as u8);
        out.push(SEVERITIES.iter().position(|s| s == severity)? as u8);
        out.push(u8::from(*is_own));
        write_text(message, &mut out);
        write_span(at, &mut out);
        write_number(values.len() as u32, &mut out);
        for (name, value) in values {
            write_text(name, &mut out);
            write_text(value, &mut out);
        }
        match created {
            None => out.push(0),
            Some(Created::Input { func, at }) => {
                out.push(1);
                write_text(func, &mut out);
                write_span(at, &mut out);
            }
            Some(Created::At { func, span }) => {
                out.push(2);
                write_text(func, &mut out);
                write_span(span, &mut out);
            }
        }
        for text in [func, types, blame, fix, replay] {
            write_option(text.as_deref(), &mut out);
        }
        write_number(funcs.len() as u32, &mut out);
        funcs.iter().for_each(|name| write_text(name, &mut out));
    }
    Some(out)
}

/// Reads what the functions above write. `None` at the first thing that cannot be right.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, count: usize) -> Option<&'a [u8]> {
        let (bytes, rest) = self.0.split_at_checked(count)?;
        self.0 = rest;
        Some(bytes)
    }

    fn byte(&mut self) -> Option<usize> {
        self.bytes(1).map(|b| usize::from(b[0]))
    }

    fn number(&mut self) -> Option<u32> {
        self.bytes(4)?.try_into().ok().map(u32::from_le_bytes)
    }

    fn long(&mut self) -> Option<u64> {
        self.bytes(8)?.try_into().ok().map(u64::from_le_bytes)
    }

    fn text(&mut self) -> Option<String> {
        let size = self.number()? as usize;
        std::str::from_utf8(self.bytes(size)?).ok().map(str::to_string)
    }

    fn option(&mut self) -> Option<Option<String>> {
        let is_some = self.byte()? == 1;
        self.text().map(|text| is_some.then_some(text))
    }

    fn span(&mut self) -> Option<Span> {
        Some(Span { start: self.number()?, end: self.number()? })
    }

    /// So many items. The number can be wrong, so it asks for no memory before the items come.
    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let count = self.number()?;
        let mut all = vec![];
        for _ in 0..count {
            all.push(item(self)?);
        }
        Some(all)
    }

    /// What `func` found, for a source of `size` bytes where the functions start at `starts`.
    fn result(&mut self, func: u32, starts: &HashMap<Cow<str>, u32>, size: u32) -> Option<Ran> {
        let ran = self.long()?;
        let mut found = self.list(|r| r.found(func))?;
        (self.0.is_empty() && found.iter_mut().all(|f| f.report.fits(starts, size))).then_some((found, ran))
    }

    fn found(&mut self, func: u32) -> Option<Found> {
        let code = CODES.get(self.byte()?)?;
        let severity = *SEVERITIES.get(self.byte()?)?;
        let is_own = self.byte()? == 1;
        let message = self.text()?;
        let at = self.span()?;
        let values = self.list(|r| Some((r.text()?, r.text()?)))?;
        let created = match self.byte()? {
            0 => None,
            1 => Some(Created::Input { func: self.text()?, at: self.span()? }),
            2 => Some(Created::At { func: self.text()?, span: self.span()? }),
            _ => return None,
        };
        let (name, types, blame, fix, replay) = (self.option()?, self.option()?, self.option()?, self.option()?, self.option()?);
        let funcs = self.list(Reader::text)?;
        let report = Report { code, severity, message, at, func: name, values, types, created, output: vec![], blame, fix, replay };
        Some(Found { report: Kept { report, funcs }, severity, func, from_example: false, is_own })
    }
}

// ---------------------------------------------------------------- the index

/// How many results an index keeps for each function of the program, those of the last check
/// first. So a step back to an older text finds its results, and an index stays small.
const KEPT: usize = 2;

/// The results of one start file.
pub struct Store<'a> {
    cache: &'a Cache,
    name: String,
    /// The functions that ran in the last check, for tests.
    pub ran: RefCell<Vec<String>>,
}

/// The name of the index in the cache, for the real path of the start file.
pub fn entry_name(version: &str, file: &Path) -> String {
    key(&[b"check index", version.as_bytes(), file.as_os_str().as_encoded_bytes()])
}

/// The entries of an index: a key, the size, and a result.
struct Index<'a> {
    entries: Vec<(u128, &'a [u8])>,
    places: HashMap<u128, usize>,
}

impl<'a> Index<'a> {
    fn new(bytes: &'a [u8]) -> Index<'a> {
        let mut r = Reader(bytes);
        let mut entry = || {
            let key = u128::from_le_bytes(r.bytes(16)?.try_into().ok()?);
            let size = r.number()? as usize;
            Some((key, r.bytes(size)?))
        };
        let entries: Vec<(u128, &[u8])> = std::iter::from_fn(&mut entry).collect();
        let places = entries.iter().enumerate().map(|(i, (key, _))| (*key, i)).collect();
        Index { entries, places }
    }

    /// The first of the two entries that `read` accepts. If only the first one counted, one that
    /// does not fit would hide the other, and the function would run in each check.
    fn find(&self, keys: [u128; 2], read: impl Fn(&'a [u8]) -> Option<Ran>) -> Option<(Ran, (u128, &'a [u8]))> {
        keys.iter().filter_map(|key| self.places.get(key)).find_map(|i| Some((read(self.entries[*i].1)?, self.entries[*i])))
    }
}

impl<'a> Store<'a> {
    /// `None` if there is no cache, or no path that is the same in the next check.
    pub fn open(cache: &'a Cache, version: &str, file: &Path) -> Option<Store<'a>> {
        let file = file.canonicalize().ok().filter(|_| cache.is_open())?;
        Some(Store { cache, name: entry_name(version, &file), ran: RefCell::default() })
    }

    /// The result of each function in `funcs`, remembered or from `run`. `calls` has the
    /// arguments from examples for each function of the program.
    pub(crate) fn results(&self, p: &Program, funcs: Range<u32>, seed: u64, calls: &[Vec<Vec<Value>>], jobs: usize, run: impl Fn(u32) -> Ran + Sync) -> Vec<Ran> {
        let behaviours = behaviours(p, jobs);
        // A program with one file has no names of other files, and all its results have one key.
        let names = if p.files.len() < 2 { vec![] } else { names_in_files(p) };
        // The key of a result without a report, and of one with reports.
        let keys: Vec<[u128; 2]> = funcs.clone().map(|f| {
            let key = key_of(behaviours[f as usize], seed, &calls[f as usize]);
            let file = p.file_at(p.funcs[f as usize].span.start) as usize;
            [key, names.get(file).map_or(key, |names| hash(&[&key.to_le_bytes(), &names.to_le_bytes()]))]
        }).collect();
        let bytes = self.cache.get(&self.name).unwrap_or_default();
        let index = Index::new(&bytes);
        let (starts, size) = (p.function_starts(), p.text.len() as u32);
        // Each with its entry: the old one, or the bytes of a new one.
        let results = parallel::map(jobs, keys.len(), |i| {
            let func = funcs.start + i as u32;
            let known = index.find(keys[i], |bytes| Reader(bytes).result(func, &starts, size));
            known.map(|(result, entry)| (result, Ok(entry))).unwrap_or_else(|| {
                let result = run(func);
                let bytes = write_result(&result);
                (result, Err(bytes))
            })
        });
        let ran = |i: usize| results[i].1.is_err();
        *self.ran.borrow_mut() = (0..keys.len()).filter(|i| ran(*i)).map(|i| p.full_name(&p.funcs[funcs.start as usize + i]).into_owned()).collect();
        if (0..keys.len()).any(ran) {
            let now = keys.iter().zip(&results).filter_map(|(keys, ((found, _), entry))| match entry {
                Ok(old) => Some(*old),
                Err(new) => Some((keys[usize::from(!found.is_empty())], new.as_deref()?)),
            });
            self.write(now, &index, KEPT * p.declared as usize);
        }
        results.into_iter().map(|(result, _)| result).collect()
    }

    /// Writes the results of this check, and then older ones up to `most` in all.
    fn write<'b>(&self, now: impl Iterator<Item = (u128, &'b [u8])>, old: &Index<'b>, most: usize) {
        let mut out = vec![];
        let mut is_there = std::collections::HashSet::new();
        for (key, result) in now.chain(old.entries.iter().copied()) {
            if is_there.len() < most && is_there.insert(key) {
                out.extend(key.to_le_bytes());
                write_number(result.len() as u32, &mut out);
                out.extend(result);
            }
        }
        self.cache.put(&self.name, &out);
        self.cache.clean();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::NOWHERE;

    /// No example of `tests/store.rs` differs only in one of these.
    #[test]
    fn a_key_holds_each_float_and_each_variant() {
        let key = |v: Value| key_of(1, 0, &[vec![v]]);
        let float = |f: f64| key(Value::Float(f, NOWHERE));
        assert_eq!(float(1.5), float(1.5));
        assert_ne!(float(1.5), float(2.5));
        assert_ne!(float(0.0), float(-0.0));
        let variant = |variant: u32| key(Value::Enum { variant, fields: vec![] });
        assert_eq!(variant(1), variant(1));
        assert_ne!(variant(0), variant(1));
    }

    /// Else the function would run in each check, and the index would be written each time.
    #[test]
    fn an_entry_that_does_not_fit_does_not_hide_the_second_one() {
        let right = write_result(&(vec![], 250)).expect("it has a form");
        let mut bytes = vec![];
        for (key, result) in [(1u128, &right[..3]), (2, &right[..])] {
            bytes.extend(key.to_le_bytes());
            write_number(result.len() as u32, &mut bytes);
            bytes.extend(result);
        }
        let index = Index::new(&bytes);
        let find = |keys| index.find(keys, |bytes| Reader(bytes).result(0, &HashMap::new(), 0)).map(|((_, ran), (key, _))| (ran, key));
        assert_eq!(find([1, 2]), Some((250, 2)));
        assert_eq!(find([2, 1]), Some((250, 2)));
        assert_eq!(find([1, 3]), None);
    }

    #[test]
    fn names_are_found_as_the_lexer_reads_them() {
        let own = HashMap::from([("foo", 0), ("_a1", 1), ("b", 2)]);
        let scopes = [Scope { own, files: HashMap::from([("l", 1), ("r", 2)]) }, Scope { own: HashMap::from([("foo", 3), ("c", 4)]), ..Scope::default() }, Scope { own: HashMap::from([("foo", 5)]), ..Scope::default() }];
        for (text, found) in [("1foo", &[0][..]), ("12_a1 b", &[1, 2]), ("foo1 xfoo foo_", &[]), ("(foo)", &[0]), ("c", &[]), ("b.c", &[2])] {
            assert_eq!(names(text, 0, &scopes), (found.to_vec(), vec![]), "{text}");
        }
        for (text, found) in [("l.c", &[("l", 4)][..]), ("l.c(l.c, r.c)", &[("l", 4)]), ("l // x.\n\t.// y\r\n c", &[("l", 4)]), ("l c", &[]), ("l", &[]), ("l //", &[]), ("l.", &[]), ("x.l.c", &[("l", 4)]), ("xl.c", &[])] {
            assert_eq!(names(text, 0, &scopes), (vec![], found.to_vec()), "{text}");
        }
        assert_eq!(names("r.foo+l.foo", 0, &scopes), (vec![0], vec![("l", 3), ("r", 5)]));
    }
}
