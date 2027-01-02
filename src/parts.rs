// Splits the C text of a program into parts for a quick build, so that a change of one
// function changes the text of one part. Clang then builds only this part again.
//
// Called by: `quick.rs`, for all files of a program, and `skip.rs`, for those that a change reaches.
// Depends on: `emit_c.rs` for the code of each type and function, and `parallel.rs`.
//
// How a part stays the same when something else changes:
// - The parts have no list of members. A function begins a new part if the hash of its name
//   says so (`BEGINS`), so a new or a removed function moves nothing but its neighbours.
// - Each part has its own `Emitter`, so its temporaries count from 1.
// - Numbers of types and functions in names, such as the 5 in `eq5`, become a hash of
//   the type or of the name (`stable`). This happens here in the finished text, so the
//   emitter needs no second way to write each name.
// - A line number in a report counts from the first line of a group of functions. Only the
//   last part with functions of a file holds the first lines, in the table of this file, and the
//   runtime adds them: see `vet_err_str` in `runtime/vet_rt.h`. The table also has the rows for
//   R006. The last part of the start file also has `main`.
// - A part declares only what it uses: the types, down to their fields, and the functions.
//   So a changed struct or signature changes exactly the parts that need the new one.
//
// A part belongs to one file, and follows from the text of this file and the declarations of others
// (`parts_of_files`). So nothing of a file must be made again when the body of another one changes:
// - The functions of a declared type are in the file that declares it, also if nobody needs them.
// - The functions of a composed type such as `List<Int>`, and the copies of functions with type
//   parameters, are in each file that needs them. Their names have the hash of this file too.
// - A report in such a copy has a line of the file with the source. The row for it stands there.
// - Only `program_part` belongs to no file. It names the tables of all files.
// - The hash of each name includes the path of its file, so two files can declare equal names.
//
// Constraints:
// - What a part uses is read from its text, not collected by the emitter. A name that is
//   missed here is unknown to Clang, so the build stops: it cannot give a wrong program.
// - A part is complete: it needs no other file, not even a header of the system. So the text is
//   all that a cache must know about the program.
// - Two hashes that are equal for different names give two definitions of one symbol, which the
//   linker and `load.rs` refuse.

use crate::emit_c::{runtime, Emitter, Names, LINE};
use crate::lexer::{Source, Span};
use crate::parallel;
use crate::typed::{Func, Program, TExprKind, Ty, TyId};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::hash::{DefaultHasher, Hash, Hasher};

/// One of so many functions begins a new part. Small parts are fast to build, but each one is a
/// start of Clang in the first build and a file in each later one.
const BEGINS: u64 = 12;

/// What the parts use from the headers of the system. Reading those takes 4 ms for each part.
const PRELUDE: &str = "\
typedef __INT8_TYPE__ int8_t;
typedef __UINT8_TYPE__ uint8_t;
typedef __INT16_TYPE__ int16_t;
typedef __UINT16_TYPE__ uint16_t;
typedef __INT32_TYPE__ int32_t;
typedef __UINT32_TYPE__ uint32_t;
typedef __INT64_TYPE__ int64_t;
typedef __UINT64_TYPE__ uint64_t;
typedef __UINTPTR_TYPE__ uintptr_t;
typedef __SIZE_TYPE__ size_t;
typedef _Bool bool;
#define true 1
#define false 0
#define NULL ((void *)0)
#define INT64_MAX __INT64_MAX__
#define INT64_MIN (-INT64_MAX - 1)
#define SIZE_MAX __SIZE_MAX__
void *memcpy(void *restrict to, const void *restrict from, size_t size);
void *memmove(void *to, const void *from, size_t size);
double sqrt(double x);
";

/// The functions that the macro `VET_PRINTS` of the runtime makes.
const PRINTS: &str = "\
void vet_print_int(int64_t n);
void vet_print_float(double f);
void vet_print_bool(bool b);
void vet_part_int(int64_t n);
void vet_part_float(double f);
void vet_part_bool(bool b);
void vet_error_int(int64_t n);
void vet_error_float(double f);
void vet_error_bool(bool b);
";

/// 16 digits, the same for the same text in each run of this version of Vet.
fn hash(text: &str) -> String {
    let mut h = DefaultHasher::new();
    text.hash(&mut h);
    format!("{:016x}", h.finish())
}

fn begins(hash: &str) -> bool {
    u64::from_str_radix(hash, 16).is_ok_and(|n| n % BEGINS == 0)
}

// ---------------------------------------------------------------- the runtime

/// The line of a definition at the start of the runtime's lines, without the word that keeps it
/// in one file.
fn shared(line: &str) -> Option<String> {
    if let Some(rest) = line.strip_prefix("VET_STOP ") {
        return Some(format!("__attribute__((cold, noinline, noreturn)) {rest}"));
    }
    line.strip_prefix("static ").or_else(|| line.strip_prefix("VET_INLINE ")).map(str::to_string)
}

/// The C text of the runtime as a part of its own. Its functions are calls for the other
/// parts, and Clang optimizes them, so a quick program is not as slow as its own code.
pub fn runtime_part() -> String {
    let mut out = String::new();
    for line in runtime(true).lines() {
        match shared(line) {
            Some(line) => out += &line,
            // In the macro `VET_PRINTS`.
            None if line.starts_with("  static void vet_##") => out += &line.replacen("static ", "", 1),
            None => out += line,
        }
        out.push('\n');
    }
    out
}

/// The declarations for `runtime_part`, made from the same text.
fn header() -> String {
    let mut out = PRELUDE.to_string();
    let text = runtime(true);
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        if line.is_empty() || line.starts_with("//") || line.starts_with("#include") || line.starts_with("VET_PRINTS(") {
            continue;
        }
        let Some(shared) = shared(line) else {
            let is_kept = !line.starts_with("#define VET_PRINTS(");
            let mut line = line;
            loop {
                if is_kept {
                    out += line;
                    out.push('\n');
                }
                // A macro of several lines.
                match line.strip_suffix('\\').and_then(|_| lines.next()) {
                    Some(next) => line = next,
                    None => break,
                }
            }
            continue;
        };
        let end = [" {", " = "].iter().filter_map(|from| shared.find(from)).min().unwrap_or(shared.len());
        // These have types from headers of the system, and only the runtime uses them.
        if !["ucontext_t", "siginfo_t", "struct termios", "pthread_t", "sig_atomic_t"].iter().any(|ty| shared.contains(ty)) {
            let _ = writeln!(out, "extern {};", shared[..end].trim_end_matches(';'));
        }
        // The body of a function or the rows of a table. A short one is on the same line.
        if line.ends_with('{') {
            while lines.next().is_some_and(|l| !l.starts_with('}')) {}
        }
    }
    out + PRINTS
}

// ---------------------------------------------------------------- names

struct Stable {
    /// By `TyId`, by the number of the function, and by the number of the file.
    types: Vec<String>,
    funcs: Vec<String>,
    files: Vec<String>,
    /// For each type, the file that has its functions. `None` for a composed type, such as
    /// `List<Int>`: each file that needs them has its own.
    declared_in: Vec<Option<u32>>,
    /// Functions from this number on are copies, and each file has its own too.
    copies: u32,
    /// See `has_marks`.
    has_marks: bool,
}

/// Whether lines have the mark `LINE`. A program that has this strange character itself gets normal
/// line numbers, because nobody could tell the two apart. It only builds more parts again after a
/// new line, and then nothing can know the parts of a file without its text.
pub(crate) fn has_marks(p: &Program, src: &Source) -> bool {
    !src.text.contains(LINE) && !src.name.contains(LINE) && !p.files.iter().any(|f| f.name.contains(LINE))
}

impl Stable {
    fn new(p: &Program, has_marks: bool) -> Stable {
        let mut types = vec![String::new(); p.types.len()];
        for ty in 0..p.types.len() as TyId {
            Stable::hash_type(p, ty, &mut types);
        }
        // The name of a function with its types, as `first_or<Int>`.
        let full = |f: &Func| f.type_args.iter().fold(p.full_name(f).into_owned(), |name, ty| format!("{name}<{}>", types[*ty as usize]));
        let declared_in = (0..p.types.len() as TyId).map(|ty| {
            let span = match p.types[ty as usize] {
                Ty::Struct(s) => p.structs[s as usize].span,
                Ty::Enum(e) | Ty::Error(e) => p.enums[e as usize].span,
                _ => return None,
            };
            // `Option` is declared nowhere.
            (p.copy_of(ty).is_none() && span.end > 0).then(|| p.file_at(span.start))
        });
        Stable {
            funcs: p.funcs.iter().map(|f| hash(&full(f))).collect(),
            files: p.files.iter().map(|f| hash(f.path())).collect(),
            declared_in: declared_in.collect(),
            copies: p.declared,
            has_marks,
            types,
        }
    }

    /// The hash of the name of a type with the path of its file, because two files can have
    /// a type with the same name. It takes the hashes of the parts, so it is never cut.
    fn hash_type(p: &Program, ty: TyId, types: &mut [String]) {
        if !types[ty as usize].is_empty() {
            return;
        }
        let mut part = |ty: TyId| {
            Stable::hash_type(p, ty, types);
            types[ty as usize].clone()
        };
        // `Option` is declared nowhere. With the path of the first file, a new first one would change it.
        let declared = |name: &str, span: Span| if p.files.len() < 2 || span.end == 0 { name.to_string() } else { format!("{}.{name}", p.path_at(span.start)) };
        let text = match p.types[ty as usize] {
            Ty::Array { elem, len } => format!("[{}; {len}]", part(elem)),
            Ty::List { elem } => format!("List<{}>", part(elem)),
            Ty::Map { key, value } => format!("Map<{}, {}>", part(key), part(value)),
            Ty::Struct(s) => declared(p.structs[s as usize].plain_name(), p.structs[s as usize].span),
            Ty::Enum(e) | Ty::Error(e) => declared(p.enums[e as usize].plain_name(), p.enums[e as usize].span),
            // The limit decides the size. With equal names, two lists of one part that have elements of
            // another size would be one type in C.
            Ty::Limited(l) => format!("{} {}", declared(&p.limits[l as usize].name, p.limits[l as usize].span), p.limits[l as usize].stored().1),
            _ => p.stored_type_name(ty),
        };
        let args = p.copy_of(ty).map_or(&[][..], |copy| &copy.args);
        types[ty as usize] = hash(&args.iter().fold(text, |text, arg| format!("{text}<{}>", part(*arg))));
    }

    /// `eq5` or `T5_Order` with the hash in place of the number, in the code of the file `owner`.
    /// Other names stay. The `x` keeps the result from looking like a number again. Also the type
    /// whose functions this file must have itself.
    fn name(&self, name: &str, owner: u32) -> Option<(String, Option<TyId>)> {
        let start = name.find(|c: char| c.is_ascii_digit())?;
        let (word, rest) = name.split_at(start);
        let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
        let (number, rest) = rest.split_at(end);
        if !rest.is_empty() && !rest.starts_with('_') {
            return None;
        }
        let number = number.parse::<u32>().ok()?;
        let (hashes, is_own) = match word {
            "T" | "L" | "V" | "M" | "E" => (&self.types, false),
            // A `show` with more behind its number is written into the part that needs it.
            "show" if !rest.is_empty() => (&self.types, false),
            "eq" | "show" | "free" | "copy" | "grow" | "push" | "insert" | "remove" | "hash" | "find" | "pack" => (&self.types, self.declared_in.get(number as usize)?.is_none()),
            "R" => (&self.funcs, false),
            "q" => (&self.funcs, number >= self.copies),
            _ => return None,
        };
        let hash = hashes.get(number as usize)?;
        if !is_own {
            return Some((format!("{word}x{hash}{rest}"), None));
        }
        Some((format!("{word}x{hash}_{}{rest}", self.files[owner as usize]), (word != "q").then_some(number)))
    }
}

/// A text of the emitter after `stable`.
#[derive(Default)]
struct Piece {
    text: String,
    /// The names in it that another part can define.
    uses: HashSet<String>,
    /// Name and declaration of each function that it defines.
    defines: Vec<(String, String)>,
    /// The composed types whose functions it needs.
    types: HashSet<TyId>,
}

impl Piece {
    /// Puts another text of the same part behind this one.
    fn add(&mut self, more: Piece) {
        self.text += &more.text;
        self.uses.extend(more.uses);
        self.defines.extend(more.defines);
        self.types.extend(more.types);
    }
}

/// Replaces the numbers in all names outside of literals, for the code of the file `owner`. With
/// `is_code`, the functions at the start of a line are for all parts and lose their `static`. It can
/// also be only their declarations.
fn stable(text: &str, names: &Stable, owner: u32, is_code: bool) -> Piece {
    let mut piece = Piece { text: String::with_capacity(text.len() * 5 / 4), ..Piece::default() };
    let bytes = text.as_bytes();
    // Everything before `done` is in `out` already.
    let (mut i, mut done) = (0, 0);
    let mut definition = None;
    let out = &mut piece.text;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                let start = i;
                i += 1;
                while bytes[i] != b'"' {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
                i += 1;
                // Three bytes in C again, so the size that stands beside the text is right.
                if names.has_marks && text[start..i].contains(MARK) {
                    out.push_str(&text[done..start]);
                    out.push_str(&text[start..i].replace(MARK, "\\001\\001\\001"));
                    done = i;
                }
            }
            b'\n' => {
                if let Some(start) = definition.take() {
                    out.push_str(&text[done..i]);
                    done = i;
                    let line = out[start..].trim_end_matches([' ', '{', ';']);
                    let name = line[..line.rfind('(').unwrap_or(0)].rsplit([' ', '*']).next().unwrap_or("");
                    piece.defines.push((name.to_string(), format!("{line};\n")));
                }
                i += 1;
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let name = &text[start..i];
                if is_code && name == "static" && (start == 0 || bytes[start - 1] == b'\n') {
                    out.push_str(&text[done..start]);
                    i += 1;
                    done = i;
                    definition = Some(out.len());
                } else if let Some((new, ty)) = names.name(name, owner) {
                    out.push_str(&text[done..start]);
                    out.push_str(&new);
                    done = i;
                    piece.uses.insert(new);
                    piece.types.extend(ty);
                } else if (name.starts_with("v_") && !text[..start].ends_with(['.', '>']) || name.starts_with("gx") || name.starts_with("wx")) && !piece.uses.contains(name) {
                    // After `.` and `->` it is a field.
                    piece.uses.insert(name.to_string());
                }
            }
            // The letters in a number such as `0x1p63` or `5LL` are no name.
            c if c.is_ascii_digit() => {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            _ => i += 1,
        }
    }
    out.push_str(&text[done..]);
    piece
}

/// `LINE` as `emit_c.rs` writes it into a literal.
const MARK: &str = "\\357\\267\\220";

// ---------------------------------------------------------------- declarations

/// All types and functions of the program that a part can use.
#[derive(Default)]
struct Declarations {
    all: HashMap<String, Declaration>,
}

struct Declaration {
    text: String,
    /// The names in it, in alphabetical order.
    uses: Vec<String>,
    is_large: bool,
}

/// What a part needs from the others.
struct Needed<'a> {
    text: String,
    has_large: bool,
    seen: HashSet<&'a str>,
}

impl Declarations {
    fn add(&mut self, name: String, text: String, uses: HashSet<String>, is_large: bool) {
        let mut uses: Vec<String> = uses.into_iter().collect();
        uses.sort_unstable();
        self.all.insert(name, Declaration { text, uses, is_large });
    }

    /// `text` is all type definitions, each from `typedef struct {` to `} NAME;`.
    /// `large` has the hashes of the types that need much memory.
    fn add_types(&mut self, text: &str, names: &Stable, large: &HashSet<&str>) {
        let mut start = 0;
        for (end, _) in text.match_indices("\n} ") {
            let end = end + text[end + 1..].find('\n').map_or(text.len() - end, |i| i + 2);
            let piece = stable(&text[start..end], names, 0, false);
            let name = piece.text.trim_end().trim_end_matches(';').rsplit(' ').next().unwrap_or("").to_string();
            let is_large = name.strip_prefix("Tx").and_then(|n| n.get(..16)).is_some_and(|hash| large.contains(hash));
            // A field with the name of a function is no use of that function.
            let uses = piece.uses.into_iter().filter(|name| !name.starts_with("v_")).collect();
            self.add(name, piece.text, uses, is_large);
            start = end;
        }
    }

    /// The declarations that these names need, and all that those need. The order depends only
    /// on the names. With the order of the program, a type that is used for the first time a
    /// little earlier would change every part that has it.
    fn needed<'a>(&'a self, uses: impl Iterator<Item = &'a String>) -> Needed<'a> {
        let mut uses: Vec<&String> = uses.collect();
        uses.sort_unstable();
        let mut needed = Needed { text: String::new(), has_large: false, seen: HashSet::new() };
        for name in uses {
            self.need(name, &mut needed);
        }
        needed
    }

    /// Recursion over types, which have at most 200 levels.
    fn need<'a>(&'a self, name: &'a str, needed: &mut Needed<'a>) {
        let Some(found) = self.all.get(name) else { return };
        if !needed.seen.insert(name) {
            return;
        }
        for name in &found.uses {
            self.need(name, needed);
        }
        needed.text += &found.text;
        needed.has_large |= found.is_large;
    }
}

// ---------------------------------------------------------------- parts

pub struct Part {
    pub text: String,
    /// Whether it has values that need much memory. See `LARGE`.
    pub has_large: bool,
}

/// Without optimization, each value of a function has a place of its own on the stack, also when
/// it lives only for a moment. So a function with many large ones could use a hundred times
/// the memory of an optimized one, and R006 would come long before 10,000 calls. A part
/// that has a type with more bytes than this gets a little optimization, which shares the places.
/// It takes about 1.7 times as long to build.
const LARGE: u64 = 256;

/// Cuts the items of one file into lists. `hashes` has the hash for the name of each one.
fn cut(items: impl Iterator<Item = u32>, hashes: &[String]) -> Vec<Vec<u32>> {
    let mut all: Vec<Vec<u32>> = vec![];
    for i in items {
        match all.last_mut() {
            Some(last) if !begins(&hashes[i as usize]) => last.push(i),
            _ => all.push(vec![i]),
        }
    }
    all
}

/// The parts of a program with a `main`, without `runtime_part`.
pub fn parts(p: &Program, src: &Source, jobs: usize) -> Vec<Part> {
    let files: Vec<u32> = (0..p.files.len() as u32).collect();
    let all = parts_of_files(p, src, jobs, &files, has_marks(p, src));
    let last = program_part(all.iter().filter_map(|f| f.table.as_deref()));
    all.into_iter().flat_map(|f| f.parts).chain([last]).collect()
}

/// The parts of one file, and the name of its table if it has one (`program_part`).
pub(crate) struct FileParts {
    pub(crate) parts: Vec<Part>,
    pub(crate) table: Option<String>,
}

/// What stands together in one part.
#[derive(Default)]
struct Group {
    /// Its place in the files that somebody asked for.
    file: usize,
    funcs: Vec<u32>,
    types: Vec<TyId>,
    /// The table of the file, and its `main`, stand in this one.
    is_last: bool,
}

/// The parts of these files. Everything that they need of other files is declarations, so the
/// result is the same if the others have no bodies in the tree.
pub(crate) fn parts_of_files(p: &Program, src: &Source, jobs: usize, files: &[u32], has_marks: bool) -> Vec<FileParts> {
    let hashes = Stable::new(p, has_marks);
    let start = p.files.len().saturating_sub(1) as u32;
    let file_of = |f: u32| p.file_at(p.funcs[f as usize].span.start);
    let mut own: Vec<(Vec<u32>, Vec<TyId>)> = vec![Default::default(); p.files.len()];
    (0..p.declared).for_each(|f| own[file_of(f) as usize].0.push(f));
    (0..).zip(&hashes.declared_in).filter_map(|(ty, file)| Some((ty, (*file)?))).for_each(|(ty, file)| own[file as usize].1.push(ty));

    let mut groups: Vec<Group> = vec![];
    for (file, number) in files.iter().enumerate() {
        let (funcs, types) = &own[*number as usize];
        let all = funcs.iter().copied().chain(copies_for(p, funcs, &hashes));
        groups.extend(cut(all, &hashes.funcs).into_iter().map(|funcs| Group { file, funcs, ..Group::default() }));
        match groups.last_mut().filter(|g| g.file == file && !g.funcs.is_empty()) {
            Some(last) => last.is_last = true,
            // Only types.
            None if !types.is_empty() => groups.push(Group { file, ..Group::default() }),
            None => {}
        }
    }

    let c_name = |(f, hash): (&Func, &String)| match f.type_args.is_empty() {
        false => format!("gx{hash}"),
        true if p.file_at(f.span.start) < start => format!("wx{hash}_{}", f.name),
        true => format!("v_{}", f.name),
    };
    let mut names = Names { has_marks, lines: vec![(String::new(), 0); p.funcs.len()], funcs: p.funcs.iter().zip(&hashes.funcs).map(c_name).collect(), files: hashes.files.clone() };
    // The rows with the first lines, for each file.
    let mut lines: Vec<Vec<(String, u32)>> = vec![vec![]; files.len()];
    for group in &groups {
        for (i, f) in group.funcs.iter().enumerate() {
            let func = &p.funcs[*f as usize];
            // The lines of a copy count from its own start, and the file with the source has the row
            // for it. So a new line there changes nothing in the files that have a copy.
            if i == 0 || *f >= p.declared || !func.type_params.is_empty() {
                let declared = p.function_at(func.span).expect("its place is in the source");
                let row = (hash(&format!("lines {}", hashes.funcs[declared as usize])), src.line_col(func.span.start).0);
                names.lines[*f as usize] = row.clone();
                if *f < p.declared {
                    lines[group.file].push(row);
                }
            } else {
                names.lines[*f as usize] = names.lines[group.funcs[i - 1] as usize].clone();
            }
        }
    }

    let emitter = |group: &Group| {
        let mut e = Emitter::new(p, src, Some(&names));
        e.owner = files[group.file];
        e
    };
    let mut written = parallel::map(jobs, groups.len(), |i| {
        let mut e = emitter(&groups[i]);
        groups[i].funcs.iter().for_each(|f| e.func_code(*f));
        (stable(&e.data, &hashes, e.owner, false), stable(&e.code, &hashes, e.owner, true), e.calls, e.next)
    });

    // Now each file knows which types it needs functions for.
    let mut needed: Vec<HashSet<TyId>> = vec![HashSet::new(); files.len()];
    for (group, (data, code, ..)) in groups.iter().zip(&written) {
        needed[group.file].extend(data.types.iter().chain(&code.types));
    }
    // The last group of each file.
    let last: HashMap<usize, usize> = groups.iter().enumerate().map(|(i, g)| (g.file, i)).collect();
    for (file, needed) in needed.into_iter().enumerate() {
        let types = with_parts(p, &own[files[file] as usize].1, needed, &hashes);
        let mut cut = cut(types.into_iter(), &hashes.types).into_iter();
        // The first ones go to functions, because each part is a start of Clang.
        if let Some(group) = last.get(&file) {
            groups[*group].types = cut.next().unwrap_or_default();
        }
        groups.extend(cut.map(|types| Group { file, types, ..Group::default() }));
    }
    let mut calls: Vec<Vec<(u32, u32, Span)>> = vec![vec![]; files.len()];
    for (group, (_, _, of_group, _)) in groups.iter().zip(&mut written) {
        calls[group.file].append(of_group);
    }
    let more = parallel::map(jobs, groups.len(), |i| {
        let group = &groups[i];
        let mut e = emitter(group);
        // Behind the functions of the same part.
        e.next = written.get(i).map_or(0, |(.., next)| *next);
        group.types.iter().for_each(|ty| e.type_code(*ty));
        let mut code = stable(&e.code, &hashes, e.owner, true);
        debug_assert!(e.data.is_empty() && code.types.iter().all(|ty| groups.iter().any(|g| g.file == group.file && g.types.contains(ty))));
        if group.is_last {
            e.calls.clone_from(&calls[group.file]);
            let name = table_name(&hashes.files[e.owner as usize]);
            let mut end = table(&mut e, &lines[group.file], &name);
            if e.owner == start {
                end += &e.start();
            }
            code.add(stable(&end, &hashes, e.owner, false));
        }
        code
    });
    let mut pieces: Vec<(Piece, Piece)> = written.into_iter().map(|(data, code, ..)| (data, code)).collect();
    pieces.resize_with(groups.len(), Default::default);
    pieces.iter_mut().zip(more).for_each(|((_, code), more)| code.add(more));

    let mut e = Emitter::new(p, src, Some(&names));
    let mut declarations = Declarations::default();
    let large = p.sizes.iter().zip(&hashes.types).filter(|(size, _)| **size > LARGE).map(|(_, hash)| hash.as_str()).collect();
    declarations.add_types(&e.types(), &hashes, &large);
    // The files that nobody asked for write no definitions here.
    let mut is_written = vec![false; p.files.len()];
    files.iter().for_each(|file| is_written[*file as usize] = true);
    let mut others = String::new();
    (0..p.declared).filter(|f| !is_written[file_of(*f) as usize]).for_each(|f| others += &e.func_prototypes(f));
    (0..).zip(&hashes.declared_in).filter(|(_, file)| file.is_some_and(|f| !is_written[f as usize])).for_each(|(ty, _)| others += &e.type_prototypes(ty));
    let others = stable(&others, &hashes, 0, true);
    for (name, line) in pieces.iter().flat_map(|(_, code)| &code.defines).chain(&others.defines) {
        // The names in it have their hashes already, and all types are there.
        let words = line.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        let uses = words.filter(|word| declarations.all.contains_key(*word)).map(str::to_string).collect();
        declarations.add(name.clone(), line.clone(), uses, false);
    }

    let header = header();
    let made = parallel::map(jobs, pieces.len(), |i| {
        let (data, code) = &pieces[i];
        let needed = declarations.needed(data.uses.union(&code.uses));
        Part { text: format!("{header}{}{}{}", needed.text, data.text, code.text), has_large: needed.has_large }
    });
    let mut all: Vec<FileParts> = files.iter().map(|_| FileParts { parts: vec![], table: None }).collect();
    for (group, part) in groups.iter().zip(made) {
        let file = &mut all[group.file];
        // A type without values has no functions.
        if part.text.len() > header.len() {
            file.parts.push(part);
        }
        if group.is_last {
            file.table = Some(table_name(&hashes.files[files[group.file] as usize]));
        }
    }
    all
}

/// The copies of functions with type parameters that these functions need, also through others. Their
/// numbers depend on where the program uses them first, so their order comes from the hash.
fn copies_for(p: &Program, funcs: &[u32], hashes: &Stable) -> Vec<u32> {
    if p.funcs.len() == p.declared as usize {
        return vec![];
    }
    let (mut found, mut open) = (HashSet::new(), funcs.to_vec());
    while let Some(f) = open.pop() {
        let range = p.funcs[f as usize].exprs.clone();
        for e in &p.exprs[range.start as usize..range.end as usize] {
            if let TExprKind::Call { func, .. } = e.kind {
                if func >= p.declared && found.insert(func) {
                    open.push(func);
                }
            }
        }
    }
    let mut all: Vec<u32> = found.into_iter().collect();
    all.sort_unstable_by_key(|f| &hashes.funcs[*f as usize]);
    all
}

/// The types that a file must have functions for: the ones that it declares, the composed types that
/// it needs, and the composed types inside both. The order comes from the hash.
fn with_parts(p: &Program, declared: &[TyId], needed: HashSet<TyId>, hashes: &Stable) -> Vec<TyId> {
    let mut open: Vec<TyId> = declared.iter().copied().chain(needed.iter().copied()).collect();
    let mut found: HashSet<TyId> = open.iter().copied().collect();
    while let Some(ty) = open.pop() {
        // A declared type inside has its functions in its own file.
        open.extend(p.parts_of(ty).into_iter().filter(|part| hashes.declared_in[*part as usize].is_none() && found.insert(*part)));
    }
    let mut all: Vec<TyId> = found.into_iter().collect();
    all.sort_unstable_by_key(|ty| &hashes.types[*ty as usize]);
    all
}

/// The name of the table of the file with this path, without `.vet`.
pub(crate) fn table_of(path: &str) -> String {
    table_name(&hash(path))
}

/// The name of the table of a file. `file` is the hash of its path.
fn table_name(file: &str) -> String {
    format!("kx{file}")
}

/// The first lines and the recursive functions of one file, for its reports. `vet_rt.h` explains them.
fn table(e: &mut Emitter, lines: &[(String, u32)], name: &str) -> String {
    let rows = e.recursive_rows();
    let mut out = String::new();
    if !rows.is_empty() {
        let _ = write!(out, "static const vet_recursive recursives[] = {{\n{}}};\n", rows.concat());
    }
    out += "static const vet_group groups[] = {\n";
    for (name, line) in lines {
        let _ = writeln!(out, "  {{\"{name}\", {line}}},");
    }
    let _ = writeln!(out, "}};\nconst vet_table {name} = {{groups, {}, {}, {}}};", lines.len(), if rows.is_empty() { "NULL" } else { "recursives" }, rows.len());
    out
}

/// The only part that belongs to no file: the list of the tables. It changes only when a file comes
/// or goes.
pub(crate) fn program_part<'t>(tables: impl Iterator<Item = &'t str>) -> Part {
    let (mut externs, mut rows, mut count) = (String::new(), String::new(), 0);
    for name in tables {
        let _ = writeln!(externs, "extern const vet_table {name};");
        let _ = writeln!(rows, "  &{name},");
        count += 1;
    }
    Part { text: format!("{}{externs}const vet_table *const vet_tables[] = {{\n{rows}}};\nconst size_t vet_table_count = {count};\n", header()), has_large: false }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::files::{read_text, short, Files, Want};
    use crate::types::check_types;

    /// `user.vet` has copies of functions of `far.vet`, lists of its types, and a call with a
    /// `requires`. `main.vet` uses only `user.vet`.
    const FAR: &str = "\
pub struct Row {
  name: Text,
  n: Int,
}

pub enum Kind {
  Small,
  Large { rows: List<Row> },
}

struct Own {
  n: Int,
}

fn less(n: Int) -> Int {
  return n - 1;
}

pub fn last<T>(read items: List<T>, back: Int) -> T {
  let from = less(len(items)) - back;
  return copy(items[from]);
}

pub fn pair<T>(read item: T) -> List<T> {
  return list [copy(item), last(list [copy(item)], 0)];
}

pub fn half(n: Int) -> Int
  requires n > 0
  ensures result < n
{
  return n / 2;
}

pub fn down(n: Int) -> Int {
  if n < 1 {
    return 0;
  }
  return down(n - 1);
}
";

    const USER: &str = "\
use far;

pub error Bad {
  Low { n: Int },
}

pub fn made(n: Int) -> List<far.Row>
  errors Bad
{
  if n < 1 {
    fail Bad.Low { n: n };
  }
  var rows = list [far.Row { name: to_text(n), n: far.half(n) }];
  push(edit rows, far.last(rows, 0));
  return rows;
}

fn count<T>(read item: T, n: Int) -> Int {
  if n < 1 {
    return len(far.pair(item));
  }
  return count(item, n - 1);
}

pub fn size(read kind: far.Kind) -> Int {
  let name = \"row\";
  return count(name, 2) + count(2.5, 1) + match kind {
    far.Kind.Small => 0,
    far.Kind.Large { rows } => len(rows),
  };
}
";

    const MAIN: &str = "\
use user;

fn main()
  effects Console
{
  let rows = user.made(4) catch {
    user.Bad.Low { n } => list [],
  };
  print(len(rows));
}
";

    /// The texts of the parts of each file. `want` says how much of each file is in the tree, and a
    /// file that is not complete has no texts here.
    fn texts(name: &str, far: &str, user: &str, want: [Want; 3]) -> Vec<Vec<String>> {
        // The path is in the hashes, so the folder must be the same in each run.
        let dir = std::env::temp_dir().join(format!("vet-parts-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("writable");
        for (name, text) in [("far.vet", far), ("user.vet", user), ("main.vet", MAIN)] {
            std::fs::write(dir.join(name), text).expect("writable");
        }
        let start = read_text(&dir.join("main.vet").display().to_string(), MAIN.into());
        let (src, ast) = Files::follow(start, None).parse(&|i| &want[i], 1);
        std::fs::remove_dir_all(&dir).expect("it is there");
        let ast = ast.unwrap_or_else(|r| panic!("{r:?}"));
        let p = check_types(&ast).unwrap_or_else(|r| panic!("{r:?}"));
        let files: Vec<u32> = (0..3).filter(|i| matches!(want[*i as usize], Want::All)).collect();
        let mut made = parts_of_files(&p, &src, 2, &files, true).into_iter();
        (0..3).map(|i| if files.contains(&i) { made.next().expect("one for each").parts.into_iter().map(|part| part.text).collect() } else { vec![] }).collect()
    }

    fn whole(name: &str, far: &str, user: &str) -> Vec<Vec<String>> {
        texts(name, far, user, [Want::All, Want::All, Want::All])
    }

    #[test]
    fn a_body_or_a_line_of_one_file_changes_no_part_of_another() {
        let before = whole("bodies", FAR, USER);
        assert!(before.iter().all(|parts| !parts.is_empty()));
        for (old, new) in [
            ("return n - 1;", "return n - 2;"),
            ("pub struct Row", "// One more line.\n\npub struct Row"),
            ("pub fn last<T>", "// The line of each copy changes.\npub fn last<T>"),
            ("return n / 2;", "let all = list [2.5];\n  return n / 2 + len(pair(all)) - 2;"),
            ("return down(n - 1);", "return down(n - 1) + down(n - 2);"),
            ("return 0;", "return [1, 2, 3][0];"),
            ("fn less(n: Int)", "fn more(n: Int) -> Int {\n  return more(n + 1);\n}\n\nfn less(n: Int)"),
        ] {
            assert_eq!(FAR.matches(old).count(), 1, "{old}");
            let after = whole("bodies", &FAR.replace(old, new), USER);
            assert!(after[0] != before[0], "{new}");
            assert!(after[1..] == before[1..], "{new}");
        }
        for (old, new) in [("push(edit rows", "// A line.\n  push(edit rows"), ("count(2.5, 1)", "count(list [2.5], 1)")] {
            assert_eq!(USER.matches(old).count(), 1, "{old}");
            let after = whole("bodies", FAR, &USER.replace(old, new));
            assert!(after[1] != before[1] && after[0] == before[0] && after[2] == before[2], "{new}");
        }
    }

    /// What `skip.rs` does with files that did not change.
    #[test]
    fn a_file_has_the_same_parts_without_the_bodies_of_others() {
        let all = whole("stubs", FAR, USER);
        let declarations = || Want::Declarations(HashSet::new());
        let with_body = Want::Declarations(HashSet::from([short("less")]));
        assert_eq!(texts("stubs", FAR, USER, [declarations(), Want::All, Want::All])[1..], all[1..]);
        assert_eq!(texts("stubs", FAR, USER, [with_body, Want::All, declarations()])[1], all[1]);
        assert_eq!(texts("stubs", FAR, USER, [Want::All, Want::Names, Want::Names])[0], all[0]);
        assert_eq!(texts("stubs", FAR, USER, [declarations(), declarations(), Want::All])[2], all[2]);
    }
}
