// Splits the C text of a program into parts for a quick build, so that a change of one
// function changes the text of one part. Clang then builds only this part again.
//
// Called by: `quick.rs`. Depends on: `emit_c.rs` for the code of each type and function, and
// `parallel.rs`.
//
// How a part stays the same when something else changes:
// - The parts have no list of members. A function begins a new part if the hash of its name
//   says so (`BEGINS`), so a new or a removed function moves nothing but its neighbours.
// - Each part has its own `Emitter`, so its temporaries count from 1.
// - Numbers of types and functions in names, such as the 5 in `eq5`, become a hash of
//   the type or of the name (`stable`). This happens here in the finished text, so the
//   emitter needs no second way to write each name.
// - A line number in a report counts from the first line of a group of functions. Only the
//   last part holds the first lines, and the runtime adds them: see `vet_err_str` in
//   `runtime/vet_rt.h`. The last part also has `main` and the table for R006.
// - A part declares only what it uses: the types, down to their fields, and the functions.
//   So a changed struct or signature changes exactly the parts that need the new one.
// - A part holds functions of one file only, and the hash of a name includes the path of its
//   file. So a change moves no part of another file, and two files can declare equal names.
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
use crate::typed::{Func, Program, Ty, TyId};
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
    /// By `TyId` and by the number of the function.
    types: Vec<String>,
    funcs: Vec<String>,
    /// Whether lines have the mark `LINE`. A program that has this strange character itself
    /// gets normal line numbers, because nobody could tell the two apart. It only builds
    /// more parts again after a new line.
    has_marks: bool,
}

impl Stable {
    fn new(p: &Program, src: &Source) -> Stable {
        let mut types = vec![String::new(); p.types.len()];
        for ty in 0..p.types.len() as TyId {
            Stable::hash_type(p, ty, &mut types);
        }
        // The name of a function with its types, as `first_or<Int>`.
        let full = |f: &Func| f.type_args.iter().fold(p.full_name(f).into_owned(), |name, ty| format!("{name}<{}>", types[*ty as usize]));
        Stable {
            funcs: p.funcs.iter().map(|f| hash(&full(f))).collect(),
            has_marks: !src.text.contains(LINE) && !src.name.contains(LINE) && !p.files.iter().any(|f| f.name.contains(LINE)),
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
        let declared = |name: &str, span: Span| if p.files.len() < 2 { name.to_string() } else { format!("{}.{name}", p.path_at(span.start)) };
        let text = match p.types[ty as usize] {
            Ty::Array { elem, len } => format!("[{}; {len}]", part(elem)),
            Ty::List { elem } => format!("List<{}>", part(elem)),
            Ty::Struct(s) => declared(p.structs[s as usize].plain_name(), p.structs[s as usize].span),
            Ty::Enum(e) | Ty::Error(e) => declared(p.enums[e as usize].plain_name(), p.enums[e as usize].span),
            _ => p.stored_type_name(ty),
        };
        let args = p.copy_of(ty).map_or(&[][..], |copy| &copy.args);
        types[ty as usize] = hash(&args.iter().fold(text, |text, arg| format!("{text}<{}>", part(*arg))));
    }

    /// `eq5` or `T5_Order` with the hash in place of the number. Other names stay. The `x` keeps
    /// the result from looking like a number again.
    fn name(&self, name: &str) -> Option<String> {
        let start = name.find(|c: char| c.is_ascii_digit())?;
        let (word, rest) = name.split_at(start);
        let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
        let (number, rest) = rest.split_at(end);
        if !rest.is_empty() && !rest.starts_with('_') {
            return None;
        }
        let hashes = match word {
            "T" | "L" | "V" | "eq" | "show" | "free" | "copy" | "grow" | "push" | "insert" | "remove" => &self.types,
            "R" | "g" | "q" => &self.funcs,
            _ => return None,
        };
        Some(format!("{word}x{}{rest}", hashes[number.parse::<usize>().ok()?]))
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
}

/// Replaces the numbers in all names outside of literals. With `is_code`, the functions at
/// the start of a line are for all parts and lose their `static`.
fn stable(text: &str, names: &Stable, is_code: bool) -> Piece {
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
                    let line = out[start..].trim_end_matches(" {");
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
                } else if let Some(new) = names.name(name) {
                    out.push_str(&text[done..start]);
                    out.push_str(&new);
                    done = i;
                    piece.uses.insert(new);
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
            let piece = stable(&text[start..end], names, false);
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

/// Cuts the items into lists, each from one file. `hashes` has the hash for the name of each
/// one.
fn cut(items: impl Iterator<Item = u32>, hashes: &[String], file: impl Fn(u32) -> u32) -> Vec<Vec<u32>> {
    let mut all: Vec<Vec<u32>> = vec![];
    for i in items {
        match all.last_mut() {
            Some(last) if !begins(&hashes[i as usize]) && file(last[0]) == file(i) => last.push(i),
            _ => all.push(vec![i]),
        }
    }
    all
}

/// The parts of a program with a `main`, without `runtime_part`.
pub fn parts(p: &Program, src: &Source, jobs: usize) -> Vec<Part> {
    let hashes = Stable::new(p, src);
    // The numbers of types and copies depend on where the program uses them first, so their
    // order comes from the hash.
    let sorted = |from: usize, to: usize, hashes: &[String]| {
        let mut all: Vec<u32> = (from as u32..to as u32).collect();
        all.sort_unstable_by_key(|i| &hashes[*i as usize]);
        all
    };
    // A type has no code with a line or a name of a file in it.
    let types = cut(sorted(0, p.types.len(), &hashes.types).into_iter(), &hashes.types, |_| 0);
    let declared = p.declared as usize;
    let file = |f: u32| p.file_at(p.funcs[f as usize].span.start);
    let mut copies = sorted(declared, p.funcs.len(), &hashes.funcs);
    copies.sort_by_key(|f| file(*f));
    let funcs = cut((0..p.declared).chain(copies), &hashes.funcs, file);

    let start = p.files.len().saturating_sub(1) as u32;
    let c_name = |(f, hash): (&Func, &String)| match f.type_args.is_empty() {
        false => format!("gx{hash}_{}", f.name),
        true if p.file_at(f.span.start) < start => format!("wx{hash}_{}", f.name),
        true => format!("v_{}", f.name),
    };
    let mut names = Names { has_marks: hashes.has_marks, lines: vec![(String::new(), 0); p.funcs.len()], funcs: p.funcs.iter().zip(&hashes.funcs).map(c_name).collect() };
    let mut groups: Vec<(String, u32)> = vec![];
    for part in &funcs {
        for (i, f) in part.iter().enumerate() {
            let f = *f as usize;
            // A copy of a function with type parameters stands anywhere in the source.
            if i == 0 || f >= declared {
                groups.push((hash(&format!("lines {}", hashes.funcs[f])), src.line_col(p.funcs[f].span.start).0));
            }
            names.lines[f].clone_from(&groups[groups.len() - 1]);
        }
    }

    let written = parallel::map(jobs, types.len() + funcs.len(), |i| {
        let mut e = Emitter::new(p, src, Some(&names));
        // The declarations come from the definitions below.
        let mut unused = String::new();
        match types.get(i) {
            Some(types) => types.iter().for_each(|ty| e.type_code(*ty, &mut unused)),
            None => funcs[i - types.len()].iter().for_each(|f| e.func_code(*f, &mut unused)),
        }
        (stable(&e.data, &hashes, false), stable(&e.code, &hashes, true), e.calls)
    });

    let mut e = Emitter::new(p, src, Some(&names));
    let mut declarations = Declarations::default();
    let large = p.sizes.iter().zip(&hashes.types).filter(|(size, _)| **size > LARGE).map(|(_, hash)| hash.as_str()).collect();
    declarations.add_types(&e.types(), &hashes, &large);
    for (_, code, _) in &written {
        for (name, line) in &code.defines {
            // The names in it have their hashes already, and all types are there.
            let words = line.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
            let uses = words.filter(|word| declarations.all.contains_key(*word)).map(str::to_string).collect();
            declarations.add(name.clone(), line.clone(), uses, false);
        }
    }
    e.calls = written.iter().flat_map(|(_, _, calls)| calls.iter().copied()).collect();
    let mut last = stable(&e.start(), &hashes, false);
    last.text += "const vet_group vet_groups[] = {\n";
    for (name, line) in &groups {
        let _ = writeln!(last.text, "  {{\"{name}\", {line}}},");
    }
    let _ = writeln!(last.text, "}};\nconst size_t vet_group_count = {};", groups.len());

    let header = header();
    let mut parts = parallel::map(jobs, written.len(), |i| {
        let (data, code, _) = &written[i];
        let needed = declarations.needed(data.uses.union(&code.uses));
        Part { text: format!("{header}{}{}{}", needed.text, data.text, code.text), has_large: needed.has_large }
    });
    // Types that nothing needs code for, such as `Int`.
    parts.retain(|part| part.text.len() > header.len());
    let needed = declarations.needed(last.uses.iter());
    parts.push(Part { text: format!("{header}{}{}", needed.text, last.text), has_large: needed.has_large });
    parts
}
