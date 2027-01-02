// C output: turns a typed program into one C file that Clang can build alone.
//
// Called by: `cli.rs` for `vet run --release` and `vet build`, `parts.rs` for the pieces of a
// quick build, and tests.
// Depends on: `typed.rs` (input), `report.rs` (the fixed text of bug reports),
// `interp.rs` and `value.rs` for the text of values, `rules.rs` for `children`,
// `emit_own.rs` for everything that frees or copies owned values, `emit_map.rs` for maps, and
// `runtime/vet_rt.h`, which is copied to the front of the output. The interpreter
// is the reference: results, output, order and bug reports must be the same.
//
// How an expression becomes C:
// - `value` writes the statements that compute it and returns a C expression
//   without effects: a literal, a temporary `tN`, or a path such as `v0_a.v_b.a[t3]`.
//   Every operation has its own temporary, because C does not fix the order of
//   operands, and because deep nesting would break Clang's limit on parentheses.
// - A path is not copied, although C reads it later than Vet does. This is safe only if
//   no later part of the same expression, range or call changes the variable: rule O10 of
//   `docs/plan-ownership.md`. Two things can. For an `edit`, `value_before` puts the path
//   into a temporary, and `call` does it for an argument that is passed as a pointer
//   next to an `edit` of the same variable, before or after it. For a `take`, `len(t)`
//   and each number inside an owned value always go into a temporary. A larger plain
//   part of an owned value stays a path: a `take` leaves the bytes of the variable as
//   they are. But the elements of a list are elsewhere, and the new owner can free or move
//   them, so for a path through a list `value_before` counts a `take` too. Owned values need
//   nothing here, because `own.rs` refuses a call that changes one and looks at it (C018).
//   The other two readers of a path are the end of a statement, which frees made values, and
//   `return`, which frees variables: `emit_own.rs` tells what they need.
// - The parts of an array, struct or variant go into their place one after the other
//   (`into`), and each index into a temporary, so for these O10 needs nothing.
// - `value` of an owned expression returns the place of a value that waits for an
//   owner, and `look` returns a look at it. `emit_own.rs` explains who frees it.
// - `into` builds an array, struct or variant directly in the variable that keeps
//   it. A value can use 1 MiB, and the stack must not hold it twice. Only its owned
//   parts are temporaries until all of them are ready, because a `?` in a later part
//   must free them.
// - An argument of more than 16 bytes is passed as a pointer. The called function cannot
//   change such a parameter, and the caller waits, so nobody sees the difference.
// - An `edit` parameter is a pointer to the variable of the caller for each type, also for
//   an Int. `place` writes the argument, and never a temporary, which would lose the
//   change. A `[T]` is a `V` by value instead, which points to the elements of the caller.
//   Nothing reads the value before the call, because a nested call in another argument can
//   change it first. All pointers are `restrict`: no two arguments of a call
//   have the same value, because of C018 and the temporaries above. A mistake there shows
//   only in optimized code, and no sanitizer finds it.
//
// Names in C:
//   v_NAME        function of the start file, field or variant of the user
//   w0_NAME       function of the file with the number 0, if it is not the start file
//   g7_NAME       the function with the number 7, one copy of a function with type parameters
//   v3_NAME       local with the number 3, so equal names in two blocks stay apart
//   o3            the same for the value of an `old(..)`, which has no name
//   L7, V5        the list with the type number 7, and a look at a list of type 5
//   M7, E7        the map with the type number 7, and one entry of it
//   T5, T5_NAME   type 5 of the program; R2_NAME is the result of a function that
//                 can fail: `tag` 0 and `ok`, or `tag` N+1 and `eN` for its error N
//   t3, s3        temporary, and site: the fixed text of the report of an operation
//   i3            where the next character starts, in a loop over a text, or the index of
//                 the element, in a loop over a list or an array
//   q2_NAME       checks the public `requires` of function 2, for the caller
//   c3            stops because a contract is broken; `eq5` and `show5` for type 5, and
//                 `free5` and `copy5` if it is owned, `grow7`, `push7`, `insert7` and `remove7` for
//                 a list. A map also has `hash7`, `find7` and `pack7`. `show5_1` is `show5`
//                 for the reports of file 1, which has its own way to write the names of
//                 types (`show_name`)
//
// Constraints:
// - Native code has only the contracts of `pub` functions, without `debug`, and each
//   `old(..)` only for a clause that it has (`has_old`).
// - `requires` is checked in the caller just before the call, because the report
//   names the call.
// - Clang must have no warning. The runtime has functions for the operators for this
//   reason.
// - A `match` becomes a `switch`, so `break` of Vet is a `goto`.
// - The recursion here follows the tree, at most a few hundred levels. The command
//   line runs it on a big stack.

use crate::ast::{BinOp, UnOp};
use crate::interp::{is_listed, source_text, MAX_EXIT_CODE};
use crate::lexer::{Source, Span};
use crate::limits::outside;
use crate::report::{to_text, to_text_at, visible, Report};
use crate::own::{changes, place_of};
use crate::rules::{children, has_edit, uses_local};
use crate::typed::*;
use crate::value::{SHOWN, SHOWN_NUMBERS};
use std::collections::HashSet;
use std::fmt::Write;

const RUNTIME: &str = include_str!("../runtime/vet_rt.h");

/// Stands for a number that is known only when the program runs. No message that
/// has such a number holds source text, so the first mark is never from the source. It
/// is no hidden character, because `to_text` replaces those.
pub(crate) const NUMBER: char = '\u{ffff}';

/// The C text of a program that `check_types` returned. `src` is its source; the
/// file name in it appears in bug reports. Without a `main` in the program, the C
/// text has none.
pub fn emit_c(p: &Program, src: &Source) -> String {
    let mut e = Emitter::new(p, src, None);
    let types = e.types();
    let mut prototypes = String::new();
    for ty in 0..p.types.len() as TyId {
        prototypes += &e.type_prototypes(ty);
        e.type_code(ty);
    }
    for f in 0..p.funcs.len() as u32 {
        prototypes += &e.func_prototypes(f);
        e.func_code(f);
    }
    let start = e.start();
    format!("{}\n{types}\n{prototypes}\n{}\n{}{start}", runtime(false), e.data, e.code)
}

/// The text of the runtime. A block between the lines `#ifdef VET_QUICK` and `#endif` is only
/// for a quick build, and the lines behind its `#else` only for an optimized one. So the C
/// text of an optimized program shows nothing of the other kind.
pub(crate) fn runtime(quick: bool) -> String {
    let mut out = String::with_capacity(RUNTIME.len());
    // Whether the line is in a block, and in which half.
    let mut half = None;
    for line in RUNTIME.split_inclusive('\n') {
        match (line.trim_end(), half) {
            ("#ifdef VET_QUICK", None) => half = Some(true),
            ("#else", Some(true)) => half = Some(false),
            ("#endif", Some(_)) => half = None,
            _ if half.is_none_or(|h| h == quick) => out.push_str(line),
            _ => {}
        }
    }
    out
}

/// What a quick build writes in place of numbers that change when something else in the
/// program changes. See `parts.rs`.
pub(crate) struct Names {
    /// Whether reports have `LINE` and not the number of the line.
    pub(crate) has_marks: bool,
    /// For each function, the name of its group of lines, and the first line of the group.
    pub(crate) lines: Vec<(String, u32)>,
    /// For each declared function, its name in C. For a copy, only the start of it, because each
    /// file has copies of its own (`Emitter::owner`).
    pub(crate) funcs: Vec<String>,
    /// For each file, a hash of its path.
    pub(crate) files: Vec<String>,
}

/// In the text of a quick build, this character, the name of a group of lines and a number
/// stand for a line: the number counts from the first line of the group.
pub(crate) const LINE: char = '\u{fdd0}';

/// The parts that `emit_own.rs` uses are visible to it.
pub(crate) struct Emitter<'a> {
    pub(crate) p: &'a Program,
    src: &'a Source,
    /// Only for a quick build.
    names: Option<&'a Names>,
    /// Only for a quick build: the file that this code is for. The source of a copy of a function
    /// can stand in another one.
    pub(crate) owner: u32,
    /// Constants and report functions, which stand before all functions.
    pub(crate) data: String,
    pub(crate) code: String,
    indent: usize,
    /// For new names.
    pub(crate) next: u32,
    /// The function whose code is written now.
    pub(crate) func: u32,
    loops: Vec<OpenLoop>,
    /// The locals that a `match` or `catch` in the current contract binds. The
    /// report needs them, so they are declared outside, with a flag `hN` that tells
    /// whether they have a value.
    pub(crate) bound: Vec<LocalId>,
    /// Caller, called function, and the call.
    pub(crate) calls: Vec<(u32, u32, Span)>,
    /// The owned temporaries that have a value now: type and C place. See `emit_own.rs`.
    pub(crate) alive: Vec<(TyId, String)>,
    /// The `show5_1` that are in `data`: file and type.
    shown: HashSet<(u32, TyId)>,
    /// The checks of limits that are in `data`, by name.
    limits: HashSet<String>,
    /// The variables of the current function of which an `edit` changes at least a part.
    edited: HashSet<LocalId>,
}

struct OpenLoop {
    /// For the C label behind the loop.
    label: u32,
    /// Whether a `break` uses the label.
    is_used: bool,
    /// How many temporaries were in `alive` when the body began.
    alive: usize,
}

// ---------------------------------------------------------------- C text

/// A C string literal. Only plain characters stay as they are: the others could be
/// an escape, the end of the literal, or a trigraph such as `??/`.
fn quoted(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    // Plain characters go out in one piece.
    let mut done = 0;
    for (i, b) in s.bytes().enumerate() {
        let is_escape = matches!(b, b'"' | b'\\' | b'?');
        if !is_escape && matches!(b, b' '..=b'~') {
            continue;
        }
        out.push_str(s.get(done..i).unwrap_or(""));
        done = i + 1;
        out.push('\\');
        if is_escape {
            out.push(b as char);
        } else {
            // Always three digits, so a digit that follows is not part of it.
            for digit in [b >> 6, b >> 3 & 7, b & 7] {
                out.push((b'0' + digit) as char);
            }
        }
    }
    out.push_str(&s[done..]);
    out.push('"');
    out
}

/// The text and its size, for a `vet_str` or two arguments.
pub(crate) fn sized(s: &str) -> String {
    format!("{}, {}", quoted(s), s.len())
}

pub(crate) fn int_text(n: i64) -> String {
    match n {
        // C has no literal for this one, only for its positive form minus one.
        i64::MIN => "INT64_MIN".to_string(),
        n if n < 0 => format!("({n}LL)"),
        n => format!("{n}LL"),
    }
}

fn op_name(op: BinOp) -> &'static str {
    match op {
        BinOp::Eq => "eq",
        BinOp::Ne => "ne",
        BinOp::Lt => "lt",
        BinOp::Le => "le",
        BinOp::Gt => "gt",
        BinOp::Ge => "ge",
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::Div => "div",
        BinOp::Rem => "rem",
        BinOp::And | BinOp::Or => unreachable!("`&&` and `||` are branches"),
    }
}

pub(crate) fn value_line(name: &str) -> String {
    format!("  value     {name} = ")
}

impl<'a> Emitter<'a> {
    pub(crate) fn new(p: &'a Program, src: &'a Source, names: Option<&'a Names>) -> Emitter<'a> {
        Emitter { p, src, names, owner: 0, data: String::new(), code: String::new(), indent: 0, next: 0, func: 0, loops: vec![], bound: vec![], calls: vec![], alive: vec![], shown: HashSet::new(), limits: HashSet::new(), edited: HashSet::new() }
    }

    /// Whether the type has functions of its own. A type with a parameter has the size 0, and no
    /// value has it.
    fn has_functions(&self, ty: TyId) -> bool {
        !self.is_simple(ty) && self.p.sizes[ty as usize] > 0
    }

    /// The functions that belong to a type, such as `eqN`. Nothing for a type without them.
    pub(crate) fn type_code(&mut self, ty: TyId) {
        if !self.has_functions(ty) {
            return;
        }
        // `eqN` of a map needs them.
        if self.p.map_parts(ty).is_some() {
            self.map_functions(ty);
        }
        self.equality(ty);
        if !self.depends_on_file(ty) {
            self.show_function(ty);
        }
        if self.p.is_owned(ty) {
            self.owner_functions(ty);
        }
        if let Some(elem) = self.p.list_elem(ty) {
            self.list_functions(ty, elem);
        }
    }

    /// The declarations for `type_code`, without the functions of lists and maps, which stand before all
    /// of their users.
    pub(crate) fn type_prototypes(&mut self, ty: TyId) -> String {
        if !self.has_functions(ty) {
            return String::new();
        }
        let mut out = format!("{};\n", self.equality_signature(ty));
        if !self.depends_on_file(ty) {
            let _ = writeln!(out, "{};", self.show_signature(ty));
        }
        if self.p.is_owned(ty) {
            let _ = writeln!(out, "{};\n{};", self.free_signature(ty), self.copy_signature(ty));
        }
        out
    }

    /// The function `f` and the one that checks its `requires`.
    pub(crate) fn func_code(&mut self, f: u32) {
        self.func = f;
        let range = &self.p.funcs[f as usize].exprs;
        self.edited = self.p.exprs[range.start as usize..range.end as usize].iter().filter_map(|e| if let TExprKind::Edit { place, .. } = &e.kind { Some(place.local) } else { None }).collect();
        if self.has_requires(f) {
            self.requires(f);
        }
        self.function(f);
    }

    /// The declarations for `func_code`.
    pub(crate) fn func_prototypes(&mut self, f: u32) -> String {
        let requires = if self.has_requires(f) { format!("{};\n", self.requires_signature(f)) } else { String::new() };
        format!("{requires}{};\n", self.signature(f))
    }

    pub(crate) fn line(&mut self, text: &str) {
        for _ in 0..self.indent {
            self.code.push_str("  ");
        }
        self.code.push_str(text);
        self.code.push('\n');
    }

    pub(crate) fn open(&mut self, text: &str) {
        self.line(text);
        self.indent += 1;
    }

    pub(crate) fn close(&mut self, text: &str) {
        self.indent -= 1;
        self.line(text);
    }

    pub(crate) fn number(&mut self) -> u32 {
        self.next += 1;
        self.next
    }

    /// A new temporary with its value.
    pub(crate) fn temp(&mut self, ty: TyId, value: &str) -> String {
        let name = format!("t{}", self.number());
        let ty = self.type_name(ty);
        self.line(&format!("{ty} {name} = {value};"));
        name
    }

    /// Runs `write` inside a C block, so that Clang can use the memory of its
    /// temporaries again. Without temporaries there is no block.
    fn scoped(&mut self, write: impl FnOnce(&mut Self)) {
        let outer = std::mem::take(&mut self.code);
        let next = self.next;
        write(self);
        let inner = std::mem::replace(&mut self.code, outer);
        if self.next == next {
            self.code.push_str(&inner);
            return;
        }
        self.line("{");
        // The text holds no line end inside a literal, so each line is one line of C.
        for l in inner.lines() {
            self.code.push_str("  ");
            self.code.push_str(l);
            self.code.push('\n');
        }
        self.line("}");
    }

    // ------------------------------------------------------------ types

    pub(crate) fn type_name(&self, ty: TyId) -> String {
        match self.p.types[ty as usize] {
            Ty::Int | Ty::Limited(_) => "int64_t".to_string(),
            Ty::Float => "double".to_string(),
            Ty::Bool => "bool".to_string(),
            Ty::Text => "vet_text".to_string(),
            Ty::Unit => "void".to_string(),
            Ty::Array { .. } => format!("T{ty}"),
            Ty::List { .. } => format!("L{ty}"),
            Ty::Map { .. } => format!("M{ty}"),
            // No C name can have the `<` of `Option<Int>`, and the number already tells the
            // copies apart.
            Ty::Struct(s) => format!("T{ty}_{}", self.p.structs[s as usize].plain_name()),
            Ty::Enum(e) | Ty::Error(e) => format!("T{ty}_{}", self.p.enums[e as usize].plain_name()),
            Ty::Param(_) => unreachable!("no value has the type of a parameter"),
        }
    }

    /// The type of a field, an element, a key or a value of a map, and of what an `edit` parameter
    /// points to. A number with a limit has only the bytes that it needs there. Everywhere else it
    /// is an `int64_t`, because small variables would only need more instructions. C converts
    /// between both by itself, and the value fits, because each store has its check.
    pub(crate) fn stored_name(&self, ty: TyId) -> String {
        self.p.limit(ty).map_or_else(|| self.type_name(ty), |limit| limit.stored().1.to_string())
    }

    /// The type of the variable `l`. If the address of a number goes to an `edit` parameter, it is
    /// small like a field, because the function gets the address of both.
    fn local_type(&self, l: LocalId) -> String {
        let ty = self.p.funcs[self.func as usize].locals[l as usize].ty;
        if self.edited.contains(&l) { self.stored_name(ty) } else { self.type_name(ty) }
    }

    /// True for a type that is passed as it is and has no `eqN` and `showN`: the runtime
    /// has everything for it.
    fn is_simple(&self, ty: TyId) -> bool {
        matches!(self.p.types[ty as usize], Ty::Int | Ty::Limited(_) | Ty::Float | Ty::Bool | Ty::Unit | Ty::Text)
    }

    /// True for a type whose values are passed as a pointer. Two registers hold the
    /// others, and a list needs only three.
    fn by_pointer(&self, ty: TyId) -> bool {
        !self.is_simple(ty) && self.p.list_elem(ty).is_none() && self.p.sizes[ty as usize] > 16
    }

    pub(crate) fn param(&self, ty: TyId, name: &str) -> String {
        let pointer = if self.by_pointer(ty) { " const *restrict" } else { "" };
        format!("{}{pointer} {name}", self.type_name(ty))
    }

    /// The argument for a parameter of this type. `value` comes from `value`.
    pub(crate) fn arg(&self, ty: TyId, value: &str) -> String {
        if self.by_pointer(ty) { format!("&{value}") } else { value.to_string() }
    }

    /// How a function reads its parameter.
    pub(crate) fn param_place(&self, ty: TyId, name: &str) -> String {
        if self.by_pointer(ty) { format!("(*{name})") } else { name.to_string() }
    }

    /// All type definitions. C needs the parts of a type before the type.
    pub(crate) fn types(&mut self) -> String {
        let mut out = String::new();
        let mut done = vec![false; self.p.types.len()];
        for ty in 0..self.p.types.len() as TyId {
            if self.p.sizes[ty as usize] > 0 {
                self.define(ty, &mut done, &mut out);
            }
        }
        for (i, f) in self.p.funcs.iter().enumerate().filter(|(_, f)| !f.errors.is_empty()) {
            let _ = writeln!(out, "typedef struct {{\n  uint32_t tag;\n  union {{");
            if f.ret != UNIT {
                let _ = writeln!(out, "    {} ok;", self.type_name(f.ret));
            }
            for (n, e) in f.errors.iter().enumerate() {
                let _ = writeln!(out, "    {} e{n};", self.type_name(self.p.enums[*e as usize].ty));
            }
            let _ = writeln!(out, "  }} u;\n}} {};", self.result_type(i as u32));
        }
        out
    }

    /// The fields in their order in C: first those that need the smallest alignment. So all gaps are
    /// together smaller than the largest alignment. The other direction gives the same size, because
    /// each alignment divides the next one, but the lexer in `bench` ran over 1% more instructions. Only the definition of a type uses it. A value is made, compared and shown
    /// in the order of the source.
    fn in_memory<'f>(&self, fields: &'f [FieldDef]) -> Vec<&'f FieldDef> {
        let mut sorted: Vec<&FieldDef> = fields.iter().collect();
        sorted.sort_by_key(|f| self.p.aligns[f.ty as usize]);
        sorted
    }

    fn define(&self, ty: TyId, done: &mut [bool], out: &mut String) {
        if std::mem::replace(&mut done[ty as usize], true) {
            return;
        }
        let p = self.p;
        let fields = |fields: &[FieldDef], space: &str, done: &mut [bool], out: &mut String| {
            fields.iter().for_each(|f| self.define(f.ty, done, out));
            self.in_memory(fields).iter().map(|f| format!("{space}{} v_{};\n", self.stored_name(f.ty), f.name)).collect::<String>()
        };
        let body = match p.types[ty as usize] {
            Ty::Array { elem, len } => {
                self.define(elem, done, out);
                format!("  {} a[{len}];\n", self.stored_name(elem))
            }
            Ty::List { elem } => {
                self.define(elem, done, out);
                let _ = writeln!(out, "typedef struct {{\n  {} *a;\n  int64_t len;\n}} V{elem};", self.stored_name(elem));
                // In the order of `vet_text`, which the runtime explains.
                format!("  int64_t cap;\n  {} *a;\n  int64_t len;\n", self.stored_name(elem))
            }
            Ty::Map { key, value } => {
                self.define(key, done, out);
                self.define(value, done, out);
                self.map_body(ty, out)
            }
            Ty::Struct(s) => fields(&p.structs[s as usize].fields, "  ", done, out),
            Ty::Enum(e) | Ty::Error(e) => {
                let mut variants = String::new();
                for v in p.enums[e as usize].variants.iter().filter(|v| !v.fields.is_empty()) {
                    let _ = write!(variants, "    struct {{\n{}    }} v_{};\n", fields(&v.fields, "      ", done, out), v.name);
                }
                // C has no empty unions.
                let union = if variants.is_empty() { String::new() } else { format!("  union {{\n{variants}  }} u;\n") };
                format!("  {} tag;\n{union}", tag(p.enums[e as usize].variants.len()).1)
            }
            _ => return,
        };
        let _ = writeln!(out, "typedef struct {{\n{body}}} {};", self.type_name(ty));
    }

    /// A C condition that is true when both values are the same. An owned value comes
    /// from `look` or `look_at`.
    pub(crate) fn same(&mut self, ty: TyId, a: &str, b: &str) -> String {
        if ty == TEXT {
            return format!("vet_eq_text({a}, {b})");
        }
        if self.is_simple(ty) {
            return format!("{a} == {b}");
        }
        format!("eq{ty}({}, {})", self.arg(ty, a), self.arg(ty, b))
    }

    fn equality_signature(&mut self, ty: TyId) -> String {
        format!("static bool eq{ty}({}, {})", self.look_param(ty, "x"), self.look_param(ty, "y"))
    }

    /// The type of the elements of the array or list in the place `x`, and their number in C.
    pub(crate) fn elements(&self, ty: TyId, x: &str) -> (TyId, String) {
        match self.p.types[ty as usize] {
            Ty::Array { elem, len } => (elem, len.to_string()),
            Ty::List { elem } => (elem, format!("{x}.len")),
            _ => unreachable!("only an array or a list has elements"),
        }
    }

    /// `eqN`: `==` of Vet for arrays, lists, maps, structs and enums. Not `memcmp`, because of
    /// nan, -0.0, gaps, and the unused bytes of a variant.
    fn equality(&mut self, ty: TyId) {
        let p = self.p;
        let signature = self.equality_signature(ty);
        let (x, y) = (self.param_place(ty, "x"), self.param_place(ty, "y"));
        self.open(&format!("{signature} {{"));
        let fields = |e: &mut Self, fields: &[FieldDef], at: &str| {
            for f in fields {
                let part = |e: &Self, of: &str| e.look_at(f.ty, &format!("{of}{at}.v_{}", f.name));
                let same = e.same(f.ty, &part(e, &x), &part(e, &y));
                e.line(&format!("if (!({same})) return false;"));
            }
        };
        match p.types[ty as usize] {
            Ty::Array { .. } | Ty::List { .. } => {
                let (elem, len) = self.elements(ty, &x);
                if p.list_elem(ty).is_some() {
                    self.line("if (x.len != y.len) return false;");
                }
                let same = self.same(elem, &self.look_at(elem, &format!("{x}.a[i]")), &self.look_at(elem, &format!("{y}.a[i]")));
                self.open(&format!("for (int64_t i = 0; i < {len}; i++) {{"));
                self.line(&format!("if (!({same})) return false;"));
                self.close("}");
            }
            Ty::Map { .. } => self.map_equality(ty, &x, &y),
            Ty::Struct(s) => fields(self, &p.structs[s as usize].fields, ""),
            Ty::Enum(e) | Ty::Error(e) => {
                self.line(&format!("if ({x}.tag != {y}.tag) return false;"));
                self.open(&format!("switch ({x}.tag) {{"));
                for (i, v) in p.enums[e as usize].variants.iter().enumerate().filter(|(_, v)| !v.fields.is_empty()) {
                    self.open(&format!("case {i}:"));
                    fields(self, &v.fields, &format!(".u.v_{}", v.name));
                    self.line("break;");
                    self.indent -= 1;
                }
                self.line("default: break;");
                self.close("}");
            }
            _ => unreachable!("simple types have no function"),
        }
        self.line("return true;");
        self.close("}");
    }

    /// The statement that writes a value into a bug report. `left` is a C pointer to
    /// the count of numbers that the text can still show. An owned value comes from
    /// `look` or `look_at`.
    pub(crate) fn show(&mut self, ty: TyId, value: &str, left: &str) -> String {
        match self.p.types[ty as usize] {
            Ty::Int | Ty::Limited(_) => format!("vet_err_int({value}); vet_shown({left});"),
            Ty::Float => format!("vet_err_float({value}); vet_shown({left});"),
            Ty::Bool => format!("vet_err_bool({value}); vet_shown({left});"),
            Ty::Text => format!("vet_err_quoted({value}); vet_shown({left});"),
            _ => {
                if self.depends_on_file(ty) && self.shown.insert((self.viewer(), ty)) {
                    // It stands in the data before the report that needs it.
                    let (code, indent) = (std::mem::take(&mut self.code), std::mem::take(&mut self.indent));
                    self.show_function(ty);
                    let show = std::mem::replace(&mut self.code, code);
                    self.data.push_str(&show);
                    self.indent = indent;
                }
                format!("{}({}, {left});", self.show_name(ty), self.arg(ty, value))
            }
        }
    }

    /// The file of the current function. Its reports are for the reader of this file.
    fn viewer(&self) -> u32 {
        self.p.file_at(self.p.funcs[self.func as usize].span.start)
    }

    /// Whether the text of a value has the name of a declared type, which is `Token` in one
    /// file and `lexer.Token` in another.
    fn depends_on_file(&self, ty: TyId) -> bool {
        let p = self.p;
        p.files.len() > 1 && p.inside(ty).into_iter().any(|ty| match p.types[ty as usize] {
            Ty::Struct(s) => p.structs[s as usize].span.end > 0,
            Ty::Enum(e) | Ty::Error(e) => p.enums[e as usize].span.end > 0,
            _ => false,
        })
    }

    fn show_name(&self, ty: TyId) -> String {
        match (self.depends_on_file(ty), self.names) {
            (false, _) => format!("show{ty}"),
            (true, None) => format!("show{ty}_{}", self.viewer()),
            // A part must not depend on the number of a file.
            (true, Some(names)) => format!("show{ty}_{}", names.files[self.viewer() as usize]),
        }
    }

    fn show_signature(&mut self, ty: TyId) -> String {
        format!("static __attribute__((cold)) void {}({}, int *left)", self.show_name(ty), self.look_param(ty, "x"))
    }

    /// `showN`: the same text as `write_value` in `value.rs`.
    fn show_function(&mut self, ty: TyId) {
        let p = self.p;
        let viewer = self.viewer();
        let signature = self.show_signature(ty);
        let x = self.param_place(ty, "x");
        self.open(&format!("{signature} {{"));
        let fields = |e: &mut Self, name: &str, fields: &[FieldDef], at: &str| {
            e.open("do {");
            for (i, f) in fields.iter().enumerate() {
                let before = if i == 0 { format!("{name} {{ ") } else { ", ".to_string() };
                e.line(&format!("vet_err({});", sized(&before)));
                e.open("if (*left == 0) {");
                e.line("vet_err(\"...\", 3);");
                e.line("break;");
                e.close("}");
                e.line(&format!("vet_err({});", sized(&format!("{}: ", f.name))));
                let part = e.look_at(f.ty, &format!("{x}{at}.v_{}", f.name));
                let show = e.show(f.ty, &part, "left");
                e.line(&show);
            }
            e.close("} while (false);");
            e.line("vet_err(\" }\", 2);");
        };
        match p.types[ty as usize] {
            Ty::Array { .. } | Ty::List { .. } => {
                let (elem, len) = self.elements(ty, &x);
                self.line(if p.list_elem(ty).is_some() { "vet_err(\"list [\", 6);" } else { "vet_err(\"[\", 1);" });
                self.open(&format!("for (int64_t i = 0; i < {len}; i++) {{"));
                self.line("if (i > 0) vet_err(\", \", 2);");
                self.open(&format!("if (i == {SHOWN} || *left == 0) {{"));
                self.line("vet_err(\"... \", 4);");
                self.line(&format!("vet_err_int({len} - i);"));
                self.line("vet_err(\" more\", 5);");
                self.line("break;");
                self.close("}");
                let part = self.look_at(elem, &format!("{x}.a[i]"));
                let show = self.show(elem, &part, "left");
                self.line(&show);
                self.close("}");
                self.line("vet_err(\"]\", 1);");
            }
            Ty::Map { .. } => self.map_show(ty, &x),
            Ty::Struct(s) => {
                let def = &p.structs[s as usize];
                fields(self, &p.name_for(viewer, def.span, def.plain_name()), &def.fields, "");
            }
            Ty::Enum(e) | Ty::Error(e) => {
                let def = &p.enums[e as usize];
                let def_name = p.name_for(viewer, def.span, def.plain_name());
                self.open(&format!("switch ({x}.tag) {{"));
                for (i, v) in def.variants.iter().enumerate() {
                    let name = format!("{def_name}.{}", v.name);
                    self.open(&format!("case {i}:"));
                    if v.fields.is_empty() {
                        self.line(&format!("vet_err({});", sized(&name)));
                    } else {
                        fields(self, &name, &v.fields, &format!(".u.v_{}", v.name));
                    }
                    self.line("break;");
                    self.indent -= 1;
                }
                self.line("default: break;");
                self.close("}");
                self.line("vet_shown(left);");
            }
            _ => unreachable!("simple types have no function"),
        }
        self.close("}");
    }

    // ------------------------------------------------------------ reports

    fn text(&self, span: Span) -> String {
        source_text(self.p, span)
    }

    fn span(&self, e: ExprId) -> Span {
        self.p.exprs[e as usize].span
    }

    /// The first two lines of a report in the current function.
    pub(crate) fn head(&self, code: &'static str, message: String, at: Span) -> String {
        let mut report = Report::error(code, message, at, None);
        report.func = Some(self.p.funcs[self.func as usize].name.clone());
        let Some(names) = self.names.filter(|n| n.has_marks) else { return to_text(&report, self.src) };
        let (group, first) = &names.lines[self.func as usize];
        let (line, _) = self.src.line_col(at.start);
        to_text_at(&report, self.src, &format!("{LINE}{group}{}", line - first))
    }

    pub(crate) fn blame(&self) -> String {
        format!("  blame     {}\n", self.p.funcs[self.func as usize].name)
    }

    /// The start of the value line of an operand. Empty for a literal.
    pub(crate) fn operand_line(&self, e: ExprId) -> String {
        if is_listed(self.p, e) { value_line(&self.text(self.span(e))) } else { String::new() }
    }

    /// A new site; the result is its address in C. A `NUMBER` in `head` divides it.
    pub(crate) fn site(&mut self, head: &str, names: [&str; 2], end: &str) -> String {
        let name = format!("s{}", self.number());
        let (head, tail) = head.split_once(NUMBER).unwrap_or((head, ""));
        let parts: Vec<String> = [head, tail, names[0], names[1], end].iter().map(|s| format!("{{{}}}", sized(&visible(s)))).collect();
        let _ = writeln!(self.data, "static const vet_site {name} = {{{}}};", parts.join(", "));
        format!("&{name}")
    }

    fn int_site(&mut self, code: &'static str, message: String, id: ExprId, operands: &[ExprId]) -> String {
        let head = self.head(code, message, self.span(id));
        let a = self.operand_line(operands[0]);
        // `a * a` lists `a` once, but two calls with an `edit` can give two values.
        let b = operands.get(1).map(|e| (*e, self.operand_line(*e))).filter(|(e, b)| *b != a || has_edit(self.p, *e)).map_or(String::new(), |(_, b)| b);
        let blame = self.blame();
        self.site(&head, [&a, &b], &blame)
    }

    fn overflow_site(&mut self, id: ExprId, operands: &[ExprId]) -> String {
        let message = format!("overflow: the result of {} does not fit in an Int", self.text(self.span(id)));
        self.int_site("R001", message, id, operands)
    }

    /// The checked index of an array or a list of type `array` in the C place `of`, whose
    /// source text is `name`.
    fn index(&mut self, index: ExprId, array: TyId, of: &str, name: &str, at: Span) -> String {
        let value = self.value(index);
        let Ty::Array { len, .. } = self.p.types[array as usize] else {
            let site = self.length_site(at, name, &[index]);
            return self.temp(INT, &format!("vet_at({value}, {of}.len, {site})"));
        };
        let head = self.head("R003", format!("index {NUMBER} is outside an array of length {len}"), at);
        let line = self.operand_line(index);
        let len_line = value_line(&format!("len({name})"));
        let mut end = self.blame();
        // In `a[len(a)]` the index has the same name.
        if len_line != line {
            end = format!("{len_line}{len}\n{end}");
        }
        let site = self.site(&head, [&line, ""], &end);
        self.temp(INT, &format!("vet_index({value}, {len}, {site})"))
    }

    /// `length_site` of a part or of `byte_at`: the checked `ends` of the text `of`.
    fn text_site(&mut self, id: ExprId, of: ExprId, ends: &[ExprId]) -> String {
        let name = self.text(self.span(of));
        self.length_site(self.span(id), &name, ends)
    }

    /// The site of an operation at `at` that checks `ends` against the length of a text or a
    /// list with the source text `of`. The runtime has the messages.
    pub(crate) fn length_site(&mut self, at: Span, of: &str, ends: &[ExprId]) -> String {
        let head = self.head("R003", String::new(), at);
        let place = head.split_once('\n').map_or("", |(_, rest)| rest);
        let from = self.operand_line(ends[0]);
        // As in `int_site`.
        let to = ends.get(1).map(|e| (*e, self.operand_line(*e))).filter(|(e, to)| *to != from || has_edit(self.p, *e)).map_or(String::new(), |(_, to)| to);
        let len = value_line(&format!("len({of})"));
        // In `t[0..len(t)]` an end has the same name.
        let len = if len == from || len == to { String::new() } else { len };
        let parts: Vec<String> = [place, &from, &to, &len, &self.blame()].iter().map(|s| format!("{{{}}}", sized(&visible(s)))).collect();
        let name = format!("s{}", self.number());
        let _ = writeln!(self.data, "static const vet_text_site {name} = {{{}}};", parts.join(", "));
        format!("&{name}")
    }

    /// A look at `base[from..to]`. The look goes into a temporary, because the ends are
    /// checked in their order among the other parts of the statement. It is valid as long as
    /// `base` is: until the end of the statement for a value that is made here, and else
    /// `own.rs` lets nobody change the variable before the last use (C018).
    pub(crate) fn part(&mut self, id: ExprId, base: ExprId, from: ExprId, to: ExprId) -> String {
        if self.p.exprs[id as usize].ty != TEXT {
            return self.part_of_list(id, base, from, to);
        }
        // `x = copy((take x)[1..2])` gives `x` a new value before the old text ends.
        let is_taken = matches!(self.p.exprs[base as usize].kind, TExprKind::Take(_));
        let text = if is_taken { format!("vet_look({})", self.whole(base)) } else { self.look(base) };
        let start = self.value_before(from, &[to]);
        let end = self.value(to);
        let site = self.text_site(id, base, &[from, to]);
        self.view(&format!("vet_part({text}, {start}, {end}, {site})"))
    }

    /// The same for a list or an array. It points to their elements, so nothing is copied. The
    /// elements of a list are in memory that only its owner frees or moves. The ones of an
    /// array are in the variable, in the temporary of a made value, or in the list around it.
    fn part_of_list(&mut self, id: ExprId, base: ExprId, from: ExprId, to: ExprId) -> String {
        let place = self.whole(base);
        let name = self.text(self.span(base));
        self.window((&place, self.p.exprs[base as usize].ty, &name), from, to, self.span(id))
    }

    /// A temporary for the elements `from..to` of the list or array in the C place `place`, with
    /// its type and its source text. `at` is the place of the whole part.
    fn window(&mut self, (place, ty, name): (&str, TyId, &str), from: ExprId, to: ExprId, at: Span) -> String {
        let (elem, len) = self.elements(ty, place);
        let is_list = self.p.list_elem(ty).is_some();
        let start = self.value_before(from, &[to]);
        let end = self.value(to);
        let site = self.length_site(at, name, &[from, to]);
        let first = self.temp(INT, &format!("vet_items({start}, {end}, {len}, {is_list}, {site})"));
        let part = format!("t{}", self.number());
        // The cast is for an array that came as a `const` pointer. Nobody writes to a look, and
        // an `edit` cannot have such an array.
        let item = self.stored_name(elem);
        self.line(&format!("V{elem} {part} = {{({item} *){place}.a + {first}, {end} - {first}}};"));
        part
    }

    /// A new temporary with a look at a text.
    fn view(&mut self, value: &str) -> String {
        let name = format!("t{}", self.number());
        self.line(&format!("vet_str {name} = {value};"));
        name
    }

    /// Each variable and field path of a contract: name, type, C place, and the
    /// local if it can be without a value. As `find_paths` in `interp.rs`.
    fn contract_paths(&mut self, id: ExprId, found: &mut Vec<(String, TyId, String, Option<LocalId>)>) {
        if let Some((name, place, local)) = self.field_path(id) {
            let ty = self.p.exprs[id as usize].ty;
            // Only the first value with a name is shown. One that always has a value
            // hides all later ones.
            if found.iter().all(|(n, _, _, l)| *n != name || l.is_some()) {
                found.push((name, ty, place, local));
            }
            return;
        }
        for c in children(self.p, id) {
            self.contract_paths(c, found);
        }
    }

    fn field_path(&mut self, id: ExprId) -> Option<(String, String, Option<LocalId>)> {
        match self.p.exprs[id as usize].kind {
            TExprKind::Local(l) => {
                let local = &self.p.funcs[self.func as usize].locals[l as usize];
                Some((local.name.clone(), self.look_at_local(l), self.bound.contains(&l).then_some(l)))
            }
            TExprKind::Old(l) => {
                let name = self.p.funcs[self.func as usize].locals[l as usize].name.clone();
                Some((name, self.look_at_local(l), None))
            }
            TExprKind::Result => Some(("result".to_string(), self.look_at(self.p.exprs[id as usize].ty, "result"), None)),
            TExprKind::Field { base, field } => {
                // A look at a struct is its place, so it can go on to a field.
                let (name, place, local) = self.field_path(base)?;
                let field = self.field_name(base, field);
                let place = self.look_at(self.p.exprs[id as usize].ty, &format!("{place}.v_{field}"));
                Some((format!("{name}.{field}"), place, local))
            }
            TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Bool(_) | TExprKind::Text(_) => {
                let name = self.p.const_at(self.span(id))?.0.to_string();
                let is_text = self.p.exprs[id as usize].ty == TEXT;
                Some((name, if is_text { self.look(id) } else { self.value(id) }, None))
            }
            _ => None,
        }
    }

    fn field_name(&self, base: ExprId, field: u32) -> &'a str {
        &self.p.field(self.p.exprs[base as usize].ty, field).name
    }

    /// Checks one contract. The report shows its values, so it gets its own cold
    /// function. For `requires` that function takes the site of the call from `site`.
    fn contract(&mut self, id: ExprId, code: &'static str) {
        let alive = self.alive.len();
        self.bound.clear();
        bound_locals(self.p, id, &mut self.bound);
        self.open("{");
        for l in self.bound.clone() {
            let ty = self.p.funcs[self.func as usize].locals[l as usize].ty;
            let (type_name, name) = (self.type_name(ty), self.local(l));
            // The call of the report function reads it, also without a value.
            let start = if self.is_simple(ty) && ty != TEXT { "0" } else { "{0}" };
            self.line(&format!("{type_name} {name} = {start};"));
            self.line(&format!("bool h{l} = false;"));
        }
        let ok = self.value(id);
        let mut paths = vec![];
        self.contract_paths(id, &mut paths);

        let requires = code == "R012";
        let head = self.head(code, format!("contract broken: {}", self.text(self.span(id))), self.span(id));
        // The place of a broken `requires` is the call, and the site has it.
        let head = if requires { head.split_inclusive('\n').next().unwrap_or("").to_string() } else { head };
        let (mut params, mut args) = if requires { (vec!["const vet_site *site".to_string()], vec!["site".to_string()]) } else { (vec![], vec![]) };
        let mut body = String::new();
        for (i, (name, ty, place, local)) in paths.iter().enumerate() {
            params.push(self.look_param(*ty, &format!("x{i}")));
            args.push(self.arg(*ty, place));
            let mut conditions = vec![];
            if let Some(l) = local {
                params.push(format!("bool h{i}"));
                args.push(format!("h{l}"));
                conditions.push(format!("h{i}"));
            }
            conditions.extend(paths[..i].iter().enumerate().filter(|(_, p)| p.0 == *name).map(|(k, _)| format!("!h{k}")));
            let when = if conditions.is_empty() { String::new() } else { format!("if ({}) ", conditions.join(" && ")) };
            let value = self.param_place(*ty, &format!("x{i}"));
            let show = self.show(*ty, &value, "&left");
            let _ = writeln!(body, "  {when}{{\n    int left = {SHOWN_NUMBERS};\n    vet_err({});\n    {show}\n    vet_err(\"\\n\", 1);\n  }}", sized(&value_line(name)));
        }
        let end = if requires {
            body.insert_str(0, "  vet_err_str(site->head);\n");
            "site->end".to_string()
        } else {
            format!("(vet_str){{{}}}", sized(&self.blame()))
        };
        let name = format!("c{}", self.number());
        let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
        let _ = writeln!(self.data, "VET_STOP void {name}({params}) {{\n  vet_bug_begin((vet_str){{{}}});\n{body}  vet_bug_end({end});\n}}", sized(&head));
        self.line(&format!("if (VET_RARE(!{ok})) {name}({});", args.join(", ")));
        self.free_down_to(alive);
        self.close("}");
        self.bound.clear();
    }

    /// The part of an R012 report that depends on the call.
    fn call_site(&mut self, at: Span) -> String {
        let head = self.head("R012", String::new(), at);
        let place = head.split_once('\n').map_or("", |(_, rest)| rest).to_string();
        self.site(&place, ["", ""], "  blame     caller\n")
    }

    // ------------------------------------------------------------ functions

    fn has_requires(&self, f: u32) -> bool {
        let f = &self.p.funcs[f as usize];
        f.is_pub && f.requires.iter().any(|c| !c.debug)
    }

    fn result_type(&self, f: u32) -> String {
        format!("R{f}_{}", self.p.funcs[f as usize].name)
    }

    fn params(&mut self, f: u32) -> Vec<String> {
        let p = self.p;
        p.funcs[f as usize].params.iter().enumerate().map(|(i, l)| {
            let name = format!("v{i}_{}", l.name);
            match l.hold {
                Hold::Look => self.look_param(l.ty, &name),
                Hold::Own => self.param(l.ty, &name),
                // `restrict` is true because of rule O8 and the copies in `call`.
                Hold::Edit => format!("{} *restrict {name}", self.stored_name(l.ty)),
                // The function changes the elements and never the length, so it needs no way
                // back to the list of the caller.
                Hold::EditRun => self.look_param(l.ty, &name),
            }
        }).collect()
    }

    fn signature(&mut self, f: u32) -> String {
        let func = &self.p.funcs[f as usize];
        let ret = if func.errors.is_empty() { self.type_name(func.ret) } else { self.result_type(f) };
        let params = self.params(f);
        let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
        format!("static {ret} {}({params})", self.function_name(f))
    }

    /// The copies of one function have the same name in the source, so theirs has a number. A
    /// function of another file than the first has the number of its file.
    fn function_name(&self, f: u32) -> String {
        let func = &self.p.funcs[f as usize];
        if let Some(names) = self.names {
            let name = &names.funcs[f as usize];
            return if f < self.p.declared { name.clone() } else { format!("{name}_{}_{}", names.files[self.owner as usize], func.name) };
        }
        let file = self.p.file_at(func.span.start);
        match func.type_args.is_empty() {
            false => format!("g{f}_{}", func.name),
            true if file as usize + 1 < self.p.files.len() => format!("w{file}_{}", func.name),
            true => format!("v_{}", func.name),
        }
    }

    fn requires_signature(&mut self, f: u32) -> String {
        let mut params = self.params(f);
        params.push("const vet_site *site".to_string());
        format!("static void q{f}_{}({})", self.p.funcs[f as usize].name, params.join(", "))
    }

    fn requires(&mut self, f: u32) {
        let signature = self.requires_signature(f);
        self.open(&format!("{signature} {{"));
        for c in self.p.funcs[f as usize].requires.iter().filter(|c| !c.debug) {
            self.contract(c.expr, "R012");
        }
        self.close("}");
    }

    fn has_ensures(&self) -> bool {
        let f = &self.p.funcs[self.func as usize];
        f.is_pub && f.ensures.iter().any(|c| !c.debug)
    }

    /// Whether native code of the function `f` has this value: only for a clause that it checks.
    pub(crate) fn has_old(&self, f: u32, old: &Old) -> bool {
        let f = &self.p.funcs[f as usize];
        f.is_pub && !f.ensures[old.ensures as usize].debug
    }

    /// Declares a variable with the value of an expression.
    fn keep(&mut self, local: LocalId, init: ExprId) {
        let alive = self.alive.len();
        let (ty, name) = (self.local_type(local), self.local(local));
        self.line(&format!("{ty} {name};"));
        self.scoped(|e| {
            e.into(init, &name);
            e.free_down_to(alive);
        });
    }

    fn function(&mut self, f: u32) {
        let func = &self.p.funcs[f as usize];
        let signature = self.signature(f);
        self.open(&format!("{signature} {{"));
        let checks = self.has_ensures();
        if checks && func.ret != UNIT {
            let ty = self.type_name(func.ret);
            self.line(&format!("{ty} result;"));
        }
        let olds: Vec<&Old> = func.olds.iter().filter(|o| self.has_old(f, o)).collect();
        for o in &olds {
            self.keep(o.local, o.expr);
        }
        self.block(&func.body);
        if func.ret != UNIT {
            // The checker knows that each path has a `return`. Clang does not.
            self.line("vet_never();");
        }
        if checks {
            self.line("finish:;");
            for c in func.ensures.iter().filter(|c| !c.debug) {
                self.contract(c.expr, "R013");
            }
            for o in olds {
                let ty = func.locals[o.local as usize].ty;
                if self.p.is_owned(ty) {
                    let name = self.local(o.local);
                    self.free_value(ty, &name);
                }
            }
        }
        if func.ret == UNIT || checks {
            self.give(if func.ret == UNIT { None } else { Some("result") });
        }
        self.close("}");
    }

    /// Returns a value that is ready.
    fn give(&mut self, value: Option<&str>) {
        if self.p.funcs[self.func as usize].errors.is_empty() {
            return self.line(&value.map_or("return;".to_string(), |v| format!("return {v};")));
        }
        self.open("{");
        let ty = self.result_type(self.func);
        self.line(&format!("{ty} done;"));
        self.line("done.tag = 0;");
        if let Some(v) = value {
            self.line(&format!("done.u.ok = {v};"));
        }
        self.line("return done;");
        self.close("}");
    }

    /// `begin`, which prepares the call of `main` and cleans up after it. Empty if there is
    /// nothing to do around the call. The parameters and the texts belong to `begin`, because
    /// `main` only looks at them. The runtime has the reading and its reports.
    fn begin(&mut self, main: u32) -> String {
        let func = &self.p.funcs[main as usize];
        if func.params.is_empty() && func.ret == UNIT && !self.has_requires(main) {
            return String::new();
        }
        self.func = main;
        // The constants of all functions are written already, so these stand here.
        let data = std::mem::take(&mut self.data);
        let (mut first, mut last, mut args) = (String::new(), String::new(), vec![]);
        if self.has_requires(main) {
            // Nothing calls `main`, so its own name is the place. A `main` with parameters
            // has no `requires`.
            let site = self.call_site(func.span);
            let _ = write!(first, "  q{main}_main({site});\n");
        }
        for l in &func.params {
            // The runtime writes the message, because only it knows the argument and the byte.
            let head = self.head("R016", NUMBER.to_string(), l.span);
            let (wrong, memory) = (self.site(&head, ["", ""], "  blame     caller\n"), self.memory_site(l.span));
            if l.ty == TEXT {
                let _ = write!(first, "  vet_text input = vet_read_input({wrong}, {memory});\n");
                last += "  vet_free_text(input);\n";
                args.push("vet_look(input)".to_string());
            } else {
                let _ = write!(first, "  vet_text *args = vet_make_args({wrong}, {memory});\n");
                last += "  vet_free_args(args);\n";
                args.push(format!("(V{TEXT}){{args, vet_arg_count}}"));
            }
        }
        let result = if func.ret == UNIT { "" } else { "vet_exit_code = (int)" };
        let begin = format!("static void begin(void) {{\n{first}  {result}v_main({});\n{last}}}\n", args.join(", "));
        std::mem::replace(&mut self.data, data) + &begin
    }

    /// `main` and, in an optimized build, the table of recursive functions for R006.
    pub(crate) fn start(&mut self) -> String {
        let p = self.p;
        let Some(main) = p.main() else { return String::new() };
        let mut out = self.begin(main as u32);
        let mut before = String::new();
        let first = if out.is_empty() { "v_main" } else { "begin" };
        let has_args = p.funcs[main].params.iter().any(|l| l.ty != TEXT);
        let params = if has_args { "int argc, char **argv" } else { "void" };
        // In a quick build, each file has its own rows. See `parts.rs`.
        let rows = if self.names.is_none() { self.recursive_rows() } else { vec![] };
        if !rows.is_empty() {
            let _ = write!(out, "static const vet_recursive recursive[] = {{\n{}}};\n", rows.concat());
            before = format!("  vet_recursives = recursive;\n  vet_recursive_count = {};\n", rows.len());
        }
        if has_args {
            before += "  vet_keep_args(argc, argv);\n";
        }
        format!("{out}int main({params}) {{\n{before}  return vet_start({first});\n}}\n")
    }

    /// The rows for the functions of `calls` that can call themselves. Files never use each other in
    /// a circle, so all calls of such a circle are in one file, or in copies that this file has.
    pub(crate) fn recursive_rows(&mut self) -> Vec<String> {
        let mut rows = vec![];
        for (f, call) in self.recursive_calls() {
            self.func = f;
            // With several calls, the report cannot tell which one it was.
            let at = call.unwrap_or(self.p.funcs[f as usize].span);
            let head = self.head("R006", String::new(), at);
            let end = format!("{}{}", head.split_once('\n').map_or("", |(_, rest)| rest), self.blame());
            rows.push(format!("  {{\"{}\", {{{}}}}},\n", self.function_name(f), sized(&end)));
        }
        rows
    }

    /// The functions that can call themselves, directly or through others. With the
    /// call that leads back, if there is only one in the function.
    fn recursive_calls(&self) -> Vec<(u32, Option<Span>)> {
        // Only the functions in `calls` count, because a quick build asks this for each file.
        let mut funcs: Vec<u32> = self.calls.iter().flat_map(|(from, to, _)| [*from, *to]).collect();
        funcs.sort_unstable();
        funcs.dedup();
        let place = |f: u32| funcs.binary_search(&f).expect("it is in `calls`") as u32;
        let calls: Vec<(u32, u32)> = self.calls.iter().map(|(from, to, _)| (place(*from), place(*to))).collect();
        let group = call_groups(funcs.len(), &calls);
        // For each function, how many of its calls lead back to it, and the first one.
        let mut back: Vec<(u32, Option<Span>)> = vec![(0, None); funcs.len()];
        for ((from, _), (_, _, span)) in calls.iter().zip(&self.calls).filter(|((from, to), _)| group[*from as usize] == group[*to as usize]) {
            let (count, first) = &mut back[*from as usize];
            *count += 1;
            first.get_or_insert(*span);
        }
        funcs.into_iter().zip(back).filter(|(_, (count, _))| *count > 0).map(|(f, (count, first))| (f, first.filter(|_| count == 1))).collect()
    }

    // ------------------------------------------------------------ statements

    fn block(&mut self, stmts: &'a [StmtId]) {
        for s in stmts {
            self.statement(*s);
        }
    }

    fn statement(&mut self, id: StmtId) {
        let p = self.p;
        let alive = self.alive.len();
        match &p.stmts[id as usize].kind {
            TStmtKind::Let { local, init } => self.keep(*local, *init),
            TStmtKind::Assign { place, value, frees } => self.scoped(|e| {
                e.assign(place, *value, frees);
                e.free_down_to(alive);
            }),
            TStmtKind::Expr(x) => self.scoped(|e| {
                e.value(*x);
                e.free_down_to(alive);
            }),
            TStmtKind::If { cond, then, otherwise } => {
                let cond = self.value(*cond);
                self.free_down_to(alive);
                if otherwise.is_empty() && self.add_if(&cond, then) {
                    return;
                }
                self.open(&format!("if ({cond}) {{"));
                self.block(then);
                if !otherwise.is_empty() {
                    self.close("} else {");
                    self.indent += 1;
                    self.block(otherwise);
                }
                self.close("}");
            }
            TStmtKind::While { cond, body, exit_frees } => {
                self.open("for (;;) {");
                let cond = self.value(*cond);
                self.free_down_to(alive);
                if cond != "true" {
                    self.line(&format!("if (!{cond}) break;"));
                }
                self.loop_body(body, exit_frees);
            }
            TStmtKind::For { local, start, end, body, exit_frees } => {
                let start = self.value_before(*start, &[*end]);
                let end = self.value(*end);
                let (name, last) = (self.local(*local), format!("t{}", self.number()));
                // `end` can be a variable that the body changes, so the loop has a
                // copy. The body cannot change `name`.
                self.open(&format!("for (int64_t {name} = {start}, {last} = {end}; {name} < {last}; {name}++) {{"));
                self.loop_body(body, exit_frees);
                self.free_down_to(alive);
            }
            TStmtKind::ForEach { local, items, body, exit_frees } if p.exprs[*items as usize].ty != TEXT => {
                // As for a text: one look for all rounds, because the body cannot change the
                // list or the array (C018). So no round needs a check of the index.
                let looked = self.look(*items);
                let ty = p.exprs[*items as usize].ty;
                if p.map_parts(ty).is_some() {
                    let name = self.local(*local);
                    self.open_keys(ty, &looked, &name);
                    self.loop_body(body, exit_frees);
                    return self.free_down_to(alive);
                }
                let (list, (elem, len)) = if let Some(elem) = p.list_elem(ty) {
                    let list = format!("t{}", self.number());
                    self.line(&format!("V{elem} {list} = {looked};"));
                    (list.clone(), (elem, format!("{list}.len")))
                } else {
                    let found = self.elements(ty, &looked);
                    (looked, found)
                };
                let (name, at, item) = (self.local(*local), format!("i{}", self.number()), self.type_name(elem));
                self.open(&format!("for (int64_t {at} = 0; {at} < {len}; {at}++) {{"));
                self.line(&format!("{item} {name} = {list}.a[{at}];"));
                self.loop_body(body, exit_frees);
                self.free_down_to(alive);
            }
            TStmtKind::ForEach { local, items, body, exit_frees } => {
                let text = self.look(*items);
                // One look for all rounds: the body cannot change the text (C018), and a text
                // that is made here waits in `alive` below the body.
                let text = self.view(&text);
                let (name, at) = (self.local(*local), format!("i{}", self.number()));
                self.open(&format!("for (int64_t {at} = 0; {at} < (int64_t){text}.size;) {{"));
                self.line(&format!("int64_t {name} = vet_next_char({text}, &{at});"));
                self.loop_body(body, exit_frees);
                self.free_down_to(alive);
            }
            TStmtKind::Match { scrutinee, arms } => {
                let value = self.matched(*scrutinee);
                let cases: Vec<_> = arms.iter().map(|a| (&a.pat, &a.body)).collect();
                self.switch(*scrutinee, &value, &cases, |e, body| e.block(body));
                self.free_down_to(alive);
            }
            TStmtKind::Return { value, frees } => {
                self.give_result(*value, frees);
                self.alive.truncate(alive);
            }
            TStmtKind::Fail { value: x, frees } => {
                self.open("{");
                let tag = self.error_tag(p.exprs[*x as usize].ty);
                let ty = self.result_type(self.func);
                self.line(&format!("{ty} failed;"));
                self.line(&format!("failed.tag = {tag};"));
                self.into(*x, &format!("failed.u.e{}", tag - 1));
                self.frees(frees);
                self.free_above(0);
                self.alive.truncate(alive);
                self.line("return failed;");
                self.close("}");
            }
            TStmtKind::Break => {
                let open = self.loops.last_mut().expect("the parser allows `break` only in a loop");
                open.is_used = true;
                let (label, alive) = (open.label, open.alive);
                self.free_above(alive);
                self.line(&format!("goto end{label};"));
            }
            TStmtKind::Continue => {
                let alive = self.loops.last().expect("the parser allows `continue` only in a loop").alive;
                self.free_above(alive);
                self.line("continue;");
            }
            TStmtKind::Free(paths) => self.frees(paths),
        }
    }

    /// Writes `if cond { x = x + n; }` as `x = x + (cond ? n : 0);`, also for `-`, if
    /// `n` is an Int literal or variable. Otherwise writes nothing and returns false.
    ///
    /// Clang does this itself for a plain `+`, but not when the overflow check adds a
    /// branch. Without it, counting is slow when the processor cannot guess `cond`. The
    /// check stays: adding 0 never overflows, so it stops for the same values as before.
    ///
    /// The cost: a short loop with a condition that is almost never true became 12%
    /// slower, because the processor guesses that branch well. With a random condition
    /// a loop became 44% faster. `bench/RESULTS.md` has the numbers.
    fn add_if(&mut self, cond: &str, then: &'a [StmtId]) -> bool {
        let p = self.p;
        let [only] = then else { return false };
        let TStmtKind::Assign { place, value, .. } = &p.stmts[*only as usize].kind else { return false };
        let sum = &p.exprs[*value as usize];
        let TExprKind::Binary { op: op @ (BinOp::Add | BinOp::Sub), lhs, rhs, .. } = &sum.kind else { return false };
        let same = place.steps.is_empty() && matches!(p.exprs[*lhs as usize].kind, TExprKind::Local(l) if l == place.local);
        let plain = matches!(p.exprs[*rhs as usize].kind, TExprKind::Int(_) | TExprKind::Local(_));
        if sum.ty != INT || !same || !plain {
            return false;
        }
        self.scoped(|e| {
            let target = e.local(place.local);
            let n = e.value(*rhs);
            let n = e.temp(INT, &format!("{cond} ? {n} : 0"));
            let new = e.binary(*value, *op, (*lhs, &target), (*rhs, &n));
            e.line(&format!("{target} = {new};"));
        });
        true
    }

    /// The rest of a loop that is open. Closes it.
    fn loop_body(&mut self, body: &'a [StmtId], exit_frees: &[OwnPath]) {
        let label = self.number();
        self.loops.push(OpenLoop { label, is_used: false, alive: self.alive.len() });
        self.block(body);
        self.close("}");
        // Only the normal end comes here: a `break` jumps behind it.
        self.frees(exit_frees);
        if self.loops.pop().is_some_and(|l| l.is_used) {
            self.line(&format!("end{label}:;"));
        }
    }

    /// The result is ready before the first value ends, because it can come from one.
    fn give_result(&mut self, value: Option<ExprId>, frees: &[OwnPath]) {
        let checks = self.has_ensures();
        let Some(value) = value else {
            self.frees(frees);
            self.free_above(0);
            return if checks { self.line("goto finish;") } else { self.give(None) };
        };
        if checks {
            self.scoped(|e| {
                e.into(value, "result");
                e.exit_code(value, "result");
                e.frees(frees);
                e.free_above(0);
            });
            self.line("goto finish;");
        } else if self.p.funcs[self.func as usize].errors.is_empty() {
            self.scoped(|e| {
                let mut v = e.value(value);
                let ty = e.p.exprs[value as usize].ty;
                if !e.is_simple(ty) && e.is_inside_owned(value) {
                    v = e.temp(ty, &v);
                }
                e.given(&v);
                e.exit_code(value, &v);
                e.frees(frees);
                e.free_above(0);
                e.line(&format!("return {v};"));
            });
        } else {
            self.open("{");
            let ty = self.result_type(self.func);
            self.line(&format!("{ty} done;"));
            self.line("done.tag = 0;");
            self.into(value, "done.u.ok");
            self.frees(frees);
            self.free_above(0);
            self.line("return done;");
            self.close("}");
        }
    }

    /// In `main`, checks the returned value `value`, which is `v` in C, as an exit code.
    fn exit_code(&mut self, value: ExprId, v: &str) {
        let func = &self.p.funcs[self.func as usize];
        if func.name != "main" || func.ret != INT {
            return;
        }
        let head = self.head("R015", format!("the exit code {NUMBER} is not from 0 to {MAX_EXIT_CODE}"), self.span(value));
        let (line, blame) = (self.operand_line(value), self.blame());
        let site = self.site(&head, [&line, ""], &blame);
        self.line(&format!("vet_check_exit_code({v}, {MAX_EXIT_CODE}, {site});"));
    }

    /// The `tag` for an error type in the result of the current function.
    fn error_tag(&self, ty: TyId) -> usize {
        let (Ty::Enum(id) | Ty::Error(id)) = self.p.types[ty as usize] else { unreachable!("only an error can fail") };
        1 + self.p.funcs[self.func as usize].errors.iter().position(|e| *e == id).expect("the checker knows the errors of a function")
    }

    /// The C place of an assignment or an `edit`, and its type. Its indexes are ready. For a
    /// part, it is a temporary with a `V`: no other argument can change the list or its
    /// elements then (C018), and one of them can change a variable in the ends.
    fn place(&mut self, place: &Place) -> (String, TyId) {
        let root = &self.p.funcs[self.func as usize].locals[place.local as usize];
        let mut target = self.local(place.local);
        let (mut ty, mut name) = (root.ty, root.name.clone());
        for step in &place.steps {
            match step.kind {
                StepKind::Field(f) => {
                    let _ = write!(target, ".v_{}", self.p.field(ty, f).name);
                }
                StepKind::Index(index) => {
                    let i = self.index(index, ty, &target, &name, step.span);
                    let _ = write!(target, ".a[{i}]");
                }
                StepKind::Key(key) => target = self.map_value(key, ty, &target, &name, step.span),
                StepKind::Part(from, to) => target = self.window((&target, ty, &name), from, to, step.span),
            }
            ty = step.ty;
            name = self.text(step.span);
        }
        (target, ty)
    }

    /// `frees` is what is left of the old value of a variable or a field. An element is
    /// always whole, and `OwnPath` has no indexes, so its old value is freed here.
    fn assign(&mut self, place: &Place, value: ExprId, frees: &[OwnPath]) {
        let (target, ty) = self.place(place);
        // `a = [a[1], a[0]]` must read the old elements, and in `a = change(edit a)` the
        // function has a pointer to `a`, so these are built elsewhere (`uses_local`). If the
        // value stops early, no code can see a half-built variable: either the program ends
        // or the function returns. But the caller sees the target of an `edit` parameter
        // after an error, so a value with a `?` is built elsewhere too.
        let is_owned = self.p.is_owned(ty);
        let is_seen = self.p.funcs[self.func as usize].locals[place.local as usize].is_edit() && self.can_leave(value);
        if !self.is_simple(ty) && !is_owned && !is_seen && !uses_local(self.p, value, place.local) {
            return self.into(value, &target);
        }
        // An owned value is always finished first: it can read the old one, which ends
        // then.
        let value = self.value(value);
        self.given(&value);
        self.frees(frees);
        if is_owned && place.steps.iter().any(|s| matches!(s.kind, StepKind::Index(_) | StepKind::Key(_))) {
            self.free_value(ty, &target);
        }
        // Clang warns about `x = x`.
        if value != target {
            self.line(&format!("{target} = {value};"));
        }
    }

    /// Whether a `?` or a `fail` in the expression can end the function.
    fn can_leave(&self, id: ExprId) -> bool {
        matches!(self.p.exprs[id as usize].kind, TExprKind::Try { .. } | TExprKind::Fail(_)) || children(self.p, id).iter().any(|c| self.can_leave(*c))
    }

    // ------------------------------------------------------------ match

    /// Runs the first arm that fits. `value` comes from `matched` of the scrutinee. It is
    /// used many times, so it must be a plain place.
    fn switch<B: Copy>(&mut self, scrutinee: ExprId, value: &str, arms: &[(&TPattern, B)], body: impl Fn(&mut Self, B)) {
        let ty = self.p.exprs[scrutinee as usize].ty;
        let mut owned = self.taken_apart(scrutinee, value);
        // Clang warns about a `switch` on a Bool. A third arm would never run.
        if ty == BOOL {
            let (pattern, first) = arms[0];
            let TPatternKind::Bool(b) = pattern.kind else { return body(self, first) };
            self.open(&format!("if ({}{value}) {{", if b { "" } else { "!" }));
            body(self, first);
            if let Some((_, second)) = arms.get(1) {
                self.close("} else {");
                self.indent += 1;
                body(self, *second);
            }
            return self.close("}");
        }
        let on = match ty {
            // A case can have a number that a small field cannot hold.
            INT => format!("(int64_t){value}"),
            TEXT => self.text_case(value, owned.take().is_some(), arms.iter().map(|a| a.0)),
            _ => format!("{value}.tag"),
        };
        self.open(&format!("switch ({on}) {{"));
        for (i, (pattern, b)) in arms.iter().enumerate() {
            let case = |pattern: &TPattern| match pattern.kind {
                TPatternKind::Int(n) => format!("case {}", int_text(n)),
                TPatternKind::Variant { variant, .. } => format!("case {variant}"),
                _ => unreachable!("`_` is the last arm, and only a Bool has Bool arms"),
            };
            let case = match pattern.sides() {
                // The arms cover every value. Clang does not know that, so the last
                // one takes the rest.
                _ if i + 1 == arms.len() => "default".to_string(),
                // `text_case` gives all texts of an arm the number of the arm.
                [TPattern { kind: TPatternKind::Text(_), .. }, ..] => format!("case {i}"),
                sides => sides.iter().map(case).collect::<Vec<_>>().join(": "),
            };
            self.arm(&case, pattern, value, |e| {
                if let Some(ty) = owned {
                    e.free_rest(pattern, ty, value);
                }
                body(e, *b);
            });
        }
        self.close("}");
    }

    /// What a `match` works on. A text that has an owner already is only looked at.
    fn matched(&mut self, scrutinee: ExprId) -> String {
        if self.p.exprs[scrutinee as usize].ty == TEXT && !self.p.makes_value(scrutinee) { self.look(scrutinee) } else { self.value(scrutinee) }
    }

    /// The number of the case whose text is the one in `value`, or -1. All comparisons come
    /// before the first case, which can free or change the text. They stand one after the
    /// other, because Clang has a limit for an `else if` inside an `else if`.
    ///
    /// No case has a name for a part of the text, so an owned one is freed here once. With
    /// one free in each case, Clang needed more than 20 seconds for 1,200 cases.
    fn text_case<'p>(&mut self, value: &str, is_owned: bool, patterns: impl Iterator<Item = &'p TPattern>) -> String {
        let text = if is_owned { self.look_at(TEXT, value) } else { value.to_string() };
        let case = self.temp(INT, "-1");
        for (i, pattern) in patterns.enumerate() {
            for side in pattern.sides() {
                match &side.kind {
                    TPatternKind::Text(wanted) => self.line(&format!("if ({case} < 0 && vet_eq_text({text}, (vet_str){{{}}})) {case} = {i};", sized(wanted))),
                    // Clang warns about a part that nothing reads.
                    _ if i == 0 => self.line(&format!("(void){text};")),
                    _ => {}
                }
            }
        }
        if is_owned {
            self.free_value(TEXT, value);
        }
        case
    }

    /// One case of a `switch`. `value` is the enum or error that the pattern takes
    /// its fields from.
    fn arm(&mut self, case: &str, pattern: &TPattern, value: &str, body: impl FnOnce(&mut Self)) {
        self.open(&format!("{case}: {{"));
        if let TPatternKind::Variant { id, variant, binds } = &pattern.kind {
            let variant = &self.p.enums[*id as usize].variants[*variant as usize];
            for bind in binds {
                let field = &variant.fields[bind.field as usize];
                let from = format!("{value}.u.v_{}.v_{}", variant.name, field.name);
                let name = self.local(bind.local);
                if self.bound.contains(&bind.local) {
                    self.line(&format!("{name} = {from};"));
                    self.line(&format!("h{} = true;", bind.local));
                } else {
                    let ty = self.type_name(field.ty);
                    self.line(&format!("{ty} {name} = {from};"));
                }
            }
        }
        body(self);
        self.line("break;");
        self.close("}");
    }

    /// The value of a case. The case is the only code that knows its temporaries.
    fn arm_value(&mut self, arm: &'a TExprArm, dest: &str) {
        if let TExprKind::Fail(stmt) = self.p.exprs[arm.value as usize].kind {
            return self.statement(stmt);
        }
        let alive = self.alive.len();
        self.into(arm.value, dest);
        self.frees(&arm.frees);
        self.free_down_to(alive);
    }

    fn catch(&mut self, call: ExprId, arms: &'a [TExprArm], frees: &[OwnPath], dest: &str) {
        let (result, f) = self.failing_call(call);
        let p = self.p;
        self.open(&format!("if ({result}.tag == 0) {{"));
        if !dest.is_empty() {
            self.line(&format!("{dest} = {result}.u.ok;"));
        }
        self.frees(frees);
        self.close("} else {");
        self.indent += 1;
        // The tag of the result names the error type and the tag of the error names
        // the variant. All errors start with their tag, so C allows to read it
        // through `e0` (C11 6.5.2.3, common initial sequence), but only if the tags have one size.
        let sizes: Vec<u64> = p.funcs[f as usize].errors.iter().map(|e| tag(p.enums[*e as usize].variants.len()).0).collect();
        let number = match sizes.iter().all(|size| *size == sizes[0]) {
            true => format!("{result}.u.e0.tag"),
            false => (1..sizes.len()).fold(format!("{result}.u.e0.tag"), |other, n| format!("({result}.tag == {} ? {result}.u.e{n}.tag : {other})", n + 1)),
        };
        self.open(&format!("switch ((uint64_t){result}.tag << 32 | {number}) {{"));
        for (i, a) in arms.iter().enumerate() {
            let mut keys = vec![];
            let mut place = String::new();
            for side in a.pat.sides() {
                if let TPatternKind::Variant { id, variant, .. } = side.kind {
                    let n = p.funcs[f as usize].errors.iter().position(|e| *e == id).expect("the call can fail with it");
                    keys.push(format!("case {}ULL", (n as u64 + 1) << 32 | variant as u64));
                    place = format!("{result}.u.e{n}");
                }
            }
            let case = if i + 1 == arms.len() { "default".to_string() } else { keys.join(": ") };
            self.arm(&case, &a.pat, &place, |e| {
                match a.pat.kind {
                    TPatternKind::Variant { id, .. } => {
                        let ty = p.enums[id as usize].ty;
                        if p.is_owned(ty) {
                            e.free_rest(&a.pat, ty, &place);
                        }
                    }
                    _ => e.free_error(&result, f),
                }
                e.arm_value(a, dest);
            });
        }
        self.close("}");
        self.close("}");
    }

    // ------------------------------------------------------------ expressions

    pub(crate) fn local(&mut self, l: LocalId) -> String {
        let func = &self.p.funcs[self.func as usize];
        let local = &func.locals[l as usize];
        if func.olds.iter().any(|o| o.local == l) {
            return format!("o{l}");
        }
        let name = format!("v{l}_{}", local.name);
        if local.hold == Hold::Edit {
            return format!("(*{name})");
        }
        if (l as usize) < func.params.len() { self.param_place(local.ty, &name) } else { name }
    }

    /// Writes the code that prepares a call. Returns the call itself in C, which the
    /// caller must write once, and the number of the function.
    fn call(&mut self, id: ExprId) -> (String, u32) {
        let p = self.p;
        let TExprKind::Call { func, args } = &p.exprs[id as usize].kind else { unreachable!("only a call") };
        let f = &p.funcs[*func as usize];
        let mut given: Vec<String> = vec![];
        let mut kept: Vec<String> = vec![];
        // The variables that the called function changes while it runs.
        let edited: Vec<LocalId> = args.iter().filter_map(|a| if let TExprKind::Edit { place, .. } = &p.exprs[*a as usize].kind { Some(place.local) } else { None }).collect();
        for (i, (a, l)) in args.iter().zip(&f.params).enumerate() {
            if let TExprKind::Edit { place, .. } = &p.exprs[*a as usize].kind {
                // The place itself: a temporary would lose the change. The text for a run reads
                // `a` and `len` in the call, because another argument can still make the list grow.
                let (place, ty) = self.place(place);
                given.push(if l.hold == Hold::EditRun { self.run(&place, ty) } else { format!("&{place}") });
                continue;
            }
            let looks = p.is_owned(l.ty) && l.hold == Hold::Look;
            let mut value = if looks { self.look(*a) } else { self.value_before(*a, &args[i + 1..]) };
            // The called function would see its own change through the other pointer.
            if self.by_pointer(l.ty) && self.path_of(*a, &value).is_some_and(|l| edited.contains(&l)) {
                value = self.temp(l.ty, &value);
            }
            given.push(self.arg(l.ty, &value));
            if p.is_owned(l.ty) && !looks {
                kept.push(value);
            }
        }
        // Only now: until the last argument is ready, a `?` must free the others.
        for value in kept {
            self.given(&value);
        }
        self.calls.push((self.func, *func, self.span(id)));
        let call = format!("{}({})", self.function_name(*func), given.join(", "));
        if self.has_requires(*func) {
            let site = self.call_site(self.span(id));
            given.push(site);
            self.line(&format!("q{func}_{}({});", f.name, given.join(", ")));
        }
        (call, *func)
    }

    /// A call that can fail. Returns the temporary with its result.
    fn failing_call(&mut self, id: ExprId) -> (String, u32) {
        let (call, f) = self.call(id);
        let name = format!("t{}", self.number());
        let ty = self.result_type(f);
        self.line(&format!("{ty} {name} = {call};"));
        (name, f)
    }

    /// `call?`: an error leaves the current function.
    fn try_call(&mut self, call: ExprId, frees: &[OwnPath]) -> String {
        let p = self.p;
        let (result, f) = self.failing_call(call);
        let errors = &p.funcs[f as usize].errors;
        self.open(&format!("if ({result}.tag != 0) {{"));
        let ty = self.result_type(self.func);
        self.line(&format!("{ty} failed;"));
        self.open(&format!("switch ({result}.tag) {{"));
        for (i, e) in errors.iter().enumerate() {
            let tag = self.error_tag(p.enums[*e as usize].ty);
            let case = if i + 1 == errors.len() { "default".to_string() } else { format!("case {}", i + 1) };
            self.line(&format!("{case}: failed.tag = {tag}; failed.u.e{} = {result}.u.e{i}; break;", tag - 1));
        }
        self.close("}");
        // shortcut: each `?` frees every live variable itself, so the C text grows with
        // variables times `?`. 200 variables with a `?` each give 682 KB, and Clang did
        // not finish 800 in 2.5 minutes. Shared ways out with `goto` would fix it.
        self.frees(frees);
        self.free_above(0);
        self.line("return failed;");
        self.close("}");
        let ty = p.exprs[call as usize].ty;
        if ty == UNIT {
            return String::new();
        }
        let ok = format!("{result}.u.ok");
        if p.is_owned(ty) {
            self.alive.push((ty, ok.clone()));
        }
        ok
    }

    /// The variable that `value`, the C text of the plain expression `id`, reads when C
    /// comes to it. `None` if the text is a temporary or a number.
    fn path_of(&self, id: ExprId, value: &str) -> Option<LocalId> {
        let e = &self.p.exprs[id as usize];
        let is_temporary = value.starts_with('t') && value[1..].bytes().all(|b| b.is_ascii_digit());
        if self.p.is_owned(e.ty) || is_temporary { None } else { place_of(self.p, id).map(|place| place.local) }
    }

    /// `value` of an expression that Vet runs before the expressions `later`. Rule O10: if
    /// one of them edits the variable that the value still reads, the value is read now. The
    /// same for a `take` if the value is in a list, because the new owner can free it.
    pub(crate) fn value_before(&mut self, id: ExprId, later: &[ExprId]) -> String {
        let value = self.value(id);
        let Some(local) = self.path_of(id, &value) else { return value };
        let ends = self.is_in_list(id);
        let is_changed = later.iter().flat_map(|l| changes(self.p, *l, false)).any(|c| (c.is_edit || ends) && c.place.local == local);
        if is_changed { self.temp(self.p.exprs[id as usize].ty, &value) } else { value }
    }

    /// Writes the code that computes the expression, and returns C text for its
    /// value: see the top of this file. Empty for a call without a result. An owned
    /// value is then in `alive`, until `given` says that something keeps it.
    pub(crate) fn value(&mut self, id: ExprId) -> String {
        let p = self.p;
        let e = &p.exprs[id as usize];
        match &e.kind {
            TExprKind::Int(n) => int_text(*n),
            // `{:e}` gives the shortest digits that read back, and C reads them.
            // Only a constant is negative here, and `--1.5` is another operator in C.
            TExprKind::Float(f) if f.is_sign_negative() => format!("({f:e})"),
            TExprKind::Float(f) => format!("{f:e}"),
            TExprKind::Bool(b) => b.to_string(),
            TExprKind::Local(l) | TExprKind::Old(l) => self.local(*l),
            TExprKind::Result => "result".to_string(),
            TExprKind::Field { base, field } => {
                let place = self.whole(*base);
                let path =format!("{place}.v_{}", self.field_name(*base, *field));
                self.settled(id, path)
            }
            TExprKind::Index { base, index } => {
                let place = self.whole(*base);
                let name = self.text(self.span(*base));
                let i = self.index(*index, p.exprs[*base as usize].ty, &place, &name, e.span);
                self.settled(id, format!("{place}.a[{i}]"))
            }
            TExprKind::Array(_) | TExprKind::Repeat { .. } | TExprKind::Struct { .. } | TExprKind::Variant { .. } | TExprKind::Match { .. } | TExprKind::Catch { .. } => {
                if e.ty == UNIT {
                    self.into(id, "");
                    return String::new();
                }
                let name = format!("t{}", self.number());
                let ty = self.type_name(e.ty);
                self.line(&format!("{ty} {name};"));
                self.into(id, &name);
                if p.is_owned(e.ty) {
                    self.alive.push((e.ty, name.clone()));
                }
                name
            }
            TExprKind::Text(text) => format!("vet_literal({})", sized(text)),
            TExprKind::List(items) => self.list(e.ty, items, e.span),
            TExprKind::ListRepeat { elem, count } => self.repeated_list(id, *elem, *count),
            TExprKind::Map(entries) => self.map(e.ty, entries, e.span),
            TExprKind::Key { base, key } => {
                let place = self.whole(*base);
                let name = self.text(self.span(*base));
                let path = self.map_value(*key, p.exprs[*base as usize].ty, &place, &name, e.span);
                self.settled(id, path)
            }
            // The variable keeps its bytes in C, but `own.rs` lets nothing use it now.
            TExprKind::Take(x) => {
                let place = self.value(*x);
                self.alive.push((e.ty, place.clone()));
                place
            }
            // Always a temporary: what reads the result must not see a later change of the variable
            // behind `value`, and rule O10 finds no variable for this node.
            TExprKind::Limit { value, of, is_argument } => {
                let v = self.value(*value);
                let (check, name) = p.limit(*of).expect("only a limited type has a check").to_c();
                if self.limits.insert(name.clone()) {
                    self.data.push_str(&check);
                }
                let head = self.head("R019", outside(p, self.viewer(), *of, &NUMBER.to_string()), e.span);
                let blame = if *is_argument { "  blame     caller\n".to_string() } else { self.blame() };
                let line = self.operand_line(*value);
                let site = self.site(&head, [&line, ""], &blame);
                self.temp(e.ty, &format!("{name}({v}, {site})"))
            }
            TExprKind::Unary { op, operand } => {
                let v = self.value(*operand);
                match op {
                    UnOp::Not => self.temp(BOOL, &format!("!{v}")),
                    UnOp::Neg if e.ty == FLOAT => self.temp(FLOAT, &format!("-{v}")),
                    UnOp::Neg => {
                        let site = self.overflow_site(id, &[*operand]);
                        self.temp(INT, &format!("vet_neg({v}, {site})"))
                    }
                }
            }
            TExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, frees } => {
                let left = self.value(*lhs);
                let result = self.temp(BOOL, &left);
                self.open(&format!("if ({}{result}) {{", if *op == BinOp::And { "" } else { "!" }));
                let alive = self.alive.len();
                let right = self.value(*rhs);
                self.line(&format!("{result} = {right};"));
                // The other way never made these.
                self.free_down_to(alive);
                if !frees.is_empty() {
                    self.close("} else {");
                    self.indent += 1;
                    self.frees(frees);
                }
                self.close("}");
                result
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let looks = p.is_owned(p.exprs[*lhs as usize].ty);
                let a = if looks { self.look(*lhs) } else { self.value_before(*lhs, &[*rhs]) };
                let b = if looks { self.look(*rhs) } else { self.value(*rhs) };
                self.binary(id, *op, (*lhs, &a), (*rhs, &b))
            }
            TExprKind::Call { .. } => {
                let call = self.call(id).0;
                if e.ty == UNIT {
                    self.line(&format!("{call};"));
                    return String::new();
                }
                if p.is_owned(e.ty) { self.owned_temp(e.ty, &call) } else { self.temp(e.ty, &call) }
            }
            TExprKind::Try { call, frees } => self.try_call(*call, frees),
            TExprKind::Builtin { func, args } => {
                if let (Builtin::Print(to), TExprKind::Text(text)) = (func, &p.exprs[args[0] as usize].kind) {
                    self.line(&match to {
                        PrintTo::Line => format!("vet_print_text({});", sized(&format!("{text}\n"))),
                        PrintTo::Part => format!("vet_print_text({});", sized(text)),
                        PrintTo::Error => format!("vet_error_str((vet_str){{{}}});", sized(text)),
                    });
                    return String::new();
                }
                if let TExprKind::Edit { place: changed, .. } = &p.exprs[args[0] as usize].kind {
                    let (place, ty) = self.place(changed);
                    if *func == Builtin::Swap {
                        let name = self.text(changed.span);
                        self.swap(id, (&place, ty, &name), args[1], args[2]);
                        return String::new();
                    }
                    if *func == Builtin::WaitByte {
                        let head = self.head("R017", format!("`wait_byte` cannot wait {NUMBER} milliseconds"), e.span);
                        let (line, blame) = (value_line(&self.text(changed.span)), self.blame());
                        let site = self.site(&head, [&line, ""], &blame);
                        let byte = self.temp(INT, &format!("vet_wait_byte(&{place}, {site})"));
                        let option = self.temp(e.ty, "{0}");
                        self.open(&format!("if ({byte} >= 0) {{"));
                        self.line(&format!("{option}.tag = 1;"));
                        self.line(&format!("{option}.u.v_Some.v_value = {byte};"));
                        self.close("}");
                        return option;
                    }
                    if matches!(func, Builtin::MapInsert | Builtin::MapRemove) {
                        return self.change_map(id, *func, &place, ty, &args[1..]);
                    }
                    if let Some(elem) = p.list_elem(ty) {
                        let name = self.text(changed.span);
                        return self.change_list(id, *func, (&place, ty, elem, &name), &args[1..]);
                    }
                    let line = if *func == Builtin::Push {
                        let c = self.value(args[1]);
                        let head = self.head("R010", format!("{NUMBER} is not the number of a character"), e.span);
                        let (line, blame) = (self.operand_line(args[1]), self.blame());
                        let site = self.site(&head, [&line, ""], &blame);
                        self.push(&place, &c, &site, e.span)
                    } else {
                        let more = self.look(args[1]);
                        self.append(&place, &more, e.span)
                    };
                    self.line(&line);
                    return String::new();
                }
                if matches!(func, Builtin::Get | Builtin::Has) {
                    return self.look_in_map(id, *func, args);
                }
                let ty = p.exprs[args[0] as usize].ty;
                let v = if p.is_owned(ty) { self.look(args[0]) } else { self.value(args[0]) };
                match func {
                    Builtin::Get | Builtin::Has => unreachable!("`look_in_map` writes them"),
                    Builtin::Append | Builtin::Push | Builtin::Pop | Builtin::Insert | Builtin::Remove | Builtin::MapInsert | Builtin::MapRemove | Builtin::Swap | Builtin::WaitByte => unreachable!("the first argument is an `edit`"),
                    Builtin::ByteAt => {
                        let index = self.value(args[1]);
                        let site = self.text_site(id, args[0], &args[1..]);
                        self.temp(INT, &format!("vet_byte_at({v}, {index}, {site})"))
                    }
                    Builtin::Copy => {
                        let copy = self.copy_value(ty, &v, e.span);
                        self.owned_temp(ty, &copy)
                    }
                    Builtin::ToText => {
                        let text = self.to_text(ty, &v, e.span);
                        self.owned_temp(TEXT, &text)
                    }
                    Builtin::From => {
                        let (holds, name) = p.asked_limit(e.ty).holds_to_c();
                        if self.limits.insert(name.clone()) {
                            self.data.push_str(&holds);
                        }
                        let option = self.temp(e.ty, "{0}");
                        self.open(&format!("if ({name}({v})) {{"));
                        self.line(&format!("{option}.tag = 1;"));
                        self.line(&format!("{option}.u.v_Some.v_value = {v};"));
                        self.close("}");
                        option
                    }
                    // Never a path, see the top of this file.
                    Builtin::Len if ty == TEXT => self.temp(INT, &format!("vet_len_text({v})")),
                    Builtin::Print(to) => {
                        let start = match to {
                            PrintTo::Line => "print",
                            // `vet_write` is the function that calls the system.
                            PrintTo::Part => "part",
                            PrintTo::Error => "error",
                        };
                        let name = match ty {
                            INT => "int",
                            FLOAT => "float",
                            TEXT => "str",
                            _ => "bool",
                        };
                        self.line(&format!("vet_{start}_{name}({v});"));
                        String::new()
                    }
                    Builtin::Len if p.list_elem(ty).is_some() || p.map_parts(ty).is_some() => self.temp(INT, &format!("vet_len(({v}).len)")),
                    Builtin::Len => {
                        let Ty::Array { len, .. } = p.types[ty as usize] else { unreachable!("only an array has `len`") };
                        int_text(len as i64)
                    }
                    Builtin::Sqrt => self.temp(FLOAT, &format!("__builtin_sqrt({v})")),
                    Builtin::ToFloat => self.temp(FLOAT, &format!("(double){v}")),
                    Builtin::ToInt => {
                        let head = self.head("R004", format!("{NUMBER} does not fit in an Int"), e.span);
                        let (line, blame) = (self.operand_line(args[0]), self.blame());
                        let site = self.site(&head, [&line, ""], &blame);
                        self.temp(INT, &format!("vet_to_int({v}, {site})"))
                    }
                }
            }
            TExprKind::Part { .. } => unreachable!("a part has no owner, so `look` writes it"),
            TExprKind::Edit { .. } => unreachable!("`call` and `append` write the place of an `edit`"),
            TExprKind::Fail(_) => unreachable!("only a case has it, and `arm_value` writes that one"),
            TExprKind::Hole(_) => unreachable!("a checked program has no holes"),
        }
    }

    fn binary(&mut self, id: ExprId, op: BinOp, (lhs, a): (ExprId, &str), (rhs, b): (ExprId, &str)) -> String {
        let ty = self.p.exprs[lhs as usize].ty;
        let name = op_name(op);
        if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            let test = match ty {
                INT => format!("vet_{name}_int({a}, {b})"),
                FLOAT => format!("vet_{name}_float({a}, {b})"),
                BOOL => format!("vet_{name}_bool({a}, {b})"),
                _ => match op {
                    BinOp::Eq => self.same(ty, a, b),
                    BinOp::Ne => format!("!{}", self.same(ty, a, b)),
                    _ if ty != TEXT => unreachable!("the checker allows no order for this type"),
                    // Both sides are ready, so their places can change.
                    BinOp::Lt => format!("vet_less_text({a}, {b})"),
                    BinOp::Gt => format!("vet_less_text({b}, {a})"),
                    BinOp::Le => format!("!vet_less_text({b}, {a})"),
                    _ => format!("!vet_less_text({a}, {b})"),
                },
            };
            return self.temp(BOOL, &test);
        }
        if ty == FLOAT {
            return self.temp(FLOAT, &format!("{a} {} {b}", op.symbol()));
        }
        let operands = [lhs, rhs];
        let mut sites = self.overflow_site(id, &operands);
        if matches!(op, BinOp::Div | BinOp::Rem) {
            let message = format!("division by zero: {}", self.text(self.span(id)));
            sites = format!("{}, {sites}", self.int_site("R002", message, id, &operands));
        }
        self.temp(INT, &format!("vet_{name}({a}, {b}, {sites})"))
    }

    /// Writes the code that puts the expression into the C place `dest`. The
    /// expression must not read `dest`. An empty `dest` drops a call without result.
    pub(crate) fn into(&mut self, id: ExprId, dest: &str) {
        let p = self.p;
        let e = &p.exprs[id as usize];
        if p.is_owned(e.ty) {
            let mut parts = vec![];
            match &e.kind {
                TExprKind::Array(items) => {
                    parts.extend(items.iter().enumerate().map(|(i, item)| (format!("{dest}.a[{i}]"), *item)));
                    return self.owned_into(parts);
                }
                TExprKind::Struct { id: s, fields } => {
                    parts.extend(fields.iter().map(|f| (format!("{dest}.v_{}", p.structs[*s as usize].fields[f.field as usize].name), f.value)));
                    return self.owned_into(parts);
                }
                TExprKind::Variant { id: e, variant, fields } => {
                    let def = &p.enums[*e as usize].variants[*variant as usize];
                    self.line(&format!("{dest}.tag = {variant};"));
                    parts.extend(fields.iter().map(|f| (format!("{dest}.u.v_{}.v_{}", def.name, def.fields[f.field as usize].name), f.value)));
                    return self.owned_into(parts);
                }
                _ => {}
            }
        }
        match &e.kind {
            TExprKind::Array(items) => {
                if let Some(table) = self.constants(items) {
                    let ty = self.type_name(e.ty);
                    let name = self.table(|name| format!("{ty} {name}"), &format!("{{{{{table}}}}}"));
                    return self.line(&format!("{dest} = {name};"));
                }
                for (i, item) in items.iter().enumerate() {
                    self.into(*item, &format!("{dest}.a[{i}]"));
                }
            }
            TExprKind::Repeat { elem, len } => {
                let (first, value) = if self.is_simple(p.exprs[*elem as usize].ty) {
                    (0, self.value(*elem))
                } else {
                    // The first element is the original of the others.
                    self.into(*elem, &format!("{dest}.a[0]"));
                    (1, format!("{dest}.a[0]"))
                };
                self.line(&format!("for (int64_t i = {first}; i < {len}; i++) {dest}.a[i] = {value};"));
            }
            TExprKind::Struct { id: s, fields } => {
                for f in fields {
                    self.into(f.value, &format!("{dest}.v_{}", p.structs[*s as usize].fields[f.field as usize].name));
                }
            }
            TExprKind::Variant { id: e, variant, fields } => {
                let def = &p.enums[*e as usize].variants[*variant as usize];
                self.line(&format!("{dest}.tag = {variant};"));
                for f in fields {
                    self.into(f.value, &format!("{dest}.u.v_{}.v_{}", def.name, def.fields[f.field as usize].name));
                }
            }
            TExprKind::Match { scrutinee, arms } => {
                let value = self.matched(*scrutinee);
                let cases: Vec<_> = arms.iter().map(|a| (&a.pat, a)).collect();
                self.switch(*scrutinee, &value,&cases, |e, a| e.arm_value(a, dest));
            }
            TExprKind::Catch { call, arms, frees } => self.catch(*call, arms, frees, dest),
            // Without a temporary, because the result can be large.
            TExprKind::Call { .. } if e.ty != UNIT => {
                let call = self.call(id).0;
                self.line(&format!("{dest} = {call};"));
            }
            _ => {
                let value = self.value(id);
                if !dest.is_empty() {
                    self.line(&format!("{dest} = {value};"));
                    self.given(&value);
                }
            }
        }
    }

    /// Puts the parts of an owned value into their places, in this order. Until the last
    /// one is ready, a `?` must free the owned ones, so they are temporaries.
    fn owned_into(&mut self, parts: Vec<(String, ExprId)>) {
        let mut ready = vec![];
        for (dest, id) in parts {
            if self.p.is_owned(self.p.exprs[id as usize].ty) {
                ready.push((dest, self.value(id)));
            } else {
                self.into(id, &dest);
            }
        }
        for (dest, value) in ready {
            self.line(&format!("{dest} = {value};"));
            self.given(&value);
        }
    }

    /// A new table in the program file for the elements of a literal.
    pub(crate) fn table(&mut self, declared: impl Fn(&str) -> String, elements: &str) -> String {
        let name = format!("k{}", self.number());
        let _ = writeln!(self.data, "static const {} = {elements};", declared(&name));
        name
    }

    /// The elements of a longer array or list literal if all are numbers or Bools as written.
    /// A table in the program file is faster than an assignment for each element, for
    /// Clang and for the program.
    pub(crate) fn constants(&mut self, items: &[ExprId]) -> Option<String> {
        if items.len() < 4 || !items.iter().all(|i| matches!(self.p.exprs[*i as usize].kind, TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Bool(_))) {
            return None;
        }
        Some(items.iter().map(|i| self.value(*i)).collect::<Vec<_>>().join(", "))
    }
}

/// A number for each of `count` functions. Two have the same one if each can reach the other through
/// `calls`. This is Tarjan's algorithm, with a stack of its own, because a chain of calls can
/// be as long as the program.
fn call_groups(count: usize, calls: &[(u32, u32)]) -> Vec<u32> {
    const NONE: u32 = u32::MAX;
    let mut callees: Vec<Vec<u32>> = vec![vec![]; count];
    for (from, to) in calls {
        callees[*from as usize].push(*to);
    }
    // `order` is when the walk came to a function, and `low` the earliest one that it can
    // reach among those without a group.
    let (mut order, mut low, mut group) = (vec![NONE; count], vec![0; count], vec![NONE; count]);
    let mut next = 0;
    let mut waiting: Vec<u32> = vec![];
    for start in 0..count as u32 {
        // A function and how many of its calls are done.
        let mut open: Vec<(u32, usize)> = if order[start as usize] == NONE { vec![(start, 0)] } else { vec![] };
        while let Some((f, done)) = open.pop() {
            let i = f as usize;
            if done == 0 {
                (order[i], low[i]) = (next, next);
                next += 1;
                waiting.push(f);
            } else {
                // Back from the call before.
                let to = callees[i][done - 1] as usize;
                if group[to] == NONE {
                    low[i] = low[i].min(low[to]);
                }
            }
            if let Some(to) = callees[i].get(done) {
                open.push((f, done + 1));
                if order[*to as usize] == NONE {
                    open.push((*to, 0));
                }
            } else if low[i] == order[i] {
                while let Some(member) = waiting.pop() {
                    group[member as usize] = f;
                    if member == f {
                        break;
                    }
                }
            }
        }
    }
    group
}

/// The locals that the patterns inside an expression bind.
fn bound_locals(p: &Program, id: ExprId, found: &mut Vec<LocalId>) {
    if let TExprKind::Match { arms, .. } | TExprKind::Catch { arms, .. } = &p.exprs[id as usize].kind {
        for a in arms {
            if let TPatternKind::Variant { binds, .. } = &a.pat.kind {
                found.extend(binds.iter().map(|b| b.local));
            }
        }
    }
    for c in children(p, id) {
        bound_locals(p, c, found);
    }
}
