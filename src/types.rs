// Type checker: resolves every name and type of a syntax tree and builds the
// typed tree of `typed.rs`. Reports C002, C003, C009, C010, C012, C013, C015, C019,
// C020 (in `copies.rs`), C021 for a parameter with a wrong or missing mode and for a change
// of the length of a run or a part, and C001 for the two syntax rules that need context
// (`break` outside a loop, empty braces on a plain variant).
//
// Called by: `vet check`, `run` and `build` (Tasks 6 and 8), `skip.rs` with a tree where some files
// have no bodies or no text, tests.
// Depends on: `ast.rs` (input), `typed.rs` (output), `report.rs`, `builtins.rs`
// (names and calls of the built-in functions), `infer.rs` (types with type parameters),
// `copies.rs` (functions with type parameters, and why they need a second round),
// `consts.rs` (the values of constants, and what a use of one becomes), `limits.rs` (types with a
// limit: their declarations, and the check where an `Int` becomes one),
// `foreign.rs` (calls such as `println!`), `parser.rs` (`NULLS`, `foreign_generic` and the
// texts of fixes for patterns and for `main`), and two passes that it runs on the result:
// `rules.rs` for C004 to C008 and C011, and `own.rs` for who owns each value.
//
// Constraints:
// - Two passes: all declarations first, then contracts and bodies, so the order
//   of items in the file does not matter.
// - One mistake gives one report. After a mistake an expression becomes a `Hole`
//   that keeps its checked parts. Its type is `UNKNOWN`, or the type it must have
//   when that is certain. Every check accepts `UNKNOWN` in silence. `rules.rs`
//   relies on this too, because it also runs on programs with errors.
// - C012 is found here and not in `rules.rs`: a contract that calls `print`, `write` or
//   `print_error` would otherwise also get a C003, because they give no `Bool`.
// - Types, functions and built-in names share one namespace, and a local cannot
//   have the name of any of them. So `Name.x` never has two meanings.
// - Types go one way: `expr` gets the type that its position wants, and only the values of
//   types with type parameters read it, such as `Option.None` and `Pair { .. }`. `None` is
//   a position that wants nothing (C019 for `Option.None`), and `UNKNOWN` one whose type a
//   mistake hides (silence). `list []` reads it in the same way.
//   The wish never decides what is right: `expect` does that, after the value is known.
// - `value` and `arms` are the only two ways to store or pass a value, and both ask `fit` of
//   `limits.rs`. A new one must do so too: else an `Int` becomes a limited value without a check.
// - `Option<Int>` and `Pair<Int, Text>` are copies of a declaration (`copy_of` in
//   `infer.rs`), made when they are first used, and so is each `List<Int>` (`list_of`). So
//   a program without them keeps the numbers of its types.
// - The search for types that contain themselves goes over declarations and not over
//   copies, because a type such as `A<A<A<..>>>` could go on without an end. It looks
//   through arrays and lists, and into the types between `<` and `>`: each parameter stands
//   in some field, so these are parts too.
// - The type `[T]` of an `edit` parameter is `List<T>` in the typed tree, and `Hold::EditRun`
//   is the only difference. An `edit` of an array or a part for it has the type `List<T>`
//   too, so `infer.rs` sees one type for all of them. Whatever could change the length of a
//   run is refused in `edit` and for an assignment: only another run and `swap` take one.
// - A list has a fixed size, so `Layout::largest` tells what its elements need.
// - Recursion follows the syntax tree, whose height the parser limits. The walk
//   over type declarations has no such limit, so it uses its own stack.

use crate::ast::*;
use crate::builtins::{builtin, FUNC_NAMES};
use crate::consts::type_of;
use crate::copies::Copies;
use crate::foreign::{form, Refused};
use crate::format::{char_lit, float_text, text_lit};
use crate::infer::{matches, Generic, MAX_NAME, OPTION};
use crate::lexer::{one_line, Span};
use crate::limits::LimitDef;
use crate::names::{Declared, Hidden, Names};
use crate::own::{changes, check_owned};
use crate::parser::{bound, foreign_generic, is_variant, other_name, own_part, second_match, ARGS_OF_MAIN, BYTES_OF_INPUT, CODE_OF_MAIN, INPUT_OF_MAIN, NULLS, TEXT_IN_QUOTES};
use crate::report::{line_mark, Report};
use crate::rules::{check_rules, children, find_waiting, uses_local};
use crate::typed::{self, *};
use std::borrow::Cow;
use std::cell::{Cell, OnceCell};
use std::collections::{HashMap, HashSet};

/// The most bytes one type can use. `docs/reference.md` names it.
pub const MAX_SIZE: u64 = 1 << 20;
/// The most levels one type can have. `Int` has 1, `[Int; 2]` has 2. Later stages
/// recurse over types, and arrays inside arrays can grow without limit through
/// `let`, where the parser cannot see it.
const MAX_LEVELS: u32 = 200;
const MAX_INT: u64 = i64::MAX as u64;
/// The end of the fix for `+` on texts.
const USE_JOINED: &str = "` and use `joined`";
/// The fix for an assignment to a byte or a part of a text.
const NEW_TEXT: &str = "a text changes only as a whole: build the new one with `append` and parts, and assign that";

const TYPE_NAMES: [&str; 7] = ["Int", "Float", "Bool", "Text", "List", "Map", "Option"];

/// The fix for C019, as in `infer.rs`. The right type is not known, so the text says that
/// it is an example.
const NONE_WITH_TYPE: &str = "write `Option<Int>.None` with the right type";
const OPTION_FORMS: &str = "write `Option.None` or `Option.Some { value: .. }`";
const OLD_ONLY: &str = "`old` is only known in `ensures`";
/// The fix for the forms of other languages. An owned value also needs `copy`, so it is no code.
const USE_OLD: &str = "the value from before the body is `old(..)`, with the value between the parentheses";
const OR_OPTION: &str = "if this can be missing, give it the type `Option<";

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Sym {
    /// An index into `Checker::consts`.
    Const(u32),
    Func(u32),
    Struct(u32),
    /// An enum or an error.
    Enum(u32),
    /// A struct or an enum with type parameters: an index into `Checker::generics`.
    Generic(u32),
    /// A limited type: an index into `Program::limits`.
    Limit(u32),
}

/// A declared struct, enum or error.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Decl {
    Type(TyId),
    /// With type parameters.
    Generic(u32),
}

/// Which part of a function an expression belongs to.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Part {
    Requires,
    Ensures,
    Example,
    Body,
}

/// What the patterns of one `match` or `catch` cover so far.
#[derive(Default)]
struct Seen {
    wildcard: bool,
    after_wildcard: bool,
    ints: HashSet<i64>,
    bools: HashSet<bool>,
    texts: HashSet<String>,
    variants: HashSet<(u32, u32)>,
}

/// What changes a place.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Change {
    Assign,
    /// An `edit` for a parameter `[T]` or for `swap`. It keeps the length.
    Run,
    /// An `edit` for this parameter of a declared function, which is a whole list.
    List { function: u32, param: u32 },
    /// An `edit` where nothing changes. `own.rs` reports the word, so a part has no mistake.
    Nothing,
    /// Any other `edit`. It can change the length.
    Edit,
}

/// What the limits for one type (C013) need to know. Sizes are in bytes, laid
/// out as a C compiler does it, and never above `HUGE`.
#[derive(Clone, Copy)]
pub(crate) struct Layout {
    size: u64,
    align: u64,
    levels: u32,
    /// The size of the largest type in this one, also behind a list.
    largest: u64,
}

/// Far more than `MAX_SIZE`, and so small that no sum of sizes overflows: a type can hold
/// two of the one before it, and the check comes only where it is used.
const HUGE: u64 = 1 << 40;

impl Layout {
    fn new(size: u64, align: u64) -> Layout {
        Layout { size, align, levels: 1, largest: size }
    }
}

/// The parts that `builtins.rs`, `infer.rs` and `copies.rs` use are visible to them.
pub(crate) struct Checker<'a> {
    pub(crate) ast: &'a Ast,
    pub(crate) p: Program,
    pub(crate) reports: Vec<Report>,
    arrays: HashMap<(TyId, u32), TyId>,
    /// The list type for each type of elements.
    lists: HashMap<TyId, TyId>,
    /// The map type for each type of keys and values.
    maps: HashMap<(TyId, TyId), TyId>,
    /// Types of keys in the fields of declarations. `check_keys` looks at them when all types have
    /// their fields and none contains itself. `None` after that.
    early_keys: Option<Vec<(TyId, Span)>>,
    /// The declarations with type parameters. The first one is `Option`.
    pub(crate) generics: Vec<Generic>,
    pub(crate) copies: HashMap<CopyOf, TyId>,
    /// The type of each entry of `Program::params`.
    pub(crate) param_types: Vec<TyId>,
    /// Whether a type holds a `Ty::Param`, by `TyId`.
    pub(crate) open: Vec<bool>,
    /// The type parameters of the declaration or the function that is checked now. In the
    /// second round those of a function have real types.
    pub(crate) type_params: Vec<(&'a str, TyId)>,
    pub(crate) copies_of_functions: Copies,
    /// In source order.
    decls: Vec<Decl>,
    /// The fields of all declarations are known.
    pub(crate) has_fields: bool,
    /// The table of each file.
    pub(crate) names: Vec<Names<'a>>,
    pub(crate) hidden: Hidden<'a>,
    /// Files that a fix needs, by the file with the `use` line and the prefix.
    pub(crate) needed: HashSet<(u32, String)>,
    /// In source order. `None` if the value has a mistake, which has its report.
    pub(crate) consts: Vec<Option<Const>>,
    /// Each declared struct, enum and error and each copy, by `TyId`. `None` means that
    /// the type is refused and was reported.
    pub(crate) layouts: HashMap<TyId, Option<Layout>>,
    /// Unknown names that already have a report, so each gets only one.
    unknown: HashSet<String>,

    // State of the function being checked.
    pub(crate) func: usize,
    pub(crate) func_name: Option<String>,
    func_span: Span,
    /// Each word in the text of the function, for `name_for`. Only the first fix that needs
    /// a new name collects them.
    words: OnceCell<HashSet<&'a str>>,
    /// The number of the next name for a fix. The ones before it are used or given.
    next_name: Cell<u32>,
    pub(crate) part: Part,
    /// Inside an `old(..)`: the number of the first local that is declared in it.
    old: Option<LocalId>,
    locals: Vec<Local>,
    // shortcut: searched from the end, fine under ~1k visible names; use a map if this grows.
    scope: Vec<LocalId>,
    /// Locals that already have a C009, or a C021 for their mode.
    c009: HashSet<LocalId>,
    /// The text of the `byte_at` that a `let` keeps, only for reports. Each `let` finds its
    /// text before its own name is known, so also `let b = b;` ends.
    bytes: HashMap<LocalId, typed::ExprId>,
    /// What each name of a `for` over a value goes over, and its type. Only for reports.
    over: HashMap<LocalId, (typed::ExprId, TyId)>,
    /// Only for reports. `Some` while an earlier value gave the type that the expression
    /// must have, as in `[1, 2.5]`: then nobody declared this type. Inside, that value.
    pub(crate) typed_by: Option<Option<typed::ExprId>>,
    loops: u32,
}

pub fn check_types(ast: &Ast) -> Result<Program, Vec<Report>> {
    check_and_count(ast, &mut [0; 2])
}

/// `copies` becomes the number of copies of types and the one of functions, each in the larger one
/// of the two rounds. `MAX_COPIES` limits each of them over the whole program, so `skip.rs` must know
/// them also after a mistake.
pub(crate) fn check_and_count(ast: &Ast, copies: &mut [u32; 2]) -> Result<Program, Vec<Report>> {
    if let Some(p) = check_round(ast, false, copies)? {
        return Ok(p);
    }
    Ok(check_round(ast, true, copies)?.expect("the second round has real types"))
}

/// See `copies.rs`. `None` when the program is right, but has functions with type
/// parameters, so it needs the second round.
fn check_round(ast: &Ast, is_second_round: bool, copies: &mut [u32; 2]) -> Result<Option<Program>, Vec<Report>> {
    let mut c = Checker {
        ast,
        p: Program {
            types: vec![Ty::Int, Ty::Float, Ty::Bool, Ty::Text, Ty::Unit],
            owned: vec![false, false, false, true, false],
            text: ast.text.clone(),
            items: ast.items.iter().filter_map(|i| Some((i.name()?.to_string(), i.span()))).collect(),
            files: ast.files.clone(),
            ..Program::default()
        },
        reports: vec![],
        arrays: HashMap::new(),
        lists: HashMap::new(),
        maps: HashMap::new(),
        early_keys: Some(vec![]),
        generics: vec![Generic::option()],
        copies: HashMap::new(),
        param_types: vec![],
        open: vec![false; 5],
        type_params: vec![],
        copies_of_functions: Copies::default(),
        decls: vec![],
        has_fields: false,
        names: vec![HashMap::new(); ast.files.len()],
        hidden: Hidden::default(),
        needed: HashSet::new(),
        consts: vec![],
        layouts: HashMap::new(),
        unknown: HashSet::new(),
        func: 0,
        func_name: None,
        func_span: Span { start: 0, end: 0 },
        words: OnceCell::new(),
        next_name: Cell::new(0),
        part: Part::Body,
        old: None,
        locals: vec![],
        scope: vec![],
        c009: HashSet::new(),
        bytes: HashMap::new(),
        over: HashMap::new(),
        typed_by: None,
        loops: 0,
    };
    c.copies_of_functions.is_second_round = is_second_round;
    c.check_uses();
    c.declare_names();
    c.find_hidden();
    c.declare_consts();
    c.declare_limits();
    c.declare_fields();
    c.find_owned();
    c.check_layouts();
    for (key, at) in c.early_keys.take().unwrap_or_default() {
        c.enter(at);
        c.check_key(key, at);
    }
    c.declare_signatures();
    c.check_functions();
    c.check_unused();
    *copies = [copies[0].max(c.copies.len() as u32), copies[1].max(c.p.funcs.len() as u32 - c.p.declared)];
    let has_copies = (0..c.p.declared).any(|f| c.has_type_params(f));
    if is_second_round && !c.reports.is_empty() {
        // The first round accepted this program, so only the size of a type can be wrong.
        assert!(c.reports.iter().all(|r| r.code == "C013"), "a mistake of the compiler in a copy: {:?}", c.reports);
        return Err(c.reports);
    }
    (c.p.sizes, c.p.aligns) = (0..c.p.types.len() as TyId).map(|ty| c.layout(ty).filter(|_| !c.open[ty as usize]).map_or((0, 0), |l| (l.size, l.align))).unzip();
    debug_assert_eq!(c.p.types.len(), c.p.owned.len());
    let Checker { mut p, mut reports, open, .. } = c;
    find_waiting(&mut p);
    if ast.waits_elsewhere || p.funcs.iter().any(|f| f.waits) {
        // Only now, because the call can come after the use of the input.
        for fix in reports.iter_mut().filter_map(|r| r.fix.as_mut()).filter(|fix| *fix == INPUT_OF_MAIN) {
            *fix = BYTES_OF_INPUT.to_string();
        }
    }
    reports.extend(check_rules(&p));
    // The last pass, because it writes into the tree where values are freed.
    reports.extend(check_owned(&mut p));
    assert!(!is_second_round || reports.is_empty(), "a mistake of the compiler in a copy: {reports:?}");
    if reports.is_empty() && has_copies && !is_second_round {
        return Ok(None);
    }
    if reports.is_empty() {
        debug_assert!(p.exprs.iter().all(|e| e.ty != UNKNOWN && !matches!(e.kind, TExprKind::Hole(_))), "a hole without a report");
        debug_assert!(p.sizes.iter().enumerate().all(|(ty, size)| *size > 0 || ty == UNIT as usize || open[ty]), "a type without a size");
        debug_assert!(p.exprs.iter().all(|e| !open[e.ty as usize]), "a value of an open type");
        debug_assert!(p.funcs.iter().all(|f| f.locals.iter().all(|l| l.ty != UNKNOWN)), "an untyped local without a report");
        return Ok(Some(p));
    }
    reports.sort_by_key(|r| r.at.start);
    Err(reports)
}

// ---------------------------------------------------------------- names

/// Number of single-character changes between two names. Two neighbours in the
/// wrong order count as one change.
fn distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.to_lowercase().chars().collect();
    let b: Vec<char> = b.to_lowercase().chars().collect();
    let mut before: Vec<usize> = vec![];
    let mut last: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let swap = usize::from(a[i - 1] != b[j - 1]);
            let mut best = (last[j - 1] + swap).min(last[j] + 1).min(row[j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                best = best.min(before[j - 2] + 1);
            }
            row.push(best);
        }
        before = std::mem::replace(&mut last, row);
    }
    last[b.len()]
}

/// A fix that names the closest candidate. Up to a third of the letters can
/// differ; in a name of one or two letters none can, or `a` would suggest `b`.
pub(crate) fn similar<'n>(name: &str, candidates: impl IntoIterator<Item = &'n str>) -> Option<String> {
    let len = name.chars().count();
    let limit = if len < 3 { 0 } else { len / 3 };
    let best = candidates.into_iter().map(|c| (distance(name, c), c)).filter(|(d, _)| *d <= limit).min_by_key(|(d, _)| *d)?;
    Some(format!("did you mean `{}`?", best.1))
}

/// The fix for `m.contains(key)` and `contains(m, key)`. Lists and texts of other languages have it too.
pub(crate) fn contains_in(whole: &str, part: &str) -> String {
    format!("write `has({whole}, {part})` for the keys of a map. In a list or a text, look for the value with a loop")
}

/// Type names from other languages that a writer is likely to try.
pub(crate) fn foreign_type(name: &str) -> Option<&'static str> {
    match name {
        "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "isize" | "usize" | "long" | "integer" | "Integer" => Some("Int"),
        "f32" | "f64" | "double" | "Double" => Some("Float"),
        "boolean" | "Boolean" => Some("Bool"),
        "str" | "string" | "String" => Some("Text"),
        _ => None,
    }
}

/// The text of an expression with another name for the variable `from`. A field with the
/// same name keeps it.
fn renamed(text: &str, from: &str, to: &str) -> String {
    let is_name = |c: char| c.is_alphanumeric() || c == '_';
    let (mut out, mut rest) = (String::new(), text);
    while let Some(at) = rest.find(from) {
        let (before, behind) = (&rest[..at], &rest[at + from.len()..]);
        out.push_str(before);
        let is_it = !out.ends_with(|c: char| is_name(c) || c == '.' && !out.ends_with("..")) && !behind.starts_with(is_name);
        out.push_str(if is_it { to } else { from });
        rest = behind;
    }
    out + rest
}

pub(crate) fn plural(n: usize, word: &str) -> String {
    if n == 1 { format!("{n} {word}") } else { format!("{n} {word}s") }
}

/// The fix for a comparison of `main(..)` with a text that only the writer knows.
fn output_in_words() -> String {
    format!("put `{PRINTS}` after `main(..)`, and {TEXT_IN_QUOTES}")
}

/// The character of a text that has only one.
fn one_char(text: &str) -> Option<char> {
    let mut all = text.chars();
    all.next().filter(|_| all.next().is_none())
}

/// Whether the expression is a name, then fields and elements of it.
pub(crate) fn place_name(ast: &Ast, id: typed::ExprId) -> bool {
    match &ast.exprs[id as usize].kind {
        ExprKind::Name(_) => true,
        ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => place_name(ast, *base),
        _ => false,
    }
}

fn list(names: impl IntoIterator<Item = String>) -> String {
    names.into_iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
}

/// `{ x: .., y: .. }`, the shape of a literal with these fields.
fn braces(fields: &[FieldDef]) -> String {
    format!("{{ {} }}", fields.iter().map(|f| format!("{}: ..", f.name)).collect::<Vec<_>>().join(", "))
}

impl<'a> Checker<'a> {
    pub(crate) fn report(&mut self, code: &'static str, message: String, at: Span, fix: Option<String>) {
        // No program can have the name of a copy that ends with `..`. The short fixes with
        // `List<..>` are words for a person.
        let fix = fix.filter(|f| !(f.contains("..>") && f.chars().count() > MAX_NAME));
        let fix = fix.map(|f| self.p.complete_fix(self.p.viewer, f));
        let mut r = Report::error(code, message, at, fix);
        r.func = self.func_name.clone();
        self.reports.push(r);
    }

    /// C002, once for each `key`.
    fn unknown(&mut self, key: String, message: String, at: Span, fix: Option<String>) {
        if self.once(&key) {
            self.report("C002", message, at, fix);
        }
    }

    /// Whether this is the first question with this key in the file, for a report that comes
    /// only once.
    pub(crate) fn once(&mut self, key: &str) -> bool {
        self.unknown.insert(format!("{} {key}", self.p.viewer))
    }

    pub(crate) fn unknown_type(&mut self, name: &str, at: Span) {
        if self.is_name_of_files(name, "type", at) {
            return;
        }
        let fix = match (foreign_type(name), foreign_generic(name)) {
            (Some(t), _) => Some(format!("write `{t}`")),
            // `Some { value: 1 }`: nothing else has the name of a type and is no type.
            _ if name == "Some" => Some("write `Option.Some { .. }`".to_string()),
            _ if self.part == Part::Example && self.p.funcs.get(self.func).is_some_and(|f| f.type_params.iter().any(|p| p == name)) => {
                Some("an example chooses its own types: write one, such as `Int`".to_string())
            }
            (_, Some(generic)) => {
                Some(match (self.source_of(at).split_once('<'), generic) {
                    (Some((_, types)), _) => format!("write `{generic}<{types}`"),
                    (None, "Map") => "write `Map<Text, Int>` with the right types".to_string(),
                    (None, "Option") => "write `Option<..>` with the type of the value".to_string(),
                    (None, _) => format!("write `{generic}<..>` with the type of the elements"),
                })
            }
            _ => {
                let structs = self.p.structs.iter().filter(|s| s.copy_of.is_none() && self.is_own(s.span)).map(|s| s.name.as_str());
                let enums = self.p.enums.iter().filter(|e| e.copy_of.is_none() && self.is_own(e.span)).map(|e| e.name.as_str());
                let generics = self.generics.iter().enumerate().filter(|(n, g)| *n == OPTION as usize || self.is_own(g.span)).map(|(_, g)| g.name.as_str()).chain(self.type_params.iter().map(|(name, _)| *name));
                let limits = self.p.limits.iter().filter(|l| self.is_own(l.span)).map(|l| l.name.as_str());
                similar(name, ["Int", "Float", "Bool", "Text"].into_iter().chain(structs).chain(enums).chain(limits).chain(generics))
            }
        };
        self.unknown(format!("type {name}"), format!("unknown type `{name}`"), at, fix);
    }

    fn lookup(&self, name: &str) -> Option<LocalId> {
        self.scope.iter().rev().copied().find(|l| self.locals[*l as usize].name == name)
    }

    pub(crate) fn is_local(&self, name: &str) -> bool {
        self.lookup(name).is_some()
    }

    /// `sym` where a type can stand: then it knows `Option` too.
    pub(crate) fn type_sym(&self, name: &str) -> Option<Sym> {
        if name == "Option" { Some(Sym::Generic(OPTION)) } else { self.sym(name) }
    }

    /// Why `name` cannot be declared again, apart from locals.
    fn taken(&self, name: &str) -> Option<String> {
        self.built_in(name).or_else(|| self.taken_here(name))
    }

    pub(crate) fn built_in(&self, name: &str) -> Option<String> {
        if TYPE_NAMES.contains(&name) {
            Some(format!("`{name}` is the name of a built-in type"))
        } else if FUNC_NAMES.contains(&name) {
            Some(format!("`{name}` is the name of a built-in function"))
        } else {
            None
        }
    }

    fn declare(&mut self, name: &'a Ident, sym: Sym, is_pub: bool) {
        let is_old = name.name == "old" && matches!(sym, Sym::Func(_));
        let taken = if name.name == "result" {
            Some("`result` is the returned value in `ensures`, so nothing else can have this name".to_string())
        } else if is_old {
            Some("`old` is reserved for contracts, so a function cannot have this name".to_string())
        } else {
            self.taken(&name.name)
        };
        // Its calls have no report of their own, so this one must name them.
        let fix = if is_old { "choose another name, and use it in each call too" } else { "choose another name" };
        match taken {
            Some(message) => {
                let fix = self.free_name(&name.name, fix);
                self.report("C010", message, name.span, Some(fix));
            }
            None => {
                self.names[self.p.viewer as usize].insert(&name.name, Declared { sym, span: name.span, is_pub });
            }
        }
    }

    /// C010 for each name that repeats an earlier one in the list.
    fn unique(&mut self, names: impl IntoIterator<Item = &'a Ident>, what: &str) {
        let mut seen = HashSet::new();
        for n in names {
            if !seen.insert(n.name.as_str()) {
                self.report("C010", format!("the {what} `{}` appears twice", n.name), n.span, None);
            }
        }
    }

    // ------------------------------------------------------------ declarations

    fn declare_names(&mut self) {
        let mut funcs = 0;
        let mut consts = 0;
        for item in &self.ast.items {
            self.enter(item.span());
            match item {
                Item::Use(_) => {}
                Item::Const(c) => {
                    self.declare(&c.name, Sym::Const(consts), c.is_pub);
                    consts += 1;
                }
                Item::Limit(l) => {
                    let id = self.p.limits.len() as u32;
                    let ty = self.new_type(Ty::Limited(id), false, false);
                    self.p.limits.push(LimitDef::open(&l.name.name, l.name.span, ty));
                    self.declare(&l.name, Sym::Limit(id), l.is_pub);
                }
                Item::Struct(s) if s.type_params.is_empty() => {
                    let id = self.p.structs.len() as u32;
                    // `find_owned` knows whether it is owned when the fields are there.
                    let ty = self.new_type(Ty::Struct(id), false, false);
                    self.p.structs.push(StructDef { name: s.name.name.clone(), span: s.name.span, ty, copy_of: None, fields: vec![] });
                    self.decls.push(Decl::Type(ty));
                    self.declare(&s.name, Sym::Struct(id), s.is_pub);
                }
                Item::Enum(e) | Item::Error(e) if e.type_params.is_empty() => {
                    let is_error = matches!(item, Item::Error(_));
                    let id = self.p.enums.len() as u32;
                    let ty = self.new_type(if is_error { Ty::Error(id) } else { Ty::Enum(id) }, false, false);
                    self.p.enums.push(EnumDef { name: e.name.name.clone(), span: e.name.span, ty, is_error, copy_of: None, variants: vec![] });
                    self.decls.push(Decl::Type(ty));
                    self.declare(&e.name, Sym::Enum(id), e.is_pub);
                }
                Item::Struct(s) => self.declare_generic(&s.name, &s.type_params, true, s.is_pub),
                Item::Enum(e) | Item::Error(e) => self.declare_generic(&e.name, &e.type_params, false, e.is_pub),
                Item::Fn(f) => {
                    self.declare(&f.name, Sym::Func(funcs), f.is_pub);
                    funcs += 1;
                }
            }
        }
    }

    fn declare_generic(&mut self, name: &'a Ident, params: &[Ident], is_struct: bool, is_pub: bool) {
        let id = self.generics.len() as u32;
        self.generics.push(Generic {
            name: name.name.clone(),
            span: name.span,
            is_struct,
            params: params.iter().map(|p| p.name.clone()).collect(),
            variants: vec![],
            is_owned: false,
            is_refused: false,
        });
        self.decls.push(Decl::Generic(id));
        self.declare(name, Sym::Generic(id), is_pub);
    }

    pub(crate) fn new_type(&mut self, ty: Ty, is_owned: bool, is_open: bool) -> TyId {
        self.p.types.push(ty);
        self.p.owned.push(is_owned);
        self.open.push(is_open);
        self.p.types.len() as TyId - 1
    }

    fn declare_fields(&mut self) {
        let mut decls = self.decls.clone().into_iter();
        for item in &self.ast.items {
            let decl = if matches!(item, Item::Fn(_) | Item::Const(_) | Item::Limit(_) | Item::Use(_)) { None } else { decls.next() };
            let Some(decl) = decl else { continue };
            self.enter(item.span());
            let mut variants = vec![];
            match item {
                Item::Struct(s) => {
                    self.read_type_params(decl, &s.type_params, s.fields.iter());
                    variants.push(VariantDef { name: String::new(), span: s.name.span, fields: self.fields(&s.fields) });
                }
                Item::Enum(e) | Item::Error(e) => {
                    self.read_type_params(decl, &e.type_params, e.variants.iter().flat_map(|v| &v.fields));
                    self.unique(e.variants.iter().map(|v| &v.name), "variant");
                    for v in &e.variants {
                        let fields = self.fields(&v.fields);
                        variants.push(VariantDef { name: v.name.name.clone(), span: v.name.span, fields });
                    }
                }
                Item::Fn(_) | Item::Const(_) | Item::Limit(_) | Item::Use(_) => {}
            }
            match decl {
                Decl::Generic(g) => self.generics[g as usize].variants = variants,
                Decl::Type(ty) => match self.p.types[ty as usize] {
                    Ty::Struct(i) => self.p.structs[i as usize].fields = variants.pop().map_or(vec![], |v| v.fields),
                    Ty::Enum(i) | Ty::Error(i) => self.p.enums[i as usize].variants = variants,
                    _ => {}
                },
            }
        }
        self.type_params.clear();
        self.has_fields = true;
    }

    /// Makes the type parameters of a declaration known while its fields are read, and
    /// checks that each one has a use: a type that no value fixes helps nobody.
    fn read_type_params(&mut self, decl: Decl, params: &'a [Ident], fields: impl Iterator<Item = &'a FieldDecl> + Clone) {
        self.type_params.clear();
        for (place, p) in params.iter().enumerate() {
            let message = self.taken_for_param(&p.name);
            let is_used = message.is_none() && fields.clone().any(|f| self.names_type(f.ty, &p.name));
            if let (false, Decl::Generic(g)) = (is_used, decl) {
                // The fix decides whether the type is owned, so its uses get no reports.
                self.generics[g as usize].is_refused = true;
            }
            if let Some(message) = message {
                let fix = self.free_name(&p.name, "choose another name");
                self.report("C010", message, p.span, Some(fix));
            } else if !is_used && !fields.clone().any(|f| self.needs_types(f.ty)) {
                let fix = format!("{}, or use `{}` as the type of a field", Self::without_param(params, &p.name), p.name);
                self.report("C019", format!("no field uses the type parameter `{}`", p.name), p.span, Some(fix));
            }
            let ty = self.param_type(&p.name, place as u32, false);
            self.type_params.push((&p.name, ty));
        }
    }

    /// Why no type parameter can have this name after those in `type_params`.
    pub(crate) fn taken_for_param(&self, name: &str) -> Option<String> {
        if self.is_type_param(name) { Some(format!("the type parameter `{name}` appears twice")) } else { self.taken(name) }
    }

    pub(crate) fn is_type_param(&self, name: &str) -> bool {
        self.type_params.iter().any(|(param, _)| *param == name)
    }

    /// How to write the type parameters without this one.
    pub(crate) fn without_param(params: &[Ident], name: &str) -> String {
        let others: Vec<&str> = params.iter().map(|p| p.name.as_str()).filter(|other| *other != name).collect();
        if others.is_empty() { format!("remove `<{name}>`") } else { format!("write `<{}>`", others.join(", ")) }
    }

    /// Whether the written type `id` is `name` or holds it.
    pub(crate) fn names_type(&self, id: TypeId, name: &str) -> bool {
        match &self.ast.types[id as usize].kind {
            TypeKind::Named { name: n, args } => n == name || args.iter().any(|a| self.names_type(*a, name)),
            TypeKind::Array { elem, .. } | TypeKind::Run(elem) => self.names_type(*elem, name),
        }
    }

    /// Whether the written type `id` has too few types between `<` and `>`. Its C003 is the
    /// only report, because the missing type can be the parameter that has no use.
    pub(crate) fn needs_types(&self, id: TypeId) -> bool {
        match &self.ast.types[id as usize].kind {
            TypeKind::Named { name, args } => {
                let count = match self.type_sym(name) {
                    Some(Sym::Generic(g)) => self.generics[g as usize].params.len(),
                    _ if name == "Map" => 2,
                    _ => (name == "List") as usize,
                };
                args.len() < count || args.iter().any(|a| self.needs_types(*a))
            }
            TypeKind::Array { elem, .. } | TypeKind::Run(elem) => self.needs_types(*elem),
        }
    }

    fn fields(&mut self, fields: &'a [FieldDecl]) -> Vec<FieldDef> {
        self.unique(fields.iter().map(|f| &f.name), "field");
        fields.iter().map(|f| {
            let ty = self.resolve(f.ty);
            FieldDef { name: f.name.name.clone(), span: f.span, ty }
        }).collect()
    }

    /// Finds the owned types when all fields are known. A field can have a type that is
    /// declared later, so this goes round until nothing changes. A type that contains
    /// itself needs no care: it stops too, and `check_layouts` refuses it.
    fn find_owned(&mut self) {
        // shortcut: each round goes over all types, and there can be as many rounds as a
        // type has levels; fine for some thousand types.
        loop {
            let mut changed = false;
            for g in &mut self.generics {
                let is_owned = !g.is_owned && g.variants.iter().flat_map(|v| &v.fields).any(|f| self.p.is_owned(f.ty));
                g.is_owned |= is_owned;
                changed |= is_owned;
            }
            for ty in 0..self.p.types.len() {
                let is_owned = match self.p.types[ty] {
                    _ if self.p.owned[ty] => continue,
                    Ty::Array { elem, .. } => self.p.is_owned(elem),
                    // A copy has no fields yet.
                    Ty::Struct(_) | Ty::Enum(_) if self.p.copy_of(ty as TyId).is_some() => self.p.copy_of(ty as TyId).is_some_and(|c| {
                        self.generics[c.generic as usize].is_owned || c.args.iter().any(|a| self.p.is_owned(*a))
                    }),
                    Ty::Struct(i) => self.p.structs[i as usize].fields.iter().any(|f| self.p.is_owned(f.ty)),
                    Ty::Enum(i) | Ty::Error(i) => self.p.enums[i as usize].variants.iter().flat_map(|v| &v.fields).any(|f| self.p.is_owned(f.ty)),
                    _ => false,
                };
                self.p.owned[ty] = is_owned;
                changed |= is_owned;
            }
            if !changed {
                return;
            }
        }
    }

    /// The type that is written at `id`. Does not check its size, because the
    /// sizes of structs and enums are not known in the first pass.
    fn resolve(&mut self, id: TypeId) -> TyId {
        let ast = self.ast;
        let t = &ast.types[id as usize];
        match &t.kind {
            TypeKind::Named { name: n, args } => {
                let param = self.type_params.iter().find(|(name, _)| name == n);
                let ty = match n.as_str() {
                    _ if param.is_some() => param.map_or(UNKNOWN, |(_, ty)| *ty),
                    "Int" => INT,
                    "Float" => FLOAT,
                    "Bool" => BOOL,
                    "Text" => TEXT,
                    "List" => {
                        return match self.types_between("List", 1, args, t.span) {
                            Some(elem) => self.list_of(elem[0]),
                            None => UNKNOWN,
                        }
                    }
                    "Map" => {
                        let Some(types) = self.types_between("Map", 2, args, t.span) else { return UNKNOWN };
                        let at = ast.types[args[0] as usize].span;
                        if let Some(keys) = &mut self.early_keys {
                            keys.push((types[0], at));
                        } else if !self.check_key(types[0], at) {
                            return UNKNOWN;
                        }
                        return self.map_of(types[0], types[1]);
                    }
                    _ => match self.type_sym(n) {
                        Some(Sym::Generic(g)) => return self.generic_type(g, args, t.span),
                        Some(Sym::Struct(i)) => self.p.structs[i as usize].ty,
                        Some(Sym::Enum(i)) => self.p.enums[i as usize].ty,
                        Some(Sym::Limit(i)) => self.p.limits[i as usize].ty,
                        Some(sym @ (Sym::Func(_) | Sym::Const(_))) => {
                            let what = if let Sym::Const(_) = sym { "constant" } else { "function" };
                            self.report("C003", format!("`{n}` is a {what}, not a type"), t.span, None);
                            UNKNOWN
                        }
                        None if FUNC_NAMES.contains(&n.as_str()) => {
                            self.report("C003", format!("`{n}` is a function, not a type"), t.span, None);
                            UNKNOWN
                        }
                        None => {
                            self.unknown_type(n, t.span);
                            UNKNOWN
                        }
                    },
                };
                if ty != UNKNOWN && !args.is_empty() {
                    self.no_types(n, t.span, n);
                }
                ty
            }
            TypeKind::Array { elem, len } => {
                let elem = self.resolve(*elem);
                let Some(len) = self.length(len) else { return UNKNOWN };
                self.array(elem, len, t.span)
            }
            TypeKind::Run(elem) => match self.resolve(*elem) {
                UNKNOWN => UNKNOWN,
                elem => self.list_of(elem),
            },
        }
    }

    /// C003 for `Color<Int>`. `right` is the form without `<..>`.
    fn no_types(&mut self, name: &str, at: Span, right: &str) {
        self.report("C003", format!("`{name}` takes no types"), at, Some(format!("write `{right}`")));
    }

    /// The `count` types between `<` and `>` after `name`. `None` after a mistake.
    pub(crate) fn types_between(&mut self, name: &str, count: usize, args: &[TypeId], at: Span) -> Option<Vec<TyId>> {
        if args.len() != count {
            let (needs, word) = if count == 1 { ("one type".to_string(), "type") } else { (format!("{count} types"), "types") };
            // In a declaration with parameters, `Int` would leave `T` without a use.
            let names: Vec<&str> = if self.type_params.is_empty() { vec!["Int"] } else { self.type_params.iter().map(|(name, _)| *name).collect() };
            let example = names.into_iter().cycle().take(count).collect::<Vec<_>>().join(", ");
            self.report("C003", format!("`{name}` needs {needs}, found {}", args.len()), at, Some(format!("write `{name}<{example}>` with the right {word}")));
            return None;
        }
        let types: Vec<TyId> = args.iter().map(|a| self.resolve(*a)).collect();
        (!types.contains(&UNKNOWN)).then_some(types)
    }

    /// The type of a list, without a check of its elements. Makes it when the program uses
    /// it for the first time.
    pub(crate) fn list_of(&mut self, elem: TyId) -> TyId {
        if let Some(ty) = self.lists.get(&elem) {
            return *ty;
        }
        let ty = self.new_type(Ty::List { elem }, true, self.open[elem as usize]);
        self.lists.insert(elem, ty);
        ty
    }

    /// The type of a map, as `list_of`.
    pub(crate) fn map_of(&mut self, key: TyId, value: TyId) -> TyId {
        if let Some(ty) = self.maps.get(&(key, value)) {
            return *ty;
        }
        let ty = self.new_type(Ty::Map { key, value }, true, self.open[key as usize] || self.open[value as usize]);
        self.maps.insert((key, value), ty);
        ty
    }

    /// C003 if no map can have keys of this type, which is written or used at `at`. Returns
    /// whether it can.
    fn check_key(&mut self, key: TyId, at: Span) -> bool {
        self.fill(key, at);
        // A type without a layout has its report, and it can contain itself.
        if self.layout(key).is_none() {
            return false;
        }
        let name = self.p.type_name(key);
        if let Some(param) = self.type_param_in(key) {
            let message = format!("`{name}` cannot be the key of a map, because `{param}` can be any type");
            self.report("C003", message, at, Some("write a type for the key, such as `Text`. The value of a map can be any type".to_string()));
            return false;
        }
        if self.p.is_key(key) {
            return true;
        }
        // The first field that is no key, for a struct of structs the one inside.
        let mut why = String::new();
        let mut ty = key;
        while let Ty::Struct(s) = self.p.types[ty as usize] {
            let Some(field) = self.p.structs[s as usize].fields.iter().find(|f| !self.p.is_key(f.ty)) else { break };
            why = format!(", because its field `{}` is of type `{}`", field.name, self.p.type_name(field.ty));
            ty = field.ty;
        }
        if matches!(self.p.types[ty as usize], Ty::Enum(_)) {
            why.push_str(if why.is_empty() { ", because a variant of it has fields" } else { ", where a variant has fields" });
        }
        let fix = "a key is an `Int`, a `Bool`, a `Text`, an enum without fields, or a struct of these";
        self.report("C003", format!("`{name}` cannot be the key of a map{why}"), at, Some(fix.to_string()));
        false
    }

    /// C010 for a key that stands two times in a literal. `keys` are the written ones, and
    /// `inside` the checked ones.
    fn no_equal_keys(&mut self, keys: &[typed::ExprId], inside: &[typed::ExprId]) {
        let mut seen = HashSet::new();
        for (key, e) in keys.iter().zip(inside) {
            let Some(text) = self.literal_key(*e) else { continue };
            if !seen.insert(text) {
                let message = format!("the key `{}` appears twice in this map", self.source(*key));
                self.report("C010", message, self.span(*key), Some("remove one of the two entries".to_string()));
            }
        }
    }

    /// A text that only equal keys have. `None` for a key that is known only when the program
    /// runs.
    fn literal_key(&self, e: typed::ExprId) -> Option<String> {
        Some(match &self.p.exprs[e as usize].kind {
            TExprKind::Int(n) => n.to_string(),
            TExprKind::Bool(b) => b.to_string(),
            TExprKind::Text(t) => format!("{t:?}"),
            TExprKind::Variant { variant, .. } => format!(".{variant}"),
            TExprKind::Struct { fields, .. } => {
                let mut texts = vec![];
                for f in fields {
                    texts.push((f.field, self.literal_key(f.value)?));
                }
                texts.sort();
                format!("{texts:?}")
            }
            _ => return None,
        })
    }

    /// The `T` of the type `Option<T>`.
    pub(crate) fn inside_option(&self, ty: TyId) -> Option<TyId> {
        self.p.copy_of(ty).filter(|c| c.generic == OPTION).map(|c| c.args[0])
    }

    /// The array type, without a check of its total size. An element uses at
    /// least one byte, so a length over `MAX_SIZE` is always too large, and
    /// each accepted length fits a u32.
    pub(crate) fn array(&mut self, elem: TyId, len: u64, at: Span) -> TyId {
        if elem == UNKNOWN {
            return UNKNOWN;
        }
        if len > MAX_SIZE {
            let name = format!("[{}; {len}]", self.p.type_name(elem));
            self.too_large(&name, true, Some(elem), at);
            return UNKNOWN;
        }
        let key = (elem, len as u32);
        if let Some(t) = self.arrays.get(&key) {
            return *t;
        }
        let t = self.new_type(Ty::Array { elem, len: len as u32 }, self.p.is_owned(elem), self.open[elem as usize]);
        self.arrays.insert(key, t);
        t
    }

    // ------------------------------------------------------------ sizes

    /// `elem` is the type of the elements if the type is an array.
    fn too_large(&mut self, name: &str, has_array: bool, elem: Option<TyId>, at: Span) {
        // The first round accepted the text, so one type is one mistake, in how many copies
        // it ever stands.
        if self.copies_of_functions.is_second_round && !self.once(&format!("large {name}")) {
            return;
        }
        let fits = elem.and_then(|e| self.layout(e)).map_or(0, |l| MAX_SIZE / l.size);
        let fix = match elem {
            Some(e) if fits > 0 => format!("use at most {fits} elements of `{}`", self.p.type_name(e)),
            _ if !has_array => "use fewer types inside each other, or keep the values in a list".to_string(),
            _ => "use shorter arrays".to_string(),
        };
        self.report("C013", format!("`{name}` is larger than 1 MiB, the limit for one type"), at, Some(fix));
    }

    /// Whether an array takes space in `ty`. A type in `seen` was asked before: without
    /// it, the work could double with each level.
    fn holds_array(&self, ty: TyId, seen: &mut HashSet<TyId>) -> bool {
        match self.p.types.get(ty as usize) {
            Some(Ty::Array { .. }) => true,
            Some(Ty::Struct(_) | Ty::Enum(_) | Ty::Error(_)) => seen.insert(ty) && self.declares_array(Decl::Type(ty), seen),
            _ => false,
        }
    }

    fn declares_array(&self, decl: Decl, seen: &mut HashSet<TyId>) -> bool {
        self.fields_of(decl).into_iter().flatten().any(|f| self.holds_array(f.ty, seen))
    }

    fn too_deep(&mut self, at: Span) {
        let fix = "use fewer types inside each other, or keep the inner values in a separate array".to_string();
        self.report("C013", format!("this type has more than {MAX_LEVELS} levels of types inside each other"), at, Some(fix));
    }

    /// `None` for a type that was already refused. The layouts of structs, enums and errors
    /// must be in `layouts` already.
    fn layout(&self, ty: TyId) -> Option<Layout> {
        match self.p.types.get(ty as usize)? {
            Ty::Int | Ty::Float => Some(Layout::new(8, 8)),
            Ty::Limited(i) => {
                let (size, _) = self.p.limits[*i as usize].stored();
                Some(Layout::new(size, size))
            }
            Ty::Bool => Some(Layout::new(1, 1)),
            // `vet_text`: a pointer and two numbers.
            Ty::Text => Some(Layout::new(24, 8)),
            Ty::Unit => None,
            // No type is smaller, so what is refused in a declaration is too large for all.
            Ty::Param(_) => Some(Layout::new(1, 1)),
            Ty::Array { elem, len } => {
                let e = self.layout(*elem)?;
                let size = e.size.saturating_mul(*len as u64).min(HUGE);
                Some(Layout { size, align: e.align, levels: e.levels + 1, largest: e.largest.max(size) })
            }
            // As a text: a pointer and two numbers.
            Ty::List { elem } => {
                let e = self.layout(*elem)?;
                Some(Layout { levels: e.levels + 1, largest: e.largest.max(24), ..Layout::new(24, 8) })
            }
            // A pointer and five numbers, see `emit_map.rs`.
            Ty::Map { key, value } => {
                let (k, v) = (self.layout(*key)?, self.layout(*value)?);
                // An entry is one value in C, as an element of a list is.
                let entry = k.size + v.size;
                let largest = k.largest.max(v.largest).max(48).max(if entry > MAX_SIZE { entry } else { 0 });
                Some(Layout { levels: k.levels.max(v.levels) + 1, largest, ..Layout::new(48, 8) })
            }
            Ty::Struct(_) | Ty::Enum(_) | Ty::Error(_) => self.layouts.get(&ty).copied().flatten(),
        }
    }

    /// The type of an array or a written type, `UNKNOWN` after a C013.
    pub(crate) fn sized(&mut self, ty: TyId, at: Span) -> TyId {
        // A refused type has no layout, and its report exists.
        let Some(layout) = self.layout(ty) else { return ty };
        if layout.levels > MAX_LEVELS {
            self.too_deep(at);
            return UNKNOWN;
        }
        if layout.largest > MAX_SIZE {
            let large = self.too_large_part(ty);
            let elem = match self.p.types[large as usize] {
                Ty::Array { elem, .. } => Some(elem),
                _ => None,
            };
            self.too_large(&self.p.type_name(large), self.holds_array(large, &mut HashSet::new()), elem, at);
            return UNKNOWN;
        }
        ty
    }

    /// `ty`, or the first type in it that is too large behind a list.
    fn too_large_part(&self, mut ty: TyId) -> TyId {
        let has_large = |ty: &TyId| self.layout(*ty).is_some_and(|l| l.largest > MAX_SIZE);
        while self.layout(ty).is_some_and(|l| l.size <= MAX_SIZE) {
            let inside = match self.p.types[ty as usize] {
                Ty::Array { elem, .. } | Ty::List { elem } => Some(elem),
                Ty::Map { key, value } => [key, value].into_iter().find(has_large),
                _ => self.fields_of(Decl::Type(ty)).into_iter().flatten().map(|f| f.ty).find(has_large),
            };
            let Some(inside) = inside else { break };
            ty = inside;
        }
        ty
    }

    /// The fields of a struct, or those of each variant.
    fn fields_of(&self, decl: Decl) -> Vec<&[FieldDef]> {
        fn all(variants: &[VariantDef]) -> Vec<&[FieldDef]> {
            variants.iter().map(|v| &v.fields[..]).collect()
        }
        match decl {
            Decl::Generic(g) => all(&self.generics[g as usize].variants),
            Decl::Type(ty) => match self.p.types[ty as usize] {
                Ty::Struct(i) => vec![&self.p.structs[i as usize].fields],
                Ty::Enum(i) | Ty::Error(i) => all(&self.p.enums[i as usize].variants),
                _ => vec![],
            },
        }
    }

    /// The layout of a struct, an enum or an error whose parts have theirs. `None` if one of
    /// them is refused.
    fn whole(&self, decl: Decl) -> Option<Layout> {
        let is_struct = match decl {
            Decl::Generic(g) => self.generics[g as usize].is_struct,
            Decl::Type(ty) => matches!(self.p.types[ty as usize], Ty::Struct(_)),
        };
        let parts = self.fields_of(decl);
        // An enum begins with the number of its variant.
        let mut all = Layout { size: 0, align: if is_struct { 1 } else { tag(parts.len()).0 }, levels: 1, largest: 0 };
        for fields in parts {
            // One after another, as `in_memory` in `emit_c.rs` sorts them.
            let mut size = 0u64;
            let mut fields = fields.iter().map(|f| self.layout(f.ty)).collect::<Option<Vec<_>>>()?;
            fields.sort_by_key(|f| f.align);
            for field in fields {
                size = size.next_multiple_of(field.align) + field.size;
                all.align = all.align.max(field.align);
                all.levels = all.levels.max(field.levels + 1);
                all.largest = all.largest.max(field.largest);
            }
            all.size = all.size.max(size);
        }
        let number = if is_struct { 0 } else { all.align };
        all.size = (number + all.size).next_multiple_of(all.align).min(HUGE);
        all.largest = all.largest.max(all.size);
        Some(all)
    }

    pub(crate) fn layout_of_copy(&self, ty: TyId) -> Option<Layout> {
        self.whole(Decl::Type(ty))
    }

    fn name_of(&self, decl: Decl) -> (String, Span) {
        let (name, span) = match decl {
            Decl::Generic(g) => (self.generics[g as usize].name.clone(), self.generics[g as usize].span),
            Decl::Type(ty) => match self.p.types[ty as usize] {
                Ty::Struct(i) => (self.p.structs[i as usize].name.clone(), self.p.structs[i as usize].span),
                Ty::Enum(i) | Ty::Error(i) => (self.p.enums[i as usize].name.clone(), self.p.enums[i as usize].span),
                _ => unreachable!("a declared type is a struct, an enum or an error"),
            },
        };
        (self.p.name_for(self.p.viewer, span, &name), span)
    }

    fn definition_layout(&mut self, decl: Decl) -> Option<Layout> {
        self.enter(self.name_of(decl).1);
        let fields: Vec<(TyId, Span)> = self.fields_of(decl).into_iter().flatten().map(|f| (f.ty, f.span)).collect();
        for (ty, span) in fields {
            self.fill(ty, span);
            if self.sized(ty, span) == UNKNOWN || self.layout(ty).is_none() {
                return None;
            }
        }
        let layout = self.whole(decl)?;
        let (name, span) = self.name_of(decl);
        if layout.levels > MAX_LEVELS {
            self.too_deep(span);
            return None;
        }
        if layout.size > MAX_SIZE {
            self.too_large(&name, self.declares_array(decl, &mut HashSet::new()), None, span);
            return None;
        }
        Some(layout)
    }

    /// The declarations that the fields of `decl` name, each with the field where it is.
    fn parts(&self, decl: Decl) -> Vec<(Decl, Span)> {
        let mut out = vec![];
        for f in self.fields_of(decl).into_iter().flatten() {
            self.parts_of_type(f.ty, f.span, &mut out);
        }
        out
    }

    fn parts_of_type(&self, ty: TyId, at: Span, out: &mut Vec<(Decl, Span)>) {
        match self.p.types.get(ty as usize) {
            Some(Ty::Array { elem, .. } | Ty::List { elem }) => self.parts_of_type(*elem, at, out),
            Some(Ty::Map { key, value }) => {
                self.parts_of_type(*key, at, out);
                self.parts_of_type(*value, at, out);
            }
            Some(Ty::Struct(_) | Ty::Enum(_) | Ty::Error(_)) => match self.p.copy_of(ty) {
                Some(copy) => {
                    out.push((Decl::Generic(copy.generic), at));
                    for arg in &copy.args {
                        self.parts_of_type(*arg, at, out);
                    }
                }
                None => out.push((Decl::Type(ty), at)),
            },
            _ => {}
        }
    }

    /// C013 for each declared type. Visits the parts of a type before the type,
    /// so every layout is ready when it is needed.
    fn check_layouts(&mut self) {
        struct Visit {
            decl: Decl,
            parts: Vec<(Decl, Span)>,
            next: usize,
        }
        // `Option` holds only its value, and nobody declares it.
        let mut done: HashSet<Decl> = HashSet::from([Decl::Generic(OPTION)]);
        let mut open: HashSet<Decl> = HashSet::new();
        let mut recursive: HashSet<Decl> = HashSet::new();
        for root in self.decls.clone() {
            if done.contains(&root) {
                continue;
            }
            open.insert(root);
            let mut stack = vec![Visit { decl: root, parts: self.parts(root), next: 0 }];
            while let Some(top) = stack.last_mut() {
                let decl = top.decl;
                if let Some((part, span)) = top.parts.get(top.next).copied() {
                    top.next += 1;
                    if open.contains(&part) {
                        // One report for each type, also when two fields are wrong.
                        if !recursive.contains(&decl) {
                            self.enter(span);
                            let from = stack.iter().position(|v| v.decl == part).unwrap_or(0);
                            let mut path: Vec<String> = stack[from..].iter().map(|v| self.name_of(v.decl).0).collect();
                            path.push(path[0].clone());
                            recursive.extend(stack[from..].iter().map(|v| v.decl));
                            self.report(
                                "C013",
                                format!("`{}` contains itself: {}", path[0], path.join(" -> ")),
                                span,
                                Some("keep the values in a list and store an `Int` index here".to_string()),
                            );
                        }
                    } else if !done.contains(&part) {
                        open.insert(part);
                        let parts = self.parts(part);
                        stack.push(Visit { decl: part, parts, next: 0 });
                    }
                    continue;
                }
                stack.pop();
                open.remove(&decl);
                done.insert(decl);
                let layout = if recursive.contains(&decl) { None } else { self.definition_layout(decl) };
                match decl {
                    Decl::Type(ty) => drop(self.layouts.insert(ty, layout)),
                    Decl::Generic(g) => self.generics[g as usize].is_refused |= layout.is_none(),
                }
            }
        }
        // The copies in a refused declaration.
        for ty in 0..self.p.types.len() as TyId {
            self.fill(ty, Span { start: 0, end: 0 });
        }
    }

    // ------------------------------------------------------------ signatures

    fn declare_signatures(&mut self) {
        let ast = self.ast;
        let decls = ast.items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f) } else { None });
        for (number, f) in decls.enumerate() {
            self.enter(f.span);
            self.func_name = Some(f.name.name.clone());
            self.read_params_of_function(number as u32, f);
            self.read_where(number as u32, f);
            let is_main = f.name.name == "main";
            let mut params = vec![];
            for (n, p) in f.params.iter().enumerate() {
                params.push(if is_main {
                    self.main_param(n, &f.params)
                } else {
                    let ty = self.written(p.ty);
                    self.param(p, ty)
                });
            }
            let mut func = Func {
                name: f.name.name.clone(),
                span: f.name.span,
                is_pub: f.is_pub,
                type_params: f.type_params.iter().map(|p| p.name.clone()).collect(),
                type_args: self.type_params.iter().map(|(_, ty)| *ty).collect(),
                params,
                locals: vec![],
                ret: f.ret.map_or(UNIT, |t| if is_main { self.main_result(t) } else { self.written(t) }),
                errors: vec![],
                error_spans: vec![],
                uses_console: false,
                console_span: None,
                waits: ast.stubs_that_wait.contains(&f.name.span.start),
                requires: vec![],
                ensures: vec![],
                olds: vec![],
                examples: vec![],
                body: vec![],
                exprs: 0..0,
                stmts: 0..0,
                is_stub: ast.stubs.contains(&f.name.span.start),
            };
            for clause in &f.clauses {
                match clause {
                    Clause::Effects { names, span } => {
                        self.unique(names, "effect");
                        func.uses_console = true;
                        if let Some(n) = names.iter().find(|n| n.name != "Console") {
                            // The writer meant some effect, so no C007 or C008 follows.
                            self.unknown(format!("effect {}", n.name), format!("unknown effect `{}`", n.name), n.span, Some("the only effect is `Console`".to_string()));
                        } else {
                            func.console_span = Some(*span);
                        }
                    }
                    Clause::Errors { names, .. } => {
                        self.unique(names, "error");
                        for n in names {
                            let id = self.error_name(n);
                            if id == UNKNOWN || !func.errors.contains(&id) {
                                func.errors.push(id);
                                func.error_spans.push(n.span);
                            }
                        }
                    }
                    _ => {}
                }
            }
            if is_main {
                self.check_main(f, &func);
            }
            self.p.funcs.push(func);
            self.keep_signature(number as u32);
        }
        self.type_params.clear();
        self.func_name = None;
        self.p.declared = self.p.funcs.len() as u32;
        if self.copies_of_functions.is_second_round {
            self.declare_with_int();
        }
    }

    /// Checks the mode of a parameter.
    fn param(&mut self, p: &Param, mut ty: TyId) -> Local {
        let (name, word) = (&p.name.name, p.mode.word());
        let is_owned = self.p.is_owned(ty);
        let hold = match p.mode {
            Mode::Edit if matches!(self.ast.types[p.ty as usize].kind, TypeKind::Run(_)) => Hold::EditRun,
            Mode::Edit => Hold::Edit,
            Mode::None if is_owned => {
                let fix = format!("write `read {name}: ..` to look, `edit` to change it, or `take` to own it");
                let message = if self.p.can_be_owned(ty) {
                    format!("`{name}` has the type `{}`, which can be an owned type, so it needs a mode", self.p.type_name(ty))
                } else {
                    format!("the owned parameter `{name}` needs a mode")
                };
                self.report("C021", message, p.span, Some(fix));
                // Each use and each call would depend on the word that is missing.
                ty = UNKNOWN;
                Hold::Own
            }
            Mode::Read | Mode::Take if !is_owned && ty != UNKNOWN => {
                self.report("C021", format!("`{name}` is plain, so it is copied"), p.span, Some(format!("remove `{word}`")));
                Hold::Own
            }
            Mode::Read => Hold::Look,
            Mode::None | Mode::Take => Hold::Own,
        };
        Local { name: name.clone(), span: p.name.span, ty, is_var: false, hold }
    }

    /// A type in a signature, with its size checked.
    fn written(&mut self, id: TypeId) -> TyId {
        let ty = self.resolve(id);
        self.sized(ty, self.ast.types[id as usize].span)
    }

    fn error_name(&mut self, n: &Ident) -> u32 {
        match self.sym(&n.name) {
            Some(Sym::Enum(i)) if self.p.enums[i as usize].is_error => return i,
            Some(Sym::Enum(_)) => {
                let fix = format!("declare it with `error {} {{ .. }}`", n.name);
                self.report("C003", format!("`{}` is an enum, not an error", n.name), n.span, Some(fix));
            }
            Some(_) => self.report("C003", format!("`{}` is not an error", n.name), n.span, None),
            None if self.is_name_of_files(&n.name, "error", n.span) => {}
            None => {
                let fix = similar(&n.name, self.p.enums.iter().filter(|e| e.is_error && self.is_own(e.span)).map(|e| e.name.as_str()));
                self.unknown(format!("type {}", n.name), format!("unknown error `{}`", n.name), n.span, fix);
            }
        }
        UNKNOWN
    }

    /// A type in the signature of `main`. A wrong one is C015 and the caller reports it, so
    /// the report that `written` gives for a type of another language goes away. The names in
    /// `unknown` go too, because the same type can be wrong in another function.
    fn written_in_main(&mut self, id: TypeId) -> TyId {
        let (count, unknown) = (self.reports.len(), self.unknown.clone());
        let ty = self.written(id);
        if self.reports.len() == count {
            return ty;
        }
        self.reports.truncate(count);
        self.unknown = unknown;
        UNKNOWN
    }

    /// The parameter `n` of `main`. After a mistake it gets the type that the writer means, so
    /// the body has no reports about it.
    fn main_param(&mut self, n: usize, all: &[Param]) -> Local {
        const ARGS: &str = "read args: List<Text>";
        const INPUT: &str = "read input: Text";
        let p = &all[n];
        let ty = self.written_in_main(p.ty);
        let texts = self.list_of(TEXT);
        let name = p.name.name.as_str();
        if p.mode == Mode::Read && [("args", texts), ("input", TEXT)].contains(&(name, ty)) {
            return self.param(p, ty);
        }
        // Only the name tells the meaning: a `path: Text` is an argument and not the input.
        let meaning = |name: &str| match name {
            "args" | "argv" | "arguments" => Some(("args", ARGS, texts)),
            "input" | "stdin" => Some(("input", INPUT, TEXT)),
            _ => None,
        };
        // Two parameters cannot get the same name.
        let right = meaning(name).filter(|(wanted, ..)| {
            name == *wanted || !all.iter().enumerate().any(|(i, other)| other.name.name == *wanted || i < n && meaning(&other.name.name).is_some_and(|(earlier, ..)| earlier == *wanted))
        });
        let both = |join: &str| format!("`{ARGS}` for the arguments {join} `{INPUT}` for the content of the standard input");
        let is_alone = all.iter().enumerate().all(|(i, other)| i == n || i > n && meaning(&other.name.name).is_none());
        let fix = match right {
            Some((wanted, form, _)) if name == wanted => format!("write `{form}`"),
            Some((wanted, form, _)) if name == "argv" => format!("write `{form}`, and use the name `{wanted}` in `main`: it has no program name, so `argv[1]` is `args[0]`"),
            Some((wanted, form, _)) => format!("write `{form}`, and use the name `{wanted}` in `main`"),
            None if name == "argc" => format!("remove `argc`: with `{ARGS}`, which has no program name, `argc` is `len(args) + 1`"),
            None if is_alone => format!("write {}", both("or")),
            None => format!("remove `{name}`: `main` can have only {}", both("and")),
        };
        self.report("C015", format!("`main` cannot have the parameter `{}`", self.source_of(p.span)), p.span, Some(fix));
        let ty = right.map_or(ty, |(_, _, ty)| ty);
        let hold = if [texts, TEXT].contains(&ty) { Hold::Look } else { Hold::Own };
        Local { name: p.name.name.clone(), span: p.name.span, ty, is_var: false, hold }
    }

    fn main_result(&mut self, id: TypeId) -> TyId {
        let ty = self.written_in_main(id);
        if ty != INT {
            let at = self.ast.types[id as usize].span;
            let fix = "write `-> Int` for the exit code, from 0 to 255, or remove the result".to_string();
            self.report("C015", format!("`main` cannot have the result `{}`", self.source_of(at)), at, Some(fix));
        }
        ty
    }

    fn check_main(&mut self, f: &FnDecl, func: &Func) {
        if !func.errors.is_empty() {
            let fix = "remove `errors` from `main`, and handle each error with `catch`".to_string();
            self.report("C015", "`main` cannot have declared errors".to_string(), func.span, Some(fix));
        }
        if func.params.is_empty() {
            return;
        }
        // The person who starts the program knows no contract. So a `requires` would only
        // hide the inputs that break the program from `vet check`.
        for clause in &f.clauses {
            let Clause::Requires { expr, span, .. } = clause else { continue };
            let fix = format!("remove this line, and check `{}` with `if` in the body: any arguments and any input can come", self.source(*expr));
            self.report("C015", "`main` with parameters cannot have a `requires`".to_string(), *span, Some(fix));
        }
    }

    /// The advice for the names of C, Python, Node and Go for the arguments. They count the name of
    /// the program, so `args` alone would move each argument by one without a report.
    /// `behind` is the source after the name.
    fn of_argv(&self, name: &str, behind: &str) -> Option<String> {
        let is_argv = behind.strip_prefix(".argv").is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_'));
        let what = match name {
            "argc" => "`args`, which has no program name, so `argc` is `len(args) + 1`",
            "os" if behind.starts_with(".Args") => "`args`, which has no program name, so `os.Args[1]` is `args[0]`",
            "argv" => "`args`, which has no program name, so `argv[1]` is `args[0]`",
            "sys" if is_argv => "`args`, which has no program name, so `sys.argv[1]` is `args[0]`",
            "process" if is_argv => "`args`, which has no names of programs, so `process.argv[2]` is `args[0]`",
            _ => return None,
        };
        Some(if self.is_local("args") {
            format!("use {what}")
        } else {
            format!("give `main` the parameter `read args: List<Text>`, and use {what}; another function gets it from its caller")
        })
    }

    /// The advice for `exit(code)`.
    fn of_exit(&self, args: &[typed::ExprId]) -> String {
        let main = self.p.funcs.iter().position(|f| f.name == "main" && f.ret == INT && self.is_own(f.span));
        let code = args.first().map_or("1".to_string(), |code| self.source(*code));
        match main {
            Some(main) if main == self.func => format!("write `return {code};`"),
            Some(_) => format!("give the code to `main`, and end the program there with `return {code};`"),
            None => CODE_OF_MAIN.to_string(),
        }
    }

    /// The advice for a name or a function of another language that gives the arguments or
    /// the input.
    fn of_main(name: &str) -> Option<&'static str> {
        match name {
            "args" | "arguments" | "get_args" => Some(ARGS_OF_MAIN),
            "input" | "stdin" | "read_line" | "readline" | "read_input" | "read_stdin" | "read_to_string" | "read_all" | "getline" | "gets" => Some(INPUT_OF_MAIN),
            _ => None,
        }
    }

    // ------------------------------------------------------------ functions

    fn check_functions(&mut self) {
        let ast = self.ast;
        let decls: Vec<&FnDecl> = ast.items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f) } else { None }).collect();
        for (i, f) in decls.iter().enumerate() {
            self.check_function(i, f);
        }
        // Each body can ask for more copies. The first report of the second round is enough.
        let mut next = decls.len();
        while next < self.p.funcs.len() && self.reports.is_empty() {
            self.check_function(next, decls[self.declared_function(next as u32) as usize]);
            next += 1;
        }
        self.check_endless();
    }

    /// Checks the function `i`, which is `f` or a copy of it.
    fn check_function(&mut self, i: usize, f: &'a FnDecl) {
        self.func = i;
        self.enter(f.span);
        let first = (self.p.exprs.len() as typed::ExprId, self.p.stmts.len() as typed::StmtId);
        self.func_name = Some(f.name.name.clone());
        self.func_span = f.span;
        self.type_params.clear();
        self.type_params.extend(f.type_params.iter().map(|p| p.name.as_str()).zip(self.p.funcs[i].type_args.iter().copied()));
        self.words = OnceCell::new();
        self.next_name.set(0);
        self.locals.clear();
        self.scope.clear();
        self.c009.clear();
        self.bytes.clear();
        self.over.clear();
        self.loops = 0;
        for (n, p) in f.params.iter().enumerate() {
            let Local { ty, hold, .. } = self.p.funcs[i].params[n];
            let reserved = match p.name.name.as_str() {
                "result" => Some("`result` is the returned value in `ensures`, so a parameter cannot have this name"),
                "old" => Some("`old` is reserved for contracts, so a parameter cannot have this name"),
                _ => None,
            };
            if let Some(message) = reserved {
                self.report("C010", message.to_string(), p.name.span, Some("choose another name".to_string()));
            }
            // C015 fixes the names of these two, so the other item must give way.
            let fix = match self.declared(&p.name.name) {
                _ if f.name.name != "main" || !["args", "input"].contains(&p.name.name.as_str()) => "choose another name".to_string(),
                Some(d) => format!("rename `{}` on line {}: `main` needs this name for its parameter", p.name.name, line_mark(d.span.start)),
                None => "remove this parameter".to_string(),
            };
            let id = self.add_local(&p.name, ty, false, hold, &fix);
            // With the right word it can perhaps change, so the C021 comes alone.
            // Only this can put a C021 on a whole parameter before the bodies.
            if self.reports.iter().any(|r| r.code == "C021" && r.at == p.span) {
                self.c009.insert(id);
            }
        }
        for clause in &f.clauses {
            match clause {
                Clause::Requires { debug, expr, span } => {
                    let expr = self.contract(*expr, Part::Requires);
                    self.p.funcs[i].requires.push(Contract { expr, debug: *debug, span: *span });
                }
                Clause::Ensures { debug, expr, span } => {
                    let expr = self.contract(*expr, Part::Ensures);
                    self.p.funcs[i].ensures.push(Contract { expr, debug: *debug, span: *span });
                }
                // It has its own types, so it runs once and not for each copy.
                Clause::Example { .. } if i >= self.p.declared as usize => {}
                Clause::Example { expr, fails, output, span } => {
                    // An example has no parameter values and no types, only its own.
                    let params = std::mem::take(&mut self.scope);
                    let types = std::mem::take(&mut self.type_params);
                    let example = self.example(*expr, fails.as_ref(), output.as_ref(), *span);
                    self.scope = params;
                    self.type_params = types;
                    self.p.funcs[i].examples.push(example);
                }
                Clause::Where { .. } | Clause::Effects { .. } | Clause::Errors { .. } => {}
            }
        }
        self.part = Part::Body;
        let body = self.block(&f.body);
        self.report_lacks(f);
        self.p.funcs[i].body = body;
        self.p.funcs[i].locals = std::mem::take(&mut self.locals);
        self.p.funcs[i].exprs = first.0..self.p.exprs.len() as typed::ExprId;
        self.p.funcs[i].stmts = first.1..self.p.stmts.len() as typed::StmtId;
        if self.copies_of_functions.is_second_round {
            self.blame_call(i as u32);
        }
        self.func_name = None;
    }

    fn contract(&mut self, id: typed::ExprId, part: Part) -> typed::ExprId {
        self.part = part;
        self.wanted(id, BOOL)
    }

    fn example(&mut self, id: typed::ExprId, fails: Option<&VariantPath>, output: Option<&Output>, span: Span) -> Example {
        self.part = Part::Example;
        if let Some((code, message, at, fix)) = self.output_mistake(id, output) {
            self.report(code, message, at, Some(fix));
            return Example { expr: self.hole(BOOL, self.span(id), vec![]), fails: None, output: None, span };
        }
        let expr = self.expr(id, fails.is_none().then_some(BOOL));
        let Some(path) = fails else {
            // A call without a result only has to end normally. With an output, the exit code
            // of a call alone has to be 0.
            if self.ty(expr) != UNIT && !(output.is_some() && self.ty(expr) == INT) {
                self.expect(id, self.ty(expr), BOOL);
            }
            if let (Some(output), true) = (output, self.calls_of_main(expr) > 1) {
                let message = format!("with `{}`, `main` can stand only once in an `example`", output.word());
                self.report("C012", message, self.span(id), Some("write the exit code as a number".to_string()));
            }
            // The report R014 shows the texts itself, and cuts them.
            let span = output.map_or(span, |o| Span { start: span.start, end: o.span.start });
            return Example { expr, fails: None, output: output.cloned(), span };
        };
        let mut fails = None;
        match self.variant(path) {
            Some((Sym::Enum(e), v)) if self.p.enums[e as usize].is_error => fails = Some((self.p.enums[e as usize].ty, v)),
            Some(_) => self.report("C003", format!("`{}` is an enum, not an error", path.ty.name), path.span, None),
            None => {}
        }
        Example { expr, fails, output: None, span }
    }

    /// What is wrong with an example that states what `main` prints: code, message, place and
    /// fix. Also for `main(..) == "b\n"`, which means the same.
    fn output_mistake(&self, id: typed::ExprId, output: Option<&Output>) -> Option<(&'static str, String, Span, String)> {
        let ast = self.ast;
        let kind = |e: typed::ExprId| &ast.exprs[e as usize].kind;
        let is_main = |e: typed::ExprId| self.is_call_of_main(e);
        let Some(output) = output else {
            let ExprKind::Binary { op, lhs, rhs } = kind(id) else { return None };
            let (call, other) = if is_main(*lhs) { (*lhs, *rhs) } else { (*rhs, *lhs) };
            if !is_main(call) || op.prec() != BinOp::Eq.prec() {
                return None;
            }
            let fix = match self.joined_literals(other)? {
                Some(text) if *op == BinOp::Eq && call == *lhs => format!("write `{PRINTS} {}` instead of `== {}`", text_lit(&text), self.source(other)),
                Some(text) if *op == BinOp::Eq => format!("write `{} {PRINTS} {}`", self.source(call), text_lit(&text)),
                _ => output_in_words(),
            };
            return Some(("C003", format!("the text that `main` writes stands after `{PRINTS}`"), self.span(id), fix));
        };
        let (call, exit_code) = match kind(id) {
            ExprKind::Binary { op: BinOp::Eq, lhs, rhs } => (*lhs, Some(*rhs)),
            _ => (id, None),
        };
        let is_main = is_main(call);
        let word = output.word();
        if !is_main {
            let fix = format!("write an example of `main` that leads to this output, or remove `{word}`");
            return Some(("C012", format!("`{word}` stands only after `main(..)` or `main(..) == N`"), output.span, fix));
        }
        let ret = self.p.funcs.iter().find(|f| f.name == "main" && self.is_own(f.span))?.ret;
        match exit_code {
            Some(code) if ret == UNIT => {
                let fix = match kind(code) {
                    ExprKind::Int(0) => "remove `== 0`",
                    _ => "give `main` the result `Int`, or remove the comparison",
                };
                Some(("C003", "`main` has no result, so its exit code is always 0".to_string(), self.span(id), fix.to_string()))
            }
            // `prints` alone wants 0. But a program that complains and ends with 0 is a usual
            // mistake, so nobody may leave the number out by accident here.
            None if ret == INT && output.prints_error.is_some() => {
                let fix = format!("write `== N` before `{word}`, with the exit code that the requirement names");
                Some(("C003", format!("`{PRINTS_ERROR}` needs the exit code of `main`"), output.span, fix))
            }
            Some(code) if self.joined_literals(code).is_some() => {
                Some(("C003", "the exit code of `main` is a number, not a text".to_string(), self.span(code), "write the exit code as a number".to_string()))
            }
            _ => None,
        }
    }

    fn is_call_of_main(&self, id: typed::ExprId) -> bool {
        matches!(&self.ast.exprs[id as usize].kind, ExprKind::Call { callee, .. } if callee.name == "main")
    }

    /// The text of `"a" + "b"`, or of one literal. The outer `None` means that no part is a
    /// literal, and the inner one that some part is something else. A long sum needs no stack.
    fn joined_literals(&self, id: typed::ExprId) -> Option<Option<String>> {
        let mut parts = vec![];
        let mut rest = id;
        while let ExprKind::Binary { op: BinOp::Add, lhs, rhs } = &self.ast.exprs[rest as usize].kind {
            parts.push(*rhs);
            rest = *lhs;
        }
        parts.push(rest);
        let texts: Vec<Option<&String>> = parts.iter().rev().map(|e| match &self.ast.exprs[*e as usize].kind {
            ExprKind::Text(text) => Some(text),
            _ => None,
        }).collect();
        texts.iter().any(|t| t.is_some()).then(|| texts.into_iter().map(|t| t.map(String::as_str)).collect())
    }

    fn calls_of_main(&self, e: typed::ExprId) -> usize {
        let is_main = matches!(self.p.exprs[e as usize].kind, TExprKind::Call { func, .. } if self.p.funcs[func as usize].name == "main");
        usize::from(is_main) + children(&self.p, e).into_iter().map(|c| self.calls_of_main(c)).sum::<usize>()
    }

    /// Why a local cannot have this name here.
    fn used(&self, name: &str) -> Option<String> {
        match self.lookup(name) {
            Some(l) => {
                let line = line_mark(self.locals[l as usize].span.start);
                Some(format!("the name `{name}` is already used on line {line}"))
            }
            // Only a pattern can declare a name inside `ensures`.
            None if name == "result" && self.part == Part::Ensures => Some("`result` is the returned value in `ensures`, so a pattern cannot use this name".to_string()),
            None if self.is_type_param(name) => Some(format!("`{name}` is a type parameter of this function")),
            None => self.taken(name),
        }
    }

    /// Declares a local. It exists also after a C010, so its uses are checked
    /// against the declaration that the writer sees last.
    fn add_local(&mut self, name: &Ident, ty: TyId, is_var: bool, hold: Hold, fix: &str) -> LocalId {
        if let Some(message) = self.used(&name.name) {
            let fix = self.free_name(&name.name, fix);
            self.report("C010", message, name.span, Some(fix));
        }
        self.push_local(name, ty, is_var, hold)
    }

    fn push_local(&mut self, name: &Ident, ty: TyId, is_var: bool, hold: Hold) -> LocalId {
        let id = self.locals.len() as LocalId;
        self.locals.push(Local { name: name.name.clone(), span: name.span, ty, is_var, hold });
        self.scope.push(id);
        id
    }

    // ------------------------------------------------------------ statements

    fn block(&mut self, b: &Block) -> Vec<typed::StmtId> {
        let mark = self.scope.len();
        let out = b.stmts.iter().map(|s| self.stmt(*s)).collect();
        self.scope.truncate(mark);
        out
    }

    fn loop_body(&mut self, b: &Block) -> Vec<typed::StmtId> {
        self.loops += 1;
        let out = self.block(b);
        self.loops -= 1;
        out
    }

    fn condition(&mut self, id: typed::ExprId) -> typed::ExprId {
        let (e, ty) = self.value(id, Some(BOOL));
        let ty = self.read_as_int(e, ty);
        if ty == INT {
            let fix = format!("compare it, for example `{} != 0`", self.label(id));
            self.report("C003", "a condition must be a `Bool`, found `Int`".to_string(), self.span(id), Some(fix));
        } else {
            self.expect(id, ty, BOOL);
        }
        e
    }

    fn stmt(&mut self, id: typed::StmtId) -> typed::StmtId {
        let ast = self.ast;
        let s = &ast.stmts[id as usize];
        let kind = match &s.kind {
            StmtKind::Let { is_var, name, init } => {
                // A `var` can get another number later.
                let byte = if *is_var { None } else { self.byte_of(*init) };
                let (init, ty) = self.value(*init, None);
                let fix = match self.lookup(&name.name) {
                    Some(l) if self.is_let(l) => format!("choose another name, or declare the first `{0}` with `var` and write `{0} = ..`", name.name),
                    _ => "choose another name".to_string(),
                };
                let local = self.add_local(name, ty, *is_var, Hold::Own, &fix);
                if let Some(text) = byte {
                    self.bytes.insert(local, text);
                }
                TStmtKind::Let { local, init }
            }
            StmtKind::Assign { target, value } => {
                let mut inside = vec![];
                let place = self.place(*target, Change::Assign, &mut inside);
                let is_run = |(place, _): &(Place, TyId)| place.steps.is_empty() && self.locals[place.local as usize].hold == Hold::EditRun;
                let place = if place.as_ref().is_some_and(is_run) {
                    let name = self.source(*target);
                    let list = self.p.type_name(self.type_of_local(&name).unwrap_or(UNKNOWN));
                    self.fixed_length(&name, self.span(*target), format!("change its elements, such as `{name}[0]`, or declare `edit {name}: {list}`"));
                    None
                } else {
                    place
                };
                let (v, got) = self.value(*value, Some(place.as_ref().map_or(UNKNOWN, |(_, ty)| *ty)));
                match place {
                    Some((place, want)) => {
                        self.expect_kept(*value, v, got, want);
                        TStmtKind::Assign { place, value: v, frees: vec![] }
                    }
                    None => {
                        inside.push(v);
                        TStmtKind::Expr(self.hole(UNKNOWN, s.span, inside))
                    }
                }
            }
            StmtKind::Expr(e) => TStmtKind::Expr(self.expr(*e, None)),
            StmtKind::If { cond, then, otherwise } => {
                let cond = self.condition(*cond);
                let then = self.block(then);
                let otherwise = match otherwise {
                    None => vec![],
                    Some(Else::Block(b)) => self.block(b),
                    Some(Else::If(s)) => vec![self.stmt(*s)],
                };
                TStmtKind::If { cond, then, otherwise }
            }
            StmtKind::While { cond, body } => TStmtKind::While { cond: self.condition(*cond), body: self.loop_body(body), exit_frees: vec![] },
            StmtKind::For { var, start, end, body } => {
                let first = self.wanted(*start, INT);
                let last = self.wanted(*end, INT);
                let mark = self.scope.len();
                let local = self.add_local(var, INT, false, Hold::Look, "choose another name");
                let body = self.loop_body(body);
                self.scope.truncate(mark);
                TStmtKind::For { local, start: first, end: last, body, exit_frees: vec![] }
            }
            StmtKind::ForEach { var, items, body } => {
                let (mut over, ty) = self.value(*items, None);
                let elem = if ty == TEXT { Some(INT) } else { self.p.elem(ty).or(self.p.map_parts(ty).map(|(key, _)| key)) };
                if elem.is_none() {
                    self.no_loop_over(*items, ty);
                    // The rules still see the items and the body.
                    over = self.hole(UNKNOWN, s.span, vec![over]);
                }
                let inside = elem.unwrap_or(UNKNOWN);
                let mark = self.scope.len();
                let local = self.add_local(var, inside, false, Hold::Look, "choose another name");
                self.over.insert(local, (*items, ty));
                let body = self.loop_body(body);
                self.scope.truncate(mark);
                TStmtKind::ForEach { local, items: over, body, exit_frees: vec![] }
            }
            StmtKind::Match { scrutinee, arms } => {
                let (value, ty) = self.scrutinee(*scrutinee);
                self.byte_and_cases(*scrutinee, arms.iter().map(|a| &a.pat));
                let hold = self.hold_of_names(value);
                let mut seen = Seen::default();
                let mut out = vec![];
                for a in arms {
                    let mark = self.scope.len();
                    let pat = self.pattern(&a.pat, Some(ty), hold, &mut seen);
                    let body = self.block(&a.body);
                    self.scope.truncate(mark);
                    out.push(TStmtArm { pat, body, span: a.span });
                }
                TStmtKind::Match { scrutinee: value, arms: out }
            }
            StmtKind::Return(value) => TStmtKind::Return { value: self.returned(*value, s.span), frees: vec![] },
            StmtKind::Fail(e) => self.fail(*e),
            StmtKind::Break | StmtKind::Continue => {
                let is_break = matches!(s.kind, StmtKind::Break);
                if self.loops == 0 {
                    let word = if is_break { "break" } else { "continue" };
                    self.report("C001", format!("`{word}` is only allowed inside a loop"), s.span, None);
                }
                if is_break { TStmtKind::Break } else { TStmtKind::Continue }
            }
        };
        self.add_stmt(kind, s.span)
    }

    fn add_stmt(&mut self, kind: TStmtKind, span: Span) -> typed::StmtId {
        self.p.stmts.push(TStmt { kind, span });
        self.p.stmts.len() as typed::StmtId - 1
    }

    fn fail(&mut self, e: typed::ExprId) -> TStmtKind {
        // Also the bare `None` of other languages.
        if self.is_none(e) {
            self.report("C003", format!("`fail` needs an error, found `{}`", self.source(e)), self.span(e), None);
            return TStmtKind::Fail { value: self.hole(UNKNOWN, self.span(e), vec![]), frees: vec![] };
        }
        let head = match &self.ast.exprs[e as usize].kind {
            ExprKind::Field { base, .. } => match &self.ast.exprs[*base as usize].kind {
                ExprKind::Name(n) => self.type_sym(n),
                _ => None,
            },
            ExprKind::StructLit { path, .. } => self.type_sym(&path[0].name),
            _ => None,
        };
        // No types make this one right, so it gets no C019.
        let is_generic = matches!(head, Some(Sym::Generic(_)));
        let before = self.reports.len();
        let (v, ty) = self.value(e, is_generic.then_some(UNKNOWN));
        if is_generic && ty == UNKNOWN && self.reports.len() == before {
            self.report("C003", format!("`fail` needs an error, found `{}`", self.source(e)), self.span(e), None);
        } else if ty != UNKNOWN && !matches!(self.p.types[ty as usize], Ty::Error(_)) {
            let name = self.p.type_name(ty);
            // An error has no type parameters.
            let is_own_enum = matches!(self.p.types[ty as usize], Ty::Enum(_)) && self.p.copy_of(ty).is_none();
            let fix = is_own_enum.then(|| format!("declare `{name}` with `error` and not with `enum`"));
            self.report("C003", format!("`fail` needs an error, found `{name}`"), self.span(e), fix);
        }
        TStmtKind::Fail { value: v, frees: vec![] }
    }

    /// The value of a case that fails. `arms` gives it the type of the other cases.
    fn failing(&mut self, error: typed::ExprId, at: Span) -> typed::ExprId {
        if self.part != Part::Body {
            let message = if self.part == Part::Example { "an example cannot fail" } else { "a contract cannot fail" };
            self.report("C012", message.to_string(), at, Some("write a value".to_string()));
            return self.hole(UNKNOWN, at, vec![]);
        }
        let kind = self.fail(error);
        let stmt = self.add_stmt(kind, at);
        self.add(TExprKind::Fail(stmt), UNKNOWN, at)
    }

    /// The report for `for x in items` on a value without elements.
    fn no_loop_over(&mut self, items: typed::ExprId, ty: TyId) {
        if ty == UNKNOWN {
            return;
        }
        let message = format!("`for` goes over a list, an array, a map, a text or a range such as `0..10`, not over `{}`", self.p.type_name(ty));
        let fix = (ty == INT).then(|| format!("write `0..{}`", self.source(items)));
        self.report("C003", message, self.span(items), fix);
    }

    /// The part with all elements of an array, which is a list. `None` if the array has no
    /// name, or if its text would call a function two times.
    fn all_of(&self, array: typed::ExprId) -> Option<String> {
        let array = if let ExprKind::Take(x) = self.ast.exprs[array as usize].kind { x } else { array };
        let x = self.source(array);
        (place_name(self.ast, array) && !x.contains('(')).then(|| format!("{x}[0..len({x})]"))
    }

    fn returned(&mut self, value: Option<typed::ExprId>, span: Span) -> Option<typed::ExprId> {
        let func = &self.p.funcs[self.func];
        let (ret, name) = (func.ret, func.name.clone());
        let Some(id) = value else {
            if ret != UNIT && ret != UNKNOWN {
                let fix = (name == "main").then(|| "write `return 0;` for success, or another exit code".to_string());
                self.report("C003", format!("`{name}` must return a value of type `{}`", self.p.type_name(ret)), span, fix);
            }
            return None;
        };
        if ret == UNIT && self.is_none(id) {
            let fix = if name == "main" { "write `return;`" } else { "write `return;`, or declare the result, such as `-> Option<Int>`" };
            self.report("C003", format!("`{name}` has no result type, so it cannot return a value"), self.span(id), Some(fix.to_string()));
            return Some(self.hole(UNKNOWN, self.span(id), vec![]));
        }
        let (e, ty) = self.value(id, (ret != UNIT).then_some(ret));
        if ret == UNIT && ty != UNKNOWN {
            let fix = match name.as_str() {
                "main" if ty == INT => "add `-> Int` to the signature of `main` for an exit code, or write `return;`".to_string(),
                "main" => "write `return;`".to_string(),
                _ => format!("add `-> {}` to the signature of `{name}`", self.p.type_name(ty)),
            };
            self.report("C003", format!("`{name}` has no result type, so it cannot return a value"), self.span(id), Some(fix));
        } else if ret != UNIT {
            self.expect_kept(id, e, ty, ret);
        }
        Some(e)
    }

    /// The target of an assignment or an `edit`, and its type. `None` after a mistake.
    /// `inside` gets every expression in it, for the hole that replaces it then.
    fn place(&mut self, id: typed::ExprId, change: Change, inside: &mut Vec<typed::ExprId>) -> Option<(Place, TyId)> {
        let ast = self.ast;
        let e = &ast.exprs[id as usize];
        let (base, step) = match &e.kind {
            ExprKind::Name(n) => {
                let Some(l) = self.lookup(n) else {
                    if let Some(Sym::Const(_)) = self.sym(n) {
                        self.report("C009", format!("`{n}` is a constant, so it cannot change"), e.span, Some("store it in a `var` first".to_string()));
                        return None;
                    }
                    // Gives the report that fits this name.
                    inside.push(self.expr(id, None));
                    return None;
                };
                self.check_var(l, e.span);
                return Some((Place { local: l, steps: vec![], span: e.span }, self.locals[l as usize].ty));
            }
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => (*base, &e.kind),
            // Only for an `edit`: the parser refuses a part as the target of an assignment.
            ExprKind::Part { base, from, to } if matches!(change, Change::Run | Change::Nothing) => {
                let place = self.place(*base, change, inside);
                let [from, to] = [from, to].map(|end| self.wanted(*end, INT));
                inside.extend([from, to]);
                let (mut place, ty) = place?;
                if ty == TEXT && change == Change::Run {
                    self.no_change_of_part(id, ty, change);
                    return None;
                }
                let ty = match self.p.elem(ty) {
                    _ if ty == TEXT => TEXT,
                    Some(UNKNOWN) => return None,
                    Some(elem) => self.list_of(elem),
                    None => {
                        self.no_parts(*base, ty);
                        return None;
                    }
                };
                place.steps.push(PlaceStep { kind: StepKind::Part(from, to), ty, span: e.span });
                place.span = e.span;
                return Some((place, ty));
            }
            ExprKind::Part { .. } => {
                let part = self.expr(id, None);
                inside.push(part);
                // With another type it has its report already.
                if let TExprKind::Part { base, .. } = self.p.exprs[part as usize].kind {
                    self.no_change_of_part(id, self.ty(base), change);
                }
                return None;
            }
            _ => {
                inside.push(self.expr(id, Some(UNKNOWN)));
                let change = if change == Change::Assign { "an assignment to it" } else { "a change of it" };
                self.report("C009", format!("this value is temporary, so {change} has no effect"), e.span, Some("store it in a `var` first".to_string()));
                return None;
            }
        };
        let place = self.place(base, change, inside);
        let (kind, ty) = match step {
            ExprKind::Index { index, .. } => {
                let map = place.as_ref().and_then(|(_, ty)| self.p.map_parts(*ty));
                if let Some((key, value)) = map {
                    let k = self.wanted(*index, key);
                    inside.push(k);
                    let (mut place, _) = place?;
                    place.steps.push(PlaceStep { kind: StepKind::Key(k), ty: value, span: e.span });
                    place.span = e.span;
                    return Some((place, value));
                }
                // The index is checked also when the base is wrong.
                let i = self.wanted(*index, INT);
                inside.push(i);
                let ty = self.element(base, place.as_ref()?.1, Some(NEW_TEXT.to_string()))?;
                (StepKind::Index(i), ty)
            }
            ExprKind::Field { name, .. } => {
                let (field, ty) = self.field(base, place.as_ref()?.1, name)?;
                (StepKind::Field(field), ty)
            }
            _ => return None,
        };
        let (mut place, _) = place?;
        place.steps.push(PlaceStep { kind, ty, span: e.span });
        place.span = e.span;
        Some((place, ty))
    }

    /// C021 for an `edit` of the part `id` of a value with the type `base`.
    fn no_change_of_part(&mut self, id: typed::ExprId, base: TyId, change: Change) {
        let (what, end) = match self.p.types[base as usize] {
            Ty::Text => ("a text", "so it cannot change"),
            Ty::List { .. } => ("a list", "so its length cannot change"),
            _ => ("an array", "so its length cannot change"),
        };
        let text = self.source(id);
        let copy = format!("store `copy({text})` in a `var` first, and pass that with `edit`");
        let fix = match (base, change) {
            (TEXT, _) => copy,
            // A change of the copy does not reach the list, so the other way comes first.
            (_, Change::List { function, param }) => format!("{}, {copy}", self.keeps_length(function, param)),
            _ => copy,
        };
        self.report("C021", format!("`{text}` is a part of {what}, {end}"), self.span(id), Some(fix));
    }

    /// The start of a fix for a call that gives a run to the parameter `param`, which is a
    /// whole list, of the declared function `function`.
    fn keeps_length(&self, function: u32, param: u32) -> String {
        let function = &self.p.funcs[function as usize];
        let param = &function.params[param as usize];
        let elem = self.p.list_elem(param.ty).expect("only a list has this fix");
        let name = self.p.name_for(self.p.viewer, function.span, &function.name);
        format!("if `{name}` keeps the length, declare `edit {}: [{}]` in it. If not", param.name, self.p.type_name(elem))
    }

    /// The message for an array of the type `ty` where a parameter is a whole list. `None` if
    /// its elements do not fit either.
    fn array_for_list(&self, function: u32, param: u32, ty: TyId) -> Option<String> {
        let Some(Ty::Array { elem, .. }) = self.p.types.get(ty as usize) else { return None };
        let list = self.p.funcs[function as usize].params[param as usize].ty;
        let wanted = self.p.list_elem(list)?;
        let fits = matches(&self.p, wanted, *elem, &mut vec![None; self.p.params.len()]);
        fits.then(|| format!("expected `{}`, found `{}`", self.p.type_name(list), self.p.type_name(ty)))
    }

    fn fixed_length(&mut self, name: &str, at: Span, fix: String) {
        self.report("C021", format!("`{name}` has a fixed length here"), at, Some(fix));
    }

    /// C003 for `n[0..1]`, where `n` has the type `ty`.
    fn no_parts(&mut self, n: typed::ExprId, ty: TyId) {
        self.report("C003", format!("only an array, a list or a text has parts, found `{}`", self.p.type_name(ty)), self.span(n), None);
    }

    /// Whether a `let` or `var` declares the local, and not a parameter, a loop
    /// or a pattern. Only used for reports, so a search is fast enough.
    fn is_let(&self, l: LocalId) -> bool {
        let span = self.locals[l as usize].span;
        self.ast.stmts.iter().any(|s| matches!(&s.kind, StmtKind::Let { name, .. } if name.span == span))
    }

    /// The values that `+` joins here, from left to right. `sums` gets each inner `+`.
    fn summands(&self, id: typed::ExprId, sums: &mut Vec<Span>) -> Vec<typed::ExprId> {
        let ExprKind::Binary { op: BinOp::Add, lhs, rhs } = self.ast.exprs[id as usize].kind else { return vec![id] };
        sums.push(self.span(id));
        let mut out = self.summands(lhs, sums);
        out.extend(self.summands(rhs, sums));
        out
    }

    /// C003 for `+` on texts. The whole chain gets one report, so this one takes the place
    /// of those for the inner `+`. `reads_target` is for `x = x + y;`: `append` cannot read
    /// the text that it changes. Returns whether there is a report.
    fn plus_on_texts(&mut self, lhs: typed::ExprId, rhs: typed::ExprId, is_text: bool, reads_target: bool, at: Span) -> bool {
        let mut sums = vec![];
        let mut parts = self.summands(lhs, &mut sums);
        parts.extend(self.summands(rhs, &mut sums));
        let before = self.reports.len();
        self.reports.retain(|r| !(sums.contains(&r.at) && r.fix.as_ref().is_some_and(|f| f.ends_with(USE_JOINED))));
        if !is_text && self.reports.len() == before {
            return false;
        }
        let first = self.source(parts[0]);
        let fix = if parts.len() == 2 && !reads_target && self.adds_to_itself(lhs, at) {
            format!("write `append(edit {first}, {})`", self.source(rhs))
        } else {
            let is_place = matches!(self.ast.exprs[parts[0] as usize].kind, ExprKind::Name(_) | ExprKind::Field { .. } | ExprKind::Index { .. } | ExprKind::Part { .. });
            let is_const = matches!(&self.ast.exprs[parts[0] as usize].kind, ExprKind::Name(n) if self.const_named(n).is_some());
            let first = if is_place && !is_const { format!("copy({first})") } else { first };
            let more: String = parts[1..].iter().map(|e| format!(" append(edit joined, {});", self.source(*e))).collect();
            format!("write `var joined = {first};{more}{USE_JOINED}")
        };
        self.report("C003", "`+` works on `Int` and `Float`, not on `Text`".to_string(), at, Some(fix));
        true
    }

    /// Whether the operation at `at` is the whole value of `x = x + y;`, and `lhs` is that
    /// first `x`. Only used for reports, like `is_let`.
    fn adds_to_itself(&self, lhs: typed::ExprId, at: Span) -> bool {
        let first = self.source(lhs);
        place_name(self.ast, lhs)
            && self.ast.stmts.iter().any(|s| matches!(s.kind, StmtKind::Assign { target, value } if self.span(value) == at && self.source(target) == first))
    }

    fn check_var(&mut self, l: LocalId, at: Span) {
        let local = &self.locals[l as usize];
        if local.can_change() || !self.c009.insert(l) {
            return;
        }
        let name = local.name.clone();
        let line = line_mark(local.span.start);
        if let Some(fix) = self.change_of_element(l, at) {
            return self.report("C009", format!("`{name}` is set by a loop or a pattern, so it cannot change"), at, Some(fix));
        }
        let local = &self.locals[l as usize];
        // Only a `let` can become a `var`; the others need a copy.
        let (message, fix) = if self.is_let(l) {
            (format!("`{name}` is declared with `let`, so it cannot change"), format!("write `var {name}` on line {line}"))
        } else {
            let is_param = (l as usize) < self.p.funcs[self.func].params.len();
            let what = if is_param { "a parameter" } else { "set by a loop or a pattern" };
            // The caller does not see a change of a copy, so `edit` comes first.
            let edit = if is_param && local.ty != UNKNOWN && self.p.funcs[self.func].name != "main" {
                format!("declare `edit {name}: {}` to change it for the caller, or ", self.p.type_name(local.ty))
            } else {
                String::new()
            };
            let fix = match local.hold {
                _ if !self.p.is_owned(local.ty) => format!("{edit}copy it first: `var new_{name} = {name};`"),
                // This costs nothing, and the caller has given the value away.
                Hold::Own => format!("write `var new_{name} = take {name};`"),
                _ => format!("{edit}copy it first: `var new_{name} = copy({name});`"),
            };
            (format!("`{name}` is {what}, so it cannot change"), fix)
        };
        self.report("C009", message, at, Some(fix));
    }

    /// The fix for a change of `x` in `for x in xs`, where `at` is the name in the target:
    /// the same change of `xs[i]`. `None` if nobody can change `xs`, so only a copy is left.
    fn change_of_element(&self, l: LocalId, at: Span) -> Option<String> {
        let (items, ty) = *self.over.get(&l)?;
        // A key of a map cannot change in its place.
        if ty == TEXT || ty == UNKNOWN || self.p.map_parts(ty).is_some() {
            return None;
        }
        let (list, range) = match self.ast.exprs[items as usize].kind {
            ExprKind::Part { base, from, to } => (base, format!("{}..{}", self.source(from), self.source(to))),
            _ => (items, format!("0..len({})", self.source(items))),
        };
        let list_name = self.source(list);
        if !place_name(self.ast, list) || list_name.contains('(') {
            return None;
        }
        let root = self.lookup(list_name.split(['.', '[']).next()?)?;
        let of = &self.locals[root as usize];
        let is_param = (root as usize) < self.p.funcs[self.func].params.len();
        // The names in the text of the fix, if the list gets a new one.
        let mut new = None;
        let first = if of.can_change() || self.over.contains_key(&root) {
            // The name of an outer loop gets the same fix after this one.
            String::new()
        } else if self.is_let(root) {
            format!("write `var {}` on line {}, ", of.name, line_mark(of.span.start))
        } else if of.hold == Hold::Own || !self.p.is_owned(of.ty) {
            // As for a change of the parameter itself. A copy of the element would lose the
            // change, because the function can still give the list back.
            let name = self.new_name(&format!("new_{}", of.name));
            let is_owned = self.p.is_owned(of.ty);
            let edit = if is_param && !is_owned { format!("declare `edit {}: {}` to change it for the caller, or ", of.name, self.p.type_name(of.ty)) } else { String::new() };
            let take = if is_owned { "take " } else { "" };
            let first = format!("{edit}write `var {name} = {take}{};`, ", of.name);
            new = Some(name);
            first
        } else if is_param {
            format!("declare `edit {}: {}`, ", of.name, self.p.type_name(of.ty))
        } else {
            return None;
        };
        let (list_name, range) = match &new {
            Some(new) => (renamed(&list_name, &of.name, new), renamed(&range, &of.name, new)),
            None => (list_name, range),
        };
        // The rest of the target, such as `.score` in `x.score = 0`.
        let is_path = |e: &&Expr| matches!(e.kind, ExprKind::Field { .. } | ExprKind::Index { .. }) && e.span.start == at.start;
        let end = self.ast.exprs.iter().filter(is_path).map(|e| e.span.end).max().unwrap_or(at.end);
        let rest = self.source_of(Span { start: at.end, end });
        let i = self.new_name("i");
        Some(format!("{first}loop over `{range}` and change `{list_name}[{i}]{rest}`"))
    }

    // ------------------------------------------------------------ matches

    fn scrutinee(&mut self, id: typed::ExprId) -> (typed::ExprId, TyId) {
        let (e, ty) = self.value(id, None);
        let ty = self.read_as_int(e, ty);
        if ty == UNKNOWN || matches!(self.p.types[ty as usize], Ty::Int | Ty::Bool | Ty::Text | Ty::Enum(_) | Ty::Error(_)) {
            return (e, ty);
        }
        let message = format!("`match` works on `Int`, `Bool`, texts, enums and errors, not on `{}`", self.p.type_name(ty));
        self.report("C003", message, self.span(id), None);
        (self.hole(UNKNOWN, self.span(id), vec![e]), UNKNOWN)
    }

    /// The names in a `match` on a made value own the fields. On a variable, or a part of
    /// any value, they only look.
    fn hold_of_names(&self, scrutinee: typed::ExprId) -> Hold {
        if self.p.makes_value(scrutinee) { Hold::Own } else { Hold::Look }
    }

    fn unknown_variant(&mut self, owner: &str, names: &[String], variant: &Ident) {
        let fix = similar(&variant.name, names.iter().map(String::as_str))
            .or_else(|| (!names.is_empty()).then(|| format!("the variants are {}", list(names.iter().cloned()))));
        self.unknown(format!("member {owner}.{}", variant.name), format!("`{owner}` has no variant `{}`", variant.name), variant.span, fix);
    }

    /// `MathError.Empty` as its declaration, a `Sym::Enum` or a `Sym::Generic`, and the
    /// number of the variant. Of an enum with type parameters, only the position or the
    /// fields tell which copy it is.
    fn variant(&mut self, path: &VariantPath) -> Option<(Sym, u32)> {
        let (sym, variants) = match self.type_sym(&path.ty.name) {
            Some(Sym::Enum(e)) => (Sym::Enum(e), &self.p.enums[e as usize].variants),
            Some(Sym::Generic(g)) if !self.generics[g as usize].is_struct => (Sym::Generic(g), &self.generics[g as usize].variants),
            None if !TYPE_NAMES.contains(&path.ty.name.as_str()) && !FUNC_NAMES.contains(&path.ty.name.as_str()) && !self.is_local(&path.ty.name) && !self.is_type_param(&path.ty.name) => {
                self.unknown_type(&path.ty.name, path.ty.span);
                return None;
            }
            _ => {
                self.report("C003", format!("`{}` is not an enum or an error", path.ty.name), path.ty.span, None);
                return None;
            }
        };
        if let Some(v) = variants.iter().position(|v| v.name == path.variant.name) {
            return Some((sym, v as u32));
        }
        let names: Vec<String> = variants.iter().map(|v| v.name.clone()).collect();
        self.unknown_variant(&path.ty.name, &names, &path.variant);
        None
    }

    /// Checks a pattern and declares the names that it binds. `subject` is the
    /// matched type, `None` in a `catch`, and `hold` is for the names. After a mistake
    /// the pattern becomes `_`, so the rules do not also report a missing case.
    fn pattern(&mut self, pat: &Pattern, subject: Option<TyId>, hold: Hold, seen: &mut Seen) -> TPattern {
        let at = pat.span;
        if seen.wildcard && !seen.after_wildcard {
            seen.after_wildcard = true;
            self.report("C010", "this case never runs, because `_` before it covers everything".to_string(), at, Some("move `_` to the end".to_string()));
        }
        let expected = |c: &Checker, found: &str| match subject {
            None => format!("a `catch` case must be a variant of an error, found {found}"),
            Some(t) => format!("this `match` is on `{}`, but the case is {found}", c.p.type_name(t)),
        };
        let known = subject != Some(UNKNOWN);
        let (kind, fresh, shown) = match &pat.kind {
            PatternKind::Wildcard => {
                seen.wildcard = true;
                return TPattern { kind: TPatternKind::Wildcard, span: at };
            }
            PatternKind::Const(name) => {
                return match self.const_pattern(name, at) {
                    Some(kind) => self.pattern(&Pattern { kind, span: at }, subject, hold, seen),
                    None => TPattern { kind: TPatternKind::Wildcard, span: at },
                };
            }
            PatternKind::Or(sides) => {
                let sides: Vec<TPattern> = sides.iter().map(|p| self.pattern(p, subject, hold, seen)).collect();
                return TPattern { kind: TPatternKind::Or(sides), span: at };
            }
            PatternKind::Int { negative, magnitude } => {
                if known && subject != Some(INT) {
                    let message = expected(self, "a number");
                    self.report("C003", message, at, None);
                    return TPattern { kind: TPatternKind::Wildcard, span: at };
                }
                let Some(n) = self.int(*negative, *magnitude, at) else {
                    return TPattern { kind: TPatternKind::Wildcard, span: at };
                };
                (TPatternKind::Int(n), seen.ints.insert(n), n.to_string())
            }
            PatternKind::Bool(b) => {
                if known && subject != Some(BOOL) {
                    let message = expected(self, "a `Bool`");
                    self.report("C003", message, at, None);
                    return TPattern { kind: TPatternKind::Wildcard, span: at };
                }
                (TPatternKind::Bool(*b), seen.bools.insert(*b), b.to_string())
            }
            PatternKind::Char(n) => {
                if known && subject != Some(INT) {
                    let message = expected(self, "a character, which is an `Int`");
                    let fix = char::from_u32(*n).filter(|_| subject == Some(TEXT)).map(|c| format!("write `{}`", text_lit(&c.to_string())));
                    self.report("C003", message, at, fix);
                    return TPattern { kind: TPatternKind::Wildcard, span: at };
                }
                (TPatternKind::Int(*n as i64), seen.ints.insert(*n as i64), char_lit(*n))
            }
            PatternKind::Text(t) => {
                if known && subject != Some(TEXT) {
                    let message = expected(self, "a text");
                    let fix = one_char(t).filter(|_| subject == Some(INT)).map(|c| format!("write `{}`", char_lit(c as u32)));
                    self.report("C003", message, at, fix);
                    return TPattern { kind: TPatternKind::Wildcard, span: at };
                }
                (TPatternKind::Text(t.clone()), seen.texts.insert(t.clone()), text_lit(t))
            }
            PatternKind::Variant { path, fields } => {
                let found = self.variant(path);
                // The enum in `Program::enums`, and whether the matched value has this type.
                let (id, fits) = match found {
                    Some((Sym::Enum(e), _)) => {
                        let def = &self.p.enums[e as usize];
                        (Some(e), subject.map_or(def.is_error, |t| t == def.ty))
                    }
                    // The types are those of the matched value: a pattern has none.
                    Some((Sym::Generic(g), _)) => match subject.and_then(|t| Some((self.p.copy_of(t)?, self.p.types[t as usize]))) {
                        Some((copy, Ty::Enum(e))) if copy.generic == g => (Some(e), true),
                        _ => (None, false),
                    },
                    _ => (None, false),
                };
                let variant = found.map_or(0, |(_, v)| v);
                let binds = self.binds(id.map(|e| (e, variant)), fields, hold);
                if known && found.is_some() && !fits {
                    let message = expected(self, &format!("a variant of `{}`", path.ty.name));
                    self.report("C003", message, at, None);
                    return TPattern { kind: TPatternKind::Wildcard, span: at };
                }
                let Some(id) = id else { return TPattern { kind: TPatternKind::Wildcard, span: at } };
                let shown = format!("{}.{}", path.ty.name, path.variant.name);
                (TPatternKind::Variant { id, variant, binds }, seen.variants.insert((id, variant)), shown)
            }
        };
        if !fresh && !seen.after_wildcard {
            let shown = if let Some((name, _)) = self.p.const_at(at) { format!("`{name}`, which is `{shown}`,") } else { format!("`{shown}`") };
            self.report("C010", format!("the case {shown} appears twice"), at, Some("remove one of the two cases".to_string()));
        }
        TPattern { kind, span: at }
    }

    /// Declares a local for each field that a pattern names. An unknown field
    /// gives a local too, so its uses stay silent.
    fn binds(&mut self, variant: Option<(u32, u32)>, names: &[PatternField], hold: Hold) -> Vec<Bind> {
        let def = variant.map(|(e, v)| {
            let e = &self.p.enums[e as usize];
            let v = &e.variants[v as usize];
            (format!("{}.{}", self.p.name_for(self.p.viewer, e.span, e.plain_name()), v.name), v.fields.clone())
        });
        let mut out: Vec<Bind> = vec![];
        let mut seen = HashSet::new();
        for PatternField { field: n, name } in names {
            if !seen.insert(n.name.as_str()) {
                self.report("C010", format!("the field `{}` appears twice", n.name), n.span, None);
                if !self.is_local(&name.name) {
                    self.add_local(name, UNKNOWN, false, hold, "choose another name");
                }
                continue;
            }
            let (field, ty) = match &def {
                Some((owner, fields)) => match fields.iter().position(|f| f.name == n.name) {
                    Some(i) => (i as u32, fields[i].ty),
                    None => {
                        let fix = if let ([field], [_]) = (&fields[..], names) { Some(self.bind_only(&field.name, &name.name)) } else { None };
                        self.unknown_field(owner, fields, n, fix);
                        // No C010 for a used name: it is the same mistake.
                        let local = self.push_local(name, UNKNOWN, false, hold);
                        out.push(Bind { field: 0, local });
                        continue;
                    }
                },
                None => (0, UNKNOWN),
            };
            let free = self.new_name(&name.name);
            let local = self.add_local(name, ty, false, hold, &other_name(&n.name, &free));
            out.push(Bind { field, local });
        }
        out
    }

    /// The fix for `{ it }` where the variant has only the field `field`: the writer wants
    /// `it` as its name, or tests it for a variant.
    fn bind_only(&self, field: &str, wanted: &str) -> String {
        if is_variant(wanted) {
            return second_match(field, &self.new_name(field));
        }
        let name = self.new_name(wanted);
        let rest = if name == wanted { String::new() } else { format!(", and use `{name}` for `{wanted}`") };
        format!("write `{}`{rest}", bound(field, &name))
    }

    /// `name_for`, where no other fix can give the same new name.
    pub(crate) fn new_name(&self, wanted: &str) -> String {
        let name = self.name_for(wanted);
        if name != wanted {
            self.next_name.set(self.next_name.get() + 1);
        }
        name
    }

    /// The name of a variable that only a fix declares: `wanted`, or `wanted2` and so on. No
    /// other fix in this function declares the same one, so all can be applied together.
    pub(crate) fn variable_for_fix(&self, wanted: &str) -> String {
        let text = &self.ast.text[self.func_span.start as usize..self.func_span.end as usize];
        let is_free = |name: &str| {
            let declared = format!("var {name} = ");
            let is_given = |r: &Report| r.at.start >= self.func_span.start && r.fix.as_ref().is_some_and(|f| f.contains(&declared));
            // The name inside a longer word also counts as used, which only makes a number larger.
            self.used(name).is_none() && !text.contains(name) && !self.reports.iter().any(is_given)
        };
        (1..).map(|n| if n == 1 { wanted.to_string() } else { format!("{wanted}{n}") }).find(|name| is_free(name)).expect("a free number")
    }

    /// The name for a fix: the wanted one if a pattern can bind it here. Else the first of
    /// `x`, `y`, `z`, `x1`, `x2` .. that this function uses nowhere, so also not later in
    /// the case.
    fn name_for(&self, wanted: &str) -> String {
        if self.used(wanted).is_none() {
            return wanted.to_string();
        }
        let ast = self.ast;
        let text = &ast.text[self.func_span.start as usize..self.func_span.end as usize];
        let words = self.words.get_or_init(|| text.split(|c: char| !c.is_alphanumeric() && c != '_').collect());
        loop {
            let name = match self.next_name.get() {
                n @ 0..=2 => ["x", "y", "z"][n as usize].to_string(),
                n => format!("x{}", n - 2),
            };
            if !words.contains(name.as_str()) && self.taken(&name).is_none() {
                return name;
            }
            self.next_name.set(self.next_name.get() + 1);
        }
    }

    /// `only` is the fix for the only field of a pattern.
    fn unknown_field(&mut self, owner: &str, fields: &[FieldDef], name: &Ident, only: Option<String>) {
        let fix = similar(&name.name, fields.iter().map(|f| f.name.as_str()))
            .or(only)
            .or_else(|| (!fields.is_empty()).then(|| format!("the fields are {}", list(fields.iter().map(|f| f.name.clone())))));
        self.unknown(format!("member {owner}.{}", name.name), format!("`{owner}` has no field `{}`", name.name), name.span, fix);
    }

    // ------------------------------------------------------------ expressions

    pub(crate) fn span(&self, id: typed::ExprId) -> Span {
        self.ast.exprs[id as usize].span
    }

    /// The expression as written, on one line.
    pub(crate) fn source(&self, id: typed::ExprId) -> String {
        self.source_of(self.span(id))
    }

    pub(crate) fn source_of(&self, span: Span) -> String {
        one_line(self.ast.text.get(span.start as usize..span.end as usize).unwrap_or(""))
    }

    /// How a fix shows an expression: its name, or `..` when it is longer.
    fn label(&self, id: typed::ExprId) -> String {
        match &self.ast.exprs[id as usize].kind {
            ExprKind::Name(n) => n.clone(),
            _ => "..".to_string(),
        }
    }

    pub(crate) fn add(&mut self, kind: TExprKind, ty: TyId, span: Span) -> typed::ExprId {
        self.p.exprs.push(TExpr { kind, ty, span });
        self.p.exprs.len() as typed::ExprId - 1
    }

    /// Stands for an expression with a mistake that already has a report.
    /// `inside` holds its checked parts, so no call in them gets lost.
    pub(crate) fn hole(&mut self, ty: TyId, span: Span, inside: Vec<typed::ExprId>) -> typed::ExprId {
        self.add(TExprKind::Hole(inside), ty, span)
    }

    fn ty(&self, e: typed::ExprId) -> TyId {
        self.p.exprs[e as usize].ty
    }

    /// An expression whose value is used, so it cannot be a call without result.
    /// `want` as in `expr`. Between an `Int` and a limited type it also decides what the value
    /// becomes (`fit`). The caller still compares the types, so a wish that was only a guess cannot
    /// hide a mistake.
    pub(crate) fn value(&mut self, id: typed::ExprId, want: Option<TyId>) -> (typed::ExprId, TyId) {
        let (e, ty) = self.as_is(id, want);
        (e, self.fit(e, ty, want))
    }

    /// `value` with the type that the value has by itself: for an `edit` parameter, whose function
    /// changes the variable, and for a conversion.
    pub(crate) fn as_is(&mut self, id: typed::ExprId, want: Option<TyId>) -> (typed::ExprId, TyId) {
        let e = self.expr(id, want);
        let ty = self.ty(e);
        if ty == UNIT {
            self.report("C003", "this gives no value, because the function has no result type".to_string(), self.span(id), None);
            return (e, UNKNOWN);
        }
        (e, ty)
    }

    /// A value that must have the type `want`.
    pub(crate) fn wanted(&mut self, id: typed::ExprId, want: TyId) -> typed::ExprId {
        let (e, ty) = self.value(id, Some(want));
        self.expect(id, ty, want);
        e
    }

    /// Values in a place that has its report, so nobody knows which types it wants.
    pub(crate) fn values_of_mistake(&mut self, ids: impl IntoIterator<Item = typed::ExprId>) -> Vec<typed::ExprId> {
        ids.into_iter().map(|a| self.value(a, Some(UNKNOWN)).0).collect()
    }

    /// C003 when the expression `id` has type `got` and not `want`.
    pub(crate) fn expect(&mut self, id: typed::ExprId, got: TyId, want: TyId) {
        if got == want || got == UNKNOWN || want == UNKNOWN {
            return;
        }
        let fix = self.convert(id, got, want);
        self.expect_with(id, got, want, fix);
    }

    /// `expect` for two types that are different, with the fix for this place.
    pub(crate) fn expect_with(&mut self, id: typed::ExprId, got: TyId, want: TyId, fix: Option<String>) {
        let message = if got == UNIT {
            format!("expected `{}`, but this gives no value", self.p.type_name(want))
        } else if want == UNIT {
            format!("expected a call without a result, found `{}`", self.p.type_name(got))
        } else {
            format!("expected `{}`, found `{}`{}", self.p.type_name(want), self.p.type_name(got), self.after_cut(want, got))
        };
        self.report("C003", message, self.span(id), fix);
    }

    /// The end of a message about two different types. Their names can be equal when both
    /// are cut.
    fn after_cut(&self, a: TyId, b: TyId) -> &'static str {
        if self.p.type_name(a) == self.p.type_name(b) { ", and the types differ after the `..`" } else { "" }
    }

    /// `expect` for a position that keeps the value `e`. The fix for a missing or needless
    /// `Option` says also how the value moves, so `own.rs` must not report that again.
    pub(crate) fn expect_kept(&mut self, id: typed::ExprId, e: typed::ExprId, got: TyId, want: TyId) {
        self.expect(id, got, want);
        let is_array_for_list = self.between_array_and_list(id, got, want, false).is_some();
        if is_array_for_list || self.inside_option(want) == Some(got) || self.inside_option(got) == Some(want) {
            self.p.exprs[e as usize].ty = UNKNOWN;
        }
    }

    /// `expect_kept` for an argument. `looks` is for a `read` parameter, which needs only a
    /// part of an array and no copy.
    pub(crate) fn expect_argument(&mut self, id: typed::ExprId, e: typed::ExprId, got: TyId, want: TyId, looks: bool) {
        self.note_argument(e);
        match self.between_array_and_list(id, got, want, true).filter(|_| looks && got != UNKNOWN) {
            Some(fix) => self.expect_with(id, got, want, Some(fix)),
            None => self.expect_kept(id, e, got, want),
        }
    }

    /// `expect_argument` and `infer_from` for an argument that `run_argument` has checked.
    /// `wanted` is the `List<T>` of the parameter, and `known` as in `infer_from`.
    pub(crate) fn expect_run(&mut self, id: typed::ExprId, e: typed::ExprId, wanted: TyId, known: &mut Vec<Option<TyId>>) {
        let got = self.value_ty(e);
        let before = known.clone();
        if matches(&self.p, wanted, got, known) {
            return;
        }
        known.clone_from(&before);
        let mut shown = before;
        self.keep_open(wanted, &mut shown);
        let shown = self.substitute(wanted, &shown, self.span(id)).filter(|ty| *ty != UNKNOWN).unwrap_or(wanted);
        let elem = self.p.list_elem(shown).expect("a run is a list");
        // The writer sees `[Text; 2]` and not the list that stands for it.
        let found = match &self.p.exprs[e as usize].kind {
            TExprKind::Edit { place, init: None } => self.p.place_ty(&self.locals, place),
            _ => got,
        };
        let message = format!("expected `[{}]`, found `{}`{}", self.p.type_name(elem), self.p.type_name(found), self.after_cut(shown, got));
        let fix = self.convert_values(id, found, shown, true);
        self.report("C003", message, self.span(id), fix);
        self.p.exprs[e as usize].ty = UNKNOWN;
    }

    /// Whether the Int is a character or a byte: a literal, the name of a loop over a text,
    /// or a byte. Only used for reports, so a search is fast enough.
    fn is_character(&self, id: typed::ExprId) -> bool {
        matches!(*self.meant(id), ExprKind::Char(_)) ||self.is_named_character(id) || self.byte_of(id).is_some()
    }

    /// Whether this is a name that has only whole characters: that of a loop over a text, or
    /// a constant such as `','`.
    pub(crate) fn is_named_character(&self, id: typed::ExprId) -> bool {
        matches!(&self.ast.exprs[id as usize].kind, ExprKind::Name(n) if self.is_name_of_character(n))
    }

    pub(crate) fn is_name_of_character(&self, name: &str) -> bool {
        self.lookup(name).and_then(|l| self.over.get(&l)).is_some_and(|(_, ty)| *ty == TEXT) || self.const_named(name).is_some_and(|c| c.is_char)
    }

    /// The type of a variable or a constant.
    pub(crate) fn type_of_name(&self, name: &str) -> Option<TyId> {
        self.type_of_local(name).or_else(|| self.const_named(name).map(|c| type_of(&c.value)))
    }

    pub(crate) fn type_of_local(&self, name: &str) -> Option<TyId> {
        self.lookup(name).map(|l| self.locals[l as usize].ty)
    }

    /// Whether the name is a parameter such as `edit xs: [Int]`, which keeps its length.
    pub(crate) fn is_lent_run(&self, name: &str) -> bool {
        self.lookup(name).is_some_and(|l| self.locals[l as usize].hold == Hold::EditRun)
    }

    /// Whether the program itself gives the name a meaning.
    pub(crate) fn is_declared(&self, name: &str) -> bool {
        self.is_local(name) || self.sym(name).is_some()
    }

    /// The text of a `byte_at`. The Int is this call, or the name of a `let` with it.
    fn byte_of(&self, id: typed::ExprId) -> Option<typed::ExprId> {
        match &self.ast.exprs[id as usize].kind {
            ExprKind::Call { callee, args } if callee.name == "byte_at" && args.len() == 2 => Some(args[0]),
            ExprKind::Name(n) => self.bytes.get(&self.lookup(n)?).copied(),
            _ => None,
        }
    }

    /// The fix for a comparison of one byte of `text` with a character of more bytes. A part
    /// would stop with R007 or R003 at another character, so only a loop does what is meant.
    fn whole_characters(&self, text: typed::ExprId, character: &str) -> String {
        let name = if self.is_local("c") || self.taken("c").is_some() { "character" } else { "c" };
        format!("loop over whole characters with `for {name} in {}`, and compare `{name}` with `{character}`", self.source(text))
    }

    /// The fix for an operator between the Int `number` and the text `text`. Agents write
    /// `c == "a"`, as in languages where a character is a short text.
    fn as_character(&self, op: BinOp, number: typed::ExprId, text: typed::ExprId) -> Option<String> {
        let (number_kind, text_kind) = (self.meant(number), self.meant(text));
        let (number_kind, text_kind) = (&*number_kind, &*text_kind);
        let literal = if let ExprKind::Text(t) = text_kind { one_char(t) } else { None };
        let is_equality = matches!(op, BinOp::Eq | BinOp::Ne);
        // `+` is meant to join, so the number becomes a text. As two numbers, the program
        // would compile and add them.
        if op == BinOp::Add {
            return self.convert(number, INT, TEXT);
        }
        // The exit code is never a character, and as a text it is not what `main` prints.
        if self.part == Part::Example && self.is_call_of_main(number) {
            return Some(output_in_words());
        }
        if let Some(c) = literal {
            let c_lit = char_lit(c as u32);
            return match self.byte_of(number) {
                Some(t) if !c.is_ascii() => Some(self.whole_characters(t, &c_lit)),
                _ if self.is_character(number) => Some(format!("write `{c_lit}`")),
                // `'5'` would compile and compare with 53.
                _ if is_equality && (c.is_ascii_digit() || c == '-') => self.convert(number, INT, TEXT),
                // The text of a number is never this one.
                _ if matches!(number_kind, ExprKind::Int(_)) => None,
                _ => Some(format!("write `{c_lit}` if `{}` is the number of a character", self.source(number))),
            };
        }
        match (number_kind, text_kind) {
            (ExprKind::Char(_), _) if is_equality => self.convert(number, INT, TEXT),
            // `<` and `-` work on numbers.
            (ExprKind::Char(c), ExprKind::Part { base, from, .. }) if *c < 128 => {
                Some(format!("write `byte_at({}, {})` for the byte there", self.source(*base), self.source(*from)))
            }
            (ExprKind::Char(_), _) => None,
            _ if self.is_character(number) => Some("compare it with one character, such as `'a'`".to_string()),
            _ => self.convert(number, INT, TEXT),
        }
    }

    /// `byte_and_character` for the cases of a `match`.
    fn byte_and_cases<'p>(&mut self, scrutinee: typed::ExprId, cases: impl Iterator<Item = &'p Pattern>) {
        for pat in cases {
            match &pat.kind {
                PatternKind::Char(c) => self.byte_and_character(scrutinee, *c, pat.span),
                PatternKind::Const(name) => {
                    if let Some(Const { value: TExprKind::Int(n), is_char: true, .. }) = self.const_named(name) {
                        self.byte_and_character(scrutinee, *n as u32, pat.span);
                    }
                }
                PatternKind::Or(sides) => self.byte_and_cases(scrutinee, sides.iter()),
                _ => {}
            }
        }
    }

    /// C003 for `byte_at(t, i) == 'é'`: no byte is this character, but it can be a byte with
    /// the same number, so the program would run and find something else.
    fn byte_and_character(&mut self, byte: typed::ExprId, character: u32, at: Span) {
        let Some(text) = self.byte_of(byte) else { return };
        let Some(c) = char::from_u32(character).filter(|c| !c.is_ascii()) else { return };
        let shown = char_lit(character);
        let fix = self.whole_characters(text, &shown);
        self.report("C003", format!("a byte is never the character `{shown}`, which has {} bytes", c.len_utf8()), at, Some(fix));
    }

    /// How to turn the number `id` into the other number type or into a text, or a text of
    /// one character into its number.
    pub(crate) fn convert(&self, id: typed::ExprId, got: TyId, want: TyId) -> Option<String> {
        // The name of a number stays in the fix, and `to_float(LIMIT)` is right for it.
        let kind = Some(self.meant(id)).filter(|k| matches!(**k, ExprKind::Text(_))).unwrap_or(Cow::Borrowed(&self.ast.exprs[id as usize].kind));
        if let Some(fix) = self.convert_limited(id, got, want) {
            return Some(fix);
        }
        match (got, want, &*kind) {
            // `to_int(2.5)` and `'a'` would compile, but nobody asked for an `Int`: only an
            // earlier value has this type.
            (FLOAT | TEXT, INT, _) if self.typed_by.is_some() => {
                let by = self.typed_by.flatten().filter(|_| got == FLOAT)?;
                let number = |e: typed::ExprId| matches!(self.ast.exprs[e as usize].kind, ExprKind::Int(_));
                let is_literal = match self.ast.exprs[by as usize].kind {
                    ExprKind::Unary { op: UnOp::Neg, operand } => number(operand),
                    _ => number(by),
                };
                let text = self.source(by);
                is_literal.then(|| format!("write `{text}.0` instead of the earlier `{text}`"))
            }
            // The function must change a place of the right type.
            (_, _, ExprKind::Edit(_)) => None,
            (TEXT, INT, ExprKind::Text(t)) => one_char(t).map(|c| format!("write `{}`", char_lit(c as u32))),
            (INT, TEXT, ExprKind::Char(n)) => char::from_u32(*n).map(|c| format!("write `{}`", text_lit(&c.to_string()))),
            // `to_text` would give the text of the number.
            (INT, TEXT, _) if self.is_named_character(id) => {
                let c = self.source(id);
                Some(format!("`{c}` is the number of a character. For its text, write `var text = \"\"; push(edit text, {c});` and use `text`"))
            }
            // `push` would take a part of a character for a whole one.
            (INT, TEXT, _) if self.byte_of(id).is_some() => {
                Some(format!("`{}` is a byte. For the text of a character, count the bytes in `at` and copy the part `[at..next]`", self.source(id)))
            }
            (INT, FLOAT, ExprKind::Int(n)) => Some(format!("write `{n}.0`")),
            (INT, FLOAT, _) => Some(format!("write `to_float({})`", self.label(id))),
            // Below 2^53 each whole Float is exactly that Int.
            (FLOAT, INT, ExprKind::Float(f)) if f.fract() == 0.0 && *f < 9e15 => Some(format!("write `{f}`")),
            (FLOAT, INT, ExprKind::Float(f)) => Some(format!("write `to_int({})`", float_text(*f))),
            (FLOAT, INT, _) => Some(format!("write `to_int({})`", self.label(id))),
            (INT | FLOAT | BOOL, TEXT, _) => Some(format!("write `to_text({})`", self.source(id))),
            _ if self.inside_option(want) == Some(got) => Some(self.wrapped(id, got, false)),
            _ if self.inside_option(got) == Some(want) => Some(self.unwrapped(id, want)),
            (_, BOOL, _) if self.inside_option(got).is_some() => Some(match self.type_param_in(got) {
                Some(_) => format!("write `{}`", self.none_or_not(id, false)),
                None => format!("write `{} != Option.None`", self.source(id)),
            }),
            _ => self.between_array_and_list(id, got, want, false),
        }
    }

    /// How to turn an array into a list, or a list literal into an array. `looks` is for a
    /// position that only looks: there a part of the array is enough, and nothing is copied.
    fn between_array_and_list(&self, id: typed::ExprId, got: TyId, want: TyId, looks: bool) -> Option<String> {
        // The code in the fix replaces the whole argument, and only looks or copies.
        let id = if let ExprKind::Edit(x) = self.ast.exprs[id as usize].kind { x } else { id };
        let kind = &self.ast.exprs[id as usize].kind;
        if let (ExprKind::List { items, .. }, Some(Ty::Array { elem, len })) = (kind, self.p.types.get(want as usize)) {
            let items: Vec<String> = items.iter().map(|i| self.source(*i)).collect();
            let is_same = self.p.list_elem(got) == Some(*elem) && items.len() == *len as usize;
            return is_same.then(|| format!("write `[{}]`", items.join(", ")));
        }
        if let (ExprKind::ListRepeat { value, count, .. }, Some(Ty::Array { elem, len })) = (kind, self.p.types.get(want as usize)) {
            let is_same = self.p.list_elem(got) == Some(*elem) && matches!(*self.meant(*count), ExprKind::Int(n) if n == *len as u64);
            return is_same.then(|| format!("write `[{}; {len}]`", self.source(*value)));
        }
        let elem = self.p.list_elem(want)?;
        if self.p.list_elem(elem).is_some() && matches!(kind, ExprKind::Array(_)) {
            return self.lists_in_lists(id, want).map(|text| format!("write `{text}`"));
        }
        let Some(Ty::Array { elem: inside, .. }) = self.p.types.get(got as usize) else { return None };
        if *inside != elem {
            return None;
        }
        let source = self.source(id);
        let part = |all: String| if looks { all } else { format!("copy({all})") };
        Some(match kind {
            ExprKind::Array(_) | ExprKind::Repeat { .. } => format!("write `list {source}`"),
            _ => match self.all_of(id) {
                Some(all) => format!("write `{}`", part(all)),
                None => {
                    let name = self.new_name("items");
                    self.stays(id, true).unwrap_or_else(|| format!("write `let {name} = {source};` before it, and `{}` here", part(format!("{name}[0..len({name})]"))))
                }
            },
        })
    }

    /// The literal `id` of an array or a list with `list` before each `[` that must be a list
    /// in the type `want`. `None` for any other expression.
    fn lists_in_lists(&self, id: typed::ExprId, want: TyId) -> Option<String> {
        let elem = self.p.list_elem(want)?;
        let kind = &self.ast.exprs[id as usize].kind;
        if matches!(kind, ExprKind::Repeat { .. }) && self.p.list_elem(elem).is_none() {
            return Some(format!("list {}", self.source(id)));
        }
        let (ExprKind::Array(items) | ExprKind::List { elem: None, items }) = kind else { return None };
        let items: Vec<String> = items.iter().map(|i| self.lists_in_lists(*i, elem).unwrap_or_else(|| self.source(*i))).collect();
        Some(format!("list [{}]", items.join(", ")))
    }

    /// How to put the value `id` into an `Option`. `is_operand` is for a place where a
    /// literal can need parentheses, and where a value is only looked at.
    fn wrapped(&self, id: typed::ExprId, ty: TyId, is_operand: bool) -> String {
        let x = self.source(id);
        let (open, close) = if is_operand { ("(", ")") } else { ("", "") };
        let write = |value: String| format!("write `{open}Option.Some {{ value: {value} }}{close}`");
        let kind = &self.ast.exprs[id as usize].kind;
        if !self.p.is_owned(ty) || !(place_name(self.ast, id) || matches!(kind, ExprKind::Part { .. })) {
            return write(x);
        }
        match kind {
            ExprKind::Name(n) if !is_operand && self.part == Part::Body && self.lookup(n).is_some_and(|l| self.locals[l as usize].hold == Hold::Own) => {
                write(format!("take {x}")) + &format!(", or `copy({x})` there to keep `{x}`")
            }
            _ => write(format!("copy({x})")),
        }
    }

    /// How to get the value out of the `Option` `id`. Only the writer knows what a missing
    /// value means, so its case stays open.
    pub(crate) fn unwrapped(&self, mut id: typed::ExprId, inner: TyId) -> String {
        // In `find(x)?` the `?` was meant for the `Option`, unless `find` can fail.
        if let ExprKind::Try(call) = self.ast.exprs[id as usize].kind {
            let ExprKind::Call { callee, .. } = &self.ast.exprs[call as usize].kind else { return self.unwrapped(call, inner) };
            if matches!(self.sym(&callee.name), Some(Sym::Func(f)) if self.p.funcs[f as usize].errors.is_empty()) {
                id = call;
            }
        }
        if let ExprKind::StructLit { path, fields, .. } = &self.ast.exprs[id as usize].kind {
            if let ([_, _], [field]) = (&path[..], &fields[..]) {
                let value = self.source(field.value);
                let is_sum = matches!(self.ast.exprs[field.value as usize].kind, ExprKind::Binary { .. });
                let (open, close) = if is_sum && self.is_operand(self.span(id)) { ("(", ")") } else { ("", "") };
                let declare = self.declared_by(id).map_or(String::new(), |what| format!(", or declare the {what} as `Option<{}>`", self.p.type_name(inner)));
                return format!("write `{open}{value}{close}`{declare}");
            }
        }
        if !self.p.is_owned(inner) {
            return format!("write `{}`", self.value_or(&self.source(id)));
        }
        let name = self.name_for("value");
        let value = if place_name(self.ast, id) || self.part != Part::Body {
            format!("copy({name})")
        } else {
            format!("take {name}")
        };
        format!("write `match {} {{ Option.Some {{ {} }} => {value}, Option.None => .. }}`", self.source(id), bound("value", &name))
    }

    /// A `match` that takes the plain value out of the `Option` with this source.
    pub(crate) fn value_or(&self, option: &str) -> String {
        let name = self.name_for("value");
        format!("match {option} {{ Option.Some {{ {} }} => {name}, Option.None => .. }}", bound("value", &name))
    }

    /// What in a signature gives the position of the expression its type, also through the
    /// cases of a `match`. Only used for reports, like `is_let`.
    fn declared_by(&self, mut id: typed::ExprId) -> Option<&'static str> {
        let around = |id| self.ast.exprs.iter().position(|e| matches!(&e.kind, ExprKind::Match { arms, .. } if arms.iter().any(|a| a.value == id)));
        while let Some(outer) = around(id) {
            id = outer as typed::ExprId;
        }
        if self.ast.stmts.iter().any(|s| matches!(s.kind, StmtKind::Return(Some(value)) if value == id)) {
            return Some("result");
        }
        let is_argument = self.ast.exprs.iter().any(|e| {
            matches!(&e.kind, ExprKind::Call { callee, args } if args.contains(&id) && matches!(self.sym(&callee.name), Some(Sym::Func(_))))
        });
        is_argument.then_some("parameter")
    }

    /// Whether the `Option` `id` is `None`, or the opposite, without a comparison.
    fn none_or_not(&self, id: typed::ExprId, is_none: bool) -> String {
        format!("match {} {{ Option.None => {is_none}, _ => {} }}", self.source(id), !is_none)
    }

    /// `Option.None`, or a name for it in other languages, that no type can help.
    fn is_none(&self, id: typed::ExprId) -> bool {
        match &self.ast.exprs[id as usize].kind {
            ExprKind::Name(n) => NULLS.contains(&n.as_str()) && !self.is_local(n) && self.sym(n).is_none(),
            _ => self.source(id) == "Option.None",
        }
    }

    /// The fix for `null` in a position that wants `want`.
    pub(crate) fn none_for(&self, want: Option<TyId>) -> Option<String> {
        match want {
            None => Some(NONE_WITH_TYPE.replace("Int", self.example_type())),
            Some(UNIT) => None,
            Some(ty) if ty == UNKNOWN || self.inside_option(ty).is_some() => Some("write `Option.None`".to_string()),
            Some(ty) => Some(format!("{OR_OPTION}{}>` and write `Option.None`", self.p.type_name(ty))),
        }
    }

    /// Whether the expression at `at` is a side of an operator or a matched value, where a
    /// literal with braces can need parentheses. The tree does not show where they are.
    pub(crate) fn is_operand(&self, at: Span) -> bool {
        let is_it = |id: typed::ExprId| self.span(id) == at;
        self.ast.stmts.iter().any(|s| matches!(s.kind, StmtKind::Match { scrutinee, .. } if is_it(scrutinee)))
            || self.ast.exprs.iter().any(|e| match e.kind {
                ExprKind::Binary { lhs, rhs, .. } => is_it(lhs) || is_it(rhs),
                ExprKind::Unary { operand, .. } => is_it(operand),
                ExprKind::Match { scrutinee, .. } => is_it(scrutinee),
                _ => false,
            })
    }

    pub(crate) fn int(&mut self, negative: bool, magnitude: u64, at: Span) -> Option<i64> {
        if magnitude <= MAX_INT {
            return Some(if negative { -(magnitude as i64) } else { magnitude as i64 });
        }
        if negative && magnitude == MAX_INT + 1 {
            return Some(i64::MIN);
        }
        let sign = if negative { "-" } else { "" };
        self.report("C003", format!("`{sign}{magnitude}` does not fit an `Int`, which goes from {} to {}", i64::MIN, i64::MAX), at, None);
        None
    }

    /// Checks an expression. The result can have type `UNIT`; use `value` where
    /// a value is needed. `want` is the type that the position has: `None` if it takes any
    /// type, `Some(UNKNOWN)` if a mistake hides the type. It only helps `Option.None` and
    /// `Option.Some`, and the caller still compares the types.
    fn expr(&mut self, id: typed::ExprId, want: Option<TyId>) -> typed::ExprId {
        // Only these pass the type that they must have to a value inside. The parameters of
        // a call, for example, have declared types.
        let passes = matches!(self.ast.exprs[id as usize].kind, ExprKind::List { .. } | ExprKind::Map { .. } | ExprKind::Array(_) | ExprKind::Repeat { .. } | ExprKind::ListRepeat { .. } | ExprKind::StructLit { .. } | ExprKind::Match { .. });
        let by = self.typed_by.filter(|_| passes);
        self.with_type_by(by, |c| c.expr_inside(id, want))
    }

    /// Runs `check` with another `typed_by`.
    pub(crate) fn with_type_by<R>(&mut self, by: Option<Option<typed::ExprId>>, check: impl FnOnce(&mut Self) -> R) -> R {
        let before = std::mem::replace(&mut self.typed_by, by);
        let result = check(self);
        self.typed_by = before;
        result
    }

    fn expr_inside(&mut self, id: typed::ExprId, want: Option<TyId>) -> typed::ExprId {
        let ast = self.ast;
        let at = self.span(id);
        match &ast.exprs[id as usize].kind {
            ExprKind::Int(n) => match self.int(false, *n, at) {
                Some(n) => self.add(TExprKind::Int(n), INT, at),
                None => self.hole(INT, at, vec![]),
            },
            ExprKind::Float(f) => self.add(TExprKind::Float(*f), FLOAT, at),
            ExprKind::Bool(b) => self.add(TExprKind::Bool(*b), BOOL, at),
            ExprKind::Text(t) => self.add(TExprKind::Text(t.clone()), TEXT, at),
            ExprKind::Name(n) => self.name(n, at, want),
            ExprKind::Char(n) => self.add(TExprKind::Int(*n as i64), INT, at),
            ExprKind::Take(x) => {
                let (e, ty) = self.value(*x, None);
                if self.p.is_owned(ty) && self.p.const_at(self.span(*x)).is_some() {
                    let name = self.source(*x);
                    self.report("C021", format!("`{name}` is a constant, so each use makes a new value"), at, Some(format!("write `{name}`")));
                    return self.hole(ty, at, vec![e]);
                }
                if self.p.is_owned(ty) && matches!(self.part, Part::Requires | Part::Ensures) {
                    self.report("C012", "a contract cannot change a value".to_string(), at, Some(format!("write `copy({})`", self.source(*x))));
                    return self.hole(ty, at, vec![e]);
                }
                if self.is_plain_copy(ty) { e } else { self.add(TExprKind::Take(e), ty, at) }
            }
            // When nobody knows the parameter, the part is perhaps right.
            ExprKind::Edit(x) => self.edit(*x, at, want, if want == Some(UNKNOWN) { Change::Run } else { Change::Edit }),
            // `foreign_output` reports it and never asks for its value.
            ExprKind::Named { .. } => self.hole(UNKNOWN, at, vec![]),
            ExprKind::List { elem, items } => {
                // The written type decides, so each element is compared with it.
                let written = elem.map(|t| self.resolve(t));
                if written.is_some() {
                    self.typed_by = None;
                }
                let (inside, found, by) = self.elements(items, written.or(self.want_of_elements(want)));
                let elem = match written.unwrap_or(found) {
                    UNKNOWN if items.is_empty() && written.is_none() => match self.want_of_elements(want) {
                        None => {
                            let fix = format!("write `list<{}> []` with the right type", self.example_type());
                            self.report("C019", "the element type of this list is not known".to_string(), at, Some(fix));
                            UNKNOWN
                        }
                        Some(elem) => elem,
                    },
                    elem => elem,
                };
                // One report for all elements, because arrays of two lengths would give one
                // about their lengths.
                let is_array = |i: &typed::ExprId| matches!(ast.exprs[*i as usize].kind, ExprKind::Array(_));
                if let (Some(list), None, true) = (self.want_of_elements(want).filter(|w| self.p.list_elem(*w).is_some()), written, items.iter().any(is_array)) {
                    let fix = self.lists_in_lists(id, want.expect("the elements want a list")).map(|text| format!("write `{text}`"));
                    self.report("C003", format!("each element must be a `{}`, not an array", self.p.type_name(list)), at, fix);
                    return self.hole(UNKNOWN, at, inside);
                }
                let by = by.filter(|_| written.is_none());
                self.with_type_by(by, |c| c.expect_elements(items, &inside, elem));
                if elem == UNKNOWN {
                    return self.hole(UNKNOWN, at, inside);
                }
                let ty = self.list_of(elem);
                match self.sized(ty, at) {
                    UNKNOWN => self.hole(UNKNOWN, at, inside),
                    ty => self.add(TExprKind::List(inside), ty, at),
                }
            }
            ExprKind::Map { types, entries } => self.map_literal(*types, entries, at, want),
            ExprKind::Part { base, from, to } => {
                let (b, ty) = self.value(*base, None);
                // A part of an array is a list too: its length is known only when it runs.
                let part = match self.p.types.get(ty as usize) {
                    Some(Ty::Text | Ty::List { .. }) => ty,
                    Some(Ty::Array { elem: UNKNOWN, .. }) | None => UNKNOWN,
                    Some(Ty::Array { elem, .. }) => self.list_of(*elem),
                    Some(_) => {
                        self.no_parts(*base, ty);
                        UNKNOWN
                    }
                };
                let [from, to] = [from, to].map(|end| self.wanted(*end, INT));
                if part == UNKNOWN {
                    return self.hole(UNKNOWN, at, vec![b, from, to]);
                }
                self.add(TExprKind::Part { base: b, from, to }, part, at)
            }
            // The parser puts it only before a `.`, and `Field` handles it there.
            ExprKind::TypedName { name, .. } => self.name(&name.name, at, want),
            ExprKind::Array(items) => {
                let (inside, elem, by) = self.elements(items, self.want_of_elements(want));
                self.with_type_by(by, |c| c.expect_elements(items, &inside, elem));
                let ty = self.array(elem, items.len() as u64, at);
                let ty = self.sized(ty, at);
                self.add(TExprKind::Array(inside), ty, at)
            }
            ExprKind::Repeat { elem, len } => {
                let (e, t) = self.value(*elem, self.want_of_elements(want));
                if self.p.is_owned(t) {
                    self.report("C003", "an owned value cannot be repeated".to_string(), at, Some("write each element".to_string()));
                    return self.hole(UNKNOWN, at, vec![e]);
                }
                let Some(len) = self.length(len) else { return self.hole(UNKNOWN, at, vec![e]) };
                let ty = self.array(t, len, at);
                match self.sized(ty, at) {
                    UNKNOWN => self.hole(UNKNOWN, at, vec![e]),
                    ty => self.add(TExprKind::Repeat { elem: e, len: len as u32 }, ty, at),
                }
            }
            ExprKind::ListRepeat { elem, value, count } => {
                let written = elem.map(|t| self.resolve(t));
                if written.is_some() {
                    self.typed_by = None;
                }
                let (v, found) = self.value(*value, written.or(self.want_of_elements(want)));
                if let Some(elem) = written {
                    self.expect_kept(*value, v, found, elem);
                }
                let n = self.with_type_by(None, |c| c.wanted(*count, INT));
                let elem = written.unwrap_or(found);
                if elem == UNKNOWN {
                    return self.hole(UNKNOWN, at, vec![v, n]);
                }
                if self.p.is_owned(elem) {
                    let fix = self.repeated_in_a_loop(id, [*value, *count], v, elem);
                    self.report("C003", "an owned value cannot be repeated".to_string(), at, Some(fix));
                    return self.hole(UNKNOWN, at, vec![v, n]);
                }
                let ty = self.list_of(elem);
                match self.sized(ty, at) {
                    UNKNOWN => self.hole(UNKNOWN, at, vec![v, n]),
                    ty => self.add(TExprKind::ListRepeat { elem: v, count: n }, ty, at),
                }
            }
            ExprKind::StructLit { path, args, fields } => self.struct_lit(path, args, fields, at, want),
            ExprKind::Unary { op, operand } => self.unary(*op, *operand, at),
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, *lhs, *rhs, at),
            ExprKind::Field { base, name } => {
                if let ExprKind::TypedName { name: ty, args } = &ast.exprs[*base as usize].kind {
                    return self.variant_value(&VariantPath { ty: ty.clone(), variant: name.clone(), span: at }, args, None, want);
                }
                if let ExprKind::Name(n) = &ast.exprs[*base as usize].kind {
                    let ty = Ident { name: n.clone(), span: self.span(*base) };
                    // An unknown name with a capital is meant as a type.
                    let is_enum = |s| matches!(s, Sym::Enum(_) | Sym::Generic(_)) && !self.is_struct(s);
                    let is_type = self.type_sym(n).is_some_and(is_enum) || (self.taken(n).is_none() && own_part(n).starts_with(|c: char| c.is_ascii_uppercase()));
                    if !self.is_local(n) && is_type {
                        return self.variant_value(&VariantPath { ty, variant: name.clone(), span: at }, &[], None, want);
                    }
                }
                let (b, t) = self.value(*base, None);
                match self.field(*base, t, name) {
                    Some((field, ty)) => self.add(TExprKind::Field { base: b, field }, ty, at),
                    None => self.hole(UNKNOWN, at, vec![b]),
                }
            }
            ExprKind::Index { base, index } => {
                let (b, t) = self.value(*base, None);
                if let Some((key, value)) = self.p.map_parts(t) {
                    let key = self.wanted(*index, key);
                    return self.add(TExprKind::Key { base: b, key }, value, at);
                }
                let i = self.wanted(*index, INT);
                let for_text = (t == TEXT).then(|| {
                    let (x, n) = (self.source(*base), self.source(*index));
                    // The part has the index twice, and it would change the variable twice.
                    if changes(&self.p, i, false).is_empty() {
                        format!("write `byte_at({x}, {n})` for a byte, or `{x}[{n}..{n} + 1]` for a part")
                    } else {
                        format!("write `byte_at({x}, {n})`")
                    }
                });
                match self.element(*base, t, for_text) {
                    Some(ty) => self.add(TExprKind::Index { base: b, index: i }, ty, at),
                    None => self.hole(UNKNOWN, at, vec![b, i]),
                }
            }
            ExprKind::Call { callee, args } => self.call(callee, args, at, want),
            ExprKind::Try(call) => {
                let c = self.expr(*call, None);
                if !self.can_handle(*call, c, "?", at) {
                    return self.hole(self.ty(c), at, vec![c]);
                }
                if self.part == Part::Example {
                    self.report("C012", "an example has no caller that `?` can pass the error to".to_string(), at, Some("remove the `?`; an error already breaks the example".to_string()));
                    return self.hole(self.ty(c), at, vec![c]);
                }
                self.add(TExprKind::Try { call: c, frees: vec![] }, self.ty(c), at)
            }
            ExprKind::Fail(_) => unreachable!("only a case has it, and `arms` checks that one"),
            ExprKind::Catch { call, arms } => {
                let c = self.expr(*call, None);
                let ok = self.can_handle(*call, c, "catch", at);
                let ty = self.ty(c);
                // The types of the arms do not matter when the `catch` must go.
                let must = if ok { ty } else { UNKNOWN };
                let (arms, _) = self.arms(arms, None, Hold::Own, Some(must), Some(must));
                if !ok {
                    let inside = std::iter::once(c).chain(arms.iter().map(|a| a.value)).collect();
                    return self.hole(ty, at, inside);
                }
                self.add(TExprKind::Catch { call: c, arms, frees: vec![] }, ty, at)
            }
            ExprKind::Match { scrutinee, arms } => {
                let (s, t) = self.scrutinee(*scrutinee);
                self.byte_and_cases(*scrutinee, arms.iter().map(|a| &a.pat));
                if arms.is_empty() {
                    // Without a case there is no type for the value.
                    self.report("C004", "a `match` that gives a value needs at least one case".to_string(), at, None);
                    return self.hole(UNKNOWN, at, vec![s]);
                }
                if self.part == Part::Body && arms.iter().all(|a| matches!(self.ast.exprs[a.value as usize].kind, ExprKind::Fail(_))) {
                    let fix = "write the `match` as a statement, with a block for each case";
                    self.report("C003", "each case of this `match` fails, so it gives no value".to_string(), at, Some(fix.to_string()));
                }
                let (arms, ty) = self.arms(arms, Some(t), self.hold_of_names(s), None, want);
                self.add(TExprKind::Match { scrutinee: s, arms }, ty, at)
            }
        }
    }

    /// `map [k: v]`. The keys and the values find their types as the elements of two lists do.
    fn map_literal(&mut self, written: Option<(TypeId, TypeId)>, entries: &[typed::ExprId], at: Span, want: Option<TyId>) -> typed::ExprId {
        let keys: Vec<typed::ExprId> = entries.iter().step_by(2).copied().collect();
        let values: Vec<typed::ExprId> = entries.iter().skip(1).step_by(2).copied().collect();
        let (mut key, mut value) = match (written, want) {
            (Some((key, value)), _) => {
                self.typed_by = None;
                let key_at = self.ast.types[key as usize].span;
                let (key, value) = (self.resolve(key), self.resolve(value));
                let fits = key != UNKNOWN && self.check_key(key, key_at);
                (Some(if fits { key } else { UNKNOWN }), Some(value))
            }
            (None, None) => (None, None),
            (None, Some(UNKNOWN)) => (want, want),
            // Another type is the mistake, so the entries give their own types.
            (None, Some(want)) => self.p.map_parts(want).map_or((None, None), |(key, value)| (Some(key), Some(value))),
        };
        let typed_by = self.typed_by;
        let (inner_keys, found, by) = self.elements(&keys, key);
        if written.is_none() && !keys.is_empty() {
            key = Some(found);
        }
        self.with_type_by(by.filter(|_| written.is_none()), |c| c.expect_elements(&keys, &inner_keys, key.unwrap_or(UNKNOWN)));
        self.typed_by = typed_by;
        let (inner_values, found, by) = self.elements(&values, value);
        if written.is_none() && !values.is_empty() {
            value = Some(found);
        }
        self.with_type_by(by.filter(|_| written.is_none()), |c| c.expect_elements(&values, &inner_values, value.unwrap_or(UNKNOWN)));
        let inside: Vec<typed::ExprId> = inner_keys.iter().zip(&inner_values).flat_map(|(k, v)| [*k, *v]).collect();
        let (Some(key), Some(value)) = (key, value) else {
            let fix = format!("write `map<Text, {}> []` with the right types", self.example_type());
            self.report("C019", "the types of this map are not known".to_string(), at, Some(fix));
            return self.hole(UNKNOWN, at, inside);
        };
        self.no_equal_keys(&keys, &inner_keys);
        if key == UNKNOWN || value == UNKNOWN || written.is_none() && !self.check_key(key, keys.first().map_or(at, |k| self.span(*k))) {
            return self.hole(UNKNOWN, at, inside);
        }
        let ty = self.map_of(key, value);
        match self.sized(ty, at) {
            UNKNOWN => self.hole(UNKNOWN, at, inside),
            ty => self.add(TExprKind::Map(inside), ty, at),
        }
    }

    /// The fix for `id`, which is `list [x; n]` with an owned `x`. `value` is `x` in the tree.
    fn repeated_in_a_loop(&self, id: typed::ExprId, [x, n]: [typed::ExprId; 2], value: typed::ExprId, elem: TyId) -> String {
        // Each round makes the value again, so a change in it would come many times. A contract
        // has no place for a loop.
        let taken = if let ExprKind::Take(inner) = self.ast.exprs[x as usize].kind { Some(inner) } else { None };
        if self.part != Part::Body || taken.is_none() && !changes(&self.p, value, false).is_empty() {
            return "make each element on its own, and put it into the list with `push`".to_string();
        }
        if let Some(fix) = self.stays(id, true) {
            return fix;
        }
        let x = taken.unwrap_or(x);
        let source = self.source(x);
        let one = if place_name(self.ast, x) || matches!(self.ast.exprs[x as usize].kind, ExprKind::Part { .. }) { format!("copy({source})") } else { source };
        let (i, items) = (self.new_name("i"), self.new_name("items"));
        format!("write `var {items} = list<{}> [];` and `for {i} in 0..{} {{ push(edit {items}, {one}); }}` before it, and use `{items}`", self.p.type_name(elem), self.source(n))
    }

    /// The elements of a literal, the type of the first one that has a type, and `typed_by`
    /// for the comparison with it.
    fn elements(&mut self, items: &[typed::ExprId], mut wish: Option<TyId>) -> (Vec<typed::ExprId>, TyId, Option<Option<typed::ExprId>>) {
        let mut out = vec![];
        let mut elem = UNKNOWN;
        let mut by = self.typed_by;
        for item in items {
            let (e, ty) = self.value(*item, wish);
            out.push(e);
            if elem == UNKNOWN {
                elem = ty;
                // Another type than the wanted one: this element decided it.
                if wish != Some(ty) {
                    by = Some(Some(*item));
                }
            }
            // The first element that has a type gives it to the later ones.
            if matches!(wish, None | Some(UNKNOWN)) {
                wish = Some(ty);
                self.typed_by = by;
            }
        }
        (out, elem, by)
    }

    fn expect_elements(&mut self, items: &[typed::ExprId], inside: &[typed::ExprId], elem: TyId) {
        for (item, e) in items.iter().zip(inside) {
            self.expect_kept(*item, *e, self.value_ty(*e), elem);
        }
    }

    /// A type for an example in a fix: the type parameter of this function, because a value
    /// in a body with one usually needs it.
    pub(crate) fn example_type(&self) -> &'a str {
        self.type_params.first().map_or("Int", |(name, _)| *name)
    }

    /// The type of an expression that `value` has checked.
    pub(crate) fn value_ty(&self, e: typed::ExprId) -> TyId {
        Some(self.ty(e)).filter(|ty| *ty != UNIT).unwrap_or(UNKNOWN)
    }

    /// What the elements of an array or a list want, when the whole should have the type
    /// `want`.
    fn want_of_elements(&self, want: Option<TyId>) -> Option<TyId> {
        match self.p.types.get(want? as usize) {
            None => want,
            Some(Ty::Array { elem, .. } | Ty::List { elem }) => Some(*elem),
            // The whole is the mistake, so its elements give their own types.
            Some(_) => None,
        }
    }

    /// `edit x`. The parser allows it only as an argument, and `own.rs` checks that the
    /// parameter wants it.
    fn edit(&mut self, x: typed::ExprId, at: Span, want: Option<TyId>, change: Change) -> typed::ExprId {
        // A run takes a list, an array and a part, and all of them have the type of a list.
        let lent = |c: &mut Self, ty: TyId| match c.p.elem(ty).filter(|elem| change == Change::Run && *elem != UNKNOWN) {
            Some(elem) => c.list_of(elem),
            None => ty,
        };
        match self.part {
            Part::Requires | Part::Ensures => {
                let (e, ty) = self.value(x, want);
                self.report("C012", "a contract cannot change a value".to_string(), at, None);
                let ty = lent(self, ty);
                self.hole(ty, at, vec![e])
            }
            // An example has no variable, so each value gets a hidden one. Nothing can
            // name it, and the example never sees the change.
            Part::Example => {
                let (init, ty) = self.value(x, want);
                let local = self.locals.len() as LocalId;
                self.locals.push(Local { name: String::new(), span: at, ty, is_var: true, hold: Hold::Own });
                let ty = lent(self, ty);
                self.add(TExprKind::Edit { place: Place { local, steps: vec![], span: self.span(x) }, init: Some(init) }, ty, at)
            }
            Part::Body => {
                let mut inside = vec![];
                let Some((place, ty)) = self.place(x, change, &mut inside) else { return self.hole(UNKNOWN, at, inside) };
                // A list of a list has another type, and its length can change.
                let is_run = place.steps.is_empty() && self.locals[place.local as usize].hold == Hold::EditRun;
                if is_run && change != Change::Run && want.is_none_or(|want| want == UNKNOWN || want == ty) {
                    let name = self.source(x);
                    let declare = format!("declare `edit {name}: {}`", self.p.type_name(ty));
                    let fix = match change {
                        Change::List { function, param } => format!("{}, {declare}", self.keeps_length(function, param)),
                        _ => declare,
                    };
                    self.fixed_length(&name, self.span(x), fix);
                    return self.hole(UNKNOWN, at, inside);
                }
                if let Change::List { function, param } = change {
                    if let Some(message) = self.array_for_list(function, param, ty) {
                        // The way that reaches the array comes first, as for a part.
                        let part = self.all_of(x).unwrap_or_else(|| self.source(x));
                        let fix = format!("{}, store `copy({part})` in a `var` first, and pass that with `edit`", self.keeps_length(function, param));
                        self.report("C003", message, self.span(x), Some(fix));
                        return self.hole(UNKNOWN, at, inside);
                    }
                }
                let ty = lent(self, ty);
                self.add(TExprKind::Edit { place, init: None }, ty, at)
            }
        }
    }

    /// The argument `id` for a run, and its type. `want` as in `expr`.
    pub(crate) fn run_argument(&mut self, id: typed::ExprId, want: Option<TyId>) -> (typed::ExprId, TyId) {
        if let ExprKind::Edit(x) = self.ast.exprs[id as usize].kind {
            let e = self.edit(x, self.span(id), want, Change::Run);
            return (e, self.ty(e));
        }
        let (e, ty) = self.value(id, want);
        // The missing `edit` is the only mistake of an array here. `own.rs` reports it.
        if let Some(elem) = self.p.elem(ty).filter(|elem| *elem != UNKNOWN) {
            let ty = self.list_of(elem);
            self.p.exprs[e as usize].ty = ty;
            return (e, ty);
        }
        (e, ty)
    }

    /// The argument number `n` of a call of the declared function `f`, and its type. `want`
    /// as in `expr`: `None` also when nothing is known about the type of the parameter.
    pub(crate) fn argument(&mut self, f: u32, n: usize, id: typed::ExprId, want: Option<TyId>) -> (typed::ExprId, TyId) {
        let param = &self.p.funcs[f as usize].params[n];
        match (param.hold, &self.ast.exprs[id as usize].kind) {
            (Hold::EditRun, _) => self.run_argument(id, want),
            (Hold::Edit, ExprKind::Edit(x)) if self.p.list_elem(param.ty).is_some() => {
                let e = self.edit(*x, self.span(id), want, Change::List { function: f, param: n as u32 });
                (e, self.ty(e))
            }
            (Hold::Edit, ExprKind::Edit(_)) => self.as_is(id, want),
            (Hold::Look | Hold::Own, _) => self.looked(id, want),
            _ => self.value(id, want),
        }
    }

    /// `value` for an argument that the function does not change for the caller.
    pub(crate) fn looked(&mut self, id: typed::ExprId, want: Option<TyId>) -> (typed::ExprId, TyId) {
        match self.ast.exprs[id as usize].kind {
            ExprKind::Edit(x) if matches!(self.ast.exprs[x as usize].kind, ExprKind::Part { .. }) => {
                let e = self.edit(x, self.span(id), want, Change::Nothing);
                (e, self.ty(e))
            }
            _ => self.value(id, want),
        }
    }

    /// Arms that give a value. All have the type `must`, or the type of the first
    /// arm that has one. Returns that type. `want` as in `expr`.
    fn arms(&mut self, arms: &[ExprArm], subject: Option<TyId>, hold: Hold, must: Option<TyId>, mut want: Option<TyId>) -> (Vec<TExprArm>, TyId) {
        let mut ty = must.unwrap_or(UNKNOWN);
        let mut seen = Seen::default();
        let mut out = vec![];
        for a in arms {
            let mark = self.scope.len();
            let pat = self.pattern(&a.pat, subject, hold, &mut seen);
            if let ExprKind::Fail(error) = self.ast.exprs[a.value as usize].kind {
                let value = self.failing(error, self.span(a.value));
                self.scope.truncate(mark);
                out.push(TExprArm { pat, value, span: a.span, frees: vec![] });
                continue;
            }
            let value = self.expr(a.value, want);
            self.scope.truncate(mark);
            let got = self.fit(value, self.ty(value), want);
            if must.is_none() && ty == UNKNOWN {
                // With an `Option` too much or too few, this case is wrong and not the later ones.
                ty = want.filter(|w| self.inside_option(*w) == Some(got) || self.inside_option(got) == Some(*w)).unwrap_or(got);
                if want != Some(ty) {
                    self.typed_by = Some(Some(a.value));
                }
            }
            if matches!(want, None | Some(UNKNOWN)) {
                want = Some(ty);
            }
            self.expect_kept(a.value, value, got, ty);
            out.push(TExprArm { pat, value, span: a.span, frees: vec![] });
        }
        for a in &out {
            let e = &mut self.p.exprs[a.value as usize];
            if let TExprKind::Fail(_) = e.kind {
                e.ty = ty;
            }
        }
        (out, ty)
    }

    /// Whether `?` or `catch` can follow this expression. Whether the function
    /// can fail at all is for the rules, which know every function.
    fn can_handle(&mut self, id: typed::ExprId, checked: typed::ExprId, word: &str, at: Span) -> bool {
        match (&self.ast.exprs[id as usize].kind, &self.p.exprs[checked as usize].kind) {
            (ExprKind::Call { .. }, TExprKind::Call { .. }) => true,
            (ExprKind::Call { callee, .. }, TExprKind::Builtin { func, .. }) => {
                let is_from = *func == Builtin::From;
                let message = format!("`{}` cannot fail, so `{word}` has nothing to handle", callee.name);
                // In Rust, `?` takes the value out of an `Option` such as that of `pop`. A `catch` behind
                // `Month.from(n)` is for the numbers outside the limit, so it has the same answer.
                let inner = self.inside_option(self.ty(checked)).filter(|_| word == "?" || is_from);
                let fix = inner.map_or_else(|| format!("remove the `{word}`"), |inner| self.unwrapped(id, inner));
                self.report("C003", message, at, Some(fix));
                if is_from {
                    // The fix gives the value, so the `Option` is no second mistake for what is around it.
                    self.p.exprs[checked as usize].ty = UNKNOWN;
                }
                false
            }
            // A mistake that has its report.
            (_, TExprKind::Hole(_)) => false,
            _ => {
                if self.ty(checked) != UNKNOWN {
                    let fix = self.inside_option(self.ty(checked)).filter(|_| word == "?").map(|inner| self.unwrapped(id, inner)).or_else(|| self.no_error_of_limit(id, word));
                    self.report("C003", format!("`{word}` must directly follow a call"), at, fix);
                }
                false
            }
        }
    }

    fn name(&mut self, n: &str, at: Span, want: Option<TyId>) -> typed::ExprId {
        let local = self.lookup(n);
        // Only parameters and names from inside the `old(..)` have a value before the body.
        let params = self.p.funcs[self.func].params.len();
        let is_later = self.old.is_some_and(|first| local.map_or(n == "result", |l| l as usize >= params && l < first));
        if is_later {
            let of = if local.is_some() { " of a pattern around it" } else { "" };
            self.report("C002", format!("`old(..)` is calculated before the body, so it cannot use `{n}`{of}"), at, Some("use only parameters inside `old(..)`".to_string()));
            return self.hole(UNKNOWN, at, vec![]);
        }
        if let Some(l) = local {
            return self.add(TExprKind::Local(l), self.locals[l as usize].ty, at);
        }
        let func = &self.p.funcs[self.func];
        if n == "result" && self.part == Part::Ensures {
            let (ret, name) = (func.ret, func.name.clone());
            if ret == UNIT {
                self.report("C003", format!("`{name}` has no result type, so there is no `result`"), at, None);
            } else if ret != UNKNOWN {
                return self.add(TExprKind::Result, ret, at);
            }
            return self.hole(UNKNOWN, at, vec![]);
        }
        let key = format!("value {} {n}", self.func);
        if n == "result" {
            self.unknown(key, "`result` is only known in `ensures`".to_string(), at, None);
        } else if self.part == Part::Example && func.params.iter().any(|p| p.name == n) {
            let message = format!("an `example` cannot read the parameter `{n}`");
            self.unknown(format!("{key} example"), message, at, Some("write a value, because an example chooses its own inputs".to_string()));
        } else if self.is_type_param(n) {
            self.report("C003", format!("`{n}` is a type, not a value"), at, None);
        } else if TYPE_NAMES.contains(&n) {
            let fix = (n == "Option").then(|| OPTION_FORMS.to_string());
            self.report("C003", format!("`{n}` is a type, not a value"), at, fix);
        } else if FUNC_NAMES.contains(&n) {
            self.report("C003", format!("`{n}` is a function, not a value"), at, Some(format!("call it: `{n}(..)`")));
        } else {
            match self.sym(n) {
                Some(Sym::Const(i)) => {
                    if let Some(Const { value, .. }) = self.consts[i as usize].clone() {
                        let ty = type_of(&value);
                        return self.add(value, ty, at);
                    }
                }
                Some(Sym::Func(_)) => self.report("C003", format!("`{n}` is a function, not a value"), at, Some(format!("call it: `{n}(..)`"))),
                Some(sym) => self.report("C003", format!("`{n}` is a type, not a value"), at, self.form_of(n, sym)),
                None if self.is_name_of_files(n, "name", at) => {}
                // Each position can need another fix.
                None if NULLS.contains(&n) => {
                    let fix = self.none_for(want);
                    self.report("C002", format!("unknown name `{n}`"), at, fix);
                }
                None => {
                    let behind = self.ast.text.get(at.end as usize..).unwrap_or("");
                    let fix = self.of_argv(n, behind);
                    let fix = fix.or_else(|| similar(n, self.scope.iter().map(|l| self.locals[*l as usize].name.as_str()).chain(self.p.consts.iter().filter(|c| self.is_own(c.span)).map(|c| c.name.as_str()))));
                    let fix = fix.or_else(|| Self::of_main(n).map(str::to_string));
                    let fix = if n == "old" && self.part == Part::Ensures { Some(USE_OLD.to_string()) } else { fix };
                    self.unknown(key, format!("unknown name `{n}`"), at, fix);
                }
            }
        }
        self.hole(UNKNOWN, at, vec![])
    }

    fn is_struct(&self, sym: Sym) -> bool {
        match sym {
            Sym::Struct(_) => true,
            Sym::Generic(g) => self.generics[g as usize].is_struct,
            Sym::Func(_) | Sym::Enum(_) | Sym::Const(_) | Sym::Limit(_) => false,
        }
    }

    /// How to write a value of the declared type `name`.
    pub(crate) fn form_of(&self, name: &str, sym: Sym) -> Option<String> {
        let first = match sym {
            Sym::Struct(i) => return Some(format!("write `{name} {}`", braces(&self.p.structs[i as usize].fields))),
            Sym::Generic(g) => self.generics[g as usize].variants.first()?,
            Sym::Enum(i) => self.p.enums[i as usize].variants.first()?,
            Sym::Limit(_) => return Some(format!("write `{name}(..)` with the number")),
            Sym::Func(_) | Sym::Const(_) => return None,
        };
        Some(if self.is_struct(sym) { format!("write `{name} {}`", braces(&first.fields)) } else { format!("name a variant, for example `{name}.{}`", first.name) })
    }

    /// Number and type of the field `name` of the value `base`.
    fn field(&mut self, base: typed::ExprId, ty: TyId, name: &Ident) -> Option<(u32, TyId)> {
        if ty == UNKNOWN {
            return None;
        }
        let type_name = self.p.type_name(ty);
        let fix = match self.p.types[ty as usize] {
            Ty::Struct(i) => {
                let fields = self.p.structs[i as usize].fields.clone();
                if let Some(f) = fields.iter().position(|f| f.name == name.name) {
                    return Some((f as u32, fields[f].ty));
                }
                self.unknown_field(&type_name, &fields, name, None);
                return None;
            }
            Ty::Array { .. } | Ty::List { .. } | Ty::Map { .. } | Ty::Text if matches!(name.name.as_str(), "len" | "length" | "size") => Some(format!("write `len({})`", self.label(base))),
            Ty::Enum(_) if name.name == "value" && self.inside_option(ty).is_some() => self.inside_option(ty).map(|inner| self.unwrapped(base, inner)),
            Ty::Enum(_) | Ty::Error(_) => Some("read the fields of a variant with `match`".to_string()),
            _ => None,
        };
        self.report("C003", format!("`{type_name}` has no fields"), name.span, fix);
        None
    }

    /// The type of the elements of `base`. `for_text` is the fix for an index on a text.
    fn element(&mut self, base: typed::ExprId, ty: TyId, for_text: Option<String>) -> Option<TyId> {
        if ty == UNKNOWN {
            return None;
        }
        if let Ty::Array { elem, .. } | Ty::List { elem } = self.p.types[ty as usize] {
            return Some(elem);
        }
        let fix = for_text.filter(|_| ty == TEXT);
        self.report("C003", format!("only an array or a list has elements, found `{}`", self.p.type_name(ty)), self.span(base), fix);
        None
    }

    // ------------------------------------------------------------ literals with fields

    fn struct_lit(&mut self, path: &[Ident], types: &[TypeId], inits: &[FieldInit], at: Span, want: Option<TyId>) -> typed::ExprId {
        let name = &path[0];
        if let [ty, variant] = path {
            let span = Span { start: ty.span.start, end: variant.span.end };
            return self.variant_value(&VariantPath { ty: ty.clone(), variant: variant.clone(), span }, types, Some((inits, at)), want);
        }
        let sym = self.type_sym(&name.name);
        match sym {
            Some(Sym::Generic(g)) if self.generics[g as usize].is_struct => return self.generic_value(g, 0, &name.name, name.span, types, inits, at, want),
            Some(Sym::Struct(i)) => {
                self.needless_types(name, types, name.span);
                return self.literal(self.p.structs[i as usize].ty, 0, &name.name, inits, at);
            }
            _ => {}
        }
        for t in types {
            self.resolve(*t);
        }
        if self.is_type_param(&name.name) {
            let message = format!("`{}` can be any type, so no literal makes a value of it", name.name);
            self.report("C003", message, name.span, Some("take the value as a parameter".to_string()));
        } else if let Some(sym @ (Sym::Enum(_) | Sym::Generic(_) | Sym::Limit(_))) = sym.filter(|_| name.name != "Option") {
            self.report("C003", format!("`{}` is not a struct", name.name), name.span, self.form_of(&name.name, sym));
        } else if self.taken(&name.name).is_some() || self.is_local(&name.name) {
            let fix = (name.name == "Option").then(|| OPTION_FORMS.to_string());
            self.report("C003", format!("`{}` is not a struct", name.name), name.span, fix);
        } else {
            self.unknown_type(&name.name, name.span);
        }
        let inside = self.values_of_mistake(inits.iter().map(|f| f.value));
        self.hole(UNKNOWN, at, inside)
    }

    /// C003 for the types between `<` and `>` of a type that has no parameters.
    fn needless_types(&mut self, name: &Ident, types: &[TypeId], at: Span) {
        for t in types {
            self.resolve(*t);
        }
        if let (Some(first), Some(last)) = (types.first(), types.last()) {
            let written = Span { start: self.ast.types[*first as usize].span.start, end: self.ast.types[*last as usize].span.end };
            let fix = format!("remove `<{}>`", self.source_of(written));
            self.report("C003", format!("`{}` takes no types", name.name), at, Some(fix));
        }
    }

    /// `E.V`, or `E.V { .. }` when `lit` holds the fields and the whole span. `types` are
    /// those of `Option<Int>.None`, and `want` as in `expr`.
    fn variant_value(&mut self, path: &VariantPath, types: &[TypeId], lit: Option<(&[FieldInit], Span)>, want: Option<TyId>) -> typed::ExprId {
        let (inits, at) = lit.unwrap_or((&[], path.span));
        let name = format!("{}.{}", path.ty.name, path.variant.name);
        let found = self.variant(path);
        if let Some((Sym::Generic(g), variant)) = found {
            let value = self.generic_value(g, variant, &name, path.span, types, inits, at, want);
            // Without its type the value has a report already, whose fix has no braces.
            let has_braces = lit.is_some() && inits.is_empty() && self.generics[g as usize].variants[variant as usize].fields.is_empty();
            if has_braces && self.value_ty(value) != UNKNOWN {
                self.needless_braces(&name, at);
            }
            return value;
        }
        // The type is certain also when only the variant is wrong.
        let ty = match self.sym(&path.ty.name) {
            Some(Sym::Enum(e)) => self.p.enums[e as usize].ty,
            _ => UNKNOWN,
        };
        for t in types {
            self.resolve(*t);
        }
        if ty != UNKNOWN && !types.is_empty() {
            self.no_types(&path.ty.name, at, &name);
        }
        let Some((_, variant)) = found else {
            let inside = self.values_of_mistake(inits.iter().map(|f| f.value));
            return self.hole(ty, at, inside);
        };
        if lit.is_some() && inits.is_empty() && self.fields_of(Decl::Type(ty))[variant as usize].is_empty() {
            self.needless_braces(&name, at);
        }
        self.literal(ty, variant, &name, inits, at)
    }

    fn needless_braces(&mut self, name: &str, at: Span) {
        let fix = format!("write `{}`", self.name_before_brace(at));
        self.report("C001", format!("`{name}` has no fields, so it has no braces"), at, Some(fix));
    }

    /// The name of the literal at `at` as written, so with the types of `Pair<Int, Bool>`.
    fn name_before_brace(&self, at: Span) -> String {
        let mut text = self.source_of(at);
        text.truncate(text.find('{').unwrap_or(text.len()));
        text.trim_end().to_string()
    }

    /// A value of the struct or enum `ty`, whose fields must be those of the variant.
    pub(crate) fn literal(&mut self, ty: TyId, variant: u32, name: &str, inits: &[FieldInit], at: Span) -> typed::ExprId {
        let fields = self.fields_of(Decl::Type(ty))[variant as usize].to_vec();
        // Without type parameters, the declaration gives the types of the fields.
        let by = self.typed_by.filter(|_| self.p.copy_of(ty).is_some());
        match self.with_type_by(by, |c| c.field_values(name, &fields, inits, at, None)) {
            Ok(fields) => self.made(ty, variant, fields, at),
            Err(inside) => self.hole(ty, at, inside),
        }
    }

    /// The node for a value of the struct or enum `ty`.
    pub(crate) fn made(&mut self, ty: TyId, variant: u32, fields: Vec<FieldValue>, at: Span) -> typed::ExprId {
        let kind = match self.p.types[ty as usize] {
            Ty::Struct(id) => TExprKind::Struct { id, fields },
            Ty::Enum(id) | Ty::Error(id) => TExprKind::Variant { id, variant, fields },
            _ => unreachable!("only structs, enums and errors have fields"),
        };
        self.add(kind, ty, at)
    }

    /// The fields of a literal. `Err` holds all the values, when the fields are
    /// not exactly those of the type. With `infer`, the types in `defs` can have parameters:
    /// it holds what is known about them, and the type that the position of the literal
    /// wants.
    pub(crate) fn field_values(&mut self, owner: &str, defs: &[FieldDef], inits: &[FieldInit], at: Span, mut infer: Option<(&mut Vec<Option<TyId>>, Option<TyId>)>) -> Result<Vec<FieldValue>, Vec<typed::ExprId>> {
        let mut out: Vec<FieldValue> = vec![];
        // The untyped values of `out`.
        let mut deciders: Vec<typed::ExprId> = vec![];
        let mut all = vec![];
        let mut wrong_name = false;
        for init in inits {
            let field = defs.iter().position(|f| f.name == init.name.name);
            let def = field.map_or(UNKNOWN, |i| defs[i].ty);
            // `None` if a parameter in it is not known yet.
            let known = match &infer {
                Some((known, _)) => self.substitute(def, known, init.span),
                None => Some(def),
            };
            // A value with a mistake could fix the type of a later `list []` too.
            let is_hidden = |want: &Option<TyId>| *want == Some(UNKNOWN) || all.iter().any(|e| self.value_ty(*e) == UNKNOWN);
            let hidden = infer.as_ref().filter(|(_, want)| is_hidden(want)).map(|_| UNKNOWN);
            // An earlier field gave the types for the parameters in `def`.
            if infer.is_some() {
                let earlier = out.iter().zip(&deciders).find(|(f, _)| defs[f.field as usize].ty == def).map(|(_, value)| *value);
                self.typed_by = self.open.get(def as usize).is_some_and(|open| *open).then_some(earlier);
            }
            let (value, ty) = self.value(init.value, known.or(hidden));
            all.push(value);
            let Some(i) = field else {
                wrong_name = true;
                self.unknown_field(owner, defs, &init.name, None);
                continue;
            };
            if out.iter().any(|f| f.field == i as u32) {
                self.report("C010", format!("the field `{}` appears twice", init.name.name), init.name.span, None);
                continue;
            }
            match (known, &mut infer) {
                (None, Some((known, _))) => self.infer_from(init.value, value, def, known, false),
                (known, _) => self.expect_kept(init.value, value, ty, known.unwrap_or(UNKNOWN)),
            }
            out.push(FieldValue { field: i as u32, value });
            deciders.push(init.value);
        }
        let missing: Vec<FieldDef> = defs.iter().enumerate().filter(|(i, _)| !out.iter().any(|f| f.field == *i as u32)).map(|(_, f)| f.clone()).collect();
        // A misspelled field is also missing; that is one mistake.
        if !missing.is_empty() && !wrong_name {
            let fix = format!("write `{} {}`", self.name_before_brace(at), braces(defs));
            let word = if missing.len() == 1 { "field" } else { "fields" };
            self.report("C003", format!("`{owner}` needs the {word} {}", list(missing.into_iter().map(|f| f.name))), at, Some(fix));
        }
        if out.len() == defs.len() && all.len() == defs.len() { Ok(out) } else { Err(all) }
    }

    // ------------------------------------------------------------ operators

    fn unary(&mut self, op: UnOp, operand: typed::ExprId, at: Span) -> typed::ExprId {
        if let (UnOp::Neg, ExprKind::Int(n)) = (op, &self.ast.exprs[operand as usize].kind) {
            return match self.int(true, *n, at) {
                Some(n) => self.add(TExprKind::Int(n), INT, at),
                None => self.hole(INT, at, vec![]),
            };
        }
        let (e, ty) = self.value(operand, (op == UnOp::Not).then_some(BOOL));
        let ty = self.read_as_int(e, ty);
        let result = match op {
            UnOp::Not if self.inside_option(ty).is_some_and(|inner| inner != BOOL) => {
                let message = format!("expected `Bool`, found `{}`", self.p.type_name(ty));
                let is_some = match self.type_param_in(ty) {
                    Some(_) => self.none_or_not(operand, false),
                    None => format!("({} != Option.None)", self.source(operand)),
                };
                self.report("C003", message, self.span(operand), Some(format!("write `{is_some}`")));
                BOOL
            }
            UnOp::Not => {
                self.expect(operand, ty, BOOL);
                BOOL
            }
            UnOp::Neg if matches!(ty, INT | FLOAT | UNKNOWN) => ty,
            UnOp::Neg => {
                self.report("C003", format!("`-` works on `Int` and `Float`, not on `{}`", self.p.type_name(ty)), at, None);
                UNKNOWN
            }
        };
        self.add(TExprKind::Unary { op, operand: e }, result, at)
    }

    fn binary(&mut self, op: BinOp, lhs: typed::ExprId, rhs: typed::ExprId, at: Span) -> typed::ExprId {
        let is_logic = matches!(op, BinOp::And | BinOp::Or);
        let (l, lt) = self.value(lhs, is_logic.then_some(BOOL));
        // A limited left side wants nothing: an `Int` beside it stays one, and another limited type
        // must still show that it is one.
        let (r, rt) = self.value(rhs, if is_logic { Some(BOOL) } else { Some(lt).filter(|lt| self.limit_of(*lt).is_none()) });
        let kind = TExprKind::Binary { op, lhs: l, rhs: r, frees: vec![] };
        if !is_logic && self.compares_two_limits(op, [lhs, rhs], [lt, rt], at) {
            return self.hole(BOOL, at, vec![l, r]);
        }
        let written = (lt, rt);
        // The `Option` of its own type is a mistake, and the fix for it needs this type.
        let lt = if self.inside_option(rt) == Some(lt) { lt } else { self.read_as_int(l, lt) };
        let rt = if self.inside_option(lt) == Some(rt) { rt } else { self.read_as_int(r, rt) };
        if is_logic {
            self.expect(lhs, lt, BOOL);
            self.expect(rhs, rt, BOOL);
            return self.add(kind, BOOL, at);
        }
        if op == BinOp::Add && [lt, rt].iter().all(|t| matches!(*t, TEXT | UNKNOWN)) {
            let mut base = l;
            while let TExprKind::Field { base: b, .. } | TExprKind::Index { base: b, .. } | TExprKind::Key { base: b, .. } = self.p.exprs[base as usize].kind {
                base = b;
            }
            let reads_target = matches!(self.p.exprs[base as usize].kind, TExprKind::Local(x) if uses_local(&self.p, r, x));
            if self.plus_on_texts(lhs, rhs, lt == TEXT || rt == TEXT, reads_target, at) {
                return self.add(kind, UNKNOWN, at);
            }
        }
        let equality = matches!(op, BinOp::Eq | BinOp::Ne);
        let compares = equality || matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
        let is_param = |ty: TyId| matches!(self.p.types.get(ty as usize), Some(Ty::Param(_)));
        let (is_left_param, is_right_param) = (is_param(lt), is_param(rt));
        if compares && lt == rt && lt != UNKNOWN && (equality || is_left_param) {
            let is_none = match (self.is_none(lhs), self.is_none(rhs)) {
                (true, false) => Some(self.none_or_not(rhs, op == BinOp::Eq)),
                (false, true) => Some(self.none_or_not(lhs, op == BinOp::Eq)),
                _ => None,
            };
            self.need_for_operator(op, lt, at, is_none);
        }
        for (byte, other) in [(lhs, rhs), (rhs, lhs)] {
            if let (true, ExprKind::Char(c)) = (compares, &*self.meant(other)) {
                self.byte_and_character(byte, *c, at);
            }
        }
        let mut ty = if lt == UNKNOWN { rt } else { lt };
        if lt != UNKNOWN && rt != UNKNOWN && lt != rt {
            let fix = match (lt, rt) {
                _ if equality && self.inside_option(lt) == Some(rt) => Some(self.wrapped(rhs, rt, true)),
                _ if equality && self.inside_option(rt) == Some(lt) => Some(self.wrapped(lhs, lt, true)),
                _ if self.inside_option(lt) == Some(rt) => Some(self.unwrapped(lhs, rt)),
                _ if self.inside_option(rt) == Some(lt) => Some(self.unwrapped(rhs, lt)),
                // `Month.from(n) + 1`: the limited value inside is a number here.
                (_, INT) if !equality && self.inside_option(lt).is_some_and(|inner| self.limit_of(inner).is_some()) => Some(self.unwrapped(lhs, INT)),
                (INT, _) if !equality && self.inside_option(rt).is_some_and(|inner| self.limit_of(inner).is_some()) => Some(self.unwrapped(rhs, INT)),
                _ if compares && (is_left_param || is_right_param) => {
                    let param = self.p.type_name(if is_left_param { lt } else { rt });
                    Some(format!("`{param}` can be any type: compare with another `{param}`, such as a parameter `read other: {param}`"))
                }
                // `%` works only on `Int`, so here the `Float` side changes.
                (INT, _) if op == BinOp::Rem => self.convert(rhs, rt, INT),
                (_, INT) if op == BinOp::Rem => self.convert(lhs, lt, INT),
                (INT, TEXT) => self.as_character(op, lhs, rhs),
                (TEXT, INT) => self.as_character(op, rhs, lhs),
                (INT, _) => self.convert(lhs, INT, rt),
                (_, INT) => self.convert(rhs, INT, lt),
                _ if equality => self.between_array_and_list(rhs, rt, lt, true).or_else(|| self.between_array_and_list(lhs, lt, rt, true)).or_else(|| self.compare_values(op, [lhs, rhs], [lt, rt])),
                _ => None,
            };
            let message = format!("`{}` needs the same type on both sides, found `{}` and `{}`{}", op.symbol(), self.p.type_name(written.0), self.p.type_name(written.1), self.after_cut(lt, rt));
            self.report("C003", message, at, fix);
            ty = UNKNOWN;
        } else if ty != UNKNOWN && !equality {
            // `%` on `Float` is refused: no decision gives it a meaning.
            let (fits, on) = match op {
                BinOp::Rem => (ty == INT, "`Int`"),
                _ if compares => (matches!(ty, INT | FLOAT | TEXT) || is_left_param || is_right_param, "`Int`, `Float` and `Text`"),
                _ => (ty == INT || ty == FLOAT, "`Int` and `Float`"),
            };
            if !fits {
                let fix = self.inside_option(ty).map(|_| "take the value out of each side with a `match` first".to_string());
                self.report("C003", format!("`{}` works on {on}, not on `{}`", op.symbol(), self.p.type_name(ty)), at, fix);
                ty = UNKNOWN;
            }
        }
        // One unknown side makes the result unknown: the known side can be the wrong one.
        if lt == UNKNOWN || rt == UNKNOWN {
            ty = UNKNOWN;
        }
        self.add(kind, if compares { BOOL } else { ty }, at)
    }

    // ------------------------------------------------------------ calls

    /// Whether this call is the `old(..)` of a contract. The name can also be one of a variable,
    /// but not of a parameter or a function, which have their C010.
    fn is_old(&self, name: &str) -> bool {
        let is_variable = |l: LocalId| l as usize >= self.p.funcs[self.func].params.len();
        name == "old" && !self.lookup(name).is_some_and(is_variable)
    }

    /// `old(..)`: the value that `args` has before the body. `own.rs` checks who owns it.
    fn old(&mut self, args: &[typed::ExprId], at: Span, want: Option<TyId>) -> typed::ExprId {
        let refused = match self.part {
            Part::Ensures if self.old.is_some() => Some(("`old` cannot stand inside another `old`", "remove the inner `old`")),
            Part::Ensures => None,
            Part::Requires => Some((OLD_ONLY, "remove the word `old`: `requires` is checked at the start, so each value is the old one")),
            Part::Example => Some((OLD_ONLY, "write a value, because an example chooses its own inputs")),
            Part::Body => Some((OLD_ONLY, "store the value in a `let` before it changes, and use that name here")),
        };
        if let Some((message, fix)) = refused {
            // A call of a function `old` is right after its C010 is corrected.
            if self.part == Part::Ensures || self.p.funcs.iter().all(|f| f.name != "old") {
                self.report("C002", message.to_string(), at, Some(fix.to_string()));
            }
            // The fix for an example replaces the whole call, and a parameter in it would get
            // the same report.
            let inside = if self.part == Part::Example { vec![] } else { self.values_of_mistake(args.iter().copied()) };
            return self.hole(UNKNOWN, at, inside);
        }
        let [arg] = args else {
            self.report("C003", format!("`old` takes 1 argument, found {}", args.len()), at, Some("write `old(value)`".to_string()));
            let inside = self.values_of_mistake(args.iter().copied());
            return self.hole(UNKNOWN, at, inside);
        };
        self.old = Some(self.locals.len() as LocalId);
        let (expr, ty) = self.value(*arg, want);
        self.old = None;
        if ty == UNKNOWN {
            return self.hole(UNKNOWN, at, vec![expr]);
        }
        let local = self.locals.len() as LocalId;
        // Not in `scope`, because no name of the program means it.
        self.locals.push(Local { name: self.source_of(at), span: at, ty, is_var: false, hold: Hold::Own });
        let func = &mut self.p.funcs[self.func];
        func.olds.push(Old { expr, local, ensures: func.ensures.len() as u32 });
        self.add(TExprKind::Old(local), ty, at)
    }

    /// What to write for a function that other languages have for their maps.
    fn of_map(&self, name: &str, args: &[typed::ExprId]) -> Option<String> {
        let map = self.source(*args.first()?);
        let map = map.strip_prefix("edit ").unwrap_or(&map);
        match (name, args) {
            ("contains" | "contains_key", [_, key]) => Some(contains_in(map, &self.source(*key))),
            ("keys", [_]) => Some(format!("write `for key in {map}`: a loop over a map gives its keys")),
            ("values", [_]) => Some(format!("write `for key in {map}`, and use `{map}[key]` for the value")),
            ("delete" | "del", [_, key]) => Some(format!("write `remove(edit {map}, {})`", self.source(*key))),
            _ => None,
        }
    }

    fn call(&mut self, callee: &Ident, args: &[typed::ExprId], at: Span, want: Option<TyId>) -> typed::ExprId {
        let name = &callee.name;
        if self.is_old(name) {
            return self.old(args, at, want);
        }
        if let Some(b) = builtin(name) {
            return self.builtin_call(b, name, args, at, want);
        }
        if !self.is_declared(name) && form(name).is_some() {
            let message = format!("unknown function `{name}`");
            return self.foreign_output(Refused { code: "C002", message, call: at, mark: callee.span }, name, args);
        }
        let func = match self.sym(name) {
            Some(Sym::Func(f)) if self.p.funcs[f as usize].params.len() == args.len() => Some(f),
            _ => None,
        };
        // The copy that the call needs, and its result.
        let mut copy = None;
        let values: Vec<(typed::ExprId, TyId)> = match func {
            Some(f) if self.has_type_params(f) => {
                let (values, found) = self.call_with_types(f, args, at, want);
                copy = found;
                values
            }
            Some(f) => {
                let wants: Vec<TyId> = self.p.funcs[f as usize].params.iter().map(|p| p.ty).collect();
                args.iter().zip(wants).enumerate().map(|(n, (a, want))| self.argument(f, n, *a, Some(want))).collect()
            }
            None => self.limit_arguments(callee, args),
        };
        if let Some(e) = self.limit_call(callee, args, &values, at) {
            return e;
        }
        if func.is_none() && self.no_call_of_type(callee, args, &values, at) {
            return self.hole(UNKNOWN, at, values.into_iter().map(|(e, _)| e).collect());
        }
        let Some(Sym::Func(f)) = self.sym(name) else {
            match self.sym(name) {
                Some(sym) if self.is_struct(sym) => {
                    self.report("C003", format!("`{name}` is a struct, not a function"), callee.span, self.form_of(name, sym));
                }
                Some(Sym::Const(_)) => {
                    let fix = args.is_empty().then(|| format!("write `{name}`"));
                    self.report("C003", format!("`{name}` is not a function"), callee.span, fix);
                }
                Some(_) => self.report("C003", format!("`{name}` is a type, not a function"), callee.span, None),
                None if self.is_local(name) || TYPE_NAMES.contains(&name.as_str()) => {
                    let fix = match name.as_str() {
                        "Int" => Some("write `to_int(..)`".to_string()),
                        "Float" => Some("write `to_float(..)`".to_string()),
                        "Option" => Some(OPTION_FORMS.to_string()),
                        "args" | "input" if args.is_empty() => Some(format!("write `{name}`")),
                        "old" if self.part == Part::Ensures => Some("rename the variable `old`, because `old(..)` is the value from before the body".to_string()),
                        _ => None,
                    };
                    self.report("C003", format!("`{name}` is not a function"), callee.span, fix);
                }
                None if name == "Some" && args.len() == 1 => {
                    let fix = self.wrapped(args[0], values[0].1, self.is_operand(at));
                    // Not only once: each call has another value.
                    self.report("C002", "unknown function `Some`".to_string(), callee.span, Some(fix));
                }
                None if self.is_name_of_files(name, "function", callee.span) => {}
                None => {
                    let fix = similar(name, FUNC_NAMES.into_iter().chain(self.p.funcs.iter().filter(|f| self.is_own(f.span)).map(|f| f.name.as_str())));
                    let fix = fix.or_else(|| match name.as_str() {
                        "exit" | "abort" | "quit" => Some(self.of_exit(args)),
                        "panic" => Some("write `fail` with an error that the caller handles, or `requires` if the caller has the bug".to_string()),
                        "contains" | "contains_key" | "keys" | "values" | "delete" | "del" => self.of_map(name, args),
                        "before" | "pre" | "prev" | "previous" | "original" | "Old" if self.part == Part::Ensures => Some(USE_OLD.to_string()),
                        _ => Self::of_main(name).map(str::to_string),
                    });
                    self.unknown(format!("fn {name}"), format!("unknown function `{name}`"), callee.span, fix);
                }
            }
            return self.hole(UNKNOWN, at, values.into_iter().map(|(e, _)| e).collect());
        };
        // In a program that starts with the other file it is the first function. Here it is no
        // part of the program, and it can print and end with an exit code.
        if name.ends_with(".main") {
            let fix = "move what both need into another `pub` function, and call that one";
            self.report("C015", format!("`{name}` starts another program, so no function here can call it"), callee.span, Some(fix.to_string()));
            return self.hole(UNKNOWN, at, values.into_iter().map(|(e, _)| e).collect());
        }
        let has_type_params = self.has_type_params(f);
        let (callee, ret) = match copy {
            Some(copy) => copy,
            // The types in the signature have no meaning here.
            None if has_type_params => (f, UNKNOWN),
            None => (f, self.p.funcs[f as usize].ret),
        };
        let func = &self.p.funcs[f as usize];
        let params = func.params.clone();
        let (prints, fails) = (func.uses_console, !func.errors.is_empty());
        if params.len() != values.len() {
            let mode = |l: &Local| match l.hold {
                Hold::Edit | Hold::EditRun => "edit ",
                _ if !self.p.is_owned(l.ty) => "",
                Hold::Look => "read ",
                Hold::Own => "take ",
            };
            let shape = params.iter().map(|p| format!("{}{}: {}", mode(p), p.name, self.p.param_type_name(p))).collect::<Vec<_>>().join(", ");
            let message = format!("`{name}` takes {}, found {}", plural(params.len(), "argument"), values.len());
            self.report("C003", message, at, Some(format!("the signature is `{name}({shape})`")));
        } else if !has_type_params {
            for ((arg, (e, got)), p) in args.iter().zip(&values).zip(&params) {
                match p.hold {
                    Hold::EditRun => self.expect_run(*arg, *e, p.ty, &mut vec![]),
                    hold => self.expect_argument(*arg, *e, *got, p.ty, hold == Hold::Look),
                }
            }
        }
        let problem = match self.part {
            Part::Body => None,
            // Nearly every `main` prints. `prints` can check the output, and `vet check` hides it.
            Part::Example if name == "main" => None,
            _ if prints => Some("has the effect `Console`"),
            Part::Requires | Part::Ensures if fails => Some("can fail"),
            _ => None,
        };
        if let Some(problem) = problem {
            self.report("C012", format!("a contract cannot call `{name}`, because it {problem}"), at, None);
            return self.hole(if ret == UNIT { UNKNOWN } else { ret }, at, values.into_iter().map(|(e, _)| e).collect());
        }
        if matches!(self.part, Part::Requires | Part::Ensures) {
            if let Some((arg, _)) = args.iter().zip(&params).find(|(_, p)| p.is_edit()) {
                self.no_change(name, *arg, at);
                return self.hole(if ret == UNIT { UNKNOWN } else { ret }, at, values.into_iter().map(|(e, _)| e).collect());
            }
        }
        let args = values.into_iter().map(|(e, _)| e).collect();
        if has_type_params && copy.is_none() {
            return self.hole(UNKNOWN, at, args);
        }
        self.add(TExprKind::Call { func: callee, args }, ret, at)
    }
}
