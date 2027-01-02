// The limit of a type such as `type Month = Int where self >= 1 && self <= 12;`: its condition as
// a small tree, the only place that decides whether a number is inside, its range, and the C text
// of the same test.
//
// It also has the conversions between an `Int` and a limited type in the type checker, the question
// `Month.from(n)`, and the fixes for the places where there is no conversion.
//
// Called by: `types.rs` (`declare_limits`, `fit`, `limit_call`, the fixes), `parser.rs` (`right_call`),
// the interpreter and `inputs.rs` (`holds`, `near`), `emit_c.rs` (`to_c`, `holds_to_c`, `stored`),
// `parts.rs` (`stored`), and everything that shows a limit.
// Depends on: `ast.rs` (the condition as written), `consts.rs` (the values of constants), `types.rs`
// (`Checker`) and `typed.rs`.
//
// Constraints:
// - `LimitDef::holds` is the meaning of a limit. The C text of `test_in_c` must decide the same for
//   each number, and `tests/limits.rs` compares both.
// - The constants of the condition are numbers in the tree. So a change of a constant changes the
//   tree, its C text and its name there, also if the constant stands in another file.
// - An overflow or a division by zero means that the number is outside, as the condition has no
//   value then. `&&` and `||` skip the right side as in every other place of Vet.
// - The range is calculated only here (`ranges`, `low`, `high`). It is exact for comparisons of
//   `self` with constants. For anything else, such as `self % 2 == 0`, it can have numbers that are
//   outside, but it never misses one that is inside. The size of a value in memory (`stored`)
//   depends on it, so this must stay true: a number that is missed would be cut.

use crate::ast::{BinOp, Else, ExprArm, ExprId, ExprKind, Ident, Item, LimitDecl, StmtKind, TypeKind, UnOp};
use crate::consts::type_of;
use crate::emit_c::int_text;
use crate::infer::OPTION;
use crate::lexer::Span;
use crate::types::{place_name, similar, Checker, Part, Sym};
use crate::typed::*;
use std::fmt::Write;

/// A number in a condition.
#[derive(Clone, Debug)]
pub enum Num {
    /// `self`.
    Own,
    Int(i64),
    Neg(Box<Num>),
    Calc(BinOp, Box<Num>, Box<Num>),
}

#[derive(Clone, Debug)]
pub enum Test {
    Bool(bool),
    Compare(BinOp, Num, Num),
    Not(Box<Test>),
    Both(Box<Test>, Box<Test>),
    Either(Box<Test>, Box<Test>),
}

/// A declared limited type.
#[derive(Clone, Debug)]
pub struct LimitDef {
    pub name: String,
    /// Span of the name.
    pub span: Span,
    pub ty: TyId,
    /// The condition as written, on one line and without comments.
    pub text: String,
    test: Test,
    /// No number outside of these is inside the limit. In order, without overlap, never empty.
    ranges: Vec<(i64, i64)>,
    /// Each number of `ranges` is inside.
    is_exact: bool,
    /// The ends of `ranges`.
    pub low: i64,
    pub high: i64,
    /// Numbers inside the limit, in order and never empty. Only for a limit that is not exact.
    samples: Vec<i64>,
}

/// How far `near` walks from a number, one by one.
const WALK: i64 = 512;
/// A range with at most so many numbers is looked at completely.
const MOST_TRIED: u64 = 1 << 16;
const MOST_SAMPLES: usize = 64;

const WHOLE: (i64, i64) = (i64::MIN, i64::MAX);
pub(crate) const EXAMPLE: &str = "self >= 1 && self <= 12";

impl Num {
    fn value(&self, own: i64) -> Option<i64> {
        match self {
            Num::Own => Some(own),
            Num::Int(n) => Some(*n),
            Num::Neg(n) => n.value(own)?.checked_neg(),
            Num::Calc(op, a, b) => calculated(*op, a.value(own)?, b.value(own)?),
        }
    }

    fn has_own(&self) -> bool {
        match self {
            Num::Own => true,
            Num::Int(_) => false,
            Num::Neg(n) => n.has_own(),
            Num::Calc(_, a, b) => a.has_own() || b.has_own(),
        }
    }

    fn literals(&self, out: &mut Vec<i64>) {
        match self {
            Num::Own => {}
            Num::Int(n) => out.push(*n),
            Num::Neg(n) => n.literals(out),
            Num::Calc(_, a, b) => {
                a.literals(out);
                b.literals(out);
            }
        }
    }
}

fn calculated(op: BinOp, a: i64, b: i64) -> Option<i64> {
    match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div => a.checked_div(b),
        BinOp::Rem => a.checked_rem(b),
        _ => unreachable!("only arithmetic"),
    }
}

fn compared(op: BinOp, a: i64, b: i64) -> bool {
    match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        BinOp::Ge => a >= b,
        _ => unreachable!("only comparisons"),
    }
}

impl Test {
    /// `None` after an overflow or a division by zero.
    fn value(&self, own: i64) -> Option<bool> {
        match self {
            Test::Bool(b) => Some(*b),
            Test::Compare(op, a, b) => Some(compared(*op, a.value(own)?, b.value(own)?)),
            Test::Not(t) => t.value(own).map(|b| !b),
            Test::Both(a, b) => if a.value(own)? { b.value(own) } else { Some(false) },
            Test::Either(a, b) => if a.value(own)? { Some(true) } else { b.value(own) },
        }
    }

    fn has_own(&self) -> bool {
        match self {
            Test::Bool(_) => false,
            Test::Compare(_, a, b) => a.has_own() || b.has_own(),
            Test::Not(t) => t.has_own(),
            Test::Both(a, b) | Test::Either(a, b) => a.has_own() || b.has_own(),
        }
    }

    fn literals(&self, out: &mut Vec<i64>) {
        match self {
            Test::Bool(_) => {}
            Test::Compare(_, a, b) => {
                a.literals(out);
                b.literals(out);
            }
            Test::Not(t) => t.literals(out),
            Test::Both(a, b) | Test::Either(a, b) => {
                a.literals(out);
                b.literals(out);
            }
        }
    }

    /// The numbers for which the test is `wanted`, and whether these are exactly those. Without
    /// that, they are more.
    fn ranges(&self, wanted: bool) -> (Vec<(i64, i64)>, bool) {
        match self {
            Test::Bool(b) => (if *b == wanted { vec![WHOLE] } else { vec![] }, true),
            Test::Not(t) => t.ranges(!wanted),
            Test::Compare(op, a, b) => {
                let op = if wanted { *op } else { opposite(*op) };
                match (a, b) {
                    (Num::Own, Num::Int(n)) => (with(op, *n), true),
                    (Num::Int(n), Num::Own) => (with(swapped(op), *n), true),
                    (Num::Int(a), Num::Int(b)) => (if compared(op, *a, *b) { vec![WHOLE] } else { vec![] }, true),
                    _ => (vec![WHOLE], false),
                }
            }
            Test::Both(a, b) | Test::Either(a, b) => {
                let ((a, is_exact), (b, is_right_exact)) = (a.ranges(wanted), b.ranges(wanted));
                let is_both = matches!(self, Test::Both(..)) == wanted;
                (if is_both { shared(&a, &b) } else { joined(a, b) }, is_exact && is_right_exact)
            }
        }
    }
}

fn opposite(op: BinOp) -> BinOp {
    match op {
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        _ => BinOp::Lt,
    }
}

/// The operator for the two sides in the other order.
fn swapped(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

/// The numbers `x` with `x op n`.
fn with(op: BinOp, n: i64) -> Vec<(i64, i64)> {
    let below = n.checked_sub(1).map(|n| (i64::MIN, n));
    let above = n.checked_add(1).map(|n| (n, i64::MAX));
    match op {
        BinOp::Eq => vec![(n, n)],
        BinOp::Ne => below.into_iter().chain(above).collect(),
        BinOp::Lt => below.into_iter().collect(),
        BinOp::Le => vec![(i64::MIN, n)],
        BinOp::Gt => above.into_iter().collect(),
        _ => vec![(n, i64::MAX)],
    }
}

fn shared(a: &[(i64, i64)], b: &[(i64, i64)]) -> Vec<(i64, i64)> {
    let (mut i, mut j, mut out) = (0, 0, vec![]);
    while let (Some(x), Some(y)) = (a.get(i), b.get(j)) {
        let both = (x.0.max(y.0), x.1.min(y.1));
        if both.0 <= both.1 {
            out.push(both);
        }
        if x.1 < y.1 { i += 1 } else { j += 1 }
    }
    out
}

fn joined(mut a: Vec<(i64, i64)>, b: Vec<(i64, i64)>) -> Vec<(i64, i64)> {
    a.extend(b);
    a.sort_unstable();
    let mut out: Vec<(i64, i64)> = vec![];
    for (low, high) in a {
        match out.last_mut() {
            // Also two that touch each other: `self <= 3 || self >= 4`.
            Some(last) if low <= last.1.saturating_add(1) => last.1 = last.1.max(high),
            _ => out.push((low, high)),
        }
    }
    out
}

/// Why a condition is no limit.
enum Useless {
    /// It is made of comparisons, so this is certain.
    Empty,
    NothingFound,
}

impl LimitDef {
    /// Before its condition is known. Each number is inside.
    pub(crate) fn open(name: &str, span: Span, ty: TyId) -> LimitDef {
        LimitDef { name: name.to_string(), span, ty, text: String::new(), test: Test::Bool(true), ranges: vec![WHOLE], is_exact: true, low: WHOLE.0, high: WHOLE.1, samples: vec![] }
    }

    fn set(&mut self, test: Test) -> Result<(), Useless> {
        let (mut ranges, is_exact) = test.ranges(true);
        if ranges.is_empty() {
            return Err(Useless::Empty);
        }
        let mut samples = vec![];
        if !is_exact {
            let count = ranges.iter().fold(0u64, |sum, (low, high)| sum.saturating_add(high.abs_diff(*low)).saturating_add(1));
            let is_inside = |n: i64| test.value(n) == Some(true);
            if count <= MOST_TRIED {
                let all: Vec<i64> = ranges.iter().flat_map(|(low, high)| *low..=*high).filter(|n| is_inside(*n)).collect();
                let (Some(first), Some(last)) = (all.first(), all.last()) else { return Err(Useless::Empty) };
                ranges = shared(&ranges, &[(*first, *last)]);
                samples = all.iter().copied().step_by(all.len() / MOST_SAMPLES + 1).chain([*last]).collect();
            } else {
                samples = found(&test, &ranges, is_inside);
                if samples.is_empty() {
                    return Err(Useless::NothingFound);
                }
            }
            samples.sort_unstable();
            samples.dedup();
        }
        (self.low, self.high) = (ranges[0].0, ranges[ranges.len() - 1].1);
        (self.test, self.ranges, self.is_exact, self.samples) = (test, ranges, is_exact, samples);
        Ok(())
    }

    /// How a number of this type is stored in a field, an element or an entry of a map: the bytes
    /// and the C type. Each number of the range fits. Only this function decides it, because the
    /// size of a type, its C text and the hash of its name must agree.
    pub fn stored(&self) -> (u64, &'static str) {
        let fits = |low: i64, high: i64| low <= self.low && self.high <= high;
        match () {
            _ if fits(0, u8::MAX.into()) => (1, "uint8_t"),
            _ if fits(i8::MIN.into(), i8::MAX.into()) => (1, "int8_t"),
            _ if fits(0, u16::MAX.into()) => (2, "uint16_t"),
            _ if fits(i16::MIN.into(), i16::MAX.into()) => (2, "int16_t"),
            _ if fits(0, u32::MAX.into()) => (4, "uint32_t"),
            _ if fits(i32::MIN.into(), i32::MAX.into()) => (4, "int32_t"),
            _ => (8, "int64_t"),
        }
    }

    /// Whether the number is inside the limit.
    pub fn holds(&self, n: i64) -> bool {
        self.ranges.iter().any(|(low, high)| *low <= n && n <= *high) && (self.is_exact || self.test.value(n) == Some(true))
    }

    /// A number inside the limit: this one, or one that is close to it. It is the closest one if
    /// that is at most `WALK` away from the ranges, or the limit is exact.
    pub fn near(&self, n: i64) -> i64 {
        let closest = |found: &mut dyn Iterator<Item = i64>| found.min_by_key(|x| (x.abs_diff(n), *x < n));
        let n_in_range = closest(&mut self.ranges.iter().map(|(low, high)| n.clamp(*low, *high))).expect("a limit has a range");
        if self.holds(n_in_range) {
            return n_in_range;
        }
        let walked = walk(n_in_range, |n| self.holds(n));
        walked.or_else(|| closest(&mut self.samples.iter().copied())).expect("a limit that is not exact has samples")
    }

    /// The numbers of the condition, for the inputs.
    pub fn literals(&self) -> Vec<i64> {
        let mut out = vec![];
        self.test.literals(&mut out);
        out
    }

    /// Equal for two limits with equal text and equal constants in it, for a key.
    pub(crate) fn key(&self) -> String {
        format!("{} {:?}", self.text, self.test)
    }

    /// Known numbers inside the limit. Empty if it is exact.
    pub fn samples(&self) -> &[i64] {
        &self.samples
    }

    /// The C statements before the test of the number `self`, and the test itself. A limit that is
    /// exact needs no statements.
    fn test_in_c(&self) -> (String, String) {
        let mut out = String::new();
        let test = if self.is_exact {
            let sides: Vec<String> = self.ranges.iter().map(|(low, high)| match (*low > i64::MIN, *high < i64::MAX) {
                _ if low == high => format!("self == {}", int_text(*low)),
                (true, true) => format!("(self >= {} && self <= {})", int_text(*low), int_text(*high)),
                (true, false) => format!("self >= {}", int_text(*low)),
                (false, true) => format!("self <= {}", int_text(*high)),
                (false, false) => "true".to_string(),
            }).collect();
            sides.join(" || ")
        } else {
            test_to_c(&self.test, &mut 0, &mut out)
        };
        (out, test)
    }

    /// The C text of a function `NAME(self, site)` that gives the number back or stops with the
    /// report of the site, and its name. Equal conditions have equal names, and the name has no
    /// number of a type, so `parts.rs` leaves it as it is.
    pub(crate) fn to_c(&self) -> (String, String) {
        let (before, test) = self.test_in_c();
        let (start, test) = if self.is_exact { (String::new(), test) } else { (format!("static inline bool NAME_holds(int64_t self) {{\n{before}  return {test};\n}}\n"), "NAME_holds(self)".to_string()) };
        named("lim_x", format!("{start}static inline int64_t NAME(int64_t self, const vet_site *site) {{\n  if (VET_RARE(!({test}))) vet_bug_index(site, self);\n  return self;\n}}\n"))
    }

    /// The same for a function `NAME(self)` that only answers, for `Month.from(n)`.
    pub(crate) fn holds_to_c(&self) -> (String, String) {
        let (before, test) = self.test_in_c();
        named("lim_holds_x", format!("static inline bool NAME(int64_t self) {{\n{before}  return {test};\n}}\n"))
    }
}

/// Puts a name with the hash of the text into it. So another condition has another name.
fn named(start: &str, text: String) -> (String, String) {
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    let name = format!("{start}{hash:016x}");
    (text.replace("NAME", &name), name)
}

/// The word behind the type in `Month.from(n)`. It is no reserved word.
pub(crate) const FROM: &str = "from";

/// Names of other languages for `Month.from`, and for the question whether a number is inside.
const MAKES: [&str; 8] = ["try_from", "tryFrom", "try", "try_new", "parse", "of", "from_int", "checked"];
const ASKS: [&str; 9] = ["is_valid", "isValid", "valid", "contains", "includes", "has", "holds", "accepts", "check"];

/// Whether an agent can mean a type with a limit by `Month.name(n)`.
pub(crate) fn is_of_limit(name: &str) -> bool {
    name == FROM || name == "new" || MAKES.contains(&name) || ASKS.contains(&name)
}

/// The fix for `Month.name(n)` with the `name` of another language.
pub(crate) fn right_call(ty: &str, name: &str, n: &str, is_operand: bool) -> String {
    match name {
        _ if name == FROM || MAKES.contains(&name) => format!("write `{ty}.{FROM}({n})`"),
        _ if ASKS.contains(&name) => format!("write `{}`", is_inside(ty, n, true, is_operand)),
        _ => format!("write `{ty}({n})`, or `{ty}.{FROM}({n})` if the number can be outside the limit"),
    }
}

/// The Bool for the question whether `n` is inside, or outside.
pub(crate) fn is_inside(ty: &str, n: &str, wanted: bool, is_operand: bool) -> String {
    let (open, close) = if is_operand { ("(", ")") } else { ("", "") };
    format!("{open}{ty}.{FROM}({n}) {} Option.None{close}", if wanted { "!=" } else { "==" })
}

/// What a report says about a number outside the limit of `ty`, for the reader of the file `viewer`.
/// The text of the condition is part of it, so a key of a remembered result or a built part that
/// has the code of this report has the condition too.
pub(crate) fn outside(p: &Program, viewer: u32, ty: TyId, number: &str) -> String {
    let limit = p.limit(ty).expect("only a limited type has a limit");
    format!("{number} is outside the limit of `{}`: {}", p.name_for(viewer, limit.span, &limit.name), limit.text)
}

/// The closest number for which `is_inside` holds, if it is not far away.
fn walk(from: i64, is_inside: impl Fn(i64) -> bool) -> Option<i64> {
    (0..=WALK).flat_map(|d| [from.checked_add(d), from.checked_sub(d)]).flatten().find(|n| is_inside(*n))
}

/// Numbers inside a limit that are close to an end, to a number of the condition, to zero, to a
/// power of two, or to one of 16 places between two ends.
fn found(test: &Test, ranges: &[(i64, i64)], is_inside: impl Fn(i64) -> bool) -> Vec<i64> {
    let mut starts = vec![0];
    test.literals(&mut starts);
    for (low, high) in ranges {
        let step = high.abs_diff(*low) / 17;
        starts.extend((0..17).map(|i| low.wrapping_add((step * i) as i64)).chain([*high]));
    }
    starts.extend((1..63).step_by(3).map(|i| 1i64 << i));
    let mut out: Vec<i64> = starts.into_iter().filter_map(|n| walk(n, &is_inside)).collect();
    out.sort_unstable();
    out.dedup();
    out
}

// ---------------------------------------------------------------- C text

fn new_name(next: &mut u32) -> String {
    *next += 1;
    format!("x{next}")
}

/// Writes the statements for the number and returns its C text. Each step has its own variable,
/// because deep nesting would break the limit of Clang for parentheses.
fn num_to_c(num: &Num, next: &mut u32, out: &mut String) -> String {
    let checked = |name: &str, a: &str, b: &str, next: &mut u32, out: &mut String| {
        let x = new_name(next);
        let _ = writeln!(out, "  int64_t {x};\n  if (__builtin_{name}_overflow({a}, {b}, &{x})) return false;");
        x
    };
    match num {
        Num::Own => "self".to_string(),
        Num::Int(n) => int_text(*n),
        Num::Neg(n) => {
            let n = num_to_c(n, next, out);
            checked("sub", "(int64_t)0", &n, next, out)
        }
        Num::Calc(op, a, b) => {
            let right = b;
            let (a, b) = (num_to_c(a, next, out), num_to_c(b, next, out));
            match op {
                BinOp::Add => checked("add", &a, &b, next, out),
                BinOp::Sub => checked("sub", &a, &b, next, out),
                BinOp::Mul => checked("mul", &a, &b, next, out),
                _ => {
                    // Clang warns about `5 == 0`.
                    if !matches!(**right, Num::Int(n) if n != 0 && n != -1) {
                        let _ = writeln!(out, "  if ({b} == 0 || ({a} == INT64_MIN && {b} == -1)) return false;");
                    }
                    let x = new_name(next);
                    let _ = writeln!(out, "  const int64_t {x} = {a} {} {b};", op.symbol());
                    x
                }
            }
        }
    }
}

fn test_to_c(test: &Test, next: &mut u32, out: &mut String) -> String {
    match test {
        Test::Bool(b) => b.to_string(),
        Test::Compare(op, a, b) => {
            let (a, b) = (num_to_c(a, next, out), num_to_c(b, next, out));
            let x = new_name(next);
            let _ = writeln!(out, "  const bool {x} = {a} {} {b};", op.symbol());
            x
        }
        Test::Not(t) => {
            let t = test_to_c(t, next, out);
            format!("!{t}")
        }
        Test::Both(a, b) | Test::Either(a, b) => {
            let a = test_to_c(a, next, out);
            let x = new_name(next);
            let not = if matches!(test, Test::Both(..)) { "" } else { "!" };
            let _ = writeln!(out, "  bool {x} = {a};\n  if ({not}{x}) {{");
            let b = test_to_c(b, next, out);
            let _ = writeln!(out, "  {x} = {b};\n  }}");
            x
        }
    }
}

// ---------------------------------------------------------------- declarations

fn is_in(inner: Span, outer: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// The values of a statement in their order, without its blocks, which run after them.
fn header(s: &StmtKind) -> Vec<ExprId> {
    match s {
        StmtKind::Let { init: e, .. } | StmtKind::Expr(e) | StmtKind::Fail(e) | StmtKind::Return(Some(e)) => vec![*e],
        StmtKind::If { cond: e, .. } | StmtKind::While { cond: e, .. } | StmtKind::ForEach { items: e, .. } | StmtKind::Match { scrutinee: e, .. } => vec![*e],
        StmtKind::Assign { target: a, value: b } | StmtKind::For { start: a, end: b, .. } => vec![*a, *b],
        StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => vec![],
    }
}

impl<'a> Checker<'a> {
    /// The conditions of all limited types. The constants have their values.
    pub(crate) fn declare_limits(&mut self) {
        let decls: Vec<&'a LimitDecl> = self.ast.items.iter().filter_map(|i| if let Item::Limit(l) = i { Some(l) } else { None }).collect();
        for (i, decl) in decls.into_iter().enumerate() {
            self.enter(decl.span);
            let text = self.source(decl.condition);
            self.p.limits[i].text.clone_from(&text);
            let base = &self.ast.types[decl.base as usize];
            if !matches!(&base.kind, TypeKind::Named { name, args } if name == "Int" && args.is_empty()) {
                let found = self.source_of(base.span);
                let fix = match &base.kind {
                    TypeKind::Named { name, .. } if matches!(self.sym(name), Some(Sym::Limit(_))) => "write `Int`, and the whole limit behind `where`".to_string(),
                    _ => "write `Int`. For another type, check the value with `requires` in the functions that take it".to_string(),
                };
                self.report("C003", format!("only an `Int` can have a limit, not `{found}`"), base.span, Some(fix));
                continue;
            }
            let Some(test) = self.limit_test(decl.condition) else { continue };
            let at = self.span(decl.condition);
            if !test.has_own() {
                self.report("C003", "the limit says nothing about the value, which is `self`".to_string(), at, Some(format!("write it with `self`, such as `{EXAMPLE}`")));
                continue;
            }
            let fix = format!("write a condition that some number fulfills, such as `{EXAMPLE}`");
            match self.p.limits[i].set(test) {
                Ok(()) => {}
                Err(Useless::Empty) => self.report("C003", format!("no number is inside this limit: {text}"), at, Some(fix)),
                // `vet check` must have values for its inputs.
                // In such a range, each number is tried.
                Err(Useless::NothingFound) => self.report("C003", format!("no number was found that is inside this limit: {text}"), at, Some(format!("add `&& self >= a && self <= b` with a number inside the limit between `a` and `b`, and at most {} between them", MOST_TRIED - 1))),
            }
        }
    }

    /// `None` after a report.
    fn limit_test(&mut self, id: ExprId) -> Option<Test> {
        let at = self.span(id);
        match &self.ast.exprs[id as usize].kind {
            ExprKind::Bool(b) => Some(Test::Bool(*b)),
            ExprKind::Unary { op: UnOp::Not, operand } => Some(Test::Not(Box::new(self.limit_test(*operand)?))),
            ExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } => {
                let (lhs, rhs) = (self.limit_test(*lhs), self.limit_test(*rhs));
                let (lhs, rhs) = (Box::new(lhs?), Box::new(rhs?));
                Some(if *op == BinOp::And { Test::Both(lhs, rhs) } else { Test::Either(lhs, rhs) })
            }
            ExprKind::Binary { op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), lhs, rhs } => {
                let (lhs, rhs) = (self.limit_num(*lhs), self.limit_num(*rhs));
                Some(Test::Compare(*op, lhs?, rhs?))
            }
            ExprKind::Name(name) if matches!(self.const_named(name), Some(Const { value: TExprKind::Bool(_), .. })) => match self.const_named(name)?.value {
                TExprKind::Bool(b) => Some(Test::Bool(b)),
                _ => None,
            },
            // A call and an unknown name have their own reports.
            _ => {
                self.limit_num(id)?;
                self.report("C003", "a limit is a condition, found a number".to_string(), at, Some(format!("compare it, such as `{EXAMPLE}`")));
                None
            }
        }
    }

    fn limit_num(&mut self, id: ExprId) -> Option<Num> {
        const FORMS: &str = "a limit has `self`, numbers, constants, arithmetic, comparisons, `&&`, `||` and `!`";
        let at = self.span(id);
        let other = |c: &mut Self, what: &str, fix: &str| {
            c.report("C003", format!("{what}: {FORMS}"), at, Some(fix.to_string()));
            None
        };
        match &self.ast.exprs[id as usize].kind {
            ExprKind::Int(n) => self.int(false, *n, at).map(Num::Int),
            ExprKind::Char(c) => Some(Num::Int(i64::from(*c))),
            ExprKind::Name(name) if name == "self" => Some(Num::Own),
            ExprKind::Name(name) => match self.sym(name) {
                Some(Sym::Const(_)) => {
                    let value = self.const_named(name)?.value.clone();
                    if let TExprKind::Int(n) = value {
                        return Some(Num::Int(n));
                    }
                    let ty = self.p.type_name(type_of(&value));
                    self.report("C003", format!("a limit compares `Int` numbers, and `{name}` is a `{ty}`"), at, None);
                    None
                }
                Some(_) => other(self, &format!("`{name}` is no number"), "compare `self` with a number or a constant"),
                None if self.is_name_of_files(name, "constant", at) => None,
                None => {
                    let consts: Vec<&str> = self.p.consts.iter().filter(|c| self.is_own(c.span)).map(|c| c.name.as_str()).collect();
                    let fix = similar(name, consts).unwrap_or_else(|| "write `self` for the value".to_string());
                    self.report("C002", format!("unknown name `{name}`"), at, Some(fix));
                    None
                }
            },
            ExprKind::Unary { op: UnOp::Neg, operand } => {
                if let ExprKind::Int(n) = self.ast.exprs[*operand as usize].kind {
                    return self.int(true, n, at).map(Num::Int);
                }
                match self.limit_num(*operand)? {
                    Num::Int(n) => self.fitting(n.checked_neg(), at).map(Num::Int),
                    n => Some(Num::Neg(Box::new(n))),
                }
            }
            ExprKind::Binary { op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem), lhs, rhs } => {
                let (lhs, rhs) = (self.limit_num(*lhs), self.limit_num(*rhs));
                let (lhs, rhs) = (lhs?, rhs?);
                if matches!((op, &rhs), (BinOp::Div | BinOp::Rem, Num::Int(0))) {
                    self.report("C003", "division by zero".to_string(), at, None);
                    return None;
                }
                match (&lhs, &rhs) {
                    (Num::Int(a), Num::Int(b)) => self.fitting(calculated(*op, *a, *b), at).map(Num::Int),
                    _ => Some(Num::Calc(*op, Box::new(lhs), Box::new(rhs))),
                }
            }
            ExprKind::Call { .. } => other(self, "a limit cannot call a function", "check this with `requires` in the functions that take the value"),
            ExprKind::Field { .. } => other(self, "the value of a limit is a number and has no parts", "write only `self`"),
            ExprKind::Float(_) | ExprKind::Text(_) => other(self, "a limit compares `Int` numbers", "write an `Int`"),
            _ => other(self, "this cannot stand in a limit", "compare `self` with numbers"),
        }
    }

    /// The limit of this type, if it has one.
    pub(crate) fn limit_of(&self, ty: TyId) -> Option<&LimitDef> {
        self.p.limit(ty)
    }

    /// Makes the value `e` of the type `got` one of the type `want`, if one of them is a limited
    /// type and the other is `Int`. Returns its type now. All checks of a limit come from here and
    /// from `limit_call`: no other code may give an expression a limited type.
    ///
    /// An `edit` never comes here from a parameter that changes its variable (`as_is`). So its word
    /// is the mistake, which `own.rs` reports, and a report about its type would be a second one.
    pub(crate) fn fit(&mut self, e: ExprId, got: TyId, want: Option<TyId>) -> TyId {
        let Some(want) = want.filter(|want| *want != got) else { return got };
        if matches!(self.p.exprs[e as usize].kind, TExprKind::Edit { .. }) {
            if !self.is_number(got) || !self.is_number(want) {
                return got;
            }
            self.p.exprs[e as usize].ty = want;
            return want;
        }
        if got == INT && self.limit_of(want).is_some() {
            self.check_limit(e, want, self.p.exprs[e as usize].span);
            return want;
        }
        if want == INT && self.limit_of(got).is_some() {
            self.p.exprs[e as usize].ty = INT;
            return INT;
        }
        got
    }

    /// Whether the type is `Int` or a limited type.
    fn is_number(&self, ty: TyId) -> bool {
        ty == INT || self.limit_of(ty).is_some()
    }

    /// The type `Int` for a limited value that is only read.
    pub(crate) fn read_as_int(&mut self, e: ExprId, got: TyId) -> TyId {
        self.fit(e, got, Some(INT).filter(|_| self.limit_of(got).is_some()))
    }

    /// Turns the Int `e` into a value of the limited type `ty`. A number that is known now has its
    /// check now. The check takes the place of `e` in the tree, so who knows its number has it.
    fn check_limit(&mut self, e: ExprId, ty: TyId, at: Span) {
        let old = &mut self.p.exprs[e as usize];
        // It has no value of its own: both engines would take one that is not there.
        debug_assert!(!matches!(old.kind, TExprKind::Edit { .. }));
        match old.kind {
            TExprKind::Hole(_) | TExprKind::Fail(_) => old.ty = ty,
            TExprKind::Int(n) => {
                // It keeps its own place, which says that it is a character or a constant.
                old.ty = ty;
                let limit = self.p.limit(ty).expect("a limited type");
                if limit.holds(n) {
                    return;
                }
                let near = limit.near(n);
                let message = outside(&self.p, self.p.viewer, ty, &n.to_string());
                self.report("C003", message, at, Some(format!("write a number inside the limit, such as `{near}`, or change the limit")));
            }
            _ => {
                let value = self.p.exprs.len() as ExprId;
                let check = TExpr { kind: TExprKind::Limit { value, of: ty, is_argument: false }, ty, span: at };
                let inner = std::mem::replace(&mut self.p.exprs[e as usize], check);
                self.p.exprs.push(inner);
            }
        }
    }

    /// The checked argument `e` of a call, which has its parameter type now. A check that the
    /// author wrote as `Month(x)` has the span of the whole call and stays one of this function.
    pub(crate) fn note_argument(&mut self, e: ExprId) {
        let TExprKind::Limit { value, of, .. } = self.p.exprs[e as usize].kind else { return };
        if self.p.exprs[value as usize].span == self.p.exprs[e as usize].span {
            self.p.exprs[e as usize].kind = TExprKind::Limit { value, of, is_argument: true };
        }
    }

    /// The arguments of a call that is no declared function. That of `Month(x)` and `Int(m)` must be
    /// a number, so a value without a type of its own, such as `Option.None`, has its report here.
    /// It keeps its type for `limit_call`.
    pub(crate) fn limit_arguments(&mut self, callee: &Ident, args: &[ExprId]) -> Vec<(ExprId, TyId)> {
        let is_conversion = callee.name == "Int" || matches!(self.sym(&callee.name), Some(Sym::Limit(_))) || self.asked_limit(&callee.name).is_some();
        match args {
            [arg] if is_conversion => vec![self.as_is(*arg, Some(INT))],
            // Nobody knows which argument is meant for which parameter.
            _ => args.iter().map(|a| self.value(*a, Some(UNKNOWN))).collect(),
        }
    }

    /// Whether the wish of the position reaches a value inside this one and can make it an `Int`.
    /// Then `Int(..)` around it is what gave it this type.
    fn takes_wish(&self, id: ExprId) -> bool {
        match &self.ast.exprs[id as usize].kind {
            // In a contract, where the word `edit` has its own report.
            ExprKind::Match { .. } | ExprKind::Edit(_) => true,
            ExprKind::Call { callee, .. } => ["old", "copy"].contains(&callee.name.as_str()) || matches!(self.sym(&callee.name), Some(Sym::Func(f)) if self.has_type_params(f)),
            _ => false,
        }
    }

    /// The limited type of the callee `Month.from` or `dates.Month.from`. No function has such a
    /// name, because no file and no type have the same name.
    fn asked_limit(&self, callee: &str) -> Option<TyId> {
        let ty = callee.strip_suffix(FROM)?.strip_suffix('.')?;
        if let Some(Sym::Limit(i)) = self.sym(ty) { Some(self.p.limits[i as usize].ty) } else { None }
    }

    /// The report for `Type.name(..)` that is no `Month.from(n)`. The parser lets it through,
    /// because it does not know the types of other files. `false` for any other call.
    pub(crate) fn no_call_of_type(&mut self, callee: &Ident, args: &[ExprId], values: &[(ExprId, TyId)], at: Span) -> bool {
        // `geo.Point::new`, see `name` in `parser.rs`.
        let colons = callee.name.split_once("::");
        let Some((ty, name)) = colons.or_else(|| callee.name.rsplit_once('.')).filter(|(ty, name)| is_of_limit(name) && self.use_of(ty).is_none()) else { return false };
        let fix = match (self.type_sym(ty), args, values) {
            (Some(Sym::Limit(_)), [n], _) => Some(right_call(ty, name, &self.source(*n), self.is_operand(at))),
            (Some(Sym::Limit(_)), ..) => Some(format!("write `{ty}.{FROM}(x)` with one number")),
            (Some(sym @ Sym::Struct(_)), ..) => self.form_of(ty, sym),
            (Some(_), ..) => None,
            _ if self.is_type_param(ty) || self.is_local(ty) => None,
            (None, [arg], [(_, got)]) if ["Int", "Float", "Text"].contains(&ty) => {
                let want = if ty == "Int" { INT } else if ty == "Float" { FLOAT } else { TEXT };
                self.convert(*arg, *got, want)
            }
            _ if self.built_in(ty).is_some() => None,
            _ => {
                self.unknown_type(ty, callee.span);
                return true;
            }
        };
        let message = if colons.is_some() { "Vet has no `::`" } else { "only a function name can be called" };
        self.report("C001", message.to_string(), callee.span, fix);
        true
    }

    /// `Month(x)` for an `Int` or a limited value, `Int(m)` for a limited value, and
    /// `Month.from(x)` for both. `None` for any other call. `values` comes from `limit_arguments`.
    pub(crate) fn limit_call(&mut self, callee: &Ident, args: &[ExprId], values: &[(ExprId, TyId)], at: Span) -> Option<ExprId> {
        let name = &callee.name;
        let to_int = name == "Int";
        let asked = self.asked_limit(name);
        let want = match (self.sym(name), asked) {
            (Some(Sym::Limit(i)), _) => self.p.limits[i as usize].ty,
            // The type of the whole call. A hole has it too, so a mistake in the argument gives no
            // second report around it.
            (_, Some(ty)) => {
                let option = self.copy_of(OPTION, &[ty], at);
                self.sized(option, at)
            }
            _ if to_int => INT,
            _ => return None,
        };
        let inside = || values.iter().map(|(e, _)| *e).collect();
        let (&[arg], &[(e, got)]) = (args, values) else {
            if to_int {
                return None;
            }
            self.report("C003", format!("`{name}(..)` takes 1 argument, found {}", values.len()), at, Some(format!("write `{name}(x)` with one number")));
            return Some(self.hole(want, at, inside()));
        };
        if got == UNKNOWN {
            return Some(self.hole(want, at, inside()));
        }
        let is_number = self.is_number(got);
        let edited = if let TExprKind::Edit { place, .. } = &self.p.exprs[e as usize].kind { Some(place.span) } else { None };
        if let Some(place) = edited.filter(|_| is_number) {
            let text = self.source_of(place);
            self.report("C021", format!("`{name}` does not change `{text}`"), self.span(arg), Some("remove `edit`".to_string()));
            return Some(self.hole(want, at, inside()));
        }
        if to_int && got == INT && self.takes_wish(arg) {
            return Some(e);
        }
        if to_int && got == INT {
            let text = self.source(arg);
            self.report("C003", format!("`{text}` is already an `Int`"), at, Some(format!("write `{text}`")));
            return Some(self.hole(INT, at, inside()));
        }
        if !is_number {
            if to_int {
                return None;
            }
            self.expect(arg, got, INT);
            return Some(self.hole(want, at, inside()));
        }
        if asked.is_some() {
            if want == UNKNOWN {
                return Some(self.hole(want, at, inside()));
            }
            // No check: a literal outside the limit has the answer `Option.None` too.
            self.read_as_int(e, got);
            return Some(self.add(TExprKind::Builtin { func: Builtin::From, args: vec![e] }, want, at));
        }
        if got != want {
            self.read_as_int(e, got);
            if want != INT {
                self.check_limit(e, want, at);
            }
        }
        Some(e)
    }

    /// The fix for `Month(n) catch ..` and `Month(n)?`: a number outside the limit is a bug (R019)
    /// and no error that a program can handle.
    pub(crate) fn no_error_of_limit(&self, id: ExprId, word: &str) -> Option<String> {
        let ExprKind::Call { callee, args } = &self.ast.exprs[id as usize].kind else { return None };
        match self.sym(&callee.name) {
            Some(Sym::Limit(_)) => Some(format!("write `{}`: `{}` cannot fail, and a number outside the limit is a bug", self.value_or(&format!("{}.{FROM}({})", callee.name, self.source(*args.first()?))), self.source(id))),
            _ if callee.name == "Int" => Some(format!("remove the `{word}`")),
            _ => None,
        }
    }

    /// C003 for `month == day`. The numbers can be compared, but that is rarely what was meant.
    pub(crate) fn compares_two_limits(&mut self, op: BinOp, sides: [ExprId; 2], types: [TyId; 2], at: Span) -> bool {
        let is_arithmetic = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
        if is_arithmetic || types[0] == types[1] || types.iter().any(|ty| self.limit_of(*ty).is_none()) {
            return false;
        }
        let [a, b] = types.map(|ty| self.p.type_name(ty));
        let [l, r] = sides.map(|e| self.source(e));
        let op = op.symbol();
        self.report("C003", format!("`{op}` compares a `{a}` with a `{b}`"), at, Some(format!("if the numbers should be compared, write `Int({l}) {op} Int({r})`")));
        true
    }

    /// The fix for a limited type where `Int` or another limited type is expected, or the other
    /// way round, also inside another type. `fit` has done all that needs no fix.
    pub(crate) fn convert_limited(&self, id: ExprId, got: TyId, want: TyId) -> Option<String> {
        // `push(edit text, c)` asks for each right character, and the search for the call is slow.
        if got == want {
            return None;
        }
        let is_limited = |ty: TyId| self.limit_of(ty).is_some();
        let (x, has_edit) = match self.ast.exprs[id as usize].kind {
            ExprKind::Edit(x) => (x, true),
            ExprKind::Take(x) => (x, false),
            _ => (id, false),
        };
        if self.is_number(got) && self.is_number(want) {
            return Some(self.convert_number(id, x, got, want));
        }
        if is_limited(want) || is_limited(got) {
            // The function must change a place of the right type.
            if has_edit {
                return None;
            }
            let inner = |ty: TyId| self.inside_option(ty).filter(|inner| self.is_number(*inner));
            return match (inner(got), inner(want)) {
                (Some(_), _) => Some(self.unwrapped(id, want)),
                (_, Some(inner)) => Some(self.option_of_number(id, x, inner)),
                _ if is_limited(want) => self.convert(id, got, INT),
                _ => self.convert(id, INT, want),
            };
        }
        if let Some(inner) = self.inside_option(want).filter(|inner| got == INT && is_limited(*inner) && !has_edit) {
            return Some(self.option_of_number(id, x, inner));
        }
        self.convert_values(id, got, want, false)
    }

    /// The fix for the number `x` where an `Option` of `inner` is expected. Nobody knows whether a
    /// number is inside the limit, and `Month.from` has an answer for both. A literal is known, so it
    /// keeps its check. `id` is `x` with its `take`.
    fn option_of_number(&self, id: ExprId, x: ExprId, inner: TyId) -> String {
        let (source, ty) = (self.source(x), self.p.type_name(inner));
        let is_literal = match self.ast.exprs[x as usize].kind {
            ExprKind::Int(_) => true,
            ExprKind::Unary { op: UnOp::Neg, operand } => matches!(self.ast.exprs[operand as usize].kind, ExprKind::Int(_)),
            _ => false,
        };
        if self.limit_of(inner).is_some() && !is_literal {
            return format!("write `{ty}.{FROM}({source})`");
        }
        let (open, close) = if self.is_operand(self.span(id)) { ("(", ")") } else { ("", "") };
        format!("write `{open}Option.Some {{ value: {ty}({source}) }}{close}`")
    }

    fn convert_number(&self, id: ExprId, x: ExprId, got: TyId, want: TyId) -> String {
        let (source, ty) = (self.source(x), self.p.type_name(want));
        if !self.is_changed_by_call(id) {
            // An earlier value gave the type to this one, and nothing around them wants it. So
            // the author did perhaps not want it either.
            let by = self.typed_by.flatten().filter(|by| want != INT && got != INT && self.stands_beside(*by, id));
            return match by {
                Some(by) => format!("write `Int({})` and `Int({source})`, or `{ty}({source})` if a `{ty}` is meant", self.source(by)),
                None => format!("write `{ty}({source})`"),
            };
        }
        if self.part != Part::Body {
            return format!("write `edit {ty}({source})`");
        }
        let name = self.variable_for_fix("number");
        // An assignment makes a limited value from an `Int` by itself.
        let back = if got != INT && want != INT { format!("{}({name})", self.p.type_name(got)) } else { name.clone() };
        self.around_call(id, &format!("write `var {name} = {ty}({source});`"), &name, &format!("`{source} = {back};`"))
    }

    /// `convert_limited` for two types that have numbers inside. Such a value is not converted,
    /// so the fix makes a new one. If the function changes it, the numbers must go back after the
    /// call: without that, the program compiles and the change is lost. `is_run` is for a parameter
    /// `[Int]`, whose type is that of a list.
    pub(crate) fn convert_values(&self, id: ExprId, got: TyId, want: TyId, is_run: bool) -> Option<String> {
        let mut limits = vec![];
        if !self.differs_in_limits(got, want, &mut limits) || limits.is_empty() {
            return None;
        }
        let x = if let ExprKind::Edit(x) | ExprKind::Take(x) = self.ast.exprs[id as usize].kind { x } else { id };
        let (source, changes) = (self.source(x), self.is_changed_by_call(id));
        let is_body = self.part == Part::Body;
        let (from, to) = (self.p.type_name(got), self.p.type_name(want));
        let numbers = |ty: TyId| match *self.p.types.get(ty as usize)? {
            Ty::List { elem } => Some((elem, None)),
            Ty::Array { elem, len } => Some((elem, Some(len))),
            _ => None,
        }
        .filter(|(elem, _)| self.is_number(*elem));
        if let (Some(a), Some(b)) = (self.inside_option(got), self.inside_option(want)) {
            if self.is_number(a) && self.is_number(b) && (is_body || !changes) {
                let v = self.new_name("v");
                let made = |of: &str, inner: TyId| {
                    // A number of the one type can be outside the limit of the other. If the number goes
                    // back after the call, `Option.None` would lose it without a word, so that keeps its check.
                    let asks = self.limit_of(inner).is_some() && !changes;
                    let inner = self.p.type_name(inner);
                    let value = if asks { format!("{inner}.{FROM}({v})") } else { format!("Option.Some {{ value: {inner}({v}) }}") };
                    format!("match {of} {{ Option.Some {{ value: {v} }} => {value}, Option.None => Option<{inner}>.None }}")
                };
                if !changes {
                    return Some(format!("write `{}`", made(&source, b)));
                }
                let name = self.variable_for_fix("option");
                return Some(self.around_call(id, &format!("write `var {name} = {};`", made(&source, b)), &name, &format!("`{source} = {};`", made(&name, a))));
            }
        }
        if self.part == Part::Example {
            return Some(format!("write a value of the type `{to}`"));
        }
        if !is_body {
            return Some(format!("a contract has no place for a copy: write a function that takes a `{from}`"));
        }
        // The code can name the value more than once.
        let is_named = place_name(self.ast, x);
        let values = self.new_name("values");
        // A name can always be read. An index, a part or a call can stop, and so can a check.
        let can_stop = limits.iter().any(|ty| self.limit_of(*ty).is_some()) || !self.way_to(x).is_some_and(|way| !way.contains(&"["));
        let before_it = |fix: String| Some(self.stays(x, can_stop).unwrap_or(fix));
        let stored = || if matches!(self.ast.exprs[x as usize].kind, ExprKind::Part { .. }) { format!("copy({source})") } else { source.clone() };
        if let (Some((a, had)), Some((b, len))) = (numbers(got), numbers(want)) {
            let (items, x_name, i) = (self.variable_for_fix("items"), self.new_name("x"), self.new_name("i"));
            let (old, new) = (self.p.type_name(a), self.p.type_name(b));
            let all = |to: &str, from: &str, ty: &str| format!("`for {x_name} in {from} {{ push(edit {to}, {ty}({x_name})); }}`");
            let before = match len {
                None => format!("copy each number: write `var {items} = list<{new}> [];` and {}", all(&items, &source, &new)),
                Some(len) => {
                    let (start, source) = if is_named { (String::new(), source.clone()) } else { (format!("`let {values} = {};`, ", stored()), values) };
                    format!("copy each number: write {start}`var {items} = [{new}({source}[0]); {len}];` and `for {i} in 0..{len} {{ {items}[{i}] = {new}({source}[{i}]); }}`")
                }
            };
            if !changes {
                return before_it(format!("{before} before it, and use `{items}`"));
            }
            let keeps_length = is_run || len.is_some();
            let is_lent = matches!(&self.ast.exprs[x as usize].kind, ExprKind::Name(n) if self.is_lent_run(n));
            if !keeps_length && is_lent {
                return Some(format!("declare `edit {source}: {from}`, because the function can change the length of its list, and then copy the numbers"));
            }
            if !keeps_length && had.is_some() {
                return before_it(format!("{before} before it, `edit {items}` here, and use `{items}` after it, because `{source}` cannot get another length"));
            }
            let back = if keeps_length {
                let end = len.map_or_else(|| format!("len({items})"), |len| len.to_string());
                // An element of a part has its place in the whole value.
                let target = match self.ast.exprs[x as usize].kind {
                    ExprKind::Part { base, from, .. } if matches!(self.ast.exprs[from as usize].kind, ExprKind::Int(0)) => format!("{}[{i}]", self.source(base)),
                    ExprKind::Part { base, from, .. } => format!("{}[{} + {i}]", self.source(base), self.source(from)),
                    _ => format!("{source}[{i}]"),
                };
                format!("`for {i} in 0..{end} {{ {target} = {old}({items}[{i}]); }}`")
            } else {
                format!("`{source} = list<{old}> [];` and {}", all(&source, &items, &old))
            };
            return Some(self.around_call(id, &before, &items, &back));
        }
        if let (Some((a, v)), Some((b, w))) = (self.p.map_parts(got), self.p.map_parts(want)) {
            let is_simple = |from: TyId, to: TyId| from == to || self.is_number(from) && self.is_number(to);
            if is_simple(a, b) && is_simple(v, w) {
                let (items, key) = (self.variable_for_fix("items"), self.new_name("key"));
                let moved = |value: String, from: TyId, to: TyId| match from == to {
                    true if self.p.is_owned(to) => format!("copy({value})"),
                    true => value,
                    false => format!("{}({value})", self.p.type_name(to)),
                };
                let all = |to: &str, of: &str, (a, b): (TyId, TyId), (v, w): (TyId, TyId)| format!("`for {key} in {of} {{ insert(edit {to}, {}, {}); }}`", moved(key.clone(), a, b), moved(format!("{of}[{key}]"), v, w));
                let (start, of) = if is_named { (String::new(), source.clone()) } else { (format!("`let {values} = {};`, ", stored()), values) };
                let empty = |key: TyId, value: TyId| format!("map<{}, {}> []", self.p.type_name(key), self.p.type_name(value));
                let before = format!("copy each key and value: write {start}`var {items} = {};` and {}", empty(b, w), all(&items, &of, (a, b), (v, w)));
                if !changes {
                    return before_it(format!("{before} before it, and use `{items}`"));
                }
                return Some(self.around_call(id, &before, &items, &format!("`{source} = {};` and {}", empty(a, v), all(&source, &items, (b, a), (w, v)))));
            }
        }
        // No short code does it: the values are inside each other.
        let back = if changes { format!(". After the call, copy the numbers back into `{source}`") } else { String::new() };
        Some(format!("make a new `{to}` with `{}(..)` around each number{back}", self.p.type_name(limits[0])))
    }

    /// The fix for a comparison of two values that only differ in the limits of their numbers.
    pub(crate) fn compare_values(&self, op: BinOp, [lhs, rhs]: [ExprId; 2], [lt, rt]: [TyId; 2]) -> Option<String> {
        if !self.differs_in_limits(lt, rt, &mut vec![]) {
            return None;
        }
        // The numbers of a literal on the right side get the type of the left side.
        let is_open = |id: ExprId| matches!(self.ast.exprs[id as usize].kind, ExprKind::List { elem: None, .. } | ExprKind::ListRepeat { elem: None, .. } | ExprKind::Map { types: None, .. } | ExprKind::Array(_) | ExprKind::Repeat { .. });
        if is_open(lhs) && !is_open(rhs) {
            return Some(format!("write `{} {} {}`, so that the numbers have the type of `{0}`", self.source(rhs), op.symbol(), self.source(lhs)));
        }
        self.convert_values(rhs, rt, lt, false)
    }

    /// Whether the two types are equal except for the limits of numbers in them. `out` gets the
    /// types of `want` at these places.
    fn differs_in_limits(&self, got: TyId, want: TyId, out: &mut Vec<TyId>) -> bool {
        if got == want {
            return true;
        }
        if self.is_number(got) && self.is_number(want) {
            out.push(want);
            return true;
        }
        let (Some(a), Some(b)) = (self.p.types.get(got as usize), self.p.types.get(want as usize)) else { return false };
        match (*a, *b) {
            (Ty::List { elem: a } | Ty::Array { elem: a, .. }, Ty::List { elem: b }) | (Ty::List { elem: a }, Ty::Array { elem: b, .. }) => self.differs_in_limits(a, b, out),
            (Ty::Array { elem: a, len }, Ty::Array { elem: b, len: other }) => len == other && self.differs_in_limits(a, b, out),
            (Ty::Map { key: a, value: v }, Ty::Map { key: b, value: w }) => self.differs_in_limits(a, b, out) && self.differs_in_limits(v, w, out),
            _ => match (self.p.copy_of(got), self.p.copy_of(want)) {
                (Some(a), Some(b)) => a.generic == b.generic && a.args.iter().zip(&b.args).all(|(a, b)| self.differs_in_limits(*a, *b, out)),
                _ => false,
            },
        }
    }

    /// The fix for an argument that the function changes: the code `before` the call, the new
    /// variable `name` as the argument, and the code that brings the change `back`.
    fn around_call(&self, id: ExprId, before: &str, name: &str, back: &str) -> String {
        let is_call = |e: ExprId| matches!(&self.ast.exprs[e as usize].kind, ExprKind::Call { args, .. } if args.contains(&id));
        // With an error, the function would end before the change is back.
        if self.ast.exprs.iter().any(|e| matches!(e.kind, ExprKind::Try(call) if is_call(call))) {
            return "first handle the error of this call with `catch` and not with `?`, because the change must come back also after an error".to_string();
        }
        let is_alone = self.ast.stmts.iter().any(|s| match s.kind {
            StmtKind::Expr(e) | StmtKind::Let { init: e, .. } | StmtKind::Assign { value: e, .. } => match self.ast.exprs[e as usize].kind {
                ExprKind::Catch { call, .. } => is_call(call),
                _ => is_call(e),
            },
            _ => false,
        });
        let call = self.ids().find(|e| is_call(*e)).expect("only an argument is changed by a call");
        let x = if let ExprKind::Edit(x) = self.ast.exprs[id as usize].kind { x } else { id };
        let stays = if is_alone { self.stays_in_statement(call, x) } else { self.stays(call, false) };
        if let Some(fix) = stays.or_else(|| self.stays_in_call(call, x)) {
            return fix;
        }
        if is_alone {
            return format!("{before} before it, `edit {name}` here, and {back} after it");
        }
        // Behind `return g(edit n);` no code would run.
        format!("{before} before it, and store the result of the call with `edit {name}` in a `let`. Then write {back}, and use the result")
    }

    fn ids(&self) -> std::ops::Range<ExprId> {
        0..self.ast.exprs.len() as ExprId
    }

    /// All expressions in `at`, without `at` itself.
    fn inside(&self, at: Span) -> impl Iterator<Item = ExprId> + use<'_, 'a> {
        self.ids().filter(move |e| is_in(self.span(*e), at) && self.span(*e) != at)
    }

    /// The fix if the code of `moved` cannot run before its statement without another result, or
    /// `None` if it can. It is the one rule for all fixes that put a part of a statement into code
    /// before it. `can_stop` says that the new code can stop the program where `moved` ran late.
    pub(crate) fn stays(&self, moved: ExprId, can_stop: bool) -> Option<String> {
        let at = self.span(moved);
        let has = |outer: ExprId| is_in(at, self.span(outer));
        let (statement, values) = self.ast.stmts.iter().map(|s| (&s.kind, header(&s.kind))).find(|(_, values)| values.iter().any(|e| has(*e)))?;
        // Where the part runs not once but never or many times, its new place must be one that the
        // author chooses. Then the next report has the code.
        let is_repeated = matches!(statement, StmtKind::While { .. })
            || self.ast.stmts.iter().any(|s| matches!(s.kind, StmtKind::If { otherwise: Some(Else::If(next)), .. } if matches!(self.ast.stmts[next as usize].kind, StmtKind::If { cond, .. } if has(cond))));
        let is_skipped = || self.ast.exprs.iter().any(|e| match &e.kind {
            ExprKind::Binary { op: BinOp::And | BinOp::Or, rhs, .. } => has(*rhs),
            ExprKind::Match { arms, .. } | ExprKind::Catch { arms, .. } => arms.iter().any(|arm| has(arm.value)),
            _ => false,
        });
        if is_repeated || is_skipped() {
            return Some(format!("first move `{}` into a statement of its own that runs exactly when it runs now, such as `let result = ..;`", self.around(moved)));
        }
        // An argument `edit x` of a call around the part gets its value after the part.
        let is_late = |e: ExprId| self.ast.exprs.iter().any(|c| matches!(&c.kind, ExprKind::Call { args, .. } if args.contains(&e)) && is_in(at, c.span));
        let target = if let StmtKind::Assign { target, .. } = statement { Some(*target) } else { None };
        let earlier: Vec<ExprId> = values.iter().flat_map(|v| self.inside(self.span(*v)).chain([*v])).filter(|e| self.span(*e).end <= at.start && Some(*e) != target).filter(|e| !matches!(self.ast.exprs[*e as usize].kind, ExprKind::Edit(_)) || !is_late(*e)).collect();
        let own: Vec<ExprId> = self.inside(at).chain([moved]).collect();
        let is_ended = |all: &[ExprId]| all.iter().any(|e| matches!(self.ast.exprs[*e as usize].kind, ExprKind::Try(_) | ExprKind::Fail(_)));
        let is_seen = |all: &[ExprId]| is_ended(all) || all.iter().any(|e| self.is_console(*e));
        let changes = |all: &[ExprId], others: &[ExprId]| all.iter().any(|e| matches!(self.ast.exprs[*e as usize].kind, ExprKind::Edit(x) if others.iter().any(|o| self.overlaps(x, *o))));
        let is_changing = own.iter().any(|e| matches!(self.ast.exprs[*e as usize].kind, ExprKind::Edit(_)));
        let must_wait = changes(&earlier, &own) || changes(&own, &earlier) || is_seen(&earlier) && (is_seen(&own) || can_stop) || is_ended(&earlier) && is_changing;
        must_wait.then(|| self.store_earlier(moved))
    }

    fn store_earlier(&self, part: ExprId) -> String {
        format!("first store each value of this statement that runs before `{}` in a `let`, in their order, because one of them must run first", self.around(part))
    }

    /// The source of the part, or of the call or the comparison that gets it: an owned value itself
    /// cannot move to another statement.
    fn around(&self, part: ExprId) -> String {
        let outer = self.ids().find(|e| match &self.ast.exprs[*e as usize].kind {
            ExprKind::Call { args, .. } => args.contains(&part),
            ExprKind::Binary { lhs, rhs, .. } => [*lhs, *rhs].contains(&part),
            _ => false,
        });
        let is_call = matches!(self.ast.exprs[part as usize].kind, ExprKind::Call { .. });
        self.source(outer.filter(|_| !is_call).unwrap_or(part))
    }

    /// The fix for a call whose argument `edit x` cannot become a copy that comes back after the call.
    fn stays_in_call(&self, call: ExprId, x: ExprId) -> Option<String> {
        let (source, place) = (self.source(x), self.span(x));
        if self.inside(place).any(|e| matches!(self.ast.exprs[e as usize].kind, ExprKind::Call { .. })) {
            return Some(format!("first store the index in a `let`, because the call in `{source}` must run only once"));
        }
        // The names in an index have another value when the change comes back.
        for e in self.inside(self.span(call)) {
            let ExprKind::Edit(other) = self.ast.exprs[e as usize].kind else { continue };
            if other == x {
                continue;
            }
            let is_in_index = self.inside(place).any(|name| self.overlaps(other, name));
            if is_in_index && self.span(other).start > place.start {
                return Some(format!("first store the index in a `let`, because this call changes a name in the index of `{source}`"));
            }
            if is_in_index || self.overlaps(other, x) {
                return Some(self.store_earlier(call));
            }
        }
        // A case runs before the change is back.
        let cases = self.ast.exprs.iter().find_map(|e| if let ExprKind::Catch { call: c, arms } = &e.kind { Some(arms).filter(|_| *c == call) } else { None });
        let is_early = |arm: &ExprArm| self.inside(self.span(arm.value)).chain([arm.value]).any(|e| matches!(self.ast.exprs[e as usize].kind, ExprKind::Fail(_)) || self.overlaps(e, x));
        cases.is_some_and(|arms| arms.iter().any(is_early)).then(|| format!("first let each case of this `catch` only give a value, without `{source}` and without `fail`, and do the rest in the statements after it, because the change must come back first"))
    }

    /// The fix for a call that is the whole value of its statement, if the target of the assignment is a
    /// part of what comes back or of the way to it.
    fn stays_in_statement(&self, call: ExprId, x: ExprId) -> Option<String> {
        let at = self.span(call);
        let target = self.ast.stmts.iter().find_map(|s| if let StmtKind::Assign { target, value } = s.kind { Some(target).filter(|_| is_in(at, self.span(value))) } else { None })?;
        let is_met = |changed: ExprId| self.overlaps(changed, x) || self.inside(self.span(x)).any(|name| self.overlaps(changed, name));
        // The index of the target runs before the copy is needed.
        if self.inside(self.span(target)).any(|e| matches!(self.ast.exprs[e as usize].kind, ExprKind::Edit(other) if is_met(other))) {
            return Some(self.store_earlier(call));
        }
        is_met(target).then(|| "first store the result of this call in a `let`, and assign it in the next statement, because the change comes back after this statement".to_string())
    }

    /// Whether a change of the place `a` can be seen in the place `b`. Two fields of one variable are
    /// apart, and two elements may be the same.
    fn overlaps(&self, a: ExprId, b: ExprId) -> bool {
        let (Some(way), Some(other)) = (self.way_to(a), self.way_to(b)) else { return false };
        // `s` in `s.m` is a place too, but the statement only reads `s.m`.
        let is_base = || self.ast.exprs.iter().any(|e| matches!(e.kind, ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Part { base, .. } if base == b));
        way.iter().zip(&other).all(|(a, b)| a == b) && !is_base()
    }

    /// The variable, the fields and a `[` for each index. `None` for what is no place.
    fn way_to(&self, id: ExprId) -> Option<Vec<&str>> {
        let (base, step) = match &self.ast.exprs[id as usize].kind {
            ExprKind::Name(name) => return Some(vec![name]),
            ExprKind::Field { base, name } => (*base, &name.name[..]),
            ExprKind::Index { base, .. } | ExprKind::Part { base, .. } => (*base, "["),
            _ => return None,
        };
        let mut way = self.way_to(base)?;
        way.push(step);
        Some(way)
    }

    /// Whether others can see when this call runs.
    fn is_console(&self, id: ExprId) -> bool {
        let ExprKind::Call { callee, .. } = &self.ast.exprs[id as usize].kind else { return false };
        match self.sym(&callee.name) {
            Some(Sym::Func(f)) => self.p.funcs[f as usize].uses_console,
            _ => callee.name == "wait_byte",
        }
    }

    /// Whether `id` is an argument that the function changes for its caller, also if the word
    /// `edit` is missing. Only used for reports, so a search is fast enough.
    fn is_changed_by_call(&self, id: ExprId) -> bool {
        self.ast.exprs.iter().any(|e| {
            let ExprKind::Call { callee, args } = &e.kind else { return false };
            let Some(n) = args.iter().position(|arg| *arg == id) else { return false };
            match self.sym(&callee.name) {
                Some(Sym::Func(f)) => self.p.funcs[f as usize].params.get(n).is_some_and(Local::is_edit),
                _ => n == 0 && callee.name == "wait_byte",
            }
        })
    }

    /// Whether both are values of one literal, cases of one `match`, or arguments of one call, so
    /// that they have the same type at the same depth.
    fn stands_beside(&self, a: ExprId, b: ExprId) -> bool {
        let both = |ids: &[ExprId]| ids.contains(&a) && ids.contains(&b);
        a != b && self.ast.exprs.iter().any(|e| match &e.kind {
            ExprKind::List { items, .. } | ExprKind::Array(items) => both(items),
            ExprKind::Map { entries, .. } => both(entries),
            ExprKind::Call { args, .. } => both(args) && !matches!(self.ast.exprs[a as usize].kind, ExprKind::Edit(_)),
            ExprKind::Match { arms, .. } => both(&arms.iter().map(|arm| arm.value).collect::<Vec<_>>()),
            _ => false,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn limit(test: Test) -> LimitDef {
        let mut limit = LimitDef::open("L", Span { start: 0, end: 0 }, 5);
        assert!(limit.set(test).is_ok());
        limit
    }

    fn compare(op: BinOp, n: i64) -> Test {
        Test::Compare(op, Num::Own, Num::Int(n))
    }

    #[test]
    fn ranges_of_comparisons_are_exact() {
        let of = |test: Test| test.ranges(true);
        assert_eq!(of(compare(BinOp::Ne, 3)), (vec![(i64::MIN, 2), (4, i64::MAX)], true));
        assert_eq!(of(compare(BinOp::Lt, i64::MIN)), (vec![], true));
        let both = |a, b| Test::Both(Box::new(a), Box::new(b));
        let either = |a, b| Test::Either(Box::new(a), Box::new(b));
        let month = both(compare(BinOp::Ge, 1), compare(BinOp::Le, 12));
        assert_eq!(of(month.clone()), (vec![(1, 12)], true));
        assert_eq!(of(Test::Not(Box::new(month.clone()))), (vec![(i64::MIN, 0), (13, i64::MAX)], true));
        assert_eq!(of(either(month, compare(BinOp::Eq, 13))), (vec![(1, 13)], true));
        assert_eq!(of(Test::Compare(BinOp::Lt, Num::Int(5), Num::Own)), (vec![(6, i64::MAX)], true));
    }

    #[test]
    fn near_gives_the_closest_number() {
        let even = Test::Compare(BinOp::Eq, Num::Calc(BinOp::Rem, Box::new(Num::Own), Box::new(Num::Int(7))), Num::Int(3));
        let limit = limit(Test::Both(Box::new(even), Box::new(compare(BinOp::Gt, 100))));
        assert_eq!([0, 101, 102, 106, 1000].map(|n| limit.near(n)), [101, 101, 101, 108, 997]);
        assert!(limit.holds(limit.near(i64::MAX)) && limit.holds(limit.near(i64::MIN)));
        assert!(!limit.samples().is_empty());
    }

    #[test]
    fn a_small_range_is_looked_at_completely() {
        let square = Num::Calc(BinOp::Mul, Box::new(Num::Own), Box::new(Num::Own));
        let small = Test::Both(Box::new(compare(BinOp::Ge, 0)), Box::new(compare(BinOp::Le, 1000)));
        let limit = limit(Test::Both(Box::new(small), Box::new(Test::Compare(BinOp::Gt, square, Num::Int(900)))));
        assert_eq!((limit.low, limit.high), (31, 1000));
        assert!(limit.samples().iter().all(|n| limit.holds(*n)));
    }
}
