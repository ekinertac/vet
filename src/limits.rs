// The limit of a type such as `type Month = Int where self >= 1 && self <= 12;`: its condition as
// a small tree, the only place that decides whether a number is inside, its range, and the C text
// of the same test.
//
// Called by: `types.rs` (`declare_limits`, and the check of a literal), the interpreter and
// `inputs.rs` (`holds`, `near`), `emit_c.rs` (`to_c`), and everything that shows a limit.
// Depends on: `ast.rs` (the condition as written), `consts.rs` (the values of constants), `types.rs`
// (`Checker`) and `typed.rs`.
//
// Constraints:
// - `LimitDef::holds` is the meaning of a limit. The C text of `to_c` must decide the same for each
//   number, and `tests/limits.rs` compares both.
// - The constants of the condition are numbers in the tree. So a change of a constant changes the
//   tree, its C text and its name there, also if the constant stands in another file.
// - An overflow or a division by zero means that the number is outside, as the condition has no
//   value then. `&&` and `||` skip the right side as in every other place of Vet.
// - The range is calculated only here (`ranges`, `low`, `high`). It is exact for comparisons of
//   `self` with constants. For anything else, such as `self % 2 == 0`, it can have numbers that are
//   outside, but it never misses one that is inside. The size of a value in memory may depend on
//   it, so this must stay true.

use crate::ast::{BinOp, ExprId, ExprKind, Ident, Item, LimitDecl, TypeKind, UnOp};
use crate::consts::type_of;
use crate::emit_c::int_text;
use crate::lexer::Span;
use crate::types::{similar, Checker, Sym};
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

    /// The C text of a function `NAME(self, site)` that gives the number back or stops with the
    /// report of the site, and its name. Equal conditions have equal names, and the name has no
    /// number of a type, so `parts.rs` leaves it as it is.
    pub(crate) fn to_c(&self) -> (String, String) {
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
            let mut next = 0;
            let result = test_to_c(&self.test, &mut next, &mut out);
            out.push_str(&format!("  return {result};\n}}\n"));
            "NAME_holds(self)".to_string()
        };
        let text = format!("static inline int64_t NAME(int64_t self, const vet_site *site) {{\n  if (VET_RARE(!({test}))) vet_bug_index(site, self);\n  return self;\n}}\n");
        let text = if out.is_empty() { text } else { format!("static inline bool NAME_holds(int64_t self) {{\n{out}{text}") };
        let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
        let name = format!("lim_x{hash:016x}");
        (text.replace("NAME", &name), name)
    }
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
                Err(Useless::NothingFound) => self.report("C003", format!("no number was found that is inside this limit: {text}"), at, Some("add a range to the condition, such as `self >= 0 && self <= 1000`".to_string())),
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
    /// The variable of an `edit` keeps its type, because the called function changes it.
    pub(crate) fn fit(&mut self, e: ExprId, got: TyId, want: Option<TyId>) -> TyId {
        let Some(want) = want.filter(|want| *want != got) else { return got };
        if got == INT && self.limit_of(want).is_some() && !matches!(self.p.exprs[e as usize].kind, TExprKind::Edit { .. }) {
            self.check_limit(e, want, self.p.exprs[e as usize].span);
            return want;
        }
        if want == INT && self.limit_of(got).is_some() && !matches!(self.p.exprs[e as usize].kind, TExprKind::Edit { .. }) {
            self.p.exprs[e as usize].ty = INT;
            return INT;
        }
        got
    }

    /// The type `Int` for a limited value that is only read.
    pub(crate) fn read_as_int(&mut self, e: ExprId, got: TyId) -> TyId {
        self.fit(e, got, Some(INT).filter(|_| self.limit_of(got).is_some()))
    }

    /// Turns the Int `e` into a value of the limited type `ty`. A number that is known now has its
    /// check now. The check takes the place of `e` in the tree, so who knows its number has it.
    fn check_limit(&mut self, e: ExprId, ty: TyId, at: Span) {
        let old = &mut self.p.exprs[e as usize];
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

    /// `Month(x)` for an `Int` or a limited value, and `Int(m)` for a limited value. `None` for
    /// any other call.
    pub(crate) fn limit_call(&mut self, callee: &Ident, args: &[ExprId], values: &[(ExprId, TyId)], at: Span) -> Option<ExprId> {
        let name = &callee.name;
        let to_int = name == "Int";
        let want = match self.sym(name) {
            Some(Sym::Limit(i)) => self.p.limits[i as usize].ty,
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
        let is_number = got == INT || self.limit_of(got).is_some();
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
        if got != want {
            self.read_as_int(e, got);
            if want != INT {
                self.check_limit(e, want, at);
            }
        }
        Some(e)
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
        let is_limited = |ty: TyId| self.limit_of(ty).is_some();
        let is_number = |ty: TyId| ty == INT || is_limited(ty);
        let source = self.source(id);
        let as_want = |value: &str| format!("{}({value})", self.p.type_name(want));
        if is_number(got) && is_number(want) {
            let ExprKind::Edit(x) = self.ast.exprs[id as usize].kind else { return Some(format!("write `{}`", as_want(&source))) };
            let (x, name) = (self.source(x), self.new_name("number"));
            return Some(format!("write `var {name} = {};` before it, `edit {name}` here, and `{x} = {};` after it", as_want(&x), self.passed(&name, got, want)));
        }
        if is_limited(want) {
            return match self.inside_option(got) {
                Some(inner) if is_number(inner) => Some(self.unwrapped(id, want)),
                _ => self.convert(id, got, INT),
            };
        }
        if is_limited(got) {
            return match self.inside_option(want) {
                Some(inner) if is_number(inner) => Some(format!("write `Option.Some {{ value: {}({source}) }}`", self.p.type_name(inner))),
                _ => self.convert(id, INT, want),
            };
        }
        if let (Some(a), Some(b)) = (self.inside_option(got), self.inside_option(want)) {
            let differs = a != b && is_number(a) && is_number(b);
            return differs.then(|| {
                let (inner, v) = (self.p.type_name(b), self.new_name("v"));
                format!("write `match {source} {{ Option.Some {{ value: {v} }} => Option.Some {{ value: {inner}({v}) }}, Option.None => Option<{inner}>.None }}`")
            });
        }
        if let Some(inner) = self.inside_option(want).filter(|inner| got == INT && is_limited(*inner)) {
            return Some(format!("write `Option.Some {{ value: {}({source}) }}`", self.p.type_name(inner)));
        }
        let what = match (self.p.types.get(got as usize)?, self.p.types.get(want as usize)?) {
            (Ty::List { elem: a }, Ty::List { elem: b }) if a != b && is_number(*a) && is_number(*b) => {
                let (items, x) = (self.new_name("items"), self.new_name("x"));
                let from = self.ast.exprs.get(id as usize).map(|e| if let ExprKind::Edit(x) = e.kind { self.source(x) } else { source.clone() })?;
                let elem = self.p.type_name(*b);
                return Some(format!("copy each number: write `var {items} = list<{elem}> [];` and `for {x} in {from} {{ push(edit {items}, {elem}({x})); }}` before it, and use `{items}`"));
            }
            (Ty::Array { elem: a, len }, Ty::Array { elem: b, len: other }) if a != b && len == other && is_number(*a) && is_number(*b) => {
                let (items, i) = (self.new_name("items"), self.new_name("i"));
                let elem = self.p.type_name(*b);
                return Some(format!("copy each number: write `var {items} = [{elem}({source}[0]); {len}];` and `for {i} in 0..{len} {{ {items}[{i}] = {elem}({source}[{i}]); }}` before it, and use `{items}`"));
            }
            (Ty::Map { key: a, value: v }, Ty::Map { key: b, value: w }) if (a != b && is_number(*a) && is_number(*b)) || (v != w && is_number(*v) && is_number(*w)) => "copy each key and value into a new map in a loop",
            _ => return None,
        };
        Some(what.to_string())
    }

    /// The name with a conversion to `to`, if it needs one: an assignment makes a limited value
    /// from an `Int` by itself.
    fn passed(&self, name: &str, to: TyId, from: TyId) -> String {
        if to != INT && from != INT { format!("{}({name})", self.p.type_name(to)) } else { name.to_string() }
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
