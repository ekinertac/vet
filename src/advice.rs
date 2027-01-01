// The text of each fix that tells the reader to store a part of a statement in a `let`, or
// to write other code before the statement.
//
// Called by: `own.rs` (C018) and `verify.rs` (bugs behind an `edit` or a `take`, and a part
// that cuts a character).
// Depends on: `rules.rs` to walk over the tree, which must be complete: `own.rs` asks
// only when it has walked all functions. `own.rs` for `changes` and places.
//
// Constraint: an agent follows a fix literally. A `let` before the statement runs once in
// each case, but a part of a `while` condition runs in each round, and one behind `else
// if`, `&&`, `||` or a case may not run at all. So the text says where the `let` goes.

// A `let` also runs before all other parts of the statement. `before` finds the earlier parts
// whose order with the stored one matters, because they need a `let` too.

use crate::ast::BinOp;
use crate::lexer::{one_line, Span};
use crate::own::{changes, has_path, place_of};
use crate::rules::{children, parts, uses_local};
use crate::typed::*;

/// The fix for a C018: store the expression at `at` in a `let`, and before it each earlier
/// part of the statement that must keep its place. `what` is the text for the expression.
pub(crate) fn store_in_order(p: &Program, at: Span, what: String) -> String {
    let Some((part, _)) = p.exprs_near(at).find(|(_, e)| e.span == at) else { return store(spot(p, at), &[what], "") };
    // The result of a call with `?` is what is behind the `?`.
    let way = p.exprs_near(at).find(|(_, e)| matches!(e.kind, TExprKind::Try { call, .. } if call == part));
    let part = way.map_or(part, |(id, _)| id);
    let spot_of = |e: ExprId| spot(p, p.exprs[e as usize].span);
    let text = |e: ExprId| {
        let source = one_line(&p.text[p.exprs[e as usize].span.start as usize..p.exprs[e as usize].span.end as usize]);
        let is_place = place_of(p, e).is_some() && p.is_owned(p.exprs[e as usize].ty);
        if is_place { format!("`copy({source})`") } else { format!("`{source}`") }
    };
    let spot = spot_of(part);
    // What decides whether the part runs is the condition of the `if` around the `let`.
    let decides = |id: ExprId| p.exprs_near(at).any(|(_, e)| match e.kind {
        TExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, .. } => lhs == id,
        TExprKind::Match { scrutinee: first, .. } | TExprKind::Catch { call: first, .. } => first == id,
        _ => false,
    });
    let earlier: Vec<ExprId> = before(p, part).into_iter().filter(|e| !decides(*e)).collect();
    let (outer, inner): (Vec<ExprId>, Vec<ExprId>) = earlier.into_iter().partition(|e| spot_of(*e).skips < spot.skips);
    let names: Vec<String> = inner.into_iter().map(text).chain([what]).collect();
    if outer.is_empty() {
        return store(spot, &names, "");
    }
    let (start, place, end) = around(Spot { header: spot.header, skips: 0 });
    let place = if start.is_empty() { " first" } else { place };
    let outer: Vec<String> = outer.into_iter().map(text).collect();
    let each = |names: &[String]| if names.len() > 1 { " each, in this order," } else { "" };
    let runs = if names.len() > 1 { "they run only when they run now" } else { "it runs only when it runs now" };
    format!("{start}store {} in a `let`{}{place}, then {} in a `let`{} inside an `if`, so that {runs}{end}", outer.join(" and "), each(&outer), names.join(" and "), each(&names))
}

/// The earlier parts of the statement that must run before `part`, in their order: they
/// change what it reads, read what it changes, or both can be seen from outside.
fn before(p: &Program, part: ExprId) -> Vec<ExprId> {
    let mut all = vec![];
    let at = p.exprs[part as usize].span;
    let _ = p.stmts_near(at).any(|(s, _)| runs_before(p, &parts(p, s).0, false, part, &mut all));
    // The start of a path is no value that runs, and an argument `edit x` or `take x` stays
    // where it is. Their indexes run in their turn.
    let is_base = |id: ExprId| p.exprs_near(at).any(|(_, e)| matches!(e.kind, TExprKind::Index { base, .. } | TExprKind::Key { base, .. } | TExprKind::Part { base, .. } | TExprKind::Field { base, .. } if base == id));
    let all = all.into_iter().flat_map(|e| match p.exprs[e as usize].kind {
        TExprKind::Edit { .. } => children(p, e),
        TExprKind::Take(x) if place_of(p, x).is_some() => vec![],
        _ if is_base(e) && place_of(p, e).is_some() => indexes(p, e),
        _ => vec![e],
    });
    let changes_in = |by: ExprId, e: ExprId| changes(p, by, false).iter().any(|c| uses_local(p, e, c.place.local));
    let must_stay = |a: ExprId, b: ExprId| changes_in(a, b) || changes_in(b, a) || is_seen(p, a) && is_seen(p, b);
    let mut stored = vec![part];
    for e in all.collect::<Vec<_>>().into_iter().rev() {
        if stored.iter().any(|later| must_stay(e, *later)) {
            stored.insert(0, e);
        }
    }
    stored.pop();
    stored
}

/// The indexes in a path, from left to right.
fn indexes(p: &Program, id: ExprId) -> Vec<ExprId> {
    match p.exprs[id as usize].kind {
        TExprKind::Field { base, .. } => indexes(p, base),
        TExprKind::Index { base, index } | TExprKind::Key { base, key: index } => [indexes(p, base), vec![index]].concat(),
        TExprKind::Part { base, from, to } => [indexes(p, base), vec![from, to]].concat(),
        _ => vec![],
    }
}

/// Whether running the expression can print or pass on an error, so that its place among
/// others can be seen.
pub(crate) fn is_seen(p: &Program, e: ExprId) -> bool {
    let is_it = match &p.exprs[e as usize].kind {
        TExprKind::Call { func, .. } => p.funcs[*func as usize].uses_console,
        TExprKind::Try { .. } | TExprKind::Fail(_) => true,
        _ => false,
    };
    is_it || children(p, e).into_iter().any(|c| is_seen(p, c))
}

/// Whether this is an argument `edit x` or `edit x.name`, without an index that runs in its
/// turn.
pub(crate) fn gets_whole(p: &Program, e: ExprId) -> bool {
    matches!(&p.exprs[e as usize].kind, TExprKind::Edit { place, init: None } if has_path(place))
}

/// Finds `id` in these expressions, at any depth, and adds what surely runs before it. With
/// `is_choice`, the expressions after the first one are cases, and only one of them runs.
pub(crate) fn runs_before(p: &Program, exprs: &[ExprId], is_choice: bool, id: ExprId, out: &mut Vec<ExprId>) -> bool {
    for (i, e) in exprs.iter().enumerate() {
        let mark = out.len();
        out.extend(&exprs[..if is_choice { i.min(1) } else { i }]);
        let has_cases = matches!(p.exprs[*e as usize].kind, TExprKind::Match { .. } | TExprKind::Catch { .. });
        let mut inside = children(p, *e);
        // A call gets the variable of an `edit` after all other arguments (O8.1).
        inside.sort_by_key(|c| gets_whole(p, *c));
        if *e == id || runs_before(p, &inside, has_cases, id, out) {
            return true;
        }
        out.truncate(mark);
    }
    false
}

#[derive(Clone, Copy, PartialEq)]
enum Header {
    /// A `let` before the statement runs as often as the part.
    Once,
    While,
    ElseIf,
}

/// Where a part of a statement runs.
#[derive(Clone, Copy)]
pub(crate) struct Spot {
    header: Header,
    /// How many operators and cases around the part decide whether it runs.
    pub skips: usize,
}

/// `at` is the span of an expression.
pub(crate) fn spot(p: &Program, at: Span) -> Spot {
    for (id, s) in p.stmts_near(at) {
        // Only the expressions of the statement itself, without its blocks.
        let Some(skips) = skips(p, &parts(p, id).0, at) else { continue };
        let header = match s.kind {
            TStmtKind::While { .. } => Header::While,
            // The tree has the same form for `else { if .. }`.
            TStmtKind::If { .. } if p.text[..s.span.start as usize].trim_end().ends_with("else") => Header::ElseIf,
            _ => Header::Once,
        };
        return Spot { header, skips };
    }
    // In a clause of a contract.
    Spot { header: Header::Once, skips: 0 }
}

/// `None` when none of these expressions holds the span.
fn skips(p: &Program, exprs: &[ExprId], at: Span) -> Option<usize> {
    let holds = |e: &ExprId| {
        let span = p.exprs[*e as usize].span;
        span.start <= at.start && at.end <= span.end
    };
    let mut e = *exprs.iter().find(|e| holds(e))?;
    let mut count = 0;
    while p.exprs[e as usize].span != at {
        let inside = children(p, e);
        let Some(i) = inside.iter().position(holds) else { break };
        let is_choice = matches!(p.exprs[e as usize].kind, TExprKind::Binary { op: BinOp::And | BinOp::Or, .. } | TExprKind::Match { .. } | TExprKind::Catch { .. });
        // The first part always runs.
        count += usize::from(is_choice && i > 0);
        e = inside[i];
    }
    Some(count)
}

/// The text before, at and after the place of new code that must run as often as the part.
fn around(spot: Spot) -> (&'static str, &'static str, &'static str) {
    match (spot.header, spot.skips > 0) {
        (Header::Once, false) => ("", "", ""),
        (Header::Once, true) => ("", " inside an `if`", ""),
        (Header::While, is_skipped) => {
            let place = if is_skipped { " inside an `if` in the body" } else { " at the start of the body" };
            ("use `while true {`, ", place, ", and `break` when the condition is false")
        }
        (Header::ElseIf, is_skipped) => {
            let place = if is_skipped { " inside an `if` in that `else`" } else { " inside that `else`" };
            ("write `else { if .. }`, and ", place, "")
        }
    }
}

/// `code` is what to write before the statement of the part, and `then` what to do after it.
pub(crate) fn write(spot: Spot, code: &str, then: &str) -> String {
    let (before, place, after) = around(spot);
    let place = if before.is_empty() && place.is_empty() { " first" } else { place };
    let only = if spot.skips > 0 { ", so that it runs only when the part runs now" } else { "" };
    format!("{before}write `{code}`{place}{only}, and {then}{after}")
}

/// `names` are the parts in their order, and `rest` begins with a comma or is empty.
pub(crate) fn store(spot: Spot, names: &[String], rest: &str) -> String {
    let is_many = names.len() > 1;
    let (before, mut place, after) = around(spot);
    if before.is_empty() && place.is_empty() && !is_many && !rest.starts_with(", and") {
        place = " first";
    }
    let each = match (is_many, place.is_empty()) {
        (false, _) => "",
        (true, true) => " each, in this order",
        (true, false) => " each, in this order,",
    };
    let only = match (spot.skips > 0, is_many) {
        (false, _) => "",
        (true, false) => ", so that it runs only when it runs now",
        (true, true) => ", so that they run only when they run now",
    };
    format!("{before}store {} in a `let`{each}{place}{only}{rest}{after}", names.join(" and "))
}
