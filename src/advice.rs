// The text of each fix that tells the reader to store a part of a statement in a `let`, or
// to write other code before the statement.
//
// Called by: `own.rs` (C018) and `verify.rs` (bugs behind an `edit` or a `take`, and a part
// that cuts a character).
// Depends on: `rules.rs` to walk over the tree, which must be complete: `own.rs` asks
// only when it has walked all functions.
//
// Constraint: an agent follows a fix literally. A `let` before the statement runs once in
// each case, but a part of a `while` condition runs in each round, and one behind `else
// if`, `&&`, `||` or a case may not run at all. So the text says where the `let` goes.

use crate::ast::BinOp;
use crate::lexer::Span;
use crate::rules::{children, parts};
use crate::typed::*;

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
    for (id, s) in p.stmts.iter().enumerate() {
        // Only the expressions of the statement itself, without its blocks.
        let Some(skips) = skips(p, &parts(p, id as StmtId).0, at) else { continue };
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
