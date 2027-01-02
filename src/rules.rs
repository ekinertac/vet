// Rules about whole functions, checked on the typed tree: missing cases (C004),
// errors (C005, C006), effects (C007), unused declarations (C008), missing
// `return` (C011), `?` or `catch` that has nothing to handle (C003), and a `main` that
// gets the input and also waits for keys (C015).
//
// Called by: `types.rs`, at the end of `check_types`. `own.rs` runs after it.
// Other stages use `children`, `parts` and `uses_local` to walk over the tree.
// Depends on: `typed.rs` (the tree), `report.rs`, `builtin_name` of `builtins.rs`, and one
// advice of `parser.rs`.
//
// Constraints:
// - Also runs on programs with errors, so one run reports as much as possible.
//   Then the tree has `Hole` nodes and the type `UNKNOWN`, and `Func::errors`
//   can hold `UNKNOWN`. A rule stays silent when a hole could be the reason, but
//   the expressions inside a hole follow all rules.
// - A function that forgot a clause gets the report, and its callers do not:
//   `Facts` holds what a function really does next to what it declares.
// - An effect or error that arrives only through a callee counts as used. A call
//   of the function itself does not count, because it proves nothing.
// - The order of the reports is not fixed here; `check_types` sorts them.

use crate::builtins::builtin_name;
use crate::parser::BYTES_OF_INPUT;
use crate::report::Report;
use crate::lexer::Span;
use crate::typed::*;
use std::collections::HashSet;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// A call of `print`, `write`, `print_error` or `wait_byte`.
    Print,
    /// A call with neither `?` nor `catch`.
    Bare(u32),
    Try(u32),
    Catch(u32),
    /// `fail` with this error.
    Fail(u32),
}

/// One place where a function has an effect or meets an error.
struct Use {
    kind: Kind,
    /// The whole expression, so for `Try` and `Catch` not only the call.
    expr: ExprId,
}

impl Use {
    fn callee(&self) -> Option<u32> {
        match self.kind {
            Kind::Bare(f) | Kind::Try(f) | Kind::Catch(f) => Some(f),
            Kind::Print | Kind::Fail(_) => None,
        }
    }
}

#[derive(Default)]
struct Found {
    uses: Vec<Use>,
    hole: bool,
}

/// What a function does, declared or not.
struct Facts {
    prints: bool,
    /// Also the errors of bare calls: the writer can still add `?` there, so the
    /// callers must not hear that this function cannot fail.
    raises: Vec<u32>,
}

struct Rules<'a> {
    p: &'a Program,
    func: &'a Func,
    /// The file of `func`: the names in the reports are for its reader.
    viewer: u32,
    facts: &'a [Facts],
    reports: &'a mut Vec<Report>,
}

pub fn check_rules(p: &Program) -> Vec<Report> {
    let bodies: Vec<Found> = p.funcs.iter().map(|f| {
        let mut found = Found::default();
        find_in_block(p, &f.body, &mut found);
        found
    }).collect();
    let facts = facts(p, &bodies);
    let mut reports = vec![];
    // A stub was right when its body was here, and then `Facts` has only what it declares too.
    for (i, func) in p.funcs.iter().enumerate().filter(|(_, f)| !f.is_stub) {
        let mut r = Rules { p, func, viewer: p.file_at(func.span.start), facts: &facts, reports: &mut reports };
        for e in contracts(func) {
            let mut found = Found::default();
            find_in_expr(p, e, &mut found);
            r.cases_in_expr(e);
            r.handlers(&found);
        }
        for e in &func.examples {
            r.example(e);
        }
        r.cases_in_block(&func.body);
        r.handlers(&bodies[i]);
        r.errors(&bodies[i]);
        r.effects(i as u32, &bodies[i]);
        r.one_reader();
        r.unused_errors(i as u32, &bodies[i]);
        // A `main` with another result than `Int` has its C015 already.
        if func.ret != UNIT && (func.name != "main" || func.ret == INT) && !ends(p, &func.body) {
            let place = match func.body.last().map(|s| &p.stmts[*s as usize].kind) {
                Some(TStmtKind::If { .. }) => "after the last `if`",
                Some(TStmtKind::Match { .. }) => "after the last `match`",
                Some(TStmtKind::While { .. } | TStmtKind::For { .. } | TStmtKind::ForEach { .. }) => "after the last loop",
                _ => "at the end of the body",
            };
            r.report("C011", format!("`{}` can reach its end without a `return`", func.name), func.span, Some(format!("add a `return` {place}")));
        }
    }
    reports
}

/// Completes `Func::waits`, which the checker has set only for a function with its own call of
/// `wait_byte`, and for a stub that does it somewhere. Most programs have none, and then nothing looks
/// at the calls.
pub(crate) fn find_waiting(p: &mut Program) {
    let mut open: Vec<u32> = (0..p.funcs.len() as u32).filter(|f| p.funcs[*f as usize].waits).collect();
    if open.is_empty() {
        return;
    }
    let mut callers: Vec<Vec<u32>> = vec![vec![]; p.funcs.len()];
    for (caller, f) in p.funcs.iter().enumerate() {
        for called in f.exprs.clone().filter_map(|e| callee(p, e)) {
            callers[called as usize].push(caller as u32);
        }
    }
    while let Some(called) = open.pop() {
        for caller in &callers[called as usize] {
            if !std::mem::replace(&mut p.funcs[*caller as usize].waits, true) {
                open.push(*caller);
            }
        }
    }
}

/// Follows calls until nothing new is found.
// shortcut: one pass per level of a call chain, fine under ~10k functions; use a work list if this grows.
fn facts(p: &Program, bodies: &[Found]) -> Vec<Facts> {
    let mut facts: Vec<Facts> = p.funcs.iter().zip(bodies).map(|(f, b)| {
        let mut raises: Vec<u32> = f.errors.iter().copied().filter(|e| *e != UNKNOWN).collect();
        for u in &b.uses {
            if let Kind::Fail(e) = u.kind {
                if !raises.contains(&e) {
                    raises.push(e);
                }
            }
        }
        Facts { prints: f.uses_console || b.uses.iter().any(|u| u.kind == Kind::Print), raises }
    }).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (i, b) in bodies.iter().enumerate() {
            for u in &b.uses {
                let Some(callee) = u.callee() else { continue };
                if facts[callee as usize].prints && !facts[i].prints {
                    facts[i].prints = true;
                    changed = true;
                }
                if matches!(u.kind, Kind::Try(_) | Kind::Bare(_)) && callee as usize != i {
                    for e in facts[callee as usize].raises.clone() {
                        if !facts[i].raises.contains(&e) {
                            facts[i].raises.push(e);
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    facts
}

// ---------------------------------------------------------------- walking

/// The expressions directly inside an expression, in source order.
pub(crate) fn children(p: &Program, id: ExprId) -> Vec<ExprId> {
    match &p.exprs[id as usize].kind {
        TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Bool(_) | TExprKind::Text(_) | TExprKind::Local(_) | TExprKind::Result | TExprKind::Old(_) => vec![],
        TExprKind::Array(items) | TExprKind::List(items) | TExprKind::Map(items) | TExprKind::Hole(items) => items.clone(),
        TExprKind::Repeat { elem, .. } => vec![*elem],
        TExprKind::ListRepeat { elem, count } => vec![*elem, *count],
        TExprKind::Struct { fields, .. } | TExprKind::Variant { fields, .. } => fields.iter().map(|f| f.value).collect(),
        TExprKind::Unary { operand, .. } | TExprKind::Limit { value: operand, .. } => vec![*operand],
        TExprKind::Binary { lhs, rhs, .. } => vec![*lhs, *rhs],
        TExprKind::Field { base, .. } => vec![*base],
        TExprKind::Index { base, index } | TExprKind::Key { base, key: index } => vec![*base, *index],
        TExprKind::Part { base, from, to } => vec![*base, *from, *to],
        TExprKind::Call { args, .. } | TExprKind::Builtin { args, .. } => args.clone(),
        TExprKind::Take(e) | TExprKind::Try { call: e, .. } => vec![*e],
        TExprKind::Fail(stmt) => parts(p, *stmt).0,
        TExprKind::Edit { place, init } => init.iter().copied().chain(place_indexes(place)).collect(),
        TExprKind::Catch { call, arms, .. } | TExprKind::Match { scrutinee: call, arms } => {
            std::iter::once(*call).chain(arms.iter().map(|a| a.value)).collect()
        }
    }
}

/// The indexes and keys in a place and the ends of its part, in the order in which they are
/// evaluated.
fn place_indexes(place: &Place) -> impl Iterator<Item = ExprId> + '_ {
    place.steps.iter().flat_map(|s| match s.kind {
        StepKind::Index(i) | StepKind::Key(i) => vec![i],
        StepKind::Part(from, to) => vec![from, to],
        StepKind::Field(_) => vec![],
    })
}

/// Whether the expression reads, takes or edits the variable. The variable of an `Edit`
/// is not among its `children`.
pub(crate) fn uses_local(p: &Program, e: ExprId, local: LocalId) -> bool {
    let is_it = match &p.exprs[e as usize].kind {
        TExprKind::Local(l) => *l == local,
        TExprKind::Edit { place, .. } => place.local == local,
        _ => false,
    };
    is_it || children(p, e).into_iter().any(|c| uses_local(p, c, local))
}

/// Whether the expression changes a value through a call, at any depth. Two such
/// expressions with the same text can have two values. Both engines ask this for the
/// lines of a report.
pub(crate) fn has_edit(p: &Program, e: ExprId) -> bool {
    matches!(p.exprs[e as usize].kind, TExprKind::Edit { .. }) || children(p, e).into_iter().any(|c| has_edit(p, c))
}

/// The expressions and the blocks directly inside a statement.
pub(crate) fn parts(p: &Program, id: StmtId) -> (Vec<ExprId>, Vec<&[StmtId]>) {
    match &p.stmts[id as usize].kind {
        TStmtKind::Let { init, .. } => (vec![*init], vec![]),
        TStmtKind::Assign { place, value, .. } => (place_indexes(place).chain([*value]).collect(), vec![]),
        TStmtKind::Expr(e) | TStmtKind::Fail { value: e, .. } => (vec![*e], vec![]),
        TStmtKind::If { cond, then, otherwise } => (vec![*cond], vec![then, otherwise]),
        TStmtKind::While { cond, body, .. } => (vec![*cond], vec![body]),
        TStmtKind::For { start, end, body, .. } => (vec![*start, *end], vec![body]),
        TStmtKind::ForEach { items, body, .. } => (vec![*items], vec![body]),
        TStmtKind::Match { scrutinee, arms } => (vec![*scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
        TStmtKind::Return { value, .. } => (value.iter().copied().collect(), vec![]),
        TStmtKind::Break | TStmtKind::Continue | TStmtKind::Free(_) => (vec![], vec![]),
    }
}

fn callee(p: &Program, id: ExprId) -> Option<u32> {
    if let TExprKind::Call { func, .. } = p.exprs[id as usize].kind { Some(func) } else { None }
}

fn find_in_block(p: &Program, stmts: &[StmtId], out: &mut Found) {
    for s in stmts {
        let (exprs, blocks) = parts(p, *s);
        for e in &exprs {
            find_in_expr(p, *e, out);
        }
        find_fail(p, *s, out);
        for b in blocks {
            find_in_block(p, b, out);
        }
    }
}

fn find_fail(p: &Program, id: StmtId, out: &mut Found) {
    let TStmtKind::Fail { value: e, .. } = p.stmts[id as usize].kind else { return };
    match p.types.get(p.exprs[e as usize].ty as usize) {
        Some(Ty::Error(id)) => out.uses.push(Use { kind: Kind::Fail(*id), expr: e }),
        // `fail` with a wrong value: the writer meant some error.
        _ => out.hole = true,
    }
}

fn find_in_expr(p: &Program, id: ExprId, out: &mut Found) {
    let e = &p.exprs[id as usize];
    out.hole |= e.ty == UNKNOWN || matches!(e.kind, TExprKind::Hole(_));
    let mut inside = children(p, id);
    let handled = match &e.kind {
        TExprKind::Try { call, .. } => callee(p, *call).map(|f| (Kind::Try(f), *call)),
        TExprKind::Catch { call, .. } => callee(p, *call).map(|f| (Kind::Catch(f), *call)),
        TExprKind::Call { func, .. } => {
            out.uses.push(Use { kind: Kind::Bare(*func), expr: id });
            None
        }
        TExprKind::Builtin { func: Builtin::Print(_) | Builtin::WaitByte, .. } => {
            out.uses.push(Use { kind: Kind::Print, expr: id });
            None
        }
        TExprKind::Fail(stmt) => {
            find_fail(p, *stmt, out);
            None
        }
        _ => None,
    };
    if let Some((kind, call)) = handled {
        out.uses.push(Use { kind, expr: id });
        out.hole |= p.exprs[call as usize].ty == UNKNOWN;
        // Skip the call itself, or it would also count as `Bare`.
        inside.splice(0..1, children(p, call));
    }
    for c in inside {
        find_in_expr(p, c, out);
    }
}

/// Whether the function has a mistake that already has a report, so that nothing sure
/// is known about its values.
pub(crate) fn has_hole(p: &Program, func: &Func) -> bool {
    let mut found = Found::default();
    find_in_block(p, &func.body, &mut found);
    for e in contracts(func).chain(func.examples.iter().map(|e| e.expr)) {
        find_in_expr(p, e, &mut found);
    }
    found.hole
}

/// The conditions of `requires` and `ensures`, and what stands in each `old(..)`, which is no
/// child of its condition.
fn contracts(func: &Func) -> impl Iterator<Item = ExprId> + '_ {
    func.requires.iter().chain(&func.ensures).map(|c| c.expr).chain(func.olds.iter().map(|o| o.expr))
}

/// Whether the statement after this list can never run.
fn ends(p: &Program, stmts: &[StmtId]) -> bool {
    stmts.iter().any(|s| match &p.stmts[*s as usize].kind {
        TStmtKind::Return { .. } | TStmtKind::Fail { .. } | TStmtKind::Break | TStmtKind::Continue => true,
        TStmtKind::If { then, otherwise, .. } => ends(p, then) && ends(p, otherwise),
        // A missing case has its own report.
        TStmtKind::Match { arms, .. } => arms.iter().all(|a| ends(p, &a.body)),
        TStmtKind::While { cond, body, .. } => matches!(p.exprs[*cond as usize].kind, TExprKind::Bool(true)) && !breaks(p, body),
        _ => false,
    })
}

/// Whether a `break` in these statements leaves the loop around them.
fn breaks(p: &Program, stmts: &[StmtId]) -> bool {
    stmts.iter().any(|s| match &p.stmts[*s as usize].kind {
        TStmtKind::Break => true,
        TStmtKind::If { then, otherwise, .. } => breaks(p, then) || breaks(p, otherwise),
        TStmtKind::Match { arms, .. } => arms.iter().any(|a| breaks(p, &a.body)),
        _ => false,
    })
}

// ---------------------------------------------------------------- rules

impl<'a> Rules<'a> {
    fn report(&mut self, code: &'static str, message: String, at: Span, fix: Option<String>) {
        let mut r = Report::error(code, message, at, fix.map(|f| self.p.complete_fix(self.viewer, f)));
        r.func = Some(self.func.name.clone());
        self.reports.push(r);
    }

    /// The name of a called function, as this file writes it.
    fn callee_name(&self, callee: &Func) -> String {
        self.p.name_for(self.viewer, callee.span, &callee.name)
    }

    fn span(&self, e: ExprId) -> Span {
        self.p.exprs[e as usize].span
    }

    fn error_name(&self, e: u32) -> String {
        let def = &self.p.enums[e as usize];
        self.p.name_for(self.viewer, def.span, &def.name)
    }

    /// `errors A, B`: the clause of this function with `more` added.
    fn clause_with(&self, more: &[u32]) -> String {
        let all = self.func.errors.iter().chain(more).filter(|e| **e != UNKNOWN);
        format!("errors {}", all.map(|e| self.error_name(*e)).collect::<Vec<_>>().join(", "))
    }

    /// All variants of these enums that no pattern names.
    fn missing(&self, enums: &[u32], pats: &[&TPattern]) -> Vec<String> {
        let covered: HashSet<(u32, u32)> = pats.iter().filter_map(|p| match p.kind {
            TPatternKind::Variant { id, variant, .. } => Some((id, variant)),
            _ => None,
        }).collect();
        let mut out = vec![];
        for e in enums {
            let def = &self.p.enums[*e as usize];
            let name = self.p.name_for(self.viewer, def.span, def.plain_name());
            for (v, variant) in def.variants.iter().enumerate() {
                if !covered.contains(&(*e, v as u32)) {
                    out.push(format!("{name}.{}", variant.name));
                }
            }
        }
        out
    }

    /// C004. `arm` is what follows `=>` in a suggested case. `rest` says what `_` stands for
    /// if only `_` can cover it.
    fn cases(&mut self, word: &str, at: Span, missing: Vec<String>, rest: &str, pats: &[&TPattern], arm: &str) {
        if missing.is_empty() || pats.iter().any(|p| matches!(p.kind, TPatternKind::Wildcard)) {
            return;
        }
        let fix = if missing == ["_"] {
            format!("add `_ => {arm}` for all other {rest}")
        } else {
            let arms: Vec<String> = missing.iter().map(|m| format!("`{m} => {arm}`")).collect();
            format!("add {}, or `_ => {arm}` for all other cases", arms.join(", "))
        };
        let names: Vec<String> = missing.iter().map(|m| format!("`{m}`")).collect();
        self.report("C004", format!("this `{word}` misses {}", names.join(", ")), at, Some(fix));
    }

    fn match_cases(&mut self, scrutinee: ExprId, at: Span, pats: &[&TPattern], arm: &str) {
        let ty = self.p.exprs[scrutinee as usize].ty;
        let missing = match self.p.types.get(ty as usize) {
            Some(Ty::Enum(e)) | Some(Ty::Error(e)) => self.missing(&[*e], pats),
            Some(Ty::Bool) => [true, false]
                .iter()
                .filter(|b| !pats.iter().any(|p| matches!(p.kind, TPatternKind::Bool(x) if x == **b)))
                .map(|b| b.to_string())
                .collect(),
            Some(Ty::Int | Ty::Text) => vec!["_".to_string()],
            _ => vec![],
        };
        self.cases("match", at, missing, if ty == TEXT { "texts" } else { "numbers" }, pats, arm);
    }

    fn cases_in_block(&mut self, stmts: &[StmtId]) {
        let p = self.p;
        for s in stmts {
            let stmt = &p.stmts[*s as usize];
            if let TStmtKind::Match { scrutinee, arms } = &stmt.kind {
                let pats: Vec<&TPattern> = arms.iter().flat_map(|a| a.pat.sides()).collect();
                self.match_cases(*scrutinee, stmt.span, &pats, "{ .. }");
            }
            let (exprs, blocks) = parts(p, *s);
            for e in exprs {
                self.cases_in_expr(e);
            }
            for b in blocks {
                self.cases_in_block(b);
            }
        }
    }

    fn cases_in_expr(&mut self, id: ExprId) {
        let p = self.p;
        let e = &p.exprs[id as usize];
        match &e.kind {
            TExprKind::Match { scrutinee, arms } => {
                let pats: Vec<&TPattern> = arms.iter().flat_map(|a| a.pat.sides()).collect();
                self.match_cases(*scrutinee, e.span, &pats, "..");
            }
            TExprKind::Catch { call, arms, .. } => {
                let pats: Vec<&TPattern> = arms.iter().flat_map(|a| a.pat.sides()).collect();
                if let Some(f) = callee(p, *call) {
                    let errors = &p.funcs[f as usize].errors;
                    if !errors.contains(&UNKNOWN) {
                        let missing = self.missing(errors, &pats);
                        self.cases("catch", e.span, missing, "errors", &pats, "..");
                    }
                }
            }
            _ => {}
        }
        for c in children(p, id) {
            self.cases_in_expr(c);
        }
    }

    /// C003 for `?` and `catch` on a call that cannot fail, and for `catch`
    /// cases that the call cannot raise.
    fn handlers(&mut self, found: &Found) {
        let p = self.p;
        for u in &found.uses {
            let (f, word) = match u.kind {
                Kind::Try(f) => (f, "?"),
                Kind::Catch(f) => (f, "catch"),
                _ => continue,
            };
            let callee = &p.funcs[f as usize];
            let raises = &self.facts[f as usize].raises;
            if callee.errors.is_empty() && raises.is_empty() {
                let message = format!("`{}` cannot fail, so `{word}` has nothing to handle", self.callee_name(callee));
                self.report("C003", message, self.span(u.expr), Some(format!("remove the `{word}`")));
                continue;
            }
            if callee.errors.contains(&UNKNOWN) {
                continue;
            }
            let TExprKind::Catch { arms, .. } = &p.exprs[u.expr as usize].kind else { continue };
            for pat in arms.iter().flat_map(|a| a.pat.sides()) {
                if let TPatternKind::Variant { id, .. } = pat.kind {
                    if !raises.contains(&id) {
                        let message = format!("`{}` cannot fail with `{}`", self.callee_name(callee), self.error_name(id));
                        self.report("C003", message, pat.span, Some("remove this case".to_string()));
                    }
                }
            }
        }
    }

    /// C005 and C006.
    fn errors(&mut self, found: &Found) {
        let p = self.p;
        let func = self.func;
        let is_main = func.name == "main";
        // With an unknown name in the clause, the missing error is probably it.
        let open = func.errors.contains(&UNKNOWN);
        let mut reported: HashSet<u32> = HashSet::new();
        for u in &found.uses {
            match u.kind {
                Kind::Fail(e) => {
                    if open || func.errors.contains(&e) || !reported.insert(e) {
                        continue;
                    }
                    let fix = if is_main {
                        "`main` cannot fail; move this into a function and handle the error with `catch`".to_string()
                    } else {
                        format!("write `{}` in the signature of `{}`", self.clause_with(&[e]), func.name)
                    };
                    let message = format!("`{}` fails with `{}`, but does not declare it", func.name, self.error_name(e));
                    self.report("C005", message, self.span(u.expr), Some(fix));
                }
                Kind::Try(f) => {
                    let callee = &p.funcs[f as usize];
                    let missing: Vec<u32> = callee.errors.iter().copied().filter(|e| *e != UNKNOWN && !func.errors.contains(e) && !reported.contains(e)).collect();
                    if open || missing.is_empty() {
                        continue;
                    }
                    reported.extend(&missing);
                    let names: Vec<String> = missing.iter().map(|e| format!("`{}`", self.error_name(*e))).collect();
                    let fix = if is_main {
                        format!("replace the `?` with {}", self.catch_text(&callee.errors))
                    } else {
                        format!("write `{}` in the signature of `{}`, or use `catch`", self.clause_with(&missing), func.name)
                    };
                    let message = format!("`?` passes on {} from `{}`, but `{}` does not declare it", names.join(", "), self.callee_name(callee), func.name);
                    self.report("C005", message, self.span(u.expr), Some(fix));
                }
                Kind::Bare(f) => {
                    let callee = &p.funcs[f as usize];
                    if callee.errors.is_empty() {
                        continue;
                    }
                    let catch = self.catch_text(&callee.errors);
                    let missing: Vec<u32> = callee.errors.iter().copied().filter(|e| !func.errors.contains(e)).collect();
                    let fix = if is_main {
                        format!("add {catch} after the call")
                    } else if missing.is_empty() || open {
                        format!("add `?` after the call, or {catch}")
                    } else {
                        format!("add {catch} after the call, or `?` and `{}` in the signature of `{}`", self.clause_with(&missing), func.name)
                    };
                    self.report("C006", format!("`{}` can fail, but the error is not handled", self.callee_name(callee)), self.span(u.expr), Some(fix));
                }
                Kind::Print | Kind::Catch(_) => {}
            }
        }
    }

    fn catch_text(&self, errors: &[u32]) -> String {
        let known: Vec<u32> = errors.iter().copied().filter(|e| *e != UNKNOWN).collect();
        let arms: Vec<String> = self.missing(&known, &[]).iter().map(|m| format!("{m} => ..")).collect();
        format!("`catch {{ {} }}`", arms.join(", "))
    }

    /// C015: the parameter `input` takes the whole standard input before `main` starts, so
    /// nothing is left for `wait_byte`.
    fn one_reader(&mut self) {
        let func = self.func;
        let Some(input) = func.params.iter().find(|l| func.name == "main" && func.waits && l.name == "input") else { return };
        let message = "`main` cannot have the parameter `input`, because the program calls `wait_byte`, and both read the standard input".to_string();
        self.report("C015", message, input.span, Some(format!("remove `read input: Text` from `main`; where `input` was used, {BYTES_OF_INPUT}")));
    }

    /// C007, and C008 for the effect.
    fn effects(&mut self, index: u32, found: &Found) {
        let p = self.p;
        let func = self.func;
        if !func.uses_console {
            // Only the first place: one missing clause is one mistake.
            for u in &found.uses {
                let what = match (u.callee(), &p.exprs[u.expr as usize].kind) {
                    // Also a `fail copy(e)` is a use whose expression is a built-in function.
                    (None, TExprKind::Builtin { func, .. }) if u.kind == Kind::Print => builtin_name(*func).to_string(),
                    (Some(f), _) if p.funcs[f as usize].uses_console => self.callee_name(&p.funcs[f as usize]),
                    _ => continue,
                };
                let message = format!("`{what}` has the effect `Console`, but `{}` does not declare it", func.name);
                let fix = format!("add `effects Console` to the signature of `{}`", func.name);
                self.report("C007", message, self.span(u.expr), Some(fix));
                return;
            }
            return;
        }
        let used = found.hole || found.uses.iter().any(|u| match u.callee() {
            None => u.kind == Kind::Print,
            Some(f) => f != index && self.facts[f as usize].prints,
        });
        if let (Some(span), false) = (func.console_span, used) {
            let message = format!("`{}` declares the effect `Console`, but never uses it", func.name);
            self.report("C008", message, span, Some("remove `effects Console`".to_string()));
        }
    }

    /// C008 for errors.
    fn unused_errors(&mut self, index: u32, found: &Found) {
        let func = self.func;
        // A `main` with errors has its C015 already.
        if found.hole || func.name == "main" {
            return;
        }
        let used = |e: u32| {
            e == UNKNOWN || found.uses.iter().any(|u| match u.kind {
                Kind::Fail(x) => x == e,
                // A bare call has its C006, and `?` is one of the fixes.
                Kind::Try(f) | Kind::Bare(f) => f != index && (self.facts[f as usize].raises.contains(&e) || self.p.funcs[f as usize].errors.contains(&UNKNOWN)),
                _ => false,
            })
        };
        let (keep, unused): (Vec<usize>, Vec<usize>) = (0..func.errors.len()).partition(|i| used(func.errors[*i]));
        let names = |of: &[usize]| {
            let known = of.iter().map(|i| func.errors[*i]).filter(|e| *e != UNKNOWN);
            known.map(|e| self.error_name(e)).collect::<Vec<_>>().join(", ")
        };
        let fix = if keep.is_empty() { format!("remove `errors {}`", names(&unused)) } else { format!("write `errors {}`", names(&keep)) };
        for i in unused {
            let message = format!("`{}` declares the error `{}`, but never fails with it", func.name, self.error_name(func.errors[i]));
            self.report("C008", message, func.error_spans[i], Some(fix.clone()));
        }
    }

    fn example(&mut self, e: &Example) {
        let p = self.p;
        let mut found = Found::default();
        find_in_expr(p, e.expr, &mut found);
        self.cases_in_expr(e.expr);
        self.handlers(&found);
        let Some((ty, variant)) = e.fails else { return };
        let Ty::Error(id) = p.types[ty as usize] else { return };
        let can_fail = found.uses.iter().any(|u| match u.kind {
            Kind::Bare(f) => self.facts[f as usize].raises.contains(&id) || p.funcs[f as usize].errors.contains(&UNKNOWN),
            _ => false,
        });
        if !can_fail && !found.hole {
            let message = format!("this example expects `{}.{}`, but no call in it declares `{0}`", self.error_name(id), p.enums[id as usize].variants[variant as usize].name);
            self.report("C005", message, e.span, None);
        }
    }
}
