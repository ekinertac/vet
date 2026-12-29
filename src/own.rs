// Ownership: decides at each point of a function which variables still have their
// value, and writes into the tree where each value ends. Reports C016 (a value would
// be copied silently), C017 (a value is gone), C018 (a value is used in two ways at
// the same time) and C021 (`take` in a wrong place). `docs/plan-ownership.md` has the
// rules O1 to O13.
//
// Called by: `types.rs`, as the last pass of `check_types`.
// Depends on: `typed.rs` (the tree), `rules.rs` for `children` and `has_hole`,
// `builtins.rs` for names, `lexer.rs`.
//
// How it works: one walk over the statements in the order in which they run, with a
// list of the variables that are gone. Each way through an `if`, `match`, `catch`,
// `&&`, `||` or loop starts with its own copy of the list. Where the ways meet, a
// variable that is gone on one way is gone on all, and the other ways free it just
// before. So no program needs a hidden flag at run time.
//
// Constraints:
// - A mistake here is a double free, a leak or a use of freed memory in a native
//   program. The interpreter sets a gone variable to `Unit` and stops when it reads
//   one, and native tests count the blocks that are left.
// - This file asks only `Program::is_owned`, never for `Text` by name.
// - A way that never arrives (after `return`, `fail`, `break`, `continue` or an endless
//   loop) is dead. It does not count where ways meet, and nothing is freed on it. The
//   test for an endless loop is the one of `ends` in `rules.rs`.
// - A loop needs one walk: each way back to its start must have the same list as the
//   start, so the first round stands for all rounds.
// - A function with a `Hole` is skipped, because its values are not known. A program
//   without owned variables gets no new statement and no list.
// - One mistake gives one report, so a variable counts as present after its C017.

use crate::ast::BinOp;
use crate::builtins::builtin_name;
use crate::lexer::{line_of, one_line, Span};
use crate::report::Report;
use crate::rules::{children, has_hole};
use crate::typed::*;
use std::collections::{BTreeMap, HashSet};

/// Each variable without a value, with the `take` that moved it out.
type Gone = BTreeMap<LocalId, Span>;

/// What is known at one point of the function. `gone` is empty on a dead way.
#[derive(Clone, Default)]
struct State {
    gone: Gone,
    dead: bool,
}

impl State {
    fn dead() -> State {
        State { gone: Gone::new(), dead: true }
    }

    /// The state where these ways meet.
    fn join(ways: &[State]) -> State {
        let mut out = State::dead();
        for w in ways.iter().filter(|w| !w.dead) {
            out.dead = false;
            for (l, at) in &w.gone {
                out.gone.entry(*l).or_insert(*at);
            }
        }
        out
    }

    /// What a way with this state must free to arrive at `joined`.
    fn missing(&self, joined: &State) -> Vec<OwnPath> {
        if self.dead {
            return vec![];
        }
        joined.gone.keys().filter(|l| !self.gone.contains_key(l)).map(|l| whole(*l)).collect()
    }
}

fn whole(local: LocalId) -> OwnPath {
    OwnPath { local, fields: vec![] }
}

struct Loop {
    /// The state before the first round.
    entry: State,
    /// How many variables were in scope there.
    height: usize,
    /// Each `break`: the `Free` before it, if there is one, and its state.
    breaks: Vec<(Option<StmtId>, State)>,
}

#[derive(Clone, Copy, PartialEq)]
enum Part {
    Ensures,
    /// `requires` or an example.
    Other,
    Body,
}

struct Owner<'a> {
    p: &'a mut Program,
    func: usize,
    part: Part,
    /// Whether the clause of this part reads `result`.
    reads_result: bool,
    state: State,
    /// The variables in scope that the function owns.
    scope: Vec<LocalId>,
    loops: Vec<Loop>,
    /// Each `take` that a C017 has named.
    reported: HashSet<(LocalId, Span)>,
    reports: Vec<Report>,
}

pub fn check_owned(p: &mut Program) -> Vec<Report> {
    let mut o = Owner { p, func: 0, part: Part::Body, reads_result: false, state: State::default(), scope: vec![], loops: vec![], reported: HashSet::new(), reports: vec![] };
    for f in 0..o.p.funcs.len() {
        if !has_hole(o.p, &o.p.funcs[f]) {
            o.function(f);
        }
    }
    o.reports
}

// ---------------------------------------------------------------- changes

/// A `take` inside an expression, at any depth.
pub(crate) struct Change {
    pub local: LocalId,
    /// The whole `take x`.
    pub at: Span,
    /// The innermost call of a function around it, if it is inside the expression.
    pub call: Option<Span>,
}

/// Everything in an expression that changes a variable. The rules about overlap (O8)
/// ask this, and the C output must ask it too before it reads a variable late (O10).
pub(crate) fn changes(p: &Program, id: ExprId) -> Vec<Change> {
    let mut out = vec![];
    find_changes(p, id, None, &mut out);
    out
}

fn find_changes(p: &Program, id: ExprId, call: Option<Span>, out: &mut Vec<Change>) {
    let e = &p.exprs[id as usize];
    if let TExprKind::Take(x) = e.kind {
        out.extend(owned_local(p, x).map(|local| Change { local, at: e.span, call }));
        return;
    }
    let call = if matches!(e.kind, TExprKind::Call { .. }) { Some(e.span) } else { call };
    for c in children(p, id) {
        find_changes(p, c, call, out);
    }
}

/// The variable, if the expression is a whole owned one.
fn owned_local(p: &Program, id: ExprId) -> Option<LocalId> {
    let e = &p.exprs[id as usize];
    match e.kind {
        TExprKind::Local(l) if p.is_owned(e.ty) => Some(l),
        _ => None,
    }
}

fn reads_result(p: &Program, id: ExprId) -> bool {
    matches!(p.exprs[id as usize].kind, TExprKind::Result) || children(p, id).into_iter().any(|c| reads_result(p, c))
}

/// A call as the formatter writes it on one line. `one_line` puts a space at each line
/// end, which is wrong next to a parenthesis, and it keeps the last comma. Other reports
/// use `one_line` alone, because they show the source and give no text to write.
fn joined_call(text: &str) -> String {
    let mut out = String::new();
    for line in text.lines() {
        let line = one_line(line);
        if line.starts_with([')', ']']) {
            out.truncate(out.strip_suffix(',').unwrap_or(&out).len());
        } else if !line.is_empty() && !out.is_empty() && !out.ends_with(['(', '[']) {
            out.push(' ');
        }
        out.push_str(&line);
    }
    out
}

impl Owner<'_> {
    // ------------------------------------------------------------ reports

    fn report(&mut self, code: &'static str, message: String, at: Span, fix: String) {
        let mut r = Report::error(code, message, at, Some(fix));
        r.func = Some(self.p.funcs[self.func].name.clone());
        self.reports.push(r);
    }

    fn local(&self, l: LocalId) -> &Local {
        &self.p.funcs[self.func].locals[l as usize]
    }

    fn name(&self, l: LocalId) -> String {
        self.local(l).name.clone()
    }

    fn line(&self, at: Span) -> u32 {
        line_of(&self.p.text, at.start)
    }

    fn source(&self, span: Span) -> String {
        one_line(&self.p.text[span.start as usize..span.end as usize])
    }

    /// C017 for a value that the `take` at `taken` moved away.
    fn gone(&mut self, l: LocalId, taken: Span, at: Span, message: String) {
        if !self.reported.insert((l, taken)) {
            return;
        }
        let name = self.name(l);
        let again = if self.local(l).is_var { format!(", or give `{name}` a new value first") } else { String::new() };
        let fix = format!("write `copy({name})` on line {}{again}", self.line(taken));
        self.report("C017", message, at, fix);
    }

    // ------------------------------------------------------------ states

    /// The variables from `scope[base..]` that have a value here.
    fn alive(&self, base: usize) -> Vec<OwnPath> {
        if self.state.dead {
            return vec![];
        }
        self.scope[base..].iter().filter(|l| !self.state.gone.contains_key(l)).map(|l| whole(*l)).collect()
    }

    fn add_free(&mut self, stmts: &mut Vec<StmtId>, frees: Vec<OwnPath>) {
        if !frees.is_empty() {
            let id = self.free(frees);
            stmts.push(id);
        }
    }

    fn free(&mut self, frees: Vec<OwnPath>) -> StmtId {
        let span = self.p.funcs[self.func].span;
        self.p.stmts.push(TStmt { kind: TStmtKind::Free(frees), span });
        self.p.stmts.len() as StmtId - 1
    }

    // ------------------------------------------------------------ functions

    fn function(&mut self, f: usize) {
        self.func = f;
        let func = &mut self.p.funcs[f];
        let mut body = std::mem::take(&mut func.body);
        let ensures: Vec<ExprId> = func.ensures.iter().map(|c| c.expr).collect();
        let others: Vec<ExprId> = func.requires.iter().map(|c| c.expr).chain(func.examples.iter().map(|e| e.expr)).collect();
        let params = func.params.len() as LocalId;
        // Nothing is gone inside a contract, so its variables need no scope.
        for (part, exprs) in [(Part::Other, others), (Part::Ensures, ensures)] {
            self.part = part;
            for e in exprs {
                self.state = State::default();
                self.reads_result = reads_result(self.p, e);
                self.walk(e);
            }
        }
        self.part = Part::Body;
        self.state = State::default();
        self.scope.clear();
        for l in 0..params {
            self.declare(l);
        }
        self.block(&mut body, 0);
        self.p.funcs[f].body = body;
    }

    fn declare(&mut self, l: LocalId) {
        let local = self.local(l);
        if local.hold == Hold::Own && self.p.is_owned(local.ty) {
            self.scope.push(l);
        }
    }

    // ------------------------------------------------------------ statements

    /// `base` is the height of `scope` before the variables of the block.
    fn block(&mut self, stmts: &mut Vec<StmtId>, base: usize) {
        for s in std::mem::take(stmts) {
            match self.p.stmts[s as usize].kind {
                TStmtKind::Break => self.leave_loop(stmts),
                TStmtKind::Continue => self.next_round(stmts),
                _ => self.stmt(s),
            }
            stmts.push(s);
        }
        let frees = self.alive(base);
        self.add_free(stmts, frees);
        for l in self.scope.drain(base..) {
            self.state.gone.remove(&l);
        }
    }

    fn leave_loop(&mut self, stmts: &mut Vec<StmtId>) {
        // A `break` outside a loop has its report already.
        if let Some(height) = self.loops.last().map(|l| l.height) {
            let frees = self.alive(height);
            let mut state = self.state.clone();
            self.scope[height..].iter().for_each(|l| {
                state.gone.remove(l);
            });
            // What the other exits need is known only after the loop.
            let free = (!self.scope.is_empty() && !state.dead).then(|| self.free(frees));
            stmts.extend(free);
            self.loops.last_mut().expect("a loop is open").breaks.push((free, state));
        }
        self.state = State::dead();
    }

    fn next_round(&mut self, stmts: &mut Vec<StmtId>) {
        if let Some(height) = self.loops.last().map(|l| l.height) {
            let mut frees = self.alive(height);
            for l in self.scope[height..].to_vec() {
                self.state.gone.remove(&l);
            }
            frees.extend(self.back());
            self.add_free(stmts, frees);
        }
        self.state = State::dead();
    }

    /// A way back to the start of the innermost loop. Returns what it must free.
    fn back(&mut self) -> Vec<OwnPath> {
        let entry = self.loops.last().expect("a loop is open").entry.clone();
        for (l, taken) in self.state.gone.clone() {
            if !entry.gone.contains_key(&l) {
                let message = format!("`{}` may be gone: an earlier round of this loop takes it on line {}", self.name(l), self.line(taken));
                self.gone(l, taken, taken, message);
            }
        }
        self.state.missing(&entry)
    }

    /// The body of a loop. `normal` is the state at the normal end. Returns what that
    /// end must free.
    fn rounds(&mut self, body: &mut Vec<StmtId>, normal: State) -> Vec<OwnPath> {
        self.block(body, self.scope.len());
        let frees = self.back();
        self.add_free(body, frees);
        let breaks = self.loops.pop().expect("a loop is open").breaks;
        let ways: Vec<State> = std::iter::once(&normal).chain(breaks.iter().map(|b| &b.1)).cloned().collect();
        let joined = State::join(&ways);
        for (free, state) in &breaks {
            let more = state.missing(&joined);
            if let Some(TStmtKind::Free(frees)) = free.map(|s| &mut self.p.stmts[s as usize].kind) {
                frees.extend(more);
            }
        }
        let exit_frees = normal.missing(&joined);
        self.state = joined;
        exit_frees
    }

    fn open_loop(&mut self) {
        self.loops.push(Loop { entry: self.state.clone(), height: self.scope.len(), breaks: vec![] });
    }

    /// Several blocks of which one runs.
    fn blocks(&mut self, mut blocks: Vec<&mut Vec<StmtId>>) {
        let before = self.state.clone();
        let mut ways = vec![];
        for b in &mut blocks {
            self.state = before.clone();
            self.block(b, self.scope.len());
            ways.push(self.state.clone());
        }
        let joined = State::join(&ways);
        for (b, way) in blocks.into_iter().zip(&ways) {
            self.add_free(b, way.missing(&joined));
        }
        self.state = joined;
    }

    fn stmt(&mut self, id: StmtId) {
        // The walk changes the rest of the tree too, so the node is taken out.
        let mut kind = std::mem::replace(&mut self.p.stmts[id as usize].kind, TStmtKind::Free(vec![]));
        match &mut kind {
            TStmtKind::Let { local, init } => {
                self.give(*init);
                self.declare(*local);
            }
            TStmtKind::Assign { place, value, frees } => {
                for step in &place.steps {
                    if let StepKind::Index(i) = step.kind {
                        self.walk(i);
                    }
                }
                self.give(*value);
                if place.steps.is_empty() && self.p.is_owned(self.local(place.local).ty) {
                    // A value that was taken, maybe by the new value itself, is gone.
                    if self.state.gone.remove(&place.local).is_none() && !self.state.dead {
                        frees.push(whole(place.local));
                    }
                }
            }
            TStmtKind::Expr(e) => self.walk(*e),
            TStmtKind::If { cond, then, otherwise } => {
                self.walk(*cond);
                self.blocks(vec![then, otherwise]);
            }
            TStmtKind::While { cond, body, exit_frees } => {
                self.open_loop();
                self.walk(*cond);
                let endless = matches!(self.p.exprs[*cond as usize].kind, TExprKind::Bool(true));
                let normal = if endless { State::dead() } else { self.state.clone() };
                *exit_frees = self.rounds(body, normal);
            }
            TStmtKind::For { start, end, body, exit_frees, .. } => {
                self.walk(*start);
                self.walk(*end);
                self.open_loop();
                let normal = self.state.clone();
                *exit_frees = self.rounds(body, normal);
            }
            TStmtKind::Match { scrutinee, arms } => {
                self.walk(*scrutinee);
                self.blocks(arms.iter_mut().map(|a| &mut a.body).collect());
            }
            TStmtKind::Return { value, frees } => {
                if let Some(v) = value {
                    // `return x;` without `take` (question Q of the plan) would be one
                    // condition here: a whole variable with `Hold::Own` becomes a `Take`.
                    self.give(*v);
                }
                *frees = self.alive(0);
                self.state = State::dead();
            }
            TStmtKind::Fail { value, frees } => {
                self.give(*value);
                *frees = self.alive(0);
                self.state = State::dead();
            }
            TStmtKind::Break | TStmtKind::Continue | TStmtKind::Free(_) => unreachable!("`block` handles the jumps, and only this pass writes a `Free`"),
        }
        self.p.stmts[id as usize].kind = kind;
    }

    // ------------------------------------------------------------ expressions

    /// A position that keeps the value, so an owned one must be new or given away.
    fn give(&mut self, id: ExprId) {
        let e = &self.p.exprs[id as usize];
        let at = e.span;
        let (name, can_take) = match e.kind {
            _ if !self.p.is_owned(e.ty) => return self.walk(id),
            TExprKind::Local(l) => {
                if self.is_gone(l, at) {
                    return;
                }
                (self.name(l), self.part == Part::Body && self.local(l).hold == Hold::Own)
            }
            TExprKind::Result => ("result".to_string(), false),
            _ => return self.walk(id),
        };
        let fix = if can_take { format!("write `take {name}` to give it away, or `copy({name})`") } else { format!("write `copy({name})`") };
        self.report("C016", format!("`{name}` is owned, so it is not copied here"), at, fix);
    }

    /// A position that only looks. `who` is the function or operator, for the report.
    fn look(&mut self, id: ExprId, who: &str) {
        let e = &self.p.exprs[id as usize];
        let at = e.span;
        if let TExprKind::Take(x) = e.kind {
            if let Some(l) = owned_local(self.p, x) {
                let name = self.name(l);
                self.report("C021", format!("`{who}` only looks at `{name}`, so `take` would throw it away"), at, "remove `take`".to_string());
                self.is_gone(l, at);
                return;
            }
        }
        self.walk(id);
    }

    /// Whether an owned variable has no value here. Then it has its report.
    fn is_gone(&mut self, l: LocalId, at: Span) -> bool {
        let is_param = (l as usize) < self.p.funcs[self.func].params.len();
        if self.part == Part::Ensures && is_param && self.local(l).hold == Hold::Own {
            let message = format!("`{}` is gone when `ensures` is checked, because the function takes it", self.name(l));
            // `requires` has no `result`.
            let fix = if self.reads_result {
                let name = self.name(l);
                format!("declare `{name}` with `read`, or remove `{name}` from this `ensures`: a taken value cannot be compared with `result`")
            } else {
                "write this check into `requires`".to_string()
            };
            self.report("C017", message, at, fix);
            return true;
        }
        let Some(taken) = self.state.gone.remove(&l) else { return false };
        let message = format!("`{}` was taken on line {}", self.name(l), self.line(taken));
        self.gone(l, taken, at, message);
        true
    }

    fn take(&mut self, x: ExprId, at: Span) {
        let Some(l) = owned_local(self.p, x) else {
            let text = self.source(self.p.exprs[x as usize].span);
            self.report("C021", format!("`{text}` is plain, so it is copied"), at, "remove `take`".to_string());
            return self.walk(x);
        };
        if self.local(l).hold == Hold::Look {
            let name = self.name(l);
            let fix = format!("write `copy({name})`, or declare the parameter with `take`");
            return self.report("C021", format!("`{name}` belongs to the caller"), at, fix);
        }
        if !self.is_gone(l, at) && !self.state.dead {
            self.state.gone.insert(l, at);
        }
    }

    /// C018: an operand looks at a variable that another one takes. Each operand comes
    /// with whether it only looks, and `call` is the call around them. The order does
    /// not matter, because a call gets all its arguments at the same time.
    fn overlap(&mut self, operands: &[(ExprId, bool)], call: Option<Span>) -> Vec<LocalId> {
        let mut found = vec![];
        for (i, (e, looks)) in operands.iter().enumerate() {
            let Some(l) = owned_local(self.p, *e) else { continue };
            if !looks || found.contains(&l) {
                continue;
            }
            // A direct `take` where a look is enough gets a C021.
            let others = operands.iter().enumerate().filter(|(j, (o, looks))| *j != i && !(*looks && matches!(self.p.exprs[*o as usize].kind, TExprKind::Take(_))));
            let change = others.flat_map(|(_, (o, _))| changes(self.p, *o)).find(|c| c.local == l);
            let Some(c) = change else { continue };
            found.push(l);
            let name = self.name(l);
            let fixed = match c.call.or(call) {
                Some(s) => {
                    let text = &self.p.text;
                    let (before, after) = (&text[s.start as usize..c.at.start as usize], &text[c.at.end as usize..s.end as usize]);
                    joined_call(&format!("{before}copy({name}){after}"))
                }
                None => format!("copy({name})"),
            };
            let what = if call.is_some() { "call" } else { "comparison" };
            self.report("C018", format!("`take {name}` and `{name}` overlap in this {what}"), c.at, format!("write `{fixed}`"));
        }
        found
    }

    /// The cases of a `match` or `catch` that gives a value. With `ok`, there is one
    /// more way, on which no case runs. Returns what that way must free.
    fn arms(&mut self, arms: &mut [TExprArm], ok: bool) -> Vec<OwnPath> {
        let before = self.state.clone();
        let mut ways = vec![];
        for a in arms.iter() {
            self.state = before.clone();
            self.give(a.value);
            ways.push(self.state.clone());
        }
        if ok {
            ways.push(before.clone());
        }
        let joined = State::join(&ways);
        for (a, way) in arms.iter_mut().zip(&ways) {
            a.frees = way.missing(&joined);
        }
        let ok_frees = if ok { before.missing(&joined) } else { vec![] };
        self.state = joined;
        ok_frees
    }

    /// An expression in the order in which it runs. The caller has looked at a variable
    /// that stands alone, so here it is only used.
    fn walk(&mut self, id: ExprId) {
        let mut kind = std::mem::replace(&mut self.p.exprs[id as usize].kind, TExprKind::Hole(vec![]));
        let at = self.p.exprs[id as usize].span;
        match &mut kind {
            TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Bool(_) | TExprKind::Text(_) | TExprKind::Result => {}
            TExprKind::Local(l) => {
                if self.p.is_owned(self.local(*l).ty) {
                    self.is_gone(*l, at);
                }
            }
            TExprKind::Array(items) => items.iter().for_each(|i| self.give(*i)),
            TExprKind::Repeat { elem, .. } => self.give(*elem),
            TExprKind::Struct { fields, .. } | TExprKind::Variant { fields, .. } => fields.iter().for_each(|f| self.give(f.value)),
            TExprKind::Unary { operand, .. } => self.walk(*operand),
            TExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, rhs, frees } => {
                self.walk(*lhs);
                let skips = self.state.clone();
                self.walk(*rhs);
                let joined = State::join(&[skips.clone(), self.state.clone()]);
                *frees = skips.missing(&joined);
                self.state = joined;
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let found = self.overlap(&[(*lhs, true), (*rhs, true)], None);
                for side in [*lhs, *rhs] {
                    if !owned_local(self.p, side).is_some_and(|l| found.contains(&l)) {
                        self.look(side, op.symbol());
                    }
                }
                self.forget(&found);
            }
            TExprKind::Field { base, .. } => self.walk(*base),
            TExprKind::Index { base, index } => {
                self.walk(*base);
                self.walk(*index);
            }
            TExprKind::Call { func, args } => {
                let callee = &self.p.funcs[*func as usize];
                let name = callee.name.clone();
                let params: Vec<(TyId, bool)> = callee.params.iter().map(|l| (l.ty, l.hold == Hold::Look)).collect();
                let operands: Vec<(ExprId, bool)> = args.iter().zip(&params).map(|(a, p)| (*a, p.1)).collect();
                let found = self.overlap(&operands, Some(at));
                for ((a, looks), (ty, _)) in operands.into_iter().zip(params) {
                    let overlaps = looks && owned_local(self.p, a).is_some_and(|l| found.contains(&l));
                    // The type is unknown when the parameter has a mistake. Then nobody
                    // knows which word is right here.
                    if overlaps || ty == UNKNOWN {
                        continue;
                    }
                    if looks { self.look(a, &name) } else { self.give(a) }
                }
                self.forget(&found);
            }
            TExprKind::Builtin { func, args } => args.iter().for_each(|a| self.look(*a, builtin_name(*func))),
            TExprKind::Take(x) => self.take(*x, at),
            TExprKind::Try { call, frees } => {
                self.walk(*call);
                *frees = self.alive(0);
            }
            TExprKind::Catch { call, arms, frees } => {
                self.walk(*call);
                *frees = self.arms(arms, true);
            }
            TExprKind::Match { scrutinee, arms } => {
                self.walk(*scrutinee);
                self.arms(arms, false);
            }
            TExprKind::Hole(_) => unreachable!("a function with a hole is skipped"),
        }
        self.p.exprs[id as usize].kind = kind;
    }

    /// After a C018, the variable counts as present: the fix copies it.
    fn forget(&mut self, found: &[LocalId]) {
        for l in found {
            self.state.gone.remove(l);
        }
    }
}
