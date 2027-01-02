// Ownership: decides at each point of a function which variables still have their
// value, and writes into the tree where each value ends. Reports C016 (a value would
// be copied silently), C017 (a value is gone), C018 (a value is used in two ways at
// the same time) and C021 (`take` or `edit` in a wrong place or missing).
// `docs/plan-ownership.md` has the rules O1 to O13.
//
// Called by: `types.rs`, as the last pass of `check_types`.
// Depends on: `typed.rs` (the tree), `rules.rs` for walks over it and `has_hole`,
// `builtins.rs` for names, `advice.rs` for fixes with a `let`, `lexer.rs`.
//
// How it works: one walk over the statements in the order in which they run, with a
// list of the variables and fields that are gone. Each way through an `if`, `match`,
// `catch`, `&&`, `||` or loop starts with its own copy of the list. Where the ways meet,
// what is gone on one way is gone on all, and the other ways free it just before. So no
// program needs a hidden flag at run time.
//
// Values with parts: after `take s.a`, the variable `s` is partly gone. Its other fields
// can be used, `s` cannot, and each end of `s` frees only what is left (`rest`). An element
// cannot be taken, because an index is not known here: `remove` and `pop` move one out of a
// list and leave a whole list. A `Place` names a part, and
// `overlaps` compares two. The names of a `match` own the parts of a made value, and look
// into any other: then `readings` holds the place, which cannot change until the case
// ends. The same is true for a `for` over a text, a list or an array until its last round. Its name
// looks into an owned element, so it is freed by nobody, and it cannot be given away.
//
// A part `x[a..b]` is a view into a text, a list or an array that something else owns, and
// it makes no value. So a position that keeps a value refuses it, and it ends with its
// statement. Until then `overlap` and `taken_inside` treat it as a look at the whole of `x`.
// The part of a plain array is owned too, by its type `List<T>`, so the array counts as an
// owned one here.
//
// A map follows the rules of a list, and a key those of an index, so two values of one map count
// as the same place. `get` with an owned value is a view too: `place_of` gives it the place of
// `m[key]`, so a `match` on it reads that place. A `for` over a map reads only the keys. They stay
// where they are while a value changes, so there a change deeper than the map itself is right.
//
// `edit`: the function can take an `edit` parameter like its own variable, but never
// frees it, and must give it a value before each way out (`way_out`). The rules about
// overlap count for an `edit` of a plain value too, because the C output passes a
// `restrict` pointer. An `edit` in a nested call is over before the outer call gets its
// value, so `overlap` allows it next to an `edit` of the same variable. Both engines rely on
// that order: they find the outer place after all other arguments. A place with an index is
// not found again, so a nested change of the same list stays wrong there: it can move all
// elements. The same is true for a part, whose ends are checked when its turn comes. The same
// `changes` tells the C output what to read early.
//
// A run (`Hold::EditRun`) is an `edit` parameter that can be a part of a list. Its elements
// follow the rules of an `edit` list, but it is never gone, because nothing can take it.
//
// Constraints:
// - A mistake here is a double free, a leak or a use of freed memory in a native
//   program. The interpreter sets a gone variable to `Unit` and stops when it reads
//   one, and native tests count the blocks that are left.
// - This file asks only `Program::is_owned`, never for `Text` by name. The fix for a change
//   in a loop is the exception, because an index is no character.
// - A way that never arrives (after `return`, `fail`, `break`, `continue` or an endless
//   loop) is dead. It does not count where ways meet, and nothing is freed on it. The
//   test for an endless loop is the one of `ends` in `rules.rs`.
// - A loop needs one walk: each way back to its start must have the same list as the
//   start, so the first round stands for all rounds.
// - A function with a `Hole` is skipped, because its values are not known. A program
//   without owned variables gets no new statement and no list.
// - `emit_c.rs` also calls `changes` and `place_of`, on the finished tree, and
//   `verify.rs` and `advice.rs` call `changes` to choose the fix for a mistake.
// - One mistake gives one report, so a variable counts as present after its C017.
// - The value of an `old(..)` ends after the last `ensures`. No statement stands there, so the
//   C output frees it. The lists of `fail` and `?` have it, because they skip `ensures`.

use crate::advice;
use crate::ast::BinOp;
use crate::builtins::builtin_name;
use crate::lexer::{one_line, Span};
use crate::report::{line_mark, Report};
use crate::rules::{children, has_hole, parts, uses_local};
use crate::typed::*;
use std::collections::{BTreeMap, HashSet};

/// Each variable or field without a value, with the `take` that moved it out. No path is a
/// part of another one: after `take s`, nothing says more about `s.a`.
type Gone = BTreeMap<OwnPath, Span>;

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
            for (path, at) in &w.gone {
                out.gone.entry(path.clone()).or_insert(*at);
            }
        }
        // One way can take `s` and another one only `s.a`.
        let all: Vec<OwnPath> = out.gone.keys().cloned().collect();
        out.gone.retain(|path, _| path.fields.is_empty() || !all.iter().any(|g| g != path && g.holds(path)));
        out
    }

    /// Forgets what is gone of this variable or field.
    fn restore(&mut self, path: &OwnPath) {
        self.gone.retain(|g, _| !path.holds(g));
    }
}

fn whole(local: LocalId) -> OwnPath {
    OwnPath { local, fields: vec![] }
}

/// The variable of a place and the fields that follow directly. `take` can move them out,
/// and an element after them is there exactly if they are.
fn path_of(place: &Place) -> OwnPath {
    let fields = place.steps.iter().map_while(|s| if let StepKind::Field(f) = s.kind { Some(f) } else { None });
    OwnPath { local: place.local, fields: fields.collect() }
}

/// Whether the place is a variable or a field of one, so that `take` can move it.
pub(crate) fn has_path(place: &Place) -> bool {
    place.steps.iter().all(|s| matches!(s.kind, StepKind::Field(_)))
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
    /// `requires`, `old(..)` or an example.
    Other,
    Body,
}

/// What a `match` or `catch` looks at, for the names in its cases.
struct Subject {
    /// `match` or `catch` as a whole.
    at: Span,
    /// The case owns the fields of the value.
    owns: bool,
    /// The place, if it is one of a variable.
    place: Option<Place>,
    /// The value can end before the statement does.
    is_made: bool,
    /// Each case gives the variable a new value, as `renews` finds it.
    is_renewed: bool,
}

/// A place that something around this point looks into: a name of a case, or a `for`.
#[derive(Clone)]
struct Reading {
    place: Place,
    /// The `match` or the `for`.
    at: Span,
    is_loop: bool,
    /// Whether the fix is a loop over the indexes. Decided once for all changes in the loop,
    /// because each of them must work after the same fix.
    is_indexed: bool,
    /// How many calls were open when the case began.
    calls: usize,
    /// From the `Subject`.
    is_renewed: bool,
    /// A `for` over a map, which reads no value.
    is_keys: bool,
    /// The owned names of the case. Empty for a `for`.
    names: Vec<LocalId>,
}

impl Reading {
    /// Whether a change of this place would change what is read.
    fn reads(&self, changed: &Place) -> bool {
        overlaps(&self.place, changed) && !(self.is_keys && changed.steps.len() > self.place.steps.len())
    }
}

struct Owner<'a> {
    p: &'a mut Program,
    func: usize,
    part: Part,
    /// What stands in the `old(..)` of this walk. Only for the text of a fix.
    old: Option<ExprId>,
    state: State,
    /// The variables in scope that the function owns.
    scope: Vec<LocalId>,
    /// How many of them, at the start, are the values of `old(..)`.
    olds: usize,
    /// The owned `edit` parameters. They can be gone too, but no way out frees them, so
    /// they are not in `scope`. Only the ways that meet and an assignment do.
    edits: Vec<LocalId>,
    /// The statement that runs now.
    stmt_at: Span,
    loops: Vec<Loop>,
    /// What cannot change here, because a name of a pattern or a `for` looks into it.
    readings: Vec<Reading>,
    /// The calls of functions around this point.
    calls: Vec<Span>,
    /// The names of open cases in a contract that look into a made value or own a part
    /// of one.
    brief: Vec<LocalId>,
    /// Each `take` that a C017 has named.
    reported: HashSet<(OwnPath, Span)>,
    reports: Vec<Report>,
    /// Reports whose fix is a `let` for a part of a statement: the index, the part and
    /// its text. The fix is written at the end, because it depends on what is around the
    /// part, and the walk takes these nodes out of the tree.
    lets: Vec<(usize, Span, String)>,
}

pub fn check_owned(p: &mut Program) -> Vec<Report> {
    let mut o = Owner {
        p,
        func: 0,
        part: Part::Body,
        old: None,
        state: State::default(),
        scope: vec![],
        olds: 0,
        edits: vec![],
        stmt_at: Span { start: 0, end: 0 },
        loops: vec![],
        readings: vec![],
        calls: vec![],
        brief: vec![],
        reported: HashSet::new(),
        reports: vec![],
        lets: vec![],
    };
    for f in 0..o.p.funcs.len() {
        if !o.p.funcs[f].is_stub && !has_hole(o.p, &o.p.funcs[f]) {
            // The names in the messages are for the file of the function.
            o.p.viewer = o.p.file_at(o.p.funcs[f].span.start);
            o.function(f);
        }
    }
    for (i, at, what) in o.lets {
        o.reports[i].fix = Some(advice::store_in_order(o.p, at, what));
    }
    o.reports
}

// ---------------------------------------------------------------- places

/// The map and the key of a `get` that looks into the map.
fn looked_up(p: &Program, id: ExprId) -> Option<(ExprId, ExprId)> {
    match &p.exprs[id as usize].kind {
        TExprKind::Builtin { args, .. } if p.looks_into_map(id) => Some((args[0], args[1])),
        _ => None,
    }
}

/// The place that an expression names: a variable, then fields, elements, entries and parts of
/// it. A `get` that looks into a map names the entry, with the type of the `Option`.
pub(crate) fn place_of(p: &Program, id: ExprId) -> Option<Place> {
    let e = &p.exprs[id as usize];
    let (base, kind) = match e.kind {
        TExprKind::Key { base, key } => (base, StepKind::Key(key)),
        TExprKind::Local(local) => return Some(Place { local, steps: vec![], span: e.span }),
        TExprKind::Field { base, field } => (base, StepKind::Field(field)),
        TExprKind::Index { base, index } => (base, StepKind::Index(index)),
        TExprKind::Part { base, from, to } => (base, StepKind::Part(from, to)),
        _ => match looked_up(p, id) {
            Some((map, key)) => (map, StepKind::Key(key)),
            None => return None,
        },
    };
    let mut place = place_of(p, base)?;
    place.steps.push(PlaceStep { kind, ty: e.ty, span: e.span });
    place.span = e.span;
    Some(place)
}

/// The same for an owned value only.
fn owned_place(p: &Program, id: ExprId) -> Option<Place> {
    place_of(p, id).filter(|_| p.is_owned(p.exprs[id as usize].ty))
}

/// The expression before all fields, indexes, keys and parts.
fn root(p: &Program, id: ExprId) -> ExprId {
    match p.exprs[id as usize].kind {
        TExprKind::Field { base, .. } | TExprKind::Index { base, .. } | TExprKind::Key { base, .. } | TExprKind::Part { base, .. } => root(p, base),
        _ => looked_up(p, id).map_or(id, |(map, _)| root(p, map)),
    }
}

/// Whether a change of one place can change or end the other. Two indexes always count
/// as equal, and so do two keys and two parts. A place overlaps its own beginning.
fn overlaps(a: &Place, b: &Place) -> bool {
    let same = |x: &PlaceStep, y: &PlaceStep| !matches!((&x.kind, &y.kind), (StepKind::Field(f), StepKind::Field(g)) if f != g);
    a.local == b.local && a.steps.iter().zip(&b.steps).all(|(x, y)| same(x, y))
}

// ---------------------------------------------------------------- changes

/// A `take` or an `edit` inside an expression, at any depth.
pub(crate) struct Change {
    pub place: Place,
    pub is_edit: bool,
    /// The whole `take x` or `edit x`.
    pub at: Span,
    /// The innermost call around it, also of a built-in function, if it is inside the
    /// expression.
    pub call: Option<Span>,
    /// An `edit` for a run, which cannot change how many elements there are.
    pub is_run: bool,
}

/// Everything in an expression that changes a variable. The rules about overlap (O8)
/// ask this, and the C output asks it too before it reads a variable late (O10).
/// `keeps` says whether the position of the expression keeps an owned value.
pub(crate) fn changes(p: &Program, id: ExprId, keeps: bool) -> Vec<Change> {
    let mut out = vec![];
    find_changes(p, id, keeps, None, &mut out);
    out
}

fn find_changes(p: &Program, id: ExprId, keeps: bool, call: Option<Span>, out: &mut Vec<Change>) {
    let e = &p.exprs[id as usize];
    match &e.kind {
        TExprKind::Take(x) => {
            out.extend(owned_place(p, *x).map(|place| Change { place, is_edit: false, at: e.span, call, is_run: false }));
            return;
        }
        // The call around it says whether it is for a run.
        TExprKind::Edit { place, .. } => out.push(Change { place: place.clone(), is_edit: true, at: e.span, call, is_run: false }),
        // `(take u).name` gets a C016 where the value is kept, and its fix has no `take`.
        // So this `take` does not count, or one mistake would give two reports. The indexes
        // and ends count: in `f((take t)[0..cut(edit u)], u)` they change another argument.
        TExprKind::Field { base, .. } | TExprKind::Index { base, .. } | TExprKind::Key { base, .. } | TExprKind::Part { base, .. } if keeps && p.is_owned(e.ty) && matches!(p.exprs[root(p, *base) as usize].kind, TExprKind::Take(_)) => {
            let mut path = id;
            loop {
                match p.exprs[path as usize].kind {
                    TExprKind::Field { base, .. } => path = base,
                    TExprKind::Index { base, index } | TExprKind::Key { base, key: index } => {
                        find_changes(p, index, false, call, out);
                        path = base;
                    }
                    TExprKind::Part { base, from, to } => {
                        find_changes(p, from, false, call, out);
                        find_changes(p, to, false, call, out);
                        path = base;
                    }
                    _ => return,
                }
            }
        }
        _ => {}
    }
    let call = if matches!(e.kind, TExprKind::Call { .. } | TExprKind::Builtin { .. }) { Some(e.span) } else { call };
    for (i, c) in children(p, id).into_iter().enumerate() {
        let hold = match &e.kind {
            TExprKind::Call { func, .. } => p.funcs[*func as usize].params.get(i).map(|l| l.hold),
            TExprKind::Builtin { func, .. } => func.holds().get(i).copied(),
            _ => None,
        };
        let keeps = match &e.kind {
            TExprKind::Array(_) | TExprKind::List(_) | TExprKind::Map(_) | TExprKind::Struct { .. } | TExprKind::Variant { .. } => true,
            TExprKind::Call { .. } => hold == Some(Hold::Own),
            // The first one is what the cases look at.
            TExprKind::Match { .. } | TExprKind::Catch { .. } => i > 0,
            _ => false,
        };
        let first = out.len();
        find_changes(p, c, keeps, call, out);
        // An `edit` comes before the changes in its indexes.
        if hold == Some(Hold::EditRun) && matches!(p.exprs[c as usize].kind, TExprKind::Edit { .. }) {
            out[first].is_run = true;
        }
    }
}

/// What a position does with its operand, or that the operand has the wrong word for it.
/// Then the rules about overlap leave it out, because the word is the first mistake.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    Look,
    Edit,
    Keep,
    Wrong,
}

fn use_of(p: &Program, id: ExprId, hold: Hold) -> Use {
    match (hold, &p.exprs[id as usize].kind) {
        (Hold::Edit | Hold::EditRun, TExprKind::Edit { .. }) => Use::Edit,
        (Hold::Edit | Hold::EditRun, _) | (_, TExprKind::Edit { .. }) | (Hold::Look, TExprKind::Take(_)) => Use::Wrong,
        (Hold::Look, _) => Use::Look,
        (Hold::Own, _) => Use::Keep,
    }
}

/// What changes a place that a `Reading` protects.
enum By {
    Take,
    Edit,
    /// An assignment of this value.
    Value(ExprId),
}

/// Whether these statements give the variable a new value, or end the function, before
/// anything uses it. Only the order of two fixes depends on this, so an assignment inside
/// another statement does not count.
fn renews(p: &Program, stmts: &[StmtId], l: LocalId) -> bool {
    for s in stmts {
        match &p.stmts[*s as usize].kind {
            TStmtKind::Assign { place, value, .. } if place.local == l && place.steps.is_empty() => return !uses_local(p, *value, l),
            _ if mentions(p, *s, l) => return false,
            TStmtKind::Return { .. } | TStmtKind::Fail { .. } => return true,
            _ => {}
        }
    }
    false
}

/// Whether a statement uses or changes the variable, at any depth.
fn mentions(p: &Program, id: StmtId, l: LocalId) -> bool {
    let (exprs, blocks) = parts(p, id);
    let is_target = matches!(&p.stmts[id as usize].kind, TStmtKind::Assign { place, .. } if place.local == l);
    is_target || exprs.iter().any(|e| uses_local(p, *e, l)) || blocks.iter().any(|b| b.iter().any(|s| mentions(p, *s, l)))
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
        let mut r = Report::error(code, message, at, Some(self.p.complete_fix(self.p.viewer, fix)));
        r.func = Some(self.p.funcs[self.func].name.clone());
        self.reports.push(r);
    }

    fn local(&self, l: LocalId) -> &Local {
        &self.p.funcs[self.func].locals[l as usize]
    }

    fn name(&self, l: LocalId) -> String {
        self.local(l).name.clone()
    }

    fn source(&self, span: Span) -> String {
        one_line(&self.p.text[span.start as usize..span.end as usize])
    }

    fn place_text(&self, place: &Place) -> String {
        if place.steps.is_empty() { self.name(place.local) } else { self.source(place.span) }
    }

    /// The text to write instead of a `take`: the call around it with a copy, on one
    /// line.
    fn with_copy(&self, name: &str, take: Span, call: Option<Span>) -> String {
        let Some(s) = call else { return format!("write `copy({name})`") };
        let text = &self.p.text;
        let (before, after) = (&text[s.start as usize..take.start as usize], &text[take.end as usize..s.end as usize]);
        format!("write `{}`", joined_call(&format!("{before}copy({name}){after}")))
    }

    /// C018 for a change next to a use of `looked`, which is an `edit` too with `is_edit`.
    /// `is_first` says that `looked` stands before the change and has its old value.
    /// `what` names the thing around both, and `call` is that thing if it is a call.
    fn overlapping(&mut self, change: &Change, looked: &Place, is_edit: bool, is_first: bool, what: &str, call: Option<Span>) {
        let name = self.place_text(&change.place);
        let shown = self.place_text(looked);
        let words = (if change.is_edit { "edit" } else { "take" }, if is_edit { "edit " } else { "" });
        let message = format!("`{} {name}` and `{}{shown}` overlap in this {what}", words.0, words.1);
        // An `edit` stands always in a call. If that is the one around both, it is an
        // argument of it.
        let is_direct = change.call.is_none() && call.is_some();
        let fix = if !change.is_edit {
            self.with_copy(&name, change.at, change.call.or(call))
        } else if is_direct && is_edit {
            self.one_edit(&change.place, looked)
        } else {
            // The inner result before a first look would change what that look sees.
            let part = if is_direct || is_first { (looked.span, format!("`copy({shown})`")) } else { (change.call.unwrap_or(change.at), "the inner result".to_string()) };
            self.lets.push((self.reports.len(), part.0, part.1));
            String::new()
        };
        self.report("C018", message, change.at, fix);
    }

    /// The fix for two `edit` arguments of one call.
    fn one_edit(&self, a: &Place, b: &Place) -> String {
        let index = |s: &PlaceStep| if let StepKind::Index(i) | StepKind::Key(i) = s.kind { Some(i) } else { None };
        let is_field = |s: &PlaceStep| matches!(s.kind, StepKind::Field(_));
        if let Some(i) = a.steps.iter().zip(&b.steps).position(|(x, y)| !is_field(x) && !is_field(y)) {
            let before = Place { local: a.local, steps: a.steps[..i].to_vec(), span: i.checked_sub(1).map_or(a.span, |last| a.steps[last].span) };
            let name = self.place_text(&before);
            let (Some(x), Some(y)) = (index(&a.steps[i]), index(&b.steps[i])) else {
                return format!("pass `edit {name}` once, and tell the function where the parts are");
            };
            if matches!(a.steps[i].kind, StepKind::Key(_)) {
                return format!("pass `edit {name}` and both keys");
            }
            // `a` stands behind `b` in the call. Two owned elements usually trade places.
            let [first, second] = [y, x].map(|e| self.source(self.p.exprs[e as usize].span));
            let is_whole = a.steps.len() == i + 1 && b.steps.len() == i + 1 && self.p.is_owned(a.steps[i].ty);
            let swap = if is_whole { format!(", or use `swap(edit {name}, {first}, {second})`") } else { String::new() };
            return format!("pass `edit {name}` and both indexes{swap}");
        }
        // One `edit` cannot stand for two parameters of the same type.
        if a.steps.len() == b.steps.len() {
            return "use two different variables".to_string();
        }
        let shorter = if a.steps.len() < b.steps.len() { a } else { b };
        format!("pass `edit {}` once", self.place_text(shorter))
    }

    /// C017 for a value that the `take` at `taken` moved away. `fix` is for a mistake that
    /// has a better one than the usual.
    fn gone(&mut self, path: &OwnPath, taken: Span, at: Span, message: String, fix: Option<String>) {
        if !self.reported.insert((path.clone(), taken)) {
            return;
        }
        let name = self.path_text(path);
        let again = if self.local(path.local).can_change() { format!(", or give `{name}` a new value first") } else { String::new() };
        let fix = fix.unwrap_or_else(|| format!("write `copy({name})` on line {}{again}", line_mark(taken.start)));
        self.report("C017", message, at, fix);
    }

    /// C017 for each `edit` parameter without a value at a way out of the function: the
    /// caller gets the variable back there. `call` is the call before a `?`.
    fn way_out(&mut self, way: &str, at: Option<Span>, call: Option<ExprId>) {
        let all: Vec<(OwnPath, Span)> = self.state.gone.iter().filter(|(path, _)| self.edits.contains(&path.local)).map(|(path, taken)| (path.clone(), *taken)).collect();
        for (path, taken) in all {
            self.state.gone.remove(&path);
            let name = self.path_text(&path);
            let is_inside = |outer: Span| outer.start <= taken.start && taken.end <= outer.end;
            let fix = match (call, at) {
                (Some(call), _) if self.is_taken_by(call, &path) => Some(format!("pass `edit {name}`, so that it keeps a value after an error")),
                // Another argument of a call around the `?`, or a field of a literal.
                (Some(_), Some(at)) if is_inside(self.stmt_at) && !is_inside(at) => Some(format!("calculate `{}` in a `let` before the `take`", self.source(at))),
                _ => None,
            };
            self.gone(&path, taken, at.unwrap_or(taken), format!("`{name}` has no value at {way}"), fix);
        }
    }

    /// Whether the variable or field goes into this call with `take`.
    fn is_taken_by(&self, call: ExprId, path: &OwnPath) -> bool {
        let TExprKind::Call { args, .. } = &self.p.exprs[call as usize].kind else { return false };
        args.iter().any(|a| matches!(self.p.exprs[*a as usize].kind, TExprKind::Take(x) if place_of(self.p, x).is_some_and(|place| path_of(&place) == *path)))
    }

    // ------------------------------------------------------------ states

    fn path_text(&self, path: &OwnPath) -> String {
        let (mut text, mut ty) = (self.name(path.local), self.local(path.local).ty);
        for f in &path.fields {
            let field = self.p.field(ty, *f);
            text.push_str(&format!(".{}", field.name));
            ty = field.ty;
        }
        text
    }

    /// What is left of this variable or field when `gone` is gone: the path itself, or the
    /// owned fields inside it that still have a value. A plain field never ends.
    fn rest(&self, path: OwnPath, gone: &Gone) -> Vec<OwnPath> {
        let ty = path.fields.iter().fold(self.local(path.local).ty, |ty, f| self.p.field(ty, *f).ty);
        let mut out = vec![];
        self.add_rest(path, ty, gone, &mut out);
        out
    }

    fn add_rest(&self, path: OwnPath, ty: TyId, gone: &Gone, out: &mut Vec<OwnPath>) {
        if gone.keys().any(|g| g.holds(&path)) {
            return;
        }
        if !gone.keys().any(|g| path.holds(g)) {
            return out.push(path);
        }
        let Ty::Struct(s) = self.p.types[ty as usize] else { unreachable!("only a field can be gone without the rest") };
        for (i, field) in self.p.structs[s as usize].fields.iter().enumerate().filter(|(_, f)| self.p.is_owned(f.ty)) {
            let mut inner = path.clone();
            inner.fields.push(i as u32);
            self.add_rest(inner, field.ty, gone, out);
        }
    }

    /// What a way with this state must free to arrive at `joined`.
    fn missing(&self, way: &State, joined: &State) -> Vec<OwnPath> {
        if way.dead {
            return vec![];
        }
        joined.gone.keys().flat_map(|path| self.rest(path.clone(), &way.gone)).collect()
    }

    /// The variables from `scope[base..]` that have a value here, or what is left of them.
    fn alive(&self, base: usize) -> Vec<OwnPath> {
        if self.state.dead {
            return vec![];
        }
        self.scope[base..].iter().flat_map(|l| self.rest(whole(*l), &self.state.gone)).collect()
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
        let olds: Vec<(ExprId, LocalId)> = func.olds.iter().map(|o| (o.expr, o.local)).collect();
        let params = func.params.len() as LocalId;
        // Nothing is gone inside a contract, so the scope holds only names that own a
        // part of a made value.
        self.scope.clear();
        for (part, exprs) in [(Part::Other, others), (Part::Ensures, ensures)] {
            self.part = part;
            for e in exprs {
                self.state = State::default();
                self.walk(e);
            }
        }
        self.part = Part::Other;
        for (e, _) in &olds {
            self.state = State::default();
            self.old = Some(*e);
            self.give(*e);
        }
        self.old = None;
        self.part = Part::Body;
        self.state = State::default();
        self.edits = (0..params).filter(|l| self.local(*l).hold == Hold::Edit && self.p.is_owned(self.local(*l).ty)).collect();
        // The body does not free the old values: `ensures` still needs them. Only an error does,
        // because no `ensures` runs after it.
        for (_, l) in olds {
            self.declare(l);
        }
        self.olds = self.scope.len();
        for l in 0..params {
            self.declare(l);
        }
        self.block(&mut body, self.olds);
        self.scope.clear();
        let end = format!("the end of `{}`", self.p.funcs[f].name);
        self.way_out(&end, None, None);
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
                TStmtKind::Continue => self.next_round(stmts, self.p.stmts[s as usize].span),
                _ => self.stmt(s),
            }
            stmts.push(s);
        }
        let frees = self.alive(base);
        self.add_free(stmts, frees);
        for l in self.scope.drain(base..) {
            self.state.restore(&whole(l));
        }
    }

    fn leave_loop(&mut self, stmts: &mut Vec<StmtId>) {
        // A `break` outside a loop has its report already.
        if let Some(height) = self.loops.last().map(|l| l.height) {
            let frees = self.alive(height);
            let mut state = self.state.clone();
            self.scope[height..].iter().for_each(|l| state.restore(&whole(*l)));
            // What the other exits need is known only after the loop.
            let free = (!(self.scope.is_empty() && self.edits.is_empty()) && !state.dead).then(|| self.free(frees));
            stmts.extend(free);
            self.loops.last_mut().expect("a loop is open").breaks.push((free, state));
        }
        self.state = State::dead();
    }

    fn next_round(&mut self, stmts: &mut Vec<StmtId>, at: Span) {
        if let Some(height) = self.loops.last().map(|l| l.height) {
            let mut frees = self.alive(height);
            self.scope[height..].iter().for_each(|l| self.state.restore(&whole(*l)));
            frees.extend(self.back(Some(at)));
            self.add_free(stmts, frees);
        }
        self.state = State::dead();
    }

    /// A way back to the start of the innermost loop: this `continue`, or the end of the
    /// body. Returns what it must free.
    fn back(&mut self, jump: Option<Span>) -> Vec<OwnPath> {
        // Often the body does give a new value, but behind the `continue`.
        let way = jump.map_or(String::new(), |at| format!(", and the `continue` on line {} starts the next round without a new value", line_mark(at.start)));
        let entry = self.loops.last().expect("a loop is open").entry.clone();
        for (path, taken) in self.state.gone.clone() {
            if !entry.gone.keys().any(|g| g.holds(&path)) {
                let message = format!("`{}` may be gone: an earlier round of this loop takes it on line {}{way}", self.path_text(&path), line_mark(taken.start));
                self.gone(&path, taken, taken, message, None);
            }
        }
        self.missing(&self.state, &entry)
    }

    /// The body of a loop. `normal` is the state at the normal end. Returns what that
    /// end must free.
    fn rounds(&mut self, body: &mut Vec<StmtId>, normal: State) -> Vec<OwnPath> {
        self.block(body, self.scope.len());
        let frees = self.back(None);
        self.add_free(body, frees);
        let breaks = self.loops.pop().expect("a loop is open").breaks;
        let ways: Vec<State> = std::iter::once(&normal).chain(breaks.iter().map(|b| &b.1)).cloned().collect();
        let joined = State::join(&ways);
        for (free, state) in &breaks {
            let more = self.missing(state, &joined);
            if let Some(TStmtKind::Free(frees)) = free.map(|s| &mut self.p.stmts[s as usize].kind) {
                frees.extend(more);
            }
        }
        let exit_frees = self.missing(&normal, &joined);
        self.state = joined;
        exit_frees
    }

    fn open_loop(&mut self) {
        self.loops.push(Loop { entry: self.state.clone(), height: self.scope.len(), breaks: vec![] });
    }

    /// Several blocks of which one runs. A block of a `match` comes with its pattern.
    fn blocks(&mut self, mut blocks: Vec<(Option<(&Subject, &TPattern)>, &mut Vec<StmtId>)>) {
        let before = self.state.clone();
        let mut ways = vec![];
        for (case, b) in &mut blocks {
            self.state = before.clone();
            let (scope, readings) = (self.scope.len(), self.readings.len());
            if let Some((subject, pat)) = case {
                self.open_case(subject, pat);
            }
            // The names of the pattern end with the block.
            self.block(b, scope);
            self.readings.truncate(readings);
            ways.push(self.state.clone());
        }
        let joined = State::join(&ways);
        for ((_, b), way) in blocks.into_iter().zip(&ways) {
            let frees = self.missing(way, &joined);
            self.add_free(b, frees);
        }
        self.state = joined;
    }

    // ------------------------------------------------------------ cases

    /// The caller has walked the scrutinee.
    fn subject(&self, scrutinee: ExprId, at: Span) -> Subject {
        let owns = self.p.makes_value(scrutinee) && self.p.is_owned(self.p.exprs[scrutinee as usize].ty);
        let is_made = match self.p.exprs[root(self.p, scrutinee) as usize].kind {
            TExprKind::Local(l) => self.brief.contains(&l),
            // It lives until the last `ensures`.
            TExprKind::Result | TExprKind::Old(_) => false,
            _ => true,
        };
        Subject { at, owns, place: place_of(self.p, scrutinee), is_made, is_renewed: false }
    }

    /// The names of the pattern begin. Only owned ones matter: a plain field is copied.
    fn open_case(&mut self, subject: &Subject, pat: &TPattern) {
        let TPatternKind::Variant { binds, .. } = &pat.kind else { return };
        let names: Vec<LocalId> = binds.iter().map(|b| b.local).filter(|l| self.p.is_owned(self.local(*l).ty)).collect();
        if names.is_empty() {
            return;
        }
        if subject.owns {
            names.iter().for_each(|l| self.declare(*l));
        } else if let Some(place) = &subject.place {
            self.readings.push(Reading { place: place.clone(), at: subject.at, is_loop: false, is_indexed: false, calls: self.calls.len(), is_renewed: subject.is_renewed, is_keys: false, names: names.clone() });
        }
        if self.part != Part::Body && subject.is_made {
            self.brief.extend(names);
        }
    }

    /// C018 for a change of a place that a name of a pattern or a `for` looks into.
    fn is_read(&mut self, place: &Place, at: Span, by: By) -> bool {
        let Some(r) = self.readings.iter().find(|r| r.reads(place)) else { return false };
        let (changed, read) = (self.place_text(place), self.place_text(&r.place));
        let what = if changed == read { "it".to_string() } else { format!("`{read}`") };
        let message = format!("`{changed}` cannot change while the `{}` on line {} reads {what}", if r.is_loop { "for" } else { "match" }, line_mark(r.at.start));
        // An array with plain elements has no `copy`, because a `let` copies it.
        let is_plain = !self.p.is_owned(self.p.place_ty(&self.p.funcs[self.func].locals, &r.place));
        // `match take x` leaves `x` without a value, so it is a C017 if something uses
        // `x` before the next assignment.
        let can_take = self.can_take(&r.place);
        let fix = match by {
            By::Take => self.with_copy(&changed, at, self.calls[r.calls..].last().copied()),
            _ if r.is_indexed => format!("loop over `0..len({read})` and use the index"),
            _ if r.is_loop && is_plain => format!("store `{read}` in a `let` before the loop, and loop over that"),
            _ if r.is_loop => format!("loop over `copy({read})`"),
            By::Edit => format!("write `match copy({read})`"),
            By::Value(v) if !can_take || uses_local(self.p, v, r.place.local) => format!("write `match copy({read})`"),
            _ if r.is_renewed => format!("write `match take {read}` or `match copy({read})`"),
            _ => format!("write `match copy({read})`, or `match take {read}` if nothing uses `{read}` after it"),
        };
        self.report("C018", message, at, fix);
        true
    }

    /// Whether a loop over the indexes can do the same as a loop over this place, which is no
    /// longer read then. Not for a text: an index would turn its characters into bytes. Not for a
    /// map, which has no indexes. Not for a part: the indexes stop with R003 only after some rounds, or never.
    fn can_use_index(&self, read: &Place, body: &[StmtId]) -> bool {
        let is_part = read.steps.last().is_some_and(|s| matches!(s.kind, StepKind::Part(..)));
        let ty = read.steps.last().map_or(self.local(read.local).ty, |s| s.ty);
        ty != TEXT && self.p.map_parts(ty).is_none() && !is_part && self.keeps_elements(read, body)
    }

    /// Whether each index of the list stays right in all rounds: these statements change only
    /// elements of it, also through a run, or `push` to it. Everything else can make the list shorter or move its
    /// elements. A `take` does not count, because its fix is a `copy`.
    fn keeps_elements(&self, list: &Place, stmts: &[StmtId]) -> bool {
        let is_inside = |place: &Place| !overlaps(place, list) || place.steps.len() > list.steps.len();
        let is_push = |c: &Change| c.place.steps.len() == list.steps.len() && c.call.is_some_and(|call| self.source(call).starts_with("push("));
        stmts.iter().all(|s| {
            let (exprs, blocks) = parts(self.p, *s);
            let is_target_right = !matches!(&self.p.stmts[*s as usize].kind, TStmtKind::Assign { place, .. } if !is_inside(place));
            is_target_right
                && exprs.iter().flat_map(|e| changes(self.p, *e, false)).all(|c| !c.is_edit || is_inside(&c.place) || is_push(&c) || c.is_run && c.place.steps.len() == list.steps.len())
                && blocks.iter().all(|b| self.keeps_elements(list, b))
        })
    }

    /// Walks the indexes, the keys and the ends of a part in a target or an `edit` from left to
    /// right. Returns whether there is an index or a key.
    fn indexes(&mut self, place: &Place) -> bool {
        let mut before = Place { local: place.local, steps: vec![], span: place.span };
        let mut has_index = false;
        for step in &place.steps {
            let (ends, what) = match step.kind {
                StepKind::Index(i) => (vec![i], "index"),
                StepKind::Key(key) => (vec![key], "key"),
                StepKind::Part(from, to) => (vec![from, to], "part"),
                StepKind::Field(_) => (vec![], ""),
            };
            has_index |= matches!(what, "index" | "key");
            for end in ends {
                self.look(end, "[..]");
                self.taken_inside(end, false, &before, what);
            }
            before.steps.push(step.clone());
            before.span = step.span;
        }
        has_index
    }

    fn stmt(&mut self, id: StmtId) {
        self.stmt_at = self.p.stmts[id as usize].span;
        // The walk changes the rest of the tree too, so the node is taken out.
        let mut kind = std::mem::replace(&mut self.p.stmts[id as usize].kind, TStmtKind::Free(vec![]));
        match &mut kind {
            TStmtKind::Let { local, init } => {
                self.give(*init);
                self.declare(*local);
            }
            TStmtKind::Assign { place, value, frees } => {
                // First, because its fix also allows a `take` of this place inside the
                // new value. So that `take` gets no report of its own.
                let hidden = self.is_read(place, place.span, By::Value(*value)).then(|| self.readings.clone());
                if hidden.is_some() {
                    self.readings.retain(|r| !r.reads(place));
                }
                let reports = self.reports.len();
                let has_index = self.indexes(place);
                self.give(*value);
                if let Some(all) = hidden {
                    self.readings = all;
                }
                // An element is found before the value is made. A field is found after
                // it, but then its struct must still be there.
                if has_index && self.reports.len() == reports {
                    self.taken_inside(*value, true, place, "assignment");
                }
                let path = path_of(place);
                if !self.p.is_owned(self.local(place.local).ty) {
                    // Nothing here can be gone.
                } else if !place.steps.is_empty() && self.reports.len() > reports {
                    // The fix for the new value or an index can correct this too.
                    self.forget(&[place.local]);
                } else if !has_path(place) || self.state.gone.keys().any(|g| *g != path && g.holds(&path)) {
                    // An element, or a field of something that is gone as a whole.
                    self.is_gone(place, place.span);
                } else if self.p.is_owned(place.steps.last().map_or(self.local(place.local).ty, |s| s.ty)) {
                    // What was taken, maybe by the new value itself, is gone. The rest ends.
                    if !self.state.dead || !path.fields.is_empty() {
                        frees.extend(self.rest(path.clone(), &self.state.gone));
                    }
                    self.state.restore(&path);
                }
            }
            TStmtKind::Expr(e) => self.walk(*e),
            TStmtKind::If { cond, then, otherwise } => {
                self.walk(*cond);
                self.blocks(vec![(None, then), (None, otherwise)]);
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
            TStmtKind::ForEach { items, body, exit_frees, .. } => {
                self.look(*items, "for");
                self.open_loop();
                let normal = self.state.clone();
                let readings = self.readings.len();
                // Always, also without an owned name: the loop itself reads the text again in
                // each round. A made value has no place, and nobody can name it.
                if let Some(place) = place_of(self.p, *items) {
                    let is_indexed = self.can_use_index(&place, body);
                    let is_keys = self.p.map_parts(self.p.exprs[*items as usize].ty).is_some();
                    self.readings.push(Reading { place, at: self.p.stmts[id as usize].span, is_loop: true, is_indexed, calls: self.calls.len(), is_renewed: false, is_keys, names: vec![] });
                }
                *exit_frees = self.rounds(body, normal);
                self.readings.truncate(readings);
            }
            TStmtKind::Match { scrutinee, arms } => {
                self.walk(*scrutinee);
                let mut subject = self.subject(*scrutinee, self.p.stmts[id as usize].span);
                if let Some(Place { local, .. }) = owned_place(self.p, *scrutinee).filter(|place| place.steps.is_empty()) {
                    subject.is_renewed = arms.iter().all(|a| renews(self.p, &a.body, local));
                }
                self.blocks(arms.iter_mut().map(|a| (Some((&subject, &a.pat)), &mut a.body)).collect());
            }
            TStmtKind::Return { value, frees } => {
                if let Some(v) = value {
                    self.give_out(*v, "return");
                }
                self.way_out("this `return`", Some(self.stmt_at), None);
                *frees = self.alive(self.olds);
                self.state = State::dead();
            }
            TStmtKind::Fail { value, frees } => {
                self.give_out(*value, "fail");
                self.way_out("this `fail`", Some(self.stmt_at), None);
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
        if !self.p.is_owned(e.ty) || self.p.makes_value(id) {
            return self.walk(id);
        }
        let start = root(self.p, id);
        let TExpr { kind, span, .. } = self.p.exprs[start as usize].clone();
        // The fix for a part of `take x` copies it from `x`, so here `x` keeps its value.
        let taken = if let TExprKind::Take(x) = kind { place_of(self.p, x) } else { None };
        let is_gone = place_of(self.p, id).or(taken.clone()).is_some_and(|place| self.is_path_gone(&place, span));
        let before = self.reports.len();
        // One mistake gives one report, and a mistake inside comes first.
        self.walk_inside(id);
        if is_gone || self.reports.len() > before {
            return;
        }
        let text = self.source(at);
        // A part of a made value needs the copy also after a `let`, so the fix names no `let`.
        let fix = match taken {
            Some(place) => format!("write `copy({})`", self.without_take(at, span, &place)),
            None if self.part == Part::Body && place_of(self.p, id).is_some_and(|place| self.can_take(&place)) => format!("write `take {text}` to give it away, or `copy({text})`"),
            None if self.old == Some(id) => format!("write `old(copy({text}))`"),
            None => format!("write `copy({text})`"),
        };
        // All calls can use a plain type, so the text says why this one counts as owned.
        let ty = self.p.exprs[id as usize].ty;
        let why = if self.p.can_be_owned(ty) { format!("has the type `{}`, which can be an owned type", self.p.type_name(ty)) } else { "is owned".to_string() };
        self.report("C016", format!("`{text}` {why}, so it is not copied here"), at, fix);
    }

    /// The value of a `return` or `fail`, whose name is `word`. A whole variable of the
    /// function goes out without a word, because nothing can use it later. It becomes a
    /// `Take`, so the engines know only that form. A name of a pattern can look into a
    /// variable that leaves here, because nothing reads the name after that.
    fn give_out(&mut self, id: ExprId, word: &str) {
        let TExpr { kind, ty, span } = self.p.exprs[id as usize].clone();
        match kind {
            TExprKind::Take(x) => {
                if let Some(l) = self.can_leave(x) {
                    let name = self.name(l);
                    self.report("C021", format!("`{word}` gives `{name}` away, so it needs no `take`"), span, "remove `take`".to_string());
                }
                self.take(x, span, true);
            }
            TExprKind::Local(_) if self.can_leave(id).is_some() => {
                self.p.exprs.push(TExpr { kind, ty, span });
                let x = self.p.exprs.len() as ExprId - 1;
                self.p.exprs[id as usize].kind = TExprKind::Take(x);
                self.take(x, span, true);
            }
            _ => self.give(id),
        }
    }

    /// The variable, if the expression is a whole one with an owned value of the function.
    /// The caller has an `edit` parameter back after the call, so that one cannot leave.
    fn can_leave(&self, id: ExprId) -> Option<LocalId> {
        let TExprKind::Local(l) = self.p.exprs[id as usize].kind else { return None };
        let local = self.local(l);
        (local.hold == Hold::Own && self.p.is_owned(local.ty)).then_some(l)
    }

    /// Whether a fix can offer `take` for this place: the function owns the variable, and
    /// the path has only fields, because nothing can be taken out of an array (O3).
    fn can_take(&self, place: &Place) -> bool {
        self.local(place.local).hold == Hold::Own && has_path(place)
    }

    /// The text of a path that begins with `take` of this place, but without the word.
    fn without_take(&self, path: Span, take: Span, place: &Place) -> String {
        let text = &self.p.text;
        let (before, after) = (&text[path.start as usize..take.start as usize], &text[take.end as usize..path.end as usize]);
        let (before, after) = match (before.strip_suffix('('), after.strip_prefix(')')) {
            (Some(b), Some(a)) => (b, a),
            _ => (before, after),
        };
        one_line(&format!("{before}{}{after}", self.place_text(place)))
    }

    /// Walks a path, but without the variable at its start, also after `take`. `give`
    /// and `overlap` have looked at it. An index or an end of a part can have a mistake of
    /// its own, as in `let a = t[0..cut(edit t)];`.
    fn walk_inside(&mut self, id: ExprId) {
        match self.p.exprs[id as usize].kind {
            TExprKind::Field { base, .. } => self.walk_inside(base),
            TExprKind::Index { base, index } => {
                self.walk_inside(base);
                self.index(base, index, "index");
            }
            TExprKind::Key { base, key } => {
                self.walk_inside(base);
                self.index(base, key, "key");
            }
            TExprKind::Builtin { ref args, .. } if self.p.looks_into_map(id) && place_of(self.p, args[0]).is_some() => {
                let (map, key) = (args[0], args[1]);
                self.walk_inside(map);
                self.index(map, key, "key");
            }
            TExprKind::Part { base, from, to } => {
                self.walk_inside(base);
                self.index(base, from, "part");
                self.index(base, to, "part");
            }
            TExprKind::Local(_) => {}
            TExprKind::Take(x) if place_of(self.p, x).is_some() => {}
            TExprKind::Edit { ref place, .. } => {
                let place = place.clone();
                self.indexes(&place);
            }
            _ => self.walk(id),
        }
    }

    /// An index, a key, or one end of a part. `what` says which.
    fn index(&mut self, base: ExprId, index: ExprId, what: &str) {
        self.look(index, "[..]");
        if let Some(place) = place_of(self.p, base) {
            self.taken_inside(index, false, &place, what);
        }
    }

    /// C018 if this expression changes a place that is found before the expression runs,
    /// and used after it. This counts for plain types too. `keeps` is for `changes`.
    fn taken_inside(&mut self, inside: ExprId, keeps: bool, place: &Place, what: &str) {
        if let Some(c) = changes(self.p, inside, keeps).into_iter().find(|c| overlaps(&c.place, place)) {
            // The place is found first, but its value is used after the change.
            self.overlapping(&c, place, false, false, what, None);
            self.forget(&[place.local]);
        }
    }

    /// A position that only looks. `who` is the function or operator, for the report.
    fn look(&mut self, id: ExprId, who: &str) {
        let e = &self.p.exprs[id as usize];
        let at = e.span;
        if let TExprKind::Take(x) = e.kind {
            if let Some(place) = owned_place(self.p, x) {
                let name = self.place_text(&place);
                self.report("C021", format!("`{who}` only looks at `{name}`, so `take` would throw it away"), at, "remove `take`".to_string());
                self.is_gone(&place, at);
                return;
            }
        }
        self.walk(id);
    }

    /// `is_gone` for a path in an expression. If the whole variable is gone, the report
    /// points to its name at `name_at`.
    fn is_path_gone(&mut self, place: &Place, name_at: Span) -> bool {
        let is_partly = self.state.gone.keys().any(|g| g.local == place.local && !g.fields.is_empty());
        self.is_gone(place, if is_partly { place.span } else { name_at })
    }

    /// Whether a place in an owned variable, or a part of it, has no value here. Then it has
    /// its report.
    fn is_gone(&mut self, place: &Place, at: Span) -> bool {
        let l = place.local;
        let is_param = (l as usize) < self.p.funcs[self.func].params.len();
        if self.part == Part::Ensures && is_param && self.local(l).hold == Hold::Own {
            let message = format!("`{}` is gone when `ensures` is checked, because the function takes it", self.name(l));
            // Not more than the parameter and its fields: an index can use `result`. The report
            // points at the text that the fix replaces.
            let fields = place.steps.iter().take_while(|s| matches!(s.kind, StepKind::Field(_))).last();
            let (at, ty) = fields.map_or((at, self.local(l).ty), |s| (s.span, s.ty));
            let text = self.source(at);
            let around = self.calls.last().filter(|call| [format!("len({text})"), format!("copy({text})")].contains(&self.source(**call)));
            let (at, value) = match around {
                Some(call) => (*call, self.source(*call)),
                None if self.p.is_owned(ty) => (at, format!("copy({text})")),
                None => (at, text),
            };
            self.report("C017", message, at, format!("write `old({value})`"));
            return true;
        }
        let path = path_of(place);
        let Some((gone, taken)) = self.state.gone.iter().find(|(g, _)| g.holds(&path) || path.holds(g)).map(|(g, taken)| (g.clone(), *taken)) else { return false };
        let mut message = format!("`{}` was taken on line {}", self.path_text(&gone), line_mark(taken.start));
        if !gone.holds(&path) {
            message = format!("`{}` is not whole: {message}", self.path_text(&path));
        }
        self.gone(&gone, taken, at, message, None);
        self.state.restore(&path);
        self.state.gone.remove(&gone);
        true
    }

    /// `leaves` is true for the whole value of a `return` or `fail`.
    fn take(&mut self, x: ExprId, at: Span, leaves: bool) {
        let e = &self.p.exprs[x as usize];
        let is_owned = self.p.is_owned(e.ty);
        let text = self.source(e.span);
        let Some(place) = place_of(self.p, x).filter(|_| is_owned) else {
            let what = if is_owned { "a new value, so it needs no `take`" } else { "plain, so it is copied" };
            self.report("C021", format!("`{text}` is {what}"), at, "remove `take`".to_string());
            return self.walk(x);
        };
        let l = place.local;
        let name = self.name(l);
        // A run is no list that could be moved: it can be a part of one, or an array.
        let is_run = self.local(l).hold == Hold::EditRun;
        if self.local(l).hold == Hold::Look || is_run && place.steps.is_empty() {
            let is_param = (l as usize) < self.p.funcs[self.func].params.len();
            let (why, more) = if is_param {
                // The parameters of `main` have only one form.
                let has_no_take = is_run || self.p.funcs[self.func].name == "main";
                ("belongs to the caller", if has_no_take { String::new() } else { ", or declare the parameter with `take`".to_string() })
            } else {
                let of = self.readings.iter().find(|r| r.names.contains(&l)).filter(|r| self.can_take(&r.place));
                let more = of.map_or(String::new(), |r| {
                    let of = self.place_text(&r.place);
                    format!(", or `match take {of}` on line {} if nothing uses `{of}` after it", line_mark(r.at.start))
                });
                ("looks into another value, so it cannot be given away", more)
            };
            return self.report("C021", format!("`{name}` {why}"), at, format!("write `copy({text})`{more}"));
        }
        if !leaves && self.is_read(&place, at, By::Take) {
            return;
        }
        if !self.is_gone(&place, at) && !self.state.dead {
            self.state.gone.insert(path_of(&place), at);
        }
    }

    /// The place that an operand shares with the function that gets it: one that it edits,
    /// or an owned one that it looks at. A plain value that it looks at is copied.
    fn shared_place(&self, id: ExprId, how: Use) -> Option<Place> {
        match (how, &self.p.exprs[id as usize].kind) {
            (Use::Edit, TExprKind::Edit { place, .. }) => Some(place.clone()),
            (Use::Look, _) => owned_place(self.p, id),
            _ => None,
        }
    }

    /// C018: an operand edits a place, or looks at an owned one, that another operand
    /// changes. `call` is the call around them. The order does not matter, because a call
    /// gets all its arguments at the same time. Only an `edit` in a nested call is over
    /// before that, so it does not count for another `edit`. Returns the variables of these
    /// places.
    fn overlap(&mut self, operands: &[(ExprId, Use)], call: Option<Span>) -> Vec<LocalId> {
        let mut found = vec![];
        for (i, (e, how)) in operands.iter().enumerate() {
            let Some(place) = self.shared_place(*e, *how) else { continue };
            if found.contains(&place.local) {
                continue;
            }
            let others = operands.iter().enumerate().filter(|(j, (_, how))| *j != i && *how != Use::Wrong);
            let changes = others.flat_map(|(j, (o, how))| changes(self.p, *o, *how == Use::Keep).into_iter().map(move |c| (j, c)));
            let is_edit = *how == Use::Edit;
            // `push(edit t, 'a' + cut(edit t))` is right: the nested call is over before the
            // outer one gets the value. An index would be checked before that call and used
            // after it. A nested `take` would leave no value for the outer call.
            let nests = is_edit && has_path(&place);
            let is_inner = |c: &Change| c.is_edit && c.call.is_some();
            let wrong = changes.filter(|(_, c)| overlaps(&c.place, &place) && !(nests && is_inner(c)));
            // In `f(edit t, cut(edit t), t)` the look needs the text after `cut`. So the inner
            // result comes first in a `let`, and then the copy that the first `edit` needs.
            let Some((j, c)) = wrong.min_by_key(|(j, c)| is_edit || i < *j || !is_inner(c)) else { continue };
            found.push(place.local);
            self.overlapping(&c, &place, is_edit, !is_edit && i < j, if call.is_some() { "call" } else { "comparison" }, call);
        }
        found
    }

    /// An operand that `overlap` has reported. Only its indexes can have more mistakes.
    fn is_reported(&mut self, id: ExprId, how: Use, found: &[LocalId]) -> bool {
        let is_reported = self.shared_place(id, how).is_some_and(|place| found.contains(&place.local));
        if is_reported {
            self.walk_inside(id);
        }
        is_reported
    }

    /// The arguments of the call at `at`, with the type and the word of each parameter.
    fn arguments(&mut self, name: &str, args: &[ExprId], params: &[(TyId, Hold)], at: Span) {
        let operands: Vec<(ExprId, Use)> = args.iter().zip(params).map(|(a, p)| (*a, use_of(self.p, *a, p.1))).collect();
        let found = self.overlap(&operands, Some(at));
        self.calls.push(at);
        for ((a, how), (ty, hold)) in operands.into_iter().zip(params) {
            // The type is unknown when the parameter has a mistake. Then nobody knows which
            // word is right here.
            if *ty == UNKNOWN || self.is_reported(a, how, &found) {
                continue;
            }
            match (how, hold) {
                (Use::Wrong, Hold::Edit | Hold::EditRun) => self.needs_edit(a, name, *hold == Hold::EditRun),
                // The parameter can have the type `T`, and then the value decides.
                (Use::Wrong, _) if matches!(self.p.exprs[a as usize].kind, TExprKind::Edit { .. }) => {
                    let takes = *hold == Hold::Own && self.p.is_owned(*ty) && self.p.is_owned(self.p.exprs[a as usize].ty);
                    self.needs_no_edit(a, name, takes);
                }
                (Use::Wrong | Use::Look, _) => self.look(a, name),
                (Use::Keep, _) => self.give(a),
                (Use::Edit, _) => {
                    // `types.rs` refuses it: the function could change the length. With another
                    // type the C003 is the report, and the argument stays in the tree.
                    debug_assert!(*hold == Hold::EditRun || self.p.exprs[a as usize].ty != *ty || self.shared_place(a, how).is_none_or(|place| !place.steps.is_empty() || self.local(place.local).hold != Hold::EditRun));
                    self.walk(a);
                }
            }
        }
        self.calls.pop();
        self.forget(&found);
    }

    /// C021 for an argument without the word `edit`. Only a parameter that is a run takes a
    /// part.
    fn needs_edit(&mut self, id: ExprId, name: &str, is_run: bool) {
        // `edit` replaces the wrong word.
        let x = if let TExprKind::Take(x) = self.p.exprs[id as usize].kind { x } else { id };
        let text = self.source(self.p.exprs[x as usize].span);
        let fix = if !is_run && matches!(self.p.exprs[x as usize].kind, TExprKind::Part { .. }) {
            format!("store `copy({text})` in a `var` first, and pass that with `edit`")
        } else if self.part != Part::Body || place_of(self.p, x).is_some() {
            format!("write `edit {text}`")
        } else {
            "store it in a `var` first, and pass that with `edit`".to_string()
        };
        self.report("C021", format!("`{name}` changes `{text}`"), self.p.exprs[id as usize].span, fix);
        self.walk_inside(x);
    }

    /// C021 for an argument with `edit` that the function looks at, copies or takes.
    fn needs_no_edit(&mut self, id: ExprId, name: &str, takes: bool) {
        let TExpr { kind: TExprKind::Edit { place, .. }, span, .. } = &self.p.exprs[id as usize] else { return };
        let (text, at) = (self.source(place.span), *span);
        let (message, fix) = if !takes {
            (format!("`{name}` does not change `{text}`"), "remove `edit`".to_string())
        } else {
            let take = if self.can_take(place) { format!("write `take {text}` to give it away, or `copy({text})`") } else { format!("write `copy({text})`") };
            (format!("`{name}` takes `{text}`, and does not change it for the caller"), take)
        };
        self.report("C021", message, at, fix);
        self.walk_inside(id);
    }

    /// The cases of a `match` or `catch` that gives a value. With `ok`, there is one
    /// more way, on which no case runs. Returns what that way must free.
    fn arms(&mut self, subject: &Subject, arms: &mut [TExprArm], ok: bool) -> Vec<OwnPath> {
        let before = self.state.clone();
        let mut ways = vec![];
        for a in arms.iter_mut() {
            self.state = before.clone();
            let (scope, readings, brief) = (self.scope.len(), self.readings.len(), self.brief.len());
            self.open_case(subject, &a.pat);
            self.give(a.value);
            // The names of the pattern end with the case.
            a.frees = self.alive(scope);
            for l in self.scope.drain(scope..) {
                self.state.restore(&whole(l));
            }
            self.readings.truncate(readings);
            for l in self.brief.split_off(brief) {
                if self.local(l).hold == Hold::Look {
                    a.frees.push(whole(l));
                }
            }
            ways.push(self.state.clone());
        }
        if ok {
            ways.push(before.clone());
        }
        let joined = State::join(&ways);
        for (a, way) in arms.iter_mut().zip(&ways) {
            a.frees.extend(self.missing(way, &joined));
        }
        let ok_frees = if ok { self.missing(&before, &joined) } else { vec![] };
        self.state = joined;
        ok_frees
    }

    /// An expression in the order in which it runs. The caller has looked at a variable
    /// that stands alone, so here it is only used.
    fn walk(&mut self, id: ExprId) {
        if let Some(place) = place_of(self.p, id) {
            if self.p.is_owned(self.local(place.local).ty) {
                self.is_path_gone(&place, self.p.exprs[root(self.p, id) as usize].span);
            }
            return self.walk_inside(id);
        }
        let mut kind = std::mem::replace(&mut self.p.exprs[id as usize].kind, TExprKind::Hole(vec![]));
        let at = self.p.exprs[id as usize].span;
        match &mut kind {
            TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Bool(_) | TExprKind::Text(_) | TExprKind::Result | TExprKind::Old(_) => {}
            TExprKind::Local(_) => unreachable!("a variable is a place"),
            TExprKind::Array(items) | TExprKind::List(items) | TExprKind::Map(items) => items.iter().for_each(|i| self.give(*i)),
            TExprKind::Repeat { elem, .. } => self.give(*elem),
            TExprKind::ListRepeat { elem, count } => {
                self.give(*elem);
                self.walk(*count);
            }
            TExprKind::Struct { fields, .. } | TExprKind::Variant { fields, .. } => fields.iter().for_each(|f| self.give(f.value)),
            TExprKind::Unary { operand, .. } | TExprKind::Limit { value: operand, .. } => self.walk(*operand),
            TExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, rhs, frees } => {
                self.walk(*lhs);
                let skips = self.state.clone();
                self.walk(*rhs);
                let joined = State::join(&[skips.clone(), self.state.clone()]);
                *frees = self.missing(&skips, &joined);
                self.state = joined;
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let sides = [*lhs, *rhs].map(|e| (e, use_of(self.p, e, Hold::Look)));
                let found = self.overlap(&sides, None);
                for (side, how) in sides {
                    if !self.is_reported(side, how, &found) {
                        self.look(side, op.symbol());
                    }
                }
                self.forget(&found);
            }
            TExprKind::Field { base, .. } => self.walk(*base),
            TExprKind::Index { base, index } => {
                self.walk(*base);
                self.index(*base, *index, "index");
            }
            TExprKind::Key { base, key } => {
                self.walk(*base);
                self.index(*base, *key, "key");
            }
            TExprKind::Part { base, from, to } => {
                self.walk(*base);
                self.index(*base, *from, "part");
                self.index(*base, *to, "part");
            }
            TExprKind::Call { func, args } => {
                let callee = &self.p.funcs[*func as usize];
                let name = self.p.name_for(self.p.viewer, callee.span, &callee.name);
                let params: Vec<(TyId, Hold)> = callee.params.iter().map(|l| (l.ty, l.hold)).collect();
                self.arguments(&name, args, &params, at);
            }
            TExprKind::Builtin { func, args } => {
                let params: Vec<(TyId, Hold)> = args.iter().zip(func.holds()).map(|(a, hold)| (self.p.exprs[*a as usize].ty, *hold)).collect();
                self.arguments(builtin_name(*func), args, &params, at);
            }
            TExprKind::Take(x) => self.take(*x, at, false),
            TExprKind::Edit { place, init } => {
                if let Some(value) = init {
                    self.give(*value);
                } else {
                    self.indexes(place);
                    if !self.is_read(place, at, By::Edit) && self.p.is_owned(self.local(place.local).ty) {
                        self.is_gone(place, place.span);
                    }
                }
            }
            TExprKind::Try { call, frees } => {
                self.walk(*call);
                self.way_out("this `?`", Some(at), Some(*call));
                *frees = self.alive(0);
            }
            TExprKind::Fail(stmt) => {
                let around = self.stmt_at;
                self.stmt(*stmt);
                self.stmt_at = around;
            }
            TExprKind::Catch { call, arms, frees } => {
                self.walk(*call);
                *frees = self.arms(&Subject { at, owns: true, place: None, is_made: true, is_renewed: false }, arms, true);
            }
            TExprKind::Match { scrutinee, arms } => {
                self.walk(*scrutinee);
                let subject = self.subject(*scrutinee, at);
                self.arms(&subject, arms, false);
            }
            TExprKind::Hole(_) => unreachable!("a function with a hole is skipped"),
        }
        self.p.exprs[id as usize].kind = kind;
    }

    /// After a C018, the variable counts as present: the fix copies it.
    fn forget(&mut self, found: &[LocalId]) {
        for l in found {
            self.state.restore(&whole(*l));
        }
    }
}
