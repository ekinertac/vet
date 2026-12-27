// `vet check` after the compile stages: runs every example and every function
// with generated inputs, makes each failing input small, and returns one report
// for each bug.
//
// Called by: `cli.rs`, and tests.
// Depends on: `inputs.rs` (inputs, shrinking, tokens), `interp.rs` (runs them and
// makes the first form of a report), `rules.rs` for `children`.
//
// Constraints:
// - A bug is a code and a source position. Many inputs and many callers can reach
//   the same one, and it gets one report. See `Found::rank` for which one stays.
// - A generated report depends only on the function and the arguments. So the
//   replay of a token prints the same report as the run that made the token.
// - Work is counted in steps and never in time, or the output would depend on the
//   computer. `WORK` is the limit that keeps slow functions from taking minutes.
// - A `fix` is an instruction that an agent follows literally. It is read from the
//   typed tree at the position of the bug, and left out when nothing true is known.

use crate::ast::BinOp;
use crate::inputs::{decode, encode, function_at, is_wide, seed_for, shrink, Inputs, Literals, Range, Rng};
use crate::interp::{call_counted, example_text, run_example, source_text, Limits, Outcome, Run, MAX_DEPTH};
use crate::lexer::Span;
use crate::report::{target, Report, Severity};
use crate::rules::children;
use crate::typed::*;
use crate::value::{value_text, Value};

/// The limit for one run.
const STEPS: u64 = 100_000;
const LIMITS: Limits = Limits { steps: STEPS, depth: MAX_DEPTH };

/// The inputs of one function: how many, and how much work they may take
/// together. A step and a generated number each count as 1.
const ROUNDS: [(Range, u32, u64); 2] = [(Range::Small, 200, 1_600_000), (Range::Full, 50, 400_000)];
const ALL_ROUNDS: u32 = ROUNDS[0].1 + ROUNDS[1].1;

/// How often one round draws again when the input breaks `requires`.
const TRIES: u32 = 100;

/// After so many unfinished inputs a function gets no more (ruling P21).
const MOST_UNFINISHED: u32 = 10;

/// The work that making one input smaller may take.
const SHRINK_WORK: u64 = 3_000_000;

pub struct CheckOptions {
    /// The path as the user wrote it, for the replay command.
    pub file: String,
    pub seed: u64,
    /// Check only this function.
    pub only: Option<String>,
    /// Run only this input. Needs `only`.
    pub replay: Option<String>,
}

pub struct Checked {
    /// In source order, with at most one for each code and position.
    pub reports: Vec<Report>,
    pub functions: usize,
    /// Generated inputs that satisfied `requires` and ran.
    pub inputs: u64,
    /// For a replay without a bug: how the run ended.
    pub gone: Option<String>,
}

/// Runs the checks. The error is about the options: an unknown function or a bad
/// token.
pub fn verify(p: &Program, opts: &CheckOptions) -> Result<Checked, String> {
    let c = Checker { p, file: &opts.file };
    let only = match &opts.only {
        Some(name) => {
            let found = p.funcs.iter().position(|f| f.name == *name);
            Some(found.ok_or_else(|| format!("{} has no function `{name}`", opts.file))? as u32)
        }
        None => None,
    };
    if let Some(token) = &opts.replay {
        let func = only.ok_or("--replay needs a function: FILE.FUNCTION")?;
        let args = decode(p, func, token).map_err(|e| format!("cannot use this replay token: {e}"))?;
        return Ok(c.replay(func, args));
    }
    let literals = Literals::new(p);
    let funcs = only.map_or(0..p.funcs.len() as u32, |f| f..f + 1);
    let functions = funcs.len();
    let mut found = vec![];
    let mut inputs = 0;
    for func in funcs {
        c.examples(func, &mut found);
        let rng = Rng::new(seed_for(opts.seed, &p.funcs[func as usize].name));
        inputs += c.generated(func, Inputs::new(p, &literals, func, rng), &mut found);
    }
    Ok(Checked { reports: merge(found), functions, inputs, gone: None })
}

/// A report and the run that made it.
struct Found {
    report: Report,
    func: u32,
    from_example: bool,
    /// The bug is in the source of `func` itself.
    is_own: bool,
}

impl Found {
    /// The report with the lowest rank is kept. An error is more than a warning.
    /// An example is a call that the writer wants to work, so no new `requires`
    /// can answer it. Then the function that holds the bug, then source order.
    fn rank(&self) -> (bool, bool, bool, u32) {
        (self.report.severity != Severity::Error, !self.from_example, !self.is_own, self.func)
    }
}

/// One report for each bug, in source order.
fn merge(mut found: Vec<Found>) -> Vec<Report> {
    let key = |r: &Report| (r.at.start, r.at.end, r.code);
    found.sort_by(|a, b| key(&a.report).cmp(&key(&b.report)).then(a.rank().cmp(&b.rank())));
    found.dedup_by(|b, a| key(&a.report) == key(&b.report));
    found.into_iter().map(|f| f.report).collect()
}

/// The same bug: code and position. One call can break two rules of a function,
/// and then the text of the rule is part of the bug too.
fn same_bug(a: &Report, b: &Report) -> bool {
    a.code == b.code && a.at == b.at && (a.code != "R012" || a.message == b.message)
}

struct Checker<'a> {
    p: &'a Program,
    file: &'a str,
}

impl Checker<'_> {
    fn func(&self, func: u32) -> &Func {
        &self.p.funcs[func as usize]
    }

    fn run(&self, func: u32, args: &[Value]) -> Run {
        call_counted(self.p, func, args.to_vec(), &LIMITS, &mut String::new())
    }

    fn note(&self, code: &'static str, func: u32, at: Span, message: String) -> Report {
        let mut report = Report::error(code, message, at, None);
        report.severity = Severity::Note;
        report.func = Some(self.func(func).name.clone());
        report
    }

    fn found(&self, report: Report, func: u32, from_example: bool) -> Found {
        let is_own = function_at(self.p, report.at) == Some(func);
        Found { report, func, from_example, is_own }
    }

    // ------------------------------------------------------------ examples

    fn examples(&self, func: u32, found: &mut Vec<Found>) {
        for (i, example) in self.func(func).examples.iter().enumerate() {
            let text = example_text(self.p, example);
            let report = match run_example(self.p, func, i as u32, &LIMITS, &mut String::new()) {
                Outcome::Bug(mut report) => {
                    report.fix = fix(self.p, &report);
                    if report.code != "R014" {
                        report.message.push_str(&format!(", in the example {text}"));
                    }
                    // An example needs no token: it runs again with its function.
                    report.replay = Some(format!("vet check {}", self.quoted_target(func)));
                    report
                }
                Outcome::NotFinished => {
                    let at = self.p.exprs[example.expr as usize].span;
                    self.note("N001", func, at, format!("the example {text} did not finish in {STEPS} steps"))
                }
                Outcome::Done(_) | Outcome::Failed(..) | Outcome::Skipped => continue,
            };
            found.push(self.found(report, func, true));
        }
    }

    // ------------------------------------------------------------ generated inputs

    /// Runs the inputs of one function and returns how many ran.
    fn generated(&self, func: u32, mut inputs: Inputs, found: &mut Vec<Found>) -> u64 {
        let f = self.func(func);
        let mut bugs: Vec<Report> = vec![];
        let mut unfinished: Vec<Vec<Value>> = vec![];
        let (mut rounds, mut drawn, mut ran) = (0u32, 0u64, 0u32);
        let (mut steps, mut data) = (0u64, 0u64);
        'all: for (range, count, work) in ROUNDS {
            let mut left = work;
            for n in 0..count {
                if left == 0 && n > 0 {
                    break;
                }
                rounds += 1;
                for _ in 0..TRIES {
                    let args = inputs.args(func, range);
                    let run = self.run(func, &args);
                    let size: u64 = args.iter().map(Value::size).sum();
                    left = left.saturating_sub(run.steps + size);
                    (steps, data, drawn) = (steps + run.steps, data + size, drawn + 1);
                    match run.outcome {
                        Outcome::Skipped if left > 0 => continue,
                        Outcome::Skipped => break,
                        Outcome::Done(_) | Outcome::Failed(..) => {}
                        Outcome::NotFinished => unfinished.push(args),
                        Outcome::Bug(bug) => self.add_bug(func, args, &bug, &mut bugs),
                    }
                    ran += 1;
                    break;
                }
                if f.params.is_empty() || unfinished.len() as u32 == MOST_UNFINISHED {
                    break 'all;
                }
            }
        }

        let mut note = |code, message: String, values, fix: Option<String>| {
            let mut report = self.note(code, func, f.span, message);
            report.values = values;
            report.fix = fix;
            found.push(self.found(report, func, false));
        };
        if let Some(first) = unfinished.first() {
            let stopped = if unfinished.len() as u32 == MOST_UNFINISHED { ", so no more were tried" } else { "" };
            let message = match ran {
                _ if f.params.is_empty() => self.one_unfinished(),
                1 => format!("the only input that ran did not finish in {STEPS} steps"),
                _ => format!("{} of {ran} inputs did not finish in {STEPS} steps{stopped}", unfinished.len()),
            };
            note("N001", message, self.named(func, first), None);
        }
        // Counted in rounds. That most single tries break `requires` is normal, and
        // does not matter when another try finds an input.
        if (rounds - ran) * 2 > rounds {
            let count = if ran == 0 { "none".to_string() } else { format!("only {ran}") };
            let message = format!("{count} of {drawn} generated inputs satisfy the `requires` of `{}`, so it is not tested well", f.name);
            let fix = f.examples.is_empty().then(|| "add an `example` with arguments that satisfy `requires`".to_string());
            note("N002", message, vec![], fix);
        }
        // Only when it matters, as for N002: the last line has the exact number. Not
        // next to an error: a recursion that never ends uses up the work, and the
        // number of inputs says nothing new then.
        let has_error = bugs.iter().any(|b| b.severity == Severity::Error);
        if !f.params.is_empty() && rounds * 2 < ALL_ROUNDS && (unfinished.len() as u32) < MOST_UNFINISHED && !has_error {
            let reason = if data > steps { "the parameters are large" } else { "each run takes many steps" };
            note("N003", format!("only {rounds} of {ALL_ROUNDS} inputs were tried, because {reason}"), vec![], None);
        }
        found.extend(bugs.into_iter().map(|b| self.found(b, func, false)));
        ran as u64
    }

    fn one_unfinished(&self) -> String {
        format!("the run did not finish in {STEPS} steps")
    }

    /// Makes the input small and adds the report, if the bug is new. A known
    /// warning becomes an error when an input inside 32 bits shows it.
    fn add_bug(&self, func: u32, args: Vec<Value>, bug: &Report, bugs: &mut Vec<Report>) {
        let known = bugs.iter().position(|b| b.code == bug.code && b.at == bug.at);
        if known.is_some_and(|i| bugs[i].severity == Severity::Error || args.iter().any(is_wide)) {
            return;
        }
        let mut left = SHRINK_WORK;
        let args = shrink(self.p, func, args, &mut |args| {
            if left == 0 {
                return false;
            }
            let run = self.run(func, args);
            left = left.saturating_sub(run.steps + args.iter().map(Value::size).sum::<u64>());
            // An input that breaks `requires` is `Skipped` and so never kept.
            matches!(run.outcome, Outcome::Bug(ref b) if same_bug(b, bug))
        });
        let run = self.run(func, &args);
        let Outcome::Bug(report) = run.outcome else { unreachable!("a run always ends in the same way") };
        let report = self.complete(func, &args, report, run.depth);
        match known {
            Some(i) => bugs[i] = report,
            None => bugs.push(report),
        }
    }

    /// Adds what only the caller of the interpreter knows: the severity, the
    /// input, the fix and the replay command.
    fn complete(&self, func: u32, args: &[Value], mut report: Report, depth: usize) -> Report {
        report.fix = fix(self.p, &report);
        if report.code == "R001" && args.iter().any(is_wide) {
            report.severity = Severity::Warning;
            report.message.push_str(", found only with a number beyond 32 bits");
        }
        for (name, value) in self.named(func, args) {
            let listed = report.values.iter().find(|(n, _)| *n == name).map(|(_, v)| *v == value);
            // Names of another call can be equal and mean another value.
            match (depth, listed) {
                (1, None) => report.values.push((name, value)),
                (1, Some(true)) => {}
                _ => report.values.push((format!("{name} (input of {})", self.func(func).name), value)),
            }
        }
        report.replay = Some(format!("vet check {} --replay {}", self.quoted_target(func), encode(self.p, func, args)));
        report
    }

    /// The parameters with their values.
    fn named(&self, func: u32, args: &[Value]) -> Vec<(String, String)> {
        self.func(func).params.iter().zip(args).map(|(l, v)| (l.name.clone(), value_text(self.p, l.ty, v))).collect()
    }

    /// The function as an argument for a shell.
    fn quoted_target(&self, func: u32) -> String {
        let text = target(self.file, Some(&self.func(func).name));
        if text.chars().all(|c| c.is_alphanumeric() || "/._-+@:,%".contains(c)) {
            return text;
        }
        format!("'{}'", text.replace('\'', "'\\''"))
    }

    // ------------------------------------------------------------ replay

    fn replay(&self, func: u32, args: Vec<Value>) -> Checked {
        let run = self.run(func, &args);
        let name = &self.func(func).name;
        let values: Vec<String> = self.named(func, &args).iter().map(|(n, v)| format!("{n} = {v}")).collect();
        let with = if values.is_empty() { String::new() } else { format!(" with {}", values.join(", ")) };
        let mut checked = Checked { reports: vec![], functions: 1, inputs: 1, gone: None };
        match run.outcome {
            Outcome::Bug(report) => checked.reports.push(self.complete(func, &args, report, run.depth)),
            Outcome::NotFinished => {
                let mut note = self.note("N001", func, self.func(func).span, self.one_unfinished());
                note.values = self.named(func, &args);
                checked.reports.push(note);
            }
            Outcome::Done(_) => checked.gone = Some(format!("the bug is gone: `{name}` ends normally{with}")),
            Outcome::Failed(ty, error) => {
                let error = value_text(self.p, ty, &error);
                checked.gone = Some(format!("the bug is gone: `{name}` fails with the declared error {error}{with}"));
            }
            Outcome::Skipped => checked.gone = Some(format!("the bug is gone: the `requires` of `{name}` refuses {}", values.join(", "))),
        }
        checked
    }
}

// ---------------------------------------------------------------- fixes

/// Advice for a bug, or `None` when no advice is surely true. The report must
/// come from the interpreter, before anything is added to its message.
fn fix(p: &Program, report: &Report) -> Option<String> {
    let func = &p.funcs[function_at(p, report.at)? as usize];
    let place = Place::of(func, report.at);
    let name = &func.name;
    let text = |e: ExprId| source_text(p, p.exprs[e as usize].span);
    let at = |wanted: fn(&TExprKind) -> bool| p.exprs.iter().find(|e| e.span == report.at && wanted(&e.kind)).map(|e| &e.kind);
    match report.code {
        "R001" => {
            let operands: Vec<ExprId> = match at(|k| matches!(k, TExprKind::Binary { .. } | TExprKind::Unary { .. }))? {
                TExprKind::Binary { lhs, rhs, .. } => vec![*lhs, *rhs],
                TExprKind::Unary { operand, .. } => vec![*operand],
                _ => return None,
            };
            let mut names: Vec<String> = operands.iter().filter(|e| !is_constant(p, **e)).map(|e| format!("`{}`", text(*e))).collect();
            names.dedup();
            if names.is_empty() {
                return None;
            }
            let names = names.join(" and ");
            let is_input = operands.iter().all(|e| is_constant(p, *e) || from_params(p, func, *e));
            Some(match place {
                Place::Body if is_input => format!("add a `requires` to `{name}` that limits {names}, or check the size before this operation"),
                Place::Contract if is_input => format!("add a `requires` above this clause that limits {names}"),
                _ => format!("check the size of {names} before this operation"),
            })
        }
        "R002" => {
            let kind = at(|k| matches!(k, TExprKind::Binary { op: BinOp::Div | BinOp::Rem, .. }))?;
            let TExprKind::Binary { rhs, .. } = kind else { return None };
            let divisor = text(*rhs);
            if is_constant(p, *rhs) {
                return None;
            }
            Some(match place {
                Place::Body if from_params(p, func, *rhs) => format!("add `requires {divisor} != 0` to `{name}`, or return an error when `{divisor}` is 0"),
                Place::Contract if from_params(p, func, *rhs) => format!("add `requires {divisor} != 0` above this clause"),
                _ => format!("check `{divisor} != 0` before the division"),
            })
        }
        "R003" => {
            let (index, len) = indexed(p, report.at)?;
            let (i, last) = (text(index), len - 1);
            Some(match place {
                _ if is_constant(p, index) => format!("use an index from 0 to {last}"),
                Place::Body if from_params(p, func, index) => format!("add `requires {i} >= 0 && {i} < {len}` to `{name}`, or check `{i}` before this access"),
                Place::Contract if from_params(p, func, index) => format!("add `requires {i} >= 0 && {i} < {len}` above this clause"),
                _ => format!("check that `{i}` is from 0 to {last} before this access"),
            })
        }
        "R004" => {
            let TExprKind::Builtin { args, .. } = at(|k| matches!(k, TExprKind::Builtin { func: Builtin::ToInt, .. }))? else { return None };
            (!is_constant(p, args[0])).then(|| format!("check that `{}` is a number inside the Int range before `to_int`", text(args[0])))
        }
        "R006" => Some("make sure that the calls stop before this depth, or use a loop".to_string()),
        "R012" => {
            let rule = report.message.strip_prefix("contract broken: ")?;
            let TExprKind::Call { func, args } = at(|k| matches!(k, TExprKind::Call { .. }))? else { return None };
            let callee = &p.funcs[*func as usize];
            if args.iter().all(|a| is_constant(p, *a)) {
                return Some(format!("call `{}` with arguments for which `{rule}` holds", callee.name));
            }
            // The rule uses the names of the called function. The caller may not
            // have them, or may use them for other values.
            let broken = callee.requires.iter().find(|c| text(c.expr) == rule)?.expr;
            let names: Vec<String> = callee.params.iter().zip(args).enumerate()
                .filter(|(i, (l, a))| uses_local(p, broken, *i as LocalId) && text(**a) != l.name)
                .map(|(_, (l, a))| format!("`{}` is `{}`", l.name, text(*a)))
                .collect();
            let meaning = if names.is_empty() { String::new() } else { format!(", where {}", names.join(" and ")) };
            Some(format!("check `{rule}` before the call{meaning}"))
        }
        "R013" => {
            let rule = report.message.strip_prefix("contract broken: ")?;
            let refuse = if func.params.is_empty() { "" } else { " refuse this input with `requires`," };
            Some(format!("change the body so that `{rule}` holds,{refuse} or correct this `ensures`"))
        }
        "R014" => Some(format!("correct `{name}`, or the example if it states the wrong result")),
        _ => None,
    }
}

/// Which part of a function holds a position.
enum Place {
    Body,
    /// `requires` or `ensures`. A new `requires` above it is checked first.
    Contract,
    /// Parameters have no value here, so no `requires` helps.
    Example,
}

impl Place {
    fn of(func: &Func, at: Span) -> Place {
        let holds = |s: Span| s.start <= at.start && at.end <= s.end;
        if func.examples.iter().any(|e| holds(e.span)) {
            Place::Example
        } else if func.requires.iter().chain(&func.ensures).any(|c| holds(c.span)) {
            Place::Contract
        } else {
            Place::Body
        }
    }
}

/// The index expression and the array length of an access.
fn indexed(p: &Program, at: Span) -> Option<(ExprId, u32)> {
    let len = |ty: TyId| if let Ty::Array { len, .. } = p.types[ty as usize] { Some(len) } else { None };
    for e in p.exprs.iter().filter(|e| e.span == at) {
        if let TExprKind::Index { base, index } = e.kind {
            return Some((index, len(p.exprs[base as usize].ty)?));
        }
    }
    // The target of an assignment is not an expression.
    for s in &p.stmts {
        let TStmtKind::Assign { place, .. } = &s.kind else { continue };
        for (n, step) in place.steps.iter().enumerate() {
            if let (StepKind::Index(index), true) = (&step.kind, step.span == at) {
                let func = &p.funcs[function_at(p, at)? as usize];
                let array = if n == 0 { func.locals[place.local as usize].ty } else { place.steps[n - 1].ty };
                return Some((*index, len(array)?));
            }
        }
    }
    None
}

fn uses_local(p: &Program, e: ExprId, local: LocalId) -> bool {
    matches!(p.exprs[e as usize].kind, TExprKind::Local(l) if l == local) || children(p, e).into_iter().any(|c| uses_local(p, c, local))
}

/// True when the value is the same in every run, so no check can change it.
fn is_constant(p: &Program, e: ExprId) -> bool {
    match &p.exprs[e as usize].kind {
        TExprKind::Local(_) | TExprKind::Result | TExprKind::Call { .. } => false,
        TExprKind::Builtin { func: Builtin::Len, .. } => true,
        _ => children(p, e).into_iter().all(|c| is_constant(p, c)),
    }
}

/// True for an expression that `requires` can hold with the same value: only
/// parameters, which never change, and plain operations. An index, a division or
/// `to_int` is not plain. The body may check it first, and in `requires` it would
/// be a new bug.
fn from_params(p: &Program, func: &Func, e: ExprId) -> bool {
    match &p.exprs[e as usize].kind {
        TExprKind::Local(l) => (*l as usize) < func.params.len(),
        TExprKind::Int(_) | TExprKind::Float(_) => true,
        TExprKind::Binary { op: BinOp::Div | BinOp::Rem, .. } | TExprKind::Builtin { func: Builtin::ToInt, .. } => false,
        TExprKind::Field { .. } | TExprKind::Unary { .. } | TExprKind::Binary { .. } | TExprKind::Builtin { .. } => {
            children(p, e).into_iter().all(|c| from_params(p, func, c))
        }
        _ => false,
    }
}
