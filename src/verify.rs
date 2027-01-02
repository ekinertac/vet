// `vet check` after the compile stages: runs every example and every function
// with generated inputs, makes each failing input small, and returns one report
// for each bug.
//
// Called by: `cli.rs`, `skip.rs` (the same steps for a part of the functions), and tests.
// Depends on: `inputs.rs` (inputs, shrinking, tokens), `interp.rs` (runs them and
// makes the first form of a report), `parallel.rs` (checks several functions at the
// same time), `remember.rs` (results of functions that did not change), `rules.rs` for
// `children` and `parts`, `own.rs` for `changes`, `advice.rs` for fixes with a `let`, `ast.rs`
// for operators and the words of an output, `keys.rs` for the line with the keys.
//
// Constraints:
// - Only the declared functions run here (`Program::declared`), one with type parameters
//   with `Int` for each. Its other copies run only when an input or an example calls them.
// - The number of threads never changes the result. The header of `inputs.rs` says on what the
//   inputs of a function depend, and the results are joined in source order. So nothing here
//   may share a state between functions that can change. All examples run before the first
//   generated input, because functions with a text or a list get variants of the arguments
//   that calls got in them.
// - What a function finds (`Found`) depends only on its source, the functions that it reaches
//   and its inputs. Only `merge` may look at the rest of the program. `remember.rs` relies on
//   this: whatever else a run asks for must go into its key. `tests/remember.rs` and
//   `tests/store.rs` change programs and compare.
// - It also does not depend on the file that `vet check` started with: a fix has the names for
//   the file of the function, and a replay line names that file (`tests/files.rs`).
// - A bug is a code and a source position. Many inputs and many callers can reach
//   the same one, and it gets one report. See `Found::rank` for which one stays.
// - A generated report depends only on the function and the arguments. So the
//   replay of a token prints the same report as the run that made the token.
// - Work is counted in steps and never in time, or the output would depend on the
//   computer. `ROUNDS` has the limits that keep slow functions from taking minutes.
// - The type gives the length of an array, but not of a text or a list. So a fix for one of
//   these names `len(..)`, and it cannot be a constant (`access`, `list_place`, `swapped`).
// - A `fix` is an instruction that an agent follows literally. It is read from the
//   typed tree at the position of the bug, and left out when nothing true is known.
//   It must never suggest a change that hides the bug (ruling P25): when a
//   `requires` already limits the value, the text says that the two disagree.
//   R013 is the exception: a correct body can break its `ensures` for an input that
//   no caller passes, so its last advice is a `requires`, with that condition.
//   Ruling P27: when the value is calculated from parameters, the text also names
//   the `requires` line and the parameter values it allows, after the advice to
//   correct the calculation. A parameter is named only after an experiment
//   (`Checker::matters`): with only it changed, the same bug goes away. Names in
//   the source are never followed, because a branch, an assignment or a call can
//   cut the link. The same test limits advice to add a new `requires` (P25).

use crate::advice::{self, gets_whole, is_seen, runs_before};
use crate::ast::{BinOp, PRINTS, PRINTS_ERROR};
use crate::format::char_lit;
use crate::inputs::{decode, encode, fits, has_limits, has_owned_input, is_wide, seed_for, shrink, Inputs, Literals, Range, Rng};
use crate::interp::{call_counted, entered_by, example_text, source_text, watch_example, Limits, Outcome, Run, Seen, MAX_DEPTH, MAX_EXIT_CODE};
use crate::keys;
use crate::lexer::{lex, one_line, Source, Span, TokenKind};
use crate::limits::FROM;
use crate::own::changes;
use crate::map::Entries;
use crate::parallel;
use crate::remember::{Ran, Store};
use crate::report::{line_mark, target, Created, Kept, OutputLine, Report, Severity, Stream};
use crate::rules::{children, parts, uses_local};
use crate::typed::*;
use crate::value::{value_text, Chars, Items, Value, NOWHERE};
use std::collections::HashSet;
use std::sync::{Arc, OnceLock};

/// The limit for one run. `docs/reference.md` names it.
pub const STEPS: u64 = 100_000;
const LIMITS: Limits = Limits { steps: STEPS, depth: MAX_DEPTH };

/// The inputs of one function: how many, and how much work they may take
/// together. A step and a generated number each count as 1.
const ROUNDS: [(Range, u32, u64); 2] = [(Range::Small, 200, 1_600_000), (Range::Full, 50, 400_000)];
const ALL_ROUNDS: u32 = ROUNDS[0].1 + ROUNDS[1].1;

/// The experiment of ruling P27: how many other values it tries for one number,
/// how many numbers of one parameter it changes, and how many runs it makes for
/// one parameter. Each run has the step limit, so the work has a ceiling.
const MOST_ALTERNATIVES: usize = 14;
const MOST_LEAVES: usize = 12;
const MOST_EXPERIMENTS: u32 = 40;

/// How often one round draws again when the input breaks `requires`.
const TRIES: u32 = 100;

/// After so many unfinished inputs, the other rounds use only small numbers. After
/// as many again, the function gets no more inputs (ruling P21).
const MOST_UNFINISHED: usize = 10;

/// The work kept for rounds with small numbers. Slow inputs cannot use it, so a
/// function that loops up to a parameter still gets its easy inputs.
const TINY_WORK: u64 = 1_000_000;

/// A longer token is not printed (ruling P26).
const LONGEST_TOKEN: usize = 200;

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
    /// Run no generated inputs. The second agent benchmark measures their effect.
    pub examples_only: bool,
    /// The most functions to check at the same time. It never changes the result.
    pub jobs: usize,
}

pub struct Checked {
    /// In source order, with at most one for each code and position. A used file comes before
    /// its user.
    pub reports: Vec<Report>,
    pub functions: usize,
    /// The files of these functions.
    pub files: usize,
    pub examples: usize,
    /// Generated inputs that satisfied `requires` and ran.
    pub inputs: u64,
    /// The types that the functions with type parameters had, if there are any.
    pub types: Option<String>,
    /// For a replay without a bug: how the run ended.
    pub gone: Option<String>,
}

/// Runs the checks. The error is about the options: an unknown function or a bad
/// token.
pub fn verify(p: &Program, opts: &CheckOptions) -> Result<Checked, String> {
    verify_with(p, opts, None)
}

/// The same with the results of earlier checks, for the functions that did not change.
pub fn verify_with(p: &Program, opts: &CheckOptions, store: Option<&Store>) -> Result<Checked, String> {
    let (found, checked) = results(p, opts, store)?;
    Ok(Checked { reports: merge(p, &opts.file, found), ..checked })
}

/// What the runs of each function found, and the rest of `Checked`, still without reports.
pub fn results(p: &Program, opts: &CheckOptions, store: Option<&Store>) -> Result<(Vec<Found>, Checked), String> {
    let c = Checker { p, seed: opts.replay.is_none().then_some(opts.seed) };
    let own = p.start_functions();
    let only = match &opts.only {
        Some(name) => {
            let found = own.clone().find(|f| p.funcs[*f as usize].name == *name);
            Some(found.ok_or_else(|| format!("{} has no function `{name}`", opts.file))?)
        }
        None => None,
    };
    if let Some(token) = &opts.replay {
        let func = only.ok_or("--replay needs a function: FILE.FUNCTION")?;
        let args = decode(p, func, token).map_err(|e| format!("cannot use this replay token: {e}"))?;
        return Ok(c.replay(func, args));
    }
    // The other copies of a function with type parameters run only when a call reaches them.
    let funcs = only.map_or(0..p.declared, |f| f..f + 1);
    let functions = funcs.len();
    let types = types_of(&p.funcs[funcs.start as usize..funcs.end as usize]);
    let examples = funcs.clone().map(|f| p.funcs[f as usize].examples.len()).sum();
    // The inputs of a function also come from the examples of the others in its file, so one
    // function alone needs them all too. Else it would get other inputs than in a check of the
    // whole file.
    let needs_all = !opts.examples_only && funcs.clone().any(|f| has_owned_input(p, f));
    let watched = match only {
        Some(_) if needs_all => own,
        _ => funcs.clone(),
    };
    let watched: Vec<u32> = watched.collect();
    let Examples { found: of_examples, calls, .. } = run_examples(p, opts, &watched);
    let mut found: Vec<Found> = of_examples.into_iter().filter(|f| funcs.contains(&f.func)).collect();
    let mut inputs = 0;
    if !opts.examples_only {
        // Only when a function runs, because they need a look at the whole program.
        let literals = OnceLock::new();
        let run = runner(p, opts, &calls, || literals.get_or_init(|| Literals::new(p)));
        let results = match store {
            Some(store) => store.results(p, funcs.clone(), opts.seed, &calls, opts.jobs, run),
            None => parallel::map(opts.jobs, functions, |i| run(funcs.start + i as u32)),
        };
        inputs = results.iter().map(|(_, ran)| ran).sum();
        found.extend(results.into_iter().flat_map(|(found, _)| found));
    }
    let files = if only.is_some() { 1 } else { p.files.len() };
    Ok((found, Checked { reports: vec![], functions, files, examples, inputs, types, gone: None }))
}

/// What the examples of some functions gave.
pub(crate) struct Examples {
    pub(crate) found: Vec<Found>,
    /// See `calls_of`.
    pub(crate) calls: Vec<Vec<Vec<Value>>>,
    /// For each of the functions, what its examples entered.
    pub(crate) entered: Vec<Vec<u32>>,
}

/// Runs the examples of these functions.
pub(crate) fn run_examples(p: &Program, opts: &CheckOptions, funcs: &[u32]) -> Examples {
    let c = Checker { p, seed: Some(opts.seed) };
    let results = parallel::map(opts.jobs, funcs.len(), |i| entered_by(p, || c.examples(funcs[i])));
    let (mut found, mut seen, mut entered) = (vec![], vec![], vec![]);
    for ((reports, calls), funcs) in results {
        found.extend(reports);
        seen.push(calls);
        entered.push(funcs);
    }
    Examples { found, calls: calls_of(p, funcs, seen), entered }
}

/// What a function finds with its generated inputs. `remember.rs` has a key with everything that this
/// depends on.
pub(crate) fn runner<'a>(p: &'a Program, opts: &CheckOptions, calls: &'a [Vec<Vec<Value>>], literals: impl Fn() -> &'a Literals<'a> + Sync + 'a) -> impl Fn(u32) -> Ran + Sync + 'a {
    let (c, seed) = (Checker { p, seed: Some(opts.seed) }, opts.seed);
    move |func| {
        let mut found = vec![];
        let rng = Rng::new(seed_for(seed, &p.funcs[func as usize].name));
        let ran = c.generated(func, Inputs::new(p, literals(), func, &calls[func as usize], rng), &mut found);
        (found, ran)
    }
}

/// `T = Int` for the type parameters of these declared functions. `None` if they have none.
fn types_of(funcs: &[Func]) -> Option<String> {
    types_in(funcs.iter().map(|f| &f.type_params[..]).collect())
}

/// The same for the lists of their type parameters, also the empty ones.
pub(crate) fn types_in(mut lists: Vec<&[String]>) -> Option<String> {
    lists.retain(|names| !names.is_empty());
    lists.sort();
    lists.dedup();
    match lists[..] {
        [] => None,
        [names] => Some(names.iter().map(|name| format!("`{name} = Int`")).collect::<Vec<_>>().join(", ")),
        _ => Some("`Int` for each type parameter".to_string()),
    }
}

/// The most arguments from examples that one function gets as inputs.
const MOST_CALLS: usize = 24;

/// The size of all arguments that the examples of one function can collect, in values and
/// bytes of texts: at most about 2 MB of memory. All examples run before `MOST_CALLS` can drop any.
/// Not a share of a limit for the program: then a new function would change the inputs of
/// others.
const MOST_COLLECTED: u64 = 20_000;

/// The different arguments that each function got while the examples ran: first those from its
/// own examples, which show the function best. Examples of other files do not count: the inputs
/// of a function must not depend on who uses its file. `seen` has one entry for each one of `funcs`,
/// and the result one for each function of the program.
fn calls_of(p: &Program, funcs: &[u32], seen: Vec<Vec<(u32, Vec<Value>)>>) -> Vec<Vec<Vec<Value>>> {
    let mut calls: Vec<Vec<Vec<Value>>> = vec![vec![]; p.funcs.len()];
    let from = |by: usize| funcs[by] as usize;
    let (own, others): (Vec<_>, Vec<_>) = seen.into_iter().enumerate().flat_map(|(by, seen)| seen.into_iter().map(move |call| (by, call))).partition(|(by, (func, _))| from(*by) == *func as usize);
    for (by, (func, args)) in own.into_iter().chain(others) {
        let file = |func: usize| p.file_at(p.funcs[func].span.start);
        if p.files.len() > 1 && file(from(by)) != file(func as usize) {
            continue;
        }
        let known = &mut calls[func as usize];
        if known.len() < MOST_CALLS && !known.iter().any(|k| k.iter().zip(&args).all(|(a, b)| a.same(b) && a.has_order_of(b))) {
            known.push(args);
        }
    }
    calls
}

/// A report and the run that made it. What the runs of one function found does not hold a
/// place in the file, so `remember.rs` can keep it. `merge` completes three things that depend on
/// the rest of the program or on the command: the places, a new name (`NEW_NAME`), and the
/// replay line, which has only its last part here.
#[derive(Debug)]
pub struct Found {
    pub report: Kept,
    pub severity: Severity,
    pub func: u32,
    pub from_example: bool,
    /// The bug is in the source of `func` itself.
    pub is_own: bool,
}

impl Found {
    /// The report with the lowest rank is kept. An error is more than a warning.
    /// An example is a call that the writer wants to work, so no new `requires`
    /// can answer it. Then the function that holds the bug, then source order.
    fn rank(&self) -> (bool, bool, bool, u32) {
        (self.severity != Severity::Error, !self.from_example, !self.is_own, self.func)
    }
}

/// One report for each bug, in source order. The order of the functions in `found` does not
/// matter, only that of the reports of one function. `file` is the path of the start file as the
/// user wrote it.
pub fn merge(p: &Program, file: &str, found: Vec<Found>) -> Vec<Report> {
    merge_with(p, file, found, &mut vec![])
}

/// `missing` gets each stub whose body a report needs. With one of them the reports are wrong.
pub(crate) fn merge_with(p: &Program, file: &str, found: Vec<Found>, missing: &mut Vec<u32>) -> Vec<Report> {
    let starts = p.function_starts();
    let placed = |f: Found| {
        let rank = f.rank();
        let func = &p.funcs[f.func as usize];
        let own = p.file_at(func.span.start) as usize;
        let target = quoted_target(if own + 1 < p.files.len() { &p.files[own].name } else { file }, &func.name);
        let mut report = f.report.report(&starts).expect("each function ran in this program");
        report.replay = report.replay.map(|how| format!("vet check {target}{how}"));
        if let Some(fix) = report.fix.as_mut().filter(|fix| fix.contains(NEW_NAME)) {
            let func = p.function_at(report.at).expect("a bug is in a function");
            if p.funcs[func as usize].is_stub {
                missing.push(func);
            }
            *fix = fix.replace(NEW_NAME, &unused_name(p, &p.funcs[func as usize]));
        }
        (report, rank)
    };
    let mut found: Vec<(Report, _)> = found.into_iter().map(placed).collect();
    let key = |r: &Report| (r.at.start, r.at.end, r.code);
    found.sort_by(|(a, a_rank), (b, b_rank)| key(a).cmp(&key(b)).then(a_rank.cmp(b_rank)));
    found.dedup_by(|(b, _), (a, _)| key(a) == key(b));
    found.into_iter().map(|(report, _)| report).collect()
}

/// The function as an argument for a shell.
fn quoted_target(file: &str, func: &str) -> String {
    let text = target(file, Some(func));
    if text.chars().all(|c| c.is_alphanumeric() || "/._-+@:,%".contains(c)) {
        return text;
    }
    format!("'{}'", text.replace('\'', "'\\''"))
}

/// The same bug: code and position. One call can break two rules of a function,
/// and then the text of the rule is part of the bug too.
fn same_bug(a: &Report, b: &Report) -> bool {
    a.code == b.code && a.at == b.at && (a.code != "R012" || a.message == b.message)
}

struct Checker<'a> {
    p: &'a Program,
    /// `None` in a replay, whose input can come from any seed.
    seed: Option<u64>,
}

/// What the rounds of one function did.
#[derive(Default)]
struct Tally {
    rounds: u32,
    /// Inputs that satisfied `requires`, at most one for each round.
    ran: u32,
    drawn: u64,
    steps: u64,
    data: u64,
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
        let is_own = self.p.function_at(report.at) == Some(func);
        Found { severity: report.severity, report: Kept::new(report, self.p), func, from_example, is_own }
    }

    // ------------------------------------------------------------ examples

    /// Runs the examples of one function. Also returns the arguments that all functions got,
    /// up to a size of `MOST_COLLECTED`.
    fn examples(&self, func: u32) -> (Vec<Found>, Vec<(u32, Vec<Value>)>) {
        let (mut found, mut seen) = (vec![], Seen::new(MOST_COLLECTED));
        for (i, example) in self.func(func).examples.iter().enumerate() {
            let text = example_text(self.p, example);
            let report = match watch_example(self.p, func, i as u32, &LIMITS, &mut String::new(), &mut seen) {
                Outcome::Bug(mut report) => {
                    report.fix = fix(self.p, &report, &[], &[]);
                    if report.code != "R014" {
                        report.message.push_str(&format!(", in the example {text}"));
                    }
                    // An example needs no token: it runs again with its function.
                    report.replay = Some(String::new());
                    report
                }
                Outcome::NotFinished => {
                    let at = self.p.exprs[example.expr as usize].span;
                    let rest = if example.output.is_some() { ", so its output was not compared completely" } else { "" };
                    self.note("N001", func, at, format!("the example {text} did not finish in {STEPS} steps{rest}"))
                }
                Outcome::Done(_) | Outcome::Failed(..) | Outcome::Skipped => continue,
            };
            found.push(self.found(report, func, true));
        }
        (found, seen.calls)
    }

    // ------------------------------------------------------------ generated inputs

    /// Runs the inputs of one function and returns how many ran.
    fn generated(&self, func: u32, mut inputs: Inputs, found: &mut Vec<Found>) -> u64 {
        let f = self.func(func);
        // Without parameters and keys, each run is the same.
        let has_input = !f.params.is_empty() || f.waits;
        let mut bugs: Vec<Report> = vec![];
        // With the fix for each.
        let mut unfinished: Vec<(Vec<Value>, Option<String>)> = vec![];
        let mut round = |range, left: &mut u64, tally: &mut Tally, unfinished: &mut Vec<(Vec<Value>, Option<String>)>| {
            tally.rounds += 1;
            for _ in 0..TRIES {
                let args = inputs.args(func, range, tally.rounds % 2 == 0);
                let run = self.run(func, &args);
                let size: u64 = args.iter().map(Value::full_size).sum();
                *left = left.saturating_sub(run.steps + size);
                tally.steps += run.steps;
                tally.data += size;
                tally.drawn += 1;
                match run.outcome {
                    Outcome::Skipped if *left > 0 => continue,
                    Outcome::Skipped => return,
                    Outcome::Done(_) | Outcome::Failed(..) => {}
                    Outcome::NotFinished => unfinished.push((args, run.is_end_ignored.then(stop_at_the_end))),
                    Outcome::Bug(bug) => self.add_bug(func, args, &bug, &mut bugs),
                }
                tally.ran += 1;
                return;
            }
        };
        let (mut any, mut tiny) = (Tally::default(), Tally::default());
        'any: for (range, count, work) in ROUNDS {
            let mut left = work;
            for n in 0..count {
                if left == 0 && n > 0 {
                    break;
                }
                round(range, &mut left, &mut any, &mut unfinished);
                if !has_input || unfinished.len() == MOST_UNFINISHED {
                    break 'any;
                }
            }
        }
        // The rounds that are left, also when only the work was used up.
        let before = unfinished.len();
        if has_input {
            let mut left = TINY_WORK;
            while any.rounds + tiny.rounds < ALL_ROUNDS && left > 0 && unfinished.len() < before + MOST_UNFINISHED {
                round(Range::Tiny, &mut left, &mut tiny, &mut unfinished);
            }
        }
        let gave_up = unfinished.len() == before + MOST_UNFINISHED;
        let ran = any.ran + tiny.ran;

        let mut note = |code, message: String, values, fix: Option<String>| {
            let mut report = self.note(code, func, f.span, message);
            report.values = values;
            report.fix = fix;
            found.push(self.found(report, func, false));
        };
        // One with a known reason says more than the first one.
        if let Some((args, fix)) = unfinished.iter().find(|(_, fix)| fix.is_some()).or(unfinished.first()) {
            let rest = match (before == MOST_UNFINISHED, gave_up) {
                (true, true) => format!("; after the first {before}, only small numbers were tried, and {MOST_UNFINISHED} more did not finish, so no more were tried; the loop probably never ends"),
                (true, false) if tiny.ran == 0 => "; no input with small numbers that satisfies `requires` was found".to_string(),
                (true, false) => format!("; after the first {before}, {} inputs had small numbers only", tiny.ran),
                (false, true) => ", so no more were tried; the loop probably never ends".to_string(),
                (false, false) => String::new(),
            };
            let message = match ran {
                _ if !has_input => self.one_unfinished(),
                1 => format!("the only input that ran did not finish in {STEPS} steps"),
                _ => format!("{} of {ran} inputs did not finish in {STEPS} steps{rest}", unfinished.len()),
            };
            note("N001", message, self.named(func, args), fix.clone());
        }
        // Counted in rounds. That most single tries break `requires` is normal, and
        // does not matter when another try finds an input. Small numbers can all
        // break it, so they alone do not cause the note.
        let mostly_skipped = |rounds: u32, ran: u32| (rounds - ran) * 2 > rounds;
        if mostly_skipped(any.rounds, any.ran) && mostly_skipped(any.rounds + tiny.rounds, ran) {
            let count = if ran == 0 { "none".to_string() } else { format!("only {ran}") };
            let drawn = any.drawn + tiny.drawn;
            let message = format!("{count} of {drawn} generated inputs satisfy the `requires` of `{}`, so it is not tested well", f.name);
            let fix = f.examples.is_empty().then(|| "add an `example` with arguments that satisfy `requires`".to_string());
            note("N002", message, vec![], fix);
        }
        // Only when it matters, as for N002: the last line has the exact number. Not
        // next to an error: a recursion that never ends uses up the work, and the
        // number of inputs says nothing new then.
        let has_error = bugs.iter().any(|b| b.severity == Severity::Error);
        if has_input && any.rounds * 2 < ALL_ROUNDS && before < MOST_UNFINISHED && !has_error {
            let reason = if any.data > any.steps { "the parameters are large" } else { "each run takes many steps" };
            let message = format!("only {} of {ALL_ROUNDS} inputs were tried with numbers of any size, because {reason}; {} more had small numbers only", any.rounds, tiny.ran);
            note("N003", message, vec![], None);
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
        if known.is_some_and(|i| bugs[i].severity == Severity::Error || is_wide(self.p, func, &args)) {
            return;
        }
        let mut left = SHRINK_WORK;
        let args = shrink(self.p, func, args, &mut |args| {
            if left == 0 {
                return false;
            }
            let run = self.run(func, args);
            left = left.saturating_sub(run.steps + args.iter().map(Value::full_size).sum::<u64>());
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
        // The parameters are only known to be the ones of the bug when the bug is in
        // the function that got the input, and not in a function it called.
        let own = self.p.function_at(report.at) == Some(func);
        let (input, matters) = if own { (self.named(func, args), self.matters(func, args, &report)) } else { (vec![], vec![]) };
        report.fix = fix(self.p, &report, &input, &matters);
        report.types = types_of(std::slice::from_ref(self.func(func))).map(|types| format!("checked with {types}"));
        if report.code == "R001" && is_wide(self.p, func, args) {
            report.severity = Severity::Warning;
            report.message.push_str(", found only with a number beyond 32 bits");
        }
        for (name, value) in self.named(func, args) {
            let listed = report.values.iter().find(|(n, _)| *n == name).map(|(_, v)| *v == value);
            // Names of another call can be equal and mean another value.
            let is_fixed = !self.func(func).params.iter().any(|p| p.name == name && p.is_edit());
            match (depth, listed) {
                // An `edit` parameter can have another value when the bug happens.
                (1, None) if is_fixed => report.values.push((name, value)),
                (1, Some(true)) => {}
                _ => {
                    let func = self.func(func);
                    let func = self.p.name_for(self.p.file_at(report.at.start), func.span, &func.name);
                    report.values.push((format!("{name} (input of {func})"), value));
                }
            }
        }
        let token = encode(self.p, func, args);
        report.replay = if token.len() <= LONGEST_TOKEN {
            Some(format!(" --replay {token}"))
        } else {
            // One function draws the same inputs alone, so the seed finds this again.
            self.seed.map(|seed| format!(" --seed {seed}"))
        };
        report
    }

    /// The experiment of ruling P27, for each parameter: keep the failing input,
    /// change only this parameter to other values, and run again. `Some(true)`
    /// when for some value that `requires` allows the same bug is gone, so the
    /// parameter matters; `Some(false)` when the bug stays for all values tried;
    /// `None` when no other value ran to its end. A run that does not finish or
    /// breaks `requires` tells nothing. The values are a fixed short list, so a
    /// replay prints the same text as the first report.
    fn matters(&self, func: u32, args: &[Value], bug: &Report) -> Vec<Option<bool>> {
        let literals: Vec<i64> = self.p.exprs_near(self.func(func).span).filter_map(|(_, e)| match e.kind {
            TExprKind::Int(n) => Some(n),
            _ => None,
        }).collect();
        let has_limits = has_limits(self.p, func);
        self.func(func).params.iter().enumerate().map(|(i, l)| {
            let (mut ran, mut left) = (false, MOST_EXPERIMENTS);
            // No experiment gives a map another key, so the same bug each time does not clear it.
            let has_map = self.p.inside(l.ty).iter().any(|ty| self.p.map_parts(*ty).is_some());
            for n in 0..leaf_count(&args[i]).min(MOST_LEAVES) {
                let Some(old) = leaf(&args[i], n) else { continue };
                for new in alternatives(old, &literals) {
                    if left == 0 {
                        return (ran && !has_map).then_some(false);
                    }
                    left -= 1;
                    let mut changed = args.to_vec();
                    changed[i] = with_leaf(&args[i], n, &new);
                    if has_limits && !fits(self.p, func, &changed) {
                        continue;
                    }
                    match self.run(func, &changed).outcome {
                        Outcome::Skipped | Outcome::NotFinished => {}
                        Outcome::Bug(ref b) if same_bug(b, bug) => ran = true,
                        _ => return Some(true),
                    }
                }
            }
            (ran && !has_map).then_some(false)
        }).collect()
    }

    /// The parameters with their values, and then the keys.
    fn named(&self, func: u32, args: &[Value]) -> Vec<(String, String)> {
        let f = self.func(func);
        let values = f.params.iter().zip(args).map(|(l, v)| (l.name.clone(), value_text(self.p, f, l.ty, v)));
        values.chain(args[f.params.len()..].iter().map(|keys| (keys::NAME.to_string(), keys::shown(keys)))).collect()
    }

    // ------------------------------------------------------------ replay

    fn replay(&self, func: u32, args: Vec<Value>) -> (Vec<Found>, Checked) {
        let run = self.run(func, &args);
        let name = &self.func(func).name;
        let values: Vec<String> = self.named(func, &args).iter().map(|(n, v)| format!("{n} = {v}")).collect();
        let with = if values.is_empty() { String::new() } else { format!(" with {}", values.join(", ")) };
        let mut checked = Checked { reports: vec![], functions: 1, files: 1, examples: 0, inputs: 1, types: None, gone: None };
        let mut found = vec![];
        match run.outcome {
            Outcome::Bug(report) => found.push(self.found(self.complete(func, &args, report, run.depth), func, false)),
            Outcome::NotFinished => {
                let mut note = self.note("N001", func, self.func(func).span, self.one_unfinished());
                note.values = self.named(func, &args);
                note.fix = run.is_end_ignored.then(stop_at_the_end);
                found.push(self.found(note, func, false));
            }
            Outcome::Done(_) => checked.gone = Some(format!("the bug is gone: `{name}` ends normally{with}")),
            Outcome::Failed(ty, error) => {
                let error = value_text(self.p, self.func(func), ty, &error);
                checked.gone = Some(format!("the bug is gone: `{name}` fails with the declared error {error}{with}"));
            }
            Outcome::Skipped => checked.gone = Some(format!("the bug is gone: the `requires` of `{name}` refuses {}", values.join(", "))),
        }
        (found, checked)
    }
}

// ---------------------------------------------------------------- fixes

/// The fix of N001 for `Run::is_end_ignored`.
fn stop_at_the_end() -> String {
    "the input has ended, and the program still waits: stop when `left > 0` after `Option.None`".to_string()
}

/// Advice for a bug, or `None` when no advice is surely true. The report must
/// come from the interpreter, before anything is added to its message.
///
/// `input` holds the parameters of the failing input and `matters` the result of
/// the experiment of ruling P27 for each of them: `Some(true)` when another value
/// that `requires` allows makes the bug go away, `Some(false)` when it stays,
/// `None` when no other value could be tried. Both are empty when the input is
/// not known, as in an example, and then no `requires` is named or advised.
fn fix(p: &Program, report: &Report, input: &[(String, String)], matters: &[Option<bool>]) -> Option<String> {
    advice(p, report, input, matters).map(|fix| p.complete_fix(p.file_at(report.at.start), fix))
}

fn advice(p: &Program, report: &Report, input: &[(String, String)], matters: &[Option<bool>]) -> Option<String> {
    let func = &p.funcs[p.function_at(report.at)? as usize];
    let place = Place::of(func, report.at);
    let name = &func.name;
    let text = |e: ExprId| source_text(p, p.exprs[e as usize].span);
    let at = |wanted: fn(&TExprKind) -> bool| exprs_at(p, report.at).map(|e| &e.kind).find(|kind| wanted(kind));
    // A new `requires` on a parameter that the experiment cleared would not help
    // (ruling P25). Without an experiment nothing is known, so the advice stays.
    // And `main` can have none, because nobody checks what the person who starts it gives.
    let is_main = func.name == "main";
    let may_help = |exprs: &[ExprId]| {
        !is_main && (matters.is_empty() || (0..func.params.len()).any(|i| matters[i] != Some(false) && exprs.iter().any(|e| uses_local(p, *e, i as LocalId))))
    };
    // The parameters that a `requires` limits and that matter, at most two.
    let causes: Vec<LocalId> = (0..func.params.len() as LocalId)
        .filter(|i| matters.get(*i as usize) == Some(&Some(true)))
        .filter(|i| func.requires.iter().any(|c| c.span.end <= report.at.start && uses_local(p, c.expr, *i)))
        .take(2)
        .collect();
    // For a value that a `requires` already limits: these two disagree. Only a
    // parameter that matters is named (ruling P27), so it is true.
    let disagree = |found: &[ExprId], but: &str, correct: &str| {
        let lines = limiting_lines(p, func, &causes, report.at);
        let (last, first) = lines.split_last()?;
        let value = |name: String| report.values.iter().find(|(n, _)| *n == name).map(|(n, v)| format!("`{n} = {v}`"));
        let direct = found.iter().all(|e| is_constant(p, *e) || from_params(p, func, *e));
        // The values of R012 have the names of the called function.
        let mut values: Vec<String> = if direct && report.code != "R012" {
            found.iter().filter_map(|e| value(text(*e))).collect()
        } else {
            let known = |name: &String| input.iter().find(|(n, _)| n == name).map(|(n, v)| format!("`{n} = {v}`"));
            causes.iter().filter_map(|l| known(&func.params[*l as usize].name)).collect()
        };
        values.dedup();
        if values.is_empty() {
            return None;
        }
        let values = values.join(" and ");
        Some(if first.is_empty() {
            format!("`requires` on line {last} allows {values}, but {but}: {correct}, or correct that `requires`")
        } else {
            format!("`requires` on lines {} and {last} allow {values}, but {but}: {correct}, or correct the `requires`", first.join(", "))
        })
    };
    // A `let` keeps an owned part only as a copy.
    let kept = |a: ExprId| if p.is_owned(p.exprs[a as usize].ty) && !p.makes_value(a) { format!("`copy({})`", text(a)) } else { format!("`{}`", text(a)) };
    // The advice for the result of `to_store`: `with` when a checked value is stored
    // itself, else `after`, because then only something before it is.
    let advise = |store: &[ExprId], checked: &[ExprId], names: Vec<String>, with: String, after: String| {
        let rest = if store.iter().any(|e| checked.contains(e)) { format!(", and {with}") } else { format!(", then {after}") };
        // All parts of `store` have the same place.
        advice::store(advice::spot(p, p.exprs[store[0] as usize].span), &names, &rest)
    };
    let quoted = |ids: &[ExprId]| ids.iter().map(|e| kept(*e)).collect::<Vec<_>>();
    // A check beside `old(..)` does not protect what is in it, so the usual fixes are wrong there.
    let holds = |s: Span| s.start <= report.at.start && report.at.end <= s.end;
    // Calls that never end have only their own fix.
    let old = func.olds.iter().find(|o| holds(p.exprs[o.expr as usize].span)).filter(|_| report.code != "R006");
    if let Some(old) = old {
        let mut ways = vec![format!("make `{}` safe for each input", text(old.expr))];
        if !is_main {
            ways.push("add a `requires`".to_string());
        }
        // An index outside `old` runs only when the check beside it allows it.
        let element = match &p.exprs[old.expr as usize].kind {
            TExprKind::Builtin { func: Builtin::Copy, args } => args[0],
            _ => old.expr,
        };
        if let (TExprKind::Index { base, index }, "R003", true) = (&p.exprs[element as usize].kind, report.code, p.exprs[element as usize].span == report.at) {
            let whole = kept(*base);
            let index = if is_constant(p, *index) { text(*index) } else { format!("old({})", text(*index)) };
            ways.push(format!("write `old({})[{index}]` instead of `old({})`", whole.trim_matches('`'), text(old.expr)));
        }
        let ways = match ways.as_slice() {
            [way] => way.clone(),
            [first, second] => format!("{first}, or {second}"),
            _ => format!("{}, or {}", ways[..ways.len() - 1].join(", "), ways[ways.len() - 1]),
        };
        return Some(format!("{ways}: `old(..)` is always calculated, also when `&&`, `||` or a `match` case skips it"));
    }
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
            if let Some(text) = disagree(&operands, "the result does not fit in an Int", "correct the calculation") {
                return Some(text);
            }
            let store = to_store(p, &operands);
            if !store.is_empty() {
                let whose = match store.len() {
                    1 => "its size".to_string(),
                    _ if store.iter().all(|e| operands.contains(e)) => "their size".to_string(),
                    _ => format!("the size of {names}"),
                };
                return Some(advise(&store, &operands, quoted(&store), format!("check {whose} before this operation"), format!("check the size of {names}")));
            }
            Some(match place {
                Place::Body if is_input && may_help(&operands) => format!("add a `requires` to `{name}` that limits {names}, or check the size before this operation"),
                Place::Contract if is_input && may_help(&operands) => format!("add a `requires` above this clause that limits {names}"),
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
            if let Some(text) = disagree(&[*rhs], "the divisor must not be 0", "correct the divisor") {
                return Some(text);
            }
            let store = to_store(p, &[*rhs]);
            if !store.is_empty() {
                let what = if store.len() > 1 { "the divisor" } else { "it" };
                return Some(advise(&store, &[*rhs], quoted(&store), format!("check {what} before the division"), format!("check `{divisor} != 0`")));
            }
            Some(match place {
                Place::Body if from_params(p, func, *rhs) && may_help(&[*rhs]) => format!("add `requires {divisor} != 0` to `{name}`, or return an error when `{divisor}` is 0"),
                Place::Contract if from_params(p, func, *rhs) && may_help(&[*rhs]) => format!("add `requires {divisor} != 0` above this clause"),
                _ => format!("check `{divisor} != 0` before the division"),
            })
        }
        "R003" if list_place(p, report.at).is_some() => {
            let (of, index, checked, is_insert) = list_place(p, report.at)?;
            let (i, len) = (text(index), format!("len({of})"));
            // `insert` can also put a value behind the last one.
            let ends = if is_insert { vec!["0".to_string(), i.clone()] } else { vec![i.clone()] };
            let Some(limits) = text_limits(p, report.at, &ends, &len, false) else {
                return Some(match i.strip_prefix('-') {
                    Some(n) => format!("write `{len} - {n}` to count from the end"),
                    None if is_negative(p, index) => FROM_ZERO.to_string(),
                    None if is_insert =>format!("the last place for `insert` is `{len}`"),
                    None => format!("the last index is `{len} - 1`"),
                });
            };
            let found: Vec<ExprId> = [index].into_iter().filter(|e| !is_constant(p, *e)).collect();
            if let Some(text) = disagree(&found, &format!("`{limits}` must hold here"), "correct the calculation") {
                return Some(text);
            }
            let store = to_store(p, &checked);
            if !store.is_empty() {
                let last = if is_insert { len } else { format!("{len} - 1") };
                return Some(advise(&store, &[index], quoted(&store), format!("check that it is from 0 to `{last}`"), format!("check `{limits}`")));
            }
            Some(match place {
                Place::Example => format!("correct the example so that `{limits}` holds"),
                _ => format!("check `{limits}` before this access"),
            })
        }
        "R003" if swapped(p, report.at).is_some() => {
            let (of, ty, indexes) = swapped(p, report.at)?;
            let len = format!("len({of})");
            let array = if let Ty::Array { len, .. } = p.types[ty as usize] { Some(i64::from(len)) } else { None };
            let mut limits = vec![];
            for index in indexes {
                let i = text(index);
                // As for a part: the length of an array is known.
                let in_array = if let (Some(n), TExprKind::Int(i)) = (array, &p.exprs[index as usize].kind) { Some((0..n).contains(i)) } else { None };
                match text_limits(p, report.at, std::slice::from_ref(&i), &len, false) {
                    _ if in_array == Some(true) => {}
                    Some(limit) if in_array.is_none() => limits.push(limit),
                    _ => {
                        return Some(match i.strip_prefix('-') {
                            Some(n) => format!("write `{len} - {n}` to count from the end"),
                            None if is_negative(p, index) => FROM_ZERO.to_string(),
                            None =>format!("the last index is `{len} - 1`"),
                        });
                    }
                }
            }
            limits.dedup();
            let limits = limits.join(" && ");
            let found: Vec<ExprId> = indexes.into_iter().filter(|e| !is_constant(p, *e)).collect();
            if let Some(text) = disagree(&found, &format!("`{limits}` must hold here"), "correct the calculation") {
                return Some(text);
            }
            let store = to_store(p, &indexes);
            if !store.is_empty() {
                return Some(advise(&store, &indexes, quoted(&store), format!("check that both indexes are from 0 to `{len} - 1`"), format!("check `{limits}`")));
            }
            Some(match place {
                Place::Example => format!("correct the example so that `{limits}` holds"),
                _ => format!("check `{limits}` before this `swap`"),
            })
        }
        "R003" | "R007" if access(p, report.at).is_some() => {
            let (base, of, ty, ends) = access(p, report.at)?;
            // Before the statement, `(take t)[0..n]` is still `t[0..n]`.
            let whole = base.map(|b| if let TExprKind::Take(x) = p.exprs[b as usize].kind { x } else { b });
            let len = format!("len({of})");
            if let (true, Some(byte)) = (report.code == "R007", as_byte(p, report.at)) {
                return Some(format!("write `{byte}`: a character of one byte needs no part"));
            }
            let made = base.filter(|b| p.makes_value(*b) && whole == base && !is_constant(p, *b));
            // The length of an array never changes, so a check of a number against it would
            // always hold or never.
            let array = if let Ty::Array { len, .. } = p.types[ty as usize] { Some(i64::from(len)) } else { None };
            let is_in_array = |e: &ExprId| matches!((array, &p.exprs[*e as usize].kind), (Some(n), TExprKind::Int(end)) if *end <= n);
            if let (Some(n), [from, to]) = (array, &ends[..]) {
                let is_past = |e: &ExprId| matches!(p.exprs[*e as usize].kind, TExprKind::Int(_)) && !is_in_array(e);
                let what = if is_past(from) { "starts" } else { "ends" };
                if is_past(from) || is_past(to) {
                    return Some(match made.is_some() {
                        true => format!("the array has {}, so a part {what} at `{n}` or before it", crate::types::plural(n as usize, "element")),
                        false => format!("a part {what} at `{len}` or before it"),
                    });
                }
            }
            if let Some(base) = made {
                let then = match (report.code, &p.types[ty as usize]) {
                    ("R003", Ty::Text) => "check the length of that text",
                    ("R003", Ty::Array { .. }) => "check the length of that array",
                    ("R003", _) => "check the length of that list",
                    _ => "cut it only at the start of a character",
                };
                return Some(advise(&[base], &[], quoted(&[base]), String::new(), then.to_string()));
            }
            let limits = text_limits(p, report.at, &ends.iter().map(|e| text(*e)).collect::<Vec<_>>(), &len, ends.last().is_some_and(is_in_array));
            if report.code == "R007" {
                // The first bad end stopped the program.
                let byte = report.message.split(' ').nth(1)?;
                let is_bad = |e: &&ExprId| text(**e) == byte || report.values.iter().any(|(n, v)| *n == text(**e) && v == byte);
                let bad = *ends.iter().find(is_bad)?;
                let end = text(bad);
                let inside = |at: &str| format!("{at} < {len} && byte_at({of}, {at}) / 64 == 2");
                let at = NEW_NAME;
                let search = format!("while {} {{ {at} = {at} + 1; }}", inside(at));
                let store = to_store(p, &[base?, bad]);
                if !store.is_empty() {
                    let from = if store.contains(&bad) { format!("`var {at} = ` and its name, and `{search}`") } else { format!("`var {at} = {end}; {search}`") };
                    // The checked end is stored too, but the loop needs a variable of its own.
                    return Some(advise(&store, &[], quoted(&store), String::new(), format!("write {from}, and cut at `{at}`")));
                }
                return Some(match place {
                    Place::Body => format!("move the end to the start of a character: {}", advice::write(advice::spot(p, report.at), &format!("var {at} = {end}; {search}"), &format!("cut at `{at}`"))),
                    Place::Contract => format!("a clause cannot search the start of a character, so check bytes with `byte_at`, or first check `!({})`", inside(&end)),
                    Place::Example => "cut the text at the start of a character".to_string(),
                });
            }
            let Some(limits) = limits else {
                // `t[0..-1]` and `byte_at(t, -1)` count from the end in other languages.
                let back = ends.iter().rev().map(|e| text(*e)).find(|e| e.starts_with('-'));
                // A part can end at the length, and an index cannot be there.
                let is_past = ends.last().is_some_and(|e| distance(&len, &text(*e)).is_some_and(|n| n > 0 || ends.len() == 1));
                return Some(match back {
                    Some(n) => format!("write `{len} - {}` to count from the end", &n[1..]),
                    None if is_past && ends.len() == 1 => format!("the last index is `{len} - 1`"),
                    None if is_past => format!("a part ends at `{len}` or before it"),
                    None if ends.iter().any(|e| is_negative(p, *e)) => FROM_ZERO.to_string(),
                    None => "correct the ends: the start must not be after the end".to_string(),
                });
            };
            let found: Vec<ExprId> = ends.iter().copied().filter(|e| !is_constant(p, *e) && text(*e) != len).collect();
            if let Some(text) = disagree(&found, &format!("`{limits}` must hold here"), "correct the calculation") {
                return Some(text);
            }
            let checked: Vec<ExprId> = base.into_iter().chain(ends.iter().copied()).collect();
            let store = to_store(p, &checked);
            if !store.is_empty() {
                let with = match ends.len() {
                    1 => format!("check that the index is from 0 to `{len} - 1`"),
                    _ => format!("check that 0, the start, the end and `{len}` are in this order"),
                };
                return Some(advise(&store, &checked, quoted(&store), with, format!("check `{limits}`")));
            }
            // As for an array: a calculated end can be wrong itself.
            let is_plain = whole.is_some_and(|x| is_constant(p, x) || is_param_path(p, func, x)) && found.iter().all(|e| is_param_path(p, func, *e)) && may_help(&checked);
            Some(match place {
                Place::Body if is_plain => format!("add `requires {limits}` to `{name}`, or check it before this access"),
                Place::Contract if is_plain => format!("add `requires {limits}` above this clause"),
                Place::Contract => format!("check `{limits}` before it in this clause, with `&&` or `||`"),
                Place::Example => format!("correct the example so that `{limits}` holds"),
                Place::Body => format!("check `{limits}` before this access"),
            })
        }
        "R003" => {
            let (index, len) = indexed(p, report.at)?;
            let (i, last) = (text(index), len - 1);
            if is_constant(p, index) {
                return Some(format!("use an index from 0 to {last}"));
            }
            let is_low = report.values.iter().any(|(n, v)| *n == i && v.starts_with('-'));
            let but = if is_low { "the first index is 0".to_string() } else { format!("the last index is {last}") };
            if let Some(text) = disagree(&[index], &but, "correct the index") {
                return Some(text);
            }
            let store = to_store(p, &[index]);
            if !store.is_empty() {
                let what = if store.len() > 1 { "the index" } else { "it" };
                return Some(advise(&store, &[index], quoted(&store), format!("correct {what} or check that it is from 0 to {last} before this access"), format!("check `{i}`")));
            }
            // A calculated index can be wrong itself, as in `items[n + 1]`, so only
            // a plain parameter gets the advice to limit it.
            Some(match place {
                Place::Body if is_param_path(p, func, index) && may_help(&[index]) => format!("add `requires {i} >= 0 && {i} < {len}` to `{name}`, or check `{i}` before this access"),
                Place::Contract if is_param_path(p, func, index) && may_help(&[index]) => format!("add `requires {i} >= 0 && {i} < {len}` above this clause"),
                _ => format!("correct the index `{i}`, which must be from 0 to {last}, or check it before this access"),
            })
        }
        "R018" => {
            let read = exprs_at(p, report.at).find_map(|e| if let TExprKind::Key { base, key } = e.kind { Some((base, key)) } else { None });
            if let Some((base, key)) = read {
                let (map, key_text) = (text(base), text(key));
                // To write these two a second time would do their work or change twice.
                if !changes(p, key, false).is_empty() || !changes(p, base, false).is_empty() || p.makes_value(base) {
                    return Some(format!("write `get({map}, {key_text})` and use `match`, which has a case for a missing key"));
                }
                // As for an index: a calculated key can be wrong itself.
                let is_plain = is_param_path(p, func, base) && (is_constant(p, key) || is_param_path(p, func, key)) && may_help(&[base, key]);
                let rule = format!("has({map}, {key_text})");
                let or_get = format!("or use `get({map}, {key_text})`, which gives an `Option`");
                return Some(match place {
                    Place::Body if is_plain => format!("add `requires {rule}` to `{name}`, {or_get}"),
                    Place::Contract if is_plain => format!("add `requires {rule}` above this clause"),
                    Place::Contract => format!("check `{rule}` before it in this clause, with `&&` or `||`"),
                    Place::Example => format!("correct the example so that `{rule}` holds"),
                    Place::Body => format!("check `{rule}` before this access, {or_get}"),
                });
            }
            let (target, n) = changed_place(p, report.at)?;
            let StepKind::Key(key) = target.steps[n].kind else { return None };
            let ((map, map_ty), key_text) = (before_step(p, target, n, report.at)?, text(key));
            let assigned = p.stmts_near(report.at).find_map(|(_, s)| match &s.kind {
                TStmtKind::Assign { place, value, .. } if std::ptr::eq(place, target) && n + 1 == place.steps.len() => Some(*value),
                _ => None,
            });
            // `insert` keeps the key, so an owned one that stands in a place needs a copy.
            let own_key = if p.is_owned(p.exprs[key as usize].ty) && !p.makes_value(key) { format!("copy({key_text})") } else { key_text.clone() };
            // A loop over the map, or over a value in it, lets nothing add a key (C018).
            let over = p.stmts_near(report.at).find_map(|(_, s)| {
                let TStmtKind::ForEach { items, .. } = s.kind else { return None };
                let items = text(items);
                let is_in_map = items.strip_prefix(&map).is_some_and(|rest| rest.is_empty() || rest.starts_with(['[', '.']));
                (is_in_map && holds(s.span)).then_some(items)
            });
            let start = over.map_or(String::new(), |items| format!("loop over `copy({items})`, and "));
            // `m[k] = m[k] + 1;` in an `insert` would read the same missing key.
            let reads_it = |value: ExprId| {
                let inside = p.exprs[value as usize].span;
                p.exprs_near(report.at).any(|(_, e)| {
                    let TExprKind::Key { base, key } = e.kind else { return false };
                    inside.start <= e.span.start && e.span.end <= inside.end && text(base) == map && text(key) == key_text
                })
            };
            if let Some(value) = assigned.filter(|value| !reads_it(*value)) {
                return Some(format!("{start}write `insert(edit {map}, {own_key}, {});`, which also adds a key", text(value)));
            }
            // The next fix has the place two times more.
            let indexes = target.steps[..=n].iter().flat_map(|s| match s.kind {
                StepKind::Index(e) | StepKind::Key(e) => vec![e],
                StepKind::Part(from, to) => vec![from, to],
                StepKind::Field(_) => vec![],
            });
            if indexes.into_iter().any(|e| !changes(p, e, false).is_empty()) {
                return Some(format!("{start}store the key in a `let` first. Then add it with `insert(edit {map}, ..)` if `has` does not find it"));
            }
            let number;
            let first = match p.map_parts(map_ty).map(|(_, value)| &p.types[value as usize])? {
                Ty::Int => "0",
                Ty::Limited(l) => {
                    number = p.limits[*l as usize].near(0).to_string();
                    &number
                }
                Ty::Float => "0.0",
                Ty::Bool => "false",
                Ty::Text => "\"\"",
                Ty::List { .. } => "list []",
                Ty::Map { .. } => "map []",
                _ => "..",
            };
            Some(format!("{start}first add the key: write `if !has({map}, {key_text}) {{ insert(edit {map}, {own_key}, {first}); }}` before this statement, with the right first value"))
        }
        "R004" => {
            let TExprKind::Builtin { args, .. } = at(|k| matches!(k, TExprKind::Builtin { func: Builtin::ToInt, .. }))? else { return None };
            let check = |what: &str| format!("check that {what} is a number inside the Int range before `to_int`");
            let after = check(&format!("`{}`", text(args[0])));
            let store = to_store(p, args);
            if !store.is_empty() {
                let with = if store.len() > 1 { after.clone() } else { check("it") };
                return Some(advise(&store, args, quoted(&store), with, after));
            }
            (!is_constant(p, args[0])).then_some(after)
        }
        "R009" => {
            let TExprKind::ListRepeat { count, .. } = *at(|k| matches!(k, TExprKind::ListRepeat { .. }))? else { return None };
            let n = text(count);
            if is_constant(p, count) {
                return Some("write a length of 0 or more".to_string());
            }
            if let Some(text) = disagree(&[count], "a length must not be below 0", "correct the length") {
                return Some(text);
            }
            let store = to_store(p, &[count]);
            if !store.is_empty() {
                return Some(advise(&store, &[count], quoted(&store), format!("check that {} is not below 0", if store.len() > 1 { "the length" } else { "it" }), format!("check `{n} >= 0`")));
            }
            // As for an index: a calculated length can be wrong itself.
            let is_plain = is_param_path(p, func, count) && may_help(&[count]);
            Some(match place {
                Place::Body if is_plain => format!("add `requires {n} >= 0` to `{name}`, or check `{n} >= 0` before this list"),
                Place::Contract if is_plain => format!("add `requires {n} >= 0` above this clause"),
                Place::Contract => format!("check `{n} >= 0` before it in this clause, with `&&` or `||`"),
                Place::Example => format!("correct the example so that `{n} >= 0` holds"),
                Place::Body => format!("check `{n} >= 0` before this list"),
            })
        }
        "R010" => {
            let TExprKind::Builtin { args, .. } = at(|k| matches!(k, TExprKind::Builtin { func: Builtin::Push, .. }))? else { return None };
            let c = &args[1..];
            let store = to_store(p, c);
            if !store.is_empty() {
                let after = format!("check `{}` before `push`", text(c[0]));
                let with = if store.len() > 1 { after.clone() } else { "check it before `push`".to_string() };
                return Some(advise(&store, c, quoted(&store), with, after));
            }
            (!is_constant(p, c[0])).then(|| format!("check `{}` before `push`", text(c[0])))
        }
        "R017" => {
            let TExprKind::Builtin { args, .. } = at(|k| matches!(k, TExprKind::Builtin { func: Builtin::WaitByte, .. }))? else { return None };
            let TExprKind::Edit { place, .. } = &p.exprs[args[0] as usize].kind else { return None };
            let left = source_text(p, place.span);
            // Only for a value that is still the one of the input, a `requires` is the answer.
            let is_input = matches!(report.created, Some(Created::Input { .. })) && func.params.iter().any(|l| l.name == left);
            let check = format!("check `{left} >= 0` before this call");
            Some(if is_input && !is_main { format!("add `requires {left} >= 0` to `{name}`, or {check}") } else { check })
        }
        "R006" => Some("make sure that the calls stop before this depth, or use a loop".to_string()),
        "R012" => {
            let rule = report.message.strip_prefix("contract broken: ")?;
            let TExprKind::Call { func: called, args } = at(|k| matches!(k, TExprKind::Call { .. }))? else { return None };
            let callee = &p.funcs[*called as usize];
            let viewer = p.file_at(func.span.start);
            let callee_name = p.name_for(viewer, callee.span, &callee.name);
            let broken = callee.requires.iter().find(|c| text(c.expr) == rule)?.expr;
            let rule = rule_for(p, viewer, broken);
            if args.iter().all(|a| is_constant(p, *a)) {
                return Some(format!("call `{callee_name}` with arguments for which `{rule}` holds"));
            }
            // The rule uses the names of the called function. The caller may not
            // have them, or may use them for other values.
            let mut used: Vec<ExprId> = args.iter().enumerate().filter(|(i, _)| uses_local(p, broken, *i as LocalId)).map(|(_, a)| *a).collect();
            used.sort_by_key(|a| gets_whole(p, *a));
            let store = to_store(p, &used);
            // Before the call, the argument `take x` or `edit x` is still `x`. An index that
            // goes into a `let` gets a name, because its text would change a variable again.
            let given = |a: ExprId| match &p.exprs[a as usize].kind {
                TExprKind::Take(x) => text(*x),
                TExprKind::Edit { place, .. } => {
                    let (mut out, mut from) = (String::new(), place.span.start);
                    for i in children(p, a).into_iter().filter(|i| store.contains(i)) {
                        let at = p.exprs[i as usize].span;
                        out += &p.text[from as usize..at.start as usize];
                        out += "index";
                        from = at.end;
                    }
                    one_line(&(out + &p.text[from as usize..place.span.end as usize]))
                }
                _ => text(a),
            };
            let names: Vec<String> = callee.params.iter().zip(args)
                .filter(|(l, a)| used.contains(a) && !store.contains(a) && given(**a) != l.name)
                .map(|(l, a)| format!("`{}` is `{}`", l.name, given(*a)))
                .collect();
            let meaning = if names.is_empty() { String::new() } else { format!(", where {}", names.join(" and ")) };
            Some(match place {
                Place::Body if !store.is_empty() => {
                    let names = store.iter().map(|e| match args.iter().position(|a| a == e) {
                        Some(i) => format!("{} (`{}`)", kept(*e), callee.params[i].name),
                        None => kept(*e),
                    });
                    advise(&store, &used, names.collect(), format!("check `{rule}` before the call{meaning}"), format!("check `{rule}`{meaning}"))
                }
                Place::Body => format!("check `{rule}` before the call{meaning}"),
                Place::Example => format!("call `{callee_name}` with arguments for which `{rule}` holds{meaning}"),
                // A clause has no statement before the call.
                Place::Contract => {
                    if let Some(text) = disagree(&used, &format!("this call breaks `{rule}`{meaning}"), "correct the call") {
                        text
                    } else if !used.iter().all(|a| is_constant(p, *a) || from_params(p, func, *a)) || !may_help(&used) {
                        format!("check `{rule}` before the call in this clause, with `&&` or `||`{meaning}")
                    } else if names.is_empty() {
                        format!("add `requires {rule}` above this clause")
                    } else {
                        format!("add a `requires` above this clause so that `{rule}` holds{meaning}")
                    }
                }
            })
        }
        "R013" => {
            let rule = report.message.strip_prefix("contract broken: ")?;
            // A `requires` can refuse any input with a wrong result, so it comes last
            // and with its condition. Without an input there is nothing to exclude.
            let exclude = if input.is_empty() || is_main { "" } else { "; if callers must never pass this input, exclude it with a `requires`" };
            Some(format!("correct the body so that `{rule}` holds; change this `ensures` only if the rule itself is wrong{exclude}"))
        }
        "R015" => {
            let code = *p.stmts_near(report.at).find_map(|(_, s)| match &s.kind {
                TStmtKind::Return { value: Some(e), .. } if p.exprs[*e as usize].span == report.at => Some(e),
                _ => None,
            })?;
            let store = to_store(p, &[code]);
            if !store.is_empty() {
                let last = format!("return a number from 0 to {MAX_EXIT_CODE} in each case");
                return Some(advise(&store, &[code], quoted(&store), last.clone(), last));
            }
            Some(match is_constant(p, code) {
                true => format!("return a number from 0 to {MAX_EXIT_CODE}"),
                false => format!("check `{}` before this `return`, and return a number from 0 to {MAX_EXIT_CODE} in each case", text(code)),
            })
        }
        "R019" => {
            let (id, value, ty) = p.exprs_near(report.at).find_map(|(id, e)| match e.kind {
                TExprKind::Limit { value, of, .. } if e.span == report.at => Some((id, value, of)),
                _ => None,
            })?;
            let limit = p.limit(ty)?;
            let (shown, number) = (p.name_for(p.file_at(report.at.start), limit.span, &limit.name), text(value));
            // The type of the variable is nowhere in the source, so the report must say where it
            // comes from.
            let variable = p.stmts_near(report.at).find_map(|(_, s)| match &s.kind {
                TStmtKind::Assign { place, value, .. } if *value == id && place.steps.is_empty() => Some(place.local),
                _ => None,
            });
            if let Some(l) = variable.filter(|l| *l as usize >= func.params.len()) {
                let var = &func.locals[l as usize].name;
                return Some(format!("`{var}` is a `{shown}`, because its first value is one. If it must hold other numbers, start it with `var {var} = Int(..)`. If not, check the number before this assignment"));
            }
            if let Some(text) = disagree(&[value], &format!("`{number}` must be inside the limit of `{shown}`"), "correct the number") {
                return Some(text);
            }
            let store = to_store(p, &[value]);
            if !store.is_empty() {
                let what = if store.len() > 1 { "the number" } else { "it" };
                return Some(advise(&store, &[value], quoted(&store), format!("ask `{shown}.{FROM}(..)` whether {what} is inside the limit"), format!("check `{number}`")));
            }
            Some(match p.exprs[value as usize].kind {
                _ if is_constant(p, value) => format!("write a number inside the limit of `{shown}`"),
                // No other statement gives the limit a second time. An input of the program can be
                // any number, and then only the author knows what must happen.
                ref kind => {
                    let asked = format!("write `match {shown}.{FROM}({number}) {{ .. }}` and say in `Option.None` what happens with a number outside the limit");
                    match kind {
                        TExprKind::Local(l) if is_fixed_param(func, *l) && may_help(&[value]) => format!("declare the parameter as `{number}: {shown}`, so that the caller has the check. If the number comes from an input and nobody can promise it, {asked}"),
                        _ if from_params(p, func, value) && may_help(&[value]) => format!("{asked}, or add a `requires` to `{name}` that keeps it inside the limit"),
                        _ => asked,
                    }
                }
            })
        }
        "R014" => {
            let example = func.examples.iter().find(|e| p.exprs[e.expr as usize].span == report.at)?;
            Some(match &example.output {
                Some(_) => output_fix(report, p.exprs[example.expr as usize].ty == INT),
                None => format!("correct `{name}`, or the example if it states the wrong result"),
            })
        }
        _ => None,
    }
}

/// The text of a `requires` for the file `viewer`: `is_letter(c)` of the file `lexer` is
/// `lexer.is_letter(c)` there. It goes through the words of the text, because the typed tree
/// has no place for the name of a type in a pattern.
fn rule_for(p: &Program, viewer: u32, rule: ExprId) -> String {
    let span = p.exprs[rule as usize].span;
    let from_file = p.file_at(span.start);
    if from_file == viewer {
        return source_text(p, span);
    }
    let text = source_text(p, span);
    let tokens = lex(&Source::new("", &text)).tokens;
    let kind = |i: usize| tokens.get(i).map(|t| &t.kind);
    let (mut out, mut from) = (String::new(), 0);
    let mut i = 0;
    while i < tokens.len() {
        let mut end = i;
        let mut file = from_file;
        if let (TokenKind::Ident(prefix), Some(TokenKind::Dot), Some(TokenKind::Ident(_))) = (&tokens[i].kind, kind(i + 1), kind(i + 2)) {
            if let Some(used) = p.files[file as usize].uses.iter().find(|u| u.prefix == *prefix).and_then(|u| u.file) {
                (file, end) = (used, i + 2);
            }
        }
        let is_part = i > 0 && kind(i - 1) == Some(&TokenKind::Dot);
        if let (TokenKind::Ident(name), false) = (&tokens[end].kind, is_part) {
            let is_call = kind(end + 1) == Some(&TokenKind::LParen);
            let here = |span: &Span| span.start < span.end && p.file_at(span.start) == file;
            let funcs = p.funcs.iter().filter(|f| is_call && f.name == *name).map(|f| f.span);
            let types = p.structs.iter().map(|s| (s.plain_name(), s.span)).chain(p.enums.iter().map(|e| (e.plain_name(), e.span)));
            let consts = p.consts.iter().map(|c| (&c.name[..], c.span));
            let limits = p.limits.iter().map(|l| (&l.name[..], l.span));
            let others = types.chain(consts).chain(limits).filter(|(n, _)| n == name).map(|(_, span)| span);
            if let Some(span) = funcs.chain(others).find(here) {
                out += &text[from..tokens[i].span.start as usize];
                out += &p.name_for(viewer, span, name);
                from = tokens[end].span.end as usize;
            }
        }
        i = end + 1;
    }
    out + &text[from..]
}

/// Advice for a broken example of `main` with an expected output. The expected text says what
/// the program must do, so the advice never offers what the program printed.
fn output_fix(report: &Report, has_no_exit_code: bool) -> String {
    if !report.values.is_empty() {
        let rule = if has_no_exit_code { ": without `==` it wants exit code 0" } else { "" };
        return format!("correct `main`, or the example if it states the wrong result{rule}");
    }
    let wrong: Vec<&OutputLine> = report.output.iter().filter(|l| l.expected.is_some()).collect();
    // For the standard error there is only `print_error`, so nobody can leave out the `\n`.
    let (writers, texts) = match wrong[..] {
        [line] if line.stream == Stream::Out => ("`print` writes and `write` does not", format!("text after `{PRINTS}`")),
        [_] => ("`print_error` always writes", format!("text after `{PRINTS_ERROR}`")),
        _ => ("`print` and `print_error` write and `write` does not", format!("texts after `{PRINTS}` and `{PRINTS_ERROR}`")),
    };
    let start = if wrong.iter().all(|l| l.is_only_end) { format!("only the `\\n` at the end differs, which {writers}: ") } else { String::new() };
    format!("{start}correct `main`, or the {texts} if the requirement says something else")
}

/// The parts of a statement that need a `let` before these values can be checked, in the
/// order in which they run. `checked` are operands of one operation, in their order.
///
/// To check a value with a `take` or an `edit` in it would change the variable twice, so
/// it is stored. To check a value that an earlier part of the statement changes would
/// come too early, so that part is stored. And a stored part runs before all others, so an
/// earlier one is stored too if the order between them matters.
///
/// Behind `&&`, `||` or in a case the `let` goes inside an `if`, see `advice.rs`. The parts
/// before that operator are then in the condition of the `if`, so they need no `let`.
fn to_store(p: &Program, checked: &[ExprId]) -> Vec<ExprId> {
    let Some(last) = checked.last() else { return vec![] };
    let mut all = vec![];
    // A clause of a contract has no statement, and nothing in it can change a variable.
    let _ = p.stmts_near(p.exprs[*last as usize].span).any(|(s, _)| runs_before(p, &parts(p, s).0, false, *last, &mut all));
    all.push(*last);
    // The indexes of an argument `edit xs[i]` run in its turn, and each can go into a `let`.
    let all: Vec<ExprId> = all.into_iter().flat_map(|e| {
        let inside = if matches!(p.exprs[e as usize].kind, TExprKind::Edit { .. }) { children(p, e) } else { vec![] };
        inside.into_iter().chain([e])
    }).collect();
    // An argument `take x` or `edit x` stays where it is: the check of `x` comes before it.
    let is_moved = |e: ExprId| matches!(p.exprs[e as usize].kind, TExprKind::Take(_) | TExprKind::Edit { .. });
    let changes_in = |by: ExprId, e: ExprId| changes(p, by, false).iter().any(|c| uses_local(p, e, c.place.local));
    let mut is_stored = vec![false; all.len()];
    for (i, e) in all.iter().enumerate().filter(|(_, e)| checked.contains(e)) {
        is_stored[i] |= !is_moved(*e) && !changes(p, *e, false).is_empty();
        for (j, by) in all[..i].iter().enumerate().filter(|(_, by)| !is_moved(**by) && changes_in(**by, *e)) {
            is_stored[j] = true;
            // Both values are checked at the same time, after the change.
            is_stored[i] |= !is_moved(*e) && checked.contains(by);
        }
    }
    for i in (0..all.len()).rev().filter(|i| !is_moved(all[*i])) {
        let must_stay = |j: &usize| changes_in(all[i], all[*j]) || changes_in(all[*j], all[i]) || is_seen(p, all[i]) && is_seen(p, all[*j]);
        is_stored[i] |= (i + 1..all.len()).any(|j| is_stored[j] && must_stay(&j));
    }
    let stored: Vec<ExprId> = all.iter().zip(is_stored).filter(|(_, is_stored)| *is_stored).map(|(e, _)| *e).collect();
    let skips = |e: &ExprId| advice::spot(p, p.exprs[*e as usize].span).skips;
    let most = stored.iter().map(skips).max();
    stored.into_iter().filter(|e| Some(skips(e)) == most).collect()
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

/// The expressions with exactly this place.
fn exprs_at(p: &Program, at: Span) -> impl Iterator<Item = &TExpr> {
    p.exprs_near(at).map(|(_, e)| e).filter(move |e| e.span == at)
}

/// The value that a part, a `byte_at` or an index of a list at this position reads, its text
/// without a `take`, its type, and the ends or the index. An edited part has no expression for
/// this value. The length of a text and a list is known only when the program runs. For an index
/// of an array the caller knows it, so that is not here.
fn access(p: &Program, at: Span) -> Option<(Option<ExprId>, String, TyId, Vec<ExprId>)> {
    let read = exprs_at(p, at).find_map(|e| match &e.kind {
        TExprKind::Part { base, from, to } => Some((*base, vec![*from, *to])),
        TExprKind::Index { base, index } if p.list_elem(p.exprs[*base as usize].ty).is_some() => Some((*base, vec![*index])),
        TExprKind::Builtin { func: Builtin::ByteAt, args } => Some((args[0], vec![args[1]])),
        _ => None,
    });
    if let Some((base, ends)) = read {
        let whole = if let TExprKind::Take(x) = p.exprs[base as usize].kind { x } else { base };
        return Some((Some(base), source_text(p, p.exprs[whole as usize].span), p.exprs[base as usize].ty, ends));
    }
    let (place, n) = changed_place(p, at)?;
    let StepKind::Part(from, to) = place.steps[n].kind else { return None };
    let (of, ty) = before_step(p, place, n, at)?;
    Some((None, of, ty, vec![from, to]))
}

/// The text and the type of the value before step `n` of a place at `at`.
fn before_step(p: &Program, place: &crate::typed::Place, n: usize, at: Span) -> Option<(String, TyId)> {
    if let Some(before) = n.checked_sub(1).map(|n| &place.steps[n]) {
        return Some((source_text(p, before.span), before.ty));
    }
    let root = &p.funcs[p.function_at(at)? as usize].locals[place.local as usize];
    Some((root.name.clone(), root.ty))
}

/// For a `swap` at this position: the text and the type of its first argument, and both indexes.
fn swapped(p: &Program, at: Span) -> Option<(String, TyId, [ExprId; 2])> {
    exprs_at(p, at).find_map(|e| {
        let TExprKind::Builtin { func: Builtin::Swap, args } = &e.kind else { return None };
        let TExprKind::Edit { place, .. } = &p.exprs[args[0] as usize].kind else { return None };
        let locals = &p.funcs[p.function_at(at)? as usize].locals;
        Some((source_text(p, place.span), p.place_ty(locals, place), [args[1], args[2]]))
    })
}

/// The comparison with a character that does the same as the comparison of this part:
/// `byte_at(t, i) == 'a'` for `t[i..i + 1] == "a"`. Only for a character of one byte, and if
/// the part has one byte and changes nothing, because `i` stands in it twice.
fn as_byte(p: &Program, at: Span) -> Option<String> {
    let text = |e: ExprId| source_text(p, p.exprs[e as usize].span);
    p.exprs_near(at).find_map(|(_, e)| {
        let TExprKind::Binary { op: op @ (BinOp::Eq | BinOp::Ne), lhs, rhs, .. } = e.kind else { return None };
        let (part, other) = [(lhs, rhs), (rhs, lhs)].into_iter().find(|(part, _)| p.exprs[*part as usize].span == at)?;
        let (TExprKind::Part { base, from, to }, TExprKind::Text(c)) = (&p.exprs[part as usize].kind, &p.exprs[other as usize].kind) else { return None };
        let is_one = match (&p.exprs[*from as usize].kind, &p.exprs[*to as usize].kind) {
            (TExprKind::Int(a), TExprKind::Int(b)) => a.checked_add(1) == Some(*b),
            _ => distance(&text(*from), &text(*to)) == Some(1),
        };
        if !is_one || c.len() != 1 || !changes(p, part, false).is_empty() || is_seen(p, part) {
            return None;
        }
        Some(format!("byte_at({}, {}) {} {}", text(*base), text(*from), op.symbol(), char_lit(c.as_bytes()[0] as u32)))
    })
}

/// Stands in a fix for the name of a new variable, until `merge` chooses one. It cannot have the
/// name of any function, so a fix with the name would depend on the whole program. As for
/// `line_mark`, no text of a report can hold it.
const NEW_NAME: &str = "\rat\r";

/// A name for a new variable of this function.
fn unused_name(p: &Program, func: &Func) -> String {
    let file = p.file_at(func.span.start);
    // Only names of the same file, so the text does not change with another file.
    let others = p.funcs.iter().filter(|f| p.file_at(f.span.start) == file).map(|f| &f.name);
    let prefixes = p.files.get(file as usize).into_iter().flat_map(|f| f.uses.iter().map(|u| &u.prefix));
    let names: HashSet<&String> = func.locals.iter().map(|l| &l.name).chain(others).chain(prefixes).collect();
    let is_used = |name: &String| names.contains(name);
    let mut name = "at".to_string();
    for n in 2.. {
        if !is_used(&name) {
            break;
        }
        name = format!("at{n}");
    }
    name
}

/// How much more the second expression is, if its text shows it: 1 for `i` and `i + 1`,
/// and for `len(t) - 1` and `len(t)`.
fn distance(low: &str, high: &str) -> Option<u64> {
    let after = |short: &str, long: &str, sign: &str| long.strip_prefix(short)?.strip_prefix(sign)?.parse::<u64>().ok();
    if low == high { Some(0) } else { after(low, high, " + ").or_else(|| after(high, low, " - ")) }
}

/// The fix for a constant that is a negative index. Its name hides the `-`.
const FROM_ZERO: &str = "use a position from 0";

fn is_negative(p: &Program, e: ExprId) -> bool {
    matches!(p.exprs[e as usize].kind, TExprKind::Int(n) if n < 0)
}

/// The condition for an access that `access` found, without what is always true.
/// `None` if the source shows that nothing can satisfy it. `is_end_right` says that the end
/// of a part is known to be inside.
fn text_limits(p: &Program, at: Span, ends: &[String], len: &str, is_end_right: bool) -> Option<String> {
    let of_const = |e: &String| p.const_named(e, at).and_then(|c| if let TExprKind::Int(n) = c.value { Some(n) } else { None });
    let number = |e: &String| e.parse::<i64>().ok().or_else(|| of_const(e));
    let mut limits = vec![];
    match number(&ends[0]) {
        None if ends[0] != len => limits.push(format!("{} >= 0", ends[0])),
        Some(n) if n < 0 => return None,
        _ => {}
    }
    if let [from, to] = ends {
        match (number(from), number(to)) {
            (Some(a), Some(b)) if a > b => return None,
            (Some(_), Some(_)) => {}
            (_, Some(b)) if b < 0 => return None,
            _ if distance(from, to).is_some() => {}
            _ if distance(to, from).is_some() => return None,
            _ => limits.push(format!("{from} <= {to}")),
        }
        match (distance(to, len), distance(len, to)) {
            _ if is_end_right => {}
            (Some(_), _) => {}
            (_, Some(_)) => return None,
            _ => limits.push(format!("{to} <= {len}")),
        }
    } else {
        match (distance(&ends[0], len), distance(len, &ends[0])) {
            (_, Some(_)) => return None,
            (Some(_), _) => {}
            _ => limits.push(format!("{} < {len}", ends[0])),
        }
    }
    Some(limits.join(" && "))
}

/// The list that an assignment, an `edit`, `insert` or `remove` at this position changes, as
/// text: such a place is no expression. Then the index, what `to_store` needs to know, and
/// whether it is an `insert`.
fn list_place(p: &Program, at: Span) -> Option<(String, ExprId, Vec<ExprId>, bool)> {
    let found = exprs_at(p, at).find_map(|e| match &e.kind {
        TExprKind::Builtin { func: func @ (Builtin::Insert | Builtin::Remove), args } => {
            let TExprKind::Edit { place, .. } = &p.exprs[args[0] as usize].kind else { return None };
            // The list is read after the arguments, which can change it.
            Some((source_text(p, place.span), args[1], vec![args[1], args[0]], *func == Builtin::Insert))
        }
        _ => None,
    });
    found.or_else(|| {
        let (place, n) = changed_place(p, at)?;
        let StepKind::Index(index) = place.steps[n].kind else { return None };
        let (name, ty) = before_step(p, place, n, at)?;
        p.list_elem(ty)?;
        Some((name, index, vec![index], false))
    })
}

/// The place of an assignment or an `edit` with an index or a part at this position, and the
/// number of that step.
fn changed_place(p: &Program, at: Span) -> Option<(&crate::typed::Place, usize)> {
    let targets = p.stmts_near(at).filter_map(|(_, s)| if let TStmtKind::Assign { place, .. } = &s.kind { Some(place) } else { None });
    let edits = p.exprs_near(at).filter_map(|(_, e)| if let TExprKind::Edit { place, .. } = &e.kind { Some(place) } else { None });
    targets.chain(edits).find_map(|place| {
        let n = place.steps.iter().position(|step| !matches!(step.kind, StepKind::Field(_)) && step.span == at)?;
        Some((place, n))
    })
}

/// The index expression and the array length of an access.
fn indexed(p: &Program, at: Span) -> Option<(ExprId, u32)> {
    let len = |ty: TyId| if let Ty::Array { len, .. } = p.types[ty as usize] { Some(len) } else { None };
    for e in exprs_at(p, at) {
        if let TExprKind::Index { base, index } = e.kind {
            return Some((index, len(p.exprs[base as usize].ty)?));
        }
    }
    let (place, n) = changed_place(p, at)?;
    let StepKind::Index(index) = place.steps[n].kind else { return None };
    Some((index, len(before_step(p, place, n, at)?.1)?))
}

/// How many numbers, booleans and texts a value holds, in the order of `with_leaf`. A list
/// counts too, before its elements, because its length can matter. A map counts like a list of
/// its values. Its keys do not count: another key can be equal to one that is there.
fn leaf_count(v: &Value) -> usize {
    match v {
        Value::Map(map, _) => 1 + map.iter().map(|(_, v)| leaf_count(v)).sum::<usize>(),
        Value::List(items, _) => 1 + items.as_slice().iter().map(leaf_count).sum::<usize>(),
        Value::Int(..) | Value::Float(..) | Value::Bool(..) | Value::Text(..) => 1,
        Value::Array(parts) | Value::Struct(parts) | Value::Enum { fields: parts, .. } => parts.iter().map(leaf_count).sum(),
        Value::Unit => 0,
    }
}

/// The number, boolean, text, list or map with this position inside a value.
fn leaf(v: &Value, mut n: usize) -> Option<&Value> {
    let parts: Vec<&Value> = match v {
        Value::Int(..) | Value::Float(..) | Value::Bool(..) | Value::Text(..) | Value::List(..) | Value::Map(..) if n == 0 => return Some(v),
        Value::Map(map, _) => map.iter().map(|(_, v)| v).collect(),
        _ => v.parts().iter().collect(),
    };
    n -= usize::from(matches!(v, Value::List(..) | Value::Map(..)));
    for part in parts {
        let size = leaf_count(part);
        if n < size {
            return leaf(part, n);
        }
        n -= size;
    }
    None
}

/// The value with one number, boolean, text, list or map replaced.
fn with_leaf(v: &Value, n: usize, new: &Value) -> Value {
    let rebuild = |parts: &mut dyn Iterator<Item = &Value>| {
        // The number of the first leaf of the part.
        let mut first = usize::from(matches!(v, Value::List(..) | Value::Map(..)));
        parts
            .map(|part| {
                let size = leaf_count(part);
                let out = if (first..first + size).contains(&n) { with_leaf(part, n - first, new) } else { part.clone() };
                first += size;
                out
            })
            .collect::<Vec<Value>>()
    };
    match v {
        Value::Int(..) | Value::Float(..) | Value::Bool(..) | Value::Text(..) => new.clone(),
        Value::List(..) | Value::Map(..) if n == 0 => new.clone(),
        Value::List(items, made) => Value::List(Items::new(rebuild(&mut items.as_slice().iter())), *made),
        Value::Map(map, made) => {
            let values = rebuild(&mut map.iter().map(|(_, v)| v));
            Value::Map(Arc::new(Entries::new(map.iter().zip(values).flat_map(|((key, _), v)| [key.clone(), v]).collect())), *made)
        }
        Value::Array(parts) => Value::Array(rebuild(&mut parts.iter())),
        Value::Struct(parts) => Value::Struct(rebuild(&mut parts.iter())),
        Value::Enum { variant, fields } => Value::Enum { variant: *variant, fields: rebuild(&mut fields.iter()) },
        Value::Unit => v.clone(),
    }
}

/// The few other values that the experiment of ruling P27 tries for one number:
/// small numbers, the neighbours of the value, and the whole numbers written in
/// the function. A fixed list, so the same input always gives the same result.
fn alternatives(v: &Value, literals: &[i64]) -> Vec<Value> {
    match v {
        Value::Int(n, _) => {
            let mut all: Vec<i64> = vec![0, 1, -1, 2, 3, 10, 100];
            all.extend(n.checked_sub(1).into_iter().chain(n.checked_add(1)));
            all.extend(literals);
            let mut seen = vec![*n];
            all.retain(|x| !seen.contains(x) && {
                seen.push(*x);
                true
            });
            all.into_iter().take(MOST_ALTERNATIVES).map(|x| Value::Int(x, NOWHERE)).collect()
        }
        Value::Float(f, _) => [0.0, 1.0, -1.0, f - 1.0, f + 1.0].into_iter().filter(|x| x != f).map(|x| Value::Float(x, NOWHERE)).collect(),
        Value::Bool(b, _) => vec![Value::Bool(!b, NOWHERE)],
        Value::Text(t, _) => {
            let old = t.as_str();
            let shorter = old.char_indices().last().map_or("", |(last, _)| &old[..last]);
            let mut others = vec![String::new(), "a".to_string(), format!("{old}a"), shorter.to_string()];
            others.dedup();
            others.into_iter().filter(|x| x != old).map(|x| Value::Text(Chars::new(x), NOWHERE)).collect()
        }
        // One element more, none, and one less: the length can matter in both directions. An
        // empty list has no element to repeat.
        Value::List(items, _) => match items.as_slice() {
            [] => vec![],
            all @ [rest @ .., last] => [[all, std::slice::from_ref(last)].concat(), vec![], rest.to_vec()].into_iter().map(|x| Value::List(Items::new(x), NOWHERE)).collect(),
        },
        // None, and one less. One more needs a key that is not there.
        Value::Map(map, _) if !map.is_empty() => {
            let entries: Vec<Value> = map.iter().flat_map(|(key, v)| [key.clone(), v.clone()]).collect();
            [vec![], entries[..entries.len() - 2].to_vec()].into_iter().map(|x| Value::Map(Arc::new(Entries::new(x)), NOWHERE)).collect()
        }
        _ => vec![],
    }
}

/// The lines of each `requires` that was true before `at` and uses one of these
/// parameters, as marks.
fn limiting_lines(p: &Program, func: &Func, params: &[LocalId], at: Span) -> Vec<String> {
    let shared = |rule: ExprId| params.iter().any(|l| uses_local(p, rule, *l));
    let mut starts: Vec<u32> = func.requires.iter().filter(|c| c.span.end <= at.start && shared(c.expr)).map(|c| c.span.start).collect();
    // One for each line.
    starts.dedup_by(|b, a| !p.text[*a as usize..*b as usize].contains('\n'));
    starts.into_iter().map(line_mark).collect()
}

/// Whether the variable is a parameter that keeps the value from the caller. An `edit`
/// parameter can have another value here, and `requires` would limit only the first one.
fn is_fixed_param(func: &Func, l: LocalId) -> bool {
    func.params.get(l as usize).is_some_and(|p| !p.is_edit())
}

/// A parameter or a field of one.
fn is_param_path(p: &Program, func: &Func, e: ExprId) -> bool {
    match p.exprs[e as usize].kind {
        TExprKind::Local(l) => is_fixed_param(func, l),
        TExprKind::Field { base, .. } => is_param_path(p, func, base),
        _ => false,
    }
}

/// True when the value is the same in every run, so no check can change it.
fn is_constant(p: &Program, e: ExprId) -> bool {
    match &p.exprs[e as usize].kind {
        TExprKind::Local(_) | TExprKind::Result | TExprKind::Old(_) | TExprKind::Call { .. } | TExprKind::Edit { init: None, .. } => false,
        // The length of an array is in its type, whatever the array holds.
        TExprKind::Builtin { func: Builtin::Len, args } if matches!(p.types[p.exprs[args[0] as usize].ty as usize], Ty::Array { .. }) => true,
        _ => children(p, e).into_iter().all(|c| is_constant(p, c)),
    }
}

/// True for an expression that `requires` can hold with the same value: only
/// parameters that never change, and plain operations. An index, a part, a division,
/// `byte_at` or `to_int` is not plain. The body may check it first, and in `requires` it would
/// be a new bug.
fn from_params(p: &Program, func: &Func, e: ExprId) -> bool {
    match &p.exprs[e as usize].kind {
        TExprKind::Local(l) => is_fixed_param(func, *l),
        TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Text(_) => true,
        TExprKind::Binary { op: BinOp::Div | BinOp::Rem, .. } | TExprKind::Builtin { func: Builtin::ToInt | Builtin::ByteAt, .. } => false,
        TExprKind::Field { .. } | TExprKind::Unary { .. } | TExprKind::Binary { .. } | TExprKind::Builtin { .. } => {
            children(p, e).into_iter().all(|c| from_params(p, func, c))
        }
        _ => false,
    }
}
