// Interpreter: runs one function of a typed program and tells how it ended. It
// stops at the first bug with a report that names the values, where the bad one
// was made, and who is to blame.
//
// Called by: `verify.rs` with generated inputs and for each `example`, `remember.rs` (`entered_by`:
// which functions a run entered, for `skip.rs`), and tests.
// Depends on: `typed.rs` (input), `value.rs`, `map.rs`, `report.rs`, `output.rs` (the output that an
// `example` of `main` expects), `keys.rs` (what `wait_byte` gets), and `children` of `rules.rs`.
// The C output (Task 8) must give the same results and bugs.
//
// How it works: there is no Rust recursion over the program. The work that
// remains is a stack of small `Task`s, and results go on a stack of values. To
// evaluate `a + b`, the machine pushes the tasks "apply +", "evaluate b" and
// "evaluate a", and the last one runs first. The reason is the depth limit: a
// call can sit below 200 nested levels, so 10,000 calls can mean 2,000,000 open
// expressions. On a 1 GiB stack that leaves about 500 bytes for each, which a
// recursive evaluator in a debug build does not reach. So `call` needs no big
// stack and runs on any thread.
//
// Constraints:
// - Every expression leaves exactly one value on the value stack, also a call
//   without a result (`Value::Unit`). `?` and `catch` rely on this. Only an `Edit`
//   leaves the indexes of its place and the ends of its part, because its value moves
//   later, see `lend`.
// - Evaluation is left to right, see `typed.rs`.
// - All steps are counted by `spend`. A statement, an operation and a loop round
//   cost 1. A copy costs its `Value::size` divided by `COPY_PER_STEP` as well, and
//   a long literal or a printed text its length divided by the same. Otherwise a
//   loop that copies a large array would run for minutes inside its step limit,
//   and a loop that prints could fill the memory. Making, copying and comparing a
//   text costs its bytes divided by `BYTES_PER_STEP`, before the memory is used. `<` and
//   its relatives cost the bytes of the shorter text. For a list, `copy` and `==` cost
//   `Value::full_size`, and `insert` and `remove` the elements that they move, divided by
//   `COPY_PER_STEP`. A part of a list shares its elements and costs 1, and a part of an
//   array also `Value::size` of its elements, as a copy does. A map costs the same as a list
//   for `copy` and `==`. To look for a key costs the key and not the size of the map. Only the
//   first change of a shared map costs its entries.
// - A key becomes the place of its value in the map as soon as it is evaluated, where an index
//   is checked (`check_key`). From then on both are the same.
// - A path such as `a.b[i]` is read in place, and only its last part is copied. It is
//   read when its turn comes, from left to right. An expression can change a variable
//   with `take` and `edit`, and such a change after it does not change what it gave
//   (rule O10 of `docs/plan-ownership.md`). The C output must do the same.
// - The value of an `edit` argument moves into the slot of the parameter when the call
//   starts, and back when it ends (`Loan`). Nothing reads the caller's place in between:
//   the caller waits, and rule O8 refuses every other way to the value. For a run the whole
//   list or array moves, and only covers less while the call runs. So each edited part costs
//   the same, whatever the length is.
// - `own.rs` decides where a value ends. A `take` and a `Free` leave `Value::Unit` in
//   the slot, or in the field of the struct there, and nothing reads it again. The debug
//   build checks both. A name of a pattern has a part of the value or of a clone of it; to
//   Rust both are the same. A clone shares its elements and bytes, so a later change of the
//   looked-at value would copy them. That is why `Forget` clears such names at the end of
//   the case. In a contract they stay until it holds, because a report shows them. The
//   name of a loop over elements and its list go at the end of the loop (`end_elements`).
//   A `return` or an error drops them with the frame.
// - The length of a list is known only when an index is checked. Nothing changes the list
//   between the check and the use: O6 and O8 refuse it.
// - `print` writes one line: the value and `\n`. `write` leaves out the `\n`, and the text of
//   `print_error` goes to `Run::errors`. So the order of the two outputs is only known in
//   native code.

use crate::ast::{BinOp, UnOp, PRINTS, PRINTS_ERROR};
use crate::keys::Keys;
use crate::lexer::{one_line, Span};
use crate::limits::outside;
use crate::map::Entries;
use crate::output::{differences, first_error, wrong_starts};
use crate::report::{Created, Report};
use crate::rules::{children, has_edit};
use crate::typed::*;
use crate::value::{float_text, quoted_text, value_text, Chars, Items, Origin, Value, INPUT};
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

/// The call depth that counts as a bug (R006), ruling P5. The first call has
/// depth 1.
pub const MAX_DEPTH: u32 = 10_000;

/// The highest exit code that `main` can return. The system keeps no larger one.
pub const MAX_EXIT_CODE: i64 = 255;

/// Copying 16 numbers takes about as long as one step.
const COPY_PER_STEP: u64 = 16;
/// The same for the bytes of a text.
const BYTES_PER_STEP: u64 = 64;

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub steps: u64,
    pub depth: u32,
}

#[derive(Clone, Debug)]
pub enum Outcome {
    Done(Value),
    /// A declared error left the function: its type and value.
    Failed(TyId, Value),
    Bug(Report),
    /// The arguments break the function's own `requires`.
    Skipped,
    /// The step limit was reached.
    NotFinished,
}

/// What `vet check` needs to know about a run besides its end.
#[derive(Clone, Debug)]
pub struct Run {
    pub outcome: Outcome,
    pub steps: u64,
    /// How many calls were open when a bug stopped the run. With 1 the bug is in
    /// the call that was asked for, so its parameters have their first values.
    pub depth: usize,
    /// What the function wrote with `print_error`.
    pub errors: String,
    /// It called `wait_byte` again and again after the end of the input.
    pub is_end_ignored: bool,
}

/// Runs function `func` of a program that `check_types` returned. `args` must
/// have the types of its parameters. What the function prints is added to `out`.
pub fn call(p: &Program, func: u32, args: Vec<Value>, limits: &Limits, out: &mut String) -> Outcome {
    call_counted(p, func, args, limits, out).outcome
}

/// `call` that also tells how many steps the run took. `args` can have one value more than the
/// function has parameters: the keys for `wait_byte`, see `keys.rs`. Without it, the input has
/// ended.
pub fn call_counted(p: &Program, func: u32, mut args: Vec<Value>, limits: &Limits, out: &mut String) -> Run {
    let keys = args.split_off(p.funcs[func as usize].params.len().min(args.len())).first().map_or(Keys::default(), Keys::new);
    let mut m = Machine {
        p,
        out,
        keys,
        errors: String::new(),
        steps: limits.steps,
        depth: limits.depth,
        not_calls: 0,
        tasks: vec![],
        values: args,
        slots: vec![],
        frames: vec![],
        loans: vec![],
        seen: None,
        entered: ENTERED.take(),
    };
    let start = m.enter(func, None);
    let outcome = m.go(start);
    ENTERED.set(m.entered.take());
    Run { outcome, steps: limits.steps - m.steps, depth: m.frames.len(), errors: m.errors, is_end_ignored: m.keys.is_end_ignored() }
}

/// Runs one `example` of a function. `Done` means that it holds. A broken example
/// is the bug R014. A bug in a function that the example calls is that bug.
pub fn run_example(p: &Program, func: u32, index: u32, limits: &Limits, out: &mut String) -> Outcome {
    judged(p, func, index, limits, out, None)
}

/// The arguments of calls that `watch_example` kept.
pub struct Seen {
    /// The function and one value for each parameter.
    pub calls: Vec<(u32, Vec<Value>)>,
    /// How much more fits, in the unit of `LARGEST_SEEN`.
    left: u64,
    /// The calls of each function in this example.
    counts: BTreeMap<u32, u32>,
}

impl Seen {
    pub fn new(most: u64) -> Seen {
        Seen { calls: vec![], left: most, counts: BTreeMap::new() }
    }
}

/// The most calls of one function that count in one example, and the largest arguments, as
/// `Value::full_size` with the bytes of the texts. An example can make 100,000 calls.
const MOST_SEEN: u32 = 4;
const LARGEST_SEEN: u64 = 500;

/// `run_example` that also adds the arguments that the functions got to `seen`, for the
/// functions with a text or a list as a parameter. The outcome and the steps are the same.
pub fn watch_example(p: &Program, func: u32, index: u32, limits: &Limits, out: &mut String, seen: &mut Seen) -> Outcome {
    seen.counts.clear();
    judged(p, func, index, limits, out, Some(seen))
}

fn judged(p: &Program, func: u32, index: u32, limits: &Limits, out: &mut String, seen: Option<&mut Seen>) -> Outcome {
    let f = &p.funcs[func as usize];
    let example = &f.examples[index as usize];
    // `out` can have a text already, and `prints` must see only the one of this run.
    let mut printed = String::new();
    // The example runs in a frame of its own function, because its patterns have
    // their slots there.
    let mut m = Machine {
        p,
        out: &mut printed,
        // An example cannot say what comes, so the input has ended.
        keys: Keys::default(),
        errors: String::new(),
        steps: limits.steps,
        depth: limits.depth,
        not_calls: 1,
        tasks: vec![],
        values: vec![],
        slots: vec![Value::Unit; f.locals.len() + 1],
        frames: vec![Frame { func, call: None, slots: 0, tasks: 0, values: 0, loans: 0 }],
        loans: vec![],
        seen,
        entered: ENTERED.take(),
    };
    m.tasks.push(Task::Judge(index));
    match m.comparison(example) {
        // Both sides stay on the value stack, so a report can show them.
        Some((_, lhs, rhs)) => m.eval_all([lhs, rhs].into_iter()),
        None => m.tasks.push(Task::Eval(example.expr)),
    }
    let outcome = match (m.go(Ok(())), example.fails) {
        (Outcome::Failed(ty, Value::Enum { variant, .. }), Some(expected)) if expected == (ty, variant) => Outcome::Done(Value::Unit),
        (Outcome::Failed(ty, value), _) => {
            let error = ("error".to_string(), value_text(p, f, ty, &value));
            *m.broken_example(example, vec![error], m.common_origin(&value))
        }
        (Outcome::NotFinished, _) => m.stopped(example, limits.steps),
        (other, _) => other,
    };
    ENTERED.set(m.entered.take());
    out.push_str(&printed);
    outcome
}

/// Work that remains. `Expr` numbers point into `Program::exprs`, `Stmt` numbers
/// into `Program::stmts`.
#[derive(Clone, Copy)]
enum Task<'a> {
    /// Push the value of an expression.
    Eval(ExprId),
    /// The operands of the expression are on the value stack: replace them.
    Apply(ExprId),
    /// The left side of `&&` or `||` is known.
    Logic(ExprId),
    /// The right side of `&&` or `||` is known and is the result.
    LogicEnd(ExprId),
    /// The last index of this `Index` expression is known: check its range.
    CheckIndex(ExprId),
    /// The indexes of this path are known: push the value it names.
    Load(ExprId),
    /// The indexes in the argument of this `len` are known.
    Len(ExprId),
    /// The arguments of this call are known.
    Enter(ExprId),
    /// Marks the call below it as handled by `?` or by `catch`.
    Try,
    Catch(ExprId),
    /// The scrutinee of this `match` value is known.
    Select(ExprId),

    /// The condition of this `requires` or `ensures` is known.
    Require(u32),
    Ensure(u32),
    /// The end of a body without `return`.
    End,
    /// The contracts of a finished call hold: give its result to the caller.
    Leave,

    Block(&'a [StmtId]),
    Drop,
    Store(LocalId),
    /// The index of this step of the place is known, or both ends of the part: check the range.
    CheckStep(&'a Place, u32),
    /// The indexes and the value of an assignment are known.
    Assign(StmtId),
    /// The value of a case is known, so the variables that end there can go.
    Free(&'a [OwnPath]),
    /// The case of this pattern has ended: clear its names, see the header.
    Forget(&'a TPattern),
    /// All `requires` hold: calculate each `old(..)`, and then the body starts.
    Start,
    If(StmtId),
    /// Start the next round of a `while`.
    While(StmtId),
    WhileTest(StmtId),
    /// Both ends of the range of a `for` are known.
    For(StmtId),
    Next { stmt: StmtId, next: i64, end: i64 },
    /// Start the round of a `for` over a text with the character at byte `at`. The text
    /// stays the last value until the loop ends.
    NextChar { stmt: StmtId, at: u32 },
    /// The same for a `for` over a list or an array, with element `at`.
    NextElement { stmt: StmtId, at: u32 },
    Match(StmtId),
    Return(StmtId),
    Fail(StmtId),
    /// The value of this `example` is known, or both sides of its comparison.
    Judge(u32),
}

/// One running call.
#[derive(Clone, Copy)]
struct Frame {
    func: u32,
    /// The call expression. `None` for the function that `call` runs, and for
    /// the frame of an example.
    call: Option<ExprId>,
    /// Its first slot. The locals follow, then one slot for `result`.
    slots: usize,
    /// Heights of the stacks when the call began.
    tasks: usize,
    values: usize,
    loans: usize,
}

/// A value that a running call has from its caller, for an `edit` parameter. It goes back
/// when the call ends, also with an error, so no value is copied.
struct Loan<'a> {
    /// The slot of the parameter.
    slot: usize,
    /// The first slot of the caller, and the place in it.
    slots: usize,
    place: &'a Place,
    /// The indexes of the place, from left to right, and then the ends of its part.
    indexes: Vec<usize>,
    /// Only for a parameter that is a run.
    run: Option<LentRun>,
}

/// How a run becomes the value of the caller again.
struct LentRun {
    is_array: bool,
    /// For an edited part: what the value covered before. See `Items::narrow`.
    before: Option<(u32, u32)>,
}

/// `Err` ends the run.
type Step = Result<(), Box<Outcome>>;

struct Machine<'a, 'o> {
    p: &'a Program,
    out: &'o mut String,
    keys: Keys,
    errors: String,
    /// Steps that are left.
    steps: u64,
    depth: u32,
    /// Frames that the depth limit does not count: 1 for an example, else 0.
    not_calls: usize,
    tasks: Vec<Task<'a>>,
    values: Vec<Value>,
    /// The locals of all frames.
    slots: Vec<Value>,
    frames: Vec<Frame>,
    /// Those of all frames.
    loans: Vec<Loan<'a>>,
    /// For `watch_example` only.
    seen: Option<&'o mut Seen>,
    /// For `entered_by` only.
    entered: Option<Entered>,
}

/// The functions that the runs on this thread entered.
#[derive(Default)]
struct Entered {
    /// Each one once.
    funcs: Vec<u32>,
    /// By function: whether it is in `funcs`.
    is_there: Vec<bool>,
}

impl Entered {
    fn add(&mut self, func: u32) {
        if !std::mem::replace(&mut self.is_there[func as usize], true) {
            self.funcs.push(func);
        }
    }
}

thread_local! {
    /// Each run takes it and puts it back. So the many ways to start a run do not have to pass it on.
    static ENTERED: RefCell<Option<Entered>> = const { RefCell::new(None) };
}

/// The result of `work`, and the functions that its runs on this thread entered. If one of them is
/// a stub, the result is wrong. A program with one file has no stubs, so there nobody counts.
pub(crate) fn entered_by<T>(p: &Program, work: impl FnOnce() -> T) -> (T, Vec<u32>) {
    if p.files.len() < 2 {
        return (work(), vec![]);
    }
    // The large table stays for the next work.
    thread_local!(static TABLE: RefCell<Vec<bool>> = const { RefCell::new(vec![]) });
    let mut is_there = TABLE.take();
    is_there.resize(p.funcs.len(), false);
    ENTERED.set(Some(Entered { funcs: vec![], is_there }));
    let result = work();
    let Entered { funcs, mut is_there } = ENTERED.take().expect("each run puts it back");
    funcs.iter().for_each(|f| is_there[*f as usize] = false);
    TABLE.set(is_there);
    (result, funcs)
}

impl<'a> Machine<'a, '_> {
    /// Does all tasks until the run ends.
    fn go(&mut self, mut result: Step) -> Outcome {
        loop {
            if let Err(end) = result {
                return *end;
            }
            let task = self.tasks.pop().expect("the last frame ends the run");
            result = self.run(task);
        }
    }

    // ------------------------------------------------------------ helpers

    fn spend(&mut self, steps: u64) -> Step {
        if steps > self.steps {
            return Err(Box::new(Outcome::NotFinished));
        }
        self.steps -= steps;
        Ok(())
    }

    fn expr(&self, id: ExprId) -> &'a TExpr {
        &self.p.exprs[id as usize]
    }

    fn stmt(&self, id: StmtId) -> &'a TStmtKind {
        &self.p.stmts[id as usize].kind
    }

    fn frame(&self) -> Frame {
        *self.frames.last().expect("a call is running")
    }

    fn func(&self) -> &'a Func {
        &self.p.funcs[self.frame().func as usize]
    }

    fn slot(&self, local: LocalId) -> usize {
        self.frame().slots + local as usize
    }

    /// The slot after the locals.
    fn result_slot(&self) -> usize {
        self.frame().slots + self.func().locals.len()
    }

    fn origin(&self, span: Span) -> Origin {
        Origin { func: self.frame().func, span }
    }

    fn pop(&mut self) -> Value {
        self.values.pop().expect("an operand")
    }

    fn pop_int(&mut self) -> i64 {
        match self.pop() {
            Value::Int(n, _) => n,
            other => unreachable!("the checker allows only an Int here: {other:?}"),
        }
    }

    fn pop_bool(&mut self) -> bool {
        match self.pop() {
            Value::Bool(b, _) => b,
            other => unreachable!("the checker allows only a Bool here: {other:?}"),
        }
    }

    /// Moves the value out of a variable, or out of one field of it.
    fn take(&mut self, local: LocalId, fields: &[u32]) -> Value {
        let slot = self.slot(local);
        let mut from = &mut self.slots[slot];
        for f in fields {
            let Value::Struct(parts) = from else { unreachable!("`own.rs` allows only a field that is there: {from:?}") };
            from = &mut parts[*f as usize];
        }
        let value = std::mem::replace(from, Value::Unit);
        debug_assert!(value.is_whole(), "`{}` {fields:?} has no value to take or free", self.func().locals[local as usize].name);
        value
    }

    /// Ends the life of these variables and fields. Costs no step.
    fn free(&mut self, paths: &[OwnPath]) {
        for path in paths {
            self.take(path.local, &path.fields);
        }
    }

    /// Counts the work with the bytes of a text.
    fn spend_bytes(&mut self, bytes: usize) -> Step {
        self.spend(bytes as u64 / BYTES_PER_STEP)
    }

    /// The last `n` values, in the order they were evaluated.
    fn pop_many(&mut self, n: usize) -> Vec<Value> {
        self.values.split_off(self.values.len() - n)
    }

    /// Evaluates the expressions from left to right.
    fn eval_all(&mut self, ids: impl DoubleEndedIterator<Item = ExprId>) {
        self.tasks.extend(ids.rev().map(Task::Eval));
    }

    // ------------------------------------------------------------ tasks

    fn run(&mut self, task: Task<'a>) -> Step {
        match task {
            Task::Eval(e) => self.eval(e),
            Task::Apply(e) => self.apply(e),
            Task::Logic(e) => {
                self.spend(1)?;
                let TExprKind::Binary { op, rhs, frees, .. } = &self.expr(e).kind else { unreachable!("only `&&` and `||`") };
                let left = self.pop_bool();
                if left == (*op == BinOp::Or) {
                    self.free(frees);
                    self.values.push(Value::Bool(left, self.origin(self.expr(e).span)));
                } else {
                    self.tasks.push(Task::LogicEnd(e));
                    self.tasks.push(Task::Eval(*rhs));
                }
                Ok(())
            }
            Task::LogicEnd(e) => {
                let right = self.pop_bool();
                self.values.push(Value::Bool(right, self.origin(self.expr(e).span)));
                Ok(())
            }
            Task::CheckIndex(e) => {
                if let TExprKind::Key { base, key } = self.expr(e).kind {
                    self.spend_on_key()?;
                    let (ty, key_value) = (self.expr(base).ty, self.values.last().expect("the key was evaluated"));
                    let place = self.check_key(key, (ty, self.find(base, 1)), key_value, self.expr(e).span, || self.text(self.expr(base).span))?;
                    *self.values.last_mut().expect("the key was evaluated") = place;
                    return Ok(());
                }
                let TExprKind::Index { base, index } = &self.expr(e).kind else { unreachable!("only an index") };
                let length = self.length(self.expr(*base).ty, || self.find(*base, 1));
                self.check_index(*index, length, self.expr(e).span, || self.text(self.expr(*base).span))
            }
            Task::Load(e) => {
                self.spend(1)?;
                self.load(e)
            }
            Task::Len(e) => {
                self.spend(1)?;
                let TExprKind::Builtin { args, .. } = &self.expr(e).kind else { unreachable!("only `len`") };
                // The indexes were needed only for their checks.
                let rest = self.values.len() - self.path(args[0]).1;
                self.values.truncate(rest);
                self.push_len(e, args[0]);
                Ok(())
            }
            Task::Enter(e) => {
                self.spend(1)?;
                let TExprKind::Call { func, .. } = self.expr(e).kind else { unreachable!("only a call") };
                if (self.frames.len() - self.not_calls) as u64 >= self.depth as u64 {
                    let message = format!("calls are nested deeper than {}", self.depth);
                    return Err(self.bug("R006", message, self.expr(e).span, vec![], None));
                }
                self.enter(func, Some(e))
            }
            // The call returned normally, so there is nothing to handle.
            Task::Try => Ok(()),
            Task::Catch(e) => {
                let TExprKind::Catch { frees, .. } = &self.expr(e).kind else { unreachable!("only a `catch`") };
                self.free(frees);
                Ok(())
            }
            Task::Free(paths) => {
                self.free(paths);
                Ok(())
            }
            Task::Forget(pat) => {
                self.forget(pat);
                Ok(())
            }
            Task::Start => {
                let (frame, f) = (self.frame(), self.func());
                self.slots[frame.slots + f.params.len()..].fill(Value::Unit);
                for old in f.olds.iter().rev() {
                    self.tasks.push(Task::Store(old.local));
                    self.tasks.push(Task::Eval(old.expr));
                }
                Ok(())
            }
            Task::Select(e) => {
                let TExprKind::Match { scrutinee, arms } = &self.expr(e).kind else { unreachable!("only a `match`") };
                let value = self.pop();
                self.select(arms, self.expr(*scrutinee).ty, value)
            }
            Task::Require(i) => self.require(i),
            Task::Ensure(i) => {
                if self.pop_bool() {
                    return Ok(());
                }
                let expr = self.func().ensures[i as usize].expr;
                let (values, origin) = self.contract_values(expr);
                let span = self.expr(expr).span;
                Err(self.bug("R013", format!("contract broken: {}", self.text(span)), span, values, origin))
            }
            Task::End => self.finish(Value::Unit),
            Task::Leave => self.leave(),
            Task::Block(stmts) => {
                if let Some((first, rest)) = stmts.split_first() {
                    // Nobody wrote a `Free`, so it costs nothing.
                    if !matches!(self.stmt(*first), TStmtKind::Free(_)) {
                        self.spend(1)?;
                    }
                    self.tasks.push(Task::Block(rest));
                    self.exec(*first);
                }
                Ok(())
            }
            Task::Drop => {
                self.pop();
                Ok(())
            }
            Task::Store(local) => {
                let slot = self.slot(local);
                self.slots[slot] = self.pop();
                Ok(())
            }
            Task::CheckStep(place, n) => {
                let step = &place.steps[n as usize];
                let root = &self.func().locals[place.local as usize];
                let before = n.checked_sub(1).map(|n| &place.steps[n as usize]);
                let ty = before.map_or(root.ty, |s| s.ty);
                if let StepKind::Key(key) = step.kind {
                    self.spend_on_key()?;
                    let (map, key_value) = (self.find_step(place, n as usize), self.values.last().expect("the key was evaluated"));
                    let found = self.check_key(key, (ty, map), key_value, step.span, || before.map_or(root.name.clone(), |s| self.text(s.span)))?;
                    *self.values.last_mut().expect("the key was evaluated") = found;
                    return Ok(());
                }
                let length = self.length(ty, || self.find_step(place, n as usize));
                match step.kind {
                    StepKind::Index(index) => self.check_index(index, length, step.span, || before.map_or(root.name.clone(), |s| self.text(s.span))),
                    StepKind::Part(from, to) => {
                        let [start, end] = &self.values[self.values.len() - 2..] else { unreachable!("two ends") };
                        let ends = [(from, start.clone()), (to, end.clone())];
                        let what = if length.1.is_some() { "a list" } else { "an array" };
                        let first = place.span.start;
                        let base = before.map_or(Span { start: first, end: first + root.name.len() as u32 }, |s| s.span);
                        self.range(step.span, base, (what, length.0, length.1), &ends)?;
                        Ok(())
                    }
                    StepKind::Field(_) | StepKind::Key(_) => unreachable!("a field has no check, and a key has its own"),
                }
            }
            Task::Assign(s) => {
                let TStmtKind::Assign { place, frees, .. } = self.stmt(s) else { unreachable!("only an assignment") };
                let value = self.pop();
                self.free(frees);
                let slot = self.slot(place.local);
                let indexes = self.pop_indexes(place)?;
                *part(&mut self.slots[slot], place, &indexes) = value;
                Ok(())
            }
            Task::If(s) => {
                let TStmtKind::If { then, otherwise, .. } = self.stmt(s) else { unreachable!("only an `if`") };
                let block = if self.pop_bool() { then } else { otherwise };
                self.tasks.push(Task::Block(block));
                Ok(())
            }
            Task::While(s) => {
                // An empty body has no statement that would count.
                self.spend(1)?;
                let TStmtKind::While { cond, .. } = self.stmt(s) else { unreachable!("only a `while`") };
                self.tasks.push(Task::WhileTest(s));
                self.tasks.push(Task::Eval(*cond));
                Ok(())
            }
            Task::WhileTest(s) => {
                let TStmtKind::While { body, exit_frees, .. } = self.stmt(s) else { unreachable!("only a `while`") };
                if self.pop_bool() {
                    self.tasks.push(Task::While(s));
                    self.tasks.push(Task::Block(body));
                } else {
                    self.free(exit_frees);
                }
                Ok(())
            }
            Task::For(s) => {
                let end = self.pop_int();
                let next = self.pop_int();
                self.tasks.push(Task::Next { stmt: s, next, end });
                Ok(())
            }
            Task::Next { stmt, next, end } => {
                let TStmtKind::For { local, start, end: last, body, exit_frees } = self.stmt(stmt) else { unreachable!("only a `for`") };
                if next < end {
                    self.spend(1)?;
                    let range = Span { start: self.expr(*start).span.start, end: self.expr(*last).span.end };
                    let slot = self.slot(*local);
                    self.slots[slot] = Value::Int(next, self.origin(range));
                    self.tasks.push(Task::Next { stmt, next: next + 1, end });
                    self.tasks.push(Task::Block(body));
                } else {
                    self.free(exit_frees);
                }
                Ok(())
            }
            Task::NextChar { stmt, at } => {
                let TStmtKind::ForEach { local, items, body, exit_frees } = self.stmt(stmt) else { unreachable!("only a `for` over a text") };
                let Some(Value::Text(text, _)) = self.values.last() else { unreachable!("the text of the loop is the last value") };
                let Some(c) = text.as_str()[at as usize..].chars().next() else {
                    self.pop();
                    self.free(exit_frees);
                    return Ok(());
                };
                self.spend(1)?;
                let slot = self.slot(*local);
                self.slots[slot] = Value::Int(c as i64, self.origin(self.expr(*items).span));
                self.tasks.push(Task::NextChar { stmt, at: at + c.len_utf8() as u32 });
                self.tasks.push(Task::Block(body));
                Ok(())
            }
            Task::NextElement { stmt, at } => {
                let TStmtKind::ForEach { local, body, exit_frees, .. } = self.stmt(stmt) else { unreachable!("only a `for` over elements") };
                let slot = self.slot(*local);
                let (mut at, mut found, mut holes) = (at, None, 0);
                match self.values.last() {
                    Some(items @ (Value::List(..) | Value::Array(_))) => found = items.parts().get(at as usize),
                    // `at` counts the entries with the holes.
                    Some(Value::Map(map, _)) => {
                        at = at.max(map.first() as u32);
                        while let Some(key) = map.slots().get(2 * at as usize) {
                            if !matches!(key, Value::Unit) {
                                found = Some(key);
                                break;
                            }
                            at += 1;
                            holes += 1;
                        }
                    }
                    _ => unreachable!("what the loop goes over is the last value"),
                }
                let Some(found) = found else {
                    self.end_elements(stmt);
                    self.free(exit_frees);
                    return Ok(());
                };
                // One for the round, what `load` costs for the element, and the way over the holes.
                let Some(left) = self.steps.checked_sub(1 + (found.size() + holes) / COPY_PER_STEP) else {
                    return Err(Box::new(Outcome::NotFinished));
                };
                self.slots[slot] = found.clone();
                self.steps = left;
                self.tasks.push(Task::NextElement { stmt, at: at + 1 });
                self.tasks.push(Task::Block(body));
                Ok(())
            }
            Task::Match(s) => {
                let TStmtKind::Match { scrutinee, arms } = self.stmt(s) else { unreachable!("only a `match`") };
                let mut value = self.pop();
                self.spend_on_texts(arms.iter().map(|a| &a.pat), &value)?;
                let ty = self.expr(*scrutinee).ty;
                let arm = arms.iter().find(|a| self.fits(&a.pat, ty, &value)).expect("the arms cover every case");
                self.bind(&arm.pat, &mut value);
                self.forget_later(&arm.pat);
                self.tasks.push(Task::Block(&arm.body));
                Ok(())
            }
            // The slots of the call go here anyway. For an error that `?` passes on, this
            // is all that happens, so `frees` of `Try` is not read.
            Task::Return(s) => {
                let TStmtKind::Return { value: e, frees } = self.stmt(s) else { unreachable!("only a `return`") };
                self.free(frees);
                let value = self.pop();
                if let (Some(e), "main") = (*e, self.func().name.as_str()) {
                    self.check_exit_code(e, &value)?;
                }
                self.finish(value)
            }
            Task::Fail(s) => {
                let TStmtKind::Fail { value: e, frees } = self.stmt(s) else { unreachable!("only a `fail`") };
                self.free(frees);
                let value = self.pop();
                self.fail(self.expr(*e).ty, value)
            }
            Task::Judge(i) => self.judge(&self.func().examples[i as usize]),
        }
    }

    // ------------------------------------------------------------ statements

    fn exec(&mut self, id: StmtId) {
        match self.stmt(id) {
            TStmtKind::Let { local, init } => {
                self.tasks.push(Task::Store(*local));
                self.tasks.push(Task::Eval(*init));
            }
            TStmtKind::Assign { place, value, .. } => {
                self.tasks.push(Task::Assign(id));
                self.tasks.push(Task::Eval(*value));
                self.eval_indexes(place);
            }
            TStmtKind::Expr(e) => {
                self.tasks.push(Task::Drop);
                self.tasks.push(Task::Eval(*e));
            }
            TStmtKind::If { cond, .. } => {
                self.tasks.push(Task::If(id));
                self.tasks.push(Task::Eval(*cond));
            }
            TStmtKind::While { .. } => self.tasks.push(Task::While(id)),
            TStmtKind::For { start, end, .. } => {
                self.tasks.push(Task::For(id));
                self.eval_all([*start, *end].into_iter());
            }
            TStmtKind::ForEach { items, .. } => {
                let is_text = self.expr(*items).ty == TEXT;
                self.tasks.push(if is_text { Task::NextChar { stmt: id, at: 0 } } else { Task::NextElement { stmt: id, at: 0 } });
                self.tasks.push(Task::Eval(*items));
            }
            TStmtKind::Match { scrutinee, .. } => {
                self.tasks.push(Task::Match(id));
                self.tasks.push(Task::Eval(*scrutinee));
            }
            TStmtKind::Return { value: None, .. } => self.tasks.push(Task::End),
            TStmtKind::Return { value: Some(e), .. } => {
                self.tasks.push(Task::Return(id));
                self.tasks.push(Task::Eval(*e));
            }
            TStmtKind::Fail { value, .. } => {
                self.tasks.push(Task::Fail(id));
                self.tasks.push(Task::Eval(*value));
            }
            TStmtKind::Free(paths) => self.free(paths),
            // Only the blocks inside the loop lie above its task, and no value of them is left.
            TStmtKind::Break => loop {
                match self.tasks.pop() {
                    Some(Task::While(_) | Task::Next { .. }) => break,
                    Some(Task::NextChar { .. }) => {
                        let text = self.pop();
                        debug_assert!(matches!(text, Value::Text(..)), "the text of the loop is the last value");
                        break;
                    }
                    Some(Task::NextElement { stmt, .. }) => {
                        self.end_elements(stmt);
                        break;
                    }
                    Some(Task::Forget(pat)) => self.forget(pat),
                    _ => {}
                }
            },
            TStmtKind::Continue => {
                while !matches!(self.tasks.last(), Some(Task::While(_) | Task::Next { .. } | Task::NextChar { .. } | Task::NextElement { .. })) {
                    if let Some(Task::Forget(pat)) = self.tasks.pop() {
                        self.forget(pat);
                    }
                }
            }
        }
    }

    /// The end of a loop over elements or keys: the list, array or map, which is the last value,
    /// and the last element would else be shared, and the next change would copy them.
    fn end_elements(&mut self, stmt: StmtId) {
        let TStmtKind::ForEach { local, .. } = self.stmt(stmt) else { unreachable!("only a `for` over a list") };
        let slot = self.slot(*local);
        self.slots[slot] = Value::Unit;
        let items = self.pop();
        debug_assert!(matches!(items, Value::List(..) | Value::Map(..) | Value::Array(_)), "what the loop goes over is the last value");
    }

    fn fits(&self, pat: &TPattern, ty: TyId, value: &Value) -> bool {
        match (&pat.kind, value) {
            (TPatternKind::Wildcard, _) => true,
            (TPatternKind::Or(sides), _) => sides.iter().any(|p| self.fits(p, ty, value)),
            (TPatternKind::Int(a), Value::Int(b, _)) => a == b,
            (TPatternKind::Bool(a), Value::Bool(b, _)) => a == b,
            (TPatternKind::Text(a), Value::Text(b, _)) => a == b.as_str(),
            // In a `catch` the arms can belong to different error types.
            (TPatternKind::Variant { id, variant, .. }, Value::Enum { variant: v, .. }) => {
                variant == v && matches!(self.p.types[ty as usize], Ty::Enum(t) | Ty::Error(t) if t == *id)
            }
            _ => false,
        }
    }

    /// Counts the comparisons of a text with these patterns. A text of another length costs
    /// nothing.
    fn spend_on_texts<'p>(&mut self, patterns: impl Iterator<Item = &'p TPattern>, value: &Value) -> Step {
        let Value::Text(text, _) = value else { return Ok(()) };
        let len = text.as_str().len();
        let compared = patterns.flat_map(TPattern::sides).filter(|p| matches!(&p.kind, TPatternKind::Text(t) if t.len() == len)).count();
        self.spend_bytes(compared * len)
    }

    /// Moves the fields that the pattern names into their locals.
    fn bind(&mut self, pat: &TPattern, value: &mut Value) {
        if let (TPatternKind::Variant { binds, .. }, Value::Enum { fields, .. }) = (&pat.kind, value) {
            for b in binds {
                let slot = self.slot(b.local);
                self.slots[slot] = std::mem::replace(&mut fields[b.field as usize], Value::Unit);
            }
        }
    }

    /// Clears the names of the pattern after its case. A plain value shares nothing.
    fn forget_later(&mut self, pat: &'a TPattern) {
        let TPatternKind::Variant { binds, .. } = &pat.kind else { return };
        if binds.iter().any(|b| self.p.is_owned(self.func().locals[b.local as usize].ty)) {
            self.tasks.push(Task::Forget(pat));
        }
    }

    fn forget(&mut self, pat: &TPattern) {
        let first = self.frame().tasks;
        // The first tasks of a call show a contract, see `enter` and `finish`.
        if matches!(self.tasks.get(first), Some(Task::Leave)) || matches!(self.tasks.get(first + 2), Some(Task::Start)) {
            return;
        }
        let TPatternKind::Variant { binds, .. } = &pat.kind else { return };
        for b in binds {
            let slot = self.slot(b.local);
            self.slots[slot] = Value::Unit;
        }
    }

    /// Goes on with the value of the arm that fits.
    fn select(&mut self, arms: &'a [TExprArm], ty: TyId, mut value: Value) -> Step {
        self.spend(1)?;
        self.spend_on_texts(arms.iter().map(|a| &a.pat), &value)?;
        let arm = arms.iter().find(|a| self.fits(&a.pat, ty, &value)).expect("the arms cover every case");
        self.bind(&arm.pat, &mut value);
        self.forget_later(&arm.pat);
        if !arm.frees.is_empty() {
            self.tasks.push(Task::Free(&arm.frees));
        }
        self.tasks.push(Task::Eval(arm.value));
        Ok(())
    }

    // ------------------------------------------------------------ places

    /// Pushes the indexes of a place, each checked before the next one is evaluated, and then
    /// the ends of its part.
    fn eval_indexes(&mut self, place: &'a Place) {
        for (n, step) in place.steps.iter().enumerate().rev() {
            match step.kind {
                StepKind::Index(index) | StepKind::Key(index) => {
                    self.tasks.push(Task::CheckStep(place, n as u32));
                    self.tasks.push(Task::Eval(index));
                }
                StepKind::Part(from, to) => {
                    self.tasks.push(Task::CheckStep(place, n as u32));
                    self.eval_all([from, to].into_iter());
                }
                StepKind::Field(_) => {}
            }
        }
    }

    /// The values of `eval_indexes` for this place, which are the last values. Each use of them
    /// with `part` copies the shared maps on the way, so they cost their steps here.
    fn pop_indexes(&mut self, place: &Place) -> Result<Vec<usize>, Box<Outcome>> {
        let count: usize = place.steps.iter().map(|s| s.kind.values()).sum();
        let indexes: Vec<usize> = self.pop_many(count).iter().map(position).collect();
        if place.steps.iter().any(|s| matches!(s.kind, StepKind::Key(_))) {
            let (mut value, mut rest) = (&self.slots[self.slot(place.local)], indexes.iter());
            let (mut is_shared, mut cost) = (false, 0);
            for step in &place.steps {
                value = match step.kind {
                    StepKind::Field(f) => &value.parts()[f as usize],
                    StepKind::Part(..) => break,
                    StepKind::Index(_) | StepKind::Key(_) => {
                        if let Value::Map(map, _) = value {
                            // A copy of the outer map shares the maps inside it.
                            is_shared |= Arc::strong_count(map) > 1;
                            cost += if is_shared { cost_of_entries(map) } else { 0 };
                        }
                        &value.parts()[*rest.next().expect("one for each index step")]
                    }
                }
            }
            self.spend(cost)?;
        }
        Ok(indexes)
    }

    // ------------------------------------------------------------ calls

    /// Puts the values of the `edit` arguments among the last values, one for each argument.
    /// They leave the caller only now, so every other argument could still read them.
    fn lend(&mut self, args: &'a [ExprId], params: &[Local]) -> Step {
        if args.iter().all(|a| !matches!(self.expr(*a).kind, TExprKind::Edit { .. })) {
            return Ok(());
        }
        let caller = self.frame().slots;
        let mut values = vec![];
        for (i, a) in args.iter().enumerate().rev() {
            let TExprKind::Edit { place, .. } = &self.expr(*a).kind else {
                values.push(self.pop());
                continue;
            };
            let indexes = self.pop_indexes(place)?;
            let value = std::mem::replace(part(&mut self.slots[caller + place.local as usize], place, &indexes), Value::Unit);
            debug_assert!(!matches!(value, Value::Unit), "`{}` has no value to edit", self.text(place.span));
            let (value, run) = if params[i].hold == Hold::EditRun { self.lend_run(value, *a, place, &indexes)? } else { (value, None) };
            values.push(value);
            self.loans.push(Loan { slot: self.slots.len() + i, slots: caller, place, indexes, run });
        }
        self.values.extend(values.into_iter().rev());
        Ok(())
    }

    /// The list or array at a place as the value of a run.
    fn lend_run(&mut self, value: Value, edit: ExprId, place: &Place, indexes: &[usize]) -> Result<(Value, Option<LentRun>), Box<Outcome>> {
        let (mut items, made, is_array) = match value {
            Value::List(items, made) => (items, made, false),
            Value::Array(all) => (Items::new(all), self.origin(self.expr(edit).span), true),
            other => unreachable!("the checker allows only elements here: {other:?}"),
        };
        // Here and not at the first change, so an edited part costs the same if it is empty.
        if items.is_shared() {
            self.spend(items.as_slice().len() as u64 / COPY_PER_STEP)?;
            items.change_elements();
        }
        let before = match (place.steps.last().map(|s| &s.kind), indexes) {
            (Some(StepKind::Part(..)), [.., from, to]) => Some(items.narrow(*from, *to)),
            _ => None,
        };
        Ok((Value::List(items, made), Some(LentRun { is_array, before })))
    }

    /// Gives the values of the `edit` parameters back. The slots of the call still exist.
    fn give_back(&mut self, frame: Frame) {
        for loan in self.loans.split_off(frame.loans) {
            let value = std::mem::replace(&mut self.slots[loan.slot], Value::Unit);
            debug_assert!(!matches!(value, Value::Unit), "`{}` comes back without a value", self.text(loan.place.span));
            let value = match (value, loan.run) {
                (Value::List(mut items, made), Some(run)) => {
                    if let Some(before) = run.before {
                        items.widen(before);
                    }
                    if run.is_array { Value::Array(items.into_all()) } else { Value::List(items, made) }
                }
                (value, _) => value,
            };
            *part(&mut self.slots[loan.slots + loan.place.local as usize], loan.place, &loan.indexes) = value;
        }
    }

    /// Keeps the arguments of a call, which are the values from `first` on. Copies them: a
    /// clone would share its bytes, and then a later `append` of the program costs more steps.
    fn see(&mut self, func: u32, first: usize) {
        let (p, args) = (self.p, &self.values[first..]);
        let Some(seen) = &mut self.seen else { return };
        if !p.funcs[func as usize].params.iter().any(|l| p.is_owned(l.ty)) {
            return;
        }
        // One that is too large counts too. To measure it can take long, and it comes again in
        // each round of a loop.
        let count = seen.counts.entry(func).or_default();
        if *count == MOST_SEEN {
            return;
        }
        *count += 1;
        let size = args.iter().map(|v| v.full_size() + v.text_bytes() as u64).sum::<u64>();
        if size <= LARGEST_SEEN.min(seen.left) {
            seen.left -= size;
            seen.calls.push((func, args.iter().map(Value::as_input).collect()));
        }
    }

    /// Starts a call whose arguments are the last values.
    fn enter(&mut self, func: u32, call: Option<ExprId>) -> Step {
        let f = &self.p.funcs[func as usize];
        if let Some(entered) = &mut self.entered {
            entered.add(func);
        }
        if f.is_stub {
            // `entered` says it, so nobody uses this run.
            return Err(Box::new(Outcome::NotFinished));
        }
        self.spend(f.locals.len() as u64 / COPY_PER_STEP)?;
        let loans = self.loans.len();
        if let Some(TExprKind::Call { args, .. }) = call.map(|e| &self.expr(e).kind) {
            self.lend(args, &f.params)?;
        }
        let first = self.values.len() - f.params.len();
        if self.seen.is_some() {
            self.see(func, first);
        }
        let slots = self.slots.len();
        self.slots.extend(self.values.drain(first..));
        self.slots.resize(slots + f.locals.len() + 1, Value::Unit);
        self.frames.push(Frame { func, call, slots, tasks: self.tasks.len(), values: first, loans });
        self.tasks.push(Task::End);
        self.tasks.push(Task::Block(&f.body));
        if !f.requires.is_empty() || !f.olds.is_empty() {
            self.tasks.push(Task::Start);
        }
        for (i, c) in f.requires.iter().enumerate().rev() {
            self.tasks.push(Task::Require(i as u32));
            self.tasks.push(Task::Eval(c.expr));
        }
        Ok(())
    }

    fn require(&mut self, i: u32) -> Step {
        if self.pop_bool() {
            return Ok(());
        }
        let Some(call) = self.frame().call else { return Err(Box::new(Outcome::Skipped)) };
        let expr = self.func().requires[i as usize].expr;
        // The values are the parameters of the called function, so read them
        // before its frame goes. The bug itself is in the caller.
        let (values, origin) = self.contract_values(expr);
        let message = format!("contract broken: {}", self.text(self.expr(expr).span));
        self.frames.pop();
        let mut end = self.bug("R012", message, self.expr(call).span, values, origin);
        if let Outcome::Bug(report) = &mut *end {
            report.blame = Some("caller".to_string());
        }
        Err(end)
    }

    /// R015: the system keeps only 8 bits of an exit code, so 256 would mean success. Checked
    /// for each call of `main`, also one in an example.
    fn check_exit_code(&self, e: ExprId, value: &Value) -> Step {
        match value {
            Value::Int(code, _) if !(0..=MAX_EXIT_CODE).contains(code) => {
                let (values, origin) = self.operands(&[(e, value.clone())]);
                Err(self.bug("R015", format!("the exit code {code} is not from 0 to {MAX_EXIT_CODE}"), self.expr(e).span, values, origin))
            }
            _ => Ok(()),
        }
    }

    /// The body returned normally: check `ensures`, then leave.
    fn finish(&mut self, value: Value) -> Step {
        let frame = self.frame();
        self.tasks.truncate(frame.tasks);
        self.values.truncate(frame.values);
        let slot = self.result_slot();
        self.slots[slot] = value;
        self.tasks.push(Task::Leave);
        for (i, c) in self.func().ensures.iter().enumerate().rev() {
            self.tasks.push(Task::Ensure(i as u32));
            self.tasks.push(Task::Eval(c.expr));
        }
        Ok(())
    }

    fn leave(&mut self) -> Step {
        let slot = self.result_slot();
        let value = std::mem::replace(&mut self.slots[slot], Value::Unit);
        self.give_back(self.frame());
        self.slots.truncate(self.frame().slots);
        self.frames.pop();
        if self.frames.is_empty() {
            return Err(Box::new(Outcome::Done(value)));
        }
        self.values.push(value);
        Ok(())
    }

    /// An error leaves the running call, and each caller that wrote `?`.
    fn fail(&mut self, ty: TyId, value: Value) -> Step {
        loop {
            let frame = self.frame();
            self.tasks.truncate(frame.tasks);
            self.values.truncate(frame.values);
            // The caller keeps the changes made before the error, and a `catch` sees them.
            self.give_back(frame);
            self.slots.truncate(frame.slots);
            self.frames.pop();
            if self.frames.is_empty() {
                return Err(Box::new(Outcome::Failed(ty, value)));
            }
            match self.tasks.pop() {
                Some(Task::Try) => {}
                Some(Task::Catch(e)) => {
                    let TExprKind::Catch { arms, .. } = &self.expr(e).kind else { unreachable!("only a `catch`") };
                    return self.select(arms, ty, value);
                }
                // Only an example can call without `?` and `catch`, and it ends then.
                _ => return Err(Box::new(Outcome::Failed(ty, value))),
            }
        }
    }

    // ------------------------------------------------------------ examples

    /// The operator and the sides of an example such as `f(1) == 2`.
    fn comparison(&self, example: &Example) -> Option<(BinOp, ExprId, ExprId)> {
        match self.expr(example.expr).kind {
            TExprKind::Binary { op, lhs, rhs, .. } if example.fails.is_none() && self.expr(example.expr).ty == BOOL && !matches!(op, BinOp::And | BinOp::Or) => {
                Some((op, lhs, rhs))
            }
            _ => None,
        }
    }

    /// The example ended without an error.
    fn judge(&mut self, example: &Example) -> Step {
        let e = example.expr;
        let found = match self.comparison(example) {
            Some((op, lhs, rhs)) => {
                let right = self.pop();
                let left = self.pop();
                self.binary(e, op, (lhs, left.clone()), (rhs, right.clone()))?;
                vec![(lhs, left), (rhs, right)]
            }
            None => vec![(e, self.values.last().expect("the value of the example").clone())],
        };
        let result = self.pop();
        // Without a result it holds, because all contracts did. Only a `main` with an output
        // can stand without a comparison and have a number, which is its exit code.
        let is_right = matches!(result, Value::Bool(true, _) | Value::Unit | Value::Int(0, _));
        let mut lines = example.output.as_ref().map_or(vec![], |o| differences(o, self.out, &self.errors));
        if example.fails.is_none() && is_right && lines.is_empty() {
            return Err(Box::new(Outcome::Done(Value::Unit)));
        }
        // With an output, a right exit code is no part of the problem.
        let is_shown = self.expr(e).ty != UNIT && !(is_right && example.output.is_some());
        let (mut values, origin) = if is_shown { self.operands(&found) } else { (vec![], None) };
        if example.fails.is_some() {
            values.push(("error".to_string(), "none".to_string()));
        }
        lines.extend(example.output.as_ref().and_then(|o| first_error(o, &self.errors)));
        let mut end = self.broken_example(example, values, origin);
        if let Outcome::Bug(report) = &mut *end {
            report.output = lines;
        }
        Err(end)
    }

    /// The end of an example that has no steps left: R014 if its output is wrong already.
    fn stopped(&mut self, example: &Example, steps: u64) -> Outcome {
        let Some(output) = &example.output else { return Outcome::NotFinished };
        let mut lines = wrong_starts(output, self.out, &self.errors);
        if lines.is_empty() {
            return Outcome::NotFinished;
        }
        lines.extend(first_error(output, &self.errors));
        // The report is about the example and not about the call where the run stopped.
        self.frames.truncate(1);
        let mut end = *self.broken_example(example, vec![], None);
        if let Outcome::Bug(report) = &mut end {
            report.message.push_str(&format!(", and it did not finish in {steps} steps"));
            report.output = lines;
        }
        end
    }

    fn broken_example(&self, example: &Example, values: Vec<(String, String)>, origin: Option<Origin>) -> Box<Outcome> {
        let message = format!("example broken: {}", example_text(self.p, example));
        self.bug("R014", message, self.expr(example.expr).span, values, origin)
    }

    // ------------------------------------------------------------ expressions

    fn eval(&mut self, id: ExprId) -> Step {
        let e = self.expr(id);
        match &e.kind {
            TExprKind::Int(n) => self.values.push(Value::Int(*n, self.origin(e.span))),
            TExprKind::Float(f) => self.values.push(Value::Float(*f, self.origin(e.span))),
            TExprKind::Bool(b) => self.values.push(Value::Bool(*b, self.origin(e.span))),
            TExprKind::Text(text) => {
                self.spend_bytes(text.len())?;
                self.values.push(Value::Text(Chars::new(text.clone()), self.origin(e.span)));
            }
            TExprKind::Take(x) => {
                let mut fields = vec![];
                let mut x = *x;
                while let TExprKind::Field { base, field } = self.expr(x).kind {
                    fields.insert(0, field);
                    x = base;
                }
                let TExprKind::Local(l) = self.expr(x).kind else { unreachable!("only a variable or a field of one can be taken") };
                let value = self.take(l, &fields);
                self.values.push(value);
            }
            TExprKind::Edit { place, init: None } => self.eval_indexes(place),
            TExprKind::Edit { place, init: Some(value) } => {
                self.tasks.push(Task::Store(place.local));
                self.tasks.push(Task::Eval(*value));
            }
            TExprKind::Local(l) => match self.slots[self.slot(*l)] {
                // `load` for a number: it costs no step.
                Value::Int(n, made) => self.values.push(Value::Int(n, made)),
                Value::Bool(b, made) => self.values.push(Value::Bool(b, made)),
                _ => return self.load(id),
            },
            TExprKind::Result | TExprKind::Old(_) => return self.load(id),
            TExprKind::Field { .. } | TExprKind::Index { .. } | TExprKind::Key { .. } => {
                self.tasks.push(Task::Load(id));
                self.eval_path(id);
            }
            // Long lists cost more than the one step of `Apply` or `Enter`, or a
            // loop around a table of 1,000 numbers would hardly count.
            TExprKind::Array(items) | TExprKind::List(items) | TExprKind::Map(items) => {
                self.spend(items.len() as u64 / COPY_PER_STEP)?;
                self.tasks.push(Task::Apply(id));
                self.eval_all(items.iter().copied());
            }
            TExprKind::Part { base, from, to } => {
                self.tasks.push(Task::Apply(id));
                if self.is_array(*base) {
                    self.eval_all([*from, *to].into_iter());
                    self.eval_path(*base);
                } else {
                    self.eval_all([*base, *from, *to].into_iter());
                }
            }
            TExprKind::Struct { fields, .. } | TExprKind::Variant { fields, .. } => {
                self.spend(fields.len() as u64 / COPY_PER_STEP)?;
                self.tasks.push(Task::Apply(id));
                self.eval_all(fields.iter().map(|f| f.value));
            }
            TExprKind::ListRepeat { elem, count } => {
                self.tasks.push(Task::Apply(id));
                self.eval_all([*elem, *count].into_iter());
            }
            TExprKind::Limit { value, .. } if self.is_simple(*value) => {
                self.eval(*value)?;
                return self.apply(id);
            }
            TExprKind::Repeat { elem: operand, .. } | TExprKind::Unary { operand, .. } | TExprKind::Limit { value: operand, .. } => {
                self.tasks.push(Task::Apply(id));
                self.tasks.push(Task::Eval(*operand));
            }
            TExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, .. } => {
                self.tasks.push(Task::Logic(id));
                self.tasks.push(Task::Eval(*lhs));
            }
            // Most operations of a loop have two of these. To leave out the tasks for them, and
            // `load` for a number, makes all runs of `vet check` a fifth shorter. The order and
            // the steps are the same.
            TExprKind::Binary { lhs, rhs, .. } if self.is_simple(*lhs) && self.is_simple(*rhs) => {
                self.eval(*lhs)?;
                self.eval(*rhs)?;
                return self.apply(id);
            }
            TExprKind::Binary { lhs, rhs, .. } => {
                self.tasks.push(Task::Apply(id));
                self.eval_all([*lhs, *rhs].into_iter());
            }
            TExprKind::Call { args, .. } => {
                self.spend(args.len() as u64 / COPY_PER_STEP)?;
                self.tasks.push(Task::Enter(id));
                self.eval_all(args.iter().copied());
            }
            TExprKind::Builtin { func, args } => match (func, &self.expr(args[0]).kind) {
                (Builtin::Print(to), TExprKind::Text(text)) => {
                    self.spend(1 + text.len() as u64 / COPY_PER_STEP)?;
                    self.print(*to, text);
                    self.values.push(Value::Unit);
                }
                // The length is in the type, so the array is not copied.
                (Builtin::Len, _) if matches!(self.p.types[self.expr(args[0]).ty as usize], Ty::Array { .. }) && self.path(args[0]).0 => {
                    self.tasks.push(Task::Len(id));
                    self.eval_path(args[0]);
                }
                _ => {
                    self.tasks.push(Task::Apply(id));
                    self.eval_all(args.iter().copied());
                }
            },
            TExprKind::Try { call, .. } => {
                self.tasks.push(Task::Try);
                self.tasks.push(Task::Eval(*call));
            }
            TExprKind::Catch { call, .. } => {
                self.tasks.push(Task::Catch(id));
                self.tasks.push(Task::Eval(*call));
            }
            TExprKind::Match { scrutinee, .. } => {
                self.tasks.push(Task::Select(id));
                self.tasks.push(Task::Eval(*scrutinee));
            }
            TExprKind::Fail(stmt) => self.exec(*stmt),
            TExprKind::Hole(_) => unreachable!("a checked program has no holes"),
        }
        Ok(())
    }

    /// `eval` pushes no task for it.
    fn is_simple(&self, id: ExprId) -> bool {
        matches!(self.expr(id).kind, TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Bool(_) | TExprKind::Local(_))
    }

    fn print(&mut self, to: PrintTo, text: &str) {
        let out = if to == PrintTo::Error { &mut self.errors } else { &mut *self.out };
        out.push_str(text);
        if to != PrintTo::Part {
            out.push('\n');
        }
    }

    /// The operands are known: does the operation.
    fn apply(&mut self, id: ExprId) -> Step {
        self.spend(1)?;
        let e = self.expr(id);
        let origin = self.origin(e.span);
        let value = match &e.kind {
            TExprKind::Array(items) => Value::Array(self.pop_many(items.len())),
            TExprKind::List(items) => Value::List(Items::new(self.pop_many(items.len())), origin),
            TExprKind::Map(entries) => {
                let entries = self.pop_many(entries.len());
                for key in entries.iter().step_by(2) {
                    self.spend(cost_of_key(key))?;
                }
                Value::Map(Arc::new(Entries::new(entries)), origin)
            }
            TExprKind::Repeat { len, .. } => {
                let elem = self.pop();
                self.spend(elem.size() * *len as u64 / COPY_PER_STEP)?;
                Value::Array(vec![elem; *len as usize])
            }
            TExprKind::ListRepeat { count, .. } => {
                let given = self.pop();
                let Value::Int(n, _) = given else { unreachable!("a length is an Int") };
                let elem = self.pop();
                if n < 0 {
                    let (values, made) = self.operands(&[(*count, given)]);
                    return Err(self.bug("R009", format!("a list cannot have the length {n}"), e.span, values, made));
                }
                self.spend(elem.size().saturating_mul(n as u64) / COPY_PER_STEP)?;
                Value::List(Items::new(vec![elem; n as usize]), origin)
            }
            TExprKind::Struct { fields, .. } => Value::Struct(self.pop_fields(fields)),
            TExprKind::Variant { variant, fields, .. } => Value::Enum { variant: *variant, fields: self.pop_fields(fields) },
            TExprKind::Unary { op, operand } => match (op, self.pop()) {
                (UnOp::Not, Value::Bool(b, _)) => Value::Bool(!b, origin),
                (UnOp::Neg, Value::Float(f, _)) => Value::Float(-f, origin),
                (UnOp::Neg, Value::Int(n, o)) => match n.checked_neg() {
                    Some(r) => Value::Int(r, origin),
                    None => return Err(self.overflow(id, &[(*operand, Value::Int(n, o))])),
                },
                (_, other) => unreachable!("the checker allows no such operand: {other:?}"),
            },
            // The number keeps its origin: a report shows where it was made, not where it got its
            // type.
            TExprKind::Limit { value, of, is_argument } => {
                let given = self.pop();
                let Value::Int(n, _) = given else { unreachable!("only an Int can have a limit") };
                if !self.p.limit(*of).expect("only a limited type has a check").holds(n) {
                    return Err(self.outside_limit(id, (*value, given), *of, *is_argument));
                }
                given
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let b = self.pop();
                let a = self.pop();
                return self.binary(id, *op, (*lhs, a), (*rhs, b));
            }
            TExprKind::Part { base, from, to } => {
                let [end, start] = [self.pop(), self.pop()];
                let ends = [(*from, start), (*to, end)];
                if self.is_array(*base) {
                    self.part_of_array(id, *base, ends)?
                } else {
                    match self.pop() {
                        Value::Text(text, made) => self.part_of_text(id, *base, &text, made, ends)?,
                        Value::List(items, made) => {
                            let (from, to) = self.range(e.span, self.expr(*base).span, ("a list", items.as_slice().len(), Some(made)), &ends)?;
                            Value::List(items.part(from, to), made)
                        }
                        other => unreachable!("the checker allows no part of this: {other:?}"),
                    }
                }
            }
            TExprKind::Builtin { func: func @ (Builtin::Push | Builtin::Pop | Builtin::Insert | Builtin::Remove), args } if self.p.list_elem(self.expr(args[0]).ty).is_some() => {
                self.change_list(id, *func, args)?
            }
            TExprKind::Builtin { func: func @ (Builtin::MapInsert | Builtin::MapRemove), args } => self.change_map(id, *func, args)?,
            TExprKind::Builtin { func: func @ (Builtin::Get | Builtin::Has), .. } => {
                self.spend_on_key()?;
                let key = self.pop();
                let Value::Map(map, _) = self.pop() else { unreachable!("the first argument is a map") };
                let found = map.get(&key);
                if *func == Builtin::Has {
                    Value::Bool(found.is_some(), origin)
                } else {
                    self.spend(found.map_or(0, Value::size) / COPY_PER_STEP)?;
                    option(found.cloned())
                }
            }
            TExprKind::Builtin { func: Builtin::Swap, args } => {
                self.swap(id, args)?;
                Value::Unit
            }
            TExprKind::Builtin { func: Builtin::WaitByte, args } => self.wait_byte(id, args[0])?,
            TExprKind::Builtin { func, args } => match (func, self.pop()) {
                (Builtin::ByteAt, index) => {
                    let Value::Text(text, _) = self.pop() else { unreachable!("the first argument is a text") };
                    self.byte_at(id, args, &text, index)?
                }
                (Builtin::Append, Value::Text(more, _)) => {
                    self.append(args[0], more.as_str(), origin)?;
                    Value::Unit
                }
                (Builtin::Push, Value::Int(n, made)) => {
                    let Some(c) = u32::try_from(n).ok().and_then(char::from_u32) else {
                        let (values, made) = self.operands(&[(args[1], Value::Int(n, made))]);
                        return Err(self.bug("R010", format!("{n} is not the number of a character"), e.span, values, made));
                    };
                    self.append(args[0], c.encode_utf8(&mut [0; 4]), origin)?;
                    Value::Unit
                }
                (Builtin::Print(to), value) => {
                    match value {
                        // Costs the same as a literal.
                        Value::Text(t, _) => {
                            self.spend(t.as_str().len() as u64 / COPY_PER_STEP)?;
                            self.print(*to, t.as_str());
                        }
                        other => self.print(*to, &number_text(&other)),
                    }
                    Value::Unit
                }
                (Builtin::Copy, value) => {
                    self.spend_bytes(value.text_bytes())?;
                    self.spend(value.full_size() / COPY_PER_STEP)?;
                    value.copied()
                }
                (Builtin::ToText, value) => Value::Text(Chars::new(number_text(&value)), origin),
                (Builtin::Len, Value::Text(t, _)) => Value::Int(t.as_str().len() as i64, origin),
                (Builtin::Len, Value::List(items, _)) => Value::Int(items.as_slice().len() as i64, origin),
                (Builtin::Len, Value::Map(map, _)) => Value::Int(map.len() as i64, origin),
                (Builtin::Len, _) => {
                    self.push_len(id, args[0]);
                    return Ok(());
                }
                // The number keeps its origin, as for `Limit`.
                (Builtin::From, Value::Int(n, made)) => option(self.p.asked_limit(e.ty).holds(n).then_some(Value::Int(n, made))),
                (Builtin::Sqrt, Value::Float(f, _)) => Value::Float(f.sqrt(), origin),
                (Builtin::ToFloat, Value::Int(n, _)) => Value::Float(n as f64, origin),
                (Builtin::ToInt, Value::Float(f, o)) => {
                    // 2^63 is a Float and the highest Int is not, so the upper
                    // limit is `<` and the lower one is `>=`. A nan fails both.
                    const LIMIT: f64 = 9223372036854775808.0;
                    let cut = f.trunc();
                    if !(-LIMIT..LIMIT).contains(&cut) {
                        let (values, made) = self.operands(&[(args[0], Value::Float(f, o))]);
                        return Err(self.bug("R004", format!("{} does not fit in an Int", float_text(f)), e.span, values, made));
                    }
                    Value::Int(cut as i64, origin)
                }
                (_, other) => unreachable!("the checker allows no such argument: {other:?}"),
            },
            other => unreachable!("not an operation: {other:?}"),
        };
        self.values.push(value);
        Ok(())
    }

    /// `base[from..to]`. The range is checked first, then both cuts. The part looks into
    /// `text` and keeps its origin.
    fn part_of_text(&self, id: ExprId, base: ExprId, text: &Chars, made: Origin, ends: [(ExprId, Value); 2]) -> Result<Value, Box<Outcome>> {
        let all = text.as_str();
        let (from, to) = self.range(self.expr(id).span, self.expr(base).span, ("a text", all.len(), None), &ends)?;
        for (n, end) in [from, to].into_iter().zip(ends) {
            if !all.is_char_boundary(n) {
                let (values, origin) = (self.operands(std::slice::from_ref(&end)).0, end.1.origin());
                return Err(self.bug("R007", format!("byte {n} is inside a character, so the text cannot be cut there"), self.expr(id).span, values, origin));
            }
        }
        Ok(Value::Text(text.part(from, to), made))
    }

    /// The ends of the part at `at` of the value at `base`, or R003. `of` has what this value is
    /// and its length, and for a list the place that gave it this length.
    fn range(&self, at: Span, base: Span, of: (&str, usize, Option<Origin>), ends: &[(ExprId, Value); 2]) -> Result<(usize, usize), Box<Outcome>> {
        let (what, len, list) = of;
        let [(from, start), (to, end)] = [&ends[0], &ends[1]].map(|(_, v)| match v {
            Value::Int(n, made) => (*n, *made),
            other => unreachable!("an end is an Int: {other:?}"),
        });
        if from >= 0 && from <= to && to <= len as i64 {
            return Ok((from as usize, to as usize));
        }
        let (mut values, _) = self.operands(ends);
        self.add_length(&mut values, base, len);
        // The end that is too large, or the start that is wrong or behind the end. As for
        // an index, a literal end shows itself, and the question is why the list is so short.
        let wrong = if to > len as i64 { list.filter(|_| self.is_literal(ends[1].0)).unwrap_or(end) } else { start };
        Err(self.bug("R003", format!("part {from}..{to} is outside {what} of length {len}"), at, values, Some(wrong)))
    }

    fn is_array(&self, id: ExprId) -> bool {
        matches!(self.p.types[self.expr(id).ty as usize], Ty::Array { .. })
    }

    /// A part of an array is a list with copies of its elements, because an array does not
    /// share them. Native code only looks at the array. Both do the same: rule O8 lets nobody
    /// change it while the part is in use. The indexes of the path to the array are on the
    /// value stack, so only the elements of the part are copied.
    fn part_of_array(&mut self, id: ExprId, base: ExprId, ends: [(ExprId, Value); 2]) -> Result<Value, Box<Outcome>> {
        let (in_slot, indexes) = self.path(base);
        let all = self.find(base, 0).parts();
        let (from, to) = self.range(self.expr(id).span, self.expr(base).span, ("an array", all.len(), None), &ends)?;
        let found = &all[from..to];
        // As in `load`: the check comes before the copy.
        let cost = found.iter().map(Value::size).sum::<u64>() / COPY_PER_STEP;
        let Some(left) = self.steps.checked_sub(cost) else { return Err(Box::new(Outcome::NotFinished)) };
        let part = Value::List(Items::new(found.to_vec()), self.origin(self.expr(id).span));
        self.steps = left;
        let first = self.values.len() - indexes;
        self.values.truncate(if in_slot { first } else { first - 1 });
        Ok(part)
    }

    fn byte_at(&self, id: ExprId, args: &[ExprId], text: &Chars, index: Value) -> Result<Value, Box<Outcome>> {
        let Value::Int(i, made) = index else { unreachable!("an index is an Int: {index:?}") };
        let all = text.as_str().as_bytes();
        if let Some(byte) = usize::try_from(i).ok().and_then(|i| all.get(i)) {
            return Ok(Value::Int(*byte as i64, self.origin(self.expr(id).span)));
        }
        let (mut values, _) = self.operands(&[(args[1], index)]);
        self.add_length(&mut values, self.expr(args[0]).span, all.len());
        Err(self.bug("R003", format!("index {i} is outside a text of length {}", all.len()), self.expr(id).span, values, Some(made)))
    }

    /// The line for the length of the text or list at `of`, which an index or a part missed.
    fn add_length(&self, values: &mut Vec<(String, String)>, of: Span, len: usize) {
        let name = format!("len({})", self.text(of));
        // In `t[0..len(t)]` an end can have the same name.
        if values.iter().all(|(n, _)| *n != name) {
            values.push((name, len.to_string()));
        }
    }

    /// `append` and `push`: the indexes of the place that the first argument edits are the last values.
    fn append(&mut self, edit: ExprId, more: &str, origin: Origin) -> Step {
        let TExprKind::Edit { place, .. } = &self.expr(edit).kind else { unreachable!("the first argument is an `edit`") };
        let indexes = self.pop_indexes(place)?;
        let slot = self.slot(place.local);
        let Value::Text(text, _) = part(&mut self.slots[slot], place, &indexes) else { unreachable!("the checker allows only a text here") };
        // After a `match` that looked at the text, its names still share the bytes.
        let copied = if text.is_shared() { text.as_str().len() } else { 0 };
        self.spend_bytes(more.len() + copied)?;
        let Value::Text(text, made) = part(&mut self.slots[slot], place, &indexes) else { unreachable!("it was a text") };
        text.append(more);
        if !more.is_empty() {
            *made = origin;
        }
        Ok(())
    }

    /// `push`, `pop`, `insert` and `remove` of a list. The last values are the indexes of the
    /// place that the first argument edits, and then the other arguments.
    fn change_list(&mut self, id: ExprId, func: Builtin, args: &[ExprId]) -> Result<Value, Box<Outcome>> {
        let TExprKind::Edit { place, .. } = &self.expr(args[0]).kind else { unreachable!("the first argument is an `edit`") };
        let mut given = self.pop_many(args.len() - 1);
        let indexes = self.pop_indexes(place)?;
        let slot = self.slot(place.local);
        let Value::List(items, made) = part(&mut self.slots[slot], place, &indexes) else { unreachable!("the checker allows only a list here") };
        let (len, made, is_shared) = (items.as_slice().len(), *made, items.is_shared());
        // `insert` can also put a value behind the last one.
        let end = if func == Builtin::Insert { len + 1 } else { len };
        let mut at = len;
        if matches!(func, Builtin::Insert | Builtin::Remove) {
            let Value::Int(i, chosen) = given[0] else { unreachable!("an index is an Int") };
            if !(0..end as i64).contains(&i) {
                let (mut values, _) = self.operands(&[(args[1], given[0].clone())]);
                self.add_length(&mut values, place.span, len);
                let message = match func {
                    Builtin::Insert => format!("place {i} is outside the places 0 to {len} for `insert`"),
                    _ => format!("index {i} is outside a list of length {len}"),
                };
                let origin = if self.is_literal(args[1]) { made } else { chosen };
                return Err(self.bug("R003", message, self.expr(id).span, values, Some(origin)));
            }
            at = i as usize;
        }
        self.spend((len - at + if is_shared { len } else { 0 }) as u64 / COPY_PER_STEP)?;
        let origin = self.origin(self.expr(id).span);
        let Value::List(items, made) = part(&mut self.slots[slot], place, &indexes) else { unreachable!("it was a list") };
        let all = items.change();
        let result = match func {
            Builtin::Push | Builtin::Insert => {
                all.insert(at, given.pop().expect("the new element"));
                Value::Unit
            }
            Builtin::Remove => all.remove(at),
            _ => match all.pop() {
                None => return Ok(option(None)),
                value => option(value),
            },
        };
        *made = origin;
        Ok(result)
    }

    /// `insert` and `remove` of a map. The last values are as for `change_list`.
    fn change_map(&mut self, id: ExprId, func: Builtin, args: &[ExprId]) -> Result<Value, Box<Outcome>> {
        let TExprKind::Edit { place, .. } = &self.expr(args[0]).kind else { unreachable!("the first argument is an `edit`") };
        let mut given = self.pop_many(args.len() - 1).into_iter();
        let key = given.next().expect("the key is the second argument");
        self.spend(cost_of_key(&key))?;
        let indexes = self.pop_indexes(place)?;
        let (slot, origin) = (self.slot(place.local), self.origin(self.expr(id).span));
        let Value::Map(map, _) = part(&mut self.slots[slot], place, &indexes) else { unreachable!("the checker allows only a map here") };
        let copied = if Arc::strong_count(map) > 1 { cost_of_entries(map) } else { 0 };
        self.spend(copied)?;
        let Value::Map(map, made) = part(&mut self.slots[slot], place, &indexes) else { unreachable!("it was a map") };
        let (is_changed, result) = match func {
            Builtin::MapInsert => (Arc::make_mut(map).insert(key, given.next().expect("the value is the third argument")), Value::Unit),
            _ => {
                let value = Arc::make_mut(map).remove(&key);
                (value.is_some(), option(value))
            }
        };
        if is_changed {
            *made = origin;
        }
        Ok(result)
    }

    /// `wait_byte`. The last values are as for `change_list`.
    fn wait_byte(&mut self, id: ExprId, edit: ExprId) -> Result<Value, Box<Outcome>> {
        let TExprKind::Edit { place, .. } = &self.expr(edit).kind else { unreachable!("the argument is an `edit`") };
        let (indexes, slot, at) = (self.pop_indexes(place)?, self.slot(place.local), self.expr(id).span);
        let origin = self.origin(at);
        let Value::Int(left, made) = part(&mut self.slots[slot], place, &indexes) else { unreachable!("the checker allows only an Int here") };
        if *left < 0 {
            let (values, made) = (vec![(source_text(self.p, place.span), left.to_string())], *made);
            return Err(self.bug("R017", format!("`wait_byte` cannot wait {} milliseconds", values[0].1), at, values, Some(made)));
        }
        let (byte, rest) = self.keys.wait(*left);
        (*left, *made) = (rest, origin);
        Ok(option(byte.map(|byte| Value::Int(i64::from(byte), origin))))
    }

    /// `swap`. The last values are as for `change_list`.
    fn swap(&mut self, id: ExprId, args: &[ExprId]) -> Step {
        let TExprKind::Edit { place, .. } = &self.expr(args[0]).kind else { unreachable!("the first argument is an `edit`") };
        let given = self.pop_many(2);
        let indexes = self.pop_indexes(place)?;
        let slot = self.slot(place.local);
        let target = part(&mut self.slots[slot], place, &indexes);
        let (all, list, copied) = (target.parts().len(), target.origin(), if let Value::List(items, _) = target { items.is_shared() } else { false });
        let (first, len) = match (place.steps.last().map(|s| &s.kind), &indexes[..]) {
            (Some(StepKind::Part(..)), [.., from, to]) => (*from, to - from),
            _ => (0, all),
        };
        let mut at = [0; 2];
        for (n, index) in given.iter().enumerate() {
            let Value::Int(i, chosen) = *index else { unreachable!("an index is an Int") };
            if !(0..len as i64).contains(&i) {
                let (mut values, _) = self.operands(&[(args[1], given[0].clone()), (args[2], given[1].clone())]);
                self.add_length(&mut values, place.span, len);
                // As native code, which looks only at the type.
                let is_array = matches!(self.p.types[self.p.place_ty(&self.func().locals, place) as usize], Ty::Array { .. });
                let what = if is_array { "an array" } else { "a list" };
                let origin = list.filter(|_| self.is_literal(args[n + 1])).unwrap_or(chosen);
                return Err(self.bug("R003", format!("index {i} is outside {what} of length {len}"), self.expr(id).span, values, Some(origin)));
            }
            at[n] = first + i as usize;
        }
        if copied {
            self.spend(all as u64 / COPY_PER_STEP)?;
        }
        match part(&mut self.slots[slot], place, &indexes) {
            Value::Array(items) => items.swap(at[0], at[1]),
            Value::List(items, _) => items.change_elements().swap(at[0], at[1]),
            other => unreachable!("the checker allows only elements here: {other:?}"),
        }
        Ok(())
    }

    /// Field values as evaluated, put into the order of the declaration.
    fn pop_fields(&mut self, fields: &[FieldValue]) -> Vec<Value> {
        let given = self.pop_many(fields.len());
        let mut out = vec![Value::Unit; given.len()];
        for (f, v) in fields.iter().zip(given) {
            out[f.field as usize] = v;
        }
        out
    }

    fn binary(&mut self, id: ExprId, op: BinOp, a: (ExprId, Value), b: (ExprId, Value)) -> Step {
        let origin = self.origin(self.expr(id).span);
        let value = match (op, &a.1, &b.1) {
            (BinOp::Eq | BinOp::Ne, x, y) => {
                self.spend_bytes(x.text_bytes())?;
                self.spend(x.full_size() / COPY_PER_STEP)?;
                Value::Bool(x.same(y) == (op == BinOp::Eq), origin)
            }
            (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, Value::Int(x, _), Value::Int(y, _)) => Value::Bool(compare(op, x, y), origin),
            (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, Value::Float(x, _), Value::Float(y, _)) => Value::Bool(compare(op, x, y), origin),
            (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, Value::Text(x, _), Value::Text(y, _)) => {
                self.spend_bytes(x.as_str().len().min(y.as_str().len()))?;
                // Byte by byte, as `vet_less_text` in C.
                Value::Bool(compare(op, &x.as_str(), &y.as_str()), origin)
            }
            (_, Value::Float(x, _), Value::Float(y, _)) => {
                let r = match op {
                    BinOp::Add => x + y,
                    BinOp::Sub => x - y,
                    BinOp::Mul => x * y,
                    BinOp::Div => x / y,
                    _ => unreachable!("the checker allows no such operator on Floats"),
                };
                Value::Float(r, origin)
            }
            (_, Value::Int(x, _), Value::Int(y, made)) => {
                if matches!(op, BinOp::Div | BinOp::Rem) && *y == 0 {
                    // The divisor broke the rule, so its origin counts.
                    let made = *made;
                    let (values, _) = self.operands(&[a, b]);
                    let message = format!("division by zero: {}", self.text(self.expr(id).span));
                    return Err(self.bug("R002", message, self.expr(id).span, values, Some(made)));
                }
                let r = match op {
                    BinOp::Add => x.checked_add(*y),
                    BinOp::Sub => x.checked_sub(*y),
                    BinOp::Mul => x.checked_mul(*y),
                    BinOp::Div => x.checked_div(*y),
                    BinOp::Rem => x.checked_rem(*y),
                    _ => unreachable!("`&&` and `||` have their own tasks"),
                };
                match r {
                    Some(r) => Value::Int(r, origin),
                    None => return Err(self.overflow(id, &[a, b])),
                }
            }
            (_, x, _) => unreachable!("the checker allows no such operand: {x:?}"),
        };
        self.values.push(value);
        Ok(())
    }

    fn push_len(&mut self, len: ExprId, array: ExprId) {
        let Ty::Array { len: n, .. } = self.p.types[self.expr(array).ty as usize] else { unreachable!("only an array has `len`") };
        self.values.push(Value::Int(n as i64, self.origin(self.expr(len).span)));
    }

    // ------------------------------------------------------------ paths

    /// For a chain of fields and indexes: whether it starts at a variable, at `result` or at
    /// `old(..)`, and how many indexes it has.
    fn path(&self, mut id: ExprId) -> (bool, usize) {
        let mut indexes = 0;
        loop {
            match self.expr(id).kind {
                TExprKind::Field { base, .. } => id = base,
                TExprKind::Index { base, .. } | TExprKind::Key { base, .. } => {
                    indexes += 1;
                    id = base;
                }
                TExprKind::Local(_) | TExprKind::Result | TExprKind::Old(_) => return (true, indexes),
                _ => return (false, indexes),
            }
        }
    }

    /// Pushes the indexes of a path, each checked before the next one is
    /// evaluated. A path that starts at another expression, such as `f()[i]`,
    /// puts the value of that expression below them.
    fn eval_path(&mut self, mut id: ExprId) {
        loop {
            match self.expr(id).kind {
                TExprKind::Field { base, .. } => id = base,
                TExprKind::Index { base, index } | TExprKind::Key { base, key: index } => {
                    self.tasks.push(Task::CheckIndex(id));
                    self.tasks.push(Task::Eval(index));
                    id = base;
                }
                TExprKind::Local(_) | TExprKind::Result | TExprKind::Old(_) => return,
                _ => return self.tasks.push(Task::Eval(id)),
            }
        }
    }

    /// The value that a path names. Its indexes are on the value stack, below `above` others.
    fn find(&self, id: ExprId, above: usize) -> &Value {
        let first = self.values.len() - above - self.path(id).1;
        let result = self.result_slot();
        let base = self.frame().slots;
        let from = |root: &TExprKind| match root {
            TExprKind::Local(l) | TExprKind::Old(l) => &self.slots[base + *l as usize],
            TExprKind::Result => &self.slots[result],
            _ => &self.values[first - 1],
        };
        follow(self.p, id, &from, &mut self.values[first..].iter())
    }

    /// The value before step `n` of a place. The index of that step, or both ends of the part,
    /// are the last values, and the indexes of the steps before it are below.
    fn find_step(&self, place: &Place, n: usize) -> &Value {
        let steps = &place.steps[..n];
        let count: usize = place.steps[..=n].iter().map(|s| s.kind.values()).sum();
        let mut indexes = self.values[self.values.len() - count..].iter();
        steps.iter().fold(&self.slots[self.slot(place.local)], |value, step| match step.kind {
            StepKind::Field(f) => &value.parts()[f as usize],
            _ => &value.parts()[position(indexes.next().expect("one for each index step"))],
        })
    }

    /// Copies the value that a path names. The indexes are on the value stack.
    fn load(&mut self, id: ExprId) -> Step {
        let (in_slot, indexes) = self.path(id);
        let first = self.values.len() - indexes;
        let found = self.find(id, 0);
        debug_assert!(!matches!(found, Value::Unit), "`{}` has no value", self.text(self.expr(id).span));
        // Not `spend`, because `found` still borrows the machine. The check comes
        // before the copy, so a copy never costs more than the limit allows.
        let Some(left) = self.steps.checked_sub(found.size() / COPY_PER_STEP) else {
            return Err(Box::new(Outcome::NotFinished));
        };
        let value = found.clone();
        self.steps = left;
        self.values.truncate(if in_slot { first } else { first - 1 });
        self.values.push(value);
        Ok(())
    }

    /// The length of an array or a list of type `ty`, and where the list got it. `value`
    /// finds the list.
    fn length<'v>(&'v self, ty: TyId, value: impl Fn() -> &'v Value) -> (usize, Option<Origin>) {
        if let Ty::Array { len, .. } = self.p.types[ty as usize] {
            return (len as usize, None);
        }
        let list = value();
        (list.parts().len(), list.origin())
    }

    /// R003 when the last value is not an index of an array or a list of this `length`.
    /// `array` gives its source text.
    fn check_index(&self, index: ExprId, (len, list): (usize, Option<Origin>), at: Span, array: impl Fn() -> String) -> Step {
        let Some(Value::Int(i, made)) = self.values.last() else { unreachable!("an index is an Int") };
        if (0..len as i64).contains(i) {
            return Ok(());
        }
        let (mut values, _) = self.operands(&[(index, Value::Int(*i, *made))]);
        let name = format!("len({})", array());
        // In `a[len(a)]` the index has the same name.
        if values.iter().all(|(n, _)| *n != name) {
            values.push((name, len.to_string()));
        }
        let what = if list.is_some() { "a list" } else { "an array" };
        // The reader sees a literal. What is not clear then is why the list is so short.
        let origin = list.filter(|_| self.is_literal(index)).unwrap_or(*made);
        Err(self.bug("R003", format!("index {i} is outside {what} of length {len}"), at, values, Some(origin)))
    }

    /// The steps to look for the last value in a map.
    fn spend_on_key(&mut self) -> Step {
        self.spend(cost_of_key(self.values.last().expect("the key was evaluated")))
    }

    /// Where the value of the key is among `Value::parts` of the map, as an index that was
    /// checked. R018 when there is none. `map` has its type too, and `name` gives its source text.
    fn check_key(&self, key: ExprId, (ty, map): (TyId, &Value), value: &Value, at: Span, name: impl Fn() -> String) -> Result<Value, Box<Outcome>> {
        let Value::Map(entries, made) = map else { unreachable!("the checker allows a key only for a map") };
        if let Some(place) = entries.find(value) {
            return Ok(Value::Int(place as i64, *made));
        }
        // The message has this key already.
        let (mut values, origin) = if is_written_out(self.p, key) { (vec![], None) } else { self.operands(&[(key, value.clone())]) };
        let length = format!("len({})", name());
        // In `m[len(m)]` the key has the same name.
        if values.iter().all(|(n, _)| *n != length) {
            values.push((length, entries.len().to_string()));
        }
        let (key_ty, _) = self.p.map_parts(ty).expect("a map");
        let message = format!("the key {} is not in the map", value_text(self.p, self.func(), key_ty, value));
        // As for an index: a literal shows itself, and the question is what the map has.
        let origin = if is_literal(self.p, key) || is_written_out(self.p, key) { Some(*made) } else { origin };
        Err(self.bug("R018", message, at, values, origin))
    }

    // ------------------------------------------------------------ reports

    #[cold]
    fn bug(&self, code: &'static str, message: String, at: Span, values: Vec<(String, String)>, origin: Option<Origin>) -> Box<Outcome> {
        let func = self.func().name.clone();
        let of = |f: u32| &self.p.funcs[f as usize];
        let mut report = Report::error(code, message, at, None);
        report.values = values;
        report.created = origin.map(|o| match o.func {
            // Inputs are made for the function that `call` runs.
            INPUT => Created::Input { func: of(self.frames[0].func).name.clone(), at: of(self.frames[0].func).span },
            f => Created::At { func: of(f).name.clone(), span: o.span },
        });
        report.blame = Some(func.clone());
        report.func = Some(func);
        Box::new(Outcome::Bug(report))
    }

    #[cold]
    fn overflow(&self, id: ExprId, operands: &[(ExprId, Value)]) -> Box<Outcome> {
        let span = self.expr(id).span;
        let (values, origin) = self.operands(operands);
        self.bug("R001", format!("overflow: the result of {} does not fit in an Int", self.text(span)), span, values, origin)
    }

    /// R019. An argument is the mistake of the caller, as for `requires`, and the call stands in
    /// this function.
    #[cold]
    fn outside_limit(&self, id: ExprId, (value, given): (ExprId, Value), of: TyId, is_argument: bool) -> Box<Outcome> {
        let e = self.expr(id);
        let Value::Int(n, _) = given else { unreachable!("only an Int can have a limit") };
        let message = outside(self.p, self.p.file_at(self.func().span.start), of, &n.to_string());
        let (values, origin) = self.operands(&[(value, given)]);
        let mut end = self.bug("R019", message, e.span, values, origin);
        if let (Outcome::Bug(report), true) = (&mut *end, is_argument) {
            report.blame = Some("caller".to_string());
        }
        end
    }

    fn text(&self, span: Span) -> String {
        source_text(self.p, span)
    }

    /// The operands with a line in a report, with their source text.
    fn operands(&self, operands: &[(ExprId, Value)]) -> (Vec<(String, String)>, Option<Origin>) {
        let mut named: Vec<(String, TyId, &Value)> = vec![];
        for (e, v) in operands.iter().filter(|(e, _)| is_listed(self.p, *e)) {
            let name = self.text(self.expr(*e).span);
            // Two operands with the same text have the same value, unless they change something.
            if has_edit(self.p, *e) || named.iter().all(|(n, ..)| *n != name) {
                named.push((name, self.expr(*e).ty, v));
            }
        }
        self.listed(named)
    }

    /// Each variable and field path of a contract, with its value.
    fn contract_values(&self, expr: ExprId) -> (Vec<(String, String)>, Option<Origin>) {
        let mut found = vec![];
        self.find_paths(expr, &mut found);
        let mut seen = HashSet::new();
        found.retain(|(name, ..)| seen.insert(name.clone()));
        self.listed(found.iter().map(|(name, ty, value)| (name.clone(), *ty, value.as_ref())).collect())
    }

    fn find_paths<'s>(&'s self, id: ExprId, found: &mut Vec<(String, TyId, Cow<'s, Value>)>) {
        if let Some((name, value)) = self.field_path(id) {
            // The arm of a `match` that did not run left its names empty.
            if !matches!(value, Value::Unit) {
                found.push((name, self.expr(id).ty, Cow::Borrowed(value)));
            }
            return;
        }
        let e = self.expr(id);
        if let Some((name, c)) = self.p.const_at(e.span) {
            let origin = self.origin(e.span);
            let value = match &c.value {
                TExprKind::Int(n) => Value::Int(*n, origin),
                TExprKind::Float(f) => Value::Float(*f, origin),
                TExprKind::Bool(b) => Value::Bool(*b, origin),
                TExprKind::Text(t) => Value::Text(Chars::new(t.clone()), origin),
                _ => unreachable!("a constant has one of four types"),
            };
            found.push((name.to_string(), e.ty, Cow::Owned(value)));
            return;
        }
        for c in children(self.p, id) {
            self.find_paths(c, found);
        }
    }

    /// `a.b.c` with its value, or `None` for any other expression.
    fn field_path(&self, id: ExprId) -> Option<(String, &Value)> {
        match self.expr(id).kind {
            TExprKind::Local(l) | TExprKind::Old(l) => Some((self.func().locals[l as usize].name.clone(), &self.slots[self.slot(l)])),
            TExprKind::Result => Some(("result".to_string(), &self.slots[self.result_slot()])),
            TExprKind::Field { base, field } => {
                let (name, value) = self.field_path(base)?;
                let def = self.p.field(self.expr(base).ty, field);
                // An empty base has no parts, see `find_paths`.
                Some((format!("{name}.{}", def.name), value.parts().get(field as usize).unwrap_or(value)))
            }
            _ => None,
        }
    }

    /// The lines of a report, and the origin to show with them:
    /// the first one that is not a literal, because a computed value explains
    /// more. If all are literals, the first one.
    fn listed(&self, found: Vec<(String, TyId, &Value)>) -> (Vec<(String, String)>, Option<Origin>) {
        let mut values: Vec<(String, String)> = vec![];
        let mut origins = vec![];
        for (name, ty, value) in found {
            values.push((name, value_text(self.p, self.func(), ty, value)));
            origins.extend(self.common_origin(value));
        }
        let computed = |o: &Origin| {
            o.func == INPUT || !self.p.exprs_near(o.span).any(|(id, e)| e.span == o.span && self.is_literal(id))
        };
        let origin = origins.iter().copied().find(computed).or(origins.first().copied());
        (values, origin)
    }

    /// The origin of a number. For a larger value: the origin of its first part,
    /// if all parts were made on the same line. A list or a map stands for what is in it.
    fn common_origin(&self, value: &Value) -> Option<Origin> {
        let mut first: Option<Origin> = None;
        let mut rest = vec![value];
        while let Some(v) = rest.pop() {
            if !matches!(v, Value::List(..) | Value::Map(..)) {
                rest.extend(v.parts().iter().rev());
            }
            let Some(o) = v.origin() else { continue };
            match first {
                None => first = Some(o),
                Some(f) if f == o || (f.func == o.func && (f.func == INPUT || self.on_one_line(f.span, o.span))) => {}
                Some(_) => return None,
            }
        }
        first
    }

    fn on_one_line(&self, a: Span, b: Span) -> bool {
        let (from, to) = (a.start.min(b.start) as usize, a.start.max(b.start) as usize);
        self.p.text.get(from..to).is_some_and(|t| !t.contains('\n'))
    }

    fn is_literal(&self, id: ExprId) -> bool {
        is_literal(self.p, id)
    }
}

/// What `print` shows for a number or a Bool.
fn number_text(value: &Value) -> String {
    match value {
        Value::Int(n, _) => n.to_string(),
        Value::Float(f, _) => float_text(*f),
        Value::Bool(b, _) => b.to_string(),
        other => unreachable!("the checker allows no such argument: {other:?}"),
    }
}

/// Whether a report lists the operand with its value. The source line shows a literal, but
/// only the name of a constant.
pub(crate) fn is_listed(p: &Program, id: ExprId) -> bool {
    let is_const = |e: ExprId| p.const_at(p.exprs[e as usize].span).is_some();
    !is_literal(p, id) || is_const(id) || matches!(p.exprs[id as usize].kind, TExprKind::Unary { operand, .. } if is_const(operand))
}

/// A number, Bool or text as written, also `-1.5`, which is a negated literal. The use of a
/// constant is one too.
fn is_literal(p: &Program, id: ExprId) -> bool {
    match p.exprs[id as usize].kind {
        TExprKind::Int(_) | TExprKind::Float(_) | TExprKind::Bool(_) | TExprKind::Text(_) => true,
        TExprKind::Unary { op: UnOp::Neg, operand } => matches!(p.exprs[operand as usize].kind, TExprKind::Float(_)),
        _ => false,
    }
}

/// A variant without fields, or a struct of these and literals: its source says its value.
pub(crate) fn is_written_out(p: &Program, id: ExprId) -> bool {
    match &p.exprs[id as usize].kind {
        TExprKind::Struct { fields, .. } | TExprKind::Variant { fields, .. } => fields.iter().all(|f| is_written_out(p, f.value)),
        _ => !is_listed(p, id),
    }
}

/// Source text on one line, without comments.
pub(crate) fn source_text(p: &Program, span: Span) -> String {
    one_line(p.text.get(span.start as usize..span.end as usize).unwrap_or(""))
}

/// The example as written, without the word `example`. An expected output is cut.
pub(crate) fn example_text(p: &Program, example: &Example) -> String {
    let text = source_text(p, example.span);
    let mut text = text.strip_prefix("example").unwrap_or(&text).trim().to_string();
    if let Some(output) = &example.output {
        for (word, expected) in [(PRINTS, &output.prints), (PRINTS_ERROR, &output.prints_error)] {
            if let Some(expected) = expected {
                text.push_str(&format!(" {word} {}", quoted_text(expected)));
            }
        }
    }
    text
}

fn compare<T: PartialOrd>(op: BinOp, a: &T, b: &T) -> bool {
    match op {
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        BinOp::Ge => a >= b,
        _ => unreachable!("not an ordering"),
    }
}

/// The variants of an `Option` in the order of its declaration.
fn option(value: Option<Value>) -> Value {
    match value {
        None => Value::Enum { variant: 0, fields: vec![] },
        Some(value) => Value::Enum { variant: 1, fields: vec![value] },
    }
}

/// The steps to look for a key in a map, which do not depend on the size of the map.
fn cost_of_key(key: &Value) -> u64 {
    key.text_bytes() as u64 / BYTES_PER_STEP + key.full_size() / COPY_PER_STEP
}

/// The steps for a clone of the entries, before the first change of a shared map.
fn cost_of_entries(map: &Entries) -> u64 {
    map.slots().iter().map(Value::size).sum::<u64>() / COPY_PER_STEP
}

/// An index that `check_index` accepted, or the place that `check_key` gave.
fn position(index: &Value) -> usize {
    match index {
        Value::Int(i, _) => *i as usize,
        other => unreachable!("a checked index is an Int: {other:?}"),
    }
}

/// The part of the variable `root` that a place names. For an edited part `x[a..b]` it is the
/// whole `x`.
fn part<'v>(root: &'v mut Value, place: &Place, indexes: &[usize]) -> &'v mut Value {
    let mut indexes = indexes.iter();
    let mut target = root;
    for step in &place.steps {
        target = match (&step.kind, target) {
            (StepKind::Field(f), Value::Struct(fields)) => &mut fields[*f as usize],
            (StepKind::Index(_), Value::Array(items)) => &mut items[*indexes.next().expect("one for each index step")],
            (StepKind::Index(_), Value::List(items, _)) => &mut items.change_elements()[*indexes.next().expect("one for each index step")],
            (StepKind::Key(_), Value::Map(map, _)) => &mut Arc::make_mut(map).slots_mut()[*indexes.next().expect("one for each index step")],
            (StepKind::Part(..), whole) => return whole,
            (_, other) => unreachable!("the checker allows no such place: {other:?}"),
        };
    }
    target
}

/// Walks a path from its root to the part it names. The recursion is as deep as
/// the path is long, at most 200.
fn follow<'v>(p: &Program, id: ExprId, root: &impl Fn(&TExprKind) -> &'v Value, indexes: &mut std::slice::Iter<Value>) -> &'v Value {
    match &p.exprs[id as usize].kind {
        TExprKind::Field { base, field } => &follow(p, *base, root, indexes).parts()[*field as usize],
        TExprKind::Index { base, .. } | TExprKind::Key { base, .. } => {
            let array = follow(p, *base, root, indexes);
            &array.parts()[position(indexes.next().expect("one for each index"))]
        }
        other => root(other),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::Source;
    use crate::parser::parse;
    use crate::types::check_types;

    /// Whether the variable `t` of `f` has a value when the division by zero in `f`
    /// stops the run. No program can see it: the checker refuses a read of `t` there.
    fn t_has_value(body: &str) -> bool {
        let text = format!("fn f() -> Int {{\n{body}\n}}\n");
        let p = check_types(&parse(&Source::new("t.vet", &text)).expect("it parses")).expect("it checks");
        let mut out = String::new();
        let mut m = Machine { p: &p, out: &mut out, keys: Keys::default(), errors: String::new(), steps: 1000, depth: MAX_DEPTH, not_calls: 0, tasks: vec![], values: vec![], slots: vec![], frames: vec![], loans: vec![], seen: None, entered: None };
        let start = m.enter(0, None);
        assert!(matches!(m.go(start), Outcome::Bug(r) if r.code == "R002"));
        let t = p.funcs[0].locals.iter().position(|l| l.name == "t").expect("a variable `t`");
        !matches!(m.slots[t], Value::Unit)
    }

    /// A program whose function `f` has one example, and what `watch_example` keeps of it.
    fn seen_calls(text: &str, most: u64) -> Vec<Vec<Value>> {
        let p = check_types(&parse(&Source::new("t.vet", text)).expect("it parses")).expect("it checks");
        let func = p.funcs.iter().position(|f| f.name == "f").expect("a function `f`") as u32;
        let limits = Limits { steps: 100_000, depth: MAX_DEPTH };
        let mut seen = Seen::new(most);
        assert!(matches!(watch_example(&p, func, 0, &limits, &mut String::new(), &mut seen), Outcome::Done(_)));
        seen.calls.into_iter().filter(|(called, _)| *called != func).map(|(_, args)| args).collect()
    }

    /// If the kept arguments shared their bytes with the program, `append` would copy the
    /// text first, and an example near the limit would not finish.
    #[test]
    fn watching_costs_no_steps() {
        let text = "fn grow(edit t: Text, edit xs: List<Int>) {\n  append(edit t, \"!\");\n  insert(edit xs, 0, 1);\n}\nfn f(n: Int) -> Int\n  example f(200) == 402\n{\n  var t = \"\";\n  var xs = list<Int> [];\n  for i in 0..n {\n    append(edit t, \"0\");\n  }\n  for i in 0..n {\n    push(edit xs, i);\n  }\n  grow(edit t, edit xs);\n  return len(t) + len(xs);\n}\n";
        let p = check_types(&parse(&Source::new("t.vet", text)).expect("it parses")).expect("it checks");
        let ends = |steps: u64, is_watched: bool| {
            let limits = Limits { steps, depth: MAX_DEPTH };
            let outcome = if is_watched { watch_example(&p, 1, 0, &limits, &mut String::new(), &mut Seen::new(10_000)) } else { run_example(&p, 1, 0, &limits, &mut String::new()) };
            matches!(outcome, Outcome::Done(_))
        };
        let needed = (1..100_000).find(|steps| ends(*steps, false)).expect("it ends");
        assert!(ends(needed, true) && !ends(needed - 1, true));
        assert_eq!(seen_calls(text, 10_000).len(), 1);
    }

    #[test]
    fn only_a_few_small_arguments_are_kept() {
        let program = |size: usize| format!("fn g(read t: Text) -> Int {{\n  return len(t);\n}}\nfn h(n: Int) -> Int {{\n  return n;\n}}\nfn f(n: Int) -> Int\n  example f(9) == 0\n{{\n  var t = \"\";\n  for i in 0..{size} {{\n    append(edit t, \"0\");\n  }}\n  for i in 0..n {{\n    g(t);\n    h(i);\n    append(edit t, \"1\");\n  }}\n  return 0;\n}}\n");
        // `h` has no text, and only the first calls of `g` count.
        let calls = seen_calls(&program(0), 10_000);
        let texts: Vec<String> = calls.iter().map(|args| if let [Value::Text(t, _)] = &args[..] { t.as_str().to_string() } else { panic!("{args:?}") }).collect();
        assert_eq!(texts, ["", "1", "11", "111"]);
        // The text has one unit more than its bytes. The first two calls fit.
        assert_eq!(seen_calls(&program(LARGEST_SEEN as usize - 2), 10_000).len(), 2);
        // Together they are as large as the caller allows.
        assert_eq!(seen_calls(&program(0), 1 + 2 + 3).len(), 3);
    }

    #[test]
    fn take_clears_the_variable() {
        assert!(t_has_value("let t = to_text(1);\nlet u = copy(t);\nreturn 1 / (len(u) - 1);"));
        assert!(!t_has_value("let t = to_text(1);\nlet u = take t;\nreturn 1 / (len(u) - 1);"));
    }

    #[test]
    fn free_clears_the_variable() {
        assert!(!t_has_value("var n = 1;\nif n == 1 {\nlet t = to_text(1);\nn = len(t) - 1;\n}\nreturn 1 / n;"));
    }

    /// A `break` can leave `t` without a value, so also the normal end of the loop frees it.
    #[test]
    fn the_end_of_a_loop_clears_the_variable() {
        for head in ["for c in \"ab\"", "for c in 0..2", "var c = 0;\nwhile c < 2"] {
            let next = if head.contains("while") { "c = c + 1;" } else { "" };
            assert!(!t_has_value(&format!("let t = to_text(1);\nvar n = 0;\n{head} {{\nif c == 'x' {{\nlet u = take t;\nn = 7;\nbreak;\n}}\n{next}\n}}\nreturn 1 / n;")));
        }
    }
}
