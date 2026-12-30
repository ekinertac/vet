// Generated inputs for `vet check`: random arguments for a function, a smaller
// form of arguments that show a bug, and the replay token that holds arguments
// as text.
//
// Called by: `verify.rs`, and the tests that compare the interpreter with native
// code (Task 8).
// Depends on: `typed.rs` (the types and the literals of a program), `value.rs`.
//
// Constraints:
// - The same program and seed give the same values on every computer. So there is
//   no clock, no `HashMap` order and no hash function of the standard library.
// - A token is input from outside. `decode` never trusts a count: it asks for one
//   value after the other, as many as the types need, and `LONGEST` limits texts and
//   lists. So a few bytes cannot make it use all memory.
// - A list has few elements, but lists of lists would still grow without end, so an
//   input with `MOST_VALUES` values gets only empty lists after that. Copies count too.
// - A generated Float is finite and inside the 32-bit range in both ranges. A nan
//   or 1e300 would break nearly every `to_int` and every contract on a Float, as
//   the 64-bit limits do for `a + b`. For overflow there is a warning; for these
//   there is none, so the reports would be false alarms.
// - A program whose `main` has parameters is a tool (`is_tool`). Its texts have more line
//   ends, tabs and texts of the program such as `-l`, and shrinking also removes from the
//   front and the middle. Other programs keep their inputs, so their tokens stay valid.
// - `verify.rs` asks for related numbers in half of the rounds (`Inputs::args`).
//   `draw` never relates them.
// - The functions here recurse over types, which have at most 200 levels.

use crate::lexer::Span;
use crate::typed::*;
use crate::value::{Chars, Items, Value, NOWHERE};

fn int(n: i64) -> Value {
    Value::Int(n, NOWHERE)
}

fn float(f: f64) -> Value {
    Value::Float(f, NOWHERE)
}

fn bool_value(b: bool) -> Value {
    Value::Bool(b, NOWHERE)
}

fn text(t: String) -> Value {
    Value::Text(Chars::new(t), NOWHERE)
}

fn list(items: Vec<Value>) -> Value {
    Value::List(Items::new(items), NOWHERE)
}

/// SplitMix64: small, fast, and good for any seed.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number from 0 to `n - 1`.
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }

    /// A number from `low` to `high`, both included.
    fn between(&mut self, low: i64, high: i64) -> i64 {
        // The width of the whole Int range is 0 here, and then every number fits.
        let width = (high.wrapping_sub(low) as u64).wrapping_add(1);
        let step = if width == 0 { self.next() } else { self.below(width) };
        low.wrapping_add(step as i64)
    }
}

/// `Small` keeps every Int inside 32 bits. `Full` adds the 64-bit limits. `Tiny`
/// has only -10 to 10 and literals up to `TINY`, for functions that loop up to a
/// parameter (ruling P21).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Range {
    Small,
    Full,
    Tiny,
}

/// A loop inside a loop up to this number still finishes in 100,000 steps.
const TINY: i64 = 100;

fn is_small(n: i64) -> bool {
    i32::try_from(n).is_ok()
}

/// True when a value holds an Int outside the 32-bit range (ruling P20).
pub fn is_wide(v: &Value) -> bool {
    match v {
        Value::Int(n, _) => !is_small(*n),
        _ => v.parts().iter().any(is_wide),
    }
}

// ---------------------------------------------------------------- literals

#[derive(Clone, Default)]
struct Pool {
    ints: Vec<i64>,
    floats: Vec<f64>,
}

impl Pool {
    fn sort(&mut self) {
        self.ints.sort_unstable();
        self.ints.dedup();
        self.floats.sort_unstable_by(f64::total_cmp);
        self.floats.dedup_by(|a, b| a.to_bits() == b.to_bits());
    }
}

/// The number literals of a program. A rare case usually has its number in the
/// source, and most of all in the function under test.
pub struct Literals {
    all: Pool,
    own: Vec<Pool>,
    /// The short texts of a program whose `main` has parameters, such as `-l`. `None` for all
    /// other programs.
    tool: Option<Vec<String>>,
}

/// The most bytes of a text literal that is used as an input. A longer one is a message.
const LONGEST_LITERAL: usize = 20;

/// Whether the program reads arguments or input. Only then the inputs and their shrinking
/// know about lines and options, so other programs keep their inputs and tokens.
fn is_tool(p: &Program) -> bool {
    p.funcs.iter().any(|f| f.name == "main" && !f.params.is_empty())
}

/// See `Literals::tool`.
fn tool_texts(p: &Program) -> Option<Vec<String>> {
    if !is_tool(p) {
        return None;
    }
    let pattern = |pat: &TPattern| if let TPatternKind::Text(t) = &pat.kind { Some(t.clone()) } else { None };
    let mut texts: Vec<String> = vec![];
    for e in &p.exprs {
        match &e.kind {
            TExprKind::Text(t) => texts.push(t.clone()),
            TExprKind::Match { arms, .. } => texts.extend(arms.iter().filter_map(|a| pattern(&a.pat))),
            _ => {}
        }
    }
    for s in &p.stmts {
        if let TStmtKind::Match { arms, .. } = &s.kind {
            texts.extend(arms.iter().filter_map(|a| pattern(&a.pat)));
        }
    }
    texts.retain(|t| !t.is_empty() && t.len() <= LONGEST_LITERAL);
    texts.sort_unstable();
    texts.dedup();
    Some(texts)
}

impl Literals {
    pub fn new(p: &Program) -> Literals {
        let mut own = vec![Pool::default(); p.funcs.len()];
        let mut add = |span: Span, n: Option<i64>, f: Option<f64>| {
            if let Some(func) = function_at(p, span) {
                own[func as usize].ints.extend(n);
                own[func as usize].floats.extend(f);
            }
        };
        let array_len = |e: ExprId| if let Ty::Array { len, .. } = p.types[p.exprs[e as usize].ty as usize] { Some(len as i64) } else { None };
        let pattern = |pat: &TPattern| if let TPatternKind::Int(n) = pat.kind { Some(n) } else { None };
        for e in &p.exprs {
            match &e.kind {
                TExprKind::Int(n) => add(e.span, Some(*n), None),
                TExprKind::Float(f) => add(e.span, None, Some(*f)),
                // The first index that is too large is a number of the program too.
                TExprKind::Index { base, .. } => add(e.span, array_len(*base), None),
                TExprKind::Builtin { func: Builtin::Len, args } => add(e.span, array_len(args[0]), None),
                TExprKind::Match { arms, .. } => arms.iter().for_each(|a| add(a.span, pattern(&a.pat), None)),
                _ => {}
            }
        }
        for s in &p.stmts {
            if let TStmtKind::Match { arms, .. } = &s.kind {
                arms.iter().for_each(|a| add(a.span, pattern(&a.pat), None));
            }
        }
        let mut all = Pool::default();
        for pool in &mut own {
            pool.sort();
            all.ints.extend(&pool.ints);
            all.floats.extend(&pool.floats);
        }
        all.sort();
        Literals { all, own, tool: tool_texts(p) }
    }
}

/// The function whose source holds this place. Functions are in source order,
/// and only functions hold expressions, so the last name before the place is it.
pub fn function_at(p: &Program, span: Span) -> Option<u32> {
    p.funcs.partition_point(|f| f.span.start <= span.start).checked_sub(1).map(|i| i as u32)
}

// ---------------------------------------------------------------- drawing

/// One random value of a type, with the literals of the whole program.
pub fn draw(p: &Program, ty: TyId, range: Range, rng: &mut Rng) -> Value {
    let literals = Literals::new(p);
    let turns = [rng.below(1 << 32) as usize; 3];
    let mut inputs = Inputs { p, own: &literals.all, all: &literals.all, tool: literals.tool.as_deref(), turns, is_related: false, earlier: vec![], made: 0, rng: Rng::new(rng.next()) };
    inputs.value(ty, range)
}

/// The source of all inputs of one function.
pub struct Inputs<'a> {
    p: &'a Program,
    own: &'a Pool,
    all: &'a Pool,
    /// `Literals::tool`.
    tool: Option<&'a [String]>,
    /// The next literal of `own` to use, for each range. Taking turns uses every
    /// literal, and random choice can miss one.
    turns: [usize; 3],
    /// The Ints of this input can repeat each other.
    is_related: bool,
    /// The Ints of a related input so far.
    earlier: Vec<i64>,
    /// The number of values in this input so far.
    made: u32,
    rng: Rng,
}

/// The values in one input after which every list is empty.
const MOST_VALUES: u32 = 5_000;

impl<'a> Inputs<'a> {
    pub fn new(p: &'a Program, literals: &'a Literals, func: u32, rng: Rng) -> Inputs<'a> {
        Inputs { p, own: &literals.own[func as usize], all: &literals.all, tool: literals.tool.as_deref(), turns: [0; 3], is_related: false, earlier: vec![], made: 0, rng }
    }

    /// Arguments for the function.
    ///
    /// Two parameters that name the same thing are a common bug, as in
    /// `transfer(bank, from, to, cents)` with `from == to`, and independent numbers
    /// are almost never equal. So in a related input every Int parameter is often one
    /// shared number, and an Int inside a value often repeats an earlier one.
    ///
    /// The caller asks for that in only half of the rounds. `requires` lets equal
    /// numbers through more easily than different ones, so in every round they would
    /// push out the inputs with different numbers.
    pub fn args(&mut self, func: u32, range: Range, is_related: bool) -> Vec<Value> {
        self.is_related = is_related;
        self.earlier.clear();
        self.made = 0;
        let shared = if is_related && self.rng.below(3) < 2 { Some(self.int(range)) } else { None };
        let mut args = vec![];
        for l in &self.p.funcs[func as usize].params {
            args.push(match shared {
                Some(n) if l.ty == INT => int(n),
                _ => self.value(l.ty, range),
            });
        }
        args
    }

    fn value(&mut self, ty: TyId, range: Range) -> Value {
        self.made += 1;
        match self.p.types[ty as usize] {
            Ty::Int if self.is_related => {
                let repeats = !self.earlier.is_empty() && self.rng.below(2) == 0;
                let n = if repeats { self.earlier[self.rng.below(self.earlier.len() as u64) as usize] } else { self.int(range) };
                self.earlier.push(n);
                int(n)
            }
            Ty::Int => int(self.int(range)),
            Ty::Float => float(self.float(range)),
            Ty::Bool => bool_value(self.rng.below(2) == 1),
            Ty::Array { elem, len } => Value::Array(self.array(elem, len, range)),
            Ty::List { elem } => list(self.list(elem, range)),
            Ty::Struct(s) => Value::Struct(self.fields(&self.p.structs[s as usize].fields, range)),
            Ty::Enum(e) | Ty::Error(e) => {
                let variants = &self.p.enums[e as usize].variants;
                let variant = self.rng.below(variants.len() as u64) as u32;
                Value::Enum { variant, fields: self.fields(&variants[variant as usize].fields, range) }
            }
            Ty::Text => text(self.text()),
            Ty::Unit | Ty::Param(_) => unreachable!("no parameter has this type"),
        }
    }

    /// Few characters, so that equal texts and equal neighbours are common. `é` has two
    /// bytes, which shows a program that takes bytes for characters.
    ///
    /// A program that reads arguments or input works on options, lines, words and columns, in
    /// each of its functions. So it also gets its own texts, line ends, tabs and digits. A
    /// third of its texts have so few characters that equal lines are common.
    fn text(&mut self) -> String {
        let characters: &[char] = match self.tool {
            None => &['a', 'b', ' ', 'é'],
            Some(texts) => match self.rng.below(6) {
                0 | 1 if !texts.is_empty() => return texts[self.rng.below(texts.len() as u64) as usize].clone(),
                2 | 3 => &['a', ' ', '\n'],
                _ => &['a', 'b', ' ', 'é', '1', '\t', '\n', '\n'],
            },
        };
        (0..self.rng.below(9)).map(|_| self.rng.pick(characters)).collect()
    }

    fn fields(&mut self, fields: &[FieldDef], range: Range) -> Vec<Value> {
        fields.iter().map(|f| self.value(f.ty, range)).collect()
    }

    /// 0 to 4 elements.
    fn list(&mut self, elem: TyId, range: Range) -> Vec<Value> {
        let len = self.rng.below(5) as u32;
        if len == 0 || self.made > MOST_VALUES {
            return vec![];
        }
        if !self.p.is_owned(elem) {
            return self.array(elem, len, range);
        }
        // Without the copies that `array` makes, because copies of copies have no limit.
        let mut items = vec![];
        while items.len() < len as usize && self.made <= MOST_VALUES {
            items.push(self.value(elem, range));
        }
        items
    }

    fn array(&mut self, elem: TyId, len: u32, range: Range) -> Vec<Value> {
        // Equal elements and ascending order are common conditions that random
        // elements almost never meet.
        match self.rng.below(8) {
            0 => {
                let start = self.made;
                let one = self.value(elem, range);
                if !self.p.holds_list(elem) {
                    return vec![one; len as usize];
                }
                // Copies of copies have no limit, so they count like new values.
                let all = u64::from(self.made - start) * u64::from(len) + u64::from(start);
                if all <= u64::from(MOST_VALUES) {
                    self.made = all as u32;
                    return vec![one; len as usize];
                }
                return std::iter::once(one).chain((1..len).map(|_| self.value(elem, range))).collect();
            }
            1 | 2 if matches!(elem, INT | FLOAT) => {
                let mut items: Vec<Value> = (0..len).map(|_| self.value(elem, range)).collect();
                items.sort_by(|a, b| match (a, b) {
                    (Value::Int(a, _), Value::Int(b, _)) => a.cmp(b),
                    (Value::Float(a, _), Value::Float(b, _)) => a.total_cmp(b),
                    _ => unreachable!("only numbers"),
                });
                return items;
            }
            _ => {}
        }
        (0..len).map(|_| self.value(elem, range)).collect()
    }

    fn int(&mut self, range: Range) -> i64 {
        match (range, self.rng.below(4)) {
            // These are few inputs, and 0 and 1 are the most common rare cases.
            (Range::Tiny, 0) => self.rng.between(-1, 1),
            (Range::Tiny, 1) => self.tiny_literal(),
            (Range::Small, 0 | 1) | (Range::Tiny, _) => self.rng.between(-10, 10),
            (Range::Full, 0) => {
                let from_limit = if self.rng.below(2) == 0 { 0 } else { self.rng.between(1, 10) };
                if self.rng.below(2) == 0 { i64::MIN + from_limit } else { i64::MAX - from_limit }
            }
            (Range::Full, 1) => self.int(Range::Small),
            (_, 2) => self.near_int(range),
            _ => self.any_int(range),
        }
    }

    /// Half of the numbers have a random length, because nearly all numbers of a
    /// plain random choice are close to the limits.
    fn any_int(&mut self, range: Range) -> i64 {
        let bits = if range == Range::Small { 32 } else { 64 };
        let shift = if self.rng.below(2) == 0 { 64 - bits } else { 64 - self.rng.between(4, bits) };
        self.rng.next() as i64 >> shift
    }

    /// A small literal of the function, or the number before or after it.
    fn tiny_literal(&mut self) -> i64 {
        let own: Vec<i64> = self.own.ints.iter().copied().filter(|n| n.unsigned_abs() <= TINY as u64).collect();
        if own.is_empty() {
            return self.rng.between(-10, 10);
        }
        self.next_literal(&own, Range::Tiny).expect("a small number")
    }

    /// Each literal in turn, then each plus 1, then each minus 1. `None` if that is
    /// not an Int.
    fn next_literal(&mut self, own: &[i64], range: Range) -> Option<i64> {
        let turn = &mut self.turns[range as usize];
        let literal = own[*turn % own.len()];
        let offset = [0, 1, -1][*turn / own.len() % 3];
        *turn = turn.wrapping_add(1);
        literal.checked_add(offset)
    }

    fn near_int(&mut self, range: Range) -> i64 {
        // The small ones had their turn in the `Small` inputs.
        let mut own: Vec<i64> = self.own.ints.iter().copied().filter(|n| is_small(*n) == (range == Range::Small)).collect();
        if own.is_empty() && range == Range::Full {
            own.clone_from(&self.own.ints);
        }
        let found = match self.rng.below(8) {
            // Between two literals, for conditions such as `year > 1583 && year < 9999`.
            0 | 1 if own.len() > 1 => {
                let (a, b) = (self.rng.pick(&own), self.rng.pick(&own));
                Some(self.rng.between(a.min(b), a.max(b)))
            }
            2 if !self.all.ints.is_empty() => {
                let offset = self.rng.between(-10, 10);
                self.rng.pick(&self.all.ints).checked_add(offset)
            }
            _ if !own.is_empty() => self.next_literal(&own, range),
            _ => None,
        };
        found.filter(|n| range == Range::Full || is_small(*n)).unwrap_or_else(|| self.any_int(range))
    }

    fn float(&mut self, range: Range) -> f64 {
        match (range, self.rng.below(8)) {
            (Range::Tiny, n) => {
                let small: Vec<f64> = self.own.floats.iter().copied().filter(|f| f.abs() <= TINY as f64).collect();
                match n {
                    0 | 1 => self.rng.between(-1, 1) as f64,
                    2 | 3 if !small.is_empty() => self.rng.pick(&small),
                    _ => self.rng.between(-100, 100) as f64 / 10.0,
                }
            }
            (Range::Full, 0) => -0.0,
            (Range::Full, 1) => self.rng.between(-10, 10) as f64 / 1e9,
            (_, 0 | 1) => self.rng.between(-10, 10) as f64,
            // Short decimals, so that a report is easy to read.
            (_, 2 | 3) => self.rng.between(-100, 100) as f64 / 10.0,
            (_, 4 | 5) => {
                let pool = if self.own.floats.is_empty() { &self.all.floats } else { &self.own.floats };
                if pool.is_empty() {
                    return self.rng.between(-1000, 1000) as f64 / 8.0;
                }
                let near = self.rng.pick(pool) + self.rng.pick(&[0.0, 0.0, 0.0, 0.5, -0.5, 1.0, -1.0]);
                // A literal of 1e300 is as far outside as an input of 1e300.
                if near.abs() <= i32::MAX as f64 { near } else { self.any_int(Range::Small) as f64 }
            }
            _ => self.any_int(Range::Small) as f64 + self.rng.below(8) as f64 / 8.0,
        }
    }
}

// ---------------------------------------------------------------- shrinking

/// The simplest value of a type. In a token it takes no space.
fn zero(p: &Program, ty: TyId) -> Value {
    let fields = |defs: &[FieldDef]| defs.iter().map(|f| zero(p, f.ty)).collect();
    match p.types[ty as usize] {
        Ty::Int => int(0),
        Ty::Float => float(0.0),
        Ty::Bool => bool_value(false),
        Ty::Array { elem, len } => Value::Array(vec![zero(p, elem); len as usize]),
        Ty::List { .. } => list(vec![]),
        Ty::Struct(s) => Value::Struct(fields(&p.structs[s as usize].fields)),
        Ty::Enum(e) | Ty::Error(e) => Value::Enum { variant: 0, fields: fields(&p.enums[e as usize].variants[0].fields) },
        Ty::Text => text(String::new()),
        Ty::Unit => Value::Unit,
        Ty::Param(_) => unreachable!("no parameter has this type"),
    }
}

fn is_zero(v: &Value) -> bool {
    match v {
        Value::Int(n, _) => *n == 0,
        // -0.0 is another number: 1.0 / -0.0 is -inf.
        Value::Float(f, _) => f.to_bits() == 0,
        Value::Bool(b, _) => !b,
        Value::Text(t, _) => t.as_str().is_empty(),
        Value::List(items, _) => items.as_slice().is_empty(),
        Value::Enum { variant, .. } if *variant != 0 => false,
        _ => v.parts().iter().all(is_zero),
    }
}

/// The most tries to make one input smaller.
const ATTEMPTS: u32 = 500;

/// Makes failing arguments smaller for as long as `fails` stays true. `fails` must
/// be true for `args`, and only for the same bug.
pub fn shrink(p: &Program, func: u32, args: Vec<Value>, fails: &mut dyn FnMut(&[Value]) -> bool) -> Vec<Value> {
    let params = &p.funcs[func as usize].params;
    let mut s = Shrinker { p, args, fails, left: ATTEMPTS, changed: false };
    // A smaller second argument can allow a smaller first one, so go round again.
    loop {
        s.changed = false;
        for (i, l) in params.iter().enumerate() {
            s.value(&mut vec![i], l.ty);
        }
        // With one number, the search has already tried the next smaller one.
        let one_number = matches!(params[..], [Local { ty: INT | FLOAT | BOOL, .. }]);
        if !one_number && !s.changed {
            s.pairs();
        }
        if !s.changed || s.left == 0 || one_number {
            return s.args;
        }
    }
}

/// The most Ints for which `Shrinker::pairs` tries every pair.
const PAIRED: usize = 8;

/// Adds the path of every Int that is not zero, until there are too many.
fn int_paths(v: &Value, path: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if out.len() > PAIRED {
        return;
    }
    if matches!(v, Value::Int(n, _) if *n != 0) {
        out.push(path.clone());
    }
    for (i, part) in v.parts().iter().enumerate() {
        path.push(i);
        int_paths(part, path, out);
        path.pop();
    }
}

struct Shrinker<'a, 'f> {
    p: &'a Program,
    args: Vec<Value>,
    fails: &'f mut dyn FnMut(&[Value]) -> bool,
    left: u32,
    changed: bool,
}

impl Shrinker<'_, '_> {
    /// The value at a path: the number of the argument, then of a part, and so on.
    fn at(&mut self, path: &[usize]) -> &mut Value {
        path[1..].iter().fold(&mut self.args[path[0]], |v, i| match v {
            Value::Array(v) | Value::Struct(v) | Value::Enum { fields: v, .. } => &mut v[*i],
            Value::List(items, _) => &mut items.change()[*i],
            other => unreachable!("no parts in {other:?}"),
        })
    }

    fn still_fails(&mut self) -> bool {
        if self.left == 0 {
            return false;
        }
        self.left -= 1;
        let fails = (self.fails)(&self.args);
        self.changed |= fails;
        fails
    }

    /// Puts a value in place and keeps it if the bug is still there.
    fn attempt(&mut self, path: &[usize], new: Value) -> bool {
        let old = std::mem::replace(self.at(path), new);
        let fails = self.still_fails();
        if !fails {
            *self.at(path) = old;
        }
        fails
    }

    fn value(&mut self, path: &mut Vec<usize>, ty: TyId) {
        if self.left == 0 || is_zero(self.at(path)) {
            return;
        }
        match self.at(path) {
            Value::Int(n, _) => {
                let n = *n;
                return self.number(n, |s, n| s.attempt(path, int(n)));
            }
            Value::Float(f, _) => {
                let f = *f;
                return self.float(path, f);
            }
            _ => {}
        }
        if self.attempt(path, zero(self.p, ty)) {
            return;
        }
        if let Value::Text(t, _) = self.at(path) {
            let mut shorter = t.as_str().to_string();
            while shorter.pop().is_some() && !shorter.is_empty() && self.attempt(path, text(shorter.clone())) {}
            if is_tool(self.p) {
                self.characters(path);
            }
            return;
        }
        match self.p.types[ty as usize] {
            Ty::Array { elem, len } => self.elements(path, elem, 0, len as usize),
            Ty::List { elem } => {
                let mut shorter = self.items(path).clone();
                while shorter.pop().is_some() && !shorter.is_empty() && self.attempt(path, list(shorter.clone())) {}
                let mut at = 0;
                while is_tool(self.p) && at < self.items(path).len() {
                    let mut shorter = self.items(path).clone();
                    shorter.remove(at);
                    at += usize::from(!self.attempt(path, list(shorter)));
                }
                let len = self.items(path).len();
                self.elements(path, elem, 0, len);
            }
            Ty::Struct(s) => self.fields(path, &self.p.structs[s as usize].fields),
            Ty::Enum(e) | Ty::Error(e) => {
                let Value::Enum { variant, .. } = *self.at(path) else { unreachable!("an enum") };
                let variants = &self.p.enums[e as usize].variants;
                for (i, v) in variants.iter().enumerate().take(variant as usize).skip(1) {
                    let fields = v.fields.iter().map(|f| zero(self.p, f.ty)).collect();
                    if self.attempt(path, Value::Enum { variant: i as u32, fields }) {
                        return;
                    }
                }
                self.fields(path, &variants[variant as usize].fields);
            }
            _ => {}
        }
    }

    /// Leaves out each character that the bug does not need, from the start. The end alone is
    /// not enough here: a bug at the second line needs what stands before it.
    fn characters(&mut self, path: &[usize]) {
        let mut at = 0;
        while let Value::Text(t, _) = self.at(path) {
            let old = t.as_str();
            let Some(c) = old[at..].chars().next() else { return };
            let shorter = format!("{}{}", &old[..at], &old[at + c.len_utf8()..]);
            if !self.attempt(path, text(shorter)) {
                at += c.len_utf8();
            }
        }
    }

    fn fields(&mut self, path: &mut Vec<usize>, fields: &[FieldDef]) {
        for (i, f) in fields.iter().enumerate() {
            path.push(i);
            self.value(path, f.ty);
            path.pop();
        }
    }

    /// Sets halves of the array or list to zero, then quarters, down to one element. With
    /// one try for each element, a long array would use up all tries.
    fn elements(&mut self, path: &mut Vec<usize>, elem: TyId, from: usize, to: usize) {
        if to - from == 1 {
            path.push(from);
            self.value(path, elem);
            path.pop();
            return;
        }
        let middle = from + (to - from) / 2;
        for (from, to) in [(from, middle), (middle, to)] {
            if self.left == 0 {
                return;
            }
            let zero = zero(self.p, elem);
            let items = self.items(path);
            if items[from..to].iter().all(is_zero) {
                continue;
            }
            if to - from > 1 {
                let old: Vec<Value> = items[from..to].iter_mut().map(|v| std::mem::replace(v, zero.clone())).collect();
                if self.still_fails() {
                    continue;
                }
                self.items(path)[from..to].clone_from_slice(&old);
            }
            self.elements(path, elem, from, to);
        }
    }

    fn items(&mut self, path: &[usize]) -> &mut Vec<Value> {
        match self.at(path) {
            Value::Array(items) => items,
            Value::List(items, _) => items.change(),
            other => unreachable!("not an array or a list: {other:?}"),
        }
    }

    /// Moves two Ints toward zero by the same amount. A bug at `a == b` needs this:
    /// with 7 and 7, no change of one number keeps it.
    fn pairs(&mut self) {
        let mut paths = vec![];
        for (i, v) in self.args.iter().enumerate() {
            int_paths(v, &mut vec![i], &mut paths);
        }
        if paths.len() > PAIRED {
            return;
        }
        for (i, first) in paths.iter().enumerate() {
            for second in &paths[i + 1..] {
                let (a, b) = (self.int_at(first), self.int_at(second));
                if a == 0 || b == 0 || (a < 0) != (b < 0) {
                    continue;
                }
                let smaller = if a.unsigned_abs() < b.unsigned_abs() { a } else { b };
                self.number(smaller, |s, n| {
                    let (old_a, old_b) = (s.int_at(first), s.int_at(second));
                    let by = smaller - n;
                    *s.at(first) = int(a - by);
                    *s.at(second) = int(b - by);
                    let fails = s.still_fails();
                    if !fails {
                        *s.at(first) = int(old_a);
                        *s.at(second) = int(old_b);
                    }
                    fails
                });
            }
        }
    }

    fn int_at(&mut self, path: &[usize]) -> i64 {
        match self.at(path) {
            Value::Int(n, _) => *n,
            other => unreachable!("not an Int: {other:?}"),
        }
    }

    /// Tries zero, then half, then steps that get shorter, down to one step closer
    /// to zero. Single steps alone would never get from 2,000,000,000 to 101.
    fn number(&mut self, mut n: i64, mut attempt: impl FnMut(&mut Self, i64) -> bool) {
        if n == 0 || attempt(self, 0) {
            return;
        }
        let mut step = n / 2;
        while step != 0 && self.left > 0 {
            if attempt(self, n - step) {
                n -= step;
                step = if step.unsigned_abs() > (n / 2).unsigned_abs() { n / 2 } else { step };
            } else {
                step /= 2;
            }
        }
    }

    fn float(&mut self, path: &[usize], f: f64) {
        // Every whole number up to 2^53 is a Float.
        const EXACT: f64 = 9007199254740992.0;
        if self.attempt(path, float(0.0)) {
            return;
        }
        let away = f.trunc() + f.signum();
        for whole in [f.trunc(), away] {
            let is_new = whole != 0.0 && whole.abs() < EXACT;
            if is_new && (whole == f || self.attempt(path, float(whole))) {
                return self.number(whole as i64, |s, n| n != 0 && s.attempt(path, float(n as f64)));
            }
        }
        for digits in 1..4 {
            let short = format!("{f:.digits$}").parse().unwrap_or(f);
            if short == f || self.attempt(path, float(short)) {
                return;
            }
        }
    }
}

// ---------------------------------------------------------------- tokens

// A token is `r1_` and then bytes in hex:
// - two bytes: hash of the parameter types,
// - the values in order, see `Writer`,
// - two bytes: hash of all bytes before them. Zeros at the end are left out, so
//   without this a token that lost its end would silently mean other arguments,
//   and `vet check` would say that the bug is gone.

const PREFIX: &str = "r1_";

/// The most bytes of one text, and the most elements of all lists, in a token. `vet check`
/// never makes so many.
const LONGEST: u64 = 10_000;

/// FNV-1a, folded to 16 bits.
fn hash(bytes: &[u8]) -> [u8; 2] {
    let h = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ *b as u64).wrapping_mul(0x0000_0100_0000_01b3));
    ((h ^ (h >> 16) ^ (h >> 32) ^ (h >> 48)) as u16).to_be_bytes()
}

/// A seed for one function, so its inputs do not depend on the other functions.
pub fn seed_for(seed: u64, name: &str) -> u64 {
    name.bytes().fold(Rng::new(seed).next(), |h, b| Rng::new(h ^ b as u64).next())
}

/// Hash of the parameter types with all their fields and variants. A new field in
/// a struct changes what the bytes of an old token mean.
fn types_hash(p: &Program, func: u32) -> [u8; 2] {
    let mut text = String::new();
    let mut seen = vec![];
    for l in &p.funcs[func as usize].params {
        describe(p, l.ty, &mut seen, &mut text);
        text.push(';');
    }
    hash(text.as_bytes())
}

fn describe(p: &Program, ty: TyId, seen: &mut Vec<TyId>, out: &mut String) {
    let list = |fields: &[FieldDef], seen: &mut Vec<TyId>, out: &mut String| {
        out.push('{');
        for f in fields {
            out.push_str(&f.name);
            out.push(':');
            describe(p, f.ty, seen, out);
            out.push(',');
        }
        out.push('}');
    };
    match p.types[ty as usize] {
        Ty::Array { elem, len } => {
            out.push('[');
            describe(p, elem, seen, out);
            out.push_str(&format!(";{len}]"));
        }
        Ty::List { elem } => {
            out.push_str("list[");
            describe(p, elem, seen, out);
            out.push(']');
        }
        Ty::Struct(_) | Ty::Enum(_) | Ty::Error(_) => {
            out.push_str(&p.type_name(ty));
            // Once is enough. Structs that use a struct twice would double the
            // text at every level.
            if seen.contains(&ty) {
                return;
            }
            seen.push(ty);
            match p.types[ty as usize] {
                Ty::Struct(s) => list(&p.structs[s as usize].fields, seen, out),
                Ty::Enum(e) | Ty::Error(e) => {
                    for v in &p.enums[e as usize].variants {
                        out.push('.');
                        out.push_str(&v.name);
                        list(&v.fields, seen, out);
                    }
                }
                _ => {}
            }
        }
        _ => out.push_str(&p.type_name(ty)),
    }
}

/// An Int is a zigzag varint, a Float is 01 and 8 bytes, `true` is 01, an enum is the
/// number of its variant and then its fields, and a text or a list is a varint with the
/// number of its bytes or elements and then these. The zero of both is the empty one. Any number of zeros in a row
/// is 00 and a varint count; no other value begins with 00.
struct Writer {
    bytes: Vec<u8>,
    /// Zeros that are not written yet.
    zeros: u64,
}

impl Writer {
    fn varint(&mut self, mut n: u64) {
        while n >= 0x80 {
            self.bytes.push(n as u8 | 0x80);
            n >>= 7;
        }
        self.bytes.push(n as u8);
    }

    /// Counts a zero, or gets ready for another value.
    fn is_zero(&mut self, zero: bool) -> bool {
        if zero {
            self.zeros += 1;
        } else if self.zeros > 0 {
            self.bytes.push(0);
            self.varint(self.zeros);
            self.zeros = 0;
        }
        zero
    }

    fn value(&mut self, v: &Value) {
        match v {
            Value::Int(n, _) => {
                if !self.is_zero(*n == 0) {
                    self.varint(((n << 1) ^ (n >> 63)) as u64);
                }
            }
            Value::Float(f, _) => {
                if !self.is_zero(f.to_bits() == 0) {
                    self.bytes.push(1);
                    self.bytes.extend(f.to_bits().to_be_bytes());
                }
            }
            Value::Bool(b, _) => {
                if !self.is_zero(!b) {
                    self.bytes.push(1);
                }
            }
            Value::Text(t, _) => {
                if !self.is_zero(t.as_str().is_empty()) {
                    self.varint(t.as_str().len() as u64);
                    self.bytes.extend(t.as_str().bytes());
                }
            }
            Value::List(items, _) => {
                if !self.is_zero(items.as_slice().is_empty()) {
                    self.varint(items.as_slice().len() as u64);
                }
            }
            Value::Enum { variant, .. } => {
                if !self.is_zero(*variant == 0) {
                    self.varint(*variant as u64);
                }
            }
            Value::Array(_) | Value::Struct(_) | Value::Unit => {}
        }
        v.parts().iter().for_each(|v| self.value(v));
    }
}

/// The replay token of these arguments.
pub fn encode(p: &Program, func: u32, args: &[Value]) -> String {
    let mut w = Writer { bytes: types_hash(p, func).to_vec(), zeros: 0 };
    args.iter().for_each(|v| w.value(v));
    let check = hash(&w.bytes);
    w.bytes.extend(check);
    w.bytes.iter().fold(PREFIX.to_string(), |out, b| out + &format!("{b:02x}"))
}

/// The arguments in a token, or what is wrong with it.
pub fn decode(p: &Program, func: u32, token: &str) -> Result<Vec<Value>, String> {
    let bytes = token_bytes(token)?;
    let f = &p.funcs[func as usize];
    if bytes[..2] != types_hash(p, func) {
        return Err(format!("the parameters of `{}` changed after this token was made; run `vet check` without `--replay` to get a new one", f.name));
    }
    let mut r = Reader { p, bytes: &bytes[2..], zeros: 0, elements: 0 };
    let args = f.params.iter().map(|l| r.value(l.ty)).collect::<Result<_, _>>()?;
    if !r.bytes.is_empty() || r.zeros > 0 {
        return Err(format!("it holds more values than `{}` has parameters", f.name));
    }
    Ok(args)
}

/// The bytes without the last two, which must fit to the others.
fn token_bytes(token: &str) -> Result<Vec<u8>, String> {
    let Some(hex) = token.strip_prefix(PREFIX) else { return Err(format!("it must start with `{PREFIX}`")) };
    if let Some(c) = hex.chars().find(|c| !c.is_ascii_hexdigit()) {
        return Err(format!("{c:?} is not a hex digit"));
    }
    let digits: Vec<u8> = hex.chars().filter_map(|c| c.to_digit(16)).map(|d| d as u8).collect();
    let mut bytes: Vec<u8> = digits.chunks(2).map(|pair| pair.iter().fold(0, |n, d| n << 4 | d)).collect();
    let damaged = "it is damaged or a part is missing; copy the whole token".to_string();
    if digits.len() % 2 != 0 || bytes.len() < 4 {
        return Err(damaged);
    }
    let check = bytes.split_off(bytes.len() - 2);
    if check != hash(&bytes) {
        return Err(damaged);
    }
    Ok(bytes)
}

struct Reader<'a> {
    p: &'a Program,
    bytes: &'a [u8],
    /// Zeros of the current run that are not used yet.
    zeros: u64,
    /// The elements of all lists so far.
    elements: u64,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, String> {
        let (first, rest) = self.bytes.split_first().ok_or("a value is not complete")?;
        self.bytes = rest;
        Ok(*first)
    }

    fn varint(&mut self) -> Result<u64, String> {
        let mut n = 0;
        for shift in (0..64).step_by(7) {
            let b = self.byte()?;
            let part = (b & 0x7f) as u64;
            // The tenth byte has room for one bit.
            if shift == 63 && part > 1 {
                break;
            }
            n |= part << shift;
            if b < 0x80 {
                return Ok(n);
            }
        }
        Err("a number in it is longer than 64 bits".to_string())
    }

    /// True when the next value is zero. After the end, all values are.
    fn zero(&mut self) -> Result<bool, String> {
        if self.zeros == 0 {
            match self.bytes.first() {
                None => return Ok(true),
                Some(0) => {
                    self.byte()?;
                    self.zeros = self.varint()?;
                    if self.zeros == 0 {
                        return Err("it holds an empty run of zeros".to_string());
                    }
                }
                Some(_) => return Ok(false),
            }
        }
        self.zeros -= 1;
        Ok(true)
    }

    /// The byte before a Float, and the value `true`.
    fn one(&mut self) -> Result<(), String> {
        match self.byte()? {
            1 => Ok(()),
            b => Err(format!("it holds {b:02x} where a Float or a Bool needs 00 or 01")),
        }
    }

    fn value(&mut self, ty: TyId) -> Result<Value, String> {
        Ok(match self.p.types[ty as usize] {
            Ty::Int if self.zero()? => int(0),
            Ty::Int => {
                let n = self.varint()?;
                int((n >> 1) as i64 ^ -((n & 1) as i64))
            }
            Ty::Float if self.zero()? => float(0.0),
            Ty::Float => {
                self.one()?;
                let mut bits = 0;
                for _ in 0..8 {
                    bits = bits << 8 | self.byte()? as u64;
                }
                float(f64::from_bits(bits))
            }
            Ty::Bool if self.zero()? => bool_value(false),
            Ty::Bool => {
                self.one()?;
                bool_value(true)
            }
            Ty::Array { elem, len } => {
                let mut items = vec![];
                for _ in 0..len {
                    items.push(self.value(elem)?);
                }
                Value::Array(items)
            }
            Ty::List { .. } if self.zero()? => list(vec![]),
            Ty::List { elem } => {
                let count = self.varint()?;
                self.elements = self.elements.saturating_add(count);
                if self.elements > LONGEST {
                    return Err(format!("it holds lists with {} elements, and the limit is {LONGEST}", self.elements));
                }
                let mut items = vec![];
                for _ in 0..count {
                    items.push(self.value(elem)?);
                }
                list(items)
            }
            Ty::Struct(s) => Value::Struct(self.fields(&self.p.structs[s as usize].fields)?),
            Ty::Enum(e) | Ty::Error(e) => {
                let def = &self.p.enums[e as usize];
                let variant = if self.zero()? { 0 } else { self.varint()? };
                let Some(v) = usize::try_from(variant).ok().and_then(|i| def.variants.get(i)) else {
                    return Err(format!("`{}` has no variant number {variant}", def.name));
                };
                Value::Enum { variant: variant as u32, fields: self.fields(&v.fields)? }
            }
            Ty::Text if self.zero()? => text(String::new()),
            Ty::Text => text(self.text()?),
            Ty::Unit | Ty::Param(_) => unreachable!("no parameter has this type"),
        })
    }

    fn text(&mut self) -> Result<String, String> {
        let count = self.varint()?;
        if count > LONGEST {
            return Err(format!("it holds a text of {count} bytes, and the limit is {LONGEST}"));
        }
        let mut bytes = vec![];
        for _ in 0..count {
            bytes.push(self.byte()?);
        }
        String::from_utf8(bytes).map_err(|_| "it holds a text that is not UTF-8".to_string())
    }

    fn fields(&mut self, fields: &[FieldDef]) -> Result<Vec<Value>, String> {
        fields.iter().map(|f| self.value(f.ty)).collect()
    }
}

/// These tokens have a correct hash and wrong values, which only this file can make.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::Source;

    fn program(params: &str) -> Program {
        let text = format!("enum E {{\n  A,\n  B {{ n: Int }},\n}}\nfn f({params}) {{\n}}\n");
        crate::types::check_types(&crate::parser::parse(&Source::new("t.vet", &text)).unwrap()).unwrap()
    }

    fn read(params: &str, values: &[u8]) -> Result<Vec<Value>, String> {
        let p = program(params);
        let mut bytes = [&types_hash(&p, 0)[..], values].concat();
        bytes.extend(hash(&bytes));
        let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        decode(&p, 0, &format!("r1_{hex}"))
    }

    #[test]
    fn decode_refuses_wrong_values() {
        let run = |n: &[u8]| [&[0u8], n].concat();
        let huge = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01];
        let too_long = [0xff; 11];
        for (params, bytes, message) in [
            ("a: Int", run(&huge), "more values"),
            ("a: [Int; 100000]", run(&huge), "more values"),
            ("a: Int, b: Int", run(&[3]), "more values"),
            ("a: Int, b: Int", run(&[]), "not complete"),
            ("a: Int, b: Int", run(&[0]), "empty run"),
            ("a: Int", vec![2, 2], "more values"),
            ("a: Int", vec![0x80], "not complete"),
            ("a: Int", too_long.to_vec(), "longer than 64 bits"),
            ("a: Int", [&[0xff; 9][..], &[2]].concat(), "longer than 64 bits"),
            ("a: Bool", vec![2], "needs 00 or 01"),
            ("a: Float", vec![2, 0, 0, 0, 0, 0, 0, 0, 0], "needs 00 or 01"),
            ("a: Float", vec![1, 0, 0], "not complete"),
            ("a: E", vec![2], "no variant number 2"),
            ("a: E", huge.to_vec(), "no variant number"),
            ("", vec![1], "more values"),
            ("read a: Text", vec![2, b'a'], "not complete"),
            ("read a: Text", vec![1, 0xff], "not UTF-8"),
            ("read a: Text", vec![1, 0xc3], "not UTF-8"),
            ("read a: Text", [&[0x91, 0x4e][..], &[b'a'; 10_001]].concat(), "the limit is 10000"),
            ("read a: Text", huge.to_vec(), "the limit is 10000"),
            ("read a: Text", vec![1, b'a', b'b'], "more values"),
            ("read a: List<Int>", vec![1, 2, 2], "more values"),
            ("read a: List<Int>", vec![2, 0x80], "not complete"),
            ("read a: List<Int>", vec![0x91, 0x4e], "the limit is 10000"),
            ("read a: List<Int>", huge.to_vec(), "the limit is 10000"),
            // 200 lists with 100 elements.
            ("read a: List<List<Int>>", [&[0xc8, 0x01][..], &[[100, 0, 100]; 200].concat()].concat(), "the limit is 10000"),
        ] {
            let e = read(params, &bytes).expect_err(params);
            assert!(e.contains(message), "{params} {bytes:?}: {e}");
        }
        assert!(read("a: Int, b: Int", &run(&[1])).is_ok());
        assert!(matches!(read("a: Int", &huge).as_deref(), Ok([Value::Int(i64::MIN, _)])));
        assert!(read("read a: Text", &[&[0x90, 0x4e][..], &[b'a'; 10_000]].concat()).is_ok());
        assert!(matches!(read("read a: List<Int>", &[0x90, 0x4e]).as_deref(), Ok([Value::List(items, _)]) if items.as_slice().len() == 10_000));
    }

    /// All lengths come, a token keeps them, and a smaller input is shorter.
    #[test]
    fn lists_as_inputs() {
        let p = program("read a: List<Int>, take b: List<List<Text>>, n: Int");
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, Rng::new(1));
        let mut lengths = [false; 5];
        for _ in 0..200 {
            let args = inputs.args(0, Range::Small, false);
            let back = decode(&p, 0, &encode(&p, 0, &args)).unwrap();
            assert!(args.iter().zip(&back).all(|(a, b)| a.same(b)), "{args:?} {back:?}");
            lengths[args[0].parts().len()] = true;
        }
        assert_eq!(lengths, [true; 5]);

        let numbers = |n: &[i64]| list(n.iter().map(|n| int(*n)).collect());
        let words = list(vec![list(vec![]), list(vec![text("ab".to_string()), text("b".to_string())])]);
        let needs = &mut |args: &[Value]| args[0].parts().len() > 1 && args[1].parts().iter().any(|l| !l.parts().is_empty());
        let small = shrink(&p, 0, vec![numbers(&[7, 8, 9, 10]), words, int(3)], needs);
        assert!(small[0].same(&numbers(&[0, 0])) && small[1].same(&list(vec![list(vec![]), list(vec![text(String::new())])])) && is_zero(&small[2]), "{small:?}");
    }

    /// Each level would double the input without `MOST_VALUES`.
    #[test]
    fn deep_lists_stay_small() {
        let p = program(&format!("read a: {}Int{}", "List<".repeat(60), ">".repeat(60)));
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, Rng::new(1));
        for _ in 0..50 {
            let args = inputs.args(0, Range::Small, false);
            assert!(args[0].full_size() < 100_000);
            assert!(decode(&p, 0, &encode(&p, 0, &args)).is_ok());
        }
    }

    /// An array can repeat its first element, and the copies count too: five levels of them
    /// would have 10 billion lists.
    #[test]
    fn repeated_lists_stay_small() {
        let p = program(&format!("read a: {}Int{}", "[List<".repeat(5), ">; 100]".repeat(5)));
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, Rng::new(5));
        for _ in 0..200 {
            let args = inputs.args(0, Range::Small, false);
            assert!(args[0].full_size() < 100_000, "{}", args[0].full_size());
            assert!(decode(&p, 0, &encode(&p, 0, &args)).is_ok());
        }
    }

    #[test]
    fn texts_survive_a_token() {
        let p = program("read a: Text, n: Int, take b: Text, read c: Text");
        let args = vec![text("é \0\n".to_string()), int(0), text(String::new()), text("b".repeat(200))];
        let back = decode(&p, 0, &encode(&p, 0, &args)).unwrap();
        assert!(back.len() == 4 && args.iter().zip(&back).all(|(a, b)| a.same(b)), "{back:?}");
    }

    #[test]
    fn texts_get_shorter() {
        let p = program("read a: Text");
        let has_b = &mut |args: &[Value]| matches!(&args[0], Value::Text(t, _) if t.as_str().contains('b'));
        let small = shrink(&p, 0, vec![text("a béa".to_string())], has_b);
        assert!(small[0].same(&text("a b".to_string())), "{small:?}");
    }

    /// A text at each place inside a value: a field, a payload and an element.
    #[test]
    fn texts_inside_other_types() {
        let source = "struct User {\n  name: Text,\n  age: Int,\n}\nenum State {\n  Empty,\n  Named { name: Text, on: Bool },\n}\nstruct All {\n  users: [User; 2],\n  state: State,\n  words: [Text; 3],\n}\nfn f(read a: All) {\n}\n";
        let p = crate::types::check_types(&crate::parser::parse(&Source::new("t.vet", source)).unwrap()).unwrap();
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, Rng::new(1));
        let texts = |v: &Value| v.parts().iter().map(Value::text_bytes).collect::<Vec<_>>();
        let mut most = vec![0; 3];
        for _ in 0..200 {
            let args = inputs.args(0, Range::Small, false);
            let back = decode(&p, 0, &encode(&p, 0, &args)).unwrap();
            assert!(args[0].same(&back[0]), "{args:?} {back:?}");
            most = most.into_iter().zip(texts(&args[0])).map(|(a, b)| a.max(b)).collect();
        }
        assert!(most.iter().all(|n| *n > 8), "each place gets a text: {most:?}");

        // Only the texts that the bug needs stay, and each is as short as it can be.
        let args = loop {
            let args = inputs.args(0, Range::Small, false);
            if texts(&args[0]).iter().all(|n| *n > 8) {
                break args;
            }
        };
        let needs = &mut |args: &[Value]| {
            let [users, state, words] = args[0].parts() else { panic!() };
            users.parts()[1].text_bytes() > 0 && state.text_bytes() > 0 && words.parts()[2].text_bytes() > 0
        };
        let has_all = needs(&args);
        let small = if has_all { shrink(&p, 0, args, needs) } else { panic!("choose another seed: {args:?}") };
        assert_eq!(texts(&small[0]).iter().filter(|n| **n > 2).count(), 0, "{small:?}");
        let [users, state, words] = small[0].parts() else { panic!() };
        assert!(is_zero(&users.parts()[0]) && is_zero(&words.parts()[0]) && is_zero(&words.parts()[1]) && is_zero(&state.parts()[1]), "{small:?}");
    }

    #[test]
    fn drawn_texts_have_all_lengths_and_characters() {
        let p = program("read a: Text");
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, Rng::new(1));
        let (mut lengths, mut characters) = ([false; 9], std::collections::BTreeSet::new());
        for _ in 0..500 {
            let Value::Text(t, _) = inputs.args(0, Range::Small, false).remove(0) else { panic!() };
            lengths[t.as_str().chars().count()] = true;
            characters.extend(t.as_str().chars());
        }
        assert_eq!((lengths, characters.into_iter().collect::<String>()), ([true; 9], " abé".to_string()));
    }
}
