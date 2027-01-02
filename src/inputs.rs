// Generated inputs for `vet check`: random arguments for a function, a smaller
// form of arguments that show a bug, and the replay token that holds arguments
// as text.
//
// Called by: `verify.rs`, `skip.rs` (`Literals`, which its index keeps), and the tests that
// compare the interpreter with native code (Task 8).
// Depends on: `typed.rs` (the types and the literals of a program), `value.rs`, `map.rs`,
// `remember.rs` (numbers in an index), and `keys.rs` for the value that a function with `wait_byte` has
// behind its arguments.
//
// Constraints:
// - The same program and seed give the same values on every computer. So there is
//   no clock, no `HashMap` order and no hash function of the standard library.
// - A token is input from outside. `decode` never trusts a count: it asks for one
//   value after the other, as many as the types need, and `LONGEST` limits texts and
//   lists. So a few bytes cannot make it use all memory.
// - The inputs of a function depend only on the seed, its name, its source, the source of the
//   functions that it calls itself, the types and constants named there, and the arguments
//   that it got while the examples ran. `vet check` remembers the result of a function
//   (`remember.rs`), so a change anywhere else must leave its inputs as they were.
//   So nothing here may ask for more of the program, not even how many functions it has. A
//   text that only a caller names is not among the inputs. An `example` with it gives it, or
//   for a function that prints, which can have no `example`, one of `main` that reaches it.
//   Examples of another file do not count, because a file must not depend on its users.
//   See `Literals` and `tests/remember.rs`.
// - A function without a text or a list in its parameters keeps its inputs between versions,
//   so that its reports stay the same. They changed once, when the literals of the whole
//   program went. `Inputs::lengths` is empty for it, and only that decides
//   (`Inputs::number`). Everything new must ask the same.
// - A list has at most 12 elements, seldom 101, and a list inside it at most 4. Lists of
//   lists would still grow without end, so an input with `MOST_VALUES` values gets only
//   empty lists after that. Copies count too.
// - Texts and lists are drawn before the numbers, because a number is often a position in
//   one of them.
// - A map has as many entries as a list has elements. Independent keys are almost never equal, so
//   about half of the values with the type of a key are a key of this input, and a third of the
//   keys are such a value (`known_key`, `key`). Without a map in the parameters this draws nothing.
// - Only `Entries` makes a map, so equal keys meet. Nothing here waits for a new key: an enum has
//   few. No map here has a hole, so the entry `i` is at `2 * i` and `2 * i + 1` in `Value::parts`.
// - A generated Float is finite and inside the 32-bit range in both ranges. A nan
//   or 1e300 would break nearly every `to_int` and every contract on a Float, as
//   the 64-bit limits do for `a + b`. For overflow there is a warning; for these
//   there is none, so the reports would be false alarms.
// - `verify.rs` gives the arguments that calls got while the examples ran. They are
//   inputs with a right form, and a part of the inputs are variants of them (`varied`).
// - `verify.rs` asks for related numbers in half of the rounds (`Inputs::args`).
//   `draw` never relates them.
// - A number of a limited type is inside its limit in each input: in a new one (`limited`, `repair`),
//   in a smaller one (`Shrinker::still_fails`) and in one from a token (`Reader::value`). `fits` asks
//   the same for a whole input. The limit comes from the program when a number is drawn and is in
//   no list of literals, so only functions with a limited type have other inputs because of it.
// - The functions here recurse over types, which have at most 200 levels.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::sync::Arc;

use crate::keys;
use crate::lexer::Span;
use crate::limits::LimitDef;
use crate::map::Entries;
use crate::remember::{self, write_small};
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

fn map(entries: Entries) -> Value {
    Value::Map(Arc::new(entries), NOWHERE)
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

    pub(crate) fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }

    /// A number from `low` to `high`, both included.
    pub(crate) fn between(&mut self, low: i64, high: i64) -> i64 {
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

/// Whether `is_right` holds for each Int of a value of this type, with its limit if it has one.
/// `UNKNOWN` is for a value without a type, such as the keys of a run.
fn all_ints(p: &Program, ty: TyId, v: &Value, is_right: &dyn Fn(i64, Option<&LimitDef>) -> bool) -> bool {
    let fields = |fields: &[FieldDef]| fields.iter().zip(v.parts()).all(|(f, v)| all_ints(p, f.ty, v, is_right));
    match (v, p.types.get(ty as usize)) {
        (Value::Int(n, _), _) => is_right(*n, p.limit(ty)),
        (Value::Map(map, _), Some(Ty::Map { key, value })) => map.iter().all(|(k, v)| all_ints(p, *key, k, is_right) && all_ints(p, *value, v, is_right)),
        (_, Some(Ty::List { elem } | Ty::Array { elem, .. })) => v.parts().iter().all(|v| all_ints(p, *elem, v, is_right)),
        (_, Some(Ty::Struct(s))) => fields(&p.structs[*s as usize].fields),
        (Value::Enum { variant, .. }, Some(Ty::Enum(e) | Ty::Error(e))) => fields(&p.enums[*e as usize].variants[*variant as usize].fields),
        _ => v.parts().iter().all(|v| all_ints(p, UNKNOWN, v, is_right)),
    }
}

fn all_ints_of(p: &Program, func: u32, args: &[Value], is_right: &dyn Fn(i64, Option<&LimitDef>) -> bool) -> bool {
    let params = &p.funcs[func as usize].params;
    args.iter().enumerate().all(|(i, v)| all_ints(p, params.get(i).map_or(UNKNOWN, |l| l.ty), v, is_right))
}

/// True when the arguments hold an Int outside the 32-bit range (ruling P20). A number of a type
/// with two limits does not count: who wrote the limits says that such a number comes. A short
/// range at an end of an Int, as of `self < -9223372036854775806`, has two limits as well.
pub fn is_wide(p: &Program, func: u32, args: &[Value]) -> bool {
    let has_two_ends = |l: &LimitDef| l.low > i64::MIN && l.high < i64::MAX || l.high.abs_diff(l.low) <= u64::from(u32::MAX);
    !all_ints_of(p, func, args, &|n, limit| is_small(n) || limit.is_some_and(has_two_ends))
}

/// Whether each number is inside the limit of its type. Nothing may run a function with other
/// arguments: no check in the program would find them.
pub fn fits(p: &Program, func: u32, args: &[Value]) -> bool {
    all_ints_of(p, func, args, &|n, limit| limit.is_none_or(|l| l.holds(n)))
}

/// Whether a parameter is or holds a limited value, so that `fits` has something to do.
pub fn has_limits(p: &Program, func: u32) -> bool {
    !p.limits.is_empty() && p.funcs[func as usize].params.iter().any(|l| holds_limit(p, l.ty))
}

fn holds_limit(p: &Program, ty: TyId) -> bool {
    !p.limits.is_empty() && p.inside(ty).into_iter().any(|ty| p.limit(ty).is_some())
}

/// Puts the closest number inside its limit in place of each other one.
fn repair(p: &Program, ty: TyId, v: &mut Value) {
    match (v, p.types[ty as usize]) {
        (Value::Int(n, _), Ty::Limited(l)) => *n = p.limits[l as usize].near(*n),
        (Value::Array(parts), Ty::Array { elem, .. }) => parts.iter_mut().for_each(|v| repair(p, elem, v)),
        (Value::Struct(parts), Ty::Struct(s)) => parts.iter_mut().zip(&p.structs[s as usize].fields).for_each(|(v, f)| repair(p, f.ty, v)),
        (Value::Enum { variant, fields }, Ty::Enum(e) | Ty::Error(e)) => {
            fields.iter_mut().zip(&p.enums[e as usize].variants[*variant as usize].fields).for_each(|(v, f)| repair(p, f.ty, v));
        }
        // `ints_of` changes nothing in lists and maps.
        _ => {}
    }
}

// ---------------------------------------------------------------- literals

#[derive(Clone, Default)]
struct Pool {
    ints: Vec<i64>,
    floats: Vec<f64>,
}

impl Pool {
    fn add(&mut self, other: &Pool) {
        self.ints.extend(&other.ints);
        self.floats.extend(&other.floats);
    }

    fn sort(&mut self) {
        self.ints.sort_unstable();
        self.ints.dedup();
        self.floats.sort_unstable_by(f64::total_cmp);
        self.floats.dedup_by(|a, b| a.to_bits() == b.to_bits());
    }
}

/// The texts and characters that a source names. Generated texts are made of them.
#[derive(Clone, Default)]
struct Words<'a> {
    texts: Vec<&'a str>,
    chars: Vec<char>,
}

impl<'a> Words<'a> {
    fn add(&mut self, other: &Words<'a>) {
        self.texts.extend_from_slice(&other.texts);
        self.chars.extend(&other.chars);
    }

    /// They name a digit such as '0', so the code probably reads numbers from texts.
    fn read_digits(&self) -> bool {
        self.chars.iter().any(char::is_ascii_digit)
    }

    fn sort(&mut self) {
        self.texts.sort_unstable();
        self.texts.dedup();
        self.chars.sort_unstable();
        self.chars.dedup();
    }
}

/// The literals for the inputs of each declared function. A rare case usually has its number
/// or its text in the source, and most of all in the function under test.
///
/// Each entry is only for the source of that function. `Inputs::new` joins those of the
/// functions that it calls itself, for one function at a time: with 5,000 callers of a
/// function with 5,000 texts, all of them together need more than 1 GB.
pub struct Literals<'a> {
    own: Vec<Pool>,
    words: Vec<Words<'a>>,
    /// The numbers in the contracts.
    limits: Vec<Vec<i64>>,
    called: Vec<BTreeSet<u32>>,
}

/// The most bytes of a text literal that is used as an input. A longer one is a message.
const LONGEST_LITERAL: usize = 20;

/// Whether a parameter is or holds a text, a list or a map.
pub fn has_owned_input(p: &Program, func: u32) -> bool {
    p.funcs[func as usize].params.iter().any(|l| p.is_owned(l.ty))
}

/// The types of the keys of all maps in these types, and the types inside those keys.
fn key_types(p: &Program, types: impl Iterator<Item = TyId>) -> Vec<TyId> {
    let mut found = vec![];
    for ty in types.filter(|ty| p.is_owned(*ty)) {
        let keys = p.inside(ty).into_iter().filter_map(|ty| p.map_parts(ty));
        found.extend(keys.flat_map(|(key, _)| p.inside(key)));
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// The texts and characters of each function. A character literal is an Int in the typed
/// tree, so the source tells them apart.
fn words<'a>(p: &'a Program) -> Vec<Words<'a>> {
    let mut own = vec![Words::default(); p.declared as usize];
    let is_char = |span: Span| p.text.as_bytes().get(span.start as usize) == Some(&b'\'') || p.const_at(span).is_some_and(|(_, c)| c.is_char);
    let mut add = |span: Span, t: Option<&'a String>, n: Option<i64>| {
        let Some(func) = p.function_at(span) else { return };
        let words = &mut own[func as usize];
        words.texts.extend(t.filter(|t| !t.is_empty() && t.len() <= LONGEST_LITERAL).map(String::as_str));
        words.chars.extend(n.filter(|_| is_char(span)).and_then(|n| char::from_u32(n as u32)));
    };
    let mut patterns: Vec<&TPattern> = vec![];
    for e in &p.exprs {
        match &e.kind {
            TExprKind::Text(t) => add(e.span, Some(t), None),
            TExprKind::Int(n) => add(e.span, None, Some(*n)),
            TExprKind::Match { arms, .. } => patterns.extend(arms.iter().map(|a| &a.pat)),
            _ => {}
        }
    }
    for s in &p.stmts {
        if let TStmtKind::Match { arms, .. } = &s.kind {
            patterns.extend(arms.iter().map(|a| &a.pat));
        }
    }
    for pat in patterns.into_iter().flat_map(TPattern::sides) {
        match &pat.kind {
            TPatternKind::Text(t) => add(pat.span, Some(t), None),
            TPatternKind::Int(n) => add(pat.span, None, Some(*n)),
            _ => {}
        }
    }
    own
}

/// The numbers in the `requires` and `ensures` of each function. They are the limits that a
/// caller must reach to break the rule, and the caller often does not name them.
fn limits(p: &Program) -> Vec<Vec<i64>> {
    let mut found = vec![vec![]; p.declared as usize];
    for e in &p.exprs {
        let numbers = match e.kind {
            TExprKind::Int(n) => vec![n],
            TExprKind::Builtin { func: Builtin::From, .. } => numbers_of_question(p.asked_limit(e.ty)),
            _ => continue,
        };
        let Some(func) = p.function_at(e.span) else { continue };
        let f = &p.funcs[func as usize];
        if f.requires.iter().chain(&f.ensures).any(|c| c.span.start <= e.span.start && e.span.end <= c.span.end) {
            found[func as usize].extend(numbers);
        }
    }
    found
}

/// The numbers of `Month.from(n)`, as both answers need an input. The literals of a condition such as
/// `self % 1000 == self / 1000` can all be outside, so the known numbers that are inside come too,
/// and the real ends.
fn numbers_of_question(limit: &LimitDef) -> Vec<i64> {
    let ends = [limit.low, limit.high].into_iter().filter(|n| ![i64::MIN, i64::MAX].contains(n));
    let samples = limit.samples().iter().copied().step_by(limit.samples().len() / 4 + 1);
    limit.literals().into_iter().chain(ends).chain(samples).collect()
}

impl<'a> Literals<'a> {
    pub fn new(p: &'a Program) -> Literals<'a> {
        let mut own = vec![Pool::default(); p.declared as usize];
        let mut add = |span: Span, n: Option<i64>, f: Option<f64>| {
            if let Some(func) = p.function_at(span) {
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
                // A number that goes into a limited type must reach both sides of each end.
                TExprKind::Limit { of, .. } => p.limit(*of).into_iter().flat_map(LimitDef::literals).for_each(|n| add(e.span, Some(n), None)),
                TExprKind::Builtin { func: Builtin::From, .. } => numbers_of_question(p.asked_limit(e.ty)).into_iter().for_each(|n| add(e.span, Some(n), None)),
                // The first index that is too large is a number of the program too.
                TExprKind::Index { base, .. } => add(e.span, array_len(*base), None),
                TExprKind::Builtin { func: Builtin::Len, args } => add(e.span, array_len(args[0]), None),
                TExprKind::Match { arms, .. } => arms.iter().flat_map(|a| a.pat.sides()).for_each(|p| add(p.span, pattern(p), None)),
                _ => {}
            }
        }
        for s in &p.stmts {
            if let TStmtKind::Match { arms, .. } = &s.kind {
                arms.iter().flat_map(|a| a.pat.sides()).for_each(|p| add(p.span, pattern(p), None));
            }
        }
        own.iter_mut().for_each(Pool::sort);
        let mut words = words(p);
        words.iter_mut().for_each(Words::sort);
        Literals { own, words, limits: limits(p), called: called(p) }
    }

    /// The declared functions that this one calls itself.
    pub(crate) fn called_by(&self, func: u32) -> Vec<u32> {
        self.called[func as usize].iter().copied().collect()
    }

    /// The literals of one function for an index, so that its source is not needed again.
    pub(crate) fn write(&self, func: u32) -> Vec<u8> {
        let (Pool { ints, floats }, Words { texts, chars }) = (&self.own[func as usize], &self.words[func as usize]);
        let mut out = vec![];
        write_small(ints.len() as u64, &mut out);
        // Also -1 is a small number.
        ints.iter().for_each(|n| write_small((n << 1 ^ n >> 63) as u64, &mut out));
        write_small(floats.len() as u64, &mut out);
        floats.iter().for_each(|f| out.extend(f.to_bits().to_le_bytes()));
        write_small(chars.len() as u64, &mut out);
        chars.iter().for_each(|c| write_small(u64::from(*c), &mut out));
        write_small(texts.len() as u64, &mut out);
        for text in texts {
            write_small(text.len() as u64, &mut out);
            out.extend(text.as_bytes());
        }
        out
    }

    /// Gives a function what `write` wrote. `None` if this cannot be right.
    pub(crate) fn read(&mut self, func: u32, bytes: &'a [u8]) -> Option<()> {
        let mut r = remember::Reader(bytes);
        let ints = (0..r.small()?).map(|_| r.small().map(|n| (n >> 1) as i64 ^ -((n & 1) as i64))).collect::<Option<_>>()?;
        let floats = (0..r.small()?).map(|_| r.long().map(f64::from_bits)).collect::<Option<_>>()?;
        let chars = (0..r.small()?).map(|_| r.small().and_then(|c| char::from_u32(u32::try_from(c).ok()?))).collect::<Option<_>>()?;
        let texts = (0..r.small()?).map(|_| r.small().and_then(|size| std::str::from_utf8(r.bytes(size as usize)?).ok())).collect::<Option<_>>()?;
        (self.own[func as usize], self.words[func as usize]) = (Pool { ints, floats }, Words { texts, chars });
        r.0.is_empty().then_some(())
    }
}

/// The declared functions that each one calls itself, also in its contracts and examples.
fn called(p: &Program) -> Vec<BTreeSet<u32>> {
    let mut called = vec![BTreeSet::new(); p.declared as usize];
    for e in &p.exprs {
        let (TExprKind::Call { func, .. }, Some(by)) = (&e.kind, p.function_at(e.span)) else { continue };
        // A copy for other types has the source of its declared function.
        called[by as usize].extend(p.function_at(p.funcs[*func as usize].span));
    }
    called
}

// ---------------------------------------------------------------- drawing

/// One random value of a type, with the literals of the whole program.
pub fn draw(p: &Program, ty: TyId, range: Range, rng: &mut Rng) -> Value {
    let literals = Literals::new(p);
    let (mut pool, mut words) = (Pool::default(), Words::default());
    literals.own.iter().for_each(|own| pool.add(own));
    literals.words.iter().for_each(|own| words.add(own));
    pool.sort();
    words.sort();
    let turns = [rng.below(1 << 32) as usize; 3];
    let mut inputs = Inputs::with(p, (pool.clone(), words.clone()), (pool, words), &[], Rng::new(rng.next()));
    inputs.turns = turns;
    inputs.key_types = key_types(p, [ty].into_iter());
    inputs.value(ty, range)
}

/// The source of all inputs of one function.
pub struct Inputs<'a> {
    p: &'a Program,
    /// The numbers of the function, and those in the contracts of the functions it calls itself.
    own: Pool,
    /// All literals of the function and of those functions, and never more: see the header.
    near: Pool,
    own_words: Words<'a>,
    near_words: Words<'a>,
    /// Arguments that calls of the function got while the examples ran, and the number of the
    /// next one to use.
    examples: &'a [Vec<Value>],
    turn: usize,
    /// The next literal of `own` to use, for each range. Taking turns uses every
    /// literal, and random choice can miss one.
    turns: [usize; 3],
    /// The Ints of this input can repeat each other.
    is_related: bool,
    /// The Ints of a related input so far.
    earlier: Vec<i64>,
    /// The number of values in this input so far.
    made: u32,
    /// The lengths of the texts and lists of this input so far, and some of its texts.
    lengths: Vec<i64>,
    texts: Vec<String>,
    /// How many lists and maps are around the value.
    depth: u32,
    /// See `key_types`. Empty for a function without a map, and then the next three stay empty.
    key_types: Vec<TyId>,
    /// The keys of this input so far and what is inside them, and other values of `key_types`.
    keys: Vec<Known>,
    others: Vec<Known>,
    /// The place in `keys` behind the value that `known_key` took last in this input.
    next_key: Option<usize>,
    /// The value is a part of a key.
    is_in_key: bool,
    rng: Rng,
}

/// The values in one input after which every list and map is empty.
const MOST_VALUES: u32 = 5_000;

/// The most values in `Inputs::keys` and in `Inputs::others`, because each choice looks at all.
const MOST_KNOWN: usize = 64;

/// A value in `Inputs::keys` or `Inputs::others`, and whether it is a field of the one before.
type Known = (TyId, Value, bool);

/// Adds a value to `Inputs::keys` or `Inputs::others`. The fields of a key count too: a function
/// can get `x` and `y` and look for `Point { x: x, y: y }`.
fn add_known(p: &Program, known: &mut Vec<Known>, ty: TyId, v: &Value, is_field: bool) {
    if known.len() >= MOST_KNOWN {
        return;
    }
    known.push((ty, v.clone(), is_field));
    if let Ty::Struct(s) = p.types[ty as usize] {
        p.structs[s as usize].fields.iter().zip(v.parts()).for_each(|(f, v)| add_known(p, known, f.ty, v, true));
    }
}

/// The most texts of one input that later ones can repeat.
const MOST_TEXTS: usize = 8;

/// The longest list whose length comes from a literal of the program.
const LONGEST_FROM_LITERAL: i64 = 100;

/// Ordinary characters of names, numbers, lines and options. `é` has two bytes, which shows
/// a program that takes bytes for characters.
const COMMON: [char; 16] = ['a', 'a', 'b', 'z', 'A', 'Z', '0', '1', '9', ' ', ' ', '\n', '\t', '-', ',', 'é'];

/// One of the values of this type, if there is one.
fn pick_known(rng: &mut Rng, known: &[Known], ty: TyId) -> Option<Value> {
    let found: Vec<&Value> = known.iter().filter(|(t, ..)| *t == ty).map(|(_, v, _)| v).collect();
    (!found.is_empty()).then(|| rng.pick(&found).clone())
}

/// The first number, text or variant that differs decides.
fn order(a: &Value, b: &Value) -> Ordering {
    match (a, b) {
        (Value::Int(a, _), Value::Int(b, _)) => a.cmp(b),
        (Value::Float(a, _), Value::Float(b, _)) => a.total_cmp(b),
        (Value::Bool(a, _), Value::Bool(b, _)) => a.cmp(b),
        (Value::Text(a, _), Value::Text(b, _)) => a.as_str().cmp(b.as_str()),
        (Value::Enum { variant: v, .. }, Value::Enum { variant: w, .. }) if v != w => v.cmp(w),
        _ => a.parts().iter().zip(b.parts()).map(|(a, b)| order(a, b)).find(|o| o.is_ne()).unwrap_or_else(|| a.parts().len().cmp(&b.parts().len())),
    }
}

/// Every Int of a value in order, without those in lists and maps.
fn ints_of<'v>(v: &'v mut Value, out: &mut Vec<&'v mut i64>) {
    match v {
        Value::Int(n, _) => out.push(n),
        Value::Array(parts) | Value::Struct(parts) | Value::Enum { fields: parts, .. } => parts.iter_mut().for_each(|v| ints_of(v, out)),
        _ => {}
    }
}

impl<'a> Inputs<'a> {
    /// `examples` holds arguments of the function that came from examples of the program.
    pub fn new(p: &'a Program, literals: &Literals<'a>, func: u32, examples: &'a [Vec<Value>], rng: Rng) -> Inputs<'a> {
        let (mut own, words) = (literals.own[func as usize].clone(), literals.words[func as usize].clone());
        let (mut near, mut near_words) = (own.clone(), words.clone());
        for called in literals.called[func as usize].iter().map(|c| *c as usize) {
            near.add(&literals.own[called]);
            near_words.add(&literals.words[called]);
            own.ints.extend(&literals.limits[called]);
        }
        own.sort();
        near.sort();
        near_words.sort();
        let key_types = key_types(p, p.funcs[func as usize].params.iter().map(|l| l.ty));
        Inputs { key_types, ..Inputs::with(p, (own, words), (near, near_words), examples, rng) }
    }

    fn with(p: &'a Program, own: (Pool, Words<'a>), near: (Pool, Words<'a>), examples: &'a [Vec<Value>], rng: Rng) -> Inputs<'a> {
        Inputs {
            p,
            own: own.0,
            near: near.0,
            own_words: own.1,
            near_words: near.1,
            examples,
            turn: 0,
            turns: [0; 3],
            is_related: false,
            earlier: vec![],
            made: 0,
            lengths: vec![],
            texts: vec![],
            depth: 0,
            key_types: vec![],
            keys: vec![],
            others: vec![],
            next_key: None,
            is_in_key: false,
            rng,
        }
    }

    /// Arguments for the function, and behind them the keys of the run if it waits for some. They
    /// come last, so a function that waits for none has the inputs that it always had.
    pub fn args(&mut self, func: u32, range: Range, is_related: bool) -> Vec<Value> {
        let mut args = self.arguments(func, range, is_related);
        if self.p.funcs[func as usize].waits {
            args.push(keys::drawn(&mut self.rng, &self.near.ints, range));
        }
        args
    }

    /// One value for each parameter.
    ///
    /// Two parameters that name the same thing are a common bug, as in
    /// `transfer(bank, from, to, cents)` with `from == to`, and independent numbers
    /// are almost never equal. So in a related input every Int parameter is often one
    /// shared number, and an Int inside a value often repeats an earlier one.
    ///
    /// The caller asks for that in only half of the rounds. `requires` lets equal
    /// numbers through more easily than different ones, so in every round they would
    /// push out the inputs with different numbers.
    fn arguments(&mut self, func: u32, range: Range, is_related: bool) -> Vec<Value> {
        self.is_related = is_related;
        self.earlier.clear();
        self.made = 0;
        self.lengths.clear();
        self.texts.clear();
        self.keys.clear();
        self.others.clear();
        self.next_key = None;
        let params = &self.p.funcs[func as usize].params;
        if !self.examples.is_empty() && self.rng.below(5) == 0 {
            return self.variant(params, range);
        }
        let mut args = vec![Value::Unit; params.len()];
        for (arg, l) in args.iter_mut().zip(params).filter(|(_, l)| self.p.is_owned(l.ty)) {
            *arg = self.value(l.ty, range);
        }
        let shared = if is_related && self.rng.below(3) < 2 { Some(self.shared_number(range)) } else { None };
        for (arg, l) in args.iter_mut().zip(params).filter(|(_, l)| !self.p.is_owned(l.ty)) {
            *arg = match shared {
                Some(n) if l.ty == INT => int(n),
                _ => self.value(l.ty, range),
            };
        }
        args
    }

    /// The number of all Int parameters in many related inputs. It is often a key too.
    fn shared_number(&mut self, range: Range) -> i64 {
        match self.known_key(INT) {
            Some(Value::Int(n, _)) => n,
            _ => self.number(range),
        }
    }

    /// An Int that can depend on the texts, lists and maps of this input: a position in one of
    /// them, or a character of a text. Without any of these it is `int`.
    fn number(&mut self, range: Range) -> i64 {
        if self.lengths.is_empty() {
            return self.int(range);
        }
        match self.rng.below(24) {
            0..=7 => {
                let len = self.rng.pick(&self.lengths);
                // Both ends, because a wrong comparison shows there and most callers start at 0.
                match self.rng.below(5) {
                    0 => len,
                    1 => len - 1,
                    2 => 0,
                    _ => self.rng.between(0, len),
                }
            }
            8 if !self.texts.is_empty() => {
                let chars: Vec<char> = self.earlier_text().chars().collect();
                if chars.is_empty() { 0 } else { self.rng.pick(&chars) as i64 }
            }
            _ => self.int(range),
        }
    }

    /// A number inside the limit: an end, a number beside an end or beside a number of the
    /// condition, any number between the ends, a literal of the function, or one that `number` gives
    /// for any Int.
    fn limited(&mut self, limit: &LimitDef, range: Range) -> i64 {
        // A type such as `self >= 0` has numbers of 64 bits, but the small inputs must have none.
        let most = match range {
            Range::Full => i64::MAX,
            Range::Small => i32::MAX as i64,
            Range::Tiny => TINY,
        };
        let (mut low, mut high) = (limit.low.max(-most - 1), limit.high.min(most));
        if low > high {
            (low, high) = (limit.low, limit.high);
        }
        let n = match self.rng.below(10) {
            _ if self.is_related && !self.earlier.is_empty() && self.rng.below(2) == 0 => self.rng.pick(&self.earlier),
            // The choices above take the place of half of the others, so the literals need their own.
            8 | 9 if range == Range::Tiny => self.tiny_literal(),
            8 | 9 => self.near_int(range),
            0 | 1 => self.rng.pick(&[low, high]),
            2 => self.rng.pick(&[low.saturating_add(1), high.saturating_sub(1)]),
            3 if !limit.samples().is_empty() => self.rng.pick(limit.samples()),
            3 => {
                let numbers = limit.literals();
                self.rng.pick(&numbers).saturating_add(self.rng.between(-1, 1))
            }
            4 | 5 => self.rng.between(low, high),
            _ => self.number(range),
        };
        let n = limit.near(n.clamp(low, high));
        if self.is_related {
            self.earlier.push(n);
        }
        n
    }

    // ------------------------------------------------------------ variants of examples

    /// The next arguments of an example with one or two changes.
    fn variant(&mut self, params: &[Local], range: Range) -> Vec<Value> {
        let mut args = self.examples[self.turn % self.examples.len()].clone();
        self.turn += 1;
        for (arg, l) in args.iter().zip(params) {
            match arg {
                Value::Text(t, _) => {
                    self.lengths.push(t.as_str().len() as i64);
                    self.texts.push(t.as_str().to_string());
                }
                Value::List(items, _) => self.lengths.push(items.as_slice().len() as i64),
                Value::Map(map, _) => self.lengths.push(map.len() as i64),
                _ => {}
            }
            if !self.key_types.is_empty() {
                self.find_known(arg, l.ty);
            }
        }
        for _ in 0..1 + self.rng.below(2) {
            let i = self.rng.below(params.len() as u64) as usize;
            args[i] = self.varied(&args[i], params[i].ty, range);
        }
        args
    }

    /// Adds the keys and the other values of `key_types` in a value to those of this input.
    fn find_known(&mut self, v: &Value, ty: TyId) {
        if self.key_types.contains(&ty) {
            add_known(self.p, &mut self.others, ty, v, false);
        }
        let p = self.p;
        let fields: &[FieldDef] = match (v, p.types[ty as usize]) {
            (Value::Map(map, _), Ty::Map { key, value }) => {
                for (k, v) in map.iter() {
                    add_known(p, &mut self.keys, key, k, false);
                    self.find_known(v, value);
                }
                return;
            }
            (_, Ty::List { elem } | Ty::Array { elem, .. }) => return v.parts().iter().for_each(|v| self.find_known(v, elem)),
            (_, Ty::Struct(s)) => &p.structs[s as usize].fields,
            (Value::Enum { variant, .. }, Ty::Enum(e) | Ty::Error(e)) => &p.enums[e as usize].variants[*variant as usize].fields,
            _ => return,
        };
        fields.iter().zip(v.parts()).for_each(|(f, v)| self.find_known(v, f.ty));
    }

    /// The value with one change at a random place inside it.
    fn varied(&mut self, v: &Value, ty: TyId, range: Range) -> Value {
        if let Some(key) = self.known_key(ty) {
            return key;
        }
        let mut parts = v.parts().to_vec();
        let at = self.rng.below(parts.len().max(1) as u64) as usize;
        match (v, self.p.types[ty as usize]) {
            (Value::Int(n, _), Ty::Limited(l)) => {
                let limit = &self.p.limits[l as usize];
                int(match self.rng.below(4) {
                    0 => limit.near(n.saturating_add(1)),
                    1 => limit.near(n.saturating_sub(1)),
                    _ => self.limited(limit, range),
                })
            }
            (Value::Int(n, _), _) => match self.rng.below(4) {
                0 => int(n.saturating_add(1)),
                1 => int(n.saturating_sub(1)),
                _ => int(self.number(range)),
            },
            (Value::Text(t, _), _) => {
                let new = self.changed_text(t.as_str());
                text(new)
            }
            (Value::List(..), Ty::List { elem }) => {
                match self.rng.below(8) {
                    0 | 1 => parts.insert(self.rng.below(parts.len() as u64 + 1) as usize, self.value(elem, range)),
                    _ if parts.is_empty() => {}
                    2 => parts.truncate(at),
                    3 => parts.insert(at, parts[at].clone()),
                    4 => {
                        parts.remove(at);
                    }
                    _ => parts[at] = self.varied(&parts[at], elem, range),
                }
                list(parts)
            }
            (Value::Map(entries, _), Ty::Map { key, value }) => {
                let mut entries: Vec<(Value, Value)> = entries.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
                let at = at / 2;
                match self.rng.below(8) {
                    0 | 1 => {
                        let entry = (self.key(key, self.keys.len(), range), self.value(value, range));
                        entries.insert(self.rng.below(entries.len() as u64 + 1) as usize, entry);
                    }
                    _ if entries.is_empty() => {}
                    2 => entries.truncate(at),
                    3 => {
                        entries.remove(at);
                    }
                    // Only the order changes.
                    4 => {
                        let entry = entries.remove(at);
                        entries.push(entry);
                    }
                    5 => entries[at].0 = self.key(key, self.keys.len(), range),
                    _ => entries[at].1 = self.varied(&entries[at].1, value, range),
                }
                map(Entries::new(entries.into_iter().flat_map(|(k, v)| [k, v]).collect()))
            }
            (Value::Array(_), Ty::Array { elem, .. }) => {
                parts[at] = self.varied(&parts[at], elem, range);
                Value::Array(parts)
            }
            (Value::Struct(_), Ty::Struct(s)) => {
                parts[at] = self.varied(&parts[at], self.p.structs[s as usize].fields[at].ty, range);
                Value::Struct(parts)
            }
            (Value::Enum { variant, .. }, Ty::Enum(e) | Ty::Error(e)) if !parts.is_empty() && self.rng.below(2) == 0 => {
                parts[at] = self.varied(&parts[at], self.p.enums[e as usize].variants[*variant as usize].fields[at].ty, range);
                Value::Enum { variant: *variant, fields: parts }
            }
            _ => self.value(ty, range),
        }
    }

    fn value(&mut self, ty: TyId, range: Range) -> Value {
        self.made += 1;
        if let Some(key) = self.known_key(ty) {
            return key;
        }
        let v = self.new_value(ty, range);
        if !self.is_in_key && self.key_types.contains(&ty) {
            add_known(self.p, &mut self.others, ty, &v, false);
        }
        v
    }

    fn new_value(&mut self, ty: TyId, range: Range) -> Value {
        match self.p.types[ty as usize] {
            Ty::Int if self.is_related => {
                let repeats = !self.earlier.is_empty() && self.rng.below(2) == 0;
                let n = if repeats { self.earlier[self.rng.below(self.earlier.len() as u64) as usize] } else { self.number(range) };
                self.earlier.push(n);
                int(n)
            }
            Ty::Int => int(self.number(range)),
            Ty::Limited(l) => int(self.limited(&self.p.limits[l as usize], range)),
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
            Ty::Text => {
                let t = self.text(range);
                self.lengths.push(t.len() as i64);
                if self.texts.len() < MOST_TEXTS {
                    self.texts.push(t.clone());
                }
                text(t)
            }
            Ty::Map { key, value } => map(self.entries(key, value, range)),
            Ty::Unit | Ty::Param(_) => unreachable!("no parameter has this type"),
        }
    }

    // ------------------------------------------------------------ maps

    /// Tries at most two times as many keys as it wants entries, because an enum can have fewer. So
    /// a map with such keys often has all of them, which is a case of its own.
    fn entries(&mut self, key: TyId, value: TyId, range: Range) -> Entries {
        let mut entries = Entries::default();
        if self.made > MOST_VALUES {
            return entries;
        }
        let len = self.list_len(range);
        let before = self.keys.len();
        self.depth += 1;
        // All keys come first, because a value can name one, as in a map from each node to the next.
        let mut keys = Entries::default();
        for _ in 0..2 * len {
            if keys.len() == len || self.made > MOST_VALUES {
                break;
            }
            let k = self.key(key, before, range);
            if keys.insert(k.clone(), Value::Unit) {
                add_known(self.p, &mut self.keys, key, &k, false);
            }
        }
        for (k, _) in keys.iter() {
            if self.made > MOST_VALUES {
                break;
            }
            entries.insert(k.clone(), self.value(value, range));
        }
        self.depth -= 1;
        self.lengths.push(entries.len() as i64);
        entries
    }

    /// A third of the keys are another value of this input, such as a word of a list. Some are
    /// a key of an earlier map, one of the first `before` in `keys`, or a literal: `m["total"]`
    /// needs exactly this key.
    fn key(&mut self, ty: TyId, before: usize, range: Range) -> Value {
        self.made += 1;
        let found = match self.rng.below(6) {
            0 | 1 => pick_known(&mut self.rng, &self.others, ty),
            2 => pick_known(&mut self.rng, &self.keys[..before], ty),
            3 => self.literal_key(ty, range),
            _ => None,
        };
        found.unwrap_or_else(|| {
            self.is_in_key = true;
            let key = self.new_value(ty, range);
            self.is_in_key = false;
            key
        })
    }

    fn literal_key(&mut self, ty: TyId, range: Range) -> Option<Value> {
        match self.p.types[ty as usize] {
            Ty::Text if !self.near_words.texts.is_empty() => Some(text(self.literal().to_string())),
            Ty::Int => {
                let fits = |n: &i64| range == Range::Full || if range == Range::Tiny { n.unsigned_abs() <= TINY as u64 } else { is_small(*n) };
                let own: Vec<i64> = self.own.ints.iter().copied().filter(fits).collect();
                (!own.is_empty()).then(|| int(self.rng.pick(&own)))
            }
            Ty::Limited(l) => {
                let limit = &self.p.limits[l as usize];
                let own: Vec<i64> = self.own.ints.iter().copied().filter(|n| limit.holds(*n)).collect();
                (!own.is_empty()).then(|| int(self.rng.pick(&own)))
            }
            _ => None,
        }
    }

    /// In half of the cases a key of this input, or a part of one, if there is one of this type.
    /// The other half tests what happens without the key.
    ///
    /// After one field of a key, the next field of the same key comes in 7 of 8 cases. Otherwise a
    /// key made from four parameters would almost never be in the map.
    fn known_key(&mut self, ty: TyId) -> Option<Value> {
        if self.keys.is_empty() || !self.key_types.contains(&ty) {
            return None;
        }
        let next = self.next_key.filter(|i| self.keys.get(*i).is_some_and(|(t, _, is_field)| *t == ty && *is_field));
        let at = match next {
            Some(i) if self.rng.below(8) != 0 => i,
            _ if self.rng.below(2) == 0 => return None,
            _ => {
                let found: Vec<usize> = (0..self.keys.len()).filter(|i| self.keys[*i].0 == ty).collect();
                if found.is_empty() {
                    return None;
                }
                self.rng.pick(&found)
            }
        };
        self.next_key = Some(at + 1);
        let key = self.keys[at].1.clone();
        if let (true, Value::Int(n, _)) = (self.is_related, &key) {
            self.earlier.push(*n);
        }
        Some(key)
    }

    // ------------------------------------------------------------ texts

    /// A third comes from the source: a bug behind `name == "admin"` needs that text. Others
    /// belong to an earlier text of the same input, such as a word that is in the line. The
    /// rest has the shapes that break programs: numbers, only spaces, one character again and
    /// again, and characters of 2, 3 and 4 bytes.
    fn text(&mut self, range: Range) -> String {
        // Long texts are few for the same reason as long lists.
        let most = match range {
            Range::Tiny => 4,
            _ if self.rng.below(4) == 0 => 13,
            _ => 6,
        };
        let characters: &[char] = match self.rng.below(24) {
            0..=7 if !self.near_words.texts.is_empty() => return self.literal_text(),
            8..=11 if !self.texts.is_empty() => return self.related_text(),
            12 | 13 if self.near_words.read_digits() => return self.digits(range),
            // The function itself reads the number.
            14 | 15 if self.own_words.read_digits() => return self.digits(range),
            16 => {
                let one = self.character();
                return (0..self.rng.below(most)).map(|_| one).collect();
            }
            17 => &[' '],
            18..=20 => &['a', ' ', 'é', '€', '😀'],
            _ => return self.characters(most),
        };
        (0..self.rng.below(most)).map(|_| self.rng.pick(characters)).collect()
    }

    fn characters(&mut self, most: u64) -> String {
        (0..self.rng.below(most)).map(|_| self.character()).collect()
    }

    /// Half of them stand in the source of the function, or of one that it calls.
    fn character(&mut self) -> char {
        let named = [&self.own_words, &self.near_words].into_iter().map(|w| &w.chars).filter(|c| !c.is_empty());
        let named: Vec<&Vec<char>> = named.collect();
        if named.is_empty() || self.rng.below(2) == 0 {
            return self.rng.pick(&COMMON);
        }
        let from = self.rng.pick(&named);
        self.rng.pick(from)
    }

    fn literal(&mut self) -> &'a str {
        let own = &self.own_words.texts;
        let from = if own.is_empty() || self.rng.below(3) == 0 { &self.near_words.texts } else { own };
        from[self.rng.below(from.len() as u64) as usize]
    }

    /// A text of the source, or a similar one that a wrong comparison would take for it. With
    /// a character behind it, `-` becomes an option and `x=` a setting.
    fn literal_text(&mut self) -> String {
        let t = self.literal();
        let inner = |skip_first: bool| if skip_first { t.chars().skip(1).collect() } else { t[..t.len() - t.chars().last().map_or(0, char::len_utf8)].to_string() };
        match self.rng.below(10) {
            0..=4 => t.to_string(),
            5 => inner(true),
            6 => inner(false),
            7 => t.repeat(2),
            8 => t.to_string() + self.literal(),
            _ => t.to_string() + &self.characters(4),
        }
    }

    fn earlier_text(&mut self) -> String {
        self.texts[self.rng.below(self.texts.len() as u64) as usize].clone()
    }

    /// The same text as an earlier one of this input, a part of it, more than it, or nearly
    /// the same. Independent texts are almost never equal or inside each other.
    fn related_text(&mut self) -> String {
        let old = self.earlier_text();
        match self.rng.below(6) {
            0 => old,
            1 | 2 => {
                let len = old.chars().count() as u64;
                let from = self.rng.below(len + 1);
                let count = self.rng.below(len - from + 1);
                old.chars().skip(from as usize).take(count as usize).collect()
            }
            3 => format!("{}{old}{}", self.characters(3), self.characters(3)),
            4 => old.chars().map(|c| if c.is_ascii_lowercase() { c.to_ascii_uppercase() } else { c.to_ascii_lowercase() }).collect(),
            _ => self.changed_text(&old),
        }
    }

    /// The text with one character more, less or another one, or without its end.
    fn changed_text(&mut self, old: &str) -> String {
        let mut chars: Vec<char> = old.chars().collect();
        let at = self.rng.below(chars.len() as u64 + 1) as usize;
        match self.rng.below(6) {
            0 | 1 if at < chars.len() => chars[at] = self.character(),
            2 if at < chars.len() => {
                chars.remove(at);
            }
            3 if at < chars.len() => chars.insert(at, chars[at]),
            4 => chars.truncate(at),
            _ => chars.insert(at, self.character()),
        }
        chars.into_iter().collect()
    }

    /// A whole number as text: short, longer than any Int, or near a number of the source. A
    /// program that reads numbers compares them with its limits, and only a text gets there.
    fn digits(&mut self, range: Range) -> String {
        match self.rng.below(4) {
            0 => self.rng.below(1000).to_string(),
            1 => (0..self.rng.between(9, 20)).map(|_| char::from(b'0' + self.rng.below(10) as u8)).collect(),
            _ if range == Range::Tiny => self.int(range).to_string(),
            2 => self.near_int(Range::Small).to_string(),
            _ => self.near_int(Range::Full).to_string(),
        }
    }

    // ------------------------------------------------------------ lists

    /// Texts and lists first: a number beside them is often a position in them.
    fn fields(&mut self, fields: &[FieldDef], range: Range) -> Vec<Value> {
        let mut values = vec![Value::Unit; fields.len()];
        for is_owned in [true, false] {
            for (v, f) in values.iter_mut().zip(fields).filter(|(_, f)| self.p.is_owned(f.ty) == is_owned) {
                *v = self.value(f.ty, range);
            }
        }
        values
    }

    fn list(&mut self, elem: TyId, range: Range) -> Vec<Value> {
        if self.made > MOST_VALUES {
            return vec![];
        }
        let len = self.list_len(range);
        self.depth += 1;
        let items = self.elements(elem, len, range);
        self.depth -= 1;
        self.lengths.push(items.len() as i64);
        items
    }

    /// The empty list and one element break most programs, and some bugs need more elements
    /// than a person writes in an example. Long lists are few, because the cost of a loop grows
    /// with them.
    fn list_len(&mut self, range: Range) -> usize {
        if range == Range::Tiny {
            return self.rng.below(4) as usize;
        }
        if self.depth > 0 {
            return self.rng.below(5) as usize;
        }
        match self.rng.below(16) {
            0 | 1 => 0,
            2 | 3 => 1,
            14 => self.rng.between(6, 12) as usize,
            15 => {
                let named: Vec<i64> = self.own.ints.iter().copied().filter(|n| (2..=LONGEST_FROM_LITERAL).contains(n)).collect();
                if named.is_empty() { 5 } else { self.rng.pick(&named) as usize + self.rng.below(2) as usize }
            }
            _ => self.rng.between(2, 5) as usize,
        }
    }

    /// All equal, sorted, or independent. Sorted structs are either in the order of their
    /// first fields, or all their numbers ascend, as in a list of ranges without overlap.
    fn elements(&mut self, elem: TyId, len: usize, range: Range) -> Vec<Value> {
        let shape = self.rng.below(8);
        let mut items = vec![];
        if shape == 0 && len > 0 {
            let start = self.made;
            let one = self.value(elem, range);
            // Copies of copies have no limit, so they count like new values.
            let all = u64::from(self.made - start) * len as u64 + u64::from(start);
            if all <= u64::from(MOST_VALUES) {
                self.made = all as u32;
                return vec![one; len];
            }
            items.push(one);
        }
        while items.len() < len && self.made <= MOST_VALUES {
            items.push(self.value(elem, range));
        }
        if shape == 1 || shape == 2 {
            if shape == 1 || matches!(elem, INT | FLOAT | TEXT) || self.p.limit(elem).is_some() {
                items.sort_by(order);
            } else {
                let mut places = vec![];
                items.iter_mut().for_each(|v| ints_of(v, &mut places));
                // Such numbers are mostly positions, so often none is negative, and often
                // none is there twice.
                let (is_positive, is_strict) = (self.rng.below(2) == 0, self.rng.below(2) == 0);
                let mut sorted: Vec<i64> = places.iter().map(|n| if is_positive { n.saturating_abs() } else { **n }).collect();
                sorted.sort_unstable();
                for (i, (place, n)) in places.into_iter().zip(sorted).enumerate() {
                    *place = if is_strict { n.saturating_add(i as i64) } else { n };
                }
                if holds_limit(self.p, elem) {
                    items.iter_mut().for_each(|v| repair(self.p, elem, v));
                }
            }
            // `a < b` between neighbours is as common a rule as `a <= b`.
            if self.rng.below(2) == 0 {
                items.dedup_by(|a, b| a.same(b));
            }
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
                if !self.p.can_grow(elem) {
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
            1 | 2 if matches!(elem, INT | FLOAT) || self.p.limit(elem).is_some() => {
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
            2 if !self.near.ints.is_empty() => {
                let offset = self.rng.between(-10, 10);
                self.rng.pick(&self.near.ints).checked_add(offset)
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
                let pool = if self.own.floats.is_empty() { &self.near.floats } else { &self.own.floats };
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

/// The simplest value of a type. In a token it takes no space, unless a limit has no 0 inside.
fn zero(p: &Program, ty: TyId) -> Value {
    let fields = |defs: &[FieldDef]| defs.iter().map(|f| zero(p, f.ty)).collect();
    match p.types[ty as usize] {
        Ty::Int => int(0),
        Ty::Limited(l) => int(p.limits[l as usize].near(0)),
        Ty::Float => float(0.0),
        Ty::Bool => bool_value(false),
        Ty::Array { elem, len } => Value::Array(vec![zero(p, elem); len as usize]),
        Ty::List { .. } => list(vec![]),
        Ty::Map { .. } => map(Entries::default()),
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
        Value::Map(entries, _) => entries.is_empty(),
        Value::Enum { variant, .. } if *variant != 0 => false,
        _ => v.parts().iter().all(is_zero),
    }
}

/// The most tries to make one input smaller.
const ATTEMPTS: u32 = 500;

/// Makes failing arguments smaller for as long as `fails` stays true. `fails` must
/// be true for `args`, and only for the same bug.
pub fn shrink(p: &Program, func: u32, mut args: Vec<Value>, fails: &mut dyn FnMut(&[Value]) -> bool) -> Vec<Value> {
    if !p.funcs[func as usize].waits {
        return shrink_arguments(p, func, args, fails);
    }
    // The keys have their own rules, so the arguments and they wait for each other.
    let keys = args.pop().expect("a function that waits has keys");
    let keys = keys::shrink(keys, &mut |keys| fails(&[&args[..], std::slice::from_ref(keys)].concat()));
    args = shrink_arguments(p, func, args, &mut |args| fails(&[args, std::slice::from_ref(&keys)].concat()));
    args.push(keys);
    args
}

fn shrink_arguments(p: &Program, func: u32, args: Vec<Value>, fails: &mut dyn FnMut(&[Value]) -> bool) -> Vec<Value> {
    let params = &p.funcs[func as usize].params;
    let has_limits = has_limits(p, func);
    let mut s = Shrinker { p, func, args, fails, left: ATTEMPTS, changed: false, is_in_key: false, has_limits };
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

/// Adds the path of every Int that is not zero, until there are too many. `skipped` is the
/// path of a value whose Ints do not count, or empty.
fn int_paths(v: &Value, path: &mut Vec<usize>, skipped: &[usize], out: &mut Vec<Vec<usize>>) {
    if out.len() > PAIRED || path == skipped {
        return;
    }
    if matches!(v, Value::Int(n, _) if *n != 0) {
        out.push(path.clone());
    }
    for (i, part) in v.parts().iter().enumerate() {
        path.push(i);
        int_paths(part, path, skipped, out);
        path.pop();
    }
}

/// The value with what `new` gives in place of each part for which it gives something. `None` if
/// a map would get two equal keys: then an entry would be lost, and a place behind it would be
/// wrong.
fn replaced(v: &Value, new: &mut dyn FnMut(&Value) -> Option<Value>) -> Option<Value> {
    if let Some(new) = new(v) {
        return Some(new);
    }
    let mut all = |parts: &[Value]| parts.iter().map(|v| replaced(v, new)).collect::<Option<Vec<_>>>();
    Some(match v {
        Value::List(items, _) => list(all(items.as_slice())?),
        Value::Map(entries, _) => map(distinct(all(entries.slots())?)?),
        Value::Array(parts) => Value::Array(all(parts)?),
        Value::Struct(parts) => Value::Struct(all(parts)?),
        Value::Enum { variant, fields } => Value::Enum { variant: *variant, fields: all(fields)? },
        _ => v.clone(),
    })
}

/// The map with these keys, each before its value. `None` if two keys are equal.
fn distinct(slots: Vec<Value>) -> Option<Entries> {
    let count = slots.len() / 2;
    Some(Entries::new(slots)).filter(|entries| entries.len() == count)
}

/// The elements of a list, the entries of a map or the characters of a text.
fn units(v: &Value) -> usize {
    match v {
        Value::Text(t, _) => t.as_str().chars().count(),
        _ => length(v),
    }
}

/// `len` of Vet.
fn length(v: &Value) -> usize {
    match v {
        Value::Text(t, _) => t.as_str().len(),
        Value::Map(entries, _) => entries.len(),
        _ => v.parts().len(),
    }
}

/// The parts of a value in the order of `Value::parts`, to change them. In a map only the values
/// can change like this: for a key there is `put`.
fn parts_mut(v: &mut Value) -> &mut [Value] {
    match v {
        Value::Array(v) | Value::Struct(v) | Value::Enum { fields: v, .. } => v,
        Value::List(items, _) => items.change(),
        Value::Map(entries, _) => Arc::make_mut(entries).slots_mut(),
        other => unreachable!("no parts in {other:?}"),
    }
}

/// Puts a value in the place with this path and returns the old one. `None` if a map would get two
/// equal keys, and then nothing changes.
fn put(v: &mut Value, path: &[usize], new: Value) -> Option<Value> {
    let Some((i, rest)) = path.split_first() else { return Some(std::mem::replace(v, new)) };
    match v {
        // A key has a place in the index of the map too, so the map is made again.
        Value::Map(entries, _) if i % 2 == 0 => {
            let mut slots = entries.slots().to_vec();
            let old = put(&mut slots[*i], rest, new)?;
            *entries = Arc::new(distinct(slots)?);
            Some(old)
        }
        _ => put(&mut parts_mut(v)[*i], rest, new),
    }
}

/// A list, a map or a text without `count` elements, entries or characters from `at` on, and the
/// first and last position of the cut as an index of Vet. `None` if nothing or everything would go.
fn cut(v: &Value, at: usize, count: usize) -> Option<(Value, i64, i64)> {
    let end = units(v).min(at + count);
    if at >= end || end - at == units(v) {
        return None;
    }
    if let Value::Text(t, _) = v {
        let t = t.as_str();
        let byte = |n: usize| t.char_indices().nth(n).map_or(t.len(), |(i, _)| i);
        let (from, to) = (byte(at), byte(end));
        return Some((text(format!("{}{}", &t[..from], &t[to..])), from as i64, to as i64));
    }
    let without = |from: usize, to: usize| [&v.parts()[..from], &v.parts()[to..]].concat();
    let new = if let Value::Map(..) = v { map(Entries::new(without(2 * at, 2 * end))) } else { list(without(at, end)) };
    Some((new, at as i64, end as i64))
}

struct Shrinker<'a, 'f> {
    p: &'a Program,
    func: u32,
    args: Vec<Value>,
    fails: &'f mut dyn FnMut(&[Value]) -> bool,
    left: u32,
    changed: bool,
    /// The value that gets smaller is a key of a map, or a part of one.
    is_in_key: bool,
    /// See the function with this name.
    has_limits: bool,
}

impl Shrinker<'_, '_> {
    /// The value at a path: the number of the argument, then of a part, and so on.
    fn at(&self, path: &[usize]) -> &Value {
        path[1..].iter().fold(&self.args[path[0]], |v, i| &v.parts()[*i])
    }

    /// See `put`.
    fn put(&mut self, path: &[usize], new: Value) -> Option<Value> {
        put(&mut self.args[path[0]], &path[1..], new)
    }

    /// The elements of the array or list at a path, or the keys and values of the map there.
    fn parts_at(&mut self, path: &[usize]) -> &mut [Value] {
        parts_mut(path[1..].iter().fold(&mut self.args[path[0]], |v, i| &mut parts_mut(v)[*i]))
    }

    /// Every change comes here before it counts, so this is the one place that keeps the numbers
    /// inside their limits.
    fn still_fails(&mut self) -> bool {
        if self.left == 0 || self.has_limits && !fits(self.p, self.func, &self.args) {
            return false;
        }
        self.left -= 1;
        let fails = (self.fails)(&self.args);
        self.changed |= fails;
        fails
    }

    /// Puts a value in place and keeps it if the bug is still there.
    fn attempt(&mut self, path: &[usize], new: Value) -> bool {
        let Some(old) = self.put(path, new.clone()) else { return false };
        if self.still_fails() {
            return true;
        }
        // In a key, this finds no other equal one: the map was right with it.
        self.put(path, old.clone());
        self.everywhere(&old, &new)
    }

    /// For a key: tries the new value in all places that have the old one. A bug that needs a key
    /// of the map as another argument too is lost when only one of both changes.
    fn everywhere(&mut self, old: &Value, new: &Value) -> bool {
        if !self.is_in_key {
            return false;
        }
        let mut count = 0;
        let changed: Option<Vec<Value>> = self.args.iter().map(|v| replaced(v, &mut |v| {
            let is_old = v.same(old);
            count += usize::from(is_old);
            is_old.then(|| new.clone())
        })).collect();
        let Some(changed) = changed.filter(|_| count > 1) else { return false };
        let before = std::mem::replace(&mut self.args, changed);
        let fails = self.still_fails();
        if !fails {
            self.args = before;
        }
        fails
    }

    /// Whether nothing of this type is simpler. With a limit that can be another value than zero, and
    /// `is_zero` alone would find something to do in each round.
    fn is_simplest(&self, v: &Value, ty: TyId) -> bool {
        is_zero(v) || self.has_limits && order(v, &zero(self.p, ty)).is_eq()
    }

    fn value(&mut self, path: &mut Vec<usize>, ty: TyId) {
        if self.left == 0 || self.is_simplest(self.at(path), ty) {
            return;
        }
        if self.p.limit(ty).is_some() && self.attempt(path, zero(self.p, ty)) {
            return;
        }
        match *self.at(path) {
            Value::Int(n, _) => return self.number(n, |s, n| s.attempt(path, int(n))),
            Value::Float(f, _) => return self.float(path, f),
            _ => {}
        }
        if self.attempt(path, zero(self.p, ty)) {
            return;
        }
        match self.p.types[ty as usize] {
            Ty::Text => {
                self.shorten(path);
                self.plain_characters(path);
            }
            Ty::Array { elem, len } => self.elements(path, elem, &(0..len as usize).collect::<Vec<_>>()),
            Ty::List { elem } => {
                self.shorten(path);
                let places: Vec<usize> = (0..length(self.at(path))).collect();
                self.elements(path, elem, &places);
            }
            Ty::Map { key, value } => {
                self.shorten(path);
                let keys: Vec<usize> = (0..length(self.at(path))).map(|i| 2 * i).collect();
                self.elements(path, value, &keys.iter().map(|i| i + 1).collect::<Vec<_>>());
                // One after the other, because no two can become zero.
                self.is_in_key = true;
                for i in keys {
                    path.push(i);
                    self.value(path, key);
                    path.pop();
                }
                self.is_in_key = false;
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

    /// Leaves out what the bug does not need: half of the text, list or map, then quarters, down
    /// to single characters, elements or entries, at each place.
    fn shorten(&mut self, path: &[usize]) {
        let mut size = units(self.at(path)) / 2;
        while size > 0 {
            let mut at = 0;
            while at < units(self.at(path)) && self.left > 0 {
                if !self.without(path, at, size) {
                    at += size;
                }
            }
            size /= 2;
        }
    }

    /// Tries the arguments without `count` elements or characters from `at` on.
    ///
    /// If that loses the bug, it can be because something else belongs to the length. So it
    /// also tries with each Int that points behind the cut reduced by its length, and with
    /// the same cut in each other argument of the same length.
    fn without(&mut self, path: &[usize], at: usize, count: usize) -> bool {
        let old = self.args.clone();
        let whole = self.at(path).clone();
        let Some((new, from, to)) = cut(&whole, at, count) else { return false };
        if self.put(path, new.clone()).is_none() {
            return false;
        }
        if self.still_fails() {
            return true;
        }
        // Without its own Ints: a long list has more than `PAIRED`, and then the index is not
        // among them.
        let mut ints = vec![];
        for (i, v) in old.iter().enumerate() {
            int_paths(v, &mut vec![i], path, &mut ints);
        }
        let mut is_moved = false;
        for p in ints {
            let n = self.int_at(&p);
            if n >= to {
                is_moved |= self.put(&p, int(n - (to - from))).is_some();
            }
        }
        if is_moved && self.still_fails() {
            return true;
        }
        let mut has_twin = false;
        for (i, v) in old.iter().enumerate().filter(|(i, _)| *i != path[0]) {
            let is_twin = std::mem::discriminant(v) == std::mem::discriminant(&whole) && length(v) == length(&whole);
            if let (true, Some((new, ..))) = (is_twin, cut(v, at, count)) {
                self.args[i] = new;
                has_twin = true;
            }
        }
        if has_twin && self.still_fails() {
            return true;
        }
        self.args = old;
        self.everywhere(&whole, &new)
    }

    /// Puts `a` in place of each character that the bug does not need, so that the others
    /// stand out in a report. If the bug needs the length, a character of several bytes
    /// becomes as many `a`. If two texts must be equal, the character goes from all of them.
    fn plain_characters(&mut self, path: &[usize]) {
        let count = units(self.at(path));
        if self.characters(path).iter().all(|c| *c == 'a') || self.attempt(path, text("a".repeat(count))) {
            return;
        }
        let mut i = 0;
        while i < self.characters(path).len() && self.left > 0 {
            let old = self.characters(path);
            let c = old[i];
            i += 1;
            if c == 'a' {
                continue;
            }
            let bytes = c.len_utf8();
            let with = |new: &str| text(old[..i - 1].iter().copied().chain(new.chars()).chain(old[i..].iter().copied()).collect());
            if self.attempt(path, with("a")) || bytes > 1 && self.attempt(path, with(&"a".repeat(bytes))) {
                continue;
            }
            let plain = |v: &Value| if let Value::Text(t, _) = v { Some(text(t.as_str().chars().map(|x| if x == c { 'a' } else { x }).collect())) } else { None };
            let changed: Option<Vec<Value>> = self.args.iter().map(|v| replaced(v, &mut |v| plain(v))).collect();
            let fails = changed.is_some_and(|changed| {
                let all = std::mem::replace(&mut self.args, changed);
                let fails = self.still_fails();
                if !fails {
                    self.args = all;
                }
                fails
            });
            if !fails && bytes > 2 {
                self.attempt(path, with("é"));
            }
        }
    }

    fn characters(&self, path: &[usize]) -> Vec<char> {
        let Value::Text(t, _) = self.at(path) else { unreachable!("a text") };
        t.as_str().chars().collect()
    }

    fn fields(&mut self, path: &mut Vec<usize>, fields: &[FieldDef]) {
        for (i, f) in fields.iter().enumerate() {
            path.push(i);
            self.value(path, f.ty);
            path.pop();
        }
    }

    /// Sets half of these places in the array, list or map to zero, then quarters, down to one.
    /// With one try for each element, a long array would use up all tries.
    fn elements(&mut self, path: &mut Vec<usize>, elem: TyId, places: &[usize]) {
        if let [place] = places {
            path.push(*place);
            self.value(path, elem);
            path.pop();
            return;
        }
        let (first, second) = places.split_at(places.len() / 2);
        for half in [first, second] {
            if self.left == 0 {
                return;
            }
            let zero = zero(self.p, elem);
            let parts = self.at(path).parts();
            if half.iter().all(|i| self.is_simplest(&parts[*i], elem)) {
                continue;
            }
            let items = self.parts_at(path);
            if half.len() > 1 {
                let old: Vec<Value> = half.iter().map(|i| std::mem::replace(&mut items[*i], zero.clone())).collect();
                if self.still_fails() {
                    continue;
                }
                let items = self.parts_at(path);
                half.iter().zip(old).for_each(|(i, old)| items[*i] = old);
            }
            self.elements(path, elem, half);
        }
    }

    /// Moves two Ints toward zero by the same amount. A bug at `a == b` needs this:
    /// with 7 and 7, no change of one number keeps it.
    fn pairs(&mut self) {
        let mut paths = vec![];
        for (i, v) in self.args.iter().enumerate() {
            int_paths(v, &mut vec![i], &[], &mut paths);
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
                    let old = s.args.clone();
                    let by = smaller - n;
                    let is_right = s.put(first, int(a - by)).is_some() && s.put(second, int(b - by)).is_some();
                    let fails = is_right && s.still_fails();
                    if !fails {
                        s.args = old;
                    }
                    fails
                });
            }
        }
    }

    fn int_at(&self, path: &[usize]) -> i64 {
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
// - the values in order, see `Writer`, and then the keys if the function waits for some,
// - two bytes: hash of all bytes before them. Zeros at the end are left out, so
//   without this a token that lost its end would silently mean other arguments,
//   and `vet check` would say that the bug is gone.

const PREFIX: &str = "r1_";

/// The most bytes of one text, and the most elements of all lists and maps, in a token. `vet check`
/// never makes so many.
const LONGEST: u64 = 10_000;

/// FNV-1a, folded to 16 bits.
fn hash(bytes: &[u8]) -> [u8; 2] {
    let h = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ *b as u64).wrapping_mul(0x0000_0100_0000_01b3));
    ((h ^ (h >> 16) ^ (h >> 32) ^ (h >> 48)) as u16).to_be_bytes()
}

/// A seed for one function, so its inputs do not depend on how many inputs the functions
/// before it used. The literals and examples of other functions still count.
pub fn seed_for(seed: u64, name: &str) -> u64 {
    name.bytes().fold(Rng::new(seed).next(), |h, b| Rng::new(h ^ b as u64).next())
}

/// Hash of the parameter types with all their fields and variants, and of whether keys follow.
/// A new field in a struct changes what the bytes of an old token mean.
fn types_hash(p: &Program, func: u32) -> [u8; 2] {
    let mut text = String::new();
    let mut seen = vec![];
    for l in &p.funcs[func as usize].params {
        describe(p, l.ty, &mut seen, &mut text);
        text.push(';');
    }
    if p.funcs[func as usize].waits {
        text.push_str(keys::NAME);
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
        Ty::Map { key, value } => {
            out.push_str("map[");
            describe(p, key, seen, out);
            out.push(':');
            describe(p, value, seen, out);
            out.push(']');
        }
        Ty::Struct(_) | Ty::Enum(_) | Ty::Error(_) => {
            // Without its file: a token must not depend on the file where a check starts.
            out.push_str(&p.stored_type_name(ty));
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
        // With another limit, a token can mean arguments that no call can pass any more.
        Ty::Limited(l) => out.push_str(&format!("{}({})", p.stored_type_name(ty), p.limits[l as usize].key())),
        _ => out.push_str(&p.stored_type_name(ty)),
    }
}

/// An Int is a zigzag varint, a Float is 01 and 8 bytes, `true` is 01, an enum is the
/// number of its variant and then its fields, and a text or a list is a varint with the
/// number of its bytes or elements and then these. A map is the number of its entries, and then
/// each key and its value in the order of the map, because a loop shows it. The zero of these three
/// is the empty one. Any number of zeros in a row is 00 and a varint count; no other value begins
/// with 00.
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
            Value::Map(entries, _) => {
                if !self.is_zero(entries.is_empty()) {
                    self.varint(entries.len() as u64);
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
    let mut args = f.params.iter().map(|l| r.value(l.ty)).collect::<Result<Vec<_>, _>>()?;
    if f.waits {
        args.push(r.keys()?);
    }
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
    /// The elements of all lists and the entries of all maps so far.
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
            Ty::Limited(l) => {
                let limit = &self.p.limits[l as usize];
                match self.value(INT)? {
                    Value::Int(n, _) if !limit.holds(n) => return Err(format!("it holds {n}, which is outside the limit of `{}`", limit.name)),
                    n => n,
                }
            }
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
                let count = self.count()?;
                let mut items = vec![];
                for _ in 0..count {
                    items.push(self.value(elem)?);
                }
                list(items)
            }
            Ty::Map { .. } if self.zero()? => map(Entries::default()),
            Ty::Map { key, value } => {
                let count = self.count()?;
                let mut entries = Entries::default();
                for _ in 0..count {
                    let (key, value) = (self.value(key)?, self.value(value)?);
                    if !entries.insert(key, value) {
                        return Err("it holds a map with two equal keys".to_string());
                    }
                }
                map(entries)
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

    /// The number of elements of a list or entries of a map, which all have one limit together.
    fn count(&mut self) -> Result<u64, String> {
        let count = self.varint()?;
        self.elements = self.elements.saturating_add(count);
        if self.elements > LONGEST {
            return Err(format!("it holds lists and maps with {} elements, and the limit is {LONGEST}", self.elements));
        }
        Ok(count)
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

    /// A list of Ints, as the writer sees it.
    fn keys(&mut self) -> Result<Value, String> {
        let count = if self.zero()? { 0 } else { self.varint()? };
        if count > LONGEST {
            return Err(format!("it holds {count} numbers for keys, and the limit is {LONGEST}"));
        }
        let mut ints = vec![];
        for _ in 0..count {
            if let Value::Int(n, _) = self.value(INT)? {
                ints.push(n);
            }
        }
        keys::checked(&ints).ok_or_else(|| "it holds keys that no terminal sends".to_string())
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
            ("read a: Map<Int, Int>", vec![2, 4, 6, 4, 8], "two equal keys"),
            // Behind the end of the bytes, all values are zero.
            ("read a: Map<Text, Int>", vec![2], "two equal keys"),
            ("read a: Map<Bool, Int>", vec![3, 1, 2, 0, 2], "two equal keys"),
            ("read a: Map<Int, Int>", vec![2, 4, 6, 8, 0x80], "not complete"),
            ("read a: Map<Int, Int>", vec![1, 4, 6, 8], "more values"),
            ("read a: Map<Bool, Int>", vec![1, 2, 6], "needs 00 or 01"),
            ("read a: Map<Int, Int>", huge.to_vec(), "the limit is 10000"),
            ("read a: List<Map<Int, Int>>", vec![1, 0x90, 0x4e], "the limit is 10000"),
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
        let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(1));
        let mut lengths = [false; 13];
        for i in 0..2000 {
            let range = if i % 2 == 0 { Range::Small } else { Range::Tiny };
            let args = inputs.args(0, range, false);
            let back = decode(&p, 0, &encode(&p, 0, &args)).unwrap();
            assert!(args.iter().zip(&back).all(|(a, b)| a.same(b)), "{args:?} {back:?}");
            let len = args[0].parts().len();
            assert!(range == Range::Small || len < 4, "a function that is slow with long lists still ends: {args:?}");
            lengths[len] = true;
        }
        assert_eq!(lengths, [true; 13]);

        let numbers = |n: &[i64]| list(n.iter().map(|n| int(*n)).collect());
        let words = list(vec![list(vec![]), list(vec![text("ab".to_string()), text("b".to_string())])]);
        let needs = &mut |args: &[Value]| args[0].parts().len() > 1 && args[1].parts().iter().any(|l| !l.parts().is_empty());
        let small = shrink(&p, 0, vec![numbers(&[7, 8, 9, 10]), words, int(3)], needs);
        assert!(small[0].same(&numbers(&[0, 0])) && small[1].same(&list(vec![list(vec![text(String::new())])])) && is_zero(&small[2]), "{small:?}");
    }

    /// Each level would double the input without `MOST_VALUES`.
    #[test]
    fn deep_lists_stay_small() {
        let p = program(&format!("read a: {}Int{}", "List<".repeat(60), ">".repeat(60)));
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(1));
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
        let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(5));
        for _ in 0..200 {
            let args = inputs.args(0, Range::Small, false);
            assert!(args[0].full_size() < 100_000, "{}", args[0].full_size());
            assert!(decode(&p, 0, &encode(&p, 0, &args)).is_ok());
        }
    }

    fn checked(source: &str) -> Program {
        crate::types::check_types(&crate::parser::parse(&Source::new("t.vet", source)).unwrap()).unwrap()
    }

    /// The inputs that `vet check` makes for the first function with the seeds 1 to 20: 200 small
    /// ones and 50 with all numbers for each seed, half of them related.
    fn usual_inputs(p: &Program) -> Vec<Vec<Value>> {
        let literals = Literals::new(p);
        let rounds = |seed: u64| {
            let mut inputs = Inputs::new(p, &literals, 0, &[], Rng::new(seed_for(seed, "f")));
            (1..=250).map(|n| inputs.args(0, if n <= 200 { Range::Small } else { Range::Full }, n % 2 == 0)).collect::<Vec<_>>()
        };
        (1..=20).flat_map(rounds).collect()
    }

    fn entries_of(v: &Value) -> &Entries {
        let Value::Map(entries, _) = v else { panic!("no map: {v:?}") };
        entries
    }

    const KEYED: &str = "enum Color {\n  Red,\n  Green,\n  Blue,\n}\nstruct Point {\n  x: Int,\n  y: Int,\n}\n";

    /// A bug can need the key in the map, or not in it. Each row has the least and the most share
    /// of inputs with the key, in percent, and where the key comes from.
    #[test]
    fn a_key_is_often_in_the_map() {
        let arg = |args: &[Value], i: usize| args[i].clone();
        let none = |_: &[Value], _: usize| text("total".to_string());
        let point = |args: &[Value], i: usize| Value::Struct(args[i..i + 2].to_vec());
        let first = |args: &[Value], i: usize| args[i].parts().first().cloned().unwrap_or(text("?".to_string()));
        type From<'k> = &'k dyn Fn(&[Value], usize) -> Value;
        for (params, body, map, key, from, least, most) in [
            ("read m: Map<Text, Int>, read key: Text", "", 0, 1, &arg as From, 35, 65),
            ("read key: Text, take m: Map<Text, Int>", "", 1, 0, &arg, 35, 75),
            ("read m: Map<Int, Int>, key: Int", "", 0, 1, &arg, 35, 65),
            ("key: Int, edit m: Map<Int, Int>", "", 1, 0, &arg, 35, 65),
            ("read m: Map<Int, Int>, key: Int, other: Int", "", 0, 2, &arg, 35, 65),
            ("read m: Map<Point, Int>, key: Point", "", 0, 1, &arg, 35, 65),
            ("read m: Map<Color, Int>, key: Color", "", 0, 1, &arg, 50, 90),
            ("read m: Map<Bool, Int>, key: Bool", "", 0, 1, &arg, 50, 90),
            ("read m: Map<Text, Int>, read words: List<Text>", "", 0, 1, &first, 30, 65),
            ("read m: Map<Point, Int>, x: Int, y: Int", "", 0, 1, &point, 20, 65),
            ("read m: Map<Text, Int>", "  if has(m, \"total\") {\n    return;\n  }\n", 0, 0, &none, 8, 65),
        ] {
            let p = checked(&format!("fn f({params}) {{\n{body}}}\n{KEYED}"));
            let all = usual_inputs(&p);
            let found = all.iter().filter(|args| entries_of(&args[map]).get(&from(args, key)).is_some()).count();
            let share = 100.0 * found as f64 / all.len() as f64;
            println!("{share:.1} percent: {params}");
            assert!(share >= f64::from(least) && share <= f64::from(most), "{share:.1} percent: {params}");
        }
    }

    /// Maps of each size, also with keys that have only a few values, and a token that keeps the
    /// order.
    #[test]
    fn maps_as_inputs() {
        let same_order = |a: &Value, b: &Value| a.parts().iter().zip(b.parts()).all(|(a, b)| a.same(b));
        for (params, sizes) in [
            ("read m: Map<Int, Int>", 13),
            ("edit m: Map<Text, Text>", 13),
            ("take m: Map<Point, List<Int>>", 13),
            ("read m: Map<Color, Map<Bool, Text>>", 4),
            ("read m: Map<Bool, Float>", 3),
        ] {
            let p = checked(&format!("fn f({params}) {{\n}}\n{KEYED}"));
            let mut count = vec![0; 13];
            for args in usual_inputs(&p) {
                let back = decode(&p, 0, &encode(&p, 0, &args)).unwrap();
                assert!(args[0].same(&back[0]) && same_order(&args[0], &back[0]), "{args:?} {back:?}");
                count[entries_of(&args[0]).len()] += 1;
            }
            assert!(count[..sizes].iter().all(|n| *n > 10) && count[sizes..].iter().all(|n| *n == 0), "{params}: {count:?}");
        }
        // A map inside each kind of type.
        let p = checked("enum E {\n  A,\n  B { m: Map<Int, Int> },\n}\nstruct S {\n  m: Map<Text, Int>,\n  e: E,\n}\nfn f(read a: List<S>, read b: [Map<Int, Bool>; 2], read c: Map<Int, Option<S>>) {\n}\n");
        for args in usual_inputs(&p) {
            let back = decode(&p, 0, &encode(&p, 0, &args)).unwrap();
            assert!(args.iter().zip(&back).all(|(a, b)| a.same(b)), "{args:?} {back:?}");
        }
    }

    /// Two maps with the same entries are equal for Vet, but not for a loop.
    #[test]
    fn a_token_has_the_order_and_the_types_of_a_map() {
        let numbers = |n: &[i64]| vec![map(Entries::new(n.iter().map(|n| int(*n)).collect()))];
        let p = checked("fn f(read m: Map<Int, Int>) {\n}\n");
        let (a, b) = (encode(&p, 0, &numbers(&[3, 4, 1, 2])), encode(&p, 0, &numbers(&[1, 2, 3, 4])));
        assert_ne!(a, b);
        let with = |types: &str, params: &str| checked(&format!("{types}fn f({params}) {{\n}}\n"));
        let point = "struct P {\n  x: Int,\n  y: Int,\n}\n";
        let old = with(point, "read m: Map<P, Int>");
        let token = encode(&old, 0, &[map(Entries::default())]);
        assert!(decode(&old, 0, &token).is_ok());
        for (types, params) in [
            ("struct P {\n  y: Int,\n  x: Int,\n}\n", "read m: Map<P, Int>"),
            (point, "read m: Map<P, Bool>"),
            (point, "read m: Map<Int, P>"),
            (point, "read m: List<P>"),
        ] {
            let e = decode(&with(types, params), 0, &token).expect_err(params);
            assert!(e.contains("the parameters of `f` changed"), "{params}: {e}");
        }
    }

    /// Without a limit, each level would make the input larger.
    #[test]
    fn deep_maps_stay_small() {
        for deep in [format!("{}Int{}", "Map<Int, ".repeat(60), ">".repeat(60)), format!("{}Int{}", "[Map<Bool, ".repeat(5), ">; 100]".repeat(5))] {
            let p = program(&format!("read a: {deep}"));
            let literals = Literals::new(&p);
            let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(5));
            for _ in 0..100 {
                let args = inputs.args(0, Range::Small, false);
                assert!(args[0].full_size() < 200_000, "{}", args[0].full_size());
                assert!(decode(&p, 0, &encode(&p, 0, &args)).is_ok());
            }
        }
    }

    /// Variants of an example have its keys, and sometimes one entry less, one more, another
    /// order or another value.
    #[test]
    fn a_map_of_an_example_is_varied() {
        let p = checked("fn f(read m: Map<Text, Int>, read key: Text) {\n}\n");
        let literals = Literals::new(&p);
        let word = |t: &str| text(t.to_string());
        let old = Entries::new(vec![word("tea"), int(300), word("milk"), int(120), word("rice"), int(90)]);
        let examples = vec![vec![map(old.clone()), word("coffee")]];
        let mut inputs = Inputs::new(&p, &literals, 0, &examples, Rng::new(1));
        let mut seen = [0; 5];
        for _ in 0..4000 {
            let args = inputs.args(0, Range::Small, false);
            let m = entries_of(&args[0]);
            let kept = old.iter().filter(|(k, _)| m.get(k).is_some()).count();
            let is_same = m.same(&old);
            seen[0] += usize::from(kept == 2 && m.len() == 2);
            seen[1] += usize::from(kept == 3 && m.len() == 4);
            seen[2] += usize::from(is_same && !m.slots().iter().zip(old.slots()).all(|(a, b)| a.same(b)));
            seen[3] += usize::from(kept == 3 && m.len() == 3 && !is_same);
            seen[4] += usize::from(is_same && old.get(&args[1]).is_some());
        }
        assert!(seen.iter().all(|n| *n > 20), "{seen:?}");
    }

    /// First fewer entries, then simple values and keys, and never two equal keys.
    #[test]
    fn maps_get_smaller() {
        let p = checked(&format!("fn f(read m: Map<Int, Text>, key: Int) {{\n}}\n{KEYED}"));
        let numbered = |n: &[i64]| map(Entries::new(n.iter().flat_map(|n| [int(*n), text(format!("v{n}"))]).collect()));
        let keys = |v: &Value| entries_of(v).iter().map(|(k, _)| if let Value::Int(n, _) = k { *n } else { panic!() }).collect::<Vec<_>>();
        let args = || vec![numbered(&[90, -4, 17, 2_000_000, 33]), int(17)];
        // Two entries: one key can be 0, and then the other one cannot.
        let small = shrink(&p, 0, args(), &mut |args| entries_of(&args[0]).len() > 1);
        assert_eq!((keys(&small[0]), is_zero(&small[1])), (vec![0, 1], true), "{small:?}");
        assert!(entries_of(&small[0]).iter().all(|(_, v)| is_zero(v)), "{small:?}");
        // The key and the argument change together.
        let has_key = |args: &[Value]| entries_of(&args[0]).get(&args[1]).is_some();
        let small = shrink(&p, 0, args(), &mut |args| has_key(args));
        assert_eq!((keys(&small[0]), is_zero(&small[1])), (vec![0], true), "{small:?}");
        // The key is not the last one.
        let is_last = |args: &[Value]| entries_of(&args[0]).iter().last().is_some_and(|(k, _)| k.same(&args[1]));
        let small = shrink(&p, 0, args(), &mut |args| has_key(args) && !is_last(args));
        assert!(keys(&small[0]).len() == 2 && has_key(&small) && keys(&small[0]).iter().all(|n| n.abs() < 2), "{small:?}");

        let p = checked(&format!("fn f(take m: Map<Point, Map<Text, Int>>, p: Point, read words: List<Text>) {{\n}}\n{KEYED}"));
        let point = |x: i64, y: i64| Value::Struct(vec![int(x), int(y)]);
        let inner = |word: &str| map(Entries::new(vec![text(word.to_string()), int(5), text("other".to_string()), int(-7)]));
        let all = vec![map(Entries::new(vec![point(3, 9), inner("tea"), point(3, 8), inner("milk")])), point(3, 8), list(vec![text("x".to_string()), text("milk".to_string())])];
        let word_is_there = |args: &[Value]| entries_of(&args[0]).get(&args[1]).is_some_and(|m| args[2].parts().iter().any(|w| entries_of(m).get(w).is_some()));
        let small = shrink(&p, 0, all, &mut |args| word_is_there(args));
        let want = [map(Entries::new(vec![point(0, 0), map(Entries::new(vec![text(String::new()), int(0)]))])), point(0, 0), list(vec![text(String::new())])];
        assert!(small.iter().zip(&want).all(|(a, b)| a.same(b)), "{small:?}");

        // The bug needs three letters, so the key and the word of the list must lose the others
        // together.
        let p = checked("fn f(read m: Map<Text, Int>, read words: List<Text>) {\n}\n");
        let word = || text("kettle and cups".to_string());
        let small = shrink(&p, 0, vec![map(Entries::new(vec![word(), int(4)])), list(vec![word()])], &mut |args| {
            args[1].parts().iter().any(|w| w.text_bytes() > 2 && entries_of(&args[0]).get(w).is_some())
        });
        let aaa = || text("aaa".to_string());
        assert!(small[0].same(&map(Entries::new(vec![aaa(), int(0)]))) && small[1].same(&list(vec![aaa()])), "{small:?}");
    }

    /// In a related input, later numbers can repeat a number that came from a key.
    #[test]
    fn a_number_from_a_key_can_come_again() {
        let p = checked("fn f(read m: Map<Int, Int>, n: Int) {\n}\n");
        let literals = Literals::new(&p);
        for is_related in [true, false] {
            let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(1));
            inputs.is_related = is_related;
            inputs.keys = vec![(INT, int(4711), false)];
            while inputs.known_key(INT).is_none() {}
            assert_eq!(inputs.earlier, if is_related { vec![4711] } else { vec![] });
        }
    }

    /// Each choice looks at all known keys, so a thousand maps would take a long time.
    #[test]
    fn few_keys_are_known() {
        let p = checked(&format!("fn f(read all: [Map<Point, Int>; 1000]) {{\n}}\n{KEYED}"));
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(1));
        for _ in 0..20 {
            inputs.args(0, Range::Small, false);
            assert!(inputs.keys.len() == MOST_KNOWN && inputs.others.len() <= MOST_KNOWN, "{} {}", inputs.keys.len(), inputs.others.len());
        }
    }

    /// Each rule keeps its bug while the input gets smaller, with maps in each place, and no path
    /// leads into an entry that is gone.
    #[test]
    fn random_maps_get_smaller() {
        let p = checked(&format!("struct S {{\n  m: Map<Point, Int>,\n  n: Int,\n}}\nfn f(read a: Map<Text, Int>, read t: Text, read s: List<S>, n: Int, read b: Map<Int, Map<Color, Text>>, edit c: Map<Text, Text>) {{\n}}\n{KEYED}"));
        fn keys(v: &Value, is_right: &mut bool) -> usize {
            if let Value::Map(entries, _) = v {
                *is_right &= v.parts().len() == 2 * entries.len() && entries.iter().all(|(k, v)| entries.get(k).is_some_and(|found| std::ptr::eq(found, v)));
            }
            v.parts().iter().map(|v| keys(v, is_right)).sum::<usize>() + if let Value::Map(entries, _) = v { entries.len() } else { 0 }
        }
        let sum = |v: &Value| -> i64 { fn sum(v: &Value) -> i64 { if let Value::Int(n, _) = v { n % 1000 } else { v.parts().iter().map(sum).sum() } } sum(v) };
        for (i, args) in usual_inputs(&p).into_iter().step_by(7).enumerate() {
            let rule = |args: &[Value]| match i % 5 {
                0 => entries_of(&args[0]).get(&args[1]).is_some(),
                1 => args.iter().map(sum).sum::<i64>() % 7 == 3,
                2 => args.iter().map(|v| keys(v, &mut true)).sum::<usize>() % 5 == 4,
                3 => entries_of(&args[0]).iter().any(|(k, _)| entries_of(&args[5]).get(k).is_some()),
                _ => args.iter().map(Value::text_bytes).sum::<usize>() % 9 == 5,
            };
            if rule(&args) {
                let small = shrink(&p, 0, args, &mut |args| rule(args));
                let mut is_right = true;
                small.iter().for_each(|v| _ = keys(v, &mut is_right));
                assert!(rule(&small) && is_right, "{small:?}");
                assert!(decode(&p, 0, &encode(&p, 0, &small)).unwrap().iter().zip(&small).all(|(a, b)| a.same(b)), "{small:?}");
            }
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
        assert!(small[0].same(&text("b".to_string())), "{small:?}");
    }

    /// The list has more Ints than `PAIRED`, all of them behind the cut. The index must still
    /// get smaller with it, also if it is not the first argument after the list.
    #[test]
    fn an_index_into_a_long_list_shrinks_with_it() {
        for params in ["read xs: List<Int>, i: Int", "read xs: List<Int>, n: Int, i: Int", "i: Int, read xs: List<Int>"] {
            let p = program(params);
            let place = |ty: TyId| p.funcs[0].params.iter().rposition(|l| (l.ty == INT) == (ty == INT)).unwrap();
            let (index, xs) = (place(INT), place(UNIT));
            let mut args = vec![int(20); p.funcs[0].params.len()];
            args[index] = int(13);
            args[xs] = list((0..15).map(|n| int(100 + n)).collect());
            let is_ascending = |all: &[Value]| all.windows(2).all(|w| order(&w[0], &w[1]).is_lt());
            // The index is the place before the last one, so no cut keeps the bug alone.
            let small = shrink(&p, 0, args, &mut |args| {
                let (Value::Int(i, _), all) = (&args[index], args[xs].parts()) else { panic!() };
                is_ascending(all) && *i > 1 && *i as usize + 2 == all.len()
            });
            assert!(small[index].same(&int(2)) && small[xs].parts().len() == 4, "{params}: {small:?}");
        }
    }

    /// Counts the inputs of 1000 for which `is_wanted` holds.
    fn count(source: &str, is_wanted: impl Fn(&[Value]) -> bool) -> usize {
        let p = crate::types::check_types(&crate::parser::parse(&Source::new("t.vet", source)).unwrap()).unwrap();
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(1));
        (0..1000).filter(|_| is_wanted(&inputs.args(0, Range::Small, false))).count()
    }

    #[test]
    fn a_number_is_often_a_character_of_the_text() {
        let found = count("fn f(read t: Text, c: Int) {\n}\n", |args| {
            let [Value::Text(t, _), Value::Int(c, _)] = args else { panic!() };
            *c > 31 && t.as_str().chars().any(|x| x as i64 == *c)
        });
        assert!(found > 15, "{found}");
    }

    /// A buffer of 40 elements breaks at 40 or at 41.
    #[test]
    fn a_list_has_the_length_that_the_source_names() {
        for len in [40, 41] {
            let found = count("fn f(read xs: List<Int>) -> Bool {\n  return len(xs) > 40;\n}\n", |args| args[0].parts().len() == len);
            assert!(found > 10, "{len}: {found}");
        }
        assert_eq!(count("fn f(read xs: List<Int>) -> Bool {\n  return len(xs) > 101;\n}\n", |args| args[0].parts().len() > 12), 0);
    }

    #[test]
    fn a_list_often_has_equal_elements() {
        let found = count("fn f(read xs: List<Int>) {\n}\n", |args| args[0].parts().len() > 3 && args[0].parts().windows(2).all(|w| w[0].same(&w[1])));
        assert!(found > 20, "{found}");
    }

    /// The bug needs the element and the numbers that point at it and behind it. All of them
    /// move when an element before them goes, also inside a struct, and each run counts.
    #[test]
    fn what_belongs_to_a_length_shrinks_with_it() {
        let source = "struct Span {\n  from: Int,\n  to: Int,\n}\nfn f(read a: List<Int>, span: Span, take b: List<Text>) {\n}\n";
        let p = crate::types::check_types(&crate::parser::parse(&Source::new("t.vet", source)).unwrap()).unwrap();
        let mut runs = 0;
        let needs = &mut |args: &[Value]| {
            runs += 1;
            let [Value::Int(from, _), Value::Int(to, _)] = args[1].parts() else { panic!() };
            let at = |i: i64| usize::try_from(i).ok().and_then(|i| args[0].parts().get(i));
            matches!(at(*from), Some(Value::Int(7, _))) && matches!(at(*to), Some(Value::Int(9, _))) && args[2].parts().len() == args[0].parts().len()
        };
        let numbers = list([1, 2, 7, 3, 4, 9, 5].into_iter().map(int).collect());
        let words = list(vec![text("a".to_string()); 7]);
        let small = shrink(&p, 0, vec![numbers, Value::Struct(vec![int(2), int(5)]), words], needs);
        assert!(small[0].same(&list(vec![int(7), int(9)])) && small[1].same(&Value::Struct(vec![int(0), int(1)])), "{small:?}");
        assert!(small[2].same(&list(vec![text(String::new()); 2])), "{small:?}");
        assert!(runs <= 1 + ATTEMPTS, "{runs}");
    }

    /// A text at each place inside a value: a field, a payload and an element.
    #[test]
    fn texts_inside_other_types() {
        let source = "struct User {\n  name: Text,\n  age: Int,\n}\nenum State {\n  Empty,\n  Named { name: Text, on: Bool },\n}\nstruct All {\n  users: [User; 2],\n  state: State,\n  words: [Text; 3],\n}\nfn f(read a: All) {\n}\n";
        let p = crate::types::check_types(&crate::parser::parse(&Source::new("t.vet", source)).unwrap()).unwrap();
        let literals = Literals::new(&p);
        let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(1));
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
        let mut inputs = Inputs::new(&p, &literals, 0, &[], Rng::new(1));
        let (mut lengths, mut characters) = ([false; 13], std::collections::BTreeSet::new());
        let (mut spaces, mut equal) = (0, 0);
        for _ in 0..500 {
            let Value::Text(t, _) = inputs.args(0, Range::Small, false).remove(0) else { panic!() };
            let t = t.as_str();
            lengths[t.chars().count()] = true;
            characters.extend(t.chars());
            spaces += usize::from(t.len() > 2 && t.chars().all(|c| c == ' '));
            equal += usize::from(t.len() > 2 && t.chars().all(|c| c != ' ' && t.starts_with(c)));
        }
        assert_eq!((lengths, characters.into_iter().collect::<String>()), ([true; 13], "\t\n ,-019AZabzé€😀".to_string()));
        assert!(spaces > 5 && equal > 5, "{spaces} {equal}");
    }
}
