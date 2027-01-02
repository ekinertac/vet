// Runtime values of the interpreter. Each number, Bool and Text remembers where
// it was made, so a bug report can name the line that produced a bad value.
//
// Used by: `interp.rs`, and by the input generator and `vet check` (Task 6),
// which build arguments and print them. The C runtime (Task 8) must print
// floats exactly as `float_text` does, and a text in a report as `quoted_text`.
// Depends on: `lexer.rs` for `Span`, `map.rs` for the entries of a map, `typed.rs` for the names of types and fields,
// `report.rs` for the form of control characters.
//
// Constraints:
// - A copy keeps every origin. Only a literal or an operation makes a new one.
// - `Value` has no `==`, because that would compare origins. Use `same`.
// - The functions here recurse over types, which have at most 200 levels.
// - A `Value` has at most 32 bytes, because the interpreter moves values all the time.
// - A clone of a text or a list costs the same for each length, because it shares the
//   bytes or the elements. So a `read` argument is a clone, and a part `x[a..b]` of a text
//   or a list shares them too. A change of a shared one copies it first, so nothing may keep
//   a clone longer than it needs it, or a loop with `push` would copy the list each time.
//   The same is true for the entries of a map.

use std::sync::Arc;

use crate::lexer::Span;
use crate::map::Entries;
use crate::report::control_text;
use crate::typed::{FieldDef, Func, Program, Ty, TyId};

/// The place that made a value: a literal or an operation in a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Origin {
    /// Index into `Program::funcs`, or `INPUT`.
    pub func: u32,
    pub span: Span,
}

/// `Origin::func` of a generated input. The span has no meaning then.
pub const INPUT: u32 = u32::MAX;

/// The origin of a value that no source line made, such as a generated input.
pub const NOWHERE: Origin = Origin { func: INPUT, span: Span { start: 0, end: 0 } };

/// The bytes from `start` to `end` of a shared text. Both are at a character border. The
/// value of a variable that owns its text always covers all of it.
#[derive(Clone, Debug)]
pub struct Chars {
    all: Arc<String>,
    start: u32,
    end: u32,
}

impl Chars {
    /// A text over 4 GiB cannot exist: the step limit stops the program long before.
    pub fn new(text: String) -> Chars {
        let end = u32::try_from(text.len()).expect("the step limit keeps texts short");
        Chars { all: Arc::new(text), start: 0, end }
    }

    pub fn as_str(&self) -> &str {
        &self.all[self.start as usize..self.end as usize]
    }

    /// The bytes from `from` to `to` of this text, which must be at character borders. They
    /// are shared, as for a clone.
    pub fn part(&self, from: usize, to: usize) -> Chars {
        debug_assert!(self.as_str().get(from..to).is_some(), "the caller checks the ends");
        Chars { all: self.all.clone(), start: self.start + from as u32, end: self.start + to as u32 }
    }

    /// Whether another value has the same bytes, so that `append` must copy them first.
    pub fn is_shared(&self) -> bool {
        Arc::strong_count(&self.all) > 1
    }

    /// Puts `more` after the text. Only for the text of a variable, which covers all.
    pub fn append(&mut self, more: &str) {
        debug_assert!(self.start == 0 && self.end as usize == self.all.len(), "only an owner can append");
        let all = Arc::make_mut(&mut self.all);
        all.push_str(more);
        self.end = u32::try_from(all.len()).expect("the step limit keeps texts short");
    }
}

/// The elements from `start` to `end` of a list, shared by all clones and parts. The value
/// of a variable that owns its list always covers all of it. A run (`Hold::EditRun`) has the
/// whole list of its caller for the time of a call, and can cover less.
#[derive(Clone, Debug)]
pub struct Items {
    all: Arc<Vec<Value>>,
    start: u32,
    /// `TO_THE_END`, or the place behind the last element of a part.
    end: u32,
}

/// An owner covers all elements also after a change, so it does not store their number.
const TO_THE_END: u32 = u32::MAX;

impl Items {
    pub fn new(all: Vec<Value>) -> Items {
        Items { all: Arc::new(all), start: 0, end: TO_THE_END }
    }

    pub fn as_slice(&self) -> &[Value] {
        match self.end {
            TO_THE_END => &self.all,
            end => &self.all[self.start as usize..end as usize],
        }
    }

    /// The elements from `from` to `to`, shared as for a clone.
    pub fn part(&self, from: usize, to: usize) -> Items {
        debug_assert!(self.as_slice().get(from..to).is_some(), "the caller checks the ends");
        let place = |n: usize| u32::try_from(self.start as usize + n).expect("the step limit keeps lists short");
        Items { all: self.all.clone(), start: place(from), end: place(to) }
    }

    /// All elements, to change also how many there are. Copies the `Vec` first if a clone still
    /// shares it. Only for the list of a variable, which covers all.
    pub fn change(&mut self) -> &mut Vec<Value> {
        debug_assert!(self.end == TO_THE_END, "only an owner can change the length");
        Arc::make_mut(&mut self.all)
    }

    /// The elements that this value covers, to change them, as `change` does.
    pub fn change_elements(&mut self) -> &mut [Value] {
        let all = Arc::make_mut(&mut self.all);
        match self.end {
            TO_THE_END => all,
            end => &mut all[self.start as usize..end as usize],
        }
    }

    /// Covers only the elements from `from` to `to` of those that it covers now, and returns
    /// what `widen` needs. It can be the start of a run in another run.
    pub fn narrow(&mut self, from: usize, to: usize) -> (u32, u32) {
        let before = (self.start, self.end);
        let part = self.part(from, to);
        (self.start, self.end) = (part.start, part.end);
        before
    }

    /// Covers again what it did before `narrow`.
    pub fn widen(&mut self, before: (u32, u32)) {
        (self.start, self.end) = before;
    }

    /// All elements, also those that this value does not cover.
    pub fn into_all(self) -> Vec<Value> {
        Arc::try_unwrap(self.all).unwrap_or_else(|shared| shared.to_vec())
    }

    /// Whether another value shares the elements, so that `change` copies them.
    pub fn is_shared(&self) -> bool {
        Arc::strong_count(&self.all) > 1
    }
}

/// The type is not stored: the typed tree knows it everywhere.
#[derive(Clone, Debug)]
pub enum Value {
    Int(i64, Origin),
    Float(f64, Origin),
    Bool(bool, Origin),
    /// The origin is the literal or the call that made it, or the last call of a built-in
    /// function that changed its length.
    Text(Chars, Origin),
    Array(Vec<Value>),
    /// The origin is the same as for a text.
    List(Items, Origin),
    /// The origin is the same as for a text: only a new key and `remove` change it.
    Map(Arc<Entries>, Origin),
    /// Fields in the order of the declaration.
    Struct(Vec<Value>),
    /// An enum or an error.
    Enum { variant: u32, fields: Vec<Value> },
    /// The result of a function without `->`, and what a slot holds before its variable
    /// has a value and after the value moved away.
    Unit,
}

impl Value {
    /// `==` of Vet. Origins do not count. Floats follow IEEE at every level, so
    /// a value that holds a nan is not the same as itself.
    pub fn same(&self, other: &Value) -> bool {
        let all = |a: &[Value], b: &[Value]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same(y));
        match (self, other) {
            (Value::Int(a, _), Value::Int(b, _)) => a == b,
            (Value::Float(a, _), Value::Float(b, _)) => a == b,
            (Value::Bool(a, _), Value::Bool(b, _)) => a == b,
            (Value::Text(a, _), Value::Text(b, _)) => a.as_str() == b.as_str(),
            (Value::Array(a), Value::Array(b)) | (Value::Struct(a), Value::Struct(b)) => all(a, b),
            (Value::List(a, _), Value::List(b, _)) => all(a.as_slice(), b.as_slice()),
            (Value::Map(a, _), Value::Map(b, _)) => a.same(b),
            (Value::Enum { variant: v, fields: a }, Value::Enum { variant: w, fields: b }) => v == w && all(a, b),
            (Value::Unit, Value::Unit) => true,
            _ => false,
        }
    }

    /// For two values that are `same`: each map also has its entries in the same order. `==` of Vet
    /// ignores the order, but a loop shows it, so these are different inputs for a function.
    pub fn has_order_of(&self, other: &Value) -> bool {
        match (self, other) {
            // A key holds no map.
            (Value::Map(a, _), Value::Map(b, _)) => a.iter().zip(b.iter()).all(|((k, v), (l, w))| k.same(l) && v.has_order_of(w)),
            _ => self.parts().iter().zip(other.parts()).all(|(a, b)| a.has_order_of(b)),
        }
    }

    /// The values directly inside this one. For a map these are the keys and values with the
    /// holes between them, see `map.rs`.
    pub fn parts(&self) -> &[Value] {
        match self {
            Value::Map(map, _) => map.slots(),
            Value::Array(v) | Value::Struct(v) | Value::Enum { fields: v, .. } => v,
            Value::List(items, _) => items.as_slice(),
            _ => &[],
        }
    }

    /// What a clone costs: 1 for each number, text, list or map, and 8 for each other value with
    /// parts, because the copy needs its own allocation there.
    pub fn size(&self) -> u64 {
        match self {
            Value::List(..) | Value::Map(..) => 1,
            // The elements of an array of numbers all count 1.
            Value::Array(v) if v.first().is_some_and(|x| x.origin().is_some()) => 8 + v.len() as u64,
            _ if self.parts().is_empty() => 1,
            _ => 8 + self.parts().iter().map(Value::size).sum::<u64>(),
        }
    }

    /// `size` with the elements of all lists inside: what `copy` and `==` cost.
    pub fn full_size(&self) -> u64 {
        match self.parts() {
            [] => 1,
            // Without a look at each number of a long list.
            [Value::Int(..) | Value::Float(..) | Value::Bool(..) | Value::Text(..), ..] if matches!(self, Value::Array(_) | Value::List(..)) => 8 + self.parts().len() as u64,
            parts => 8 + parts.iter().map(Value::full_size).sum::<u64>(),
        }
    }

    /// The bytes of all texts inside, for the cost of a copy or a comparison.
    pub fn text_bytes(&self) -> usize {
        match self {
            Value::Text(t, _) => t.as_str().len(),
            // Without a look at each element of an array or a list of numbers.
            Value::Array(_) | Value::List(..) if matches!(self.parts().first(), Some(Value::Int(..) | Value::Float(..) | Value::Bool(..))) => 0,
            _ => self.parts().iter().map(Value::text_bytes).sum(),
        }
    }

    /// `copy` of Vet: each text and list in the result has memory of its own.
    pub fn copied(&self) -> Value {
        let all = |parts: &[Value]| parts.iter().map(Value::copied).collect();
        match self {
            Value::List(items, made) => Value::List(Items::new(all(items.as_slice())), *made),
            Value::Map(map, made) => Value::Map(Arc::new(map.map_parts(Value::copied)), *made),
            Value::Text(t, made) => Value::Text(Chars::new(t.as_str().to_string()), *made),
            Value::Array(v) => Value::Array(all(v)),
            Value::Struct(v) => Value::Struct(all(v)),
            Value::Enum { variant, fields } => Value::Enum { variant: *variant, fields: all(fields) },
            Value::Int(..) | Value::Float(..) | Value::Bool(..) | Value::Unit => self.clone(),
        }
    }

    /// `copied` without the places that made it, so a report calls it a generated input.
    pub fn as_input(&self) -> Value {
        let all = |parts: &[Value]| parts.iter().map(Value::as_input).collect();
        match self {
            Value::Int(n, _) => Value::Int(*n, NOWHERE),
            Value::Float(f, _) => Value::Float(*f, NOWHERE),
            Value::Bool(b, _) => Value::Bool(*b, NOWHERE),
            Value::Text(t, _) => Value::Text(Chars::new(t.as_str().to_string()), NOWHERE),
            Value::List(items, _) => Value::List(Items::new(all(items.as_slice())), NOWHERE),
            Value::Map(map, _) => Value::Map(Arc::new(map.map_parts(Value::as_input)), NOWHERE),
            Value::Array(v) => Value::Array(all(v)),
            Value::Struct(v) => Value::Struct(all(v)),
            Value::Enum { variant, fields } => Value::Enum { variant: *variant, fields: all(fields) },
            Value::Unit => Value::Unit,
        }
    }

    /// Whether nothing has moved out of this value. Only the debug build asks. No element
    /// can move out of a list, no value out of a map, and a look at each one would make a loop quadratic.
    pub fn is_whole(&self) -> bool {
        match self {
            Value::Unit => false,
            Value::List(..) | Value::Map(..) => true,
            _ => self.parts().iter().all(Value::is_whole),
        }
    }

    /// The origin of a number, Bool, Text, list or map.
    pub fn origin(&self) -> Option<Origin> {
        match self {
            Value::Int(_, o) | Value::Float(_, o) | Value::Bool(_, o) | Value::Text(_, o) | Value::List(_, o) | Value::Map(_, o) => Some(*o),
            _ => None,
        }
    }
}

/// Text of a value for reports only. It looks like Vet source but may not parse:
/// `nan` and `inf` have no literal, and long arrays and large values are cut:
/// `[0, 0, 0, 0, 0, 0, 0, 0, ... 92 more]`. The names of types are for the reader of the
/// function `func`.
pub fn value_text(p: &Program, func: &Func, ty: TyId, v: &Value) -> String {
    let mut shown = Shown { viewer: p.file_at(func.span.start), left: SHOWN_NUMBERS, out: String::new() };
    write_value(p, ty, v, &mut shown);
    shown.out
}

/// The most elements of one array or list, or entries of one map, that a report shows.
pub(crate) const SHOWN: usize = 8;

/// The most numbers that the text of one value shows. Arrays inside arrays can be
/// long although each one is short.
pub(crate) const SHOWN_NUMBERS: u32 = 50;

/// The text of a value while it is made.
struct Shown {
    viewer: u32,
    /// How many numbers the text may still show.
    left: u32,
    out: String,
}

fn write_value(p: &Program, ty: TyId, v: &Value, shown: &mut Shown) {
    let Shown { viewer, out, .. } = shown;
    match (v, p.types[ty as usize]) {
        (Value::Array(_) | Value::List(..), Ty::Array { elem, .. } | Ty::List { elem }) => {
            let items = v.parts();
            out.push_str(if matches!(v, Value::List(..)) { "list [" } else { "[" });
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    shown.out.push_str(", ");
                }
                if i == SHOWN || shown.left == 0 {
                    shown.out.push_str(&format!("... {} more", items.len() - i));
                    break;
                }
                write_value(p, elem, item, shown);
            }
            shown.out.push(']');
            return;
        }
        (Value::Map(map, _), Ty::Map { key, value }) => {
            out.push_str("map [");
            for (i, (k, v)) in map.iter().enumerate() {
                if i > 0 {
                    shown.out.push_str(", ");
                }
                if i == SHOWN || shown.left == 0 {
                    shown.out.push_str(&format!("... {} more", map.len() - i));
                    break;
                }
                write_value(p, key, k, shown);
                shown.out.push_str(": ");
                write_value(p, value, v, shown);
            }
            shown.out.push(']');
            return;
        }
        (Value::Struct(fields), Ty::Struct(id)) => {
            let def = &p.structs[id as usize];
            out.push_str(&p.name_for(*viewer, def.span, def.plain_name()));
            return write_fields(p, &def.fields, fields, shown);
        }
        (Value::Enum { variant, fields }, Ty::Enum(id) | Ty::Error(id)) => {
            let def = &p.enums[id as usize];
            let variant = &def.variants[*variant as usize];
            out.push_str(&format!("{}.{}", p.name_for(*viewer, def.span, def.plain_name()), variant.name));
            if !fields.is_empty() {
                write_fields(p, &variant.fields, fields, shown);
            }
        }
        (Value::Int(n, _), _) => out.push_str(&n.to_string()),
        (Value::Float(f, _), _) => out.push_str(&float_text(*f)),
        (Value::Bool(b, _), _) => out.push_str(&b.to_string()),
        (Value::Text(t, _), _) => out.push_str(&quoted_text(t.as_str())),
        _ => out.push_str("nothing"),
    }
    shown.left = shown.left.saturating_sub(1);
}

fn write_fields(p: &Program, defs: &[FieldDef], fields: &[Value], shown: &mut Shown) {
    shown.out.push_str(" { ");
    for (i, (def, field)) in defs.iter().zip(fields).enumerate() {
        if i > 0 {
            shown.out.push_str(", ");
        }
        if shown.left == 0 {
            shown.out.push_str("...");
            break;
        }
        shown.out.push_str(&format!("{}: ", def.name));
        write_value(p, def.ty, field, shown);
    }
    shown.out.push_str(" }");
}

/// The most characters of a text that a report shows.
const SHOWN_CHARACTERS: usize = 60;

/// A text as in the source, with its escapes. A long one is cut: `"abc" ... 40 more
/// bytes`. `visible` in `report.rs` shows the other hidden characters, and `vet_err_quoted`
/// in the C runtime does both.
pub(crate) fn quoted_text(text: &str) -> String {
    let end = text.char_indices().nth(SHOWN_CHARACTERS).map_or(text.len(), |(i, _)| i);
    let mut out = String::from('"');
    for c in text[..end].chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\\' | '"' => out.extend(['\\', c]),
            c if c.is_control() => out.push_str(&control_text(c)),
            _ => out.push(c),
        }
    }
    out.push('"');
    if end < text.len() {
        out.push_str(&format!(" ... {} more bytes", text.len() - end));
    }
    out
}

/// The shortest text that reads back as the same number. Exponents from -5 to 16
/// give normal notation with a decimal point (`0.1`, `120.0`), others give
/// `1.5e300`. The C runtime builds the text in the same steps, so this uses only
/// what `printf("%.*e")` can also do.
pub fn float_text(f: f64) -> String {
    if f.is_nan() {
        return "nan".to_string();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf" } else { "-inf" }.to_string();
    }
    // 17 digits always read back, so the loop needs to try only 1 to 16.
    let text = (0..16).map(|n| format!("{f:.n$e}")).find(|t| t.parse() == Ok(f)).unwrap_or_else(|| format!("{f:.16e}"));
    let (number, exponent) = text.split_once('e').expect("`{:e}` writes an exponent");
    let exponent: i32 = exponent.parse().expect("the exponent is a number");
    if !(-5..=16).contains(&exponent) {
        return text;
    }
    let (sign, number) = number.strip_prefix('-').map_or(("", number), |n| ("-", n));
    let digits = number.replace('.', "");
    if exponent < 0 {
        return format!("{sign}0.{}{digits}", "0".repeat(-exponent as usize - 1));
    }
    let point = exponent as usize + 1;
    let digits = format!("{digits:0<point$}");
    let (whole, part) = digits.split_at(point);
    format!("{sign}{whole}.{}", if part.is_empty() { "0" } else { part })
}

#[test]
fn values_stay_small() {
    assert!(std::mem::size_of::<Value>() <= 32, "{}", std::mem::size_of::<Value>());
}
