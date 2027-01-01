// The map of the interpreter: keys with their values, in the order in which the keys were added.
//
// Used by: `value.rs`, which has a shared `Entries` in `Value::Map`, and `interp.rs`, which
// changes them. The C output has its own map, see `emit_map.rs` and `runtime/vet_rt.h`, and must
// give the same results in the same order.
// Depends on: `value.rs` for the keys and values.
//
// How it works: the keys and values stand in one `Vec`, each key before its value. An index from
// each key to its place in the `Vec` makes every search short. `remove` leaves two `Value::Unit`
// there, a hole, so that no later entry has to move.
//
// Constraints:
// - `Value::parts` gives the whole `Vec`, with the holes, and the place of a value in it is the
//   position of a `StepKind::Key`. So the interpreter reaches the value of a key as it reaches an
//   element of a list. Everything that counts, shows or compares entries uses `iter` or `len`.
// - Only `insert` of a new key and `remove` move entries. The rules about overlap let neither run
//   while a loan, a loop or a name of a `match` uses a place in the map.
// - Most of the `Vec` is never holes, so a loop is short and the memory has a limit, also when a
//   program adds and removes keys for ever.
// - The hash has no random start, so each run takes the same steps. Nobody can choose the keys of
//   a program to make it slow here: `vet check` makes them, and its runs have a limit.

use std::collections::hash_map::{DefaultHasher, Entry};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};

use crate::value::Value;

/// A value of a type in `Program::is_key`. It shares the bytes of its texts with the entry.
#[derive(Clone, Debug)]
struct Key(Value);

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        self.0.same(&other.0)
    }
}

// No key holds a `Float`, so each one is equal to itself.
impl Eq for Key {}

impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        fn add<H: Hasher>(v: &Value, state: &mut H) {
            match v {
                Value::Int(n, _) => n.hash(state),
                Value::Bool(b, _) => b.hash(state),
                Value::Text(t, _) => t.as_str().hash(state),
                Value::Enum { variant, .. } => variant.hash(state),
                Value::Struct(fields) => fields.iter().for_each(|f| add(f, state)),
                other => unreachable!("the checker allows no such key: {other:?}"),
            }
        }
        add(&self.0, state);
    }
}

/// Holes that a map may have besides one for each entry.
const FEW_HOLES: usize = 8;

#[derive(Clone, Debug, Default)]
pub struct Entries {
    /// Each key and then its value, or two times `Unit`.
    slots: Vec<Value>,
    /// The place of each value in `slots`.
    index: HashMap<Key, u32, BuildHasherDefault<DefaultHasher>>,
    /// The number of entries before the first one that is no hole. A map keeps its order, so it is
    /// a natural queue, and a program that takes the first key again and again must not pass
    /// all the holes each time.
    first: usize,
}

impl Entries {
    /// A map with these keys, each before its value. Of two equal keys the last value wins.
    pub fn new(slots: Vec<Value>) -> Entries {
        let mut out = Entries::default();
        let mut slots = slots.into_iter();
        while let (Some(key), Some(value)) = (slots.next(), slots.next()) {
            out.insert(key, value);
        }
        out
    }

    pub fn len(&self) -> usize {
        self.index.len()
    }

    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// The keys and values with the holes, see the file header.
    pub fn slots(&self) -> &[Value] {
        &self.slots
    }

    /// The same, to change a value in its place.
    pub fn slots_mut(&mut self) -> &mut [Value] {
        &mut self.slots
    }

    /// Where a loop over the entries starts, as a number of entries with the holes.
    pub fn first(&self) -> usize {
        self.first
    }

    /// The entries in their order.
    pub fn iter(&self) -> impl Iterator<Item = (&Value, &Value)> {
        self.slots[2 * self.first..].chunks_exact(2).map(|entry| (&entry[0], &entry[1])).filter(|(key, _)| !matches!(key, Value::Unit))
    }

    /// The place of the value of this key in `slots`.
    pub fn find(&self, key: &Value) -> Option<usize> {
        // shortcut: the clone shares the bytes of a text, but needs an allocation for a struct.
        self.index.get(&Key(key.clone())).map(|at| *at as usize)
    }

    pub fn get(&self, key: &Value) -> Option<&Value> {
        self.find(key).map(|at| &self.slots[at])
    }

    /// Returns whether the key is new. If not, it keeps its place and the value changes.
    pub fn insert(&mut self, key: Value, value: Value) -> bool {
        let next = u32::try_from(self.slots.len() + 1).expect("the step limit keeps maps short");
        match self.index.entry(Key(key.clone())) {
            Entry::Occupied(found) => {
                self.slots[*found.get() as usize] = value;
                false
            }
            Entry::Vacant(free) => {
                free.insert(next);
                self.slots.extend([key, value]);
                true
            }
        }
    }

    pub fn remove(&mut self, key: &Value) -> Option<Value> {
        let at = self.index.remove(&Key(key.clone()))? as usize;
        self.slots[at - 1] = Value::Unit;
        let value = std::mem::replace(&mut self.slots[at], Value::Unit);
        while matches!(self.slots.get(2 * self.first), Some(Value::Unit)) {
            self.first += 1;
        }
        if self.slots.len() / 2 > 2 * self.len() + FEW_HOLES {
            self.close_holes();
        }
        Some(value)
    }

    fn close_holes(&mut self) {
        self.first = 0;
        self.slots.retain(|v| !matches!(v, Value::Unit));
        for (i, entry) in self.slots.chunks_exact(2).enumerate() {
            *self.index.get_mut(&Key(entry[0].clone())).expect("each key has a place") = 2 * i as u32 + 1;
        }
    }

    /// The same entries without holes, each part made by `part`.
    pub fn map_parts(&self, part: impl Fn(&Value) -> Value) -> Entries {
        Entries::new(self.iter().flat_map(|(key, value)| [part(key), part(value)]).collect())
    }

    /// `==` of Vet: the same keys with the same values, in any order.
    pub fn same(&self, other: &Entries) -> bool {
        self.len() == other.len() && self.iter().all(|(key, value)| other.get(key).is_some_and(|v| v.same(value)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::NOWHERE;

    fn int(n: i64) -> Value {
        Value::Int(n, NOWHERE)
    }

    #[test]
    fn a_map_that_changes_for_ever_stays_small() {
        let mut map = Entries::new((0..10).flat_map(|n| [int(n), int(n)]).collect());
        for n in 10..10_000 {
            assert!(map.insert(int(n), int(n)));
            assert!(map.remove(&int(n - 10)).is_some_and(|v| v.same(&int(n - 10))));
            assert!(map.slots.len() <= 2 * (2 * 11 + FEW_HOLES + 1), "{} places for 10 keys", map.slots.len());
        }
        let keys: Vec<i64> = map.iter().map(|(key, _)| if let Value::Int(n, _) = key { *n } else { panic!("{key:?}") }).collect();
        assert_eq!(keys, (9_990..10_000).collect::<Vec<_>>());
        assert!(keys.iter().all(|n| map.get(&int(*n)).is_some_and(|v| v.same(&int(*n)))));
    }
}
