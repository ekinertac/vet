// The keys of a run in `vet check`, where `wait_byte` reads no terminal and no time passes: a
// short list of bytes with times, and then the end of the input.
//
// Called by: `inputs.rs` (makes the list, makes it smaller, and keeps it in a token), `interp.rs`
// (`Keys`, its input and its clock), `verify.rs` (the line of a report), and tests.
// Depends on: `value.rs`, `Rng` of `inputs.rs`, `char_lit` of `format.rs`.
//
// Constraints:
// - The list is one `Value` behind the arguments of a function with `Func::waits`, and of no
//   other: a list of Ints with two for each byte, the milliseconds before it and the byte
//   itself. So whatever works on the arguments of a run also has the keys.
// - A list always ends, so a loop that stops at the end of the input always finishes.
// - What the clock does here, `vet_wait_byte` in `runtime/vet_rt.h` does with real time.

use crate::format::char_lit;
use crate::inputs::{Range, Rng};
use crate::value::{Items, Value, NOWHERE};
use std::collections::VecDeque;

/// Milliseconds since the byte before, and the byte.
type Key = (i64, u8);

/// The longest time before a byte. A loop that draws 50 pictures in a second still gets to the
/// end of a list in one run.
const LONGEST: i64 = 2_000;

fn value(keys: &[Key]) -> Value {
    Value::List(Items::new(keys.iter().flat_map(|(time, byte)| [*time, i64::from(*byte)]).map(|n| Value::Int(n, NOWHERE)).collect()), NOWHERE)
}

fn keys(v: &Value) -> Vec<Key> {
    let ints: Vec<i64> = v.parts().iter().filter_map(|n| if let Value::Int(n, _) = n { Some(*n) } else { None }).collect();
    ints.chunks_exact(2).map(|key| (key[0], key[1] as u8)).collect()
}

/// A value as `value` makes it, from Ints that can come from outside. `None` if no run can
/// have them.
pub(crate) fn checked(ints: &[i64]) -> Option<Value> {
    let is_right = ints.len() % 2 == 0 && ints.chunks_exact(2).all(|key| key[0] >= 0 && (0..=255).contains(&key[1]));
    is_right.then(|| value(&ints.chunks_exact(2).map(|key| (key[0], key[1] as u8)).collect::<Vec<_>>()))
}

/// Bytes that all come at once, as from a pipe.
pub fn at_once(bytes: &[u8]) -> Value {
    value(&bytes.iter().map(|b| (0, *b)).collect::<Vec<_>>())
}

/// A list of keys with their times: each text comes so many milliseconds after the one before.
pub fn timed(texts: &[(i64, &str)]) -> Value {
    value(&texts.iter().flat_map(|(time, text)| text.bytes().enumerate().map(|(i, b)| (if i == 0 { *time } else { 0 }, b))).collect::<Vec<_>>())
}

// ---------------------------------------------------------------- making a list

/// A list for one run. `near` are the numbers and characters in the source of the function:
/// some are keys that it asks for, and some are times.
pub(crate) fn drawn(rng: &mut Rng, near: &[i64], range: Range) -> Value {
    let asked: Vec<u8> = near.iter().filter_map(|n| u8::try_from(*n).ok()).collect();
    let times: Vec<i64> = near.iter().copied().filter(|n| (1..=LONGEST).contains(n)).collect();
    let (most, longest) = if range == Range::Tiny { (3, 100) } else { (12, LONGEST) };
    let mut all = vec![];
    for _ in 0..rng.below(most + 1) {
        let time = match rng.below(8) {
            0..=3 => 0,
            4 | 5 => rng.between(1, 100),
            // The time of the program itself, one less and one more: what comes first then?
            6 if !times.is_empty() => (rng.pick(&times) + rng.between(-1, 1)).min(longest),
            _ => rng.between(1, longest),
        };
        let byte = match rng.below(16) {
            // An arrow is three bytes at the same moment.
            0..=3 => {
                all.extend([(time, 27), (0, b'['), (0, rng.pick(b"ABCD"))]);
                continue;
            }
            4..=6 if !asked.is_empty() => rng.pick(&asked),
            4..=8 => rng.between(97, 122) as u8,
            9 => rng.between(65, 90) as u8,
            10 => rng.between(48, 57) as u8,
            11 | 12 => b' ',
            13 => b'\n',
            14 => 27,
            _ => rng.below(256) as u8,
        };
        all.push((time, byte));
    }
    value(&all)
}

/// Makes the list smaller for as long as `fails` stays true: fewer bytes, then shorter times,
/// then an ordinary letter.
pub(crate) fn shrink(list: Value, fails: &mut dyn FnMut(&Value) -> bool) -> Value {
    let mut all = keys(&list);
    let mut size = all.len();
    while size > 0 {
        let mut at = 0;
        while at < all.len() {
            let mut fewer = all.clone();
            fewer.drain(at..(at + size).min(all.len()));
            if fails(&value(&fewer)) {
                all = fewer;
            } else {
                at += size;
            }
        }
        size /= 2;
    }
    for i in 0..all.len() {
        let mut fails_with = |key: Key| {
            let mut other = all.clone();
            other[i] = key;
            fails(&value(&other))
        };
        // `time` always shows the bug, and no time below `from` that was tried does.
        let (mut from, (mut time, mut byte)) = (0, all[i]);
        while from < time {
            let middle = (from + time) / 2;
            if fails_with((middle, byte)) {
                time = middle;
            } else {
                from = middle + 1;
            }
        }
        if byte != b'a' && fails_with((time, b'a')) {
            byte = b'a';
        }
        all[i] = (time, byte);
    }
    value(&all)
}

// ---------------------------------------------------------------- a run

/// The input and the clock of one run.
#[derive(Default)]
pub(crate) struct Keys {
    list: VecDeque<Key>,
    /// How many calls got the end.
    ends: u32,
}

impl Keys {
    pub(crate) fn new(list: &Value) -> Keys {
        Keys { list: keys(list).into(), ends: 0 }
    }

    /// The program does not stop at the end of the input. One or two calls more can be the
    /// loops around the first one, which still have to see it.
    pub(crate) fn is_end_ignored(&self) -> bool {
        self.ends > 3
    }

    /// `wait_byte` with this `left`, which is not below 0: the byte, and the new `left`.
    pub(crate) fn wait(&mut self, left: i64) -> (Option<u8>, i64) {
        let Some((time, byte)) = self.list.front_mut() else {
            self.ends += 1;
            return (None, left.max(1));
        };
        if *time <= left {
            let found = (Some(*byte), left - *time);
            self.list.pop_front();
            return found;
        }
        // Real time passes also for a program that only looks again and again.
        *time -= left.max(1);
        (None, 0)
    }
}

// ---------------------------------------------------------------- a report

/// The name of the keys in a report. No variable can have it.
pub(crate) const NAME: &str = "wait_byte";

/// All keys in one line, as Vet writes them: `27 '[' 'A' (500 ms) 'q' end`.
pub(crate) fn shown(list: &Value) -> String {
    let mut out = String::new();
    for (time, byte) in keys(list) {
        if time > 0 {
            out += &format!("({time} ms) ");
        }
        out += &if matches!(byte, b' '..=b'~' | b'\n') { char_lit(u32::from(byte)) } else { byte.to_string() };
        out.push(' ');
    }
    out + "end"
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What a loop gets: each byte with the time that is left, then `None` with the new `left`.
    fn run(list: &Value, left: i64, times: usize) -> Vec<(Option<u8>, i64)> {
        let mut keys = Keys::new(list);
        (0..times).map(|_| keys.wait(left)).collect()
    }

    #[test]
    fn the_clock() {
        let list = timed(&[(3, "a"), (10, "b")]);
        assert_eq!(run(&list, 10, 4), [(Some(b'a'), 7), (Some(b'b'), 0), (None, 10), (None, 10)]);
        assert_eq!(run(&list, 9, 4), [(Some(b'a'), 6), (None, 0), (Some(b'b'), 8), (None, 9)]);
        // `None` with more than 0 is always the end, and a program that only looks gets there.
        assert_eq!(run(&timed(&[(2, "a")]), 0, 4), [(None, 0), (None, 0), (Some(b'a'), 0), (None, 1)]);
    }

    #[test]
    fn keys_of_programs_come_often() {
        let mut rng = Rng::new(1);
        let lists: Vec<Vec<Key>> = (0..250).map(|_| keys(&drawn(&mut rng, &[i64::from(b'~'), 700], Range::Small))).collect();
        let count = |wanted: &dyn Fn(&[Key]) -> bool| lists.iter().filter(|l| wanted(l)).count();
        let has = |text: &'static [u8]| move |l: &[Key]| l.windows(text.len()).any(|w| w.iter().map(|k| k.1).eq(text.iter().copied()));
        for arrow in [b"\x1b[A", b"\x1b[B", b"\x1b[C", b"\x1b[D"] {
            assert!(count(&has(arrow)) > 40, "{arrow:?}");
        }
        assert!(count(&has(b" ")) > 80 && count(&has(b"\n")) > 50 && count(&has(b"~")) > 80, "space, enter and a key of the program");
        assert!((b'a'..=b'z').all(|c| lists.iter().flatten().any(|k| k.1 == c)) && (b'0'..=b'9').all(|c| lists.iter().flatten().any(|k| k.1 == c)));
        // A part of a character such as `é`, which many programs forget.
        assert!(count(&|l| l.iter().any(|k| k.1 > 127)) > 20);
        assert!(count(&|l| l.is_empty()) > 5 && count(&|l| l.iter().any(|k| k.0 == 700)) > 5 && lists.iter().flatten().all(|k| (0..=LONGEST).contains(&k.0)));
    }

    #[test]
    fn a_list_gets_small() {
        let list = timed(&[(5, "xy"), (900, "q"), (7, "\x1b[A"), (0, "zz")]);
        // The sum of the times before `q`, and any byte after it.
        let small = shrink(list, &mut |v| {
            let all = keys(v);
            let at = all.iter().position(|k| k.1 == b'q');
            at.is_some_and(|at| all[..=at].iter().map(|k| k.0).sum::<i64>() >= 300 && at + 1 < all.len())
        });
        assert_eq!(shown(&small), "(300 ms) 'q' 'a' end");
    }

    #[test]
    fn values_from_outside_are_checked() {
        assert!(checked(&[0, 255, 5, 0]).is_some() && checked(&[]).is_some());
        for wrong in [&[0][..], &[-1, 5], &[0, 256], &[0, -1]] {
            assert!(checked(wrong).is_none(), "{wrong:?}");
        }
        assert_eq!(shown(&timed(&[(0, "\x1b[A"), (500, "' "), (0, "\n\x7f")])), r"27 '[' 'A' (500 ms) '\'' ' ' '\n' 127 end");
    }
}
