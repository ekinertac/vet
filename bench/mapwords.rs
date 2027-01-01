// Speed test: counts the words of a text of 4 MB in a `HashMap`, and shows the most frequent ones.
// Measures `get_mut`, `insert` and `remove` with keys that are parts of a text, and a loop over the
// entries. The Vet version is mapwords.vet, and run.py compares both.
//
// - The map has the usual hash of the standard library, because that is what people use, and it has
//   a random start as the one of Vet.
// - Each round makes another text, so no round can use the result of an earlier one.

use std::collections::HashMap;

const WORDS: usize = 5000;
const SIZE: usize = 4_000_000;

/// The next number of a simple random formula, from 0 to 32767. The low bits of the seed
/// repeat too soon, so they are not used.
fn next_random(seed: &mut i64) -> usize {
    *seed = (*seed * 1_103_515_245 + 12_345) % 2_147_483_648;
    (*seed / 65536) as usize
}

fn make_words(seed: &mut i64) -> Vec<String> {
    let mut words = Vec::new();
    for _ in 0..WORDS {
        let mut word = String::new();
        for _ in 0..2 + next_random(seed) % 9 {
            word.push((b'a' + (next_random(seed) % 26) as u8) as char);
        }
        words.push(word);
    }
    words
}

/// The product of two random numbers makes the first words more frequent than the last ones,
/// as in a real text.
fn make_text(words: &[String], seed: &mut i64) -> String {
    let mut text = String::new();
    while text.len() < SIZE {
        let a = next_random(seed) % WORDS;
        let b = next_random(seed) % WORDS;
        text.push_str(&words[a * b / WORDS]);
        text.push_str(" ");
    }
    text
}

fn add(counts: &mut HashMap<String, i64>, word: &str) {
    if let Some(n) = counts.get_mut(word) {
        *n += 1;
    } else {
        counts.insert(word.to_string(), 1);
    }
}

/// Each word of `text` ends with a space.
fn count_words(text: &str) -> HashMap<String, i64> {
    let mut counts = HashMap::new();
    let mut start = 0;
    for (i, byte) in text.bytes().enumerate() {
        if byte == b' ' {
            add(&mut counts, &text[start..i]);
            start = i + 1;
        }
    }
    counts
}

/// The most frequent word, and the first one in the alphabet if several are equal.
fn most_frequent(counts: &HashMap<String, i64>) -> String {
    let mut best = String::new();
    let mut times = 0;
    for (word, &n) in counts {
        if n > times || n == times && *word < best {
            best = word.clone();
            times = n;
        }
    }
    best
}

fn main() {
    let mut seed = 1;
    for _ in 0..10 {
        let words = make_words(&mut seed);
        let text = make_text(&words, &mut seed);
        let mut counts = count_words(&text);
        println!("{}", counts.len());
        for _ in 0..20 {
            let word = most_frequent(&counts);
            println!("{} {}", word, counts[&word]);
            counts.remove(&word);
        }
    }
}
