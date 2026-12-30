// Speed test: counts the words of a text of 4 MB in a sorted list, and shows the most
// frequent ones. Measures `push_str`, index checks, parts of a text, comparisons of texts and
// `insert` into a list of structs that own a text. The Vet version is words.vet, and run.py
// compares both.
//
// Each round makes another text, so no round can use the result of an earlier one.

use std::cmp::Ordering;

const WORDS: usize = 5000;
const SIZE: usize = 4_000_000;

struct Count {
    word: String,
    times: i64,
}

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

/// The place of `word`, or the place where it must go. No word is in the list twice.
fn place_of(counts: &[Count], word: &str) -> usize {
    let mut low = 0;
    let mut high = counts.len();
    while low < high {
        let middle = (low + high) / 2;
        match counts[middle].word.as_str().cmp(word) {
            Ordering::Equal => return middle,
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
        }
    }
    low
}

fn add(counts: &mut Vec<Count>, word: &str) {
    let i = place_of(counts, word);
    if i < counts.len() && counts[i].word == word {
        counts[i].times += 1;
    } else {
        counts.insert(i, Count { word: word.to_string(), times: 1 });
    }
}

/// Each word of `text` ends with a space.
fn count_words(text: &str) -> Vec<Count> {
    let mut counts = Vec::new();
    let mut start = 0;
    for (i, byte) in text.bytes().enumerate() {
        if byte == b' ' {
            add(&mut counts, &text[start..i]);
            start = i + 1;
        }
    }
    counts
}

/// The place of the most frequent word, and of the first one if several are equal.
fn most_frequent(counts: &[Count]) -> usize {
    let mut best = 0;
    for i in 0..counts.len() {
        if counts[i].times > counts[best].times {
            best = i;
        }
    }
    best
}

fn main() {
    let mut seed = 1;
    for _ in 0..5 {
        let words = make_words(&mut seed);
        let text = make_text(&words, &mut seed);
        let mut counts = count_words(&text);
        println!("{}", counts.len());
        for _ in 0..20 {
            let best = most_frequent(&counts);
            let found = counts.remove(best);
            println!("{} {}", found.word, found.times);
        }
    }
}
