// Speed test: counts 2,000,000 numbers in a `HashMap` with about 430,000 keys, removes half of the keys,
// and adds up the rest. Measures a map that is larger than the fast memory of the processor: its
// growth, `get_mut`, `insert`, `remove` and a loop over the entries. The Vet version is
// mapnumbers.vet, and run.py compares both.
//
// - The map has the usual hash of the standard library, because that is what people use, and it has
//   a random start as the one of Vet.
// - Each round has other numbers, so no round can use the result of an earlier one.

use std::collections::HashMap;

const NUMBERS: i64 = 2_000_000;
const KEYS: i64 = 500_000;

/// The next number of a simple random formula, from 0 to 32767. The low bits of the seed
/// repeat too soon, so they are not used.
fn next_random(seed: &mut i64) -> i64 {
    *seed = (*seed * 1_103_515_245 + 12_345) % 2_147_483_648;
    *seed / 65536
}

fn count_numbers(seed: &mut i64) -> HashMap<i64, i64> {
    let mut counts = HashMap::new();
    for _ in 0..NUMBERS {
        let high = next_random(seed) * 32768;
        let n = (high + next_random(seed)) % KEYS * 1_000_003;
        if let Some(count) = counts.get_mut(&n) {
            *count += 1;
        } else {
            counts.insert(n, 1);
        }
    }
    counts
}

fn main() {
    let mut seed = 1;
    for _ in 0..5 {
        let mut counts = count_numbers(&mut seed);
        println!("{}", counts.len());
        let mut removed = 0;
        for i in 0..KEYS / 2 {
            if let Some(count) = counts.remove(&(i * 2 * 1_000_003)) {
                removed += count;
            }
        }
        println!("{removed}");
        let mut sum = 0;
        for (n, count) in &counts {
            sum += n / 1_000_003 * count;
        }
        println!("{sum}");
    }
}
