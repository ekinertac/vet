// Speed test: quicksort in place. Measures index checks, `swap` and parts of a list that a
// function changes. The Vet version is sort.vet, and run.py compares both.
//
// Each round sorts other numbers, so no round can use the result of an earlier one.

const COUNT: usize = 2_000_000;

/// The next number of a simple random formula, from 0 to 2147483647.
fn next_random(seed: &mut i64) -> i64 {
    *seed = (*seed * 1_103_515_245 + 12_345) % 2_147_483_648;
    *seed
}

fn sort<T: PartialOrd>(items: &mut [T]) {
    if items.len() < 2 {
        return;
    }
    let last = items.len() - 1;
    items.swap(last / 2, last);
    let mut p = 0;
    for i in 0..last {
        if items[i] < items[last] {
            items.swap(i, p);
            p += 1;
        }
    }
    items.swap(p, last);
    sort(&mut items[..p]);
    sort(&mut items[p + 1..]);
}

/// A number that depends on the place of each element.
fn checksum(items: &[i64]) -> i64 {
    let mut sum = 0;
    for (i, item) in items.iter().enumerate() {
        sum = (sum + item % 1000 * (i as i64 % 1000)) % 1_000_000_007;
    }
    sum
}

fn main() {
    let mut seed = 1;
    for _ in 0..3 {
        let mut items = Vec::new();
        for _ in 0..COUNT {
            items.push(next_random(&mut seed));
        }
        sort(&mut items);
        println!("{}", items[0]);
        println!("{}", items[COUNT / 2]);
        println!("{}", items[COUNT - 1]);
        println!("{}", checksum(&items));
    }
}
