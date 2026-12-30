// Kernel fannkuch-redux in Rust: the same steps as main.vet, line for line. run.rs builds and
// compares them, with and without overflow checks. The numbers are i64 as in Vet, so each index
// needs `as usize`. A negative number becomes a huge index, and the check of the index finds it.

struct Answer {
    checksum: i64,
    most: i64,
}

// Reverses the first `numbers[0] + 1` elements until the first one is 0. Counts the turns.
fn turns(order: &[i64; 16]) -> i64 {
    let mut numbers = *order;
    let mut count = 0i64;
    let mut first = numbers[0];
    while first != 0 {
        let mut low = 0i64;
        let mut high = first;
        while low < high {
            let kept = numbers[low as usize];
            numbers[low as usize] = numbers[high as usize];
            numbers[high as usize] = kept;
            low = low + 1;
            high = high - 1;
        }
        count = count + 1;
        first = numbers[0];
    }
    count
}

fn fannkuch(n: i64) -> Answer {
    let mut order = [0i64; 16];
    let mut left = [0i64; 16];
    for i in 0..16 {
        order[i as usize] = i;
    }
    let (mut checksum, mut most, mut number) = (0i64, 0i64, 0i64);
    let mut r = n;
    loop {
        while r != 1 {
            left[(r - 1) as usize] = r;
            r = r - 1;
        }
        let count = turns(&order);
        if count > most {
            most = count;
        }
        if number % 2 == 0 {
            checksum = checksum + count;
        } else {
            checksum = checksum - count;
        }
        // The next order: turns the first r + 1 elements by one place.
        loop {
            if r == n {
                return Answer { checksum, most };
            }
            let first = order[0];
            for i in 0..r {
                order[i as usize] = order[(i + 1) as usize];
            }
            order[r as usize] = first;
            left[r as usize] = left[r as usize] - 1;
            if left[r as usize] > 0 {
                break;
            }
            r = r + 1;
        }
        number = number + 1;
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let n: i64 = args.first().map_or(10, |a| a.parse().unwrap_or(0));
    if args.len() > 1 || n < 2 || n > 12 {
        println!("usage: fannkuch-redux [SIZE]");
        std::process::exit(2);
    }
    let answer = fannkuch(n);
    println!("{}\n{}", answer.checksum, answer.most);
}
