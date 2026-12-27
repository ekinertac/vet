// Speed test: prime sieve. Measures index checks and writes to a large array. The Vet
// version is sieve.vet, and run.py compares both.
//
// The sieve runs many times. Each run has another limit, so no run can use the result
// of an earlier one.

fn count_primes(limit: i64) -> i64 {
    let mut prime = [true; 1_000_000];
    prime[0] = false;
    prime[1] = false;
    let mut n = 2;
    while n * n < limit {
        if prime[n as usize] {
            let mut k = n * n;
            while k < limit {
                prime[k as usize] = false;
                k += n;
            }
        }
        n += 1;
    }
    prime[..limit as usize].iter().filter(|p| **p).count() as i64
}

fn main() {
    let mut total = 0;
    for round in 0..200 {
        total += count_primes(1_000_000 - round * 1000);
    }
    println!("{}", count_primes(1_000_000));
    println!("{}", total);
}
