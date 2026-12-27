# Speed of Vet compared with Rust

The target of milestone 1 is a ratio of at most 1.10 for each program. The ratio is the time of Vet divided by the time of Rust, so below 1.00 Vet is faster. **Three of four programs reach the target. The sieve does not: it takes 1.32 times the time of Rust.**

## Final measurement

Compiler with both changes for speed, commits 1fb9480 (n-body) and 210731b (sieve), 2026-12-27. The ratio of fib is equal within the noise: it was between 0.96 and 1.00 in all runs.

| Program | Vet | Rust | Ratio | Ratio of user time | Spread of Vet and Rust |
| --- | --- | --- | --- | --- | --- |
| fib | 0.350 s | 0.364 s | 0.96 | 0.96 | 1.07, 1.08 |
| sieve | 0.208 s | 0.158 s | **1.32** | 1.32 | 1.01, 1.03 |
| nbody | 0.234 s | 0.247 s | 0.95 | 0.95 | 1.00, 1.01 |
| mandelbrot | 0.310 s | 0.312 s | 0.99 | 0.99 | 1.01, 1.01 |

## First measurement, before any change for speed

Compiler of commit 0d0e422, with the same programs and the same method.

| Program | Vet | Rust | Ratio | Ratio of user time | Spread of Vet and Rust |
| --- | --- | --- | --- | --- | --- |
| fib | 0.356 s | 0.355 s | 1.00 | 1.00 | 1.07, 1.06 |
| sieve | 0.269 s | 0.153 s | **1.76** | 1.77 | 1.01, 1.03 |
| nbody | 0.396 s | 0.247 s | **1.60** | 1.61 | 1.00, 1.01 |
| mandelbrot | 0.294 s | 0.295 s | 1.00 | 1.00 | 1.01, 1.01 |

## What changed between the two

- n-body, 1.60 to 0.95, commit 1fb9480: a Vet function that changes an array returns a new one. Clang 17 kept two copies of 280 bytes for each step. With twice its normal limit for writing out small loops, the copies disappear. The programs in this repository grow by about 9%.
- Sieve, 1.76 to 1.32, commit 210731b: without this commit the ratio is 1.75. `if cond { count = count + 1; }` is now an addition of 1 or 0 without a branch. The overflow check stays. This costs time in one case: a short loop whose condition is almost never true became 12% slower. A test with a random condition became 44% faster.

## Why the sieve is still slower

The difference is 0.050 s. Both parts are about loops over a range that is known only when the program runs.

- About half is the loop that marks the multiples. Rust writes four elements in each turn of the loop, and Vet writes one. Clang 17 and Clang 23 both do this with our C code. We do not know why rustc finds the faster form.
- About half is the index check in the loop that counts. Rust makes a slice, `prime[..limit]`, and checks the range once. Vet has no slices, so it checks each index.

The Rust version counts with an iterator, because a good Rust programmer writes it like this. With a plain loop in Rust, the first ratio was 1.03 and not 1.76. The two versions do not do the same work here: Rust counts with `Iterator::count`, which has no overflow check, and Vet checks each addition.

## Why the other ratios can be trusted

- The assembly of fib is almost the same on both sides, with two real calls. The two are equal within the noise.
- In n-body, Clang calculates four pairs of bodies two at a time, and rustc three. This explains why Vet is a little faster. Neither side joins a multiplication and an addition into one instruction. The counters of the step loops in the Rust version are i32, because Rust infers this type, and in Vet every counter is 64-bit. They are a very small part of the work of a step.
- In Mandelbrot, both inner loops have the same float instructions, and nothing is calculated at compile time. The program does 161 million steps.
- Each run of the sieve has another limit, so no run can reuse an earlier one.
- Both languages print the same text for all programs. The n-body energies -0.169075164 (start) and -0.169083134 (after 5,000,000 steps) are the values that other people published for this problem. The programs print more digits; the energies here are rounded to 9 digits. The value after 10,000,000 steps is only compared with Rust.

## How it was measured

- `python3 bench/run.py` builds everything, compares the output, and measures. It takes about 30 seconds, and more if noisy pairs are measured again.
- Each program runs once to warm up. Then both run 10 times, and the one that starts changes each time. The tables show the median of the wall time.
- The spread is the slowest run divided by the fastest. A pair with a spread over 1.15 is measured again.
- Sizes: `fib(41)`; 201 sieves with limits from 801,000 to 1,000,000; n-body with 10,000,000 steps; Mandelbrot with 1400 by 1400 points and at most 200 steps for each point. The sizes were chosen from the time of the Rust version alone.
- Machine: Mac mini with Apple M4 (Mac16,10), 32 GB, macOS 15.6.1. A person used it at the same time.
- Rust: rustc 1.100.1 (LLVM 23.1.8), `rustc -C opt-level=3 -C overflow-checks=on -o target/bench/NAME-rust bench/NAME.rs`.
- Vet: `target/release/vet build bench/NAME.vet -o target/bench/NAME-vet`. This calls Apple Clang 17.0.0 (clang-1700.6.4.2) with `-std=c11 -O3 -mllvm -unroll-threshold=600 -ffp-contract=off -fno-finite-loops -Wall -Werror=return-type -fbracket-depth=4096`. The first measurement did not have `-mllvm -unroll-threshold=600`.

## Limits

- These are four small programs on one machine. They have no text, no memory from the heap and no input, because Vet does not have them yet.
- The two compilers use different versions of LLVM. A part of each difference can come from that and not from the language.
- An array that is too large for registers is still copied when a function takes it and returns a new one. Rust changes it in place with `&mut`. No program here measures this.
- `-mllvm` options are internal to Clang. A future version can remove this one, and then every build fails until we change the flag.
