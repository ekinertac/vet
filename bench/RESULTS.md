# Speed of Vet compared with Rust

A ratio is Vet divided by Rust, both with overflow checks: below 1.00 Vet is faster. The target is at most 1.10 for the first four programs and at most 1.25 for the three with lists and texts. **All seven reach it. Rust is faster in two: the sieve (1.05) and the lexer (1.14).**

## Result

2026-12-30, compiler of commit 019fd14, 10 runs of each program, load average 2.4 to 2.7.

| Program | Median wall time, Vet and Rust | Ratio | Lowest cycles in millions, Vet and Rust | Ratio | Median cycles in millions, Vet and Rust | Ratio |
| --- | --- | --- | --- | --- | --- | --- |
| fib | 0.351 s, 0.362 s | 0.97 | 1393.5, 1416.9 | 0.98 | 1407.5, 1452.1 | 0.97 |
| sieve | 0.166 s, 0.158 s | **1.05** | 662.6, 633.3 | **1.05** | 667.5, 638.3 | **1.05** |
| nbody | 0.237 s, 0.250 s | 0.95 | 938.3, 991.6 | 0.95 | 947.7, 996.6 | 0.95 |
| mandelbrot | 0.304 s, 0.306 s | 0.99 | 1269.8, 1278.3 | 0.99 | 1273.5, 1279.9 | 1.00 |
| sort | 0.347 s, 0.356 s | 0.97 | 1384.5, 1422.6 | 0.97 | 1389.2, 1429.1 | 0.97 |
| words | 0.333 s, 0.371 s | 0.90 | 1318.7, 1471.7 | 0.90 | 1334.4, 1484.7 | 0.90 |
| lexer | 0.311 s, 0.275 s | **1.13** | 1157.7, 1014.5 | **1.14** | 1219.7, 1067.0 | **1.14** |

A second full measurement a few minutes before, at a load of 2.5 to 3.6, gave the same ratios within 0.02 for the six programs that did not change between the two. The Rust version of the lexer did change: see below.

The lowest cycles of a program are the most stable number, except in the lexer. The runs of its Vet version are in two groups, about 8% apart. We do not know why.

## The three programs with lists and texts

- **sort:** quicksort in place of 2,000,000 numbers, three times, with a generic function and parts. The inner loops of both have the same instructions, with one index check for the second index of `swap`. So 0.97 means equal. The loop `for i in 0..len(items)` over a `read` list has no index check and no overflow check left.
- **words:** makes a text of 4 MB from 5,000 words, counts each word in a sorted list with binary search, and prints the 20 most frequent, five times. Vet does not win because of the language. For `if a < b { low = .. } else { high = .. }`, rustc makes code without a branch, so the processor waits for each comparison. Clang makes a branch, and the processor often guesses it well, because some words are frequent. **With `match a.cmp(b)` and an early end when both are equal, Rust needs 1,291 million cycles, and Vet is 2% slower.** We keep the first form because both languages then have the same algorithm: Vet has no comparison with three results.
- **lexer:** splits 8 MB of source into tokens, 23 times. It is the lexer of `programs/ok/lexer.vet`, and not `compiler/lexer.vet`: its pair `src/lexer.rs` also makes a `String` for each name and each comment and calculates the numbers, and the port to Vet keeps only their positions. So these two do not do the same work.

## Why the lexer is slower

No single cause explains the 14%. Each row removes one kind of check from the C text by hand and measures it alone, as the lowest and the median cycles of 12 runs. This is only a measurement and no plan. Vet needs 1,166 and 1,222 there, and Rust 1,009 and 1,042.

| Removed | Lowest cycles | Median cycles |
| --- | --- | --- |
| Index check of `byte_at` | 1,066 (9% fewer) | 1,150 (6% fewer) |
| Overflow check of `+` | 1,096 (6% fewer) | 1,170 (4% fewer) |
| All checks of a part `source[a..b]` | 1,119 (4% fewer) | 1,192 (2% fewer) |

Rust has most of these checks too. But a position in Rust is a `usize`, which is never negative. In Vet it is an `Int`, and Clang 17 does not prove that `i + 1` fits when `i` was just used as an index. The loops over the bytes of a word and of a comment have no check in either language.

## The sieve

The program changed: the loop that counts was `for i in 0..limit { if prime[i] { .. } }` and is now `for is_prime in prime[0..limit] { if is_prime { .. } }`. The Rust version always had this slice. The old program needs 842.7 million cycles with the same compiler, which is 1.33 times those of Rust. The part checks the range once. After that, Clang also writes four elements in each turn of the loop that marks the multiples, as rustc does.

The rest, 5%, is one more instruction for each element in the loop that counts. It keeps the old value of `count` for the report of an overflow.

**We did not build a second loop without overflow checks.** It would copy a loop over elements that only counts, and use the copy when the counter cannot reach the limit. By hand, it brings the sieve to 491 million cycles, 26% fewer and faster than Rust. But no other program in this folder has such a loop. The other programs of this repository have two, over the characters of a text, and those also find the end of each character. The sieve is inside its target without it.

With rustc 1.101.0, the `count` of the Rust version has an overflow check for each addition, so both do the same work. An earlier version of this file said that it has none. We cannot repeat that measurement with the older rustc.

## What changed before

The first measurement was on 2026-12-27, with rustc 1.100.1. The numbers are ratios of the median wall time.

| Program | Commit 0d0e422, no change for speed | Commits 1fb9480 and 210731b | Now |
| --- | --- | --- | --- |
| fib | 1.00 | 0.96 | 0.97 |
| sieve | **1.76** | **1.32** | 1.05, another program |
| nbody | **1.60** | 0.95 | 0.95 |
| mandelbrot | 1.00 | 0.99 | 0.99 |

- n-body, 1.60 to 0.95, commit 1fb9480: a Vet function that changes an array returns a new one. Clang 17 kept two copies of 280 bytes for each step. With twice its normal limit for writing out small loops, the copies disappear. The programs in this repository grew by about 9%.
- Sieve, 1.76 to 1.32, commit 210731b: `if cond { count = count + 1; }` is now an addition of 1 or 0 without a branch. The overflow check stays. This costs time in one case: a short loop whose condition is almost never true became 12% slower. A test with a random condition became 44% faster.

## Why the other ratios can be trusted

- The assembly of fib is almost the same on both sides, with two real calls. The two are equal within the noise.
- In n-body, Clang calculates four pairs of bodies two at a time, and rustc three. This explains why Vet is a little faster. Neither side joins a multiplication and an addition into one instruction. The counters of the step loops in the Rust version are i32, because Rust infers this type, and in Vet every counter is 64-bit. They are a very small part of the work of a step.
- In Mandelbrot, both inner loops have the same float instructions, and nothing is calculated at compile time. The program does 161 million steps.
- Each run of the sieve has another limit, each round of `sort` and `words` has other numbers, and each round of the lexer starts at another place. So no round can reuse an earlier one.
- The Rust version of the lexer compares bytes as the Vet version does. With `is_ascii_alphanumeric` of the library it needs about 20% more cycles, and Vet would look at least as fast as Rust.
- Both languages print the same text for all programs. The n-body energies -0.169075164 (start) and -0.169083134 (after 5,000,000 steps) are the values that other people published for this problem. The programs print more digits; the energies here are rounded to 9 digits. The value after 10,000,000 steps is only compared with Rust.

## How it was measured

- `python3 bench/run.py` builds everything, compares the output, and measures. It takes about 50 seconds, and more if noisy pairs are measured again. `python3 bench/run.py lexer` measures one program.
- Each program runs once to warm up. Then both run 10 times, and the one that starts changes each time. `/usr/bin/time -l` counts the cycles.
- A ratio over the target in the median wall time or in the lowest cycles counts as a miss.
- The spread is the longest wall time divided by the shortest. A pair with a spread over 1.15 is measured again. In the result above, it was at most 1.11.
- Sizes: `fib(41)`; 201 sieves with limits from 801,000 to 1,000,000; n-body with 10,000,000 steps; Mandelbrot with 1400 by 1400 points and at most 200 steps for each point.
- Machine: Mac mini with Apple M4 (Mac16,10), 32 GB, macOS 15.6.1. A person used it at the same time.
- Rust: rustc 1.101.0, `rustc -C opt-level=3 -C overflow-checks=on -o target/bench/NAME-rust bench/NAME.rs`.
- Vet: `target/release/vet build bench/NAME.vet -o target/bench/NAME-vet`. This calls Apple Clang 17.0.0 (clang-1700.6.4.2) with the flags in `src/native.rs`.

## Limits

- These are seven small programs on one machine. `bench/kernels` has five more, also against C.
- The Rust versions of `sort`, `words` and `lexer` use no `sort` and no `HashMap` of the library. With them, a Rust program would be shorter and perhaps faster, and Vet has nothing like them.
- The two compilers use different versions of LLVM. A part of each difference can come from that and not from the language. In `words` it does.
- `-mllvm` options are internal to Clang. A future version can remove this one, and then every build fails until we change the flag.
