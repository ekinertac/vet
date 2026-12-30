# Speed of Vet compared with Rust

A ratio is Vet divided by Rust, both with overflow checks: below 1.00 Vet is faster. The target is at most 1.10 for the first four programs and at most 1.25 for the three with lists and texts. **All seven reach it, but the lexer is close to the limit: 1.18 in wall time, and 1.24 in the time of the program alone, without the work of the system.** Rust is also faster in the sieve (1.04).

## Result

2026-12-30, compiler of commit 019fd14, 10 runs of each program, load average 2.5 to 2.8. All rows are from one run of `bench/run.py`. The target counts for the wall time and the lowest cycles.

| Program | Median wall time in s, Vet and Rust | Ratio | Median user time in s, Vet and Rust | Ratio | Lowest cycles in millions, Vet and Rust | Ratio | Median cycles in millions, Vet and Rust | Ratio |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| fib | 0.352, 0.363 | 0.97 | 0.346, 0.356 | 0.97 | 1392.8, 1422.2 | 0.98 | 1411.2, 1454.7 | 0.97 |
| sieve | 0.165, 0.160 | **1.03** | 0.161, 0.156 | **1.03** | 663.1, 636.4 | **1.04** | 664.8, 641.3 | **1.04** |
| nbody | 0.238, 0.250 | 0.95 | 0.233, 0.244 | 0.95 | 943.0, 993.5 | 0.95 | 950.6, 998.0 | 0.95 |
| mandelbrot | 0.305, 0.307 | 0.99 | 0.299, 0.302 | 0.99 | 1273.0, 1276.7 | 1.00 | 1274.7, 1281.8 | 0.99 |
| sort | 0.347, 0.356 | 0.97 | 0.335, 0.345 | 0.97 | 1388.4, 1427.0 | 0.97 | 1391.9, 1429.4 | 0.97 |
| words | 0.321, 0.325 | 0.99 | 0.313, 0.318 | 0.98 | 1283.6, 1287.7 | 1.00 | 1288.9, 1303.7 | 0.99 |
| lexer | 0.317, 0.269 | **1.18** | 0.220, 0.177 | **1.24** | 1165.7, 1001.2 | **1.16** | 1259.0, 1056.5 | **1.19** |

## The three programs with lists and texts

- **sort:** quicksort in place of 2,000,000 numbers, three times, with a generic function and parts. The inner loops of both have the same instructions, with one index check for the second index of `swap`. So 0.97 means equal. The loop `for i in 0..len(items)` over a `read` list has no index check and no overflow check left.
- **words:** makes a text of 4 MB from 5,000 words, counts each word in a sorted list with binary search, and prints the 20 most frequent, five times. The two are equal. The search ends early when it finds the word: Rust has one `cmp` with three results, and Vet has `==` and then `<`. Most `==` compare only the lengths.
- **lexer:** splits 8 MB of source into tokens, 23 times. It is the lexer of `programs/ok/lexer.vet`, and not `compiler/lexer.vet`: its pair `src/lexer.rs` also makes a `String` for each name and each comment and calculates the numbers, and the port to Vet keeps only their positions. So these two do not do the same work.

## Why the lexer is slower

**The higher number, 1.24, is the better one for the two languages.** About 30% of the run is work of the system for the memory of the token lists, and it is the same on both sides. The user time leaves it out.

This work also makes the cycles of this program unstable. macOS keeps some large blocks for the next request, and gives others back to the system. So the system time of one run was between 0.07 and 0.10 s, while the user time stayed the same. With `MallocLargeCache=0` in the environment, macOS keeps no block: the system time is always 0.06 s, and most runs of one program are within 5% of each other.

No single cause explains the difference. Each row removes one kind of check from the C text by hand and measures it alone, in millions of cycles of 12 runs with `MallocLargeCache=0`. This is only a measurement and no plan. The complete Vet program has 1,105 and 1,120 there, and Rust 929 and 954.

| Removed | Lowest cycles | Median cycles |
| --- | --- | --- |
| Index check of `byte_at` | 992 (10% fewer) | 1,011 (10% fewer) |
| Overflow check of `+` | 1,033 (7% fewer) | 1,051 (6% fewer) |
| All checks of a part `source[a..b]` | 1,066 (4% fewer) | 1,098 (2% fewer) |

Rust has most of these checks too. But a position in Rust is a `usize`, which is never negative. In Vet it is an `Int`, and Clang 17 does not prove that `i + 1` fits when `i` was just used as an index. The loops over the bytes of a word and of a comment have no check in either language.

## The sieve

The program changed: the loop that counts was `for i in 0..limit { if prime[i] { .. } }` and is now `for is_prime in prime[0..limit] { if is_prime { .. } }`. The Rust version always had this slice. The old program needs 842.7 million cycles with the same compiler, which is 1.33 times those of Rust. The part checks the range once. After that, Clang also writes four elements in each turn of the loop that marks the multiples, as rustc does.

The rest, 4%, is one more instruction for each element in the loop that counts. It keeps the old value of `count` for the report of an overflow.

**We did not build a second loop without overflow checks.** It would copy a loop over elements that only counts, and use the copy when the counter cannot reach the limit. By hand, it brings the sieve from 659 to 491 million cycles, 26% fewer and faster than Rust. But no other program in this folder has such a loop. The other programs of this repository have two, over the characters of a text, and those also find the end of each character. The sieve is inside its target without it.

With rustc 1.101.0, the `count` of the Rust version has an overflow check for each addition, so both do the same work. An earlier version of this file said that it has none. We cannot repeat that measurement with the older rustc.

## What changed before

The first measurement was on 2026-12-27, with rustc 1.100.1. The numbers are ratios of the median wall time.

| Program | Commit 0d0e422, no change for speed | Commits 1fb9480 and 210731b | Now |
| --- | --- | --- | --- |
| fib | 1.00 | 0.96 | 0.97 |
| sieve | **1.76** | **1.32** | 1.03, another program |
| nbody | **1.60** | 0.95 | 0.95 |
| mandelbrot | 1.00 | 0.99 | 0.99 |

- n-body, 1.60 to 0.95, commit 1fb9480: a Vet function that changes an array returns a new one. Clang 17 kept two copies of 280 bytes for each step. With twice its normal limit for writing out small loops, the copies disappear. The programs in this repository grew by about 9%.
- Sieve, 1.76 to 1.32, commit 210731b: `if cond { count = count + 1; }` is now an addition of 1 or 0 without a branch. The overflow check stays. This costs time in one case: a short loop whose condition is almost never true became 12% slower. A test with a random condition became 44% faster.

## Why the other ratios can be trusted

- The assembly of fib is almost the same on both sides, with two real calls. The two are equal within the noise.
- In n-body, Clang calculates four pairs of bodies two at a time, and rustc three. This explains why Vet is a little faster. Neither side joins a multiplication and an addition into one instruction. The counters of the step loops in the Rust version are i32, because Rust infers this type, and in Vet every counter is 64-bit. They are a very small part of the work of a step.
- In Mandelbrot, both inner loops have the same float instructions, and nothing is calculated at compile time. The program does 161 million steps.
- Each run of the sieve has another limit, each round of `sort` and `words` has other numbers, and each round of the lexer starts at another place. So no round can reuse an earlier one.
- The Rust version of the lexer tests a byte with `matches!`, in the same order as the Vet version. This is the fastest of the three forms that we tried. With `is_ascii_alphanumeric` of the library it needs about 20% more cycles, and Vet would look as fast as Rust.
- Both languages print the same text for all programs. The n-body energies -0.169075164 (start) and -0.169083134 (after 5,000,000 steps) are the values that other people published for this problem. The programs print more digits; the energies here are rounded to 9 digits. The value after 10,000,000 steps is only compared with Rust.

## How it was measured

- `python3 bench/run.py` builds everything, compares the output, and measures. It takes about 50 seconds, and more if noisy pairs are measured again. `python3 bench/run.py lexer` measures one program. It needs macOS, because only its `/usr/bin/time -l` counts cycles.
- Each program runs once to warm up. Then both run 10 times, and the one that starts changes each time.
- A ratio over the target in the median wall time or in the lowest cycles counts as a miss.
- The spread is the longest wall time divided by the shortest. A pair with a spread over 1.15 is measured again. In the result above, it was at most 1.12.
- Sizes: `fib(41)`; 201 sieves with limits from 801,000 to 1,000,000; n-body with 10,000,000 steps; Mandelbrot with 1400 by 1400 points and at most 200 steps for each point.
- Machine: Mac mini with Apple M4 (Mac16,10), 32 GB, macOS 15.6.1. A person used it at the same time.
- Rust: rustc 1.101.0, `rustc -C opt-level=3 -C overflow-checks=on -o target/bench/NAME-rust bench/NAME.rs`.
- Vet: `target/release/vet build bench/NAME.vet -o target/bench/NAME-vet`. This calls Apple Clang 17.0.0 (clang-1700.6.4.2) with the flags in `src/native.rs`.

## Limits

- These are seven small programs on one machine. `bench/kernels` has five more, also against C.
- The Rust versions of `sort`, `words` and `lexer` use no `sort` and no `HashMap` of the library. With them, a Rust program would be shorter and perhaps faster, and Vet has nothing like them.
- The two compilers use different versions of LLVM. A part of each difference can come from that and not from the language.
- `-mllvm` options are internal to Clang. A future version can remove this one, and then every build fails until we change the flag.

## Time from a change to the first line of output

Measured on 2026-12-30 with `python3 bench/edit.py 300 1000 10000 100000`. It writes the same program in both languages, changes it, and measures the time until the new program has printed its first line. Vet is `vet run`, which makes a quick build. Rust is `cargo run` in the debug profile with its incremental build, warm. The numbers are the best and the median of 9 runs.

| Lines of Vet | Change | Vet best | Vet median | Rust best | Rust median |
| --- | --- | --- | --- | --- | --- |
| 283 | body of one function | 28 ms | 44 ms | 281 ms | 289 ms |
| 283 | a new line | 28 ms | 42 ms | 285 ms | 292 ms |
| 283 | signature | 28 ms | 44 ms | 286 ms | 306 ms |
| 283 | struct | 28 ms | 42 ms | 286 ms | 295 ms |
| 283 | nothing | 9 ms | 11 ms | 131 ms | 135 ms |
| 1,064 | body of one function | 30 ms | 45 ms | 293 ms | 307 ms |
| 1,064 | a new line | 28 ms | 45 ms | 295 ms | 312 ms |
| 1,064 | signature | 28 ms | 44 ms | 294 ms | 315 ms |
| 1,064 | struct | 30 ms | 43 ms | 295 ms | 317 ms |
| 1,064 | nothing | 9 ms | 14 ms | 129 ms | 137 ms |
| 10,013 | body of one function | 41 ms | 59 ms | 376 ms | 400 ms |
| 10,013 | a new line | 43 ms | 53 ms | 384 ms | 391 ms |
| 10,013 | signature | 107 ms | 119 ms | 416 ms | 499 ms |
| 10,013 | struct | 120 ms | 135 ms | 411 ms | 430 ms |
| 10,013 | nothing | 21 ms | 29 ms | 132 ms | 133 ms |
| 100,494 | body of one function | 154 ms | 176 ms | 1,075 ms | 1,092 ms |
| 100,494 | a new line | 151 ms | 177 ms | 1,090 ms | 1,110 ms |
| 100,494 | signature | 848 ms | 861 ms | 1,506 ms | 1,523 ms |
| 100,494 | struct | 897 ms | 938 ms | 1,550 ms | 1,575 ms |
| 100,494 | nothing | 138 ms | 156 ms | 187 ms | 189 ms |

Rust wins in no row. It is close when nothing changed in the large program: Vet reads and checks the whole program each time, and Cargo only looks at the times of the files.

This is the second of two runs. The first one was made directly before it, and there the median of Rust was more than twice as high in 8 of the 15 rows of the three smaller sizes (for example 1,651 ms for a body in 283 lines), which says something about the computer and not about Rust. Vet had medians of 26 to 47 ms for the two small sizes there, and 213 ms for a body in the largest program. So the target of 200 ms for a change in one function of 100,000 lines is reached when the computer is not too busy, and not in every run. The target of 50 ms for a small tool is reached in both runs.

The first build with an empty cache: 136, 160, 382 and 2,285 ms for Vet, and 350, 384, 720 and 4,225 ms for Rust.

How to read this:

- The state of the computer: the Mac mini with Apple M4 from above, macOS 15.6.1, Apple Clang 17.0.0, rustc and cargo 1.101.0. Other work ran at the same time, with a load average between 4 and 8.
- A part of the time of Rust is macOS: it looks for malware in each new program file. For small C programs this took 90 ms on a quiet computer and up to 1.8 s on a busy one, which is probably also the reason for the slow rows of the first run. `vet run` writes no program file on Apple Silicon, so it does not pay this. It is a real wait for a user of Rust on a Mac, but it is not the work of the Rust compiler.
- With the best times, Vet needs 14% of the time of Rust for a body in the largest program, and 58% for a changed struct.
- `signature` and `struct` change something that a quarter of all parts use, so Clang builds about 180 to 200 of 713 parts again (714 entries in the cache with the version of Clang).
- The Rust program is one crate with one file for each module. Several crates could make Rust faster or slower. This is not measured.
- The programs are generated: 18 templates for functions, with random choices, extra statements and numbers. A real program has fewer equal shapes.
- A quick program calculates more slowly. `vet run` needs 1.3 s for `fib` and 1.8 s for Mandelbrot from the first table with the sizes in the files, and `vet run --release` 0.6 s for each, with its build. For a long calculation, `--release` is faster in total.
