# Speed of Vet compared with Rust

The newest numbers are in [BLOOD.md](BLOOD.md): all nine programs and the times after a change, for Vet, Blood and Rust in one run. The README and the website show those. This file has the earlier measurements, with the reasons for the differences and the history.

A ratio is Vet divided by Rust, both with overflow checks: below 1.00 Vet is faster. The target is at most 1.10 for the first four programs and at most 1.25 for the three with lists and texts. **All seven reach it, and the two with maps do too, but the lexer is close to the limit: 1.18 in wall time, and 1.24 in the time of the program alone, without the work of the system.** Rust is also faster in the sieve (1.04).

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

## Maps

2027-01-02, the commit that added `mapwords` and `mapnumbers`, 10 runs of each program. The target is at most 1.25. Other programs used the computer at the same time (load average about 5), and the spread of `mapnumbers` stayed over 1.15 in all three measurements, so its second digit is not sure. The wall ratio was between 0.84 and 0.88 in all measurements of this compiler with a load below 8.

| Program | Median wall time in s, Vet and Rust | Ratio | Median user time in s, Vet and Rust | Ratio | Lowest cycles in millions, Vet and Rust | Ratio | Median cycles in millions, Vet and Rust | Ratio |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| mapwords | 0.194, 0.222 | 0.88 | 0.182, 0.210 | 0.87 | 726.2, 847.6 | 0.86 | 732.5, 853.2 | 0.86 |
| mapnumbers | 0.274, 0.323 | 0.85 | 0.258, 0.304 | 0.85 | 947.3, 1101.8 | 0.86 | 1003.9, 1185.1 | 0.85 |

- **mapwords:** the same kind of text as in `words`, counted in a map, ten times. About half of the cycles of the Vet program, 360 of 725 million, make the text.
- **mapnumbers:** counts 2,000,000 numbers in a map with about 490,000 keys, removes half of the keys, and adds up the rest, five times.
- **Vet is faster because of its hash and not because of its map.** The `HashMap` of the library uses SipHash 1-3, which is made to resist somebody who chooses keys with equal hashes. Vet uses a faster hash, a multiplication of 64 by 64 bits, with a random start for each run. Nobody has proved as much about it. We tried the Rust programs with a hash like the one of Vet, but with a fixed start. Then `mapwords` is equal (786 million cycles on both sides), and in `mapnumbers` Rust is much faster: 600 million cycles, and Vet 965, as the median of 10 runs. A search in Vet reads a slot and then an entry, which are two places in memory, and the `HashMap` of Rust has both close together. This is the price for the order of the keys, and it only counts for maps that are larger than the fast memory.
- A Vet program writes `if has(m, k) { m[k] = m[k] + 1; }`, which has three searches, and Rust has one with `get_mut`. Clang knows that a search changes nothing, so it does only the first one. Without that, the lowest cycles of `mapwords` were 899 million, not 796, in two measurements one after the other on a busy computer.

## Small numbers

2027-01-02. `small` has a list of 16,000,000 numbers from 0 to 255 and a list of 1,000,000 structs with limited fields, three rounds of each. The compiler before and after each of three changes, 12 to 14 runs of each in turns, `MallocLargeCache=0`, load average 5 to 9.

| Compiler | Lowest cycles in millions | Median cycles in millions | Memory in MB |
| --- | --- | --- | --- |
| each number with 8 bytes | 464.8 | 478.9 | 177 |
| a number with the bytes that its limit needs | 274.8 | 279.1 | 41 |
| and a variant with one byte | 272.5 | 277.5 | 41 |
| and the fields of a struct sorted in memory | 261.4 | 264.3 | 33 |

- In one run of `bench/run.py`, Vet needs 0.070 s and Rust 0.061 s, which is 1.15. Before, it was 2.04. There both have 42 MB, because macOS also keeps a large block that is free.
- The nine other programs have no limits. Eight of them have exactly the same machine code as before. The lexer has other code, because its enums are smaller, and the same speed: 4,843 million instructions, before 4,855, and 1.01 of the lowest and 0.98 of the median cycles in 25 runs. Its memory is equal too.
- The fields with the smallest alignment come first. With the largest first, as in the last row, each struct has the same size and `small` the same speed, but the lexer ran over 1% more instructions.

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

- These are nine small programs on one machine. `bench/kernels` has five more, also against C.
- The Rust versions of `sort`, `words` and `lexer` use no `sort` and no `HashMap` of the library. With them, a Rust program would be shorter and perhaps faster. Vet has no `sort`, and its maps came later than these programs.
- The two compilers use different versions of LLVM. A part of each difference can come from that and not from the language.
- `-mllvm` options are internal to Clang. A future version can remove this one, and then every build fails until we change the flag.

## Time from a change to the first line of output

Measured on 2026-12-30 with `python3 bench/edit.py 300 1000 10000 100000`. It writes the same program in both languages, changes it, and measures the time until the new program has printed its first line. Vet is `vet run`, which makes a quick build. Rust is `cargo run` in the debug profile with its incremental build, warm. The numbers are the best and the median of 9 runs.

| Lines of Vet | Change | Vet best | Vet median | Rust best | Rust median |
| --- | --- | --- | --- | --- | --- |
| 357 | body of one function | 31 ms | 46 ms | 280 ms | 295 ms |
| 357 | a new line | 31 ms | 47 ms | 284 ms | 304 ms |
| 357 | signature | 31 ms | 41 ms | 278 ms | 297 ms |
| 357 | struct | 30 ms | 46 ms | 282 ms | 306 ms |
| 357 | nothing | 7 ms | 11 ms | 127 ms | 132 ms |
| 1,141 | body of one function | 36 ms | 49 ms | 247 ms | 294 ms |
| 1,141 | a new line | 37 ms | 54 ms | 287 ms | 307 ms |
| 1,141 | signature | 39 ms | 55 ms | 288 ms | 310 ms |
| 1,141 | struct | 39 ms | 51 ms | 291 ms | 310 ms |
| 1,141 | nothing | 10 ms | 14 ms | 125 ms | 131 ms |
| 10,164 | body of one function | 45 ms | 63 ms | 386 ms | 407 ms |
| 10,164 | a new line | 46 ms | 68 ms | 396 ms | 462 ms |
| 10,164 | signature | 140 ms | 155 ms | 429 ms | 441 ms |
| 10,164 | struct | 152 ms | 169 ms | 440 ms | 461 ms |
| 10,164 | nothing | 22 ms | 30 ms | 128 ms | 131 ms |
| 100,694 | body of one function | 177 ms | 199 ms | 1,205 ms | 1,227 ms |
| 100,694 | a new line | 173 ms | 183 ms | 1,216 ms | 1,244 ms |
| 100,694 | signature | 1,276 ms | 1,314 ms | 1,731 ms | 1,754 ms |
| 100,694 | struct | 1,386 ms | 1,451 ms | 1,826 ms | 1,878 ms |
| 100,694 | nothing | 164 ms | 168 ms | 174 ms | 179 ms |

**About 170 ms of each Rust row with a change are not the work of Rust.** They are the first start of the new program file, where macOS looks for malware in it. `vet run` writes no program file on Apple Silicon, so it does not pay this. A user of Rust on a Mac does wait for it. Measured alone, after a change of one body, best and median of 9:

| Lines of Vet | `cargo build` | First start of the new file | Second start |
| --- | --- | --- | --- |
| 357 | 112 and 116 ms | 162 and 164 ms | 2 and 3 ms |
| 1,141 | 121 and 124 ms | 162 and 164 ms | 2 and 4 ms |
| 10,164 | 234 and 242 ms | 163 and 166 ms | 3 and 3 ms |
| 100,694 | 1,049 and 1,094 ms | 187 and 194 ms | 6 and 7 ms |

Another measurement of `cargo build` alone gave 122 to 232 ms for the three smaller sizes. So without the search for malware, Rust would need about 3 to 4 times as long as Vet for a body in the three smaller programs, and not 6 times.

Rust wins in no row. It is close when nothing changed in the large program: Vet reads and checks the whole program each time, and Cargo only looks at the times of the files. Without the search for malware, Rust would also be close for a changed struct in the large program (1.7 s and 1.5 s).

The target of 50 ms for a small tool is reached. The target of 200 ms for a change in one function of 100,000 lines is reached only when the computer is quiet, and then with nothing left over: the medians of the two last runs were 199 and 201 ms. Two runs before them, while another task built programs, had medians of 238 and 241 ms.

The first build with an empty cache: 163, 172, 405 and 2,674 ms for Vet, and 490, 374, 759 and 4,601 ms for Rust.

How to read this:

- The state of the computer: the Mac mini with Apple M4 from above, macOS 15.6.1, Apple Clang 17.0.0, rustc and cargo 1.101.0, with a load average between 3 and 7.
- With the best times, Vet needs 15% of the time of Rust for a body in the largest program, and 76% for a changed struct.
- `signature` and `struct` change something that nearly half of all parts use, so Clang builds 327 and 362 of 787 parts again. An earlier form of the program, where a quarter of the parts used it, needed 0.9 s.
- The Rust program is one crate with one file for each module. Several crates could make Rust faster or slower. This is not measured.
- The programs are generated: nine templates for functions, with random choices, extra statements and numbers. A real program has fewer equal shapes.
- A quick program calculates more slowly. `vet run` needs 1.3 s for `fib` and 1.8 s for Mandelbrot from the first table with the sizes in the files, and `vet run --release` 0.6 s for each, with its build. For a long calculation, `--release` is faster in total.

## The memory of the compiler

All times of `vet check` and `vet run` below and above, except in the first table of the next section and in the table `with the new memory` at the end, are from before 2027-01-01 or from that morning, when the compiler still used the default memory zone of macOS. That zone can give one block to two owners, so the compiler now has free lists for each thread over a zone of its own (`src/memory.rs`). It is also faster. The three ways in turns on 2027-01-01, with a load average between 13 and 20, as medians of 20 runs (100 for `cut.vet`, 5 for the first check):

| `vet check` | default zone | own zone alone | with free lists |
| --- | --- | --- | --- |
| `programs/blocks/main.vet`, 10 workers | 269 ms | 313 ms | 235 ms |
| `programs/blocks/main.vet`, 1 worker | 1,544 ms | 1,889 ms | 1,396 ms |
| `programs/tools/cut.vet` | 15.4 ms | 16.4 ms | 13.1 ms |
| 109,728 lines in 206 files, no store | 2,603 ms | 3,006 ms | 2,278 ms |
| the same, body of a function that 10 others reach | 102 ms | 117 ms | 87 ms |

The load was higher than for the other tables, so compare only inside a row. The processor time fell by 9 to 26 percent against the default zone. The peak memory of the five rows is between 16 percent lower and the same. For 1,103,696 lines without a store it was 1,078 and 1,033 MB with the default zone, and 1,122 and 1,081 MB with free lists.

Only `vet check` is measured. Other systems than macOS keep the allocator of Rust.

## Time from a change to the first line for a program with many files

Measured on 2027-01-01 with `python3 bench/files.py run` and `python3 bench/files.py rust --run 10000 100000`, on the same computer. It is the program of the last section of this file: files of about 500 lines in folders of 50. The numbers are the median in milliseconds of 10 runs, from the start of the command to the first line that the program prints. Each first build is a single run with an empty cache. `before` is the version that read all files for each `vet run`.

| Change | 10,631 lines | before | 109,728 lines | before | 1,103,696 lines | before |
| --- | --- | --- | --- | --- | --- | --- |
| first build | 488 | 486 | 3,253 | 3,216 | 31,890 | 34,547 |
| body of a function that 10 others reach | 31 | 38 | 34 | 167 | 57 | 4,873 |
| a new line | 30 | 38 | 34 | 168 | 58 | 5,039 |
| signature of a function with 20 callers | 93 | 88 | 126 | 231 | 158 | 5,067 |
| mistake in the body | 7 | 9 | 13 | 70 | 41 | 780 |
| nothing | 5 | 18 | 8 | 146 | 37 | 5,023 |

Both versions have the memory of the section above. For a million lines, `before` had `VET_CACHE_MB=4000`, so that the program fits into the cache. With its normal limit of 200 MB it does not fit, and each run built many parts again: 36 to 38 s for each row except the mistake. The slow values of that column are medians of 3 or 4 runs.

| Command | 10,324 lines, one crate | 3 crates | 106,348 lines, one crate | 6 crates |
| --- | --- | --- | --- | --- |
| first `cargo run` | 915 | 815 | 4,808 | 4,569 |
| body | 399 | 444 | 1,243 | 1,279 |
| a new line | 406 | 444 | 1,276 | 1,348 |
| signature | 438 | 507 | 1,316 | 1,539 |
| mistake | 85 | 85 | 532 | 173 |
| nothing | 149 | 149 | 195 | 186 |

And with about 1,070,000 lines of Rust, measured alone later on that day, with a load average between 4 and 10. The body and a new line are one run with one crate, and the median of 2 runs with 42 crates. Each signature is one run:

| Command | one crate | 42 crates |
| --- | --- | --- |
| first `cargo run` | 52,672 | 38,868 |
| body | 15,851 | 9,544 |
| a new line | 15,468 | 9,648 |
| signature | 18,453 | 10,172 |
| mistake | 6,093 | 171 |
| nothing | 732 | 800 |

Where the time of `vet run` goes after a changed body, in milliseconds, measured inside the compiler with its old memory. Medians of 11 runs. Before the first row, the process starts and reads the start file, and that takes a few milliseconds more:

| Part | 10,631 lines | 109,728 lines | 1,103,696 lines |
| --- | --- | --- | --- |
| look for Clang, read the index (7 MB for the largest) | 0.4 | 0.7 | 6.5 |
| ask the disk about all files | 0.2 | 2.0 | 17.7 |
| parse and check the small program, and look for the other parts | 0.2 | 2.1 | 7.9 |
| write the C text of one file | 0.3 | 2.8 | 5.8 |
| Clang for one part, and write the index | 15.3 | 26.6 | 26.7 |
| read and link the new part, and fill in all addresses | 0.2 | 0.8 | 10.2 |

The image of the largest program has 250 MB. Several threads read it while the other steps run, so it has no row.

How to read this:

- The two versions of Vet were measured in turns, twice each, and the table has the second time. The load average was between 7 and 12. The first time gave 30, 38 and 62 ms for the body, and 40, 182 and 5,348 ms before. Rust was measured alone, with a load average between 5 and 13.
- About 170 ms of each Rust row with a change are the search of macOS for malware in the new program file, as above.
- The first builds were measured again in turns with the version before, because one run says little: 403 and 399 ms for 10,631 lines (9 runs), 3,401 and 3,367 ms for 109,728 lines (11 runs), and 121 and 119 ms for a program of 4 lines (9 runs).
- A new signature makes about 20 parts new in each of the three programs, and Clang needs most of that time. So the smallest program did not get faster with it, and was 5 ms slower in this measurement.
- The cache has 63 MB for 109,728 lines and 626 MB for 1,103,696 lines. The second one is more than the limit of 200 MB, and that is allowed for what the last program needs. After a `vet run` of another program, most parts of the large one are gone and must be built again.
- A change that makes more than 64 parts and more than one of 16 new also writes a new image. That takes about 30 ms more for 109,728 lines, and about 400 ms more for 1,103,696 lines.
- The largest program needs 275 to 309 MB of memory when it starts, because all its code is in memory.
- When the files are not in the memory of the system, for example after other work, the same run waits for the disk. On a busy computer we saw 1 s, and once 8 s, for the largest program.

## Time of `vet check` after a change

Measured on 2026-12-30 with `python3 bench/edit.py check`, on the same computer and with the same programs and changes as above. It is the time of the whole command, from its start to its end. `vet check` remembers the results of functions that did not change, and `no store` turns that off with an empty `VET_CACHE`. The numbers are the best and the median in milliseconds, of 10 runs for a body, a new line and nothing, and of 3 runs for the others.

| Change | 1,141 lines | 10,164 lines | 100,694 lines |
| --- | --- | --- | --- |
| no store | 52 and 55 | 485 and 487 | 4,709 and 5,497 |
| first check, with an empty store | 55 and 58 | 477 and 496 | 4,672 and 4,733 |
| body of one function | 10 and 10 | 21 and 23 | 111 and 118 |
| a new line | 10 and 10 | 20 and 21 | 110 and 122 |
| signature | 39 and 44 | 227 and 232 | 2,184 and 2,222 |
| struct | 45 and 47 | 392 and 419 | 3,727 and 3,764 |
| nothing | 5 and 6 | 12 and 14 | 92 and 94 |

How to read this:

- The load average was between 5 and 18, because another task built programs at the same time. So the slow rows are not exact: a second run of `struct` with 10,164 lines gave a median of 484 ms, and one during a build 1,099 ms.
- When nothing changed in the large program, about 79 of the 94 ms are reading, parsing, the type checks and printing. `vet check --examples-only` needs that time without any results.
- `signature` and `struct` change a function and a type that a large part of the program uses, so these functions must run again. A changed comment inside a function also runs it and its users again.
- The first check with an empty store costs less than 2 percent more. In the table this is not visible, because other work changed the times more. Measured again in turns with 200 runs, 1,141 lines took a median of 55.9 ms without a store, 56.8 ms with a new index and 56.9 ms with a new folder. For 100,694 lines, the median of the processor time of 4 runs was 37.50 s without and 37.68 s with an empty store.
- The generated programs have no examples. Examples run in every check, so a program with many slow examples gains less.

## Time of `vet check` for a program with many files

Measured on 2026-12-31 with `python3 bench/files.py check` and `python3 bench/files.py rust --run`, on the same computer. The program has files of about 500 lines in folders of 50. Each file uses 3 to 5 earlier files, and one file is used everywhere. The numbers are the median in milliseconds of 10 runs of the whole command. Measured only once: the rows `no store` and `first check` in all three columns, except the 168, and each first `cargo check` and first `cargo run`. The Rust rows with a million lines have 2 runs for each change and 10 for `nothing`.

| Change | 10,631 lines in 23 files | 109,728 lines in 206 files | 1,103,696 lines in 2,042 files |
| --- | --- | --- | --- |
| no store | 185 | 1,557 | 14,899 |
| first check, with an empty store | 168 | 1,565 | 15,314 |
| body of a function that 10 others reach | 54 | 160 | 1,285 |
| a new line | 53 | 159 | 1,284 |
| signature of a function with 20 callers | 82 | 262 | 1,393 |
| nothing | 13 | 99 | 1,098 |

The 168 is the median of 15 other runs. In the run of this table that check was the first start of a new `vet`, and macOS looks for malware in each new program file, so it took 616 ms.

This `vet check` remembers the results of functions that did not change. It still reads, parses and checks the types of all files, and that is the time of the last row. Before, it remembered nothing for a program with several files, and each row was like the first one: 15,175 ms for a changed body in the largest program, also measured once.

Since 2027-01-01, files that a change does not reach are not parsed and not checked. The same programs, measured on that day with a load average between 9 and 10. `mistake` is a number of the wrong type in the same body, so nothing runs and the compile error is printed:

| Change | 10,631 lines in 23 files | 109,728 lines in 206 files | 1,103,696 lines in 2,042 files |
| --- | --- | --- | --- |
| no store | 179 | 1,632 | 15,994 |
| first check, with an empty store | 354 | 1,569 | 15,221 |
| body of a function that 10 others reach | 52 | 76 | 111 |
| a new line | 52 | 74 | 110 |
| signature of a function with 20 callers | 77 | 211 | 399 |
| mistake in the body | 10 | 23 | 46 |
| nothing | 3 | 5 | 23 |

The 354 is a single check, maybe with the search of macOS for malware. In 14 checks in turns with the version before, the first check of this program had a median of 159 ms, and 168 ms before.

With the new memory of the compiler, measured alone later on that day, with a load average of 4 at the start and 10 at the end:

| Change | 10,631 lines in 23 files | 109,728 lines in 206 files | 1,103,696 lines in 2,042 files |
| --- | --- | --- | --- |
| no store | 150 | 1,335 | 13,159 |
| first check, with an empty store | 348 | 1,355 | 13,855 |
| body of a function that 10 others reach | 49 | 70 | 99 |
| a new line | 51 | 68 | 108 |
| signature of a function with 20 callers | 75 | 194 | 341 |
| mistake in the body | 10 | 20 | 39 |
| nothing | 4 | 5 | 20 |

Cargo was measured again after it with a million lines, 2 runs each: `cargo check` took 8,765 ms after a changed body with one crate and 7,381 ms with 42 crates.

These programs have no types or functions with type parameters. The whole program can have 10,000 copies of types and 10,000 of functions. The index only has an upper bound for each of the two counts, which grows with each check by the copies in the files that were read. At the limit, one check looks at all files and counts again. With 100 copies in these files, this is about one check in 100.

With the old memory, a second run with a load average between 7 and 14 gave 64, 87 and 127 ms for the body. Two more runs on the same day, after some corrections and with a load average between 7 and 18, gave 54, 95 and 112 ms, and 55, 80 and 118 ms. The signature took 82, 254 and 442 ms in the first of these, and the mistake 11, 24 and 60 ms. The aims were 50, 60 and 100 ms for the body and for the mistake, and 30 ms for nothing in the largest program. With the old memory, the body misses them. With the new one, only the 70 ms do. Where its time goes with the old memory in the largest program, in milliseconds, measured once inside the compiler:

| Part | Time |
| --- | --- |
| read the index (12 MB) | 5 |
| ask the disk about 2,042 files | 9 |
| find what changed, and read the text of 93 files | 5 |
| parse 1 MB: 6 complete files, and the declarations of 87 | 11 |
| names, types and ownership of them | 13 |
| hashes, examples, and the numbers and texts for the inputs | 4 |
| the runs of 11 functions | 48 |
| put the reports together, and write the index | 8 |
| free the memory | 3 |

Almost half is the runs. In the two smaller programs they are more: 52 of 62 ms and 57 of 85 ms, also measured once. Four of the 11 functions call 8 others in each of their 250 runs. One of them needs about 33 ms when it runs alone, and one function runs on one core. Inputs on several cores, or a faster interpreter, would make this part shorter.

The signature costs more, because about 40 files are complete then, and they use the declarations of 738 others.

Where the time went after one changed body before this change, in milliseconds, measured inside the compiler. All three columns are measured only once:

| Part | 10,631 lines | 109,728 lines | 1,103,696 lines |
| --- | --- | --- | --- |
| read, split into tokens and parse all files | 4 | 38 | 388 |
| names, types and ownership of all files | 4 | 41 | 523 |
| hashes of all functions | 1 | 5 | 51 |
| numbers and texts of the source for the inputs | 1 | 8 | 135 |
| the runs, the index and the rest of the check | 41 | 51 | 88 |
| free the memory | 1 | 7 | 68 |

The runs do not depend on the size of the program. Three of the 11 functions call 8 others in each of their 250 runs and need about 20 ms with small numbers alone, and one function runs on one core. So a change in the small program costs more than its size suggests. The other rows grow with the program, and a check that does not read the files without a change removes most of them.

The same program in Rust, once as one crate with a module for each file, and once with a crate for each folder. Cargo works on whole crates, so both forms are fair in their own way: a program of this size normally has several.

| Command | 10,324 lines, one crate | 3 crates | 106,348 lines, one crate | 6 crates | 1,069,724 lines, one crate | 42 crates |
| --- | --- | --- | --- | --- | --- | --- |
| first `cargo check` | 394 | 430 | 3,052 | 3,550 | 32,680 | 28,736 |
| body | 103 | 132 | 704 | 829 | 8,756 | 7,416 |
| a new line | 109 | 142 | 729 | 822 | 8,364 | 7,398 |
| signature | 122 | 182 | 727 | 896 | 8,545 | 7,639 |
| nothing | 15 | 16 | 16 | 18 | 23 | 35 |
| first `cargo run` | 759 | 853 | 5,197 | 4,395 | not measured | not measured |
| `cargo run`, body | 375 | 417 | 1,598 | 1,261 | not measured | not measured |

How to read this:

- `cargo check` runs nothing. It finds type errors, and `vet check` also runs each function with about 250 inputs. So the two commands do not do the same work, and only the wait is compared.
- Cargo decides from the times of the files that nothing changed. Its last row is what this costs.
- The generated program has almost no bugs. A function with a bug costs more, because its input is made small.
- The load average was between 4 and 11. Another task ran at the same time.
