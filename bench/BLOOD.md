# Vet, Blood and Rust

Measured on 2027-01-02 on a Mac mini with Apple M4 (10 cores) and macOS 15.6.1, with a load average between 4 and 7. Vet of commit 828dfee, [Blood](https://github.com/anomalyco/blood) v0.0.30, Rust 1.101.0, Clang 17. Blood is a pre-alpha with a release almost every day, so these numbers are only for this version.

In short: Blood finds compile errors faster than Vet. Vet tests and starts a changed program much faster. Blood makes the faster programs in five of nine cases, and Vet in two.

## After a change

Median in milliseconds after a change in the body of one function that 10 others use. The programs are generated, with the same functions and contracts in each language, in files of about 500 lines. Blood and Rust have the faster one of two forms: one package or crate, or one for each folder.

| What the developer waits for | Lines | Vet | Blood | Rust |
| --- | --- | --- | --- | --- |
| Compile errors: `vet check`, `blood check`, `cargo check` | 10,000 | 60 | **32** | 129 |
| | 100,000 | 88 | **46** | 841 |
| | 1,000,000 | 119 | **63** | 9,187 (5 runs, 7,440 to 13,573) |
| Tests of what the change reaches: `vet check`, `blood test` | 10,000 | **60** | 427 | not measured |
| | 100,000 | **88** | 1,199 | not measured |
| | 1,000,000 | **119** | 6,515 (2 runs) | not measured |
| First line of the program: `vet run`, `blood run`, `cargo run` | 10,000 | **35** | 388 | 438 |
| | 100,000 | **38** | 445 | 1,301 |
| | 1,000,000 | **69** | 1,659 | 10,136 (1 run) |

`vet check` is in two rows with the same number, because it always does both: it finds compile errors and runs each function that the change reaches with about 250 generated inputs. `blood check` and `cargo check` run no code. In Blood, we wrote one test for each function with 256 random inputs, so `blood test` does nearly the same work as `vet check`. Rust has no command for this without a library.

Other changes, each as Vet, Blood and Rust:

| Lines | Command | New line | New parameter, 20 callers | Mistake in the body | Nothing |
| --- | --- | --- | --- | --- | --- |
| 10,000 | check | 53, **30**, 117 | 93, **77**, 145 | **11**, 30, 109 | **4**, 9, 20 |
| | run | **39**, 391, 441 | **114**, 518, 491 | **7**, 44, 92 | **5**, 24, 158 |
| 100,000 | check | 77, **33**, 756 | 210, **107**, 752 | **21**, 40, 197 | **5**, 8, 18 |
| | run | **39**, 448, 1,335 | **128**, 813, 1,361 | **14**, 62, 166 | **8**, 25, 187 |
| 1,000,000 | check | 114, **62**, 9,474 | 389, **196**, 9,607 | **72**, 227, 236 | 19, **17**, 24 |
| | run | **70**, 2,173, 10,071 | **182**, 2,241, 10,411 | **52**, 310, 175 | **42**, 261, 733 |

`blood test` needs 437, 1,228 and 6,411 ms after a new line, and 1,264, 6,072 and 22,017 ms after a new parameter.

The first time, with an empty cache, in seconds:

| Lines | `vet check` | `blood check` | `blood test` | `cargo check` | `vet run` | `blood run` | `cargo run` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 10,000 | **0.17** | 0.35 | 3.7 | 0.41 | **0.58** | 0.94 | 0.83 |
| 100,000 | **1.7** | 1.8 | 22 | 3.8 | 4.1 | **2.6** | 5.1 |
| 1,000,000 | **16.4** | 16.8 | 216 | 29.9 | 32.8 | **29.0** | 40.7 |

With a million lines, each first time is one run, except `cargo check` with the median of 3.

## Speed of programs

Median wall time in seconds of 10 runs, and the time divided by the one of Rust with overflow checks. All three have overflow and index checks. `Rust wrap` is the normal release build of Rust, where a number that is too large wraps around.

| Program | Vet | Blood | Rust | Rust wrap | Vet / Rust | Blood / Rust |
| --- | --- | --- | --- | --- | --- | --- |
| fib * | 0.390 | 0.399 | 0.401 | 0.296 | 0.97 | 1.00 |
| sieve | 0.176 | **0.129** | 0.168 | 0.130 | 1.04 | 0.77 |
| nbody | 0.245 | **0.233** | 0.259 | 0.259 | 0.95 | 0.90 |
| mandelbrot | 0.326 | 0.328 | 0.329 | 0.327 | 0.99 | 1.00 |
| sort | **0.355** | 0.374 | 0.367 | 0.365 | 0.97 | 1.02 |
| words | **0.326** | 0.339 | 0.329 | 0.328 | 0.99 | 1.03 |
| lexer * | 0.350 | 0.315 | **0.307** | 0.304 | 1.14 | 1.03 |
| mapwords | 0.184 | **0.180** | 0.214 | 0.214 | 0.86 | 0.84 |
| mapnumbers * | 0.203 | **0.149** | 0.237 | 0.235 | 0.86 | 0.63 |

\* The times of these programs changed by more than 15 percent between runs, also after three attempts. In the lexer, the user time of Vet and Blood is equal (0.228 and 0.227 s), and the difference is work of the system for memory.

- **sieve:** Blood leaves out the overflow check of a counter that can never overflow. Then Clang counts many elements at once. Vet keeps this check.
- **The two map programs:** the hashes are not the same. Rust uses SipHash, which is slower and safer against chosen keys. Vet multiplies 64 by 64 bits and has a random start for each run. Blood does the same for texts without a random start, and for numbers it needs one multiplication and a rotation. So these two rows compare the normal maps of the languages, and not only the compilers. Blood and Rust also have maps with the other kind of hash.
- **Optimization at link time** was off in all. With `--lto full`, Blood needed 10 percent fewer cycles for `words` in a trial, and would be the fastest there.

## Memory of programs

Lowest and highest peak of the memory footprint in MB. The other four programs need 1 to 2 MB in each language.

| Program | Vet | Blood | Rust |
| --- | --- | --- | --- |
| sort | 25.8 to 26.1 | 25.6 to 30.2 | 25.8 to 26.1 |
| words | 6.4 to 7.9 | 5.6 to 6.5 | 5.9 to 6.9 |
| lexer | 58.0 to 208.4 | 72.2 to 72.3 | 59.6 to 227.3 |
| mapwords | 6.6 to 7.8 | 6.1 to 7.0 | 6.9 to 7.8 |
| mapnumbers | 35.9 to 40.2 | **15.0 to 21.1** | 36.8 to 38.6 |

macOS keeps freed blocks for the next request, and not in the same way in each run. That is the reason for the large range of the lexer, so compare the lowest values.

## How fair is this?

- An author of Vet wrote the programs in Blood, with its guide and its own benchmarks as a model. A separate review tried the faster forms that its documents recommend. An author of Blood would perhaps write them better.
- The change is in a function with 10 users. In real programs, some functions have thousands, and then each tool needs longer.
- Generated programs are more regular than real ones.
- Some values with a million lines have only 1 or 2 runs, because each one takes long. They are marked for the changed body. In the table of other changes, the values of `cargo` with a million lines have 1 to 5 runs, except for a mistake and nothing, and the ones of `blood test` 1 to 3.
- The five runs of `cargo check` with a million lines are from three rounds, and the computer was busier in the last one. The values of that round were not higher. `vet check` was also repeated then, at a load of about 40, and needed 191 ms instead of 119 after a changed body. It is not in the table, because Blood was not measured at that load.
- `cargo run` and `blood run` write a new program file, and macOS looks for malware in it. `vet run` starts the code without a new program file. This is a real difference for the developer, but it is not the speed of a compiler.

## Repeat it

```sh
cargo build --release --bin vet
export BLOOD=PATH_TO_THE_BLOOD_COMPILER
python3 bench/run.py                            # 4 minutes
python3 bench/files.py all 10000 100000 1000000 # about one hour
```

The last command needs a lot of free space: with a million lines, one cache of Blood had 2.2 GB, and there are six, plus four folders of Cargo.
