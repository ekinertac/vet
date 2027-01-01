# Vet

A small, strict programming language for AI agents. `vet check` runs every function with generated inputs and reports each bug it finds with the input, the place, the function to correct and a suggested fix. Programs compile to C and then to native code. Website: [ekinertac.github.io/vet](https://ekinertac.github.io/vet/).

```text
$ target/release/vet check programs/bugs/06_win_rate.vet
error R002: division by zero: wins * 100 / games
  at        programs/bugs/06_win_rate.win_rate, line 9: wins * 100 / games
  value     wins * 100 = 0
  value     games = 0
  value     wins = 0
  value     losses = 0
  created   programs/bugs/06_win_rate.win_rate, line 8: games = wins + losses
  blame     win_rate
  fix       `requires` on lines 4 and 5 allow `wins = 0` and `losses = 0`, but the divisor must not be 0: correct the divisor, or correct the `requires`
  replay    vet check programs/bugs/06_win_rate.win_rate --replay r1_9d842f75
```

## Setup

You need Rust and Clang.

```text
cargo build --release
target/release/vet check programs/bugs/06_win_rate.vet
```

## Language

[docs/reference.md](docs/reference.md) is the complete language in about 4,000 words. It is written for an agent that has never seen Vet. A test runs each sample in it through the real tool.

## Results

**Bugs.** `programs/bugs` has 32 programs with one planted bug each. The first 20 were written before the generator was tuned. The first run found 19, with an older generator that did not yet repeat a number within one input. The other 12 (21 to 32) work on lists and texts. All 12 were written before any of them ran, and none was changed to suit the checker. `vet check` found all 12, with each of the seeds 1 to 20. A bug counts as found only if the report has the expected code and names the function with the bug. The one missed bug needs one exact number out of 2^64. We planted these bugs ourselves, and each of the 12 shows with an empty list, an empty text or a short list.

Longer programs show the weak side. We planted 29 bugs in the three tools `uniq`, `cut` and `grep`, and `vet check` finds 20 with every seed, 19 of them through an `example`. It finds one more with about half of the seeds. Before the examples of `main` could state the output, it found 13. We wrote these output examples before we ran a bug against them. Two more examples of `cut` came later, and these numbers do not include them. A second set of 20 bugs, also in the lexer that is written in Vet, went from 2 to 9, but the same author wrote these bugs and the examples. In an earlier test of the lexer, `vet check` found 5 of 12, all of them through an `example`. A bug that only gives a wrong result is invisible when no contract and no example says what the right result is.

**Speed.** Time of Vet divided by the time of Rust, both with overflow checks, on an Apple M4. The target is at most 1.10, and 1.25 for the last three programs, which work with lists and texts.

| Program | Ratio | |
| --- | --- | --- |
| fib | 0.97 | equal within the noise |
| sieve | 1.03 | 1.32 before the program changed to a list part, as in Rust |
| nbody | 0.95 | |
| mandelbrot | 0.99 | |
| sort | 0.97 | the same instructions in the inner loop |
| words | 0.99 | equal |
| lexer | 1.18 | 1.24 without the work of the system, close to the target |

Rust is faster in two programs. In the lexer, Vet has more checks. In the sieve, it has one more instruction for each element. The method, the reasons and all limits are in [bench/RESULTS.md](bench/RESULTS.md).

**After a change.** Median time after a change in one function that 10 others use. The programs are generated, with the same functions in both languages, and Cargo has the faster of one crate and many crates. `cargo check` only looks for compile errors, and `vet check` also runs what the change reaches with generated inputs.

| Lines | `vet check` | `cargo check` | `vet run` | `cargo run` |
| --- | --- | --- | --- | --- |
| 10,000 | 49 ms | 103 ms | 31 ms | 399 ms |
| 100,000 | 70 ms | 704 ms | 34 ms | 1,243 ms |
| 1,000,000 | 99 ms | 7,381 ms | 57 ms | 9,544 ms |

The first `vet run` of a million lines takes 32 seconds. Its build files need about 630 MB. Other programs share 200 MB.

**Agents.** The question behind Vet is whether an agent needs fewer attempts than in Rust or Python. There is no answer yet. `agents/run.py` gives one model the same tasks in the three languages. A pilot with the four hardest of the 20 tasks showed no advantage for Vet: 10 of 12 sessions were correct at the first attempt, and the other two failed for reasons that have nothing to do with the language. Vet used about twice as many output tokens as Rust. These tasks were too easy, so the other 16 did not run. A second benchmark tests functions with hidden inputs. Its first step, only in Rust and Python, found no bug in 30 sessions, so it could not show a difference either. See [docs/benchmark.md](docs/benchmark.md). A Vet session is not equal in one way: it carries the language reference, about 5,500 more input tokens for each reply of the model.

## What is missing

- Packages. A program can have several files ([programs/ledger](programs/ledger) has five, and the game with falling blocks that you play with `vet run --release programs/blocks/main.vet` has seven). A program gets its arguments and the standard input, all at once or key by key with `wait_byte`, and it writes to the standard output and the standard error. [programs/tools](programs/tools) has `wc`, `uniq`, `cut` and `grep` in Vet: they keep the whole standard input in memory, accept only valid UTF-8 and open no files, and `grep` finds fixed texts, not patterns.
- `vet check` tries about 250 inputs for each function, so no report does not mean no bug. It does not find bugs that need `nan`, `inf` or a huge float.
- Tested on macOS only.

## License

[MIT](LICENSE).
