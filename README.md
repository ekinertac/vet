<a href="https://ekinertac.github.io/vet/"><img src="docs/images/banner.png" alt="Vet. Say what must be true." width="100%"></a>

Vet is a small, strict programming language for AI agents. You write in the signature what must be true. `vet check` runs each function with generated inputs and reports the input that breaks it. Programs become native code through C.

[Website](https://ekinertac.github.io/vet/) · [Language reference](docs/reference.md) · [Measurements](bench/RESULTS.md) · [Design](docs/design.md)

This function compiles. What is wrong with it?

```rust
fn win_rate(wins: Int, losses: Int) -> Int
  requires wins >= 0 && wins <= 10000
  requires losses >= 0 && losses <= 10000
  ensures result >= 0 && result <= 100
{
  let games = wins + losses;
  return wins * 100 / games;
}
```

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

You need macOS, Rust and Clang.

```sh
git clone https://github.com/ekinertac/vet && cd vet && cargo build --release
target/release/vet check programs/bugs/06_win_rate.vet
```

## The language

- **Promises in the signature.** `requires`, `ensures` and `example` stand above the body. Optimized programs still check the contracts of `pub` functions, and each overflow and index.
- **Nothing in secret.** A function that prints or fails says so: `effects Console`, `errors OrderError`.
- **No garbage collector and no lifetimes.** `read` looks, `edit` changes the value of the caller, `take` becomes the owner.
- **One layout.** `vet fmt` has no options.

[docs/reference.md](docs/reference.md) is the complete language in about 4,000 words, written for an agent that has never seen Vet. A test runs each sample in it through the real tool.

## After a change

An agent changes code all day and waits after each change. Vet reads, checks and builds only what the change reaches.

<img src="docs/images/after-a-change.png" alt="One change in a million lines: vet check 0.10 seconds, cargo check 7.38, vet run 0.06, cargo run 9.54" width="100%">

| Lines | `vet check` | `cargo check` | `vet run` | `cargo run` |
| --- | --- | --- | --- | --- |
| 10,000 | 49 ms | 103 ms | 31 ms | 399 ms |
| 100,000 | 70 ms | 704 ms | 34 ms | 1,243 ms |
| 1,000,000 | 99 ms | 7,381 ms | 57 ms | 9,544 ms |

Median time after a change in one function that 10 others use, on an Apple M4. The programs are generated, with the same functions in both languages, and Cargo has the faster of one crate and many crates. `cargo check` only looks for compile errors, and `vet check` also runs what the change reaches with generated inputs. The first `vet run` of a million lines takes 32 seconds.

## Speed of programs

Time of Vet divided by the time of Rust, both with overflow checks. Less than 1 means that Vet is faster.

| nbody | fib | sort | words | mandelbrot | sieve | lexer |
| --- | --- | --- | --- | --- | --- | --- |
| 0.95 | 0.97 | 0.97 | 0.99 | 0.99 | 1.03 | 1.18 |

Rust is faster in two programs. In the lexer, Vet has more checks. In the sieve, it has one more instruction for each element. The method and all limits are in [bench/RESULTS.md](bench/RESULTS.md).

## Programs in Vet

<img src="docs/images/falling-blocks.png" alt="The falling blocks game in a terminal" width="360" align="right">

- [programs/blocks](programs/blocks): a game with falling blocks for the terminal. Play it with `target/release/vet run --release programs/blocks/main.vet`.
- [programs/tools](programs/tools): small versions of `wc`, `uniq`, `cut` and `grep`. They read the standard input and open no files, and `grep` finds fixed texts, not patterns.
- [programs/ledger](programs/ledger): a program with five files.
- [compiler](compiler): the lexer of Vet, written in Vet. The rest of the compiler is still in Rust and moves over step by step.

<br clear="right">

## What it does not do

- **No proof that it helps agents.** In a small test, one model solved the same tasks in Vet, Rust and Python. Vet had no advantage and used about twice as many output tokens as Rust. [docs/benchmark.md](docs/benchmark.md)
- **It does not find every bug.** `vet check` found 31 of 32 planted bugs in small programs, but only 20 of 29 in longer ones. A wrong result stays invisible when no contract and no example says what is right. [docs/bugs.md](docs/bugs.md)
- **No packages, files, network or threads yet.** The [issues](https://github.com/ekinertac/vet/issues) have the plan.
- **Tested on macOS only.**

## License

[MIT](LICENSE).
