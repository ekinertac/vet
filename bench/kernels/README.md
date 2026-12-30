# Five kernels in Vet, C and Rust

Five well-known small programs, written line for line the same in Vet, C and Rust: n-body, spectral-norm, fannkuch-redux, mandelbrot and binary-trees. Only in fannkuch-redux, Vet writes `swap` and a loop over the elements where C and Rust have three assignments and an index. This changed its lowest cycles by 0.2%. A runner builds them, compares their output and measures them. The result is a ratio to C with `clang -O3`.

## Setup

```sh
rustc -O --edition=2021 --out-dir target/kernels bench/kernels/run.rs
target/kernels/run
```

It needs macOS, runs each program 20 times, and takes about two minutes. `target/kernels/run --runs 40 nbody` measures one kernel with more runs.

## Result

2026-12-30, 20 runs of each program. All numbers are C divided by Vet: above 1.00, Vet is faster. **Vet reaches the target in three of five kernels and in the mean. Mandelbrot and binary-trees are below it.**

| Kernel | Target | Median wall time | Median processor time | Lowest processor time | Lowest cycles | Target reached |
| --- | --- | --- | --- | --- | --- | --- |
| nbody | 0.93 | 1.06 | 1.07 | 1.06 | 1.07 | yes |
| spectral-norm | 0.83 | 1.22 | 1.22 | 1.23 | 1.23 | yes |
| fannkuch-redux | 1.06 | 1.08 | 1.08 | 1.10 | 1.11 | yes |
| mandelbrot | 1.02 | 0.87 | 0.88 | 0.89 | 0.87 | **no** |
| binary-trees, ordinary C | 1.09 | 1.04 | 1.04 | 1.02 | 1.03 | **no** |
| binary-trees, tuned C | 1.09 | 0.95 | 0.95 | 0.93 | **0.93** | **no** |
| Geometric mean, ordinary C | 0.98 | 1.05 | 1.05 | 1.05 | 1.05 | yes |
| Geometric mean, tuned C | 0.98 | 1.03 | 1.03 | 1.03 | 1.03 | yes |

Four facts make this result smaller than it looks:

- **Vet is faster than ordinary C in binary-trees only because of the form of its list.** C with the same form is 10% faster than ordinary C, and Vet then has 0.93. See "Which binary-trees comparison is fair".
- Vet wins n-body and most of spectral-norm because C is slower than it could be. With `-O3`, Clang joins a multiplication and an addition into one instruction, and this costs time in these two kernels. Vet and Rust never do this. Against C without it, Vet is equal in n-body (1.00) and slower in spectral-norm (0.98), and the mean of all five is 1.02. With the tuned C for binary-trees too, the mean is 1.00.
- Rust with overflow checks, the nearest relative of Vet, needs 2% fewer cycles than Vet in the mean. It is 7% faster in spectral-norm and 5% slower in fannkuch-redux.
- The target numbers are from another computer, perhaps with another version of Clang. We do not know how their programs store a tree, or the size of their integers. With Clang 23.1.8 for C and for Vet, our ratios in lowest cycles are 1.03, 1.20, 1.09, 0.91 and 0.91 for ordinary C, and 1.02 in the mean. There ordinary C needs 12% fewer cycles in binary-trees than with Clang 17, and Vet needs 1% fewer.

## All programs

The lowest cycles of 20 runs, in millions, and C divided by the program. `c-no-fma` is C with `-ffp-contract=off`. `rust-checks` is Rust with `-C overflow-checks=yes`.

| Kernel | c | c-no-fma | vet | rust | rust-checks |
| --- | --- | --- | --- | --- | --- |
| nbody 5,000,000 | 482.2 | 450.3 (1.07) | 450.8 (1.07) | 449.1 (1.07) | 447.7 (1.08) |
| spectral-norm 2,500 | 798.4 | 634.1 (1.26) | 649.6 (1.23) | 638.0 (1.25) | 601.4 (1.33) |
| fannkuch-redux 10 | 525.5 | 526.8 (1.00) | 474.9 (1.11) | 516.7 (1.02) | 496.5 (1.06) |
| mandelbrot 4,000 | 1916.7 | 2141.1 (0.90) | 2200.0 (0.87) | 2174.7 (0.88) | 2174.2 (0.88) |
| binary-trees 16 | 186.6 | 186.7 (1.00) | 182.0 (1.03) | 175.7 (1.06) | 177.3 (1.05) |

Two more C programs for binary-trees: `tuned.c` needs 169.2 (1.10), and `malloc.c` 680.5 (0.27).

The median wall time, in milliseconds.

| Kernel | c | c-no-fma | vet | rust | rust-checks |
| --- | --- | --- | --- | --- | --- |
| nbody | 130.4 | 120.5 | 122.7 | 120.0 | 120.6 |
| spectral-norm | 200.2 | 160.4 | 163.8 | 160.5 | 151.6 |
| fannkuch-redux | 135.6 | 135.1 | 125.4 | 134.0 | 129.1 |
| mandelbrot | 488.0 | 542.4 | 558.0 | 549.2 | 548.6 |
| binary-trees | 50.7 | 50.8 | 48.7 | 47.1 | 48.7 |

`tuned.c` needs 46.4 ms, and `malloc.c` 177.5 ms.

Instructions, in millions. Vet needs more than C in two kernels.

| Kernel | c | c-no-fma | vet | rust | rust-checks |
| --- | --- | --- | --- | --- | --- |
| nbody | 1,285 | 1,229 | 1,231 | 1,432 | 1,432 |
| spectral-norm | 2,639 | 2,889 | **4,640** | 2,684 | 4,017 |
| fannkuch-redux | 972 | 972 | 742 | 677 | 728 |
| mandelbrot | 4,930 | 5,304 | 4,117 | 5,006 | 5,064 |
| binary-trees | 902 | 899 | **1,070** | 907 | 1,048 |

The peak memory is 1.2 to 1.5 MB for all languages. In binary-trees it changes too much from run to run for a comparison: the medians are 10 to 14 MB, and single runs of the same program had 10 to 27 MB. A binary has 34 KB in C, 36 KB in Vet and 457 KB in Rust.

## Which binary-trees comparison is fair

A type of Vet cannot contain itself, so `main.vet` keeps the nodes of a tree in one list, and a node has the indexes of its children. `main.c` and `main.rs` do the same. There are three C programs, and each one answers another question:

| C program | Lowest cycles, C / Vet, Clang 17 | With Clang 23 | What it shows |
| --- | --- | --- | --- |
| `main.c` | 1.03 | 0.91 | Vet against C as people usually write it. This is the baseline. |
| `tuned.c` | **0.93** | **0.93** | Vet against C with the list in the form that Vet uses. |
| `malloc.c` | 3.7 | not measured | Nothing about the languages. It has one block of memory for each node. |

The compiler of Vet writes `push` in a special form: `cap` is before `a`, growth is a separate function and marked as rare, and the pointer is `restrict`. `tuned.c` has the same form in C. It is 10% faster than `main.c` with Clang 17 and 2% slower with Clang 23. Without `restrict` and the mark, C gains nothing from the other two parts. So a person who writes C can have this gain too, and a program in Vet has it without work. The cause of the remaining 7% between `tuned.c` and Vet is not known.

`malloc.c` needs 3.7 times as many cycles as Vet, but the C programs with indexes have the same advantage over it.

## What costs time

Each row changes one thing in the C text of Vet by hand and measures it alone, as the lowest cycles of 8 to 50 runs. A change without its checks is only a measurement and no plan.

| Kernel | Cause | Cost |
| --- | --- | --- |
| mandelbrot | No joined multiplication and addition | 14% |
| mandelbrot | `-unroll-threshold=600` writes out the loop of 50 steps, with 50 places to leave it | 2.5% |
| spectral-norm | Overflow checks of `+` | 25%, now 6 to 8% |
| spectral-norm | Overflow check of `*` | 20% alone, nothing without the checks of `+` |
| spectral-norm | Index checks | none, Clang proves them |
| binary-trees | Growth inside `push`, and `len` next to `cap` in memory | 14%, now none |
| binary-trees | Overflow checks and index checks | none that can be measured |
| fannkuch-redux | Index checks | Vet is 11% slower without them: Clang then makes a loop with 30% more instructions |

The two rows with "now" are corrected in the compiler. Before these changes, spectral-norm had 1.05 and binary-trees 0.91.

- **Spectral-norm:** the runtime tells Clang how long a list or a text can be (`vet_len`), and Clang then proves that sums of two indexes cannot overflow. This gain depends on the version of Clang. With Clang 17, spectral-norm needs 15% fewer cycles. With Clang 23 it gains nothing: 645.0 with it and 643.5 without it.
- **Binary-trees:** lists and texts grow in a separate function, and the order of their fields is `cap`, `a`, `len`. The two parts help only together, as the next table shows.

A joined multiplication and addition would not help everywhere: spectral-norm gets 12% slower with it, and n-body stays the same.

The next table has the old cycles divided by the new ones. The second row is a recursive function that appends to a text, and the third one pushes to a list and a text in short loops.

| Program | `cap`, `a`, `len` in this order | Growth in its own function | Both, growth with a pointer | Both, growth by value (chosen) |
| --- | --- | --- | --- | --- |
| binary-trees | 0.98 | 0.99 | 1.18 | 1.14 |
| Text in a recursive function | 0.72 | 1.22 | 1.63 | 1.56 |
| Loops in one function | not measured | not measured | 0.62 | 1.01 |

## Method

- Computer: Mac mini with Apple M4 (Mac16,10), 32 GB, macOS 15.6.1. Other work ran on it at the same time, with a load average between 5 and 12.
- C: Apple Clang 17.0.0 (clang-1700.6.4.2), `-std=c11 -O3 -mcpu=apple-m1`. Vet uses the same Clang with the flags in `src/native.rs`. Rust: rustc 1.101.0, `-O -C target-cpu=apple-m1`. All three have the same target, which is also the default of both compilers.
- The programs of a kernel run in turns. The wall time is measured around each run. The processor time comes from `getrusage`, and instructions, cycles and memory from `/usr/bin/time -l`.
- **Noise of the cycles:** with a load average over 30, the times and cycles of the same program were up to 25% higher, so the lowest cycles count most. At a lower load, the lowest cycles of one program changed by 1 to 2% between two measurements, and by 4% in binary-trees.
- **Noise of the instructions:** single runs of the same program differ by up to 7% in binary-trees. In the other kernels it is usually under 0.5%, but we also saw 1.7% and once 4.3%.
- Binary-trees is within 5% of C, so it was measured again with 40 runs: 1.03 against `main.c` and 0.93 against `tuned.c` in lowest cycles, and 1.06 and 0.95 in median wall time.
- Mandelbrot prints the number of points in the set and a checksum, because Vet has no operations on bits and cannot print raw bytes.
- C has `int64_t`, because Vet has only 64-bit integers. With `int32_t`, C needed 4% fewer cycles in spectral-norm and as many in fannkuch-redux.
- The energies of n-body are printed in billionths. All outputs are equal, also those of the plain C program.
- Equal outputs can be wrong together, so Vet was also compared with published results: spectral-norm 5,500 gives 1.274224153, fannkuch-redux 12 gives 3968050 and 65, and the energies of n-body are those in `bench/RESULTS.md`. Our numbers are cut and not rounded, so the last digit can be one lower. Each tree in binary-trees has 2^(depth + 1) - 1 nodes. There is no published result for our form of mandelbrot.
- `vet check` finds no error in the five programs. It has notes for loops with too many steps for the interpreter, and for two functions whose `requires` few generated inputs satisfy.
