# Five kernels in Vet, C and Rust

Five well-known small programs, written line for line the same in Vet, C and Rust: n-body, spectral-norm, fannkuch-redux, mandelbrot and binary-trees. A runner builds them, compares their output and measures them. The result is a ratio to C with `clang -O3`.

## Setup

```sh
rustc -O --edition=2021 --out-dir target/kernels bench/kernels/run.rs
target/kernels/run
```

It needs macOS, and takes about two minutes. `target/kernels/run --runs 30 nbody` measures one kernel with more runs.

## Result

2026-12-30, commit d4aba52, 20 runs of each program. All numbers are C divided by Vet: above 1.00, Vet is faster. **Vet reaches the target in three of five kernels and in the mean. Mandelbrot and binary-trees are below it.**

| Kernel | Target | Median time | Lowest time | Lowest cycles | Target reached |
| --- | --- | --- | --- | --- | --- |
| nbody | 0.93 | 1.08 | 1.08 | 1.08 | yes |
| spectral-norm | 0.83 | 1.21 | 1.23 | 1.23 | yes |
| fannkuch-redux | 1.06 | 1.10 | 1.10 | 1.10 | yes |
| mandelbrot | 1.02 | 0.87 | 0.87 | 0.87 | **no** |
| binary-trees | 1.09 | 1.07 | 1.03 | 1.04 | **no** |
| Geometric mean | 0.98 | 1.06 | 1.06 | 1.06 | yes |

Three facts make this result smaller than it looks:

- Vet wins n-body and most of spectral-norm because C is slower than it could be. With `-O3`, Clang joins a multiplication and an addition into one instruction, and this costs time in these two kernels. Vet and Rust never do this. Against C without it, Vet is equal in n-body (1.00) and slower in spectral-norm (0.97). The mean of all five is then 1.02.
- Rust with overflow checks, the nearest relative of Vet, needs 1% fewer cycles than Vet in the mean. It is 8% faster in spectral-norm and 5% slower in fannkuch-redux.
- The target numbers are from another computer, perhaps with another version of Clang. We do not know how their programs store a tree, or the size of their integers. With Clang 23.1.8 for C and for Vet, our ratios are 1.03, 1.20, 1.09, 0.91 and 0.90 in the order of the table, and 1.02 in the mean. There C is 15% faster in binary-trees than with Clang 17, and Vet is not.

## All programs

The lowest cycles of 20 runs, in millions, and C divided by the program. `c-no-fma` is C with `-ffp-contract=off`. `rust-checks` is Rust with `-C overflow-checks=yes`.

| Kernel | c | c-no-fma | vet | rust | rust-checks |
| --- | --- | --- | --- | --- | --- |
| nbody 5,000,000 | 480.8 | 446.4 (1.08) | 446.2 (1.08) | 445.9 (1.08) | 444.4 (1.08) |
| spectral-norm 2,500 | 794.9 | 629.8 (1.26) | 648.3 (1.23) | 635.7 (1.25) | 601.0 (1.32) |
| fannkuch-redux 10 | 523.3 | 523.6 (1.00) | 474.0 (1.10) | 516.6 (1.01) | 497.1 (1.05) |
| mandelbrot 4,000 | 1910.5 | 2135.1 (0.89) | 2188.6 (0.87) | 2168.3 (0.88) | 2174.9 (0.88) |
| binary-trees 16 | 190.8 | 192.0 (0.99) | 184.1 (1.04) | 177.8 (1.07) | 183.0 (1.04) |

Instructions, in millions. Vet needs more than C in two kernels.

| Kernel | c | c-no-fma | vet | rust | rust-checks |
| --- | --- | --- | --- | --- | --- |
| nbody | 1,282 | 1,227 | 1,229 | 1,431 | 1,431 |
| spectral-norm | 2,639 | 2,889 | **4,641** | 2,684 | 4,017 |
| fannkuch-redux | 972 | 971 | 741 | 676 | 727 |
| mandelbrot | 4,930 | 5,305 | 4,116 | 5,005 | 5,065 |
| binary-trees | 905 | 925 | **1,088** | 926 | 1,030 |

The peak memory is 1.2 to 1.6 MB, and 12 to 13 MB for binary-trees. It is the same for all languages, within 0.4 MB outside of binary-trees. A binary has 34 KB in C, 36 KB in Vet and 457 KB in Rust.

## Which binary-trees comparison is fair

A type of Vet cannot contain itself, so `main.vet` keeps the nodes of a tree in one list, and a node has the indexes of its children. `main.c` and `main.rs` do the same, and the ratio above compares these. This is the fair comparison. The compiler of Vet now also puts the fields of a list in another order than `main.c` and grows it in a separate function. A copy of `main.c` with both changes was not faster: 1.00 with Clang 17, and 0.84 with Clang 23.

`malloc.c` is the usual form with one block of memory for each node. It needs 695.2 million cycles, 3.8 times as many as Vet. This compares two ways to store a tree and not two languages: the C program with indexes has the same advantage.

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

The two rows with "now" are corrected in the compiler: commits 6a8e5c5 and d4aba52. Before them, spectral-norm had 1.05 and binary-trees 0.91.

A joined multiplication and addition would not help everywhere: spectral-norm gets 12% slower with it, and n-body stays the same.

The change for binary-trees has two parts, which help only together. The table shows the old cycles divided by the new ones. The second row is a recursive function that appends to a text, and the third one pushes to a list and a text in short loops.

| Program | `cap`, `a`, `len` in this order | Growth in its own function | Both, growth with a pointer | Both, growth by value (chosen) |
| --- | --- | --- | --- | --- |
| binary-trees | 0.98 | 0.99 | 1.18 | 1.14 |
| Text in a recursive function | 0.72 | 1.22 | 1.63 | 1.56 |
| Loops in one function | not measured | not measured | 0.62 | 1.01 |

## Method

- Computer: Mac mini with Apple M4 (Mac16,10), 32 GB, macOS 15.6.1. Other builds ran on it at the same time, with a load average between 7 and 18.
- C: Apple Clang 17.0.0 (clang-1700.6.4.2), `-std=c11 -O3 -mcpu=apple-m1`. Vet uses the same Clang with the flags in `src/native.rs`. Rust: rustc 1.101.0, `-O -C target-cpu=apple-m1`. All three have the same target, which is also the default of both compilers.
- The programs of a kernel run in turns. The processor time comes from `getrusage`, and instructions, cycles and memory from `/usr/bin/time -l`.
- **Noise:** with a load average over 30, the times and cycles of the same program were up to 25% higher, so the lowest cycles count most. At a load of 7 to 18, the lowest cycles of one program changed by 1 to 2% between two measurements, and by 4% in binary-trees. Instructions change by less than 0.3%, and by 3% in binary-trees.
- Binary-trees is within 5% of C, so it was measured again with 30 runs: 1.05 in lowest cycles, 1.04 in lowest time and 0.90 in median time, which other builds disturbed. Vet and C are close there, and one more percent has no meaning.
- Mandelbrot prints the number of points in the set and a checksum, because Vet has no operations on bits and cannot print raw bytes.
- C has `int64_t`, because Vet has only 64-bit integers. With `int32_t`, C needed 4% fewer cycles in spectral-norm and as many in fannkuch-redux.
- The energies of n-body are printed in billionths. All outputs are equal, also those of the plain C program.
- Equal outputs can be wrong together, so Vet was also compared with published results: spectral-norm 5,500 gives 1.274224153, fannkuch-redux 12 gives 3968050 and 65, and the energies of n-body are those in `bench/RESULTS.md`. Our numbers are cut and not rounded, so the last digit can be one lower. Each tree in binary-trees has 2^(depth + 1) - 1 nodes. There is no published result for our form of mandelbrot.
- `vet check` finds no error in the five programs. It has notes for loops with too many steps for the interpreter, and for two functions whose `requires` few generated inputs satisfy.
