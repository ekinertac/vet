# Speed of Vet compared with Rust

The target of milestone 1 is a ratio of at most 1.10 for each program. The ratio is the time of Vet divided by the time of Rust, so below 1.00 Vet is faster.

## First measurement, before any change for speed

Two of four programs reach the target. The compiler is the one of commit 0d0e422.

| Program | Vet | Rust | Ratio | Ratio of user time | Spread of Vet and Rust |
| --- | --- | --- | --- | --- | --- |
| fib | 0.353 s | 0.359 s | 0.98 | 0.98 | 1.09, 1.09 |
| sieve | 0.272 s | 0.155 s | **1.76** | 1.76 | 1.02, 1.05 |
| nbody | 0.396 s | 0.247 s | **1.60** | 1.61 | 1.01, 1.02 |
| mandelbrot | 0.297 s | 0.298 s | 1.00 | 1.00 | 1.03, 1.01 |
