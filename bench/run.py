#!/usr/bin/env python3
# Speed comparison of Vet and Rust: builds each pair of programs in this folder,
# checks that both print the same, and times them.
#
# Called by: a person, with `python3 bench/run.py [NAME...]`, for example `fib`.
# Depends on: `cargo`, `rustc` and `clang` in PATH, and only the standard library.
# RESULTS.md holds the numbers of the runs that count.
#
# How it measures:
# - Each program runs once to warm up, and this run also gives the output to compare.
# - Then both programs run RUNS times. The one that starts changes each time, so a
#   slow moment of the machine does not always hit the same one.
# - The ratio is the median wall time of Vet divided by that of Rust. User time does
#   not count the time when other programs had the processor.
# - `spread` is the slowest run divided by the fastest. A pair with a large spread is
#   measured again, at most twice, and the last measurement counts. Each measurement
#   is printed, so a bad one is not hidden.
#
# Exit code: 0 also if a ratio is over the target. 1 if a build fails, a build has a
# warning, a program fails or the outputs differ.

import os
import subprocess
import sys
import time
from pathlib import Path
from statistics import median

PROGRAMS = ["fib", "sieve", "nbody", "mandelbrot"]
RUNS = 10
TARGET = 1.10
NOISY = 1.15
RUST_FLAGS = ["-C", "opt-level=3", "-C", "overflow-checks=on"]

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "target" / "bench"


def command(args):
    """Runs a build step. A warning is a failure too, so stderr must be empty."""
    done = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if done.returncode != 0 or done.stderr:
        sys.exit(f"failed: {' '.join(map(str, args))}\n{done.stderr}")
    return done.stdout


def build(name):
    vet, rust = OUT / f"{name}-vet", OUT / f"{name}-rust"
    command([ROOT / "target/release/vet", "build", f"bench/{name}.vet", "-o", vet])
    command(["rustc", *RUST_FLAGS, "-o", rust, f"bench/{name}.rs"])
    return vet, rust


def timed(program):
    """Wall and user time of one run, in seconds."""
    null = [(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)]
    start = time.perf_counter()
    pid = os.posix_spawn(program, [str(program)], os.environ, file_actions=null)
    _, status, usage = os.wait4(pid, 0)
    wall = time.perf_counter() - start
    if status != 0:
        sys.exit(f"failed: {program} ended with status {status}")
    return wall, usage.ru_utime


def measure(pair):
    """The wall times and the user times, each as a list for Vet and one for Rust."""
    wall, user = ([], []), ([], [])
    for run in range(RUNS):
        for side in (0, 1) if run % 2 == 0 else (1, 0):
            w, u = timed(pair[side])
            wall[side].append(w)
            user[side].append(u)
    return wall, user


def main():
    names = sys.argv[1:] or PROGRAMS
    if any(n not in PROGRAMS for n in names):
        sys.exit(f"usage: run.py [NAME...], with names from: {' '.join(PROGRAMS)}")
    begin = time.perf_counter()
    OUT.mkdir(parents=True, exist_ok=True)
    command(["cargo", "build", "--release", "--quiet"])
    pairs = {n: build(n) for n in names}

    print(f"{'':12}{'wall time':^29}{'user time':^29}{'spread':^14}")
    print(f"{'program':12}{'Vet':>9}{'Rust':>10}{'ratio':>8}  {'Vet':>9}{'Rust':>10}{'ratio':>8}  {'Vet':>7}{'Rust':>7}")
    over = []
    for name, pair in pairs.items():
        vet, rust = (command([p]) for p in pair)
        if vet != rust:
            sys.exit(f"{name}: the outputs differ\nVet:\n{vet}Rust:\n{rust}")
        for attempt in range(3):
            wall, user = measure(pair)
            w, u = [median(t) for t in wall], [median(t) for t in user]
            spread = [max(t) / min(t) for t in wall]
            noisy = max(spread) > NOISY
            print(
                f"{name:12}{w[0]:8.3f}s{w[1]:9.3f}s{w[0] / w[1]:8.2f}"
                f"  {u[0]:8.3f}s{u[1]:9.3f}s{u[0] / u[1]:8.2f}"
                f"  {spread[0]:7.2f}{spread[1]:7.2f}{'  noisy' if noisy else ''}",
                flush=True,
            )
            if not noisy:
                break
        if w[0] / w[1] > TARGET:
            over.append(name)
    print(f"over {TARGET:.2f}: {', '.join(over) or 'none'}. Total {time.perf_counter() - begin:.0f} seconds.")


main()
