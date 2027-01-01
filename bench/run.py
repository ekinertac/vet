#!/usr/bin/env python3
# Speed comparison of Vet and Rust: builds each pair of programs in this folder,
# checks that both print the same, and measures them.
#
# Called by: a person, with `python3 bench/run.py [NAME...]`, for example `fib`.
# Depends on: `cargo`, `rustc` and `clang` in PATH, `/usr/bin/time` of macOS, which counts
# cycles, and only the standard library. RESULTS.md holds the numbers of the runs that count.
#
# How it measures:
# - Each program runs once to warm up, and this run also gives the output to compare.
# - Then both programs run RUNS times. The one that starts changes each time, so a
#   slow moment of the machine does not always hit the same one.
# - A ratio is Vet divided by Rust: below 1.00 Vet is faster. There are four: of the median
#   wall time and user time, and of the lowest and median cycles. The target must hold for
#   the wall time and the lowest cycles. The lowest cycles are the most stable number on a
#   computer that also does other work, and the wall time is what a person waits for. It has
#   about one millisecond for the start of `time` in it, on both sides. The user time leaves
#   out the work of the system, such as giving memory, which is the same for both languages.
# - `spread` is the longest wall time divided by the shortest. A pair with a large spread is
#   measured again, at most twice, and the last measurement counts. Each measurement
#   is printed, so a bad one is not hidden.
# - `load` is how many programs wanted a processor in the last minute, before the pair ran.
#
# Exit code: 0 also if a ratio is over its target. 1 if a build fails, a build has a
# warning, a program fails or the outputs differ.

import json
import os
import resource
import subprocess
import sys
import time
from pathlib import Path
from statistics import median

# The highest ratio for each program. The programs with lists, texts and maps have more room,
# because each language has its own code for them.
TARGETS = {"fib": 1.10, "sieve": 1.10, "nbody": 1.10, "mandelbrot": 1.10, "sort": 1.25, "words": 1.25, "lexer": 1.25, "mapwords": 1.25, "mapnumbers": 1.25}
RUNS = 10
NOISY = 1.15
RUST_FLAGS = ["-C", "opt-level=3", "-C", "overflow-checks=on"]

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "target" / "bench"


def command(args):
    """Runs a build step. A warning is a failure too, so stderr must be empty."""
    try:
        done = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    except FileNotFoundError:
        sys.exit(f"cannot find `{args[0]}`: install it and make sure that it is in PATH")
    if done.returncode != 0 or done.stderr:
        sys.exit(f"failed: {' '.join(map(str, args))}\n{done.stderr}")
    return done.stdout


def compiler():
    """Builds the compiler of Vet. Cargo tells where it is, because settings can move it."""
    built = command(["cargo", "build", "--release", "--quiet", "--bin", "vet", "--message-format=json"])
    return next(m["executable"] for m in map(json.loads, built.splitlines()) if m.get("executable"))


def build(vet_compiler, name):
    vet, rust = OUT / f"{name}-vet", OUT / f"{name}-rust"
    command([vet_compiler, "build", f"bench/{name}.vet", "-o", vet])
    command(["rustc", *RUST_FLAGS, "-o", rust, f"bench/{name}.rs"])
    return vet, rust


def run(program):
    """Wall time and user time in seconds, and millions of cycles, of one run."""
    before, start = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime, time.perf_counter()
    done = subprocess.run(["/usr/bin/time", "-l", program], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    wall = time.perf_counter() - start
    user = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime - before
    cycles = [line.split()[0] for line in done.stderr.splitlines() if line.endswith("cycles elapsed")]
    if done.returncode != 0 or not cycles:
        sys.exit(f"failed: {program}\n{done.stderr}")
    return wall, user, int(cycles[0]) / 1e6


def measure(pair):
    """The wall times, user times and cycles, each as a list for Vet and one for Rust."""
    found = ([], []), ([], []), ([], [])
    for i in range(RUNS):
        for side in (0, 1) if i % 2 == 0 else (1, 0):
            for lists, value in zip(found, run(pair[side])):
                lists[side].append(value)
    return found


def columns(values, digits):
    """The number of Vet, the number of Rust, and their ratio."""
    vet, rust = values
    return f"{vet:9.{digits}f}{rust:9.{digits}f}{vet / rust:7.2f}"


def main():
    names = sys.argv[1:] or list(TARGETS)
    if any(n not in TARGETS for n in names):
        sys.exit(f"usage: run.py [NAME...], with names from: {' '.join(TARGETS)}")
    if sys.platform != "darwin":
        sys.exit("run.py needs macOS, because only its `/usr/bin/time -l` counts cycles")
    begin = time.perf_counter()
    OUT.mkdir(parents=True, exist_ok=True)
    vet_compiler = compiler()
    pairs = {n: build(vet_compiler, n) for n in names}

    print(f"{'':10}{'median wall, s':^25}{'median user, s':^25}{'lowest cycles, M':^25}{'median cycles, M':^25}{'spread':^14}")
    print(f"{'program':10}" + f"{'Vet':>9}{'Rust':>9}{'ratio':>7}" * 4 + f"{'Vet':>7}{'Rust':>7}{'load':>7}")
    over = []
    for name, pair in pairs.items():
        vet, rust = (command([p]) for p in pair)
        if vet != rust:
            sys.exit(f"{name}: the outputs differ\nVet:\n{vet}Rust:\n{rust}")
        for attempt in range(3):
            load = os.getloadavg()[0]
            wall, user, cycles = measure(pair)
            w, lowest = [median(t) for t in wall], [min(c) for c in cycles]
            spread = [max(t) / min(t) for t in wall]
            noisy = max(spread) > NOISY
            print(
                f"{name:10}{columns(w, 3)}{columns([median(u) for u in user], 3)}"
                f"{columns(lowest, 1)}{columns([median(c) for c in cycles], 1)}"
                f"{spread[0]:7.2f}{spread[1]:7.2f}{load:7.1f}{'  noisy' if noisy else ''}",
                flush=True,
            )
            if not noisy:
                break
        if max(w[0] / w[1], lowest[0] / lowest[1]) > TARGETS[name]:
            over.append(f"{name} (target {TARGETS[name]:.2f})")
    print(f"over the target: {', '.join(over) or 'none'}. Total {time.perf_counter() - begin:.0f} seconds.")


main()
