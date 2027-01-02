#!/usr/bin/env python3
# Speed and memory comparison of Vet and Rust, and if wanted of the language Blood: builds the
# programs in this folder, checks that all versions of one print the same, and measures them.
#
# Called by: a person, with `python3 bench/run.py [NAME...]`, for example `fib`. With Blood:
# `BLOOD=PATH python3 bench/run.py [NAME...]`, where PATH is its compiler.
# Depends on: `files_blood.py` (the settings of Blood), `cargo`, `rustc` and `clang` in PATH,
# `/usr/bin/time` of macOS, which counts cycles, and only the standard library. RESULTS.md holds the numbers of the runs that count.
#
# How it measures:
# - Each program runs once to warm up, and this run also gives the output to compare.
# - Then all programs run RUNS times. The one that starts changes each time, so a
#   slow moment of the machine does not always hit the same one.
# - A ratio (`/R`) is a program divided by `Rust`: below 1.00 Rust is slower. There are four:
#   of the median wall time and user time, and of the lowest and median cycles. The target must
#   hold for the wall time and the lowest cycles of Vet. The lowest cycles are the most stable
#   number on a computer that also does other work, and the wall time is what a person waits for.
#   It has about one millisecond for the start of `time` in it, for each language. The user time
#   leaves out the work of the system, such as giving memory.
# - `spread` is the longest wall time divided by the shortest. A program with a large spread is
#   measured again, at most twice, and the last measurement counts. Each measurement
#   is printed, so a bad one is not hidden.
# - `load` is how many programs wanted a processor in the last minute, before the programs ran.
# - The memory is the lowest and the highest peak of the memory footprint, in MB. The resident size
#   also counts freed pages that macOS has not taken back yet, so it says less about the program.
#   The footprint can have some of them too: for the lexer, which frees large lists, the highest
#   was up to five times the lowest. Compare the lowest, and show both.
# - `Rust` is the optimized build with overflow checks, because Vet and Blood always have them.
#   `Rust wrap` is the normal release build of Rust, where a number that is too large wraps
#   around. All have index checks and use the same processor, the Apple M1, which is the default
#   of all compilers. Blood uses Clang with -O3. No build asks for optimization at link time.
#
# Exit code: 0 also if a ratio is over its target. 1 if a build fails, a build has a
# warning, a program fails or the outputs differ.

import json
import os
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from statistics import median

import files_blood

# The highest ratio for each program. The programs with lists, texts and maps have more room,
# because each language has its own code for them.
TARGETS = {"fib": 1.10, "sieve": 1.10, "nbody": 1.10, "mandelbrot": 1.10, "sort": 1.25, "words": 1.25, "lexer": 1.25, "mapwords": 1.25, "mapnumbers": 1.25, "small": 1.25}
RUNS = 10
NOISY = 1.15
RUST_FLAGS = ["-C", "opt-level=3"]
# The compiler runs in another folder, so its path must be a full one.
BLOOD = Path(os.environ["BLOOD"]).resolve() if os.environ.get("BLOOD") else None
LANGUAGES = ["Vet", "Rust", "Rust wrap"] + (["Blood"] if BLOOD else [])
VET, RUST = LANGUAGES.index("Vet"), LANGUAGES.index("Rust")

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "target" / "bench"


def command(args, folder=ROOT, env={}):
    """Runs a build step. A warning is a failure too, so stderr must be empty."""
    try:
        done = subprocess.run(args, cwd=folder, env={**os.environ, **env}, capture_output=True, text=True)
    except FileNotFoundError:
        sys.exit(f"cannot find `{args[0]}`: install it and make sure that it is in PATH")
    if done.returncode != 0 or done.stderr:
        sys.exit(f"failed: {' '.join(map(str, args))}\n{done.stdout}{done.stderr}")
    return done.stdout


def compiler():
    """Builds the compiler of Vet. Cargo tells where it is, because settings can move it."""
    built = command(["cargo", "build", "--release", "--quiet", "--bin", "vet", "--message-format=json"])
    return next(m["executable"] for m in map(json.loads, built.splitlines()) if m.get("executable"))


def build_blood(names):
    """Blood only builds inside a package, and refuses a cache inside it, so both are temporary."""
    base = Path(tempfile.mkdtemp(prefix="vet-bench-"))
    try:
        package = base / "package"
        package.mkdir()
        (package / "package.blood").write_text('Package { name: "bench" }\n')
        env = files_blood.settings(base / "cache")
        for name in names:
            shutil.copy(ROOT / "bench" / f"{name}.blood", package)
        for name in names:
            command([BLOOD, "build", "--release", f"bench.{name}.main", "-o", OUT / f"{name}-blood"], package, env)
    finally:
        shutil.rmtree(base, ignore_errors=True)


def build(vet_compiler, name):
    vet, rust, wrap = OUT / f"{name}-vet", OUT / f"{name}-rust", OUT / f"{name}-rust-wrap"
    command([vet_compiler, "build", f"bench/{name}.vet", "-o", vet])
    command(["rustc", *RUST_FLAGS, "-C", "overflow-checks=on", "-o", rust, f"bench/{name}.rs"])
    command(["rustc", *RUST_FLAGS, "-o", wrap, f"bench/{name}.rs"])
    return [vet, rust, wrap] + ([OUT / f"{name}-blood"] if BLOOD else [])


def run(program):
    """Wall time and user time in seconds, millions of cycles, and MB of peak memory, of one run."""
    before, start = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime, time.perf_counter()
    done = subprocess.run(["/usr/bin/time", "-l", program], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    wall = time.perf_counter() - start
    user = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime - before
    number = lambda what: [int(line.split()[0]) for line in done.stderr.splitlines() if line.endswith(what)]
    cycles, memory = number("cycles elapsed"), number("peak memory footprint")
    if done.returncode != 0 or not cycles or not memory:
        sys.exit(f"failed: {program}\n{done.stderr}")
    return wall, user, cycles[0] / 1e6, memory[0] / 1e6


def measure(programs):
    """The wall times, user times, cycles and peak memory, each as one list for each language."""
    found = [[[] for _ in programs] for _ in range(4)]
    for i in range(RUNS):
        first = i % len(programs)
        for side in [*range(first, len(programs)), *range(first)]:
            for lists, value in zip(found, run(programs[side])):
                lists[side].append(value)
    return found


HEADING = (
    f"{'':20}{'median wall':>16}{'median user':>16}{'lowest cycles':>17}{'median cycles':>17}{'':8}{'footprint':>16}\n"
    f"{'program':11}{'language':9}" + f"{'s':>9}{'/R':>7}" * 2 + f"{'M':>10}{'/R':>7}" * 2 + f"{'spread':>8}{'MB':>8}{'to':>8}{'load':>7}"
)


def row(name, side, found, load):
    """The numbers of one language, and after each time and cycle count its ratio to Rust."""
    wall, user, cycles, memory = found
    line = f"{name:11}{LANGUAGES[side]:9}"
    for lists, pick, width, digits in ((wall, median, 9, 3), (user, median, 9, 3), (cycles, min, 10, 1), (cycles, median, 10, 1)):
        value = pick(lists[side])
        line += f"{value:{width}.{digits}f}{value / pick(lists[RUST]):7.2f}"
    return line + f"{max(wall[side]) / min(wall[side]):8.2f}{min(memory[side]):8.1f}{max(memory[side]):8.1f}{load:7.1f}"


def main():
    # Not each program has a version in Blood.
    names = sys.argv[1:] or [n for n in TARGETS if not BLOOD or (ROOT / "bench" / f"{n}.blood").exists()]
    if any(n not in TARGETS for n in names):
        sys.exit(f"usage: run.py [NAME...], with names from: {' '.join(TARGETS)}")
    if sys.platform != "darwin":
        sys.exit("run.py needs macOS, because only its `/usr/bin/time -l` counts cycles")
    begin = time.perf_counter()
    OUT.mkdir(parents=True, exist_ok=True)
    vet_compiler = compiler()
    if BLOOD:
        build_blood(names)
    programs = {n: build(vet_compiler, n) for n in names}

    print(HEADING)
    over = []
    for name, versions in programs.items():
        outputs = [command([p]) for p in versions]
        for language, output in zip(LANGUAGES, outputs):
            if output != outputs[RUST]:
                sys.exit(f"{name}: the outputs differ\n{language}:\n{output}Rust:\n{outputs[RUST]}")
        for attempt in range(3):
            load = os.getloadavg()[0]
            found = measure(versions)
            wall, cycles = found[0], found[2]
            noisy = max(max(t) / min(t) for t in wall) > NOISY
            for side in range(len(versions)):
                print(row(name, side, found, load) + ("  noisy" if noisy else ""), flush=True)
            if not noisy:
                break
        if max(median(wall[VET]) / median(wall[RUST]), min(cycles[VET]) / min(cycles[RUST])) > TARGETS[name]:
            over.append(f"{name} (target {TARGETS[name]:.2f})")
    print(f"over the target: {', '.join(over) or 'none'}. Total {time.perf_counter() - begin:.0f} seconds.")


main()
