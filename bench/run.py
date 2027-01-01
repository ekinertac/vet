#!/usr/bin/env python3
# Speed and memory comparison of Vet and Rust, and if wanted of the language Blood: builds the
# programs in this folder, checks that all versions of one print the same, and measures them.
#
# Called by: a person, with `python3 bench/run.py [NAME...]`, for example `fib`. With Blood:
# `BLOOD=PATH python3 bench/run.py [NAME...]`, where PATH is its compiler.
# Depends on: `cargo`, `rustc` and `clang` in PATH, `/usr/bin/time` of macOS, which counts
# cycles, and only the standard library. RESULTS.md holds the numbers of the runs that count.
#
# How it measures:
# - Each program runs once to warm up, and this run also gives the output to compare.
# - Then all programs run RUNS times. The one that starts changes each time, so a
#   slow moment of the machine does not always hit the same one.
# - A ratio is Vet or Blood divided by Rust: below 1.00 Rust is slower. The first table has four:
#   of the median wall time and user time, and of the lowest and median cycles. The target must
#   hold for the wall time and the lowest cycles of Vet. The lowest cycles are the most stable
#   number on a computer that also does other work, and the wall time is what a person waits for.
#   It has about one millisecond for the start of `time` in it, for each language. The user time
#   leaves out the work of the system, such as giving memory, which is the same for each language.
# - `spread` is the longest wall time divided by the shortest. A program with a large spread is
#   measured again, at most twice, and the last measurement counts. Each measurement
#   is printed, so a bad one is not hidden.
# - `load` is how many programs wanted a processor in the last minute, before the programs ran.
# - The second table has the peak memory: the largest part of the program that was in memory at
#   one time, as the median of the same runs. It includes the code of the system libraries.
# - Each language has its normal optimized build with overflow checks and index checks, for the
#   same processor, the Apple M1, which is the default of all three. Blood uses Clang with -O3.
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

# The highest ratio for each program. The programs with lists, texts and maps have more room,
# because each language has its own code for them.
TARGETS = {"fib": 1.10, "sieve": 1.10, "nbody": 1.10, "mandelbrot": 1.10, "sort": 1.25, "words": 1.25, "lexer": 1.25, "mapwords": 1.25, "mapnumbers": 1.25}
RUNS = 10
NOISY = 1.15
RUST_FLAGS = ["-C", "opt-level=3", "-C", "overflow-checks=on"]
BLOOD = os.environ.get("BLOOD")
LANGUAGES = ["Vet", "Rust"] + (["Blood"] if BLOOD else [])
RUST = LANGUAGES.index("Rust")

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
        # All that it writes goes to this folder, and it uses no network.
        env = {"BLOOD_CACHE_DIR": str(base / "cache"), "TMPDIR": str(base),"BLOOD_CALLS": "off", "BLOOD_TOOLCHAIN": "local", "BLOOD_OFFLINE": "1"}
        for name in names:
            shutil.copy(ROOT / "bench" / f"{name}.blood", package)
        for name in names:
            command([BLOOD, "build", "--release", f"bench.{name}.main", "-o", OUT / f"{name}-blood"], package, env)
    finally:
        shutil.rmtree(base, ignore_errors=True)


def build(vet_compiler, name):
    vet, rust = OUT / f"{name}-vet", OUT / f"{name}-rust"
    command([vet_compiler, "build", f"bench/{name}.vet", "-o", vet])
    command(["rustc", *RUST_FLAGS, "-o", rust, f"bench/{name}.rs"])
    return [vet, rust] + ([OUT / f"{name}-blood"] if BLOOD else [])


def run(program):
    """Wall time and user time in seconds, millions of cycles, and MB of peak memory, of one run."""
    before, start = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime, time.perf_counter()
    done = subprocess.run(["/usr/bin/time", "-l", program], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    wall = time.perf_counter() - start
    user = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime - before
    number = lambda what: [int(line.split()[0]) for line in done.stderr.splitlines() if line.endswith(what)]
    cycles, memory = number("cycles elapsed"), number("maximum resident set size")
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


def columns(values, digits):
    """The number of each language, and the ratio of each other one to Rust."""
    others = [v / values[RUST] for i, v in enumerate(values) if i != RUST]
    return "".join(f"{v:9.{digits}f}" for v in values) + "".join(f"{r:7.2f}" for r in others)


def heading(titles, first=""):
    """Two lines: the titles, and below each one the languages and the ratios."""
    names = "".join(f"{n:>9}" for n in LANGUAGES) + ("".join(f"{n + '/R':>7}" for n in ("V", "B")) if BLOOD else f"{'ratio':>7}")
    return f"{'':10}" + "".join(f"{t:^{len(names)}}" for t in titles), f"{first:10}" + names * len(titles)


def main():
    names = sys.argv[1:] or list(TARGETS)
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

    titles, line = heading(["median wall, s", "median user, s", "lowest cycles, M", "median cycles, M"], "program")
    print(f"{titles}{'spread':^{7 * len(LANGUAGES)}}")
    print(line + "".join(f"{n:>7}" for n in LANGUAGES) + f"{'load':>7}")
    over, memories = [], {}
    for name, versions in programs.items():
        outputs = [command([p]) for p in versions]
        for language, output in zip(LANGUAGES, outputs):
            if output != outputs[RUST]:
                sys.exit(f"{name}: the outputs differ\n{language}:\n{output}Rust:\n{outputs[RUST]}")
        for attempt in range(3):
            load = os.getloadavg()[0]
            wall, user, cycles, memory = measure(versions)
            w, lowest = [median(t) for t in wall], [min(c) for c in cycles]
            spread = [max(t) / min(t) for t in wall]
            noisy = max(spread) > NOISY
            print(
                f"{name:10}{columns(w, 3)}{columns([median(u) for u in user], 3)}"
                f"{columns(lowest, 1)}{columns([median(c) for c in cycles], 1)}"
                f"{''.join(f'{s:7.2f}' for s in spread)}{load:7.1f}{'  noisy' if noisy else ''}",
                flush=True,
            )
            if not noisy:
                break
        memories[name] = [median(m) for m in memory]
        vet = LANGUAGES.index("Vet")
        if max(w[vet] / w[RUST], lowest[vet] / lowest[RUST]) > TARGETS[name]:
            over.append(f"{name} (target {TARGETS[name]:.2f})")
    print()
    print("\n".join(heading(["median peak memory, MB"], "program")))
    for name, memory in memories.items():
        print(f"{name:10}{columns(memory, 1)}")
    print(f"over the target: {', '.join(over) or 'none'}. Total {time.perf_counter() - begin:.0f} seconds.")


main()
