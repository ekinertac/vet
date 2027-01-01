#!/usr/bin/env python3
# Time from a change in the source until the new program has printed its first line, for
# Vet (`vet run`) and for Rust (`cargo run` with its incremental debug build).
#
# With `check` as the first argument it measures a whole `vet check` after the same changes, with
# the remembered results of the check before, and Rust has no part in it.
#
# Called by: a person, with `python3 bench/edit.py [check] [LINES...]`, default 300 1000 10000
# 100000, for `check` without 300.
# Depends on: `cargo` and `clang` in PATH, target/release/vet, and only the standard
# library. RESULTS.md holds the numbers of the runs that count.
#
# The programs: modules of about 180 lines, each with a struct, an enum, an error and 10 to 14
# functions, which work on lists, texts and structs and call each other and the functions of
# earlier modules. The random numbers choose the templates, the extra statements and the
# constants, so two modules are never equal. The same choice gives the Vet and the Rust text.
# In Vet all modules are in one file, as in the first measurements. In Rust each one has its own.
#
# How it measures:
# - Both programs print the same, and this is checked first, for the whole output.
# - Each run makes a new change with a new number, so no cache has seen the result. The
#   first line of the output contains this number, so an old program cannot pass.
# - The clock starts after the file is written, and stops when the first line arrives.
# - Kinds of change: `body` replaces a number in one function. `line` also adds a line, so
#   all later functions move down. `signature` adds a parameter to a function that many
#   modules call. `struct` adds a field to a struct that many modules use. Both add one more in
#   each run: a step back to an older form would be in the cache of Vet. `none` changes nothing.
# - Everything is in one temporary folder, also the cache of Vet and the target folder of
#   Cargo, and it is deleted at the end.
#
# Exit code: 1 if a build fails or an output is wrong, and 0 for each result.

import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent.parent
VET = ROOT / "target/release/vet"
RUNS = 9
KINDS = ["body", "line", "signature", "struct", "none"]
NOUNS = ["Order", "Account", "Route", "Ticket", "Sensor", "Invoice", "Player", "Parcel", "Recipe", "Lesson", "Engine", "Report"]


def fill(text, names):
    """Replaces each `@name` in a template. Braces are too common in both languages."""
    for name in sorted(names, key=len, reverse=True):
        text = text.replace("@" + name, str(names[name]))
    return text


# ---------------------------------------------------------------- templates
#
# Each function is a pair, Vet and Rust. `@N` is the name of the type, `@n` the ending of
# the function names, `@A` to `@D` are random numbers and `@mix` are random statements that
# change `x`, an Int from 0 to 999, and keep it in this range.

TYPES = ("""\
// @N: one of the records of part @k.
struct @N {
  id: Int,
  name: Text,
  count: Int,
  price: Int,
  rate: Float,
  tags: List<Int>,
}

enum @NState {
  Open,
  Waiting { days: Int },
  Closed { reason: Text, code: Int },
}

error @NError {
  Empty,
  TooLarge { count: Int },
}
""", """\
use crate::shared::*;

// @N: one of the records of part @k.
#[derive(Clone, PartialEq, Debug)]
pub struct @N {
    pub id: i64,
    pub name: String,
    pub count: i64,
    pub price: i64,
    pub rate: f64,
    pub tags: Vec<i64>,
}

#[derive(Clone, PartialEq, Debug)]
pub enum @NState {
    Open,
    Waiting { days: i64 },
    Closed { reason: String, code: i64 },
}

#[derive(Clone, PartialEq, Debug)]
pub enum @NError {
    Empty,
    TooLarge { count: i64 },
}
""")

# Used by `run_@n`, so each module has them.
BASE = [("""\
fn make_@n(id: Int, read name: Text) -> @N
{
  var tags = list<Int> [];
  var x = id % @A;
  for i in 0..@B {
    @mix
    push(edit tags, x + i);
  }
  return @N {
    id: id,
    name: copy(name),
    count: x % @C,
    price: @D,
    rate: to_float(x) / 8.0,
    tags: take tags,
  };
}
""", """\
pub fn make_@n(id: i64, name: &str) -> @N {
    let mut tags = Vec::new();
    let mut x = id % @A;
    for i in 0..@B {
        @mix
        tags.push(x + i);
    }
    return @N {
        id: id,
        name: name.to_string(),
        count: x % @C,
        price: @D,
        rate: x as f64 / 8.0,
        tags: tags,
    };
}
"""), ("""\
pub fn score_@n(read item: @N) -> Int
  requires item.count >= 0
  ensures result >= 0
{
  var x = item.count % 1000;
  @mix
  for tag in item.tags {
    if tag % 2 == 0 {
      x = (x + tag) % 1000;
    } else {
      x = (x + @B) % 1000;
    }
  }
  return x;
}
""", """\
pub fn score_@n(item: &@N) -> i64 {
    assert!(item.count >= 0);
    let mut x = item.count % 1000;
    @mix
    for tag in &item.tags {
        if tag % 2 == 0 {
            x = (x + tag) % 1000;
        } else {
            x = (x + @B) % 1000;
        }
    }
    assert!(x >= 0);
    return x;
}
"""), ("""\
fn check_@n(read item: @N, limit: Int) -> Int
  errors @NError
{
  if len(item.tags) == 0 {
    fail @NError.Empty;
  }
  if item.count > limit {
    fail @NError.TooLarge { count: item.count };
  }
  var x = item.count;
  @mix
  return x;
}
""", """\
pub fn check_@n(item: &@N, limit: i64) -> Result<i64, @NError> {
    if item.tags.len() == 0 {
        return Err(@NError::Empty);
    }
    if item.count > limit {
        return Err(@NError::TooLarge { count: item.count });
    }
    let mut x = item.count;
    @mix
    return Ok(x);
}
"""), ("""\
// A change of a body in the measurement replaces the number in `step`.
fn step_@n(x: Int) -> Int {
  let step = @A;
  return (x + step) % 1000;
}
""", """\
// A change of a body in the measurement replaces the number in `step`.
pub fn step_@n(x: i64) -> i64 {
    let step = @A;
    return (x + step) % 1000;
}
""")]

# Each module gets three to five of these. The last part of each is a line for `run_@n`, which
# has `items`, a list of records, and adds the result to `sum`.
MORE = [("""\
fn describe_@n(read item: @N) -> Text {
  var out = copy(item.name);
  append(edit out, " #");
  append(edit out, to_text(item.id));
  if item.count > @A {
    append(edit out, " many");
  } else {
    append(edit out, " few");
  }
  for tag in item.tags {
    append(edit out, ",");
    append(edit out, to_text(tag));
  }
  return out;
}
""", """\
pub fn describe_@n(item: &@N) -> String {
    let mut out = item.name.clone();
    out.push_str(" #");
    out.push_str(&item.id.to_string());
    if item.count > @A {
        out.push_str(" many");
    } else {
        out.push_str(" few");
    }
    for tag in &item.tags {
        out.push_str(",");
        out.push_str(&tag.to_string());
    }
    return out;
}
""", "len(describe_@n(items[0]))", "describe_@n(&items[0]).len() as i64"), ("""\
fn checked_@n(read items: List<@N>, limit: Int) -> Int
  errors @NError
{
  var sum = 0;
  for item in items {
    sum = sum + check_@n(item, limit)?;
  }
  return sum;
}

fn safe_@n(read items: List<@N>) -> Int {
  return checked_@n(items, @A) catch {
    @NError.Empty => 0,
    @NError.TooLarge { count } => count + @B,
  };
}
""", """\
pub fn checked_@n(items: &[@N], limit: i64) -> Result<i64, @NError> {
    let mut sum = 0;
    for item in items {
        sum = sum + check_@n(item, limit)?;
    }
    return Ok(sum);
}

pub fn safe_@n(items: &[@N]) -> i64 {
    return match checked_@n(items, @A) {
        Ok(sum) => sum,
        Err(@NError::Empty) => 0,
        Err(@NError::TooLarge { count }) => count + @B,
    };
}
""", "safe_@n(items)", "safe_@n(&items)"), ("""\
fn sorted_@n(read values: List<Int>) -> List<Int> {
  var out = list<Int> [];
  for value in values {
    var at = len(out);
    while at > 0 && value < out[at - 1] {
      at = at - 1;
    }
    insert(edit out, at, value);
  }
  return out;
}

fn middle_@n(read values: List<Int>) -> Int {
  if len(values) == 0 {
    return @A;
  }
  let all = sorted_@n(values);
  return all[len(all) / 2];
}
""", """\
pub fn sorted_@n(values: &[i64]) -> Vec<i64> {
    let mut out = Vec::new();
    for value in values {
        let mut at = out.len();
        while at > 0 && *value < out[at - 1] {
            at = at - 1;
        }
        out.insert(at, *value);
    }
    return out;
}

pub fn middle_@n(values: &[i64]) -> i64 {
    if values.len() == 0 {
        return @A;
    }
    let all = sorted_@n(values);
    return all[all.len() / 2];
}
""", "middle_@n(items[1].tags)", "middle_@n(&items[1].tags)"), ("""\
fn update_@n(edit item: @N, amount: Int) {
  var x = item.count;
  @mix
  item.count = x;
  item.price = item.price + amount;
  if len(item.tags) > @B {
    remove(edit item.tags, 0);
  }
  push(edit item.tags, amount);
}

fn updated_@n(read item: @N) -> Int {
  var next = copy(item);
  update_@n(edit next, @A);
  update_@n(edit next, @C);
  return next.count + next.price + len(next.tags);
}
""", """\
pub fn update_@n(item: &mut @N, amount: i64) {
    let mut x = item.count;
    @mix
    item.count = x;
    item.price = item.price + amount;
    if item.tags.len() > @B {
        item.tags.remove(0);
    }
    item.tags.push(amount);
}

pub fn updated_@n(item: &@N) -> i64 {
    let mut next = item.clone();
    update_@n(&mut next, @A);
    update_@n(&mut next, @C);
    return next.count + next.price + next.tags.len() as i64;
}
""", "updated_@n(items[0])", "updated_@n(&items[0])"), ("""\
fn moved_@n(point: Point, steps: Int) -> Point {
  var out = point;
  for i in 0..steps {
    if i % 2 == 0 {
      out.x = out.x + @A;
    } else {
      out.y = out.y - @B;
    }
  }
  return out;
}

fn far_@n(steps: Int) -> Int {
  let end = moved_@n(origin(), steps);
  return distance(end, origin()@extra);
}
""", """\
pub fn moved_@n(point: Point, steps: i64) -> Point {
    let mut out = point;
    for i in 0..steps {
        if i % 2 == 0 {
            out.x = out.x + @A;
        } else {
            out.y = out.y - @B;
        }
    }
    return out;
}

pub fn far_@n(steps: i64) -> i64 {
    let end = moved_@n(origin(), steps);
    return distance(end, origin()@extra);
}
""", "far_@n(@B)", "far_@n(@B)")]

RUN = ("""\
pub fn run_@n(seed: Int) -> Int
  requires seed >= 0
{
  var items = list<@N> [];
  for i in 0..3 {
    push(edit items, make_@n(seed + i, "item @A"));
  }
  var sum = step_@n(seed);
@calls  return sum;
}
""", """\
pub fn run_@n(seed: i64) -> i64 {
    assert!(seed >= 0);
    let mut items = Vec::new();
    for i in 0..3 {
        items.push(make_@n(seed + i, "item @A"));
    }
    let mut sum = step_@n(seed);
@calls    return sum;
}
""")

# What many modules use, for the changes of a signature and of a struct.
SHARED = ("""\
struct Point {
  x: Int,
  y: Int,@field
}

fn origin() -> Point {
  return Point { x: 0, y: 0@value };
}

fn distance(a: Point, b: Point@param) -> Int {
  var x = a.x - b.x;
  var y = a.y - b.y;
  if x < 0 {
    x = -x;
  }
  if y < 0 {
    y = -y;
  }
  return x + y@use;
}
""", """\
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Point {
    pub x: i64,
    pub y: i64,@field
}

pub fn origin() -> Point {
    return Point { x: 0, y: 0@value };
}

pub fn distance(a: Point, b: Point@param) -> i64 {
    let mut x = a.x - b.x;
    let mut y = a.y - b.y;
    if x < 0 {
        x = -x;
    }
    if y < 0 {
        y = -y;
    }
    return x + y@use;
}
""")

MIX = [
    "x = (x + @E) % 1000;",
    "x = (x * @E) % 1000;",
    "if x > @E {\n  x = x - @E;\n}",
    "if x % 3 == 0 {\n  x = x / 2 + 1;\n} else {\n  x = (x + @E) % 1000;\n}",
    "for k in 0..@S {\n  x = (x * 3 + k) % 1000;\n}",
    "let part@S = x / 10;\nx = (x + part@S * @E) % 1000;",
    "while x > @E {\n  x = x / 2;\n}",
]


# ---------------------------------------------------------------- the program

class Change:
    """The state of the source that the kinds of change alter."""

    def __init__(self):
        self.step = 1
        self.lines = 0
        self.params = 0
        self.fields = 0


def mixed(rng, template):
    """The template for all its languages with its `@mix` filled, with the same statements."""
    out = list(template)
    while "@mix" in out[0]:
        chosen = [fill(m, {"E": rng.randint(2, 97), "S": i + 2}) for i, m in enumerate(rng.sample(MIX, rng.randint(1, 3)))]
        for side in range(len(out)):
            before = out[side].split("@mix")[0]
            space = before[before.rfind("\n") + 1:]
            lines = "\n".join(chosen).split("\n")
            if side >= 1:
                lines = [line.replace("  ", "    ") for line in lines]
            if side == 2:
                # `files.py` gives a third language. It needs no semicolons, and the numbers of a
                # range are unsigned there if nothing says another type.
                lines = [line.removesuffix(";") for line in lines]
                lines = [line.replace(" {", "i64 {") if line.startswith("for ") else line for line in lines]
            out[side] = out[side].replace("@mix", ("\n" + space).join(lines), 1)
    return out


class Program:
    """The same program in both languages. `write` makes the files again after a change."""

    def __init__(self, lines, folder):
        self.vet_file = folder / "vet" / "main.vet"
        self.rust = folder / "rust"
        self.change = Change()
        rng = random.Random(lines)
        self.vet, self.files, self.names = [], [], []
        count = 0
        while count < lines - 60:
            count += self.module(rng, len(self.names))
        # In the middle, so that a new line moves half of the program.
        self.changed = len(self.names) // 2
        calls = [f"run_{n}" for n in self.names]
        first = calls.pop(self.changed)
        # The first line must show the change at once, also in a large program.
        self.main = (
            "pub fn main()\n  effects Console\n{\n" + f"  print({first}(0));\n" + "".join(f"  print({c}({i}));\n" for i, c in enumerate(calls)) + "}\n",
            f"fn main() {{\n    println!(\"{{}}\", m{self.changed}::{first}(0));\n" + "".join(f"    println!(\"{{}}\", m{i + (i >= self.changed)}::{c}({i}));\n" for i, c in enumerate(calls)) + "}\n",
        )
        self.vet_file.parent.mkdir(parents=True)
        (self.rust / "src").mkdir(parents=True)
        (self.rust / "Cargo.toml").write_text('[package]\nname = "edit"\nversion = "0.1.0"\nedition = "2021"\n')
        self.write("vet")
        self.write("rust")

    def module(self, rng, k):
        noun = rng.choice(NOUNS)
        names = {"N": f"{noun}{k}", "n": f"{noun.lower()}{k}", "k": k}
        texts = [[fill(t, names)] for t in TYPES]
        calls = ["", ""]
        for template in BASE + rng.sample(MORE, rng.randint(3, 5)):
            numbers = {name: rng.randint(low, high) for name, low, high in (("A", 11, 99), ("B", 2, 9), ("C", 10, 200), ("D", 100, 999))}
            both = mixed(rng, template[:2])
            for side in (0, 1):
                texts[side].append(fill(both[side], {**names, **numbers, "extra": "@extra"}))
                if len(template) == 4:
                    calls[side] += ("  " if side == 0 else "    ") + f"sum = sum + {fill(template[2 + side], {**names, **numbers})};\n"
        for earlier in rng.sample(range(k), min(k, 3)):
            n = self.names[earlier]
            calls[0] += f"  sum = sum + step_{n}(sum % 500);\n"
            calls[1] += f"    sum = sum + crate::m{earlier}::step_{n}(sum % 500);\n"
        number = rng.randint(1, 99)
        for side in (0, 1):
            texts[side].append(fill(RUN[side], {**names, "A": number, "calls": calls[side]}))
        self.names.append(names["n"])
        self.vet.append("\n".join(texts[0]))
        self.files.append("\n".join(texts[1]))
        return self.vet[-1].count("\n") + 1

    def write(self, side):
        """Writes the source of one language with the present change."""
        change = self.change
        every = lambda count, vet, rust=None: "".join((vet if side == "vet" else rust or vet).replace("#", str(i)) for i in range(count))
        shared = {
            "field": every(change.fields, "\n  z#: Int,", "\n    pub z#: i64,"),
            "value": every(change.fields, ", z#: 0"),
            "param": every(change.params, ", more#: Int", ", more#: i64"),
            "use": every(change.params, " + more#"),
        }
        extra = every(change.params, ", 0")

        def changed(text, name):
            """The module with another number in `step_NAME`, and more lines in it."""
            head, tail = text.split(f"fn step_{name}(", 1)
            before, rest = tail.split("let step = ", 1)
            more = "".join("// one more line\n" for _ in range(change.lines))
            return f"{head}fn step_{name}({before}{more}let step = {change.step};{rest.split(';', 1)[1]}"

        parts = list(self.vet if side == "vet" else self.files)
        parts[self.changed] = changed(parts[self.changed], self.names[self.changed])
        parts = [part.replace("@extra", extra) for part in parts]
        if side == "vet":
            self.vet_file.write_text("\n".join([fill(SHARED[0], shared), *parts, self.main[0]]))
            return
        mods = "".join(f"mod m{i};\n" for i in range(len(parts)))
        put(self.rust / "src/main.rs", f"#![allow(dead_code, unused_imports)]\nmod shared;\n{mods}\n{self.main[1]}")
        put(self.rust / "src/shared.rs", fill(SHARED[1], shared))
        for i, text in enumerate(parts):
            put(self.rust / f"src/m{i}.rs", text)


def put(path, text):
    """Cargo looks at the time of a file, so an equal one must not be written again."""
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


# ---------------------------------------------------------------- measurement

def first_line(command, folder, env):
    """Seconds until the first line of the output, that line, and the whole output."""
    start = time.perf_counter()
    child = subprocess.Popen(command, cwd=folder, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    line = child.stdout.readline()
    seconds = time.perf_counter() - start
    rest = child.stdout.read()
    errors = child.stderr.read()
    if child.wait() != 0:
        sys.exit(f"failed: {' '.join(map(str, command))}\n{errors.decode()[:3000]}")
    return seconds, line, line + rest


def measure(program, kind, commands, env):
    """The times of one kind of change, a list for each language, in turns."""
    times = {side: [] for side in commands}
    change = program.change
    for run in range(RUNS + 1):
        if kind != "none":
            change.step = change.step % 900 + 1
        if kind == "line":
            change.lines = (change.lines + 1) % 5
        if kind == "signature":
            change.params += 1
        if kind == "struct":
            change.fields += 1
        lines = {}
        for side in sorted(commands, reverse=run % 2 == 0):
            command, folder = commands[side]
            program.write(side)
            seconds, lines[side], _ = first_line(command, folder, env)
            # The first round only warms up.
            if run > 0:
                times[side].append(seconds)
        if len(set(lines.values())) != 1:
            sys.exit(f"{kind}: the first lines differ: {lines}")
    return times


def check(sizes):
    """The time of a whole `vet check`, from its start to its end."""
    print(f"load {' '.join(f'{n:.1f}' for n in os.getloadavg())}, milliseconds")
    print(f"{'lines':>7} {'change':10}{'runs':>5}{'best':>7}{'median':>8}")
    base = Path(tempfile.mkdtemp(prefix="vet-edit-"))
    try:
        for size in sizes:
            folder = base / str(size)
            program, cache = Program(size, folder), folder / "cache"
            count, change = program.vet_file.read_text().count("\n"), program.change

            def run(env):
                start = time.perf_counter()
                done = subprocess.run([VET, "check", "main.vet"], cwd=program.vet_file.parent, env={**os.environ, "VET_CACHE": env}, capture_output=True)
                return (time.perf_counter() - start) * 1000, done

            # In turns, because the two differ by less than the computer does in a minute.
            whole = {"no store": [], "first": []}
            for _ in range(3):
                shutil.rmtree(cache, ignore_errors=True)
                without, with_store = run(""), run(str(cache))
                whole["no store"].append(without[0])
                whole["first"].append(with_store[0])
            for kind, times in whole.items():
                print(f"{count:7} {kind:10}{len(times):5}{min(times):7.0f}{median(times):8.0f}", flush=True)
            for kind in KINDS:
                times = []
                # These two run most functions again, which takes seconds in a large program.
                for _ in range(4 if kind in ("signature", "struct") else 11):
                    change.step += kind != "none"
                    change.lines += kind == "line"
                    change.params += kind == "signature"
                    change.fields += kind == "struct"
                    program.write("vet")
                    seconds, done = run(str(cache))
                    times.append(seconds)
                # The first round only warms up. The last output is compared.
                times = times[1:]
                wanted = run("")[1]
                if (done.returncode, done.stdout, done.stderr) != (wanted.returncode, wanted.stdout, wanted.stderr):
                    sys.exit(f"{kind}: the output with remembered results differs")
                print(f"{count:7} {kind:10}{len(times):5}{min(times):7.0f}{median(times):8.0f}", flush=True)
            shutil.rmtree(folder)
    finally:
        shutil.rmtree(base, ignore_errors=True)
    print(f"load {' '.join(f'{n:.1f}' for n in os.getloadavg())}")


def main():
    if sys.argv[1:2] == ["check"]:
        return check([int(a) for a in sys.argv[2:]] or [1000, 10000, 100000])
    sizes = [int(a) for a in sys.argv[1:]] or [300, 1000, 10000, 100000]
    print(f"load {' '.join(f'{n:.1f}' for n in os.getloadavg())}, {RUNS} runs of each kind")
    print(f"{'lines':>7} {'change':10}{'Vet best':>10}{'median':>9}{'Rust best':>12}{'median':>9}{'ratio':>8}")
    base = Path(tempfile.mkdtemp(prefix="vet-edit-"))
    try:
        for size in sizes:
            folder = base / str(size)
            env = {**os.environ, "VET_CACHE": str(folder / "cache"), "CARGO_TARGET_DIR": str(folder / "target"), "CARGO_INCREMENTAL": "1"}
            program = Program(size, folder)
            commands = {
                "rust": (["cargo", "run", "--quiet", "--offline"], program.rust),
                "vet": ([VET, "run", "main.vet"], program.vet_file.parent),
            }
            first = {side: first_line(command, where, env) for side, (command, where) in commands.items()}
            if first["vet"][2] != first["rust"][2]:
                sys.exit("the outputs differ")
            count = program.vet_file.read_text().count("\n")
            print(f"{count:7} {'first':10}{first['vet'][0] * 1000:8.0f}ms{'':9}{first['rust'][0] * 1000:10.0f}ms", flush=True)
            for kind in KINDS:
                times = measure(program, kind, commands, env)
                v, r = times["vet"], times["rust"]
                print(
                    f"{count:7} {kind:10}{min(v) * 1000:8.0f}ms{median(v) * 1000:7.0f}ms{min(r) * 1000:10.0f}ms{median(r) * 1000:7.0f}ms{median(v) / median(r):8.2f}",
                    flush=True,
                )
            shutil.rmtree(folder)
    finally:
        shutil.rmtree(base, ignore_errors=True)
    print(f"load {' '.join(f'{n:.1f}' for n in os.getloadavg())}")


if __name__ == "__main__":
    main()
