#!/usr/bin/env python3
# Time of `vet check` and `vet run` after a change in a program with many files, and of `cargo check`
# and `cargo run` for the same program in Rust, and of `blood check`, `blood test` and `blood run`
# for it in the language Blood. For `run`, it is the time until the program writes its first line.
#
# Called by: a person, with
#   BLOOD=PATH python3 bench/files.py all [LINES...]   default 10000 100000 1000000
#                                                  one table with all tools, without BLOOD only Vet and Rust
#   python3 bench/files.py check [LINES...]        default 10000 100000 1000000
#   python3 bench/files.py run [LINES...]          default 10000 100000 1000000
#   python3 bench/files.py rust [--run] [LINES...] default 10000 100000
#   BLOOD=PATH python3 bench/files.py blood [check|test|run...] [LINES...]
#                                                  default all three, 10000 100000 1000000, and `test`
#                                                  above TEST_LIMIT lines only if it is named
#   python3 bench/files.py write vet|crate|crates|package|packages LINES FOLDER
# Depends on: `edit.py` (the templates of the functions), `files_blood.py` (the same for Blood),
# target/release/vet, `cargo` for Rust, the compiler of Blood in the variable BLOOD, which needs
# `clang` in PATH, and only the standard library. RESULTS.md holds the numbers of the runs that count.
#
# The program: files of about 500 lines in folders of 50. Each file has two or three records with
# the functions of `edit.py`, and uses 3 to 5 earlier files, mostly of its own folder, and
# `shared`. Each `run_..` calls functions of these files. A file `area` in each folder calls
# the `run_..` of its folder in groups of 8, and `main` calls all groups. So most files are far from
# most others, and a few are used everywhere, as in a program that people write.
#
# Rust gets the same text in two forms: `crate` is one crate with a module for each file, and
# `crates` has one crate for each folder, because Cargo works on whole crates. Blood gets it as one
# `package` and as `packages`, for the same reason. Its tests are in extra files.
#
# How it measures:
# - Kinds of change: `body` replaces a number in one function that 10 others reach. `signature`
#   adds a parameter to a function that 20 others call, in about 20 files. `line` adds a line
#   above a function. `mistake` puts a number of the wrong type into the same function as `body`.
#   `none` changes nothing. Each run has a new number, so no result fits.
# - Only the files that change are written, because the tools look at the times of files.
# - The first runs, and after the changes all `check` commands, take turns, and the one that starts
#   changes each time. So they have about the same load. After the changes, each `run` and each
#   `test` is measured alone, and `measure` says why.
# - `first` is a run with an empty cache: 5 times for a small program, 3 times above 50,000 lines and
#   once above 500,000. Each tool has its own cache, also `cargo check` and `cargo run`.
# - The first round of each kind only warms up, except when one alone takes longer than `ENOUGH`.
# - Outside of the measured time, each result is checked in the same way for all languages: a
#   mistake must fail and all else must pass. After each kind, the output of each `check` is
#   compared with that of a check with an empty cache, and each program with the one in Vet.
# - Everything is in one temporary folder that is deleted at the end.
#
# Exit code: 1 if a program does not work or an output is wrong, and 0 for each result.

import os
import pty
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from statistics import median

import files_blood
from edit import BASE, MORE, NOUNS, RUN, SHARED, TYPES, VET, fill, mixed

RUNS = 10
# Milliseconds after which a kind gets no more runs. A slow one needs no 10 runs to be seen.
ENOUGH = 20_000
FILES_IN_FOLDER = 50
LINES_IN_FILE = 500
GROUP = 8
CALLERS_OF_SCALE = 20
KINDS = ["body", "line", "signature", "mistake", "none"]
# The texts of a module are for Vet, Rust and Blood, in this order, with these forms of a statement.
SIDES = (0, 1, 2)
INDENT = ("  ", "    ", "    ")
END = (";", ";", "")
FORMS = ("vet", "crate", "crates", "package", "packages")
BLOOD_WORDS = ["check", "test", "run"]
TEST_LIMIT = 200_000


def for_other_files(text):
    """The templates of `edit.py` are for one file. Here others need these names."""
    for word in ("struct @N {", "enum @NState", "error @NError", "fn step_@n"):
        text = text.replace(word, "pub " + word)
    for name in ("origin()", "distance(", "Point"):
        text = text.replace(name, "shared." + name)
    # Functions with a list or a text also get the arguments of examples.
    return text.replace("fn middle_@n(read values: List<Int>) -> Int {", "fn middle_@n(read values: List<Int>) -> Int\n  example middle_@n(list []) == @A\n{")


# `vet check` finds an overflow in nearly each function of `edit.py`. A program that people work on
# has few reports, so these calculations get limits, in both languages.
LIMITS = [
    ("(x + step) % 1000", "(x % 1000 + step) % 1000"),
    ("(x + tag) % 1000", "(x + tag % 1000 + 1000) % 1000"),
    ("= item.count;", "= item.count % 1000;"),
    ("item.price + amount", "item.price % 1000 + amount % 1000"),
    ("=> count + @B", "=> count % 1000 + @B"),
    ("in 0..steps", "in 0..steps % 50"),
    ("seed >= 0", "seed >= 0 && seed < 1000000"),
    ("a.x - b.x", "a.x % 1000 - b.x % 1000"),
    ("a.y - b.y", "a.y % 1000 - b.y % 1000"),
    ("out = point;", "out = Point { x: point.x % 1000, y: point.y % 1000 };"),
]


def with_limits(pair):
    out = []
    for text in pair:
        for old, new in LIMITS:
            text = text.replace(old, new)
        out.append(text)
    return out


class Module:
    """One record with its functions. In each text, the number that changes is in `<<` and `>>`."""

    def __init__(self, number, file, name):
        self.number, self.file, self.name = number, file, name
        self.texts = ["", "", ""]
        self.tests = ""
        self.calls = []


class Program:
    """The same program in each language. `write` puts one of them into a folder."""

    def __init__(self, lines):
        rng = random.Random(lines)
        count = max(4, round(lines / LINES_IN_FILE) - 1)
        self.folders = [range(first, min(first + FILES_IN_FOLDER, count)) for first in range(0, count, FILES_IN_FOLDER)]
        self.uses, self.files, self.modules = [], [], []
        for file in range(count):
            self.uses.append(self.chosen_uses(rng, file))
            self.files.append([])
            size = 0
            while size < LINES_IN_FILE - 90:
                module = self.module(rng, file)
                self.modules.append(module)
                self.files[file].append(module)
                size += module.texts[0].count("\n")
        self.groups = []
        for folder in self.folders:
            runs = [m for file in folder for m in self.files[file]]
            self.groups.append([runs[i:i + GROUP] for i in range(0, len(runs), GROUP)])
        self.callers_of_scale = rng.sample(self.modules, min(CALLERS_OF_SCALE, len(self.modules)))
        self.changed = min(self.modules, key=lambda m: (abs(self.users(m) - 10), m.number))
        self.step, self.lines, self.params, self.is_wrong = 1, 0, 0, False

    def chosen_uses(self, rng, file):
        near = range(file - file % FILES_IN_FOLDER, file)
        far = range(0, file - file % FILES_IN_FOLDER)
        chosen = set()
        for _ in range(rng.randint(3, 5)):
            place = far if far and (not near or rng.random() < 0.3) else near
            if place:
                chosen.add(rng.choice(place))
        return sorted(chosen)

    def module(self, rng, file):
        number = len(self.modules)
        noun = rng.choice(NOUNS)
        module = Module(number, file, f"{noun.lower()}{number}")
        names = {"N": f"{noun}{number}", "n": module.name, "k": number}
        # Rust needs this line one time for each file, and `rust_texts` writes it.
        texts = [
            [fill(for_other_files(TYPES[0]), names)],
            [fill(TYPES[1].replace("use crate::shared::*;\n\n", ""), names)],
            [fill(files_blood.TYPES, names)],
        ]
        tests = [fill(files_blood.TESTS, names)]
        calls = ["", "", ""]
        for template in BASE + rng.sample(MORE, rng.randint(3, 5)):
            numbers = {name: rng.randint(low, high) for name, low, high in (("A", 11, 99), ("B", 2, 9), ("C", 10, 200), ("D", 100, 999))}
            if len(template) == 4:
                place = MORE.index(template)
                third, third_call = files_blood.MORE[place]
                tests.append(fill(files_blood.MORE_TESTS[place], {**names, **numbers}))
            else:
                third, third_call = files_blood.BASE[BASE.index(template)], None
            all_three = mixed(rng, [*with_limits(template[:2]), third])
            all_three[0] = for_other_files(all_three[0])
            for side in SIDES:
                text = all_three[side]
                if template is BASE[3]:
                    text = text.replace("let step = @A", "let step = <<@A>>")
                texts[side].append(fill(text, {**names, **numbers, "extra": ""}))
                if third_call:
                    call = [*template[2:], third_call][side]
                    calls[side] += f"{INDENT[side]}sum = sum + {fill(call, {**names, **numbers})}{END[side]}\n"
        places = [m for f in self.uses[file] for m in self.files[f]] + self.files[file]
        for other in rng.sample(places, min(len(places), 3)):
            module.calls.append(other)
            prefix = "" if other.file == file else f"m{other.file:04}"
            calls[0] += f"  sum = sum + {prefix}{'.' if prefix else ''}step_{other.name}(sum % 500);\n"
            calls[1] += f"    sum = sum + {self.rust_path(other.file) if prefix else ''}step_{other.name}(sum % 500);\n"
            calls[2] += f"    sum = sum + {self.blood_path(other.file) if prefix else ''}step_{other.name}(sum % 500)\n"
        number_of_item = rng.randint(1, 99)
        for side, run in enumerate([*with_limits(RUN), files_blood.RUN]):
            texts[side].append(fill(run, {**names, "A": number_of_item, "calls": calls[side] + "@SCALE"}))
            module.texts[side] = "\n".join(texts[side])
        module.tests = "\n".join(tests)
        return module

    def users(self, changed):
        """How many functions reach `step_..` of this module, with `main`."""
        runs = {m.number for m in self.modules if m is changed or changed in m.calls}
        groups = sum(any(m.number in runs for m in group) for groups in self.groups for group in groups)
        return len(runs) + groups + 1

    @staticmethod
    def rust_path(file):
        # `@OUT` is `crate::` in one crate, and nothing with one crate for each folder.
        return f"@OUTp{file // FILES_IN_FOLDER:02}::m{file:04}::"

    @staticmethod
    def blood_path(file):
        # Blood has no imports. A name from another file always has its namespace.
        return f"p{file // FILES_IN_FOLDER:02}.m{file:04}."

    # ------------------------------------------------------------ texts

    def body(self, file, side):
        """The modules of one file with the present changes."""
        out = []
        for m in self.files[file]:
            text = m.texts[side]
            scale = ""
            if m in self.callers_of_scale:
                name = ("scale.scale", "@OUTshared::scale::scale", "shared.scale")[side]
                scale = f"{INDENT[side]}sum = {name}(sum{', 0' * self.params}){END[side]}\n"
            before, rest = text.split("<<", 1)
            number, rest = rest.split(">>", 1)
            if m is self.changed:
                # A number of the wrong type in each language.
                number = f"{self.step}.5" if self.is_wrong else str(self.step)
                word = "pub fn score_"
                before = before.replace(word, "// one more line\n" * self.lines + word)
            out.append(before + number + rest.replace("@SCALE", scale))
        return "\n".join(out)

    def scale(self, side):
        ty = "Int" if side == 0 else "i64"
        params = "".join(f", more{i}: {ty}" for i in range(self.params))
        # The parameters hold any number, so the sum must not be able to overflow.
        more = "".join(f" + more{i} % 10" for i in range(self.params))
        result = f"    x % 1000{more}" if side == 2 else f"  return x % 1000{more};"
        return f"pub fn scale(x: {ty}{params}) -> {ty} {{\n{result}\n}}\n"

    def vet_texts(self):
        shared = fill(with_limits(SHARED)[0], {"field": "", "value": "", "param": "", "use": ""})
        for word in ("struct Point", "fn origin", "fn distance"):
            shared = shared.replace(word, "pub " + word)
        yield "shared.vet", shared
        yield "scale.vet", self.scale(0)
        for file in range(len(self.files)):
            text = self.body(file, 0)
            here = f"p{file // FILES_IN_FOLDER:02}"
            uses = [f"use {'' if f'p{u // FILES_IN_FOLDER:02}' == here else f'../p{u // FILES_IN_FOLDER:02}/'}m{u:04};" for u in self.uses[file] if f"m{u:04}." in text]
            uses += [f"use ../{name};" for name in ("shared", "scale") if f"{name}." in text]
            yield f"{here}/m{file:04}.vet", "\n".join(uses) + "\n\n" + text
        main = []
        for k, groups in enumerate(self.groups):
            uses = "".join(f"use m{file:04};\n" for file in self.folders[k])
            texts = []
            for i, group in enumerate(groups):
                calls = "".join(f"  sum = sum + m{m.file:04}.run_{m.name}(seed % 100 + {j});\n" for j, m in enumerate(group))
                texts.append(f"pub fn group_{i}(seed: Int) -> Int\n  requires seed >= 0 && seed < 1000000\n{{\n  var sum = 0;\n{calls}  return sum;\n}}\n")
                main.append(f"  print(area{k:02}.group_{i}({i}));\n")
            yield f"p{k:02}/area{k:02}.vet", uses + "\n" + "\n".join(texts)
        uses = "".join(f"use p{k:02}/area{k:02};\n" for k in range(len(self.groups)))
        yield "main.vet", uses + "\nfn main()\n  effects Console\n{\n" + "".join(main) + "}\n"

    def rust_texts(self, form):
        head = "#![allow(dead_code, unused_imports)]\n"
        out = "crate::" if form == "crate" else ""
        root = "src/{}" if form == "crate" else "{}"
        lib = lambda name: f"src/{name}/mod.rs" if form == "crate" else f"{name}/src/lib.rs"
        inside = lambda name, file: f"src/{name}/{file}.rs" if form == "crate" else f"{name}/src/{file}.rs"
        top = "" if form == "crate" else head
        shared = fill(with_limits(SHARED)[1], {"field": "", "value": "", "param": "", "use": ""})
        yield lib("shared"), top + "pub mod point;\npub mod scale;\n"
        yield inside("shared", "point"), shared
        yield inside("shared", "scale"), self.scale(1)
        own = lambda text, name: text.replace("@OUT" + name + "::", "crate::" + name + "::" if form == "crate" else "crate::").replace("@OUT", out)
        main, needs = [], {}
        for k, groups in enumerate(self.groups):
            name = f"p{k:02}"
            needs[name] = {"shared"}
            files = [f"m{file:04}" for file in self.folders[k]]
            yield lib(name), top + "".join(f"pub mod {file};\n" for file in [*files, "area"])
            for file in self.folders[k]:
                text = self.body(file, 1)
                needs[name] |= {f"p{u // FILES_IN_FOLDER:02}" for u in self.uses[file] if f"@OUTp{u // FILES_IN_FOLDER:02}::m{u:04}::" in text} - {name}
                yield inside(name, f"m{file:04}"), own(f"use @OUTshared::point::*;\n\n{text}", name)
            texts = []
            for i, group in enumerate(groups):
                calls = "".join(f"    sum = sum + @OUT{name}::m{m.file:04}::run_{m.name}(seed % 100 + {j});\n" for j, m in enumerate(group))
                texts.append(f"pub fn group_{i}(seed: i64) -> i64 {{\n    assert!(seed >= 0 && seed < 1000000);\n    let mut sum = 0;\n{calls}    return sum;\n}}\n")
                main.append(f"    println!(\"{{}}\", {out}{name}::area::group_{i}({i}));\n")
            yield inside(name, "area"), own("\n".join(texts), name)
        package = lambda name, crates: f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\n' + "".join(f'{c} = {{ path = "{"../" if name != "files" else ""}{c}" }}\n' for c in crates)
        folders = ["shared", *needs]
        text = head + ("".join(f"mod {f};\n" for f in folders) if form == "crate" else "") + "\nfn main() {\n" + "".join(main) + "}\n"
        yield "src/main.rs", text
        if form == "crate":
            yield "Cargo.toml", package("files", [])
            return
        yield "Cargo.toml", package("files", folders) + "\n[workspace]\nmembers = [" + ", ".join(f'"{f}"' for f in folders) + "]\n"
        yield "shared/Cargo.toml", package("shared", [])
        for name, crates in needs.items():
            yield f"{name}/Cargo.toml", package(name, sorted(crates))

    def blood_texts(self, form):
        """`package` is one package with a folder for each group of files, and `packages` has one
        package for each folder in a workspace. The code is the same in both."""
        one = form == "package"
        yield "shared/point.blood", "namespace shared\n\n" + files_blood.SHARED
        yield "shared/scale.blood", "namespace shared\n\n" + self.scale(2)
        yield "shared/point_tests.blood", "namespace shared\n\n" + files_blood.POINT_TESTS
        yield "shared/scale_tests.blood", "namespace shared\n\n" + files_blood.scale_test(self.params)
        main, needs = [], {}
        for k, groups in enumerate(self.groups):
            here = f"p{k:02}"
            needs[here] = {"shared"}
            for file in self.folders[k]:
                text = self.body(file, 2)
                needs[here] |= {f"p{u // FILES_IN_FOLDER:02}" for u in self.uses[file] if self.blood_path(u) in text} - {here}
                yield f"{here}/m{file:04}.blood", f"namespace {here}.m{file:04}\n\n" + text
                yield f"{here}/m{file:04}_tests.blood", f"namespace {here}.m{file:04}\n\n" + "\n".join(m.tests for m in self.files[file])
            texts = []
            for i, group in enumerate(groups):
                calls = "".join(f"    sum = sum + {self.blood_path(m.file)}run_{m.name}(seed % 100 + {j})\n" for j, m in enumerate(group))
                texts.append(f"pub fn group_{i}(seed: i64) -> i64\n    requires seed >= 0 && seed < 1000000\n{{\n    let sum: i64 = 0\n{calls}    sum\n}}\n")
                main.append(f'        std.sys.Stdio.write_out("${{{here}.area.group_{i}({i})}}\\n")?\n')
            yield f"{here}/area.blood", f"namespace {here}.area\n\n" + "\n".join(texts)
            yield f"{here}/area_tests.blood", f"namespace {here}.area\n\n" + files_blood.group_tests(len(groups))
        yield ("" if one else "files/") + "main.blood", "namespace files\n\npub fn main() fails { std.sys.IoError } {\n    provide { std.sys.Host } {\n" + "".join(main) + "    }\n}\n"
        package = lambda name, more="", uses=(): f'Package {{\n    name: "{name}"\n{more}' + ("    deps: [" + ", ".join(f'Dep {{ name: "{u}" }}' for u in uses) + "]\n" if uses else "") + "}\n"
        entry = '    entry: "files.main"\n'
        if one:
            yield "package.blood", package("files", entry)
            return
        yield "workspace.blood", 'Workspace { members: ["*"] }\n'
        yield "files/package.blood", package("files", entry, list(needs))
        yield "shared/package.blood", package("shared")
        for name, used in needs.items():
            yield f"{name}/package.blood", package(name, "", sorted(used))

    def texts(self, form):
        if form in ("package", "packages"):
            return self.blood_texts(form)
        return self.vet_texts() if form == "vet" else self.rust_texts(form)

    def write(self, form, folder):
        """Writes the files that differ, and returns the number of files and of lines."""
        files = lines = 0
        for name, text in self.texts(form):
            path = folder / name
            files, lines = files + 1, lines + text.count("\n")
            if not path.exists() or path.read_text() != text:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
        return files, lines

    def alter(self, kind):
        self.step += kind != "none"
        self.lines = (self.lines + 1) % 5 if kind == "line" else self.lines
        self.params += kind == "signature"
        self.is_wrong = kind == "mistake"


# ---------------------------------------------------------------- measurement

def timed(command, folder, env):
    """Milliseconds of the whole command, and its result."""
    start = time.perf_counter()
    done = subprocess.run(command, cwd=folder, env={**os.environ, **env}, capture_output=True)
    return (time.perf_counter() - start) * 1000, done


def until_start(command, folder, env):
    """Milliseconds until the first byte of output, and the result with all output as `stdout`.

    The output goes to a terminal, because a Vet program writes each line at once only there. What
    an error prints goes to the same place, so after a mistake this is the time of the report."""
    main, other = pty.openpty()
    start = time.perf_counter()
    process = subprocess.Popen(command, cwd=folder, env={**os.environ, **env}, stdin=subprocess.DEVNULL, stdout=other, stderr=other)
    os.close(other)
    first, output = None, b""
    while True:
        try:
            part = os.read(main, 1 << 16)
        except OSError:
            break
        if not part:
            break
        first = first or (time.perf_counter() - start) * 1000
        output += part
    os.close(main)
    return first, subprocess.CompletedProcess(command, process.wait(), output, b"")


def load():
    print(f"load {' '.join(f'{n:.1f}' for n in os.getloadavg())}, milliseconds: runs, best, median", flush=True)


class Tool:
    """One command in one form of the program. `settings` makes its environment for a cache folder."""

    def __init__(self, language, word, form, command, settings):
        self.language, self.word, self.form, self.command, self.settings = language, word, form, command, settings
        self.cache = None
        self.times = {}

    def name(self, program):
        several = f", {len(program.folders) + 2} {self.form}"
        return f"{self.language} {self.word}" + {"vet": "", "crate": ", 1 crate", "package": ", 1 package"}.get(self.form, several)

    def run(self, folder, env=None):
        clock = until_start if self.word == "run" else timed
        return clock(self.command, folder, env or self.settings(self.cache))


def all_tools():
    """`blood check` finds mistakes in types and ownership and runs nothing, as `cargo check`. `blood test`
    also runs the tests that a change can reach, which is the nearest to `vet check`. `blood run` is
    an unoptimized build and then the program, as `cargo run`. Each looks at the complete program."""
    vet = lambda cache: {"VET_CACHE": str(cache)}
    cargo = lambda cache: {"CARGO_TARGET_DIR": str(cache), "CARGO_INCREMENTAL": "1"}
    tools = [Tool("vet", word, "vet", [VET, word, "main.vet"], vet) for word in ("check", "run")]
    tools += [Tool("cargo", word, form, ["cargo", word, "--quiet", "--offline"], cargo) for word in ("check", "run") for form in ("crate", "crates")]
    if os.environ.get("BLOOD"):
        compiler = Path(os.environ["BLOOD"]).resolve()
        for word in BLOOD_WORDS:
            command = [compiler, word] + (["files.main"] if word == "run" else [])
            tools += [Tool("blood", word, form, command, files_blood.settings) for form in ("package", "packages")]
    return tools


class Measurement:
    """All times for one size. All tools use the same program with the same kinds of change."""

    def __init__(self, size, tools, base):
        self.tools, self.base, self.program = tools, base, Program(size)
        self.forms = list(dict.fromkeys(t.form for t in tools))
        self.size = size
        self.stale = set()
        for form in self.forms:
            files, lines = self.program.write(form, base / form)
            tests = sum(path.read_text().count("\n") for path in (base / form).glob("*/*_tests.blood"))
            print(f"{form}: {lines - tests} lines" + (f" and {tests} lines of tests" if tests else "") + f" in {files} files")
        print(f"{self.program.users(self.program.changed)} functions reach the changed body, with `main`\n")

    def write(self, tools):
        for form in self.forms:
            if any(t.form == form for t in tools):
                self.program.write(form, self.base / form)

    def round(self, tools, turn, kind):
        """Each tool once. Returns the times, and stops the program if a result is wrong."""
        start = turn % len(tools)
        times = {}
        for tool in [*tools[start:], *tools[:start]]:
            times[tool], done = tool.run(self.base / tool.form)
            self.look_at(tool, done, kind)
        self.stale = (self.stale | set(self.tools)) - set(tools) if kind != "first" else self.stale
        return times

    def look_at(self, tool, done, kind):
        what = f"{tool.name(self.program)} after `{kind}`"
        text = (done.stdout + done.stderr).decode(errors="replace")
        if (done.returncode != 0) != self.program.is_wrong:
            sys.exit(f"{what}: exit code {done.returncode}\n{text[-3000:]}")
        if tool.word == "test" and kind in ("first", "body"):
            picked, executed = [int(re.search(rf"{name}=(\d+)", text)[1]) for name in ("picked", "executed")]
            # `vet check` also runs these, without `main`, and `users` counts `main` but not `step_..`.
            expected = picked if kind == "first" else self.program.users(self.program.changed)
            if executed != expected:
                sys.exit(f"{what}: {executed} tests ran and not {expected}")

    def first(self):
        """The first run with an empty cache, in turns. The last cache stays for the changes."""
        count = 5 if self.size < 50_000 else 3 if self.size < 500_000 else 1
        for turn in range(count):
            for tool in self.tools:
                if tool.cache:
                    shutil.rmtree(tool.cache)
                tool.cache = self.base / f"cache-{self.tools.index(tool)}-{turn}"
            start = turn % len(self.tools)
            for tool in [*self.tools[start:], *self.tools[:start]]:
                tool.times.setdefault("first", []).append(self.round([tool], 0, "first")[tool])
                if tool.word == "test":
                    self.wait_for_workers()
        for tool in self.tools:
            self.show(tool, "first")

    def wait_for_workers(self):
        """`blood test` leaves workers that wait about 30 seconds for the next test. A user has them too,
        so they stay between two tests. Other measurements and the end of a cache wait for them."""
        for _ in range(600):
            commands = subprocess.run(["ps", "-Ao", "command"], capture_output=True, text=True).stdout
            if self.base.name not in commands:
                return
            time.sleep(0.5)
        sys.exit("a worker of `blood test` did not end in 5 minutes")

    def changes(self, tools):
        for kind in KINDS:
            # Nobody starts with changes of the kind before, or that it has not seen.
            if self.program.is_wrong or self.stale & set(tools):
                self.program.alter("none")
                self.write(tools)
                self.round(tools, 0, "settle")
            times = {t: [] for t in tools}
            turn = 0
            while active := [t for t in tools if len(times[t]) < RUNS + 1 and sum(times[t]) < ENOUGH]:
                self.program.alter(kind)
                self.write(active)
                for tool, value in self.round(active, turn, kind).items():
                    times[tool].append(value)
                turn += 1
            for tool in tools:
                tool.times[kind] = times[tool][1:] or times[tool]
                self.show(tool, kind)
            for tool in tools:
                self.compare(tool, kind)

    def compare(self, tool, kind):
        """The same checks for all languages. What a `check` remembers must not change what it prints,
        and after each change the programs of `run` must print the same in all languages. For `test`,
        `look_at` counts the tests, because one with an empty cache takes most of a minute."""
        name, folder = tool.name(self.program), self.base / tool.form
        if tool.word == "run" and tool.language != "vet" and not self.program.is_wrong:
            # Vet with its own cache, which no measurement uses.
            self.program.write("vet", self.base / "vet")
            vet = Tool("vet", "run", "vet", [VET, "run", "main.vet"], lambda cache: {"VET_CACHE": str(cache)})
            vet.cache = self.base / "other-vet"
            done, expected = tool.run(folder)[1], vet.run(self.base / "vet")[1]
            if (done.returncode, done.stdout) != (expected.returncode, expected.stdout):
                sys.exit(f"{name} and `vet run` print different numbers after `{kind}`")
        # `vet run` has no other language above that checks it. A complete build of the largest program
        # takes most of a minute, so there it is compared only once.
        if tool.word == "check" or tool.language == "vet" and (self.size < 500_000 or kind == KINDS[-1]):
            empty = self.base / "empty"
            with_cache, without = tool.run(folder)[1], tool.run(folder, tool.settings(empty))[1]
            shutil.rmtree(empty, ignore_errors=True)
            if (with_cache.returncode, with_cache.stdout, with_cache.stderr) != (without.returncode, without.stdout, without.stderr):
                sys.exit(f"{name}: the output with a cache differs after `{kind}`")

    def show(self, tool, kind):
        times = tool.times[kind]
        print(f"  {tool.name(self.program):26}{kind:12}{len(times):4}{min(times):9.0f}{median(times):9.0f}", flush=True)

    def table(self):
        kinds = ["first", *KINDS]
        head = f"| {self.size} lines | " + " | ".join(kinds) + " |\n|" + " --- |" * (len(kinds) + 1)
        few = lambda times: f" ({len(times)} run{'s' * (len(times) > 1)})" if len(times) < 3 else ""
        for title, cell in (
            ("Median in milliseconds. `run` is the time until the first line of the program, the others until the command ends", lambda t: f"{median(t):.0f}{few(t)}"),
            ("Lowest to highest", lambda t: f"{min(t):.0f} to {max(t):.0f}"),
        ):
            print(f"\n{title}:\n\n{head}")
            for tool in self.tools:
                print(f"| {tool.name(self.program)} | " + " | ".join(cell(tool.times[kind]) for kind in kinds) + " |")
        print(flush=True)


def measure(size, tools):
    base = Path(tempfile.mkdtemp(prefix="vet-files-"))
    measurement = None
    begin = time.perf_counter()
    load()
    try:
        measurement = Measurement(size, tools, base)
        measurement.first()
        # Each `run` is alone. `cargo run` and `blood run` write a new program file each time, and
        # macOS looks for malware in it. In turns, they waited much longer than a user does, probably
        # for the files of each other. Each `test` is alone because its workers stay.
        checks = [t for t in tools if t.word == "check"]
        for group in [checks, *([t] for t in tools if t.word != "check")]:
            if group:
                measurement.changes(group)
                measurement.wait_for_workers()
    finally:
        if measurement:
            measurement.wait_for_workers()
        shutil.rmtree(base, ignore_errors=True)
    measurement.table()
    load()
    print(f"{size} lines took {(time.perf_counter() - begin) / 60:.0f} minutes\n", flush=True)


def main():
    args = sys.argv[1:]
    if args[:1] == ["write"] and len(args) == 4 and args[1] in FORMS and args[2].isdigit():
        print(*Program(int(args[2])).write(args[1], Path(args[3])))
        return
    what, rest = args[:1], args[1:]
    words = [a for a in rest if what == ["blood"] and a in BLOOD_WORDS or what == ["rust"] and a == "--run"]
    sizes = [a for a in rest if a not in words]
    if what not in (["all"], ["check"], ["run"], ["rust"], ["blood"]) or not all(a.isdigit() for a in sizes):
        sys.exit(f"usage: files.py all [LINES...] | check [LINES...] | run [LINES...] | rust [--run] [LINES...] | blood [check|test|run...] [LINES...] | write {'|'.join(FORMS)} LINES FOLDER")
    if what == ["blood"] and not os.environ.get("BLOOD"):
        sys.exit("set BLOOD to the path of the compiler of Blood")
    wanted = {
        "all": lambda t: True,
        "check": lambda t: t.language == "vet" and t.word == "check",
        "run": lambda t: t.language == "vet" and t.word == "run",
        "rust": lambda t: t.language == "cargo" and (t.word == "check" or "--run" in words),
        "blood": lambda t: t.language == "blood" and (not words or t.word in words),
    }[what[0]]
    for size in [int(a) for a in sizes] or ([10_000, 100_000] if what == ["rust"] else [10_000, 100_000, 1_000_000]):
        # `blood test` only takes part in the largest program if somebody asks for it by name.
        measure(size, [t for t in all_tools() if wanted(t) and (t.word != "test" or size <= TEST_LIMIT or "test" in words)])


if __name__ == "__main__":
    main()
