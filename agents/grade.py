"""Tasks of the benchmark "bugs that remain", and the grading of a program with hidden cases.

A task is a folder with `task.md`, `interface.json` and `cases.json`. From the interface,
this file writes the types and signatures in each language, and the driver: code that calls
the functions of a program with all cases and prints each result in one common format.

Called by: `agents/bugs.py` (sessions and the command `verify`) and `agents/test_bugs.py`.
Depends on: `agents/run.py` for the sandbox, `rustc`, `target/release/vet`.

How a driver gets its results out:
- It prints a line with a random token and the number of the case, then the result as one
  whole number, `true`, `false` or name of a variant per line, then a line with the end. It
  prints only after the call returned. So nothing that the program prints can be a result.
- A stop is a failure of one case. Rust and Python catch most of them. For the others the
  driver starts again. A run that was killed can have had many slow cases, so only the first
  case of a run is blamed for that. Then each case has the whole time limit for itself.

How a driver stays away from the names of the program:
- Python: the program is a module of its own.
- Rust: the driver is a child module at the end of the file. It sees private items too, so a
  forgotten `pub` is no failure. The file is built as a library, so `main` is a normal
  function, and code under `#[cfg(test)]` is left out.
- Vet: the driver stands in the file of the program, because it needs its private names too. So
  each name of the driver has the token in it, also each local. The `main` of the program gets
  another name, and the functions of the task become `pub`, with the names that they show.
"""

import json
import keyword
import re
import secrets
import shutil
import sys
import tempfile
from pathlib import Path

import run

LANGUAGES = ("python", "rust", "vet")
# Seconds for one run of a driver. The prompt names it as the limit of one input.
CASE_LIMIT = 10
# Seconds for a compiler. The cases make the program longer than the one the model tested.
BUILD_LIMIT = 120
# A stop can cost a new start. After so many, the cases that are left do not run. Each stop
# in Vet needs a new start (about 0.5 seconds), and a panic in Rust needs none. So this is more
# than the cases of a task, or the two languages would be measured on different cases.
MAX_RESTARTS = 1000
# The same for cases that reach the time limit, which are much slower.
MAX_LATE = 5
OUTPUT_LIMIT = 64_000_000
# How much of a message goes into the record.
MESSAGE_LIMIT = 3000
MIN_INT, MAX_INT = -(2**63), 2**63 - 1

# Names that a language needs for itself. The check with a compiled program in `check_types`
# finds the others.
RESERVED = {
    *keyword.kwlist, *keyword.softkwlist, "int", "bool", "list", "main", "result",
    *"as break const continue crate dyn else enum extern false fn for if impl in let loop match mod move mut pub ref "
    "return self Self static struct super trait true type unsafe use where while async await abstract become box do "
    "final macro override priv try typeof unsized virtual yield gen std".split(),
    *"error effects errors requires ensures example fails debug var fail catch print len sqrt to_float to_int".split(),
}
RESERVED_TYPES = {"Int", "Float", "Bool", "Enum", "String", "Vec", "Option", "Some", "Ok", "Err", "Result", "Box"}


class TaskError(Exception):
    """The files of a task are wrong. The text says where."""


def check(condition, message):
    if not condition:
        raise TaskError(message)


class Task:
    """One task. Reading it also checks the interface and all cases."""

    def __init__(self, folder):
        self.name = folder.name
        for name in ("task.md", "interface.json", "cases.json"):
            check((folder / name).is_file(), f"{folder / name} is missing")
        self.text = (folder / "task.md").read_text()
        try:
            self.interface = json.loads((folder / "interface.json").read_text())
            self.cases = json.loads((folder / "cases.json").read_text())
            self.structs = {s["name"]: [(f["name"], f["type"]) for f in s["fields"]] for s in self.interface.get("structs", [])}
            self.enums = {e["name"]: e["variants"] for e in self.interface.get("enums", [])}
            self.functions = {
                f["name"]: ([(p["name"], p["type"]) for p in f["params"]], f["result"]) for f in self.interface["functions"]
            }
        except (ValueError, KeyError, TypeError) as error:
            raise TaskError(f"interface.json or cases.json has a wrong form: {type(error).__name__}: {error}") from None
        self.check_interface()
        self.check_cases()

    def check_interface(self):
        kinds = [self.interface.get("structs", []), self.interface.get("enums", []), self.interface["functions"]]
        names = [item["name"] for items in kinds for item in items]
        check(len(names) == len(set(names)), "a name is used for two types or functions")
        check(self.functions, "there is no function")
        for name in [*self.structs, *self.enums]:
            check(re.fullmatch("[A-Z][A-Za-z0-9]*", name), f"the type `{name}` needs a name such as `OrderLine`")
            check(name not in RESERVED | RESERVED_TYPES, f"the name `{name}` is reserved in one of the languages")
        for name, variants in self.enums.items():
            check(variants and len(variants) == len(set(variants)), f"`{name}` needs different variants")
            for variant in variants:
                check(re.fullmatch("[A-Z][A-Za-z0-9]*", variant), f"the variant `{variant}` needs a name such as `InUse`")
                check(variant not in RESERVED, f"the name `{variant}` is reserved in one of the languages")
        lists = [(f"struct `{n}`", fields) for n, fields in self.structs.items()]
        lists += [(f"function `{n}`", params) for n, (params, _) in self.functions.items()]
        for where, pairs in lists:
            check(pairs or where.startswith("function"), f"{where} needs a field")
            check(len(pairs) == len({n for n, _ in pairs}), f"{where} uses a name twice")
        lower = [*self.functions, *(n for _, pairs in lists for n, _ in pairs)]
        for name in lower:
            check(re.fullmatch("[a-z][a-z0-9_]*", name), f"`{name}` needs a name such as `total_cost`")
            check(name not in RESERVED, f"the name `{name}` is reserved in one of the languages")
        for name in self.functions:
            # Such a function would be a test in Python.
            check(not name.startswith("test"), f"the function `{name}` cannot start with `test`")
        for _, pairs in lists:
            for _, type_ in pairs:
                self.check_type(type_, ())
        for _, result in self.functions.values():
            self.check_type(result, ())

    def check_type(self, type_, inside):
        if isinstance(type_, dict):
            check(set(type_) == {"array", "length"}, f"unknown type {json.dumps(type_)}")
            check(type(type_["length"]) is int and type_["length"] > 0, "the length of an array must be at least 1")
            self.check_type(type_["array"], inside)
        elif type_ in self.structs:
            check(type_ not in inside, f"`{type_}` contains itself")
            for _, field in self.structs[type_]:
                self.check_type(field, (*inside, type_))
        else:
            check(type_ in ("Int", "Bool") or type_ in self.enums, f"unknown type {json.dumps(type_)}")

    def check_cases(self):
        check(isinstance(self.cases, list) and self.cases, "cases.json needs a list with at least one case")
        for number, case in enumerate(self.cases):
            where = f"case {number}"
            check(isinstance(case, dict) and set(case) == {"function", "args", "expected"}, f"{where} needs function, args and expected")
            check(case["function"] in self.functions, f"{where}: there is no function `{case['function']}`")
            params, result = self.functions[case["function"]]
            check(isinstance(case["args"], list) and len(case["args"]) == len(params), f"{where} needs {len(params)} args")
            for (name, type_), value in zip(params, case["args"]):
                self.check_value(type_, value, f"{where}, {name}")
            self.check_value(result, case["expected"], f"{where}, expected")
        missing = set(self.functions) - {c["function"] for c in self.cases}
        check(not missing, f"there is no case for {', '.join(sorted(missing))}")

    def check_value(self, type_, value, where):
        wrong = f"{where}: {json.dumps(value)[:200]} is not of the type {json.dumps(type_)}"
        if isinstance(type_, dict):
            check(isinstance(value, list) and len(value) == type_["length"], wrong)
            for i, item in enumerate(value):
                self.check_value(type_["array"], item, f"{where}[{i}]")
        elif type_ in self.structs:
            fields = self.structs[type_]
            check(isinstance(value, dict) and set(value) == {n for n, _ in fields}, wrong)
            for name, field in fields:
                self.check_value(field, value[name], f"{where}.{name}")
        elif type_ in self.enums:
            check(isinstance(value, str) and value in self.enums[type_], wrong)
        elif type_ == "Bool":
            check(type(value) is bool, wrong)
        else:
            check(type(value) is int and MIN_INT <= value <= MAX_INT, wrong)

    # --- The common format of a result ---

    def tokens(self, type_, value):
        """A value as the driver prints it."""
        if isinstance(type_, dict):
            return [t for item in value for t in self.tokens(type_["array"], item)]
        if type_ in self.structs:
            return [t for name, field in self.structs[type_] for t in self.tokens(field, value[name])]
        if type_ == "Bool":
            return ["true" if value else "false"]
        return [str(value)]

    def value(self, type_, tokens):
        """The value for tokens of a driver, only to show it. `tokens` is an iterator."""
        if isinstance(type_, dict):
            return [self.value(type_["array"], tokens) for _ in range(type_["length"])]
        if type_ in self.structs:
            return {name: self.value(field, tokens) for name, field in self.structs[type_]}
        token = next(tokens)
        return int(token) if type_ == "Int" else token == "true" if type_ == "Bool" else token

    def default(self, type_):
        """Any value of a type."""
        if isinstance(type_, dict):
            return [self.default(type_["array"])] * type_["length"]
        if type_ in self.structs:
            return {name: self.default(field) for name, field in self.structs[type_]}
        return {"Int": 0, "Bool": False}[type_] if type_ in ("Int", "Bool") else self.enums[type_][0]


# --- Types and signatures --------------------------------------------------------------


def type_text(language, type_):
    if isinstance(type_, dict):
        item = type_text(language, type_["array"])
        return f"list[{item}]" if language == "python" else f"[{item}; {type_['length']}]"
    names = {"python": {"Int": "int", "Bool": "bool"}, "rust": {"Int": "i64", "Bool": "bool"}, "vet": {}}
    return names[language].get(type_, type_)


def length_text(type_):
    """What the type of a Python list does not say, or None."""
    lengths = []
    while isinstance(type_, dict):
        lengths.append(type_["length"])
        type_ = type_["array"]
    return "always " + " lists of ".join(map(str, lengths)) + " elements" if lengths else None


def types_text(language, task):
    """The types of a task as source text."""
    blocks = []
    if language == "python":
        imports = ["from dataclasses import dataclass"] * bool(task.structs) + ["from enum import Enum"] * bool(task.enums)
        blocks += ["\n".join(imports)] if imports else []
        for name, variants in task.enums.items():
            blocks.append("\n".join([f"class {name}(Enum):", *(f'    {v} = "{v}"' for v in variants)]))
        for name, fields in task.structs.items():
            lines = [f"    {n}: {type_text(language, t)}" + (f"  # {length_text(t)}" if length_text(t) else "") for n, t in fields]
            blocks.append("\n".join(["@dataclass", f"class {name}:", *lines]))
        return "\n\n".join(blocks)
    derive, public = ("#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n", "pub ") if language == "rust" else ("", "")
    for name, variants in task.enums.items():
        blocks.append("\n".join([f"{derive}pub enum {name} {{", *(f"    {v}," for v in variants), "}"]))
    for name, fields in task.structs.items():
        lines = [f"    {public}{n}: {type_text(language, t)}," for n, t in fields]
        blocks.append("\n".join([f"{derive}pub struct {name} {{", *lines, "}"]))
    text = "\n\n".join(blocks)
    # The layout of `vet fmt`.
    return text.replace("    ", "  ") if language == "vet" else text


def functions_text(language, task, body):
    """The functions of a task. `body` makes the body from the type of the result."""
    blocks = []
    for name, (params, result) in task.functions.items():
        inside = ", ".join(f"{n}: {type_text(language, t)}" for n, t in params)
        head = f"{name}({inside}) -> {type_text(language, result)}"
        if language == "python":
            notes = [f"# {n}: {length_text(t)}\n" for n, t in [*params, ("result", result)] if length_text(t)]
            blocks.append(f"{''.join(notes)}def {head}:\n    {body(result)}")
        else:
            blocks.append(f"pub fn {head} {{\n  {body(result)}\n}}" if language == "vet" else f"pub fn {head} {{\n    {body(result)}\n}}")
    return "\n\n".join(blocks)


def signatures(language, task):
    """What the model reads."""
    dots = "..." if language == "python" else "// ..."
    return "\n\n".join(filter(None, [types_text(language, task), functions_text(language, task, lambda _: dots)])) + "\n"


def stub(language, task):
    """A program with the types and signatures. Each function returns any value."""
    body = lambda type_: f"return {literal(language, task, type_, task.default(type_))}" + ("" if language == "python" else ";")
    return "\n\n".join(filter(None, [types_text(language, task), functions_text(language, task, body)])) + "\n"


def literal(language, task, type_, value, scope=""):
    """A value as source text. `scope` comes before the name of a type."""
    if isinstance(type_, dict):
        return "[" + ", ".join(literal(language, task, type_["array"], v, scope) for v in value) + "]"
    if type_ in task.structs:
        sign = "=" if language == "python" else ": "
        fields = ", ".join(f"{n}{sign}{literal(language, task, t, value[n], scope)}" for n, t in task.structs[type_])
        return f"{type_}({fields})" if language == "python" else f"{scope}{type_} {{ {fields} }}"
    if type_ in task.enums:
        return f"{scope}{type_}{'::' if language == 'rust' else '.'}{value}"
    if type_ == "Bool":
        return str(value) if language == "python" else str(value).lower()
    # With the suffix, a function that takes another integer type is a compile error.
    return f"{value}_i64" if language == "rust" else str(value)


# --- Drivers ---------------------------------------------------------------------------

PYTHON_DRIVER = r'''
import decimal, json, numbers, os, sys, types

# Before the program runs, which can change these modules.
put, leave, dumps = os.write, os._exit, json.dumps
NUMBERS = (numbers.Number, decimal.Decimal)
with open("driver.json") as file:
    setup = json.load(file)
MARK, STRUCTS, ENUMS = setup["mark"], setup["structs"], setup["enums"]


def write(text):
    data = text.encode()
    while data:
        data = data[put(1, data):]


def message(error):
    try:
        return dumps(f"{type(error).__name__}: {error}"[:2000])
    except BaseException:
        return dumps(type(error).__name__)


def build(type_, value):
    if isinstance(type_, dict):
        return [build(type_["array"], v) for v in value]
    if type_ in STRUCTS:
        return getattr(program, type_)(**{n: build(t, value[n]) for n, t in STRUCTS[type_]})
    return getattr(program, type_)[value] if type_ in ENUMS else value


def tokens(type_, value):
    if isinstance(type_, dict):
        if not isinstance(value, (list, tuple)) or len(value) != type_["length"]:
            raise TypeError(f"the result has {value!r:.200} where a list of {type_['length']} elements belongs")
        return [t for v in value for t in tokens(type_["array"], v)]
    if type_ in STRUCTS:
        return [t for n, field in STRUCTS[type_] for t in tokens(field, getattr(value, n))]
    if type_ in ENUMS:
        if not isinstance(value, getattr(program, type_)):
            raise TypeError(f"the result has {value!r:.200} where a {type_} belongs")
        return [value.name]
    # Equal is what `==` says: `1 == True` and `3.0 == 3`. A test of the model sees no more.
    # `real`, because `int` does not take a complex number.
    whole = int(value.real) if isinstance(value, NUMBERS) else None
    if whole is None or value != whole or (type_ == "Bool" and whole not in (0, 1)):
        raise TypeError(f"the result has {value!r:.200} where a value of the type {type_} belongs")
    return [("true" if whole else "false") if type_ == "Bool" else str(whole)]


try:
    program = sys.modules["main"] = types.ModuleType("main")
    program.__file__ = "main.py"
    with open("main.py", "rb") as file:
        exec(compile(file.read(), "main.py", "exec"), program.__dict__)
    for name in [*STRUCTS, *setup["functions"]]:
        getattr(program, name)
    for name, variants in ENUMS.items():
        for variant in variants:
            getattr(program, name)[variant]
except BaseException as error:
    write(f"\n{MARK} broken {message(error)}\n")
    leave(1)
write(f"\n{MARK} ready\n")
for number in range(int(sys.argv[1]), len(setup["calls"])):
    name, args = setup["calls"][number]
    params, result = setup["functions"][name]
    try:
        values = [build(t, v) for (_, t), v in zip(params, args)]
        lines = tokens(result, getattr(program, name)(*values))
    except BaseException as error:
        write(f"\n{MARK} {number} stop {message(error)}\n")
    else:
        write("\n".join(["", f"{MARK} {number}", *lines, f"{MARK} end", ""]))
# Without the normal end, which could still run code of the program.
leave(0)
'''

RUST_RUN = r'''
    pub fn run(start: usize) {
        for number in start..CASES.len() {
            let call = ::std::panic::AssertUnwindSafe(|| {
                let mut out = ::std::string::String::new();
                CASES[number](&mut out);
                out
            });
            let text = match ::std::panic::catch_unwind(call) {
                ::std::result::Result::Ok(out) => ::std::format!("\nMARK {number}\n{out}MARK end\n"),
                ::std::result::Result::Err(error) => {
                    let text = match (error.downcast_ref::<&str>(), error.downcast_ref::<::std::string::String>()) {
                        (::std::option::Option::Some(text), _) => ::std::string::String::from(*text),
                        (_, ::std::option::Option::Some(text)) => text.clone(),
                        _ => ::std::string::String::from("panic"),
                    };
                    ::std::format!("\nMARK {number} stop {text:?}\n")
                }
            };
            let mut stdout = ::std::io::stdout();
            ::std::io::Write::write_all(&mut stdout, text.as_bytes()).unwrap();
            ::std::io::Write::flush(&mut stdout).unwrap();
        }
    }
'''


def shown_types(task):
    """Each type inside a result, with a name for the function that prints it."""
    found = {}

    def add(type_):
        name = type_name(type_)
        if name not in found:
            found[name] = type_
            for part in [type_["array"]] if isinstance(type_, dict) else [t for _, t in task.structs.get(type_, [])]:
                add(part)

    for _, result in task.functions.values():
        add(result)
    return found


def type_name(type_):
    return f"array_{type_['length']}_{type_name(type_['array'])}" if isinstance(type_, dict) else type_


def call_text(language, task, case, scope=""):
    params, _ = task.functions[case["function"]]
    values = (literal(language, task, t, v, scope) for (_, t), v in zip(params, case["args"]))
    return f"{scope}{case['function']}({', '.join(values)})"


def rust_driver(task, mark):
    lines = [f"\npub mod driver_{mark} {{"]
    for name, type_ in shown_types(task).items():
        if isinstance(type_, dict):
            body = f"for item in v.iter() {{ show_{type_name(type_['array'])}(item, out); }}"
        elif type_ in task.structs:
            body = " ".join(f"show_{type_name(t)}(&v.{n}, out);" for n, t in task.structs[type_])
        elif type_ in task.enums:
            cases = " ".join(f'super::{type_}::{v} => "{v}\\n",' for v in task.enums[type_])
            body = f'out.push_str(match *v {{ {cases} _ => "?\\n" }});'
        else:
            body = 'out.push_str(&::std::format!("{}\\n", *v));'
        text = type_text("rust", type_)
        for own in [*task.structs, *task.enums]:
            text = re.sub(rf"\b{own}\b", f"super::{own}", text)
        lines.append(f"    fn show_{name}(v: &{text}, out: &mut ::std::string::String) {{ {body} }}")
    for number, case in enumerate(task.cases):
        result = type_name(task.functions[case["function"]][1])
        lines.append(f"    fn case_{number}(out: &mut ::std::string::String) {{ show_{result}(&{call_text('rust', task, case, 'super::')}, out); }}")
    names = ", ".join(f"case_{n}" for n in range(len(task.cases)))
    lines.append(f"    const CASES: [fn(&mut ::std::string::String); {len(task.cases)}] = [{names}];")
    return "\n".join(lines) + RUST_RUN.replace("MARK", mark) + "}\n"


def vet_driver(task, mark, start):
    lines = [""]

    def function(name, body):
        lines.append(f"fn {name}\n  effects Console\n{{\n{body}\n}}\n")

    for name, type_ in shown_types(task).items():
        v, i = f"v_{mark}", f"i_{mark}"
        if isinstance(type_, dict):
            body = f"  for {i} in 0..len({v}) {{ show_{type_name(type_['array'])}_{mark}({v}[{i}]); }}"
        elif type_ in task.structs:
            body = "\n".join(f"  show_{type_name(t)}_{mark}({v}.{n});" for n, t in task.structs[type_])
        elif type_ in task.enums:
            body = f"  match {v} {{ " + " ".join(f'{type_}.{c} => {{ print("{c}"); }}' for c in task.enums[type_]) + " }"
        else:
            body = f"  print({v});"
        function(f"show_{name}_{mark}({v}: {type_text('vet', type_)})", body)
    # A native program holds back 64 KiB of its output, and loses it when it is killed. So
    # each result pushes the ones before it, and itself, out of the buffer.
    # shortcut: one run holds about 970 cases below OUTPUT_LIMIT. More need another start.
    function(f"push_{mark}()", f'  print("{"." * 65536}");')
    for number, case in enumerate(task.cases[start:], start):
        result = type_name(task.functions[case["function"]][1])
        r = f"r_{mark}"
        body = [f"  let {r} = {call_text('vet', task, case)};", f'  print("{mark} {number}");', f"  show_{result}_{mark}({r});"]
        function(f"case_{number}_{mark}()", "\n".join([*body, f'  print("{mark} end");', f"  push_{mark}();"]))
    function("main()", "\n".join(f"  case_{n}_{mark}();" for n in range(start, len(task.cases))))
    return "\n".join(lines)


def without_main(program, mark):
    """A Vet program whose own `main` has another name. Comments and texts stay."""
    pattern = r'//[^\n]*|"(?:\\.|[^"\\\n])*"|\bmain\b'
    return re.sub(pattern, lambda m: f"main_{mark}" if m[0] == "main" else m[0], program)


def with_pub(program, task):
    """A Vet program where the functions of the task are `pub`. A native program checks the
    contracts of `pub` functions only, so a contract that is too strict would stay hidden.
    A `pub` function can show only `pub` names (C023). So all types, errors and constants become
    `pub`, and the functions that a `requires` of such a function calls. Nothing else changes,
    also no line number."""
    # A comment is no token.
    found = re.finditer(r'(?P<comment>//[^\n]*)|"(?:\\.|[^"\\\n])*"|\w+|\S', program)
    tokens = [token for token in found if not token["comment"]]
    words = [token[0] for token in tokens]
    # The words in the `requires` lines of each function.
    needs = {}
    name, is_in, depth = None, False, 0
    for last, word in zip(["", *words], words):
        depth += (word in "([") - (word in ")]")
        if last == "fn":
            name, is_in, depth = word, False, 0
            needs[name] = set()
        elif depth == 0 and word in ("requires", "ensures", "example", "effects", "errors", "where", "{"):
            is_in = word == "requires"
        elif is_in:
            needs[name].add(word)
    public, waiting = set(), list(task.functions)
    while waiting:
        name = waiting.pop()
        if name in needs and name not in public:
            public.add(name)
            waiting += needs[name]
    parts, done = [], 0
    for i, word in enumerate(words[:-1]):
        is_shown = word in ("struct", "enum", "error", "const") and words[i + 1].isidentifier()
        if (is_shown or word == "fn" and words[i + 1] in public) and (i == 0 or words[i - 1] != "pub"):
            parts += [program[done : tokens[i].start()], "pub "]
            done = tokens[i].start()
    return "".join([*parts, program[done:]])


# --- Grading ---------------------------------------------------------------------------


class Broken(Exception):
    """The program does not work together with the driver. The text has the reason."""


class Driver:
    """A program with its driver, in one folder."""

    def __init__(self, language, program, task, folder):
        self.language, self.program, self.task, self.folder = language, program, task, folder
        self.mark = "k" + secrets.token_hex(6)
        while self.mark in program:
            self.mark = "k" + secrets.token_hex(6)
        if language == "python":
            # The expected results stay out of the folder, where the program could read them.
            setup = {"mark": self.mark, "structs": task.structs, "enums": task.enums, "functions": task.functions}
            setup["calls"] = [(c["function"], c["args"]) for c in task.cases]
            (folder / "main.py").write_text(program)
            (folder / "driver.json").write_text(json.dumps(setup))
            (folder / "driver.py").write_text(PYTHON_DRIVER)
        elif language == "rust":
            (folder / "solution.rs").write_text(program + "\n" + rust_driver(task, self.mark))
            start = "::std::env::args().nth(1).unwrap().parse().unwrap()"
            (folder / "driver.rs").write_text(f"fn main() {{ solution::driver_{self.mark}::run({start}); }}\n")
            # `--cap-lints`: a program with `deny(warnings)` gets no errors from code that only
            # the driver leaves unused.
            flags = ["rustc", "--edition", "2021", "-C", "overflow-checks=on", "--cap-lints", "allow"]
            self.compile([*flags, "--crate-type", "lib", "solution.rs"])
            self.compile([*flags, "--extern", "solution=libsolution.rlib", "-L", ".", "driver.rs"])

    def compile(self, command):
        got = run.run_command(command, command[0], self.folder, can_fork=True, limit=BUILD_LIMIT)
        if got["exit"] != 0 or got["is_late"]:
            text = "the compiler was too slow\n" * got["is_late"] + got["stdout"] + got["stderr"]
            raise Broken(text[:MESSAGE_LIMIT])

    def start(self, first):
        """Runs all cases from `first` on. Returns the results by number and how the run ended."""
        if self.language == "vet":
            # Vet programs have no input, so another first case needs another program.
            text = without_main(with_pub(self.program, self.task), self.mark) + "\n" + vet_driver(self.task, self.mark, first)
            (self.folder / "driver.vet").write_text(text)
            self.compile([str(run.VET), "build", "driver.vet", "-o", "driver"])
        command = [sys.executable, "-I", "driver.py", str(first)] if self.language == "python" else ["./driver", str(first)]
        got = run.run_command(command, "driver", self.folder, limit=CASE_LIMIT, output_limit=OUTPUT_LIMIT)
        broken = re.search(rf"^{self.mark} broken (.*)$", got["stdout"], re.M)
        if broken:
            raise Broken(f"the file cannot be imported, or a name is missing: {broken[1]}")
        if self.language == "python" and not re.search(rf"^{self.mark} ready$", got["stdout"], re.M):
            raise Broken(f"the import of the file did not end: {end_text(got)}")
        results = {int(m[1]): ("stop", m[2]) for m in re.finditer(rf"^{self.mark} (\d+) stop (.*)$", got["stdout"], re.M)}
        for m in re.finditer(rf"^{self.mark} (\d+)\n(.*?)^{self.mark} end$", got["stdout"], re.M | re.S):
            results[int(m[1])] = ("tokens", m[2].split())
        return results, got


def end_text(got):
    if got["is_late"]:
        return f"no result after {CASE_LIMIT} seconds"
    if got["is_large"]:
        return "too much output"
    return f"exit code {got['exit']}\n{got['stderr'][-MESSAGE_LIMIT:]}".rstrip()


def grade(language, program, task):
    """Runs all cases of a task. Returns what goes into the record."""
    results = {}
    restarts = late = 0
    problem = None
    total = len(task.cases)
    folder = Path(tempfile.mkdtemp(prefix="agent-grade-")).resolve()
    try:
        driver = Driver(language, program, task, folder)
        first = 0
        while True:
            found, got = driver.start(first)
            results |= found
            missing = next((n for n in range(first, total) if n not in results), total)
            # A killed run says nothing about a case that was not its first one. The case
            # gets a run of its own.
            is_killed = got["is_late"] or got["is_large"] or got["exit"] < 0
            if missing < total and (missing == first or not is_killed):
                results[missing] = ("stop", end_text(got))
                late += got["is_late"]
                missing += 1
            first = missing
            if first == total or restarts == MAX_RESTARTS or late == MAX_LATE:
                break
            restarts += 1
    except Broken as error:
        problem = str(error)
    finally:
        shutil.rmtree(folder, ignore_errors=True)
    failed = []
    for number, case in enumerate(task.cases):
        result = task.functions[case["function"]][1]
        kind, got = results.get(number, (None, None))
        if kind == "stop":
            failed.append({"case": number, **case, "stop": got})
        elif kind == "tokens" and got != task.tokens(result, case["expected"]):
            failed.append({"case": number, **case, "result": task.value(result, iter(got))})
    return {
        "cases": total,
        # A program that cannot run fails all cases, and `failed` stays empty.
        "failed_cases": total if problem else len(failed),
        "not_run": 0 if problem else total - len(results),
        "restarts": restarts,
        "is_limit_reached": not problem and len(results) < total,
        "problem": problem,
        "failed": failed,
    }


def is_clean(result):
    """True when no hidden case failed, and all of them ran."""
    return result["failed_cases"] == 0 and result["not_run"] == 0


def result_text(result, most=10):
    """The result of `grade` for a person."""
    if result["problem"]:
        return f"it does not work with the driver:\n{result['problem']}"
    lines = [f"{result['cases'] - result['failed_cases'] - result['not_run']} of {result['cases']} cases are correct"]
    for case in result["failed"][:most]:
        call = f"{case['function']}({', '.join(json.dumps(a) for a in case['args'])})"
        got = f"stopped: {case['stop']}" if "stop" in case else f"is {json.dumps(case['result'])}"
        lines.append(f"case {case['case']}: {call}\n  {got}\n  expected {json.dumps(case['expected'])}")
    if len(result["failed"]) > most:
        lines.append(f"and {len(result['failed']) - most} more")
    if result["is_limit_reached"]:
        lines.append(f"{result['not_run']} cases did not run, because too many cases stopped")
    return "\n".join(lines)


def verify(folder):
    """Checks a task: its files, its signatures in each language, and its solutions. Prints
    what it finds and returns True when all is correct."""
    try:
        task = Task(folder)
        for name in ("solution.py", "solution.vet"):
            check((folder / name).is_file(), f"{folder / name} is missing")
    except TaskError as error:
        print(f"{folder.name}: {error}")
        return False
    is_right = True
    for language in LANGUAGES:
        result = grade(language, stub(language, task), task)
        is_right &= not result["problem"]
        print(f"{task.name}: signatures in {language}: {result['problem'] or 'ok'}")
    # A solution in Rust is optional.
    for file, language in (("solution.py", "python"), ("solution.vet", "vet"), ("solution.rs", "rust")):
        if (folder / file).is_file():
            result = grade(language, (folder / file).read_text(), task)
            is_right &= is_clean(result)
            print(f"{task.name}: {file}: {result_text(result)}")
    return is_right
