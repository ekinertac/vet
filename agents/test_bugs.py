"""Tests for `agents/bugs.py` and `agents/grade.py`, without a call to a real model.

The fake model has the interface of `claude -p`. It gives fixed replies and logs what it
receives. The task is `agents/fixtures/basket`, with a correct solution in each language.
The tests of the grading change these solutions: a change that keeps them correct must never
become a failure, and a change that breaks one must be a failure of the right cases only.

Run: python3 agents/test_bugs.py   (needs macOS, `rustc` and `target/release/vet`)
Depends on: `agents/bugs.py`, `agents/grade.py`, `agents/run.py`, `agents/fixtures/`.
"""

import contextlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bugs
import grade
import run

# argv[1] is a folder with `replies.json`: a list of replies for each group. A reply is the
# structured output, `None` for a reply without one, or {"hang": true} for one that is too
# slow. The last one repeats. Tokens and cost are totals, as the real command prints them.
FAKE = r'''
import json, sys
from pathlib import Path
folder, flags = Path(sys.argv[1]), sys.argv[2:]
setup = json.loads((folder / "replies.json").read_text())
if flags == ["--version"]:
    print(setup.get("version", "1.0"))
    sys.exit()
system = flags[flags.index("--system-prompt") + 1]
model = flags[flags.index("--model") + 1]
marks = {"python": "in Python 3.", "rust": "in Rust.", "vet-examples": "--examples-only main.vet`", "vet": "in Vet."}
group = next(k for k, v in marks.items() if v in system)
def out(event):
    print(json.dumps(event), flush=True)
for n, line in enumerate(sys.stdin):
    with open(folder / (group + ".log"), "a") as log:
        log.write(json.dumps({"system": system, "text": json.loads(line)["message"]["content"], "flags": flags}) + "\n")
    out({"type": "system", "subtype": "init", "model": model, "tools": ["StructuredOutput"], "mcp_servers": []})
    reply = setup[group][min(n, len(setup[group]) - 1)]
    used = {"inputTokens": 10 * (n + 1), "outputTokens": 5 * (n + 1), "cacheReadInputTokens": 100 * (n + 1), "cacheCreationInputTokens": 1}
    result = {"type": "result", "subtype": "success", "is_error": False, "total_cost_usd": 0.5 * (n + 1), "modelUsage": {model: used}}
    if reply == {"hang": True}:
        next(sys.stdin)
        reply = None
        result |= {"subtype": "error_during_execution", "is_error": True}
    if reply == "login":
        reply = None
        result |= {"is_error": True, "result": "login"}
    out(result | ({} if reply is None else {"structured_output": reply}))
'''
FINISH = {"action": "finish"}
FIXTURES = run.ROOT / "agents" / "fixtures"
TASK = grade.Task(FIXTURES / "basket")
EXTENSIONS = {"python": "py", "rust": "rs", "vet": "vet"}
SOLUTIONS = {k: (FIXTURES / "basket" / f"solution.{e}").read_text() for k, e in EXTENSIONS.items()}
# `add` is case 3, 4 and 5 of the task, `has_kind` is case 6 and 7.
ADD = {
    "python": "def add(basket: Basket, line: Line) -> Basket:\n",
    "rust": "pub fn add(basket: Basket, line: Line) -> Basket {\n",
    "vet": "  requires is_line(line)\n{\n",
}


def test(program):
    return {"action": "test", "program": program}


def changed(language, old, new):
    text = SOLUTIONS[language]
    assert old in text, old
    return text.replace(old, new)


def in_add(language, code):
    """The solution with more code at the start of the function `add`."""
    return changed(language, ADD[language], ADD[language] + code)


class Sessions(unittest.TestCase):
    def setUp(self):
        place = tempfile.TemporaryDirectory()
        self.addCleanup(place.cleanup)
        self.folder = Path(place.name).resolve()
        (self.folder / "fake.py").write_text(FAKE)
        # A copy, because one test changes the task.
        shutil.copytree(FIXTURES, self.folder / "tasks")
        tasks = mock.patch.object(bugs, "TASKS", self.folder / "tasks")
        tasks.start()
        self.addCleanup(tasks.stop)

    def start(self, replies, *arguments, is_verified=True):
        (self.folder / "replies.json").write_text(json.dumps(replies))
        command = f"{sys.executable} {self.folder / 'fake.py'} {self.folder}"
        text = io.StringIO()
        # The check of the tasks has its own tests and takes seconds.
        verify = mock.patch.object(grade, "verify", lambda folder: True) if is_verified else contextlib.nullcontext()
        with contextlib.redirect_stdout(text), contextlib.redirect_stderr(text), verify:
            code = bugs.main(["--model-command", command, "--results", str(self.folder / "results"), "--model", "fake", *arguments])
        return code, text.getvalue()

    def session(self, group, replies):
        """Runs one session and returns its record."""
        shutil.rmtree(self.folder / "results", ignore_errors=True)
        code, text = self.start({group: replies}, "--groups", group, "--repeat", "1")
        self.assertEqual(code, 0, text)
        return self.record(f"basket-{group}-1")

    def record(self, name):
        return json.loads((self.folder / "results" / "fake" / f"{name}.json").read_text())

    def log(self, group):
        return [json.loads(line) for line in (self.folder / f"{group}.log").read_text().splitlines()]

    def test_all_groups_with_a_correct_program(self):
        replies = {g: [test(SOLUTIONS[k]), FINISH] for g, k in bugs.GROUPS.items()}
        code, text = self.start(replies, "--groups", ",".join(bugs.GROUPS), "--repeat", "2", "--jobs", "4")
        self.assertEqual(code, 0, text)
        self.assertIn("8 sessions to run, 0 have", text)
        for group, language in bugs.GROUPS.items():
            for number in (1, 2):
                r = self.record(f"basket-{group}-{number}")
                self.assertEqual((r["result"]["failed_cases"], r["result"]["cases"], r["result"]["problem"]), (0, 8, None))
                self.assertEqual((r["end"], r["reply_count"], r["cost_usd"]), ("finish", 2, 1.0))
                self.assertEqual((r["had_tool_errors"], r["had_no_tests"]), (False, False), r["replies"][0])
                self.assertEqual((r["tokens"]["input"], r["tokens"]["output"]), (20 + 200 + 1, 10))
                self.assertEqual(r["program"], SOLUTIONS[language])
                self.assertEqual([x["action"] for x in r["replies"]], ["test", "finish"])
            first = self.log(group)[0]["text"]
            self.assertTrue(first.startswith(TASK.text.strip()))
            self.assertIn(grade.signatures(language, TASK), first)
        # Two sessions of a group write into one log at the same time.
        texts = {g: "\n".join(m["text"] for m in self.log(g)) for g in bugs.GROUPS}
        self.assertIn("test tests::total_rounds_the_discount_down ... ok", texts["rust"])
        self.assertIn("1 tests ran, 0 failed", texts["python"])
        self.assertIn("generated inputs: no problems", texts["vet-examples"])
        self.assertIn("with 1 example and", texts["vet-examples"])
        self.assertRegex(texts["vet"], r"checked 5 functions with \d+ inputs")
        self.assertIn("0 of 8 sessions (0%) left a bug", text)

    def test_model_never_sees_the_hidden_cases(self):
        wrong = changed("python", "if basket.used < len", "if 0 < basket.used < len")
        r = self.session("python", [test(wrong), test(wrong), FINISH])
        self.assertFalse(grade.is_clean(r["result"]))
        everything = json.dumps(self.log("python"))
        for word in ("900000180", "cases.json", "hidden case", "expected"):
            self.assertNotIn(word, everything)

    def test_finish_at_once_is_refused(self):
        r = self.session("python", [FINISH, FINISH, test(SOLUTIONS["python"]), FINISH])
        self.assertEqual((r["reply_count"], r["end"], r["result"]["failed_cases"]), (4, "finish", 0))
        self.assertEqual(r["replies"][0]["failure"], "finish before a test")
        self.assertIn("cannot finish before the first test", self.log("python")[1]["text"])

    def test_no_test_at_all(self):
        r = self.session("python", [FINISH])
        self.assertEqual((r["reply_count"], r["end"], r["program"]), (10, "last reply", None))
        self.assertEqual((r["result"]["problem"], r["result"]["failed_cases"]), ("the model never tested a program", 8))

    def test_ten_replies_without_finish(self):
        wrong = in_add("python", "    return basket\n")
        r = self.session("python", [test(SOLUTIONS["python"])] * 9 + [test(wrong)])
        self.assertEqual((r["reply_count"], r["end"]), (10, "last reply"))
        # The last test counts, not the best one.
        self.assertEqual((r["program"], [c["case"] for c in r["result"]["failed"]]), (wrong, [3, 5]))
        self.assertEqual(len(self.log("python")), 10)

    def test_wrong_result_is_recorded(self):
        r = self.session("vet", [test(changed("vet", "out.used + 1;", "out.used + 0;")), FINISH])
        (case,) = r["result"]["failed"]
        self.assertEqual((case["case"], case["function"], case["result"]["used"], case["expected"]["used"]), (5, "add", 0, 1))
        self.assertEqual(case["result"]["lines"][0], {"kind": "Food", "cents": 0, "count": 4})

    def test_program_in_a_finish_reply_is_ignored_but_recorded(self):
        good, bad = SOLUTIONS["python"], in_add("python", "    return basket\n")
        for sent, is_changed in ((None, False), (bad, False), (good, True)):
            r = self.session("python", [test(bad), FINISH if sent is None else {**FINISH, "program": sent}])
            self.assertEqual((r["program"], r["result"]["failed_cases"]), (bad, 2))
            self.assertEqual((r["finish_had_program"], r["finish_changed_program"]), (sent is not None, is_changed))
            self.assertEqual(r["replies"][-1].get("ignored_program"), sent)
            count = 0 if sent is None else 1
            self.assertIn(
                f"{count} sessions sent a program with `finish`, and in {int(is_changed)} it was not the tested one.",
                self.start({}, "--summary")[1])
        # Also when the reply is refused, where nothing was tested yet.
        r = self.session("python", [{**FINISH, "program": good}, test(good), FINISH])
        self.assertEqual((r["replies"][0]["ignored_program"], r["finish_had_program"]), (good, False))

    def test_summary_shows_cases_that_did_not_run(self):
        with mock.patch.multiple(grade, CASE_LIMIT=1, MAX_LATE=1):
            self.session("python", [test(in_add("python", "    while True: pass\n")), FINISH])
            rows = [line.split() for line in self.start({}, "--summary")[1].splitlines()]
        # Four cases ran and one of them failed. Four did not run.
        self.assertIn(["all", "python", "1", "0", "25.0%", "4"], [r[:6] for r in rows])

    def test_replies_without_an_action(self):
        r = self.session("python", [None, {"action": "test"}, {"action": "test", "program": " "}, test(SOLUTIONS["python"]), None, FINISH])
        self.assertEqual([x.get("failure") for x in r["replies"]], ["no program"] * 3 + [None, "no program", None])
        self.assertEqual((r["end"], r["result"]["failed_cases"]), ("finish", 0))
        self.assertIn("no valid action", self.log("python")[1]["text"])

    def test_text_that_no_file_can_hold(self):
        r = self.session("python", [test(SOLUTIONS["python"] + "# \ud800\n"), FINISH])
        self.assertEqual(r["result"]["failed_cases"], 0)

    def test_slow_reply_counts(self):
        with mock.patch.multiple(run, REPLY_LIMIT=0.5, INTERRUPT_LIMIT=2):
            r = self.session("python", [{"hang": True}, test(SOLUTIONS["python"]), FINISH])
        self.assertEqual([x.get("failure") for x in r["replies"]], ["too slow", None, None])
        self.assertIn("took too long", self.log("python")[1]["text"])

    def test_error_of_the_api_stops_the_run(self):
        code, text = self.start({"python": ["login"]}, "--groups", "python", "--repeat", "3")
        self.assertEqual((code, text.count("harness error"), list((self.folder / "results").rglob("*.json"))), (1, 1, []))

    def test_program_that_does_not_compile(self):
        broken = {"rust": "fn (", "python": "def (", "vet": "fn (", "vet-examples": "fn ("}
        for group, program in broken.items():
            with self.subTest(group=group):
                r = self.session(group, [test(program), FINISH])
                self.assertEqual((r["had_tool_errors"], r["result"]["failed_cases"], r["result"]["failed"]), (True, 8, []))
                self.assertRegex(r["result"]["problem"], "does not compile|cannot be used")
                self.assertRegex(self.log(group)[1]["text"], "error|SyntaxError")

    def test_other_signatures_have_a_clear_reason(self):
        for group, old, new in (("rust", "percent_off: i64", "percent_off: i32"), ("vet", "pub fn has_kind(", "pub fn has_a_kind(")):
            program = changed(group, old, new).replace("price * percent_off", "price * i64::from(percent_off)")
            r = self.session(group, [test(program), FINISH])
            self.assertEqual((r["had_tool_errors"], r["result"]["failed_cases"]), (False, 8), r["replies"][0])
            self.assertIn("compiles alone, but its types or signatures are not", r["result"]["problem"])
        r = self.session("python", [test(changed("python", "def has_kind", "def has_a_kind")), FINISH])
        self.assertIn("has_kind", r["result"]["problem"])

    def test_no_tests_are_named(self):
        programs = {
            "rust": SOLUTIONS["rust"].replace("#[test]", ""),
            "python": SOLUTIONS["python"].replace("test_total", "check_total"),
            "vet-examples": "\n".join(line for line in SOLUTIONS["vet"].splitlines() if "  example " not in line),
        }
        for group, program in programs.items():
            r = self.session(group, [test(program), FINISH])
            self.assertEqual((r["had_no_tests"], r["had_tool_errors"]), (True, False), r["replies"][0])
            self.assertIn(bugs.NO_TESTS[group], self.log(group)[1]["text"])
        self.assertFalse(self.session("vet", [test(programs["vet-examples"]), FINISH])["had_no_tests"])

    def test_failed_tests_of_the_model(self):
        python = SOLUTIONS["python"].replace("== 90", "== 91") + "\ndef test_stop():\n    raise SystemExit(0)\n"
        r = self.session("python", [test(python), FINISH])
        text = self.log("python")[1]["text"]
        for part in ("test_total failed:", "== 91", "AssertionError", "SystemExit", "2 tests ran, 2 failed", "(exit code 1)"):
            self.assertIn(part, text)
        self.assertNotIn("run_tests.py\"", text)
        self.assertTrue(r["had_tool_errors"])
        self.session("rust", [test(changed("rust", "10), 90", "10), 91")), FINISH])
        self.assertIn("right: 91", self.log("rust")[1]["text"])
        self.session("vet-examples", [test(changed("vet", "== 90", "== 91")), FINISH])
        self.assertIn("error R014", self.log("vet-examples")[1]["text"])

    def test_only_vet_runs_generated_inputs(self):
        program = changed("vet", "  requires is_basket(basket)\n", "")
        r = self.session("vet", [test(program), FINISH])
        self.assertTrue(r["had_tool_errors"])
        self.assertIn("generated input", self.log("vet")[1]["text"])
        r = self.session("vet-examples", [test(program), FINISH])
        self.assertFalse(r["had_tool_errors"])

    def test_endless_test_of_the_model(self):
        with mock.patch.object(run, "COMMAND_LIMIT", 3):
            r = self.session("python", [test(SOLUTIONS["python"] + "\ndef test_x():\n    while True: pass\n"), FINISH])
        self.assertIn("stopped after 3 seconds", self.log("python")[1]["text"])
        self.assertEqual((r["had_tool_errors"], r["result"]["failed_cases"]), (True, 0))

    def test_continues_after_a_stop(self):
        replies = {"python": [test(SOLUTIONS["python"]), FINISH]}
        self.start(replies, "--groups", "python", "--repeat", "1")
        code, text = self.start(replies, "--groups", "python", "--repeat", "3")
        self.assertEqual(code, 0, text)
        self.assertIn("2 sessions to run, 1 have a result already", text)
        self.assertTrue(self.record("basket-python-3"))

    def test_old_conditions_stop_the_run(self):
        replies = {"python": [test(SOLUTIONS["python"]), FINISH]}
        only = ("--groups", "python", "--repeat", "1")
        self.start(replies, *only)
        self.assertEqual(self.start(replies, *only)[0], 0)
        with mock.patch.object(bugs, "HARNESS", bugs.HARNESS + 1):
            code, text = self.start(replies, *only)
        self.assertEqual((code, "basket-python-1.json" in text, "other conditions" in text), (1, True, True))
        self.assertEqual(self.start(replies | {"version": "1.1"}, *only)[0], 1)
        cases = self.folder / "tasks" / "basket" / "cases.json"
        cases.write_text(json.dumps(TASK.cases[:-1] + [{**TASK.cases[-1], "expected": False}]))
        self.assertEqual(self.start(replies, *only)[0], 1)
        self.assertIn("other conditions", self.start(replies, "--summary")[1])
        # A wrong task stops the run before the first session.
        shutil.rmtree(self.folder / "results")
        code, text = self.start(replies, *only, is_verified=False)
        self.assertEqual((code, (self.folder / "results").exists()), (1, False))
        self.assertIn("No session was started", text)

    def test_summary(self):
        bad = in_add("rust", '    panic!("no");\n')
        self.start({"rust": [test(SOLUTIONS["rust"]), FINISH], "python": [test("x"), FINISH]}, "--groups", "rust,python", "--repeat", "1")
        self.start({"rust": [test(bad), test(bad), test(bad), FINISH]}, "--groups", "rust", "--repeat", "2")
        text = self.start({}, "--summary")[1]
        rows = [line.split() for line in text.splitlines()]
        # Task, group, sessions, no failure, failed cases, not run, replies, tool errors, tokens.
        self.assertIn(["all", "rust", "2", "1", "18.8%", "0", "3.0", "0", "331", "15"], [r[:10] for r in rows])
        self.assertIn("1.5000", next(line for line in text.splitlines() if line.startswith("all           rust")))
        self.assertIn("All sessions together cost $4.0000.", text)
        self.assertIn(["basket", "python", "1", "0", "100.0%", "0", "2.0", "1"], [r[:8] for r in rows])
        self.assertIn("2 of 3 sessions (67%) left a bug.", text)
        self.assertIn("basket-python-1: the file cannot be used", text)

    def test_a_group_must_be_chosen(self):
        for arguments in ([], ["--groups", "go"], ["--groups", "rust", "--jobs", "9"]):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                bugs.main(arguments)

    def test_prompts_differ_only_where_they_must(self):
        def neutral(group):
            text = bugs.system_prompt(group).partition("\n\nVet is a new language.")[0]
            commands = ", then ".join(f"`{c}`" for c in bugs.COMMANDS[group])
            for part, name in ((commands, "COMMANDS"), (bugs.WHAT_THEY_DO[group], "WHAT")):
                self.assertIn(part, text)
                text = text.replace(part, name)
            return text.replace(run.LANGUAGES[bugs.GROUPS[group]], "LANGUAGE")

        self.assertEqual(len({neutral(g) for g in bugs.GROUPS}), 1)
        reference = (run.ROOT / "docs" / "reference.md").read_text()
        for group, language in bugs.GROUPS.items():
            self.assertEqual(bugs.system_prompt(group).endswith(reference), language == "vet")
            self.assertEqual([r["command"] for r in bugs.run_tools(group, SOLUTIONS[language])], bugs.COMMANDS[group])


class Grading(unittest.TestCase):
    def failed(self, language, program):
        """The numbers of the failed cases."""
        self.result = grade.grade(language, program, TASK)
        self.assertIsNone(self.result["problem"])
        self.assertFalse(self.result["is_limit_reached"])
        return [c["case"] for c in self.result["failed"]]

    def test_correct_programs_never_fail_because_of_the_driver(self):
        names = ["show", "run", "case", "call", "driver", "push", "check", "print_all", "start", "out", "v", "item", "write", "mark", "text", "tokens", "build"]
        rust = [
            "\n".join(f"fn {n}() -> i64 {{ 1 }}" for n in names),
            "fn main() { println!(\"{}\", total(Basket { lines: [Line { kind: Kind::Food, cents: 1, count: 1 }; 3], used: 1 }, 1)); }",
            "use std::collections::HashMap;\nuse std::fmt::Write;\npub fn count() -> usize { let m: HashMap<i64, i64> = HashMap::new(); m.len() }",
            "macro_rules! format { () => { 1 } }\nmacro_rules! println { () => { 2 } }\nstruct String;\nstruct Vec;\nenum Option { Some, None }\nenum Result { Ok, Err }",
            "mod std { }\nmod io { }\npub mod driver { }\nstatic CASES: i64 = 1;",
            "impl Drop for Holder { fn drop(&mut self) {} }\nstruct Holder;\nimpl std::fmt::Display for Line { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, \"x\") } }",
            "// the last line is a comment",
        ]
        for extra in rust:
            with self.subTest(language="rust", extra=extra):
                self.assertEqual(self.failed("rust", SOLUTIONS["rust"] + "\n" + extra), [], self.result)
        texts = {
            "deny": "#![deny(warnings)]\n#![forbid(unsafe_code)]\n" + SOLUTIONS["rust"] + "\nfn unused() {}\n",
            "crate path": changed("rust", "-> Basket {", "-> crate::Basket {"),
            "private": SOLUTIONS["rust"].replace("pub ", ""),
            "no derive for a type": changed("rust", "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\npub struct Basket", "#[derive(Clone, Copy)]\npub struct Basket"),
            "tests that do not compile": SOLUTIONS["rust"].replace("90);", "true);"),
        }
        for name, text in texts.items():
            with self.subTest(language="rust", name=name):
                self.assertEqual(self.failed("rust", text), [], self.result)
        python = [
            "\n".join(f"def {n}(): return 1" for n in [*names, "main", "leave", "put", "setup", "getattr_"]),
            "def isinstance(a, b): return False\ndef str(x): return ''",
            "import sys\nsys.stdout = None",
            "if __name__ == '__main__':\n    raise SystemExit(1)",
            "import os, json, typing, collections\nfrom math import *\nos.write = json.dumps = None",
            "import atexit\natexit.register(lambda: print('bye'))",
        ]
        for extra in python:
            with self.subTest(language="python", extra=extra):
                self.assertEqual(self.failed("python", SOLUTIONS["python"] + "\n" + extra), [], self.result)
        self.assertEqual(self.failed("python", "from __future__ import annotations\n" + SOLUTIONS["python"]), [])
        self.assertEqual(self.failed("python", changed("python", "basket.used += 1\n    return basket", "basket.used += 1\n    return Basket(tuple(basket.lines), basket.used)")), [])
        vet = [
            # `out` is a local of the solution, so a function with this name is an error in Vet.
            "\n".join(f"fn {n}() -> Int {{\n  return 1;\n}}" for n in names if n != "out"),
            'fn main()\n  effects Console\n{\n  print("main // \\" main"); // main\n}\nfn other()\n  effects Console\n{\n  main();\n}',
            "struct Driver {\n  main: Int,\n}\nenum Shape {\n  Food,\n}\nerror Bad {\n  Food,\n}",
            "// the last line is a comment",
        ]
        for extra in vet:
            with self.subTest(language="vet", extra=extra):
                self.assertEqual(self.failed("vet", SOLUTIONS["vet"] + "\n" + extra), [], self.result)

    def test_output_of_the_program_is_not_a_result(self):
        rust = in_add("rust", '    print!("3\\n4 "); println!("\\nk 3 stop"); print!("no line end");\n')
        python = in_add("python", '    print("3\\n4", end=" ")\n    import sys; sys.stderr.write("x")\n')
        vet = changed("vet", "-> Basket\n  requires", "-> Basket\n  effects Console\n  requires")
        vet = vet.replace(ADD["vet"], ADD["vet"] + '  print("3");\n  print(4);\n')
        for language, program in (("rust", rust), ("python", python), ("vet", vet)):
            self.assertEqual(self.failed(language, program), [], language)
        # Much more than the limit for the output of a program of the model.
        self.assertEqual(self.failed("python", in_add("python", "    print('x' * 3_000_000)\n")), [])

    def test_a_stop_is_a_failure_of_one_case(self):
        """Case 4 stops: `add` with a full basket. Each case before and after it still counts."""
        stops = {
            "rust": [
                ('panic!("full {}", 1)', "full 1"),
                ("std::process::exit(0)", "exit code 0"),
                ("std::process::abort()", "exit code -6"),
                ("again(1); fn again(n: i64) -> i64 { if n == 0 { 0 } else { again(n + 1) + 1 } }", "stack"),
                ("let big = i64::MAX - basket.used + 3; let _ = big + 1", "overflow"),
            ],
            "python": [
                ("raise ValueError('full')", "ValueError: full"),
                ("import sys; sys.exit()", "SystemExit"),
                ("import os; os._exit(3)", "exit code 3"),
                ("basket.lines[3]", "IndexError"),
                ("return None", "AttributeError"),
                ("return Basket(basket.lines[:2], 3)", "a list of 3 elements"),
                ("return Basket(basket.lines, 3.5)", "3.5"),
                ("return Basket(basket.lines, float('nan'))", "ValueError"),
            ],
            "vet": [("let x = basket.lines[basket.used]", "R003"), ("let x = 1 / (basket.used - 3)", "R002")],
        }
        head = {"rust": "    if basket.used == 3 {{ {}; }}\n", "python": "    if basket.used == 3:\n        {}\n", "vet": "  if basket.used == 3 {{\n    {};\n  }}\n"}
        for language, cases in stops.items():
            for code, text in cases:
                with self.subTest(language=language, code=code):
                    self.assertEqual(self.failed(language, in_add(language, head[language].format(code))), [4])
                    self.assertIn(text, self.result["failed"][0]["stop"])

    def test_a_contract_that_is_too_strict_is_a_failure(self):
        program = changed("vet", "  requires is_line(line)\n", "  requires is_line(line)\n  requires basket.used < 3\n")
        self.assertEqual(self.failed("vet", program), [4])
        self.assertIn("R012", self.result["failed"][0]["stop"])

    def test_an_endless_case_does_not_hide_the_others(self):
        loops = {
            "rust": "    while basket.used == 3 {}\n",
            "python": "    while basket.used == 3: pass\n",
            "vet": "  while basket.used == 3 {\n  }\n",
        }
        for language, code in loops.items():
            with self.subTest(language=language), mock.patch.object(grade, "CASE_LIMIT", 2):
                self.assertEqual(self.failed(language, in_add(language, code)), [4])
                self.assertIn("no result after 2 seconds", self.result["failed"][0]["stop"])

    def test_many_slow_cases_are_not_too_slow(self):
        with mock.patch.object(grade, "CASE_LIMIT", 2):
            self.assertEqual(self.failed("python", in_add("python", "    import time; time.sleep(1.1)\n")), [])
        self.assertGreater(self.result["restarts"], 0)

    def test_limits_for_restarts(self):
        program = changed("vet", "  requires is_basket(basket)\n", "  requires is_basket(basket) && basket.used > 3\n")
        with mock.patch.object(grade, "MAX_RESTARTS", 2):
            result = grade.grade("vet", program, TASK)
        self.assertEqual((result["failed_cases"], result["not_run"], result["is_limit_reached"]), (3, 5, True))
        self.assertFalse(grade.is_clean(result))
        with mock.patch.multiple(grade, CASE_LIMIT=1, MAX_LATE=1):
            result = grade.grade("python", in_add("python", "    while True: pass\n"), TASK)
        self.assertEqual((result["failed_cases"], result["not_run"], result["is_limit_reached"]), (1, 4, True))

    def test_endless_import(self):
        with mock.patch.object(grade, "CASE_LIMIT", 1):
            result = grade.grade("python", "while True: pass", TASK)
        self.assertIn("the import of the file did not end", result["problem"])

    def test_equal_values_of_python(self):
        """`1 == True` in Python, so a test of the model would not see a difference."""
        program = changed("python", "return any(", "return int(any(").replace("[: basket.used])\n\n\ndef test", "[: basket.used]))\n\n\ndef test")
        self.assertEqual(self.failed("python", program), [])
        self.assertEqual(self.failed("python", changed("python", "    return result\n", "    return result / 1\n")), [])
        for name in ("fractions.Fraction", "decimal.Decimal", "complex"):
            with self.subTest(name=name):
                code = "    import decimal, fractions\n    return {}(result){}\n"
                self.assertEqual(self.failed("python", changed("python", "    return result\n", code.format(name, ""))), [])
                # Case 0 has the result 0, and half of it is equal to it.
                half = changed("python", "    return result\n", code.format(name, " / 2 + result % 2"))
                self.assertEqual(self.failed("python", half), [1, 2])
        self.assertEqual(self.failed("python", changed("python", "    return result\n", "    return str(result)\n")), [0, 1, 2])

    def test_contracts_count_without_pub(self):
        """Native Vet checks the contracts of `pub` functions only."""
        strict = changed("vet", "  requires is_line(line)\n", "  requires is_line(line)\n  requires basket.used < 3\n")
        forms = {
            "pub": strict,
            "no pub": strict.replace("pub fn add", "fn add"),
            "comment inside": strict.replace("pub fn add", "fn // pub fn add\n  add"),
            "pub on its own line": strict.replace("pub fn add", "pub // fn add\nfn add"),
        }
        for name, program in forms.items():
            with self.subTest(name=name):
                self.assertEqual(self.failed("vet", program), [4], self.result)
                self.assertIn("R012", self.result["failed"][0]["stop"])
        self.assertEqual(self.failed("vet", SOLUTIONS["vet"].replace("pub fn", "fn")), [])

    def test_only_the_functions_of_the_task_become_pub(self):
        text = '// fn add(\nfn add(n: Int) {\n  print("fn add \\" fn add"); // fn add\n  add(1);\n}\nfn adder() {\n}\npub fn total() {\n}\n'
        want = text.replace("\nfn add(", "\npub fn add(")
        self.assertEqual(grade.with_pub(text, TASK), want)
        self.assertEqual(grade.with_pub(want, TASK), want)

    def test_what_a_pub_function_shows_becomes_pub(self):
        """Rule C023. `is_small` is needed through `is_ok`, and `half` only in the body."""
        text = (
            "const LOW = 1;\nenum Kind {\n  A,\n}\nstruct Item {\n  kind: Kind,\n}\nerror Bad {\n  Low,\n}\n"
            "fn half(n: Int) -> Int {\n  return n / 2;\n}\nfn is_small(n: Int) -> Bool {\n  return n < 9;\n}\n"
            "fn is_ok(n: Int) -> Bool\n  requires is_small(n)\n{\n  return n > LOW;\n}\n"
            "fn add(n: Int, item: Item) -> Int\n  errors Bad\n  requires is_ok(n)\n  ensures result == half(n)\n{\n  return half(n);\n}\n"
        )
        got = grade.with_pub(text, TASK)
        want = text
        for name in ("const LOW", "enum Kind", "struct Item", "error Bad", "fn is_small", "fn is_ok", "fn add"):
            want = want.replace(name, "pub " + name)
        self.assertEqual(got, want)
        self.assertEqual(grade.with_pub(got, TASK), got)

    def test_a_flood_of_output_blames_no_other_case(self):
        """Python only sees a failed write when the file is full, so its exit code is no help."""
        with mock.patch.object(grade, "OUTPUT_LIMIT", 1_000_000):
            self.assertEqual(self.failed("python", in_add("python", "    print('x' * 600_000)\n")), [])
            self.assertGreater(self.result["restarts"], 0)
            endless = in_add("python", "    while basket.used == 3: print('x' * 1000)\n")
            self.assertEqual(self.failed("python", endless), [4])
            self.assertEqual(self.result["failed"][0]["stop"], "too much output")


class Tasks(unittest.TestCase):
    def setUp(self):
        place = tempfile.TemporaryDirectory()
        self.addCleanup(place.cleanup)
        self.folder = Path(place.name).resolve() / "basket"
        shutil.copytree(FIXTURES / "basket", self.folder)

    def verify(self):
        text = io.StringIO()
        with contextlib.redirect_stdout(text):
            code = bugs.main(["verify", str(self.folder)])
        return code, text.getvalue()

    def change(self, file, edit):
        data = json.loads((self.folder / file).read_text())
        edit(data)
        (self.folder / file).write_text(json.dumps(data))

    def test_verify(self):
        code, text = self.verify()
        self.assertEqual((code, text.count("signatures in"), text.count("8 of 8 cases are correct")), (0, 3, 3), text)
        self.change("cases.json", lambda c: c[1].update(expected=1))
        code, text = self.verify()
        self.assertEqual((code, text.count("7 of 8 cases")), (1, 3), text)
        self.assertIn("is 1090\n  expected 1", text)

    def test_wrong_files_are_named(self):
        def value(new):
            return lambda c: c[0].update(args=[c[0]["args"][0], new])

        changes = [
            ("cases.json", value(True), "case 0, percent_off: true is not of the type"),
            ("cases.json", value(2**63), "is not of the type"),
            ("cases.json", lambda c: c[0]["args"][0]["lines"].pop(), "case 0, basket.lines"),
            ("cases.json", lambda c: c[0]["args"][0]["lines"][1].update(kind="Toy"), 'basket.lines[1].kind: "Toy"'),
            ("cases.json", lambda c: c[0].update(function="x"), "no function `x`"),
            ("cases.json", lambda c: c.__delitem__(slice(6, None)), "no case for has_kind"),
            ("interface.json", lambda i: i["functions"][0]["params"][1].update(name="yield"), "`yield` is reserved"),
            ("interface.json", lambda i: i["functions"][0].update(result="Float"), 'unknown type "Float"'),
            ("interface.json", lambda i: i["structs"][0]["fields"][0].update(type="Basket"), "contains itself"),
        ]
        for file, edit, message in changes:
            with self.subTest(message=message):
                before = (self.folder / file).read_text()
                self.change(file, edit)
                code, text = self.verify()
                self.assertEqual(code, 1)
                self.assertIn(message, text)
                (self.folder / file).write_text(before)

    def test_nested_arrays_and_the_limits_of_an_integer(self):
        self.change("interface.json", lambda i: i["functions"].append({
            "name": "flip", "params": [{"name": "grid", "type": {"array": {"array": "Int", "length": 2}, "length": 2}}],
            "result": {"array": {"array": "Int", "length": 2}, "length": 2}}))
        low, high = -(2**63), 2**63 - 1
        self.change("cases.json", lambda c: c.append({"function": "flip", "args": [[[low, high], [0, 1]]], "expected": [[0, 1], [low, high]]}))
        ends = {
            "py": "\ndef flip(grid):\n    return grid[::-1]\n",
            "rs": "\npub fn flip(grid: [[i64; 2]; 2]) -> [[i64; 2]; 2] { [grid[1], grid[0]] }\n",
            "vet": "\npub fn flip(grid: [[Int; 2]; 2]) -> [[Int; 2]; 2] {\n  return [grid[1], grid[0]];\n}\n",
        }
        for extension, end in ends.items():
            file = self.folder / f"solution.{extension}"
            file.write_text(file.read_text() + end)
        code, text = self.verify()
        self.assertEqual((code, text.count("9 of 9 cases are correct")), (0, 3), text)
        self.assertIn("# grid: always 2 lists of 2 elements", grade.signatures("python", grade.Task(self.folder)))


if __name__ == "__main__":
    unittest.main()
