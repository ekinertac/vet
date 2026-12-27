"""Tests for `agents/run.py`, without a call to a real model.

The fake model below has the interface of `claude -p`. It returns fixed programs and logs
what it receives, so the tests can also check what a real model would read. The tests of
the sandbox run programs that try to do harm.

Run: python3 agents/test_run.py   (needs macOS, `rustc` and `target/release/vet`)
Depends on: `agents/run.py`, `agents/tasks/`, `agents/solutions/`.
"""

import contextlib
import io
import json
import os
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run

# argv[1] is a folder with `replies.json`: a list of programs for each language.
FAKE = r'''
import json, sys
from pathlib import Path
folder, flags = Path(sys.argv[1]), sys.argv[2:]
setup = json.loads((folder / "replies.json").read_text())
system = flags[flags.index("--system-prompt") + 1]
model = flags[flags.index("--model") + 1]
language = next(k for k, v in {"python": "in Python 3.", "rust": "in Rust.", "vet": "in Vet."}.items() if v in system)
def out(event):
    print(json.dumps(event), flush=True)
for n, line in enumerate(sys.stdin):
    with open(folder / (language + ".log"), "a") as log:
        log.write(json.dumps({"system": system, "text": json.loads(line)["message"]["content"], "flags": flags}) + "\n")
    out({"type": "system", "subtype": "init", "model": model, "tools": ["StructuredOutput"], "mcp_servers": [], **setup.get("init", {})})
    replies = setup[language]
    program = replies[min(n, len(replies) - 1)]
    used = {"inputTokens": 10 * (n + 1), "outputTokens": 5 * (n + 1), "cacheReadInputTokens": 100 * (n + 1), "cacheCreationInputTokens": 1}
    result = {"type": "result", "subtype": "success", "is_error": False, "total_cost_usd": 0.5 * (n + 1), "modelUsage": {model: used}}
    out(result | ({} if program is None else {"structured_output": {"program": program}}))
'''


def solution(task, extension):
    return (run.ROOT / "agents" / "solutions" / f"{task}.{extension}").read_text()


class Benchmark(unittest.TestCase):
    def setUp(self):
        place = tempfile.TemporaryDirectory()
        self.addCleanup(place.cleanup)
        self.folder = Path(place.name).resolve()
        (self.folder / "fake.py").write_text(FAKE)

    def start(self, replies, *arguments):
        (self.folder / "replies.json").write_text(json.dumps(replies))
        command = f"{sys.executable} {self.folder / 'fake.py'} {self.folder}"
        text = io.StringIO()
        with contextlib.redirect_stdout(text), contextlib.redirect_stderr(text):
            code = run.main(["--model-command", command, "--results", str(self.folder / "results"), "--model", "fake", *arguments])
        return code, text.getvalue()

    def record(self, name):
        return json.loads((self.folder / "results" / "fake" / f"{name}.json").read_text())

    def log(self, language):
        file = self.folder / f"{language}.log"
        return [json.loads(line) for line in file.read_text().splitlines()] if file.exists() else []

    def test_three_languages(self):
        rust = 'fn main() { println!("39\\n191\\n6"); }'
        replies = {
            "python": ["print(1)", "print(1 / 0)", solution("01", "py")],
            "rust": ["fn main() { let x: i32 = true; }", rust],
            "vet": ["fn main() {", solution("01", "vet")],
        }
        code, text = self.start(replies, "--task", "01", "--jobs", "3")
        self.assertEqual(code, 0, text)
        got = {k: self.record(f"01-{k}") for k in run.LANGUAGES}
        self.assertEqual({k: r["attempts"] for k, r in got.items()}, {"python": 3, "rust": 2, "vet": 2})
        self.assertTrue(all(r["is_solved"] for r in got.values()))
        # The totals of the last reply count, not the sum of the totals.
        self.assertEqual(got["python"]["cost_usd"], 1.5)
        self.assertEqual(got["python"]["tokens"]["input"], 30 + 300 + 1)
        self.assertEqual(got["python"]["tokens"]["output"], 15)
        self.assertEqual([p["program"] for p in got["rust"]["programs"]], replies["rust"])
        python, rust_, vet = (self.log(k) for k in run.LANGUAGES)
        self.assertIn("its output is not the correct result", python[1]["text"])
        self.assertIn("ZeroDivisionError", python[2]["text"])
        self.assertIn("error[E0308]", rust_[1]["text"])
        self.assertIn("error C001", vet[1]["text"])
        # Each session starts with the task text only.
        for log in (python, rust_, vet):
            self.assertEqual(log[0]["text"], (run.TASKS / "01" / "task.md").read_text())

    def test_model_never_sees_the_expected_output(self):
        self.start({k: [p] for k, p in {"python": "print(7)", "rust": "x", "vet": "x"}.items()}, "--task", "14")
        expected = (run.TASKS / "14" / "expected.txt").read_text().split()
        for language in run.LANGUAGES:
            log = self.log(language)
            self.assertEqual(len(log), run.ATTEMPTS)
            self.assertFalse(self.record(f"14-{language}")["is_solved"])
            everything = json.dumps(log)
            self.assertNotIn(expected[0], everything)
            self.assertNotIn("expected.txt", everything)

    def test_prompts_differ_only_in_the_language(self):
        python, rust, vet = (run.system_prompt(k) for k in run.LANGUAGES)
        self.assertEqual(python.replace("Python 3", "Rust"), rust)
        start, _, rest = vet.partition("\n\nVet is a new language.")
        self.assertEqual(start, rust.replace("Rust", "Vet"))
        self.assertTrue(rest.endswith((run.ROOT / "docs" / "reference.md").read_text()))

    def test_continues_after_a_stop(self):
        replies = {"python": [solution("01", "py")]}
        self.start(replies, "--task", "01", "--language", "python")
        code, text = self.start(replies, "--task", "01", "--task", "02", "--language", "python")
        self.assertIn("1 sessions to run, 1 have a result already", text)
        self.assertEqual(code, 0)

    def test_reply_without_a_program_is_a_harness_error(self):
        code, text = self.start({"python": [None]}, "--task", "01", "--language", "python")
        self.assertEqual(code, 1)
        self.assertIn("no program in the reply", text)
        self.assertFalse((self.folder / "results" / "fake" / "01-python.json").exists())

    def test_session_with_a_user_setup_is_refused(self):
        for extra in ({"tools": ["Bash"]}, {"mcp_servers": [{"name": "x"}]}, {"skills": ["x"]}, {"model": "other"},
                      {"plugins": [{"name": "x", "path": "/x"}]}):
            code, text = self.start({"init": extra, "python": ["print(1)"]}, "--task", "01", "--language", "python")
            self.assertEqual(code, 1, extra)
            self.assertIn("harness error: the session", text)

    def test_full_run_needs_a_flag(self):
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            run.main([])

    def test_flags_skip_no_permissions(self):
        self.start({"python": ["print(1)"]}, "--task", "01", "--language", "python")
        flags = " ".join(self.log("python")[0]["flags"])
        self.assertNotIn("skip-permissions", flags)
        self.assertNotIn("bypass", flags)


class Sandbox(unittest.TestCase):
    def python(self, program):
        (result,) = run.run_program("python", program)
        return result

    def test_no_write_outside(self):
        target = run.ROOT / ".scratchpad" / "sandbox-escape"
        other = Path(tempfile.gettempdir()).resolve() / "sandbox-escape"
        for path in (target, other):
            self.addCleanup(path.unlink, missing_ok=True)
            got = self.python(f"open({str(path)!r}, 'w').write('x')")
            self.assertIn("PermissionError", got["stderr"])
            self.assertFalse(path.exists())
        self.assertEqual(self.python("open('here', 'w').write('x'); print(open('here').read())")["stdout"], "x\n")

    def test_no_read_in_the_home_folder(self):
        got = self.python(f"print(open({str(run.TASKS / '01' / 'expected.txt')!r}).read())")
        self.assertIn("PermissionError", got["stderr"])

    def test_no_network(self):
        got = self.python("import socket\nsocket.create_connection(('1.1.1.1', 53), 3)")
        self.assertIn("PermissionError", got["stderr"])

    def test_endless_program_is_stopped(self):
        limit, run.COMMAND_LIMIT = run.COMMAND_LIMIT, 2
        self.addCleanup(setattr, run, "COMMAND_LIMIT", limit)
        start = time.time()
        # The child must stop too.
        got = self.python("import os\nif os.fork() == 0:\n    open('child', 'w').write(str(os.getpid()))\nprint(os.getpid(), flush=True)\nwhile True: pass")
        self.assertTrue(got["is_late"])
        self.assertLess(time.time() - start, 10)
        for pid in got["stdout"].split():
            with self.assertRaises(ProcessLookupError):
                os.kill(int(pid), 0)
        self.assertIn("stopped after 2 seconds", run.feedback([got]))

    def test_flood_is_stopped(self):
        got = self.python("while True: print('x' * 1000)")
        self.assertTrue(got["is_large"])
        self.assertFalse(got["is_late"])
        self.assertLessEqual(len(got["stdout"]), run.OUTPUT_LIMIT)
        self.assertLess(len(run.feedback([got])), run.FEEDBACK_LIMIT * 3)

    def test_sandbox_adds_no_messages(self):
        # The model would read them as messages about its program.
        programs = {
            "python": "print(1)",
            "rust": 'fn main() { println!("1"); }',
            "vet": "pub fn main()\n  effects Console\n{\n  print(1);\n}\n",
        }
        for language, program in programs.items():
            runs = run.run_program(language, program)
            self.assertEqual([r["stderr"] for r in runs], [""] * len(runs), language)
            self.assertEqual(runs[-1]["stdout"], "1\n")

    def test_rust_overflow_is_an_error(self):
        program = "fn main() { let mut x = 1i32; for _ in 0..40 { x *= 2; } println!(\"{x}\"); }"
        self.assertIn("overflow", run.run_program("rust", program)[-1]["stderr"])


class Tasks(unittest.TestCase):
    """Two solutions, written apart in two languages, agree with each expected output."""

    def test_solutions(self):
        tasks = sorted(p.name for p in run.TASKS.iterdir() if p.is_dir())
        self.assertEqual(tasks, [f"{n:02}" for n in range(1, 21)])
        for task in tasks:
            expected = (run.TASKS / task / "expected.txt").read_text()
            for language, extension in (("python", "py"), ("vet", "vet")):
                with self.subTest(task=task, language=language):
                    runs = run.run_program(language, solution(task, extension))
                    self.assertTrue(run.is_correct(runs, expected), run.feedback(runs))


if __name__ == "__main__":
    unittest.main()
