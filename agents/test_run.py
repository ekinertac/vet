"""Tests for `agents/run.py`, without a call to a real model.

The fake model below has the interface of `claude -p`. It returns fixed programs and logs
what it receives, so the tests can also check what a real model would read. The tests of
the sandbox run programs that try to do harm.

Run: python3 agents/test_run.py   (needs macOS, `rustc` and `target/release/vet`)
Faster: `python3 agents/run_tests.py` runs this file and `test_bugs.py` with 4 tests at once.
`cargo test` runs a quick part of the checks of the Vet files, in `tests/agents.rs`.
Depends on: `agents/run.py`, `agents/tasks/`, `agents/solutions/`.
"""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run

# argv[1] is a folder with `replies.json`: a list of replies for each language. A reply is a
# program, or a dict: `hidden` events come first, `result` replaces fields of the result,
# `hang` waits for an interrupt ("deaf" ignores it, "retry" says first that the API failed).
# The events have the form that the real command printed against a local mock of the API.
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
first = system.splitlines()[0]
# Only the first line: the Vet reference at the end says "as in Rust" too.
language = next(k for k, v in {"python": "in Python 3.", "rust": "in Rust.", "vet": "in Vet."}.items() if v in first)
def out(event):
    print(json.dumps(event), flush=True)
for n, line in enumerate(sys.stdin):
    with open(folder / (language + ".log"), "a") as log:
        log.write(json.dumps({"system": system, "text": json.loads(line)["message"]["content"], "flags": flags}) + "\n")
    out({"type": "system", "subtype": "init", "model": model, "tools": ["StructuredOutput"], "mcp_servers": [], **setup.get("init", {})})
    replies = setup[language]
    reply = replies[min(n, len(replies) - 1)]
    if not isinstance(reply, dict):
        reply = {"program": reply}
    program = reply.get("program")
    for event in reply.get("hidden", []):
        out(event)
    if "hang" in reply:
        if reply["hang"] == "retry":
            out({"type": "system", "subtype": "api_retry", "error_status": 529})
        stop = json.loads(next(sys.stdin))
        assert stop["request"]["subtype"] == "interrupt"
        if reply["hang"] == "deaf":
            next(sys.stdin)
        reply["result"] = {"subtype": "error_during_execution", "is_error": True, "terminal_reason": "aborted_streaming"}
    used ={"inputTokens": 10 * (n + 1), "outputTokens": 5 * (n + 1), "cacheReadInputTokens": 100 * (n + 1), "cacheCreationInputTokens": 1}
    result = {"type": "result", "subtype": "success", "is_error": False, "total_cost_usd": 0.5 * (n + 1), "modelUsage": {model: used}}
    out(result | reply.get("result", {}) | ({} if program is None else {"structured_output": {"program": program}}))
'''
ASKED_AGAIN = {"type": "user", "isSynthetic": True, "message": {"role": "user", "content": [{"type": "text", "text": "You MUST call the tool"}]}}
WRONG_SHAPE = {"type": "user", "message": {"role": "user", "content": [{"type": "tool_result", "is_error": True, "content": "x"}]}}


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
        lines = {
            "python": "`python3 -I main.py`",
            "rust": "`rustc --edition 2021 -C overflow-checks=on main.rs`, then `./main`",
            "vet": "`vet check main.vet`, then `vet run main.vet`",
        }
        for language, text in zip(run.LANGUAGES, (python, rust, vet)):
            self.assertIn(f"with these commands: {lines[language]}.", text)
        self.assertEqual(python.replace("Python 3", "Rust").replace(lines["python"], lines["rust"]), rust)
        start, _, rest = vet.partition("\n\nVet is a new language.")
        self.assertEqual(start, rust.replace("Rust", "Vet").replace(lines["rust"], lines["vet"]))
        self.assertTrue(rest.endswith((run.ROOT / "docs" / "reference.md").read_text()))

    def test_commands_in_the_prompt_are_the_ones_that_run(self):
        for language, extension in (("python", "py"), ("vet", "vet")):
            runs = run.run_program(language, solution("01", extension))
            self.assertEqual([r["command"] for r in runs], run.COMMANDS[language])
        runs = run.run_program("rust", "fn main() {}")
        self.assertEqual([r["command"] for r in runs], run.COMMANDS["rust"])

    def test_continues_after_a_stop(self):
        replies = {"python": [solution("01", "py")]}
        self.start(replies, "--task", "01", "--language", "python")
        code, text = self.start(replies, "--tasks", "01,02", "--language", "python")
        self.assertIn("1 sessions to run, 1 have a result already", text)
        self.assertEqual(code, 0)

    def test_old_conditions_stop_the_run(self):
        replies = {"python": [solution("01", "py")], "vet": [solution("01", "vet")]}
        only = ("--tasks", "01", "--language", "python", "--language", "vet")
        self.start(replies, *only)
        text = (run.TASKS / "01" / "task.md").read_text()
        with mock.patch.object(run, "HARNESS", run.HARNESS + 1):
            code, printed = self.start(replies, *only)
            self.assertIn("other conditions", self.start(replies, "--summary")[1])
        self.assertEqual(code, 1)
        for name in ("01-python.json", "01-vet.json"):
            self.assertIn(name, printed)
            self.assertTrue((self.folder / "results" / "fake" / name).exists())
        # The reference is a condition of the Vet sessions only.
        prompt = run.system_prompt
        with mock.patch.object(run, "system_prompt", lambda k: prompt(k) + ("x" if k == "vet" else "")):
            code, printed = self.start(replies, *only)
        self.assertEqual((code, "01-python.json" in printed, "01-vet.json" in printed), (1, False, True))
        self.assertEqual(self.start(replies, *only)[0], 0)
        self.assertNotIn("other conditions", self.start(replies, "--summary")[1])
        self.assertEqual(text, (run.TASKS / "01" / "task.md").read_text())

    def test_each_condition_changes_the_hash(self):
        base = run.conditions("1.0", "m", "01", "vet")
        self.assertEqual(base, run.conditions("1.0", "m", "01", "vet"))
        self.assertNotEqual(base, run.conditions("1.1", "m", "01", "vet"))
        self.assertNotEqual(base, run.conditions("1.0", "n", "01", "vet"))
        self.assertNotEqual(base, run.conditions("1.0", "m", "02", "vet"))
        other = self.folder / "tasks" / "01"
        other.mkdir(parents=True)
        (other / "task.md").write_text((run.TASKS / "01" / "task.md").read_text())
        (other / "expected.txt").write_text("another output\n")
        with mock.patch.object(run, "TASKS", self.folder / "tasks"):
            self.assertNotEqual(base, run.conditions("1.0", "m", "01", "vet"))
        (self.folder / "vet").write_text("another binary")
        with mock.patch.object(run, "VET", self.folder / "vet"):
            self.assertNotEqual(base, run.conditions("1.0", "m", "01", "vet"))

    def test_clang_is_a_condition_of_vet_only(self):
        """Vet programs are built with the Clang of `compiler_environment`."""
        def hashes():
            run.tool_version.cache_clear()
            return {k: run.conditions("1.0", "m", "01", k) for k in run.LANGUAGES}

        self.addCleanup(run.tool_version.cache_clear)
        base = hashes()
        clang = self.folder / "clang"
        clang.write_text("#!/bin/sh\necho another clang\n")
        clang.chmod(0o755)
        real = run.compiler_environment()
        with mock.patch.object(run, "compiler_environment", lambda: real | {"PATH": f"{self.folder}:{real['PATH']}"}):
            other = hashes()
        self.assertEqual([k for k in base if base[k] != other[k]], ["vet"])

    def test_version_of_the_model_command_is_a_condition(self):
        only = ("--tasks", "01", "--language", "python")
        replies = {"python": [solution("01", "py")]}
        self.assertEqual(self.start(replies, *only)[0], 0)
        self.assertEqual(self.start(replies, *only)[0], 0)
        code, text = self.start(replies | {"version": "1.1"}, *only)
        self.assertEqual((code, "other conditions" in text), (1, True), text)
        self.assertIn("other conditions", self.start(replies | {"version": "1.1"}, "--summary")[1])
        # The table can also be read where the command is not installed.
        text = io.StringIO()
        with contextlib.redirect_stdout(text):
            code = run.main(["--model-command", str(self.folder / "missing"), "--results", str(self.folder / "results"), "--model", "fake", "--summary"])
        self.assertEqual((code, "1/1" in text.getvalue()), (0, True))

    def test_summary_ignores_the_folder_with_old_results(self):
        self.start({"python": [solution("01", "py")]}, "--tasks", "01", "--language", "python")
        old = self.folder / "results" / "old"
        old.mkdir()
        (old / "02-python.json").write_text((self.folder / "results" / "fake" / "01-python.json").read_text())
        self.assertIn("1/1", self.start({}, "--summary")[1])

    def test_replies_without_a_program_are_failed_attempts(self):
        good = solution("01", "py")
        # Two replies that `claude` answered itself, one that ended without a program, one good.
        replies = [{"hidden": [ASKED_AGAIN, WRONG_SHAPE], "program": "print(1)"}, None, good]
        code, text = self.start({"python": replies}, "--tasks", "01", "--language", "python")
        self.assertEqual(code, 0, text)
        got = self.record("01-python")
        self.assertEqual((got["attempts"], got["is_solved"], got["cost_usd"]), (5, True, 1.5))
        self.assertEqual([a.get("failure") for a in got["programs"]], ["no program", "no program", None, "no program", None])
        self.assertIn("no program", self.log("python")[2]["text"])
        row = next(line for line in text.splitlines() if line.startswith("python"))
        self.assertEqual(row.split()[1:7], ["1/1", "0", "5", "3", "0", "331"])

    def test_no_program_after_the_last_attempt_counts(self):
        late = {"hidden": [ASKED_AGAIN] * 10, "program": solution("01", "py")}
        self.start({"python": [late]}, "--tasks", "01", "--language", "python")
        got = self.record("01-python")
        self.assertEqual((got["attempts"], got["is_solved"]), (10, False))

    def test_failures_of_the_model_that_look_like_errors(self):
        good = solution("01", "py")
        cases = [
            # (reply, failed attempts): the five wrong replies are all in the hidden events.
            ({"hidden": [WRONG_SHAPE] * 5, "result": {"is_error": True, "subtype": "error_max_structured_output_retries"}}, 5),
            ({"hidden": [{"type": "assistant", "error": "max_output_tokens"}], "result": {"is_error": True}}, 1),
            ({"result": {"is_error": True, "stop_reason": "refusal"}}, 1),
        ]
        for n, (reply, failed) in enumerate(cases, 1):
            code, text = self.start({"python": [reply, good]}, "--tasks", f"{n:02}", "--language", "python")
            self.assertEqual(code, 0, text)
            programs = self.record(f"{n:02}-python")["programs"]
            self.assertEqual([a.get("failure") for a in programs][: failed + 1], ["no program"] * failed + [None])

    def test_errors_of_the_api_are_harness_errors(self):
        for reply in (
            {"result": {"is_error": True, "api_error_status": 401, "result": "login"}},
            {"hidden": [{"type": "assistant", "error": "rate_limit"}], "result": {"is_error": True, "result": "usage limit"}},
            {"hidden": [{"type": "assistant", "error": "unknown"}], "result": {"is_error": True, "result": "connection"}},
        ):
            code, text = self.start({"python": [reply]}, "--tasks", "01", "--language", "python")
            self.assertEqual(code, 1)
            self.assertIn("harness error", text)
            self.assertFalse((self.folder / "results" / "fake" / "01-python.json").exists())

    def test_slow_reply_is_a_failed_attempt(self):
        good = solution("01", "py")
        with mock.patch.multiple(run, REPLY_LIMIT=0.5, INTERRUPT_LIMIT=1):
            code, text = self.start({"python": [{"hang": "yes"}, good]}, "--tasks", "01", "--language", "python")
            self.assertEqual(code, 0, text)
            got = self.record("01-python")
            self.assertEqual([a.get("failure") for a in got["programs"]], ["too slow", None])
            self.assertTrue(got["is_solved"])
            self.assertEqual(got["cost_usd"], 1.0)
            # A process that does not react is stopped, and the session ends as not solved.
            code, text = self.start({"python": ["print(1)", {"hang": "deaf"}]}, "--tasks", "02", "--language", "python")
            self.assertEqual(code, 0, text)
            got = self.record("02-python")
            self.assertEqual((got["attempts"], got["is_solved"], got["cost_usd"]), (2, False, 0.5))
            # The model is not slow when the API does not answer.
            code, text = self.start({"python": [{"hang": "retry"}]}, "--tasks", "03", "--language", "python")
            self.assertEqual(code, 1)
            self.assertIn("harness error", text)

    def test_summary_names_the_limits_of_the_numbers(self):
        # Correct output, but `vet check` finds an overflow in a function that nothing calls.
        extra = "\nfn twice(n: Int) -> Int {\n  return n * 2000000000000;\n}\n"
        code, text = self.start({"vet": [solution("01", "vet") + extra]}, "--tasks", "01", "--language", "vet")
        self.assertEqual(code, 0, text)
        self.assertIn("1 of 1 correct Vet programs still had errors from `vet check`", text)
        self.assertIn("about 5,500 more input tokens", text)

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
        # A folder that exists in every checkout. A missing folder would give another error.
        target = run.ROOT / "agents" / "sandbox-escape"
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

    def test_no_read_in_the_folders_of_other_sessions(self):
        """Sessions run at the same time, and the folder of a grading has the hidden inputs."""
        with tempfile.TemporaryDirectory(prefix="agent-grade-") as other:
            secret = Path(other).resolve() / "driver.json"
            secret.write_text("hidden")
            got = self.python(f"print(open({str(secret)!r}).read())")
            self.assertIn("PermissionError", got["stderr"])
            got = self.python(f"import os\nprint(os.listdir({str(secret.parent.parent)!r}))")
            self.assertIn("PermissionError", got["stderr"])
            rust = f'fn main() {{ println!("{{:?}}", std::fs::read_to_string("{secret}")); }}'
            self.assertIn("PermissionDenied", run.run_program("rust", rust)[-1]["stdout"])
            # A compiler can put a file into the program or into a message.
            rust = f'fn main() {{ println!("{{}}", include_str!("{secret}")); }}'
            (got,) = run.run_program("rust", rust)
            self.assertIn("Operation not permitted", got["stderr"])

    def test_no_network(self):
        got = self.python("import socket\nsocket.create_connection(('1.1.1.1', 53), 3)")
        self.assertIn("PermissionError", got["stderr"])

    def test_endless_program_is_stopped(self):
        start = time.time()
        with mock.patch.object(run, "COMMAND_LIMIT", 2):
            got = self.python("import os\nprint(os.getpid(), flush=True)\nwhile True: pass")
            self.assertIn("stopped after 2 seconds", run.feedback([got]))
        self.assertTrue(got["is_late"])
        self.assertLess(time.time() - start, 10)
        with self.assertRaises(ProcessLookupError):
            os.kill(int(got["stdout"]), 0)

    def test_no_children(self):
        # A child could leave the process group with `setsid` and live after the time limit.
        # The child here would end by itself after two seconds.
        child = "import os, time\nif os.fork() == 0:\n    os.setsid()\n    time.sleep(2)\n"
        others = ["import os\nos.posix_spawn('/bin/sleep', ['sleep', '2'], {})", "import subprocess\nsubprocess.run(['/bin/sleep', '2'])"]
        for program in (child, *others):
            self.assertIn("PermissionError", self.python(program)["stderr"], program)
        rust = 'fn main() { println!("{:?}", std::process::Command::new("/bin/sleep").arg("2").status()); }'
        self.assertIn("PermissionDenied", run.run_program("rust", rust)[-1]["stdout"])

    def test_no_signal_to_other_processes(self):
        with subprocess.Popen(["sleep", "30"]) as other:
            try:
                got = self.python(f"import os\nos.kill({other.pid}, 15)")
                self.assertIn("PermissionError", got["stderr"])
                self.assertIsNone(other.poll())
            finally:
                other.kill()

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
