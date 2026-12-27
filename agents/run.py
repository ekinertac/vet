"""Benchmark: one model solves the same tasks in Vet, Rust and Python.

For each task and language, this starts one new `claude -p` session. The model has no
tools. It returns one complete program per attempt, this file compiles and runs it, and
the model gets back what the tools of that language print, at most 10 times. The expected
output never reaches the model.

Programs come from a model, so they run only in a new temporary folder inside the macOS
sandbox: no network, no writes outside that folder, no reads in the home folder, a time
limit and an output limit.

Called by: a person, and `agents/test_run.py` (with a fake model command).
Depends on: `claude`, `rustc`, `sandbox-exec`, `target/release/vet` (run
`cargo build --release` first), `docs/reference.md`, `agents/tasks/*/`.
Writes: `agents/results/MODEL/TASK-LANGUAGE.json` for each finished session and
`TASK-LANGUAGE.raw.jsonl` with each line that `claude` printed. Git ignores both. A
session with a result file is not started again, so a stopped run continues.

    python3 agents/run.py --task 01 --language python
    python3 agents/run.py --all --jobs 4
    python3 agents/run.py --summary
"""

import argparse
import functools
import json
import os
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TASKS = ROOT / "agents" / "tasks"
VET = ROOT / "target" / "release" / "vet"
LANGUAGES = {"python": "Python 3", "rust": "Rust", "vet": "Vet"}
ATTEMPTS = 10
MAX_JOBS = 4
# Seconds for one command, such as `rustc` or the program.
COMMAND_LIMIT = 30
# Seconds for one reply of the model.
REPLY_LIMIT = 900
# A program that prints more than this has failed. The model sees the first part only.
OUTPUT_LIMIT = 1_000_000
FEEDBACK_LIMIT = 20_000

SYSTEM = """You write programs in {language}.

The user gives you a task. Return the source text of one complete {language} program in one file that prints the result of the task to standard output. The program gets no input. Use only what comes with the language.

You have no tools, so you cannot run the program. It is compiled and run for you. If the result is not correct, you get the messages of the tools and the output of your program. Then return the complete corrected program. You have at most {attempts} attempts."""

SCHEMA = {
    "type": "object",
    "properties": {"program": {"type": "string", "description": "The complete source text of the program"}},
    "required": ["program"],
    "additionalProperties": False,
}


class HarnessError(Exception):
    """The benchmark itself failed. This is never an attempt of the model."""


# --- The model -------------------------------------------------------------------------


def system_prompt(language):
    text = SYSTEM.format(language=LANGUAGES[language], attempts=ATTEMPTS)
    if language == "vet":
        text += "\n\nVet is a new language. This is its reference:\n\n" + (ROOT / "docs" / "reference.md").read_text()
    return text


def model_environment():
    """Only what `claude` needs to start and to log in.

    The environment of a person who uses Claude Code has many settings that change a
    session, so a copy of it would not be a clean start.
    """
    keep = ("HOME", "PATH", "USER", "LOGNAME", "LANG", "TMPDIR", "CLAUDE_CONFIG_DIR")
    env = {name: os.environ[name] for name in keep if name in os.environ}
    return env | {"CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1", "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1"}


def check_clean(event, model):
    """Stops when the session has anything from the setup of the user."""
    extra = [t for t in event.get("tools", []) if t != "StructuredOutput"]
    extra += event.get("mcp_servers", []) + event.get("skills", []) + event.get("slash_commands", [])
    extra += [p for p in event.get("plugins", []) if p.get("path") != "builtin"]
    if extra:
        raise HarnessError(f"the session is not clean, it has {extra}")
    if event.get("model") != model:
        raise HarnessError(f"the session uses the model {event.get('model')}, not {model}")


class Session:
    """One conversation with the model, in one `claude` process."""

    def __init__(self, command, model, system, raw_file):
        self.model = model
        self.raw = raw_file
        self.folder = tempfile.mkdtemp(prefix="agent-session-")
        self.usage = {}
        self.cost = 0.0
        self.is_checked = False
        flags = ["-p", "--model", model, "--system-prompt", system, "--json-schema", json.dumps(SCHEMA)]
        flags += ["--safe-mode", "--setting-sources", "", "--strict-mcp-config", "--tools", "", "--no-chrome"]
        flags += ["--disable-slash-commands", "--no-session-persistence", "--verbose"]
        flags += ["--input-format", "stream-json", "--output-format", "stream-json"]
        self.process = subprocess.Popen(
            command + flags, cwd=self.folder, env=model_environment(), text=True,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )

    def ask(self, text):
        """Sends one message and returns the program of the reply."""
        timer = threading.Timer(REPLY_LIMIT, self.process.kill)
        timer.start()
        try:
            message = {"type": "user", "message": {"role": "user", "content": text}}
            self.process.stdin.write(json.dumps(message) + "\n")
            self.process.stdin.flush()
            return self.read_reply()
        except BrokenPipeError:
            raise HarnessError(f"the model command stopped: {self.process.stdout.read()[-2000:]}") from None
        finally:
            timer.cancel()

    def read_reply(self):
        last = ""
        for line in self.process.stdout:
            self.raw.write(line)
            self.raw.flush()
            last = line
            try:
                event = json.loads(line)
            except json.JSONDecodeError:
                continue
            if event.get("type") == "system" and event.get("subtype") == "init":
                check_clean(event, self.model)
                self.is_checked = True
            elif event.get("type") == "result":
                return self.read_result(event)
        raise HarnessError(f"the model command stopped without a result: {last[-2000:]}")

    def read_result(self, event):
        # Both values are totals of the process, so the last ones count.
        self.usage = event.get("modelUsage", {})
        self.cost = event.get("total_cost_usd", 0.0)
        program = (event.get("structured_output") or {}).get("program")
        if event.get("is_error") or not isinstance(program, str):
            raise HarnessError(f"no program in the reply: {event.get('subtype')}: {str(event.get('result'))[:2000]}")
        if not self.is_checked:
            raise HarnessError("the model command did not say how the session started")
        if set(self.usage) != {self.model}:
            raise HarnessError(f"other models than {self.model} replied: {sorted(self.usage)}")
        return program

    def tokens(self):
        used = self.usage.get(self.model, {})
        fresh, written, read = (
            used.get(k, 0) for k in ("inputTokens", "cacheCreationInputTokens", "cacheReadInputTokens")
        )
        return {
            "input": fresh + written + read,
            "input_cache_written": written,
            "input_cache_read": read,
            "output": used.get("outputTokens", 0),
        }

    def close(self):
        self.process.kill()
        self.process.communicate()
        shutil.rmtree(self.folder, ignore_errors=True)


# --- The programs ----------------------------------------------------------------------


def sandbox_profile(folder):
    # The home folder holds keys, and the output of a program goes back to the model. So a
    # program can read nothing there, except the tools that run it.
    home = Path.home().resolve()
    tools = [f'(subpath "{Path(sys.base_prefix).resolve()}")', f'(literal "{VET}")']
    return "\n".join([
        "(version 1)",
        "(allow default)",
        "(deny network*)",
        "(deny file-write*)",
        f'(allow file-write* (subpath "{folder}") (literal "/dev/null"))',
        f'(deny file-read-data (subpath "{home}"))',
        f'(allow file-read-data (subpath "{folder}") {" ".join(tools)})',
    ])


@functools.cache
def compiler_environment():
    """The real compiler and its SDK. `/usr/bin/cc` only looks them up with `xcrun`, which
    writes a cache outside the folder. In the sandbox, that puts warnings into the output of
    `rustc`, and the model would read them as messages about its program."""
    find = lambda *what: subprocess.run(["xcrun", *what], capture_output=True, text=True, check=True).stdout.strip()
    return {
        "PATH": f"{Path(find('-f', 'clang')).parent}:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin",
        "SDKROOT": find("--show-sdk-path"),
    }


def run_command(command, shown, folder):
    """Runs one command in the sandbox. `shown` is how the model sees the command."""
    # A file and not a pipe holds the output: `ulimit` stops a program that floods it, and
    # a child that stays alive cannot block the reader.
    # shortcut: no limit for memory or the number of processes, because macOS has none for
    # one process group. The time limit is short, which is enough for these small tasks.
    blocks = OUTPUT_LIMIT * 20 // 512
    limited = ["/bin/sh", "-c", f'ulimit -f {blocks}; exec "$@"', "sh", *command]
    env = compiler_environment() | {"HOME": str(folder), "TMPDIR": str(folder), "LANG": "en_US.UTF-8"}
    is_late = False
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        process = subprocess.Popen(
            ["/usr/bin/sandbox-exec", "-p", sandbox_profile(folder), *limited], cwd=folder, env=env,
            stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True,
        )
        try:
            process.wait(COMMAND_LIMIT)
        except subprocess.TimeoutExpired:
            is_late = True
        try:
            # Also stops children that the program left behind.
            os.killpg(process.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        process.wait()
        texts = []
        is_large = False
        for file in (out, err):
            is_large |= file.seek(0, os.SEEK_END) > OUTPUT_LIMIT
            file.seek(0)
            texts.append(file.read(OUTPUT_LIMIT).decode("utf-8", "replace"))
    return {
        "command": shown,
        "exit": process.returncode,
        "stdout": texts[0],
        "stderr": texts[1],
        "is_late": is_late,
        "is_large": is_large,
    }


def run_program(language, program):
    """Compiles and runs a program. The last run decides if the program is correct."""
    folder = Path(tempfile.mkdtemp(prefix="agent-program-")).resolve()
    try:
        if language == "python":
            (folder / "main.py").write_text(program)
            return [run_command([sys.executable, "-I", "main.py"], "python3 main.py", folder)]
        if language == "rust":
            (folder / "main.rs").write_text(program)
            build = "rustc --edition 2021 -C overflow-checks=on main.rs"
            runs = [run_command(shlex.split(build), build, folder)]
            return runs + [run_command(["./main"], "./main", folder)] if runs[0]["exit"] == 0 else runs
        (folder / "main.vet").write_text(program)
        runs = [run_command([str(VET), "check", "main.vet"], "vet check main.vet", folder)]
        # A program with compile errors cannot run, and `vet run` would only repeat them. A
        # program with other errors can still be correct for the task, so it runs.
        if "error C" in runs[0]["stdout"]:
            return runs
        return runs + [run_command([str(VET), "run", "main.vet"], "vet run main.vet", folder)]
    finally:
        shutil.rmtree(folder, ignore_errors=True)


def is_correct(runs, expected):
    """The same rule for each language: the last command is the program, it ends with exit
    code 0, and it prints the expected text. Only space at the end can differ."""
    last = runs[-1]
    is_program = not last["command"].startswith(("rustc", "vet check"))
    is_complete = last["exit"] == 0 and not last["is_late"] and not last["is_large"]
    return is_program and is_complete and last["stdout"].rstrip() == expected.rstrip()


def feedback(runs):
    """What the model reads after a wrong attempt. It says nothing about the expected output."""
    parts = []
    for run in runs:
        text = run["stdout"] + run["stderr"]
        if len(text) > FEEDBACK_LIMIT:
            text = text[:FEEDBACK_LIMIT] + "\n(the rest is cut off)"
        end = f"(exit code {run['exit']})"
        if run["is_late"]:
            end = f"(stopped after {COMMAND_LIMIT} seconds)"
        elif run["is_large"]:
            end = "(too much output)"
        parts.append(f"$ {run['command']}\n{text.rstrip()}\n{end}")
    intro = "The program is not correct."
    if runs[-1]["exit"] == 0 and not runs[-1]["is_late"] and not runs[-1]["is_large"]:
        intro = "The program ran, but its output is not the correct result of the task."
    return "\n\n".join([intro, *parts, "Return the complete corrected program."])


# --- The benchmark ---------------------------------------------------------------------


def run_session(command, model, task, language, results):
    """One task in one language. Returns the record and saves it."""
    text = (TASKS / task / "task.md").read_text()
    expected = (TASKS / task / "expected.txt").read_text()
    attempts = []
    started = time.time()
    with open(results / f"{task}-{language}.raw.jsonl", "a") as raw:
        session = Session(command, model, system_prompt(language), raw)
        try:
            message = text
            while len(attempts) < ATTEMPTS:
                program = session.ask(message)
                runs = run_program(language, program)
                attempts.append({"program": program, "is_correct": is_correct(runs, expected), "runs": runs})
                if attempts[-1]["is_correct"]:
                    break
                message = feedback(runs)
        finally:
            session.close()
    record = {
        "task": task,
        "language": language,
        "model": model,
        "is_solved": attempts[-1]["is_correct"],
        "attempts": len(attempts),
        "tokens": session.tokens(),
        "cost_usd": session.cost,
        "seconds": round(time.time() - started, 1),
        "programs": attempts,
    }
    # The name changes only when the file is complete, so a stop leaves no half record.
    part = results / f"{task}-{language}.part"
    part.write_text(json.dumps(record, indent=1))
    part.rename(results / f"{task}-{language}.json")
    return record


def run_all(command, model, pairs, jobs, results):
    """Runs all sessions that have no result yet. Returns the number of harness errors."""
    results.mkdir(parents=True, exist_ok=True)
    todo = [p for p in pairs if not (results / f"{p[0]}-{p[1]}.json").exists()]
    print(f"{len(todo)} sessions to run, {len(pairs) - len(todo)} have a result already", flush=True)
    failed = threading.Event()

    def one(pair):
        # An error such as a lost login would hit each session, so no new one starts.
        if failed.is_set():
            return
        try:
            r = run_session(command, model, *pair, results)
            state = "solved" if r["is_solved"] else "not solved"
            print(f"{r['task']} {r['language']}: {state}, attempts {r['attempts']}, ${r['cost_usd']:.4f}", flush=True)
        except Exception as error:
            failed.set()
            print(f"{pair[0]} {pair[1]}: harness error: {error}", file=sys.stderr, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(one, todo))
    return failed.is_set()


def summary(results):
    """The table for all sessions with a result."""
    records = [json.loads(p.read_text()) for p in sorted(results.glob("*.json"))]
    lines = ["language  solved  first try  attempts  input tokens  output tokens  cost USD"]
    for language in LANGUAGES:
        own = [r for r in records if r["language"] == language]
        if own:
            solved = sum(r["is_solved"] for r in own)
            first = sum(r["is_solved"] and r["attempts"] == 1 for r in own)
            attempts = sum(r["attempts"] for r in own)
            tokens = [sum(r["tokens"][k] for r in own) for k in ("input", "output")]
            cost = sum(r["cost_usd"] for r in own)
            lines.append(
                f"{language:8}  {f'{solved}/{len(own)}':>6}  {first:9}  {attempts:8}  {tokens[0]:12}  {tokens[1]:13}  {cost:8.4f}"
            )
    lines += ["", "attempts per task (x = not solved)", "task  " + "  ".join(f"{name:>6}" for name in LANGUAGES)]
    for task in sorted({r["task"] for r in records}):
        cells = []
        for language in LANGUAGES:
            r = next((r for r in records if (r["task"], r["language"]) == (task, language)), None)
            cells.append("-" if r is None else str(r["attempts"]) if r["is_solved"] else "x")
        lines.append(f"{task:4}  " + "  ".join(f"{c:>6}" for c in cells))
    return "\n".join(lines)


def main(arguments=None):
    all_tasks = sorted(p.name for p in TASKS.iterdir() if p.is_dir())
    parser = argparse.ArgumentParser(description="One model solves the same tasks in Vet, Rust and Python.")
    parser.add_argument("--task", action="append", choices=all_tasks, help="a task number, can be repeated")
    parser.add_argument("--language", action="append", choices=list(LANGUAGES), help="can be repeated (default: all)")
    parser.add_argument("--all", action="store_true", help="run all tasks: this starts 60 paid model sessions")
    parser.add_argument("--summary", action="store_true", help="only print the table of the saved results")
    parser.add_argument("--model", default="claude-haiku-5-5")
    parser.add_argument("--jobs", type=int, default=1, help=f"sessions at the same time, at most {MAX_JOBS}")
    parser.add_argument("--results", type=Path, default=ROOT / "agents" / "results")
    parser.add_argument("--model-command", default="claude", help="another command with the interface of `claude -p`")
    options = parser.parse_args(arguments)
    results = options.results.resolve() / options.model
    if options.summary:
        print(summary(results))
        return 0
    if not options.task and not options.all:
        parser.error("choose tasks with --task, or use --all")
    if not 1 <= options.jobs <= MAX_JOBS:
        parser.error(f"--jobs must be 1 to {MAX_JOBS}")
    if not VET.exists():
        parser.error(f"{VET} is missing, run `cargo build --release` first")
    pairs = [(t, name) for t in (all_tasks if options.all else options.task) for name in options.language or LANGUAGES]
    is_failed = run_all(shlex.split(options.model_command), options.model, pairs, options.jobs, results)
    print("\n" + summary(results))
    return 1 if is_failed else 0


if __name__ == "__main__":
    sys.exit(main())
