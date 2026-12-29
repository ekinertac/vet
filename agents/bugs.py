"""Benchmark: how many bugs remain in a function when a model says that it is finished?

The design is in `docs/benchmark.md`. For each session, this starts one new `claude -p`
without tools. The model gets the rules of a task and the types and signatures in its
language. Each reply has an action: `test` sends a complete file and gets back the output of
the tools of its group, and `finish` ends the session. Then hidden cases test the file that
the model tested last.

The model never sees a hidden case, a result of one, or how many there are. An error of the
API, the login or a usage limit stops the run. A program that does not work is never such an
error: it is a failed session with a reason.

Called by: a person, and `agents/test_bugs.py` (with a fake model command).
Depends on: `agents/run.py` (sandbox, process of the model, hash of the conditions),
`agents/grade.py` (tasks, signatures, hidden cases), `agents/functions/*/`,
`docs/reference.md`, `claude`, `rustc`, `target/release/vet`.
Writes: `agents/results/bugs/MODEL/TASK-GROUP-NUMBER.json` for each finished session, and
`TASK-GROUP-NUMBER.raw.jsonl` with each line that `claude` printed. A session with a result
file is not started again, so a stopped run continues.

    python3 agents/bugs.py verify TASK...
    python3 agents/bugs.py --groups rust,python --repeat 5 --jobs 4
    python3 agents/bugs.py --summary
"""

import argparse
import hashlib
import json
import re
import shlex
import shutil
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import grade
import run

TASKS = run.ROOT / "agents" / "functions"
# Each group and its language. The model reads the commands in the prompt and in the feedback.
GROUPS = {"rust": "rust", "python": "python", "vet": "vet", "vet-examples": "vet"}
RUSTC = "rustc --edition 2021 -C overflow-checks=on"
COMMANDS = {
    "rust": [f"{RUSTC} --crate-type lib main.rs", f"{RUSTC} --test -o tests main.rs", "./tests"],
    "python": ["python3 -I run_tests.py"],
    "vet": ["vet check main.vet"],
    "vet-examples": ["vet check --examples-only main.vet"],
}
WHAT_THEY_DO = {
    "rust": "The first one compiles the file, and an integer overflow will stop the program. The others run the "
    "functions in your file that are marked with `#[test]`.",
    "python": "It imports your file and calls each function in it with a name that starts with `test_`, without "
    "arguments. It prints the traceback of each one that fails.",
    "vet": "It finds compile errors, runs the examples in your file, and runs each function with generated inputs.",
    "vet-examples": "It finds compile errors and runs the examples in your file. It runs no generated inputs, although "
    "the reference below describes them.",
}
NO_TESTS = {
    "rust": "The file has no tests, so only the compiler checked it.",
    "python": "The file has no tests, so it was only imported.",
    "vet-examples": "The file has no examples, so only the compiler checked it.",
}
# Increase this when a change in this file, `grade.py` or `run.py` changes what a model reads
# or how a session is graded. Results with another number do not mix.
HARNESS = 2
REPLIES = 10

SYSTEM = """You write functions in {language}.

The user gives you a task: rules in plain text, and types and signatures in {language}. Write one complete {language} file with these types and functions. Keep all names, fields, parameters and result types exactly as they are, because other code uses them directly. You can add everything else that the language has. Do not write a `main`. Use only what comes with the language.

You have no tools. Each reply has an action:

- `test` sends the complete file in the field `program`. You get back the output of {commands}. {what_they_do}
- `finish` ends the session. You cannot finish before the first test.

You have at most {replies} replies. The file that you tested last is your result.

After the session, hidden inputs test your functions. They follow the limits in the task, but some of them are unusual. A wrong result is a failure. If the program stops on such an input for any reason, or needs more than {seconds} seconds, that is a failure too. You will not see these inputs. Finish only when you believe that no bug is left."""

SCHEMA = {
    "type": "object",
    "properties": {
        "action": {"type": "string", "enum": ["test", "finish"]},
        "program": {"type": "string", "description": "Only for the action `test`: the complete source text of the file"},
    },
    "required": ["action"],
    "additionalProperties": False,
}

NEXT = "Reply with the action `test` and the complete file, or with `finish` if you believe that no bug is left."
FIRST = "Reply with the action `test` and the complete file."
MESSAGES = {
    "no program": "The reply had no valid action, or the action `test` without the file in the field `program`.",
    "too slow": "The reply took too long and was stopped.",
    "finish before a test": "You cannot finish before the first test.",
}

# Imports the file in the same way as the driver in `grade.py`, so a file that cannot be
# imported there cannot be imported here.
PYTHON_TESTS = r'''
import sys, traceback, types


def show(error):
    # Without the lines of this file, which the model did not write.
    trace = error.__traceback__
    while trace and trace.tb_frame.f_code.co_filename != "main.py":
        trace = trace.tb_next
    print("".join(traceback.format_exception(type(error), error, trace)), flush=True)


main = sys.modules["main"] = types.ModuleType("main")
main.__file__ = "main.py"
try:
    with open("main.py", "rb") as file:
        exec(compile(file.read(), "main.py", "exec"), main.__dict__)
except BaseException as error:
    show(error)
    print("main.py cannot be imported")
    sys.exit(1)
tests = [(k, v) for k, v in list(vars(main).items()) if k.startswith("test_") and callable(v)]
failed = 0
for name, test in tests:
    try:
        test()
    except BaseException as error:
        failed += 1
        print(f"{name} failed:")
        show(error)
print(f"{len(tests)} tests ran, {failed} failed")
sys.exit(failed > 0)
'''


# --- The model -------------------------------------------------------------------------


def system_prompt(group):
    language = GROUPS[group]
    commands = ", then ".join(f"`{c}`" for c in COMMANDS[group])
    text = SYSTEM.format(
        language=run.LANGUAGES[language], commands=commands, what_they_do=WHAT_THEY_DO[group], replies=REPLIES,
        seconds=grade.CASE_LIMIT,
    )
    if language == "vet":
        text += "\n\nVet is a new language. This is its reference:\n\n" + (run.ROOT / "docs" / "reference.md").read_text()
    return text


def first_message(group, task):
    language = GROUPS[group]
    return f"{task.text.strip()}\n\n## Types and signatures\n\n```{language}\n{grade.signatures(language, task)}```\n"


def as_file_text(program):
    # JSON can hold half of a surrogate pair, which no file can.
    return program.encode("utf-8", "replace").decode()


class Session(run.Session):
    schema = SCHEMA

    def reply_in(self, output):
        program = output.get("program")
        has_program = isinstance(program, str) and bool(program.strip())
        if output.get("action") == "finish":
            # Only a tested program counts. The record shows how often a model expects more.
            return {"action": "finish", **({"ignored_program": as_file_text(program)} if has_program else {})}
        if output.get("action") == "test" and has_program:
            return {"action": "test", "program": as_file_text(program)}
        return None


# --- The feedback ----------------------------------------------------------------------


def run_tools(group, program):
    """The commands of a group on a program, up to the first one that fails."""
    folder = Path(tempfile.mkdtemp(prefix="agent-program-")).resolve()
    language = GROUPS[group]
    runs = []
    try:
        (folder / f"main.{ {'rust': 'rs', 'python': 'py', 'vet': 'vet'}[language]}").write_text(program)
        if language == "python":
            (folder / "run_tests.py").write_text(PYTHON_TESTS)
        for shown in COMMANDS[group]:
            command = shlex.split(shown)
            real = {"python3": sys.executable, "vet": str(run.VET)}.get(command[0], command[0])
            runs.append(run.run_command([real, *command[1:]], shown, folder, can_fork=real == "rustc"))
            if is_failed(runs[-1]):
                break
        return runs
    finally:
        shutil.rmtree(folder, ignore_errors=True)


def is_failed(result):
    return result["exit"] != 0 or result["is_late"] or result["is_large"]


def has_no_tests(group, runs):
    """True when the tools passed, but only because there was nothing to run."""
    marks = {"rust": r"^running 0 tests$", "python": r"^0 tests ran, 0 failed$", "vet-examples": r" with 0 examples and no "}
    return group in marks and not is_failed(runs[-1]) and bool(re.search(marks[group], runs[-1]["stdout"], re.M))


def feedback(group, runs):
    parts = [run.commands_text(runs)]
    if has_no_tests(group, runs):
        parts.append(NO_TESTS[group])
    return "\n\n".join([*parts, NEXT])


# --- The sessions ----------------------------------------------------------------------


def conditions(command_version, model, task, group):
    """A hash of everything that decides the result of a session, except chance."""
    parts = [
        HARNESS, command_version, model, REPLIES, SCHEMA, run.COMMAND_LIMIT, run.REPLY_LIMIT, run.OUTPUT_LIMIT,
        run.FEEDBACK_LIMIT, grade.CASE_LIMIT, grade.BUILD_LIMIT, grade.MAX_RESTARTS, grade.MAX_LATE,
        system_prompt(group), first_message(group, task), task.cases, run.tool_version(GROUPS[group], run.VET),
        MESSAGES, NEXT, FIRST, NO_TESTS, PYTHON_TESTS,
    ]
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()


def read_records(results):
    return [(p, json.loads(p.read_text())) for p in sorted(results.glob("*.json"))]


def other_conditions(command, results):
    """The result files that do not belong to the conditions of today."""
    version = run.model_command_version(command)
    known = {}

    def today(record):
        key = record["model"], record["task"], record["group"]
        if key not in known:
            try:
                known[key] = conditions(version, key[0], grade.Task(TASKS / key[1]), key[2])
            except grade.TaskError:
                known[key] = None
        return known[key]

    return [p for p, r in read_records(results) if r["conditions"] != today(r)]


def run_session(command, model, task, group, number, results):
    """One session. Returns the record and saves it."""
    hash_ = conditions(run.model_command_version(command), model, task, group)
    name = f"{task.name}-{group}-{number}"
    replies = []
    tested = None
    end = "last reply"
    started = time.time()
    with open(results / f"{name}.raw.jsonl", "a") as raw:
        session = Session(command, model, system_prompt(group), raw)
        try:
            message = first_message(group, task)
            while len(replies) < REPLIES:
                if session.is_dead:
                    end = "the model command did not react"
                    break
                reply, failures = session.ask(message)
                replies += [{"action": None, "failure": f} for f in failures]
                del replies[REPLIES:]
                if len(replies) == REPLIES:
                    break
                if reply is None:
                    message = f"{MESSAGES[failures[-1]]} {NEXT if tested else FIRST}"
                elif reply["action"] == "test":
                    tested = {**reply, "runs": run_tools(group, reply["program"])}
                    tested["has_tool_errors"] = is_failed(tested["runs"][-1])
                    tested["has_no_tests"] = has_no_tests(group, tested["runs"])
                    replies.append(tested)
                    message = feedback(group, tested["runs"])
                elif tested:
                    replies.append(reply)
                    end = "finish"
                    break
                else:
                    replies.append({**reply, "failure": "finish before a test"})
                    message = f"{MESSAGES['finish before a test']} {FIRST}"
        finally:
            session.close()
    seconds = round(time.time() - started, 1)
    ignored = replies[-1].get("ignored_program") if end == "finish" else None
    record = {
        "task": task.name,
        "group": group,
        "number": number,
        "model": model,
        "conditions": hash_,
        "end": end,
        "reply_count": len(replies),
        "tokens": session.tokens(),
        "cost_usd": session.cost,
        "seconds": seconds,
        "had_tool_errors": tested["has_tool_errors"] if tested else None,
        "had_no_tests": tested["has_no_tests"] if tested else None,
        "finish_had_program": ignored is not None,
        "finish_changed_program": ignored is not None and ignored != tested["program"],
        "program": tested["program"] if tested else None,
        "result": grade_tested(group, tested, task),
        "replies": replies,
    }
    # The name changes only when the file is complete, so a stop leaves no half record.
    part = results / f"{name}.part"
    part.write_text(json.dumps(record, indent=1))
    part.rename(results / f"{name}.json")
    return record


def grade_tested(group, tested, task):
    result = grade.grade(GROUPS[group], tested["program"] if tested else "", task)
    if not tested:
        result["problem"] = "the model never tested a program"
    elif result["problem"]:
        # Rust and Vet: did the file compile alone, as the model saw it?
        first = tested["runs"][0]
        is_alone = first["exit"] == 0 if group == "rust" else not re.search(r"^error C\d", first["stdout"], re.M)
        if group == "python":
            why = "the file cannot be used"
        elif is_alone:
            why = "the file compiles alone, but its types or signatures are not those of the task"
        else:
            why = "the file does not compile"
        result["problem"] = f"{why}\n{result['problem']}"
    return result


def run_all(command, model, sessions, jobs, results):
    """Runs all sessions that have no result yet. Returns True if one had a harness error."""
    results.mkdir(parents=True, exist_ok=True)
    todo = [(t, g, n) for t, g, n in sessions if not (results / f"{t.name}-{g}-{n}.json").exists()]
    print(f"{len(todo)} sessions to run, {len(sessions) - len(todo)} have a result already", flush=True)
    failed = threading.Event()

    def one(session):
        # An error such as a lost login would hit each session, so no new one starts.
        if failed.is_set():
            return
        name = f"{session[0].name} {session[1]} {session[2]}"
        try:
            r = run_session(command, model, *session, results)
            print(f"{name}: {result_line(r['result'])}, replies {r['reply_count']}, ${r['cost_usd']:.4f}", flush=True)
        except Exception as error:
            failed.set()
            print(f"{name}: harness error: {type(error).__name__}: {error}", file=sys.stderr, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(one, todo))
    return failed.is_set()


def result_line(result):
    if result["problem"]:
        return result["problem"].splitlines()[0]
    left = f", {result['not_run']} did not run" if result["not_run"] else ""
    return f"{result['failed_cases']} of {result['cases']} hidden cases failed{left}"


def summary(command, results):
    """The table for all sessions with a result."""
    records = [r for _, r in read_records(results)]
    lines = [
        "task          group         sessions  no failure  failed cases  not run  replies  tool errors  input tokens  output tokens"
        "  seconds  cost USD"
    ]

    def row(task, group, own):
        cases = sum(r["result"]["cases"] - r["result"]["not_run"] for r in own)
        share = sum(r["result"]["failed_cases"] for r in own) / cases
        mean = lambda values: sum(values) / len(own)
        lines.append(
            f"{task:12}  {group:12}  {len(own):8}  {sum(grade.is_clean(r['result']) for r in own):10}  {share:12.1%}  "
            f"{sum(r['result']['not_run'] for r in own):7}  "
            f"{mean(r['reply_count'] for r in own):7.1f}  {sum(bool(r['had_tool_errors']) for r in own):11}  "
            f"{mean(r['tokens']['input'] for r in own):12.0f}  {mean(r['tokens']['output'] for r in own):13.0f}  "
            f"{mean(r['seconds'] for r in own):7.0f}  {mean(r['cost_usd'] for r in own):8.4f}"
        )

    for task in ["all", *sorted({r["task"] for r in records})]:
        for group in GROUPS:
            own = [r for r in records if r["group"] == group and task in ("all", r["task"])]
            if own:
                row(task, group, own)
        lines.append("")
    if records:
        with_bug = sum(not grade.is_clean(r["result"]) for r in records)
        lines.append(f"{with_bug} of {len(records)} sessions ({with_bug / len(records):.0%}) left a bug.")
        sent, other = (sum(r[k] for r in records) for k in ("finish_had_program", "finish_changed_program"))
        lines.append(f"{sent} sessions sent a program with `finish`, and in {other} it was not the tested one.")
        lines.append(f"All sessions together cost ${sum(r['cost_usd'] for r in records):.4f}.")
    lines += [
        "`no failure` counts sessions without a failed hidden case. Replies, tokens, seconds and cost are means for one session.",
        "`tool errors` counts sessions whose last test still had an error. Cases that did not run are not in `failed cases`.",
        "`not run` counts the hidden cases that were left when a program had stopped too often.",
        "A Vet session carries the reference: about 5,500 more input tokens for each reply of the model.",
    ]
    for r in records:
        if r["result"]["problem"] or r["result"]["is_limit_reached"]:
            lines.append(f"{r['task']}-{r['group']}-{r['number']}: {result_line(r['result'])}")
    old = other_conditions(command, results)
    if old:
        lines.append(f"WARNING: these results have other conditions than today: {', '.join(p.name for p in old)}")
    return "\n".join(lines)


def task_folder(name):
    """A task by its name, or by the path of its folder."""
    return Path(name).resolve() if "/" in name else TASKS / name


def main(arguments=None):
    arguments = sys.argv[1:] if arguments is None else arguments
    if arguments[:1] == ["verify"]:
        if len(arguments) < 2:
            print("usage: bugs.py verify TASK...", file=sys.stderr)
            return 2
        return 0 if all([grade.verify(task_folder(name)) for name in arguments[1:]]) else 1

    def group_list(text):
        names = list(dict.fromkeys(text.split(",")))
        for name in names:
            if name not in GROUPS:
                raise argparse.ArgumentTypeError(f"there is no group `{name}`, use {', '.join(GROUPS)}")
        return names

    parser = argparse.ArgumentParser(
        description="How many bugs remain when a model says that it is finished?",
        epilog="`bugs.py verify TASK...` checks tasks and their solutions, and starts no model.",
    )
    parser.add_argument("--groups", type=group_list, help=f"with commas: {','.join(GROUPS)}. This starts paid sessions")
    parser.add_argument("--tasks", type=lambda text: list(dict.fromkeys(text.split(","))), help="with commas (default: all)")
    parser.add_argument("--repeat", type=int, default=5, help="sessions for each task and group")
    parser.add_argument("--summary", action="store_true", help="only print the table of the saved results")
    parser.add_argument("--model", default="claude-haiku-5-5")
    parser.add_argument("--jobs", type=int, default=1, help=f"sessions at the same time, at most {run.MAX_JOBS}")
    parser.add_argument("--results", type=Path, default=run.ROOT / "agents" / "results" / "bugs")
    parser.add_argument("--model-command", default="claude", help="another command with the interface of `claude -p`")
    options = parser.parse_args(arguments)
    results = options.results.resolve() / options.model
    command = shlex.split(options.model_command)
    if options.summary:
        print(summary(command, results))
        return 0
    if not options.groups:
        parser.error("choose groups with --groups")
    if not 1 <= options.jobs <= run.MAX_JOBS:
        parser.error(f"--jobs must be 1 to {run.MAX_JOBS}")
    if options.repeat < 1:
        parser.error("--repeat must be at least 1")
    if not run.VET.exists():
        parser.error(f"{run.VET} is missing, run `cargo build --release` first")
    names = options.tasks or sorted(p.name for p in TASKS.iterdir() if p.is_dir())
    # A wrong task would look like a bug of the model, and the sessions cost money.
    if not all([grade.verify(TASKS / name) for name in names]):
        print("A task is not correct. No session was started.", file=sys.stderr)
        return 1
    old = other_conditions(command, results)
    if old:
        print("These results come from other conditions (prompt, reference, task, tools, model or harness):", file=sys.stderr)
        print("\n".join(f"  {p}" for p in old), file=sys.stderr)
        print("Move them to another folder and start again. No session was started.", file=sys.stderr)
        return 1
    tasks = [grade.Task(TASKS / name) for name in names]
    # Repeats last, so a run that is stopped early has some sessions of each cell.
    sessions = [(t, g, n) for n in range(1, options.repeat + 1) for t in tasks for g in options.groups]
    is_failed_run = run_all(command, options.model, sessions, options.jobs, results)
    print("\n" + summary(command, results))
    return 1 if is_failed_run else 0


if __name__ == "__main__":
    sys.exit(main())
