"""Benchmark: how many bugs remain in a function when a model says that it is finished?

The design is in `docs/benchmark.md`. This file has the command line and the sessions.

Called by: a person, and `agents/test_bugs.py`.
Depends on: `agents/grade.py` (tasks, signatures, drivers), `agents/run.py` (sandbox and
the process of the model), `agents/functions/*/`.

    python3 agents/bugs.py verify TASK
"""

import sys
from pathlib import Path

import grade
import run

TASKS = run.ROOT / "agents" / "functions"


def task_folder(name):
    """A task by its name, or by the path of its folder."""
    return Path(name).resolve() if "/" in name else TASKS / name


def main(arguments=None):
    arguments = sys.argv[1:] if arguments is None else arguments
    if len(arguments) < 2 or arguments[0] != "verify":
        print("usage: bugs.py verify TASK...", file=sys.stderr)
        return 2
    return 0 if all([grade.verify(task_folder(name)) for name in arguments[1:]]) else 1


if __name__ == "__main__":
    sys.exit(main())
