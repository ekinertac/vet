"""Runs `test_run.py` and `test_bugs.py` with several tests at the same time.

`python3 -m unittest` runs them one after the other and needs 85 s. Each test makes its own
folders, so they can run at the same time. This starts one `python3 -m unittest TEST` for
each test, a few at once, and prints the same kind of result. It runs every test that
`unittest` finds: nothing is left out, and a test is not changed.

Called by: a person. Depends on: `agents/test_run.py`, `agents/test_bugs.py`, `target/release/vet`
(run `cargo build --release` first), and what these tests need (macOS, `rustc`).

    python3 agents/run_tests.py            # 4 tests at the same time
    python3 agents/run_tests.py --jobs 2   # on a computer that is busy

A few tests stop a program after 1 to 3 seconds. A computer that is too busy can make them
fail without a fault. Then run again with fewer jobs.
"""

import argparse
import subprocess
import sys
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULES = ("test_run", "test_bugs")


def test_ids():
    """The id of each test, such as `test_bugs.Grading.test_verify`."""
    sys.path.insert(0, str(HERE))
    suite = unittest.defaultTestLoader.loadTestsFromNames(MODULES)
    found = []

    def walk(item):
        for part in item:
            walk(part) if isinstance(part, unittest.TestSuite) else found.append(part.id())

    walk(suite)
    return found


def run_one(test_id):
    started = time.time()
    done = subprocess.run([sys.executable, "-m", "unittest", test_id], cwd=HERE, capture_output=True, text=True)
    return test_id, done.returncode, done.stdout + done.stderr, time.time() - started


def main(arguments=None):
    parser = argparse.ArgumentParser(description="Runs the tests of the agent benchmark at the same time.")
    parser.add_argument("--jobs", type=int, default=4, help="tests at the same time (default: 4)")
    options = parser.parse_args(arguments)
    ids = test_ids()
    started = time.time()
    failed = []
    with ThreadPoolExecutor(max_workers=max(1, options.jobs)) as pool:
        for test_id, code, output, seconds in pool.map(run_one, ids):
            if code != 0:
                failed.append(test_id)
                print(f"FAIL {test_id} ({seconds:.1f} s)\n{output}", flush=True)
    print(f"Ran {len(ids)} tests in {time.time() - started:.1f} s, {len(failed)} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
