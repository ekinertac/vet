"""Creates cases.json, the hidden inputs of the task `clinic`, with a fixed seed.

Run it by hand after a change of the task: python3 inputs.py
The inputs follow the ranges in task.md. The expected results come from solution.py in this directory.
"""

import json
import random
from pathlib import Path

import solution

SEED = 20261229
URGENCIES = ["Low", "Normal", "High", "Emergency"]
UNUSED = (0, "Emergency", 1, 300)


def day(rows, closing=600, unused=UNUSED):
    """The arguments for a list of (arrival, urgency, treatment, patience)."""
    entries = [
        {"arrival": arrival, "urgency": urgency, "treatment": treatment, "patience": patience}
        for arrival, urgency, treatment, patience in rows + [unused] * (8 - len(rows))
    ]
    return [entries, len(rows), closing]


def unusual_days():
    yield day([])
    yield day([], 1)
    yield day([(0, "Low", 1, 0)], 1)
    yield day([(1, "Emergency", 1, 0)], 1)
    yield day([(600, "Emergency", 1, 0)], 600)
    yield day([(599, "Low", 180, 0)], 600)
    yield day([(0, "Emergency", 180, 0)] * 8)
    yield day([(0, "Normal", 15, 300)] * 8)
    # Around the end of the patience, and an emergency without patience.
    for wait in (29, 30, 31):
        yield day([(0, "High", 40, 0), (10, "Normal", 5, wait), (40, "High", 5, 0)])
        yield day([(0, "High", 40, 0), (10, "Emergency", 5, wait - 29)])
    # Around 30 and 60 minutes of waiting. Later arrivals have the higher urgency.
    for length in (39, 40, 41, 69, 70, 71):
        yield day([(0, "High", length, 0), (length - 5, "Normal", 7, 300), (10, "Low", 9, 300)])
        yield day([(0, "High", length, 0), (length - 5, "High", 7, 300), (10, "Low", 9, 300), (12, "Normal", 11, 300)])
        yield day([(0, "High", length, 0), (length, "High", 7, 300), (10, "Normal", 9, 300)])
    # A long wait never reaches an emergency.
    for length in (90, 91, 119, 120, 150):
        yield day([(0, "High", length, 0), (length, "Emergency", 7, 0), (0, "Low", 9, 300), (0, "Normal", 9, 300)])
    # Around 120 minutes of work, in one or more treatments.
    for length in (59, 60, 61):
        yield day([(0, "Normal", 60, 0), (0, "Normal", length, 300), (30, "Normal", 10, 300)])
    # Idle time around 15 minutes after 100 minutes of work, and in two parts.
    for gap in (0, 1, 14, 15, 16):
        yield day([(0, "Normal", 100, 0), (100 + gap, "Normal", 30, 0), (105 + gap, "Low", 10, 300)])
        yield day([(0, "Normal", 50, 0), (60, "Normal", 50, 0), (110 + gap, "Low", 25, 9), (111 + gap, "Low", 25, 100)])
    # An emergency around the end of the treatment that makes a break necessary.
    for arrival in (119, 120, 121, 134, 135, 136):
        yield day([(0, "Normal", 120, 0), (arrival, "Emergency", 20, 0), (100, "High", 10, 300)])
        yield day([(0, "Normal", 120, 0), (arrival, "Emergency", 20, 0), (arrival + 20, "Emergency", 5, 0), (130, "Low", 10, 300)])
        # The break begins although nobody waits.
        yield day([(0, "Normal", 120, 0), (arrival, "Normal", 20, 300), (arrival, "High", 110, 300), (arrival, "Low", 5, 300)])
    # Around the closing minute.
    for closing in (49, 50, 51):
        yield day([(0, "Normal", 50, 0), (10, "High", 10, 300), (49, "Emergency", 10, 0), (50, "Emergency", 10, 0)], closing)
        yield day([(closing, "Low", 5, 300), (50, "Low", 5, 300)], closing)
    # After closing: a break, emergencies in order, and nobody else.
    for closing in (110, 120, 121, 130, 140):
        yield day([(0, "Low", 120, 0), (5, "High", 9, 300), (125, "Emergency", 130, 0), (109, "Emergency", 9, 0), (126, "Emergency", 5, 0)], closing)
        yield day([(0, "Low", 120, 0), (5, "High", 9, 300), (125, "Emergency", 30, 0), (115, "Low", 9, 100)], closing)
    # Idle for 15 minutes exactly, then work that makes a break necessary only with the old sum.
    for work, urgency in ((105, "Low"), (110, "Normal"), (119, "High"), (70, "Emergency")):
        yield day([(0, urgency, work, 0), (work + 15, "Normal", 50, 0), (work + 20, urgency, 10, 300), (work + 30, "High", 5, 300)])
        yield day([(3, urgency, work, 0), (work + 17, "Normal", 50, 0), (work + 20, urgency, 10, 300), (work + 30, "High", 5, 300)])
    # The doctor is free, or a patient arrives, in the closing minute exactly.
    for closing in (1, 60, 135, 300):
        yield day([(closing, "High", 5, 300), (closing - 1, "Low", 1, 300), (closing - 1, "Normal", 1, 300)], closing)
        yield day([(0, "Emergency", min(closing, 180), 0), (0, "High", 10, 300), (0, "Emergency", 10, 0)], closing)
    # Nobody can be called because all have left. Then the doctor waits for the next one.
    yield day([(0, "Normal", 100, 0), (20, "Normal", 9, 30), (30, "Low", 9, 69), (118, "Low", 30, 0), (120, "Low", 5, 200)])


def random_day(rng):
    count = rng.choice([2, 3, 4, 5, 6, 7, 8, 8, 8])
    step = rng.choice([1, 5, 10, 15])
    longest = rng.choice([30, 60, 120, 180])
    spread = rng.choice([30, 120, 300, 600])
    rows = []
    for _ in range(count):
        arrival = rng.randint(0, spread // step) * step
        treatment = max(1, rng.randint(1, max(1, longest // step)) * step)
        patience = rng.choice([0, 30, 60, 120, 300, 300, rng.randint(0, 300)])
        rows.append((arrival, rng.choice(URGENCIES if rng.random() < 0.6 else URGENCIES[:2]), min(treatment, 180), patience))
    closing = rng.choice([600, 600, rng.randint(1, 600), min(600, spread + 60)])
    unused = (rng.randint(0, 600), rng.choice(URGENCIES), rng.randint(1, 180), rng.randint(0, 300))
    return day(rows, closing, unused)


def make_inputs(seed):
    """A list of (function, arguments), without the expected results."""
    rng = random.Random(seed)
    made = [("call_times", args) for args in unusual_days()]
    made += [("call_times", random_day(rng)) for _ in range(220)]
    return made


def whole(value, low, high):
    assert type(value) is int and low <= value <= high, (value, low, high)


def check_ranges(function, args):
    assert function == "call_times" and len(args) == 3 and len(args[0]) == 8
    for patient in args[0]:
        assert set(patient) == {"arrival", "urgency", "treatment", "patience"}
        whole(patient["arrival"], 0, 600)
        assert patient["urgency"] in ("Low", "Normal", "High", "Emergency")
        whole(patient["treatment"], 1, 180)
        whole(patient["patience"], 0, 300)
    whole(args[1], 0, 8)
    whole(args[2], 1, 600)


def expected(module, function, args):
    patients = [
        module.Patient(p["arrival"], module.Urgency[p["urgency"]], p["treatment"], p["patience"])
        for p in args[0]
    ]
    return getattr(module, function)(patients, args[1], args[2])


def main():
    cases = []
    for function, args in make_inputs(SEED):
        check_ranges(function, args)
        cases.append({"function": function, "args": args, "expected": expected(solution, function, args)})
    assert 200 <= len(cases) <= 400, len(cases)
    text = "[\n" + ",\n".join(json.dumps(case) for case in cases) + "\n]\n"
    (Path(__file__).parent / "cases.json").write_text(text)
    print(len(cases), "cases")


if __name__ == "__main__":
    main()
