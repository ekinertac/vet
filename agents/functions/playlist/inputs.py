"""Creates cases.json, the hidden inputs of the task `playlist`, with a fixed seed.

Run it by hand after a change of the task: python3 inputs.py
The inputs follow the ranges in task.md. The expected results come from solution.py in this directory.
"""

import json
import random
from dataclasses import asdict
from pathlib import Path

import solution

SEED = 20261229


def playlist(songs, playing, unused=0):
    """`unused` is the number in every unused place."""
    return {"songs": songs + [unused] * (8 - len(songs)), "count": len(songs), "playing": playing}


def random_playlist(rng, smallest=0):
    count = rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 8])
    count = max(count, smallest)
    # Few different songs make many equal neighbours.
    highest = rng.choice([2, 3, 999])
    songs = [rng.randint(1, highest) for _ in range(count)]
    made = playlist(songs, rng.randint(-1, count - 1) if rng.random() < 0.2 else rng.randint(min(0, count - 1), count - 1))
    for place in range(count, 8):
        made["songs"][place] = rng.choice([0, 1, 2, rng.randint(0, 999)])
    return made


def unusual_moves():
    five = [10, 20, 30, 40, 50]
    full = [1, 2, 3, 4, 5, 6, 7, 8]
    yield playlist([], -1, 7), 0, 0, 0
    yield playlist([], -1, 7), 0, 8, 8
    yield playlist([], -1), 8, 8, 0
    yield playlist([5], 0, 5), 0, 1, 1
    yield playlist([5], 0, 5), 0, 8, 0
    yield playlist([5], 0, 5), 1, 1, 0
    yield playlist(full, 7), 7, 1, 0
    yield playlist(full, 0), 0, 1, 8
    yield playlist(full, 3), 0, 8, 4
    yield playlist(full, 3), 0, 7, 8
    yield playlist(full, 7), 1, 7, 0
    yield playlist(full, 2), 8, 8, 0
    for target in range(9):
        yield playlist(five, 2, 99), 1, 2, target
        yield playlist(five, 4, 99), 3, 8, target
    # Forward, but not to the end of the list.
    for playing in range(0, 8, 2):
        yield playlist(full, playing), 1, 2, 5
        yield playlist(full, playing), 0, 3, 7
    yield playlist([4, 4, 4, 4], 3, 4), 0, 1, 3
    yield playlist([4, 4, 4, 4], 0, 4), 3, 1, 0
    yield playlist(five, -1, 1), 0, 2, 5


def unusual_removals():
    for repeat in (False, True):
        yield playlist([], -1, 3), 0, 8, repeat
        yield playlist([5], 0, 5), 0, 1, repeat
        yield playlist([5], 0, 5), 0, 0, repeat
        yield playlist([5, 6], 1, 6), 1, 1, repeat
        yield playlist([5, 6], 1, 6), 1, 8, repeat
        yield playlist([5, 6], 0, 6), 2, 1, repeat
        yield playlist([1, 2, 3, 4, 5, 6, 7, 8], 7), 7, 1, repeat
        yield playlist([1, 2, 3, 4, 5, 6, 7, 8], 7), 0, 8, repeat
        yield playlist([1, 2, 3, 4, 5, 6, 7, 8], 7), 0, 7, repeat
        # The songs on both sides of the block are the same.
        for playing in range(-1, 6):
            yield playlist([9, 5, 7, 5, 5, 8], playing, 5), 2, 1, repeat
        yield playlist([5, 7, 5], 1, 5), 1, 1, repeat
        yield playlist([5, 7, 5], 2, 5), 1, 1, repeat
        # Equal neighbours that are not at the block stay. Nothing is compared when the block is empty.
        yield playlist([5, 5, 7, 6, 6], 4, 6), 2, 1, repeat
        yield playlist([5, 5, 6], 1, 6), 1, 0, repeat
        yield playlist([3, 8, 8, 8], 2, 8), 2, 0, repeat
        # The first and the last song are not neighbours.
        yield playlist([5, 6, 7, 5], 0, 5), 0, 1, repeat
        yield playlist([5, 6, 7, 5], 3, 5), 3, 1, repeat


def unusual_skips():
    five = [10, 20, 30, 40, 50]
    for steps in (-50, -1, 0, 1, 50):
        yield playlist([], -1, 3), 0, 0, steps
        yield playlist([], -1, 3), 0, 7, steps
        yield playlist([5], 0, 3), 0, 0, steps
        yield playlist([5], -1, 3), 1, 7, steps
        yield playlist(five, 2), 2, 2, steps
        yield playlist(five, 2), 3, 1, steps
        # There is no loop, and the skips begin at one of the two places.
        yield playlist(five, 1), 3, 1, steps
        yield playlist(five, 3), 3, 1, steps
    for steps in (1, 2):
        yield playlist(five, 1), 4, 1, steps
        yield playlist(five, 0), 2, 0, steps
        yield playlist(five, 4), 4, 1, -steps
        yield playlist(five, 3), 2, 0, -steps
    for steps in (-50, -1, 0, 1, 50):
        yield playlist(five, -1), 1, 3, steps
        yield playlist(five, 4), 1, 3, steps
        yield playlist(five, 0), 3, 7, steps
        yield playlist(five, 3), 5, 7, steps
        yield playlist(five, 4), 0, 4, steps


def make_inputs(seed):
    """A list of (function, arguments), without the expected results."""
    rng = random.Random(seed)
    made = [("move_block", list(args)) for args in unusual_moves()]
    made += [("remove_block", list(args)) for args in unusual_removals()]
    made += [("skip", list(args)) for args in unusual_skips()]
    for number in range(75):
        given = random_playlist(rng, 4)
        if number % 3 == 0:
            made.append(("move_block", [given, rng.randint(0, 8), rng.randint(0, 8), rng.randint(0, 8)]))
        else:
            start = rng.randint(0, given["count"] - 1)
            target = rng.choice([rng.randint(0, start), rng.randint(start, given["count"]), 8])
            made.append(("move_block", [given, start, rng.randint(1, 3), target]))
        given = random_playlist(rng, 2)
        start = rng.randint(0, given["count"])
        made.append(("remove_block", [given, start, rng.choice([0, 1, 1, 2, 2, 3, 8]), rng.random() < 0.5]))
    for number in range(75):
        given = random_playlist(rng, 3 if number % 5 else 0)
        if number % 4 == 0:
            given["playing"] = -1
        first = rng.randint(0, 7) if number % 5 == 0 else rng.randint(0, given["count"] - 1)
        last = rng.randint(0, 7) if number % 5 == 0 else rng.randint(first, 7)
        steps = rng.randint(-50, 50) if rng.random() < 0.3 else rng.randint(-9, 9)
        made.append(("skip", [given, first, last, steps]))
    return made


def whole(value, low, high):
    assert type(value) is int and low <= value <= high, (value, low, high)


def check_ranges(function, args):
    given = args[0]
    assert set(given) == {"songs", "count", "playing"} and len(given["songs"]) == 8
    whole(given["count"], 0, 8)
    whole(given["playing"], -1, given["count"] - 1)
    for place, song in enumerate(given["songs"]):
        whole(song, 1 if place < given["count"] else 0, 999)
    if function == "skip":
        assert len(args) == 4
        whole(args[1], 0, 7)
        whole(args[2], 0, 7)
        whole(args[3], -50, 50)
        return
    assert len(args) == 4
    whole(args[1], 0, 8)
    whole(args[2], 0, 8)
    if function == "move_block":
        whole(args[3], 0, 8)
    else:
        assert function == "remove_block" and type(args[3]) is bool


def expected(module, function, args):
    given = args[0]
    first = module.Playlist(list(given["songs"]), given["count"], given["playing"])
    value = getattr(module, function)(first, *args[1:])
    return value if function == "skip" else asdict(value)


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
