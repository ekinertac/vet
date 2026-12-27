# Reference solution of agents/tasks/01. Run by agents/test_run.py, never shown to a model.
at = 0
moved = seconds = changes = 0
last = None
for stop in [4, 1, 7, 7, 2, 9, 3, 3, 0, 5]:
    if stop == at:
        seconds += 5
        continue
    way = 1 if stop > at else -1
    if last is not None and way != last:
        changes += 1
    last = way
    moved += abs(stop - at)
    seconds += abs(stop - at) * 3 + 8
    at = stop
print(moved, seconds, changes, sep="\n")
