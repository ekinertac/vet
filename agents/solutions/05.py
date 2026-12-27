# Reference solution of agents/tasks/05. Run by agents/test_run.py, never shown to a model.
rows = [[(r * 37 + c * 53 + r * c * 11) % 100 for c in range(7)] for r in range(5)]
walk = []
while rows:
    walk += rows.pop(0)
    # Turn the rest to the left, so the next side is on top.
    rows = [list(row) for row in zip(*rows)][::-1]
assert len(walk) == 35
print(walk[9], walk[19], walk[29], sep="\n")
print(sum(v * n for n, v in enumerate(walk, 1)))
print(sum(b > a for a, b in zip(walk, walk[1:])))
