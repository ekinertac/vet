# Reference solution of agents/tasks/12. Run by agents/test_run.py, never shown to a model.
from itertools import product

NOTHING = (0, 0, 0)
groups = [
    [(5, 3, 12), (7, 6, 19), (2, 4, 7)],
    [(4, 7, 15), (6, 2, 14), (3, 3, 8)],
    [(9, 5, 24), (4, 4, 11), (1, 2, 3)],
    [(3, 6, 10), (8, 3, 20), (5, 5, 16)],
    [(6, 4, 17), (2, 5, 9), (7, 7, 21)],
    [(4, 1, 6), (3, 2, 7), (5, 8, 18)],
]
allowed = []
for choice in product(*[[NOTHING] + g for g in groups]):
    weight, volume, value = map(sum, zip(*choice))
    if weight <= 24 and volume <= 20:
        allowed.append((value, weight, NOTHING not in choice))
best = max(a[0] for a in allowed)
top = [a for a in allowed if a[0] == best]
print(len(allowed), best, len(top), min(a[1] for a in top), max((a[0] for a in allowed if a[2]), default=-1), sep="\n")
