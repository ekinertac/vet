# Reference solution of agents/tasks/15. Run by agents/test_run.py, never shown to a model.
from collections import Counter

JOKER = None
hands = [
    [(10, 0), (11, 0), (12, 0), (13, 0), JOKER],
    [(2, 1), (3, 0), (4, 2), (5, 3), JOKER],
    [(9, 0), (9, 1), (13, 2), (13, 3), JOKER],
    [(14, 0), (14, 1), (14, 2), (14, 3), JOKER],
    [(14, 1), (2, 2), (3, 3), (4, 0), (5, 0)],
    [(13, 0), (9, 2), (13, 1), (9, 3), (13, 2)],
    [(14, 1), (10, 1), (7, 1), (4, 1), JOKER],
    [(14, 2), (13, 2), (9, 2), (6, 2), (3, 2)],
    [(14, 2), (8, 3), (14, 3), (5, 0), (8, 1)],
    [(12, 0), (9, 1), (6, 2), (3, 3), JOKER],
]


def score(hand):
    ranks = sorted((r for r, _ in hand), reverse=True)
    counts = Counter(ranks)
    ranks.sort(key=lambda r: (-counts[r], -r))
    shape = sorted(counts.values(), reverse=True)
    flush = len({s for _, s in hand}) == 1
    top = None
    if len(counts) == 5:
        if max(ranks) - min(ranks) == 4:
            top = max(ranks)
        elif set(ranks) == {14, 2, 3, 4, 5}:
            top = 5
    if shape == [5]:
        return 9, ranks
    if top and flush:
        return 8, [top]
    if shape == [4, 1]:
        return 7, ranks
    if shape == [3, 2]:
        return 6, ranks
    if flush:
        return 5, ranks
    if top:
        return 4, [top]
    return {(3, 1, 1): 3, (2, 2, 1): 2, (2, 1, 1, 1): 1, (1, 1, 1, 1, 1): 0}[tuple(shape)], ranks


def best(hand):
    if JOKER not in hand:
        return score(hand)
    rest = [c for c in hand if c is not JOKER]
    return max(score(rest + [(r, s)]) for r in range(2, 15) for s in range(4))


scores = [best(h) for h in hands]
for category, _ in scores:
    print(category)
# `sorted` keeps the order of equal hands.
for i in sorted(range(10), key=lambda i: scores[i], reverse=True):
    print(i + 1)
