# Reference solution of agents/tasks/02. Run by agents/test_run.py, never shown to a model.
from functools import cache

COINS = (22, 10, 7, 1)


@cache
def best(n):
    return 0 if n == 0 else 1 + min(best(n - c) for c in COINS if c <= n)


def simple(n):
    count = 0
    for c in COINS:
        count += n // c
        n %= c
    return count


for amount in (14, 21, 29, 44, 61):
    print(best(amount))
print(sum(simple(n) > best(n) for n in range(1, 100)))
