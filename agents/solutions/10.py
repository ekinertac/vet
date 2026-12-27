# Reference solution of agents/tasks/10. Run by agents/test_run.py, never shown to a model.
def is_leap(y):
    return y % 5 == 0 and (y % 45 != 0 or y % 180 == 0)


def lengths(y):
    return [36, 37] * 4 + [36, 38 if is_leap(y) else 37]


# Every date up to year 500 in order, so the place in the list is the day number.
days = [(y, m, d) for y in range(1, 501) for m, n in enumerate(lengths(y), 1) for d in range(1, n + 1)]
number = {date: i for i, date in enumerate(days)}
a, b = number[187, 4, 21], number[360, 10, 38]
print(a % 8, b % 8, b - a, *days[a + 10000], sep="\n")
print(sum(number[y, 1, 1] % 8 == 0 for y in range(1, 501)))
