# Reference solution of agents/tasks/13. Run by agents/test_run.py, never shown to a model.
from math import ceil

BANDS = [(0, 480, "night"), (480, 1080, "day"), (1080, 1440, "evening")]


def at(day, hour, minute):
    return day * 1440 + hour * 60 + minute


def fee(start, end):
    if end - start <= 15:
        return 0
    total = days = 0
    for day in range(10):
        cost = 0
        touched = False
        for low, high, band in BANDS:
            # Minutes one by one, so no overlap formula can be wrong.
            n = sum(start <= day * 1440 + m < end for m in range(low, high))
            if n == 0:
                continue
            touched = True
            if band == "night":
                cost += 200
            elif band == "day" and day % 7 < 5:
                cost += ceil(n / 20) * 50
            else:
                cost += ceil(n / 30) * 40
        total += min(cost, 1200)
        days += touched
    return total * 90 // 100 if days >= 3 else total


stays = [
    (at(0, 7, 50), at(0, 8, 5)),
    (at(1, 7, 50), at(1, 8, 6)),
    (at(2, 8, 0), at(2, 24, 0)),
    (at(4, 17, 15), at(5, 9, 1)),
    (at(5, 12, 10), at(7, 8, 30)),
    (at(3, 23, 59), at(6, 0, 0)),
    (at(6, 18, 0), at(6, 21, 31)),
]
fees = [fee(*s) for s in stays]
print(*fees, sum(fees), sep="\n")
