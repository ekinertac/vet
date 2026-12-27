# Reference solution of agents/tasks/14. Run by agents/test_run.py, never shown to a model.
from decimal import ROUND_HALF_EVEN, ROUND_HALF_UP, Decimal
from fractions import Fraction
from math import floor

lines = [(3, 1999, 0, "A"), (7, 333, 15, "B"), (1, 25050, 8, "A"), (2, 551, 0, "C"), (2, 4575, 33, "B"), (5, 1010, 5, "C")]
rates = {"A": Decimal("0.21"), "B": Decimal("0.085"), "C": Decimal("0.055")}
ONE = Decimal(1)

nets = [int((Decimal(q * p) * (100 - d) / 100).quantize(ONE, ROUND_HALF_UP)) for q, p, d, _ in lines]
taxes = [
    int((sum(n for n, x in zip(nets, lines) if x[3] == c) * rate).quantize(ONE, ROUND_HALF_EVEN)) for c, rate in rates.items()
]
exact = [Fraction(1000 * n, sum(nets)) for n in nets]
shares = [floor(e) for e in exact]
order = sorted(range(6), key=lambda i: (shares[i] - exact[i], i))
for i in order[: 1000 - sum(shares)]:
    shares[i] += 1
assert sum(shares) == 1000
total = sum(nets) + sum(taxes) + 1000
print(sum(nets), *taxes, min(range(0, 200000, 5), key=lambda m: abs(m - total)), *shares, sep="\n")
