"""Creates cases.json, the hidden inputs of the task `web_order`, with a fixed seed.

Run it by hand after a change of the task: python3 inputs.py
The inputs follow the ranges in task.md. The expected results come from solution.py in this directory.
"""

import json
import random
from pathlib import Path

import solution

SEED = 20261229


def order(rows, voucher=0, shipping_fee=500, free_from=0):
    """An order for a list of (price, quantity, returned, reduced)."""
    lines = [
        {"price": price, "quantity": quantity, "returned": returned, "reduced": reduced}
        for price, quantity, returned, reduced in rows + [(0, 0, 0, False)] * (5 - len(rows))
    ]
    return {"lines": lines, "voucher": voucher, "shipping_fee": shipping_fee, "free_from": free_from}


def unusual_orders():
    """Orders for line_totals."""
    yield order([])
    yield order([], 10000000)
    yield order([(100, 1, 0, True)], 50)
    yield order([(100, 0, 0, False), (0, 5, 0, False)], 50)
    yield order([(100, 3, 0, False)], 299)
    yield order([(100, 3, 0, False)], 300)
    yield order([(100, 3, 0, False)], 301)
    yield order([(100, 3, 0, False), (400, 1, 0, True)], 350)
    yield order([(100000, 100, 0, False)] * 5, 10000000)
    yield order([(100000, 100, 100, False)] * 5, 9999999)
    yield order([(99999, 100, 0, False)] * 3 + [(1, 1, 0, False)] * 2, 9999998)
    # Equal lines share cents that cannot be divided.
    for voucher in (1, 2, 3, 4, 5, 6):
        yield order([(10, 1, 0, False)] * 5, voucher)
        yield order([(7, 3, 0, False), (50, 1, 0, True), (21, 1, 0, False), (3, 9, 0, False), (0, 4, 0, False)], voucher)
        # Many pieces at a low price against one piece at a high price.
        yield order([(5, 4, 0, False), (19, 1, 0, False), (3, 7, 0, False)], voucher)


def unusual_refunds():
    three = [(100, 3, 0, False)]
    yield order([]), [0, 0, 0, 0, 0]
    yield order([], 0, 500, 100), [200, 200, 200, 200, 200]
    for free_from in (0, 299, 300, 301):
        for wanted in (0, 1, 2, 3, 200):
            yield order(three, 0, 90, free_from), [wanted, 0, 0, 0, 9]
    # The last pieces, with earlier returns, and nothing left to return.
    for free_from in (0, 200, 201, 1000):
        yield order([(100, 2, 2, False), (50, 4, 3, True)], 0, 70, free_from), [5, 5, 5, 5, 5]
        yield order([(100, 2, 2, False), (50, 4, 4, True)], 0, 70, free_from), [5, 5, 5, 5, 5]
        yield order([(100, 2, 2, False), (50, 4, 2, True)], 0, 70, free_from), [1, 1, 0, 0, 0]
    # Shipping costs more than the goods, or exactly the same.
    for fee in (99, 100, 101, 5000):
        yield order(three, 0, fee, 250), [1, 0, 0, 0, 0]
    # The kept amount was below the limit already, or reaches it exactly.
    for free_from in (199, 200, 201, 300):
        yield order([(100, 3, 1, False)], 0, 30, free_from), [1, 0, 0, 0, 0]
        yield order([(100, 4, 1, False)], 0, 30, free_from), [1, 0, 0, 0, 0]
    # The voucher makes the difference between free shipping and paid shipping.
    for voucher in (99, 100, 101):
        yield order([(100, 3, 0, False), (100, 3, 0, True)], voucher, 40, 500), [1, 0, 0, 0, 0]
        yield order([(100, 3, 0, False), (100, 3, 0, True)], voucher, 40, 500), [3, 3, 0, 0, 0]
        yield order([(100, 3, 1, False), (100, 3, 3, True)], voucher, 40, 500), [2, 0, 0, 0, 0]
    # Everything came back before, so nothing comes back now.
    for wanted in (0, 1, 200):
        yield order([(100, 3, 3, False), (25, 1, 1, True)], 10, 40, 1000), [wanted, 0, 0, 0, 0]
    # The kept amount falls below the limit, and the goods cost less than the shipping.
    for price in (1, 39, 40, 41):
        yield order([(price, 2, 0, True), (100, 1, 0, False)], 10, 40, 90 + 2 * price), [1, 0, 0, 0, 0]
    # Goods without a price, and a voucher that pays all.
    yield order([(0, 3, 0, False)], 0, 40, 1), [3, 0, 0, 0, 0]
    yield order([(0, 3, 0, False)], 0, 40, 1), [1, 0, 0, 0, 0]
    yield order([(100, 3, 0, False)], 5000, 40, 0), [3, 0, 0, 0, 0]
    yield order([(100, 3, 0, False)], 5000, 40, 1), [3, 0, 0, 0, 0]
    # A total that cannot be divided by the number of pieces.
    for returned in range(7):
        yield order([(10, 7, returned, False)], 5, 40, 0), [1, 0, 0, 0, 0]
        yield order([(10, 7, returned, False), (9, 1, 0, True)], 5, 40, 1000), [2, 0, 0, 0, 0]


def random_order(rng):
    size = rng.choice([2, 3, 4, 5, 5])
    highest = rng.choice([20, 999, 100000])
    most = rng.choice([4, 12, 100])
    rows = []
    for _ in range(size):
        quantity = rng.randint(0, most) if rng.random() < 0.3 else rng.randint(1, most)
        returned = rng.choice([0, 0, rng.randint(0, quantity), quantity])
        rows.append((rng.randint(1, highest), quantity, returned, rng.random() < 0.3))
    if rng.random() < 0.3:
        rows[-1] = rows[0]
    everything = sum(price * quantity for price, quantity, _, _ in rows)
    voucher = rng.choice([0, rng.randint(0, 9), rng.randint(0, everything // 2), rng.randint(0, everything + 5)])
    voucher = min(voucher, 10000000)
    free_from = rng.randint(0, max(1, everything - voucher))
    if rng.random() < 0.3:
        free_from = rng.randint(max(0, everything - voucher), everything)
    return order(rows, voucher, rng.randint(0, 5000) if highest > 20 else rng.randint(0, 30), min(free_from, 1000000))


def make_inputs(seed):
    """A list of (function, arguments), without the expected results."""
    rng = random.Random(seed)
    made = [("line_totals", [given]) for given in unusual_orders()]
    made += [("refund", list(args)) for args in unusual_refunds()]
    made += [("line_totals", [random_order(rng)]) for _ in range(70)]
    for _ in range(150):
        given = random_order(rng)
        pieces = [rng.choice([0, 1, 2, rng.randint(0, 200), line["quantity"]]) for line in given["lines"]]
        if rng.random() < 0.15:
            pieces = [200] * 5
        made.append(("refund", [given, pieces]))
    return made


def whole(value, low, high):
    assert type(value) is int and low <= value <= high, (value, low, high)


def check_ranges(function, args):
    given = args[0]
    assert set(given) == {"lines", "voucher", "shipping_fee", "free_from"} and len(given["lines"]) == 5
    whole(given["voucher"], 0, 10000000)
    whole(given["shipping_fee"], 0, 5000)
    whole(given["free_from"], 0, 1000000)
    for line in given["lines"]:
        assert set(line) == {"price", "quantity", "returned", "reduced"}
        whole(line["price"], 0, 100000)
        whole(line["quantity"], 0, 100)
        whole(line["returned"], 0, line["quantity"])
        assert type(line["reduced"]) is bool
    if function == "line_totals":
        assert len(args) == 1
        return
    assert function == "refund" and len(args) == 2 and len(args[1]) == 5
    for wanted in args[1]:
        whole(wanted, 0, 200)


def expected(module, function, args):
    given = args[0]
    lines = [module.Line(l["price"], l["quantity"], l["returned"], l["reduced"]) for l in given["lines"]]
    first = module.Order(lines, given["voucher"], given["shipping_fee"], given["free_from"])
    return getattr(module, function)(first, *args[1:])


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
