"""Careful Python solution of the task `web_order`, written from task.md.

inputs.py takes the expected results from it. solution.vet is the second, separate solution.
"""

from dataclasses import dataclass


@dataclass
class Line:
    price: int
    quantity: int
    returned: int
    reduced: bool


@dataclass
class Order:
    lines: list
    voucher: int
    shipping_fee: int
    free_from: int


def line_totals(order):
    values = [line.price * line.quantity for line in order.lines]
    open_lines = [i for i in range(5) if not order.lines[i].reduced]
    open_value = sum(values[i] for i in open_lines)
    used = min(order.voucher, open_value)
    if used == 0:
        return values

    parts = [0] * 5
    for i in open_lines:
        parts[i] = used * values[i] // open_value
    cents_left = used - sum(parts)
    by_value = sorted(open_lines, key=lambda i: (-values[i], i))
    for i in by_value[:cents_left]:
        parts[i] += 1
    return [values[i] - parts[i] for i in range(5)]


def paid_back(total, pieces_back, quantity):
    """All the money for goods after `pieces_back` pieces of a line came back."""
    if quantity == 0:
        return 0
    return total * pieces_back // quantity


def refund(order, pieces):
    totals = line_totals(order)
    before = 0
    after = 0
    coming = 0
    still_there = 0
    for line, total, wanted in zip(order.lines, totals, pieces):
        now = min(wanted, line.quantity - line.returned)
        coming += now
        still_there += line.quantity - line.returned - now
        before += paid_back(total, line.returned, line.quantity)
        after += paid_back(total, line.returned + now, line.quantity)

    if coming == 0:
        return 0
    goods = after - before
    paid = sum(totals)
    was_free = paid >= order.free_from
    if still_there == 0:
        return goods if was_free else goods + order.shipping_fee
    if was_free and paid - before >= order.free_from and paid - after < order.free_from:
        return max(goods - order.shipping_fee, 0)
    return goods
