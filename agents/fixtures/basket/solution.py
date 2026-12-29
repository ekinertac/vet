# A correct solution of the test task, used by `agents/test_bugs.py`.
from dataclasses import dataclass
from enum import Enum


class Kind(Enum):
    Food = "Food"
    Book = "Book"


@dataclass
class Line:
    kind: Kind
    cents: int
    count: int


@dataclass
class Basket:
    lines: list[Line]
    used: int


def total(basket: Basket, percent_off: int) -> int:
    result = 0
    for line in basket.lines[: basket.used]:
        price = line.cents * line.count
        result += price - (price * percent_off // 100 if line.kind == Kind.Food else 0)
    return result


def add(basket: Basket, line: Line) -> Basket:
    for own in basket.lines[: basket.used]:
        if (own.kind, own.cents) == (line.kind, line.cents):
            own.count += line.count
            return basket
    if basket.used < len(basket.lines):
        basket.lines[basket.used] = line
        basket.used += 1
    return basket


def has_kind(basket: Basket, kind: Kind) -> bool:
    return any(line.kind == kind for line in basket.lines[: basket.used])


def test_total():
    assert total(Basket([Line(Kind.Food, 99, 1)] * 3, 1), 10) == 90
