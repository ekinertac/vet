# Reference solution of agents/tasks/20. Run by agents/test_run.py, never shown to a model.
from types import SimpleNamespace as Unit

table = [
    ("soldier", 30, 9, 3, 5), ("guard", 42, 5, 5, 2), ("archer", 18, 11, 1, 7), ("healer", 20, 6, 1, 4),
    ("soldier", 34, 10, 2, 6), ("archer", 16, 12, 0, 7), ("healer", 22, 7, 2, 4), ("guard", 38, 6, 4, 1),
]
units = [
    Unit(number=i, side=i // 4, kind=k, health=h, top=h, attack=a, armor=r, speed=s)
    for i, (k, h, a, r, s) in enumerate(table)
]
healed = attacks = 0


def living(side):
    return [u for u in units if u.side == side and u.health > 0]


def soldier_target(enemies):
    guards = [e for e in enemies if e.kind == "guard"]
    # `min` and `max` take the first of equal units, which has the lowest number.
    return min(guards or enemies, key=lambda e: e.health)


def act(u, round_):
    global healed, attacks
    enemies = living(1 - u.side)
    armor_part = 1
    if u.kind == "healer":
        ally = max(living(u.side), key=lambda x: x.top - x.health)
        if ally.health < ally.top:
            gain = min(u.attack, ally.top - ally.health)
            ally.health += gain
            healed += gain
            return
        target, power = soldier_target(enemies), u.attack // 2
    elif u.kind == "soldier":
        target, power = soldier_target(enemies), u.attack + 4 * (round_ % 3 == 0)
    elif u.kind == "guard":
        target, power = min(enemies, key=lambda e: e.health), u.attack
    else:
        target, power, armor_part = enemies[-1], u.attack, 2
    attacks += 1
    target.health = max(0, target.health - max(1, power - target.armor // armor_part))


def battle():
    for round_ in range(1, 41):
        for u in sorted(units, key=lambda x: (-x.speed, x.number)):
            if u.health > 0:
                act(u, round_)
                if not living(1 - u.side):
                    return u.side, round_
    return 2, 40


winner, last = battle()
print(winner, last, *[u.health for u in units], healed, attacks, sep="\n")
