# Reference solution of agents/tasks/16. Run by agents/test_run.py, never shown to a model.
matches = [
    (6, 3, 1, 0), (6, 4, 2, 2), (5, 4, 2, 1), (1, 4, 2, 2), (2, 4, 1, 0), (5, 3, 1, 0), (2, 6, 0, 2), (3, 2, 0, 0),
    (6, 1, 3, 1), (4, 3, 2, 2), (1, 3, 2, 2), (2, 1, 1, 0), (2, 5, 1, 0), (5, 1, 0, 0), (6, 5, 0, 2),
]
teams = range(1, 7)


def results(team, among):
    """Points, goal difference and goals of a team in the matches between some teams."""
    points = difference = goals = 0
    for a, b, x, y in matches:
        if a in among and b in among and team in (a, b):
            own, other = (x, y) if team == a else (y, x)
            points += 3 * (own > other) + (own == other)
            difference += own - other
            goals += own
    return points, difference, goals


everything = {t: results(t, teams) for t in teams}
group = {t: results(t, [u for u in teams if everything[u][0] == everything[t][0]]) for t in teams}


def key(t):
    return everything[t][0], *group[t], *everything[t][1:], -t


order = sorted(teams, key=key, reverse=True)
print(*order, *[everything[t][0] for t in order], *[group[t][0] for t in order], sep="\n")
