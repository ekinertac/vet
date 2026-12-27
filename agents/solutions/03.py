# Reference solution of agents/tasks/03. Run by agents/test_run.py, never shown to a model.
circle = list(range(1, 31))
k = 3
start = 0
removed = []
while len(circle) > 1:
    i = (start + k - 1) % len(circle)
    p = circle.pop(i)
    removed.append(p)
    start = i  # The next player moved to this place; the modulo handles the end.
    if p % 2 == 0:
        k += 1
    elif k > 2:
        k -= 1
print(*removed[:5], circle[0], k, sep="\n")
