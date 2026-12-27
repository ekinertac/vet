# Reference solution of agents/tasks/08. Run by agents/test_run.py, never shown to a model.
START = [
    (0, 3), (0, 7), (1, 1), (1, 11), (2, 2), (2, 4), (2, 11), (3, 4), (4, 1), (4, 4), (4, 7), (5, 3),
    (5, 5), (7, 7), (7, 11), (8, 1), (8, 2), (9, 3), (9, 9), (9, 11), (10, 0), (11, 0), (11, 3), (11, 6),
]
age = {cell: 1 for cell in START}
sizes = [len(age)]
old = 0
for _ in range(20):
    new = {}
    for r in range(12):
        for c in range(12):
            near = sum(
                ((r + dr) % 12, (c + dc) % 12) in age
                for dr in (-1, 0, 1)
                for dc in (-1, 0, 1)
                if (dr, dc) != (0, 0)
            )
            now = age.get((r, c), 0)
            if now == 0 and near == 3:
                new[r, c] = 1
            elif now and near in (2, 3):
                if now == 5:
                    old += 1
                else:
                    new[r, c] = now + 1
    age = new
    sizes.append(len(age))
print(len(age), sum(age.values()), max(sizes), sizes.index(max(sizes)), old, sep="\n")
