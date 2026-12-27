# Reference solution of agents/tasks/06. Run by agents/test_run.py, never shown to a model.
walls = {(0, 4), (1, 1), (2, 5), (3, 2), (3, 3), (4, 6), (5, 0), (6, 3), (6, 4), (7, 7)}
steps = [(-1, 0), (0, 1), (1, 0), (0, -1)]
program = "F3 R F4 L J F2 L B3 R F5 J R F1".split()
r, c, d, bumps = 0, 0, 1, 0
seen = {(0, 0)}


def free(cell):
    return cell not in walls and 0 <= cell[0] < 8 and 0 <= cell[1] < 8


for command in program * 3:
    op, n = command[0], int(command[1:] or 0)
    dr, dc = steps[d]
    if op == "L":
        d = (d + 3) % 4
    elif op == "R":
        d = (d + 1) % 4
    elif op == "J":
        target = (r + 2 * dr, c + 2 * dc)
        if free(target):
            r, c = target
            seen.add(target)
        else:
            bumps += 1
    else:
        sign = 1 if op == "F" else -1
        for _ in range(n):
            target = (r + sign * dr, c + sign * dc)
            if not free(target):
                bumps += 1
                break
            r, c = target
            seen.add(target)
print(r, c, d, bumps, len(seen), sep="\n")
