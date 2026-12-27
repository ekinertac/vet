# Reference solution of agents/tasks/09. Run by agents/test_run.py, never shown to a model.
bookings = [
    (0, 540, 600), (1, 510, 570), (2, 900, 960), (0, 600, 630), (1, 560, 640), (0, 720, 780), (2, 495, 525), (1, 1000, 1040),
    (0, 750, 765), (2, 660, 700), (1, 690, 730), (0, 1005, 1020), (2, 930, 990), (1, 900, 905), (2, 700, 710), (0, 610, 620),
]


def merged(pairs):
    out = []
    for start, end in sorted(pairs):
        if out and start <= out[-1][1]:
            out[-1][1] = max(out[-1][1], end)
        else:
            out.append([start, end])
    return out


for room in range(3):
    blocks = merged([(s, e) for r, s, e in bookings if r == room])
    print(sum(e - s for s, e in blocks), len(blocks), sep="\n")
busy = merged([(s, e) for _, s, e in bookings])
gaps = [(a[1], b[0] - a[1]) for a, b in zip([[0, 480]] + busy, busy + [[1080, 0]])]
start, length = min(gaps, key=lambda g: (-g[1], g[0]))
print(start, length, sep="\n")
print(sum(len({r for r, s, e in bookings if s <= t < e}) >= 2 for t in range(1440)))
