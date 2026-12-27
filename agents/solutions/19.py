# Reference solution of agents/tasks/19. Run by agents/test_run.py, never shown to a model.
import heapq

ROADS = [
    (0, 1, 3, 1), (0, 2, 10, 0), (0, 3, 3, 3), (1, 2, 5, 0), (1, 4, 8, 3), (2, 5, 10, 0), (3, 4, 4, 0), (3, 6, 4, 1),
    (4, 7, 7, 1), (5, 6, 11, 1), (5, 8, 9, 3), (6, 7, 6, 0), (6, 9, 4, 2), (7, 9, 3, 0), (8, 9, 4, 2),
]
ways = [[] for _ in range(10)]
for a, b, length, toll in ROADS:
    ways[a].append((b, length, toll))
    ways[b].append((a, length, toll))


def fastest(budget):
    """Smallest time, and the fullest battery with it."""
    done = {}
    heap = [(0, 0, 12, 0)]
    while heap:
        time, place, battery, paid = heapq.heappop(heap)
        if (place, battery, paid) in done:
            continue
        done[place, battery, paid] = time
        if place in (2, 5, 6) and battery < 12:
            heapq.heappush(heap, (time + 2, place, battery + 1, paid))
        for to, length, toll in ways[place]:
            if length <= battery and paid + toll <= budget:
                heapq.heappush(heap, (time + length, to, battery - length, paid + toll))
    ends = [(time, -battery) for (place, battery, _), time in done.items() if place == 9]
    return min(ends) if ends else (-1, 0)


for budget in range(7):
    print(fastest(budget)[0])
print(-fastest(6)[1])
