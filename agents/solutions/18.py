# Reference solution of agents/tasks/18. Run by agents/test_run.py, never shown to a model.
from dataclasses import dataclass


@dataclass
class Process:
    number: int
    arrival: int
    base: int
    bursts: list
    disk: int
    priority: int = 0
    joined: int = 0
    wakes: int = -1
    finish: int = -1


table = [(0, 2, 7, 4, 3), (1, 1, 4, 6, 5), (2, 0, 2, 3, 2), (3, 1, 6, 2, 1), (10, 0, 3, 5, 4), (12, 2, 2, 9, 6)]
all_ = [Process(i, a, p, [x, y], d, wakes=a) for i, (a, p, x, d, y) in enumerate(table)]
queues = [[], [], []]
running = None
used = starts = idle = raised = stopped = 0


def join(p, priority, time):
    p.priority, p.joined = priority, time
    queues[priority].append(p)


t = 0
while any(p.finish < 0 for p in all_):
    for p in all_:
        if p.wakes == t:
            join(p, p.base, t)
    for p in [p for p in all_ if any(p in q for q in queues[1:]) and p.joined == t - 8]:
        queues[p.priority].remove(p)
        join(p, p.priority - 1, t)
        raised += 1
    if running and any(queues[: running.priority]):
        join(running, running.priority, t)
        running = None
        stopped += 1
    if not running and any(queues):
        running = next(q for q in queues if q).pop(0)
        used = 0
        starts += 1
    if running:
        used += 1
        running.bursts[0] -= 1
        if running.bursts[0] == 0:
            running.bursts.pop(0)
            if running.bursts:
                running.wakes = t + 1 + running.disk
            else:
                running.finish = t + 1
            running = None
        elif used == 3:
            join(running, running.priority, t + 1)
            running = None
    else:
        idle += 1
    t += 1
print(*[p.finish for p in all_], starts, idle, raised, stopped, sep="\n")
