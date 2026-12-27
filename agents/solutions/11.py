# Reference solution of agents/tasks/11. Run by agents/test_run.py, never shown to a model.
# Each set is a list of [block, dirty], and the last one was used last.
sets = [[] for _ in range(4)]
count = {(write, hit): 0 for write in (0, 1) for hit in (0, 1)}
write_backs = 0
for i in range(300):
    block = (i * i * 7 + i * 13) % 128 // 4
    write = i % 3 == 0
    lines = sets[block % 4]
    found = next((x for x in lines if x[0] == block), None)
    count[write, found is not None] += 1
    if found:
        lines.remove(found)
    else:
        found = [block, False]
        if len(lines) == 2:
            write_backs += lines.pop(0)[1]
    found[1] |= write
    lines.append(found)
print(count[0, 1], count[0, 0], count[1, 1], count[1, 0], write_backs, sum(x[1] for s in sets for x in s), sep="\n")
