# Reference solution of agents/tasks/04. Run by agents/test_run.py, never shown to a model.
room, on, last = 180, False, None
minutes_on = switched_on = 0
history = []
for minute in range(1, 601):
    outside = 40 if minute < 300 else 90
    free = last is None or minute - last >= 10
    if free and not on and room < 195:
        on, last = True, minute
        switched_on += 1
    elif free and on and room > 215:
        on, last = False, minute
    loss = (room - outside) // 25
    assert room >= outside
    room = room - loss + 12 * on
    minutes_on += on
    history.append(room)
print(minutes_on, switched_on, max(history), min(history), room, sep="\n")
