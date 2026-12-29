"""Careful Python solution of the task `playlist`, written from task.md.

inputs.py takes the expected results from it. solution.vet is the second, separate solution.
"""

from dataclasses import dataclass

PLACES = 8


@dataclass
class Playlist:
    songs: list
    count: int
    playing: int


def build(entries, playing_entry):
    """Makes a playlist from (song, old place) pairs. The old place names the entry that plays."""
    playing = -1
    for place, (_, old_place) in enumerate(entries):
        if old_place == playing_entry:
            playing = place
    songs = [song for song, _ in entries]
    return Playlist(songs + [0] * (PLACES - len(songs)), len(songs), playing)


def entries_of(playlist):
    return [(playlist.songs[place], place) for place in range(playlist.count)]


def move_block(playlist, start, length, target):
    entries = entries_of(playlist)
    end = min(start + length, playlist.count)
    gap = min(target, playlist.count)
    if start < end and (gap < start or gap > end):
        block = entries[start:end]
        if gap < start:
            entries = entries[:gap] + block + entries[gap:start] + entries[end:]
        else:
            entries = entries[:start] + entries[end:gap] + block + entries[gap:]
    return build(entries, playlist.playing)


def remove_block(playlist, start, length, repeat):
    entries = entries_of(playlist)
    end = min(start + length, playlist.count)
    playing = playlist.playing
    if start >= end:
        return build(entries, playing)

    before, after = entries[:start], entries[end:]
    if start <= playing < end:
        if after:
            playing = after[0][1]
        elif before and repeat:
            playing = before[0][1]
        else:
            playing = -1

    if before and after and before[-1][0] == after[0][0]:
        if playing == after[0][1]:
            playing = before[-1][1]
        after = after[1:]
    return build(before + after, playing)


def skip(playlist, first, last, steps):
    count = playlist.count
    place = playlist.playing
    if count == 0:
        return -1
    loop_end = min(last, count - 1)
    has_loop = first <= last and first < count
    for _ in range(abs(steps)):
        if steps > 0:
            if place == -1:
                place = 0
            elif has_loop and place == loop_end:
                place = first
            elif place < count - 1:
                place += 1
        else:
            if place == -1:
                place = count - 1
            elif has_loop and place == first:
                place = loop_end
            elif place > 0:
                place -= 1
    return place
