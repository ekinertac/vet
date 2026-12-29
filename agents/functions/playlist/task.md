# Playlist

A music player keeps a list of at most 8 songs and knows which of them is playing. Write three functions: `move_block` moves some songs to another place, `remove_block` removes some songs, and `skip` finds the place that plays after a number of skips.

## The playlist

A `Playlist` has these fields:

- `songs`: 8 whole numbers. The songs of the list stand in the first `count` places, in order. The other places are unused. Places are numbered from 0.
- `count`: how many songs the list has, from 0 to 8.
- `playing`: the place of the song that is playing, from 0 to `count` minus 1, or -1 when nothing plays.

A song is a number from 1 to 999. The same song can be in the list more than once, and each copy is a separate entry. In an input, an unused place holds any number from 0 to 999, and that number has no meaning. In each playlist that a function returns, every unused place holds 0, also when the function changed nothing else.

## Blocks

Two functions work on a block of songs. The block begins at place `start` and has `length` songs. The part of a block that is beyond the last song of the list does not count, so a block can be shorter than `length`, or empty.

## move_block

Parameters: `playlist` (a `Playlist`), `start`, `length` and `target` (each from 0 to 8). Result: a `Playlist`.

The block moves, in its own order, into the gap with the number `target`. Gaps are counted in the list as it is before the move: gap 0 is before the first song, and gap `k` is directly after the first `k` songs. A `target` greater than `count` means the gap after the last song.

If the block is empty, or if the gap is inside the block or at one of its two ends, the order of the songs does not change.

The same entry continues to play, so `playing` must be its new place. If nothing plays, `playing` stays -1.

## remove_block

Parameters: `playlist` (a `Playlist`), `start`, `length` (each from 0 to 8) and `repeat` (true or false). Result: a `Playlist`.

If the block is empty, nothing changes, except that unused places become 0. Otherwise these steps happen in this order:

1. The songs of the block leave the list, and the songs after the block move forward to close the hole.
2. If the entry that was playing is still in the list, it continues to play. If it was in the block, the song that stood directly after the block plays now. If no song stood after the block, the first song of the remaining list plays when `repeat` is true, and nothing plays when `repeat` is false. If the remaining list is empty, nothing plays. If nothing was playing before, nothing plays now.
3. If there was a song directly before the block and a song directly after it, these two are now neighbours. If they are the same song, the second of the two leaves the list as well, and the songs after it move forward. If the second one was playing after step 2, the first of the two plays now. Any other entry that was playing continues to play. Only these two entries are compared, and only once. Other equal neighbours stay.

## skip

Parameters: `playlist` (a `Playlist`), `first`, `last` (each from 0 to 7) and `steps` (from -50 to 50). Result: a whole number, the place that plays at the end, or -1 when nothing plays.

The listener can choose a loop, which goes from place `first` to place `last`, both included. If `last` is beyond the last song of the list, the loop ends at the last song. There is no loop if `first` is greater than `last`, or if `first` is beyond the last song.

A positive number of `steps` means that many skips forward, and a negative number means that many skips back. The result for 0 steps is `playing`. In an empty list the result is always -1.

One skip forward:

- If nothing plays, the first song of the list plays.
- If the last place of the loop plays, the first place of the loop plays next.
- Otherwise the next place plays. At the last song of the list, the place stays the same.

One skip back:

- If nothing plays, the last song of the list plays.
- If the first place of the loop plays, the last place of the loop plays next.
- Otherwise the place before it plays. At place 0, the place stays the same.

A place outside the loop can be playing. Then the skips move normally until they reach the loop.

## Examples

The list has the 5 songs 10, 20, 30, 40, 50 and place 1 (song 20) is playing.

- `move_block` with `start` 1, `length` 2 and `target` 5 gives the songs 10, 40, 50, 20, 30, and place 3 is playing.
- `skip` with `first` 2, `last` 3 and `steps` 4 plays the places 2, 3, 2 and 3 after place 1, so the result is 3.
