# Packing a case

A traveller packs a case. There are six groups of things, and from each group the traveller takes one thing or nothing.

| Group | Thing 1 (weight, volume, value) | Thing 2 | Thing 3 |
| --- | --- | --- | --- |
| 1 | (5, 3, 12) | (7, 6, 19) | (2, 4, 7) |
| 2 | (4, 7, 15) | (6, 2, 14) | (3, 3, 8) |
| 3 | (9, 5, 24) | (4, 4, 11) | (1, 2, 3) |
| 4 | (3, 6, 10) | (8, 3, 20) | (5, 5, 16) |
| 5 | (6, 4, 17) | (2, 5, 9) | (7, 7, 21) |
| 6 | (4, 1, 6) | (3, 2, 7) | (5, 8, 18) |

A selection is allowed if the sum of its weights is at most 24 and the sum of its volumes is at most 20.

Print five whole numbers, each on its own line:

1. the number of allowed selections. To take nothing from all groups is also a selection.
2. the largest total value of an allowed selection
3. how many allowed selections have this largest value
4. the smallest total weight of an allowed selection with this largest value
5. the largest total value of an allowed selection that takes one thing from every group, or -1 if there is no such selection
