# Cells with age

A square field has 12 rows and 12 columns, both numbered from 0. The edges are connected: row 11 is next to row 0, and column 11 is next to column 0. So each cell has exactly 8 neighbours.

A cell is dead (age 0) or alive with an age from 1 to 5.

All cells change at the same time, by these rules:

- A dead cell with exactly 3 living neighbours becomes alive with age 1.
- A living cell with 2 or 3 living neighbours gets 1 year older. If its age was 5, it dies instead.
- Every other living cell dies.
- Every other dead cell stays dead.

In generation 0 these cells are alive with age 1, written as (row, column), and all others are dead:

(0,3) (0,7) (1,1) (1,11) (2,2) (2,4) (2,11) (3,4) (4,1) (4,4) (4,7) (5,3) (5,5) (7,7) (7,11) (8,1) (8,2) (9,3) (9,9) (9,11) (10,0) (11,0) (11,3) (11,6)

Calculate the generations 1 to 20.

Print five whole numbers, each on its own line:

1. the number of living cells in generation 20
2. the sum of all ages in generation 20
3. the largest number of living cells in any generation from 0 to 20
4. the number of the first generation that has this largest number
5. how many cells died of old age in all 20 changes together. A cell dies of old age if its age was 5 and it has 2 or 3 living neighbours.
