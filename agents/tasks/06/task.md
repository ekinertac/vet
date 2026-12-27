# Robot

A robot moves on a grid with 8 rows and 8 columns, both numbered from 0. Row 0 is the north side and column 0 is the west side. The robot starts at row 0, column 0 and looks east.

These cells are walls, written as (row, column): (0,4) (1,1) (2,5) (3,2) (3,3) (4,6) (5,0) (6,3) (6,4) (7,7)

Commands:

- `L` turns the robot 90 degrees to the left, and `R` turns it 90 degrees to the right. It stays in its cell.
- `F n` moves the robot n cells forward, one cell at a time. If the next cell is a wall or outside the grid, the robot stops there, the rest of this command is skipped, and this counts as one bump.
- `B n` is the same as `F n`, but the robot moves backward and does not turn.
- `J` jumps two cells forward over the cell between. The cell between can be a wall. If the target cell is a wall or outside the grid, the robot does not move, and this counts as one bump.

The command list is:

F 3, R, F 4, L, J, F 2, L, B 3, R, F 5, J, R, F 1

The robot runs the complete list three times, one after the other. It keeps its place and direction between the runs.

Print five whole numbers, each on its own line:

1. the row of the robot at the end
2. the column of the robot at the end
3. its direction at the end: 0 for north, 1 for east, 2 for south, 3 for west
4. the number of bumps
5. the number of different cells in which the robot stood at some time, with the first cell. A cell that it only jumped over does not count.
