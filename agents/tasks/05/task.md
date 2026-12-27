# Spiral

A table has 5 rows and 7 columns. Rows are numbered 0 to 4 from top to bottom, and columns 0 to 6 from left to right. The cell in row r and column c has the value (r * 37 + c * 53 + r * c * 11) modulo 100.

Walk over all 35 cells in a spiral: start at row 0, column 0, go right along the top row, then down the last column, then left along the bottom row, then up the first column, and continue inside in the same way until each cell was visited exactly once.

Print five whole numbers, each on its own line:

- Lines 1 to 3: the values of the 10th, the 20th and the 30th visited cell. The first visited cell is number 1.
- Line 4: the sum of value times visit number over all cells. The visit number of the first cell is 1.
- Line 5: how often a visited value is greater than the value visited directly before it.
