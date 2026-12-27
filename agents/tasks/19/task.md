# Electric van

An electric van drives from place 0 to place 9. The roads can be used in both directions:

| Road | Length | Toll |
| --- | --- | --- |
| 0 - 1 | 3 | 1 |
| 0 - 2 | 10 | 0 |
| 0 - 3 | 3 | 3 |
| 1 - 2 | 5 | 0 |
| 1 - 4 | 8 | 3 |
| 2 - 5 | 10 | 0 |
| 3 - 4 | 4 | 0 |
| 3 - 6 | 4 | 1 |
| 4 - 7 | 7 | 1 |
| 5 - 6 | 11 | 1 |
| 5 - 8 | 9 | 3 |
| 6 - 7 | 6 | 0 |
| 6 - 9 | 4 | 2 |
| 7 - 9 | 3 | 0 |
| 8 - 9 | 4 | 2 |

Rules:

- The battery holds at most 12 units. It is full at the start.
- A road of length L takes L minutes and L units of the battery. The van can use a road only if the battery has at least L units at that moment.
- At the places 2, 5 and 6 the van can charge. Each unit takes 2 minutes. The van can charge any whole number of units, up to a full battery.
- The van can visit places and use roads more than once. It pays the toll of a road each time it uses the road.
- The sum of all tolls must not be larger than the budget.

For each budget from 0 to 6, find the smallest number of minutes from the start until the van is at place 9.

Print eight whole numbers, each on its own line:

- Lines 1 to 7: the smallest number of minutes for the budgets 0, 1, 2, 3, 4, 5 and 6. Print -1 if the van cannot reach place 9 with this budget.
- Line 8: the largest number of units that the battery can still have at place 9, over all ways with a budget of 6 that need the smallest number of minutes.
