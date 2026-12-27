# Counting game

30 players stand in a circle. They have the numbers 1 to 30 in this order, and player 1 follows player 30.

The game works in rounds, with a step k that starts at 3:

- In each round, count k players that are still in the circle and remove the last one counted.
- The first round starts its count with player 1, who counts as 1. Each later round starts with the next player that is still in the circle after the one removed last.
- After each removal, look at the number of the removed player. If it is even, k grows by 1. If it is odd and k is greater than 2, k becomes smaller by 1. If it is odd and k is 2, k stays 2.
- The game ends when one player is left.

Print seven whole numbers, each on its own line:

- Lines 1 to 5: the numbers of the first five removed players, in the order of their removal.
- Line 6: the number of the player that is left.
- Line 7: the value of k after the last removal.
