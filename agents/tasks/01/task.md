# Lift

A lift stands at floor 0. It serves these stops in this order:

4, 1, 7, 7, 2, 9, 3, 3, 0, 5

Rules:

- To move by one floor takes 3 seconds.
- A stop at another floor than the current one takes 8 more seconds for the doors.
- A stop at the floor where the lift already stands takes 5 seconds, and the lift does not move.
- A change of direction happens when the lift moves up and its last movement was down, or when it moves down and its last movement was up. Stops without movement do not count and do not change the last movement. The first movement is not a change.

Print three whole numbers, each on its own line:

1. the number of floors that the lift moved in total
2. the total time in seconds
3. the number of changes of direction
