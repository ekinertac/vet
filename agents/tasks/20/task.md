# Battle

Two sides fight. Side A has the units 0 to 3 and side B has the units 4 to 7.

| Unit | Side | Kind | Health | Attack | Armor | Speed |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | A | soldier | 30 | 9 | 3 | 5 |
| 1 | A | guard | 42 | 5 | 5 | 2 |
| 2 | A | archer | 18 | 11 | 1 | 7 |
| 3 | A | healer | 20 | 6 | 1 | 4 |
| 4 | B | soldier | 34 | 10 | 2 | 6 |
| 5 | B | archer | 16 | 12 | 0 | 7 |
| 6 | B | healer | 22 | 7 | 2 | 4 |
| 7 | B | guard | 38 | 6 | 4 | 1 |

The health in the table is also the maximum health of the unit. A unit with health 0 is dead and stays dead.

The battle goes in rounds, which are numbered from 1. In each round, every unit acts once, in the order of speed, highest first. If two units have the same speed, the one with the lower number acts first. A unit that is dead at its turn does nothing.

What a unit does at its turn:

- Soldier: attacks. The target is the living enemy with the lowest health. But if the enemy side has a living guard, the target is that guard.
- Guard: attacks the living enemy with the lowest health. An enemy guard does not change this.
- Archer: attacks the living enemy with the highest unit number. An enemy guard does not change this. For an attack of an archer, the armor of the target counts only half, rounded down.
- Healer: looks at the living units of its own side, also at itself, and takes the one that misses the most health (maximum health minus health). If this unit misses at least 1, the healer heals it: its health grows by the attack value of the healer, but not above its maximum. If no unit misses health, the healer attacks like a soldier, but its attack value is halved for this attack, rounded down.

If several units fit equally well as a target, the one with the lowest number is taken.

An attack removes health from the target: attack value minus armor, but at least 1. The health does not go below 0.

In the rounds 3, 6, 9 and so on, the attack value of every soldier is higher by 4.

The battle ends at once when all units of one side are dead, also in the middle of a round. If both sides still have living units after round 40, the battle ends without a winner.

Print twelve whole numbers, each on its own line:

- Line 1: 0 if side A wins, 1 if side B wins, 2 if there is no winner.
- Line 2: the number of the round in which the battle ended.
- Lines 3 to 10: the health of the units 0 to 7 at the end.
- Line 11: the sum of the health that healers gave back. Health above the maximum does not count.
- Line 12: the number of attacks. A heal is not an attack.
