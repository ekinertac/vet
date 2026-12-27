# League table

Six teams with the numbers 1 to 6 played each other once. Results, written as "team - team goals : goals":

6 - 3 1:0, 6 - 4 2:2, 5 - 4 2:1, 1 - 4 2:2, 2 - 4 1:0, 5 - 3 1:0, 2 - 6 0:2, 3 - 2 0:0, 6 - 1 3:1, 4 - 3 2:2, 1 - 3 2:2, 2 - 1 1:0, 2 - 5 1:0, 5 - 1 0:0, 6 - 5 0:2

A win gives 3 points, a draw gives 1 point to both teams, and a loss gives nothing. The goal difference of a team is its goals minus the goals against it.

The table has the teams from best to worst. A team with more points is better.

All teams with the same number of points form a group. Inside a group with two or more teams, these rules decide, one after the other, until there is a difference:

1. the points from the matches between teams of this group only
2. the goal difference from the matches between teams of this group only
3. the goals scored in the matches between teams of this group only
4. the goal difference from all matches
5. the goals scored in all matches
6. the lower team number is better

The values for the rules 1 to 3 are calculated once for the complete group. They are not calculated again when some teams of the group are already separated.

Print eighteen whole numbers, each on its own line:

- Lines 1 to 6: the team numbers from best to worst.
- Lines 7 to 12: the points of these teams from all matches, in the same order.
- Lines 13 to 18: the points of these teams from the matches inside their group (rule 1), in the same order. For a team that is alone in its group, this is 0.
