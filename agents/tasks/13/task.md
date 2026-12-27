# Parking fees

A car park calculates its fees in cents. Day 0 is a Monday, day 5 is a Saturday, day 6 is a Sunday, and day 7 is a Monday again.

Each calendar day has three bands:

- night, from 0:00 to 8:00
- day, from 8:00 to 18:00
- evening, from 18:00 to 24:00

A stay goes from its start time up to its end time. Every rule looks at the part of the stay that is inside one band of one calendar day. A part with a length of 0 minutes costs nothing. For a part with more than 0 minutes:

- night: 200, whatever its length
- day, from Monday to Friday: 50 for each started 20 minutes of this part. So 1 to 20 minutes cost 50, and 21 minutes cost 100.
- day, on Saturday and Sunday: 40 for each started 30 minutes of this part
- evening, on all days: 40 for each started 30 minutes of this part

Then:

- The sum of the three bands of one calendar day is at most 1200. If it is more, that day costs 1200.
- The fee of a stay is the sum over its calendar days.
- A stay of 15 minutes or less in total is free.
- For a stay that touches three or more calendar days, the fee is reduced by 10 percent, and the result is rounded down to a whole cent. A calendar day is touched if at least one minute of the stay is in it.

Calculate the fee for these stays:

| Stay | Start | End |
| --- | --- | --- |
| 1 | day 0, 7:50 | day 0, 8:05 |
| 2 | day 1, 7:50 | day 1, 8:06 |
| 3 | day 2, 8:00 | day 2, 24:00 |
| 4 | day 4, 17:15 | day 5, 9:01 |
| 5 | day 5, 12:10 | day 7, 8:30 |
| 6 | day 3, 23:59 | day 6, 0:00 |
| 7 | day 6, 18:00 | day 6, 21:31 |

The end of stay 3 is the same moment as day 3, 0:00.

Print eight whole numbers, each on its own line: the fees of the stays 1 to 7, and then their sum.
