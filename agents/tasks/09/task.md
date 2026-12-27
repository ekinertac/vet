# Room bookings

Three rooms, numbered 0 to 2, are booked during one day. Times are minutes since midnight. A booking (room, start, end) uses the room from start up to end, without the minute that begins at end.

Bookings, in no special order. Bookings of one room can overlap:

(0, 540, 600) (1, 510, 570) (2, 900, 960) (0, 600, 630) (1, 560, 640) (0, 720, 780) (2, 495, 525) (1, 1000, 1040) (0, 750, 765) (2, 660, 700) (1, 690, 730) (0, 1005, 1020) (2, 930, 990) (1, 900, 905) (2, 700, 710) (0, 610, 620)

A block of a room is a longest period in which the room is used without a break. Bookings that overlap or touch belong to the same block: if one booking ends at 600 and another starts at 600, there is no break.

Print nine whole numbers, each on its own line:

- Lines 1 to 6: for room 0, then room 1, then room 2: first the number of minutes in which the room is used, then the number of its blocks.
- Lines 7 and 8: look at the time from 480 to 1080. Find the longest period inside it in which all three rooms are free. Print its start and its length. If several periods have the same length, take the earliest one.
- Line 9: the number of minutes in which at least two rooms are used at the same time.
