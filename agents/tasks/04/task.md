# Thermostat

A thermostat controls a heater for 600 minutes. All temperatures are whole numbers in tenths of a degree, so 195 means 19.5 degrees.

At the start the room has 180, the heater is off, and it has never been switched.

The outside temperature is 40 in the minutes 1 to 299 and 90 in the minutes 300 to 600.

Each minute, from 1 to 600, has these steps in this order:

1. The thermostat decides. If the heater is off and the room is below 195, it switches the heater on. If the heater is on and the room is above 215, it switches the heater off. It can switch only if the heater has never been switched, or if at least 10 minutes have passed since the last switch: a switch in minute m allows the next one in minute m + 10 or later.
2. The loss of this minute is (room - outside) / 25, rounded down.
3. The room changes: the loss is subtracted, and 12 is added if the heater is on.

Print five whole numbers, each on its own line:

1. the number of minutes in which the heater was on in step 3
2. how often the heater was switched on
3. the highest room temperature after step 3 of any minute
4. the lowest room temperature after step 3 of any minute
5. the room temperature after minute 600
