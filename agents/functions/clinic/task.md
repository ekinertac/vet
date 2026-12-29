# Clinic

One doctor treats the patients of a small clinic, one after the other. Write the function `call_times`, which finds the minute at which each patient is called.

## Input and result

Parameters:

- `patients`: 8 entries of the type `Patient`. Only the first `count` entries are real patients. The others are unused and have no meaning, but their fields are in the same ranges.
- `count`: the number of patients, from 0 to 8.
- `closing`: the minute at which the clinic closes, from 1 to 600.

All times are whole minutes. The clinic opens at minute 0, and the doctor is free then.

A `Patient` has these fields:

- `arrival`: the minute of arrival, from 0 to 600. The patients are not sorted by arrival.
- `urgency`: `Low`, `Normal`, `High` or `Emergency`.
- `treatment`: the length of the treatment in minutes, from 1 to 180.
- `patience`: how many minutes the patient is ready to wait, from 0 to 300.

Result: 8 whole numbers. Entry `i` is the minute at which patient `i` is called, or -1 if the patient is never called. Unused entries are -1.

A treatment starts at the minute of the call and takes exactly `treatment` minutes. A patient who is called at minute 10 for 20 minutes makes the doctor free again at minute 30.

## Who waits

A patient waits from the minute of arrival, this minute included, until the call. A patient who is not an emergency leaves the clinic when the wait becomes longer than `patience`: a call after exactly `patience` minutes is still possible, a later call is not. An emergency never leaves, and `patience` has no meaning for it.

## Who is next

When the doctor is free and not on a break, and at least one patient waits who can be called, the doctor calls one of them in the same minute. If nobody can be called, the doctor is idle until somebody can.

The doctor calls the patient with the highest level at that minute. From low to high, the levels are `Low`, `Normal`, `High` and `Emergency`. For each complete 30 minutes of waiting, the level of a `Low` or `Normal` patient rises by one step, but never above `High`. `High` and `Emergency` do not change.

Between patients with the same level, the one who arrived first is next. If they also arrived in the same minute, the one with the lower place in `patients` is next.

## Breaks

The doctor needs a break after 120 minutes of work. The minutes of all treatments since the last break are added together. At the opening the sum is 0.

- When a treatment ends and the sum is 120 or more, the doctor begins a break in that minute, also if nobody waits. The break takes 15 minutes. After it the sum is 0, and the doctor is free again in the minute in which the break ends.
- There is one exception. If an emergency waits in the minute in which the treatment ends, the break does not begin. The doctor treats the emergency first, and the same rule is used again when that treatment ends.
- A break is never interrupted, also not by an emergency.
- If the doctor is idle for 15 minutes or more without interruption, this counts as a break too, and the sum is 0 again. A shorter idle time does not change the sum.

## Closing

From the minute `closing` on, only emergencies who arrived before the minute `closing` can be called. All other patients who still wait at that time are never called. A treatment that began before `closing` continues to its end.

An emergency who arrives at the minute `closing` or later is never called.

## Examples

Two patients, `closing` 600. Patient 0 arrives at minute 0, is `Normal`, and needs 40 minutes. Patient 1 arrives at minute 10, is `High`, and needs 10 minutes. Both have a patience of 60. The result begins with 0 and 40, and the other entries are -1.

One more patient 2 arrives at minute 5, is `Low`, needs 20 minutes and has a patience of 44. The doctor is free at minute 40 and calls patient 1. At minute 50 patient 2 has waited 45 minutes and has left. The result begins with 0, 40, -1.
