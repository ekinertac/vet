# Which bugs `vet check` finds

We planted all of these bugs ourselves. A bug counts as found only if the report has the expected code and names the function with the bug.

| Programs | Found | Planted |
| --- | --- | --- |
| Small programs, `programs/bugs` 1 to 20 | 19 | 20 |
| Small programs with lists and texts, `programs/bugs` 21 to 32 | 12 | 12 |
| Small programs with maps, `programs/bugs` 33 to 38 | 6 | 6 |
| Small programs with limited types, `programs/bugs` 39 to 41 | 3 | 3 |
| `uniq`, `cut` and `grep` in `programs/tools` | 20 | 29 |
| A second set, also in the lexer that is written in Vet | 9 | 20 |

## Small programs

`programs/bugs` has 41 programs with one planted bug each. The first 20 were written before the generator was tuned. The first run found 19, with an older generator that did not yet repeat a number within one input. The missed bug needs one exact number out of 2^64.

The next 12 work on lists and texts. All 12 were written before any of them ran, and none was changed to suit the checker. `vet check` found all 12, with each of the seeds 1 to 20. Each of them shows with an empty list, an empty text or a short list.

The next 6 work on maps, and were written before `vet check` could generate a map. None was changed after a run. `vet check` found all 6, with each of the seeds 1 to 20. This says little about harder bugs: each one shows with a map of at most a few entries, and five of the six break an `ensures` that says what is right. The examples in these programs find none of them, but the only example of `34_count_votes` is an empty list, and any example with one vote would find its bug without a generated input.

The last 3 have types with a limit, such as a month from 1 to 12. They were written after `vet check` could generate such values, but before any of them ran, and none was changed after a run. `vet check` found all 3, with each of the seeds 1 to 20, and their examples alone find none. They are easy for it: one bug shows only for the last number inside a limit, and the generator always tries the ends. Two of the three have no `ensures` about the wrong value. There the limit of the result is what finds the bug.

## Longer programs

Longer programs show the weak side. Of the 29 bugs in the three tools, `vet check` finds 20 with every seed, 19 of them through an `example`. It finds one more with about half of the seeds. Before the examples of `main` could state the output, it found 13. We wrote these output examples before we ran a bug against them. Two more examples of `cut` came later, and these numbers do not include them.

The second set went from 2 to 9 with examples, but the same author wrote these bugs and the examples. In an earlier test of the lexer, `vet check` found 5 of 12, all of them through an `example`.

A bug that only gives a wrong result is invisible when no contract and no example says what the right result is.

## Limits

`vet check` tries about 250 inputs for each function, so no report does not mean no bug. It does not find bugs that need `nan`, `inf` or a huge float.
