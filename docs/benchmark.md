# Benchmark: bugs that remain

Status: approved 2026-12-29. It replaces the plan to run all 20 tasks of the first agent benchmark, because a pilot showed that those tasks are too easy and give `vet check` nothing to test.

## The first benchmark

The question behind Vet is whether an agent needs fewer attempts than in Rust or Python. There is no answer yet. `agents/run.py` gives one model the same tasks in the three languages. A pilot with the four hardest of the 20 tasks showed no advantage for Vet: 10 of 12 sessions were correct at the first attempt, and the other two failed for reasons that have nothing to do with the language. Vet used about twice as many output tokens as Rust. These tasks were too easy, so the other 16 did not run.

The rest of this page is the second benchmark.

## Question

How many bugs remain in a function when the model says that it is finished?

## A session

1. The model gets a task: rules in plain text, the exact signatures of the functions for its language, and the allowed inputs. It writes functions and helper types, and no `main`.
2. Each reply has an action. `test` sends a complete program, and the harness answers with the output of the tools. `finish` ends the session, and the last tested program is graded. `finish` before any test is refused and counts as a reply.
3. A session has at most 10 replies. After the last one, the last tested program is graded.
4. The harness calls the functions with hidden inputs. The model never sees them, their number or any result of them.

The system prompt is the same for all groups, except for the language name, the commands and the Vet reference. It says that hidden inputs, also unusual ones, will test the functions, and that the model should finish only when it believes that no bug is left.

## Groups

| Group | Feedback after `test` |
| --- | --- |
| Rust | `rustc` with overflow checks, then the tests that the model wrote, with `rustc --test` |
| Python | the tests that the model wrote, as functions with the name `test_...` |
| Vet | `vet check` |
| Vet without generated inputs | compile errors and the examples that the model wrote |

The fourth group uses the same language and the same reference. The difference between the two Vet groups is the effect of the generated inputs. The prompt of each group says exactly what its commands do.

## Rules for tasks

- The task text states the allowed range of every input. All correct results and all normal intermediate values fit in 64 bits.
- Any stop on an allowed input is a failure, in every language: a panic, an exception, a bug report, a contract that is too strict, or the time limit.
- Examples in a task are neutral text, never Vet contracts. A task never tells the model to write contracts or tests.
- Types are limited to what all three languages have: whole numbers, floats, booleans, structs, enums and arrays of a fixed size, with a count where the length varies.
- Hidden inputs come from one script for each task, with a fixed seed. They mix random inputs with unusual ones. The script is written from the task text, not from the generator of Vet.
- Expected results come from two solutions that were written separately, one in Python and one in Vet. Where they differ, the task text is made clearer.
- The writer of the tasks does not read the source of Vet, only `docs/reference.md`.

## Kinds of bugs, chosen before the tasks

| Kind | Can `vet check` be expected to help? |
| --- | --- |
| 1. Zero, empty or smallest input | yes |
| 2. First and last element, one step too far | yes |
| 3. Two inputs that name the same thing | yes |
| 4. Rounding, and sums that must stay equal | only with a good contract |
| 5. A rule that is misread or forgotten | hardly |
| 6. A rare exact value, such as a leap day in a century year | hardly |
| 7. State that goes wrong after a long sequence | hardly |
| 8. Order and equal ranks | only with a good contract |

The full set has 10 tasks. At most half of them may be mainly about kinds 1 to 3.

## Results

- **Main result:** the share of sessions without any failure on a hidden input.
- Also recorded: the share of hidden inputs that fail, replies, tokens, cost, time, and if the tools still showed an error in the graded program.
- Results are shown for each task and each group, with the number of sessions. Five sessions for each cell are few, so small differences mean nothing.

## Steps

1. **Calibration:** 3 tasks, only Rust and Python, 5 sessions each, 30 sessions. Continue only if between 20 and 80 percent of the sessions leave a bug. Otherwise change the tasks. The report names every task that was changed or dropped, and why.
2. **Full run:** about 10 tasks, 4 groups, 5 sessions each. The user approves it first.

Vet, its reference and its input generator do not change between the calibration and the end of the full run. If they must change, the full run starts again. If Vet is changed because of these results, later runs need new tasks.

## Result of the calibration, 2026-12-29

**0 of 30 sessions left a bug.** The model was claude-haiku-5-5, with 5 sessions for each task in Rust and in Python. Every hidden input gave the right result: 5,175 in Rust and 5,175 in Python. The tasks were `clinic`, `playlist` and `web_order`. No task was changed or dropped. All sessions together cost $0.19.

29 of 30 sessions tested exactly one program and then finished. The mean cost of a session was $0.0069 in Rust and $0.0056 in Python.

This is outside the range of 20 to 80 percent, so the full run did not start. Vet was not part of this step, so the result says nothing about Vet itself. It says that this model makes too few mistakes in functions of 40 to 100 lines with a complete and clear text. With 0 of 30, the real rate for such tasks is probably below 10 percent.

The grading was tested before: 188 of 205 small changes to correct solutions were found by the hidden inputs, and nearly all of the others changed no result.

## Limits

- One small model, small functions, tasks written by a model for models.
- The model that wrote the tasks knows what Vet promises.
- A session in Vet carries the language reference, about 5,500 more input tokens for each reply.
