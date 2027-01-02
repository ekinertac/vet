# Vet: a language for AI agents

Status: approved 2026-12-27, with bootstrapping added. "Vet" is a working name. Files end in `.vet`. Items marked **(my call)** were not discussed and are easy to change.

## Intent

AI agents write good Rust because its compile errors are exact. Vet applies the same idea to runtime errors. It finds many of them before the program ships, and it reports them as clearly as a compile error.

This is a project for fun. Vet succeeds if agents solve tasks in it with fewer attempts than in Python or Rust, and if its programs run about as fast as Rust.

## Goals

- An agent can learn the language from one short reference file.
- Each construct has one correct form, and the formatter enforces it.
- A signature contains everything a caller must know: types, effects, errors and contracts.
- `vet check` finds type errors and also runs the code with generated inputs.
- Each error states what broke, where, with which values, who caused it and how to repeat it.
- Native speed, through generated C and Clang.

## Non-goals

- Short code for its own sake.
- All the features in the feature list. We take them by milestone.
- Proof that a program has no errors. Generated inputs can miss rare cases.

## Failure conditions

- `vet check` reports so many false problems that agents ignore it.
- Agents need more attempts in Vet than in Rust after they read the reference.

## Approaches

| Decision | Chosen | Not chosen |
| --- | --- | --- |
| Syntax | Rust-like and strict: familiar to models | Lisp-like tree: easy to parse, but brackets are easy to miscount. Compact symbols: short but unfamiliar |
| Backend | C, built with Clang: strong optimizer, simple output | LLVM IR directly: more control, more work |
| Release checks | Safety checks and public contracts | All checks: slow. Safety checks only: logic errors continue silently |
| Engine for `check` **(my call)** | Interpreter inside the compiler: can record value origins and stop endless loops | Instrumented native code: faster, but harder to trace and stop |

The parser and the syntax tree stay separate from the later stages, so we can change the syntax later.

## Language

```text
struct Range {
  low: Int,
  high: Int,
}

error MathError {
  Empty,
}

pub fn middle(range: Range) -> Int
  errors MathError
  requires range.low >= 0
  ensures result <= range.high
  example middle(Range { low: 2, high: 6 }) == 4
{
  if range.low > range.high {
    fail MathError.Empty;
  }
  return range.low + (range.high - range.low) / 2;
}

pub fn main()
  effects Console
{
  let value = middle(Range { low: 1, high: 9 }) catch {
    MathError.Empty => 0,
  };
  print(value);
}
```

Rules:

- `let` cannot change. `var` can change.
- Local types are inferred. Signatures always state types.
- `return` is always written. There is no hidden return value.
- No implicit conversions, no null, no exceptions, no shadowed names.
- `match` must cover every case.
- Signature clauses have a fixed order: `effects`, `errors`, `requires`, `ensures`, `example`.
- A missing `effects` or `errors` line means none. The compiler checks this, so the reader can trust it.
- `fail` raises a declared error. `?` passes it to the caller. `catch` handles it.
- Contracts can only call functions that have no effects.
- A contract marked `debug` runs only in `check` and tests.

Ownership arrives in milestone 2 with three words: `read`, `edit` and `take`. A borrow exists only during a call, so there is no lifetime syntax. The rules are in [milestone-2.md](milestone-2.md).

## Errors and bugs

These are different things:

- An **error** is an expected failure, such as a missing file. It is in the signature, and the caller must handle it.
- A **bug** is a broken rule: a bad index, overflow, division by zero or a broken contract. It stops the program.

Overflow is therefore a bug and not a declared error. This differs from the first syntax sample in our discussion, which used `errors Overflow`.

## `vet check`

1. Parse, then check names, types, effects, errors and missing cases.
2. Run every `example`.
3. Generate inputs for each function from its parameter types. Skip inputs that break the function's own `requires`.
4. Run each input in the interpreter with a step limit.
5. Reduce each failing input to a small one, then report it.

How results are judged:

- A declared error is a normal result.
- A broken `requires` in a called function is the caller's bug.
- A broken `ensures` is the function's own bug.
- An overflow that needs a number beyond 32 bits is a warning. Without this rule, every `a + b` would fail the check. **(my call)**
- If most inputs are skipped, the report says that the function was not tested well.
- Reaching the step limit is reported as "not finished", not as a bug.

An `example` of `main` can state the output:

```text
example main(list ["-c", "2"], "abc\n") == 0 prints "b\n"
example main(list ["-x"], "") == 1 prints "" prints_error "uniq: unknown option -x\n"
```

- Each text is one literal and is compared byte for byte. There are no patterns, because the output of a Vet program is always the same. A sum of texts is refused, so nobody calculates the expected text with the code under test.
- The expected text comes from the requirement and not from the program. So a report never offers the new output, and no command writes it into the source.
- Only `main` has these words. They are ordinary names everywhere else.
- `prints` without an exit code wants 0, or a program that prints the right text and then fails would pass. `prints_error` needs a stated exit code: a program that complains and ends with 0 is a usual mistake, and without the rule it would pass unseen.
- A text that is not stated is not compared. When the example breaks, the report shows the first line of a standard error that is not stated, because it often gives the reason.
- A runtime bug comes before the comparison. When an example does not finish, each stated text must begin with the output so far. If not, the example is broken (R014), because later output cannot repair a wrong start. Else it is N001, and the note says that the output was not compared completely.
- Hidden characters stand as numbers in each report, such as `\u{202e}`: control characters, characters without width, unusual spaces, and those that change the direction of text. Otherwise two different texts could look equal.

Inputs come from a fixed seed, so the same code gives the same result. `--seed` changes it.

## Reports

```text
error R012: contract broken: count > 0
  at        report.build, line 14: average(total, count)
  value     count = 0
  created   report.build, line 11: count = found - skipped
  blame     caller
  fix       check count before the call
  replay    vet check report.build --replay r1_8f2c
```

- `C` codes are compile errors and `R` codes are runtime bugs. A code never changes its meaning.
- `created` shows the operation that produced the value. Only the interpreter records it.
- `types`, after the values, stands only in a report about a function with type parameters: "checked with `T = Int`". In JSON it is `null` for all others.
- An example with a wrong output shows the first line that differs in each stated output, as a literal: `line 2` for the standard output or `stderr 2`, then `expected`. `(no more output)` means that one text ends early. A long line is cut around the first difference. In JSON this is the list `output`, and it is `null` for all other reports.
- `fix` appears only when the compiler has a specific suggestion.
- `--json` prints the same fields as JSON.
- A release build reports the code, location, contract and values. It has no `created` or `replay` line.

## Release builds

- Kept: index, overflow and division checks, and contracts on `pub` functions.
- Removed: contracts on private functions and contracts marked `debug`.
- The generated C must not use undefined behaviour. Overflow uses Clang's checked arithmetic.

## Commands in milestone 1

`vet check`, `vet run`, `vet build` and `vet fmt`. Exit codes: 0 for success, 1 for problems found, 2 for wrong usage. A built program that stops on a bug exits with 101. Otherwise its exit code is the result of `main`, 0 to 255, or 0 without a result.

## Milestones

Each milestone is a separate plan and must work before the next one starts.

1. **Core:** `Int`, `Float`, `Bool`, text literals for `print`, structs, enums, errors, `match`, loops, fixed arrays, contracts, examples, generated inputs, reports with origins and replay, C output and formatter.
2. **Memory:** text, lists, maps, generics, ownership, value limits as types, and the faster tools below.
3. **Effects:** files, clock, randomness and environment, each with a fake version for `check`.
4. **Agent tools:** `show`, `replace` and `callers` by symbol name, packages, permissions, and simple code generation.
5. **Wider use:** tasks, WebAssembly, libraries, model checking and SIMD.
6. **Apps:** a library for native windows.

Added on 2026-12-29:

- **Value limits as types (2):** a rule such as "a month is 1 to 12" is written once in a type, and generated inputs follow it. `Month.from(n)` asks whether a number from an input is inside. The limit also decides how many bytes a stored number has, so a list of numbers from 0 to 255 is as small as in C. Works since 2027-01-02, see [milestone-2.md](milestone-2.md).
- **Simple code generation (4):** for example, reading and writing a struct as JSON, without general macros.
- **Model checking (5):** tries every state that a small model can reach, and shows the shortest way to a broken rule. It uses the interpreter.
- **SIMD (5):** fast processor instructions for many values at once, in safe code only. It starts when a real program shows the need.
- **Native windows (6):** the largest item, and the last one. It needs effects, tasks and packages first.

## Speed of the tools (milestone 2)

Agreed on 2026-12-29. Agents run `vet check` after almost every change, so its time matters most. First measurement on an Apple M4 that was busy with other work, 1,000 small functions with 16,000 lines: `vet check` 5.9 s, `vet build` 1.1 s, of which Clang needs about 1.0 s.

1. **Check only what changed.** `vet check` remembers the result of each function under a hash of its code, everything that it uses, the seed and the version of Vet. A function runs again only if one of these changed. A remembered report is printed again, never left out.
2. **Use all cores.** Functions are checked in parallel, by default on every core. The output is the same, byte for byte, with any number of cores. A `--jobs` option limits the number. Memory has a limit for each job, not for the whole run, because a computer with more cores must be faster. `--jobs` lowers it.
3. **Build in parallel.** For large programs, the C code is split into several files that Clang compiles at the same time. An optimized build must not become slower code because of the split, so this starts with quick builds.
4. **A quick build** without optimization for daily work, with the same safety checks. It is not used for speed comparisons.

Points 3 and 4 work since 2026-12-30. `vet run` makes a quick build, and `vet run --release` an optimized one. `vet build` is optimized, and `vet build --quick` is not. A quick build cuts the C text into parts of about 12 functions, and Clang builds only the parts whose text is new. The finished parts are kept for all projects in one folder of the user, `~/Library/Caches/vet-cache`. `VET_CACHE_MB` is its limit, 200 MB if nobody sets it. What the last program of `vet run` needs does not count and always stays, because otherwise each run of a large program would build many parts again. So the folder is larger than 200 MB only with a program that is large itself: one with 100,000 lines needs about 63 MB and one with a million about 630 MB. A `vet run` of another program ends that, and then the large one must be built again. The numbers are in `bench/RESULTS.md`.

Point 1 works since 2026-12-30 for programs with one file, and since 2026-12-31 for programs with several. The results are in the same folder, in one index for each start file. The key of a result is a hash of the text of the function, the types and constants that it names, the same for every function that it calls, the seed, and the arguments that the function got while the examples ran. The version of Vet is a hash of its own source, so a new compiler never uses old results. A function depends on everything whose name stands in its text, also in a comment: a dependency too many costs a run, and a missing one would hide a bug. Two files can have equal names, so a name of another file counts with its prefix and the hash of what stands there now. Two errors with the same text are still two errors for `catch`, so an error also counts with the path of its file. A report also shows prefixes and paths, so the key of a result with a report holds those of its file and of all files that this one needs. The examples run in every check, because they give those arguments. One report for equal bugs, the counts and the order are also new in every check. Nothing in the output says that a result was remembered. `--replay` and `--examples-only` do not use the index. `src/remember.rs` does this.

Since 2027-01-01, a program with several files is not parsed and checked completely after each change. The index also describes the files of the last program without compile errors: the hash of each text, its `use` lines, a hash of its declarations, its counts, and for each function what it names, the texts and numbers in it, whether it waits for keys, and its result. From this, `vet check` makes a small program. Files with a new text are in it completely, and so is each file that names something that changed, also through others. What stands behind a `use` line that leads to another file now has changed too, also if both files have the same text. Of the files that these use, only the declarations are read: a signature without a body, and the body only for a function with type parameters or when a run enters it. All other files are only a name with its `use` lines. The same parser, type checks and runs then work on this small program, so no rule of the language exists twice. After a compile error the index stays as it is, so a mistake costs no more than a right change.

What comes from the index is compared with a hash of the present text, or it is only a guess that saves time. If a run enters a body that is not there, the function starts again with it. A file counts as the same without reading it only if its size, both of its times and its number on the disk are the same, and if its last change was at least 2 seconds old when Vet read it. Each doubt leads to a check of all files: no index or another seed, more than half of the files with a new text, a text that changed during the check, and the two limits for copies of types and of functions, which count over the whole program. A file with a broken example, or with a result that has no form in the index, is checked each time. `src/skip.rs` does this.

`vet run` of several files works in the same way since 2027-01-01, with an index of its own. Each part of the C text belongs to one file, and it follows from the text of this file and from the declarations of the files that it uses. This also counts for the names in the texts of reports: a type of a file without a `use` line here is shown with its whole path, such as `text/lexer.Token`, and not with a shorter name that other files could make unclear. A copy of a function with type parameters is in the code of the file that calls it, but its reports have the prefixes of the file that declares it. So all `use` lines of such a file count as declarations. The index has the keys of the finished parts of each file, and a changed body makes only the parts of its own file new. A key is a hash of the whole C text, the flags and the version of Clang, as before, so a part can never stand for another text. A part that is missing in the cache or damaged leads to a build that reads all files.

A program with more than 64 parts also gets an image: all its parts in one block for one fixed address, ready to be read into memory. A later run reads the image, links only the parts that are not in it, and writes the addresses of all functions into both. The image itself stays as it is. A part of the image is used only if its key is one of those that the program needs now. A new image is written when more than 64 parts and more than one of 16 are outside. If the finished parts for it are not in the cache any more, all files are read and the missing parts are built once. If the address is not free, or a check value in the image is wrong, the parts are linked from the cache. `src/quick.rs` and `src/load.rs` do this.

On a Mac with Apple Silicon, `vet run` puts the parts into its own memory and starts the program there, without a file: macOS looks for malware in each new program file, which takes 90 ms or more. This has two consequences. The search does not see a quick program. And a `vet` that is signed with the hardened runtime, which Apple needs to notarize it, must have the entitlement `com.apple.security.cs.allow-unsigned-executable-memory`. Without it, macOS kills `vet run` when the program starts (tested on macOS 15.6). `src/load.rs` does this, and without it the parts are linked into a file.

If the `clang` in PATH is a script that starts another Clang, Vet notices a new version of the one that `clang --version` names as `InstalledDir`. It does not notice when the script itself chooses a different Clang, for example because of a variable. Then the cache must be deleted.

Measured before and after: 1, 2, 4 and all cores, with the same program. The aim for `vet check` is at least 3 times faster on 4 fast cores, and more with more cores. One function with a very slow input still limits the total time, so large functions may also split their inputs.

Point 2 was measured on 2026-12-29 on an Apple M4 with 4 fast and 6 efficient cores and a load average between 3 and 4 from other work. Both programs have 1,000 numbered functions, with 16,000 lines in one and 15,600 in the other. They are not the program of the first measurement, so compare only inside this table. Medians of 11 and 3 runs:

| `vet check` | No bugs | About 1,100 reports |
| --- | --- | --- |
| Before | 0.93 s | 5.09 s |
| `--jobs 1` | 0.92 s | 5.09 s |
| `--jobs 2` | 0.48 s | 2.62 s |
| `--jobs 4` | 0.28 s, 3.3 times faster | 1.51 s, 3.4 times faster |
| All 10 cores | 0.17 s, 5.4 times faster | 0.96 s, 5.3 times faster |

These two programs needed at most 18 MB with 10 jobs. The worst case measured, with functions made to use as much memory as the limits allow, is about 180 MB for one job, 1.4 GB with 10 jobs and 5.6 GB with 64.

One slow function can still dominate the total time. A recursive function with 90 nested additions takes 2.5 s, and one with 8 parameters and 180 additions takes 6 to 7 s. Splitting the inputs of one function is open: they come from one row of random numbers and share a work limit, so a split would change which inputs are tried.

## Packages (milestone 4)

Agreed on 2026-12-29, after a look at pnpm, uv, Go, Cargo and Zig. These are rules, not a finished design.

1. **One global store.** Packages and build results are stored once for all projects, under the hash of their content. The store has a size limit and removes the entries that were not used for the longest time.
2. **No package folder in the project.** A project holds only a small manifest and a lock file with exact versions and hashes. The compiler reads the store directly, so it needs no links.
3. **No install or build scripts.** Fetching or building a package never runs its code. One case is still open: `vet check` runs code in the interpreter, so it must not give the code of a package real effects.
4. **Only declared packages can be imported.** A package that arrives through another package is not visible.
5. **A waiting time for new releases.** By default, a version is used only some time after it was published. The user can allow one version earlier, for example for a security correction.
6. **Permissions for each package.** The manifest lists the effects that each package may use. The compiler already knows the effects of every function, so a package that needs a new effect does not compile until the user allows it.
7. **No guessed names.** AI models invent package names, and attackers can register them. Adding a package first shows its age, use and effects. An unknown name is an error with the nearest known names, and is never installed silently.

Still open: a central registry or URLs with hashes, how versions are chosen, the length of the waiting time, and how packages with C code fit rules 3 and 6.

## Bootstrapping

The compiler moves from Rust to Vet while the language grows. The Rust compiler is stage 0.

- **Milestone 1:** all Rust. Vet has no lists, text or files yet, so it cannot hold a compiler. The Rust code stays simple to port: plain structs and enums, indexes instead of references between nodes, no macros of our own, and no outside crates in the compiler.
- **Milestone 2:** `vet build` can also produce a C library. The lexer and the formatter are ported first, and the Rust compiler links them.
- **Milestone 3:** the parser, the checks and the C output are ported. File access exists now, so the compiler can become a full Vet program.
- **Milestone 4:** the interpreter and the input generator are ported. The Rust code is then used only to start from zero.

Rules for each ported part:

- It gives the same output as the Rust version on every test program before the Rust version stops being used.
- `vet check` runs on it, so the compiler is also our largest test of the language.
- When the full compiler is in Vet, it must build itself twice with identical C output.
- The generated C of the last good compiler is kept in the repository, so a new machine needs only Clang.

A language feature enters the compiler's own code only after the previous compiler version supports it.

## How we measure milestone 1

- **Correctness:** every test program gives the same result in the interpreter and in native code.
- **Early detection:** we write 20 small programs, each with one planted bug. `vet check` must find at least 16, and report no errors in the 20 fixed versions.
- **Speed:** Fibonacci, prime sieve, n-body and Mandelbrot run within 10% of Rust in release mode with overflow checks on, on the same Mac.
- **Agents:** one model solves the same 20 tasks in Vet, Rust and Python. We record success, attempts and tokens. This is a measurement, not a pass condition, because milestone 1 has no lists or text handling.

## Left to the builder

Compiler file layout, internal data structures, the input generator's exact strategy, number formatting and the wording of messages.
