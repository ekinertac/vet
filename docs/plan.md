# Vet Core (Milestone 1) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A `vet` command that formats, checks, runs and builds single-file Vet programs, and finds runtime bugs with generated inputs.

**Architecture:** Source goes through the lexer, the parser and the type checker, which produces a typed tree. The interpreter runs the typed tree for `vet check`. The C emitter turns the same typed tree into C, and Clang builds it for `vet run` and `vet build`. All problems, from compile errors to runtime bugs, use one `Report` type.

**Tech Stack:** Rust 1.100 with the standard library only, Clang 17, C11.

**Spec:** `docs/design.md` in the new repository (now `.scratchpad/20261227-0440-language-design.md`).

## Global Constraints

- Project folder: `~/Code/vet`. Commit to `master`. No GitHub repository until the user asks.
- No outside crates and no macros of our own.
- Tree nodes live in `Vec`s and refer to each other by index, so the code can be ported to Vet later.
- Every source file starts with a header comment: its job, what calls it, what it depends on.
- Commit messages explain why. No AI attribution in commits, code or docs.
- Exit codes: 0 success, 1 problems found, 2 wrong usage. A built program that stops on a bug exits 101.
- Codes never change meaning. `C` is a compile error, `R` a runtime bug, `N` a note.
- The same source and seed always give the same output.

## Decisions the spec left open

**Types and values**
- `Int` is 64-bit signed, `Float` is 64-bit IEEE. `Text` exists only as a literal inside `print`.
- `[T; N]` is an array, with literals `[1, 2]` and `[0; 100]`. `N` is a number literal. One type may use at most 1 MiB.
- Structs, enums and arrays are copied on assignment. Recursive types are refused.
- Enum and error variants are plain (`Color.Red`) or have named fields (`Shape.Circle { radius: 2.0 }`).
- `==` and `!=` work on all types except `Text`. Ordering works on `Int` and `Float`.
- `Float` division by zero gives infinity. `Int` division by zero, and the lowest `Int` divided by -1, are bugs.

**Syntax**
- Statements: `let`, `var`, assignment to a name, field or element, `if`, `while`, `for i in 0..n`, `match`, `return`, `fail`, `break`, `continue` and calls. There is no `+=`.
- `match` is a statement with block arms, or a value with expression arms. Patterns: variants with field names, `Int` and `Bool` literals, and `_`.
- Struct literals need parentheses in the header of `if`, `while` and `match`.
- Comparisons do not chain. Comments are `//` only.
- A call that can fail must be followed by `?` or `catch`. An `example` is the exception: there, a failure breaks the example. `example f(1) fails MathError.Empty` expects an error.
- Built-in functions: `print`, `len`, `sqrt`, `to_float`, `to_int`.
- `main` has no parameters, no result and no declared errors.
- Evaluation is left to right.

**Codes**

| Code | Meaning | Code | Meaning |
| --- | --- | --- | --- |
| C001 | Syntax | C012 | Contract has effects or can fail |
| C002 | Unknown name | C013 | Type is recursive or too large |
| C003 | Wrong type | C014 | Clause in the wrong order |
| C004 | `match` or `catch` misses a case | C015 | Bad `main` |
| C005 | Error not declared | R001 | Overflow |
| C006 | Error not handled | R002 | Division by zero |
| C007 | Effect not declared | R003 | Index out of range |
| C008 | Declared effect or error never used | R004 | Number cannot become `Int` |
| C009 | Assignment to `let` or a parameter | R006 | Call depth too large |
| C010 | Name already used | R012 | `requires` broken |
| C011 | A path has no `return` | R013 | `ensures` broken |
| N001 | Input did not finish | R014 | `example` broken |
| N002 | Most inputs were skipped | | |

## Review Focus

- Very deep nesting, such as 10,000 opening brackets: a C001 report, not a crash of the compiler. (Task 2)
- The lowest number, `-9223372036854775808`: accepted, and correct in the interpreter and in C. (Task 5)
- Names that are special in C, such as `double`, `int` or `main_`: the program builds normally. (Task 8)
- `print` inside call arguments: same order in the interpreter and in native code. (Task 8)
- Clang is missing: a clear message and exit 2, not a raw system error. (Task 8)

## Files

| File | Job |
| --- | --- |
| `src/main.rs`, `src/cli.rs` | Arguments, commands, exit codes |
| `src/lexer.rs` | Text to tokens and comments |
| `src/ast.rs`, `src/parser.rs` | Syntax tree and parser |
| `src/format.rs` | Syntax tree to canonical text |
| `src/typed.rs`, `src/types.rs` | Typed tree, and the checker for names and types |
| `src/rules.rs` | Checks for effects, errors, missing cases and returns |
| `src/report.rs` | `Report`, text and JSON output |
| `src/value.rs`, `src/interp.rs` | Values with origins, and the interpreter |
| `src/inputs.rs`, `src/verify.rs` | Input generation, shrinking, replay tokens, and `vet check` |
| `src/emit_c.rs`, `src/native.rs`, `runtime/vet_rt.h` | C output, Clang call, C runtime |
| `programs/ok/*.vet` with `.out` | Programs with expected output |
| `programs/bugs/*.vet`, `programs/fixed/*.vet` | 20 planted bugs and their fixed versions |

---

### Task 1: Project, lexer and reports

**Files:** Create `Cargo.toml`, `src/main.rs`, `src/lexer.rs`, `src/report.rs`, `docs/design.md`, `docs/plan.md`, `.gitignore`. Test: `tests/lexer.rs`, `tests/report.rs`. Use a library crate `vet` plus a `vet` binary, so tests can call the stages.

**Interfaces, produces:**
- `struct Span { start: u32, end: u32 }`
- `struct Source { name: String, text: String }`, with `line_col(u32) -> (u32, u32)` and `line_text(u32) -> &str`
- `fn lex(src: &Source) -> Result<Lexed, Report>`, where `Lexed { tokens: Vec<Token>, comments: Vec<Comment> }`
- `enum Severity { Error, Warning, Note }`
- `struct Report { code: &'static str, severity: Severity, message: String, at: Span, func: Option<String>, values: Vec<(String, String)>, created: Option<Created>, blame: Option<String>, fix: Option<String>, replay: Option<String> }`
- `enum Created { At { func: String, span: Span }, Input { func: String } }`
- `fn to_text(&Report, &Source) -> String` and `fn to_json(&Report, &Source) -> String`

- [ ] **Step 1:** Create the repository and copy the design and this plan into `docs/`.
- [ ] **Step 2:** Write failing lexer tests: `lexes_function_header` (token kinds of `pub fn f(a: Int) -> Int`), `range_is_not_float` (`0..5` gives Int, DotDot, Int), `keeps_comments` (one comment with its span), `crlf_equals_lf` (same token kinds), `bad_character_is_c001` (`let a = #;` points at `#`).
- [ ] **Step 3:** Write failing report tests: `text_matches_spec` asserts the exact R012 block from the spec's Reports section, and `json_escapes_quotes` asserts that a message with `"` and a newline is valid JSON with the fields `code`, `severity`, `message`, `file`, `line`, `column`, `func`, `values`, `created`, `blame`, `fix`, `replay`.
- [ ] **Step 4:** Run `cargo test`. Expected: the new tests fail.
- [ ] **Step 5:** Implement both files. A source that is not UTF-8 is C001.
- [ ] **Step 6:** Run `cargo test`. Expected: all pass. Commit.

### Task 2: Parser

**Files:** Create `src/ast.rs`, `src/parser.rs`. Test: `tests/parser.rs`.

**Interfaces, produces:**
- `type ExprId = u32`, `type StmtId = u32`
- `struct Ast { items: Vec<Item>, exprs: Vec<Expr>, stmts: Vec<Stmt>, comments: Vec<Comment> }`. Every node has a `span`.
- `fn parse(src: &Source) -> Result<Ast, Vec<Report>>`
- `fn dump(ast: &Ast) -> String`: the tree as nested text without spans, for tests

- [ ] **Step 1:** Write failing tests: `parses_spec_sample` (the full sample in the spec parses into 4 items), `precedence` (`1 + 2 * 3 < 4 && !a` dumps as `(&& (< (+ 1 (* 2 3)) 4) (! a))`), `comparison_does_not_chain` (`a < b < c` is C001), `clause_order` (`requires` before `errors` is C014, with a fix that names the correct order), `struct_literal_in_if_needs_parens`, `reports_two_errors` (errors in two functions give two reports), `deep_nesting_is_c001` (10,000 `(`).
- [ ] **Step 2:** Run them. Expected: fail.
- [ ] **Step 3:** Implement a recursive descent parser with a nesting limit of 200. After an error, continue at the next top-level `fn`, `pub`, `struct`, `enum` or `error`.
- [ ] **Step 4:** Run `cargo test`. Expected: pass. Commit.

### Task 3: Formatter

**Files:** Create `src/format.rs`, `src/cli.rs`. Test: `tests/format.rs`.

**Interfaces:** Consumes `parse`, `dump`. Produces `fn format(ast: &Ast) -> String` and `fn run(args: Vec<String>) -> i32` in `cli.rs`.

- [ ] **Step 1:** Write failing tests: `sample_is_unchanged` (the spec sample formats to itself), `normalizes_layout` (the sample on as few lines as possible formats to the sample), `is_stable` (formatting twice equals once, for every file in `programs/`), `keeps_meaning` (`dump` is equal before and after), `keeps_comments` (comments before items, before statements and at line ends stay; a comment inside an expression moves above its statement), `removes_extra_parens` (`(a * b) + c` becomes `a * b + c`).
- [ ] **Step 2:** Run them. Expected: fail.
- [ ] **Step 3:** Implement: 2 spaces, 100 columns, one item per line with a trailing comma when a list does not fit.
- [ ] **Step 4:** Add `vet fmt FILE...` (writes the file) and `vet fmt --check FILE...` (exit 1 if a file would change). A file with syntax errors stays untouched.
- [ ] **Step 5:** Run `cargo test`. Expected: pass. Commit.

### Task 4: Names, types and rules

**Files:** Create `src/typed.rs`, `src/types.rs`, `src/rules.rs`. Test: `tests/compile_errors.rs`.

**Interfaces, produces:**
- `enum Ty { Int, Float, Bool, Text, Unit, Array { elem: TyId, len: u32 }, Struct(u32), Enum(u32), Error(u32) }`, with `type TyId = u32`
- `struct Program { types: Vec<Ty>, structs: Vec<StructDef>, enums: Vec<EnumDef>, funcs: Vec<Func>, exprs: Vec<TExpr>, stmts: Vec<TStmt> }`. Error types are `EnumDef`s with a flag.
- `struct Func { name: String, is_pub: bool, params: Vec<Local>, locals: Vec<Local>, ret: TyId, errors: Vec<u32>, uses_console: bool, requires: Vec<Contract>, ensures: Vec<Contract>, examples: Vec<Example>, body: Vec<StmtId> }`
- `struct Contract { expr: ExprId, debug: bool, span: Span }`
- `fn check_types(ast: &Ast) -> Result<Program, Vec<Report>>`, which also calls `fn check_rules(&Program) -> Vec<Report>`

- [ ] **Step 1:** Write one failing test for each code from C002 to C013 and C015. Each test uses a program of at most 10 lines and asserts the code and the line. Also write: `similar_name_fix` (`totl` suggests `total`), `missing_cases_are_listed` (C004 names the missing variants), `infinite_while_needs_no_return` (`while true` without `break`), `spec_sample_is_clean`, `many_errors_in_one_run`.
- [ ] **Step 2:** Run them. Expected: fail.
- [ ] **Step 3:** Implement in two passes: declarations first, then bodies. After a wrong type, use an "unknown" type that causes no further reports.
- [ ] **Step 4:** Run `cargo test`. Expected: pass. Commit.

### Task 5: Interpreter with origins

**Files:** Create `src/value.rs`, `src/interp.rs`. Test: `tests/interp.rs`, `programs/ok/*.vet`.

**Interfaces, produces:**
- `enum Value { Int(i64, Origin), Float(f64, Origin), Bool(bool, Origin), Array(Vec<Value>), Struct(Vec<Value>), Enum { variant: u32, fields: Vec<Value> }, Unit }`
- `struct Origin { func: u32, span: Span }`. The function index `u32::MAX` means "generated input". Reading a variable keeps the origin, and an operation or literal sets a new one.
- `struct Limits { steps: u64, depth: u32 }`
- `enum Outcome { Done(Value), Failed(Value), Bug(Report), Skipped, NotFinished }`
- `fn call(p: &Program, func: u32, args: Vec<Value>, limits: &Limits, out: &mut String) -> Outcome`. `Skipped` means that the arguments break the function's own `requires`.
- `fn float_text(f64) -> String`

- [ ] **Step 1:** Write at least 12 programs in `programs/ok/` with `.out` files. Cover arithmetic, loops, structs, enum fields, `match` in both forms, arrays, copy on assignment, `?`, `catch`, recursion, short-circuit logic and floats.
- [ ] **Step 2:** Write failing tests: `ok_programs_match_output`; one test each for R001, R002, R003, R004, R006, R012 and R013 that asserts line and values; `origin_survives_variables` (a zero made on line 3 and passed through two variables reports line 3); `requires_blames_caller`; `ensures_blames_function`; `endless_loop_is_not_finished`; `lowest_int_literal`; `float_text_values` (`1.0`, `0.1`, `1e300`, `-0.0`, `nan`, `inf`).
- [ ] **Step 3:** Run them. Expected: fail.
- [ ] **Step 4:** Implement. All integer operations use Rust's `checked_*` functions. The depth limit is 1,000, and the interpreter runs on a thread with a 256 MiB stack.
- [ ] **Step 5:** `float_text` tries `{:.*e}` with 1 to 17 digits and takes the first text that parses back to the same number. It prints normal notation for exponents from -5 to 16 and always shows a decimal point there. The C runtime uses the same method.
- [ ] **Step 6:** Run `cargo test`. Expected: pass. Commit.

### Task 6: Generated inputs and `vet check`

**Files:** Create `src/inputs.rs`, `src/verify.rs`. Modify `src/cli.rs`. Test: `tests/check.rs`.

**Interfaces, produces:**
- `struct Rng`, a SplitMix64 generator with `new(seed: u64)` and `next(&mut self) -> u64`
- `enum Range { Small, Full }`
- `fn draw(p: &Program, ty: TyId, range: Range, rng: &mut Rng) -> Value`
- `fn shrink(p: &Program, func: u32, args: Vec<Value>, fails: &mut dyn FnMut(&[Value]) -> bool) -> Vec<Value>`
- `fn encode(p: &Program, func: u32, args: &[Value]) -> String` and `fn decode(p: &Program, func: u32, token: &str) -> Result<Vec<Value>, String>`
- `struct CheckOptions { seed: u64, only: Option<String>, replay: Option<String> }`
- `fn verify(p: &Program, opts: &CheckOptions) -> Vec<Report>`

**Rules:**
- Each function gets 200 `Small` inputs and then 50 `Full` inputs, with 100,000 steps for each.
- `Small` keeps every `Int` inside 32 bits: half between -10 and 10, one quarter near number literals from the program, one quarter anywhere in the range. `Full` adds the 64-bit limits and values near them.
- R001 found only with `Full` inputs is a warning. Every other bug is an error.
- One report for each code and source position.
- Shrinking makes at most 500 attempts, and the code and position must stay the same. It tries zero, then half, then one step closer to zero. Enums move to earlier variants.
- N001 appears if at least one input did not finish. N002 appears if more than half were skipped.
- Token: `r1_` plus hex. It holds two bytes of a hash of the parameter types, then the values in order. An `Int` is a zigzag varint, a `Float` is byte 01 and 8 bytes, and a run of zeros is byte 00 and a varint count. Zeros at the end are left out.
- `created` and `replay` are filled in here. `fix` is a fixed sentence for each R code that names the failing value.

- [ ] **Step 1:** Write failing tests: `finds_division_by_zero`, `shrinks_to_smallest` (a bug for `n > 100` reports `n = 101`), `plain_add_is_warning` (exit 0), `declared_error_is_fine`, `uses_literals` (finds a bug at `n == 48213`), `same_seed_same_output`, `replay_repeats_bug` (the printed command gives the same report), `replay_refuses_changed_signature` (exit 2), `token_round_trip` (all types), `mostly_skipped_is_n002`, `broken_example_is_r014`, `console_output_is_hidden`, `check_accepts_json`.
- [ ] **Step 2:** Run them. Expected: fail.
- [ ] **Step 3:** Implement `vet check FILE[.FUNCTION] [--seed N] [--replay TOKEN] [--json]`. The spec's `vet check report.build` means function `build` in `report.vet`. With compile errors, no code runs. Only errors give exit 1.
- [ ] **Step 4:** Run `cargo test`. Expected: pass. Commit.

### Task 7: Planted bugs

**Files:** Create 20 files in `programs/bugs/` and 20 in `programs/fixed/`. Test: `tests/planted.rs`.

- [ ] **Step 1:** Write the 20 pairs before looking at results. Each bug file names its line in the first comment: `// bug: line 12`. Mix: 4 index, 3 division, 3 overflow, 3 broken `requires`, 4 wrong logic caught by `ensures`, 1 deep recursion, 1 number conversion, 1 bug that needs one rare value out of 2^64.
- [ ] **Step 2:** Write `finds_at_least_16_of_20` (an error on the named line) and `fixed_versions_are_clean` (no errors). The first test prints the missed files.
- [ ] **Step 3:** Run `cargo test --test planted`. If fewer than 16 are found, improve the generator, not the programs.
- [ ] **Step 4:** Commit with the exact count in the message.

### Task 8: C output, `vet build` and `vet run`

**Files:** Create `src/emit_c.rs`, `src/native.rs`, `runtime/vet_rt.h`. Modify `src/cli.rs`. Test: `tests/native.rs`.

**Interfaces, produces:**
- `fn emit_c(p: &Program, src: &Source) -> String`
- `fn build(c: &str, out: &Path) -> Result<(), String>`

**Rules:**
- User names get the prefix `v_`. Arrays are C structs that hold an array. A function that can fail returns a struct with a tag and a union.
- Each call and each operation that can stop the program goes into its own temporary variable, in source order. C does not define argument order.
- Arithmetic uses `__builtin_add_overflow` and its relatives. Stop functions are `cold` and `noreturn`.
- Clang flags: `-std=c11 -O3 -ffp-contract=off -fno-finite-loops -Wall -Werror=return-type`. The third keeps floats equal to the interpreter, and the fourth stops Clang from removing endless loops.
- Contracts on private functions and `debug` contracts are left out.
- A stack overflow is caught with a signal handler on its own stack, and reported as R006.
- Bug reports go to stderr, with exit 101.
- `vet run FILE` builds in a temporary folder, runs the program and returns its exit code. `vet build FILE -o OUT` also accepts `--emit-c`.

- [ ] **Step 1:** Write failing tests: `ok_programs_match_interpreter` (output of all `programs/ok` files), `fixed_programs_match_interpreter`, `argument_order`, `c_names_are_safe` (functions and fields named `double`, `int`, `struct_`), `lowest_int`, `overflow_exits_101`, `deep_recursion_is_r006`, `public_contract_is_kept`, `private_contract_is_removed`, `debug_contract_is_removed`, `missing_clang_is_exit_2` (empty `PATH`).
- [ ] **Step 2:** Write `random_calls_match`: for each function in `programs/ok` without console output, 50 drawn inputs give the same result in one generated C test program and in the interpreter.
- [ ] **Step 3:** Run them. Expected: fail.
- [ ] **Step 4:** Implement. Build test programs in parallel, limited to the number of CPU cores.
- [ ] **Step 5:** Run the native tests again with `-fsanitize=undefined,address` through the variable `VET_CFLAGS`. Expected: no reports. `deep_recursion_is_r006` is excluded, because the sanitizer handles that signal itself.
- [ ] **Step 6:** Run `cargo test`. Expected: pass. Commit.

### Task 9: Speed

**Files:** Create `bench/{fib,sieve,nbody,mandelbrot}.vet`, the same four in Rust, `bench/run.py` and `bench/RESULTS.md`.

- [ ] **Step 1:** Write the pairs with the same algorithm and the same output. The Rust versions are normal, idiomatic Rust, built with `rustc -C opt-level=3 -C overflow-checks=on`.
- [ ] **Step 2:** Write `run.py`: check equal output, then run each pair 10 times in alternating order and print the median and the ratio. Choose sizes near 0.3 seconds, so the full run stays under a minute.
- [ ] **Step 3:** Run it. Expected: each ratio is 1.10 or less. If not, look at the assembly for that program and fix the C output. If a ratio stays above 1.10, record the reason in `RESULTS.md` and tell the user.
- [ ] **Step 4:** Commit with the numbers and the machine.

### Task 10: Reference and agent benchmark

**Files:** Create `docs/reference.md`, `README.md`, `agents/tasks/01..20/{task.md,expected.txt}`, `agents/run.py`. Test: `tests/reference.rs`.

- [ ] **Step 1:** Write `docs/reference.md`: the full language, the commands and all codes, in at most 2,500 words.
- [ ] **Step 2:** Write the test `reference_samples_compile`: each `vet` code block in the reference passes `vet check`.
- [ ] **Step 3:** Write 20 tasks that need only numbers, structs, enums and arrays, each with hidden expected output. No task repeats a program from `programs/`.
- [ ] **Step 4:** Write `run.py`: for each task and language, start one fresh agent session with the task, the compiler command and a limit of 10 attempts. The Vet sessions also get the reference. Record success, attempts and tokens.
- [ ] **Step 5:** Test it with 1 task in 3 languages. Then **stop and ask the user** before the full run, because it starts 60 agent sessions.
- [ ] **Step 6:** Write `README.md` in the user's format: description and result first, setup second. Commit.
