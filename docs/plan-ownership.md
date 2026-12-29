# Ownership, Lists, Text and Generics (Milestone 2, Part 2) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Vet programs can hold and change text and lists of any type, without a garbage collector, a leak or undefined behaviour.

**Architecture:** The checker builds the typed tree as today. A new pass, `src/own.rs`, follows each owned value through the tree, reports wrong uses, and writes into the tree where memory is freed. The C output only follows these notes. The interpreter runs the same tree with shared values, so a borrow costs nothing there.

**Tech Stack:** Rust with the standard library only, Clang 17, C11.

**Spec:** [milestone-2.md](milestone-2.md), sections "Ownership", "Lists and text", "Generics" and "What `vet check` does with all this". Issues #5, #6 and #7. The base is [design.md](design.md).

An agent gets its own task and everything above "Task 1". The rules there have numbers such as O3, and each task names the ones that it implements.

## Global Constraints

- No outside crates and no macros of our own in the Rust code. Tree nodes live in `Vec`s and refer to each other by index.
- New code in `src/lexer.rs` and `src/format.rs` uses no closures, because these files are ported next. The closures that are there now stay until part 4.
- Every source file starts with a header comment: its job, what calls it, what it depends on. Correct the header when a task changes a fact in it.
- Commit messages explain why. No AI attribution in commits, code or docs.
- A code never changes its meaning. Exit codes stay: 0, 1, 2, and 101 for a bug in a native program.
- The same source and seed always give the same output. A program without the new types keeps its inputs, reports and `r1_` tokens, byte for byte.
- After each task, interpreter and native code agree on every program in `programs/`, `cargo test` passes, and a form that is not ready gets a report and never a panic.
- `tests/reference.rs` compares the code table of `docs/reference.md` with the codes in `src/`. So a task that adds a code also adds its row, and corrects each sentence that became false. Task 2 raises the word limit in this test to 3,300 (question 5).
- Another branch changes `src/verify.rs` and `src/cli.rs` for parallel checks. Values must be `Send`, and no state is global.

## Review Focus

- A call with `edit x` fails halfway: the caller keeps the changes made before the error, in both engines, and nothing leaks. (Task 3)
- `x = f(x)`, `x = f(edit x)` and `s.a = g(edit s)`: the old value is freed after the new one is ready. (Task 3)
- A value is taken before a `continue`, or in a `while true` that ends with `break`: a clear C017 or exactly one free. (Task 2)
- Text with characters of 2, 3 and 4 bytes in cuts, literals, `for` and the values of a report. (Task 4)
- Empty text, empty list and an empty part at the very end, `x[len(x)..len(x)]`, in every built-in function under the sanitizer. (Tasks 4, 6 and 7)

## Grammar and layout

**G1. Words.** `list` becomes a keyword, because `list [0]` and an element of a local named `list` look the same. `read`, `edit`, `take`, `where` and `old` are not keywords. The parser knows the first three by the name that follows (`edit x`), and `where` by its place after the result type. So `fn take(..)`, a local `read` and `struct Order` stay valid.

**G2. New built-in names** are `copy push pop insert remove swap append byte_at to_text old`, and the types `List` and `Option`. They are reserved like `len` today, so each name has one meaning in every program. `Equal` and `Order` are known only inside `where`. These programs need new names (Task 1 does it):

| File | Change |
| --- | --- |
| `programs/ok/copies.vet` | local `copy` becomes `changed` |
| `programs/bugs/03_ring_queue.vet` and the fixed version | `push` becomes `put`, `pop` becomes `next` |
| `agents/solutions/17.vet` | `push` becomes `push_value`, `pop` becomes `pop_value` |
| `agents/solutions/15.vet` | local `list` becomes `ranks` |
| `docs/reference.md` | local `list` becomes `smallest_first` |

**G3. Grammar.** New or changed rules:

```text
type      = Name [ "<" type { "," type } ">" ] | "[" type ";" N "]" | "[" type "]"
item      = "fn" name [ params_t ] .. | "struct" Name [ params_t ] .. | "enum" Name [ params_t ] ..
params_t  = "<" Name { "," Name } ">"
param     = [ "read" | "edit" | "take" ] name ":" type
clause    = "where" Name ":" ability { "," Name ":" ability }        (first clause, at most once)
argument  = "edit" expr | expr
primary   = "take" path | "list" [ "<" type ">" ] "[" .. "]" | Name "<" types ">" "." Variant | 'c'
list body = nothing | expr { "," expr } | expr ";" expr
postfix   = expr "[" expr ".." expr "]"
for       = "for" name "in" expr [ ".." expr ] block
pattern   = .. | 'c' | "text"
```

- `[T]` without a length is only allowed for an `edit` parameter (O9). Elsewhere it is C001 with the fix "write `List<T>`".
- Type arguments in an expression stand only after `list` and before `.Variant`. The parser accepts `Name <` as type arguments only if it finds the matching `>` and then a `.`; `a < b > .` is never valid otherwise. `f<Int>(x)` is C001 with the fix "remove `<Int>`: the types follow from the arguments". `error` declarations have no type parameters.
- Both ends of a part are written. `x[a..]` is C001 with the fix "write `x[a..len(x)]`".
- A part cannot have `[..]` or `.name` after it.
- A character literal holds one character, or one of `\n \t \r \\ \'`. A text gets the new escape `\r`. Its token is `Char(u32)`. Its value is an `Int`: `'a'` is 97, `'é'` is 233.
- `where` before all other clauses, else C014. The order in its text is now `where, effects, errors, requires, ensures, example`.

**G4. Canonical layout.** `fn first<K, V>(edit out: List<Int>, key: K) -> Option<V>`. `where T: Equal, K: Order` is one line, indented as other clauses, and the `{` then stands alone. `list [1, 2]` and `list<Int> []` have one space before `[`. `x[a..b]` and `0..n` have no spaces around `..`; an end that is a binary operator needs no parentheses. A list that is too wide breaks like an array: `list [`, one element per line with a comma, `]`. Characters and texts are written with the escapes above and otherwise as they are.

## Ownership rules

**O1. Plain and owned.** `Text`, `List<T>` and every array, struct, enum or error that holds one of them are owned. In a generic function, `T` counts as owned. All other types are plain, and nothing changes for them.

**O2. Two kinds of positions.** A *place* is a variable with fields, elements or a part after it. All other expressions *make* a value: a literal, a call, `take x`, `copy(x)`, `match`.

| Position | Kind |
| --- | --- |
| `let`, `var`, assigned value, `return`, `fail`, struct field, enum payload, element of an array or list, argument of a `take` parameter, value of `push` and `insert`, each case of a `match` or `catch` that gives a value | **gives**: an owned place needs `take` or `copy`, else C016 |
| argument of a `read` parameter, `print`, `len`, `copy`, `to_text`, `byte_at`, both sides of `==`, `<` and their relatives, the second argument of `append`, the base of `[ ]` and `.`, what `match` and `for` look at | **looks**: nothing is written, nothing is copied |
| argument of an `edit` parameter | **changes**: `edit` and a place that can change |

- `return x;` needs no `take` when `x` is a whole variable that the function owns (question 2). `return take x;` is C021 there. A field still needs it: `return take state.out;`.
- `[x; N]` and `list [x; n]` with an owned `x` are C003: "an owned value cannot be repeated". The fix is a loop with `push`.
- A made value that nobody keeps lives until the end of its statement. In the condition of `if` and `while` it is freed before the block starts. For `match` and `for` it lives until the statement ends.

**O3. `take`** works on a variable, or on a field path `s.a.b` of a variable, that the function owns or has as `edit`. It does not work on an element, a `read` parameter, or a name that looks into another value (O6, O7): C021, with the fix `copy(..)`, `remove(edit xs, i)` or "declare the parameter with `take`". After `take s.a`, the whole `s` and `s.a` cannot be used, and the other fields can. An assignment gives the name or the field a value again. `take` or `copy` on a plain value is C021, because plain values are copied anyway.

**O4. One state at each point.** The pass knows for each point which paths are gone. Where two ways meet (after `if`, `match`, `catch`, `&&`, `||` and a loop), a path that is gone on one way counts as gone on all. The other ways free it just before they meet. So a program needs no hidden flag, and a use after that is C017.

- A loop body can take an outside variable only if each way back to the start of the loop gives it a value again. Otherwise C017 names the line of the `take`: "an earlier round of this loop takes it".
- At each way out of a function (`return`, `fail`, `?`, the end), every `edit` parameter must be complete, else C017 at that way out.

**O5. Assignment.** The value is made first, then the old value is freed, then the new one is stored. A `take` parameter cannot change, as all parameters except `edit`: `var items = take given;` costs nothing. `edit` needs a `var`, an `edit` parameter, or a path of one, else C009 with today's text.

**O6. `match` on an owned enum.** If it looks at a place, the names in a pattern look into it: a plain field is copied as today, and an owned field is like a `read` parameter. If it looks at a made value, for example `match take token` or `match pop(edit xs)`, the case owns the fields, and fields without a name are freed. `catch` always owns the fields of the error. To change a payload, take the value apart and store a new one. There is no `match edit`.

**O7. `for x in items`** goes over a list, an array, a part or a text. `x` is a copy of a plain element, looks at an owned element, and is a character number for a text. It never changes. It looks at the elements also in `for x in take items`. An `Int` range works as today.

**O8. Overlap (C018).** Compare two paths step by step from the variable. They are different only if a step is a field and the names differ. Two indexes always count as equal, so `a[0]` and `a[1]` overlap, while `xs[i].name` and `xs[j].size` do not. These are errors:

1. In one call: an `edit` argument overlaps another `edit` argument or an owned `read` argument.
2. In one call or operator: an argument looks at an owned place, and another argument has an `edit` or `take` of an overlapping path inside it, as in `f(xs, g(edit xs))`.
3. An index, or the value of an assignment to an element, changes the list that the index belongs to: `xs[i] = pop_one(edit xs);`.
4. Inside a `for` or a `match` that looks at a place: an `edit`, `take` or assignment of an overlapping path. For a `match` only if the case has an owned name.

Plain arguments are calculated before the call, so `swap(edit xs, 0, len(xs) - 1)`, `push(edit xs, xs[0])` and `next(edit s) + next(edit s)` are fine.

**O9. A part** `x[a..b]` of a list, array or text can stand in each position that looks. Its type is `List<T>` or `Text`, also for an array, so `count(board[0..3])` works for `read items: List<Int>`. A whole array is passed as `board[0..len(board)]`. In a position that gives, it is C016 with the fix `copy(x[a..b])`. An `edit` parameter takes a part only if its type is `[T]`, a run of elements with a fixed length (question 1). It accepts a list, an array and a part. Inside the function it has the type `List<T>`, its elements can change, and each use that could change the length is C021. A part of a text can never be edited.

**O10. Expressions with `edit`.** Evaluation stays from left to right, and a plain operand is read when its turn comes. The interpreter does this already. The C output does not copy a path today, and its header says why. The new rule for it: a plain operand that is a path goes into a temporary if a later operand of the same call or operator contains an `edit` of the same variable, and also if it is passed as a pointer in a call with an `edit` of the same variable. The header of both files must say this.

**O11. Contracts.** `requires` and `ensures` cannot contain `edit` or `take` (C012, "a contract cannot change a value"). `copy(..)` is allowed. In `ensures`, an `edit` parameter has its new value. A `take` parameter is gone (C017, fix "use `old(..)`").

- `old(e)` is allowed only in `ensures`, else C002 "`old` is only known in `ensures`". `e` is calculated once, after all `requires` and before the body, also if a `&&` skips the place where it stands. It cannot use `result`, a name from a pattern of the clause, or another `old`.
- `old` gives its value, so an owned path needs a visible copy: `old(copy(items))`. Usually a number is enough: `ensures len(items) == old(len(items)) + 1`. The reason: contracts of `pub` functions stay in native programs, and a hidden copy of a long list on each call would be slow.
- An `old` is left out of native code together with its `ensures`.

**O12. Examples.** Only in an `example`, `edit` can stand before a made value: `example add_price(edit list [1], 5)`. An example can now be a call without a result, and it holds if the call ends normally and all contracts hold. An array literal cannot follow `edit`, because `edit [1, 2]` reads like an index: call a small function with a `var` there. To test the new value, write `ensures`, or a small function that returns it.

**O13. Recursive types** stay C013, also through `List` and `Option`. The fix is "keep the values in a list and store an `Int` index here". So every value has at most 200 levels, and freeing cannot fill the stack.

## Built-in functions

| Function | Result and rules |
| --- | --- |
| `len(x)` | `Int`: elements of an array, list or part; bytes of a text |
| `copy(x)` | A new value of the same owned type |
| `push(edit items, value)` | Adds at the end |
| `push(edit text, c)` | Adds the character with number `c`. R010 if there is none |
| `pop(edit items)` | `Option<T>`: the last element, `Option.None` if empty |
| `insert(edit items, i, value)` | `i` from 0 to `len(items)`, else R003 |
| `remove(edit items, i)` | `T`: takes the element out. A bad `i` is R003 |
| `swap(edit items, i, j)` | List, array or `[T]`. A bad index is R003. `i == j` is allowed |
| `append(edit text, other)` | Adds a text or a part. Not for lists |
| `byte_at(text, i)` | `Int` from 0 to 255. A bad `i` is R003 |
| `to_text(x)` | `Text` from `Int`, `Float` or `Bool`, the same as `print` shows |
| `print(x)` | Now also any `Text` |

- `list [value; n]` makes `n` copies of a plain value. `n` is any `Int`.
- `==` and `!=` work on all types that hold no unknown `T`. `<` and its relatives work on `Int`, `Float` and `Text`; texts compare byte by byte.
- `match` also works on a `Text` or a part, with text literals and `_` last.
- `text[i]` is C003 with the fix `byte_at(text, i)`. `a + b` on texts is C003 with the fix `append(edit a, b)`.
- `Option` is `enum Option<T> { None, Some { value: T } }`. `None` is first, so it is the simplest value for shrinking. `Option` has no functions of its own.
- `pop` and `remove` need an owner of the list, not a `[T]`.
- Not in this part: search, split, join, and reading a number from a text. Programs can write them.

## Codes

New rows, with the message and the `fix`. Names in the texts are examples.

| Code | Meaning | Message | Fix |
| --- | --- | --- | --- |
| C016 | Owned value would be copied silently | "`prices` is owned, so it is not copied here" | "write `take prices` to give it away, or `copy(prices)`". Only `copy` when `take` cannot work |
| C017 | Value may be gone | "`prices` was taken on line 8", "`prices` may be gone: an earlier round of this loop takes it on line 8", "`state.code` has no value at this `return`" | "write `copy(prices)` on line 8, or give `prices` a new value first" |
| C018 | Value used in two ways at the same time | "`edit prices` and `prices[0].name` overlap in this call", "`prices` cannot change while the `for` on line 4 reads it" | two elements: "use `swap(edit prices, i, j)`"; a loop: "loop over `0..len(prices)` and use the index"; else "store `copy(..)` in a `let` first" |
| C019 | Type cannot be inferred | "the element type of this list is not known", "the type of `Option.None` is not known here" | "write `list<Int> []` with the right type", "write `Option<Int>.None` with the right type" |
| C020 | Type has no `Equal` or `Order` | "`<` on `T` needs `Order`", "`largest` needs `Order` for `T`, but `Kind` has none" | "add `where T: Order` to the signature of `largest`"; none for the second |
| C021 | `read`, `edit` or `take` is missing or wrong | "the owned parameter `prices` needs a mode", "`add` changes `prices`", "`n` is plain, so it is copied", "`prices` belongs to the caller", "`items` has a fixed length here" | "write `read prices: ..` to look, `edit` to change it, or `take` to own it", "write `edit prices`", "remove `take`", "write `copy(prices)`, or declare the parameter with `take`", "declare `edit items: List<Int>`" |
| R007 | Cut inside a character | "byte 2 is inside a character, so the text cannot be cut there" | "move `i` to the start of a character" |
| R008 | No memory | "the program needs more memory than it can get" | none, native only |
| R009 | Length below 0 | "a list cannot have the length -1" | "check `n >= 0` before this list" |
| R010 | Number is not a character | "55296 is not the number of a character" | "check `c` before `push`" |

- Used in wider cases with the same meaning: R003 ("index 4 is outside a list of length 4", "part 3..9 is outside a text of length 5", "place 6 is outside the places 0 to 5 for `insert`"), C003, C009, C012, C013 (O13 and T5), C014.
- `read` on a plain parameter is C021 with the fix "remove `read`". `edit` is allowed on every type.
- R005 and R011 stay unused.

## Generics

- **T1. Where they are.** Functions, structs and enums have type parameters. Every type parameter must be used in a parameter type (function) or in a field (struct, enum), else C019 at its declaration. So the arguments always decide, and a call never writes types.
- **T2. Inference** goes one way. An expression is checked with the type that its position wants, if that is known: parameter, field, result, assigned variable, the other elements, and the left side of `==`. This gives `list []` and `Option.None` their type in most places. A `let` wants nothing, so `var best = Option<Int>.None;` is needed there. For a call, arguments are checked from left to right. Each one either matches the parameter type and fixes a `T`, or is checked with what is already fixed. A second, different type for the same `T` is C003.
- **T3. Abilities.** Without `where`, a function can store, give, copy and drop a `T`. `where T: Equal` allows `==`. `where T: Order` allows `==` and `<`. Every type has `Equal`. `Int`, `Float` and `Text` have `Order`. `print` and `to_text` never accept a `T`. One name has one ability.
- **T4. Two rounds.** Round 1 checks everything with `T` as an unknown owned type (`Ty::Param`), and all reports come from it. If the program has generic functions and no reports, round 2 runs the same checker again with real types and builds the program that runs. In round 2, `T` can be plain, so inside a copy of a generic function `read`, `take` and `copy` on a plain value are accepted (no C021) and mean a plain copy. Any other report than C013 is then a mistake of the compiler. A program without generic functions has only round 1, so its cost does not change.
- **T5. Copies.** One `Func` for each function and list of types, found with a work list. More than 10,000 copies, or a type with more than 200 levels, is C013 at the call that asks for it: "this call needs endless many types". The text of a type name stops after 200 characters with `..`, because names can double at each level.
- **T6. Where copies live.** `Program::funcs` holds the declared functions first, in source order, and a generic one stands there with `Int` for each type parameter. All other copies follow after them. `Program::declared` is the count of the first part. `function_at`, `Literals::own`, `verify` and `vet check FILE.FUNCTION` use only the first part. Reports use the plain name without types.
- **T7. Checked types.** `vet check` runs a generic function only with `Int` for each type parameter (question 6). The body can only move, copy and compare a `T`, so an `Int` shows the same bugs as another type. The replay token needs no types.
- **T8. C names.** A copy of a generic function is `g7_NAME` with its number in `funcs`. Other functions stay `v_NAME`.

## Interpreter

- **I1. Values.** `Value` gets `Text` and `List`, and `Array` changes to the same shared form. `Items { all: Arc<Vec<Value>>, start: u32, end: u32 }` and `Chars { all: Arc<String>, start: u32, end: u32 }` are views. A clone costs the same for each length. A change uses `Arc::make_mut` after the value was moved out of its place, so there is one owner and no copy. `Value` stays at 32 bytes or less; a unit test checks it. The reason for `Arc` and not for references into the slots: the code stays small, and values can move between threads.
- **I2. `read`** gets a clone of the view. **`take`** moves the value out and leaves `Value::Unit`. **`edit`** moves the value out of the caller's place into the slot of the called function. The frame remembers the place, and the value moves back when the call ends normally or with an error. A `[T]` moves the whole list with another `start` and `end`, and gets its old ones back.
- **I3. No hidden second owner.** `Free` statements (S2) also run here and set the slot to `Unit`. Names that look into a value are cleared when their block ends. Otherwise the next `push` would copy the whole list, and a loop would become quadratic.
- **I4. Steps** stay the only limit, and they also limit memory. Each built-in costs 1 step. Making, copying and comparing cost 1 more for each 16 elements or 64 bytes, counted before the memory is used. `insert` and `remove` cost the same for the elements that they move. So one run of 100,000 steps can never hold more than 1.6 million values, about 100 MB with spare room. A run over the limit is N001, as the spec asks. The step costs of plain arrays do not change.
- **I5. Origins.** Every element keeps its own origin. A `Text` and a `List` also have one: the literal or call that made it, or the last built-in that changed its length. `created` for R003 names the origin of the index, and of the list if the index is a literal. For R007 it names the origin of the position.
- **I6. Text of values in reports.** `list [1, 2, ... 9 more]` with the limits of arrays. A text is quoted with escapes and stops after 60 characters: `"abc" ... 40 more bytes`. `source_text` must skip text and character literals when it removes `//` comments.

## C output

- **S1. Layout.** `List<T>` is `struct { T *a; int64_t len; int64_t cap; }`, `Text` is the same with `uint8_t`. A `read` list or text, a part, a `[T]` and a name that looks at one are `struct { T *a; int64_t len; }` passed by value. Other owned `read` arguments follow the rule for sizes of today. `edit` is `T *restrict`, which O8 makes correct. `take` and results are passed by value. `cap == 0` means that nothing must be freed: a text literal in the program file, or an empty value. An empty value points to the static `vet_empty`, never to NULL, because C forbids calculations with NULL.
- **S2. Freeing.** `own.rs` writes it into the tree: `TStmtKind::Free(Vec<OwnPath>)` at the end of a block and before `break` and `continue`, and a field `frees` on `return`, `fail`, `Try`, `Assign`, the cases of a `match` value, and the right side of `&&` and `||`. A missing `else` becomes a block with one `Free`. The value of a `return` is made before its `frees`.
- **S3. Made values.** The emitter keeps a stack of the owned temporaries that are alive in the current statement. A position that gives removes its value from the stack. `?` and the end of the statement free what is on it. An owned struct, list or variant is built from finished temporaries, not in place, so an error halfway leaves nothing half built.
- **S4. Growth.** 0, then 4 or what is needed, then double. `vet_grow` takes the pointer and gives the new one back by value, so the address of a local list never leaves the function and Clang can keep `len` in a register. A size over `PTRDIFF_MAX` and a failed `realloc` are R008 with the place of the operation. macOS and Linux can promise memory that they do not have; then the system ends the program without a report.
- **S5. Bugs.** A bug stops the program with `_exit(101)` as today. Nothing is freed then, and the system takes the memory back.
- **S6. Proof of no leaks.** All memory goes through `vet_alloc`, `vet_grow` and `vet_free`. With `-DVET_COUNT` they count live blocks, and `vet_thread` checks the count after `vet_main`: if it is not 0, it writes "vet: N blocks were not freed" to stderr and exits with 102. All native tests build with it. Apple Clang has no leak sanitizer, and `leaks` finds blocks by guessing, so the counter is the better proof. `VET_CFLAGS="-fsanitize=undefined,address -fno-sanitize-recover=all"` finds double frees, use after free and undefined behaviour, and each task from 2 on runs `cargo test --test native` with it.
- **S7. Code for each type.** The emitter writes `freeN`, `copyN`, `pushN` and so on as it writes `eqN` now, only for types that the program uses. `vet_rt.h` holds everything that does not depend on the element type.

## Files

| File | Job |
| --- | --- |
| `src/own.rs` (new) | O1 to O8: reports C016, C017, C018 and the take part of C021, and writes the frees |
| `src/infer.rs` (new) | Matches a type with type parameters against a real type, and makes copies of types |
| `src/builtins.rs` (new) | Names, signatures and checks of the built-in functions, moved out of `types.rs` |
| `src/emit_own.rs` (new) | C functions for each type: free, copy, grow, push, insert, remove. `emit_c.rs` has 1,287 lines already |
| `tests/ownership.rs` (new) | Compile errors of ownership, and random programs |
| `tests/lists.rs` (new) | Text, lists and generics in both engines |
| `programs/ok/`, `programs/bugs/`, `programs/fixed/`, `bench/` | New programs |

All other changes are in existing files. `own.rs` runs after `rules.rs`, for each function without a `Hole`, so one run still reports as much as possible.

---

### Task 1: Grammar, layout and names

**Rules:** G1 to G4. **Files:** Modify `src/lexer.rs`, `src/ast.rs`, `src/parser.rs`, `src/format.rs`, `src/types.rs`, the programs in G2. Test: `tests/lexer.rs`, `tests/parser.rs`, `tests/format.rs`, `tests/compile_errors.rs`.

**Interfaces, produces:**
- `TokenKind::Char(u32)`, `TokenKind::List`
- `enum Mode { None, Read, Edit, Take }` and `Param { mode: Mode, name, ty, span }`
- `TypeKind::Named { name: String, args: Vec<TypeId> }`, `TypeKind::Run(TypeId)` for `[T]`
- `type_params: Vec<Ident>` in `FnDecl`, `StructDecl` and `EnumDecl`; `Clause::Where { bounds: Vec<(Ident, Ident)>, span }`
- `ExprKind::{Char(u32), Take(ExprId), Edit(ExprId), Part { base, from, to }, List { elem: Option<TypeId>, items: Vec<ExprId> }, ListRepeat { elem: Option<TypeId>, value, count }, TypedName { name: Ident, args: Vec<TypeId> }}`. `TypedName` stands only as the base of a `Field`. `StructLit` gets `args: Vec<TypeId>`.
- `StmtKind::ForEach { var: Ident, items: ExprId, body: Block }`, `PatternKind::{Char(u32), Text(String)}`

- [ ] **Step 1:** Run `cargo test --test planted -- --nocapture` and note the count. Rename the names in G2. Run it again: a new function name changes the generated inputs, so write both counts into the commit message. It must stay at 16 or more.
- [ ] **Step 2:** Write failing tests. Lexer: `char_literals` (`'a'`, `'\n'`, `'\''`, `'é'` give 97, 10, 39, 233), `bad_char_literals_are_c001` (`''`, `'ab'`, `'a`), `carriage_return_escape`. Parser, with `dump`: `modes_are_not_keywords` (`fn read(take: Int)`, `take(x)`, `f(edit x, take y, copy(z))`), `list_forms` (`list []`, `list<Int> []`, `list [1, 2]`, `list [0; n + 1]`), `nested_type_arguments` (`List<List<Int>>`), `typed_variant` (`Option<Int>.None`, and `a < b` stays a comparison), `parts` (`x[a..b + 1]`), `for_each`, `where_comes_first` (C014), `call_with_types_is_c001`, `open_part_is_c001`, `list_as_a_name_is_c001` (the fix says "`list` makes a list; choose another name").
- [ ] **Step 3:** Write failing formatter tests: `new_forms_are_canonical` (one function for each form in G4 formats to itself), `long_list_breaks`. Extend `random_expr` with all new expressions, so `random_expressions_keep_their_meaning` covers them.
- [ ] **Step 4:** Write `new_forms_are_refused`: `vet check` of each new form gives one C001 "this version of Vet has no .. yet" from `types.rs`, and no panic. Put this into one function `not_yet(&mut self, what: &str, at: Span)`. Later tasks remove its calls, and Task 7 removes the function.
- [ ] **Step 5:** Run the tests. Expected: they fail. Implement. Run `cargo test`. Expected: pass. Commit.

### Task 2: Text, `read`, `take` and `copy`

**Rules:** O1 to O6 without `edit`, S1 to S7, I1 to I6 for text. **Files:** Create `src/own.rs`, `src/builtins.rs`, `src/emit_own.rs`, `tests/ownership.rs`, `tests/lists.rs`, `programs/ok/text.vet` with `.out`. Modify all stages after the parser and `runtime/vet_rt.h`.

**Interfaces, produces:**
- `enum Hold { Own, Look, Edit, EditRun }` and `Local { name, span, ty, is_var, hold }`. `Look` is a `read` parameter or a name from O6 and O7.
- `struct OwnPath { local: LocalId, fields: Vec<u32> }`, `TStmtKind::Free(Vec<OwnPath>)`, and the `frees` of S2
- `Program::owned: Vec<bool>` by `TyId`, and `fn is_owned(&self, ty: TyId) -> bool`
- `TExprKind::Take(ExprId)`, `Builtin::{Copy, ToText}`. `TExprKind::Text` is now a normal value of type `TEXT`.
- `pub fn check_owned(p: &mut Program) -> Vec<Report>` in `own.rs`
- `fn free_value(&mut self, ty: TyId, place: &str)` and `fn copy_value(&mut self, ty: TyId, place: &str) -> String` in `emit_own.rs`, as methods of `Emitter`
- In C: `vet_text`, `vet_str` (its `text` becomes `const uint8_t *`), `vet_alloc`, `vet_free`, `vet_empty`

This task accepts `Text` in every position of O2: parameters, results, fields, payloads, arrays, errors.

- [ ] **Step 1:** Raise the word limit in `tests/reference.rs` to 3,300.
- [ ] **Step 2:** Write one failing test in `tests/ownership.rs` for each C016, C017 and C021 text that needs no `edit`, with the exact line and fix. Also: `each_giving_position_needs_a_word` (a table with all positions of O2), `taken_in_one_branch_is_gone_after_it`, `taken_in_the_right_side_of_and`, `take_in_a_loop_needs_a_new_value`, `take_then_break_is_fine` (`while true { use(take x); break; }`), `take_then_continue_is_c017`, `one_field_can_be_taken`, `a_whole_struct_needs_all_fields`, `return_needs_no_take`, `match_on_a_place_looks`, `match_on_a_taken_value_owns`, `plain_values_need_no_word`.
- [ ] **Step 3:** Write failing tests in `tests/lists.rs` that run in both engines with `VET_COUNT`: `text_moves_and_copies`, `text_in_structs_enums_arrays_and_errors`, `text_is_freed_on_every_way_out` (one function with `return`, `fail`, `?`, `break`, `continue` and the end, called for each way), `half_built_struct_is_freed` (`Pair { a: make(), b: fails()? }`), `temporaries_in_conditions`, `unused_results_are_freed`, `text_equality`. Move `assert_same` and its helpers from `tests/native.rs` to `tests/common/mod.rs` for this.
- [ ] **Step 4:** Write the test of the counter itself: a C program with one `vet_alloc` and no `vet_free` exits with 102.
- [ ] **Step 5:** Run them. Expected: fail.
- [ ] **Step 6:** Implement `own.rs`. It walks the statements with a list of gone paths. A branch gives one list for each way, and the join is their union. A loop needs one walk: compare the list at each way back with the list at the start, and write the frees of `break` after the walk, when the join is known. Whole fields that are still there become separate paths in a `Free`.
- [ ] **Step 7:** Implement values, interpreter and C output. Give `inputs.rs` a simple generator so that `vet check` runs: 0 to 8 characters from `a`, `b`, space and `é`. The zero is `""`. Shrinking tries `""` and then removes the last character. In a token, a text is 00 if empty, else a varint with the number of bytes and then the bytes. `decode` refuses more than 10,000 bytes and bad UTF-8. `literal` and `draw` in `tests/native.rs` learn `Text`.
- [ ] **Step 8:** Run `cargo test`, and the native tests with the sanitizers. Expected: pass. Commit.

### Task 3: `edit`, overlap and `old`

**Rules:** O3 and O4 for `edit`, O5, O8 (1 to 3), O10 to O12, I2. **Files:** Modify `src/types.rs`, `src/own.rs`, `src/interp.rs`, `src/emit_c.rs`, `src/builtins.rs`, `src/verify.rs`. Test: `tests/ownership.rs`, `tests/lists.rs`, `tests/native.rs`. Create `programs/ok/edit.vet`.

**Interfaces, consumes:** `Hold`, `OwnPath`, `check_owned` from Task 2. **Produces:**
- `TExprKind::Edit(Place)`, only as an argument, and `Builtin::{Append, Push}` for text
- `TExprKind::Old(LocalId)` and `Func::olds: Vec<Old>` with `Old { expr: ExprId, local: LocalId, ensures: u32 }`. The name of the local is its source text, so a report shows `old(len(items)) = 3`.
- `fn overlaps(a: &Place, b: &Place) -> bool` in `own.rs`. Fields and indexes are steps of `Place`.

- [ ] **Step 1:** Write failing tests. Compile errors: each C018 text of rules 1 to 3, `edit_needs_a_var` (C009), `edit_is_repeated_in_the_call` (C021), `different_fields_do_not_overlap`, `elements_overlap_and_their_fields_do_not`, `plain_arguments_do_not_overlap` (`f(edit xs, xs[0], len(xs))`), `edit_parameter_is_complete_at_each_way_out`, `contract_cannot_edit` (C012), `old_outside_ensures` (C002), `old_of_an_owned_path_needs_copy` (C016).
- [ ] **Step 2:** Write failing tests for both engines: `edit_changes_a_plain_array_in_place`, `edit_of_a_field_and_an_element`, `edit_is_kept_after_an_error` (the function changes the text, fails, and the `catch` prints the change), `new_value_from_the_old_one` (`x = f(x)`, `x = f(edit x)`, `s.a = g(edit s)`), `operands_are_read_from_left_to_right` (`n + bump(edit n)`, `f(n, bump(edit n))`, `f(board, change(edit board))` with an array of 100 numbers), `bump_twice_in_one_expression`, `take_and_restore_through_edit` (`let before = take s.out; s.out = "";`), `old_values_in_ensures`, `example_with_edit`, `append_to_a_literal`, `push_refuses_a_number_without_a_character` (R010 at 55296, 1114112 and -1).
- [ ] **Step 3:** `compare_calls` in `tests/native.rs` puts each `edit` argument into a `var` and prints it after the call, also after a `catch`. The interpreter side gets the same program, so nothing else changes.
- [ ] **Step 4:** Run them. Expected: fail. Implement. An `edit` parameter can change in the body, so `from_params` in `verify.rs` must answer false for it, and no `fix` may suggest a `requires` from its changed value.
- [ ] **Step 5:** Write `edit_does_not_copy`: a loop calls a user function that does `append(edit s.out, "x")`, with a limit of 10 million steps. 40,000 rounds take less than 3 times as long in the interpreter as 20,000, and exactly 2 times the steps, plus or minus 100. The time is compared only in `cargo test --release`, the steps always.
- [ ] **Step 6:** Run `cargo test`, and the native tests with the sanitizers. Expected: pass. Commit.

### Task 4: Parts of a text, characters and `match` on text

**Rules:** O7 for text, O8 (4), O9 for text, R003 and R007. **Files:** Modify the stages after the parser, `runtime/vet_rt.h`. Create `programs/ok/characters.vet`. Test: `tests/lists.rs`, `tests/ownership.rs`.

**Interfaces, produces:** `TExprKind::Part { base, from, to }`, `StepKind::Part(ExprId, ExprId)` as the last step of a `Place`, `TStmtKind::ForEach { local, items, body }`, `TPatternKind::Text(String)`, `Builtin::ByteAt`, ordering of `Text`. In C: `vet_part(vet_str, from, to, site)` and `vet_next_char(vet_str, int64_t *at)`.

The order of a part: `from`, then `to`, then the range check (R003), then both cuts (R007). A cut at `len` is fine.

- [ ] **Step 1:** Write failing tests for both engines: `parts_are_not_copied`, `empty_part_at_the_end`, `part_out_of_range_is_r003` (from below 0, to over the length, from over to), `cut_inside_a_character_is_r007` (each inner position of `é`, `€` and `😀`), `for_gives_character_numbers` (the same three), `byte_at_limits`, `text_order` (`"a" < "ab"`, `"" < "a"`, `"z" < "é"`), `match_on_a_part_of_a_text`, `every_text_function_with_an_empty_text`, `values_of_a_text_in_a_report` (escapes, 61 characters, a character of 4 bytes at the limit), `source_text_keeps_slashes_in_a_literal`.
- [ ] **Step 2:** Write failing compile error tests: `a_part_is_not_stored` (C016), `text_cannot_change_in_its_own_loop` (C018), `text_has_no_index` (C003 with `byte_at`), `text_match_needs_a_default` (C004), `text_part_cannot_be_edited` (C021).
- [ ] **Step 3:** Run them. Expected: fail. Implement. A `match` on text is a chain of comparisons of length and bytes in C. In the interpreter, a loop over a text keeps its byte position in the task, so a round costs 1 step.
- [ ] **Step 4:** Run `cargo test`, and the native tests with the sanitizers. Expected: pass. Commit.

### Task 5: Generics and `Option`

**Rules:** T1 to T8, O1 for `T`. **Files:** Create `src/infer.rs`, `programs/ok/generics.vet`. Modify `src/typed.rs`, `src/types.rs`, `src/own.rs`, `src/inputs.rs`, `src/verify.rs`, `src/emit_c.rs`. Test: `tests/lists.rs`, `tests/compile_errors.rs`, `tests/check.rs`.

**Interfaces, produces:**
- `Ty::Param(u32)`, only in round 1; `Program::declared: u32`; `Func::type_args: Vec<TyId>`
- `StructDef` and `EnumDef` hold one entry for each copy of a generic type, with the name `Pair<Int, Bool>`
- `fn matches(p: &Program, wanted: TyId, found: TyId, known: &mut Vec<Option<TyId>>) -> bool` in `infer.rs`
- `fn expr(&mut self, id, want: Option<TyId>)`: the wanted type of T2 goes through the whole checker
- `Option` as an enum that exists in each program. It gets no `TyId` until a program uses it, so the numbers of old programs stay.

- [ ] **Step 1:** Write failing tests for both engines: `pair_of_two_types`, `swap_values` (`fn exchange<T>(edit a: T, edit b: T)`), `generic_function_with_int_text_and_struct`, `generic_calls_generic`, `option_in_a_struct_and_as_a_result`, `equal_and_order_with_text`, `names_with_many_copies_are_safe_in_c`.
- [ ] **Step 2:** Write failing compile error tests: each C019 and C020 text, `none_gets_its_type_from_its_position` (result, field, argument, assigned `var`, right side of `==`), `t_is_owned_in_the_body` (`let a = x;` is C016 also when all calls use `Int`), `one_type_for_one_name` (C003), `unused_type_parameter`, `main_has_no_type_parameters` (C015), `endless_types_are_c013` (`fn f<T>(take x: T) { f(Pair { a: take x, b: 1 }); }` and one with two calls), `type_that_contains_itself_through_option` (C013). A generic function that is never called still gets its reports.
- [ ] **Step 3:** Write failing tests in `tests/check.rs`: `a_bug_in_a_generic_function_is_reported_once` (called with three types, one report, the plain name), `replay_of_a_generic_function`, `same_output_as_before` (the output of `vet check` for all programs in `programs/bugs`, saved before this task, is unchanged).
- [ ] **Step 4:** Run them. Expected: fail. Implement in this order: types with arguments, wanted types, round 1, round 2 with the work list.
- [ ] **Step 5:** Measure `vet check --examples-only` for a generated program with 1,000 plain functions before and after: at most 5 percent slower. Run `cargo test` and the native tests with the sanitizers. Expected: pass. Commit.

### Task 6: Lists

**Rules:** the list rows of the built-in table, O1, O13, R003, R008, R009, C019 for lists. **Files:** Modify the stages after the parser, `src/emit_own.rs`, `runtime/vet_rt.h`. Create `programs/ok/lists.vet`. Test: `tests/lists.rs`, `tests/ownership.rs`.

**Interfaces, consumes:** `Option` and wanted types from Task 5, `free_value` and `copy_value` from Task 2. **Produces:** `Ty::List { elem: TyId }`, `TExprKind::{List(Vec<ExprId>), ListRepeat { value, count }}`, `Builtin::{Pop, Insert, Remove, Swap}`, `Value::List(Items, Origin)`. An index step works on arrays and lists. In C: `L5` for the list and `V5` for the view of element type 5, `vet_grow`.

- [ ] **Step 1:** Write failing tests for both engines: `list_built_ins` (a table: each function on an empty list, one element and five, with the result), `list_index_and_assignment`, `bad_list_index` (R003 for read, assignment, `insert`, `remove`, `swap`, with the values), `list_of_text_is_freed` (assignment to an element, `remove`, `pop` that nobody uses, list in a list), `list_equality`, `list_repeat` (n = 0, 1, 1000; -1 is R009), `list_too_large_is_r008` (native only, `list [0; 4000000000000000000]`), `list_origin` (an empty list and a literal index: `created` names the `remove` that made it empty), `lists_grow_from_each_size` (push 0 to 70 elements of 1, 8 and 24 bytes).
- [ ] **Step 2:** Write failing compile error tests: `empty_list_needs_a_type` (C019, and fine as an argument, field and result), `owned_element_is_not_copied` (C016), `struct_contains_itself_through_a_list` (C013), `repeat_of_an_owned_value` (C003), `list_index_changed_by_its_value` (C018, `xs[0] = remove(edit xs, 0)`).
- [ ] **Step 3:** Write `lists_are_not_quadratic` for the interpreter, release only: 20,000 rounds with `push`, an index, a call with `read items`, a call with `edit items`, and a `match` on an element with a text. With 40,000 rounds the time is less than 3 times as long.
- [ ] **Step 4:** Run them. Expected: fail. Implement. `indexed` and `is_constant` in `verify.rs` know only arrays: the length of a list is `len(xs)` in a `fix`, and it is not constant. Give `inputs.rs` a simple generator: 0 to 4 elements, the zero is empty, shrinking drops the last element. In a token, a list is a varint with its length and then its elements; `decode` refuses more than 10,000 elements in one token.
- [ ] **Step 5:** Run `cargo test`, and the native tests with the sanitizers. Expected: pass. Commit.

### Task 7: Parts of lists and arrays, `[T]`, and loops over elements

**Rules:** O7, O8 (4), O9. **Files:** Modify the stages after the parser. Create `programs/ok/parts.vet` (sort in place with `[T]`, sum of a part, a loop over a list of texts). Test: `tests/lists.rs`, `tests/ownership.rs`.

**Interfaces, consumes:** `TExprKind::Part`, `StepKind::Part` and `ForEach` from Task 4, `V5` from Task 6. **Produces:** `Hold::EditRun` for `edit items: [T]`. After this task `not_yet` is gone.

- [ ] **Step 1:** Write failing tests for both engines: `part_of_a_list_and_an_array`, `edit_a_part` (quicksort with `sort(edit items[0..p]); sort(edit items[p + 1..len(items)]);`), `edit_a_part_after_an_error`, `part_of_a_part` (a `read` or `[T]` parameter is cut again), `empty_parts`, `part_of_a_list_out_of_range` (R003), `for_over_list_array_part_and_made_list`, `leaving_a_loop_over_a_made_list_frees_it` (`break`, `return`, `?`), `loop_over_elements_that_are_lists`.
- [ ] **Step 2:** Write failing compile error tests: `list_cannot_change_in_its_own_loop` (C018: `push`, assignment to an element, `take`, `edit` of a field), `an_other_field_can_change_in_the_loop`, `match_with_an_owned_name_keeps_its_value`, `match_with_plain_names_does_not`, `fixed_length` (C021 for `push`, `pop`, `insert`, `remove`, an assignment to the whole parameter, and `edit items` for a `List<T>` parameter), `run_only_for_edit` (C001), `two_parts_overlap` (C018).
- [ ] **Step 3:** Run them. Expected: fail. Implement. A loop over elements keeps the view of the list, so native code has no index check in it.
- [ ] **Step 4:** Remove `not_yet` and its test. Run `cargo test`, and the native tests with the sanitizers. Expected: pass. Commit.

### Task 8: Random ownership programs and the first real program

**Files:** Modify `tests/ownership.rs`. Create `programs/ok/lexer.vet` with `.out`. Fix what they find, in any stage.

- [ ] **Step 1:** Write `random_programs_agree_and_free_everything`. The generator writes a program with 4 functions and `main`. The variables are texts, lists of texts, a struct with two owned fields, an `Option<Text>` and numbers. The statements are `let`, assignment, `take`, `copy`, calls with each mode, `push`, `pop`, `if`, `match`, `for`, `while` with a counter, `break`, `continue`, `return`, `fail`, `?` and `catch`. It does not follow the ownership rules. It prints all variables that are still there before each `return`.
- [ ] **Step 2:** For each program: the checker never panics. If it accepts the program, both engines give the same output and exit code, no block is left, and the sanitizer is silent. Put 50 programs into one C file, as `compare_calls` does. Run 2,000 accepted programs in `cargo test` and 100,000 once by hand. At least 20 percent of the programs must be accepted, else change the generator.
- [ ] **Step 3:** Write `wrong_programs_are_refused_for_a_reason`: take an accepted random program, remove one `take`, `copy` or `edit`, and the checker reports C009, C016, C017, C018 or C021.
- [ ] **Step 4:** Copy the program in the appendix to `programs/ok/lexer.vet`. It must pass `vet check` without errors, and `vet run` must print the lines that the appendix shows. If the program needs a change, write the reason into the commit message.
- [ ] **Step 5:** Run `cargo test`, and the native tests with the sanitizers. Expected: pass. Commit.

### Task 9: Planted bugs, inputs, shrinking and fixes

**Files:** Create 12 programs in `programs/bugs/` and 12 in `programs/fixed/`. Modify `src/inputs.rs`, `src/verify.rs`, `tests/planted.rs`, `tests/check.rs`.

- [ ] **Step 1:** Write the 12 pairs and commit them before any change to `src/`. The first commit message says how many are found without tuning. Each pair is a small realistic program of 20 to 50 lines:

| File | Bug | Code |
| --- | --- | --- |
| `21_last_order` | reads `orders[len(orders) - 1]` of an empty list | R003 |
| `22_remove_sold` | `for i in 0..len(items)` with `remove` inside | R003 |
| `23_merge` | merges two sorted lists and forgets the rest of the second | R013 |
| `24_insert_sorted` | puts a value that is larger than all others at the wrong place | R013 |
| `25_mean` | divides by the length of an empty list | R002 |
| `26_first_word` | looks for a space and runs over the end of the text | R003 |
| `27_initial` | cuts the first byte from a name such as "Émile" | R007 |
| `28_trim` | removes spaces at the end of a text that has only spaces | R003 |
| `29_unique` | removes only equal neighbours of a list that is not sorted | R013 |
| `30_undo` | calls `top`, which needs a filled list, on an empty one | R012 |
| `31_fields` | counts the commas of a line and forgets the last field | R013 |
| `32_move_song` | `insert` at the old place after a `remove` made the list shorter | R003 |

- [ ] **Step 2:** `tests/planted.rs`: 32 rows, at least 16 of the first 20 and at least 10 of the new 12. All 32 fixed versions are clean.
- [ ] **Step 3:** Write failing tests in `tests/check.rs`: `finds_the_empty_list`, `finds_an_index_equal_to_the_length`, `uses_text_literals` (a bug at `name == "admin"`), `finds_text_that_is_not_ascii`, `shrinks_a_list_to_the_needed_elements` (a bug for each list that holds a 7 reports `list [7]`), `shrinks_a_list_and_its_index_together`, `shrinks_a_text` (a bug for each text with two spaces reports `"  "`), `token_round_trip` with all new types, `token_with_a_huge_length_is_refused`, `fix_for_a_list_index` (`requires i >= 0 && i < len(items)`), `created_inside_a_list`.
- [ ] **Step 4:** Implement these inputs. They are drawn only for functions with a list or text parameter, so all other functions keep their inputs.
  - Length of a list: 0 and 1 in one of 8 rounds each, 2 to 5 in half of them, up to 12 in the others, and once in 16 rounds the length from a literal of the function, or 1 more, up to 100. `Tiny` has at most 3.
  - Elements: all equal in one of 8 rounds, sorted in two of 8, as arrays today. In a related input, elements repeat each other.
  - Text: a third is a text literal of the function or program, whole, without its first or last character, doubled, or joined with another. The others have 0 to 12 characters from: characters of the literals, letters, digits, space, line end, and punctuation. One text in 8 has characters of 2, 3 and 4 bytes. All equal and only spaces have their own rounds.
  - Numbers: lists and texts are drawn before the numbers. Then an `Int` parameter is in one of 3 rounds a number from 0 to the length of one of them, both included, and in one of 8 rounds -1.
- [ ] **Step 5:** Implement shrinking for lists and texts: the empty value, then without one half, a quarter, down to one element. If that loses the bug, the same try again with each `Int` argument behind the cut reduced by the number of removed elements. Then smaller elements. Each character tries `a`. The limit of 500 tries stays.
- [ ] **Step 6:** `matters` in `verify.rs` treats the length as one more part of a value: for a list and a text, also try the empty one and the one without its last element. A `fix` for R002, R003, R007, R009 and R010 follows the texts above and rulings P25 and P27.
- [ ] **Step 7:** If a planted bug is missed, improve the generator, not the program. Run `cargo test`. Expected: pass. Commit with both counts in the message.

### Task 10: Speed

**Files:** Create `bench/{words,sort,lexer}.vet` and the same in Rust. Modify `bench/sieve.vet`, `bench/run.py`, `bench/RESULTS.md`, `src/emit_c.rs`.

First numbers for the sieve, measured for this plan with changed C code (user time, Rust 0.18 s): today 0.25 s. Without the index check in the loop that counts: 0.22 s. Also without the overflow check of `count`: 0.13 s. Four copies of the loop that marks: no change. So a part alone gives about 1.2 and not 1.10. The overflow check must leave the loop too (question 3).

- [ ] **Step 1:** Write the pairs with the same algorithm and output. `words`: makes a text of 4 MB from 5,000 words with a simple random formula, counts each word in a sorted list with binary search, and prints the 20 most frequent. `sort`: quicksort of 2,000,000 numbers in place, with parts. `lexer`: the lexer of the appendix over 8 MB of repeated source, and the sum of all kinds and lengths. Rust uses `Vec`, `String`, `&str` and `&mut [i64]`, with `overflow-checks=on`, and no `sort` or `HashMap` of its library.
- [ ] **Step 2:** `run.py` gets a target for each program: 1.10 for the four old ones, 1.25 for the new ones. Measure and save the first numbers in `RESULTS.md`.
- [ ] **Step 3:** The loop of `sieve.vet` that counts becomes `for is_prime in prime[0..limit] { if is_prime { count = count + 1; } }`, which is what the Rust version does with its slice. Write down that the program changed.
- [ ] **Step 4:** Implement in `emit_c.rs`: a `for` over elements without a loop or call in its body, where an `Int` variable changes only through `v = v + LITERAL;` with a literal from 1 to 1,000. Before the loop, one check that `v + len * sum of these literals` fits in an `Int`. If yes, a copy of the loop without overflow checks on these additions runs, else the normal loop. The report of an overflow does not change, because the normal loop makes it. Test `counting_near_the_limit`: with `count` starting at the highest `Int` minus 2, both engines report the same R001 at the third element.
- [ ] **Step 5:** Read the assembly of the hot loops of `sort` and `lexer`. An index check in `for i in 0..len(items)` must be gone when `items` is a `read` parameter. If a program is over its target, find the reason and correct the C output. If it stays over, write the reason and the number into `RESULTS.md` and tell the controller.
- [ ] **Step 6:** Run `python3 bench/run.py`. Expected: sieve at most 1.10, the new three at most 1.25, no old program slower by more than 3 percent. Run `cargo test` and the sanitizers. Commit.

### Task 11: The reference

**Files:** Modify `docs/reference.md`, `README.md`, `tests/reference.rs`, `docs/design.md` (one line with the state). 

- [ ] **Step 1:** Rewrite for an agent that has never seen Vet, with at most 3,300 words. New: a section "Owned values" of about 350 words with the table of O2 in short form, `edit`, overlap and parts; "Lists and text" with the table of built-in functions, about 250 words; "Generics" of about 120 words; `old`; the new code rows.
- [ ] **Step 2:** Make room. The first sample loses its `sorted` function and uses a list for the orders. The sample `take_two` becomes two lines of text. The notes on missing references, on copying an array to change it, and on `print` as the only place for a text go away. The lines about `Int` literals and `Float` text join the type table. "Limits" loses its first line.
- [ ] **Step 3:** Add one `wrong C016`, one `wrong C018` and one `wrong R007` block. Say clearly what differs from Rust: no `&`, no returned reference, `read` has no word in the call, `take` has one, two elements always overlap, `'a'` is an `Int`, `byte_at` and `for` give different numbers outside ASCII, `return x` needs no word, there is no `unwrap`.
- [ ] **Step 4:** Add a second complete sample of at most 45 lines: a word counter with a struct in a list, `Option`, a part and `old`. Run `cargo test --test reference`. Expected: pass, with all samples checked by the real compiler.
- [ ] **Step 5:** Change "fewer than 2,500 words" in the README. Commit.

---

## Questions for the controller

The plan is written as if each recommendation is accepted.

1. **`edit` and a part.** The spec lets a part go to an `edit` parameter. But a function with `edit prices: List<Int>` can call `push`, and a part cannot grow. The signature must tell the caller, so I recommend a parameter type for "elements can change, length cannot": `edit items: [Int]`. `read` keeps `List<Int>` and accepts parts. A part of a text can never be edited. The other way is a bug at runtime when a part grows.
2. **`return x;` without `take`.** The spec asks for `take` or `copy` everywhere else. At a `return` of a local variable, nothing can use it later, and in the paper test most functions with a list end with this line. I recommend `return out;`. If you refuse, one condition in `own.rs` changes.
3. **Sieve within 10 percent.** Checking a part once is not enough: it gives about 1.2. I recommend the check of the counter before the loop (Task 10, step 4), which gave about 0.75 in a trial. It only helps loops that count over elements.
4. **New reserved names.** `list` and ten built-in names cannot be names of the user any more. Four programs, the reference and one planted pair change. I recommend this, because a function that hides `push` would give one word two meanings.
5. **Size of the reference.** It has 2,498 words now. Ownership, 10 functions, generics and 10 codes do not fit, also after the cuts in Task 11. I recommend a limit of 3,300 words. An agent then reads about 1,100 tokens more, and one avoided attempt saves more than that.
6. **Generic functions are checked with `Int` only.** I recommend this, because a body can only move, copy and compare a `T`. It misses bugs that need a type with few values. The bugs of calls with other types are still found in their callers.
7. **Additions to the approved list.** `match` on a text, `list [value; n]`, `for` over an array, `push(edit text, c)`, `old(..)`, and `take` of one field. `for` over a part of an array is for the sieve, and `list [value; n]` is for a table whose size is known only when the program runs. The others came from the paper test or from contracts on `edit`. Each is small. I recommend that you approve them.
8. **Numbers in the port (part 4).** The Rust lexer keeps the value of a number in its token, up to 9223372036854775808 and as a `Float`. A Vet `Int` cannot hold the first, and nothing reads a `Float` from a text. I recommend that a token of the port has only its kind and position, and that Rust reads the value from the source. Then this part needs no new function.

## Appendix: the paper test

The core of `src/lexer.rs` and a word counter, in the language of this plan. `programs/ok/lexer.vet` is this program. No compiler has run it yet, so Task 8 is its first real test. It has 203 lines and not the planned 150, because blocks and signatures take many lines in the canonical layout.

```vet
// Splits source text into tokens, and counts the words of a text.
enum Kind {
  Name,
  Keyword,
  Number,
  Quote,
  Symbol,
}

struct Token {
  kind: Kind,
  start: Int,
  end: Int,
}

struct Lexed {
  tokens: List<Token>,
  comments: List<Token>,
  problem: Text,
}

error LexError {
  NotClosed { start: Int },
  BadCharacter { start: Int },
}

struct Count {
  word: Text,
  times: Int,
}

fn is_digit(byte: Int) -> Bool {
  return byte >= '0' && byte <= '9';
}

fn is_word(byte: Int) -> Bool {
  return byte >= 'a' && byte <= 'z' || byte >= 'A' && byte <= 'Z' || byte == '_' || is_digit(byte);
}

fn byte_or_zero(read source: Text, at: Int) -> Int
  requires at >= 0
{
  if at >= len(source) {
    return 0;
  }
  return byte_at(source, at);
}

fn word_end(read source: Text, start: Int) -> Int
  requires start >= 0 && start <= len(source)
  ensures result >= start && result <= len(source)
{
  var i = start;
  while i < len(source) && is_word(byte_at(source, i)) {
    i = i + 1;
  }
  return i;
}

fn quote_end(read source: Text, start: Int) -> Int
  errors LexError
  requires start >= 0 && start < len(source)
  ensures result > start && result <= len(source)
{
  var i = start + 1;
  while i < len(source) && byte_at(source, i) != '\n' {
    match byte_at(source, i) {
      '"' => {
        return i + 1;
      }
      '\\' => {
        i = i + 2;
      }
      _ => {
        i = i + 1;
      }
    }
  }
  fail LexError.NotClosed { start: start };
}

fn symbol_size(first: Int, second: Int) -> Int {
  let is_double = match first {
    '-' => second == '>',
    '=' => second == '>' || second == '=',
    '.' => second == '.',
    _ => false,
  };
  if is_double {
    return 2;
  }
  return match first >= '!' && first <= '~' {
    true => 1,
    false => 0,
  };
}

fn next_token(read source: Text, start: Int) -> Token
  errors LexError
  requires start >= 0 && start < len(source)
  ensures result.end > start && result.end <= len(source)
{
  let byte = byte_at(source, start);
  if is_digit(byte) {
    return Token { kind: Kind.Number, start: start, end: word_end(source, start) };
  } else if is_word(byte) {
    let end = word_end(source, start);
    let kind = match source[start..end] {
      "fn" => Kind.Keyword,
      "let" => Kind.Keyword,
      _ => Kind.Name,
    };
    return Token { kind: kind, start: start, end: end };
  } else if byte == '"' {
    return Token { kind: Kind.Quote, start: start, end: quote_end(source, start)? };
  }
  let size = symbol_size(byte, byte_or_zero(source, start + 1));
  if size == 0 {
    fail LexError.BadCharacter { start: start };
  }
  return Token { kind: Kind.Symbol, start: start, end: start + size };
}

fn lex_into(edit out: Lexed, read source: Text)
  errors LexError
{
  var i = 0;
  while i < len(source) {
    let byte = byte_at(source, i);
    if byte == ' ' || byte == '\n' {
      i = i + 1;
    } else if byte == '/' && byte_or_zero(source, i + 1) == '/' {
      let start = i;
      while i < len(source) && byte_at(source, i) != '\n' {
        i = i + 1;
      }
      push(edit out.comments, Token { kind: Kind.Quote, start: start, end: i });
    } else {
      let token = next_token(source, i)?;
      push(edit out.tokens, token);
      i = token.end;
    }
  }
}

fn note(edit out: Lexed, read what: Text, at: Int) {
  out.problem = copy(what);
  append(edit out.problem, " at byte ");
  append(edit out.problem, to_text(at));
}

pub fn lex(read source: Text) -> Lexed {
  var out = Lexed { tokens: list [], comments: list [], problem: "" };
  lex_into(edit out, source) catch {
    LexError.NotClosed { start } => note(edit out, "text is not closed", start),
    LexError.BadCharacter { start } => note(edit out, "unexpected character", start),
  };
  return out;
}

fn find(read counts: List<Count>, read word: Text) -> Option<Int> {
  for i in 0..len(counts) {
    if counts[i].word == word {
      return Option.Some { value: i };
    }
  }
  return Option.None;
}

fn add(edit counts: List<Count>, read word: Text)
  ensures len(counts) >= old(len(counts))
{
  match find(counts, word) {
    Option.Some { value } => {
      counts[value].times = counts[value].times + 1;
    }
    Option.None => {
      push(edit counts, Count { word: copy(word), times: 1 });
    }
  }
}

pub fn main()
  effects Console
{
  let source = "let a = f(a, 12); // twelve\nlet b = \"open;";
  let lexed = lex(source);
  print(len(lexed.tokens));
  print(len(lexed.comments));
  print(lexed.problem);
  var counts = list<Count> [];
  for token in lexed.tokens {
    if token.kind == Kind.Name {
      add(edit counts, source[token.start..token.end]);
    }
  }
  for item in counts {
    var line = copy(item.word);
    append(edit line, " ");
    append(edit line, to_text(item.times));
    print(line);
  }
}
```

It prints:

```output
13
1
text is not closed at byte 36
a 2
f 1
b 1
```

**What the test changed:**

- `match` on a text came in. Without it, the list of keywords is a chain of 29 `if` blocks.
- `return out;` needs no `take` (question 2).
- An `edit` argument keeps its changes after an error. The Rust lexer keeps the tokens before a mistake, and `lex` can do the same only with this rule.
- Plain arguments never overlap. Rust refuses some of these calls, and here they came up in the first lines.
- `list []` and `Option.None` take their type from a field, a result or a parameter. Only a `let` or `var` needs `list<Count> []`.
- `push(edit text, c)` came in for escapes such as `\n` in a text value, and the escape `\r` for the check of line ends.
- `take` of one field came in, because a struct such as `Lexed` could not give its two lists away without a copy.
- Tokens hold positions and no value (question 8).
- Still not nice: two steps to build a line of output, and a `match` for `if` as a value. Text formatting is not in this milestone.
