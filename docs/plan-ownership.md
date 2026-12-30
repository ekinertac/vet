# Ownership, Lists, Text and Generics (Milestone 2, Part 2) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Vet programs can hold and change text and lists of any type, without a garbage collector, a leak or undefined behaviour.

**Architecture:** The checker builds the typed tree as today. A new pass, `src/own.rs`, follows each owned value through the tree, reports wrong uses, and writes into the tree where memory is freed. The C output only follows these notes. The interpreter runs the same tree with shared values, so a borrow costs nothing there.

**Tech Stack:** Rust with the standard library only, Clang 17, C11.

**Spec:** [milestone-2.md](milestone-2.md), sections "Ownership", "Lists and text", "Generics" and "What `vet check` does with all this". Issues #5, #6 and #7. The base is [design.md](design.md).

An agent gets its own task and everything above "Stage A". The rules there have numbers such as O3, and each task names the ones that it implements.

**Two stages.** Stage A (tasks A1 to A10) holds what the port of the lexer and the formatter needs. `List` and `Option` are built-in generic types there. Stage B (tasks B1 to B9) holds the rest: planted bugs, tuned inputs, user-defined generics, `[T]`, `swap`, `list [x; n]`, `old`, speed and the reference. The port can start after A10. A rule or a part of a rule with the mark **(B)** belongs to stage B, and an agent of stage A does not build it.

**Additions.** On 2026-12-29 the user approved questions 1, 2 and 7, so `return x;`, `take` of one field, `push(edit text, c)` and `match` on a text are part of stage A.

## Global Constraints

- No outside crates and no macros of our own in the Rust code. Tree nodes live in `Vec`s and refer to each other by index.
- New code in `src/lexer.rs` and `src/format.rs` uses no closures, because these files are ported next. The closures that are there now stay until part 4.
- Every source file starts with a header comment: its job, what calls it, what it depends on. Correct the header when a task changes a fact in it.
- Commit messages explain why. No AI attribution in commits, code or docs.
- A code never changes its meaning. Exit codes stay: 0, 1, 2, and 101 for a bug in a native program.
- The same source and seed always give the same output. A program without the new types keeps its inputs, reports and `r1_` tokens, byte for byte.
- After each task, interpreter and native code agree on every program in `programs/`, `cargo test` passes, and a form that is not ready gets a report and never a panic.
- **No unsound state.** A task that makes a program possible also brings each rule that refuses its wrong forms. The column "Task" in "Test on paper" says which task tests which program.
- `tests/reference.rs` compares the code table of `docs/reference.md` with the codes in `src/`. So a task that adds a code also adds its row and corrects each sentence that became false. A task that adds a form also adds one or two sentences about it, because agents write Vet between the stages. A1 raises the word limit in this test to 3,300 (question 5). The input of programs (issue 53) raised it to 3,360, and that is the limit now.
- "With the sanitizers" means `cargo test --test native --test lists --test ownership` with the `VET_CFLAGS` of S6.
- Another branch changes `src/verify.rs` and `src/cli.rs` for parallel checks. Values must be `Send`, and no state is global.

**Stage A must not make stage B harder:**

- `own.rs` and the emitter ask only `Program::is_owned(ty)`, never for `Text` or `List` by name. Stage B adds a type parameter there.
- `Option<Int>` is an own entry in `Program::enums`, made by one function `copy_of(generic, args, at)` that also finds an existing copy. The types of the user go through the same function.
- The wanted type (T2) goes through the whole checker in A7, not only to `list []` and `Option.None`.
- Signatures of built-in functions live in one table in `builtins.rs`.

## Review Focus

- A call with `edit x` fails halfway: the caller keeps the changes made before the error, in both engines, and nothing leaks. An assignment that fails halfway changes nothing (O5). (A5)
- `x = f(take x)`, `x = f(edit x)`, `s.a = g(edit s)` and `s = State { a: take s.a, b: "" }`: the old value, or what is left of it, is freed after the new one is ready, once. (A4, A5)
- A plain value that is read before something frees or changes its memory: `len(t) + eat(take t)`, `return xs[0];`, `for p in players { return p.score; }`. (A2, A5, A8, A9)
- A value is taken before a `continue`, in a condition, or in a loop that also ends with `break`: a clear C017 or exactly one free. (A2)
- Empty text, empty list and an empty part at the very end, `x[len(x)..len(x)]`, in every built-in function under the sanitizers, and characters of 2, 3 and 4 bytes in cuts, literals, `for` and reports. (A6, A8, A9)

## Grammar and layout

**G1. Words.** `list` becomes a keyword, because `list [0]` and an element of a local named `list` look the same. `read`, `edit`, `take`, `where` and `old` are not keywords. The parser knows them by their place:

- `read`, `edit` and `take` before a parameter name, `where` after the result type.
- `take` in an expression if a name follows: `take x`.
- `edit` at the start of an argument if a name follows: `f(edit x)`. In an `example` it is also the mode before a literal, `list`, `-` and `[`, as in `example bump(edit -5)`. An example can read the names that its own `match` and `catch` arms bind, so inside an `example` a pattern cannot bind the name `edit` (C001 at the name, with the fix "write `edit: x`, and use `x` for this field in the case"). With this rule no value there has the name `edit`, and `edit` before `-` or `[` is always the mode, also in `(edit) - 1`, because the formatter removes such parentheses. In all other code `edit -5` stays a subtraction.
- `edit (`, `take (` and `read (` are calls. So `fn take(..)`, a local `read` and `struct Order` stay valid.

**G2. New built-in names** are `copy push pop insert remove append byte_at to_text`, `swap` (B), and the types `List` and `Option`. They are reserved like `len` today, so each name has one meaning in every program. `old` is reserved only as the name of a function or a parameter. A local, a field or a name in a pattern can be `old`, as in `let old = copy(prices);`. A1 reserves `swap` and `old` too, so that no program needs a second change. `Equal` and `Order` are known only inside `where` (B). These programs need new names (A1 does it):

| File | Change |
| --- | --- |
| `programs/ok/copies.vet` | local `copy` becomes `changed` |
| `programs/bugs/03_ring_queue.vet` and the fixed version | `push` becomes `put`, `pop` becomes `next`, and the local `next` becomes `changed` |
| `agents/solutions/17.vet` | `push` becomes `push_value`, `pop` becomes `pop_value` |
| `agents/solutions/15.vet` | local `list` becomes `ranks` |
| `docs/reference.md` | local `list` becomes `smallest_first` |

**G3. Grammar.** Stage A, new or changed rules:

```text
type      = Name [ "<" type { "," type } ">" ] | "[" type ";" N "]"
param     = [ "read" | "edit" | "take" ] name ":" type
argument  = "edit" expr | expr
primary   = "take" name { "." name } | list | Name "<" types ">" "." Variant [ fields ] | 'c'
list      = "list" [ "<" type ">" ] "[" [ expr { "," expr } ] "]"
postfix   = expr "[" expr ".." expr "]"
for       = "for" name "in" expr [ ".." expr ] block
pattern   = .. | 'c' | "text" | Type "." Variant [ "{" bind { "," bind } "}" ]
bind      = field [ ":" name ]
```

Stage B adds:

```text
type      = .. | "[" type "]"
item      = "fn" name [ params_t ] .. | "struct" Name [ params_t ] .. | "enum" Name [ params_t ] ..
params_t  = "<" Name { "," Name } ">"
clause    = "where" Name ":" ability { "," Name ":" ability }        (first clause, at most once)
list      = .. | "list" [ "<" type ">" ] "[" expr ";" expr "]"
struct    = Name [ "<" types ">" ] "{" fields "}"
```

- The parser of stage A does not know the forms of stage B. They get the normal C001 for an unexpected token. So the only forms with "not ready yet" are the ones of stage A.
- `take` is followed only by a path. `take load().name` and `take xs[0]` parse as `take load` and `take xs` with something after it, so the parser refuses a `(` or `[` after the path with C021 and the fix of O3.
- Type arguments in an expression stand only after `list` and before `.Variant` (and before `{` in stage B). The parser accepts `Name <` as type arguments only if it finds the matching `>` and then a `.` (or a `{` in B, not in the head of `if`, `while`, `for` and `match`). `f<Int>(x)` is C001 with the fix "remove `<Int>`: the types follow from the arguments". With a comma, `g(a < B, C > (d))` can also be two comparisons. It is this error only if all names between can be types (a capital first letter) and one is a built-in type. In the same list, `a < Int, B > c` with any parentheses is C001 "`Int` is a type, not a value", because the formatter can remove the parentheses that separate the two readings. `error` declarations have no type parameters.
- Both ends of a part are written. `x[a..]` is C001 with the fix "write `x[a..len(x)]`". The parser also refuses `[..]` and `.name` after a part.
- A character literal holds one character, or one of `\n \t \r \\ \'`. A text gets the new escape `\r`. Its token is `Char(u32)`. Its value is an `Int`: `'a'` is 97, `'é'` is 233.
- (B) `where` before all other clauses, else C014. The order in its text is then `where, effects, errors, requires, ensures, example`. `[T]` without a length is only allowed for an `edit` parameter (O9). Elsewhere it is C001 with the fix "write `List<T>`".

**G4. Canonical layout.** `fn first(edit out: List<Int>, take key: Text) -> Option<Int>`. `list [1, 2]` and `list<Int> []` have one space before `[`. `x[a..b]` and `0..n` have no spaces around `..`; an end that is a binary operator needs no parentheses. A list that is too wide breaks like an array: `list [`, one element per line with a comma, `]`. Characters and texts are written with the escapes above and otherwise as they are. (B) `fn first<K, V>(..)`, and `where T: Equal, K: Order` is one line, indented as other clauses, and the `{` then stands alone.

## Ownership rules

**O1. Plain and owned.** `Text`, `List<T>` and every array, struct, enum or error that holds one of them are owned. All other types are plain, and nothing changes for them. (B) In a generic function, `T` counts as owned.

**O2. Two kinds of positions.** A *place* is a variable with fields, elements or a part after it. A *path on a made value* is the same with a made value in front: `load_user().name`, `make_rows()[0]`. All other expressions *make* a value: a literal, a call, `take x`, `copy(x)`, `match`, `catch`.

| Position | Kind |
| --- | --- |
| `let`, `var`, assigned value, `return`, `fail`, struct field, enum payload, element of an array or list, argument of a `take` parameter, value of `push` and `insert`, each case of a `match` or `catch` that gives a value | **gives**: an owned place needs `take` or `copy`, else C016 |
| argument of a `read` parameter, `print`, `len`, `copy`, `to_text`, `byte_at`, both sides of `==`, `<` and their relatives, the second argument of `append`, the base of `[ ]` and `.`, what `match` and `for` look at | **looks**: nothing is written, nothing is copied |
| argument of an `edit` parameter | **changes**: `edit` and a place that can change |

- A path on a made value *looks* in every position. In a position that gives, an owned one is C016 with the fix "write `copy(load_user().name)`". A `let` for the whole value does not help, because its part needs the copy too. For a part of `take x` the fix copies it from `x`: `copy(x.name)`. A plain one is copied out: `let age = load_user().age;` is fine.
- `take x` in a position that looks is C021: "`len` only looks at `x`, so `take` would throw it away", with the fix "remove `take`". The message names the function, the operator or `for`. Only what a `match` looks at accepts it (O6).
- `return x;` needs no `take` when `x` is a whole variable that the function owns. `return take x;` is C021 with the fix "remove `take`". A field still needs it: `return take state.out;`, and also a case of a `match` that is returned. An `edit` parameter does not belong to the function, so `return x;` is C016 there. `fail problem;` with an owned error follows the same rule as `return x;`.
- An array with owned elements is owned as a whole. `names[0]` is then an owned place, and `let first = names[0];` is C016 with only `copy` as a fix. `names[0] = "x";` frees the old element. Nothing can be taken out of an array.
- `[x; N]` and `list [x; n]` (B) with an owned `x`, also a made one, are C003: "an owned value cannot be repeated". The fix for an array is "write each element", and for a list a loop with `push`.
- A made value that nobody keeps lives until the end of its statement (S3).

**O3. `take`** works on a variable, or on a field path `s.a.b` of a variable, that the function owns or has as `edit`. It does not work on an element, a `read` parameter, or a name that looks into another value (O6, O7): C021, with the fix `copy(..)`, `remove(edit xs, i)`, "store it in a `let` first" for a made value, or "declare the parameter with `take`". After `take s.a`, the whole `s` and `s.a` cannot be used, and the other fields can.

- A path that was taken gets a value again only by an assignment to exactly this path or to a beginning of it: after `take s.a`, both `s.a = ..` and `s = ..` do it. After `take s`, only `s = ..` does it, and `s.a = ..` is C017, because the other fields of `s` have no value.
- `take` or `copy` on a plain value is C021, because plain values are copied anyway.

**O4. One state at each point.** The pass knows for each point which paths are gone. Where two ways meet (after `if`, `match`, `catch`, `&&`, `||` and a loop), a path that is gone on one way counts as gone on all. The other ways free it just before they meet. So a program needs no hidden flag, and a use after that is C017.

- A loop body can take an outside variable only if each way back to the start of the loop gives it a value again. Otherwise C017 names the line of the `take`: "an earlier round of this loop takes it".
- A loop has several exits: its normal end and each `break`. The normal end has the state *after* the condition, so a `take` in the condition of a `while` counts there. Each exit frees what is gone on another exit. So the normal end needs its own list of frees (S2), and `break` jumps behind it.
- `while true` has no normal end, so only its `break`s are exits. Without a `break`, the code after it is never reached. This is the same test as in `ends` of `rules.rs`: the condition is the literal `true`. In general, a way that never arrives at a join does not count there: after `return`, `fail`, `break`, `continue` or an endless loop.
- At each way out of a function (`return`, `fail`, `?`, the end), every `edit` parameter must be complete, else C017 at that way out. This includes a `?` in a later argument: `f(take s.out, next(edit it)?)` is C017 if `s` is an `edit` parameter.

**O5. Assignment.** The indexes of the target are calculated first, then the value is made, then what is left of the old value is freed, then the new one is stored.

- The state after the value decides what is freed. `x = f(take x)` frees nothing, and `s = State { a: take s.a, b: "" }` frees only the old `s.b`.
- A value is built outside its target if the type is owned, if the value reads, edits or takes the variable of the target, or if the target is an `edit` parameter or a path of one and the value contains a `?`. The last case is new: today `board = [1, next()?, 3];` is built in place, because nobody can see `board` after the error. With `edit board`, the caller can. So an assignment that fails changes nothing.
- A `take` parameter cannot change, as all parameters except `edit`. C009 has the fix "write `var new_out = take out;`" there, and this costs nothing. `edit` needs a `var`, an `edit` parameter, or a path of one, else C009 with today's text.

**O6. `match` on an owned enum.** If it looks at a place or at a path on a made value, the names in a pattern look into it: a plain field is copied at the start of the case, and an owned field is like a `read` parameter. If it looks at a made value, for example `match take token` or `match pop(edit xs)`, the case owns the fields. Then fields without a name are freed at the start of the case, and `_` frees the whole value there. A case with a text pattern also frees the whole text at its start, after the comparison: it has no names, so nothing else would free it. `catch` always owns the fields of the error. To change a payload, take the value apart and store a new one. There is no `match edit`.

**O7. `for x in items`** goes over a list, a part or a text, and directly over an array (B). `x` is a copy of a plain element, looks at an owned element, and is a character number for a text. It never changes: `p.score = 0;` in `for p in players` is C009 with the fix "loop over `0..len(players)` and change `players[i].score`". If `players` itself cannot change, the fix says first how it can: "write `var players` on line 2" for a `let`, "declare `edit players: List<Player>`" for a `read` parameter, and "write `var new_players = take players;`" with `new_players` in the loop for a `take` parameter, because a copy of the element would lose the change. `for w in take words` is C021 with the fix "remove `take`". An `Int` range works as today.

**O8. Overlap (C018).** Compare two paths step by step from the variable. They are different only if a step is a field and the names differ. Two indexes always count as equal, so `a[0]` and `a[1]` overlap, while `xs[i].name` and `xs[j].size` do not. A path overlaps its own beginning: `s` and `s.a`. These are errors:

1. **Arguments of one call.** An `edit` argument, or an argument that looks at an owned place, overlaps an `edit` or a `take` in any other argument, at any depth and in any order. The type does not matter for the `edit`: `two(edit n, edit n)` is an error too. An `edit` argument also cannot overlap an argument that looks at an owned place.
   - **Exception for nested calls (issue 49).** An `edit` argument whose place has only fields does not overlap an `edit` inside a nested call in another argument: `push(edit t, 'a' + cut(edit t))`, `f(edit n, bump(edit n))` and `f(edit s.a, change(edit s))` are right. Both engines find the outer place after all other arguments, and the nested call is over by then, so the outer call sees what it did. In C, the outer argument is only a pointer to the variable, and nothing of the value is read before the call. An index in the outer place is checked in its turn, and the nested call could make it wrong, so `f(edit a[0], change(edit a))` stays C018. A nested `take` stays C018 too, because it leaves no value for the outer call. An argument that only looks at the owned value overlaps the outer `edit` as before. A call of a built-in function is a nested call too: `push(edit vm, pop(edit vm)?)` is right.
   - **A way out in the nested call.** After an error that `?` passes on, the changes of the nested call stay, and the outer call does not run. A bug in the nested call stops the program before the outer call. A `requires` of the outer call sees the value after the nested one, so its fix says "store `bump(edit n)` in a `let` first, then check ..". An index of an `edit` argument that contains such a call goes into a `let` too, and the condition then calls it `index`: "where `n` is `xs[index]`".
2. **Operands.** One side of an operator looks at an owned place, and the other side contains an `edit` or a `take` that overlaps it: `rows[0] == cut(edit rows)`.
3. **Inside a path.** An index or an end of a part contains an `edit` or a `take` that overlaps the base: `xs[grow(edit xs)]`, `xs[0..grow(edit xs)]`. The same for the value of an assignment whose target has an index: `xs[i] = pop_one(edit xs);`, `rows[0].name = eat(take rows);`. A target with only fields is fine, because it is found after the value: `s.a = g(edit s);`.
4. **Inside a `for` or a `match`** that looks at a place: an `edit`, a `take` or an assignment that overlaps the place. For a `match` only if the case has a name for an owned field, because plain fields are already copied. A `return` of exactly the whole variable, as in `return xs;` inside `for x in xs`, is fine, because nothing reads `x` after it.

Plain values are calculated when their turn comes, so these are fine: `push(edit xs, xs[0])`, `insert(edit xs, len(xs) - 1, 5)`, `f(edit n, n)` and `next(edit s) + next(edit s)`.

**O9. A part** `x[a..b]` of a list, array or text can stand in each position that looks. Its type is `List<T>` or `Text`, also for an array, so `count(board[0..3])` works for `read items: List<Int>`. A whole array for a `List<T>` is C003 with the fix "write `board[0..len(board)]`". In a position that gives, a part is C016 with the fix `copy(x[a..b])`. As an `edit` argument it is C021 in stage A.

(B) An `edit` parameter takes a part only if its type is `[T]`, a run of elements with a fixed length (question 1). It accepts a list, an array and a part. Inside the function it has the type `List<T>`, its elements can change, and each use that could change the length is C021. A part of a text can never be edited.

**O10. Plain values in expressions with `edit` or `take`.** Evaluation stays from left to right, and a plain value is read when its turn comes. The interpreter does this already. The C output does not copy a path today, and its header says why: no expression can change a variable. This is no longer true. The new rule: a plain value that is still a path in C goes into a temporary if a *later* part of the same expression, range or call contains an `edit` or `take` of the same variable. "Same expression" means all of these:

- the operands of an operator, and the arguments of a call. An argument that is passed as a pointer also counts a *direct* `edit` or `take` argument of the same call, on either side: `f(edit board, board)`, `show(rows[0], take rows)`.
- the elements of an array or list, the fields of a struct or variant, several indexes of one path, the ends of a part, and both ends of a `for` range.
- the target variable of an assignment: `Emitter::reads` must see `edit` and `take` as well as a normal use.

`len(x)` of a list or text is a path in C (`x.len`), so it always goes into a temporary. The headers of `interp.rs` and `emit_c.rs` must say this rule.

**O11. Contracts.** `requires` and `ensures` cannot contain `edit` or `take` (C012, "a contract cannot change a value"). `copy(..)` is allowed. In `ensures`, an `edit` parameter has its new value. A `take` parameter is gone: C017. The fix is the text to write instead of what the report points at: "write `old(len(t))`", "write `old(copy(t))`", or "write `old(u.age)`" for a plain field.

(B) `old(e)`:

- It is allowed only in `ensures`, else C002 "`old` is only known in `ensures`". `e` is calculated once, after all `requires` and before the body, also if a `&&` skips the place where it stands. It cannot use `result`, a name from a pattern of the clause, or another `old`. A bug inside it, such as R003, belongs to the function of the clause. Its fix is "make `e` safe for each input, or add a `requires`: `old(..)` is always calculated, also when `&&`, `||` or a `match` case skips it". For an element it also names the form with the index outside, such as `old(copy(xs))[old(len(xs) - 1)]`, which a check beside it protects. R006 keeps its own fix. This is one line of `vet check`, because a native report has no line that explains. Several values are calculated in the order of the text. `old(n)` for a value that cannot change is allowed.
- `old` gives its value, so an owned path needs a visible copy: `old(copy(items))`. Usually a number is enough: `ensures len(items) == old(len(items)) + 1`. The reason: contracts of `pub` functions stay in native programs, and a hidden copy of a long list on each call would be slow.
- The values are freed after the last `ensures`, and also at each `fail` and `?`, where no `ensures` runs. Native code of a private function has no `ensures`, so it has no olds. The emitter leaves out the frees of these locals too.

**O12. Examples.** Only in an `example`, `edit` can stand before a made value: `example add_price(edit list [1], 5)`, `example bump(edit -5)`, `example sort(edit [2, 1])`. An example can now be a call without a result, and it holds if the call ends normally and all contracts hold. To test the new value, write `ensures`, or a small function that returns it.

**O13. Recursive types** stay C013, also through `List` and `Option`. The fix is "keep the values in a list and store an `Int` index here". So every value has at most 200 levels, and freeing cannot fill the stack.

## Built-in functions

| Function | Result and rules | Task |
| --- | --- | --- |
| `len(x)` | `Int`: elements of an array, list or part; bytes of a text | A2, A8 |
| `copy(x)` | A new value of the same owned type | A2 |
| `to_text(x)` | `Text` from `Int`, `Float` or `Bool`, the same as `print` shows | A2 |
| `print(x)` | Now also any `Text` | A2 |
| `append(edit text, other)` | Adds a text or a part. Not for lists | A5 |
| `push(edit text, c)` | Adds the character with number `c`. R010 if there is none | A5 |
| `byte_at(text, i)` | `Int` from 0 to 255. A bad `i` is R003 | A6 |
| `push(edit items, value)` | Adds at the end | A8 |
| `pop(edit items)` | `Option<T>`: the last element, `Option.None` if empty | A8 |
| `insert(edit items, i, value)` | `i` from 0 to `len(items)`, else R003 | A8 |
| `remove(edit items, i)` | `T`: takes the element out. A bad `i` is R003 | A8 |
| `swap(edit items, i, j)` (B) | List, array or `[T]`. A bad index is R003. `i == j` is allowed | B6 |

- `==` and `!=` work on all types, with the limit of T3 for a `T` (B). `<` and its relatives work on `Int` and `Float`, and on `Text` (B), where texts compare byte by byte.
- `match` also works on a `Text` or a part, with text literals and `_` last. It only looks at a place, and no name looks into the text, so a case can change it.
- `text[i]` is C003 with the fix `byte_at(text, i)`. `a + b` on texts is C003. Only for `a = a + b;`, where `b` does not read `a`, the fix is "write `append(edit a, b)`", because `append` changes `a`. Else it is "write `var joined = copy(a); append(edit joined, b);` and use `joined`", without `copy` for a made value, and with one more `append` for each further `+ c`.
- `Option` is `enum Option<T> { None, Some { value: T } }`. `None` is first, so it is the simplest value for shrinking. `Option` has no functions of its own. `Option<Int>` is plain, and `Option<Text>` is owned.
- (B) `list [value; n]` makes `n` copies of a plain value. `n` is any `Int`. `pop` and `remove` need an owner of the list, not a `[T]`.
- Not in this part: search, split, join, and reading a number from a text. Programs can write them.

## Codes

New rows, with the message and the `fix`. Names in the texts are examples.

| Code | Task | Meaning | Message | Fix |
| --- | --- | --- | --- | --- |
| C016 | A2 | Owned value would be copied silently | "`prices` is owned, so it is not copied here" | "write `take prices` to give it away, or `copy(prices)`". The same for a field, `take s.name`, if the function owns `s`. Only `copy` when `take` cannot work: for an element, an `edit` parameter, and in a contract. C018 for a `match` and C021 follow the same rule |
| C017 | A2 | Value may be gone | "`prices` was taken on line 8", "`prices` may be gone: an earlier round of this loop takes it on line 8" (a `continue` that causes it is named too), "`state.code` has no value at this `return`" | "write `copy(prices)` on line 8, or give `prices` a new value first" |
| C018 | A2 | Value used in two ways at the same time | "`edit prices` and `prices[0].name` overlap in this call", "`prices` cannot change while the `for` on line 4 reads it" | "store the inner result in a `let` first" for an inner `edit`, and before it each earlier part that reads the same variable. The table "Fixes for C018" below has the other cases |
| C019 | A7 | Type cannot be inferred | "the element type of this list is not known", "the type of `Option.None` is not known here" | "write `list<Int> []` with the right type", "write `Option<Int>.None` with the right type" |
| C020 | B5 | Type has no `Equal` or `Order` | "`<` on `T` needs `Order`", "`largest` needs `Order` for `T`, but `Kind` has none" | "add `where T: Order` to the signature of `largest`", or "write `where ..` instead of `where ..`": one line for all places of the function. For the second only words: "write a function such as `largest` for `Kind`, and compare a field there" |
| C021 | A1 | `read`, `edit` or `take` is missing or wrong | "the owned parameter `prices` needs a mode", "`add` changes `prices`", "`n` is plain, so it is copied", "`prices` belongs to the caller", "`items` has a fixed length here" (B) | "write `read prices: ..` to look, `edit` to change it, or `take` to own it", "write `edit prices`", "remove `take`", "write `copy(prices)`, or declare the parameter with `take`", "declare `edit items: List<Int>`" (B). A1 has only the forms that the parser can see: `take f()`, `take xs[0]`, `take list [1]`, `f(read x)`, `let a = edit x;` and `f(edit 5)` outside an example |
| R007 | A6 | Cut inside a character | "byte 2 is inside a character, so the text cannot be cut there" | "move `i` to the start of a character" |
| R008 | A2 | No memory | "the program needs more memory than it can get" | none, native only |
| R009 | B6 | Length below 0 | "a list cannot have the length -1" | "check `n >= 0` before this list" |
| R010 | A5 | Number is not a character | "55296 is not the number of a character" | "check `c` before `push`" |

Fixes for C018. The first row that fits is used:

| Case | Example | Fix | Task |
| --- | --- | --- | --- |
| a `take`, also inside a `for` or a `match` | `f(names, eat(take names));` | "write `eat(copy(names))`". A `let` before the call would only lead to C017 | A2 |
| two elements | `transfer(edit a[i], edit a[j], 5);` | see the next table | A5 |
| two equal places | `tr(edit n, edit n);` | "use two different variables" | A5 |
| a look before an inner `edit` | `t == cut(edit t)`, `f(names, cut(edit names));` | "store `copy(t)` in a `let` first". The inner result in a `let` would change what the look sees | A5 |
| an inner `edit` before a look, also next to a direct `edit` | `f(edit t, cut(edit t), t);` | "store the inner result in a `let` first". A copy before the call would have the text from before `cut`. After this fix, the next report is about the direct `edit` | A5 |
| another inner `edit` | `cut(edit t) == t`, `f(edit a[0], change(edit a));`, `xs[change(edit xs)]` | "store the inner result in a `let` first" | A5 |
| each row with a `let`, when an earlier part of the statement must keep its order: it reads what the stored part changes, it changes what the stored part reads, or both print or pass on errors | `m[0] = m[1] + cut(edit m);`, `m[1] + m[cut(edit m)]` | "store `m[1]` and the inner result in a `let` each, in this order". A stored part runs before the whole statement, so without the first `let` it would run before that read. If only the second one is behind `&&`, `||` or a case: "store `m[1]` in a `let` first, then the inner result in a `let` inside an `if`, so that it runs only when it runs now" | A8 |
| a direct `edit` and a look | `append(edit t, t);` | "store `copy(t)` in a `let` first" | A5 |
| a change in a loop over a text | `for c in t { append(edit t, "x"); }` | "loop over `copy(t)`". A loop over `0..len(t)` would turn characters into bytes | A6 |
| a change in a loop over a whole list, if the loop only changes elements and calls `push` | `for p in players { push(edit players, make()); }` | "loop over `0..len(players)` and use the index" | A9 |
| each change in a loop over a list, if one of them is a `pop`, `remove`, `insert`, an assignment of the whole list or an `edit` for another function | `for p in players { pop(edit players); }` | "loop over `copy(players)`". The list can get shorter or move its elements, so an index would be wrong | A9 |
| a change in a loop over a part, also of an array | `for x in xs[0..n] { push(edit xs, x); }` | "loop over `copy(xs[0..n])`". A loop over `0..n` would hide the R003 of a wrong part | A9 |
| an assignment to what a `match` looks at | `match msg { Msg.Named { name } => { msg = make(name); } .. }` | "write `match take msg` or `match copy(msg)`" if each case gives `msg` a new value, else "write `match copy(msg)`, or `match take msg` if nothing uses `msg` after it". Only `copy` if `msg` cannot be taken (O3) or the new value uses it | A4 |
| an `edit` of what a `match` looks at | the same with `change(edit msg);` | "write `match copy(msg)`", because after `take` there is nothing to edit | A5 |

A `let` before the statement is right only for a part that runs once in each case. For a part of a `while` condition, after `else if`, behind `&&` or `||` and in a case, the fix also says where the `let` goes. `src/advice.rs` has these texts, also for the fixes of bugs.

These mistakes come up often, so each has its own `fix`:

| Program | Code and fix |
| --- | --- |
| `transfer(edit a[i], edit a[j], 5)` | C018, "pass `edit a` and both indexes". For two owned elements in stage B also "or use `swap(edit a, i, j)`" |
| `for p in players { p.score = 0; }` | C009, the loop of O7 |
| a `take` parameter is changed | C009, "write `var new_out = take out;`" |
| another parameter is changed | C009, "declare `edit board: [Int; 4]` to change it for the caller, or copy it first: `var new_board = board;`" |
| `return take x;` | C021, "remove `take`" |
| `s.out = add(take s.out)?;` with `edit s` | C017, "pass `edit s.out`, so that it keeps a value after an error" |
| `f(take s.out, next()?);` with `edit s` | C017, "calculate `next()?` in a `let` before the `take`" |
| a whole array for `List<T>` | C003, "write `board[0..len(board)]`" |
| R003 inside `old` (B) | the extra line of O11 |

- Used in wider cases with the same meaning: R003 ("index 4 is outside a list of length 4", "part 3..9 is outside a text of length 5", "place 6 is outside the places 0 to 5 for `insert`"), C003, C009, C012, C013 (O13 and T5), C014 (B).
- `read` on a plain parameter is C021 with the fix "remove `read`". `edit` is allowed on every type.
- R005 and R011 stay unused.

## Generics

T2 belongs to stage A, for `List` and `Option`. All other rules are **(B)**.

- **T1. Where they are.** Functions, structs and enums have type parameters. Every type parameter must be used in a parameter type (function) or in a field (struct, enum), else C019 at its declaration. So the arguments always decide, and a call never writes types.
- **T2. Inference (A)** goes one way. An expression is checked with the type that its position wants, if that is known: parameter, field, result, assigned variable, the earlier elements and cases, and the left side of `==`. This gives `list []` and `Option.None` their type in most places. A `let` wants nothing, so `var best = Option<Int>.None;` is needed there. (B) For a call, arguments are checked from left to right. Each one either matches the parameter type and fixes a `T`, or is checked with what is already fixed. A second, different type for the same `T` is C003.
- **T3. Abilities.** Without `where`, a function can store, give, copy and drop a `T`. `where T: Equal` allows `==`. `where T: Order` allows `==` and `<`. `==` on a type that holds a `T`, such as `List<T>`, `Option<T>` or `Pair<T, Int>`, needs `Equal` or `Order` for this `T` too, else C020. Every type has `Equal`. `Int`, `Float` and `Text` have `Order`. `print` and `to_text` never accept a `T`. One name has one ability.
- **T4. Two rounds.** Round 1 checks everything with `T` as an unknown owned type (`Ty::Param`), and all reports come from it. If the program has generic functions and no reports, round 2 runs the same checker again with real types and builds the program that runs. In round 2, `T` can be plain, so inside a copy of a generic function `read`, `take` and `copy` on a plain value are accepted (no C021) and mean a plain copy. Any other report than C013 is then a mistake of the compiler. A program without generic functions has only round 1, so its cost does not change.
- **T5. Copies.** One `Func` for each function and list of types, found with a work list. Endless types are found in round 1, before a copy exists, and also in a function that nobody calls: a call that puts a type parameter inside a larger type, on a way that leads back to the same call, is C013 there: "this call needs endless many types". So the work list always ends. More than 10,000 copies are C013 too, because their number can double with each function. The text of a type name stops after 200 characters with `..`, because names can double at each level.
- **T6. Where copies live.** `Program::funcs` holds the declared functions first, in source order, and a generic one stands there with `Int` for each type parameter. All other copies follow after them. `Program::declared` is the count of the first part. `function_at`, `Literals::own`, `verify` and `vet check FILE.FUNCTION` use only the first part. An `example` of a generic function lives only in the declared copy, so it runs once. It can call other copies. Reports use the plain name without types.
- **T7. Checked types.** `vet check` runs a generic function only with `Int` for each type parameter (question 6). The body can only move, copy and compare a `T`, so an `Int` shows the same bugs as another type. Vet says so: a report of a bug in a generic function has the line "checked with `T = Int`", and the last line of `vet check` ends with "(generic functions with `T = Int`)" if the file has one. The replay token needs no types.
- **T8. C names.** A copy of a generic function is `g7_NAME` with its number in `funcs`. Other functions stay `v_NAME`.

## Interpreter

- **I1. Values.** `Value` gets `Text` and `List`, and `Array` changes to the same shared form. `Items { all: Arc<Vec<Value>>, start: u32, end: u32 }` and `Chars { all: Arc<String>, start: u32, end: u32 }` are views. A clone costs the same for each length. An owned value always covers its whole `Arc`: `copy(x[a..b])` makes a new `Vec` with only these elements, because a `push` on a view would put the element behind the cut. A change uses `Arc::make_mut` after the value was moved out of its place, so there is one owner and no copy. `Value` stays at 32 bytes or less; a unit test checks it. The reason for `Arc` and not for references into the slots: the code stays small, and values can move between threads.
- **I2. `read`** gets a clone of the view. **`take`** moves the value out and leaves `Value::Unit`. **`edit`**: the indexes of the path are calculated and checked when the turn of the argument comes, in both engines, so `f(edit xs[5], crash())` reports the index and not the bug in `crash`. The value moves out of the caller's place only at `Enter`, after all arguments are ready, so `push(edit xs, xs[0])` reads a full list. It moves into the slot of the called function. The frame remembers the place, and the value moves back when the call ends normally or with an error, before a `catch` runs. The check of `requires` reads the slots of the called function. (B) A `[T]` moves the whole list with another `start` and `end`, and gets its old ones back.
- **I3. No hidden second owner.** `Free` statements (S2) also run here and set the slot to `Unit`. Names that look into a value are cleared when their block ends. Otherwise the next `push` would copy the whole list, and a loop would become quadratic.
- **I4. Steps** stay the only limit, and they also limit memory. Each built-in costs 1 step. Making, copying and comparing cost 1 more for each 16 elements or 64 bytes, counted before the memory is used. `insert` and `remove` cost the same for the elements that they move. So one run of 100,000 steps can never hold more than 1.6 million values, about 100 MB with spare room. A run over the limit is N001, as the spec asks. The step costs of plain arrays do not change.
- **I5. Origins.** Every element keeps its own origin. A `Text` and a `List` also have one: the literal or call that made it, or the last built-in that changed its length. `created` for R003 names the origin of the index, and of the list if the index is a literal. For R007 it names the origin of the position.
- **I6. Text of values in reports.** `list [1, 2, ... 9 more]` with the limits of arrays. A text is quoted with escapes and stops after 60 characters: `"abc" ... 40 more bytes`. Other control characters are shown as `\u{1b}`, in values and in source text. Vet has no such escape, and a real backslash is shown as `\\`, so the two stay apart. A report shows the value that an operand had when it was read, not what its variable holds now. Two operands with the same text are listed once today; if the text contains `edit`, both are listed, because `next(edit s) / next(edit s)` has two values. `source_text` must skip text and character literals when it removes `//` comments.

## C output

- **S1. Layout.** `List<T>` is `struct { T *a; int64_t len; int64_t cap; }`, `Text` is the same with `uint8_t`. A `read` list or text, a part, a `[T]` and a name that looks at one are `struct { T *a; int64_t len; }` passed by value. Other owned `read` arguments follow the rule for sizes of today. `edit` is `T *restrict`, which O8 makes correct. `take` arguments follow the same rule for sizes as `read`: a list, a `Text` and other small values go by value, and a struct, enum or array of more than 16 bytes goes as `const *restrict`. The called function owns what the pointer shows, and the caller frees nothing. Results are returned by value. `cap == 0` means that nothing must be freed: a text literal in the program file, or an empty value. A list literal with elements always has its own memory, because its elements can change. An empty value points to the static `vet_empty`, never to NULL, because C forbids calculations with NULL. `vet_empty` has 16 bytes and `_Alignas(16)`, so a pointer to it is correct for each element type.
- **S2. Freeing of variables.** `own.rs` writes it into the tree: `TStmtKind::Free(Vec<OwnPath>)` at the end of a block and before `break` and `continue`; a field `frees` on `return`, `fail`, `Try`, `Assign`, the cases of a `match` or `catch` that gives a value, and the right side of `&&` and `||`; and a field `exit_frees` on `While`, `For` and `ForEach` for the normal end of the loop. A missing `else` becomes a block with one `Free`. `break` jumps behind the `exit_frees`.
- **S3. Temporaries.** The emitter keeps a stack of the owned temporaries that are alive.
  - A position that gives removes its value from the stack. A `match` or `catch` that owns its value also removes it at the start of each case, because the fields now belong to the case. Otherwise it is freed twice.
  - `?`, `return` and `fail` free everything on the stack, also what belongs to an outer `for` or `match`. `break` and `continue` free what is above the height that the stack had at the start of the loop body.
  - The end of a statement frees its own temporaries. The condition of `if` and `while` frees them before the block starts, and in each round. For `match` and `for` they live until the statement ends. The right side of `&&` and `||` and each case of a `match` or `catch` that gives a value free their own ones before they end, because the other way never made them. Each `requires`, `ensures` and `example`, and each `old`, counts as a statement.
  - **A plain result comes first.** Before any free (of S2 or S3), a plain value whose path goes through owned memory goes into a temporary: `return xs[0];`, `if make_flags()[0]`, `fail E.Bad { at: s.i };`. A name that looks at an element or a payload is such a path too: in `for p in players { return p.score; }` the variable is `p`, but the memory belongs to `players`.
  - An owned struct, list or variant is built from finished temporaries, not in place, so an error halfway leaves nothing half built.
- **S4. Growth.** 0, then 4 or what is needed, then double. If `cap` is 0, `vet_grow` gets new memory and copies the `len` elements that are there: a text literal has `cap == 0` and a length. It never calls `realloc` with `vet_empty` or a literal. It takes the pointer and gives the new one back by value, so the address of a local list never leaves the function and Clang can keep `len` in a register. A size over `PTRDIFF_MAX` and a failed `realloc` are R008 with the place of the operation. macOS and Linux can promise memory that they do not have; then the system ends the program without a report.
- **S5. Bugs.** A bug stops the program with `_exit(101)` as today. Nothing is freed then, and the system takes the memory back.
- **S6. Proof of no leaks.** All memory goes through `vet_alloc`, `vet_grow` and `vet_free`. With `-DVET_COUNT` they count live blocks, and `vet_thread` checks the count after `vet_main`: if it is not 0, it writes "vet: N blocks were not freed" to stderr and exits with 102. All native tests build with it. Apple Clang has no leak sanitizer, and `leaks` finds blocks by guessing, so the counter is the better proof. `VET_CFLAGS="-fsanitize=undefined,address -fno-sanitize-recover=all"` finds double frees, use after free and undefined behaviour, and each task from A2 on runs the tests with it.
- **S7. Code for each type.** The emitter writes `freeN`, `copyN`, `pushN` and so on as it writes `eqN` now, only for types that the program uses. `vet_rt.h` holds everything that does not depend on the element type.

## Test on paper

Each program of the review and each program that I found was tested against the rules above. The table is also a list of tests: the task in the last column writes them, with the name of the row in the test. "Same" means that both engines give the described result, the counter shows 0, and the sanitizers are silent.

`eat` takes its argument and gives an `Int`. `cut`, `grow` and `bump` change their `edit` argument and give an `Int` or a `Text`. `make_..` makes an owned value. `rows` and `players` are lists of structs.
| Row | Program | Result | Rule | Task |
| --- | --- | --- | --- | --- |
| H1a | `f(edit xs, eat(take xs));` | C018 | O8.1 | A5 |
| H1b | `rename(edit xs[0], cut(edit xs));` | C018 | O8.1 | A8 |
| H1c | `f(edit n, bump(edit n));` and `f(bump(edit n), edit n);` | Same: the outer call gets `n` after the nested one, also for an owned value | O8.1 | A5 |
| H1d | `f(names, eat(take names));` | C018: the first argument looks. Fix "write `eat(copy(names))`" | O8.1 | A2 |
| H1e | `push(edit xs, xs[0]);` with a plain struct of 40 bytes | Same: the element is copied before the list grows | O10, I2 | A8 |
| H1f | `show(names[0], take names)` with `[Text; 3]`, and `f(s.name, eat(take s))` | C018 | O8.1 | A4 |
| H1g | `append(edit t, t);` | C018, "store `copy(t)` in a `let` first" | O8.1 | A5 |
| H1h | `append(edit t, t[0..2]);` | C018 with the same fix | O8.1 | A6 |
| H1i | `f(edit xs[5], crash());` with 3 elements | Same: R003 for the index | I2 | A8 |
| H2a | `len(t) + eat(take t)` | Same: the length is read first. C gives the right number here also without O10, so N13 is the real test | O10 | A2 |
| H2b | `xs[0] + eat(take xs)` | Same: `xs[0]` is read first | O10 | A8 |
| H2c | `show(rows[0], take rows)` with a plain element | Same: a copy is passed | O10 | A8 |
| H2d | the same with an owned element | C018 | O8.1 | A8 |
| H3a | `let name = load_user().name;` | C016, "write `copy(load_user().name)`" | O2 | A4 |
| H3b | `let row = make_rows()[0];` | C016 if the element is owned, else Same | O2, S3 | A8 |
| H3c | `match load_user().state { State.Named { name } => print(name), .. }` | Same: `name` looks, and the user is freed after the `match` | O6, S3 | A4 |
| H3d | the same with `take name` in the case | C021 | O3 | A4 |
| H4a | `return xs[0];` and `return len(xs);` with a local `xs` | Same: the number is ready before the free | S3 | A8 |
| H4b | `if make_flags()[0] { .. }` | Same: the list is freed before the block | S3 | A8 |
| H5a | `for i in start..bump(edit start)` | Same: `start` has its old value | O10 | A5 |
| H5b | `Pair { a: xs[0], b: eat(take xs) }` and `list [xs[0], eat(take xs)]` | Same | O10 | A8 |
| H5c | `board = [board[1], bump(edit board), 0];` | Same: built outside `board` | O5, O10 | A5 |
| H5d | `source[from..bump(edit from)]` | Same: `from` has its old value | O10 | A6 |
| H6a | `xs[grow(edit xs)]`, `xs[0..grow(edit xs)]` | C018 | O8.3 | A8, A9 |
| H6b | `xs[0] = remove(edit xs, 0);`, `names[0] = join(take names);` | C018 | O8.3 | A8, A4 (array) |
| H6c | `s.out = shorten(edit s);` | Same: the target has only fields | O8.3 | A5 |
| H7a | `let old = take s; s.items = "";` | C017: `s` has no value | O3 | A4 |
| H7b | `let old = take s.items; s.items = "";` | Same | O3 | A4 |
| H8 | `while i < n { if i == k { print(eat(take t)); break; } i = i + 1; }` | Same: the normal end frees `t`, the `break` does not | O4, S2 | A2 |
| H9a | `ensures len(result) > len(old(copy(t)))`, left by `return`, `fail` and `?` | Same | O11 | B7 |
| H9b | the same in a private function in native code | Same: no old value and no free | O11 | B7 |
| H10a | `if ok && len(make_text()) > 0 { .. }` with `ok` false | Same: nothing was made, nothing is freed | S3 | A2 |
| H10b | `f(make_text(), next()?);` that fails, in a loop | Same: the first text is freed at the `?` | S3 | A2 |
| H10c | `for x in make_list() { return x; }`, and with `break` and `continue` | Same: the list is freed once | S3 | A9 |
| H10d | `for c in make_text() { break; }`, and with `return` and `continue` | Same: the text is freed once | S3 | A6 |
| H11 | each row above | No task accepts a form before the task that tests it | | all |
| F1 | `transfer(edit a[i], edit a[j], 5);` | C018 with its own fix | O8.1 | A5 |
| F2 | `for p in players { p.score = 0; }` | C009 with the loop over the indexes | O7 | A9 |
| F3 | `fn f(take out: Text) { append(edit out, "x"); }` | C009, "write `var new_out = take out;`" | O5 | A5 |
| F4 | `return take x;` | C021, "remove `take`" | O2 | A2 |
| F5 | `s.out = add(take s.out)?;` with `edit s` | C017, "pass `edit s.out`". With a local `s` it is Same | O4 | A5 |
| F6 | `count(board)` for `read items: List<Int>` | C003, "write `board[0..len(board)]`" | O9 | A9 |
| F7 | `ensures len(xs) == 0 \|\| result == old(xs[0])` with an empty `xs` | R003, and the fix says that `old(..)` is always calculated | O11 | B7 |
| F8 | `for w in take words` | C021, "remove `take`" | O7 | A9 |
| N1 | `fn f(edit board: [Int; 3]) errors E { board = [1, next()?, 3]; }` that fails, then `print(board[0])` in the `catch` of the caller | Same: `board` did not change | O5 | A5 |
| N2 | `for p in players { return p.score; }` with a local `players` | Same: the score is read before `players` is freed | S3 | A9 |
| N3 | `match make_state() { State.Named { name } => use(take name), _ => .. }` | Same: one free in each case | O6, S3 | A4 |
| N4 | `s = State { a: take s.a, b: "" };` | Same: only the old `s.b` is freed | O5 | A4 |
| N5 | `while eat(take t) > 0 { if stop { break; } t = make_text(); }` | Same: `t` is gone at both exits, so nothing frees it | O4 | A2 |
| N6 | `while eat(take t) > 0 { t = make_text(); if stop { break; } }` | Same: `t` is gone at the normal end, so the `break` frees it | O4 | A2 |
| N7 | `requires len(to_text(n)) < 5` | Same: the text of the contract is freed, also in the check of the caller | S3 | A2 |
| N8 | `for x in xs { if x == key { return xs; } }` | Same: no overlap at a way out | O8.4 | A9 |
| N9 | `for x in xs { return pair(x, take xs); }` | C018: `x` looks into `xs` | O8.4 | A9 |
| N10 | `f(take s.out, next()?)` with `edit s` | C017 at the `?`, "calculate `next()?` in a `let` before the `take`" | O4 | A5 |
| N11 | `next(edit s) / next(edit s)` with 0 at the second call | R002, and the report lists both operands | I6 | A5 |
| N12 | `match xs[0] { Item.Sized { size } => print(size + eat(take xs)), .. }` | Same: `size` was copied at the start of the case | O6, O8.4 | A8 |
| N13 | `len(t) + grow(edit t)` | Same: the old length is used | O10 | A5 |
| P1 | `match make_text() { "a" => { print(1); } _ => { print(2); } }` | Same: the text is freed once in each case | O6 | A6 |
| P2 | `eat(take line); while true { line = next(); if len(line) == 0 { break; } eat(take line); } print(line);` | Same: only the `break` leaves the loop, and `line` has a value there | O4 | A2 |
| P3 | `a == b` with two `List<T>` and no `where` | C020 | T3 | B5 |

**Found in this test and not in the review:** N1 is a real difference between the engines, because `emit_c.rs` builds an array in its target and says that no code can see it half built. An `edit` parameter breaks this. N13 is another one: `len(t)` looks finished, but it is a path in C. N2 and N3 are the same kind of hole in S3: a name that looks into freed memory, and a value that a `match` takes apart and the statement frees again.

## Files

| File | Job |
| --- | --- |
| `src/own.rs` (new, A2) | O1 to O8: reports C016, C017, C018 and the take part of C021, and writes the frees |
| `src/builtins.rs` (new, A2) | Names, signatures and checks of the built-in functions, moved out of `types.rs` |
| `src/emit_own.rs` (new, A2) | C functions for each type: free, copy, grow, push, insert, remove. `emit_c.rs` has 1,287 lines already |
| `src/infer.rs` (new, B3) | Matches a type with type parameters against a real type, and makes copies of types |
| `tests/ownership.rs` (new, A2) | Compile errors of ownership, and random programs |
| `tests/lists.rs` (new, A2) | Text, lists and generics in both engines |
| `programs/ok/`, `programs/bugs/`, `programs/fixed/`, `bench/` | New programs |

All other changes are in existing files. `own.rs` runs after `rules.rs`, for each function without a `Hole`, so one run still reports as much as possible.

---

# Stage A: what the port needs

### Task A1: Grammar, layout and names

**Rules:** G1 to G4 without (B). **Files:** Modify `src/lexer.rs`, `src/ast.rs`, `src/parser.rs`, `src/format.rs`, `src/types.rs`, the programs in G2. Test: `tests/lexer.rs`, `tests/parser.rs`, `tests/format.rs`, `tests/compile_errors.rs`.

**Interfaces, produces:**
- `TokenKind::Char(u32)`, `TokenKind::List`
- `enum Mode { None, Read, Edit, Take }` and `Param { mode: Mode, name, ty, span }`
- `TypeKind::Named { name: String, args: Vec<TypeId> }`
- `ExprKind::{Char(u32), Take(ExprId), Edit(ExprId), Part { base, from, to }, List { elem: Option<TypeId>, items: Vec<ExprId> }, TypedName { name: Ident, args: Vec<TypeId> }}`. The operand of `Take` is always a `Name` or a `Field` of one. `Edit` stands only as an argument, and its operand is any expression, because O12 needs it; `types.rs` checks it. `TypedName` stands only as the base of a `Field` or of a variant with fields.
- `StmtKind::ForEach { var: Ident, items: ExprId, body: Block }`, `PatternKind::{Char(u32), Text(String)}`

- [ ] **Step 1:** The parser reports C021 in this task, so `docs/reference.md` needs the row of C021 now, and it has only 2 words left. Raise the word limit in `tests/reference.rs` to 3,300, also in its message. Then run `cargo test --test planted -- --nocapture` and note the count. Rename the names in G2. Run it again: a new function name changes the generated inputs, so write both counts into the commit message. It must stay at 16 or more.
- [ ] **Step 2:** Write failing tests. Lexer: `char_literals` (`'a'`, `'\n'`, `'\''`, `'é'` give 97, 10, 39, 233), `bad_char_literals_are_c001` (`''`, `'ab'`, `'a`), `carriage_return_escape`. Parser, with `dump`: `modes_are_not_keywords` (`fn read(take: Int)`, `take(x)`, `f(edit x, take y, copy(z))`, `f(edit - 5)` is a subtraction), `edit_in_an_example` (`edit -5`, `edit [1, 2]`, `edit list [1]`, `edit "a"`), `list_forms` (`list []`, `list<Int> []`, `list [1, 2]`), `nested_type_arguments` (`List<List<Int>>`), `typed_variant` (`Option<Int>.None`, `Option<Int>.Some { value: 1 }`, and `a < b` stays a comparison), `parts` (`x[a..b + 1]`), `for_each`, `take_needs_a_path` (C021 for `take f()` and `take xs[0]`), `call_with_types_is_c001`, `open_part_is_c001`, `nothing_after_a_part` (C001), `list_as_a_name_is_c001` (the fix says "`list` makes a list; choose another name"), `old_is_free_for_locals`.
- [ ] **Step 3:** Write failing formatter tests: `new_forms_are_canonical` (one function for each form in G4 formats to itself), `long_list_breaks`. Extend `random_expr` with all new expressions; after `take` it writes only a path, and `edit` only in an argument. So `random_expressions_keep_their_meaning` covers them.
- [ ] **Step 4:** Write `new_forms_are_refused`: `vet check` of each new form of stage A gives one C001 "this version of Vet has no .. yet" from `types.rs`, and no panic. Put this into one function `not_yet(&mut self, what: &str, at: Span)`. Later tasks remove its calls, and A9 removes the function.
- [ ] **Step 5:** Run the tests. Expected: they fail. Implement. Run `cargo test`. Expected: pass. Commit.

### Task A2: Text in variables, parameters and results, with the whole flow analysis

**Rules:** O1 to O5 for whole variables, O8.1 and O8.2 for `take`, O10 for `take`, O11 without `old`, S1 to S7, I1 to I6 for text. **Files:** Create `src/own.rs`, `src/builtins.rs`, `src/emit_own.rs`, `tests/ownership.rs`, `tests/lists.rs`, `programs/ok/text.vet` with `.out`. Modify all stages after the parser and `runtime/vet_rt.h`.

**Interfaces, produces:**
- `enum Hold { Own, Look, Edit }` and `Local { name, span, ty, is_var, hold }`. `Look` is a `read` parameter or a name from O6 and O7.
- `struct OwnPath { local: LocalId, fields: Vec<u32> }`, `TStmtKind::Free(Vec<OwnPath>)`, and the `frees` and `exit_frees` of S2. `fields` is empty until A4.
- `Program::owned: Vec<bool>` by `TyId`, and `fn is_owned(&self, ty: TyId) -> bool`
- `TExprKind::Take(ExprId)`, `Builtin::{Copy, ToText}`. `TExprKind::Text` is now a normal value of type `TEXT`.
- `pub fn check_owned(p: &mut Program) -> Vec<Report>` in `own.rs`, and in it `fn changes(&self, id: ExprId) -> Vec<Change>`: each `take` (and `edit` from A5) in an expression at any depth. O8 and O10 both use it, so one function decides for the checker and the emitter.
- `fn free_value(&mut self, ty: TyId, place: &str)` and `fn copy_value(&mut self, ty: TyId, place: &str) -> String` in `emit_own.rs`, as methods of `Emitter`. The stack of S3 lives in `Emitter::alive: Vec<(TyId, String)>`.
- In C: `vet_text`, `vet_str` (its `text` becomes `const uint8_t *`), `vet_alloc`, `vet_free`, `vet_empty`

This task accepts `Text` as a variable, a parameter with `read` or `take`, a result, and a value of `match`, `catch`, `==` and `print`. A `Text` in a field, a payload, an array or an error is `not_yet`.

- [ ] **Step 1:** Move the built-in functions of today from `types.rs` to `builtins.rs`, without any other change. Run `cargo test`. Expected: pass. Commit this alone, so that a reader of the next commit sees only new code. Add the rows of C016, C017, C018 and R008 to the reference later, together with the code that reports them.
- [ ] **Step 2:** Write one failing test in `tests/ownership.rs` for each C016, C017, C018 and C021 text that this task can reach, with the exact line and fix. Also: `each_giving_position_needs_a_word` (a table with the positions of O2 that this task has; A4 and A8 add rows), `taken_in_one_branch_is_gone_after_it`, `taken_in_the_right_side_of_and`, `take_in_a_loop_needs_a_new_value`, `take_then_break_is_fine` (`while true { use(take x); break; }`), `take_then_continue_is_c017`, `take_where_a_look_is_enough` (`len(take x)`, `x == take y` and a `read` parameter are C021, each with its message), `code_after_an_endless_loop_is_not_reached`, `contract_cannot_take` (C012), `plain_values_need_no_word`, and the compile error of the row H1d.
- [ ] **Step 3:** Write failing tests in `tests/lists.rs` that run in both engines with `VET_COUNT`: `text_moves_and_copies`, `text_is_freed_on_every_way_out` (one function with `return`, `fail`, `?`, `break`, `continue` and the end, called for each way), `temporaries_in_conditions`, `unused_results_are_freed`, `text_equality`, `values_of_a_text_in_a_report` (escapes, 61 characters, a character of 4 bytes at the limit), and the rows H2a, H8, H10a, H10b, N5, N6, N7 and P2. Move `assert_same` and its helpers from `tests/native.rs` to `tests/common/mod.rs` for this.
- [ ] **Step 4:** Write the test of the counter itself: a C program with one `vet_alloc` and no `vet_free` exits with 102.
- [ ] **Step 5:** Run them. Expected: fail.
- [ ] **Step 6:** Implement `own.rs`. It walks the statements with a list of gone paths. A branch gives one list for each way, and the join is their union. A loop needs one walk: compare the list at each way back with the list at the start. Write the frees of each `break` and the `exit_frees` after the walk, when the join of all exits is known.
- [ ] **Step 7:** Implement values, interpreter and C output. Give `inputs.rs` a simple generator so that `vet check` runs: 0 to 8 characters from `a`, `b`, space and `é`. The zero is `""`. Shrinking tries `""` and then removes the last character. In a token, a text is 00 if empty, else a varint with the number of bytes and then the bytes. `decode` refuses more than 10,000 bytes and bad UTF-8. `literal` and `draw` in `tests/native.rs` learn `Text`.
- [ ] **Step 8:** Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.
- [x] **Step 9:** `return x;` for a whole variable that the function owns. The step is one condition in `own.rs`: the pass writes the `Take` into the tree, so both engines are unchanged. Test `return_needs_no_take` and row F4. Change the programs of this task. Commit.

### Task A3: Random programs with texts

**Rules:** O2, O4, O8, O10 and S3, as they are after A2. **Files:** Modify `tests/ownership.rs`. Fix what it finds, in any stage.

**Interfaces, produces:** `fn random_program(rng: &mut Rng, forms: &Forms) -> String` in `tests/ownership.rs`. `Forms` is a struct with one `bool` for each group of forms: `texts`, `fields`, `edit`, `parts`, `options`, `lists`, `loops`. Tasks A4 to A9 each switch on their group, add its statements and run the test again.

- [ ] **Step 1:** Write `random_programs_agree_and_free_everything`. The generator writes a program with 4 functions and `main`. The variables are texts and numbers. The statements are `let`, assignment, `take`, `copy`, calls with `read` and `take`, `if`, `match`, `while` with a counter, `break`, `continue`, `return`, `fail`, `?`, `catch`, `&&` and `||`. An argument is in one of 3 cases a call with its own `take` inside, up to 3 levels deep, and often of a variable that another argument already uses. It does not follow the ownership rules. It prints all variables that are still there before each `return`.
- [ ] **Step 2:** For each program: the checker never panics. If it accepts the program, both engines give the same output and exit code, no block is left, and the sanitizers are silent. Put 50 programs into one C file, as `compare_calls` does. Run 500 accepted programs in `cargo test` and 20,000 once by hand. At least 20 percent of the programs must be accepted, else change the generator.
- [ ] **Step 3:** Write `wrong_programs_are_refused_for_a_reason`: take an accepted random program and remove one word that is *needed*. The generator records each such place when it writes the word: a `take` or `copy` of an owned place in a position that gives, and from A5 on an `edit` of an argument. A `copy` in a position that looks is not needed, so it is not removed. The checker must refuse each changed program, with C016 or C021.
- [ ] **Step 4:** Prove that the generator finds the holes: switch off O8.1 in a private copy of the code, then the frees of temporaries at a `?` (S3), then the `exit_frees` of S2. Each time the test must fail within 2,000 programs. Write the three results into the commit message. Switch the rules on again.
- [ ] **Step 5:** Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

What later tasks add to the generator: A4 structs with two owned fields and one plain field, an enum with an owned payload, paths on made values. A5 `edit` arguments at each depth, plain variables with `edit`, plain structs of 40 bytes. A6 parts and `for` over a text. A7 `Option<Text>` and `Option<Int>`. A8 lists of texts, of plain structs of 40 bytes and of owned structs, with `push`, `pop`, `insert`, `remove` and indexes that contain calls. A9 parts of lists and `for` over elements.

### Task A4: Text inside other types

**Rules:** O1 to O6 for fields, payloads, arrays and errors, O8.1 to O8.4 for `take` and assignment with fields and elements in a path, S3 for made values with fields. **Files:** Modify `src/types.rs`, `src/own.rs`, `src/interp.rs`, `src/emit_c.rs`, `src/emit_own.rs`, `src/inputs.rs`. Test: `tests/ownership.rs`, `tests/lists.rs`.

**Interfaces, produces:** `fn overlaps(a: &Place, b: &Place) -> bool` in `own.rs`. Fields and indexes are steps of `Place`. Names from a pattern get `Hold::Look` or `Hold::Own` (O6).

- [ ] **Step 1:** Write failing compile error tests: `text_in_a_field_is_not_copied`, `element_of_an_array_can_only_be_copied`, `repeated_text_is_c003`, `match_on_a_place_looks` (C021 for `take name`), `match_with_an_owned_name_keeps_its_value` (C018 for an assignment and a `take` in the case, with the fixes of the table), `match_with_plain_names_does_not`, `struct_contains_itself` (C013), and the compile errors of the rows H1f, H3a, H3d, H6b (array) and H7a.
- [ ] **Step 2:** Write failing tests for both engines: `text_in_structs_enums_arrays_and_errors`, `half_built_struct_is_freed` (`Pair { a: make(), b: fails()? }`), `match_on_a_taken_value_owns`, `assignment_to_an_element_frees_the_old_one`, and the rows H3c and N3.
- [ ] **Step 3:** Run them. Expected: fail. Implement. Whole fields that are still there become separate paths in a `Free`. `fail problem;` with an owned error needs no `take` either. Test `fail_follows_return`.
- [ ] **Step 4:** Extend the random programs with `fields`. Run 500 accepted programs in the test and 20,000 by hand.
- [ ] **Step 5:** Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.
- [x] **Step 6:** `take` of one field path. Tests `one_field_can_be_taken`, `a_whole_struct_needs_all_fields`, and the rows H7b and N4. Add the form to the random programs. Commit.

### Task A5: `edit` and overlap

**Rules:** O3 and O4 for `edit`, O5, O8 (1 to 4) for `edit`, O10, O12, I2, S4 for bytes. **Files:** Modify `src/types.rs`, `src/own.rs`, `src/interp.rs`, `src/emit_c.rs`, `src/emit_own.rs`, `src/builtins.rs`, `src/verify.rs`, `runtime/vet_rt.h`. Test: `tests/ownership.rs`, `tests/lists.rs`, `tests/native.rs`. Create `programs/ok/edit.vet`.

**Interfaces, consumes:** `Hold`, `OwnPath`, `check_owned`, `changes` from A2, `overlaps` from A4. **Produces:** `TExprKind::Edit(Place)`, only as an argument, and `Builtin::Append`. In C: `vet_grow`, which gets the size of one element as an argument. A5 uses it with 1 byte for `append`, and A8 with the size of each element type. An `edit` with a made value (O12) is a hidden `var` of the example.

- [ ] **Step 1:** Write failing compile error tests: each C018 text of O8, `edit_needs_a_var` (C009), `edit_is_repeated_in_the_call` (C021), `different_fields_do_not_overlap`, `elements_overlap_and_their_fields_do_not`, `plain_arguments_do_not_overlap` (`f(edit board, board[0], len(board))`), `edit_parameter_is_complete_at_each_way_out`, `contract_cannot_edit` (C012), and the compile errors of the rows H1a (with a text), H1g, F1, F3, F5 and N10.
- [ ] **Step 2:** Write failing tests for both engines: `edit_changes_a_plain_array_in_place`, `edit_of_a_field_and_an_element`, `edit_is_kept_after_an_error` (the function changes the text, fails, and the `catch` prints the change), `new_value_from_the_old_one` (`x = f(take x)`, `x = f(edit x)`, `s.a = g(edit s)`), `operands_are_read_from_left_to_right` (`n + bump(edit n)`, `f(n, bump(edit n))`, `f(board, change(edit board))` with an array of 100 numbers), `bump_twice_in_one_expression`, `example_with_edit`, `append_to_a_literal`, and the rows H5a, H5c, H6c, N1, N11 and N13.
- [ ] **Step 3:** `compare_calls` in `tests/native.rs` puts each `edit` argument into a `var` and prints it after the call, also after a `catch`. The interpreter side gets the same program, so nothing else changes.
- [ ] **Step 4:** Run them. Expected: fail. Implement. Correct the headers of `interp.rs` and `emit_c.rs`, and the comment in `Emitter::assign` about the half-built target. An `edit` parameter can change in the body, so `from_params` in `verify.rs` must answer false for it, and no `fix` may suggest a `requires` from its changed value.
- [ ] **Step 5:** Write `edit_does_not_copy`: a loop calls a user function that does `append(edit s.out, "x")`, with a limit of 10 million steps. 40,000 rounds take less than 3 times as long in the interpreter as 20,000, and exactly 2 times the steps, plus or minus 100. The time is compared only in `cargo test --release`, the steps always.
- [ ] **Step 6:** Extend the random programs with `edit`. Run 500 accepted programs in the test and 50,000 by hand. As in step 4 of A3, switch off the temporary of O10 once: the test must fail. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.
- [x] **Step 7:** `push(edit text, c)` with R010. Tests `push_adds_a_character` (1 to 4 bytes) and `push_refuses_a_number_without_a_character` (55296, 1114112 and -1). Commit.
- [x] **Step 8 (issue 49):** the exception of O8.1 for a nested call with `edit`. Tests `a_nested_call_can_edit_the_same_value`, `nested_edits_of_the_same_value` (row H1c, with texts, structs, `Int`, a large plain array and `?`) and `bugs_around_a_nested_edit`. Commit.

### Task A6: Parts of a text and characters

**Rules:** O7 for text, O8.1 to O8.4 for parts and for loops over a text, O9 for text, S3 for a loop over a made text, R003 and R007. **Files:** Modify the stages after the parser, `runtime/vet_rt.h`. Create `programs/ok/characters.vet`. Test: `tests/lists.rs`, `tests/ownership.rs`.

**Interfaces, produces:** `TExprKind::Part { base, from, to }`, `StepKind::Part(ExprId, ExprId)` as the last step of a `Place`, `TStmtKind::ForEach { local, items, body, exit_frees }`, `Builtin::ByteAt`. In C: `vet_part(vet_str, from, to, site)` and `vet_next_char(vet_str, int64_t *at)`.

The order of a part: `from`, then `to`, then the range check (R003), then both cuts (R007). A cut at `len` is fine.

- [ ] **Step 1:** Write failing tests for both engines: `parts_are_not_copied`, `copy_of_a_part_can_grow` (I1), `empty_part_at_the_end`, `part_of_a_made_text`, `part_out_of_range_is_r003` (from below 0, to over the length, from over to), `cut_inside_a_character_is_r007` (each inner position of `é`, `€` and `😀`), `for_gives_character_numbers` (the same three), `byte_at_limits`, `match_on_a_character`, `every_text_function_with_an_empty_text`, `source_text_keeps_slashes_in_a_literal`, and the rows H5d and H10d.
- [ ] **Step 2:** Write failing compile error tests: `a_part_is_not_stored` (C016), `text_cannot_change_in_its_own_loop` (C018 for `append`, `take` and an assignment), `text_has_no_index` (C003 with `byte_at`), `text_part_cannot_be_edited` (C021), `end_of_a_part_changes_the_text` (C018), and the row H1h.
- [ ] **Step 3:** Run them. Expected: fail. Implement. In the interpreter, a loop over a text keeps its byte position in the task, so a round costs 1 step.
- [ ] **Step 4:** Extend the random programs with `parts`. Write into the reference that `for c in text` gives characters: a program that counts bytes in such a loop is wrong for text outside ASCII and must use `len` and `byte_at`. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.
- [x] **Step 5:** `match` on a text or a part: `TPatternKind::Text(String)`, a chain of comparisons of length and bytes in C, and then a `switch` over the number of the case. All comparisons come before the first case, so a case can free or change the text. A text that the `match` owns is freed once, between them, because one free in each case made Clang slow. The chain does not nest, because Clang has a limit for that. No name looks into the text, so `match t { "a" => { append(edit t, "b"); } _ => { } }` is right. Tests `match_on_a_part_of_a_text`, `text_match_needs_a_default` (C004), and the row P1, also with `match take t`. Commit.

### Task A7: Wanted types and `Option`

**Rules:** T2 for `Option`, C019, O13 for `Option`. **Files:** Modify `src/typed.rs`, `src/types.rs`, `src/own.rs`, `src/inputs.rs`, `src/emit_c.rs`. Test: `tests/lists.rs`, `tests/compile_errors.rs`, `tests/check.rs`.

**Interfaces, produces:**
- `fn expr(&mut self, id, want: Option<TyId>)`: the wanted type goes through the whole checker.
- `fn enum_copy(&mut self, generic: u32, args: &[TyId]) -> TyId` in `types.rs`. `EnumDef` holds one entry for each copy, with the name `Option<Int>`, and `args: Vec<TyId>`.
- `Option` is known in each program, but it gets no `TyId` until a program uses it, so the numbers of old programs stay.

- [ ] **Step 1:** Before any change, save the output of `vet check` for all programs in `programs/bugs` as test data. Write `same_output_as_before` in `tests/check.rs`.
- [ ] **Step 2:** Write failing tests for both engines: `option_of_int_is_plain`, `option_of_text_is_owned`, `option_in_a_struct_and_as_a_result`, `option_of_an_option`, `option_is_generated_and_shrinks_to_none`, `types_with_similar_names_are_safe_in_c`.
- [ ] **Step 3:** Write failing compile error tests: the C019 texts for `Option.None`, `none_gets_its_type_from_its_position` (result, field, argument, assigned `var`, right side of `==`), `option_needs_one_type` (C003 for `Option` and `Option<Int, Int>`), `type_that_contains_itself_through_option` (C013).
- [ ] **Step 4:** Run them. Expected: fail. Implement. Measure `vet check --examples-only` for a generated program with 1,000 plain functions before and after: at most 5 percent slower.
- [ ] **Step 5:** Extend the random programs with `options`. The reference shows how an owned value goes into and out of an `Option`: `Option.Some { value } => take value` in a `match` on a made value, and `return Option.Some { value: take best };`. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task A8: Lists

**Rules:** the list rows of the built-in table without (B), O1, O13, O8 and O10 for indexes, R003, C019 for lists. **Files:** Modify the stages after the parser, `src/emit_own.rs`, `runtime/vet_rt.h`. Create `programs/ok/lists.vet`. Test: `tests/lists.rs`, `tests/ownership.rs`.

**Interfaces, consumes:** wanted types and `enum_copy` from A7 (`pop` gives an `Option<T>`), `free_value` and `copy_value` from A2. **Produces:** `Ty::List { elem: TyId }`, `TExprKind::List(Vec<ExprId>)`, `Builtin::{Push, Pop, Insert, Remove}`, `Value::List(Items, Origin)`. An index step works on arrays and lists. In C: `L5` for the list and `V5` for the view of element type 5. `vet_grow` comes from A5.

- [ ] **Step 1:** Write failing tests for both engines: `list_built_ins` (a table: each function on an empty list, one element and five, with the result), `list_index_and_assignment`, `bad_list_index` (R003 for read, assignment, `insert`, `remove`, with the values), `list_of_text_is_freed` (assignment to an element, `remove`, `pop` that nobody uses, list in a list), `list_equality`, `list_origin` (an empty list and a literal index: `created` names the `remove` that made it empty), `lists_grow_from_each_size` (push 0 to 70 elements of 1, 8 and 40 bytes), `too_much_memory_is_r008` (native only; a test build with `-DVET_LIMIT=1000000` makes `vet_grow` refuse more), and the rows H1e, H1i, H2b, H2c, H3b (plain), H4a, H4b, H5b and N12.
- [ ] **Step 2:** Write failing compile error tests: `empty_list_needs_a_type` (C019, and fine as an argument, field and result), `owned_element_is_not_copied` (C016), `struct_contains_itself_through_a_list` (C013), and the rows H1b, H2d, H3b (owned), H6a and H6b.
  - Three parts of the C output from A4 have no test that fails without them, because only memory of a list shows the mistake: `settled` and `is_inside_owned` in `src/emit_own.rs`, which read a number inside an owned value at once, and the temporary in `give_result` of `src/emit_c.rs`, which holds a plain struct from inside an owned value before the frees. Write programs for them as soon as lists work, for example `return rows[0];` with a plain struct and `xs[0] + eat(take xs)`. Remove each part once: a test with the sanitizers must fail.
- [ ] **Step 3:** Write `lists_are_not_quadratic` for the interpreter, release only: 20,000 rounds with `push`, an index, a call with `read items`, a call with `edit items`, and a `match` on an element with a text. With 40,000 rounds the time is less than 3 times as long.
- [ ] **Step 4:** Run them. Expected: fail. Implement. `indexed` and `is_constant` in `verify.rs` know only arrays: the length of a list is `len(xs)` in a `fix`, and it is not constant. Give `inputs.rs` a simple generator: 0 to 4 elements, the zero is empty, shrinking drops the last element. In a token, a list is a varint with its length and then its elements; `decode` refuses more than 10,000 elements in one token.
- [ ] **Step 5:** Extend the random programs with `lists`. Run 1,000 accepted programs in the test and 50,000 by hand. Switch off the temporary of O10 once for `take` alone: the sanitizers must find `xs[0] + eat(take xs)`. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task A9: Parts of lists and arrays, and loops over elements

**Rules:** O7, O8.4, O9 without (B). **Files:** Modify the stages after the parser. Create `programs/ok/parts.vet` (sum of a part, a loop over a list of texts). Test: `tests/lists.rs`, `tests/ownership.rs`.

**Interfaces, consumes:** `TExprKind::Part`, `StepKind::Part` and `ForEach` from A6, `V5` from A8. After this task `not_yet` is gone, except for a text pattern if A6, step 5 still waits.

- [ ] **Step 1:** Write failing tests for both engines: `part_of_a_list_and_an_array`, `part_of_a_part` (a `read` parameter is cut again), `empty_parts`, `part_of_a_list_out_of_range` (R003), `for_over_list_part_and_made_list`, `leaving_a_loop_over_a_made_list_frees_it` (row H10c), `loop_over_elements_that_are_lists`, and the row N2.
- [ ] **Step 2:** Write failing compile error tests: `list_cannot_change_in_its_own_loop` (C018: `push`, assignment to an element, `take`, `edit` of a field), `an_other_field_can_change_in_the_loop`, `list_part_cannot_be_edited` (C021), `array_in_a_loop` (C003, in stage A with the fix "write `board[0..len(board)]`"), and the rows F2, F6, F8, N9 and the second form of H6a. The row N8 runs in both engines.
- [ ] **Step 3:** Run them. Expected: fail. Implement. A loop over elements keeps the view of the list, so native code has no index check in it.
- [ ] **Step 4:** Remove `not_yet` and its test. Extend the random programs with `loops`. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task A10: All random forms and the first real program

**Files:** Modify `tests/ownership.rs`, `docs/reference.md`. Create `programs/ok/lexer.vet` with `.out`. Fix what they find, in any stage.

- [ ] **Step 1:** Switch on all groups of `Forms` together. The generator must create, in at least 5 percent of the accepted programs each: a nested call with `edit` or `take` in an argument, a plain struct of 40 bytes read from a list in the same expression as an `edit` of the list, and a field of a made value. Count this in the test.
- [ ] **Step 2:** Run 2,000 accepted programs in `cargo test` and 100,000 once by hand, with the sanitizers. Repeat step 4 of A3 for O8.3, for O8.4 and for the rule "a plain result comes first" of S3.
- [ ] **Step 3:** Copy the program in the appendix to `programs/ok/lexer.vet`. It must pass `vet check` without errors, and `vet run` must print the lines that the appendix shows. If the program needs a change, write the reason into the commit message. One change is likely: `add` calculates `times + 1`, and a generated list can hold the highest `Int` there. Then R001 is right, and `add` counts only up to 1,000,000,000.
- [ ] **Step 4:** Read `docs/reference.md` as an agent that must write the port. Each form of stage A must be there, and "Owned values" must be one section with the table of O2 in short form. B9 rewrites the file later, so correct here only what is missing or wrong.
- [ ] **Step 5:** Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit. The port can start now.

---

# Stage B: the rest of the part

### Task B1: Twelve planted bugs

**Files:** Create 12 programs in `programs/bugs/` and 12 in `programs/fixed/`. Modify `tests/planted.rs`. No change in `src/`.

- [ ] **Step 1:** Write the 12 pairs. They use only stage A. The commit message says how many are found without tuning. Each pair is a small realistic program of 20 to 50 lines:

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

- [ ] **Step 2:** `tests/planted.rs`: 32 rows. All 32 fixed versions are clean. The test asserts the count of the new 12 that is found now, so B2 can only raise it. Run `cargo test`. Expected: pass. Commit.

### Task B2: Inputs, shrinking and fixes

**Files:** Modify `src/inputs.rs`, `src/verify.rs`, `tests/planted.rs`, `tests/check.rs`. The programs of B1 do not change.

- [ ] **Step 1:** Write failing tests in `tests/check.rs`: `finds_the_empty_list`, `finds_an_index_equal_to_the_length`, `uses_text_literals` (a bug at `name == "admin"`), `finds_text_that_is_not_ascii`, `shrinks_a_list_to_the_needed_elements` (a bug for each list that holds a 7 reports `list [7]`), `shrinks_a_list_and_its_index_together`, `shrinks_a_text` (a bug for each text with two spaces reports `"  "`), `token_round_trip` with all new types, `token_with_a_huge_length_is_refused`, `fix_for_a_list_index` (`requires i >= 0 && i < len(items)`), `created_inside_a_list`.
- [ ] **Step 2:** Implement these inputs. They are drawn only for functions with a list or text parameter, so all other functions keep their inputs.
  - Length of a list: 0 and 1 in one of 8 rounds each, 6 to 12 in one of 16, because the cost of a loop grows with the list, 2 to 5 in the others, and once in 16 rounds the length from a literal of the function, or 1 more, up to 100. `Tiny` has at most 3.
  - Elements: all equal in one of 8 rounds, sorted in two of 8, as arrays today. In a related input, elements repeat each other.
  - Text: a third is a text literal of the function or program, whole, without its first or last character, doubled, or joined with another. The others have 0 to 12 characters from: characters of the literals, letters, digits, space, line end, and punctuation. One text in 8 has characters of 2, 3 and 4 bytes. All equal and only spaces have their own rounds.
  - Numbers: lists and texts are drawn before the numbers. Then an `Int` parameter is in one of 3 rounds a number from 0 to the length of one of them, both included. A round for -1 was in this plan. It is out, because 44 programs with a bug showed no use for it.
- [ ] **Step 3:** Implement shrinking for lists and texts: the empty value, then without one half, a quarter, down to one element. If that loses the bug, the same try again with each `Int` argument behind the cut reduced by the number of removed elements. Then smaller elements. Each character tries `a`. The limit of 500 tries stays.
- [ ] **Step 4:** `matters` in `verify.rs` treats the length as one more part of a value: for a list and a text, also try the empty one and the one without its last element. A `fix` for R002, R003 and R007, and for R010 if A5, step 7 is done, follows the texts above and rulings P25 and P27. B6 brings the fix for R009 itself.
- [ ] **Step 5:** `tests/planted.rs` now asks for at least 16 of the first 20 and at least 10 of the new 12. If a planted bug is missed, improve the generator, not the program. Run `cargo test`. Expected: pass. Commit with both counts in the message.

### Task B3: Generic structs and enums

**Rules:** the type part of T1, T2, T5 and O1, G3 and G4 (B) for `<..>` after a struct or enum. **Files:** Create `src/infer.rs`. Modify `src/parser.rs`, `src/format.rs`, `src/types.rs`, `src/inputs.rs`. Test: `tests/parser.rs`, `tests/format.rs`, `tests/lists.rs`, `tests/compile_errors.rs`.

**Interfaces, produces:** `type_params: Vec<Ident>` in `StructDecl` and `EnumDecl`, `StructLit` gets `args: Vec<TypeId>`, `fn matches(p: &Program, wanted: TyId, found: TyId, known: &mut Vec<Option<TyId>>) -> bool` in `infer.rs`, `Ty::Param(u32)` only inside a declaration. One `copy_of(generic, args, at)` in `infer.rs` for structs and enums, in place of `enum_copy`. `Option` then goes through the same code as a generic enum of the user, and its tests do not change.

**What A7 left for this task:** `OPTION = 0` is only a key in `Checker::copies` and no number of an enum, so the generic enums of the user need keys that differ from it. `enum_copy` builds the variants of `Option` itself and does not read a declaration. The layout of a copy allows one field for each variant.

- [ ] **Step 1:** Write failing tests: `generic_types_parse_and_format`, `pair_of_two_types` (both engines), `generic_enum_with_payload`, `pair_infers_its_types_from_its_fields`, `pair_with_types` (`Pair<Int, Bool> { a: 1, b: true }`), `unused_type_parameter` (C019), `endless_type_is_c013` (`struct A<T> { next: Option<A<Option<T>>> }`), `error_has_no_type_parameters` (C001).
- [ ] **Step 2:** Run them. Expected: fail. Implement. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task B4: Generic functions

**What B3 left for this task:** `Checker::type_params` holds the names of the parameters of the declaration that is read now, and `resolve` looks there first, so a signature can use `read_type_params`. T1 asks for C019 in a function too: give it the types of the parameters in place of the fields, and change the words "field" in its message and its fix. `param_type(name, place)` gives the same type to equal names at equal places. Types with a parameter (`Checker::open`) stay in `Program::types` with the size 0, and `emit_c.rs` skips them. They are not owned, because in a declaration the types of the use decide. T counts as owned in the body of a function, so B4 must say so for the open types there.

**Rules:** T1, T2, T4 to T8, O1 for `T`. **Files:** Create `programs/ok/generics.vet`. Modify `src/parser.rs`, `src/format.rs`, `src/typed.rs`, `src/types.rs`, `src/own.rs`, `src/verify.rs`, `src/cli.rs`, `src/emit_c.rs`. Test: `tests/lists.rs`, `tests/compile_errors.rs`, `tests/check.rs`.

**Interfaces, produces:** `type_params` in `FnDecl`, `Ty::Param(u32)` in round 1, `Program::declared: u32`, `Func::type_args: Vec<TyId>`.

- [ ] **Step 1:** Write failing tests for both engines: `exchange_values` (`fn exchange<T>(edit a: T, edit b: T)`), `generic_function_with_int_text_and_struct`, `generic_calls_generic`, `generic_function_over_a_list`, `names_with_many_copies_are_safe_in_c`, `plain_and_owned_t_run_the_same` (each row of the table with `take` or `edit` that also makes sense for a `T`, with `Int` and `Text`).
- [ ] **Step 2:** Write failing compile error tests: `t_is_owned_in_the_body` (`let a = x;` and `push(edit out, left[i])` are C016 also when all calls use `Int`, with the message "`left[i]` has the type `T`, which can be an owned type, so it is not copied here"), `one_type_for_one_name` (C003), `main_has_no_type_parameters` (C015), `endless_types_are_c013` (`fn f<T>(take x: T) { f(Pair { a: take x, b: 1 }); }` and one with two calls), `print_of_t_is_c003`. A generic function that is never called still gets its reports.
- [ ] **Step 3:** Write failing tests in `tests/check.rs`: `a_bug_in_a_generic_function_is_reported_once` (called with three types, one report, the plain name, the line "checked with `T = Int`"), `the_last_line_names_int`, `example_of_a_generic_function_runs_once`, `replay_of_a_generic_function`. `same_output_as_before` of A7 stays green.
- [ ] **Step 4:** Run them. Expected: fail. Implement in this order: round 1, round 2 with the work list, the C names. Measure the 1,000 plain functions of A7 again: at most 5 percent slower than before this task.
- [ ] **Step 5:** Add one generic function with `read`, `edit` and `take` of a `T` to the random programs, called with `Int` and `Text`. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task B5: `where` and the order of texts

**Rules:** T3, C020, C014, the order of `Text`. **Files:** Modify `src/parser.rs`, `src/format.rs`, `src/types.rs`, `src/interp.rs`, `src/emit_c.rs`, `runtime/vet_rt.h`. Test: `tests/parser.rs`, `tests/format.rs`, `tests/lists.rs`, `tests/compile_errors.rs`.

**Interfaces, produces:** `Clause::Where { bounds: Vec<(Ident, Ident)>, span }`, `vet_less_text` in C.

- [ ] **Step 1:** Write failing tests: `where_comes_first` (C014), `where_is_canonical`, each C020 text, the row P3 (for `List<T>`, `Option<T>` and a struct with a `T`), `one_ability_for_one_name`, `equal_and_order_with_text`, `text_order` (`"a" < "ab"`, `"" < "a"`, `"z" < "é"`), `largest_of_a_list` with `Int`, `Float` and `Text`.
- [ ] **Step 2:** Run them. Expected: fail. Implement. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task B6: `[T]`, `swap`, `list [x; n]` and loops over an array

**Rules:** O7 and O9 with (B), O8 for two parts, R009. **Files:** Modify `src/parser.rs`, `src/format.rs`, the stages after the parser, `programs/ok/parts.vet` (sort in place). Test: `tests/parser.rs`, `tests/format.rs`, `tests/lists.rs`, `tests/ownership.rs`.

**Interfaces, produces:** `TypeKind::Run(TypeId)`, `ExprKind::ListRepeat { elem: Option<TypeId>, value, count }` and the same in the typed tree, `Hold::EditRun` for `edit items: [T]`, `Builtin::Swap`. Question 1 decides about `[T]`, question 7 about `list [x; n]` and the loop directly over an array.

- [ ] **Step 1:** Write failing tests for both engines: `edit_a_part` (quicksort with `sort(edit items[0..p]); sort(edit items[p + 1..len(items)]);`), `edit_a_part_after_an_error`, `edit_part_of_a_part`, `edit_a_whole_array_and_list_as_a_run`, `plain_element_and_an_edited_part` (`f(edit xs[0..2], xs[0])` reads `xs[0]` first), `swap_in_list_array_and_run` (equal indexes, bad indexes R003), `for_over_an_array`, `list_repeat` (n = 0, 1, 1000; -1 is R009), `list_too_large_is_r008` (native only, `list [0; 4000000000000000000]`).
- [ ] **Step 2:** Write failing compile error tests: `fixed_length` (C021 for `push`, `pop`, `insert`, `remove`, an assignment to the whole parameter, and `edit items` for a `List<T>` parameter), `run_only_for_edit` (C001), `two_parts_overlap` (C018), `repeat_of_an_owned_value` (C003), `bounds_of_an_edited_part_change_the_list` (C018).
- [ ] **Step 3:** Run them. Expected: fail. Implement. The fix for two owned elements now also names `swap`. Add the four forms to the random programs. Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task B7: `old`

**Rules:** O11 (B). **Files:** Modify `src/typed.rs`, `src/types.rs`, `src/own.rs`, `src/interp.rs`, `src/emit_c.rs`, `src/verify.rs`. Test: `tests/ownership.rs`, `tests/lists.rs`, `tests/check.rs`.

**Interfaces, produces:** `TExprKind::Old(LocalId)` and `Func::olds: Vec<Old>` with `Old { expr: ExprId, local: LocalId, ensures: u32 }`. The name of the local is its source text, so a report shows `old(len(items)) = 3`.

- [x] **Step 1:** Write failing tests: `old_outside_ensures` (C002), `old_of_an_owned_path_needs_copy` (C016), `old_cannot_use_result_or_a_pattern_name` (C002), `take_parameter_in_ensures_names_old` (C017), `old_values_in_ensures` (both engines, plain and owned), `old_is_shown_in_the_report`, and the rows H9a, H9b and F7.
- [x] **Step 2:** Run them. Expected: fail. Implement. The own pass adds the locals of `olds` to the frees at `fail` and at `?`. The emitter frees them after the last `ensures`, where the tree has no statement. It knows if a clause is in native code, and leaves out both the calculation and the frees if not.
- [x] **Step 3:** Run `cargo test`, and the tests with the sanitizers. Expected: pass. Commit.

### Task B8: Speed

**Files:** Create `bench/{words,sort,lexer}.vet` and the same in Rust. Modify `bench/sieve.vet`, `bench/run.py`, `bench/RESULTS.md`, `src/emit_c.rs`.

First numbers for the sieve, measured for this plan with changed C code (user time, Rust 0.18 s): today 0.25 s. Without the index check in the loop that counts: 0.22 s. Also without the overflow check of `count`: 0.13 s. Four copies of the loop that marks: no change. So a part alone gives about 1.2 and not 1.10. The overflow check must leave the loop too (question 3).

- [ ] **Step 1:** Write the pairs with the same algorithm and output. `words`: makes a text of 4 MB from 5,000 words with a simple random formula, counts each word in a sorted list with binary search, and prints the 20 most frequent. `sort`: quicksort of 2,000,000 numbers in place, with parts. `lexer`: the lexer of the appendix over 8 MB of repeated source, and the sum of all kinds and lengths. Rust uses `Vec`, `String`, `&str` and `&mut [i64]`, with `overflow-checks=on`, and no `sort` or `HashMap` of its library.
- [ ] **Step 2:** `run.py` gets a target for each program: 1.10 for the four old ones, 1.25 for the new ones. Measure and save the first numbers in `RESULTS.md`.
- [ ] **Step 3:** The loop of `sieve.vet` that counts becomes `for is_prime in prime[0..limit] { if is_prime { count = count + 1; } }`, which is what the Rust version does with its slice. Write down that the program changed.
- [ ] **Step 4:** Implement the second loop in `emit_c.rs`: a `for` over elements without a loop or call in its body, where an `Int` variable changes only through `v = v + LITERAL;` with a literal from 1 to 1,000. If a check before the loop succeeds, a copy of the loop without overflow checks on these additions runs, else the normal loop. The report of an overflow does not change, because the normal loop makes it. The check has four conditions:
  1. The bound `v + len * sum` is calculated with checked arithmetic (`__builtin_mul_overflow`, `__builtin_add_overflow`). An overflow there means the normal loop.
  2. Each counter has its own check, and all must succeed.
  3. `sum` holds the literal of each addition to this counter in the body. Two additions that can both run in one round both count, and additions in different branches count too.
  4. The check runs after the list of the loop is evaluated, because that expression can change `v` with an `edit`, and it gives `len`.
- [ ] **Step 5:** Tests in both engines: `counting_near_the_limit` (with `count` starting at the highest `Int` minus 2, the same R001 at the third element), `two_counters_and_one_is_near_the_limit`, `two_additions_in_one_round`, `the_list_expression_changes_the_counter`, `bound_that_overflows_itself`.
- [ ] **Step 6:** Read the assembly of the hot loops of `sort` and `lexer`. An index check in `for i in 0..len(items)` must be gone when `items` is a `read` parameter. If a program is over its target, find the reason and correct the C output. If it stays over, write the reason and the number into `RESULTS.md` and tell the controller.
- [ ] **Step 7:** Run `python3 bench/run.py`. Expected: sieve at most 1.10, the new three at most 1.25, no old program slower by more than 3 percent. Run `cargo test` and the tests with the sanitizers. Commit.

### Task B9: The reference

**Files:** Modify `docs/reference.md`, `README.md`, `tests/reference.rs`, `docs/design.md` (one line with the state).

- [ ] **Step 1:** Rewrite for an agent that has never seen Vet, with at most 3,360 words. A section "Owned values" of about 350 words with the table of O2 in short form, `edit`, overlap and parts; "Lists and text" with the table of built-in functions, about 250 words; "Generics" of about 120 words; `old`; all code rows.
- [ ] **Step 2:** Make room, in this order, until the text fits: the `sorted` function of the first sample, the sample `take_two`, the notes on missing references, on copying an array to change it, and on `print` as the only place for a text (this one is false now, so it goes in any case), the lines about `Int` literals and `Float` text, the first line of "Limits".
- [ ] **Step 3:** Add one `wrong C016`, one `wrong C018` and one `wrong R007` block. Say clearly what differs from Rust: no `&`, no returned reference, `read` has no word in the call, `take` has one, two elements always overlap, `'a'` is an `Int`, `return x` needs no word, there is no `unwrap`. Keep the warning of A6 about counting bytes in a `for` over a text, and the two `Option` forms of A7.
- [ ] **Step 4:** Add a second complete sample of at most 45 lines: a word counter with a struct in a list, `Option`, a part and `old`. Run `cargo test --test reference`. Expected: pass, with all samples checked by the real compiler.
- [ ] **Step 5:** Change "fewer than 2,500 words" in the README. Commit.

---

## Questions for the controller

The plan is written as if each recommendation is accepted. The decisions of the controller are already in 3 to 6. The user approved 1, 2 and 7 on 2026-12-29. Stage B still builds its parts later.

1. **`edit` and a part (B6).** The spec lets a part go to an `edit` parameter. But a function with `edit prices: List<Int>` can call `push`, and a part cannot grow. The signature must tell the caller, so I recommend a parameter type for "elements can change, length cannot": `edit items: [Int]`. `read` keeps `List<Int>` and accepts parts. A part of a text can never be edited. The other way is a bug at runtime when a part grows.
2. **`return x;` without `take` (A2).** The spec asks for `take` or `copy` everywhere else. At a `return` of a local variable, nothing can use it later, and in the paper test most functions with a list end with this line. I recommend `return out;`.
3. **Sieve within 10 percent (B8).** Checking a part once is not enough: it gives about 1.2. I recommend the check of the counter before the loop, which gave about 0.75 in a trial. It only helps loops that count over elements.
4. **New reserved names (A1).** `list` and nine built-in names cannot be names of the user any more, and `old` cannot be a function or a parameter. Four programs, the reference and one planted pair change. I recommend this, because a function that hides `push` would give one word two meanings.
5. **Size of the reference (B9).** It has 2,498 words now. Ownership, the new functions, generics and 10 codes do not fit, also after cuts. I recommend a limit of 3,300 words. An agent then reads about 1,100 tokens more, and one avoided attempt saves more than that.
6. **Generic functions are checked with `Int` only (B4).** I recommend this, because a body can only move, copy and compare a `T`. It misses bugs that need a type with few values. The bugs of calls with other types are still found in their callers. The output says it.
7. **Additions to the approved list.** In stage A: `match` on a text (A6), `push(edit text, c)` (A5), and `take` of one field (A4). In stage B: `list [value; n]` and `for` directly over an array (B6), and `old(..)` (B7). The first three came from the paper test, `old` from contracts on `edit`, and `list [value; n]` is for a table whose size is known only when the program runs. Each is small. I recommend that you approve them.
8. **Numbers in the port (part 4).** The Rust lexer keeps the value of a number in its token, up to 9223372036854775808 and as a `Float`. A Vet `Int` cannot hold the first, and nothing reads a `Float` from a text. I recommend that a token of the port has only its kind and position, and that Rust reads the value from the source. Then this part needs no new function.

## Appendix: the paper test

The core of `src/lexer.rs` and a word counter, in the language of stage A. `programs/ok/lexer.vet` is this program. No compiler has run it yet, so A10 is its first real test. It has 203 lines and not the planned 150, because blocks and signatures take many lines in the canonical layout. It uses two marked additions: `return out;` and the `match` on a text in `next_token`.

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
  ensures len(counts) > 0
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
