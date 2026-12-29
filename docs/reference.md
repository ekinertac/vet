# Vet language reference

Vet is a small, strict language that looks like Rust. A program is one file that ends in `.vet`. `vet check` finds compile errors, then runs each function with generated inputs to find bugs. If a feature is not in this text, Vet does not have it.

## A complete program

```vet
// Adds up the orders of a shop and sorts a list.
enum Kind {
  Retail,
  Bulk { percent_off: Int },
}

struct Order {
  kind: Kind,
  quantity: Int,
  cents_each: Int,
}

error OrderError {
  Empty,
  TooLarge { quantity: Int },
}

fn discount(kind: Kind) -> Int {
  return match kind {
    Kind.Retail => 0,
    Kind.Bulk { percent_off } => percent_off,
  };
}

fn is_valid(order: Order) -> Bool {
  let percent = discount(order.kind);
  return percent >= 0 && percent <= 100 && order.cents_each >= 0 && order.cents_each <= 1000000;
}

pub fn cost(order: Order) -> Int
  errors OrderError
  requires is_valid(order)
  ensures result >= 0
  example cost(Order { kind: Kind.Retail, quantity: 2, cents_each: 50 }) == 100
  example cost(Order { kind: Kind.Retail, quantity: 0, cents_each: 50 }) fails OrderError.Empty
{
  if order.quantity <= 0 {
    fail OrderError.Empty;
  } else if order.quantity > 1000 {
    fail OrderError.TooLarge { quantity: order.quantity };
  }
  return order.quantity * order.cents_each * (100 - discount(order.kind)) / 100;
}

fn total(orders: [Order; 2]) -> Int
  errors OrderError
  requires is_valid(orders[0]) && is_valid(orders[1])
{
  var sum = 0;
  for i in 0..len(orders) {
    sum = sum + cost(orders[i])?;
  }
  return sum;
}

fn sorted(values: [Int; 5]) -> [Int; 5]
  ensures result[0] <= result[4]
{
  var out = values;
  for i in 1..len(out) {
    var k = i;
    while k > 0 && out[k - 1] > out[k] {
      let moved = out[k];
      out[k] = out[k - 1];
      out[k - 1] = moved;
      k = k - 1;
    }
  }
  return out;
}

pub fn main()
  effects Console
{
  var orders = [Order { kind: Kind.Retail, quantity: 3, cents_each: 250 }; 2];
  orders[1].kind = Kind.Bulk { percent_off: 20 };
  let cents = total(orders) catch {
    OrderError.Empty => 0,
    OrderError.TooLarge { quantity } => -quantity,
  };
  print("total");
  print(cents);
  let smallest_first = sorted([5, 3, 9, 1, 7]);
  for i in 0..len(smallest_first) {
    print(smallest_first[i]);
  }
  match orders[1].kind {
    Kind.Retail => {
      print("retail");
    }
    Kind.Bulk { percent_off } => {
      print(percent_off);
    }
  }
}
```

It prints:

```output
total
1350
1
3
5
7
9
20
```

## Differences from Rust that cause mistakes

- There is no `+=`, `as`, `&`, `|`, `^`, `<<`, `::`, `..=`, `const`, `loop`, `impl`, tuple, closure, macro, method or block alone, and no `;` after a `match` statement. Write `x = x + 1;`, `Kind.Retail` and `len(items)`.
- `if` is a statement and gives no value. Assign to a `var` in each branch, or use `match condition { true => a, false => b }`.
- Return a result with `return`: the last expression is not the result.
- A local has no type: `let a = 1;`, never `let a: Int = 1;`.
- Only a `var` and an `edit` parameter can change. Copy another parameter, loop counter or pattern name first: `var rest = amount;`.
- A name cannot be used again while the first one is visible. A local cannot have the name of a function or type: with `fn total`, `let total = ..` is an error. Separate blocks can use the same name. `_` is not a name (`for _ in 0..3` and `let _ = 1;` are errors), and there is no parameter named `result`.
- A pattern binds a field under its own name: `Kind.Bulk { percent_off: p }` is an error, and nothing else with the name `percent_off` can be visible there.
- `print` takes one value and always adds a newline. The function and all its callers need `effects Console`.
- A struct literal needs parentheses in the header of `if`, `while`, `for` and `match`, and directly in a clause: `if p == (Point { x: 1 }) {`. Inside call arguments it does not.
- `Int` is the only integer type, also for an index.
- More reserved words than in Rust: `error effects errors requires ensures example fails debug var fail catch list`.
- There is no `&`, `String` or lifetime, but `read`, `edit` and `take`: see Text.
- Lists come in a later version. Some names are already reserved, so choose others for your functions, types, parameters and locals: `copy push pop insert remove append byte_at to_text swap List Option`. A function or a parameter cannot have the name `old`.

## Types and values

| Type | Values |
| --- | --- |
| `Int` | 64-bit signed: `42`, `-7`. No `_`, hex or suffix. |
| `Float` | 64-bit: `1.0`, `0.25`. No exponent. |
| `Bool` | `true`, `false` |
| `Text` | UTF-8 text: `"done"`. Escapes: `\n`, `\t`, `\r`, `\"` and `\\`. |
| `[T; N]` | Array: `[1, 2, 3]` or `[0; 100]`. `N` is a number, not a name, and at least 1. |
| `struct`, `enum`, `error` | Your own types, with at least one field or variant |

- All values are copied on assignment, in calls and on return, except owned ones: see Text. An `edit` parameter is not copied.
- One type can use at most 1 MiB: 131,072 `Int` or 1,048,576 `Bool`. A type cannot contain itself. Store an index into an array instead.
- A literal names every field with its value: `Point { x: x }`, never `Point { x }`. A variant without fields has no braces.

## Text

A `Text` is **owned**, and so is each array, struct, enum or error type with a text inside. An owned value has one owner and is never copied silently. The compiler frees it.

```vet
fn is_short(read name: Text) -> Bool {
  return len(name) < 5;
}

fn longer(take a: Text, take b: Text) -> Text {
  if len(a) >= len(b) {
    return take a;
  }
  return take b;
}

pub fn main()
  effects Console
{
  let name = to_text(1234);
  let other = copy(name);
  print(is_short(name));
  let best = longer(take name, "ab");
  print(best == other);
}
```

- An owned parameter needs `read`, `take` or `edit` (next section). `read` only looks: the caller keeps the value and writes no word. `take` becomes the owner: the caller writes `take name`, or gives a new value such as a literal or a call.
- To give a variable away, write `take name`, also in `let`, `=`, `return` and `fail`. To keep it, write `copy(name)`. Without a word it is C016.
- After `take name`, the variable is gone (C017) until a `var` gets a new value. In a loop, give it a new value before the next round.
- A `read` parameter cannot be given away. Return `copy(name)`.
- One call cannot look at a variable and take it: `f(name, take name)` is C018.
- `len`, `print`, `==`, `!=` and `copy` only look.
- A field or an element cannot be taken: write `copy(user.name)`. It can get a new value: `user.name = "Ada";`.
- `match state { State.Named { name } => .. }` only looks, so `name` cannot be given away and `state` cannot change in that case. After `match take state`, on a new value and in `catch`, you own `name` and can write `take name`.
- Plain types have no `read`, `take` or `copy`. An owned value cannot be repeated (`[""; 3]`), and there is no index or `match` for texts. Instead of `+`, use `append`.

## Changing a value of the caller

`edit` works for each type, also `Int`, and copies nothing:

```vet
fn add_line(edit out: Text, read line: Text) {
  append(edit out, line);
  append(edit out, "\n");
}

fn next(edit n: Int) -> Int
  requires n < 1000
  example next(edit 4) == 5
{
  n = n + 1;
  return n;
}

pub fn main()
  effects Console
{
  var out = "";
  add_line(edit out, "first");
  var n = 1;
  print(n + next(edit n));
  print(out);
}
```

- The caller writes `edit` before a `var`, an `edit` parameter, or a part of one. In an `example`, it can stand before a value.
- The caller keeps the changes also after an error.
- An `edit` parameter needs a value at each `return`, `fail` and `?`: after `take name`, assign a new one first (C017).
- While a call edits a value, no other argument can edit, take or look at it: `append(edit name, name)` is C018. Plain values are copied first, so `add(edit n, n)` is right. The two sides of `==` follow the same rule. An index cannot edit its own array, and a `match` case cannot edit what its names look at. Two fields never overlap, but two elements always do: pass the array and both indexes.
- A contract cannot use `edit` or `take`. In `ensures`, an `edit` parameter has its new value.

## Expressions

From weak to strong: `||`, `&&`, comparisons, `+ -`, `* / %`, unary `- !`, then calls, `[i]`, `.field`, `?` and `catch`.

- Both sides of an operator have the same type: write `to_float(count) * 1.5`.
- `==` and `!=` compare two values of any type, also arrays, structs and enums. `<`, `<=`, `>` and `>=` work on `Int` and `Float`. Comparisons do not chain: `0 <= i && i < n`.
- `Int` division rounds toward zero, and `%` has the sign of the left side: `-7 / 2` is `-3`, `-7 % 2` is `-1`. `%` works only on `Int`.
- `&&` and `||` skip the right side when the left side decides. All else runs from left to right, and each value is read when its turn comes. An assignment checks the index of its target before it calculates the value.
- `Int` overflow, `Int` division by zero and a bad index stop the program. `1.0 / 0.0` is `inf`.

All built-in functions (there is no `abs`, `min`, `max` or `pow`):

| Function | Result |
| --- | --- |
| `print(x)` | Prints one `Int`, `Float`, `Bool` or text. A `Float` shows a point or an exponent: `1.0`, `1e17`. |
| `len(x)` | `Int`: the elements of an array, or the bytes of a text |
| `copy(x)` | A new owned value with the same content |
| `append(edit a, b)` | No result. Adds the text `b` to the end of the text `a`. |
| `to_text(x)` | `Text` from `Int`, `Float` or `Bool`, as `print` shows it |
| `sqrt(x)` | `Float` from `Float` |
| `to_float(n)` | `Float` from `Int` |
| `to_int(x)` | `Int` from `Float`, without the fraction: `to_int(-2.9)` is `-2` |

## Statements

- `let`, `var`, `x = value;`, `items[i].field = value;`, and calls such as `show(3);`.
- `if`, `else if`, `else` and `while` as in Rust, with a `Bool` condition.
- `for i in low..high { .. }` as in Rust: it counts up and excludes `high`. It cannot loop over elements or count down.
- `break;`, `continue;`, `return value;` and, without a result, `return;`.
- `match` works on `Int`, `Bool`, enums and errors. Patterns are `Type.Variant`, `Type.Variant { field }`, numbers, `true`, `false` and `_`, without ranges or guards. A pattern can leave out fields.
- A `match` statement has a block for each case, without a comma. A `match` value has one expression for each case, with a comma.
- A `match` covers all cases. On `Int` it needs `_`. Put `_` last.

Items are `struct`, `enum`, `error` and `fn`, in any order. Comments are `//` only. `vet run` needs `fn main()` without parameters, result or errors.

## Signatures

Clauses come after the result type, always in this order:

| Clause | Meaning |
| --- | --- |
| `effects Console` | It prints, directly or through a call. |
| `errors A, B` | It can fail with these errors. |
| `requires condition` | True before each call. The caller makes sure of it. |
| `ensures condition` | True after each normal return. `result` is the returned value. |
| `example f(1) == 2` | A call with its expected result. |
| `example f(0) fails A.Empty` | A call with its expected error. |
| `example f(edit 1)` | A call without a result |

You can write several `requires`, `ensures` and `example` lines. Order matters: put `i < len(items)` above a clause that reads `items[i]`. They cannot print, and `requires` and `ensures` cannot call a function that can fail.

A missing `effects` or `errors` means none. An unused one is an error.

`vet check` checks all contracts. Native programs check only those on `pub` functions, and none marked `debug` (`debug requires`, `debug ensures`).

## Errors and bugs

An **error** is an expected failure. A call that can fail needs one of these, and on any other call they give C003:

- `?` passes the error to the caller. The function with the `?` declares the error too.
- `catch { .. }` gives a value of the result type for each error. Cover all variants of all declared errors, or use `_`. A case is one expression, without `return` or `fail`. On a call without a result, each case is such a call too: `E.A => print("empty"),`.

```wrong C006
error StockError {
  Missing,
}

fn take(stock: Int) -> Int
  errors StockError
{
  if stock <= 0 {
    fail StockError.Missing;
  }
  return stock - 1;
}

fn take_two(stock: Int) -> Int
  errors StockError
{
  return take(take(stock)?);
}
```

The last line must be `return take(take(stock)?)?;`.

A **bug** is a broken rule, such as overflow, a bad index or a broken contract. It always stops the run in `vet check`. A native program stops with exit code 101, but checks fewer contracts (see above).

## How to pass `vet check`

`vet check` calls every function alone, also with values that your program never passes:

```wrong R003
fn shelf_count(shelves: [Int; 4], place: Int) -> Int {
  return shelves[place];
}
```

```report
error R003: index 4 is outside an array of length 4
  at        shelf.shelf_count, line 2: shelves[place]
  value     place = 4
  value     len(shelves) = 4
  value     shelves = [0, 0, 0, 0]
  created   shelf.shelf_count, generated input
  blame     shelf_count
  fix       add `requires place >= 0 && place < 4` to `shelf_count`, or check `place` before this access
  replay    vet check shelf.shelf_count --replay r1_52c30004084548
```

If a function is correct only for some inputs, say so with `requires`:

```vet
fn shelf_count(shelves: [Int; 4], place: Int) -> Int
  requires place >= 0 && place < len(shelves)
{
  return shelves[place];
}
```

- Limit numbers that you multiply or add often: `requires n >= 0 && n <= 20`.
- Limit the parameter of a recursion or a long loop, but not a sum that it passes on (R012).
- Each caller must satisfy the `requires`, or it gets R012. Repeat it there, or check the value first.
- For a struct, write a function such as `is_valid` above.

## Reading a report

`at` is the place of the problem. `value` lines show the values there and the generated input. `created` is the place that made the bad value. `blame` is the function to correct, or `caller` when the function in `at` made a bad call. `replay` runs the same input again.

- An **error** must be corrected.
- A **warning** is an overflow that needs a number beyond 32 bits. Ignore it if such numbers never occur.
- A **note** (N codes) means that something was not tested well.

Correct compile errors first: before that, no code runs.

## Commands

| Command | What it does |
| --- | --- |
| `vet check FILE.vet` | Compile errors, examples and generated inputs. It hides what `main` prints. |
| `vet check FILE.FUNCTION` | One function: `vet check shelf.shelf_count` |
| `vet run FILE.vet` | Builds and runs `main`, without generated inputs |
| `vet build FILE.vet -o OUT` | Writes a native program. `--emit-c` writes C text. |
| `vet fmt FILE.vet` | Rewrites the file in the standard layout. `--check` only tests it. |

`vet check` also has `--seed N` for other inputs, `--json` for one JSON object per report and `--jobs N` for fewer cores. Exit codes: 0 success (also with warnings and notes), 1 problems, 2 wrong usage. `vet run` returns the program's exit code. A native bug report goes to stderr, without `created`, `fix` and `replay`.

## Limits

- No lists, no input, no files, no modules.
- `vet check` tries about 250 inputs per function, so it misses rare cases. It does not find bugs that need `nan`, `inf` or a huge `Float`.
- One run in `vet check` stops after 100,000 steps with N001, which is normal for a long `main`.
- `vet check` reports R006 at more than 10,000 nested calls. A native program does it only when its stack is full, and an endless recursion can also run forever there.

## All codes

| Code | Meaning | What to do |
| --- | --- | --- |
| C001 | Syntax | Compare with this text |
| C002 | Unknown name | Correct or declare it |
| C003 | Wrong type | Correct or convert it |
| C004 | `match` or `catch` misses a case | Add it, or `_` |
| C005 | Error not declared | Add it to `errors` |
| C006 | Error not handled | Add `?` or `catch` |
| C007 | Effect not declared | Add `effects Console` |
| C008 | Declared effect or error never used | Remove it |
| C009 | Assignment to a name that cannot change, or `edit` of it | Use `var` |
| C010 | Name already used, or case repeated | Rename or remove it |
| C011 | A path has no `return` | Return on each path |
| C012 | Contract prints, can fail or changes a value | Call another function |
| C013 | Type contains itself, is too large or too deep | Use an index, or a smaller array |
| C014 | Clause in the wrong order | See Signatures |
| C015 | Bad or missing `main` | Write `fn main()` |
| C016 | An owned value would be copied silently | Write `take x` or `copy(x)` |
| C017 | Used after `take`, or an `edit` parameter has no value at a way out | Use `copy(x)` before, or assign a new value |
| C018 | One expression looks at a value and takes or edits it, or a `match` case changes what it looks at | Give `copy(x)`, use two statements, or `match copy(x)` |
| C021 | `read`, `edit` or `take` is missing or wrong | See Text |
| R001 | `Int` overflow | Limit the inputs |
| R002 | `Int` division by zero | Check the divisor |
| R003 | Index out of range | Correct or limit it |
| R004 | `Float` does not fit in an `Int` | Check it before `to_int` |
| R006 | Calls nested too deeply | Correct the end condition |
| R008 | No more memory, only in a native program | Make fewer or smaller texts |
| R012 | `requires` broken | Correct the caller |
| R013 | `ensures` broken | Correct the function |
| R014 | `example` broken | Correct the function or the example |
| N001 | Input did not finish | Correct, limit or ignore the loop |
| N002 | Most inputs broke `requires` | Add an `example` |
| N003 | Slow function, so fewer inputs ran | Ignore it |
