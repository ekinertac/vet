# Vet language reference

Vet is a small, strict language that looks like Rust. A program is one or more `.vet` files. `vet check` finds compile errors, then runs each function with generated inputs. If a feature is not in this text, Vet does not have it.

## A complete program

```vet
// Adds up the orders of a shop.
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

Output:

```output
total
1350
20
```

## Differences from Rust that cause mistakes

- There is no `+=`, `as`, `&`, `^`, `<<`, `::`, `..=`, `loop`, `impl`, lifetime, tuple, closure, macro, method or block alone, and no `;` after a `match` statement. Write `x = x + 1;`, `Kind.Retail` and `len(items)`. Repeat with `while true { .. break; }`.
- `if` is a statement and gives no value. Assign to a `var` in each branch, or use `match condition { true => a, false => b }`.
- Return a result with `return`, not as the last expression.
- A local has no type: `let a = 1;`, never `let a: Int = 1;`.
- Only a `var` and an `edit` parameter can change. Copy another parameter, loop counter or pattern name first: `var rest = amount;`.
- A name cannot be used again while the first one is visible. A local cannot have the name of a function or type: with `fn total`, `let total = ..` is an error. Separate blocks can use the same name. `_` is not a name (`for _ in 0..3` and `let _ = 1;` are errors), and there is no parameter named `result`.
- A pattern binds a field under its own or a new name: `Kind.Bulk { percent_off: p }`.
- `print` takes one value. For two: `write(a); print(b);`. The function and each caller need `effects Console`.
- A struct literal needs parentheses in the header of `if`, `while`, `for` and `match`, and directly in a clause: `if p == (Point { x: 1 }) {`.
- More reserved words than in Rust: `error effects errors requires ensures example fails debug var fail catch list map`.
- Choose other names than these for functions, types, parameters and locals: `write print_error copy push pop insert remove append byte_at to_text swap wait_byte get has List Map Option`. A function or a parameter cannot have the name `old`.

## Types and values

| Type | Values |
| --- | --- |
| `Int` | 64-bit signed: `42`, `-7`. No `_`, hex or suffix. A character is a number: `'a'` is `97`. Also `'é'`, `'\n'`, `'\''`. |
| `Float` | 64-bit: `1.0`, `0.25`. No exponent. |
| `Bool` | `true`, `false` |
| `Text` | UTF-8 text: `"done"`. Escapes: `\n`, `\t`, `\r`, `\"` and `\\`. |
| `[T; N]` | Array: `[1, 2, 3]` or `[0; 100]`. `N` is a number or a constant, and at least 1. |
| `List<T>` | Elements of one type, any number: `list [1, 2]`, or `list [0; n]` for `n` zeros. Empty: `list<Int> []`. |
| `Map<K, V>` | A value for each key: `map ["a": 1]` |
| `Option<T>` | A built-in enum: `Option.None` or `Option.Some { value: x }` |
| `struct`, `enum`, `error` | Your own types, with at least one field or variant |

- All values are copied on assignment, in calls and on return, except owned ones: see Text.
- One type can use at most 1 MiB: 131,072 `Int` or 1,048,576 `Bool`. A type cannot contain itself. Keep the values in a list and store an index.
- A literal names every field with its value: `Point { x: x }`, never `Point { x }`. A variant without fields has no braces.
- `Option.None`, `list []` and `map []` get their type from their parameter, result, field, variable or the left side of `==`. Elsewhere, write `Option<Int>.None` or `list<Int> []`.

## Int with a limit

```vet
type Month = Int where self >= 1 && self <= 12;

fn next(month: Month) -> Month {
  let n = month + 1;
  return match n {
    13 => 1,
    _ => n,
  };
}
```

- The limit uses `self`, literals, constants and operators, no calls.
- A `Month` is read as an `Int`, and a calculation gives an `Int`. An `Int` becomes a `Month` where one is stored, passed or returned, or with `Month(n)`. Outside the limit that is R019, and C003 for a literal.
- A number from an input can be outside. `Month.from(n)` gives an `Option<Month>`: `match Month.from(n) { Option.Some { value } => value, Option.None => fail InputError.BadMonth }`.
- After `var m = month;`, `m = m + 1` is checked. To calculate freely: `var n = Int(month);`.
- For another limited type, write `Month(day)`. `month == day` is an error: write `Int(month) == Int(day)`. An `edit` parameter takes only its own type. `List<Month>` is no `List<Int>`: copy it in a loop.
- `vet check` generates only values inside the limit.
- The limit decides the memory: as a field, element, key or value of a map, it needs 1, 2, 4 or 8 bytes. A `List` of numbers from 0 to 255 needs one byte for each.

## Types with type parameters

```vet
struct Pair<A, B> {
  first: A,
  second: B,
}

enum Reply<T> {
  Missing,
  Found { value: T },
}

fn lookup(id: Int) -> Reply<Pair<Int, Text>> {
  if id != 7 {
    return Reply.Missing;
  }
  return Reply.Found { value: Pair { first: id, second: "Ada" } };
}
```

- Each type parameter is only a name, and a field uses it. An `error` has none.
- A value gets its types from its position, or else from its fields, from the first field to the last: `Pair { first: 1, second: 2.5 }`. If these do not give all types, write them: `Reply<Int>.Missing`, `Pair<Int, Bool> { first: 1, second: true }`. A pattern has none: `Reply.Found { value }`.

## Text

A `Text`, `List` or `Map` is **owned**, and so is each type with one inside. It has one owner and is never copied silently.

```vet
fn is_short(read name: Text) -> Bool {
  return len(name) < 5;
}

fn longer(take a: Text, take b: Text) -> Text {
  if len(a) >= len(b) {
    return a;
  }
  return b;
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

- An owned parameter needs `read`, `take` or `edit`. `read` only looks: the caller keeps the value and writes no word. `take` becomes the owner: the caller writes `take name`, or gives a new value such as a literal or a call.
- `let` and `=` also need `take name`, or `copy(name)` to keep the variable. Without a word it is C016. Only `return name;` and `fail name;` need no `take`.
- After `take name`, the variable is gone (C017) until a `var` gets a new value, also in the next round of a loop.
- `t[from..to]` is a **part**: its bytes or elements `from` to `to - 1`, not copied. A part of an array is a list: `board[0..len(board)]`. It works where a value is only looked at, also as a `read` argument. To keep it, write `copy(t[0..2])`. A cut inside a character is R007, so test for the start `p` like this: `t == p || len(p) < len(t) && byte_at(t, len(p)) / 64 != 2 && t[0..len(p)] == p`.
- `for x in items { .. }` goes over a list, an array, a part, or the characters of a text. `items` cannot change in the loop (C018), and an owned `x` only looks. To change elements, use `for i in 0..len(items)`. A character has 1 to 4 bytes: for byte positions, use `byte_at(t, i)`.
- After `take user.name`, only the other fields can be used, until `user.name = "Ada";`. An element cannot be taken: use `copy(users[0])`, or `remove` for a list or map.
- `match state { State.Named { name } => .. }` only looks, so `name` cannot be given away and `state` cannot change in that case. After `match take state`, on a new value and in `catch`, you own `name` and can write `take name`: `match take o { Option.Some { value } => take value, Option.None => "" }`. The other way is `Option.Some { value: take t }`.
- Plain types have no `read`, `take` or `copy`. An owned value cannot be repeated (`[""; 3]`, `list [""; n]`): write each element, or `push` to a list in a loop. Instead of `t[i]` and `+`, use `byte_at` and `append`.

## Changing a value of the caller

`edit` works for each type, also `Int`, and copies nothing:

```vet
fn add_line(edit out: Text, read line: Text) {
  append(edit out, line);
  append(edit out, "\n");
}

fn next(edit n: Int) -> Int
  requires n < 1000
  ensures n == old(n) + 1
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
- After `let kept = take name;`, an `edit` parameter needs a new value before each `return`, `fail` and `?` (C017).
- While a call edits or takes a value, no other argument can use it: `append(edit name, name)` and `f(name, take name)` are C018. Plain values and nested calls with `edit` come first, so `add(edit n, n)` and `push(edit items, remove(edit items, 0))` are right, but not `add(edit a[0], next(edit a[1]))`. `==` has the same rule. A `match` case cannot edit what its names look at. Two fields never overlap, but two elements or parts always do: use `swap`, or pass the whole and both indexes.
- A contract cannot use `edit` or `take`. In `ensures`, an `edit` parameter has its new value, and `old(..)` gives a value from before the body, also of a `take` parameter: `len(items) == old(len(items)) + 1`, `old(copy(name))`. It is always calculated, so `&&` does not protect `old(items[0])`.

Only an `edit` parameter can have the type `[T]`. It takes a list, an array or a part of one, and changes the elements in place:

```vet
fn sort<T>(edit items: [T])
  where T: Order
  ensures len(items) == 0 || items[0] <= old(copy(items))[0]
  example sort(edit list [3, 1, 2])
{
  if len(items) < 2 {
    return;
  }
  let last = len(items) - 1;
  swap(edit items, last / 2, last);
  var p = 0;
  for i in 0..last {
    if items[i] < items[last] {
      swap(edit items, i, p);
      p = p + 1;
    }
  }
  swap(edit items, p, last);
  sort(edit items[0..p]);
  sort(edit items[p + 1..len(items)]);
}
```

- The caller writes `sort(edit scores)` or `sort(edit scores[2..5])`. Inside, `items` starts at 0 and works like a list with a fixed length: `push`, `pop`, `insert`, `remove` and `items = ..` are C021 and need `edit items: List<T>`.

## Maps

```vet
fn count_words(read words: List<Text>) -> Map<Text, Int>
  example count_words(list ["a", "b", "a"]) == map ["a": 2, "b": 1]
{
  var counts = map<Text, Int> [];
  for word in words {
    if has(counts, word) {
      counts[word] = counts[word] + 1;
    } else {
      insert(edit counts, copy(word), 1);
    }
  }
  return counts;
}
```

- A key is an `Int` (also with a limit), `Bool`, `Text`, enum without fields, or struct of these. A type parameter can only be the value.
- A missing key is R018 in `m[key]`, also in `m[key] = 1`: use `insert`. Else `m[key]` works as `xs[i]`: `push(edit m[key], x)`.
- `insert` keeps its key, so an owned one needs `copy(word)`. The others only look: `has(m, line[0..2])`.
- An owned value from `get` only looks, and `m` cannot change meanwhile (C018). Otherwise: `match copy(get(m, key))`.
- `for key in m` goes in the order of adding. The loop can change `m[key]`, but to add or remove keys, loop over `copy(m)`. There is no `for key, value in m`.
- `==` ignores the order.

## Functions with type parameters

```vet
fn first_or<T>(read items: List<T>, take other: T) -> T
  example first_or(list [4, 5], 0) == 4
  example first_or(list<Text> [], "none") == "none"
{
  if len(items) == 0 {
    return other;
  }
  return copy(items[0]);
}

fn sorted<T>(read items: List<T>) -> List<T>
  where T: Order
  example sorted(list [3, 1, 2]) == list [1, 2, 3]
{
  var out = list<T> [];
  for item in items {
    var i = len(out);
    while i > 0 && item < out[i - 1] {
      i = i - 1;
    }
    insert(edit out, i, copy(item));
  }
  return out;
}
```

- A call names no types: `first_or(words, "none")`. The arguments give them, so a parameter must use each type parameter.
- In the body, `T` is always owned, also for an `Int`. So `x: T` needs `read`, `edit` or `take`, and a value needs `take` or `copy`.
- The body can move, copy and drop a `T`, but not print it. To compare, write `where T: Equal` for `==`, or `where T: Order` for `<` and `==`. For two: `where K: Equal, V: Order`.
- Each type has `Equal`. Only `Int` (also with a limit), `Float` and `Text` have `Order`. A caller with its own `T` needs the same `where` (C020).
- An `example` uses real types. The generated inputs of `vet check` have `Int` for each type parameter.

## Expressions

- Both sides of an operator have the same type: write `to_float(count) * 1.5`.
- `==` and `!=` compare two values of any type, also arrays, structs and enums. `<`, `<=`, `>` and `>=` work on `Int`, `Float` and `Text`, which compares byte by byte: `"B" < "a"`. With `nan`, only `!=` is true.
- `Int` division rounds toward zero, and `%` has the sign of the left side: `-7 / 2` is `-3`, `-7 % 2` is `-1`. `%` works only on `Int`.
- `&&` and `||` skip the right side when the left side decides. All else runs from left to right, and each value is read when its turn comes. An assignment checks the index of its target before it calculates the value.

All built-in functions (no `abs`, `min`, `max` or `pow`):

| Function | Result |
| --- | --- |
| `print(x)` | A line with one `Int`, `Float`, `Bool` or text. A `Float` shows as `1.0` or `1e17`. |
| `write(x)` | As `print`, without a newline |
| `print_error(x)` | As `print`, on stderr |
| `len(x)` | `Int`: the elements of an array or list, the keys of a map, or the bytes of a text |
| `byte_at(t, i)` | `Int`: the byte at position `i` of a text |
| `copy(x)` | A new owned value with the same content |
| `append(edit a, b)` | No result. Adds the text `b` to the end of `a`. |
| `push(edit x, y)` | No result. Adds the element `y` to the end of a list, or the character with the number `y` to a text. |
| `pop(edit xs)` | `Option<T>`: takes the last element out of a list |
| `insert(edit xs, i, y)` | No result. `y` becomes element `i`, from 0 to `len(xs)`. |
| `remove(edit xs, i)` | `T`: takes element `i` out. The next ones move. |
| `has(m, k)` | `Bool`: the map has the key `k` |
| `get(m, k)` | `Option<V>`: the value of `k` |
| `insert(edit m, k, v)` | No result. Adds `k` at the end, or replaces its value. |
| `remove(edit m, k)` | `Option<V>`: takes the key and its value out |
| `swap(edit xs, i, j)` | No result. Elements `i` and `j` of a list or array change places. |
| `wait_byte(edit left)` | `Option<Int>`: the next byte of the standard input |
| `to_text(x)` | `Text` from `Int`, `Float` or `Bool`, as in `print` |
| `sqrt(x)` | `Float` from `Float` |
| `to_float(n)` | `Float` from `Int` |
| `to_int(x)` | `Int` from `Float`, without the fraction: `to_int(-2.9)` is `-2` |

## Statements

- `if`, `while`, `for i in low..high { .. }`, `break;`, `continue;` and `return;` work as in Rust. `for` cannot count down.
- `match` works on `Int`, `Bool`, texts, enums and errors. Patterns are `Type.Variant`, `Type.Variant { field }`, numbers, characters, texts, constants, `true`, `false` and `_`, without ranges or guards. A pattern can leave out fields. `Kind.Int | Kind.Float => true,` is one case for both, and gives no names.
- In a `match` statement, each case is a block without a comma. In a `match` value, it is one expression or `fail` with a comma: `Option.None => fail E.Empty,`.
- A `match` covers all cases, on `Int` and texts with `_`.

`const MAX_SIZE = 4 * 1024;` stands outside of functions and names a number, `Bool` or text. It has capital letters and no type. The value is a literal, or arithmetic with literals and constants.

## Several files

```file money.vet
pub const MOST = 1000;

pub error MoneyError {
  TooMuch { cents: Int },
}

pub struct Price {
  cents: Int,
}

pub fn checked(price: Price) -> Price
  errors MoneyError
{
  if price.cents > MOST {
    fail MoneyError.TooMuch { cents: price.cents };
  }
  return price;
}
```

```file tools/lists.vet
pub fn last<T>(read items: List<T>) -> T
  requires len(items) > 0
{
  return copy(items[len(items) - 1]);
}
```

```file main.vet
use money;
use tools/lists;

pub fn main()
  effects Console
{
  let prices = list [money.Price { cents: money.MOST + 1 }];
  let price = money.checked(lists.last(prices)) catch {
    money.MoneyError.TooMuch { cents } => money.Price { cents: cents / 2 },
  };
  print(price.cents);
}
```

```output
500
```

- `use` lines come first in a file, one for each file. The path begins at the folder of this file, without `.vet` or quotes: `use ../common/ids;`. File names have only small letters, digits and `_`.
- Always write the last part of the path before a name, also in patterns and contracts: `lists.last(..)`. No other name can be equal to it: `use old/money as old_money;`.
- Other files see only what is `pub` (C023). To use something, its signature or fields and its `requires` must name only `pub` things too.
- A file passes nothing on: to write a name of `money`, a file needs its own `use money;`.
- Two files cannot use each other (C022). Move what both need into a third one.
- `vet check main.vet` checks all three files, and `vet check tools/lists.last` one function. After a changed signature, check the start file.
- Examples give inputs only to functions of their own file, so each used file needs its own.

## Arguments, input and exit code

The full form of `main`:

```vet
pub fn main(read args: List<Text>, read input: Text) -> Int
  effects Console
  example main(list ["-c"], "ab") == 0 prints "2\n"
{
  if len(args) != 1 || args[0] != "-c" {
    print_error("usage: count -c");
    return 1;
  }
  print(len(input));
  return 0;
}
```

- `args` has no program name. `input` is the whole standard input, so a program with `wait_byte` cannot have it.
- The exit code is 0 to 255, but 101 means a bug.
- `main` has no `errors`: `return run(args, input) catch { UsageError.Unknown => 1 };`
- With parameters it has no `requires`: anything can come. Use `if`.
- Only an `example` of `main` can have `prints` and then `prints_error`, for stderr: `== 1 prints "" prints_error "usage: count -c\n"`. Each is the complete output as one literal, from the requirement, never from your program's output. Unstated output is not compared. Without `== N`, `prints` wants exit code 0.

## Keys and time

Counts the bytes that come in 5 seconds:

```vet
fn main()
  effects Console
{
  var left = 5000;
  var count = 0;
  while wait_byte(edit left) != Option.None {
    count = count + 1;
  }
  print(count);
}
```

- It waits at most `left` milliseconds and subtracts the time that passed from `left`. After `Option.None`, `left == 0` means no byte came in time, and `left > 0` means the input has ended: stop the loop then.
- A terminal gives single keys without an echo. At its end, the program sets the terminal back, but not after `kill -9`. Enter is 10, an arrow is 27, 91 and 65 to 68.
- `vet check` gives some bytes and then the end: `wait_byte = 27 '[' 'A' (500 ms) 'q' end`. It seldom finds a bug that needs several certain keys in order. In an `example`, the input has ended.

## Signatures

Clauses come after the result type, in this order:

| Clause | Meaning |
| --- | --- |
| `where T: Order` | What a type parameter can do |
| `effects Console` | It prints, maybe through a call. |
| `errors A, B` | It can fail with these errors. |
| `requires condition` | True before each call. The caller makes sure of it. |
| `ensures condition` | True after each normal return. `result` is the returned value. |
| `example f(1) == 2` | A call with its expected result. |
| `example f(0) fails A.Empty` | A call with its expected error: only the variant, without fields. |
| `example f(edit 1)` | A call without a result |

You can write several `requires`, `ensures` and `example` lines. Put `i < len(items)` above a clause that reads `items[i]`. Only an `example` of `main` can print, and `requires` and `ensures` cannot call a function that can fail.

An unused `effects` or `errors` is an error.

`vet check` checks all contracts. Native programs check only those on `pub` functions, and none marked `debug` (`debug requires`, `debug ensures`).

## Errors and bugs

An **error** is an expected failure. A call that can fail needs one of these, and on any other call they give C003:

- `?` passes the error to the caller. The function with the `?` declares the error too. Each call needs its own: `take_one(take_one(stock)?)?`.
- `catch { .. }` gives a value of the result type for each error. Cover all variants of all declared errors, or use `_`. A case is one expression or a `fail`, without `return`. On a call without a result, each case is such a call too: `E.A => print("empty"),`.

A **bug** is a broken rule, such as overflow, a bad index or a broken contract. It always stops the run in `vet check`. A native program stops with exit code 101.

## How to pass `vet check`

`vet check` calls every function alone, also with values that your program never passes:

```wrong R003
fn shelf_count(shelves: [Int; 4], place: Int) -> Int {
  return shelves[place];
}
```

This gives R003 with `place = 4`. If only some inputs are right, say so with `requires`:

```vet
fn shelf_count(shelves: [Int; 4], place: Int) -> Int
  requires place >= 0 && place < len(shelves)
{
  return shelves[place];
}
```

- Limit numbers that you multiply or add often: `requires n >= 0 && n <= 20`.
- Limit the parameter of a recursion or a long loop, but not a sum that it passes on (R012).
- Each caller must satisfy the `requires`, or it gets R012: repeat it there, or check first.

## Reading a report

`at` is the place of the problem. `value` lines show the values there and the generated input. `created` is the place that made the bad value. `blame` is the function to correct, or `caller` when the function in `at` made a bad call. `fix` says what to change. `replay` runs the same input again.

A **warning** is an overflow that needs a number beyond 32 bits. Ignore it if such numbers never occur.

## Commands

| Command | What it does |
| --- | --- |
| `vet check FILE.vet` | Compile errors, examples and generated inputs. It hides all output. |
| `vet check FILE.FUNCTION` | One function: `vet check shelf.shelf_count` |
| `vet run FILE.vet -l x` | Runs `main` with the arguments `-l` and `x`. For long calculations: `vet run --release FILE.vet` |
| `vet build FILE.vet -o OUT` | Writes a native program |
| `vet fmt FILE.vet` | Rewrites the file in the standard layout |

Exit codes: 0 success (also with warnings and notes), 1 problems, 2 wrong usage. `vet run` returns that of the program.

## Limits

- `vet check` tries about 250 inputs per function, so it misses rare cases, and bugs that need `nan`, `inf` or a huge `Float`.
- A text that only a caller names is seldom tried: add an `example` with it.
- One run in `vet check` stops after 100,000 steps with N001, which is normal for a long `main`.
- `vet check` reports R006 at more than 10,000 nested calls.

## All codes

| Code | Meaning |
| --- | --- |
| C001 | Syntax |
| C002 | Unknown name, or `old` outside `ensures` |
| C003 | Wrong type |
| C004 | `match` or `catch` misses a case |
| C005 | Error not declared |
| C006 | Error not handled |
| C007 | Effect not declared |
| C008 | Effect, error or `use` line not needed |
| C009 | A name changes that is no `var` and no `edit` parameter |
| C010 | Name already used, or case repeated |
| C011 | A path has no `return` |
| C012 | Contract prints, can fail or changes a value. Call another function. |
| C013 | Type or constant contains itself, is too large or too deep, or grows with each call |
| C014 | Clause or `use` line in the wrong order |
| C015 | Bad or missing `main` |
| C016 | An owned value would be copied silently |
| C017 | Used after `take`, or an `edit` parameter has no value at a way out |
| C018 | A value is taken or edited while something else uses it |
| C019 | The type of a value such as `Option.None` or `list []` is not known, or no field or parameter uses a type parameter |
| C020 | A type has no `Equal` or `Order` |
| C021 | `read`, `edit` or `take` is missing or wrong |
| C022 | File not found, or files use each other in a circle |
| C023 | Not `pub` |
| R001 | `Int` overflow |
| R002 | `Int` division by zero |
| R003, R018 | Index or part out of range, key missing |
| R004 | `Float` does not fit in an `Int` |
| R006 | Calls nested too deeply |
| R007 | A part cuts a character |
| R008 | No more memory, only in a native program |
| R009 | `list [x; n]` with `n` below 0 |
| R010 | `push` of a number that is no character |
| R012 | `requires` broken |
| R013 | `ensures` broken |
| R014 | `example` broken |
| R015 | Exit code outside 0 to 255 |
| R016 | Argument or input not UTF-8 |
| R017 | `wait_byte` with `left` below 0 |
| R019 | Number outside the limit of its type |
| N001 | Input did not finish. Correct, limit or ignore the loop. |
| N002 | Most inputs broke `requires`. Add an `example`. |
| N003 | Slow function, so fewer inputs ran. Ignore it. |
