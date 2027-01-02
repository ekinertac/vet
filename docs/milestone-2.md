# Milestone 2: memory

Status: approved 2026-12-29. It extends [design.md](design.md). The plan of a part can still change details, such as names of functions, and says so.

## Goal

Vet can hold a real program: its own lexer and formatter. That needs text, lists, maps and several files, without a garbage collector and without lifetime syntax.

## Parts, in this order

1. **Faster tools** (approved in design.md): `vet check` on all cores, remembered results, a quick build. Also a correction: `vet run` must end the program that it started when it is stopped itself.
2. **Ownership, lists, text and generics.**
3. **Maps, value limits as types, and several files.**
4. **The port:** the lexer and the formatter in Vet, linked into the Rust compiler as a C library.

Each part has its own plan and works before the next one starts.

## Ownership

The main idea: **a borrow exists only during a call.** A reference cannot be stored in a struct, kept in a variable or returned. So no lifetime question can come up, and the messages stay simple.

- **Plain values** are copied, as today: `Int`, `Float`, `Bool`, and structs, enums and arrays that hold only plain values.
- **Owned values** are `Text`, `List`, `Map`, and every type that holds one of them. They are never copied silently.
- A parameter with an owned type states its mode:

```text
fn total(read prices: List<Int>) -> Int
fn add_price(edit prices: List<Int>, price: Int)
fn archive(take prices: List<Int>) -> Report
```

- `read` can look. `edit` can change the value of the caller. `take` becomes the owner.
- `edit` is also allowed for plain types, so a function can change a large array without a copy.
- The call repeats `edit` and `take`, so a reader sees what can change: `add_price(edit prices, 5);`.
- Anywhere else, an owned value needs `take x` or `copy(x)`: `let old = copy(prices);`. After `take x`, the name `x` cannot be used until it gets a new value.
- In one call, an `edit` argument cannot overlap another argument. Two different fields of a struct are fine. Two elements of one list are not, so there is `swap(edit prices, i, j)`.
- A part of a list or text can be passed to a `read` or `edit` parameter: `total(prices[2..5])`. It is not copied.
- Memory is freed when the owner ends. There is no code that runs at that moment.

**The price:** a function cannot return a view into a list. It returns an index, a range or a copy. This costs some speed in some programs.

**Why this way.** We compared two ways and chose the first one:

| | Borrows only during a call (chosen) | Borrows can also be returned and stored |
| --- | --- | --- |
| Rules for an agent | few, each error is local to one call | more, an error can come from a line far away |
| Compiler | simple, also easy to port | much larger, and mistakes in it are memory bugs |
| Speed | some extra copies or index checks | the best possible |
| Later | returned views can be added without breaking programs | rules cannot be removed again |

The port does not need returned views. A token holds its position in the text, and the formatter adds to one text:

```text
struct Token {
  kind: Kind,
  start: Int,
  end: Int,
}

fn is_word(read source: Text, token: Token, read word: Text) -> Bool
{
  return source[token.start..token.end] == word;
}

fn write_token(edit out: Text, read source: Text, token: Token)
{
  append(edit out, source[token.start..token.end]);
}
```

## Lists and text

- `List<T>` grows. `[1, 2, 3]` stays a fixed array, and `list [1, 2, 3]` makes a list.
- Built-in functions, no methods: `len`, `push`, `pop`, `insert`, `remove`, `swap`, `copy`.
- A bad index is R003, as for arrays. `pop` and similar functions return an `Option`.
- `Option<T>` is a built-in enum with `Some { value }` and `None`. There is no null.
- `Text` is always valid UTF-8. Positions count bytes. A cut inside a character is a bug with its own code.
- `byte_at(text, i)` gives an `Int`. `'a'` is the number of that character. `for c in text` gives the characters.
- `append(edit text, other)` grows a text. `to_text(value)` makes one from a number.

## Generics

- `fn first<T>(read items: List<T>) -> Option<Int>`. Each used type gets its own machine code, as in Rust.
- Two built-in abilities: `where T: Equal` and `where T: Order`. There are no user-defined traits in this milestone.

## Maps

- `Map<K, V>` keeps the order in which keys were added, so a program prints the same in the interpreter and in native code, on every computer.
- Keys are `Int`, `Bool`, `Text`, enums without payload, and structs of these.
- `get` returns an `Option`. `m[key]` needs a key that is there: a missing one is a bug with its own code, also in `m[key] = value`. Only `insert` adds a key.
- A loop goes over the keys. It can change the values, but not add or remove keys.

## Value limits as types

```text
type Month = Int where self >= 1 && self <= 12;
```

- `Int` stays the only number type. A `Month` is read as an `Int` everywhere, and the result of arithmetic is an `Int`.
- An `Int` becomes a `Month` by itself where one is stored, passed or returned, and is checked there, in every build. `Month(n)` does the same. A value outside the limit is the bug R019, and for a literal it is a compile error.
- `Month.from(n)` asks whether a number is inside. It gives an `Option<Month>`, never stops, and is for a number from an input, which can be any one. Without it, a program repeats the condition by hand, and the copy gets wrong when the limit changes. `Month(n)` stays for a number that must be inside. For a function that asks, `vet check` makes inputs for both answers. `from` is no reserved word.
- The condition has `self`, literals, constants, arithmetic, comparisons, `&&`, `||` and `!`, and no calls. An overflow or a division by zero in it counts as outside. A limit that no number fulfills is a compile error. So is one for which `vet check` finds no number: it then needs a range.
- A `Month` where a `Day` is expected is a mistake, and so is `month < day`. `Day(month)` and `Int(month)` say what is meant.
- `List<Month>` and `List<Int>` are different types, and an `edit` parameter takes only its own type. Else a number could get into a `Month` without a check.
- A variable keeps the type of its first value. After `var m = date.month;`, `m = m + 1` is checked, and the report says why. `var m = Int(date.month);` has no limit.
- The blame is as for a contract: the caller for an argument, and the function that stores the value for all else.
- Generated inputs always follow the limit, so fewer `requires` are needed. They have the ends of the range, the numbers next to them, the literals of the function and random numbers inside.
- The range decides the memory. A field, an element, and a key or value of a map have the smallest of 1, 2, 4 and 8 bytes that holds the lowest and the highest number, with a sign only if the lowest is below 0. Variables, parameters and results keep 64 bits. No program can see the size. The number of a variant has one byte up to 256 variants, and the fields of a struct are sorted in memory so that the gaps between them are as small as possible.
- Without `where`, `type Id = Int;` is refused. It would check nothing, and a reader would expect that it does.

## Several files

- `use lexer;` at the top reads `lexer.vet` in the same folder. Its `pub` items are used as `lexer.next(...)`.
- Files cannot use each other in a circle.

## What `vet check` does with all this

- It generates texts and lists of different lengths, with empty ones and equal elements, and shrinks them.
- It generates maps too. A key that the function gets is in the map in about half of the inputs, because independent keys are almost never equal.
- `created` still names the operation that made a wrong value, also inside a list.
- It reports a program that uses more than a fixed amount of memory as "not finished".

## How we measure milestone 2

- The ported lexer and formatter give the same output as the Rust version for every `.vet` file and 10,000 broken variants.
- We record each bug of the port: found by the compiler, by `vet check`, only by the comparison with Rust, or later.
- `vet check` is at least 3 times faster with 4 fast cores, with identical output.
- The speed of a program with lists and text is within 25 percent of Rust. The sieve is within 10 percent, because a list part is checked once.

## Not in this milestone

Closures, user-defined traits, methods, threads, files and input, and text formatting beyond `to_text`.
