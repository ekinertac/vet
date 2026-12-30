// Tests for values that own memory: programs that move, copy, look at and free them
// must do the same in both engines, and native programs must free everything once. The
// first parts are about texts, and the next one is about `List<T>`, whose elements also
// move when the list grows. The last one is about parts `xs[a..b]` and loops over
// elements, which look into memory of somebody else.
//
// Uses `tests/common`. Two tools find memory errors here: `VET_COUNT` makes a native
// program that loses memory exit with 102, and `VET_CFLAGS` with the sanitizers finds
// memory that is used or freed after its end:
//
//   VET_CFLAGS="-fsanitize=undefined,address -fno-sanitize-recover=all" cargo test --test lists
//
// - A literal owns no memory in C, so these programs make their texts with `to_text`
//   or `copy`, or the tools could not see a mistake.
// - A program that stops with a bug does not free its memory, so the interesting ways
//   end normally.
// - Names such as H2a and N5 are rows of the tables in `docs/plan-ownership.md`.
// `tests/ownership.rs` has the programs that the checker refuses, and random ones.

mod common;

use common::*;
use vet::emit_c::emit_c;
use vet::interp::{call, call_counted, Limits, Outcome};
use vet::lexer::Source;
use vet::report::Created;
use vet::stack::on_big_stack;
use vet::value::{Chars, Items, Value, NOWHERE};

/// Functions that most programs here use.
const TOOLS: &str = "\
pub error E {
  Stop { at: Int },
}

fn make_text(n: Int) -> Text {
  return to_text(n);
}

fn eat(take t: Text) -> Int {
  return len(t);
}

fn show(read t: Text) -> Int {
  return len(t);
}

fn same(take t: Text) -> Text {
  return t;
}

fn both(take a: Text, take b: Text) -> Int {
  return len(a) * 10 + len(b);
}

fn risky(n: Int) -> Text
  errors E
{
  if n > 2 {
    fail E.Stop { at: n };
  }
  return to_text(n * 100);
}

";

/// Output of a program that ends normally in both engines. It has the functions of
/// `TOOLS`, then `functions`, then `main` with this body.
fn prints(name: &str, functions: &str, body: &str) -> String {
    let (out, err) = assert_same(name, &format!("{TOOLS}{functions}{}", main_with(body)));
    assert_eq!(err, "", "{name}");
    out
}

#[test]
fn text_moves_and_copies() {
    let out = prints(
        "moves",
        "fn swap_them(take a: Text, take b: Text) -> Text {\n  var x = take a;\n  var y = take b;\n  let z = take x;\n  x = take y;\n  y = take z;\n  print_two(x, y);\n  return x;\n}\n\
         fn print_two(read a: Text, read b: Text)\n  effects Console\n{\n  print(a);\n  print(b);\n}\n"
            .replace("-> Text {\n  var x", "-> Text\n  effects Console\n{\n  var x")
            .as_str(),
        "  let a = to_text(12);\n  let b = copy(a);\n  print(a);\n  let c = take a;\n  print(b);\n  print(c);\n  \
         print(swap_them(take b, to_text(3.5)));\n  print(same(same(copy(c))));\n  var d = to_text(true);\n  d = copy(d);\n  \
         d = same(take d);\n  d = take d;\n  print(d);\n  d = \"literal\";\n  print(d);\n  d = to_text(-7);\n  print(len(d));\n  \
         print(copy(\"é\"));\n  print(len(\"é\"));\n  print(len(copy(\"\")));\n  print(c);",
    );
    assert_eq!(out, "12\n12\n12\n3.5\n12\n3.5\n12\ntrue\nliteral\n2\né\n2\n0\n12\n");
}

/// One function that leaves in each way, with a variable of the function, one of the
/// loop, and one that is gone on some ways.
#[test]
fn text_is_freed_on_every_way_out() {
    let ways = "fn ways(way: Int) -> Text\n  errors E\n{\n  let kept = to_text(way);\n  let given = to_text(way + 50);\n  var n = 0;\n  \
        while n < 3 {\n    n = n + 1;\n    let inner = to_text(n * 1000);\n    if way == 1 {\n      return inner;\n    }\n    \
        if way == 2 {\n      fail E.Stop { at: len(inner) };\n    }\n    if way == 3 {\n      let got = risky(n + 1)?;\n      n = n + len(got) - 3;\n    }\n    \
        if way == 4 {\n      let late = copy(inner);\n      n = n + show(late);\n      break;\n    }\n    if way == 5 {\n      let late = copy(inner);\n      \
        if show(late) == 4 {\n        continue;\n      }\n    }\n    n = n + eat(take inner) - 4;\n  }\n  \
        if n > 2 && way != 6 {\n    n = n + eat(take given);\n  }\n  return to_text(n + len(kept));\n}\n";
    let out = prints(
        "ways",
        ways,
        "  for way in 0..7 {\n    let t = ways(way) catch {\n      E.Stop { at } => to_text(at),\n    };\n    print(t);\n  }",
    );
    // Way 3 fails at the second round, with 3.
    assert_eq!(out, "6\n1000\n4\n3\n8\n6\n4\n");
}

/// The variable is gone before the loop, so a round that gave it a value frees it at
/// its end, and also at a `continue`.
#[test]
fn a_value_from_a_round_ends_with_it() {
    let start = "  var t = make_text(1);\n  print(eat(take t));\n  for i in 0..3 {\n    t = make_text(i);\n";
    assert_eq!(prints("round-end", "", &format!("{start}    print(t);\n  }}")), "1\n0\n1\n2\n");
    let body = format!("{start}    if i < 5 {{\n      continue;\n    }}\n    print(t);\n  }}");
    assert_eq!(prints("round-continue", "", &body), "1\n");
}

#[test]
fn text_is_freed_with_ensures() {
    let checked = "pub fn checked(take t: Text, way: Int) -> Text\n  errors E\n  ensures len(result) == len(to_text(way)) || result == copy(result)\n{\n  \
        let other = to_text(way);\n  if way == 1 {\n    return t;\n  }\n  if way == 2 {\n    return risky(way)?;\n  }\n  if way == 3 {\n    return risky(way)?;\n  }\n  \
        return other;\n}\n\
        pub fn quiet(take t: Text, way: Int)\n  ensures way < 5\n{\n  if way == 1 {\n    return;\n  }\n  let gone = take t;\n}\n";
    let out = prints(
        "ensures",
        checked,
        "  for way in 0..4 {\n    print(checked(to_text(77), way) catch {\n      E.Stop { at } => to_text(at + 1000),\n    });\n    quiet(to_text(way), way);\n  }",
    );
    assert_eq!(out, "0\n77\n200\n1003\n");
}

#[test]
fn temporaries_in_conditions() {
    let out = prints(
        "conditions",
        "fn is_ok(read t: Text) -> Bool {\n  return len(t) > 1;\n}\n",
        "  var n = 0;\n  while len(make_text(n)) < 2 {\n    n = n + 3;\n    if len(make_text(n)) == 1 && is_ok(make_text(n + 5)) {\n      continue;\n    }\n    \
         if n > 100 {\n      break;\n    }\n  }\n  print(n);\n  if is_ok(make_text(5)) || is_ok(make_text(55)) {\n    print(1);\n  } else if is_ok(make_text(7)) {\n    print(2);\n  }\n  \
         if is_ok(make_text(5)) {\n    print(3);\n  } else if is_ok(make_text(77)) {\n    print(4);\n  }\n  \
         for i in len(make_text(1))..len(make_text(1000)) {\n    if i == 2 {\n      continue;\n    }\n    print(i);\n  }\n  \
         for i in 0..len(make_text(1000)) {\n    if i == 1 {\n      break;\n    }\n    print(i);\n  }\n  \
         match len(make_text(123)) {\n    3 => {\n      print(make_text(33));\n    }\n    _ => {\n    }\n  }\n  \
         match make_text(8) == \"8\" {\n    true => {\n      print(8);\n    }\n    false => {\n    }\n  }\n  \
         print(!is_ok(make_text(1)));\n  let both_ok = is_ok(make_text(1)) && is_ok(make_text(11)) || is_ok(make_text(12));\n  print(both_ok);",
    );
    assert_eq!(out, "12\n1\n4\n1\n3\n0\n33\n8\ntrue\ntrue\n");
}

/// A `return` and a `fail` inside a statement that still has temporaries.
#[test]
fn a_way_out_frees_what_is_around_it() {
    let functions = "fn inside(n: Int) -> Int\n  errors E\n{\n  match len(make_text(n)) {\n    1 => {\n      return eat(make_text(n));\n    }\n    \
        2 => {\n      fail E.Stop { at: eat(make_text(n)) };\n    }\n    _ => {\n      print_it(risky(n)?);\n    }\n  }\n  return 9;\n}\n\
        fn print_it(read t: Text) {\n}\n\
        fn in_a_loop(n: Int) -> Int {\n  for i in 0..len(make_text(n)) {\n    match make_text(i) == make_text(1) {\n      true => {\n        \
        for j in 0..len(make_text(n)) {\n          if j == 1 {\n            break;\n          }\n          if n > 500 {\n            return len(make_text(j));\n          }\n        }\n        \
        break;\n      }\n      false => {\n        continue;\n      }\n    }\n  }\n  return 7;\n}\n";
    let out = prints(
        "around",
        functions,
        "  for i in 0..3 {\n    let n = match i {\n      0 => 5,\n      1 => 55,\n      _ => 555,\n    };\n    print(inside(n) catch {\n      E.Stop { at } => 0 - at,\n    });\n    print(in_a_loop(n));\n  }",
    );
    assert_eq!(out, "1\n7\n-2\n7\n-555\n1\n");
}

#[test]
fn unused_results_are_freed() {
    let out = prints(
        "unused",
        "fn all() -> Int\n  errors E\n{\n  risky(1)?;\n  risky(2)?;\n  risky(3)?;\n  return 1;\n}\n",
        "  make_text(1);\n  same(make_text(2));\n  copy(\"abc\");\n  to_text(5);\n  let t = make_text(6);\n  copy(t);\n  same(copy(t));\n  \
         risky(1) catch {\n    E.Stop { at } => to_text(at),\n  };\n  risky(4) catch {\n    E.Stop { at } => to_text(at),\n  };\n  \
         print(all() catch {\n    E.Stop { at } => at,\n  });\n  print(t);",
    );
    assert_eq!(out, "3\n6\n");
}

#[test]
fn text_equality() {
    let out = prints(
        "equality",
        "fn equal(read a: Text, read b: Text) -> Bool {\n  return a == b && !(a != b);\n}\n",
        "  let a = make_text(12);\n  print(a == \"12\");\n  print(a == \"1\");\n  print(\"13\" != a);\n  print(a == a);\n  print(a == copy(a));\n  \
         print(make_text(1) == make_text(1));\n  print(\"\" == \"\");\n  print(equal(\"\", copy(\"\")));\n  print(equal(a, a));\n  print(equal(\"a\", \"á\"));\n  \
         print(\"a b\" == \"a c\");",
    );
    assert_eq!(out, "true\nfalse\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\nfalse\nfalse\n");
}

/// A value of a `match` or `catch` that gives a variable away on some ways only.
#[test]
fn values_from_cases() {
    let out = prints(
        "cases",
        "fn pick(take a: Text, take b: Text, n: Int) -> Text {\n  return match n {\n    0 => take a,\n    1 => take b,\n    2 => same(take a),\n    3 => copy(b),\n    _ => \"none\",\n  };\n}\n\
         fn or_else(take other: Text, n: Int) -> Text {\n  let t = risky(n) catch {\n    E.Stop { at } => take other,\n  };\n  return t;\n}\n\
         fn give_and_try(take t: Text, n: Int) -> Int\n  errors E\n{\n  let k = both(take t, risky(n)?);\n  return k;\n}\n",
        "  for n in 0..5 {\n    print(pick(to_text(10), to_text(20), n));\n    print(or_else(to_text(30), n));\n    \
         print(give_and_try(to_text(n), n) catch {\n      E.Stop { at } => at,\n    });\n  }",
    );
    assert_eq!(out, "10\n0\n11\n20\n100\n13\n10\n200\n13\n20\n30\n3\nnone\n30\n4\n");
}

/// The right side of `&&` runs on one way only, and takes a variable there.
#[test]
fn take_in_the_right_side() {
    let out = prints(
        "right-side",
        "fn right(take t: Text, ok: Bool) -> Int {\n  if ok && eat(take t) > 1 {\n    return 1;\n  }\n  return 0;\n}\n\
         fn right_or(take t: Text, ok: Bool) -> Bool {\n  return ok || eat(take t) > 1;\n}\n",
        "  print(right(to_text(10), true));\n  print(right(to_text(10), false));\n  print(right(to_text(1), true));\n  \
         print(right_or(to_text(10), true));\n  print(right_or(to_text(10), false));\n  print(right_or(to_text(1), false));",
    );
    assert_eq!(out, "1\n0\n0\ntrue\ntrue\nfalse\n");
}

/// The rows of the tables in the plan that both engines must accept.
#[test]
fn rows_of_the_plan() {
    let out = prints(
        "h2a",
        "fn f(take t: Text) -> Int {\n  return len(t) + eat(take t);\n}\nfn g(take t: Text) -> Int {\n  return both(to_text(len(t)), take t);\n}\n",
        "  print(f(to_text(12345)));\n  print(g(to_text(12345)));",
    );
    assert_eq!(out, "10\n15\n");
    let out = prints(
        "h8",
        "fn f(n: Int, k: Int) -> Int\n  effects Console\n{\n  let t = to_text(k);\n  var i = 0;\n  while i < n {\n    if i == k {\n      print(eat(take t));\n      break;\n    }\n    i = i + 1;\n  }\n  return i;\n}\n",
        "  print(f(3, 1));\n  print(f(3, 5));\n  print(f(0, 0));",
    );
    assert_eq!(out, "1\n1\n3\n0\n");
    let out = prints(
        "h10a",
        "fn f(ok: Bool) -> Int {\n  if ok && len(make_text(1)) > 0 {\n    return 1;\n  }\n  return 0;\n}\n",
        "  print(f(false));\n  print(f(true));",
    );
    assert_eq!(out, "0\n1\n");
    let out = prints(
        "h10b",
        "fn f(n: Int) -> Int\n  errors E\n{\n  var i = 0;\n  var sum = 0;\n  while i < n {\n    sum = sum + both(make_text(i), risky(i)?);\n    i = i + 1;\n  }\n  return sum;\n}\n",
        "  print(f(2) catch {\n    E.Stop { at } => at,\n  });\n  print(f(9) catch {\n    E.Stop { at } => at,\n  });",
    );
    assert_eq!(out, "24\n3\n");
    let loops = "fn f(stop: Bool, rounds: Int) -> Int {\n  var t = make_text(5);\n  var n = 0;\n  while eat(take t) > 0 {\n    n = n + 1;\n";
    let out = prints(
        "n5",
        &format!("{loops}    if stop {{\n      break;\n    }}\n    t = if_more(n, rounds);\n  }}\n  return n;\n}}\nfn if_more(n: Int, rounds: Int) -> Text {{\n  if n < rounds {{\n    return to_text(n);\n  }}\n  return \"\";\n}}\n"),
        "  print(f(true, 5));\n  print(f(false, 5));",
    );
    assert_eq!(out, "1\n5\n");
    let out = prints(
        "n6",
        &format!("{loops}    t = if_more(n, rounds);\n    if stop {{\n      break;\n    }}\n  }}\n  return n;\n}}\nfn if_more(n: Int, rounds: Int) -> Text {{\n  if n < rounds {{\n    return to_text(n);\n  }}\n  return copy(\"\");\n}}\n"),
        "  print(f(true, 5));\n  print(f(false, 5));",
    );
    assert_eq!(out, "1\n5\n");
    let out = prints(
        "n7",
        "pub fn f(n: Int) -> Int\n  requires len(to_text(n)) < 5\n  requires to_text(n) != to_text(5) && len(to_text(n)) > 0\n{\n  return n;\n}\n",
        "  print(f(1234));\n  print(f(-123));",
    );
    assert_eq!(out, "1234\n-123\n");
    let err = report(
        "n7-bug",
        &format!("pub fn f(n: Int) -> Int\n  requires len(to_text(n)) < 5\n{{\n  return n;\n}}\n{}", main_with("  print(f(12345));")),
    );
    assert!(err.starts_with("error R012: contract broken: len(to_text(n)) < 5\n"), "{err}");
    let out = prints(
        "p2",
        "fn next(n: Int) -> Text {\n  if n > 3 {\n    return copy(\"\");\n  }\n  return to_text(n);\n}\n\
         fn f(take first: Text)\n  effects Console\n{\n  var line = take first;\n  var n = 0;\n  print(eat(take line));\n  while true {\n    n = n + 1;\n    line = next(n);\n    \
         if len(line) == 0 {\n      break;\n    }\n    print(eat(take line));\n  }\n  print(line);\n}\n",
        "  f(to_text(1000));",
    );
    assert_eq!(out, "4\n1\n1\n1\n\n");
}

// ---------------------------------------------------------------- text inside other types

/// Types with a text for the programs below. All texts own memory.
const TYPES: &str = "\
pub struct User {
  name: Text,
  age: Int,
}
pub enum State {
  Empty,
  Sized { size: Int },
  Named { name: Text },
  Both { first: Text, size: Int, second: Text },
}
pub struct Load {
  state: State,
  users: [User; 2],
  sizes: [Int; 3],
}
error Bad {
  Named { name: Text },
  Both { first: Text, second: Text },
  Sized { size: Int },
}
error Other {
  Deep { load: Load },
  Plain,
}
pub fn make_user(n: Int) -> User {
  return User { name: to_text(n), age: n };
}
pub fn make_state(n: Int) -> State {
  return match n {
    0 => State.Empty,
    1 => State.Sized { size: 11 },
    2 => State.Named { name: to_text(22) },
    _ => State.Both { first: to_text(n * 10), size: n, second: to_text(n * 100) },
  };
}
pub fn make_load(n: Int) -> Load {
  return Load { users: [make_user(n), make_user(n + 1)], sizes: [n, n + 1, n + 2], state: make_state(n) };
}
pub fn state_text(read s: State) -> Text {
  return match s {
    State.Empty => \"empty\",
    State.Sized { size } => to_text(size),
    State.Named { name } => copy(name),
    State.Both { second, first } => longer(first, second),
  };
}
fn longer(read a: Text, read b: Text) -> Text {
  if len(a) > len(b) {
    return copy(a);
  }
  return copy(b);
}
fn failing(n: Int) -> Text
  errors Bad, Other
{
  match n {
    1 => {
      fail Bad.Named { name: to_text(100) };
    }
    2 => {
      fail Bad.Both { first: to_text(201), second: to_text(202) };
    }
    3 => {
      fail Bad.Sized { size: 300 };
    }
    4 => {
      fail Other.Deep { load: make_load(4) };
    }
    5 => {
      fail Other.Plain;
    }
    _ => {
    }
  }
  return to_text(n);
}
";

/// `prints` with `TYPES`.
fn typed(name: &str, functions: &str, body: &str) -> String {
    prints(name, &format!("{TYPES}{functions}"), body)
}

#[test]
fn text_in_structs_enums_arrays_and_errors() {
    let out = typed(
        "parts-struct",
        "fn older(take u: User) -> User {\n  return User { age: u.age + 1, name: copy(u.name) };\n}\nfn name_of(read u: User) -> Text {\n  return copy(u.name);\n}\nfn pass(take u: User) -> User {\n  return u;\n}\n",
        "  let a = make_user(5);\n  var b = copy(a);\n  print(b.name);\n  print(a == b);\n  b = older(take b);\n  print(a == b);\n  print(b.age);\n  \
         print(name_of(b));\n  print(name_of(make_user(6)));\n  print(make_user(7).name);\n  print(make_user(8).age);\n  let age = make_user(9).age;\n  print(age);\n  \
         b = pass(pass(take b));\n  print(b.name);\n  b.name = \"literal\";\n  print(b.name);\n  b.name = same(copy(b.name));\n  b.age = b.age * 2;\n  print(b.age);\n  \
         make_user(1);\n  copy(b);\n  let c = User { name: copy(a.name), age: len(b.name) };\n  print(c != a);\n  print(c.age);",
    );
    assert_eq!(out, "5\ntrue\nfalse\n6\n5\n6\n7\n8\n9\n5\nliteral\n12\ntrue\n7\n");
    let out = typed(
        "parts-enum",
        "fn wrap(take t: Text) -> State {\n  return State.Named { name: take t };\n}\n",
        "  for n in 0..4 {\n    let s = make_state(n);\n    let other = copy(s);\n    print(state_text(s));\n    print(s == other);\n    print(s == make_state(3));\n    print(s == make_state(n + 1));\n  }\n  \
         var s = make_state(3);\n  s = wrap(state_text(s));\n  print(state_text(s));\n  s = State.Empty;\n  s = make_state(3);\n  s = State.Sized { size: 1 };\n  make_state(3);",
    );
    assert_eq!(out, "empty\ntrue\nfalse\nfalse\n11\ntrue\nfalse\nfalse\n22\ntrue\nfalse\nfalse\n300\ntrue\ntrue\nfalse\n300\n");
    let out = typed(
        "parts-array",
        "fn count(read all: [Text; 3]) -> Int {\n  var sum = 0;\n  for i in 0..len(all) {\n    sum = sum + len(all[i]);\n  }\n  return sum;\n}\nfn head_of(take all: [Text; 3]) -> Text {\n  return copy(all[0]);\n}\n",
        "  var a = [to_text(1), \"\", copy(\"three\")];\n  print(count(a));\n  let b = copy(a);\n  print(a == b);\n  a[1] = to_text(22);\n  print(a == b);\n  print(a[1]);\n  print(head_of(take a));\n  \
         a = [to_text(4), to_text(5), to_text(6)];\n  print(a[len(b[0])]);\n  let deep = [[make_state(2)], [make_state(3)]];\n  print(state_text(deep[1][0]));\n  \
         let rows = [make_user(1), make_user(2)];\n  print(rows[1].name);\n  print([make_user(3), make_user(4)][1].name);\n  print(len([to_text(1), to_text(2)]));",
    );
    assert_eq!(out, "6\ntrue\nfalse\n22\n1\n5\n300\n2\n4\n2\n");
    let out = typed(
        "parts-deep",
        "fn look(read l: Load) -> Int\n  effects Console\n{\n  print(state_text(l.state));\n  print(l.users[1].name);\n  return l.sizes[2] + l.users[0].age;\n}\n",
        "  var l = make_load(2);\n  print(look(l));\n  l.users[1] = make_user(77);\n  l.users[1].age = 1;\n  l.users[0].name = to_text(88);\n  l.state = make_state(3);\n  l.sizes = [7, 8, 9];\n  \
         print(look(l));\n  let sizes = l.sizes;\n  let m = take l;\n  l = make_load(0);\n  print(look(l));\n  print(sizes[0] + look(m));\n  print(l == m);\n  print(m == copy(m));\n  let gone = take m;",
    );
    assert_eq!(out, "22\n3\n6\n300\n77\n11\nempty\n1\n2\n300\n77\n18\nfalse\ntrue\n");
}

/// Each case of errors that own texts, with `catch`, with `?`, and with `_`.
#[test]
fn owned_errors() {
    let functions = "fn through(n: Int) -> Int\n  errors Bad, Other\n{\n  let kept = make_load(n);\n  let k = both(to_text(7), failing(n)?);\n  return k + len(kept.users);\n}\n\
        fn some(n: Int) -> Text {\n  return failing(n) catch {\n    Bad.Named { name } => take name,\n    Bad.Both { second } => take second,\n    Bad.Sized { size } => to_text(size),\n    Other.Deep { load } => copy(load.users[1].name),\n    Other.Plain => \"plain\",\n  };\n}\n\
        fn few(n: Int) -> Text {\n  return failing(n) catch {\n    Bad.Both { first, second } => longer(first, second),\n    _ => \"other\",\n  };\n}\n\
        fn none(n: Int) -> Text {\n  return failing(n) catch { _ => to_text(n) };\n}\n\
        fn again(n: Int) -> Text\n  errors Bad\n{\n  let t = failing(n) catch {\n    Bad.Named { name } => rethrow(take name)?,\n    _ => \"rest\",\n  };\n  return t;\n}\n\
        fn rethrow(take name: Text) -> Text\n  errors Bad\n{\n  let problem = Bad.Named { name: take name };\n  fail problem;\n}\n";
    let out = typed(
        "parts-errors",
        functions,
        "  for n in 0..7 {\n    print(some(n));\n    print(few(n));\n    print(none(n));\n    print(through(n) catch {\n      Bad.Named { name } => len(name),\n      Other.Deep { load } => load.sizes[0],\n      _ => -1,\n    });\n    \
         print(again(n) catch {\n      Bad.Named { name } => take name,\n      _ => \"never\",\n    });\n  }",
    );
    let want = [
        ["0", "0", "0", "13", "0"],
        ["100", "other", "1", "3", "100"],
        ["202", "202", "2", "-1", "rest"],
        ["300", "other", "3", "-1", "rest"],
        ["5", "other", "4", "4", "rest"],
        ["plain", "other", "5", "-1", "rest"],
        ["6", "6", "6", "13", "6"],
    ];
    assert_eq!(out, want.map(|row| row.join("\n") + "\n").concat());
}

/// A later part of a value fails, so the parts before it must end.
#[test]
fn half_built_struct_is_freed() {
    let functions = "pub struct Pair {\n  a: Text,\n  n: [Int; 3],\n  b: Text,\n}\nenum Box {\n  Full { pair: Pair, t: Text },\n}\n\
        fn in_let(n: Int) -> Int\n  errors E\n{\n  let p = Pair { a: make_text(n), n: [n, n, n], b: risky(n)? };\n  return len(p.b);\n}\n\
        fn in_return(n: Int) -> Pair\n  errors E\n{\n  return Pair { b: make_text(n), n: [n, n, n], a: risky(n)? };\n}\n\
        fn in_array(n: Int) -> [Text; 3]\n  errors E\n{\n  return [make_text(n), risky(n)?, risky(n + 1)?];\n}\n\
        fn in_variant(n: Int) -> Box\n  errors E\n{\n  return Box.Full { pair: Pair { a: make_text(n), n: [n, n, n], b: risky(n)? }, t: risky(n + 1)? };\n}\n\
        fn in_assign(n: Int) -> Int\n  errors E\n{\n  var p = Pair { a: make_text(n), n: [n, n, n], b: make_text(n) };\n  p = Pair { a: make_text(n), n: p.n, b: risky(n)? };\n  p.b = risky(n + 1)?;\n  return len(p.b);\n}\n\
        fn in_fail(n: Int) -> Int\n  errors E, Bad\n{\n  if n > 0 {\n    fail Bad.Both { first: make_text(n), second: risky(n)? };\n  }\n  return 0;\n}\n\
        pub fn checked(n: Int) -> Pair\n  errors E\n  ensures len(result.a) > 0 && result.n[0] == n\n{\n  return Pair { a: make_text(n), n: [n, n, n], b: risky(n)? };\n}\n";
    let mut body = "  for n in 1..4 {\n".to_string();
    for call in ["in_let(n)", "len(in_return(n)", "len(in_array(n)", "in_variant(n)", "in_assign(n)", "len(checked(n)"] {
        let line = match call.strip_prefix("len(") {
            Some(c) if c.starts_with("in_array") => format!("    print(({c} catch {{ E.Stop {{ at }} => [to_text(at), \"\", \"\"] }})[0]);\n"),
            Some(c) => format!("    print(({c} catch {{ E.Stop {{ at }} => Pair {{ a: to_text(at), n: [0, 0, 0], b: \"\" }} }}).a);\n"),
            None if call.starts_with("in_variant") => format!("    let v = {call} catch {{ E.Stop {{ at }} => Box.Full {{ pair: Pair {{ a: \"\", n: [at, 0, 0], b: \"\" }}, t: \"caught\" }} }};\n    match v {{\n      Box.Full {{ pair, t }} => {{\n        print(pair.n[0]);\n        print(t);\n      }}\n    }}\n"),
            None => format!("    print({call} catch {{ E.Stop {{ at }} => 0 - at }});\n"),
        };
        body.push_str(&line);
    }
    body.push_str("    print(in_fail(n) catch {\n      Bad.Both { second } => len(second),\n      _ => -1,\n    });\n  }");
    let out = typed("half-built", functions, &body);
    let want = "3\n100\n1\n1\n200\n3\n1\n3\n\
                3\n200\n3\n3\ncaught\n-3\n2\n3\n\
                -3\n3\n3\n3\ncaught\n-3\n3\n-1\n";
    assert_eq!(out, want);
}

/// The case owns the fields: those with a name can move on, and the others end. Each
/// kind of made value, and each number of names.
#[test]
fn match_on_a_taken_value_owns() {
    let functions = "fn all(take s: State) -> Text {\n  match take s {\n    State.Named { name } => {\n      return name;\n    }\n    State.Both { first, second } => {\n      if len(first) > 2 {\n        return first;\n      }\n      return longer(first, second);\n    }\n    State.Sized { size } => {\n      return to_text(size);\n    }\n    State.Empty => {\n    }\n  }\n  return \"end\";\n}\n\
        fn one_name(n: Int) -> Int {\n  var sum = 0;\n  match make_state(n) {\n    State.Both { second } => {\n      sum = eat(take second);\n    }\n    State.Named { name } => {\n      sum = len(name);\n    }\n    _ => {\n      sum = 50;\n    }\n  }\n  return sum;\n}\n\
        fn no_name(n: Int) -> Int {\n  match make_state(n) {\n    State.Both { size } => {\n      return size;\n    }\n    _ => {\n      return 60;\n    }\n  }\n}\n\
        fn as_value(take s: State) -> Text {\n  return match take s {\n    State.Both { first } => take first,\n    State.Named { name } => copy(name),\n    _ => \"none\",\n  };\n}\n\
        fn next(take s: State) -> State {\n  var now = take s;\n  match take now {\n    State.Named { name } => {\n      now = State.Both { first: take name, size: 1, second: to_text(9) };\n    }\n    State.Both { second } => {\n      now = State.Named { name: take second };\n    }\n    _ => {\n      now = State.Empty;\n    }\n  }\n  return now;\n}\n\
        fn in_loop(n: Int) -> Int\n  errors E\n{\n  var sum = 0;\n  for i in 0..n {\n    match make_state(i) {\n      State.Named { name } => {\n        sum = sum + len(name);\n        continue;\n      }\n      State.Both { first, second } => {\n        if i == 4 {\n          break;\n        }\n        if n == 9 {\n          fail E.Stop { at: eat(take first) };\n        }\n        if n == 8 {\n          return len(second);\n        }\n        sum = sum + len(risky(n - 5)?);\n      }\n      _ => {\n      }\n    }\n  }\n  return sum;\n}\n";
    let mut body = "  for n in 0..4 {\n    print(all(make_state(n)));\n    print(one_name(n));\n    print(no_name(n));\n    print(as_value(make_state(n)));\n    print(state_text(next(make_state(n))));\n  }\n".to_string();
    for n in [3, 4, 5, 6, 8, 9] {
        body.push_str(&format!("  print(in_loop({n}) catch {{ E.Stop {{ at }} => 0 - at }});\n"));
    }
    let out = typed("owning-match", functions, body.trim_end());
    let states = ["end\n50\n60\nnone\nempty\n", "11\n50\n60\nnone\nempty\n", "22\n2\n60\n22\n22\n", "300\n3\n3\n30\n300\n"];
    assert_eq!(out, states.concat() + "2\n6\n3\n5\n3\n-2\n");
}

/// Names that look: the variable keeps its value, and a made value ends after the
/// `match`, also when a case leaves.
#[test]
fn match_on_a_place_keeps_the_value() {
    let functions = "fn leaves(take l: Load, way: Int) -> Int\n  errors E\n{\n  for i in 0..3 {\n    match l.state {\n      State.Both { first, size } => {\n        if way == 1 {\n          return len(first) + size;\n        }\n        if way == 2 {\n          fail E.Stop { at: len(first) };\n        }\n        if way == 3 {\n          break;\n        }\n        if way == 4 {\n          continue;\n        }\n        l_note(risky(way)?);\n      }\n      _ => {\n        return 90;\n      }\n    }\n  }\n  return len(state_text(l.state));\n}\n\
        fn l_note(read t: Text) {\n}\nfn three(take s: State) -> Int {\n  return 3;\n}\n\
        fn whole(take s: State) -> State {\n  match s {\n    State.Both { first } => {\n      if len(first) == 2 {\n        return s;\n      }\n    }\n    _ => {\n    }\n  }\n  return State.Empty;\n}\n";
    let mut body = "  let l = make_load(3);\n".to_string();
    for way in 0..6 {
        body.push_str(&format!("  print(leaves(copy(l), {way}) catch {{ E.Stop {{ at }} => 0 - at }});\n"));
    }
    body.push_str("  print(leaves(make_load(1), 1) catch { E.Stop { at } => at });\n  print(state_text(whole(make_state(3))));\n  print(state_text(whole(make_state(30))));\n  \
        var s = make_state(3);\n  match s {\n    State.Both { size } => {\n      print(size + three(take s));\n      s = make_state(size - 1);\n    }\n    _ => {\n    }\n  }\n  print(state_text(s));\n  \
        let n = match s { State.Named { name } => len(name), _ => 0 };\n  print(n + match make_load(3).state { State.Both { first, second } => len(first) * 10 + len(second), _ => 0 });");
    let out = typed("looking-match", functions, &body);
    assert_eq!(out, "3\n5\n-2\n3\n3\n-5\n90\n300\nempty\n6\n22\n25\n");
}

/// An assignment to a part makes the new value, ends the old one, and then stores.
#[test]
fn assignment_to_an_element_frees_the_old_one() {
    let out = typed(
        "elements",
        "fn turn(take a: [Text; 3], n: Int) -> [Text; 3]\n  errors E\n{\n  var b = take a;\n  let first = copy(b[0]);\n  for i in 0..2 {\n    b[i] = copy(b[i + 1]);\n  }\n  b[2] = take first;\n  b[n] = risky(n + 1)?;\n  return b;\n}\n",
        "  var a = [to_text(1), to_text(2), to_text(3)];\n  a = turn(take a, 0) catch { _ => [\"\", \"\", \"\"] };\n  print(a[0]);\n  print(a[1]);\n  print(a[2]);\n  \
         a = turn(take a, 2) catch { E.Stop { at } => [to_text(at), \"\", \"\"] };\n  print(a[0]);\n  a[0] = same(copy(a[0]));\n  a[0] = \"x\";\n  a[0] = \"y\";\n  a[0] = to_text(5);\n  print(a[0]);\n  \
         var l = make_load(3);\n  l.users[1].name = copy(l.users[0].name);\n  l.users[0] = copy(l.users[1]);\n  l.users = [make_user(8), copy(l.users[0])];\n  l.state = State.Named { name: state_text(l.state) };\n  \
         print(l.users[0].name);\n  print(l.users[1].name);\n  print(state_text(l.state));\n  var s = User { name: \"a\", age: 1 };\n  s = User { name: copy(s.name), age: s.age + 1 };\n  print(s.age);",
    );
    assert_eq!(out, "100\n3\n1\n3\n5\n8\n3\n300\n2\n");
}

/// Rows of the plan with fields, and a plain part that is read before its owner goes.
#[test]
fn rows_of_the_plan_with_parts() {
    let out = typed(
        "h3c",
        "fn f(n: Int)\n  effects Console\n{\n  match make_load(n).state {\n    State.Named { name } => {\n      print(name);\n    }\n    State.Both { first, second } => {\n      print(first);\n      print(second);\n    }\n    _ => {\n      print(0);\n    }\n  }\n}\n",
        "  f(0);\n  f(2);\n  f(3);",
    );
    assert_eq!(out, "0\n22\n30\n300\n");
    let out = typed(
        "n3",
        "fn f(n: Int) -> Int {\n  match make_state(n) {\n    State.Named { name } => {\n      return eat(take name);\n    }\n    _ => {\n      return 7;\n    }\n  }\n}\n",
        "  print(f(0));\n  print(f(2));\n  print(f(3));",
    );
    assert_eq!(out, "7\n2\n7\n");
    let out = typed(
        "plain-parts",
        "fn eat_load(take l: Load) -> Int {\n  l_gone(take l);\n  return 1;\n}\nfn l_gone(take l: Load) {\n}\nfn sum(a: [Int; 3], n: Int) -> Int {\n  return a[0] + a[1] + a[2] + n;\n}\nfn with(a: [Int; 3], take l: Load) -> Int {\n  l_gone(take l);\n  return a[2];\n}\n\
         fn middle(take l: Load) -> Int {\n  return l.sizes[1];\n}\nfn sizes(take l: Load) -> [Int; 3] {\n  return l.sizes;\n}\nstruct Flags {\n  t: Text,\n  on: Bool,\n}\nfn flags(on: Bool) -> Flags {\n  return Flags { t: to_text(on), on: on };\n}\n",
        "  var l = make_load(1);\n  print(l.sizes[2] + eat_load(take l));\n  l = make_load(2);\n  print(sum(l.sizes, eat_load(take l)));\n  l = make_load(3);\n  print(with(l.sizes, take l));\n  l = make_load(4);\n  \
         let all = [l.sizes[0], eat_load(take l)];\n  print(all[0]);\n  print(middle(make_load(5)));\n  print(sizes(make_load(6))[0]);\n  if flags(true).on {\n    print(flags(false).on);\n  }\n  var i = 0;\n  while flags(i < 2).on && !flags(i > 5).on {\n    i = i + 1;\n  }\n  print(i);\n  \
         for k in make_load(1).sizes[0]..make_load(1).sizes[2] {\n    print(k);\n  }",
    );
    assert_eq!(out, "4\n10\n5\n4\n6\n6\nfalse\n2\n1\n2\n");
}

/// Contracts look at parts, and at names of a pattern. Native code writes the values
/// after the condition is known, so a name that looked into a made value is not shown.
#[test]
fn contracts_with_parts() {
    let functions = "pub fn named(read s: State, take u: User) -> User\n  requires match s { State.Named { name } => name != u.name, _ => true }\n  requires len(state_text(s)) > 0 && make_user(u.age).name == u.name\n  \
        requires u.age > 0 && match make_state(u.age) { State.Both { first, second } => len(first) < len(second), _ => true }\n  \
        requires match make_load(u.age).state { State.Both { first } => len(first) > 1, _ => true }\n  ensures result.name == to_text(result.age) && len(result.name) > 0\n  \
        ensures match s { State.Both { second } => second == state_text(s), _ => s == copy(s) }\n{\n  return u;\n}\n";
    let out = typed("contracts", functions, "  for n in 1..4 {\n    print(named(make_state(n), make_user(n)).name);\n  }");
    assert_eq!(out, "1\n2\n3\n");
    let bugs = [
        ("field", "len(l.users[0].name) > n && l.state == State.Empty", "l.state = State.Both { first: \"30\", size: 3, second: \"300\" }"),
        ("whole", "l == make_load(n)", "l = Load { state: State.Both { first: \"30\", size: 3, second: \"300\" }, users: [User { name: \"3\", age: 3 }, User { name: \"4\", age: 4 }], sizes: [3, 4, 5] }"),
        ("name", "match l.state { State.Both { first, size } => len(first) > size, _ => true }", "first = \"30\""),
        ("made", "match make_state(3) { State.Both { first, size } => len(first) > size, _ => true }", "size = 3"),
        ("path", "n > 5 || match make_load(3).state { State.Both { first, size } => len(first) > size, _ => true }", "size = 3"),
        ("inner", "match (Wrap.Some { state: make_state(3) }) { Wrap.Some { state } => match state { State.Both { first, size } => len(first) > size, _ => true } }", "size = 3"),
    ];
    for (name, condition, shown) in bugs {
        for (clause, code) in [("requires", "R012"), ("ensures", "R013")] {
            // `l == make_load(n)` must be false.
            let n = if name == "whole" { 5 } else { 4 };
            let f = format!("{TOOLS}{TYPES}enum Wrap {{\n  Some {{ state: State }},\n}}\npub fn f(read l: Load, n: Int) -> Int\n  {clause} {condition}\n{{\n  return n;\n}}\n");
            let err = report(&format!("contract-{name}-{clause}"), &format!("{f}{}", main_with(&format!("  print(f(make_load(3), {n}));"))));
            assert!(err.starts_with(&format!("error {code}")) && err.contains(shown), "{err}");
            // The text has ended there.
            assert!(!matches!(name, "made" | "path" | "inner") || !err.contains("first = "), "{err}");
        }
    }
}

/// The variable can get a new value while a part of its old one is still in use.
#[test]
fn part_of_a_taken_variable() {
    let out = typed(
        "taken-part",
        "fn named(read t: Text) -> User {\n  return User { name: copy(t), age: len(t) };\n}\n",
        "  var u = make_user(12345);\n  u = named((take u).name);\n  print(u.name);\n  print(u.age);\n  \
         var l = make_load(3);\n  match (take l).state {\n    State.Both { first, second } => {\n      l = make_load(2);\n      print(first);\n      print(second);\n    }\n    _ => {\n      l = make_load(0);\n    }\n  }\n  print(state_text(l.state));\n  \
         var all = [to_text(41), to_text(42)];\n  all = [copy((take all)[1]), to_text(43)];\n  print(all[0]);\n  \
         var i = 0;\n  while len((take u).name) + i < 5 {\n    i = i + 1;\n    u = make_user(i);\n  }\n  print(i);\n  \
         print((take l).sizes[1] + len(all));",
    );
    assert_eq!(out, "12345\n5\n30\n300\n22\n42\n0\n5\n");
}

/// Functions for `take` of one field: two owned fields and a plain one, and a struct with
/// that inside. `H7b`, `N4`, `F5` and `N10` are rows of the plan.
const FIELDS: &str = "\
struct Two {
  a: Text,
  b: Text,
  n: Int,
}
struct Deep {
  two: Two,
  state: State,
  note: Text,
}
fn two(n: Int) -> Two {
  return Two { a: to_text(n), b: to_text(n * 11), n: n };
}
fn deep(n: Int) -> Deep {
  return Deep { two: two(n), state: make_state(n), note: to_text(n * 1000) };
}
fn eat_two(take t: Two) -> Int {
  return len(t.a) * 100 + len(t.b) * 10 + t.n;
}
";

fn fields(name: &str, functions: &str, body: &str) -> String {
    typed(name, &format!("{FIELDS}{functions}"), body)
}

/// Rows H7b and N4, and each way to give the field a value again.
#[test]
fn one_field_leaves_and_the_others_stay() {
    let out = fields(
        "H7b",
        "",
        "  var s = two(12);\n  let old = take s.a;\n  s.a = \"\";\n  print(old);\n  print(len(s.a));\n  print(eat_two(take s));\n  \
         s = two(3);\n  s = Two { a: take s.a, b: \"\", n: s.n + 1 };\n  print(s.a);\n  print(eat_two(take s));\n  \
         s = two(4);\n  s.a = take s.b;\n  s.b = take s.a;\n  s.a = same(take s.b);\n  s.a = take s.a;\n  print(s.a);\n  s.b = \"x\";\n  print(s.b);\n  \
         let texts = [take s.a, take s.b];\n  print(texts[0]);\n  print(s.n);\n  s = two(5);\n  print(s.b);",
    );
    assert_eq!(out, "12\n0\n42\n3\n104\n44\nx\n44\n4\n55\n");
    let out = fields(
        "field-levels",
        "",
        "  var d = deep(2);\n  let x = take d.two.b;\n  print(x);\n  d.two.n = 9;\n  d.note = take d.two.a;\n  print(d.note);\n  d.two = two(6);\n  print(d.two.b);\n  \
         let y = take d.two;\n  print(y.a);\n  d = deep(1);\n  print(d.two.b);\n  let z = take d.two.b;\n  let w = take d.state;\n  d = Deep { two: two(8), state: State.Empty, note: take d.note };\n  print(d.note);\n  print(z);\n  print(state_text(w));",
    );
    assert_eq!(out, "22\n2\n66\n6\n11\n1000\n11\n11\n");
}

/// Each way out frees what is left of the struct, and only that.
#[test]
fn what_is_left_is_freed_on_every_way_out() {
    let ways = "fn ways(take d: Deep, way: Int) -> Text\n  errors E\n{\n  var kept = deep(3);\n  if way == 0 {\n    return take d.two.a;\n  }\n  let x = take d.two.b;\n  \
        if way == 1 {\n    return take kept.note;\n  }\n  if way == 2 {\n    return pair_up(take d.two.a, risky(5)?);\n  }\n  \
        var n = 0;\n  while n < 3 {\n    n = n + 1;\n    if way == 3 {\n      let y = take kept.two.a;\n      break;\n    }\n    if way == 4 {\n      let y = take kept.two;\n      kept.two = two(n);\n      continue;\n    }\n    \
        if way == 5 && eat(take kept.two.b) > 0 {\n      return to_text(n);\n    }\n    kept.two.b = to_text(n);\n  }\n  \
        if way == 6 && eat(take kept.note) > 0 {\n    let z = take kept.two.b;\n    let y = take kept.state;\n  } else {\n    let z = take kept.state;\n  }\n  \
        let t = risky(way - 5) catch {\n    E.Stop { at } => take d.note,\n  };\n  return pair_up(take x, take t);\n}\n\
        fn pair_up(take a: Text, take b: Text) -> Text {\n  var out = take a;\n  append(edit out, \" \");\n  append(edit out, b);\n  return out;\n}\n";
    let out = fields(
        "field-ways",
        ways,
        "  for way in 0..9 {\n    let t = ways(deep(way + 10), way) catch {\n      E.Stop { at } => to_text(at),\n    };\n    print(t);\n  }",
    );
    assert_eq!(out, "10\n3000\n5\n143 -200\n154 -100\n1\n176 100\n187 200\n198 18000\n");
}

/// The case owns the enum, and the rest of the struct stays where it is.
#[test]
fn match_on_a_taken_field() {
    let functions = "fn turn(edit d: Deep) -> Int {\n  match take d.state {\n    State.Named { name } => {\n      d.state = State.Both { first: take name, size: 5, second: copy(d.note) };\n    }\n    State.Both { first } => {\n      append(edit d.note, first);\n      d.state = State.Named { name: take first };\n    }\n    _ => {\n      d.state = State.Named { name: \"n\" };\n    }\n  }\n  return len(d.note);\n}\n\
        fn inner(take d: Deep) -> Text {\n  return match take d.state { State.Named { name } => take name, State.Both { second } => take second, _ => take d.note };\n}\n";
    let out = fields(
        "field-match",
        functions,
        "  var d = deep(2);\n  print(turn(edit d));\n  print(state_text(d.state));\n  print(turn(edit d));\n  print(state_text(d.state));\n  d.state = State.Empty;\n  print(turn(edit d));\n  print(d.note);\n  \
         print(state_text(d.state));\n  for n in 0..4 {\n    print(inner(deep(n)));\n  }",
    );
    assert_eq!(out, "4\n2000\n6\n22\n6\n200022\nn\n0\n1000\n22\n300\n");
}

/// `take` of a field that is an `Option`, and of a field of a value inside an `Option`,
/// which is then partly gone when the case ends.
#[test]
fn a_field_and_an_option() {
    let functions = "struct Node {\n  text: Text,\n  next: Option<Text>,\n  two: Option<Two>,\n}\n\
        fn node(n: Int) -> Node {\n  return Node { text: to_text(n), next: Option.Some { value: to_text(n * 2) }, two: Option.Some { value: two(n * 3) } };\n}\n\
        fn best(take t: Text, take u: Text) -> Option<Text> {\n  if len(t) == 0 {\n    return Option.None;\n  }\n  var long = take t;\n  if len(u) > len(long) {\n    long = take u;\n  }\n  return Option.Some { value: take long };\n}\n\
        fn or_none(take o: Option<Text>) -> Text {\n  return match take o { Option.Some { value } => take value, Option.None => \"none\" };\n}\n\
        fn one_text(take o: Option<Two>, first: Bool) -> Text {\n  match take o {\n    Option.Some { value } => {\n      if first {\n        return take value.a;\n      }\n      let gone = take value.a;\n      return take value.b;\n    }\n    Option.None => {\n    }\n  }\n  return \"no two\";\n}\n";
    let out = fields(
        "field-option",
        functions,
        "  print(or_none(best(\"\", \"x\")));\n  print(or_none(best(to_text(1), to_text(23))));\n  print(or_none(best(to_text(12), to_text(3))));\n  \
         var s = node(4);\n  let next = take s.next;\n  print(s.text);\n  s.next = Option.None;\n  print(or_none(take s.next));\n  print(or_none(take next));\n  s.next = Option.Some { value: take s.text };\n  s.text = \"new\";\n  \
         print(or_none(copy(s.next)));\n  print(one_text(copy(s.two), true));\n  print(one_text(take s.two, false));\n  s.two = Option.None;\n  print(one_text(take s.two, true));\n  \
         let last = node(6);\n  match take last.two {\n    Option.Some { value } => {\n      let b = take value.b;\n      print(b);\n      print(value.n);\n    }\n    _ => {\n    }\n  }\n  print(last.text);",
    );
    assert_eq!(out, "none\n23\n12\n4\nnone\n8\n4\n12\n132\nno two\n198\n18\n6\n");
}

/// Rows F5 and N10 in the forms that are right, and an `edit` of the other fields.
#[test]
fn a_field_of_an_edit_parameter() {
    let functions = "fn longer_text(take t: Text, n: Int) -> Text\n  errors E\n{\n  if n == 0 {\n    fail E.Stop { at: len(t) };\n  }\n  var out = take t;\n  append(edit out, to_text(n));\n  return out;\n}\n\
        fn renew(edit s: Two, n: Int) -> Int\n  errors E\n{\n  let more = risky(n)?;\n  s.a = same(take s.a);\n  let old = take s.b;\n  s.b = to_text(both(copy(old), take s.a));\n  s.a = take old;\n  append(edit s.a, more);\n  s.a = longer_text(take s.a, n) catch {\n    E.Stop { at } => to_text(at),\n  };\n  return len(s.a) + cut(edit s.b, take more);\n}\n\
        fn cut(edit t: Text, take by: Text) -> Int {\n  t = take by;\n  return 1;\n}\n\
        fn local(n: Int) -> Text\n  errors E\n{\n  var s = two(n);\n  s.a = longer_text(take s.a, n)?;\n  return pick(take s.a, take s.b, risky(n)?);\n}\nfn pick(take a: Text, take b: Text, take c: Text) -> Text {\n  if len(a) > len(b) {\n    return a;\n  }\n  return b;\n}\n";
    let out = fields(
        "field-edit",
        functions,
        "  var s = two(7);\n  for n in 0..4 {\n    print(renew(edit s, n) catch {\n      E.Stop { at } => at * 1000,\n    });\n    print(s.a);\n    print(s.b);\n  }\n  \
         for n in 0..4 {\n    print(local(n) catch {\n      E.Stop { at } => to_text(at),\n    });\n  }",
    );
    assert_eq!(out, "2\n3\n0\n6\n01001\n100\n8\n1002002\n200\n3000\n1002002\n200\n1\n11\n22\n3\n");
}

/// Element by element, also with the ways through `&&`, and as temporaries.
#[test]
fn parts_as_temporaries() {
    let out = typed(
        "part-temporaries",
        "fn both_named(read a: User, read b: User) -> Bool {\n  return a.name == b.name && len(a.name) > 0;\n}\nfn way(ok: Bool, take u: User) -> Int {\n  if ok && eat_user(take u) > 1 {\n    return 1;\n  }\n  return 0;\n}\nfn eat_user(take u: User) -> Int {\n  return u.age;\n}\n\
         fn pick(take a: User, take b: User, n: Int) -> User {\n  return match n {\n    0 => take a,\n    1 => take b,\n    _ => User { name: copy(a.name), age: b.age },\n  };\n}\n",
        "  print(both_named(make_user(1), make_user(1)));\n  let a = make_user(12);\n  print(both_named(a, a) || both_named(make_user(1), a));\n  print(way(true, make_user(3)));\n  print(way(false, make_user(3)));\n  \
         for n in 0..3 {\n    print(pick(make_user(1), make_user(2), n).name);\n  }\n  print(match make_user(5).name == \"5\" { true => make_user(6), false => make_user(7) }.name);\n  \
         let ok = make_state(3) == make_state(3) && make_state(2) != make_state(3);\n  print(ok);",
    );
    assert_eq!(out, "true\ntrue\n1\n0\n1\n2\n1\n6\ntrue\n");
}

/// The report of a contract that is broken by this text, which is a Vet literal.
fn report_of(name: &str, literal: &str) -> String {
    let code = format!(
        "pub fn f(take t: Text) -> Int\n  requires t == \"no\"\n{{\n  return 1;\n}}\n{}",
        main_with(&format!("  let t = copy({literal});\n  print(f(take t));"))
    );
    let err = report(name, &code);
    let line = err.lines().find(|l| l.contains("value  ")).unwrap_or_else(|| panic!("no value in {err}"));
    line.trim_start().trim_start_matches("value").trim_start().to_string()
}

#[test]
fn values_of_a_text_in_a_report() {
    for (name, literal, shown) in [
        ("report-plain", "\"ab c\"".to_string(), "t = \"ab c\"".to_string()),
        ("report-empty", "\"\"".to_string(), "t = \"\"".to_string()),
        ("report-escapes", r#""a\n\t\"\\b""#.to_string(), r#"t = "a\n\t\"\\b""#.to_string()),
        ("report-slashes", "\"a // b\"".to_string(), "t = \"a // b\"".to_string()),
        // Control characters would reach the terminal. C1 has two bytes in UTF-8, and
        // `é` starts with a byte that is near.
        ("report-control", "\"\u{0}\u{1b}[31m\u{7f}\u{80}\u{9b}\u{9f}\u{a0}é\"".to_string(), "t = \"\\u{0}\\u{1b}[31m\\u{7f}\\u{80}\\u{9b}\\u{9f}\\u{a0}é\"".to_string()),
        ("report-no-control", r#""\\u{1b}""#.to_string(), r#"t = "\\u{1b}""#.to_string()),
        ("report-60", format!("\"{}\"", "x".repeat(60)), format!("t = \"{}\"", "x".repeat(60))),
        ("report-wide-60", format!("\"{}😀\"", "x".repeat(59)), format!("t = \"{}😀\"", "x".repeat(59))),
    ] {
        assert_eq!(report_of(name, &literal), shown);
    }
    // One character too many: the 60 that fit, also when the last has 4 bytes.
    for (name, start) in [("report-61", "x".repeat(60)), ("report-wide-61", format!("{}😀", "x".repeat(59)))] {
        assert_eq!(report_of(name, &format!("\"{start}é\"")), format!("t = \"{start}\" ... 2 more bytes"));
    }
}

/// The ends of each range of hidden characters, and the characters next to them, which stay.
/// The interpreter and the C runtime have a table each, and `report_of` compares them.
#[test]
fn hidden_characters_of_a_text_in_a_report() {
    let ranges = [
        (0x7f, 0xa0), (0xad, 0xad), (0x34f, 0x34f), (0x61c, 0x61c), (0x115f, 0x1160), (0x1680, 0x1680), (0x17b4, 0x17b5), (0x180b, 0x180f),
        (0x2000, 0x200f), (0x2028, 0x202f), (0x205f, 0x206f), (0x2800, 0x2800), (0x3000, 0x3000), (0x3164, 0x3164), (0xfe00, 0xfe0f),
        (0xfeff, 0xfeff), (0xffa0, 0xffa0), (0xfff0, 0xfffb), (0x1bca0, 0x1bca3), (0x1d173, 0x1d17a), (0xe0000, 0xe0fff),
    ];
    let text = |numbers: Vec<u32>| numbers.into_iter().map(|n| char::from_u32(n).expect("a character")).collect::<String>();
    let ends = text(ranges.iter().flat_map(|(first, last)| [*first, *last]).collect());
    let numbers: String = ends.chars().map(|c| format!("\\u{{{:x}}}", c as u32)).collect();
    assert_eq!(report_of("report-hidden", &format!("\"{ends}\"")), format!("t = \"{numbers}\""));
    let around = text(ranges.iter().flat_map(|(first, last)| [first - 1, last + 1]).collect());
    assert_eq!(report_of("report-not-hidden", &format!("\"{around}\"")), format!("t = \"{around}\""));
}

/// A report also shows source text, which can hold such a character in a literal.
#[test]
fn no_part_of_a_report_has_control_characters() {
    let functions = "pub fn f(take t: Text) -> Int\n  requires t == \"\u{1b}[1m\"\n{\n  return 1;\n}\n";
    let bodies = [
        ("source-r012", "  print(f(copy(\"\u{9b}2J\")));"),
        ("source-r002", "  print(1 / (len(\"\u{1b}\") - 1));"),
        ("source-r003", "  let xs = [1, 2];\n  print(xs[len(\"\u{1b}\u{7f}\")]);"),
    ];
    for (name, body) in bodies {
        let err = report(name, &format!("{functions}{}", main_with(body)));
        assert!(!err.contains(|c: char| c.is_control() && c != '\n') && err.contains("\\u{"), "{err:?}");
    }
}

/// A result, and parameters of both modes, in reports of `ensures` and of the body.
#[test]
fn reports_with_texts_match() {
    let err = report(
        "report-result",
        &format!(
            "pub fn f(read a: Text, n: Int) -> Text\n  ensures result == a && len(result) > n\n{{\n  return to_text(n);\n}}\n{}",
            main_with("  print(f(\"7\", 7));")
        ),
    );
    assert!(err.starts_with("error R013: contract broken: result == a && len(result) > n\n") && err.contains("result = \"7\""), "{err}");
    let err = report(
        "report-body",
        &format!("fn f(read a: Text, n: Int) -> Int {{\n  return 10 / (len(a) - n);\n}}\n{}", main_with("  print(f(to_text(12), 2));")),
    );
    assert!(err.starts_with("error R"), "{err}");
}

/// The bug comes after the `take`, so the report must not read the text.
#[test]
fn a_report_reads_no_taken_text() {
    for (name, code, function) in [
        ("taken-r002", "R002", "fn f(take t: Text) -> Int {\n  return len(t) / (eat(take t) - 2);\n}\n"),
        ("taken-r003", "R003", "fn f(take t: Text) -> Int {\n  let xs = [1, 2, 3];\n  return xs[len(t) + eat(take t)];\n}\n"),
        ("taken-r012", "R012", "pub fn g(n: Int, m: Int) -> Int\n  requires n < m\n{\n  return n;\n}\nfn f(take t: Text) -> Int {\n  return g(len(t), eat(take t));\n}\n"),
    ] {
        let err = report(name, &format!("{TOOLS}{function}{}", main_with("  print(f(to_text(12)));")));
        assert!(err.starts_with(&format!("error {code}")) && !err.contains(" t = "), "{err}");
    }
}

// --- `edit`

/// Functions with `edit` parameters. `big` makes an array of 100 numbers, which C passes
/// as a pointer.
const EDITS: &str = "\
fn bump(edit n: Int) -> Int {
  n = n + 1;
  return n;
}
fn next(edit n: Int) -> Int
  errors E
{
  n = n - 1;
  if n < 0 {
    fail E.Stop { at: n };
  }
  return n;
}
fn grow(edit t: Text) -> Int {
  append(edit t, \"xy\");
  return len(t);
}
fn shorten(edit s: Pair) -> Text {
  let size = to_text(len(s.out));
  s.out = to_text(7);
  s.n = s.n + 1;
  return size;
}
fn change(edit xs: [Int; 100]) -> Int {
  xs[0] = xs[0] + 1000;
  xs[99] = 5;
  return xs[0];
}
fn first(xs: [Int; 100], n: Int) -> Int {
  return xs[0] * 10000 + n;
}
fn change_and_read(edit xs: [Int; 100], was: [Int; 100]) -> Int {
  xs[0] = xs[0] + 1000;
  return was[0];
}
fn read_and_change(was: [Int; 100], edit xs: [Int; 100]) -> Int {
  xs[0] = xs[0] + 1000;
  return was[0];
}
struct Pair {
  out: Text,
  n: Int,
  sizes: [Int; 3],
}
fn make_pair(n: Int) -> Pair {
  return Pair { out: to_text(n), n: n, sizes: [n, n + 1, n + 2] };
}
";

fn edits(name: &str, functions: &str, body: &str) -> String {
    prints(name, &format!("{EDITS}{functions}"), body)
}

#[test]
fn edit_changes_a_plain_array_in_place() {
    let out = edits(
        "edit-array",
        "fn fill(edit xs: [Int; 3], n: Int) {\n  for i in 0..3 {\n    xs[i] = xs[i] * n;\n  }\n}\nfn twice(edit xs: [Int; 3]) {\n  fill(edit xs, 2);\n  let kept = xs;\n  xs = [xs[2], xs[1], xs[0]];\n  fill(edit xs, kept[0]);\n}\n",
        "  var xs = [1, 2, 3];\n  fill(edit xs, 10);\n  print(xs[2]);\n  let was = xs;\n  twice(edit xs);\n  print(xs[0]);\n  print(xs[2]);\n  print(was[0]);",
    );
    // 10, 20, 30, then twice as much, then turned, then 20 times as much.
    assert_eq!(out, "30\n1200\n400\n10\n");
    let out = edits("edit-bool", "fn flip(edit ok: Bool, edit x: Float) {\n  ok = !ok;\n  x = x * 2.0;\n}\n", "  var ok = true;\n  var x = 1.5;\n  flip(edit ok, edit x);\n  print(ok);\n  print(x);");
    assert_eq!(out, "false\n3.0\n");
}

#[test]
fn edit_of_a_field_and_an_element() {
    let out = edits(
        "edit-parts",
        "fn both_parts(edit t: Text, edit n: Int) {\n  append(edit t, to_text(n));\n  n = len(t);\n}\nfn deep(edit ps: [Pair; 2], i: Int) {\n  both_parts(edit ps[i].out, edit ps[i].n);\n  ps[i].sizes[i] = bump(edit ps[i].n);\n}\n",
        "  var ps = [make_pair(10), make_pair(20)];\n  both_parts(edit ps[1].out, edit ps[1].n);\n  print(ps[1].out);\n  print(ps[1].n);\n  deep(edit ps, 1);\n  print(ps[1].out);\n  print(ps[1].sizes[1]);\n  print(ps[0].out);\n  \
         var i = 0;\n  bump(edit ps[i].sizes[bump(edit i)]);\n  print(ps[0].sizes[1]);\n  print(i);\n  var words = [to_text(1), to_text(2), \"\"];\n  grow(edit words[2]);\n  append(edit words[1], copy(words[1 + 1]));\n  print(words[1]);\n  print(words[0]);",
    );
    assert_eq!(out, "2020\n4\n20204\n6\n10\n12\n1\n2xy\n1\n");
}

/// The function changes its parameters and fails. The caller sees the changes, first in
/// the `catch`.
#[test]
fn edit_is_kept_after_an_error() {
    let out = edits(
        "edit-error",
        "fn add(edit t: Text, edit xs: [Int; 3], n: Int) -> Int\n  errors E\n{\n  append(edit t, \"!\");\n  xs[1] = n;\n  let got = risky(n)?;\n  t = take got;\n  xs = [n, n, n];\n  return len(t);\n}\n\
         fn through(edit t: Text, edit xs: [Int; 3], n: Int) -> Int\n  errors E\n{\n  let sum = add(edit t, edit xs, n)? + add(edit t, edit xs, n + 2)?;\n  append(edit t, \"never\");\n  return sum;\n}\n",
        "  var t = to_text(1);\n  var xs = [1, 2, 3];\n  print(add(edit t, edit xs, 9) catch {\n    E.Stop { at } => at * 10 + len(t) + xs[1] * 1000,\n  });\n  print(t);\n  print(xs[0]);\n  \
         print(through(edit t, edit xs, 1) catch {\n    E.Stop { at } => at,\n  });\n  print(t);\n  print(xs[1]);\n  print(xs[0]);",
    );
    assert_eq!(out, "9092\n1!\n1\n3\n100!\n3\n1\n");
}

#[test]
fn new_value_from_the_old_one() {
    let out = edits(
        "edit-renew",
        "fn longer_one(edit t: Text) -> Text {\n  append(edit t, \"-\");\n  let made = copy(t);\n  t = to_text(0);\n  return made;\n}\nfn renew(edit t: Text) {\n  t = same(take t);\n  t = longer_one(edit t);\n  t = same(longer_one(edit t));\n}\nfn turn(edit xs: [Int; 3]) -> [Int; 3] {\n  let was = xs;\n  xs = [0, 0, 0];\n  return [was[2], was[1], was[0]];\n}\nfn turn_in(edit xs: [Int; 3]) {\n  xs = turn(edit xs);\n}\n",
        "  var t = to_text(5);\n  t = same(take t);\n  t = longer_one(edit t);\n  renew(edit t);\n  print(t);\n  var xs = [1, 2, 3];\n  xs = turn(edit xs);\n  print(xs[0]);\n  turn_in(edit xs);\n  print(xs[0]);\n  \
         var s = make_pair(30);\n  s.out = longer_one(edit s.out);\n  print(s.out);\n  s.out = shorten(edit s);\n  print(s.out);\n  print(s.n);\n  s.n = grow(edit s.out) * 10 + s.n;\n  print(s.n);\n  s = Pair { out: shorten(edit s), n: s.n, sizes: turn(edit s.sizes) };\n  print(s.out);\n  print(s.n);\n  print(s.sizes[0]);",
    );
    assert_eq!(out, "5---\n3\n1\n30-\n3\n31\n61\n3\n62\n32\n");
}

#[test]
fn operands_are_read_from_left_to_right() {
    let out = edits(
        "edit-order",
        "fn pair(a: Int, b: Int) -> Int {\n  return a * 100 + b;\n}\nfn in_parts(edit s: Pair) -> Int {\n  s.sizes = [s.n, bump(edit s.n), s.n];\n  return pair(s.n, bump(edit s.n));\n}\nfn all(edit s: Pair) -> Int {\n  s.sizes = [9, 9, 9];\n  return 1;\n}\nfn sizes(xs: [Int; 3], n: Int) -> Int {\n  return xs[0] + n;\n}\n",
        "  var n = 1;\n  print(n + bump(edit n));\n  print(pair(n, bump(edit n)));\n  print(pair(bump(edit n), n));\n  print(n - bump(edit n) * n);\n  print(n < bump(edit n));\n  \
         var board = [1; 100];\n  print(first(board, change(edit board)));\n  print(change_and_read(edit board, board));\n  print(read_and_change(board, edit board));\n  print(board[0]);\n  \
         print(board == [change(edit board); 100]);\n  let was = [board[0], change(edit board), board[0]];\n  print(was[0]);\n  print(was[2]);\n  \
         var s = make_pair(3);\n  print(in_parts(edit s));\n  print(s.sizes[0]);\n  print(s.sizes[2]);\n  print(sizes(s.sizes, all(edit s)));\n  print(s.sizes == [9, all(edit s) * 9, 9]);\n  \
         var grid = [[1, 2], [3, 4]];\n  var at = 0;\n  print(grid[at][bump(edit at)]);\n  grid[at][bump(edit at) - 2] = at * 10;\n  print(grid[1][0]);",
    );
    let want = "3\n203\n404\n-21\ntrue\n11001\n1001\n2001\n3001\nfalse\n4001\n5001\n405\n3\n4\n4\ntrue\n2\n20\n";
    assert_eq!(out, want);
}

#[test]
fn bump_twice_in_one_expression() {
    let out = edits(
        "edit-twice",
        "fn three(a: Int, b: Int, c: Int) -> Int {\n  return a * 100 + b * 10 + c;\n}\n",
        "  var n = 0;\n  print(bump(edit n) + bump(edit n) * bump(edit n));\n  print(three(bump(edit n), n, bump(edit n)));\n  print(bump(edit n) == bump(edit n));\n  if bump(edit n) > 100 && bump(edit n) > 0 {\n  }\n  print(n);\n  while bump(edit n) < 12 {\n  }\n  print(n);",
    );
    assert_eq!(out, "7\n445\nfalse\n8\n12\n");
}

/// Issue 49 and row H1c: the outer call gets the value after all nested calls have changed
/// it. A `?` keeps what they did, and the outer call does not run.
#[test]
fn nested_edits_of_the_same_value() {
    let functions = "fn add(edit n: Int, m: Int) -> Int {\n  n = n * 10 + m;\n  return n;\n}\nfn add_last(m: Int, edit n: Int) -> Int {\n  n = n * 10 + m;\n  return n;\n}\n\
        fn extend(edit t: Text, n: Int) {\n  append(edit t, to_text(n));\n}\nfn renewed(edit t: Text) -> Text {\n  let old = take t;\n  t = \"new\";\n  return old;\n}\n\
        fn swap_in(edit t: Text, take new: Text) -> Text {\n  let old = take t;\n  t = take new;\n  return old;\n}\nfn huge(edit t: Text) -> Text {\n  while len(t) < 5000 {\n    append(edit t, \"0123456789\");\n  }\n  return \"end\";\n}\n\
        fn whole(edit s: Pair, n: Int) {\n  s = make_pair(s.n * 100 + n);\n}\n\
        fn twice(edit n: Int, edit t: Text) -> Int\n  errors E\n{\n  extend(edit t, grow(edit t));\n  return add(edit n, next(edit n)? + next(edit n)?);\n}\n\
        fn hold(edit t: Text, take more: Text, n: Int) {\n  append(edit t, more);\n  extend(edit t, n);\n}\nfn next_length(edit t: Text) -> Int\n  errors E\n{\n  append(edit t, \"!\");\n  if len(t) > 4 {\n    fail E.Stop { at: len(t) };\n  }\n  return len(t);\n}\n\
        fn holds(edit t: Text) -> Int\n  errors E\n{\n  hold(edit t, make_text(8), next_length(edit t)?);\n  hold(edit t, make_text(9), next_length(edit t)?);\n  return 0;\n}\n\
        fn store(edit xs: [Int; 100], was: [Int; 100], n: Int) -> Int {\n  xs[0] = xs[0] + 1;\n  return was[0] * 10000 + n;\n}\nfn store_late(n: Int, was: [Int; 100], edit xs: [Int; 100]) -> Int {\n  xs[0] = xs[0] + 1;\n  return was[0] * 10000 + n;\n}\n";
    let out = edits(
        "H1c",
        functions,
        "  var n = 1;\n  print(add(edit n, bump(edit n)));\n  print(add(edit n, bump(edit n) - bump(edit n)));\n  print(add_last(bump(edit n), edit n));\n  print(add(edit n, n + bump(edit n) + n));\n  \
         var t = make_text(5);\n  extend(edit t, grow(edit t));\n  print(t);\n  push(edit t, '0' + grow(edit t));\n  print(t);\n  append(edit t, renewed(edit t));\n  print(t);\n  \
         print(swap_in(edit t, renewed(edit t)));\n  print(t);\n  append(edit t, huge(edit t));\n  print(len(t));\n  \
         var s = make_pair(4);\n  append(edit s.out, shorten(edit s));\n  print(s.out);\n  whole(edit s, bump(edit s.n));\n  print(s.out);\n  whole(edit s, len(shorten(edit s)));\n  print(s.n);\n  \
         var k = 5;\n  t = \"a\";\n  print(twice(edit k, edit t) catch {\n    E.Stop { at } => at,\n  });\n  print(t);\n  k = 1;\n  print(twice(edit k, edit t) catch {\n    E.Stop { at } => at * 100,\n  });\n  print(k);\n  \
         t = make_text(6);\n  print(holds(edit t) catch {\n    E.Stop { at } => at,\n  });\n  print(t);\n  \
         var board = [1; 100];\n  print(store(edit board, board, change(edit board)));\n  print(board[0]);\n  print(store_late(change(edit board), board, edit board));\n  print(board[0]);",
    );
    assert_eq!(out, "22\n239\n2640\n34332\n5xy3\n5xy3xy6\nnew5xy3xy6\nnew\nnew5xy3xy6\n5003\n71\n606\n60701\n37\naxy3\n-100\n-1\n5\n6!82!\n11001\n1002\n20022002\n2003\n");
}

/// A bug in the nested call stops the program before the outer one. A contract of the outer
/// call sees the value after the nested one.
#[test]
fn bugs_around_a_nested_edit() {
    let functions = "pub fn need(edit n: Int, m: Int)\n  effects Console\n  requires n > 1\n{\n  print(m);\n}\nfn down(edit n: Int) -> Int {\n  n = n - 1;\n  return 7 / n;\n}\n";
    let program = |n: u32| format!("{functions}{}", main_with(&format!("  var n = {n};\n  need(edit n, down(edit n));\n  need(edit n, down(edit n));")));
    let nested = report("nested-bug", &program(1));
    assert!(nested.starts_with("error R002"), "{nested}");
    let outer = report("nested-contract", &program(3));
    assert!(outer.starts_with("error R012") && outer.contains("  value     n = 1\n"), "{outer}");
}

/// The only owned variable is the parameter, and only one way out of the loop has taken
/// it. The other way frees it, because the code after the loop gives it a new value.
#[test]
fn edit_parameter_taken_before_one_break() {
    let functions = "fn renew(edit t: Text, n: Int)\n  effects Console\n{\n  while true {\n    if n > 0 {\n      print(eat(take t));\n      break;\n    }\n    if n < 0 {\n      break;\n    }\n  }\n  t = make_text(n);\n}\n";
    let out = edits("edit-breaks", functions, "  var t = make_text(100);\n  renew(edit t, -1);\n  print(t);\n  renew(edit t, 7);\n  print(t);\n  renew(edit t, -8);\n  print(t);");
    assert_eq!(out, "-1\n2\n7\n-8\n");
}

/// In an example, `edit` can stand before a made value, and an example of a function
/// without a result has no `==`.
#[test]
fn example_with_edit() {
    let ok = "fn add(edit t: Text, edit xs: [Int; 2], n: Int) -> Int\n  ensures len(t) > 0 && xs[0] == n\n  example add(edit \"a\", edit [1, 2], 5) == 3\n{\n  append(edit t, \"b\");\n  xs[0] = n;\n  return xs[1] / 2 + 2;\n}\n\
              fn clear(edit n: Int)\n  ensures n == 0\n  example clear(edit -5)\n  example clear(edit 5)\n{\n  n = 0;\n}\n";
    let code = format!("{ok}{}", main_with("  var n = 3;\n  clear(edit n);\n  print(n);\n  var t = to_text(4);\n  var xs = [7, 8];\n  print(add(edit t, edit xs, 1));"));
    assert_eq!(assert_same("edit-example", &code), ("0\n6\n".to_string(), String::new()));
    let dir = folder("edit-example-check");
    std::fs::write(dir.join("t.vet"), &code).expect("writable");
    let out = vet(&dir, &["check", "t.vet"]);
    assert_eq!(out.status.code(), Some(0), "{}{}", text(&out.stdout), text(&out.stderr));
    // The examples run: with a wrong body or a wrong number, each one is a report.
    for (from, to, want) in [("  n = 0;", "  n = 1;", "n == 0"), ("5) == 3", "5) == 4", "== 4")] {
        std::fs::write(dir.join("t.vet"), code.replace(from, to)).expect("writable");
        let out = vet(&dir, &["check", "t.vet"]);
        let all = format!("{}{}", text(&out.stdout), text(&out.stderr));
        assert!(out.status.code() == Some(1) && all.contains(want), "{all}");
    }
}

/// The bytes of a literal are in the program file, and those of `\"\"` belong to all.
#[test]
fn append_to_a_literal() {
    let out = edits(
        "append",
        "fn repeat(edit t: Text, n: Int) {\n  for i in 0..n {\n    append(edit t, to_text(i));\n    append(edit t, \"\");\n  }\n}\n",
        "  for round in 0..2 {\n    var t = \"abc\";\n    var u = \"\";\n    append(edit t, \"\");\n    append(edit u, \"\");\n    print(len(u));\n    append(edit t, \"é\");\n    append(edit u, t);\n    print(t);\n    print(u);\n    print(len(t));\n    append(edit t, copy(t));\n    print(t);\n    repeat(edit u, 12);\n    print(u);\n    var v = copy(u);\n    append(edit v, \".\");\n    print(len(u) - len(v));\n    print(v == u);\n  }\n  print(\"abc\");",
    );
    let round = "0\nabcé\nabcé\n5\nabcéabcé\nabcé01234567891011\n-1\nfalse\n";
    assert_eq!(out, format!("{round}{round}abc\n"));
}

/// The first and the last character of each width, and those around the gap in the middle.
#[test]
fn push_adds_a_character() {
    let numbers = [0, 9, 'a' as u32, 0x7f, 0x80, 'é' as u32, 0x7ff, 0x800, '€' as u32, 0xd7ff, 0xe000, 0xffff, 0x10000, '😀' as u32, 0x10ffff];
    let body: String = numbers.iter().map(|n| format!("  one({n});\n")).collect();
    let out = edits(
        "push",
        "fn one(c: Int)\n  effects Console\n{\n  var t = \"\";\n  push(edit t, c);\n  print(t);\n  print(len(t));\n  for d in t {\n    print(d == c);\n  }\n}\n\
         fn copied(read t: Text) -> Text\n  ensures result == t\n{\n  var out = \"\";\n  for c in t {\n    push(edit out, c);\n  }\n  return out;\n}\n\
         fn pushed(edit t: Text, n: Int) -> Int\n  errors E\n{\n  push(edit t, 'a' + risky_number(n)?);\n  return len(t);\n}\n\
         fn risky_number(n: Int) -> Int\n  errors E\n{\n  return len(risky(n)?);\n}\n",
        &format!(
            "{body}  var t = \"abc\";\n  let old = copy(t);\n  push(edit t, 'd');\n  print(t);\n  print(old);\n  print(copied(\"aé€😀\"));\n  \
             var ts = [\"\", \"x\"];\n  var i = 0;\n  push(edit ts[bump(edit i)], 'a' + bump(edit i));\n  print(ts[1]);\n  push(edit ts[0], '0' + len(ts[0]));\n  print(ts[0]);\n  \
             print(pushed(edit t, 0) catch {{ _ => -1, }});\n  print(pushed(edit t, 5) catch {{ _ => -1, }});\n  print(t);\n  \
             push(edit t, 'a' + len(\"xyz\"));\n  print(t);\n  print(\"abc\");"
        ),
    );
    let ones: String = numbers.iter().map(|n| char::from_u32(*n).expect("a character")).map(|c| format!("{c}\n{}\ntrue\n", c.len_utf8())).collect();
    assert_eq!(out, format!("{ones}abcd\nabc\naé€😀\nxc\n0\n5\n-1\nabcdb\nabcdbd\nabc\n"));
}

/// The text does not change, and the number is checked after the indexes of the place.
#[test]
fn push_refuses_a_number_without_a_character() {
    let numbers = [-1, 0xd800, 0xdfff, 0x110000, 0x1_0000_0061, i64::MIN, i64::MAX];
    let mut cases: Vec<String> = numbers.iter().map(|n| format!("  var t = \"ab\";\n  let c = {n};\n  push(edit t, c);")).collect();
    cases.push("  var t = \"\";\n  push(edit t, 55296);".to_string());
    cases.push("  var t = \"\";\n  var c = 55295;\n  push(edit t, bump(edit c));".to_string());
    cases.push("  var ts = [\"\", \"\"];\n  var c = 2;\n  push(edit ts[c], -1);\n  let t = 0;".to_string());
    cases.iter_mut().for_each(|c| c.push_str("\n  print(t);"));
    let all = bugs("push-bug", "", &cases);
    for (r, n) in all.iter().zip(numbers) {
        assert!(r.starts_with(&format!("error R010: {n} is not the number of a character\n  at ")), "{r}");
        assert!(r.contains(&format!("  value     c = {n}\n  blame")), "{r}");
    }
    assert!(all[7].starts_with("error R010: 55296 ") && !all[7].contains("  value "), "{}", all[7]);
    assert!(all[8].contains("  value     bump(edit c) = 55296\n"), "{}", all[8]);
    assert!(all[9].starts_with("error R003"), "{}", all[9]);
}

#[test]
fn rows_of_the_plan_with_edit() {
    let run = |name: &str, functions: &str, body: &str, want: &str| assert_eq!(edits(name, functions, body), want, "{name}");
    run("H5a", "", "  var start = 2;\n  for i in start..bump(edit start) + 1 {\n    print(i);\n  }\n  print(start);", "2\n3\n3\n");
    run("H5c", "", "  var board = [4, 5, 6];\n  board = [board[1], bump(edit board[0]), 0];\n  print(board[0]);\n  print(board[1]);\n  print(board[2]);", "5\n5\n0\n");
    run(
        "H5c-whole",
        "fn touch(edit b: [Int; 3]) -> Int {\n  b[1] = 70;\n  return b[1] + b[0];\n}\nfn inside(edit board: [Int; 3]) {\n  board = [board[1], touch(edit board), board[1]];\n}\n",
        "  var board = [4, 5, 6];\n  board = [board[1], touch(edit board), 0];\n  print(board[0]);\n  print(board[1]);\n  inside(edit board);\n  print(board[0]);\n  print(board[1]);\n  print(board[2]);",
        "5\n74\n74\n75\n70\n",
    );
    run("H6c", "", "  var s = make_pair(100);\n  s.out = shorten(edit s);\n  print(s.out);\n  print(s.n);", "3\n101\n");
    run(
        "N1",
        "fn f(edit board: [Int; 3], edit left: Int)\n  errors E\n{\n  board = [1, next(edit left)?, 3];\n}\nfn g(edit s: Pair, edit left: Int)\n  errors E\n{\n  s.sizes = [1, next(edit left)?, 3];\n}\n",
        "  var board = [7, 8, 9];\n  var left = 0;\n  f(edit board, edit left) catch {\n    E.Stop { at } => print(at + board[0]),\n  };\n  print(board[0]);\n  left = 5;\n  f(edit board, edit left) catch {\n    _ => print(\"never\"),\n  };\n  print(board[1]);\n  \
         var s = make_pair(40);\n  left = 0;\n  g(edit s, edit left) catch {\n    _ => print(s.sizes[0]),\n  };",
        "6\n7\n4\n40\n",
    );
    run("N13", "", "  var t = to_text(123);\n  print(len(t) + grow(edit t));\n  print(grow(edit t) - len(t));", "8\n0\n");
    // I6: the operands have the same text and two values.
    let body = "  var s = 2;\n  print(down(edit s) / down(edit s));";
    let err = report("N11", &format!("fn down(edit n: Int) -> Int {{\n  n = n - 1;\n  return n;\n}}\n{}", main_with(body)));
    assert_eq!(err.matches("down(edit s) = ").count(), 2, "{err}");
    assert!(err.starts_with("error R002") && err.contains("down(edit s) = 1") && err.contains("down(edit s) = 0"), "{err}");
}

/// The report of a contract shows the value that an `edit` parameter has at that moment.
#[test]
fn contracts_with_edit() {
    let function = "pub fn down(edit n: Int, edit t: Text) -> Int\n  requires n > 0 && len(t) < 9\n  ensures n >= 5 && result == n\n{\n  n = n - 3;\n  append(edit t, \"x\");\n  return n;\n}\n";
    let main = |n: i64| main_with(&format!("  var n = {n};\n  var t = to_text(1);\n  print(down(edit n, edit t));\n  print(t);"));
    assert_eq!(assert_same("edit-contract", &format!("{function}{}", main(8))).0, "5\n1x\n");
    let err = report("edit-requires", &format!("{function}{}", main(0)));
    assert!(err.starts_with("error R012") && err.contains("n = 0"), "{err}");
    let err = report("edit-ensures", &format!("{function}{}", main(7)));
    assert!(err.starts_with("error R013") && err.contains("n = 4"), "{err}");
}

// ---------------------------------------------------------------- old

/// Structs, and `half`, which looks at a text in a contract.
const OLD: &str = "\
pub struct User {
  name: Text,
  age: Int,
}

pub struct Board {
  cells: [Int; 40],
}

fn half(read t: Text) -> Text {
  return copy(t[0..len(t) / 2]);
}

";

/// Rows H9a and F7 use private and public functions with `old`. Native code has the contracts
/// of the public ones only.
#[test]
fn old_values_in_ensures() {
    let run = |name: &str, functions: &str, body: &str| prints(name, &format!("{OLD}{functions}"), body);
    let functions = "pub fn add(edit items: List<Int>, x: Int)\n  ensures len(items) == old(len(items)) + 1\n{\n  push(edit items, x);\n}\n\
        pub fn grow(edit t: Text, n: Int) -> Int\n  ensures t[0..len(old(copy(t)))] == old(copy(t))\n  ensures n == old(n) && result == old(n + len(t)) && len(t) > old(len(half(t)))\n{\n  let size = len(t);\n  append(edit t, to_text(n));\n  return n + size;\n}\n\
        pub fn rename(take u: User, edit b: Board, edit users: List<User>) -> User\n  ensures old(copy(u)).age == result.age && old(copy(u.name)) != result.name && old(b).cells[3] + 1 == b.cells[3]\n  ensures old(copy(users))[0].name == old(copy(users[0].name)) && old(len(users)) == len(users) + 1\n{\n  b.cells[3] = b.cells[3] + 1;\n  let first = remove(edit users, 0);\n  return User { name: take first.name, age: u.age };\n}\n";
    let body = "  var items = list [1, 2];\n  add(edit items, 5);\n  print(items[2]);\n  var t = to_text(1234);\n  print(grow(edit t, 7));\n  print(t);\n  \
        var b = Board { cells: [4; 40] };\n  var users = list [User { name: to_text(77), age: 1 }, User { name: to_text(78), age: 2 }];\n  let u = rename(User { name: to_text(5), age: 9 }, edit b, edit users);\n  print(u.name);\n  print(u.age);\n  print(b.cells[3]);\n  print(len(users));";
    assert_eq!(run("old", functions, body), "5\n11\n12347\n77\n9\n5\n1\n");
    // The same without `pub`: nothing of it is in native code.
    assert_eq!(run("old-private", &functions.replace("pub fn", "fn"), body), "5\n11\n12347\n77\n9\n5\n1\n");
}

/// A `match` and a value that is made for a moment, both inside `old` and around it.
#[test]
fn old_with_a_match() {
    let functions = "pub fn put(edit o: Option<Text>, take next: Text)\n  \
        ensures old(match copy(o) { Option.Some { value } => copy(value), Option.None => to_text(0) }) != old(copy(next))\n  \
        ensures old(match o { Option.Some { value } => len(value), Option.None => 0 }) < 5\n  \
        ensures match old(copy(o)) { Option.Some { value } => len(value) < 5, Option.None => true }\n  \
        ensures match o { Option.Some { value } => value == old(copy(next)), Option.None => false }\n{\n  o = Option.Some { value: take next };\n}\n";
    let body = "  var o = Option<Text>.None;\n  put(edit o, to_text(12));\n  put(edit o, to_text(345));\n  match o {\n    Option.Some { value } => {\n      print(value);\n    }\n    Option.None => {}\n  }";
    assert_eq!(prints("old-match", functions, body), "345\n");
}

/// H9a: each way out frees the old values once. `VET_COUNT` counts what is left. H9b: a
/// private function has none in native code.
#[test]
fn old_values_end_on_each_way_out() {
    let function = "fn f(take t: Text, n: Int) -> Text\n  errors E\n  ensures len(result) > len(old(copy(t))) && old(copy(t)) != result\n{\n  let more = to_text(n);\n  for i in 0..3 {\n    if i == n {\n      fail E.Stop { at: i };\n    }\n    let other = to_text(i);\n    if i == n - 4 {\n      break;\n    }\n  }\n  \
        let last = risky(n - 5)?;\n  if n == 4 {\n    return joined(t, more);\n  }\n  var all = take t;\n  append(edit all, last);\n  return all;\n}\nfn joined(read a: Text, read b: Text) -> Text {\n  var out = copy(a);\n  append(edit out, b);\n  return out;\n}\n";
    let body = "  for n in 0..10 {\n    let t = f(to_text(500), n) catch {\n      E.Stop { at } => to_text(0 - at),\n    };\n    print(t);\n  }";
    let want = "0\n-1\n-2\n500-200\n5004\n5000\n500100\n500200\n-3\n-4\n";
    assert_eq!(prints("H9a", &format!("pub {function}"), body), want);
    assert_eq!(prints("H9b", function, body), want);
    // The end of a function without a result, and a `return` in the middle.
    let shrink = "pub fn shrink(edit t: Text, n: Int)\n  ensures len(t) <= len(old(copy(t)))\n{\n  if n == 0 {\n    return;\n  }\n  t = to_text(n);\n}\n";
    assert_eq!(prints("old-end", shrink, "  var t = to_text(123);\n  shrink(edit t, 0);\n  shrink(edit t, 45);\n  print(t);"), "45\n");
}

/// The value of a `debug` clause is in no native program, and the one of its neighbour is.
#[test]
fn old_in_a_debug_clause() {
    let function = "pub fn f(edit t: Text)\n  errors E\n  debug ensures old(copy(t)) != \"debug\"\n  ensures len(old(copy(t))) < len(t)\n  debug ensures old(len(t)) < len(t)\n{\n  let more = risky(len(t))?;\n  append(edit t, more);\n}\n";
    let body = "  var t = to_text(12);\n  for i in 0..2 {\n    f(edit t) catch {\n      _ => print(\"stop\"),\n    };\n    print(t);\n  }";
    assert_eq!(prints("old-debug", function, body), "12200\nstop\n12200\n");
    let c = |text: &str| {
        let src = Source::new("t.vet", text);
        emit_c(&program(&src), &src)
    };
    // The text of the source is in a report only.
    let whole = format!("{TOOLS}{function}{}", main_with(body));
    let olds = |c: &str| c.lines().filter(|l| ["vet_text o", "int64_t o"].iter().any(|start| l.trim().strip_prefix(start).is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit())))).count();
    assert_eq!(olds(&c(&whole)), 1);
    // Without a clause that native code has, the C text is that of a function with no `ensures`.
    // The other clauses stay as comments, so that all numbers of lines are equal.
    let debug = whole.replace("  ensures len", "  // ensures len");
    let none = debug.replace("  debug ensures", "  // debug ensures");
    // An old value has a number too, so the ones after it are higher.
    let rename = |text: String| text.replace("v3_more", "v1_more").replace("v4_more", "v1_more");
    assert_eq!(rename(c(&debug)), rename(c(&none)));
    let private = whole.replace("pub fn f(", "fn f(");
    assert_eq!(rename(c(&private)), rename(c(&none.replace("pub fn f(", "fn f("))));
}

/// `T` is an Int, a text and a list. The copy for `Int` has no owned value.
#[test]
fn old_in_a_generic_function() {
    // `==` does not work on `T`, so `count` reads the values.
    let functions = "fn count<T>(read a: T, read b: T) -> Int {\n  return len(list [copy(a), copy(b)]);\n}\npub fn swap_in<T>(edit place: T, take next: T) -> T\n  ensures count(result, old(copy(place))) == 2 && count(old(copy(next)), place) == 2\n{\n  let before = take place;\n  place = take next;\n  return before;\n}\n\
        pub fn add<T>(edit items: List<T>, take x: T)\n  ensures len(items) == old(len(items)) + 1 && count(items[len(items) - 1], old(copy(x))) == 2\n{\n  push(edit items, take x);\n}\n";
    let body = "  var n = 1;\n  print(swap_in(edit n, 2));\n  var t = to_text(3);\n  print(swap_in(edit t, to_text(4)));\n  print(t);\n  var ts = list [to_text(5)];\n  add(edit ts, to_text(6));\n  let was = swap_in(edit ts, list [to_text(7)]);\n  print(was[1]);\n  print(ts[0]);\n  var ns = list [8];\n  add(edit ns, 9);\n  print(ns[1]);";
    assert_eq!(prints("old-generic", functions, body), "1\n3\n4\n6\n7\n9\n");
}

/// `==` on a `T` compares an old text, and each way out frees it.
#[test]
fn old_in_a_function_with_where() {
    let function = "pub fn put<T>(edit place: T, take next: T, n: Int) -> Bool\n  where T: Equal\n  errors E\n  \
        ensures place == old(copy(next)) && result == (old(copy(place)) != place)\n{\n  let is_new = place != next;\n  if n == 0 {\n    fail E.Stop { at: 0 };\n  }\n  place = take next;\n  return is_new;\n}\n";
    let body = "  var t = to_text(1);\n  for n in 0..3 {\n    let is_new = put(edit t, to_text(23), n) catch {\n      _ => false,\n    };\n    print(is_new);\n    print(t);\n  }\n  var i = 4;\n  print(put(edit i, 5, 1) catch { _ => false });\n  print(i);";
    assert_eq!(prints("old-where", function, body), "false\n1\ntrue\n23\nfalse\n23\ntrue\n5\n");
    let call = main_with("  var t = to_text(1);\n  print(put(edit t, to_text(23), 1) catch { _ => false });");
    let err = report("old-where-broken", &format!("{TOOLS}{}{call}", function.replace("  place = take next;\n", "")));
    assert!(err.starts_with("error R013") && err.contains("  value     old(copy(next)) = \"23\"\n"), "{err}");
}

/// A broken contract shows each `old(..)` with its value, and a bug inside `old` stops both
/// engines before the body runs, in the order of the text.
#[test]
fn reports_with_old() {
    let functions = format!("{OLD}pub fn add(edit items: List<Int>, read u: User, times: Int)\n  requires times < 9\n  ensures len(items) == old(len(items)) + times && old(copy(u)).age == 1 && old(copy(u.name)) != \"\"\n{{\n  print_nothing();\n  push(edit items, 4);\n}}\nfn print_nothing() {{\n}}\n");
    let main = |times: i64| main_with(&format!("  var items = list [1, 2, 3];\n  add(edit items, User {{ name: to_text(6), age: 1 }}, {times});\n  print(len(items));"));
    assert_eq!(assert_same("old-right", &format!("{functions}{}", main(1))).0, "4\n");
    let err = report("old-broken", &format!("{functions}{}", main(2)));
    for part in ["error R013: contract broken: len(items) == old(len(items)) + times && ", "  value     old(len(items)) = 3\n", "  value     old(copy(u)).age = 1\n", "  value     old(copy(u.name)) = \"6\"\n", "  value     times = 2\n", "  blame     add\n"] {
        assert!(err.contains(part), "{part}\n{err}");
    }
    let first = "pub fn first(edit xs: List<Int>, d: Int)\n  effects Console\n  ensures len(xs) == 0 || old(xs[0]) == xs[0] || old(10 / d) == 1\n  ensures old(xs[1]) == 1\n{\n  print(\"body\");\n}\n";
    let main = |xs: &str, d: i64| main_with(&format!("  var xs = {xs};\n  first(edit xs, {d});"));
    for (n, (xs, d, want)) in [("list<Int> []", 0, "error R003: index 0 is outside"), ("list [1]", 0, "error R002: division by zero"), ("list [1]", 1, "error R003: index 1 is outside")].into_iter().enumerate() {
        let (out, err) = assert_same(&format!("old-bug-{n}"), &format!("{first}{}", main(xs, d)));
        assert!(out.is_empty() && err.starts_with(want) && err.contains("  blame     first\n"), "{out}{err}");
    }
    assert_eq!(assert_same("old-no-bug", &format!("{first}{}", main("list [1, 1]", 2))).0, "body\n");
    // A name of a pattern looks into the old value, which lives until the report is written.
    let drop = "pub fn drop(edit o: Option<Text>)\n  ensures match old(copy(o)) { Option.Some { value } => len(value) < 3, Option.None => true }\n{\n  o = Option.None;\n}\n";
    let err = report("old-pattern", &format!("{drop}{}", main_with("  var o = Option.Some { value: to_text(1234) };\n  drop(edit o);\n  print(1);")));
    assert!(err.starts_with("error R013") && err.contains("  value     value = \"1234\"\n"), "{err}");
    // `requires` comes first.
    let checked = first.replace("  ensures len", "  requires len(xs) > 1\n  ensures len");
    assert!(report("old-requires", &format!("{checked}{}", main("list [1]", 0))).starts_with("error R012"));
}

// ---------------------------------------------------------------- parts and characters

/// Functions for the tests with parts. `cut` makes a text of its own, `count` counts
/// characters, and `mixed` has characters of 1, 2, 3 and 4 bytes: a, é, €, 😀. The grammar
/// has no part of a part, but `print_part` makes one when it gets a part.
const PARTS: &str = "\
fn print_part(read t: Text, from: Int, to: Int)
  effects Console
{
  print(t[from..to]);
}


fn mixed() -> Text {
  return copy(\"aé€😀\");
}

fn cut(read t: Text, from: Int, to: Int) -> Text {
  return copy(t[from..to]);
}

fn count(read t: Text) -> Int {
  var n = 0;
  for c in t {
    n = n + 1;
  }
  return n;
}

fn bump(edit n: Int) -> Int {
  n = n + 1;
  return n;
}

";

fn parts(name: &str, functions: &str, body: &str) -> String {
    prints(name, &format!("{PARTS}{functions}"), body)
}

/// The reports of many cases that each end with a bug, from one native program. Each case
/// is the body of a function. The interpreter must give the same reports.
fn bugs(name: &str, functions: &str, cases: &[String]) -> Vec<String> {
    let mut code = format!("{TOOLS}{PARTS}{functions}");
    for (i, body) in cases.iter().enumerate() {
        code.push_str(&format!("fn case_{i}()\n  effects Console\n{{\n{body}\n}}\n"));
    }
    code.push_str("pub fn main() {\n}\n");
    let src = Source::new("t.vet", &code);
    let names: Vec<String> = (0..cases.len()).map(|i| format!("case_{i}")).collect();
    let exe = folder(name).join("t");
    let want: Vec<_> = on_big_stack(|| {
        let p = strip(&program(&src));
        names.iter().map(|n| expected(&p, &src, index_of(&p, n), vec![], 1_000_000).expect("the case finishes")).collect()
    })
    .expect("a thread");
    let _core = Core::take();
    build_cases(&src, &names, &[], &exe, "").unwrap_or_else(|e| panic!("{name}: {e}"));
    want.into_iter()
        .enumerate()
        .map(|(i, want)| {
            let got = std::process::Command::new(&exe).arg(i.to_string()).output().expect("the program starts");
            assert_eq!((text(&got.stdout), text(&got.stderr), got.status.code().expect("no signal")), want, "{name}: {}", cases[i]);
            assert!(want.1.starts_with("error R"), "no bug in {}", cases[i]);
            want.1
        })
        .collect()
}

/// Nobody frees a part, and it reads the bytes of its text. `VET_LIMIT` refuses each
/// block of more than 8 bytes, so a copy of one of these parts would stop the program.
#[test]
fn parts_are_not_copied() {
    let body = "  let t = \"0123456789abcdefghij\";\n  print(t[2..15]);\n  print(show(t[1..20]));\n  print(t[0..12] == \"0123456789ab\");\n  let n = 3;\n  print_part(t[n..n + 10], 1, 10);\n  print(len(t[n..len(t)]));\n  print(count(t[5..19]));";
    assert_eq!(parts("part", "", body), "23456789abcde\n19\ntrue\n456789abc\n17\n14\n");
    let dir = folder("part-limit");
    std::fs::write(dir.join("t.vet"), format!("{TOOLS}{PARTS}{}", main_with(body))).expect("writable");
    let _core = Core::take();
    let out = vet_command(&dir, &["run", "t.vet"]).env("VET_CFLAGS", format!("{} -DVET_LIMIT=8", flags())).output().expect("vet runs");
    assert_eq!((text(&out.stderr).as_str(), out.status.code()), ("", Some(0)));
}

/// Row I1: the copy has its own bytes, so it can grow, and the text stays.
#[test]
fn copy_of_a_part_can_grow() {
    let out = parts(
        "part-copy",
        "struct Pair {\n  a: Text,\n  b: Text,\n}\n",
        "  var t = make_text(123456);\n  var u = copy(t[1..3]);\n  append(edit u, \"xyz\");\n  append(edit u, t[3..6]);\n  print(u);\n  print(t);\n  append(edit t, u[0..2]);\n  print(t);\n  \
         let p = Pair { a: copy(t[0..1]), b: copy(u[0..0]) };\n  print(p.a);\n  print(len(p.b));\n  append(edit u, copy(u[0..2]));\n  print(u);\n  t = copy(t[2..4]);\n  print(t);\n  print(eat(copy(t[0..1])));",
    );
    assert_eq!(out, "23xyz456\n123456\n12345623\n1\n0\n23xyz45623\n34\n1\n");
}

#[test]
fn empty_part_at_the_end() {
    let out = parts(
        "part-empty",
        "",
        "  let t = mixed();\n  let n = len(t);\n  print(n);\n  print(len(t[n..n]));\n  print(t[0..0] == t[n..n]);\n  print(t[n..n] == \"\");\n  print(t[0..n] == t);\n  print(len(\"\"[0..0]));\n  print(count(t[n..n]));\n  print(copy(t[n..n]));",
    );
    assert_eq!(out, "10\n0\ntrue\ntrue\ntrue\n0\n0\n\n");
}

/// The text lives until the end of the statement, and is then freed once.
#[test]
fn part_of_a_made_text() {
    let out = parts(
        "part-made",
        "struct User {\n  name: Text,\n  n: Int,\n}\nfn make_user(n: Int) -> User {\n  return User { name: to_text(n), n: n };\n}\n\
         fn first(take t: Text) -> Text {\n  return copy((take t)[0..1]);\n}\nfn tail(n: Int) -> Int\n  errors E\n{\n  return show(risky(n)?[1..len(\"100\")]);\n}\n",
        "  print(make_text(12345)[1..3]);\n  print(show(make_text(12345)[1..4]));\n  if make_text(77)[0..1] == \"7\" && make_text(12)[1..2] != make_text(12)[0..1] {\n    print(1);\n  }\n  \
         var x = make_text(98765);\n  x = copy((take x)[1..4]);\n  print(x);\n  print(first(take x));\n  print(make_user(4567).name[1..3]);\n  let u = make_user(89);\n  print(u.name[1..2]);\n  \
         print_part(make_text(1234)[0..3], 1, 3);\n  print(tail(2) catch {\n    E.Stop { at } => at,\n  });\n  print(tail(3) catch {\n    E.Stop { at } => at + 100,\n  });\n  \
         while make_text(5)[0..1] != \"5\" {\n  }\n  let len_of = match show(make_text(321)[0..2]) {\n    2 => copy(make_text(654)[0..2]),\n    _ => make_text(0),\n  };\n  print(len_of);",
    );
    assert_eq!(out, "23\n3\n1\n876\n8\n56\n9\n23\n2\n103\n65\n");
}

/// A text and a part, looked at. No name looks into the text, so a case can change it.
#[test]
fn match_on_a_part_of_a_text() {
    let functions = "fn kind(read t: Text) -> Int {\n  return match t { \"\" => 0, \"a\" => 1, \"é\" => 2, \"a\\n\\\"b\" => 3, \"ab\" => 4, _ => -1 };\n}\n\
         fn word(read t: Text, from: Int, to: Int) -> Text {\n  match t[from..to] {\n    \"one\" => {\n      return to_text(1);\n    }\n    \"two\" => {\n      return copy(t[from..to - 1]);\n    }\n    _ => {\n    }\n  }\n  return \"-\";\n}\n\
         fn grown(edit t: Text) -> Int {\n  match t {\n    \"a\" => {\n      append(edit t, \"b\");\n    }\n    \"ab\" => {\n      t = to_text(12345678);\n    }\n    _ => {\n      let old = take t;\n      t = \"a\";\n      return len(old);\n    }\n  }\n  return len(t);\n}\n\
         struct Named {\n  name: Text,\n  other: Option<Text>,\n}\n";
    let out = parts(
        "match-text",
        functions,
        "  for t in 0..3 {\n    print(kind(\"aé\"[0..t * (t + 1) / 2]));\n  }\n  print(kind(\"é\"));\n  print(kind(\"a\\n\\\"b\"));\n  print(kind(copy(\"ab\")));\n  print(kind(\"b\"));\n  \
         print(word(\"one two six\", 0, 3));\n  print(word(\"one two six\", 4, 7));\n  print(word(\"one two six\", 8, 11));\n  \
         var t = \"a\";\n  for i in 0..4 {\n    print(grown(edit t));\n    print(t);\n  }\n  \
         let u = Named { name: to_text(7), other: Option.Some { value: to_text(8) } };\n  match u.name {\n    \"7\" => {\n      print(\"seven\");\n    }\n    _ => {\n    }\n  }\n  \
         match u.other {\n    Option.Some { value } => {\n      print(match value { \"7\" => 1, \"8\" => 2, _ => 3 });\n    }\n    Option.None => {\n    }\n  }\n  \
         var n = 0;\n  print(match \"abc\"[bump(edit n)..bump(edit n)] { \"b\" => n, _ => 0 });\n  match t { _ => { print(\"all\"); } }\n  match t[0..1] { _ => { print(\"all\"); } }\n  \
         while true {\n    match make_text(n)[0..1] { \"5\" => { break; } \"4\" => { n = 5; continue; } _ => { n = n + 1; } }\n  }\n  print(n);",
    );
    assert_eq!(out, "0\n1\n-1\n2\n3\n4\n-1\n1\ntw\n-\n2\nab\n8\n12345678\n8\na\n2\nab\nseven\n2\n2\nall\nall\n5\n");
}

/// Row P1: a case that owns the text frees it once, whichever runs.
#[test]
fn match_on_a_text_that_is_taken() {
    let functions = "fn f(take t: Text, n: Int) -> Text\n  errors E\n{\n  match take t {\n    \"1\" => {\n      return risky(n)?;\n    }\n    \"2\" => {\n      print_nothing();\n    }\n    _ => {\n      fail E.Stop { at: n };\n    }\n  }\n  return \"two\";\n}\nfn print_nothing() {\n}\n\
         fn g(take t: Text) -> Text {\n  var x = take t;\n  x = match take x { \"1\" => \"one\", \"2\" => to_text(22), _ => make_text(33) };\n  return x;\n}\n";
    let out = parts(
        "P1",
        functions,
        "  match make_text(1) {\n    \"a\" => {\n      print(1);\n    }\n    _ => {\n      print(2);\n    }\n  }\n  match make_text(5) {\n    \"5\" => {\n      print(5);\n    }\n    _ => {\n    }\n  }\n  \
         for n in 0..4 {\n    print(f(make_text(n), n) catch {\n      E.Stop { at } => to_text(at * 100),\n    });\n    print(g(make_text(n)));\n  }\n  \
         var t = make_text(9);\n  match take t {\n    \"9\" => {\n      t = \"again\";\n    }\n    _ => {\n      t = \"\";\n    }\n  }\n  print(t);\n  \
         print(match \"lit\" { \"lit\" => 1, _ => 0 });\n  match make_text(1) { _ => { print(\"all\"); } }\n  for n in 0..3 {\n    match (make_text(n + 10))[1..2] { \"1\" => { continue; } _ => { print(n); } }\n  }\n  \
         print(match (take t)[0..1] { \"a\" => make_text(6), _ => make_text(7) });",
    );
    assert_eq!(out, "2\n5\n0\n33\n100\none\ntwo\n22\n300\n33\nagain\n1\nall\n0\n2\n6\n");
}

/// A case of an `Option` owns the text, and then a case for the text ends it.
#[test]
fn match_on_a_text_inside_an_option() {
    let functions = "fn word(take o: Option<Text>) -> Text {\n  match take o {\n    Option.Some { value } => {\n      return match take value { \"1\" => \"one\", _ => to_text(2) };\n    }\n    Option.None => {\n    }\n  }\n  return \"none\";\n}\n";
    let out = parts("match-option", functions, "  print(word(Option.Some { value: make_text(1) }));\n  print(word(Option.Some { value: make_text(5) }));\n  print(word(Option.None));");
    assert_eq!(out, "one\n2\nnone\n");
}

/// The cases do not nest in C, so their number has no limit there.
#[test]
fn match_with_many_texts() {
    let number = |name: &str, on: &str, count: i64| {
        let cases: String = (0..count).map(|i| format!("    \"{i}\" => {i},\n")).collect();
        format!("fn {name}(read t: Text) -> Int {{\n  return match {on} {{\n{cases}    _ => -1,\n  }};\n}}\n")
    };
    // `a_matched_text_is_freed_once` in `tests/native.rs` says why the made text is apart.
    let functions = number("number", "t", 3000) + &number("made", "copy(t)", 1000);
    let out = parts("match-many", &functions, "  print(number(make_text(2999)));\n  print(number(\"3000\"));\n  print(made(make_text(999)));\n  print(made(\"1000\"));");
    assert_eq!(out, "2999\n-1\n999\n-1\n");
}

#[test]
fn part_out_of_range_is_r003() {
    let one = |from: &str, to: &str| format!("  let t = make_text(12345);\n  let a = {from};\n  let b = {to};\n  print(\"before\");\n  print(t[a..b]);");
    let max = "9223372036854775807";
    let mut cases = vec![one("0 - 1", "3"), one("2", "6"), one("3", "2"), one("6", "7"), one("0 - 9223372036854775807 - 1", max), one("1", "0 - 1"), one(max, max)];
    cases.extend(
        [
            "  let t = make_text(12345);\n  print(t[0..9]);",
            "  let t = make_text(12345);\n  print(t[0..len(t) + 1]);",
            "  let t = make_text(12345);\n  let n = 9;\n  print(t[n..n]);",
            "  print(make_text(12345)[2..len(make_text(1234567))]);",
            "  let t = make_text(12345);\n  print(t[len(t)..2]);",
            "  var n = 5;\n  let t = make_text(12345);\n  print(t[bump(edit n)..bump(edit n)]);",
            "  let t = make_text(12345);\n  print_part(t[1..4], 0, 4);",
            // The range comes before the cut.
            "  let t = mixed();\n  print(t[2..99]);",
        ]
        .map(String::from),
    );
    let all = bugs("part-range", "", &cases);
    assert!(all.iter().all(|r| r.starts_with("error R003: part ")), "{all:#?}");
    assert!(all[0].starts_with("error R003: part -1..3 is outside a text of length 5\n"), "{}", all[0]);
    assert!(all[0].ends_with(": t[a..b]\n  value     a = -1\n  value     b = 3\n  value     len(t) = 5\n  blame     case_0\n"), "{}", all[0]);
    assert!(all[7].ends_with(": t[0..9]\n  value     len(t) = 5\n  blame     case_7\n"), "{}", all[7]);
    assert!(all[8].contains("  value     len(t) + 1 = 6\n  value     len(t) = 5\n"), "{}", all[8]);
    assert!(all[9].contains("  value     n = 9\n  value     len(t) = 5\n"), "{}", all[9]);
    assert!(all[11].contains("  value     len(t) = 5\n  blame"), "{}", all[11]);
    assert!(all[12].contains("  value     bump(edit n) = 6\n  value     bump(edit n) = 7\n"), "{}", all[12]);
    // The interpreter also knows where the bad end was made.
    let src = Source::new("t.vet", &format!("{}{}", PARTS, main_with("  let t = \"abc\";\n  let a = 1;\n  let b = a + 3;\n  print(t[a..b]);")));
    let p = program(&src);
    let Outcome::Bug(r) = call(&p, index_of(&p, "main"), vec![], &Limits { steps: 1000, depth: 10 }, &mut String::new()) else { panic!("a bug") };
    let Some(Created::At { span, .. }) = r.created else { panic!("{:?}", r.created) };
    assert_eq!(&src.text[span.start as usize..span.end as usize], "a + 3");
}

/// Each place inside the characters of 2, 3 and 4 bytes, as the start and as the end.
#[test]
fn cut_inside_a_character_is_r007() {
    let inner = [2, 4, 5, 7, 8, 9];
    let mut cases: Vec<String> = vec![];
    for n in inner {
        cases.push(format!("  let t = mixed();\n  let n = {n};\n  print(t[0..n]);"));
        cases.push(format!("  let t = mixed();\n  let n = {n};\n  print(t[n..len(t)]);"));
    }
    cases.push("  let t = mixed();\n  print(t[2..4]);".to_string());
    // A part of a part counts from its own start.
    cases.push("  print_part(mixed()[3..10], 1, 3);".to_string());
    let all = bugs("part-cut", "", &cases);
    for (r, n) in all.iter().zip(inner.iter().flat_map(|n| [n, n])) {
        assert!(r.starts_with(&format!("error R007: byte {n} is inside a character, so the text cannot be cut there\n  at ")), "{r}");
        assert!(r.contains(&format!("  value     n = {n}\n  blame")), "{r}");
    }
    assert!(all[12].starts_with("error R007: byte 2 ") && all[13].starts_with("error R007: byte 1 "), "{all:#?}");
    let borders = parts("part-borders", "", "  let t = mixed();\n  print(t[0..1]);\n  print(t[1..3]);\n  print(t[3..6]);\n  print(t[6..10]);\n  print_part(t[1..10], 2, 5);\n  let n = 3;\n  print(t[n..6] == \"€\");");
    assert_eq!(borders, "a\né\n€\n😀\n€\ntrue\n");
}

#[test]
fn for_gives_character_numbers() {
    let out = parts(
        "for-text",
        "",
        "  for c in \"aé€😀\" {\n    print(c);\n  }\n  let t = mixed();\n  for c in t {\n    if c == 'é' || c == '😀' {\n      print(c);\n    }\n  }\n  for c in t[1..6] {\n    print(c);\n  }\n  for c in \"\" {\n    print(c);\n  }\n  \
         for c in \"\u{0}\u{7f}\u{80}\u{7ff}\u{800}\u{ffff}\u{10000}\u{10ffff}\" {\n    print(c);\n  }\n  print(count(t));\n  print(len(t));\n  print('a');\n  print('\\n');\n  print('\\'' + 1);",
    );
    let limits = "0\n127\n128\n2047\n2048\n65535\n65536\n1114111\n";
    assert_eq!(out, format!("97\n233\n8364\n128512\n233\n128512\n233\n8364\n{limits}4\n10\n97\n10\n40\n"));
}

/// The loop looks at its text once, at the start. `continue` goes to the next character.
#[test]
fn loops_over_a_text() {
    let out = parts(
        "for-ways",
        "fn upper(read t: Text) -> Int {\n  var n = 0;\n  for c in t {\n    if c < 'A' || c > 'Z' {\n      continue;\n    }\n    n = n + 1;\n    if n == 3 {\n      break;\n    }\n  }\n  return n;\n}\n\
         fn find(read t: Text, wanted: Int) -> Int {\n  var at = 0;\n  for c in t {\n    if c == wanted {\n      return at;\n    }\n    at = at + 1;\n  }\n  return -1;\n}\n\
         fn pairs(read a: Text, read b: Text) -> Int {\n  var same_ones = 0;\n  for x in a {\n    for y in b {\n      if x != y {\n        continue;\n      }\n      same_ones = same_ones + 1;\n      if x == '.' {\n        break;\n      }\n    }\n  }\n  return same_ones;\n}\n\
         fn give(take t: Text) -> Text {\n  for c in t {\n    if c == '2' {\n      return t;\n    }\n  }\n  return to_text(0);\n}\n",
        "  print(upper(\"aBcDeFGH\"));\n  print(find(mixed(), '€'));\n  print(find(mixed(), 'x'));\n  print(pairs(\"a.b.\", \"..ab\"));\n  print(give(make_text(123)));\n  print(give(make_text(13)));\n  \
         var other = make_text(1);\n  for c in make_text(987) {\n    let kept = take other;\n    other = make_text(c);\n    append(edit other, kept[0..1]);\n  }\n  print(other);\n  \
         var t = make_text(45);\n  for c in copy(t) {\n    append(edit t, to_text(c));\n  }\n  print(t);\n  for c in (take t)[0..2] {\n    t = make_text(c);\n    print(t);\n  }",
    );
    assert_eq!(out, "3\n2\n-1\n4\n123\n0\n555\n455253\n52\n53\n");
}

/// Row H10d: the loop owns the text that it goes over, and each way out frees it once.
#[test]
fn a_loop_over_a_made_text_frees_it_once() {
    let out = parts(
        "for-made",
        "fn ways(way: Int) -> Int\n  errors E\n{\n  var n = 0;\n  for c in make_text(12345) {\n    let inner = make_text(c);\n    if way == 1 {\n      break;\n    }\n    if way == 2 {\n      return eat(take inner);\n    }\n    \
         if way == 3 {\n      continue;\n    }\n    if way == 4 {\n      n = n + len(risky(n + 1)?);\n    }\n    if way == 5 {\n      fail E.Stop { at: c };\n    }\n    for d in same(make_text(77)) {\n      if d == '7' && way == 6 {\n        return d;\n      }\n      \
         if way == 7 {\n        break;\n      }\n    }\n    n = n + 1;\n  }\n  return n;\n}\n\
         struct User {\n  name: Text,\n  other: Text,\n}\nfn make_user() -> User {\n  return User { name: to_text(12), other: to_text(3) };\n}\n",
        "  for way in 0..8 {\n    print(ways(way) catch {\n      E.Stop { at } => at + 1000,\n    });\n  }\n  for c in make_user().name {\n    print(c);\n  }\n  for c in make_user().name[1..2] {\n    print(c);\n    break;\n  }",
    );
    assert_eq!(out, "5\n0\n2\n0\n1005\n1049\n55\n5\n49\n50\n50\n");
}

/// Row H5d: the start is read before the end changes the variable (O10).
#[test]
fn ends_are_read_from_left_to_right() {
    let out = parts(
        "part-order",
        "struct Reader {\n  source: Text,\n  at: Int,\n}\nfn step(edit r: Reader) -> Int {\n  r.at = r.at + 2;\n  return r.at;\n}\nfn two(read a: Text, read b: Text) -> Int {\n  return len(a) * 10 + len(b);\n}\n",
        "  let source = make_text(123456);\n  var from = 1;\n  print(source[from..bump(edit from)]);\n  print(source[from..bump(edit from) + 1]);\n  print(source[bump(edit from) - 4..from]);\n  print(from);\n  \
         var r = Reader { source: make_text(987654), at: 0 };\n  print(copy(r.source)[r.at..step(edit r)]);\n  print(copy(r.source[r.at..4]));\n  let words = [make_text(12), make_text(345)];\n  var i = 0;\n  print(words[i][0..bump(edit i)]);\n  \
         print(words[i][0..i]);\n  print(two(source[i..4], source[0..bump(edit i)]));\n  print(i);\n  i = 0;\n  print(byte_at(source, i) * 1000 + byte_at(source, bump(edit i)));\n  print(byte_at(words[i], bump(edit i)));\n  for c in words[i - 1][i - 2..bump(edit i) - 1] {\n    print(c + i);\n  }",
    );
    assert_eq!(out, "2\n34\n1234\n4\n98\n76\n1\n3\n32\n2\n49050\n53\n54\n55\n");
}

#[test]
fn byte_at_limits() {
    let out = parts(
        "byte-at",
        "fn sum(read t: Text) -> Int {\n  var all = 0;\n  for i in 0..len(t) {\n    all = all + byte_at(t, i);\n  }\n  return all;\n}\n",
        "  let t = mixed();\n  print(byte_at(t, 0));\n  print(byte_at(t, len(t) - 1));\n  print(byte_at(t, 1));\n  print(byte_at(t, 2));\n  print(sum(t[0..3]));\n  print(byte_at(make_text(5), 0) == '5');\n  print(byte_at(t[1..3], 1));\n  print(byte_at(\"\\n\", 0));",
    );
    assert_eq!(out, "97\n128\n195\n169\n461\ntrue\n169\n10\n");
    let cases = [
        "  let t = make_text(1234);\n  let i = 4;\n  print(byte_at(t, i));",
        "  let t = make_text(1234);\n  let i = -1;\n  print(byte_at(t, i));",
        "  print(byte_at(\"\", 0));",
        "  let t = make_text(1234);\n  print(byte_at(t, len(t)));",
        "  print(byte_at(make_text(1234), 9223372036854775807));",
        "  print(byte_at(make_text(1234)[1..2], 0 - 9223372036854775807 - 1));",
    ];
    let all = bugs("byte-at-range", "", &cases.map(String::from));
    assert!(all[0].starts_with("error R003: index 4 is outside a text of length 4\n"), "{}", all[0]);
    assert!(all[0].ends_with(": byte_at(t, i)\n  value     i = 4\n  value     len(t) = 4\n  blame     case_0\n"), "{}", all[0]);
    assert!(all[2].contains(" index 0 is outside a text of length 0\n") && all[2].contains("  value     len(\"\") = 0\n  blame"), "{}", all[2]);
    assert!(all[3].contains("  value     len(t) = 4\n  blame"), "{}", all[3]);
}

#[test]
fn match_on_a_character() {
    let out = parts(
        "match-char",
        "fn kind(c: Int) -> Text {\n  return match c {\n    'a' => \"first\",\n    'é' => \"two bytes\",\n    '😀' => \"four bytes\",\n    '\\n' => \"line\",\n    48 => \"zero\",\n    _ => to_text(c),\n  };\n}\n",
        "  for c in \"aé€😀\\n0\" {\n    print(kind(c));\n  }\n  match byte_at(\"b\", 0) {\n    'a' => {\n      print(1);\n    }\n    'b' => {\n      print(2);\n    }\n    _ => {\n    }\n  }",
    );
    assert_eq!(out, "first\ntwo bytes\n8364\nfour bytes\nline\nzero\n2\n");
}

#[test]
fn every_text_function_with_an_empty_text() {
    let one = |t: &str| {
        format!("  print(len({t}));\n  print(copy({t}));\n  print({t} == \"\");\n  print({t} != make_text(0)[0..0]);\n  print(count({t}));\n  print(show({t}));\n  print_part({t}, 0, 0);\n  for c in {t} {{\n    print(c);\n  }}\n  print({t});\n  print(eat(copy({t})));")
    };
    let want = "0\n\ntrue\nfalse\n0\n0\n\n\n0\n".repeat(4);
    let mut body = "  let made = copy(\"\");\n  var cut_away = make_text(5);\n  cut_away = copy(cut_away[1..1]);\n  append(edit cut_away, \"\");\n".to_string();
    body.push_str(&["\"\"", "made", "make_text(7)[1..1]", "cut_away"].map(one).join("\n"));
    body.push_str("\n  append(edit cut_away, made[0..0]);\n  append(edit cut_away, \"x\"[0..1]);\n  print(cut_away);");
    assert_eq!(parts("empty", "", &body), format!("{want}x\n"));
}

/// The source line of a report keeps what looks like a comment inside a literal.
#[test]
fn source_text_keeps_slashes_in_a_literal() {
    let cases = ["  let t = \"a//b\";\n  print(t[0..9]);  // why", "  print(\"http://x\"[0..99]);", "  print(byte_at(\"//\", '/' + '\"')); // \"", "  print(\"//\"[0 // start\n    ..9]);"];
    let all = bugs("slashes", "", &cases.map(String::from));
    for (r, line) in all.iter().zip([": t[0..9]\n", ": \"http://x\"[0..99]\n", ": byte_at(\"//\", '/' + '\"')\n", ": \"//\"[0 // start\n"]) {
        assert!(r.contains(line), "{r}");
    }
}

/// The condition in the reference never cuts a character, for texts of each width.
#[test]
fn the_reference_tests_a_start_safely() {
    let safe = "t == p || len(p) < len(t) && byte_at(t, len(p)) / 64 != 2 && t[0..len(p)] == p";
    let reference = std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/reference.md")).expect("docs/reference.md exists");
    assert!(reference.contains(&format!("`{safe}`")), "the reference has another condition");
    let functions = |condition: &str| format!("fn starts(read t: Text, read p: Text) -> Bool {{\n  return {condition};\n}}\n");
    let all = ["", "a", "é", "€", "😀", "aé", "ab", "é€", "€é", "aé€😀", "😀a", "ê", "₭"];
    let pairs: Vec<(&str, &str)> = all.iter().flat_map(|t| all.iter().map(move |p| (*t, *p))).collect();
    let body: Vec<String> = pairs.iter().map(|(t, p)| format!("  print(starts(\"{t}\", \"{p}\"));")).collect();
    let want: String = pairs.iter().map(|(t, p)| format!("{}\n", t.starts_with(p))).collect();
    assert_eq!(parts("part-start", &functions(safe), &body.join("\n")), want);
    // The shorter one stops.
    let short = functions("len(p) <= len(t) && t[0..len(p)] == p");
    assert!(bugs("part-start-short", &short, &["  print(starts(\"é\", \"a\"));".to_string()])[0].starts_with("error R007: byte 1 "));
}

/// Contracts and examples can look at parts and characters.
#[test]
fn parts_in_contracts() {
    let functions = "pub fn starts(read t: Text, read with: Text) -> Bool\n  requires len(with) == 0 || with[0..1] != \" \"\n  ensures !result || t[0..len(with)] == with\n  example starts(\"abc\", \"abc\"[0..2])\n  example starts(\"abc\"[1..3], \"b\")\n  example starts(\"a\", \"ab\") == false\n{\n  \
        if len(t) < len(with) {\n    return false;\n  }\n  return t[0..len(with)] == with;\n}\npub fn trim(take t: Text) -> Text\n  requires len(t) > 0 && byte_at(t, 0) == ' '\n{\n  return copy(t[1..len(t)]);\n}\n";
    let out = parts("part-contract", functions,"  print(starts(\"hello\", \"he\"));\n  print(starts(make_text(12), \"2\"));\n  print(trim(copy(\" é\")));");
    assert_eq!(out, "true\nfalse\né\n");
    let err = report("part-contract-bug", &format!("{functions}{}", main_with("  print(trim(copy(\"é\")));")));
    assert!(err.starts_with("error R012: contract broken: len(t) > 0 && byte_at(t, 0) == ' '\n"), "{err}");
}

// ---------------------------------------------------------------- Option

/// Needs no word anywhere, because nothing in it is owned.
#[test]
fn option_of_int_is_plain() {
    let out = prints(
        "option-int",
        "struct Point {\n  x: Int,\n  y: Int,\n}\nfn find(numbers: [Int; 4], wanted: Int) -> Option<Int>\n  example find([1, 2, 3, 4], 9) == Option.None\n  example find([1, 2, 3, 4], 2) == (Option.Some { value: 1 })\n{\n  \
         for i in 0..len(numbers) {\n    if numbers[i] == wanted {\n      return Option.Some { value: i };\n    }\n  }\n  return Option.None;\n}\n\
         fn or(o: Option<Int>, other: Int) -> Int {\n  return match o {\n    Option.Some { value } => value,\n    Option.None => other,\n  };\n}\n\
         fn clear(edit o: Option<Int>) -> Bool {\n  let had = o != Option.None;\n  o = Option.None;\n  return had;\n}\n\
         fn far(p: Point) -> Option<Point> {\n  if p.x > 5 {\n    return Option.Some { value: p };\n  }\n  return Option.None;\n}\n",
        "  let numbers = [5, 6, 7, 8];\n  print(or(find(numbers, 7), -1));\n  print(or(find(numbers, 9), -1));\n  var best = Option<Int>.None;\n  \
         for i in 0..4 {\n    match best {\n      Option.None => {\n        best = Option.Some { value: numbers[i] };\n      }\n      Option.Some { value } => {\n        best = Option.Some { value: value * 10 };\n      }\n    }\n  }\n  \
         let kept = best;\n  print(or(best, 0));\n  print(kept == best);\n  print(or(best, 0) + or(kept, 0) - or(Option.None, 9));\n  print(clear(edit best));\n  print(clear(edit best));\n  print(kept == best);\n  \
         let all = [Option.Some { value: 1.5 }, Option.None, Option<Float>.Some { value: 2.0 }];\n  print(all[0] == all[2]);\n  print(all[1] == Option.None);\n  \
         match far(Point { x: 6, y: 7 }) {\n    Option.Some { value } => {\n      print(value.y);\n    }\n    Option.None => {\n      print(0);\n    }\n  }\n  print(far(Point { x: 1, y: 1 }) == Option.None);",
    );
    assert_eq!(out, "2\n-1\n5000\ntrue\n9991\ntrue\nfalse\nfalse\nfalse\ntrue\n7\ntrue\n");
}

/// Functions on texts that can be missing.
const OPTIONS: &str = "\
fn wrap(n: Int) -> Option<Text> {
  if n < 0 {
    return Option.None;
  }
  return Option.Some { value: to_text(n) };
}

fn pass(take o: Option<Text>) -> Option<Text> {
  return o;
}

fn or_empty(take o: Option<Text>) -> Text {
  return match take o {
    Option.Some { value } => take value,
    Option.None => \"\",
  };
}

fn size(read o: Option<Text>) -> Int {
  return match o {
    Option.Some { value } => len(value),
    Option.None => -1,
  };
}

fn wrap_risky(n: Int) -> Option<Text>
  errors E
{
  return Option.Some { value: risky(n)? };
}

";

#[test]
fn option_of_text_is_owned() {
    let options = |name: &str, body: &str| prints(name, OPTIONS, body);
    let out = options(
        "option-text",
        "  let a = wrap(12);\n  let b = wrap(-1);\n  print(size(a));\n  print(size(b));\n  print(size(wrap(345)));\n  print(a == wrap(12));\n  print(a == b);\n  \
         var c = copy(a);\n  c = pass(pass(take c));\n  print(or_empty(take c));\n  c = Option.None;\n  print(size(c));\n  c = Option.Some { value: to_text(1.5) };\n  \
         print(or_empty(copy(c)));\n  wrap(7);\n  wrap(8) == c;\n  print(or_empty(pass(take a)));\n  print(or_empty(take b) == \"\");"
            .replace("  wrap(8) == c;\n", "")
            .as_str(),
    );
    assert_eq!(out, "2\n-1\n3\ntrue\nfalse\n12\n-1\n1.5\n12\ntrue\n");
    // The new value is built from the old one, and a case gives the variable a new value
    // while its names still have the text of the old one.
    let out = options(
        "option-renew",
        "  var x = wrap(5);\n  x = match take x {\n    Option.Some { value } => Option.Some { value: same(take value) },\n    Option.None => Option.None,\n  };\n  print(size(x));\n  \
         match take x {\n    Option.Some { value } => {\n      x = wrap(len(value) + 98);\n      print(value);\n    }\n    Option.None => {\n      x = Option.None;\n    }\n  }\n  print(size(x));\n  \
         match take x {\n    _ => {\n      x = wrap(1234);\n    }\n  }\n  print(size(x));\n  x = pass(match x {\n    Option.Some { value } => Option.Some { value: copy(value) },\n    Option.None => wrap(3),\n  });\n  print(size(x));\n  \
         for i in 0..3 {\n    match wrap(i - 1) {\n      Option.Some { value } => {\n        if i == 2 {\n          break;\n        }\n        print(value);\n        continue;\n      }\n      _ => {\n        print(i);\n      }\n    }\n  }",
    );
    assert_eq!(out, "1\n5\n2\n4\n4\n0\n0\n");
    // Nobody names the value, so the start of the case frees it.
    let out = options(
        "option-unnamed",
        "  let a = wrap(3);\n  let b = wrap(4);\n  match take a {\n    Option.Some => {\n      print(1);\n    }\n    Option.None => {\n    }\n  }\n  print(match take b {\n    Option.None => 0,\n    Option.Some => 2,\n  });\n  \
         match wrap(5) {\n    Option.None => {\n    }\n    _ => {\n      print(3);\n    }\n  }",
    );
    assert_eq!(out, "1\n2\n3\n");
    // Errors, with a half built value and with a `catch` that gives one.
    let out = options(
        "option-errors",
        "  for n in 1..5 {\n    let got = wrap_risky(n) catch {\n      E.Stop { at } => match at {\n        3 => Option.None,\n        _ => Option.Some { value: to_text(at * 11111) },\n      },\n    };\n    print(size(got));\n    print(or_empty(take got));\n  }",
    );
    assert_eq!(out, "3\n100\n3\n200\n-1\n\n5\n44444\n");
}

#[test]
fn option_in_a_struct_and_as_a_result() {
    let functions = format!("{OPTIONS}{}", "\
        struct Person {\n  name: Text,\n  title: Option<Text>,\n  age: Option<Int>,\n}\nenum Entry {\n  Free,\n  Used { by: Option<Person> },\n}\n\
        fn person(n: Int) -> Person {\n  return Person { name: to_text(n), title: wrap(n - 5), age: Option.Some { value: n } };\n}\n\
        fn entry(n: Int) -> Entry {\n  return match n > 0 {\n    true => Entry.Used { by: Option.Some { value: person(n) } },\n    false => Entry.Used { by: Option.None },\n  };\n}\n\
        fn shown(read p: Person) -> Text {\n  var out = copy(p.name);\n  match p.title {\n    Option.Some { value } => {\n      append(edit out, value);\n    }\n    Option.None => {\n      append(edit out, \"-\");\n    }\n  }\n  \
        match p.age {\n    Option.Some { value } => {\n      append(edit out, to_text(value));\n    }\n    Option.None => {\n    }\n  }\n  return out;\n}\n");
    let out = prints(
        "option-struct",
        &functions,
        "  var a = person(7);\n  print(shown(a));\n  print(shown(person(3)));\n  a.title = Option.None;\n  a.age = Option.None;\n  print(shown(a));\n  a.title = Option.Some { value: copy(a.name) };\n  print(shown(a));\n  \
         print(person(8).title == wrap(3));\n  print(person(8).age == Option.None);\n  let title = copy(person(9).title);\n  print(size(title));\n  \
         for n in 0..2 {\n    match entry(n * 9) {\n      Entry.Used { by } => {\n        match take by {\n          Option.Some { value } => {\n            print(shown(value));\n          }\n          Option.None => {\n            print(\"nobody\");\n          }\n        }\n      }\n      Entry.Free => {\n      }\n    }\n  }\n  \
         var row = [wrap(1), Option.None, wrap(22)];\n  row[1] = pass(copy(row[2]));\n  row[0] = Option.None;\n  print(size(row[0]) + size(row[1]) * 10 + size(row[2]) * 100);",
    );
    assert_eq!(out, "727\n3-3\n7-\n77\ntrue\nfalse\n1\nnobody\n949\n219\n");
}

/// New names in every kind of `match` and `catch`: looked at, taken, given away, not
/// named, and next to a value that changes.
#[test]
fn a_field_under_another_name() {
    let functions = format!("{OPTIONS}{}", "\
        error Lost {\n  At { name: Text, line: Int },\n}\n\
        enum Item {\n  Pair { a: Text, b: Text, size: Int },\n  Nothing,\n}\n\
        fn size_of(n: Int) -> Int {\n  return n;\n}\n\
        fn item(n: Int) -> Item {\n  return Item.Pair { a: to_text(n), b: to_text(n * 1000), size: n };\n}\n\
        fn load(n: Int) -> Text\n  errors Lost\n{\n  fail Lost.At { name: to_text(n), line: n };\n}\n\
        fn all_three(read a: Option<Text>, read b: Option<Text>, c: Option<Int>) -> Int {\n  return match a {\n    Option.Some { value: x } => match b {\n      Option.Some { value: y } => match c {\n        Option.Some { value } => len(x) * 100 + len(y) * 10 + value,\n        Option.None => -3,\n      },\n      Option.None => -2,\n    },\n    Option.None => -1,\n  };\n}\n\
        fn longest(take a: Option<Text>, take b: Option<Text>, take c: Option<Text>) -> Text {\n  match take a {\n    Option.Some { value: x } => {\n      match take b {\n        Option.Some { value: y } => {\n          match take c {\n            Option.Some { value: z } => {\n              if len(z) > len(x) {\n                return z;\n              }\n            }\n            Option.None => {\n            }\n          }\n          if len(y) > len(x) {\n            return y;\n          }\n        }\n        _ => {\n        }\n      }\n      return x;\n   }\n    Option.None => {\n    }\n  }\n  return \"none\";\n}\n\
        fn grow(edit o: Option<Text>) {\n  o = match take o {\n    Option.Some { value: old } => Option.Some { value: same(take old) },\n    Option.None => wrap(1),\n  };\n  match take o {\n    Option.Some { value: old } => {\n      var more = take old;\n      append(edit more, \"+\");\n      o = Option.Some { value: take more };\n    }\n    Option.None => {\n      o = Option.None;\n    }\n  }\n}\n\
        fn deep(take o: Option<Option<Option<Text>>>) -> Text {\n  return match take o {\n    Option.Some { value: x } => match take x {\n      Option.Some { value: y } => match take y {\n        Option.Some { value: z } => take z,\n        Option.None => \"3\",\n      },\n      Option.None => \"2\",\n    },\n    Option.None => \"1\",\n  };\n}\n");
    let out = prints(
        "renamed",
        &functions,
        "  print(all_three(wrap(1), wrap(22), Option.Some { value: 5 }));\n  print(all_three(wrap(1), Option.None, Option.None));\n  \
         print(longest(wrap(1), wrap(22), wrap(333)));\n  print(longest(wrap(1), wrap(22), Option.None));\n  print(longest(wrap(1), Option.None, wrap(4)));\n  print(longest(Option.None, wrap(2), wrap(3)));\n  \
         var o = wrap(7);\n  grow(edit o);\n  match o {\n    Option.Some { value: text } => {\n      print(text);\n    }\n    _ => {\n    }\n  }\n  \
         match item(5) {\n    Item.Pair { b: a, size: size1 } => {\n      print(a);\n      print(size_of(size1));\n    }\n    Item.Nothing => {\n    }\n  }\n  \
         let one = item(6);\n  match take one {\n    Item.Pair { a: b, b: a, size: n } => {\n      print(eat(take a) + n);\n      print(b);\n    }\n    Item.Nothing => {\n    }\n  }\n  \
         print(load(12) catch { Lost.At { name: text, line: at } => match at { 12 => take text, _ => \"no\" } });\n  print(load(13) catch { Lost.At { line: name } => to_text(name) });\n  \
         print(deep(Option.Some { value: Option.Some { value: wrap(9) } }));\n  print(deep(Option.Some { value: Option.None }));",
    );
    assert_eq!(out, "125\n-2\n333\n22\n1\nnone\n7+\n5000\n5\n10\n6\n12\n13\n9\n2\n");
}

/// A report and the place of a value use the name in the code, not the field.
#[test]
fn reports_name_the_new_name() {
    let code = "pub enum Shape {\n  Square { side: Int, name: Text },\n  Dot,\n}\n";
    let body = "{\n  return match s {\n    Shape.Square { side: width, name: label } => (100 + len(label)) / width,\n    Shape.Dot => 0,\n  };\n}\n";
    let call = |side: &str| main_with(&format!("  print(f(Shape.Square {{ side: {side}, name: \"abc\" }}));"));
    let err = report("renamed-r002", &format!("{code}fn f(read s: Shape) -> Int {body}{}", call("0")));
    assert!(err.starts_with("error R002") && err.contains("(100 + len(label)) / width") && err.contains("  value     width = 0\n") && !err.contains("side ="), "{err}");
    for (clause, start) in [("requires", "error R012"), ("ensures", "error R013")] {
        let rule = "match s { Shape.Square { side: width, name: label } => width > len(label), _ => true }";
        let err = report(&format!("renamed-{clause}"), &format!("{code}pub fn f(read s: Shape) -> Int\n  {clause} {rule}\n{body}{}", call("2")));
        assert!(err.starts_with(start) && err.contains("  value     width = 2\n") && err.contains("  value     label = \"abc\"\n"), "{err}");
    }
}

/// Here a function looks into the inner one.
#[test]
fn option_of_an_option() {
    let functions = format!("{OPTIONS}{}", "\
        fn nest(n: Int) -> Option<Option<Text>> {\n  if n == 0 {\n    return Option.None;\n  }\n  return Option.Some { value: wrap(n) };\n}\n\
        fn depth(read o: Option<Option<Text>>) -> Int {\n  return match o {\n    Option.None => 0,\n    Option.Some { value } => size(value) + 2,\n  };\n}\n\
        fn flat(take o: Option<Option<Text>>) -> Option<Text> {\n  return match take o {\n    Option.None => Option.None,\n    Option.Some { value } => take value,\n  };\n}\n");
    let out = prints(
        "option-option",
        &functions,
        "  for n in -1..2 {\n    print(depth(nest(n)));\n    print(or_empty(flat(nest(n))));\n  }\n  var a = nest(44);\n  let b = copy(a);\n  print(a == b);\n  a = Option.Some { value: Option.None };\n  print(a == b);\n  print(a == Option.None);\n  \
         print(a == (Option.Some { value: Option.None }));\n  print(depth(a));\n  a = Option.Some { value: flat(take a) };\n  print(depth(a));\n  a = nest(5);\n  match take a {\n    Option.Some { value } => {\n      a = Option.Some { value: pass(take value) };\n    }\n    _ => {\n      a = Option.None;\n    }\n  }\n  print(depth(a));\n  \
         let c = Option<Option<Int>>.Some { value: Option.Some { value: 3 } };\n  print(c == (Option.Some { value: Option.None }));",
    );
    assert_eq!(out, "1\n\n0\n\n3\n1\ntrue\nfalse\nfalse\ntrue\n1\n1\n3\nfalse\n");
}

/// The elements are owned, so the `Option` around the array is too.
#[test]
fn option_of_an_array_of_texts() {
    let functions = "struct Row {\n  cells: Option<[Text; 2]>,\n}\n\
        fn pair(n: Int) -> Option<[Text; 2]> {\n  return Option.Some { value: [to_text(n), to_text(n + 1)] };\n}\n\
        fn second(take o: Option<[Text; 2]>) -> Text {\n  return match take o {\n    Option.Some { value } => copy(value[1]),\n    Option.None => to_text(0),\n  };\n}\n";
    let out = prints(
        "option-array",
        functions,
        "  let a = pair(10);\n  let b = copy(a);\n  print(a == b);\n  print(second(take a));\n  var row = Row { cells: take b };\n  let old = copy(row);\n  row.cells = pair(20);\n  print(row == old);\n  \
         print(second(copy(row.cells)));\n  row.cells = Option.None;\n  print(second(copy(row.cells)));",
    );
    assert_eq!(out, "true\n11\nfalse\n21\n0\n");
}

/// The type names `Option<..>` have characters that no C name can have, and a program can
/// have types and names that look like what a compiler would make of them.
#[test]
fn types_with_similar_names_are_safe_in_c() {
    let code = "struct Option_Int {\n  value: Option<Int>,\n}\nstruct Option_Option_Int {\n  value: Option<Option<Int>>,\n}\nenum T5_Option {\n  None,\n  Some { value: Option<[Int; 2]> },\n}\n\
        struct Some {\n  None: Option<[Option<Int>; 2]>,\n}\nfn Option_(a: Option<Option_Int>, b: Option<T5_Option>, c: Option<Some>) -> Int {\n  var n = 0;\n  if a == Option.None {\n    n = n + 1;\n  }\n  if b == Option.None {\n    n = n + 10;\n  }\n  if c == Option.None {\n    n = n + 100;\n  }\n  return n;\n}\n";
    let out = prints(
        "option-names",
        code,
        "  let two = [1, 2];\n  let a = Option_Int { value: Option.Some { value: 3 } };\n  let b = T5_Option.Some { value: Option.Some { value: two } };\n  let c = Some { None: Option.Some { value: [Option.None, Option.Some { value: 4 }] } };\n  \
         print(Option_(Option.Some { value: a }, Option.None, Option.Some { value: c }));\n  print(Option_(Option.None, Option.Some { value: b }, Option.None));\n  let d = Option_Option_Int { value: Option.Some { value: a.value } };\n  print(d.value == Option.None);\n  print(b == T5_Option.None);",
    );
    assert_eq!(out, "10\n101\nfalse\nfalse\n");
}

/// A report writes a value as the source does, and both engines agree.
#[test]
fn a_report_shows_an_option() {
    let code = "pub fn first(read name: Option<Text>, age: Option<Int>) -> Int\n  requires name != Option.None || age == Option.None\n{\n  return 1;\n}\npub fn last(read name: Option<Text>, age: Option<Int>) -> Int\n  requires name == Option.None || age != Option.None\n{\n  return 1;\n}\n";
    let err = report("option-report", &format!("{code}{}", main_with("  print(first(Option.None, Option.Some { value: 5 }));")));
    assert!(err.contains("  value     name = Option.None\n  value     age = Option.Some { value: 5 }\n"), "{err}");
    let err = report("option-report-text", &format!("{code}{}", main_with("  print(last(Option.Some { value: to_text(5) }, Option.None));")));
    assert!(err.contains("  value     name = Option.Some { value: \"5\" }\n  value     age = Option.None\n"), "{err}");
}

// ---------------------------------------------------------------- generic types

/// `Pair<Int, Text>` is owned and `Pair<Int, Int>` is not.
const GENERICS: &str = "\
pub struct Pair<A, B> {
  a: A,
  b: B,
}

pub enum Either<A, B> {
  Nothing,
  Left { value: A },
  Right { value: B, more: List<A> },
}

fn numbers(n: Int) -> Pair<Int, Int> {
  return Pair { a: n, b: n + 1 };
}

fn named(n: Int) -> Pair<Int, Text> {
  return Pair { a: n, b: to_text(n * 11) };
}

fn turned(take p: Pair<Int, Text>) -> Pair<Text, Int> {
  let n = p.a;
  return Pair { a: take p.b, b: n };
}

fn show_pair(read p: Pair<Int, Text>) -> Int {
  return p.a * 100 + len(p.b);
}

fn either(n: Int) -> Either<Text, Int> {
  return match n {
    0 => Either.Nothing,
    1 => Either.Left { value: to_text(n) },
    _ => Either.Right { value: n, more: list [to_text(n), to_text(n * 10)] },
  };
}

fn shown(read e: Either<Text, Int>) -> Text {
  return match e {
    Either.Nothing => \"-\",
    Either.Left { value } => copy(value),
    Either.Right { more, value: n } => copy(more[n - 2]),
  };
}

";

#[test]
fn pair_of_two_types() {
    let out = prints(
        "generic-pair",
        GENERICS,
        "  let a = numbers(1);\n  let b = a;\n  print(a == b);\n  print(a.a + b.b);\n  var c = named(2);\n  let d = copy(c);\n  print(c == d);\n  c.a = 7;\n  print(c == d);\n  print(show_pair(c));\n  \
         append(edit c.b, \"+\");\n  let t = turned(take c);\n  print(t.a);\n  print(t.b);\n  let all = list [named(3), take d, Pair { a: 4, b: make_text(5) }];\n  for p in all {\n    print(p.b);\n  }\n  \
         let deep = Pair { a: Pair { a: 1.5, b: true }, b: list [Pair { a: \"x\", b: all[0].a }] };\n  print(deep.a.a);\n  print(deep.b[0].b);\n  \
         let row = [Pair { a: 'a', b: 1 }; 3];\n  print(row[2].a);\n  var last = Pair<Int, Option<Text>> { a: 1, b: Option.None };\n  last.b = Option.Some { value: make_text(77) };\n  print(match take last.b { Option.Some { value } => take value, Option.None => \"no\" });\n  let copied = copy(all);\n  print(copied == all);",
    );
    assert_eq!(out, "true\n3\ntrue\nfalse\n702\n22+\n7\n33\n22\n5\n1.5\n3\n97\n77\ntrue\n");
}

#[test]
fn generic_enum_with_payload() {
    let out = prints(
        "generic-enum",
        GENERICS,
        "  for n in 0..4 {\n    let e = either(n);\n    print(shown(e));\n    let f = copy(e);\n    print(e == f);\n    match take e {\n      Either.Right { more } => {\n        for m in more {\n          print(m);\n        }\n      }\n      Either.Left { value: x } => {\n        print(eat(take x));\n      }\n      _ => {\n      }\n    }\n  }\n  \
         let plain = Either<Int, Bool>.Left { value: 5 };\n  print(plain == Either<Int, Bool>.Nothing);\n  var e = either(1);\n  e = Either.Right { value: 2, more: list [] };\n  print(e == Either.Nothing);\n  print(match plain { Either.Left { value } => value, _ => 0 });",
    );
    assert_eq!(out, "-\ntrue\n1\ntrue\n1\n2\ntrue\n2\n20\n30\ntrue\n3\n30\nfalse\nfalse\n5\n");
}

/// A report shows a value as the program writes it, in both engines.
#[test]
fn reports_show_generic_values() {
    let bug = |name: &str, ty: &str, value: &str| {
        let word = if ty == "Pair<Int, Int>" { "" } else { "read " };
        report(name, &format!("{GENERICS}pub fn check({word}p: {ty}, n: Int)\n  requires p == p && n > 1\n{{\n}}\n{}", main_with(&format!("  let p = {value};\n  print(1);\n  check(p, 1);"))))
    };
    for (name, ty, value, shown) in [
        ("generic-report-1", "Pair<Int, Int>", "Pair { a: 1, b: 2 }", "p = Pair { a: 1, b: 2 }"),
        ("generic-report-2", "Pair<Int, List<Pair<Bool, Text>>>", "Pair { a: 1, b: list [Pair { a: true, b: \"x\" }] }", "p = Pair { a: 1, b: list [Pair { a: true, b: \"x\" }] }"),
        ("generic-report-3", "Either<Text, Int>", "Either<Text, Int>.Right { value: 3, more: list [\"y\"] }", "p = Either.Right { value: 3, more: list [\"y\"] }"),
    ] {
        let err = bug(name, ty, value);
        assert!(err.contains(shown), "{err}");
    }
}

/// Each copy is a type of its own in C, and the same program gives the same text each time.
/// A type with a parameter has no values, so C does not see it.
#[test]
fn each_copy_has_its_own_name_in_c() {
    let code = "struct Pair<A, B> {\n  a: A,\n  b: B,\n}\nstruct Two<T> {\n  both: Pair<T, List<T>>,\n}\nfn main() {\n  let a = Pair { a: 1, b: 2 };\n  let b = Pair { a: 1, b: true };\n  let c = Pair { a: \"\", b: 2 };\n  let d = Two { both: Pair { a: 1, b: list [2] } };\n  let e = Pair { a: 3, b: 4 };\n}\n";
    let src = Source::new("t.vet", code);
    let c = emit_c(&program(&src), &src);
    let mut names: Vec<&str> = c.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|w| w.starts_with('T') && (w.ends_with("_Pair") || w.ends_with("_Two"))).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.iter().filter(|n| n.ends_with("_Pair")).count(), 4, "{names:?}");
    assert_eq!(names.iter().filter(|n| n.ends_with("_Two")).count(), 1, "{names:?}");
    assert!(!c.contains("Pair<"), "{c}");
    for _ in 0..5 {
        assert!(emit_c(&program(&src), &src) == c, "another text for the same program");
    }
}

// ---------------------------------------------------------------- generic functions

/// Follows `GENERICS`.
const GENERIC_TOOLS: &str = "\
fn exchange<T>(edit a: T, edit b: T) {
  let kept = take a;
  a = take b;
  b = take kept;
}

fn id<T>(take x: T) -> T {
  return x;
}

fn gone<T>(take x: T) -> Int {
  return 1;
}

fn renewed<T>(edit x: T, take next: T) -> T {
  let was = take x;
  x = take next;
  return was;
}

fn twice<T>(read x: T) -> List<T> {
  return list [copy(x), copy(x)];
}

fn first_or<T>(read items: List<T>, take other: T) -> T {
  if len(items) > 0 {
    return copy(items[0]);
  }
  return other;
}

fn turned_list<T>(take items: List<T>) -> List<T> {
  var rest = take items;
  var out = list<T> [];
  while len(rest) > 0 {
    match pop(edit rest) {
      Option.Some { value } => {
        push(edit out, take value);
      }
      Option.None => {
      }
    }
  }
  return out;
}

fn pair_of<A, B>(take a: A, take b: B) -> Pair<A, B> {
  return Pair { a: take a, b: take b };
}

fn flipped<A, B>(take p: Pair<A, B>) -> Pair<B, A> {
  return pair_of(take p.b, take p.a);
}

";

fn generics(name: &str, functions: &str, body: &str) -> String {
    prints(name, &format!("{GENERICS}{GENERIC_TOOLS}{functions}"), body)
}

#[test]
fn exchange_values() {
    let out = generics(
        "exchange",
        "",
        "  var a = 1;\n  var b = 2;\n  exchange(edit a, edit b);\n  print(a);\n  print(b);\n  var s = make_text(10);\n  var t = make_text(20);\n  exchange(edit s, edit t);\n  print(s);\n  print(t);\n  \
         var xs = list [make_text(1), make_text(2)];\n  exchange(edit xs[0], edit s);\n  print(xs[0]);\n  print(s);\n  var p = named(3);\n  exchange(edit p.b, edit t);\n  print(p.b);\n  print(t);\n  \
         var x = 1.5;\n  var y = 2.5;\n  exchange(edit x, edit y);\n  print(x);",
    );
    assert_eq!(out, "2\n1\n20\n10\n20\n1\n10\n33\n2.5\n");
}

#[test]
fn generic_function_with_int_text_and_struct() {
    let out = generics(
        "generic-types",
        "",
        "  print(id(5));\n  print(id(make_text(6)));\n  print(id(id(named(7))).b);\n  print(id(numbers(8)).b);\n  for t in twice(make_text(9)) {\n    print(t);\n  }\n  \
         print(len(twice(5)));\n  print(twice(named(2))[1].b);\n  print(first_or(list [3, 4], 5));\n  print(first_or(list<Int> [], 5));\n  print(first_or(list<Text> [], make_text(5)));",
    );
    assert_eq!(out, "5\n6\n77\n9\n9\n9\n2\n22\n3\n5\n5\n");
}

/// The names of the type parameters of two functions have nothing to do with each other.
#[test]
fn generic_calls_generic() {
    let functions = "fn even<T>(n: Int, take x: T) -> T {\n  if n <= 0 {\n    return x;\n  }\n  return odd(n - 1, take x);\n}\nfn odd<T>(n: Int, take x: T) -> T {\n  if n <= 0 {\n    return x;\n  }\n  return even(n - 1, take x);\n}\n\
                     fn cross<A, B>(take a: A, take b: B, n: Int) -> Int {\n  if n == 0 {\n    return 0;\n  }\n  return 1 + cross(take b, take a, n - 1);\n}\n";
    let out = generics(
        "generic-calls",
        functions,
        "  let p = flipped(pair_of(1, make_text(2)));\n  print(p.a);\n  print(p.b);\n  let q = flipped(flipped(pair_of(true, 2.5)));\n  print(q.a);\n  print(q.b);\n  \
         print(even(5, 1));\n  print(even(4, make_text(3)));\n  print(cross(1, make_text(1), 3));",
    );
    assert_eq!(out, "2\n1\ntrue\n2.5\n1\n3\n3\n");
}

#[test]
fn generic_function_over_a_list() {
    let functions = "fn count_all<T>(read items: List<T>) -> Int {\n  var n = 0;\n  for x in items {\n    n = n + 1;\n  }\n  return n;\n}\nfn extend<T>(edit to: List<T>, read items: List<T>) {\n  for x in items {\n    push(edit to, copy(x));\n  }\n}\n";
    let out = generics(
        "generic-lists",
        functions,
        "  for x in turned_list(list [1, 2, 3]) {\n    print(x);\n  }\n  for x in turned_list(list [make_text(4), make_text(5)]) {\n    print(x);\n  }\n  \
         let xs = list [named(1), named(2), named(3)];\n  print(count_all(xs));\n  print(count_all(xs[1..3]));\n  let a = [1, 2, 3, 4];\n  print(count_all(a[0..4]));\n  \
         var to = list [make_text(1)];\n  extend(edit to, list [\"x\", \"y\"]);\n  print(len(to));\n  print(to[2]);\n  var ns = list<Int> [];\n  let more = list [8, 9];\n  extend(edit ns, more);\n  print(ns[1]);",
    );
    assert_eq!(out, "3\n2\n1\n5\n4\n3\n2\n4\n3\ny\n9\n");
}

/// Each copy of a function is one of its own in C, also next to functions whose names look
/// like the name of a copy, and the same program gives the same text each time.
#[test]
fn names_with_many_copies_are_safe_in_c() {
    let functions = "fn g1_id(n: Int) -> Int {\n  return n + 100;\n}\nfn v_id(n: Int) -> Int {\n  return n + 200;\n}\nfn never<T>(take x: T) {\n}\n";
    let body = "  print(id(1));\n  print(id(make_text(2)));\n  print(id(numbers(3)).a);\n  print(id(Pair { a: 4, b: true }).a);\n  print(id([5, 6])[0]);\n  print(id([6, 7, 8])[0]);\n  print(id(list [7])[0]);\n  print(id(list [numbers(8)])[0].a);\n  print(g1_id(1));\n  print(v_id(1));\n  print(id(9));";
    assert_eq!(generics("generic-names", functions, body), "1\n2\n3\n4\n5\n6\n7\n8\n101\n201\n9\n");
    let code = format!("{TOOLS}{GENERICS}{GENERIC_TOOLS}{functions}{}", main_with(body));
    let src = Source::new("t.vet", &code);
    let c = emit_c(&program(&src), &src);
    let mut names: Vec<&str> = c.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|w| w.starts_with('g') && w.ends_with("_id") && *w != "g1_id").collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), 8, "{names:?}");
    for _ in 0..5 {
        assert!(emit_c(&program(&src), &src) == c, "another text for the same program");
    }
}

/// Rows H1c, H1e, H2b, H5b, H5c, H6c, H7b, H8, H10b, H10c, N1, N3, N4, N5, N6 and N8 of the
/// plan, each in a function that does not know whether its `T` is owned.
#[test]
fn plain_and_owned_t_run_the_same() {
    let functions = "\
fn h1c<T>(edit x: T, take y: T) -> T {
  return renewed(edit x, renewed(edit x, take y));
}
fn h1e<T>(edit xs: List<T>) {
  push(edit xs, copy(xs[0]));
}
fn h2b<T>(take xs: List<T>) -> Int {
  return len(xs) + gone(take xs);
}
fn h5b<T>(take xs: List<T>) -> Pair<T, Int> {
  return Pair { a: copy(xs[0]), b: gone(take xs) };
}
fn h5c<T>(edit board: [T; 3], take next: T) {
  board = [copy(board[1]), renewed(edit board[0], take next), copy(board[2])];
}
fn h6c<T>(edit p: Pair<T, Int>, take next: T) {
  p.a = renewed(edit p.a, take next);
}
fn h7b<T>(take p: Pair<T, Int>, take next: T) -> Pair<T, Int> {
  var q = take p;
  let old = take q.a;
  q.a = take next;
  q.b = q.b + gone(take old);
  return q;
}
fn h8<T>(take x: T, n: Int, k: Int) -> Int {
  var i = 0;
  var sum = 0;
  while i < n {
    if i == k {
      sum = gone(take x);
      break;
    }
    i = i + 1;
  }
  return i + sum;
}
fn both_gone<A, B>(take a: A, take b: B) -> Int {
  return 1;
}
fn h10b<T>(read x: T) -> Int
  errors E
{
  var i = 0;
  while i < 5 {
    i = i + both_gone(copy(x), risky(i)?);
  }
  return i;
}
fn h10c<T>(read x: T) -> T {
  for y in twice(x) {
    return copy(y);
  }
  return copy(x);
}
fn copy_for<T>(take t: Text, read x: T) -> T {
  return copy(x);
}
fn n1<T>(edit board: [T; 3], read x: T, n: Int)
  errors E
{
  board = [copy(x), copy_for(risky(n)?, x), copy(x)];
}
fn n3<T>(take x: Option<T>, take other: T) -> T {
  return match take x {
    Option.Some { value } => take value,
    Option.None => take other,
  };
}
fn n4<T>(take p: Pair<T, T>, read y: T) -> Pair<T, T> {
  var s = take p;
  s = Pair { a: take s.a, b: copy(y) };
  return s;
}
fn n5<T>(take first: T, read next: T, stop: Int) -> Int {
  var t = take first;
  var n = 0;
  while gone(take t) > 0 {
    if n == stop {
      break;
    }
    t = copy(next);
    n = n + 1;
  }
  return n;
}
fn n6<T>(take first: T, read next: T, stop: Int) -> Int {
  var t = take first;
  var n = 0;
  while gone(take t) > 0 {
    t = copy(next);
    if n == stop {
      break;
    }
    n = n + 1;
  }
  return n;
}
fn n8<T>(take xs: List<T>, n: Int) -> List<T> {
  for x in xs {
    if n > 0 {
      return xs;
    }
  }
  return list [];
}
fn to_itself<T>(take x: T) -> T {
  var y = take x;
  y = take y;
  return y;
}
";
    let rows = "\
  var x = #1;
  print(h1c(edit x, #2));
  print(x);
  var xs = list [#5];
  h1e(edit xs);
  print(len(xs));
  print(xs[1]);
  print(h2b(list [#1, #2]));
  let made = h5b(list [#6, #7]);
  print(made.a);
  print(made.b);
  var board = [#1, #2, #3];
  h5c(edit board, #4);
  print(board[0]);
  print(board[1]);
  print(board[2]);
  var p = Pair { a: #8, b: 1 };
  h6c(edit p, #9);
  print(p.a);
  let q = h7b(Pair { a: #1, b: 10 }, #2);
  print(q.a);
  print(q.b);
  print(h8(#1, 3, 1));
  print(h8(#1, 3, 7));
  print(h10b(#1) catch {
    E.Stop { at } => at,
  });
  print(h10c(#3));
  n1(edit board, #9, 5) catch {
    E.Stop { at } => print(at),
  };
  print(board[0]);
  n1(edit board, #9, 1) catch {
    E.Stop { at } => print(at),
  };
  print(board[0]);
  print(n3(Option.Some { value: #4 }, #5));
  print(n3(Option<TYPE>.None, #5));
  let r = n4(Pair { a: #1, b: #2 }, #3);
  print(r.a);
  print(r.b);
  print(n5(#1, #2, 2));
  print(n6(#1, #2, 2));
  print(len(n8(list [#1, #2], 1)));
  print(len(n8(list [#1, #2], 0)));
  print(to_itself(#7));
";
    let with = |ty: &str| {
        let make = |digit: char| if ty == "Int" { digit.to_string() } else { format!("make_text({digit})") };
        let mut parts = rows.split('#');
        let first = parts.next().expect("a start").to_string();
        let rest = parts.map(|part| make(part.chars().next().expect("a digit")) + &part[1..]);
        rest.fold(first, |all, part| all + &part).replace("TYPE", ty)
    };
    let functions = format!("{functions}fn with_int()\n  effects Console\n{{\n{}}}\nfn with_text()\n  effects Console\n{{\n{}}}\n", with("Int"), with("Text"));
    let out = generics("generic-rows", &functions, "  with_int();\n  print(\"--\");\n  with_text();");
    let (int, text) = out.split_once("--\n").expect("two parts");
    assert_eq!(int, "2\n1\n2\n5\n3\n6\n1\n2\n1\n3\n8\n2\n11\n2\n3\n3\n3\n5\n2\n9\n4\n5\n1\n3\n2\n2\n2\n0\n7\n");
    assert_eq!(int, text);
}

/// A report has the plain name of the function, and the values as they are.
#[test]
fn a_bug_in_a_copy_has_the_plain_name() {
    let functions = "pub fn nth<T>(read items: List<T>, i: Int) -> T\n  requires i < len(items)\n{\n  return copy(items[i]);\n}\n";
    let whole = |body: &str| format!("{TOOLS}{GENERICS}{functions}{}", main_with(body));
    let err = report("generic-contract", &whole("  print(nth(list [7], 0));\n  print(nth(list [make_text(7)], 1));"));
    assert!(err.starts_with("error R012: contract broken: i < len(items)\n") && err.contains("  value     i = 1\n"), "{err}");
    let err = report("generic-index", &whole("  print(nth(list [make_text(7)], 0 - 1));"));
    assert!(err.starts_with("error R003") && err.contains("  at        t.nth, line ") && err.contains("  value     i = -1\n"), "{err}");
    let dir = folder("generic-deep");
    std::fs::write(dir.join("t.vet"), format!("fn deep<T>(read x: T, n: Int) -> Int {{\n  return deep(x, n + 1) + 1;\n}}\n{}", main_with("  print(deep(\"a\", 1));"))).expect("writable");
    if !sanitized() {
        for args in BUILDS {
            let (_, err, code) = end(&vet(&dir, args));
            assert!(code == 101 && err.starts_with("error R006") && err.contains("  at        t.deep, line 2"), "{err}");
        }
    }
}

/// Only a native program can get R008: the interpreter stops at its step limit.
#[test]
fn no_memory_is_r008() {
    let dir = folder("r008");
    let code = main_with("  let t = \"123456789\";\n  print(1);\n  print(copy(t));\n  print(2);");
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let _core = Core::take();
    let out = vet_command(&dir, &["run", "t.vet"])
        .env("VET_CFLAGS", format!("{} -DVET_LIMIT=8", flags()))
        .output()
        .expect("vet runs");
    assert_eq!((text(&out.stdout).as_str(), out.status.code()), ("1\n", Some(101)));
    let want = "error R008: the program needs more memory than it can get\n  at        t.main, line 6: copy(t)\n";
    assert!(text(&out.stderr).starts_with(want), "{}", text(&out.stderr));
}

// ---------------------------------------------------------------- `where` and the order of texts

/// Each comparison of `a` and `b`, as one line of `1` and `0`.
const COMPARE: &str = "\
fn bit(b: Bool) -> Text {
  return match b { true => \"1\", false => \"0\" };
}

fn order<T>(read a: T, read b: T) -> Text
  where T: Order
{
  var out = \"\";
  append(edit out, bit(a < b));
  append(edit out, bit(a <= b));
  append(edit out, bit(a > b));
  append(edit out, bit(a >= b));
  append(edit out, bit(a == b));
  append(edit out, bit(a != b));
  return out;
}

fn direct(read a: Text, read b: Text) -> Text {
  var out = \"\";
  append(edit out, bit(a < b));
  append(edit out, bit(a <= b));
  append(edit out, bit(a > b));
  append(edit out, bit(a >= b));
  append(edit out, bit(a == b));
  append(edit out, bit(a != b));
  return out;
}

";

const BEFORE: &str = "110001";
const AFTER: &str = "001101";
const SAME: &str = "010110";

/// Byte by byte, and the shorter one first after an equal beginning. The values of the
/// texts are literals, made texts and parts, whose bytes go on behind the end.
#[test]
fn text_order() {
    let pairs = [
        ("", ""), ("", "a"), ("a", "a"), ("a", "b"), ("a", "ab"), ("ab", "b"), ("ab", "abc"), ("abd", "abcd"), ("Z", "a"), ("10", "9"), ("z", "é"), ("é", "ê"), ("é", "€"),
        // The order of UTF-16 has these two the other way round.
        ("\u{ffff}", "😀"), ("a", "a\\n"), ("same start 1", "same start 2"), ("\u{7f}", "\u{80}"),
    ];
    let mut body = String::new();
    let mut wanted = String::new();
    for (a, b) in pairs {
        let read = |t: &str| t.replace("\\n", "\n");
        for (a, b) in [(a, b), (b, a)] {
            let relation = match read(a).as_bytes().cmp(read(b).as_bytes()) {
                std::cmp::Ordering::Less => BEFORE,
                std::cmp::Ordering::Equal => SAME,
                std::cmp::Ordering::Greater => AFTER,
            };
            let part = |t: &str| format!("\"{t}x\"[0..{}]", read(t).len());
            for call in ["direct", "order"] {
                for (a, b) in [(format!("\"{a}\""), format!("copy(\"{b}\")")), (part(a), part(b)), (part(a), format!("\"{b}\""))] {
                    body.push_str(&format!("  print({call}({a}, {b}));\n"));
                    wanted.push_str(&format!("{relation}\n"));
                }
            }
        }
    }
    assert_eq!(prints("text-order", COMPARE, &body), wanted);
}

/// The program of `COMPARE` tells `<` from `!=` and from `<=` only if the numbers do too.
#[test]
fn numbers_in_a_function_with_order() {
    let body = "  print(order(1, 2));\n  print(order(2, 1));\n  print(order(-1, -1));\n  print(order(1.5, 2.5));\n  print(order(0.0, -0.0));\n  let nan = 0.0 / 0.0;\n  print(order(nan, 1.0));\n  print(order(1.0, nan));\n  print(order(nan, nan));\n  print(order(1.0 / 0.0, 1.0));";
    let none = "000001";
    assert_eq!(prints("number-order", COMPARE, body), format!("{BEFORE}\n{AFTER}\n{SAME}\n{BEFORE}\n{SAME}\n{none}\n{none}\n{none}\n{AFTER}\n"));
}

const SORT: &str = "\
fn is_sorted<T>(read items: List<T>) -> Bool
  where T: Order
{
  for i in 1..len(items) {
    if items[i] < items[i - 1] {
      return false;
    }
  }
  return true;
}

fn largest<T>(read items: List<T>) -> Option<T>
  where T: Order
  example largest(list<Int> []) == Option.None
  example largest(list [\"b\", \"é\", \"a\"]) == (Option.Some { value: \"é\" })
{
  if len(items) == 0 {
    return Option.None;
  }
  var best = 0;
  for i in 0..len(items) {
    if items[best] < items[i] {
      best = i;
    }
  }
  return Option.Some { value: copy(items[best]) };
}

fn index_of<T>(read items: List<T>, read wanted: T) -> Int
  where T: Equal
{
  for i in 0..len(items) {
    if items[i] == wanted {
      return i;
    }
  }
  return -1;
}

pub fn sorted<T>(read items: List<T>) -> List<T>
  where T: Order
  ensures len(result) == len(items)
  ensures is_sorted(result)
{
  var out = list<T> [];
  for item in items {
    var place = len(out);
    while place > 0 && item < out[place - 1] {
      place = place - 1;
    }
    insert(edit out, place, copy(item));
  }
  return out;
}

";

#[test]
fn largest_of_a_list() {
    let body = "  print(largest(list [3, 9, -1, 4]) == Option.Some { value: 9 });\n  print(largest(list [1.5, -2.0]) == Option.Some { value: 1.5 });\n  \
        match largest(list [make_text(10), make_text(9), make_text(100)]) {\n    Option.Some { value } => {\n      print(value);\n    }\n    Option.None => {\n    }\n  }\n  \
        print(largest(list<Text> []) == Option.None);\n  let nan = 0.0 / 0.0;\n  match largest(list [nan, 1.0]) {\n    Option.Some { value } => {\n      print(value);\n    }\n    Option.None => {\n    }\n  }\n  \
        match largest(list [1.0, nan, 2.0]) {\n    Option.Some { value } => {\n      print(value);\n    }\n    Option.None => {\n    }\n  }";
    // Nothing is larger than a `nan`, and a `nan` is larger than nothing.
    assert_eq!(prints("largest", SORT, body), "true\ntrue\n9\ntrue\nnan\n2.0\n");
}

#[test]
fn sorted_with_a_contract() {
    let show = "  for x in sorted(#) {\n    print(x);\n  }\n";
    let body: String = ["list [3, 1, 2, 1]", "list [2.5, -1.0]", "list [make_text(20), make_text(3), \"é\", \"\", \"20\", \"2\"]", "list<Text> []"].iter().map(|list| show.replace('#', list)).collect();
    assert_eq!(prints("sorted", SORT, &body), "1\n1\n2\n3\n-1.0\n2.5\n\n2\n20\n20\n3\né\n");
    // The contract stops a sort that is wrong, for each type and in both engines.
    let wrong = SORT.replace("item < out[place - 1]", "out[place - 1] < item");
    for (i, list) in ["list [1, 2]", "list [1.5, 2.5]", "list [\"a\", \"b\"]"].iter().enumerate() {
        let (out, err) = assert_same(&format!("sorted-wrong-{i}"), &format!("{TOOLS}{wrong}{}", main_with(&format!("  print(len(sorted({list})));"))));
        assert!(out.is_empty() && err.starts_with("error R013") && err.contains("is_sorted(result)"), "{out}{err}");
    }
    // A `nan` has no place in an order, so no sort can satisfy the contract with every list.
    let nan = "  let nan = 0.0 / 0.0;\n  print(is_sorted(list [2.0, nan, 1.0]));\n  for x in sorted(list [2.0, nan, 1.0]) {\n    print(x);\n  }";
    assert_eq!(prints("sorted-nan", SORT, nan), "true\n2.0\nnan\n1.0\n");
}

/// `Equal` works for each type, plain and owned, also when `T` is inside another type.
#[test]
fn equal_and_order_with_text() {
    let functions = format!(
        "{SORT}fn same_list<T>(read a: List<T>, read b: List<T>) -> Bool\n  where T: Equal\n{{\n  return a == b && a[0..len(a)] == b;\n}}\n\
         fn same_value<T>(read a: Option<T>, read b: T) -> Bool\n  where T: Order\n{{\n  return a == Option.Some {{ value: copy(b) }} && a != Option.None;\n}}\n\
         fn same_pair<A, B>(read a: Pair<A, B>, read b: Pair<A, B>) -> Bool\n  where B: Order, A: Equal\n{{\n  return a == b && a.b <= b.b && [copy(a)] == [copy(b)];\n}}\n"
    );
    let body = "  let words = list [make_text(1), make_text(2)];\n  print(index_of(words, \"2\"));\n  print(index_of(words, \"3\"));\n  print(index_of(words[1..2], \"2\"));\n  print(index_of(list [named(1), named(2)], named(2)));\n  \
        print(index_of(list [list [1], list [2]], list [2]));\n  print(index_of(list [true, false], false));\n  print(index_of(list [0.0 / 0.0], 0.0 / 0.0));\n  \
        print(same_list(words, list [\"1\", \"2\"]));\n  print(same_list(words, list [\"1\"]));\n  print(same_value(Option.Some { value: make_text(5) }, \"5\"));\n  print(same_value(Option<Int>.None, 5));\n  \
        print(same_pair(named(1), named(1)));\n  print(same_pair(named(1), named(2)));";
    assert_eq!(prints("equal-order", &format!("{GENERICS}{functions}"), body), "1\n-1\n0\n1\n1\n1\n-1\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\n");
}

/// A long comparison costs steps, and only for the bytes that both texts have.
#[test]
fn the_order_of_long_texts_costs_steps() {
    let steps = |line: &str| {
        let text = format!("fn f(read a: Text, read b: Text) -> Bool {{\n  return {line};\n}}\n");
        let src = Source::new("t.vet", &text);
        let long = |n: usize| Value::Text(Chars::new("a".repeat(n)), NOWHERE);
        let run = call_counted(&program(&src), 0, vec![long(64_000), long(128_000)], &Limits { steps: 100_000, depth: 10 }, &mut String::new());
        assert!(matches!(run.outcome, Outcome::Done(_)), "{:?}", run.outcome);
        run.steps
    };
    assert!((1000..1020).contains(&steps("a < b")), "{}", steps("a < b"));
    assert!((1000..1020).contains(&steps("b < a")), "{}", steps("b < a"));
    assert!(steps("a < \"b\"") < 20);
}

// ---------------------------------------------------------------- lists

/// Functions for the programs with lists. A `Row` has 40 bytes, so it is passed as a
/// pointer, and `eats` frees the memory that such a pointer can show. `noise` uses freed
/// memory again, so a late read also finds other values without the sanitizers.
const LISTS: &str = "\
pub struct Row {
  a: Int,
  b: Int,
  c: Int,
  d: Int,
  e: Int,
}
pub struct Named {
  name: Text,
  row: Row,
  rows: List<Row>,
}
pub enum Item {
  Empty,
  Sized { size: Int },
  Wide { it: Row },
  Words { all: List<Text> },
}
struct Pair {
  a: Int,
  b: Int,
}
struct Wide {
  row: Row,
  b: Int,
}
fn row(n: Int) -> Row {
  return Row { a: n, b: n + 1, c: n + 2, d: n + 3, e: n + 4 };
}
fn sum(r: Row) -> Int {
  return r.a + r.b * 10 + r.c * 100 + r.d * 1000 + r.e * 10000;
}
fn ints(n: Int) -> List<Int> {
  var out = list<Int> [];
  for i in 0..n {
    push(edit out, i + 1);
  }
  return out;
}
fn rows(n: Int) -> List<Row> {
  var out = list<Row> [];
  for i in 0..n {
    push(edit out, row(i + 1));
  }
  return out;
}
fn words(n: Int) -> List<Text> {
  var out = list<Text> [];
  for i in 0..n {
    push(edit out, to_text(i + 1));
  }
  return out;
}
fn named(n: Int) -> Named {
  return Named { name: to_text(n), row: row(n), rows: rows(n) };
}
fn show_ints(read xs: List<Int>)
  effects Console
{
  var out = \"\";
  for i in 0..len(xs) {
    append(edit out, to_text(xs[i]));
    append(edit out, \" \");
  }
  print(out);
}
fn show_words(read xs: List<Text>)
  effects Console
{
  var out = \"\";
  for i in 0..len(xs) {
    append(edit out, xs[i]);
    append(edit out, \" \");
  }
  print(out);
}
fn show_rows(read xs: List<Row>)
  effects Console
{
  var out = \"\";
  for i in 0..len(xs) {
    append(edit out, to_text(sum(xs[i])));
    append(edit out, \" \");
  }
  print(out);
}
fn noise(n: Int) -> Int {
  let a = list [n, n, n, n];
  let b = list [row(n), row(n), row(n), row(n)];
  return len(a) + len(b) - 8;
}
fn eats(take xs: List<Int>) -> Int {
  let gone = take xs;
  return len(gone) * 0 + 1;
}
fn eats_rows(take xs: List<Row>) -> Int {
  xs_end(take xs);
  return noise(77) + 1;
}
fn xs_end(take xs: List<Row>) {
}
fn ints_end(take xs: List<Int>) -> Int {
  xs_gone(take xs);
  return noise(77) + 1;
}
fn xs_gone(take xs: List<Int>) {
}
fn row_and(r: Row, n: Int) -> Int {
  return sum(r) + n;
}
fn row_with(r: Row, take xs: List<Row>) -> Int {
  let k = eats_rows(take xs);
  return sum(r) + k;
}
fn cut_ints(edit xs: List<Int>) -> Int {
  xs = ints(1);
  return noise(66);
}
fn cut_rows(edit xs: List<Row>) -> Int {
  xs = list<Row> [];
  return noise(66);
}
";

/// `prints` with the functions above.
fn list_prints(name: &str, functions: &str, body: &str) -> String {
    prints(name, &format!("{LISTS}{functions}"), body)
}

/// Each function on an empty list, on one element and on five.
#[test]
fn list_built_ins() {
    let mut body = String::new();
    let mut want = String::new();
    for (n, line, shown) in [
        (0, "push(edit xs, 9);", "9 "),
        (1, "push(edit xs, 9);", "1 9 "),
        (5, "push(edit xs, 9);", "1 2 3 4 5 9 "),
        (0, "print(match pop(edit xs) { Option.Some { value } => value, Option.None => -1 });", "-1\n"),
        (1, "print(match pop(edit xs) { Option.Some { value } => value, Option.None => -1 });", "1\n"),
        (5, "print(match pop(edit xs) { Option.Some { value } => value, Option.None => -1 });", "5\n1 2 3 4 "),
        (0, "insert(edit xs, 0, 9);", "9 "),
        (1, "insert(edit xs, 0, 9);", "9 1 "),
        (1, "insert(edit xs, 1, 9);", "1 9 "),
        (5, "insert(edit xs, 0, 9);", "9 1 2 3 4 5 "),
        (5, "insert(edit xs, 3, 9);", "1 2 3 9 4 5 "),
        (5, "insert(edit xs, 5, 9);", "1 2 3 4 5 9 "),
        (1, "print(remove(edit xs, 0));", "1\n"),
        (5, "print(remove(edit xs, 0));", "1\n2 3 4 5 "),
        (5, "print(remove(edit xs, 2));", "3\n1 2 4 5 "),
        (5, "print(remove(edit xs, 4));", "5\n1 2 3 4 "),
        (0, "print(len(xs));", "0\n"),
        (1, "print(len(xs));", "1\n1 "),
        (5, "print(len(xs));", "5\n1 2 3 4 5 "),
        (0, "let ys = copy(xs); push(edit xs, 3); show_ints(ys); show_ints(xs);", "\n3 \n3 "),
        (1, "let ys = copy(xs); push(edit xs, 3); show_ints(ys); show_ints(xs);", "1 \n1 3 \n1 3 "),
        (5, "let ys = copy(xs); xs[4] = 3; show_ints(ys); show_ints(xs);", "1 2 3 4 5 \n1 2 3 4 3 \n1 2 3 4 3 "),
    ] {
        body.push_str(&format!("  if true {{\n    var xs = ints({n});\n    {line}\n    show_ints(xs);\n  }}\n"));
        want.push_str(&format!("{shown}\n"));
    }
    assert_eq!(list_prints("list-built-ins", "", &body), want);
}

#[test]
fn list_index_and_assignment() {
    let out = list_prints(
        "list-index",
        "fn set(edit xs: List<Int>, i: Int, n: Int) {\n  xs[i] = n;\n  xs[i] = xs[i] + xs[0];\n}\nfn last(read xs: List<Row>) -> Row {\n  return xs[len(xs) - 1];\n}\n",
        "  var xs = list [10, 20, 30];\n  set(edit xs, 1, 5);\n  show_ints(xs);\n  xs[2] = xs[xs[0] - 10];\n  show_ints(xs);\n  \
         var rs = rows(3);\n  rs[0] = rs[2];\n  rs[1].c = 7;\n  rs[2] = row(rs[1].c);\n  show_rows(rs);\n  print(sum(last(rs)));\n  \
         var grid = list [ints(2), list<Int> [], list [4, 5, 6, 7]];\n  grid[2][1] = grid[0][1] * 100;\n  push(edit grid[1], len(grid[2]));\n  \
         print(remove(edit grid[2], 0));\n  show_ints(grid[2]);\n  show_ints(grid[1]);\n  insert(edit grid, 1, ints(1));\n  print(len(grid));\n  show_ints(grid[2]);\n  \
         var p = list [named(1), named(2)];\n  p[1].rows[1].e = 0;\n  p[0].name = copy(p[1].name);\n  append(edit p[0].name, \"!\");\n  print(p[0].name);\n  show_rows(p[1].rows);\n  \
         var a = [ints(1), ints(2)];\n  a[1][0] = 8;\n  show_ints(a[1]);\n  xs = ints(2);\n  show_ints(xs);",
    );
    assert_eq!(out, "10 15 30 \n10 15 10 \n76543 65732 120987 \n120987\n4\n200 6 7 \n4 \n4\n4 \n2!\n54321 5432 \n8 2 \n1 2 \n");
}

/// A bad index in a read, an assignment, `edit`, `insert` and `remove`.
#[test]
fn bad_list_index() {
    let cases: Vec<String> = [
        "  let xs = ints(4);\n  let i = 4;\n  print(xs[i]);",
        "  var xs = ints(3);\n  let i = 0 - 1;\n  xs[i] = 5;",
        "  var xs = ints(5);\n  let i = 6;\n  insert(edit xs, i, 5);",
        "  var xs = ints(4);\n  print(remove(edit xs, 4));",
        "  let xs = ints(0);\n  print(xs[0]);",
        "  let xs = ints(2);\n  print(xs[len(xs)]);",
        "  var xs = ints(2);\n  insert(edit xs, -1, 0);",
        "  var xs = ints(0);\n  let k = remove(edit xs, 0);",
        "  var p = list [named(1)];\n  p[0].rows[1].a = 5;",
        "  print(rows(2)[1 + 1].a);",
        // Row H1i: the index comes before the other argument.
        "  var xs = ints(3);\n  at_and(edit xs[5], 1 / (len(xs) - 3));",
        // The value of an assignment comes after the index too.
        "  var xs = ints(3);\n  xs[5] = 1 / (len(xs) - 3);",
        // `insert` and `remove` read the list last: here it has only one element then.
        "  var xs = ints(3);\n  insert(edit xs, 3, cut_ints(edit xs));",
        "  var xs = ints(3);\n  insert(edit xs, 9, 1 / (len(xs) - 3));",
        "  let xs = ints(3);\n  print(xs[9223372036854775807]);",
    ]
    .map(|body| format!("{body}\n  print(0);"))
    .to_vec();
    let all = bugs("list-range", &format!("{LISTS}fn at_and(edit a: Int, n: Int) {{\n}}\n"), &cases);
    let line = |i: usize| all[i].lines().next().unwrap_or("").to_string();
    let index = |i: &str, len: u32| format!("error R003: index {i} is outside a list of length {len}");
    for (i, want) in [
        index("4", 4),
        index("-1", 3),
        "error R003: place 6 is outside the places 0 to 5 for `insert`".to_string(),
        index("4", 4),
        index("0", 0),
        index("2", 2),
        "error R003: place -1 is outside the places 0 to 2 for `insert`".to_string(),
        index("0", 0),
        index("1", 1),
        index("2", 2),
        index("5", 3),
        index("5", 3),
        "error R003: place 3 is outside the places 0 to 1 for `insert`".to_string(),
        "error R002: division by zero: 1 / (len(xs) - 3)".to_string(),
        index("9223372036854775807", 3),
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(&line(i), want, "{}", cases[i]);
    }
    assert!(all[0].ends_with(": xs[i]\n  value     i = 4\n  value     len(xs) = 4\n  blame     case_0\n"), "{}", all[0]);
    assert!(all[1].ends_with(": xs[i]\n  value     i = -1\n  value     len(xs) = 3\n  blame     case_1\n"), "{}", all[1]);
    assert!(all[2].ends_with(": insert(edit xs, i, 5)\n  value     i = 6\n  value     len(xs) = 5\n  blame     case_2\n"), "{}", all[2]);
    assert!(all[3].ends_with(": remove(edit xs, 4)\n  value     len(xs) = 4\n  blame     case_3\n"), "{}", all[3]);
    assert!(all[5].ends_with(": xs[len(xs)]\n  value     len(xs) = 2\n  blame     case_5\n"), "{}", all[5]);
    assert!(all[8].ends_with(": p[0].rows[1]\n  value     len(p[0].rows) = 1\n  blame     case_8\n"), "{}", all[8]);
    assert!(all[9].contains("  value     1 + 1 = 2\n  value     len(rows(2)) = 2\n"), "{}", all[9]);
}

/// Every way in which an owned element can end: a new value for it, `remove`, a result that
/// nobody uses, and the end of the list around it.
#[test]
fn list_of_text_is_freed() {
    let out = list_prints(
        "list-freed",
        "fn last(take xs: List<Text>) -> Text {\n  return match pop(edit_all(take xs)) {\n    Option.Some { value } => take value,\n    Option.None => \"none\",\n  };\n}\n"
            .replace("return match pop(edit_all(take xs))", "var ys = take xs;\n  return match pop(edit ys)")
            .as_str(),
        "  var xs = words(5);\n  xs[1] = to_text(20);\n  xs[1] = same(copy(xs[1]));\n  pop(edit xs);\n  remove(edit xs, 0);\n  show_words(xs);\n  let a = remove(edit xs, 1);\n  print(a);\n  \
         print(last(take xs));\n  print(last(words(0)));\n  var all = list [words(2), words(3), list<Text> []];\n  all[0] = words(1);\n  push(edit all[2], to_text(7));\n  let two = remove(edit all, 1);\n  \
         show_words(two);\n  show_words(all[1]);\n  remove(edit all, 0);\n  pop(edit all);\n  pop(edit all);\n  print(len(all));\n  \
         var people = list [named(3), named(4)];\n  people[0] = named(5);\n  people[1].rows = rows(1);\n  people[1].name = to_text(44);\n  print(people[1].name);\n  \
         for i in 0..3 {\n    let round = words(i);\n    if len(round) == 1 {\n      continue;\n    }\n    if len(round) == 2 {\n      break;\n    }\n  }\n  \
         words(3);\n  copy(people);\n  let same_words = words(2) == words(2);\n  print(same_words);\n  print(words(3)[2]);\n  print(len(words(4)));",
    );
    assert_eq!(out, "20 3 4 \n3\n4\nnone\n1 2 3 \n7 \n0\n44\ntrue\n3\n4\n");
}

/// A literal is freed as far as it is ready when an error leaves it.
#[test]
fn an_error_inside_a_list_literal() {
    let out = list_prints(
        "list-literal-error",
        "fn some(n: Int) -> List<Text>\n  errors E\n{\n  return list [to_text(n), risky(n)?, copy(\"x\"), risky(n + 1)?];\n}\n\
         fn deep(n: Int) -> List<Named>\n  errors E\n{\n  return list [named(1), Named { name: risky(n)?, row: row(1), rows: list [row(1), row(len(risky(n + 1)?))] }];\n}\n",
        "  for n in 0..5 {\n    let xs = some(n) catch {\n      E.Stop { at } => list [to_text(at * 1000)],\n    };\n    show_words(xs);\n    let ys = deep(n) catch {\n      _ => list<Named> [],\n    };\n    print(len(ys));\n  }",
    );
    assert_eq!(out, "0 0 x 100 \n2\n1 100 x 200 \n2\n3000 \n0\n3000 \n0\n4000 \n0\n");
}

#[test]
fn list_equality() {
    let out = list_prints(
        "list-equality",
        "",
        "  let xs = ints(3);\n  print(xs == ints(3));\n  print(xs == ints(2));\n  print(xs != list [1, 2, 4]);\n  print(list<Int> [] == ints(0));\n  print(words(3) == words(3));\n  \
         print(words(3) == list [to_text(1), to_text(2), to_text(4)]);\n  print(list [1.0, 0.0] == list [1.0, -0.0]);\n  print(list [0.0 / 0.0] == list [0.0 / 0.0]);\n  \
         print(list [ints(1), ints(2)] == list [ints(1), ints(2)]);\n  print(named(2) == named(2));\n  var a = named(2);\n  a.rows[1].d = 0;\n  print(a == named(2));\n  \
         print(copy(a) == a);\n  print((Item.Words { all: words(2) }) == (Item.Words { all: words(2) }));\n  print([ints(1), ints(2)] == [ints(1), ints(1)]);\n  \
         print(list<Int> [] == list [1]);\n  print(ints(1) == ints(2));\n  print(ints(2) == ints(1));\n  print(list [words(1)] == list [words(2)]);",
    );
    assert_eq!(out, "true\nfalse\ntrue\ntrue\ntrue\nfalse\ntrue\nfalse\ntrue\ntrue\nfalse\ntrue\ntrue\nfalse\nfalse\nfalse\nfalse\nfalse\n");
}

/// The line of `created` in the report of `main`.
fn created_in(body: &str) -> String {
    let src = Source::new("t.vet", &main_with(&format!("{body}\n  print(0);")));
    let p = program(&src);
    let Outcome::Bug(r) = call(&p, index_of(&p, "main"), vec![], &Limits { steps: 10_000, depth: 10 }, &mut String::new()) else { panic!("a bug") };
    let Some(Created::At { span, .. }) = r.created else { panic!("{:?}", r.created) };
    src.text[span.start as usize..span.end as usize].to_string()
}

/// With a literal index, the question is why the list is so short.
#[test]
fn list_origin() {
    for (body, made) in [
        ("  var xs = list [1, 2];\n  remove(edit xs, 0);\n  let k = remove(edit xs, 0);\n  print(xs[0]);", "remove(edit xs, 0)"),
        ("  let xs = list [1, 2];\n  print(xs[2]);", "list [1, 2]"),
        ("  var xs = list [1, 2];\n  xs[0] = 5;\n  xs[2] = 1;", "list [1, 2]"),
        ("  var xs = list<Int> [];\n  push(edit xs, 7);\n  xs[1] = 1;", "push(edit xs, 7)"),
        ("  var xs = list [7];\n  pop(edit xs);\n  pop(edit xs);\n  remove(edit xs, 0);", "pop(edit xs)"),
        ("  var xs = list [7];\n  insert(edit xs, 1, 8);\n  insert(edit xs, 5, 8);", "insert(edit xs, 1, 8)"),
        ("  let xs = list [7];\n  let ys = copy(xs);\n  print(ys[1]);", "list [7]"),
        ("  let xs = list [7];\n  let i = 2 + 2;\n  print(xs[i]);", "2 + 2"),
        ("  var xs = list [7];\n  let i = 2 + 2;\n  insert(edit xs, i, 0);", "2 + 2"),
        // An element keeps its own origin.
        ("  var xs = list [7, 3 - 3];\n  insert(edit xs, 0, 1);\n  print(1 / xs[2]);", "3 - 3"),
    ] {
        assert_eq!(created_in(body), made, "{body}");
    }
    // The last of two equal calls.
    let body = "  var xs = list [1, 2];\n  remove(edit xs, 0);\n  let k = remove(edit xs, 0);\n  print(xs[0]);";
    let src = Source::new("t.vet", &main_with(body));
    let p = program(&src);
    let Outcome::Bug(r) = call(&p, 0, vec![], &Limits { steps: 1000, depth: 10 }, &mut String::new()) else { panic!("a bug") };
    let Some(Created::At { span, .. }) = r.created else { panic!("{:?}", r.created) };
    assert_eq!(src.line_col(span.start).0, 6);
}

/// Every length from 0 to 70, with elements of 1, 8 and 40 bytes. No element may change
/// when the list moves.
#[test]
fn lists_grow_from_each_size() {
    let out = list_prints(
        "list-growth",
        "",
        "  var bad = 0;\n  for n in 0..71 {\n    var bs = list<Bool> [];\n    var xs = list<Int> [];\n    var rs = list<Row> [];\n    \
         for i in 0..n {\n      push(edit bs, i % 3 == 0);\n      insert(edit xs, i / 2, i);\n      push(edit rs, row(i));\n    }\n    \
         let more = copy(rs);\n    push(edit rs, row(n));\n    if len(bs) != n || len(xs) != n || len(rs) != n + 1 || len(more) != n {\n      bad = bad + 1;\n    }\n    \
         for i in 0..n {\n      if bs[i] != (i % 3 == 0) || rs[i] != row(i) || more[i] != row(i) {\n        bad = bad + 1;\n      }\n    }\n    \
         var all = 0;\n    while len(xs) > 0 {\n      all = all + remove(edit xs, len(xs) / 2);\n    }\n    if all != n * (n - 1) / 2 {\n      bad = bad + 1;\n    }\n  }\n  print(bad);",
    );
    assert_eq!(out, "0\n");
}

/// A list and a text grow in one function and are used in another, or stay in one function. In C
/// growth takes the whole value and gives it back, so none of its parts may be lost on the way.
#[test]
fn growth_keeps_the_whole_value() {
    let functions = "\
struct Pages {
  names: List<Text>,
  line: Text,
}

fn add(edit pages: Pages, edit marks: List<Int>, depth: Int) {
  if depth > 0 {
    add(edit pages, edit marks, depth - 1);
    add(edit pages, edit marks, depth - 1);
  }
  push(edit pages.names, to_text(len(pages.names)));
  insert(edit marks, len(marks) / 2, len(marks));
  push(edit pages.line, 'é');
  append(edit pages.line, pages.names[len(pages.names) - 1]);
}

";
    let out = prints(
        "growth",
        functions,
        "  var pages = Pages { names: list [], line: \"\" };\n  var marks = list [7];\n  add(edit pages, edit marks, 6);\n  var all = 0;\n  for name in pages.names {\n    all = all * 3 % 1000003 + len(name);\n  }\n  for mark in marks {\n    all = all * 3 % 1000003 + mark;\n  }\n  \
         print(all);\n  print(len(pages.names));\n  print(pages.names[126]);\n  print(len(marks));\n  print(marks[63]);\n  print(pages.line[0..12]);\n  print(len(pages.line));\n  var alone = list<Int> [];\n  var word = \"\";\n  for i in 0..1000 {\n    push(edit alone, i * i);\n    push(edit word, 'a');\n  }\n  print(alone[999]);\n  print(len(word));",
    );
    assert_eq!(out.lines().skip(1).collect::<Vec<_>>(), ["127", "126", "128", "127", "é0é1é2é3", "525", "998001", "1000"]);
}

/// Each function with a `push` would save more registers if the calls for growth were in it.
/// That made a program that builds trees 8% slower, and nothing but the C text shows it.
#[test]
fn growth_is_a_function_of_its_own() {
    let src = Source::new("t.vet", "fn main() {\n  var xs = list [1];\n  push(edit xs, 2);\n  insert(edit xs, 0, 3);\n}\n");
    let c = emit_c(&program(&src), &src);
    let (_, code) = c.split_once("static VET_APART L").expect("the function for growth");
    assert_eq!(code.matches("vet_grow(").count(), 1, "{code}");
    assert_eq!(code.matches("*l = grow").count(), 2, "{code}");
}

/// The operations of a list that need memory. Only a native program can get R008.
#[test]
fn too_much_memory_is_r008() {
    let dir = folder("list-r008");
    for (body, at) in [
        ("  var xs = list<Int> [];\n  while true {\n    push(edit xs, 1);\n  }", "push(edit xs, 1)"),
        ("  var xs = list<Int> [];\n  while true {\n    insert(edit xs, 0, 1);\n  }", "insert(edit xs, 0, 1)"),
        ("  var xs = list<[Int; 100000]> [];\n  print(len(xs));\n  xs = list [[0; 100000], [0; 100000]];", "list [[0; 100000], [0; 100000]]"),
    ] {
        std::fs::write(dir.join("t.vet"), main_with(&format!("  print(0);\n{body}"))).expect("writable");
        let _core = Core::take();
        let out = vet_command(&dir, &["run", "t.vet"]).env("VET_CFLAGS", format!("{} -DVET_LIMIT=1000000", flags())).output().expect("vet runs");
        let err = text(&out.stderr);
        assert_eq!(out.status.code(), Some(101), "{err}");
        assert!(err.starts_with("error R008: the program needs more memory than it can get\n") && err.contains(&format!(": {at}\n")), "{err}");
    }
}

/// A value from a list is read before a later part of the expression changes, moves or
/// frees the list. The rows of the plan have their names, and the others are the same
/// hole at other places.
#[test]
fn values_from_a_list_are_read_in_time() {
    let mut body = String::new();
    let mut want = String::new();
    let first = 12345 + 41976; // `sum(row(1))`
    assert_eq!(first, 54321);
    for (name, lines, shown) in [
        ("H1e", "var xs = rows(4); push(edit xs, xs[0]); show_rows(xs);", "54321 65432 76543 87654 54321 "),
        ("H1e with insert", "var xs = rows(4); insert(edit xs, 1, xs[3]); show_rows(xs);", "54321 87654 65432 76543 87654 "),
        ("a number, and a length", "var xs = ints(4); push(edit xs, xs[3]); insert(edit xs, len(xs) - 1, len(xs)); show_ints(xs);", "1 2 3 4 5 4 "),
        ("H2b", "let xs = ints(3); print(xs[0] + ints_end(take xs));", "2"),
        ("H2b with a length", "let xs = ints(3); print(len(xs) + ints_end(take xs));", "4"),
        ("H2c", "let xs = rows(3); print(row_with(xs[0], take xs));", "54322"),
        ("H2c nested", "let xs = rows(3); print(row_and(xs[0], eats_rows(take xs)));", "54322"),
        ("a comparison", "let xs = rows(3); print(xs[0] == rows_first(take xs));", "false"),
        ("a comparison, edit", "var xs = rows(3); print(xs[0] == row(cut_rows(edit xs) + 1));", "true"),
        ("nested edit", "var xs = rows(3); print(row_and(xs[0], cut_rows(edit xs)));", "54321"),
        ("H3b", "let r = rows(2)[0]; print(sum(r));", "54321"),
        ("H3b in a call", "print(sum(rows(2)[0]));", "54321"),
        ("H4b", "if list [noise(1) == 0, false][0] { print(noise(5)); }", "0"),
        ("H4b while", "var n = 0; while list [n < 3, false][0] { n = n + 1; } print(n);", "3"),
        ("H5b", "let xs = ints(3); let p = Pair { a: xs[0], b: ints_end(take xs) }; print(p.a + p.b * 10);", "11"),
        ("H5b list", "let xs = ints(3); show_ints(list [xs[0], ints_end(take xs)]);", "1 1 "),
        ("H5b wide", "let xs = rows(3); let p = Wide { row: xs[0], b: eats_rows(take xs) }; print(sum(p.row) + p.b);", "54322"),
        ("H5b wide list", "let xs = rows(3); show_rows(list [xs[0], row(eats_rows(take xs)), row(3)]);", "54321 54321 76543 "),
        ("an array", "let xs = rows(3); let a = [xs[0], row(eats_rows(take xs))]; print(sum(a[0]));", "54321"),
        ("a range", "let xs = ints(3); for i in xs[0]..ints_end(take xs) + 2 { print(i); }", "1\n2"),
        ("N12", "let xs = list [Item.Sized { size: 4 }]; match xs[0] { Item.Sized { size } => { print(size + items_end(copy(xs))); } _ => { } }", "5"),
        ("N12 plain", "let xs = list [Option.Some { value: row(1) }]; print(match xs[0] { Option.Some { value } => sum(value) + options_end(take xs), Option.None => 0 });", "54322"),
        ("a case of a made list", "print(match list [Option.Some { value: row(1) }][0] { Option.Some { value } => sum(value) + noise(1), Option.None => 0 });", "54321"),
        ("a field of an element", "let xs = list [named(1), named(2)]; let r = xs[1].row; print(sum(r) + len(xs[1].name));", "65433"),
        ("through a struct", "let s = named(3); print(row_with(s.rows[0], take s.rows)); print(s.name);", "54322\n3"),
        ("taken whole", "let xs = rows(2); print(sum((take xs)[0]) + noise(3));", "54321"),
        ("own new value", "var xs = rows(2); xs = list [xs[1], xs[0]]; show_rows(xs);", "65432 54321 "),
        ("an element from the list", "var xs = rows(2); xs[0] = xs[1]; xs[1] = xs[1]; show_rows(xs);", "65432 65432 "),
        ("nested changes", "var xs = ints(3); push(edit xs, remove(edit xs, 0)); push(edit xs, noise(cut_ints(edit xs)) + 7); show_ints(xs);", "1 7 "),
        ("nested pop", "var xs = words(3); push(edit xs, match pop(edit xs) { Option.Some { value } => take value, Option.None => \"\" }); push(edit xs, remove(edit xs, 0)); show_words(xs);", "2 3 1 "),
        ("copy of an element", "var xs = words(4); push(edit xs, copy(xs[0])); xs[1] = copy(xs[4]); show_words(xs);", "1 1 3 4 1 "),
        ("in a field", "var s = named(4); push(edit s.rows, s.rows[0]); push(edit s.rows, remove(edit s.rows, 1)); show_rows(s.rows);", "54321 76543 87654 54321 65432 "),
    ] {
        body.push_str(&format!("  // {name}\n  if true {{\n    {lines}\n  }}\n"));
        want.push_str(&format!("{shown}\n"));
    }
    let functions = "fn rows_first(take xs: List<Row>) -> Row {\n  xs_end(take xs);\n  return row(noise(9) + 2);\n}\nfn items_end(take xs: List<Item>) -> Int {\n  return noise(5) + 1;\n}\nfn options_end(take xs: List<Option<Row>>) -> Int {\n  options_gone(take xs);\n  return noise(5) + 1;\n}\nfn options_gone(take xs: List<Option<Row>>) {\n}\n";
    assert_eq!(list_prints("list-in-time", functions, &body), want);
}

/// Lists at each place where another value can be: in an error, an `Option`, an array and an
/// `edit` parameter, as a result of a `match`, and as an index of another list.
#[test]
fn lists_inside_other_values() {
    let mut body = String::new();
    let mut want = String::new();
    for (lines, shown) in [
        ("var xs = list [2, 0, 1]; print(xs[xs[xs[0]]]); xs[xs[0]] = xs[xs[1]]; show_ints(xs);", "0\n2 0 2 "),
        ("var xs = list [2, 7, 1]; insert(edit xs, xs[2], xs[0]); show_ints(xs); print(remove(edit xs, xs[1])); show_ints(xs);", "2 2 7 1 \n7\n2 2 1 "),
        ("var g = list [ints(2), ints(3)]; push(edit g[0], g[1][2]); insert(edit g[0], g[0][0], len(g[0])); push(edit g[1], len(g[1])); show_ints(g[0]); show_ints(g[1]);", "1 3 2 3 \n1 2 3 3 "),
        ("var xs = ints(5); print(remove(edit xs, 0) * 10 + remove(edit xs, 0)); show_ints(xs);", "12\n3 4 5 "),
        ("var xs = list [to_text(5), to_text(5), to_text(6)]; print(remove(edit xs, 0) == remove(edit xs, 0)); show_words(xs);", "true\n6 "),
        ("var xs = words(1); print(pop(edit xs) == Option.None); print(pop(edit xs) == Option.None); print(len(xs));", "false\ntrue\n0"),
        ("let o = Option.Some { value: words(2) }; print(match o { Option.Some { value } => len(value[1]) + len(value), Option.None => 0 }); let p = o == Option.None; print(p);", "3\nfalse"),
        ("let o = Option.Some { value: words(2) }; let all = match take o { Option.Some { value } => take value, Option.None => list [] }; show_words(all);", "1 2 "),
        ("let xs = ints(2); print((match len(xs) { 2 => take xs, _ => ints(1) })[1]);", "2"),
        ("show_words(gather(3) catch { Bad.List { all, n } => take all, });", "1 2 3 "),
        ("print(gather(3) catch { Bad.List { all } => list [copy(all[0]), copy(all[2])], } == list [to_text(1), to_text(3)]);", "true"),
        ("var wide = list<[Int; 1000]> []; for i in 0..9 { push(edit wide, [i; 1000]); } push(edit wide, wide[3]); wide[0] = wide[9]; print(wide[0][999] + wide[9][0] * 10); print(match pop(edit wide) { Option.Some { value } => value[500], Option.None => -1 });", "33\n3"),
        ("var fs = list [1.5, -0.0, 2.0]; push(edit fs, fs[0]); fs[1] = fs[3] * 2.0; print(fs[1]); print(fs == list [1.5, 3.0, 2.0, 1.5]);", "3.0\ntrue"),
        ("var bs = list [true, false]; insert(edit bs, 1, !bs[0]); print(bs == list [true, false, false]);", "true"),
        ("var s = named(2); change(edit s); show_rows(s.rows); print(s.name); s.rows = list []; print(len(s.rows));", "65432 54321 \n22\n0"),
        ("var xs = ints(3); let ys = take xs; xs = list []; show_ints(xs); show_ints(ys);", "\n1 2 3 "),
        ("let xs = words(3); let ys = copy(xs); let k = drop_all(take xs) + noise(4); show_words(ys); print(k);", "1 2 3 \n3"),
    ] {
        body.push_str(&format!("  if true {{\n    {lines}\n  }}\n"));
        want.push_str(&format!("{shown}\n"));
    }
    let functions = "error Bad {\n  List { all: List<Text>, n: Int },\n}\nfn gather(n: Int) -> List<Text>\n  errors Bad\n{\n  var all = list<Text> [];\n  for i in 0..10 {\n    if i == n {\n      fail Bad.List { all: take all, n: i };\n    }\n    push(edit all, to_text(i + 1));\n  }\n  return all;\n}\n\
        fn drop_all(take xs: List<Text>) -> Int {\n  var all = take xs;\n  let n = len(all);\n  while len(all) > 0 {\n    pop(edit all);\n  }\n  return n;\n}\n\
        fn change(edit s: Named) {\n  push(edit s.rows, remove(edit s.rows, 0));\n  let was = take s.name;\n  s.name = copy(was);\n  append(edit s.name, was);\n}\n";
    assert_eq!(list_prints("list-inside", functions, &body), want);
}

/// The index of `insert` has the value from before the change by the element.
#[test]
fn the_index_of_insert_is_read_in_time() {
    let next = "fn next(edit n: Int) -> Int {\n  n = n + 1;\n  return n * 10;\n}\n";
    let out = list_prints(
        "list-insert-index",
        next,
        "  var xs = ints(3);\n  var i = 0;\n  insert(edit xs, i, next(edit i));\n  show_ints(xs);\n  insert(edit xs, i + 1, next(edit i));\n  show_ints(xs);\n  print(i);",
    );
    assert_eq!(out, "10 1 2 3 \n10 1 20 2 3 \n2\n");
}

/// Lists in contracts and examples, which a native program checks too.
#[test]
fn contracts_with_lists() {
    let code = "pub fn add(edit xs: List<Int>, n: Int) -> Int\n  requires len(xs) < 3 || xs[0] == 1\n  ensures xs[len(xs) - 1] == n && result == len(xs)\n  example add(edit list [1, 2], 5) == 3\n  example add(edit list [], 5) == 1\n{\n  push(edit xs, n);\n  return len(xs);\n}\n\
        pub fn halves(take xs: List<Text>) -> List<Text>\n  requires len(xs) > 0 && copy(xs)[0] == xs[0]\n  ensures len(result) > 0 && result == copy(result)\n  example halves(list [\"a\", \"b\"]) == list [\"a\"]\n{\n  var all = take xs;\n  while len(all) > 1 {\n    pop(edit all);\n  }\n  return all;\n}\n";
    let program = format!("{code}{}", main_with("  var xs = list [1, 2];\n  print(add(edit xs, 5));\n  print(len(halves(list [to_text(1), to_text(2)])));"));
    assert_eq!(assert_same("list-contracts", &program), ("3\n1\n".to_string(), String::new()));
    let dir = folder("list-contracts-check");
    std::fs::write(dir.join("t.vet"), &program).expect("writable");
    let out = vet(&dir, &["check", "t.vet"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stdout));
}

/// `push(edit vm, pop(edit vm)?)`: the outer call gets the list after the inner one. `pop`
/// gives an `Option`, and `?` is for errors, so a function makes one from the other. After
/// an error, the changes of the inner call stay and the outer call does not run.
#[test]
fn a_push_of_what_a_pop_gave() {
    let functions = "error Empty {\n  Empty,\n}\nstruct Machine {\n  stack: List<Int>,\n  names: List<Text>,\n}\n\
        fn pop_one(edit xs: List<Int>) -> Int\n  errors Empty\n{\n  match pop(edit xs) {\n    Option.Some { value } => {\n      return value;\n    }\n    Option.None => {\n      fail Empty.Empty;\n    }\n  }\n}\n\
        fn pop_name(edit xs: List<Text>) -> Text\n  errors Empty\n{\n  match pop(edit xs) {\n    Option.Some { value } => {\n      return value;\n    }\n    Option.None => {\n      fail Empty.Empty;\n    }\n  }\n}\n\
        fn add(edit m: Machine) -> Int\n  errors Empty\n{\n  push(edit m.stack, pop_one(edit m.stack)? + pop_one(edit m.stack)?);\n  return len(m.stack);\n}\n\
        fn swap_names(edit m: Machine) -> Int\n  errors Empty\n{\n  insert(edit m.names, 0, pop_name(edit m.names)?);\n  insert(edit m.names, len(m.names) - 1, pop_name(edit m.names)?);\n  return len(m.names);\n}\n";
    let out = list_prints(
        "list-push-pop",
        functions,
        "  var m = Machine { stack: ints(4), names: words(3) };\n  for i in 0..5 {\n    print(add(edit m) catch {\n      _ => -1,\n    });\n    show_ints(m.stack);\n    print(swap_names(edit m) catch {\n      _ => -1,\n    });\n    show_words(m.names);\n  }\n  \
         m.names = list [];\n  print(swap_names(edit m) catch {\n    _ => -1,\n  });",
    );
    // `len(m.names) - 1` is read before the inner call takes the last name.
    assert_eq!(out, "3\n1 2 7 \n3\n3 1 2 \n2\n1 9 \n3\n2 3 1 \n1\n10 \n3\n1 2 3 \n-1\n\n3\n3 1 2 \n-1\n\n3\n2 3 1 \n-1\n");
}

/// A case without a name for an owned part has copies, so it can change or end the list
/// that the `match` looked at.
#[test]
fn a_case_changes_the_list_of_its_match() {
    let out = list_prints(
        "list-match",
        "",
        "  var xs = list [Item.Wide { it: row(1) }, Item.Sized { size: 7 }, Item.Words { all: words(2) }];\n  for i in 0..3 {\n    match xs[i] {\n      Item.Wide { it } => {\n        \
         for k in 0..20 {\n          push(edit xs, Item.Sized { size: k });\n        }\n        xs[0] = Item.Words { all: words(1) };\n        print(noise(8) + sum(it));\n      }\n      \
         Item.Sized { size } => {\n        xs = list [Item.Empty, Item.Empty, Item.Words { all: words(4) }];\n        print(noise(9) + size);\n      }\n      \
         Item.Words { all } => {\n        show_words(all);\n      }\n      Item.Empty => {\n        print(0);\n      }\n    }\n  }\n  print(len(xs));",
    );
    assert_eq!(out, "54321\n7\n1 2 3 4 \n3\n");
}

/// Row H4a and its variants: the result is ready before the list ends. In the functions
/// with `errors` and `ensures`, the result has another place in C.
#[test]
fn results_from_a_list_that_ends() {
    let functions = "fn first(n: Int) -> Int {\n  let xs = ints(n);\n  return xs[0];\n}\nfn inside(n: Int) -> Int {\n  let xs = rows(n);\n  return xs[1].d;\n}\nfn deep(n: Int) -> Int {\n  let all = list [named(n), named(0)];\n  return all[0].rows[1].c + all[0].row.a;\n}\nfn deep_alone(n: Int) -> Int {\n  let all = list [named(n), named(0)];\n  return all[0].row.e;\n}\nfn size(n: Int) -> Int {\n  let xs = ints(n);\n  return len(xs);\n}\n\
        fn first_row(n: Int) -> Row {\n  let xs = rows(n);\n  return xs[0];\n}\nfn taken_row(take xs: List<Row>) -> Row {\n  return xs[len(xs) - 1];\n}\n\
        fn made_row(n: Int) -> Row {\n  return rows(n)[0];\n}\nfn made_pair(n: Int) -> Pair {\n  return list [Pair { a: n, b: n + 1 }, Pair { a: 0, b: 0 }][0];\n}\n\
        fn failing_row(n: Int) -> Row\n  errors E\n{\n  let xs = rows(n);\n  if n > 3 {\n    fail E.Stop { at: xs[3].a };\n  }\n  return xs[0];\n}\n\
        pub fn checked_row(n: Int) -> Row\n  requires n > 0\n  ensures result.a == rows(1)[0].a\n{\n  let xs = rows(n);\n  return xs[0];\n}\n\
        fn from_case(n: Int) -> Row {\n  let s = list [Item.Wide { it: row(n) }];\n  match s[0] {\n    Item.Wide { it } => {\n      let k = noise(1);\n      return it;\n    }\n    _ => {\n    }\n  }\n  return row(0);\n}\n";
    let out = list_prints(
        "list-results",
        functions,
        "  print(first(3));\n  print(inside(3));\n  print(deep(3));\n  print(deep_alone(3));\n  print(size(3));\n  print(sum(first_row(2)));\n  print(sum(taken_row(rows(2))));\n  print(sum(made_row(2)));\n  print(made_pair(4).b);\n  \
         print(sum(failing_row(2) catch {\n    _ => row(0),\n  }));\n  print(sum(failing_row(5) catch {\n    E.Stop { at } => row(at),\n  }));\n  print(sum(checked_row(2)));\n  print(sum(from_case(1)));",
    );
    assert_eq!(out, "1\n5\n7\n7\n3\n54321\n65432\n54321\n5\n54321\n87654\n54321\n54321\n");
}

/// A contract can show a list, and so can the report of the caller.
#[test]
fn a_report_shows_a_list() {
    let code = |body: &str| format!("{LISTS}pub fn need(read xs: List<Int>, read s: Named, n: Int) -> Int\n  requires len(xs) > n && s.rows == s.rows\n  ensures result != xs[0]\n{{\n  return n;\n}}\npub fn look(read i: Item) -> Int\n  requires match i {{\n    Item.Words {{ all }} => len(all) > 1,\n    _ => true,\n  }}\n{{\n  return 1;\n}}\n{}", main_with(body));
    let err = report("list-report", &code("  print(need(ints(9), named(0), 9));"));
    assert!(err.contains("  value     xs = list [1, 2, 3, 4, 5, 6, 7, 8, ... 1 more]\n  value     n = 9\n  value     s.rows = list []\n"), "{err}");
    let err = report("list-report-ensures", &code("  print(need(ints(2), named(1), 1));"));
    assert!(err.starts_with("error R013") && err.contains("  value     xs = list [1, 2]\n"), "{err}");
    let err = report("list-report-names", &code("  print(look(Item.Words { all: words(1) }));"));
    assert!(err.contains("  value     i = Item.Words { all: list [\"1\"] }\n  value     all = list [\"1\"]\n"), "{err}");
}

// ---------------------------------------------------------------- parts of lists, and loops over elements

/// More functions for these programs. `total` and `join` loop over what they look at.
const VIEWS: &str = "\
struct Grid {
  name: Text,
  cells: [Int; 4],
  rows: List<List<Int>>,
}
fn total(read xs: List<Int>) -> Int {
  var all = 0;
  for x in xs {
    all = all + x;
  }
  return all;
}
fn join(read ts: List<Text>) -> Text {
  var out = \"\";
  for t in ts {
    append(edit out, t);
    append(edit out, \",\");
  }
  return out;
}
fn middle(read xs: List<Int>) -> Int {
  return total(xs[1..len(xs) - 1]);
}
fn show_part(read xs: List<Int>, from: Int, to: Int)
  effects Console
{
  show_ints(xs[from..to]);
}
fn numbers() -> [Int; 5] {
  return [10, 20, 30, 40, 50];
}
fn texts() -> [Text; 3] {
  return [to_text(7), to_text(8), to_text(9)];
}
fn up(edit n: Int) -> Int {
  n = n + 1;
  return n;
}
fn grid() -> Grid {
  return Grid { name: to_text(5), cells: [1, 2, 3, 4], rows: list [ints(2), list<Int> [], ints(3)] };
}
fn same_ints(take xs: List<Int>) -> List<Int> {
  return xs;
}
fn pulled(edit xs: List<Int>) -> List<Int> {
  return list [remove(edit xs, 0)];
}
";

fn views(name: &str, functions: &str, body: &str) -> String {
    list_prints(name, &format!("{VIEWS}{functions}"), body)
}

#[test]
fn part_of_a_list_and_an_array() {
    let out = views(
        "part-list",
        "",
        "  let xs = ints(5);\n  show_ints(xs[1..4]);\n  show_ints(xs[0..len(xs)]);\n  print(len(xs[2..5]));\n  let board = numbers();\n  show_ints(board[1..3]);\n  print(total(board[0..len(board)]));\n  \
         print(xs[0..2] == list [1, 2]);\n  print(board[0..1] == xs[0..1]);\n  print(board[1..1] != xs[2..2]);\n  \
         var ys = copy(xs[3..5]);\n  push(edit ys, 6);\n  show_ints(ys);\n  show_ints(xs);\n  var zs = copy(board[0..2]);\n  zs[0] = 0;\n  show_ints(zs);\n  print(board[0]);\n  \
         let ws = words(4);\n  show_words(ws[1..3]);\n  var us = copy(ws[2..4]);\n  append(edit us[0], \"!\");\n  show_words(us);\n  show_words(ws);\n  let ts = texts();\n  print(join(ts[1..3]));\n  let kept = copy(ts[0..2]);\n  print(join(kept));\n  \
         let rs = rows(3);\n  show_rows(rs[1..3]);\n  let g = grid();\n  print(total(g.cells[1..3]) + total(g.rows[2][1..3]));\n  print(len(g.rows[1..3]));\n  \
         let bools = [true, false, true];\n  print(copy(bools[1..3]) == list [false, true]);",
    );
    assert_eq!(out, "2 3 4 \n1 2 3 4 5 \n3\n20 30 \n150\ntrue\nfalse\nfalse\n4 5 6 \n1 2 3 4 5 \n0 20 \n10\n2 3 \n3! 4 \n1 2 3 4 \n8,9,\n7,8,\n65432 76543 \n10\n2\ntrue\n");
}

/// A `read` parameter is a part itself, and counts from its own start.
#[test]
fn part_of_a_part() {
    let out = views("part-part", "", "  let xs = ints(9);\n  print(middle(xs[2..8]));\n  show_part(xs[2..8], 1, 4);\n  show_part(numbers()[1..5], 2, 4);\n  show_part(xs[8..9], 1, 1);");
    assert_eq!(out, "22\n4 5 6 \n40 50 \n\n");
}

#[test]
fn empty_parts() {
    let out = views(
        "list-part-empty",
        "",
        "  let xs = ints(3);\n  let none = list<Int> [];\n  print(len(xs[0..0]) + len(xs[3..3]) + len(none[0..0]) + len(numbers()[5..5]));\n  print(total(none[0..0]));\n  for x in xs[1..1] {\n    print(x);\n  }\n  for x in none {\n    print(x);\n  }\n  \
         var made = copy(none[0..0]);\n  push(edit made, 4);\n  var other = copy(xs[2..2]);\n  insert(edit other, 0, 5);\n  show_ints(made);\n  show_ints(other);\n  for t in words(0) {\n    print(t);\n  }",
    );
    assert_eq!(out, "0\n0\n4 \n5 \n");
}

/// The value that a part looks into lives until the statement has used the part.
#[test]
fn part_of_a_made_value() {
    let out = views(
        "list-part-made",
        "",
        "  print(total(ints(6)[2..4]) + noise(3));\n  print(total(numbers()[3..5]));\n  print(total([4, 5, 6][0..2]));\n  print(join(texts()[0..2]));\n  print(join(words(5)[3..5]));\n  print(total(grid().rows[2][0..2]) + total(grid().cells[2..4]));\n  \
         var xs = ints(4);\n  print(total((take xs)[1..3]) + noise(4));\n  xs = ints(5);\n  xs = copy((take xs)[3..5]);\n  show_ints(xs);\n  var ts = texts();\n  ts = [copy((take ts)[1]), \"a\", \"b\"];\n  print(join(ts[0..2]));\n  print(join((take ts)[0..1]));\n  \
         let g = grid();\n  print(total((take g.rows)[0][0..2]) + len(g.name));\n  if total(ints(3)[0..2]) == 3 && join(texts()[2..3]) == \"9,\" {\n    print(1);\n  }\n  var n = 0;\n  while len(words(5)[n..5]) > 3 {\n    n = n + 1;\n  }\n  print(n);",
    );
    assert_eq!(out, "7\n90\n9\n7,8,\n4,5,\n10\n5\n4 5 \n8,a,\n8,\n4\n1\n2\n");
}

#[test]
fn part_of_a_list_out_of_range() {
    let case = |make: &str, from: &str, to: &str| format!("  let xs = {make};\n  let a = {from};\n  let b = {to};\n  print(\"before\");\n  print(len(xs[a..b]));");
    let max = "9223372036854775807";
    let mut cases = vec![];
    for make in ["ints(5)", "numbers()"] {
        cases.extend([case(make, "0 - 1", "3"), case(make, "2", "6"), case(make, "3", "2"), case(make, "6", "7"), case(make, "0 - 9223372036854775807 - 1", max), case(make, max, max)]);
    }
    cases.extend(
        [
            "  let xs = ints(5);\n  print(total(xs[0..9]));",
            "  let xs = ints(5);\n  show_part(xs[1..4], 0, 4);",
            "  let xs = numbers();\n  print(total(xs[0..len(xs) + 1]));",
            "  let xs = rows(2);\n  for x in xs[1..3] {\n    print(1);\n  }",
            "  print(total(ints(3)[2..4]));",
            "  let g = grid();\n  print(total(g.cells[3..5]));",
            "  let xs = ints(0);\n  print(total(xs[0..1]));",
        ]
        .map(String::from),
    );
    let all = bugs("part-list-range", &format!("{LISTS}{VIEWS}"), &cases);
    assert!(all.iter().all(|r| r.starts_with("error R003: part ")), "{all:#?}");
    for (i, what) in [(0, "a list"), (6, "an array")] {
        assert!(all[i].starts_with(&format!("error R003: part -1..3 is outside {what} of length 5\n")), "{}", all[i]);
        assert!(all[i].ends_with(&format!(": xs[a..b]\n  value     a = -1\n  value     b = 3\n  value     len(xs) = 5\n  blame     case_{i}\n")), "{}", all[i]);
    }
    assert!(all[12].contains("part 0..9 is outside a list of length 5\n") && all[13].contains("part 0..4 is outside a list of length 3\n"), "{all:#?}");
    assert!(all[14].contains("part 0..6 is outside an array of length 5\n") && all[17].contains("part 3..5 is outside an array of length 4\n"), "{all:#?}");
    // The interpreter knows where a list got its length, if the ends are literals.
    for (body, made) in [
        ("  let xs = list [1, 2];\n  print(len(xs[0..3]));", "list [1, 2]"),
        ("  let xs = list [1, 2];\n  let n = 1 + 2;\n  print(len(xs[0..n]));", "1 + 2"),
        ("  let xs = [1, 2];\n  let n = 0 - 2;\n  print(len(xs[n..1]));", "0 - 2"),
        ("  let xs = list [4, 3 - 3];\n  for x in xs[1..2] {\n    print(1 / x);\n  }", "3 - 3"),
    ] {
        assert_eq!(created_in(body), made, "{body}");
    }
}

#[test]
fn for_over_list_part_and_made_list() {
    let out = views(
        "for-list",
        "",
        "  let xs = ints(4);\n  for x in xs {\n    print(x);\n  }\n  for x in xs[1..3] {\n    print(x * 10);\n  }\n  for x in ints(2) {\n    print(x * 100);\n  }\n  for x in numbers()[3..5] {\n    print(x);\n  }\n  for x in ints(5)[4..5] {\n    print(x + 1);\n  }\n  \
         for x in list [7, 8] {\n    print(x);\n  }\n  let board = [true, false];\n  for b in board[0..len(board)] {\n    print(b);\n  }\n  for f in list [1.5, 2.5] {\n    print(f);\n  }\n  for r in rows(2) {\n    print(sum(r));\n  }\n  \
         for w in words(3)[1..3] {\n    print(w);\n    print(len(w));\n  }\n  for t in texts()[0..2] {\n    print(t);\n  }\n  for t in list [\"a\", \"b\"] {\n    print(t);\n  }\n  let g = grid();\n  for c in g.cells[2..4] {\n    print(c);\n  }\n  \
         var ys = ints(2);\n  for y in copy(ys) {\n    push(edit ys, y);\n  }\n  show_ints(ys);\n  for y in same_ints(take ys) {\n    print(y);\n    break;\n  }",
    );
    assert_eq!(out, "1\n2\n3\n4\n20\n30\n100\n200\n40\n50\n6\n7\n8\ntrue\nfalse\n1.5\n2.5\n54321\n65432\n2\n1\n3\n1\n7\n8\na\nb\n3\n4\n1 2 1 2 \n1\n");
}

/// The name is a copy of a plain element, and only looks at an owned one.
#[test]
fn loop_over_elements_with_parts() {
    let out = views(
        "for-parts",
        "fn show_item(read i: Item)\n  effects Console\n{\n  match i {\n    Item.Empty => {\n      print(\"empty\");\n    }\n    Item.Sized { size } => {\n      print(size);\n    }\n    Item.Wide { it } => {\n      print(it.e);\n    }\n    Item.Words { all } => {\n      show_words(all);\n    }\n  }\n}\n",
        "  var them = list [named(1), named(2)];\n  for a in them {\n    print(a.name);\n    show_rows(a.rows);\n    print(a.row.b + len(a.rows));\n    let mine = copy(a);\n    print(mine == a);\n  }\n  \
         let items = list [Item.Words { all: words(2) }, Item.Sized { size: 4 }, Item.Empty, Item.Wide { it: row(3) }];\n  for i in items {\n    show_item(i);\n    match i {\n      Item.Words { all } => {\n        for w in all {\n          print(w);\n        }\n      }\n      _ => {\n      }\n    }\n  }\n  \
         var kept = list<Text> [];\n  for a in them {\n    push(edit kept, copy(a.name));\n  }\n  for r in them[1].rows {\n    print(r.a);\n  }\n  push(edit them, named(3));\n  show_words(kept);\n  let options = list [Option.Some { value: 3 }, Option.None];\n  for o in options {\n    print(match o { Option.Some { value } => value, Option.None => -1 });\n  }\n  \
         let ts = list [Option.Some { value: to_text(6) }, Option.None];\n  for t in ts {\n    print(match t { Option.Some { value } => copy(value), Option.None => \"none\" });\n  }",
    );
    assert_eq!(out, "1\n54321 \n3\ntrue\n2\n54321 65432 \n5\ntrue\n1 2 \n1\n2\n4\nempty\n7\n1\n2\n1 2 \n3\n-1\n6\nnone\n");
}

#[test]
fn loop_over_elements_that_are_lists() {
    let out = views(
        "for-nested",
        "fn find(read lines: List<List<Int>>, wanted: Int) -> Int {\n  var at = 0;\n  for line in lines {\n    for x in line {\n      if x == wanted {\n        return at;\n      }\n      at = at + 1;\n    }\n  }\n  return -1;\n}\n",
        "  let g = grid();\n  for line in g.rows {\n    print(len(line));\n    for x in line {\n      print(x);\n    }\n    for x in line[0..len(line) / 2] {\n      print(x + 100);\n    }\n  }\n  print(find(g.rows, 3));\n  print(find(g.rows, 9));\n  \
         for line in list [ints(1), ints(2)] {\n    show_ints(line);\n    for y in copy(line) {\n      if y == 2 {\n        break;\n      }\n      print(y);\n    }\n  }\n  let deep = list [list [words(1), words(2)], list [words(3)]];\n  for a in deep {\n    for b in a {\n      for c in b {\n        print(c);\n        continue;\n      }\n    }\n  }",
    );
    assert_eq!(out, "2\n1\n2\n101\n0\n3\n1\n2\n3\n101\n4\n-1\n1 \n1\n1 2 \n1\n1\n1\n2\n1\n2\n3\n");
}

/// Row H10c: the loop owns the list that it goes over, and each way out frees it once.
#[test]
fn leaving_a_loop_over_a_made_list_frees_it() {
    let loops = |items: &str, end: &str| {
        format!(
            "  var n = 0;\n  for x in {items} {{\n    let inner = words(2);\n    if way == 1 {{\n      break;\n    }}\n    if way == 2 {{\n      return n + len(inner);\n    }}\n    if way == 3 {{\n      continue;\n    }}\n    if way == 4 {{\n      n = n + len(risky(n + 1)?);\n    }}\n    \
             if way == 5 {{\n      fail E.Stop {{ at: n + {end} }};\n    }}\n    for y in words(3)[1..3] {{\n      if way == 6 {{\n        return len(y) + {end};\n      }}\n      if way == 7 {{\n        break;\n      }}\n    }}\n    n = n + {end};\n  }}\n  return n;\n"
        )
    };
    let functions = format!(
        "fn plain(way: Int) -> Int\n  errors E\n{{\n{}}}\nfn owned(way: Int) -> Int\n  errors E\n{{\n{}}}\nfn part(way: Int) -> Int\n  errors E\n{{\n{}}}\nfn array(way: Int) -> Int\n  errors E\n{{\n{}}}\n\
         fn field(way: Int) -> Int\n  errors E\n{{\n{}}}\nfn taken(way: Int) -> Int\n  errors E\n{{\n  var ws = words(3);\n{}}}\nfn first(n: Int) -> Int {{\n  for x in ints(n) {{\n    return x;\n  }}\n  return 0;\n}}\n\
         fn first_word(n: Int) -> Text {{\n  for w in words(n) {{\n    return copy(w);\n  }}\n  return \"\";\n}}\nfn first_row(n: Int) -> Row {{\n  for r in rows(n) {{\n    return r;\n  }}\n  return row(0);\n}}\n\
         fn failing(way: Int) -> List<Int>\n  errors E\n{{\n  let made = risky(way)?;\n  return ints(len(made));\n}}\nfn header(way: Int) -> Int\n  errors E\n{{\n  var n = 0;\n  let before = words(2);\n  for x in failing(way)? {{\n    n = n + x;\n  }}\n  for x in words(5)[0..len(risky(way + 1)?)] {{\n    n = n + len(x);\n  }}\n  return n + len(before);\n}}\n",
        loops("ints(3)", "x"),
        loops("words(3)", "len(x)"),
        loops("words(5)[1..4]", "len(x)"),
        loops("texts()[0..3]", "len(x)"),
        loops("named(3).rows", "x.a"),
        loops("(take ws)[0..3]", "len(x)"),
    );
    let mut body = String::new();
    for f in ["plain", "owned", "part", "array", "field", "taken"] {
        body.push_str(&format!("  for way in 0..8 {{\n    print({f}(way) catch {{\n      E.Stop {{ at }} => at + 1000,\n    }});\n  }}\n"));
    }
    body.push_str("  print(first(3));\n  print(first(0));\n  print(first_word(2));\n  print(sum(first_row(2)));\n  for way in -1..3 {\n    print(header(way) catch {\n      E.Stop { at } => at + 1000,\n    });\n  }");
    // In the first round of way 4, `n` becomes 3 + 1, and then `risky(5)` fails.
    let of = |sum: i64| format!("{sum}\n0\n2\n0\n1005\n1001\n2\n{sum}\n");
    let want = [of(6), of(3), of(3), of(3), of(6), of(3)].concat() + "1\n0\n1\n54321\n13\n6\n11\n1003\n";
    assert_eq!(views("for-made-list", &functions, &body), want);
}

/// Row N2: the result is ready before the list ends. Row N8: the whole list can leave its
/// loop, because nothing reads it after that.
#[test]
fn a_value_leaves_its_loop() {
    let out = views(
        "for-return",
        "fn score(n: Int) -> Int {\n  let players = rows(n);\n  for p in players {\n    return p.c;\n  }\n  return 0;\n}\nfn name(n: Int) -> Text {\n  let all = list [named(n), named(1)];\n  for a in all {\n    return copy(a.name);\n  }\n  return \"\";\n}\nfn row_of(n: Int) -> Row {\n  let all = list [named(n), named(1)];\n  for a in all {\n    return a.row;\n  }\n  return row(0);\n}\n\
         fn has(take xs: List<Int>, key: Int) -> List<Int> {\n  for x in xs {\n    if x == key {\n      return xs;\n    }\n  }\n  return list [0];\n}\nfn has_word(take ws: List<Text>, read key: Text) -> List<Text> {\n  for w in ws {\n    if w == key {\n      return ws;\n    }\n  }\n  return list<Text> [];\n}\n\
         fn rows_of(take g: Grid) -> List<List<Int>> {\n  for line in g.rows {\n    if len(line) == 2 {\n      return take g.rows;\n    }\n  }\n  return list<List<Int>> [];\n}\n",
        "  print(score(3) + noise(5));\n  print(name(4));\n  print(sum(row_of(1)));\n  var xs = has(ints(3), 2);\n  push(edit xs, 9);\n  show_ints(xs);\n  show_ints(has(ints(3), 7));\n  var ws = has_word(words(3), \"2\");\n  append(edit ws[0], \"!\");\n  push(edit ws, to_text(5));\n  show_words(ws);\n  print(len(rows_of(grid())));",
    );
    assert_eq!(out, "3\n4\n54321\n1 2 3 9 \n0 \n1! 2 3 5 \n3\n");
}

/// The body can change what the loop does not read, and after the loop all is allowed.
#[test]
fn changes_next_to_a_loop() {
    let out = views(
        "for-changes",
        "",
        "  var g = grid();\n  for line in g.rows {\n    append(edit g.name, to_text(len(line)));\n    g.cells[0] = g.cells[0] + total(line);\n  }\n  print(g.name);\n  print(g.cells[0]);\n  for c in g.cells[1..4] {\n    push(edit g.rows, ints(c));\n    g.name = to_text(c);\n  }\n  print(len(g.rows));\n  \
         push(edit g.rows, ints(1));\n  var xs = ints(3);\n  var ys = ints(0);\n  for x in xs {\n    insert(edit ys, 0, x);\n    let k = noise(x);\n  }\n  push(edit xs, 4);\n  xs[0] = 9;\n  show_ints(xs);\n  show_ints(ys);\n  \
         var all = 0;\n  for x in xs[up(edit all)..len(xs)] {\n    all = all + x;\n  }\n  print(all);\n  for x in pulled(edit xs) {\n    push(edit xs, x);\n  }\n  show_ints(xs);\n  let ts = texts();\n  for t in ts[0..2] {\n    push(edit ys, len(t));\n  }\n  show_ints(ys);",
    );
    assert_eq!(out, "5203\n10\n6\n9 2 3 4 \n3 2 1 \n10\n2 3 4 9 \n3 2 1 1 1 \n");
}

/// The ends of a part are read from left to right, and the first one before the second
/// one changes it (O10).
#[test]
fn ends_of_a_list_part_are_read_from_left_to_right() {
    let out = views(
        "part-list-order",
        "",
        "  let xs = ints(6);\n  let board = numbers();\n  var from = 1;\n  show_ints(xs[from..up(edit from)]);\n  show_ints(board[from..up(edit from) + 1]);\n  show_ints(xs[up(edit from) - 4..from]);\n  print(from);\n  var g = grid();\n  show_ints(g.rows[2][g.cells[0]..up(edit g.cells[0])]);\n  \
         let grids = [ints(2), ints(5)];\n  var i = 0;\n  show_ints(grids[i][0..up(edit i)]);\n  show_ints(grids[i][up(edit i)..len(grids[1])]);\n  var ps = list [Pair { a: 1, b: 3 }];\n  for x in xs[ps[0].a..up(edit ps[0].b)] {\n    push(edit ps, Pair { a: x, b: 0 });\n  }\n  print(len(ps));",
    );
    assert_eq!(out, "2 \n30 40 \n1 2 3 4 \n4\n2 \n1 \n3 4 5 \n4\n");
}

/// Nobody copies the elements of a part or of a loop. `VET_LIMIT` refuses each block of
/// more than 16 bytes, and none of these values is made with one.
#[test]
fn views_are_not_copied() {
    let code = format!("{TOOLS}{VIEWS}{LISTS}{}", main_with("  let board = numbers();\n  print(total(board[0..5]));\n  print(total(board[1..4]));\n  var all = 0;\n  for x in board[0..len(board)] {\n    all = all + x;\n  }\n  print(all);\n  for x in numbers()[1..5] {\n    all = all + x;\n  }\n  print(all);"));
    let dir = folder("view-limit");
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    let _core = Core::take();
    let out = vet_command(&dir, &["run", "t.vet"]).env("VET_CFLAGS", format!("{} -DVET_LIMIT=16", flags())).output().expect("vet runs");
    assert_eq!((text(&out.stdout).as_str(), text(&out.stderr).as_str(), out.status.code()), ("150\n90\n150\n290\n", "", Some(0)));
}

/// A part is a view in the interpreter too, and the view is gone after the loop: else each
/// later change would copy the list. The number of steps shows both.
#[test]
fn loops_cost_steps() {
    let steps = |body: &str| {
        let src = Source::new("t.vet", &format!("{LISTS}fn f(edit xs: List<Int>, read ws: List<Text>, board: [Int; 1000]) -> Int {{\n{body}\n  return 1;\n}}\nfn main() {{\n}}\n"));
        on_big_stack(move || {
            let p = program(&src);
            let number = |n: i64| Value::Int(n, NOWHERE);
            let list = |items: Vec<Value>| Value::List(Items::new(items), NOWHERE);
            let word = Value::Text(Chars::new("ab".to_string()), NOWHERE);
            let args = vec![list((0..100_000).map(number).collect()), list(vec![word; 1000]), Value::Array((0..1000).map(number).collect())];
            call_counted(&p,index_of(&p, "f"), args, &Limits { steps: 10_000_000, depth: 10 }, &mut String::new()).steps
        })
        .expect("a thread")
    };
    // One step for each round, also for an empty body.
    let all = steps("  for x in xs {\n  }");
    assert!((100_000..100_020).contains(&all), "{all}");
    // The name of a large plain element is a copy, and a list in a list is not copied.
    let boards = |body: &str| steps(&format!("  let boards = list [board, board, board];\n  {body}")) as i64;
    let copies = boards("for one in boards {\n  }") - boards("let k = 1;");
    assert!((3 * 1000 / 16..3 * 1100 / 16 + 20).contains(&copies), "{copies}");
    let looks = steps("  let all = list [copy(xs)];\n  for one in all {\n  }") as i64 - steps("  let all = list [copy(xs)];") as i64;
    assert!(looks < 10, "{looks}");
    // The start costs the same for each length, and a part of an array only its own elements.
    assert!(steps("  for x in xs {\n    break;\n  }") < 20);
    assert!(steps("  let k = len(xs[10..90000]);") < 20);
    assert!(steps("  let k = len(board[10..20]);") < 20);
    let part = steps("  let k = len(board[0..960]);");
    assert!((60..80).contains(&part), "{part}");
    // After each way out, `push` copies nothing.
    for ways in ["for x in xs {\n    break;\n  }", "for x in xs[0..3] {\n    continue;\n  }", "for x in xs[0..3] {\n  }", "for x in xs {\n    if x == 2 {\n      break;\n    }\n  }", "let k = len(xs[0..3]);"] {
        let n = steps(&format!("  {ways}\n  push(edit xs, 1);\n  xs[0] = 5;"));
        assert!(n < 50, "{ways}: {n}");
    }
    // The name of an element that is a list or a text ends with its loop too.
    let text = steps("  var all = list [copy(xs[0..50000])];\n  for one in all {\n    break;\n  }\n  push(edit all[0], 1);") as i64;
    let without = steps("  var all = list [copy(xs[0..50000])];\n  push(edit all[0], 1);") as i64;
    assert!((text - without).abs() < 10, "{text} and {without}");
}

// ---------------------------------------------------------------- `[T]`, `swap`, `list [x; n]`, loops over arrays

/// Functions that change the elements of a run in place.
const RUNS: &str = "\
fn sort<T>(edit items: [T])
  where T: Order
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
fn fill(edit items: [Int], n: Int) -> Int {
  for i in 0..len(items) {
    items[i] = n;
  }
  return len(items);
}
fn count_up(edit items: [Int], stop: Int) -> Int
  errors E
{
  for i in 0..len(items) {
    if i == stop {
      fail E.Stop { at: items[i] };
    }
    items[i] = items[i] + 100;
  }
  return len(items);
}
fn mark(edit items: [Text], n: Int) {
  for i in 0..len(items) {
    append(edit items[i], to_text(n));
  }
}
fn inner(edit items: [Text]) {
  mark(edit items[1..len(items) - 1], 0);
}
fn kept(edit items: [Int]) -> List<Int> {
  return copy(items);
}
fn first_and(edit items: [Int], n: Int) -> Int {
  items[0] = 0;
  return n;
}
fn run_total(edit items: [Int]) -> Int {
  var all = 0;
  for x in items {
    all = all + x;
  }
  return all + total(items) + total(items[0..1]);
}
struct Board {
  name: Text,
  cells: [Int; 8],
  rows: List<[Int; 3]>,
}
fn board() -> Board {
  return Board { name: to_text(1), cells: [5, 3, 8, 1, 7, 2, 6, 4], rows: list [[3, 2, 1], [6, 5, 4]] };
}
";

fn runs(name: &str, functions: &str, body: &str) -> String {
    views(name, &format!("{RUNS}{functions}"), body)
}

#[test]
fn edit_a_part() {
    let out = runs(
        "run-sort",
        "",
        "  var xs = list [5, 3, 9, 1, 5, 2, 8];\n  sort(edit xs);\n  show_ints(xs);\n  xs = list [5, 3, 9, 1, 5, 2, 8];\n  sort(edit xs[1..5]);\n  show_ints(xs);\n  sort(edit xs[3..3]);\n  sort(edit xs[7..7]);\n  var none = list<Int> [];\n  sort(edit none);\n  sort(edit none[0..0]);\n  show_ints(none);\n  \
         var ws = list [to_text(30), to_text(4), to_text(200), to_text(1)];\n  sort(edit ws);\n  show_words(ws);\n  push(edit ws, to_text(5));\n  sort(edit ws[2..5]);\n  show_words(ws);\n  \
         var fs = [2.5, 1.5, 0.5];\n  sort(edit fs);\n  print(fs[0]);\n  print(fs[2]);",
    );
    assert_eq!(out, "1 2 3 5 5 8 9 \n5 1 3 5 9 2 8 \n\n1 200 30 4 \n1 200 30 4 5 \n0.5\n2.5\n");
}

/// The caller sees the changes from before the error, and its list has its whole length
/// again.
#[test]
fn edit_a_part_after_an_error() {
    let out = runs(
        "run-error",
        "fn pass(edit items: [Int], stop: Int) -> Int\n  errors E\n{\n  let n = count_up(edit items[1..len(items)], stop)?;\n  items[0] = 7;\n  return n;\n}\nfn sum_of(edit xs: List<Int>, stop: Int) -> Int\n  errors E\n{\n  let n = pass(edit xs[2..6], stop)?;\n  push(edit xs, n);\n  return n;\n}\n",
        "  var xs = ints(6);\n  print(count_up(edit xs[1..4], 2) catch {\n    E.Stop { at } => at,\n  });\n  show_ints(xs);\n  push(edit xs, 9);\n  show_ints(xs);\n  print(sum_of(edit xs, 1) catch {\n    E.Stop { at } => at,\n  });\n  show_ints(xs);\n  print(sum_of(edit xs, 9) catch {\n    E.Stop { at } => at,\n  });\n  show_ints(xs);\n  \
         var a = [1, 2, 3];\n  print(count_up(edit a[1..3], 1) catch {\n    E.Stop { at } => at,\n  });\n  print(count_up(edit a, 2) catch {\n    E.Stop { at } => at,\n  });\n  print(a[0] * 1000000 + a[1] * 1000 + a[2]);",
    );
    assert_eq!(out, "4\n1 102 103 4 5 6 \n1 102 103 4 5 6 9 \n5\n1 102 103 104 5 6 9 \n3\n1 102 7 204 105 106 9 3 \n3\n3\n101202003\n");
}

/// The caller never sees an element of which only the first field is new.
#[test]
fn an_error_leaves_no_half_element_in_a_run() {
    let out = runs(
        "run-half",
        "fn half(edit items: [Pair], n: Int) -> Int\n  errors E\n{\n  items[1] = Pair { a: 9, b: len(risky(n)?) };\n  return 0;\n}\n",
        "  var ps = list [Pair { a: 1, b: 2 }; 3];\n  print(half(edit ps[1..3], 5) catch {\n    E.Stop { at } => at,\n  });\n  print(ps[2].a);\n  print(half(edit ps[1..3], 1) catch {\n    E.Stop { at } => at,\n  });\n  print(ps[2].a);\n  print(ps[1].a);",
    );
    assert_eq!(out, "5\n1\n0\n9\n1\n");
}

#[test]
fn edit_part_of_a_part() {
    let out = runs(
        "run-part-part",
        "",
        "  var ws = words(6);\n  inner(edit ws[1..5]);\n  show_words(ws);\n  inner(edit ws);\n  show_words(ws);\n  push(edit ws, to_text(7));\n  var ts = [to_text(1), to_text(2), to_text(3), to_text(4)];\n  inner(edit ts[0..3]);\n  print(join(ts[0..4]));\n  print(len(ws));",
    );
    assert_eq!(out, "1 2 30 40 5 6 \n1 20 300 400 50 6 \n1,20,3,4,\n7\n");
}

#[test]
fn edit_a_whole_array_and_list_as_a_run() {
    let out = runs(
        "run-whole",
        "fn deep(edit b: Board, i: Int) {\n  sort(edit b.rows[i]);\n  sort(edit b.cells[0..4]);\n  append(edit b.name, \"!\");\n}\n",
        "  var a = [4, 2, 3, 1];\n  let before = a;\n  sort(edit a);\n  show_ints(a[0..4]);\n  show_ints(before[0..4]);\n  var b = board();\n  let was = copy(b);\n  sort(edit b.cells);\n  show_ints(b.cells[0..8]);\n  show_ints(was.cells[0..8]);\n  b = board();\n  deep(edit b, 1);\n  show_ints(b.cells[0..8]);\n  show_ints(b.rows[0][0..3]);\n  show_ints(b.rows[1][0..3]);\n  \
         sort(edit b.rows[0][1..3]);\n  show_ints(b.rows[0][0..3]);\n  print(b.name);\n  push(edit b.rows, [9, 8, 7]);\n  sort(edit b.rows[2]);\n  show_ints(b.rows[2][0..3]);\n  var g = list [list [3, 1, 2], list [6, 5]];\n  sort(edit g[0]);\n  sort(edit g[1][0..2]);\n  push(edit g[0], 4);\n  show_ints(g[0]);\n  show_ints(g[1]);\n  \
         var zs = ints(3);\n  print(run_total(edit zs));\n  var rs = [a, before];\n  print(fill(edit rs[1], 6));\n  show_ints(rs[0][0..4]);\n  show_ints(rs[1][0..4]);\n  show_ints(before[0..4]);\n  let copied = kept(edit rs[1][1..3]);\n  var more = kept(edit rs[0]);\n  push(edit more, len(copied));\n  show_ints(more);\n  var xs = ints(4);\n  more = kept(edit xs[1..3]);\n  push(edit more, 0);\n  push(edit xs, 5);\n  more[0] = 50;\n  show_ints(more);\n  show_ints(xs);",
    );
    assert_eq!(out, "1 2 3 4 \n4 2 3 1 \n1 2 3 4 5 6 7 8 \n5 3 8 1 7 2 6 4 \n1 3 5 8 7 2 6 4 \n3 2 1 \n4 5 6 \n3 1 2 \n1!\n7 8 9 \n1 2 3 4 \n5 6 \n13\n4\n1 2 3 4 \n6 6 6 6 \n4 2 3 1 \n1 2 3 4 2 \n50 3 0 \n1 2 3 4 5 \n");
}

/// The other arguments are read before the call, and the ends of the part before the
/// arguments behind it.
#[test]
fn plain_element_and_an_edited_part() {
    let out = runs(
        "run-order",
        "fn longer_list(edit xs: List<Int>) -> Int {\n  for i in 0..20 {\n    push(edit xs, len(xs) + 1);\n  }\n  return len(xs);\n}\nfn note(edit log: List<Int>, n: Int) -> Int {\n  push(edit log, n);\n  return n;\n}\nfn two_runs(edit a: [Int], n: Int, edit b: [Int]) -> Int {\n  a[0] = n + b[0];\n  return len(a) * 10 + len(b);\n}\n",
        "  var xs = ints(4);\n  print(first_and(edit xs[0..2], xs[0]));\n  show_ints(xs);\n  var a = [7, 8];\n  print(first_and(edit a, a[0] + a[1]));\n  print(a[0]);\n  var log = list<Int> [];\n  var ys = ints(5);\n  print(two_runs(edit xs[note(edit log, 1)..note(edit log, 3)], note(edit log, 5), edit ys[note(edit log, 2)..len(ys)]));\n  show_ints(log);\n  show_ints(xs);\n  \
         var from = 1;\n  print(first_and(edit xs[from..up(edit from) + 1], from));\n  show_ints(xs);\n  var g = list [ints(3), ints(2)];\n  var i = 0;\n  print(first_and(edit g[i], up(edit i)));\n  show_ints(g[0]);\n  \
         var zs = ints(1);\n  print(fill(edit zs, longer_list(edit zs)));\n  show_ints(zs);\n  swap(edit zs, 0, longer_list(edit zs) - 1);\n  show_ints(zs);",
    );
    assert_eq!(out, "1\n0 2 3 4 \n15\n0\n23\n1 3 5 2 \n0 8 3 4 \n2\n0 0 3 4 \n1\n0 2 3 \n21\n21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 \n41 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 21 \n");
}

/// A bad part stops the program before the next argument and before any change.
#[test]
fn an_edited_part_out_of_range() {
    let max = "9223372036854775807";
    let mut cases = vec![];
    for make in ["ints(5)", "numbers()"] {
        for (from, to) in [("0 - 1", "3"), ("2", "6"), ("3", "2"), ("6", "7"), (max, max), ("0 - 9223372036854775807 - 1", max)] {
            cases.push(format!("  var xs = {make};\n  let a = {from};\n  let b = {to};\n  print(fill(edit xs[a..b], 1));"));
        }
    }
    let first = cases.len();
    cases.extend(
        [
            "  var xs = ints(5);\n  print(first_and(edit xs[2..9], 1 / (len(xs) - 5)));",
            "  var xs = ints(5);\n  print(first_and(edit xs[2..4], 1 / (len(xs) - 5)));",
            "  var ws = words(4);\n  mark(edit ws[1..5], 1);",
            "  var ws = words(4);\n  inner(edit ws[0..1]);",
            "  var b = board();\n  sort(edit b.cells[0..9]);",
            "  var b = board();\n  sort(edit b.rows[2]);",
            "  var b = board();\n  sort(edit b.rows[1][1..4]);",
            "  var xs = ints(3);\n  print(first_and(edit xs[1..1], 2));",
        ]
        .map(String::from),
    );
    // Each case declares the effect.
    let cases: Vec<String> = cases.iter().map(|c| format!("  print(0);\n{c}")).collect();
    let all = bugs("run-range", &format!("{LISTS}{VIEWS}{RUNS}"), &cases);
    for (i, what) in [(0, "a list"), (6, "an array")] {
        assert!(all[i].starts_with(&format!("error R003: part -1..3 is outside {what} of length 5\n")), "{}", all[i]);
        assert!(all[i].ends_with(&format!(": xs[a..b]\n  value     a = -1\n  value     b = 3\n  value     len(xs) = 5\n  blame     case_{i}\n")), "{}", all[i]);
    }
    for (i, want) in ["R003: part 2..9 is outside a list of length 5", "R002: division by zero", "R003: part 1..5 is outside a list of length 4", "R003: part 1..0 is outside a list of length 1", "R003: part 0..9 is outside an array of length 8", "R003: index 2 is outside a list of length 2", "R003: part 1..4 is outside an array of length 3", "R003: index 0 is outside a list of length 0"].iter().enumerate() {
        assert!(all[first + i].starts_with(&format!("error {want}")), "{}", all[first + i]);
    }
}

#[test]
fn swap_in_list_array_and_run() {
    let out = runs(
        "run-swap",
        "fn turn(edit items: [Text]) {\n  for i in 0..len(items) / 2 {\n    swap(edit items, i, len(items) - 1 - i);\n  }\n}\n",
        "  var xs = ints(4);\n  swap(edit xs, 0, 3);\n  swap(edit xs, 1, 1);\n  show_ints(xs);\n  swap(edit xs, xs[1], len(xs) - 1);\n  show_ints(xs);\n  var ws = words(5);\n  swap(edit ws, 2, 2);\n  swap(edit ws, 0, 4);\n  show_words(ws);\n  turn(edit ws[1..5]);\n  show_words(ws);\n  var ts = texts();\n  swap(edit ts, 0, 2);\n  turn(edit ts);\n  swap(edit ts, 1, 0);\n  print(join(ts[0..3]));\n  \
         var rs = rows(3);\n  swap(edit rs, 0, 2);\n  show_rows(rs);\n  var them = list [named(1), named(2)];\n  swap(edit them, 1, 0);\n  swap(edit them[0].rows, 0, 1);\n  print(them[0].name);\n  show_rows(them[0].rows);\n  show_rows(them[1].rows);\n  var b = board();\n  swap(edit b.cells, 0, 7);\n  swap(edit b.rows, 0, 1);\n  swap(edit b.rows[0], 0, 2);\n  show_ints(b.cells[0..8]);\n  show_ints(b.rows[0][0..3]);\n  \
         swap(edit xs[1..4], 0, 2);\n  show_ints(xs);\n  var bs = [true, false];\n  swap(edit bs, 0, 1);\n  print(bs[1]);\n  let kept_ws = copy(ws);\n  swap(edit ws, 0, 1);\n  show_words(kept_ws);\n  show_words(ws);",
    );
    assert_eq!(out, "4 2 3 1 \n4 2 1 3 \n5 2 3 4 1 \n5 1 4 3 2 \n8,7,9,\n76543 65432 54321 \n2\n65432 54321 \n54321 \n4 3 8 1 7 2 6 5 \n4 5 6 \n4 3 1 2 \ntrue\n5 1 4 3 2 \n1 5 4 3 2 \n");
    let max = "9223372036854775807";
    let cases = [
        "  var xs = ints(3);\n  let i = 3;\n  let j = 0;\n  swap(edit xs, i, j);".to_string(),
        "  var xs = ints(3);\n  let i = 0;\n  let j = 0 - 1;\n  swap(edit xs, i, j);".to_string(),
        "  var xs = numbers();\n  let i = 5;\n  let j = 9;\n  swap(edit xs, i, j);".to_string(),
        "  var xs = ints(0);\n  swap(edit xs, 0, 0);".to_string(),
        format!("  var xs = ints(3);\n  swap(edit xs, 1, {max});"),
        "  var ts = texts();\n  swap(edit ts[1..3], 0, 2);".to_string(),
        "  var ws = words(4);\n  swap(edit ws[1..3], 2, 0);".to_string(),
        "  var xs = ints(3);\n  swap(edit xs, 7, 1 / (len(xs) - 3));".to_string(),
        "  var xs = numbers();\n  swap(edit xs, 7, 0);".to_string(),
    ];
    let cases = cases.map(|c| format!("  print(0);\n{c}"));
    let all = bugs("run-swap-range", &format!("{LISTS}{VIEWS}{RUNS}"), &cases);
    for (i, want) in [
        "R003: index 3 is outside a list of length 3\n",
        "R003: index -1 is outside a list of length 3\n",
        "R003: index 5 is outside an array of length 5\n",
        "R003: index 0 is outside a list of length 0\n",
        "R003: index 9223372036854775807 is outside a list of length 3\n",
        // A part has the type of a list, also when it is a part of an array.
        "R003: index 2 is outside a list of length 2\n",
        "R003: index 2 is outside a list of length 2\n",
        "R002: division by zero",
        "R003: index 7 is outside an array of length 5\n",
    ]
    .iter()
    .enumerate()
    {
        assert!(all[i].starts_with(&format!("error {want}")), "{}", all[i]);
    }
    assert!(all[0].ends_with(": swap(edit xs, i, j)\n  value     i = 3\n  value     j = 0\n  value     len(xs) = 3\n  blame     case_0\n"), "{}", all[0]);
}

#[test]
fn for_over_an_array() {
    let out = runs(
        "for-array",
        "fn sum_of(xs: [Int; 5]) -> Int {\n  var all = 0;\n  for x in xs {\n    all = all + x;\n  }\n  return all;\n}\nfn longest(read ts: [Text; 3]) -> Int {\n  var most = 0;\n  for t in ts {\n    if len(t) > most {\n      most = len(t);\n    }\n  }\n  return most;\n}\nfn doubled(edit xs: [Int; 3]) -> Int {\n  var all = 0;\n  for x in xs {\n    all = all + x;\n  }\n  xs[0] = all;\n  return all;\n}\n",
        "  let xs = numbers();\n  for x in xs {\n    print(x);\n    if x == 20 {\n      break;\n    }\n  }\n  print(sum_of(xs));\n  let ts = texts();\n  print(longest(ts));\n  for t in ts {\n    print(t);\n  }\n  for x in [1, 2, 3] {\n    print(x);\n  }\n  for t in texts() {\n    if t == \"8\" {\n      continue;\n    }\n    print(t);\n  }\n  for x in [4; 2] {\n    print(x);\n  }\n  \
         let b = board();\n  var all = 0;\n  for c in b.cells {\n    all = all * 10 + c;\n  }\n  print(all);\n  for r in b.rows {\n    for x in r {\n      print(x);\n    }\n  }\n  for r in [row(1), row(2)] {\n    print(sum(r));\n  }\n  for r in [ints(1), ints(2)] {\n    show_ints(r);\n  }\n  var a = [1, 2, 3];\n  print(doubled(edit a));\n  print(a[0]);\n  for t in texts() {\n    print(t);\n    break;\n  }",
    );
    assert_eq!(out, "10\n20\n150\n1\n7\n8\n9\n1\n2\n3\n7\n9\n4\n4\n53817264\n3\n2\n1\n6\n5\n4\n54321\n65432\n1 \n1 2 \n6\n6\n7\n");
}

#[test]
fn list_repeat() {
    let out = runs(
        "list-repeat",
        "fn zeros(n: Int) -> List<Int> {\n  return list [0; n];\n}\n",
        "  for n in list [0, 1, 1000] {\n    let xs = zeros(n);\n    print(len(xs));\n    print(total(xs));\n  }\n  var xs = list [7; 3];\n  xs[1] = 0;\n  push(edit xs, 9);\n  show_ints(xs);\n  xs = list [xs[0] + 1; len(xs) - 2];\n  show_ints(xs);\n  let rs = list [row(1); 2];\n  show_rows(rs);\n  var g = list [[0; 3]; 2];\n  g[0][1] = 5;\n  print(g[0][1] + g[1][1]);\n  let bs = list<Bool> [true; 2];\n  print(bs[1]);\n  \
         for x in list [4; 2] {\n    print(x);\n  }\n  print(total(list [6; 5]));\n  print(len(list<Float> [0.5; 0]));\n  let os = list [Option.Some { value: 3 }; 2];\n  print(match os[1] { Option.Some { value } => value, Option.None => 0 });\n  var e = list [1; 0];\n  push(edit e, 2);\n  show_ints(e);\n  var log = 0;\n  print(len(list [up(edit log); log + 2]));\n  sort(edit xs);",
    );
    assert_eq!(out, "0\n0\n1\n0\n1000\n0\n7 0 7 9 \n8 8 \n54321 54321 \n5\ntrue\n4\n4\n30\n0\n3\n2 \n3\n");
    let all = bugs(
        "list-repeat-below",
        LISTS,
        &[
            "  let n = 0 - 1;\n  print(len(list [0; n]));".to_string(),
            "  let xs = ints(2);\n  print(len(list [row(1); len(xs) - 5]));".to_string(),
            "  let n = 0 - 9223372036854775807 - 1;\n  print(len(list [[0; 100]; n]));".to_string(),
            "  let n = 0;\n  print(len(list [1 / n; n - 1]));".to_string(),
        ],
    );
    assert!(all[0].starts_with("error R009: a list cannot have the length -1\n") && all[0].contains(": list [0; n]\n  value     n = -1\n"), "{}", all[0]);
    assert!(all[1].starts_with("error R009: a list cannot have the length -3\n") && all[1].contains("  value     len(xs) - 5 = -3\n"), "{}", all[1]);
    assert!(all[2].starts_with("error R009: a list cannot have the length -9223372036854775808\n"), "{}", all[2]);
    assert!(all[3].starts_with("error R002"), "{}", all[3]);
}

/// Each value is read when its turn comes, so a later argument does not change it.
#[test]
fn values_are_read_before_a_later_edit() {
    let out = runs(
        "run-order",
        "fn bump(edit n: Int) -> Int {\n  n = n + 1;\n  return n;\n}\n",
        "  var n = 2;\n  let ys = list [n; bump(edit n)];\n  show_ints(ys);\n  print(n);\n  var xs = ints(3);\n  var i = 0;\n  swap(edit xs, i, bump(edit i));\n  show_ints(xs);\n  print(i);",
    );
    assert_eq!(out, "2 2 2 \n3\n2 1 3 \n1\n");
}

/// Only native code asks for the memory. The interpreter stops at its limit of steps.
#[test]
fn list_too_large_is_r008() {
    let dir = folder("list-repeat-r008");
    for (body, at) in [
        ("list [0; 4000000000000000000]", "list [0; 4000000000000000000]"),
        ("list [0; 9223372036854775807]", "list [0; 9223372036854775807]"),
        ("list [true; 9223372036854775807]", "list [true; 9223372036854775807]"),
        // The number of bytes is larger than 2^64 and wraps to a small one.
        ("list [[0; 4]; 576460752303423489]", "list [[0; 4]; 576460752303423489]"),
    ] {
        std::fs::write(dir.join("t.vet"), main_with(&format!("  print(1);\n  let xs = {body};\n  print(len(xs));"))).expect("writable");
        let out = vet(&dir, &["run", "t.vet"]);
        let err = text(&out.stderr);
        assert_eq!((text(&out.stdout).as_str(), out.status.code()), ("1\n", Some(101)), "{err}");
        assert!(err.starts_with("error R008: the program needs more memory than it can get\n") && err.contains(&format!(": {at}\n")), "{err}");
    }
    let src = Source::new("t.vet", "fn f(n: Int) -> Int {\n  let xs = list [0; n];\n  return len(xs);\n}\nfn main() {\n}\n");
    on_big_stack(move || {
        let p = program(&src);
        let run = |n: i64| call(&p, 0, vec![Value::Int(n, NOWHERE)], &Limits { steps: 1_000_000, depth: 10 }, &mut String::new());
        assert!(matches!(run(4_000_000_000_000_000_000), Outcome::NotFinished) && matches!(run(i64::MAX), Outcome::NotFinished));
        assert!(matches!(run(1_000_000), Outcome::Done(Value::Int(1_000_000, _))));
    })
    .expect("a thread");
}

/// `vet check` keeps the inputs for its report, so the list of a function shares its elements
/// with one of them. It gets its own ones, once, before a change through a run, and the input
/// stays the same. An edited part costs the same for each length.
#[test]
fn an_edited_part_costs_steps() {
    let steps = |body: &str, is_shared: bool| {
        let src = Source::new("t.vet", &format!("{TOOLS}{RUNS}{VIEWS}{LISTS}fn f(edit xs: List<Int>, edit a: [Int; 1000]) -> Int {{\n{body}\n  return 1;\n}}\nfn main() {{\n}}\n"));
        on_big_stack(move || {
            let p = program(&src);
            let number = |n: i64| Value::Int(n, NOWHERE);
            let args = vec![Value::List(Items::new((0..100_000).map(number).collect()), NOWHERE), Value::Array((0..1000).map(number).collect())];
            let input = if is_shared { args.clone() } else { vec![] };
            let steps = call_counted(&p, index_of(&p, "f"), args, &Limits { steps: 10_000_000, depth: 10 }, &mut String::new()).steps as i64;
            if let Some(Value::List(items, _)) = input.first() {
                assert!(items.as_slice().iter().enumerate().all(|(i, x)| matches!(x, Value::Int(n, _) if *n == i as i64)), "the input changed");
            }
            steps
        })
        .expect("a thread")
    };
    let copies = 100_000 / 16;
    for change in ["fill(edit xs[5..7], 1);", "fill(edit xs[5..5], 1);", "swap(edit xs, 1, 99999);", "swap(edit xs[3..9], 1, 1);", "sort(edit xs[10..11]);", "fill(edit a[5..7], 1);", "swap(edit a, 1, 999);"] {
        assert!(steps(&format!("  {change}"), false) < 60, "{change}: {}", steps(&format!("  {change}"), false));
        assert!(steps(&format!("  {change}\n  push(edit xs, 1);\n  {change}"), false) < 120, "{change}");
    }
    for change in ["fill(edit xs[5..7], 1);", "fill(edit xs[5..5], 1);", "swap(edit xs, 1, 99999);", "swap(edit xs, 1, 1);"] {
        let once = steps(&format!("  {change}"), true);
        let again = steps(&format!("  {change}\n  {change}"), true);
        assert!((copies..copies + 100).contains(&once), "{change}: {once}");
        assert!(again - once < 60, "{change}: {once} and {again}");
    }
}

/// `[T]` in generic code: the type of the elements follows from a list, an array and a part.
#[test]
fn a_generic_function_with_a_run() {
    let out = runs(
        "run-generic",
        "fn put<T>(edit items: [T], i: Int, take x: T) -> T {\n  let old_one = copy(items[i]);\n  items[i] = take x;\n  return old_one;\n}\nfn turn_all<T>(edit items: [T]) {\n  for i in 0..len(items) / 2 {\n    swap(edit items, i, len(items) - 1 - i);\n  }\n}\nfn turn_two<T>(edit pairs: List<[T; 2]>, edit more: [T; 3]) {\n  for i in 0..len(pairs) {\n    turn_all(edit pairs[i]);\n  }\n  turn_all(edit more[1..3]);\n  turn_all(edit pairs);\n}\n",
        "  var xs = ints(5);\n  print(put(edit xs[2..4], 1, 9));\n  turn_all(edit xs);\n  show_ints(xs);\n  var ts = texts();\n  print(put(edit ts, 0, \"a\"));\n  turn_all(edit ts[0..2]);\n  print(join(ts[0..3]));\n  var rs = [[to_text(1), to_text(2)], [to_text(3), to_text(4)]];\n  turn_all(edit rs);\n  print(join(rs[0][0..2]));\n  var pairs = list [[1, 2], [3, 4]];\n  var more = [5, 6, 7];\n  turn_two(edit pairs, edit more);\n  show_ints(pairs[0][0..2]);\n  show_ints(more[0..3]);",
    );
    assert_eq!(out, "4\n5 9 3 2 1 \n7\n8,a,9,\n3,4,\n4 3 \n5 7 6 \n");
}

/// The contracts of a public function read a run as they read a list.
#[test]
fn contracts_with_a_run() {
    let functions = "pub fn halve(edit items: [Int]) -> Int\n  requires len(items) > 1\n  ensures items[0] <= 10\n{\n  for i in 0..len(items) {\n    items[i] = items[i] / 2;\n  }\n  return len(items);\n}\n";
    let code = |body: &str| format!("{TOOLS}{LISTS}{functions}{}", main_with(body));
    assert_eq!(assert_same("run-contract", &code("  var xs = list [4, 6, 8];\n  print(halve(edit xs[0..2]));\n  show_ints(xs);")).0, "2\n2 3 8 \n");
    let err = report("run-requires", &code("  var xs = ints(3);\n  print(halve(edit xs[2..3]));"));
    assert!(err.starts_with("error R012") && err.contains("  value     items = list [3]\n"), "{err}");
    let err = report("run-ensures", &code("  var a = [40, 50, 60];\n  print(halve(edit a[1..3]));"));
    assert!(err.starts_with("error R013") && err.contains("items"), "{err}");
    // The values of `old(..)` from before the body.
    let functions = "pub fn turn(edit items: [Text], n: Int)\n  ensures len(items) == old(len(items))\n  ensures items == old(copy(items))\n{\n  for i in 0..n {\n    swap(edit items, 0, len(items) - 1);\n  }\n}\npub fn drained(edit items: [Text]) -> Int\n  errors E\n  ensures items[0] != old(copy(items[0]))\n  ensures old(copy(items[0..1])) != items[0..1]\n{\n  items[0] = to_text(len(items) + 90);\n  if len(items) == 1 {\n    fail E.Stop { at: 1 };\n  }\n  return 0;\n}\n";
    let code = |body: &str| format!("{TOOLS}{VIEWS}{LISTS}{functions}{}", main_with(body));
    let body = "  var ws = words(3);\n  turn(edit ws, 2);\n  turn(edit ws[1..3], 4);\n  var ts = texts();\n  turn(edit ts, 0);\n  turn(edit ts[0..2], 2);\n  show_words(ws);\n  print(join(ts[0..3]));\n  print(drained(edit ts) catch {\n    E.Stop { at } => at,\n  });\n  print(drained(edit ws[1..2]) catch {\n    E.Stop { at } => at,\n  });\n  show_words(ws);";
    assert_eq!(assert_same("run-old", &code(body)).0, "1 2 3 \n7,8,9,\n0\n1\n1 91 3 \n");
    for (name, body) in [("run-old-list", "  print(0);\n  var ws = words(3);\n  turn(edit ws, 1);"), ("run-old-array", "  print(0);\n  var ts = texts();\n  turn(edit ts[1..3], 3);")] {
        let err = report(name, &code(body));
        assert!(err.starts_with("error R013") && err.contains(": items == old(copy(items))\n"), "{err}");
    }
}
