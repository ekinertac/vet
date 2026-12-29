// Tests for values that own memory: programs that move, copy, look at and free them
// must do the same in both engines, and native programs must free everything once.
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

/// Functions that most programs here use.
const TOOLS: &str = "\
error E {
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
  return take t;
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
        "fn swap_them(take a: Text, take b: Text) -> Text {\n  var x = take a;\n  var y = take b;\n  let z = take x;\n  x = take y;\n  y = take z;\n  print_two(x, y);\n  return take x;\n}\n\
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
        while n < 3 {\n    n = n + 1;\n    let inner = to_text(n * 1000);\n    if way == 1 {\n      return take inner;\n    }\n    \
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
        let other = to_text(way);\n  if way == 1 {\n    return take t;\n  }\n  if way == 2 {\n    return risky(way)?;\n  }\n  if way == 3 {\n    return risky(way)?;\n  }\n  \
        return take other;\n}\n\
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
         fn or_else(take other: Text, n: Int) -> Text {\n  let t = risky(n) catch {\n    E.Stop { at } => take other,\n  };\n  return take t;\n}\n\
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
struct User {
  name: Text,
  age: Int,
}
enum State {
  Empty,
  Sized { size: Int },
  Named { name: Text },
  Both { first: Text, size: Int, second: Text },
}
struct Load {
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
fn make_user(n: Int) -> User {
  return User { name: to_text(n), age: n };
}
fn make_state(n: Int) -> State {
  return match n {
    0 => State.Empty,
    1 => State.Sized { size: 11 },
    2 => State.Named { name: to_text(22) },
    _ => State.Both { first: to_text(n * 10), size: n, second: to_text(n * 100) },
  };
}
fn make_load(n: Int) -> Load {
  return Load { users: [make_user(n), make_user(n + 1)], sizes: [n, n + 1, n + 2], state: make_state(n) };
}
fn state_text(read s: State) -> Text {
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
        "fn older(take u: User) -> User {\n  return User { age: u.age + 1, name: copy(u.name) };\n}\nfn name_of(read u: User) -> Text {\n  return copy(u.name);\n}\nfn pass(take u: User) -> User {\n  return take u;\n}\n",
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
        fn again(n: Int) -> Text\n  errors Bad\n{\n  let t = failing(n) catch {\n    Bad.Named { name } => rethrow(take name)?,\n    _ => \"rest\",\n  };\n  return take t;\n}\n\
        fn rethrow(take name: Text) -> Text\n  errors Bad\n{\n  let problem = Bad.Named { name: take name };\n  fail take problem;\n}\n";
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
    let functions = "struct Pair {\n  a: Text,\n  n: [Int; 3],\n  b: Text,\n}\nenum Box {\n  Full { pair: Pair, t: Text },\n}\n\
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
    let functions = "fn all(take s: State) -> Text {\n  match take s {\n    State.Named { name } => {\n      return take name;\n    }\n    State.Both { first, second } => {\n      if len(first) > 2 {\n        return take first;\n      }\n      return longer(first, second);\n    }\n    State.Sized { size } => {\n      return to_text(size);\n    }\n    State.Empty => {\n    }\n  }\n  return \"end\";\n}\n\
        fn one_name(n: Int) -> Int {\n  var sum = 0;\n  match make_state(n) {\n    State.Both { second } => {\n      sum = eat(take second);\n    }\n    State.Named { name } => {\n      sum = len(name);\n    }\n    _ => {\n      sum = 50;\n    }\n  }\n  return sum;\n}\n\
        fn no_name(n: Int) -> Int {\n  match make_state(n) {\n    State.Both { size } => {\n      return size;\n    }\n    _ => {\n      return 60;\n    }\n  }\n}\n\
        fn as_value(take s: State) -> Text {\n  return match take s {\n    State.Both { first } => take first,\n    State.Named { name } => copy(name),\n    _ => \"none\",\n  };\n}\n\
        fn next(take s: State) -> State {\n  var now = take s;\n  match take now {\n    State.Named { name } => {\n      now = State.Both { first: take name, size: 1, second: to_text(9) };\n    }\n    State.Both { second } => {\n      now = State.Named { name: take second };\n    }\n    _ => {\n      now = State.Empty;\n    }\n  }\n  return take now;\n}\n\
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
        fn whole(take s: State) -> State {\n  match s {\n    State.Both { first } => {\n      if len(first) == 2 {\n        return take s;\n      }\n    }\n    _ => {\n    }\n  }\n  return State.Empty;\n}\n";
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
        "fn turn(take a: [Text; 3], n: Int) -> [Text; 3]\n  errors E\n{\n  var b = take a;\n  let first = copy(b[0]);\n  for i in 0..2 {\n    b[i] = copy(b[i + 1]);\n  }\n  b[2] = take first;\n  b[n] = risky(n + 1)?;\n  return take b;\n}\n",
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
        ensures match s { State.Both { second } => second == state_text(s), _ => s == copy(s) }\n{\n  return take u;\n}\n";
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
        ("report-control", "\"\u{0}\u{1b}[31m\u{7f}\u{80}\u{9b}\u{9f}\u{a0}é\"".to_string(), "t = \"\\u{0}\\u{1b}[31m\\u{7f}\\u{80}\\u{9b}\\u{9f}\u{a0}é\"".to_string()),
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
