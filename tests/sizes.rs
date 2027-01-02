// Tests for the size of values in a native program: a number with a limit has 1, 2, 4 or 8 bytes in
// a field, an element or an entry of a map, and no program can see that.
//
// Uses `tests/common`. `LimitDef::stored` in `src/limits.rs` chooses the size, `layout` in
// `src/types.rs` counts with it, and `stored_name` in `src/emit_c.rs` writes it.
// Related: `tests/limits.rs` has the checks and random programs, `tests/store_files.rs` the limits that
// change in a program of several files.
//
// - `ROWS` has each way to store a number and to read it back. Each row runs with the ends of each
//   range in `RANGES`, in the interpreter and in the four kinds of native programs, and the expected
//   output comes from the row and not from an engine.
// - A new place where C stores a number needs a row.

mod common;

use common::*;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;
use vet::emit_c::emit_c;
use vet::lexer::Source;
use vet::native::build_with;
use vet::typed::{Program, Ty};

/// Both sides of each size, with and without sign, and the bytes that a number needs.
const RANGES: [(i64, i64, u64); 23] = [
    (0, 255, 1),
    (0, 256, 2),
    (-128, 127, 1),
    (-129, 0, 2),
    (-1, 127, 1),
    (-1, 128, 2),
    (200, 255, 1),
    (-128, -100, 1),
    (0, 65535, 2),
    (0, 65536, 4),
    (-32768, 32767, 2),
    (-32769, 5, 4),
    (-1, 32768, 4),
    (0, 4294967295, 4),
    (0, 4294967296, 8),
    (-2147483648, 2147483647, 4),
    (-2147483649, 7, 8),
    (-1, 2147483648, 8),
    (4294967290, 4294967295, 4),
    (0, i64::MAX, 8),
    (-i64::MAX - 1, 3, 8),
    (-i64::MAX - 1, i64::MAX, 8),
    (70000, 70007, 4),
];

const WORLD: &str = "struct Wide {
  on: Bool,
  a: N,
  big: Int,
  b: N,
  c: N,
}

struct Two {
  a: N,
  on: Bool,
  b: N,
}

struct Key {
  on: Bool,
  a: N,
  kind: Kind,
  b: N,
}

struct Own {
  a: N,
  name: Text,
  b: N,
}

enum Kind {
  Low,
  High,
}

enum Event {
  One { on: Bool, a: N, big: Int },
  Other { a: N },
  Never,
}

error Bad {
  Wrong { on: Bool, a: N },
  Never,
}

fn number(n: Int) -> Int {
  return n;
}

fn same(n: N) -> N {
  return n;
}

fn store(edit x: N, n: Int) -> Int {
  let old = Int(x);
  x = n;
  return old;
}

fn through(edit x: N, n: Int) {
  store(edit x, n);
}

fn put<T>(edit x: T, take y: T) {
  x = take y;
}

fn turn(edit xs: [N]) {
  swap(edit xs, 0, len(xs) - 1);
}

fn first_of<T>(read xs: List<T>) -> T {
  return copy(xs[0]);
}

fn largest<T>(read a: T, read b: T) -> Bool where T: Order {
  return a > b;
}

fn equal<T>(read a: T, read b: T) -> Bool where T: Equal {
  return a == b;
}

fn wide(a: N, b: N) -> Wide {
  return Wide { on: true, a: a, big: 77, b: b, c: a };
}

fn agree(a: Bool, b: Bool) -> Bool {
  return a == b;
}

fn middle(w: Wide) -> N {
  return w.b;
}

fn two(t: Two) -> N {
  return t.b;
}

fn failing(n: Int, is_bad: Bool) -> N
  errors Bad
{
  if is_bad {
    fail Bad.Wrong { on: true, a: n };
  }
  return n;
}

fn passing(n: Int, is_bad: Bool) -> N
  errors Bad
{
  return failing(n, is_bad)?;
}

fn again(n: Int, other: Int) -> N
  errors Bad
{
  var x = failing(n, false)?;
  store(edit x, other);
  return x;
}

pub fn kept(edit x: N, n: Int) -> N
  requires x == x && n == n
  ensures result == old(x) && x == n
{
  let old = x;
  x = n;
  return old;
}
";

/// A body with the numbers `v` and `w`, and what it prints: `v`, `w`, or a word as it is. `A` and `B`
/// are the two numbers as literals.
const ROWS: [(&str, &str); 55] = [
    // Each way to make the first value of a small variable.
    ("let b = v == w; var x = match b { true => N(w), false => v }; print(store(edit x, w)); print(x); var y = failing(v, false) catch { _ => w }; print(store(edit y, w)); print(y); var z = failing(v, true) catch { Bad.Wrong { a, on } => a, _ => w }; print(store(edit z, w)); print(z);", "v w v w v w"),
    ("print(again(v, w) catch { _ => v });", "w"),
    ("for i in 0..2 { var x = wide(v, w).a; print(store(edit x, w)); print(x); var y = list<N> [v, w][1]; through(edit y, v); print(y); }", "v w v v w v"),
    ("let s = wide(v, w); print(s.a); print(s.b); print(s.c); print(s.big); print(middle(s));", "v w v 77 w"),
    ("var s = wide(v, v); s.b = w; print(s.a); print(s.b); print(s.c); print(s.on);", "v w v true"),
    ("let s = Two { a: v, on: false, b: w }; print(s.a); print(s.on); print(s.b); print(two(s));", "v false w w"),
    ("let a = wide(v, w); var b = wide(v, v); print(agree(a == b, v == w)); b.b = w; print(a == b);", "true true"),
    ("var a = [N(v); 3]; a[1] = w; print(a[0]); print(a[1]); print(a[2]);", "v w v"),
    ("let a = [N(v), w, v]; print(a[0]); print(a[1]); print(a[2]);", "v w v"),
    ("let a = [N(A), B, A, B, B]; print(a[0]); print(a[1]); print(a[2]); print(a[3]); print(a[4]);", "v w v w w"),
    ("let a = list<N> [A, B, A, B, B]; print(a[0]); print(a[1]); print(a[2]); print(a[3]); print(a[4]);", "v w v w w"),
    ("let a = list<N> [v, w, v]; print(a[0]); print(a[1]); print(a[2]);", "v w v"),
    ("let a = list [[N(A), B, A, B], [N(B), A, A, A]]; print(a[0][3]); print(a[1][0]); print(a[1][1]);", "w w v"),
    ("var a = list<N> [v; 9]; a[7] = w; print(a[6]); print(a[7]); print(a[8]);", "v w v"),
    ("var a = list<N> [A; 5]; a[0] = w; print(a[0]); print(a[4]);", "w v"),
    ("var a = list<N> []; for i in 0..70 { push(edit a, v); push(edit a, w); } print(a[0]); print(a[1]); print(a[138]); print(a[139]);", "v w v w"),
    ("var a = list<N> [v, v]; insert(edit a, 1, w); insert(edit a, 0, w); for x in a { print(x); }", "w v w v"),
    ("var a = list<N> [v, w, v, w]; print(remove(edit a, 1)); print(a[1]); print(a[2]); print(len(a));", "w v w 3"),
    ("var a = list<N> [v, w]; print(match pop(edit a) { Option.Some { value } => Int(value), Option.None => 5 }); print(a[0]);", "w v"),
    ("var a = list<N> [v, v, w]; swap(edit a, 0, 2); for x in a { print(x); }", "w v v"),
    ("let a = list<N> [v, v, w, v]; for x in a[1..3] { print(x); } print(first_of(a[2..4]));", "v w w"),
    ("let a = [N(v), v, w, v]; for x in a[1..3] { print(x); } for x in a { print(x); }", "v w v v w v"),
    ("var a = list<N> [v, w, w, w, w]; turn(edit a); turn(edit a[1..5]); for x in a { print(x); }", "w v w w w"),
    ("var a = [N(v), w, w]; turn(edit a); for x in a { print(x); }", "w w v"),
    ("let a = list<N> [v, w]; var b = copy(a); b[0] = w; print(a[0]); print(b[0]); print(b[1]); print(agree(a == b, v == w));", "v w w true"),
    ("let a = list<N> [v, w]; let b = list<N> [v, w]; print(a == b);", "true"),
    ("let a = list [wide(v, w), wide(w, v)]; print(a[0].b); print(a[1].a); print(a[1].b); print(a[1].big);", "w w v 77"),
    ("var m = map<N, Int> [v: 1]; insert(edit m, w, 2); print(m[w]); print(has(m, v)); for k in m { if k != w { print(k == v); } } print(len(m) == 2 || v == w);", "2 true ? true"),
    ("var m = map<Int, N> [1: v, 2: w]; print(m[1]); print(m[2]); m[1] = w; print(m[1]); print(m[2]);", "v w w w"),
    ("var m = map<N, N> [v: w]; print(m[v]); for k in m { print(k); }", "w v"),
    ("var m = map<Text, N> [\"a\": v, \"b\": w]; match remove(edit m, \"a\") { Option.Some { value } => { print(value); } Option.None => { } } print(m[\"b\"]); print(len(m));", "v w 1"),
    ("let m = map<Int, N> [1: v, 2: w]; print(match get(m, 2) { Option.Some { value } => Int(value), Option.None => 5 }); print(get(m, 1) == (Option.Some { value: v })); print(get(m, 3) == Option.None);", "w true true"),
    ("var m = map<Int, N> [1: v]; for i in 2..40 { insert(edit m, i, w); } for i in 2..35 { remove(edit m, i); } print(m[1]); print(m[39]); store(edit m[1], w); print(m[1]);", "v w w"),
    ("var m = map<Key, N> [Key { on: true, a: v, kind: Kind.High, b: w }: w]; insert(edit m, Key { on: false, a: v, kind: Kind.High, b: w }, v); print(m[Key { on: true, a: v, kind: Kind.High, b: w }]); print(m[Key { on: false, a: v, kind: Kind.High, b: w }]); print(has(m, Key { on: true, a: v, kind: Kind.Low, b: w })); print(len(m));", "w v false 2"),
    ("let m = map<N, N> [v: w]; let n = copy(m); print(m == n); print(n[v]);", "true w"),
    ("let o = Option<N>.Some { value: v }; print(o == (Option.Some { value: v })); print(o == Option.None); print(match o { Option.Some { value } => Int(value), Option.None => 5 });", "true false v"),
    ("let o = Option.Some { value: Option<N>.Some { value: v } }; match o { Option.Some { value } => { match value { Option.Some { value: x } => { print(x); } Option.None => { } } } Option.None => { } }", "v"),
    ("for e in list [Event.One { on: true, a: v, big: 9 }, Event.Other { a: w }, Event.Never] { match e { Event.One { on, a, big } => { print(on); print(a); print(big); } Event.Other { a } => { print(a); } Event.Never => { print(0); } } }", "true v 9 w 0"),
    ("let e = Event.One { on: true, a: v, big: 9 }; print(e == (Event.One { on: true, a: v, big: 9 })); print(agree(e == (Event.One { on: true, a: w, big: 9 }), v == w));", "true true"),
    ("print(failing(v, true) catch { Bad.Wrong { on, a } => a, Bad.Never => w }); print(failing(w, false) catch { _ => v }); print(passing(v, true) catch { Bad.Wrong { a, on } => a, _ => w });", "v w v"),
    ("var x = N(v); print(store(edit x, w)); print(x); through(edit x, v); print(x);", "v w v"),
    ("var x = N(v); var y = N(w); put(edit x, y); print(x); print(y); put(edit y, N(v)); print(y);", "w w v"),
    ("var s = wide(v, v); print(store(edit s.b, w)); print(s.a); print(s.b); print(s.c); print(s.big); through(edit s.a, w); print(s.a); print(s.b);", "v v w v 77 w w"),
    ("var a = [N(v), v, v]; print(store(edit a[1], w)); print(a[0]); print(a[1]); print(a[2]);", "v v w v"),
    ("var a = list<N> [v, v, v]; through(edit a[1], w); put(edit a[2], N(w)); print(a[0]); print(a[1]); print(a[2]);", "v w w"),
    ("var x = N(v); print(kept(edit x, w)); print(x); var s = wide(v, v); print(kept(edit s.b, w)); print(s.b); print(s.c);", "v w v w v"),
    ("print(first_of(list<N> [v, w])); print(equal(N(v), N(v))); print(agree(equal(N(v), N(w)), v == w)); print(agree(largest(N(v), N(w)), v > w)); print(agree(largest(N(w), N(v)), w > v));", "v true true true true"),
    ("let s = wide(v, w); print(match s.a { A => 1, B => 2, _ => 3 }); print(match s.b { A => 1, B => 2, _ => 3 });", "1 2"),
    ("let s = wide(v, w); print(s.a == v); print(agree(s.b < s.a, w < v)); print(s.a % 7 == v % 7); print(to_text(s.a)); print(to_float(s.a) == to_float(v));", "true true true v true"),
    ("let s = Own { a: v, name: \"x\", b: w }; let t = copy(s); print(t.a); print(t.name); print(t.b); print(s == t);", "v x w true"),
    ("var a = list [list<N> [v], list<N> [w, v]]; a[0] = list<N> [w, w, v]; print(a[0][2]); print(a[1][0]); print(a[1][1]);", "v w v"),
    ("var s = wide(v, w); var t = wide(w, v); put(edit s, t); print(s.a); print(s.b); print(same(s.b));", "w v v"),
    ("let b = v == w; let x = match b { true => N(v), false => w }; print(x); let y = list [match b { true => N(w), false => v }]; print(y[0]);", "w v"),
    ("var x = N(v); if w == w { x = w; } while x != w { x = w; } print(x); let y = x; x = v; print(y); print(x);", "w w v"),
    ("let a = [[N(v), w], [N(w), v]]; print(a[0][1]); print(a[1][1]); var b = a; b[1] = [w, w]; print(b[1][1]); print(agree(a == b, v == w));", "w v w true"),
];

fn literal(n: i64) -> String {
    if n == i64::MIN { "-9223372036854775807 - 1".to_string() } else { n.to_string() }
}

/// The program with all rows for a range, and its output.
fn rows(low: i64, high: i64) -> (String, String) {
    let mut numbers = vec![low, high, low + 1, (-1).clamp(low, high), 0.clamp(low, high)];
    numbers.sort_unstable();
    numbers.dedup();
    // A literal of an Int cannot be the smallest one.
    let pairs: Vec<(i64, i64)> = numbers.iter().flat_map(|v| numbers.iter().map(move |w| (*v, *w))).filter(|(v, w)| v != w || *v == low).collect();
    let mut code = format!("type N = Int where self >= {} && self <= {high};\n\n{WORLD}", literal(low));
    let (mut calls, mut out) = (String::new(), String::new());
    for (i, (body, prints)) in ROWS.iter().enumerate() {
        let has_literals = body.contains("A,") || body.contains("A;") || body.contains("A =>");
        if !has_literals {
            let _ = writeln!(code, "\nfn row{i}(v: Int, w: Int)\n  effects Console\n{{\n  {body}\n}}");
        }
        for (k, (v, w)) in pairs.iter().enumerate() {
            if has_literals {
                if *v == i64::MIN || *w == i64::MIN || v == w {
                    continue;
                }
                let word = |text: &str, name: &str, n: i64| {
                    let mut out = String::new();
                    for (i, c) in text.char_indices() {
                        let is_word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
                        let is_name = text[i..].starts_with(name) && !is_word(text[..i].chars().last()) && !is_word(text[i + 1..].chars().next());
                        if is_name { out += &n.to_string() } else { out.push(c) }
                    }
                    out
                };
                let _ = writeln!(code, "\nfn row{i}_{k}(v: Int, w: Int)\n  effects Console\n{{\n  {}\n}}", word(&word(body, "A", *v), "B", *w));
                let _ = writeln!(calls, "  row{i}_{k}(number({}), number({}));", literal(*v), literal(*w));
            } else {
                let _ = writeln!(calls, "  row{i}(number({}), number({}));", literal(*v), literal(*w));
            }
            for word in prints.split(' ') {
                match word {
                    "v" => _ = writeln!(out, "{v}"),
                    "w" => _ = writeln!(out, "{w}"),
                    // Only printed for two different numbers.
                    "?" if v != w => out += "true\n",
                    "?" => {}
                    word => _ = writeln!(out, "{word}"),
                }
            }
        }
    }
    (format!("{code}\n{}", main_with(&calls)), out)
}

#[test]
fn each_size_keeps_each_number() {
    for_all(&RANGES, |(low, high, bytes)| {
        let (code, want) = rows(*low, *high);
        let name = format!("rows-{low}-{high}");
        let p = program(&Source::new("t.vet", &code));
        assert_eq!(p.limits[0].stored().0, *bytes, "{low} {high}");
        let (out, err) = assert_same(&name, &code);
        let line = out.lines().zip(want.lines()).position(|(a, b)| a != b);
        assert!(out == want && err.is_empty(), "{low}..={high}, line {line:?}: {:?} and not {:?}\n{err}", line.map(|i| out.lines().nth(i)), line.map(|i| want.lines().nth(i)));
        let dir = folder(&format!("{name}-built"));
        std::fs::write(dir.join("t.vet"), &code).expect("writable");
        for args in [&["build", "t.vet", "-o", "t"][..], &["build", "--quick", "t.vet", "-o", "t"]] {
            assert_eq!(end(&vet(&dir, args)), (String::new(), String::new(), 0), "{args:?}");
            assert_eq!(end(&Command::new(dir.join("t")).output().expect("it starts")), (want.clone(), String::new(), 0), "{args:?}");
        }
    });
}

/// A `switch` of C on a small type refuses or warns about a case that this type cannot hold.
#[test]
fn a_case_can_be_outside_of_the_limit() {
    let code = format!("type N = Int where self >= 0 && self <= 255;\n\n{WORLD}\nfn named(s: Wide) -> Int {{\n  return match s.a {{\n    -1 => 1,\n    256 => 2,\n    300 => 3,\n    255 => 4,\n    _ => 5,\n  }};\n}}\n\n{}", main_with("  for n in list [0, 44, 255] {\n    print(named(wide(n, n)));\n  }"));
    assert_eq!(assert_same("outer-cases", &code), ("5\n5\n4\n".to_string(), String::new()));
}

/// C calculates with `uint32_t` without a sign: -1 would be larger than each of them, and 1 - 2 would
/// be a large number. The functions of the runtime take an `int64_t`, so that cannot happen today. This
/// test is for an emitter that writes an operator of C directly.
#[test]
fn stored_numbers_calculate_with_a_sign() {
    type Row = (&'static str, fn(i64, i64) -> String);
    const SUMS: [Row; 18] = [
        ("s.a > -1", |a, _| (a > -1).to_string()),
        ("-1 < s.a", |a, _| (-1 < a).to_string()),
        ("s.a == -1", |a, _| (a == -1).to_string()),
        ("s.a != -1", |a, _| (a != -1).to_string()),
        ("s.a >= -5 && s.b <= -1", |a, b| (a >= -5 && b <= -1).to_string()),
        ("s.a < s.b", |a, b| (a < b).to_string()),
        ("s.a == s.b", |a, b| (a == b).to_string()),
        ("s.a - s.b", |a, b| (a - b).to_string()),
        ("s.a + s.b", |a, b| (a + b).to_string()),
        ("s.a + 1", |a, _| (a + 1).to_string()),
        ("s.a - 1", |a, _| (a - 1).to_string()),
        ("-s.a", |a, _| (-a).to_string()),
        ("s.a * 2", |a, _| (a * 2).to_string()),
        ("s.a * -3 + s.b", |a, b| (a * -3 + b).to_string()),
        ("s.a / -2", |a, _| (a / -2).to_string()),
        ("s.a % -7", |a, _| (a % -7).to_string()),
        ("(s.a - s.b) / 2", |a, b| ((a - b) / 2).to_string()),
        ("xs[0] - s.b < xs[1] - s.a", |a, b| (a - b < b - a).to_string()),
    ];
    let small: Vec<_> = RANGES.iter().filter(|r| r.2 <= 4).collect();
    for_all(&small, |(low, high, _)| {
        let (mut calls, mut want) = (String::new(), String::new());
        for (a, b) in [(*low, *high), (*high, *low), (*low, *low), (*high, *high)] {
            let _ = writeln!(calls, "  all(wide(number({a}), number({b})), list<N> [number({a}), number({b})]);");
            for (_, sum) in SUMS {
                let _ = writeln!(want, "{}", sum(a, b));
            }
        }
        let prints: String = SUMS.iter().map(|(text, _)| format!("  print({text});\n")).collect();
        let code = format!("type N = Int where self >= {low} && self <= {high};\n\n{WORLD}\nfn all(s: Wide, read xs: List<N>)\n  effects Console\n{{\n{prints}}}\n\n{}", main_with(&calls));
        assert_eq!(assert_same(&format!("sums-{low}-{high}"), &code), (want, String::new()), "{low} {high}");
    });
}

/// The first number behind each end, and one that would be right after a cut to the size.
#[test]
fn a_number_outside_is_never_cut() {
    for_all(&RANGES, |(low, high, bytes)| {
        let cut = 1i64.checked_shl(8 * *bytes as u32);
        let outside = [low.checked_sub(1), high.checked_add(1), cut.and_then(|cut| low.checked_add(cut)), cut.and_then(|cut| high.checked_sub(cut))];
        for (i, n) in outside.into_iter().flatten().filter(|n| n < low || n > high).enumerate() {
            let limit = format!("self >= {} && self <= {high}", literal(*low));
            let code = format!("type N = Int where {limit};\n\n{WORLD}\n{}", main_with(&format!("  var all = list<N> [{0}];\n  print(0);\n  all[0] = number({1});\n  print(all[0]);", if *low == i64::MIN { 0 } else { *low }, literal(n))));
            let (out, err) = assert_same(&format!("outside-{low}-{high}-{i}"), &code);
            assert!(out == "0\n" && err.starts_with(&format!("error R019: {n} is outside the limit of `N`: {limit}\n")), "{out}{err}");
        }
    });
}

/// Reports show small numbers from fields, elements and keys, also with a sign.
#[test]
fn reports_show_small_numbers() {
    for (i, (low, high, _)) in RANGES.iter().enumerate().filter(|(i, _)| i % 3 == 0) {
        for (k, call) in ["broken(edit x, s, list<N> [LOW, HIGH])", "missing(map<N, N> [LOW: HIGH], s)", "outside(s, list<N> [])"].iter().enumerate() {
            let low_text = if *low == i64::MIN { "0".to_string() } else { low.to_string() };
            let code = format!("type N = Int where self >= {} && self <= {high};\n\n{WORLD}\npub fn broken(edit x: N, s: Two, read all: List<N>) -> Bool\n  ensures len(all) > 7 || x == s.a && s.b == s.a && s == old(s)\n{{\n  return true;\n}}\n\nfn missing(read m: Map<N, N>, s: Two) -> N {{\n  return m[s.b];\n}}\n\nfn outside(s: Two, read all: List<N>) -> N {{\n  return all[s.b];\n}}\n\n{}", literal(*low), main_with(&format!("  var x = N({low_text});\n  let s = Two {{ a: {low_text}, on: true, b: {high} }};\n  print({});", call.replace("LOW", &low_text).replace("HIGH", &high.to_string()))));
            let err = report(&format!("shown-{i}-{k}"), &code);
            let wanted = match k {
                0 => format!("Two {{ a: {low_text}, on: true, b: {high} }}"),
                1 => format!("the key {high} is not in the map"),
                _ => format!("  value     s.b = {high}\n"),
            };
            assert!(err.contains(&wanted), "{err}");
        }
    }
}

/// Runs `main.vet` in each way with one cache that stays, and compares what it prints.
fn prints(dir: &Path, want: &str) {
    let want = (want.to_string(), String::new(), 0);
    let run = |args: &[&str]| end(&vet_command(dir, args).env("VET_CACHE", dir.join("cache")).output().expect("vet runs"));
    assert_eq!(run(&["run", "main.vet"]), want);
    assert_eq!(run(&["run", "--release", "main.vet"]), want);
    for args in [&["build", "main.vet", "-o", "t"][..], &["build", "--quick", "main.vet", "-o", "t"]] {
        assert_eq!(run(args), (String::new(), String::new(), 0), "{args:?}");
        assert_eq!(end(&Command::new(dir.join("t")).output().expect("it starts")), want, "{args:?}");
    }
    assert_eq!(interpreted(dir,"main.vet", vec![]).expect("it ends"), want);
}

/// `Month` of two files has one name and two sizes. A quick build names the types of C by a hash, and
/// each list of one file must have its own.
#[test]
fn equal_names_can_have_other_sizes() {
    let dir = folder("equal-names");
    let file = |limit: &str, step: &str| format!("pub type Month = Int where {limit};\n\npub struct Day {{\n  month: Month,\n  on: Bool,\n}}\n\npub fn all(n: Int) -> List<Month> {{\n  return list<Month> [n, n {step}, n];\n}}\n\npub fn day(n: Int) -> Day {{\n  return Day {{ month: n, on: true }};\n}}\n\npub fn sum(read months: List<Month>) -> Int {{\n  var total = 0;\n  for m in months {{\n    total = total + m;\n  }}\n  return total;\n}}\n\npub fn next(edit m: Month) {{\n  m = m {step};\n}}\n");
    std::fs::write(dir.join("a.vet"), file("self >= 0 && self <= 255", "- 1")).expect("writable");
    std::fs::write(dir.join("b.vet"), file("self >= -70000 && self <= 70000", "- 60000")).expect("writable");
    std::fs::write(dir.join("main.vet"), "use a;\nuse b;\n\nfn last<T>(read xs: List<T>) -> T {\n  return copy(xs[1]);\n}\n\nfn main()\n  effects Console\n{\n  var xs = a.all(255);\n  var ys = b.all(-3);\n  push(edit xs, 7);\n  push(edit ys, 70000);\n  a.next(edit xs[0]);\n  b.next(edit ys[0]);\n  for x in xs {\n    print(x);\n  }\n  for y in ys {\n    print(y);\n  }\n  print(last(xs));\n  print(last(ys));\n  print(a.sum(xs));\n  print(b.sum(ys));\n  let one = list [a.day(200)];\n  let two = list [b.day(-69999), b.day(5)];\n  print(one[0].month);\n  print(two[0].month);\n  print(two[1].on);\n  var m = map<a.Month, b.Month> [200: -200];\n  insert(edit m, 3, 65536);\n  print(m[200] + m[3]);\n}\n").expect("writable");
    prints(&dir, "254\n254\n255\n7\n-60003\n-60003\n-3\n70000\n254\n-60003\n770\n-50009\n200\n-69999\ntrue\n65336\n");
}

/// C passes a struct of at most 16 bytes as it is, and a larger one by its address. Here the limit in
/// one file decides it for the code of the other one, which does not change.
#[test]
fn a_limit_in_another_file_changes_how_a_struct_is_passed() {
    let dir = folder("other-way");
    std::fs::write(dir.join("main.vet"), "use low;\n\nfn sum(s: low.Three) -> Int {\n  return s.a + s.b * 10 + s.c * 100;\n}\n\nfn turned(s: low.Three) -> low.Three {\n  return low.Three { a: s.c, b: s.a, c: s.b };\n}\n\nfn main()\n  effects Console\n{\n  let s = low.made(3);\n  print(sum(s));\n  print(sum(turned(s)));\n  print(low.first(turned(s)));\n}\n").expect("writable");
    for most in ["9", "300", "70000", "5000000000", "9", "5000000000", "300"] {
        std::fs::write(dir.join("low.vet"), format!("pub type N = Int where self >= 0 && self <= {most};\n\npub struct Three {{\n  a: N,\n  b: N,\n  c: N,\n}}\n\npub fn made(n: Int) -> Three {{\n  return Three {{ a: n, b: n + 1, c: n + 2 }};\n}}\n\npub fn first(s: Three) -> Int {{\n  return s.a;\n}}\n")).expect("writable");
        prints(&dir, "543\n435\n5\n");
    }
}

/// The name of a type in C, if it has a definition of its own.
fn c_name(p: &Program, ty: u32) -> Option<String> {
    Some(match p.types[ty as usize] {
        Ty::Array { .. } => format!("T{ty}"),
        Ty::List { .. } => format!("L{ty}"),
        Ty::Map { .. } => format!("M{ty}"),
        Ty::Struct(s) => format!("T{ty}_{}", p.structs[s as usize].plain_name()),
        Ty::Enum(e) | Ty::Error(e) => format!("T{ty}_{}", p.enums[e as usize].plain_name()),
        _ => return None,
    })
}

/// The size that the checker uses for the limit of 1 MiB and for the way to pass a value is the one
/// of C. Returns the sizes of the declared types, by name.
fn sizes(name: &str, code: &str) -> Vec<(String, u64)> {
    let src = Source::new("t.vet", code);
    let p = program(&src);
    let mut c = emit_c(&p, &src);
    let mut found = vec![];
    for ty in 0..p.types.len() as u32 {
        let (Some(c_name), size @ 1..) = (c_name(&p, ty), p.sizes[ty as usize]) else { continue };
        let _ = writeln!(c, "_Static_assert(sizeof({c_name}) == {size}, \"{}\");", p.type_name(ty));
        found.push((p.type_name(ty), size));
    }
    build_with(&c, &folder(name).join("t"), &flags()).unwrap_or_else(|e| panic!("{e}\n{code}"));
    found
}

/// Fields are sorted in memory, and everything that a program or a report shows has the order of the
/// source. The fields of `Mixed` are the worst order for C, and the sides of `==` and the literals
/// still run from left to right.
#[test]
fn sorted_fields_keep_their_order_for_everyone() {
    let code = format!("type Byte = Int where self >= 0 && self <= 255;\n\ntype Half = Int where self >= -20000 && self <= 20000;\n\nstruct Mixed {{\n  on: Bool,\n  big: Int,\n  small: Byte,\n  half: Half,\n  off: Bool,\n  part: Float,\n  last: Byte,\n}}\n\nenum Event {{\n  Key {{ on: Bool, big: Int, code: Half, last: Bool }},\n  Two {{ a: Byte, b: Half, c: Byte }},\n  Done,\n}}\n\nstruct Nested {{\n  on: Bool,\n  event: Event,\n  small: Byte,\n  name: Text,\n  last: Half,\n}}\n\nfn said(n: Int) -> Int\n  effects Console\n{{\n  print(n);\n  return n;\n}}\n\nfn mixed(n: Int) -> Mixed {{\n  return Mixed {{ on: true, big: n, small: 7, half: -300, off: false, part: 1.5, last: 9 }};\n}}\n\npub fn wrong(read all: Nested, read other: Nested, m: Mixed, key: Event) -> Bool\n  ensures all == other && m == old(m) && key == Event.Done\n{{\n  return true;\n}}\n\nstruct Order {{\n  a: Byte,\n  b: Int,\n  c: Half,\n}}\n\nfn inside(read all: Map<Order, Int>, key: Order) -> Int {{\n  return all[key];\n}}\n\n{}",
        main_with("  let o = Order { a: said(1), b: said(2), c: said(3) };\n  print(o == (Order { a: 1, b: 2, c: 3 }));\n  print(inside(map<Order, Int> [o: 4], o));\n  let n = Nested { on: true, event: Event.Key { on: true, big: 5, code: -6, last: false }, small: 200, name: \"x\", last: -20000 };\n  let copied = copy(n);\n  print(n == copied);\n  print(wrong(copied, n, mixed(8), Event.Two { a: 1, b: -2, c: 3 }));"));
    let (out, err) = assert_same("sorted", &code);
    assert_eq!(out, "1\n2\n3\ntrue\n4\ntrue\n");
    for shown in ["Nested { on: true, event: Event.Key { on: true, big: 5, code: -6, last: false }, small: 200, name: \"x\", last: -20000 }", "Mixed { on: true, big: 8, small: 7, half: -300, off: false, part: 1.5, last: 9 }", "Event.Two { a: 1, b: -2, c: 3 }"] {
        assert!(err.contains(shown), "{err}");
    }
    let found = sizes("sorted-sizes", &code);
    let size = |name: &str| found.iter().find(|(n, _)| n == name).unwrap_or_else(|| panic!("no {name}")).1;
    // In the order of the source: 40, 32, 80 and 24.
    assert_eq!((size("Mixed"), size("Event"), size("Nested"), size("Order")), (24, 24, 56, 16));
}

/// The number of a variant has one byte up to 256 variants and then four. One function can fail with
/// errors of both kinds, and a `catch` must read the right one.
#[test]
fn many_variants() {
    for count in [1, 2, 255, 256, 257, 300] {
        let last = count - 1;
        let variants = |own: &str| (0..count - 1).map(|i| format!("  V{i},\n")).collect::<String>() + own;
        let code = format!(
            "type N = Int where self >= 0 && self <= 9;\n\nenum Plain {{\n{}}}\n\nenum Held {{\n{}}}\n\nerror Large {{\n{}}}\n\nerror Small {{\n  Zero,\n  One {{ n: N }},\n}}\n\nstruct Both {{\n  on: Bool,\n  plain: Plain,\n  held: Held,\n}}\n\nfn risky(n: Int) -> Int\n  errors Small, Large\n{{\n  if n == 1 {{\n    fail Small.One {{ n: 7 }};\n  }}\n  if n == 2 {{\n    fail Large.V{last} {{ n: 8 }};\n  }}\n  if n == 3 {{\n    fail Small.Zero;\n  }}\n  return n;\n}}\n\nfn turned(n: Int) -> Int\n  errors Large, Small\n{{\n  return risky(n)?;\n}}\n\nfn number(p: Plain) -> Int {{\n  return match p {{\n    Plain.V{last} => {last},\n    _ => 1000,\n  }};\n}}\n\n{}",
            variants(&format!("  V{last},\n")),
            variants(&format!("  V{last} {{ n: N }},\n")),
            variants(&format!("  V{last} {{ n: N }},\n")),
            main_with(&format!("  for i in 0..4 {{\n    print(risky(i) catch {{\n      Large.V{last} {{ n }} => 100 + n,\n      Small.One {{ n }} => 200 + n,\n      Small.Zero => 300,\n      _ => 400,\n    }});\n    print(turned(i) catch {{\n      Small.One {{ n }} => 200 + n,\n      Small.Zero => 300,\n      Large.V{last} {{ n }} => 100 + n,\n      _ => 400,\n    }});\n  }}\n  let a = Both {{ on: true, plain: Plain.V{last}, held: Held.V{last} {{ n: 5 }} }};\n  let m = map<Plain, Int> [Plain.V{last}: 6];\n  print(a == a);\n  print(number(a.plain));\n  print(m[a.plain]);\n  print(match a.held {{\n    Held.V{last} {{ n }} => Int(n),\n    _ => 1000,\n  }});\n  print((Option.Some {{ value: a.plain }}) == Option.None);"))
        );
        // With one variant, a case for the others is an error.
        let code = if count == 1 { code.replace("      _ => 400,\n", "").replace("    _ => 1000,\n", "") } else { code };
        let (out, err) = assert_same(&format!("variants-{count}"), &code);
        assert_eq!((out.as_str(), err.as_str()), (format!("0\n0\n207\n207\n108\n108\n300\n300\ntrue\n{last}\n6\n5\nfalse\n").as_str(), ""));
        let found = sizes(&format!("variants-sizes-{count}"), &code);
        let size = |name: &str| found.iter().find(|(n, _)| n == name).unwrap_or_else(|| panic!("no {name}")).1;
        let want = if count > 256 { (4, 8, 8, 2, 16) } else { (1, 2, 2, 2, 4) };
        assert_eq!((size("Plain"), size("Held"), size("Large"), size("Small"), size("Both")), want, "{count}");
    }
}

#[test]
fn c_has_the_sizes_of_the_checker() {
    for (i, (low, high, bytes)) in RANGES.iter().enumerate() {
        let found = sizes(&format!("sizes-{i}"), &rows(*low, *high).0);
        let size = |name: &str| found.iter().find(|(n, _)| n == name).unwrap_or_else(|| panic!("no {name}")).1;
        assert_eq!((size("[N; 3]"), size("List<N>")), (3 * bytes, 24));
    }
}
