// Tests for `Map<K, V>`: its form, its messages, who owns its keys and values, and what programs
// with maps do in the interpreter and in native code.
//
// Uses `tests/common`. `tests/lists.rs` explains `VET_COUNT` and the sanitizers, which find a
// block that is lost, freed twice or used after its end:
//
//   VET_CFLAGS="-fsanitize=undefined,address -fno-sanitize-recover=all" cargo test --test maps
//
// - `mistake` and `right` look only at the checker. The statements stand on line 1 of `main`.
// - Texts that are keys or values are made with `to_text` or `copy` where memory matters, because
//   a literal owns none.
// - `random_maps` compares both engines and a plain model in this file. The Vet program `RANDOM` and
//   `Model::run` do the same operations with the same random numbers, so a new operation needs an
//   arm in both. `VET_MAP_SEEDS=2000 cargo test --release --test maps random_maps` runs longer.

mod common;

use common::*;
use vet::emit_c::emit_c;
use vet::format::format;
use vet::interp::{call_counted, Limits, Outcome, MAX_DEPTH};
use vet::lexer::Source;
use vet::native::build_with;
use vet::parser::parse;
use vet::report::Report;
use vet::stack::on_big_stack;
use vet::types::check_types;
use vet::value::{Chars, Items, Value, NOWHERE};

// ---------------------------------------------------------------- the checker

const HELPERS: &str = "
enum Color {
  Red,
  Blue,
}
enum Full {
  Empty,
  One { n: Int },
}
struct Point {
  x: Int,
  color: Color,
}
struct Weight {
  point: Point,
  kilos: Float,
}
fn eat_text(take t: Text) {
}
fn eat_map(take m: Map<Int, List<Int>>) {
}
fn change(edit m: Map<Int, List<Int>>) {
}
fn two(edit a: List<Int>, edit b: List<Int>) {
}
fn look(edit a: List<Int>, read m: Map<Int, List<Int>>) {
}
";

fn check(text: &str) -> Vec<Report> {
    let src = Source::new("t.vet", text);
    let found = match parse(&src) {
        Err(reports) => reports,
        Ok(ast) => check_types(&ast).err().unwrap_or_default(),
    };
    found.into_iter().map(|r| with_lines(r, &src)).collect()
}

fn in_main(body: &str) -> String {
    format!("pub fn main() effects Console {{ print(0); {body} }}{HELPERS}")
}

fn right(body: &str) {
    let r = check(&in_main(body));
    assert!(r.is_empty(), "expected no errors, got {r:#?}\n{body}");
}

/// The only report of a program: its code, message and fix.
fn only(text: &str, want: (&str, &str, &str)) {
    let r = check(text);
    assert_eq!(r.len(), 1, "expected one report, got {r:#?}\n{text}");
    assert_eq!((r[0].code, r[0].message.as_str(), r[0].fix.as_deref().unwrap_or("")), want, "\n{text}");
}

fn mistake(body: &str, code: &str, message: &str, fix: &str) {
    only(&in_main(body), (code, message, fix));
}

const KEYS: &str = "a key is an `Int`, a `Bool`, a `Text`, an enum without fields, or a struct of these";

#[test]
fn a_map_has_one_form() {
    for (written, want) in [
        ("map[\"a\":1,\"b\":2,]", "map [\"a\": 1, \"b\": 2]"),
        ("map<Text,List<Int>>[]", "map<Text, List<Int>> []"),
        ("map<Int,Int>[1:2]", "map<Int, Int> [1: 2]"),
        ("map [Point{x:1,color:Color.Red}:list[1]]", "map [Point { x: 1, color: Color.Red }: list [1]]"),
    ] {
        let text = |value: &str| format!("fn f() {{\n  let m = {value};\n}}\n");
        let once = format(&parse(&Source::new("t.vet", &text(written))).expect("it parses"));
        assert_eq!(once, text(want));
        assert_eq!(format(&parse(&Source::new("t.vet", &once)).expect("it parses")), once);
    }
    // A literal that is too long for one line has one entry on each line.
    let entry = |n: usize| format!("\"a long key with number {n}\": {n}");
    let long = format!("fn f() {{\n  let m = map [{}];\n}}\n", (0..6).map(entry).collect::<Vec<_>>().join(", "));
    let out = format(&parse(&Source::new("t.vet", &long)).expect("it parses"));
    assert_eq!(out, format!("fn f() {{\n  let m = map [\n{}  ];\n}}\n", (0..6).map(|n| format!("    {},\n", entry(n))).collect::<String>()));
    assert_eq!(format(&parse(&Source::new("t.vet", &out)).expect("it parses")), out);
}

#[test]
fn allowed_types() {
    right("let m = map [1: 2]; print(len(m));");
    right("let m = map [true: 2.5]; print(len(m));");
    right("let m = map [Color.Red: map [\"a\": list [1]]]; print(m[Color.Red][\"a\"][0]);");
    right("let m = map [Point { x: 1, color: Color.Red }: [1, 2]]; print(m[Point { x: 1, color: Color.Red }][1]);");
    right("let m = map<Text, Option<Int>> []; print(len(m));");
    right("let m = map [1: Weight { point: Point { x: 1, color: Color.Red }, kilos: 1.5 }]; print(m[1].kilos);");
    for (ty, message) in [
        ("Float", "`Float` cannot be the key of a map"),
        ("[Int; 2]", "`[Int; 2]` cannot be the key of a map"),
        ("List<Int>", "`List<Int>` cannot be the key of a map"),
        ("Map<Int, Int>", "`Map<Int, Int>` cannot be the key of a map"),
        ("Full", "`Full` cannot be the key of a map, because a variant of it has fields"),
        ("Weight", "`Weight` cannot be the key of a map, because its field `kilos` is of type `Float`"),
    ] {
        mistake(&format!("let m = map<{ty}, Int> []; print(len(m));"), "C003", message, KEYS);
        only(&format!("fn f(read m: Map<{ty}, Int>) {{ }}{HELPERS}"), ("C003", message, KEYS));
    }
    only("fn f<K>(read m: Map<K, Int>) { }", ("C003", "`K` cannot be the key of a map, because `K` can be any type", "write a type for the key, such as `Text`. The value of a map can be any type"));
    assert!(check("fn f<V>(read m: Map<Text, V>) -> Int { return len(m); }").is_empty());
}

#[test]
fn literals_with_mistakes() {
    mistake("let m = map [];", "C019", "the types of this map are not known", "write `map<Text, Int> []` with the right types");
    for (entries, key) in [("\"a\": 1, \"b\": 2, \"a\": 3", "\"a\""), ("1: 1, 1: 2", "1"), ("true: 1, true: 2", "true"), ("Color.Red: 1, Color.Red: 2", "Color.Red")] {
        mistake(&format!("let m = map [{entries}];"), "C010", &format!("the key `{key}` appears twice in this map"), "remove one of the two entries");
    }
    // Only the program knows whether these are equal.
    right("let a = 1; let b = 1; let m = map [a: 1, b: 2]; print(len(m));");
    mistake("let m = map [\"a\", 1];", "C001", "expected `:` and a value after the key of a map, found `,`", "write `map [\"a\": ..]` with the value of the key, or `list [..]` for values without keys");
    mistake("let m = map [\"a\" = 1];", "C001", "expected `:` and a value after the key of a map, found `=`", "write `\"a\": ..`");
    mistake("let m = map [1: 2, \"a\": 3];", "C003", "expected `Int`, found `Text`", "");
}

/// What agents write by habit (M13).
#[test]
fn forms_of_other_languages() {
    const BRACES: &str = "the entries of a map stand between `[` and `]`";
    const EMPTY: &str = "write `map<Text, Int> []` with the right types for an empty map";
    const CALL: &str = "only a function name can be called";
    const GO: &str = "the types of a map stand between `<` and `>`";
    for (body, code, message, fix) in [
        ("let m = {\"a\": 1};", "C001", BRACES, "write `map [\"a\": 1]`"),
        ("let m = {};", "C001", BRACES, EMPTY),
        ("let m = map {1: 2};", "C001", BRACES, "write `map [1: 2]`"),
        ("let m = map<Int, Int> {};", "C001", BRACES, "write `map<Int, Int> []`"),
        ("let m = map<Int, Int>();", "C001", "expected `[`, found `(`", "write `map<Int, Int> []` for an empty map"),
        ("let m = map();", "C001", "expected `[` or `<` after `map`, found `(`", EMPTY),
        ("let m = Map<Int, Int>::new();", "C001", "Vet has no `::`", "write `map<Int, Int> []`"),
        ("let m = HashMap::new();", "C001", "Vet has no `::`", EMPTY),
        ("let map = 1;", "C001", "expected a name, found `map`", "`map` makes a map; choose another name"),
        ("var m = map [1: 2]; m.insert(1, 2);", "C001", CALL, "write `insert(edit m, 1, 2)`"),
        ("var m = map [1: 2]; m.remove(1);", "C001", CALL, "write `remove(edit m, 1)`"),
        ("var m = map [1: 2]; m.delete(1);", "C001", CALL, "write `remove(edit m, 1)`"),
        ("let m = map [1: 2]; print(m.contains_key(1));", "C001", CALL, "write `has(m, 1)`"),
        ("let m = map [\"a\": 2]; print(m.get(\"a\"));", "C001", CALL, "write `get(m, \"a\")`"),
        ("let m = map [1: 2]; print(m.get(1, 0));", "C001", CALL, "write `match get(m, 1) { Option.Some { value } => value, Option.None => 0 }`"),
        ("let m = map [1: 2]; for k in m.keys() { print(k); }", "C001", CALL, "write `for key in m`: a loop over a map gives its keys"),
        ("let m = map [1: 2]; for v in m.values() { print(v); }", "C001", CALL, "write `for key in m`, and use `m[key]` for the value"),
        ("let m = map [1: 2]; for (k, v) in m.items() { print(k); }", "C001", "a `for` has one name", "write `for k in m`, and use `m[k]` for `v`"),
        ("let m = map [1: 2]; for k, v in m { print(k); }", "C001", "a `for` has one name", "a loop has one name: write `for item in m`, and read the parts from `item`. For a map, write `for k in m`, and use `m[k]` for `v`"),
        ("let m = map [1: 2]; if 1 in m { print(1); }", "C001", "`in` stands only in a `for`", "write `has(m, 1)` for the keys of a map. In a list, look for the value with a loop"),
        ("let m = map [1: 2]; if 1 not in m { print(1); }", "C001", "`in` stands only in a `for`", "write `!has(m, 1)` for the keys of a map. In a list, look for the value with a loop"),
        ("var m = map [1: 2]; push(edit m, 1);", "C003", "`push` takes a list or a text first, not `Map<Int, Int>`", "write `insert(edit m, key, value)`"),
        ("var m = map [1: 2]; append(edit m, 1);", "C003", "`append` takes two texts, not `Map<Int, Int>`", "write `insert(edit m, key, value)`"),
        ("var m = map [1: 2]; let x = pop(edit m);", "C003", "`pop` takes a list, not `Map<Int, Int>`", "write `remove(edit m, key)`"),
        ("let m = map [1: 2]; print(m.len);", "C003", "`Map<Int, Int>` has no fields", "write `len(m)`"),
        ("let m = map [1: 2]; print(m < m);", "C003", "`<` works on `Int`, `Float` and `Text`, not on `Map<Int, Int>`", ""),
        ("var m = map [1: 2]; push(edit m, 3, 4);", "C003", "`push` takes 2 arguments, found 3", "write `insert(edit m, 3, 4)`"),
        ("var m = map [1: 2]; let x = pop(edit m, 1);", "C003", "`pop` takes 1 argument, found 2", "write `remove(edit m, 1)`"),
        ("let m = map [1: \"a\"]; let x = take get(m, 1);", "C021", "`take` works on a variable or on a field of one, not on a value in a map", "write `copy(get(m, 1))` for an owned value, because `get` only looks at it, or remove `take` for a plain one"),
        ("let m = make(map[Text]Int);", "C001", GO, "write `map<Text, Int> []` for an empty map"),
        ("let m = make(map[string]int);", "C001", GO, "write `map<Text, Int> []` for an empty map"),
        ("let m = map[string]bool{};", "C001", BRACES, "write `map<Text, Bool> []`"),
        ("let m = map[Text]Int{\"a\": 1};", "C001", BRACES, "write `map<Text, Int> [\"a\": 1]`"),
        ("let m = map [Text];", "C001", "expected `:` and a value after the key of a map, found `]`", "write `map [Text: ..]` with the value of the key, or `list [..]` for values without keys"),
        ("let m = map [1: 2]; print(m.contains(1));", "C001", CALL, "write `has(m, 1)` for the keys of a map. In a list or a text, look for the value with a loop"),
        ("let m = map [1: 2]; print(contains(m, 1));", "C002", "unknown function `contains`", "write `has(m, 1)` for the keys of a map. In a list or a text, look for the value with a loop"),
        ("let m = map [1: 2]; for k in keys(m) { print(k); }", "C002", "unknown function `keys`", "write `for key in m`: a loop over a map gives its keys"),
        ("let m = map [1: 2]; for v in values(m) { print(v); }", "C002", "unknown function `values`", "write `for key in m`, and use `m[key]` for the value"),
        ("var m = map [1: 2]; *m.entry(1).or_insert(0) += 1;", "C001", CALL, "write `if !has(m, 1) { insert(edit m, 1, 0); }`, and then change `m[1]`"),
        ("var m = map [1: 2]; let k = 1; m.entry(k).or_default();", "C001", CALL, "write `if !has(m, k) { insert(edit m, k, ..); }`, and then change `m[k]`. An owned key needs `copy(k)` in `insert`"),
        ("var m = map [1: 2]; delete m[1];", "C001", "Vet has no `delete`", "write `remove(edit m, 1)`"),
        ("var m = map [1: 2]; del m[1];", "C001", "Vet has no `del`", "write `remove(edit m, 1)`"),
        ("var m = map [1: 2]; delete(m, 1);", "C002", "unknown function `delete`", "write `remove(edit m, 1)`"),
        ("var m = map [1: 2]; del(edit m, 1);", "C002", "unknown function `del`", "write `remove(edit m, 1)`"),
        ("let xs = list [1]; print(has(xs, 1));", "C003", "`has` takes a map first, not `List<Int>`", "compare each element in a loop"),
        ("let m = map [1: 2]; let x = get(m, 1, 0);", "C003", "`get` takes 2 arguments, found 3", "write `match get(m, 1) { Option.Some { value } => value, Option.None => 0 }`"),
        ("var m = map [1: 2]; insert(edit m, 1);", "C003", "`insert` takes 3 arguments, found 2", "write `insert(edit items, i, value)`, or `insert(edit counts, key, value)` for a map"),
    ] {
        mistake(body, code, message, fix);
    }
    for (ty, fix) in [("HashMap<Text, Int>", "write `Map<Text, Int>`"), ("Dict<Text, Int>", "write `Map<Text, Int>`"), ("dict", "write `Map<Text, Int>` with the right types")] {
        let name = ty.split('<').next().unwrap_or(ty);
        only(&format!("fn f(read m: {ty}) {{ }}"), ("C002", &format!("unknown type `{name}`"), fix));
    }
    only("fn f(read m: map<Text, Int>) { }", ("C001", "expected a type, found `map`", "write the type as `Map<Key, Value>`"));
}

// ---------------------------------------------------------------- who owns what

#[test]
fn keys_and_values_are_given_away() {
    for (position, rest) in [("var m = map<Text, Int> []; insert(edit m, #, 1);", ""), ("let m = map [#: 1];", "print(len(m));"), ("var m = map<Int, Text> []; insert(edit m, 1, #);", ""), ("let m = map [1: #];", "print(len(m));"), ("var m = map [1: \"a\"]; m[1] = #;", "")] {
        let body = |word: &str| format!("let k = to_text(1); {} {rest}", position.replace('#', word));
        mistake(&body("k"), "C016", "`k` is owned, so it is not copied here", "write `take k` to give it away, or `copy(k)`");
        right(&body("take k"));
        right(&body("copy(k)"));
        right(&body("to_text(2)"));
    }
    mistake("let k = to_text(1); var m = map<Text, Int> []; insert(edit m, take k, 1); print(k);", "C017", "`k` was taken on line 1", "write `copy(k)` on line 1");
}

/// M3: everything but `insert` and a literal looks at the key.
#[test]
fn a_key_is_only_looked_at() {
    for (form, what) in [("print(has(m, #));", "`has`"), ("print(m[#]);", "`[..]`"), ("print(get(m, #) == (Option.Some { value: 1 }));", "`get`"), ("let x = remove(edit m, #);", "`remove`"), ("m[#] = 5;", "`[..]`")] {
        let body = |key: &str| format!("let t = to_text(123); var m = map [to_text(1): 1]; {}", form.replace('#', key));
        right(&body("t"));
        right(&body("t[0..1]"));
        right(&body("\"a\""));
        mistake(&body("take t"), "C021", &format!("{what} only looks at `t`, so `take` would throw it away"), "remove `take`");
    }
}

#[test]
fn a_value_stays_in_its_map() {
    let body = |rest: &str| format!("var m = map [1: list [1]]; {rest}");
    mistake(&body("let v = m[1];"), "C016", "`m[1]` is owned, so it is not copied here", "write `copy(m[1])`");
    mistake(&body("let v = take m[1];"), "C021", "`take` cannot take an element or a part out of its place", "write `copy(m[1])`, or `remove(edit m, 1)` if `m` is a list or a map");
    mistake(&body("let v = get(m, 1);"), "C016", "`get(m, 1)` is owned, so it is not copied here", "write `copy(get(m, 1))`");
    right(&body("let v = copy(get(m, 1));"));
    right(&body("print(get(m, 1) == (Option.Some { value: list [1] }));"));
    right(&body("match remove(edit m, 1) { Option.Some { value } => { m[2] = take value; }, Option.None => { } }"));
    mistake(&body("match get(m, 1) { Option.Some { value } => { m[2] = copy(value); }, Option.None => { } }"), "C018", "`m[2]` cannot change while the `match` on line 1 reads `get(m, 1)`", "write `match copy(get(m, 1))`");
    for change in ["insert(edit m, 2, list [3]);", "let x = remove(edit m, 1);", "change(edit m);"] {
        mistake(&body(&format!("match get(m, 1) {{ Option.Some {{ value }} => {{ {change} print(len(value)); }}, Option.None => {{ }} }}")), "C018", "`m` cannot change while the `match` on line 1 reads `get(m, 1)`", "write `match copy(get(m, 1))`");
    }
    // A plain value is a copy, so the map is free again.
    right("var m = map [1: 2]; match get(m, 1) { Option.Some { value } => { insert(edit m, 5, value); }, Option.None => { } }");
}

/// M6: the keys stay, and the values can change.
#[test]
fn a_loop_keeps_the_keys() {
    let body = |change: &str| format!("var m = map [1: list [1]]; for k in m {{ {change} }}");
    for change in ["m[k] = list [k];", "push(edit m[k], k);", "m[k][0] = 2;", "for j in m { m[k][0] = j; }", "print(len(m));", "if has(m, 2) { break; }"] {
        right(&body(change));
    }
    for change in ["insert(edit m, 5, list [k]);", "let x = remove(edit m, k);", "change(edit m);", "m = map [1: list [1]];"] {
        mistake(&body(change), "C018", "`m` cannot change while the `for` on line 1 reads it", "loop over `copy(m)`");
    }
    mistake(&body("eat_map(take m);"), "C018", "`m` cannot change while the `for` on line 1 reads it", "write `eat_map(copy(m))`");
    mistake("var m = map [1: list [1]]; for x in m[1] { insert(edit m, 2, list [x]); }", "C018", "`m` cannot change while the `for` on line 1 reads `m[1]`", "loop over `copy(m[1])`");
    mistake("var m = map [1: list [1]]; for x in m[1] { push(edit m[1], x); }", "C018", "`m[1]` cannot change while the `for` on line 1 reads it", "loop over `0..len(m[1])` and use the index");

    let keys = |body: &str| format!("let m = map [\"a\": 1]; for k in m {{ {body} }}");
    mistake(&keys("eat_text(k);"), "C016", "`k` is owned, so it is not copied here", "write `copy(k)`");
    mistake(&keys("eat_text(take k);"), "C021", "`k` looks into another value, so it cannot be given away", "write `copy(k)`");
    right(&keys("eat_text(copy(k));"));
}

/// M5: two values of one map count as the same one.
#[test]
fn edits_of_one_map_overlap() {
    let body = |rest: &str| format!("var m = map [1: list [1], 2: list [2]]; {rest}");
    mistake(&body("two(edit m[1], edit m[2]);"), "C018", "`edit m[2]` and `edit m[1]` overlap in this call", "pass `edit m` and both keys");
    mistake(&body("look(edit m[1], m);"), "C018", "`edit m[1]` and `m` overlap in this call", "store `copy(m)` in a `let` first");
    right(&body("push(edit m[1], len(m[1]));"));
    right(&body("insert(edit m, 3, copy(m[1]));"));
    mistake("let m = map [1: 2]; m[1] = 3;", "C009", "`m` is declared with `let`, so it cannot change", "write `var m` on line 1");
    mistake("var m = map [1: 2]; insert(m, 1, 2);", "C021", "`insert` changes `m`", "write `edit m`");
}

// ---------------------------------------------------------------- `vet check`

/// The output of `vet check` for a program.
fn checked(name: &str, code: &str) -> String {
    let dir = folder(name);
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    end(&vet(&dir, &["check", "t.vet"])).0
}

/// R018 names the key, where it was made, and the form that cannot fail (M1).
#[test]
fn check_finds_a_missing_key() {
    for (i, (body, lines)) in [
        ("return m[n];", "  fix       check `has(m, n)` before this access, or use `get(m, n)`, which gives an `Option`\n"),
        ("m[n] = 5; return 1;", "  fix       write `insert(edit m, n, 5);`, which also adds a key\n"),
        ("wait(edit m[n]); return 1;", "  fix       first add the key: write `if !has(m, n) { insert(edit m, n, 0); }` before this statement, with the right first value\n"),
    ]
    .iter()
    .enumerate()
    {
        let out = checked(&format!("missing-{i}"), &format!("fn wait(edit n: Int) {{\n}}\n\nfn f(n: Int) -> Int {{\n  var m = map [1: 2, 3: 4];\n  {body}\n}}\n"));
        let start = "error R018: the key 0 is not in the map\n  at        t.f, line 6: m[n]\n  value     n = 0\n  value     len(m) = 2\n  created   t.f, generated input\n  blame     f\n";
        assert!(out.contains(&format!("{start}{lines}")), "{out}");
    }
    // The key is a literal, so the line that made the map explains more.
    let out = checked("missing-literal", "fn f() -> Int\n  example f() == 1\n{\n  let m = map [\"a\": 1];\n  return m[\"b\"];\n}\n");
    assert!(out.contains("the key \"b\" is not in the map") && out.contains("  created   t.f, line 4: m = map [\"a\": 1]\n"), "{out}");
    let out = checked("missing-twice", "fn f() -> Int\n  example f() == 1\n{\n  var ks = list [7];\n  return map [1: 1][remove(edit ks, 0)];\n}\n");
    assert!(out.contains("  fix       write `get(map [1: 1], remove(edit ks, 0))` and use `match`, which has a case for a missing key\n"), "{out}");
}

/// The text between the first "`" behind `start` and the next one.
fn quoted<'a>(fix: &'a str, start: &str) -> Option<&'a str> {
    fix.split_once(&format!("{start} `"))?.1.split('`').next()
}

/// Follows the fix of each R018, as a reader does: the program must then have no compile error and
/// not the same bug. `#` stands around the statement with the bug. `..` of a fix becomes `first`.
#[test]
fn fixes_of_a_missing_key_work() {
    let shared = "struct Point {\n  x: Int,\n  names: List<Text>,\n}\n\nfn wait(edit n: Int) {\n  n = n + 1;\n}\n\n";
    let ints = "var m = map [1: 2, 3: 4];";
    for (i, (params, before, statement, behind, first, want)) in [
        // Counting without `has`, as in other languages.
        ("words", "var m = map<Text, Int> []; for word in words {", "m[word] = m[word] + 1;", "} return m[\"a\"];", "", 2),
        ("words", "var m = map<Text, List<Text>> []; for word in words {", "push(edit m[word], copy(word));", "} return len(m[\"a\"]);", "", 2),
        ("words", "var m = map<Text, Text> []; for word in words {", "append(edit m[word], word);", "} return len(m[\"a\"]);", "", 2),
        ("words", "var m = map<Text, Text> []; for word in words {", "m[word] = copy(word);", "} return len(m);", "", 1),
        ("words", "var m = map<Text, Int> []; for word in words {", "m[word[0..1]] = m[word[0..1]] + 1;", "} return m[\"a\"];", "", 2),
        ("words", "var m = map<Text, Int> [];", "m[words[0]] = 5;", "return m[words[1]];", "", 5),
        ("words", "var m = map<Text, Float> []; for word in words {", "m[word] = m[word] + 1.0;", "} return to_int(m[\"a\"]);", "", 2),
        ("words", "var m = map<Text, Point> []; for word in words {", "m[word].x = m[word].x + 1;", "} return m[\"a\"].x;", "Point { x: 0, names: list [] }", 2),
        ("words", "var m = map<Text, Map<Int, Int>> []; for word in words {", "insert(edit m[word], len(m[word]), 1);", "} return len(m[\"a\"]);", "", 2),
        ("words", "var m = map [1: map<Text, Int> []]; for word in words {", "m[1][word] = m[1][word] + 1;", "} return m[1][\"a\"];", "", 2),
        ("n: Int", ints, "m[n] = 5;", "return m[n];", "", 5),
        ("n: Int", ints, "m[n] = m[n] * 2 + 1;", "return m[n];", "", 1),
        ("n: Int", ints, "m[n + 1] = m[n] + 1;", "return m[n + 1];", "", 5),
        ("n: Int", ints, "wait(edit m[n]);", "return m[n];", "", 1),
        ("n: Int", ints, "print_nothing(m[n]);", "return 7;", "", 7),
        // A loop over the map cannot add a key (C018).
        ("n: Int", "var m = map [1: 2, 3: 4]; for k in m {", "m[k + n] = 2;", "} return len(m);", "", 4),
        ("n: Int", "var m = map [1: 2, 3: 4]; for k in m {", "m[k + n] = m[k + n] + 2;", "} return len(m);", "", 4),
        ("n: Int", "var m = map [1: map [1: 2]]; for k in m[1] {", "m[1][k + n] = 2;", "} return len(m[1]);", "", 2),
        ("n: Int", "var m = map [1: map [1: 2]]; for k in m {", "m[k][n] = 2;", "} return len(m[1]);", "", 2),
        ("n: Int", "let keys = map [7: 1]; var m = map [1: 2]; for k in keys {", "m[k] = n;", "} return len(m);", "", 2),
    ]
    .iter()
    .enumerate()
    {
        let (param, arg) = if *params == "words" { ("read words: List<Text>", "list [\"a\", \"a\"]") } else { (*params, "5") };
        // With 5, `m[n]` in the value is missing too, so this case has the key.
        let arg = if *statement == "m[n + 1] = m[n] + 1;" { "3" } else { arg };
        let program = |body: &str| format!("{shared}fn print_nothing(n: Int) {{\n}}\n\nfn f({param}) -> Int\n  example f({arg}) == {want}\n{{\n  {body}\n}}\n");
        let out = checked(&format!("fix-{i}"), &program(&format!("{before}\n  {statement}\n  {behind}")));
        let place_of = |report: &str| report.lines().find(|l| l.starts_with("  at ")).and_then(|l| l.split_once(": ")).map(|(_, place)| place.to_string());
        let found = out.split("error R018").nth(1).unwrap_or_else(|| panic!("{statement}\n{out}")).to_string();
        assert!(place_of(&found).is_some() && found.contains(", in the example f("), "{statement}\n{out}");
        let fix = found.lines().find_map(|l| l.strip_prefix("  fix       ")).unwrap_or_else(|| panic!("no fix for {statement}"));
        let before = match quoted(fix, "loop over") {
            Some(copy) => {
                let items = copy.strip_prefix("copy(").and_then(|c| c.strip_suffix(')')).expect("a copy");
                assert!(before.contains(&format!(" in {items} {{")), "{fix}");
                before.replace(&format!(" in {items} {{"), &format!(" in {copy} {{"))
            }
            None => before.to_string(),
        };
        let fixed = match (quoted(fix, "write"), quoted(fix, "check")) {
            (Some(guard), _) if guard.starts_with("if ") => format!("{}\n  {statement}", guard.replace(", ..)", &format!(", {first})"))),
            (Some(insert), _) => insert.to_string(),
            (None, Some(check)) => format!("if {check} {{ {statement} }}"),
            _ => panic!("a fix that this test cannot follow: {fix}"),
        };
        let out = checked(&format!("fixed-{i}"), &program(&format!("{before}\n  {fixed}\n  {behind}")));
        // Generated inputs can find another bug, such as the key "a" for an empty list.
        let is_same = out.split("error R018").skip(1).any(|r| place_of(r) == place_of(&found));
        assert!(!is_same && !out.contains("error C") && !out.contains(", in the example f("), "{statement}\n{fix}\n{fixed}\n{out}");
    }
    // To write this key three times would take three elements.
    let out = checked("fix-changes", "fn f() -> Int\n  example f() == 1\n{\n  var ks = list [7, 8];\n  var m = map [1: 1];\n  m[remove(edit ks, 0)] = m[remove(edit ks, 0)] + 1;\n  return m[1];\n}\n");
    assert!(out.contains("  fix       store the key in a `let` first. Then add it with `insert(edit m, ..)` if `has` does not find it\n"), "{out}");
}

#[test]
fn a_report_cuts_a_long_map() {
    let entries = |from: i64| (from..from + 10).map(|n| format!("{n}: \"v{n}\"")).collect::<Vec<_>>().join(", ");
    let out = checked("long", &format!("fn f() -> Map<Int, Text>\n  example f() == map [{}]\n{{\n  return map [{}];\n}}\n", entries(1), entries(0)));
    assert!(out.contains("  value     f() = map [0: \"v0\", 1: \"v1\", 2: \"v2\", 3: \"v3\", 4: \"v4\", 5: \"v5\", 6: \"v6\", 7: \"v7\", ... 2 more]\n"), "{out}");
}

// ---------------------------------------------------------------- both engines

/// The output of `main` with this body, which both engines must give.
fn prints(name: &str, functions: &str, body: &str) -> String {
    let (out, err) = assert_same(name, &format!("{functions}{}", main_with(body)));
    assert_eq!(err, "", "{name}");
    out
}

const SHOW: &str = "\
fn show(read m: Map<Text, Int>)
  effects Console
{
  for key in m {
    write(key);
    write(\"=\");
    write(m[key]);
    write(\" \");
  }
  print(len(m));
}
";

#[test]
fn words_are_counted_in_their_order() {
    let count = "fn count_words(read words: List<Text>) -> Map<Text, Int>\n  example count_words(list [\"a\", \"b\", \"a\"]) == map [\"a\": 2, \"b\": 1]\n{\n  var counts = map<Text, Int> [];\n  for word in words {\n    if has(counts, word) {\n      counts[word] = counts[word] + 1;\n    } else {\n      insert(edit counts, copy(word), 1);\n    }\n  }\n  return counts;\n}\n";
    let out = prints("words", &format!("{SHOW}{count}"), "  show(count_words(list [\"to\", \"be\", \"or\", \"not\", \"to\", \"be\"]));\n  show(count_words(list []));");
    assert_eq!(out, "to=2 be=2 or=1 not=1 4\n0\n");
}

/// M2: an old key keeps its place, and one that comes back goes to the end.
#[test]
fn the_order_is_the_one_of_the_first_insert() {
    let out = prints(
        "order",
        SHOW,
        "  var m = map [to_text(1): 1, to_text(2): 2, to_text(3): 3];\n  insert(edit m, to_text(1), 10);\n  show(m);\n  let gone = remove(edit m, \"2\");\n  print(gone == (Option.Some { value: 2 }));\n  \
         show(m);\n  insert(edit m, to_text(2), 20);\n  show(m);\n  print(remove(edit m, \"9\") == Option.None);\n  remove(edit m, \"1\");\n  remove(edit m, \"2\");\n  remove(edit m, \"3\");\n  show(m);\n  \
         insert(edit m, to_text(7), 7);\n  show(m);\n  let n = 4;\n  show(map [to_text(n): 1, to_text(5): 2, to_text(n): 3]);",
    );
    assert_eq!(out, "1=10 2=2 3=3 3\ntrue\n1=10 3=3 2\n1=10 3=3 2=20 3\ntrue\n0\n7=7 1\n4=3 5=2 2\n");
}

#[test]
fn equal_maps_have_the_same_entries() {
    let out = prints(
        "equal",
        "",
        "  let a = map [1: to_text(1), 2: to_text(2)];\n  var b = map [2: to_text(2), 1: to_text(1)];\n  print(a == b);\n  insert(edit b, 3, \"\");\n  print(a == b);\n  remove(edit b, 1);\n  print(a == b);\n  \
         insert(edit b, 1, to_text(1));\n  remove(edit b, 3);\n  print(a == b && b == a);\n  b[1] = \"x\";\n  print(a != b);\n  let nan = 0.0 / 0.0;\n  let c = map [1: nan];\n  print(c == c);\n  print(map<Int, Int> [] == map<Int, Int> []);\n  \
         print(map [1: map [2: 3]] == map [1: map [2: 3]]);",
    );
    assert_eq!(out, "true\nfalse\nfalse\ntrue\ntrue\nfalse\ntrue\ntrue\n");
}

#[test]
fn each_type_of_key_is_found() {
    let types = "enum Color {\n  Red,\n  Blue,\n}\n\nstruct Name {\n  first: Text,\n  last: Text,\n}\n\nstruct Key {\n  n: Int,\n  ok: Bool,\n  color: Color,\n  name: Name,\n}\n\n\
        fn key(n: Int) -> Key {\n  let color = match n % 2 {\n    0 => Color.Red,\n    _ => Color.Blue,\n  };\n  return Key { n: n / 4, ok: n % 4 > 1, color: color, name: Name { first: to_text(n % 3), last: \"b\" } };\n}\n";
    let out = prints(
        "keys",
        types,
        "  var m = map<Key, Int> [];\n  for i in 0..500 {\n    insert(edit m, key(i), i);\n  }\n  print(len(m));\n  var sum = 0;\n  for i in 0..500 {\n    sum = sum + m[key(i)] - i;\n  }\n  print(sum);\n  \
         var last = -1;\n  var right = 0;\n  for k in m {\n    if m[k] > last && k == key(m[k]) {\n      right = right + 1;\n    }\n    last = m[k];\n  }\n  print(right);\n  \
         let colors = map [Color.Blue: 1, Color.Red: 2];\n  print(colors[Color.Red]);\n  let bools = map [true: 1, false: 2];\n  print(bools[1 > 2]);\n  \
         let ends = map [-9223372036854775808: 1, 9223372036854775807: 2, 0: 3, -1: 4];\n  for k in ends {\n    print(k);\n  }\n  print(ends[-1]);\n  \
         let names = map [Name { first: \"ab\", last: \"c\" }: 1, Name { first: \"a\", last: \"bc\" }: 2];\n  print(names[Name { first: \"a\", last: \"bc\" }]);",
    );
    assert_eq!(out, "500\n0\n500\n2\n2\n-9223372036854775808\n9223372036854775807\n0\n-1\n4\n2\n");
}

/// Texts of each length up to some steps of the hash, which differ in one byte.
#[test]
fn texts_of_each_length_are_found() {
    let out = prints(
        "lengths",
        "fn word(size: Int, at: Int) -> Text {\n  var t = \"\";\n  for i in 0..size {\n    push(edit t, match i == at {\n      true => 'b',\n      false => 'a',\n    });\n  }\n  return t;\n}\n",
        "  var m = map<Text, Int> [];\n  for size in 0..70 {\n    for at in 0..size + 1 {\n      insert(edit m, word(size, at), size * 100 + at);\n    }\n  }\n  print(len(m));\n  var wrong = 0;\n  \
         for size in 0..70 {\n    for at in 0..size + 1 {\n      if get(m, word(size, at)) != (Option.Some { value: size * 100 + at }) {\n        wrong = wrong + 1;\n      }\n    }\n  }\n  print(wrong);\n  \
         let long = word(40, 3);\n  print(m[long[0..20]]);\n  print(has(m, long[4..6]));",
    );
    assert_eq!(out, "2485\n0\n2003\ntrue\n");
}

/// M11: a map that always gets new keys and loses old ones stays small, and each change stays fast.
/// `VET_LIMIT` stops a program that asks for one large block.
#[test]
fn keys_that_come_and_go_need_no_more_memory() {
    let code = main_with(
        "  var m = map<Int, Text> [];\n  for i in 0..300000 {\n    insert(edit m, i, to_text(i));\n    if i >= 100 {\n      remove(edit m, i - 100);\n    }\n  }\n  print(len(m));\n  var sum = 0;\n  for k in m {\n    sum = sum + k;\n  }\n  print(sum);\n  \
         for i in 0..100000 {\n    insert(edit m, -1, \"\");\n    remove(edit m, -1);\n    for k in m {\n      sum = sum + 1;\n      break;\n    }\n  }\n  print(sum);",
    );
    let program = build("churn", &code, "-DVET_LIMIT=20000");
    let start = std::time::Instant::now();
    assert_eq!(ends(&program, &[], b""), ("100\n29994950\n30094950\n".to_string(), String::new(), 0));
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());

    // The interpreter counts its work, and each change has the same price there.
    let price = |rounds: usize| {
        let code = code.replace("0..300000", &format!("0..{rounds}"));
        let src = Source::new("t.vet", &code);
        let p = common::program(&src);
        call_counted(&p, index_of(&p, "main"), vec![], &Limits { steps: 100_000_000, depth: MAX_DEPTH }, &mut String::new()).steps
    };
    let (short, long) = (price(10_000), price(40_000));
    let (first, rest) = ((long - short) / 30_000, short / 110_000);
    assert!(first < 100 && rest < 100, "{first} and {rest} steps for one round");

    // Once large and then small: a change must not look at the memory of the large one.
    let code = main_with(
        "  var m = map<Int, Int> [];\n  for i in 0..1000000 {\n    insert(edit m, i, i);\n  }\n  for i in 0..999990 {\n    remove(edit m, i);\n  }\n  for i in 0..1000000 {\n    insert(edit m, -1 - i, i);\n    remove(edit m, -1 - i);\n  }\n  var copies = 0;\n  for i in 0..10000 {\n    let other = copy(m);\n    copies = copies + len(other);\n  }\n  print(copies);",
    );
    let program = build("shrunk", &code, "");
    let start = std::time::Instant::now();
    assert_eq!(ends(&program, &[], b""), ("100000\n".to_string(), String::new(), 0));
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
}

/// The steps of `main` in the interpreter.
fn steps(body: &str) -> u64 {
    let src = Source::new("t.vet", &main_with(body));
    let p = program(&src);
    let run = call_counted(&p, index_of(&p, "main"), vec![], &Limits { steps: 1_000_000_000, depth: MAX_DEPTH }, &mut String::new());
    assert!(matches!(run.outcome, Outcome::Done(_)), "{body}");
    run.steps
}

/// A map keeps its order, so it is a natural queue. The removed keys at its start must not make each
/// later loop longer.
#[test]
fn a_map_is_a_fast_queue() {
    let body = |n: u32| {
        format!("  var m = map<Int, Int> [];\n  for i in 0..{n} {{\n    insert(edit m, i, i);\n  }}\n  var sum = 0;\n  while len(m) > 0 {{\n    var first = 0;\n    for k in m {{\n      first = k;\n      break;\n    }}\n    sum = sum + first;\n    remove(edit m, first);\n  }}\n  insert(edit m, 5, 6);\n  for k in m {{\n    sum = sum + m[k];\n  }}\n  print(sum);")
    };
    assert_eq!(prints("queue", "", &body(1000)), "499506\n");
    // With all holes in the way, 1,000,000 keys need more than a minute.
    let program_file = build("long-queue", &main_with(&body(1_000_000)), "");
    let start = std::time::Instant::now();
    assert_eq!(ends(&program_file, &[], b"").0, "499999500006\n");
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
    let (short, long) = (steps(&body(1000)), steps(&body(10_000)));
    assert!(long < 11 * short, "{short} steps for 1,000 keys and {long} for 10,000");
    // The interpreter counts holes that stand between two keys.
    let between = |n: u32| format!("  var m = map<Int, Int> [];\n  for i in 0..{n} {{\n    insert(edit m, i, i);\n  }}\n  for i in 1..{n} / 2 {{\n    remove(edit m, i);\n  }}\n  var sum = 0;\n  for i in 0..1000 {{\n    for k in m {{\n      if k > 0 {{\n        break;\n      }}\n      sum = sum + k;\n    }}\n  }}\n  print(sum);");
    let (few, many) = (steps(&between(100)), steps(&between(10_000)));
    assert!(many > few + 100_000, "{few} steps for 50 holes and {many} for 5,000");
}

/// Nobody can choose keys with equal hashes, because each run has another start. No output depends
/// on it, so this program prints it.
#[test]
fn the_hash_starts_at_random() {
    let src = Source::new("t.vet", "pub fn main()\n  effects Console\n{\n  print(1);\n}\n");
    let c = emit_c(&program(&src), &src);
    let first = "vet_main();\n";
    assert_eq!(c.matches(first).count(), 1);
    let c = c.replace(first, "printf(\"%llx %llx %x\\n\", (unsigned long long)vet_seed[0], (unsigned long long)vet_seed[1], (unsigned)vet_hash_int(vet_hash_start(), 1)); fflush(stdout);\n");
    let program_file = folder("hash-start").join("t");
    let _core = Core::take();
    build_with(&c, &program_file, &flags()).expect("Clang builds it");
    let runs = [(); 2].map(|()| ends(&program_file, &[], b"").0.split_whitespace().map(str::to_string).collect::<Vec<_>>());
    assert_eq!(runs[0].len(), 3);
    for (a, b) in runs[0].iter().zip(&runs[1]) {
        assert_ne!(a, b, "{runs:?}");
    }
}

/// A loop in the interpreter shares the map with its variable. The first change in the loop makes a
/// copy, which must cost its steps, or `vet check` would take a long time for few of them.
#[test]
fn a_change_of_a_shared_map_costs_steps() {
    let body = |n: u32, change: &str| format!("  var m = map<Int, Int> [];\n  for i in 0..{n} {{\n    insert(edit m, i, i);\n  }}\n  for i in 0..100 {{\n    for k in m {{\n      {change}\n      break;\n    }}\n  }}\n  print(len(m));");
    let cost = |n: u32| steps(&body(n, "m[k] = i;")) - steps(&body(n, ""));
    let (small, large) = (cost(10), cost(10_000));
    assert!(large > small + 100 * 1000, "{small} steps for 10 keys and {large} for 10,000");
}

/// With 44 to 45 keys, the place for 96 entries is full before `remove` closes the holes, so the
/// next `insert` must close them. A larger block would need 5,152 bytes.
#[test]
fn a_full_map_with_many_holes_does_not_grow() {
    let body = "  var m = map<Int, Int> [];\n  for i in 0..10000 {\n    insert(edit m, i, i);\n    if i >= 44 {\n      remove(edit m, i - 44);\n    }\n  }\n  print(len(m));\n  var sum = 0;\n  for k in m {\n    sum = sum + k - m[k];\n  }\n  print(sum);";
    let program_file = build("holes", &main_with(body), "-DVET_LIMIT=4000");
    assert_eq!(ends(&program_file, &[], b""), ("44\n0\n".to_string(), String::new(), 0));
}

/// Each way in which a key or a value with memory ends.
#[test]
fn keys_and_values_are_freed_once() {
    let functions = "error E {\n  Stop,\n}\n\nstruct User {\n  name: Text,\n  tags: Map<Text, List<Text>>,\n}\n\nfn user(n: Int) -> User {\n  return User { name: to_text(n), tags: map [to_text(n): list [to_text(n), to_text(n + 1)], copy(\"x\"): list []] };\n}\n\n\
        fn risky(n: Int) -> Text\n  errors E\n{\n  if n > 2 {\n    fail E.Stop;\n  }\n  return to_text(n);\n}\n\n\
        fn made(n: Int) -> Map<Text, Text>\n  errors E\n{\n  return map [to_text(1): risky(1)?, risky(n)?: to_text(2), to_text(3): risky(n + 1)?];\n}\n\n\
        fn first(take m: Map<Text, User>) -> Text {\n  for key in m {\n    if len(m[key].tags) == 2 {\n      return copy(key);\n    }\n  }\n  return \"none\";\n}\n\n\
        fn change(edit m: Map<Text, User>) -> Int\n  errors E\n{\n  for key in m {\n    append(edit m[key].name, \"!\");\n    push(edit m[key].tags[\"x\"], risky(len(m[key].tags[\"x\"]))?);\n    m[key].tags[\"x\"] = list [to_text(5), risky(len(m))?];\n  }\n  return len(m);\n}\n";
    let out = prints(
        "freed",
        functions,
        "  var users = map<Text, User> [];\n  for i in 0..40 {\n    insert(edit users, to_text(i % 20), user(i));\n  }\n  print(len(users));\n  users[\"3\"] = user(7);\n  \
         print(users[\"3\"].tags[\"7\"][1]);\n  match remove(edit users, \"5\") {\n    Option.Some { value } => {\n      print(value.name);\n    }\n    Option.None => {\n      print(\"no\");\n    }\n  }\n  \
         remove(edit users, \"6\");\n  remove(edit users, \"none\");\n  match get(users, \"7\") {\n    Option.Some { value } => {\n      print(value.name);\n    }\n    Option.None => {\n    }\n  }\n  \
         let kept = copy(users);\n  for i in 0..18 {\n    remove(edit users, to_text(i));\n  }\n  print(len(users));\n  print(len(kept));\n  print(kept == users);\n  \
         print(change(edit users) catch {\n    E.Stop => -1,\n  });\n  print(users[\"19\"].name);\n  print(users[\"19\"].tags[\"x\"][0]);\n  \
         print(first(take kept));\n  print(first(map<Text, User> []));\n  for n in 0..4 {\n    let m = made(n) catch {\n      E.Stop => map [\"failed\": to_text(n)],\n    };\n    print(len(m));\n  }\n  \
         users = map [\"new\": user(1)];\n  print(len(users));\n  print(len(map [to_text(1): user(3)]));\n  print(copy(get(map [1: to_text(66)], 1)) == (Option.Some { value: \"66\" }));",
    );
    assert_eq!(out, "20\n8\n25\n27\n2\n18\nfalse\n2\n39!\n5\n0\nnone\n3\n2\n1\n1\n1\n1\ntrue\n");
}

#[test]
fn values_change_in_their_place() {
    let functions = "struct Point {\n  x: Int,\n  y: Int,\n}\n\nfn add(edit n: Int, more: Int) -> Int {\n  n = n + more;\n  return n;\n}\n\nfn sort(edit items: [Int]) {\n  swap(edit items, 0, 1);\n}\n\npub fn total(read m: Map<Text, Int>, edit log: Map<Int, Int>) -> Int\n  requires len(m) > 0\n  ensures len(log) == old(len(log)) + 1\n  ensures old(copy(log)) != log\n{\n  var sum = 0;\n  for k in m {\n    sum = sum + m[k];\n  }\n  insert(edit log, len(log), sum);\n  return sum;\n}\n";
    let out = prints(
        "places",
        functions,
        "  var m = map [1: Point { x: 1, y: 2 }, 2: Point { x: 3, y: 4 }];\n  m[2].y = m[1].x + m[2].y * 10;\n  print(m[2].y);\n  print(add(edit m[1].x, 5) + m[1].x);\n  \
         var lists = map [\"a\": list [1, 2, 3]];\n  sort(edit lists[\"a\"][1..3]);\n  swap(edit lists[\"a\"], 0, 2);\n  print(lists[\"a\"][0] * 100 + lists[\"a\"][1] * 10 + lists[\"a\"][2]);\n  \
         var tables = map [1: [0; 5]];\n  for i in 0..5 {\n    tables[1][i] = i * i;\n  }\n  print(tables[1][4]);\n  var deep = map [1: map [2: map [3: 4]]];\n  deep[1][2][3] = deep[1][2][3] + 1;\n  insert(edit deep[1], 9, map [3: 7]);\n  print(deep[1][2][3] + deep[1][9][3]);\n  \
         var log = map<Int, Int> [];\n  print(total(map [\"a\": 5, \"b\": 6], edit log) + total(map [\"a\": 1], edit log));\n  print(log[0] * 100 + log[1]);\n  var all = list [map [1: 1], map [1: 2]];\n  all[1][1] = 7;\n  push(edit all, map [1: 3]);\n  swap(edit all, 0, 2);\n  print(all[0][1] * 100 + all[1][1] * 10 + all[2][1]);",
    );
    assert_eq!(out, "41\n12\n231\n16\n12\n12\n1101\n371\n");
}

/// M4 in a function with a type parameter, where the value always counts as owned.
#[test]
fn a_value_can_have_any_type() {
    let functions = "fn value_or<V>(read m: Map<Text, V>, read key: Text, take other: V) -> V {\n  return match get(m, key) {\n    Option.Some { value } => copy(value),\n    Option.None => take other,\n  };\n}\n\nfn index<V>(take items: List<V>) -> Map<Int, V> {\n  var out = map<Int, V> [];\n  for item in items {\n    insert(edit out, len(out), copy(item));\n  }\n  return out;\n}\n\nfn turn<V>(read m: Map<Int, V>) -> Map<Int, V> {\n  var out = map<Int, V> [];\n  for k in m {\n    insert(edit out, 0 - k, copy(m[k]));\n  }\n  return out;\n}\n";
    let out = prints(
        "any",
        functions,
        "  print(value_or(map [\"a\": 1], \"a\", 2) + value_or(map [\"a\": 1], \"b\", 2));\n  print(value_or(map [\"a\": to_text(5)], \"a\", \"\"));\n  print(value_or(map<Text, Text> [], \"a\", to_text(6)));\n  \
         let m = turn(index(list [to_text(7), to_text(8)]));\n  print(m[-1]);\n  let n = turn(index(list [[1, 2], [3, 4]]));\n  print(n[-1][0]);\n  print(get(n, 5) == Option.None);",
    );
    assert_eq!(out, "3\n5\n6\n8\n3\ntrue\n");
}

/// The engines stop at the same bug, and the first one wins.
#[test]
fn both_engines_report_the_same_bug() {
    let functions = "enum Color {\n  Red,\n  Blue,\n}\n\nstruct Key {\n  color: Color,\n  name: Text,\n  n: Int,\n}\n\nfn zero() -> Int {\n  return 0;\n}\n\nfn made(n: Int) -> Map<Int, Int> {\n  return map [n: n];\n}\n";
    for (i, (body, start)) in [
        ("let m = map [\"a\": 1]; let k = to_text(12); print(m[k]);", "error R018: the key \"12\" is not in the map\n  at        t.main, line 22: m[k]\n  value     k = \"12\"\n  value     len(m) = 1\n  blame     main\n"),
        ("let m = map [5: 1]; print(m[7]);", "error R018: the key 7 is not in the map\n  at        t.main, line 22: m[7]\n  value     len(m) = 1\n  blame     main\n"),
        ("var m = map [5: 1]; let n = zero(); m[n] = 1 / n;", "error R018: the key 0"),
        ("var m = map [0: 1]; let n = zero(); m[n] = 1 / n;", "error R002"),
        ("var m = map [0: list [1]]; let n = zero(); m[1 / n][9] = 1;", "error R002"),
        ("var m = map [0: list [1]]; let n = zero(); m[n][n + 9] = 1 / n;", "error R003: index 9 is outside a list of length 1"),
        ("var m = map [0: list [1]]; m[3][9] = 1;", "error R018: the key 3"),
        ("var m = map [1: 2]; let n = zero(); insert(edit m, 1 / n, m[7]);", "error R002"),
        ("var m = map [1: 2]; insert(edit m, 3, m[7]);", "error R018: the key 7"),
        ("let m = map [1: made(1)[2], 2: 1 / zero()]; print(len(m));", "error R018: the key 2 is not in the map\n  at        t.main, line 22: made(1)[2]\n  value     len(made(1)) = 1\n"),
        ("let m = map [Key { color: Color.Red, name: \"a\", n: 1 }: 1]; print(m[Key { color: Color.Blue, name: \"b\", n: 2 }]);", "error R018: the key Key { color: Color.Blue, name: \"b\", n: 2 } is not in the map\n"),
        ("let m = map [1: 1, 0: 2]; print(m[len(m)]);", "error R018: the key 2 is not in the map\n  at        t.main, line 22: m[len(m)]\n  value     len(m) = 2\n  blame     main\n"),
        ("var m = map [1: list [1]]; push(edit m[zero()], 3);", "error R018: the key 0"),
        ("let m = map [true: 1]; print(m[false]);", "error R018: the key false"),
    ]
    .iter()
    .enumerate()
    {
        let err = report(&format!("bug-{i}"), &format!("{functions}{}", main_with(&format!("  {body} print(len(m));"))));
        assert!(err.starts_with(start), "{body}\n{err}\n{start}");
    }
    // A contract shows a map as `vet check` does.
    let err = report("broken-contract", &format!("pub fn f(read m: Map<Text, Option<Int>>) -> Int\n  requires len(m) == 0\n{{\n  return 1;\n}}\n{}", main_with("  var m = map<Text, Option<Int>> [];\n  for i in 0..12 {\n    insert(edit m, to_text(i), Option.Some { value: i });\n  }\n  remove(edit m, \"1\");\n  print(f(m));")));
    assert!(err.contains("  value     m = map [\"0\": Option.Some { value: 0 }, \"2\": Option.Some { value: 2 }, ") && err.contains("\"8\": Option.Some { value: 8 }, ... 3 more]\n"), "{err}");
}

/// Programs that differ only in a type of a map, one after the other with one cache. `vet run` must not take a
/// part of the one before, and `vet check` no result.
#[test]
fn a_cache_knows_the_types_of_a_map() {
    let dir = folder("map-cache");
    let code = |key: &str, value: &str, a: &str, v: &str| {
        format!("struct A {{\n  n: Int,\n}}\n\nstruct B {{\n  n: Int,\n}}\n\nfn size(read m: Map<{key}, {value}>) -> Int\n  example size(map [{a}: {v}]) == 1\n{{\n  return len(m);\n}}\n\npub fn main()\n  effects Console\n{{\n  let m = map [{a}: {v}];\n  print(size(m));\n  print(m[{a}] == {v});\n  print(has(m, {a}));\n}}\n")
    };
    let all = [("Int", "Int", "1", "2"), ("Text", "Int", "\"1\"", "2"), ("Int", "Text", "1", "\"2\""), ("A", "Int", "A { n: 1 }", "2"), ("B", "Int", "B { n: 1 }", "2"), ("Bool", "A", "true", "(A { n: 1 })"), ("Bool", "B", "true", "(B { n: 1 })"), ("Int", "Int", "1", "2")];
    for (key, value, a, v) in all {
        std::fs::write(dir.join("t.vet"), code(key, value, a, v)).expect("writable");
        for args in BUILDS {
            assert_eq!(end(&vet(&dir, args)), ("1\ntrue\ntrue\n".to_string(), String::new(), 0), "{key} {value}");
        }
        let (out, err, code) = end(&vet(&dir, &["check", "t.vet"]));
        assert!(code == 0 && err.is_empty(), "{key} {value}: {out}{err}");
    }
    // A wrong example is found, although the one before, with another type, was right.
    std::fs::write(dir.join("t.vet"), code("Int", "Bool", "1", "true").replace("== 1\n{", "== 2\n{")).expect("writable");
    let (out, _, code) = end(&vet(&dir, &["check", "t.vet"]));
    assert!(code == 1 && out.contains("size(map [1: true]) == 2"), "{out}");
}

/// Two files have a `Key`. Both are keys of maps in a third one, which also uses a map of a file.
#[test]
fn keys_of_two_files_stay_apart() {
    let dir = folder("map-files");
    let file = |name: &str, code: &str| std::fs::write(dir.join(name), code).expect("writable");
    file("a.vet", "pub struct Key {\n  n: Int,\n}\n\npub fn counted<V>(read m: Map<Key, V>) -> Map<Int, Int> {\n  var out = map<Int, Int> [];\n  for k in m {\n    insert(edit out, k.n, len(m));\n  }\n  return out;\n}\n");
    file("b.vet", "pub enum Kind {\n  Low,\n  High,\n}\n\npub struct Key {\n  name: Text,\n  kind: Kind,\n}\n\npub fn all() -> Map<Key, Text> {\n  return map [Key { name: \"x\", kind: Kind.Low }: to_text(1), Key { name: \"x\", kind: Kind.High }: to_text(2)];\n}\n");
    let main = |key: &str| {
        format!("use a;\nuse b;\n\nfn last(read m: Map<b.Key, Text>) -> Text {{\n  var out = \"\";\n  for k in m {{\n    out = copy(m[k]);\n  }}\n  return out;\n}}\n\npub fn main()\n  effects Console\n{{\n  let m = map [a.Key {{ n: 4 }}: 1, a.Key {{ n: 5 }}: 2];\n  let all = b.all();\n  print(m[a.Key {{ n: 5 }}]);\n  print(a.counted(m)[4]);\n  print(last(all));\n  print(all[b.Key {{ name: \"x\", kind: b.Kind.{key} }}]);\n  print(all[b.Key {{ name: \"y\", kind: b.Kind.Low }}]);\n}}\n")
    };
    for (key, n) in [("Low", 1), ("High", 2)] {
        file("main.vet", &main(key));
        let want = interpreted(&dir, "main.vet", vec![]).expect("the program finishes");
        assert_eq!(want.0, format!("2\n2\n2\n{n}\n"));
        assert!(want.1.starts_with("error R018: the key b.Key { name: \"y\", kind: b.Kind.Low } is not in the map\n"), "{}", want.1);
        for args in [&["run", "main.vet"][..], &["run", "--release", "main.vet"]] {
            assert_eq!(end(&vet(&dir, args)), want);
        }
    }
}

// ---------------------------------------------------------------- random operations

/// `KEY` and `VALUE` are replaced by types, and the functions for them stand in `RANDOM_KEYS` and
/// `RANDOM_VALUES`.
const RANDOM: &str = "\
struct Random {
  state: Int,
}

fn next(edit r: Random, n: Int) -> Int {
  r.state = (r.state * 1103515245 + 12345) % 2147483648;
  return r.state / 65536 % n;
}

fn number(read t: Text) -> Int {
  var n = 0;
  for i in 0..len(t) {
    n = n * 10 + byte_at(t, i) - 48;
  }
  return n;
}

fn write_all(read m: Map<KEY, VALUE>)
  effects Console
{
  for k in m {
    write(show_key(k));
    write(\"=\");
    write(show_value(m[k]));
    write(\" \");
  }
  print(len(m));
}

fn run(seed: Int, count: Int, keys: Int, bug: Int)
  effects Console
{
  var r = Random { state: seed };
  var a = map<KEY, VALUE> [];
  var b = map<KEY, VALUE> [];
  for i in 0..count {
    // The map grows for some time and then shrinks.
    let more = i * 5 / count % 2 == 0;
    let n = next(edit r, keys);
    let op = next(edit r, 40);
    if op < 10 || op < 20 && more {
      insert(edit a, key(n), made(i));
    } else if op < 20 {
      match remove(edit a, key(n)) {
        Option.Some { value } => {
          print(show_value(value));
        }
        Option.None => {
          print(\"none\");
        }
      }
    } else if op < 23 {
      match get(a, key(n)) {
        Option.Some { value } => {
          print(show_value(value));
        }
        Option.None => {
          print(\"no\");
        }
      }
    } else if op < 26 {
      if has(a, key(n)) {
        touch(edit a[key(n)]);
      } else {
        print(len(a));
      }
    } else if op < 28 {
      if has(a, key(n)) {
        a[key(n)] = made(0 - i);
      }
    } else if op < 30 {
      for k in a {
        if next(edit r, 3) == 0 {
          touch(edit a[k]);
        }
        if next(edit r, 30) == 0 {
          print(show_key(k));
          break;
        }
      }
    } else if op < 31 {
      write_all(a);
    } else if op < 32 {
      b = copy(a);
    } else if op < 33 {
      let c = copy(b);
      b = copy(a);
      a = take c;
    } else if op < 36 {
      print(a == b);
      print(b != copy(a));
    } else if op < 38 {
      // The same entries in another order.
      var c = map<KEY, VALUE> [];
      for k in a {
        if k != key(n) {
          insert(edit c, OWN_KEY(k), OWN_VALUE(a[k]));
        }
      }
      match get(a, key(n)) {
        Option.Some { value } => {
          insert(edit c, key(n), OWN_VALUE(value));
        }
        Option.None => {
        }
      }
      print(c == a);
      a = take c;
    } else if op < 39 {
      let c = map [key(n): made(1), key(n / 2): made(2), key(0): made(3)];
      write_all(c);
    } else if bug == 1 && i > count / 2 {
      touch(edit a[key(n)]);
    }
  }
  write_all(a);
  write_all(b);
}

pub fn main(read args: List<Text>)
  effects Console
{
  for seed in number(args[0])..number(args[1]) {
    print(seed);
    run(seed, number(args[2]), number(args[3]), number(args[4]));
  }
}
";

/// A type of keys: its name, its functions, and how the program shows the key with a number.
const RANDOM_KEYS: [(&str, &str, fn(i64) -> String); 3] = [
    ("Int", "fn key(n: Int) -> Int {\n  return n * 4294967296 - 5;\n}\n\nfn show_key(n: Int) -> Text {\n  return to_text(n);\n}\n", |n| (n * 4294967296 - 5).to_string()),
    ("Text", "fn key(n: Int) -> Text {\n  return to_text(n * n * n * n * n);\n}\n\nfn show_key(read t: Text) -> Text {\n  return copy(t);\n}\n", |n| n.pow(5).to_string()),
    (
        "Name",
        "enum Kind {\n  Low,\n  Middle,\n  High,\n}\n\nstruct Name {\n  kind: Kind,\n  text: Text,\n  ok: Bool,\n}\n\nfn key(n: Int) -> Name {\n  let kind = match n % 3 {\n    0 => Kind.Low,\n    1 => Kind.Middle,\n    _ => Kind.High,\n  };\n  return Name { kind: kind, text: to_text(n / 6), ok: n / 3 % 2 == 0 };\n}\n\n\
         fn show_key(read k: Name) -> Text {\n  var t = copy(k.text);\n  append(edit t, match k.kind {\n    Kind.Low => \"l\",\n    Kind.Middle => \"m\",\n    Kind.High => \"h\",\n  });\n  if k.ok {\n    append(edit t, \"+\");\n  }\n  return t;\n}\n",
        |n| format!("{}{}{}", n / 6, ["l", "m", "h"][n as usize % 3], if n / 3 % 2 == 0 { "+" } else { "" }),
    ),
];

/// A type of values. The model of one is a list: what `made` got, and then one number for each `touch`.
const RANDOM_VALUES: [(&str, &str, fn(&[i64]) -> String); 2] = [
    ("Int", "fn made(n: Int) -> Int {\n  return n;\n}\n\nfn show_value(n: Int) -> Text {\n  return to_text(n);\n}\n\nfn touch(edit n: Int) {\n  n = n + 1;\n}\n", |v| (v[0] + v.len() as i64 - 1).to_string()),
    (
        "List<Text>",
        "fn made(n: Int) -> List<Text> {\n  return list [to_text(n)];\n}\n\nfn show_value(read items: List<Text>) -> Text {\n  var t = \"\";\n  for item in items {\n    append(edit t, item);\n    append(edit t, \",\");\n  }\n  return t;\n}\n\nfn touch(edit items: List<Text>) {\n  push(edit items, to_text(len(items)));\n}\n",
        |v| v.iter().map(|n| format!("{n},")).collect(),
    ),
];

/// A map as a list of its entries, with the numbers of the keys.
type Model = Vec<(i64, Vec<i64>)>;

struct Run {
    state: i64,
    out: String,
    key: fn(i64) -> String,
    value: fn(&[i64]) -> String,
    operations: u64,
}

impl Run {
    fn next(&mut self, n: i64) -> i64 {
        self.state = (self.state * 1103515245 + 12345) % 2147483648;
        self.state / 65536 % n
    }

    fn print(&mut self, text: impl std::fmt::Display) {
        self.out += &format!("{text}\n");
    }

    fn write_all(&mut self, m: &Model) {
        for (k, v) in m {
            self.out += &format!("{}={} ", (self.key)(*k), (self.value)(v));
        }
        self.print(m.len());
    }

    /// Values are equal when their texts are. With `Int`, 1 and a touch are 2.
    fn same(&self, a: &Model, b: &Model) -> bool {
        a.len() == b.len() && a.iter().all(|(k, v)| b.iter().any(|(l, w)| k == l && (self.value)(v) == (self.value)(w)))
    }

    /// As `run` in `RANDOM`. Returns false at a bug.
    fn run(&mut self, count: i64, keys: i64, bug: i64) -> bool {
        let (mut a, mut b): (Model, Model) = (vec![], vec![]);
        fn put(m: &mut Model, n: i64, v: i64) {
            match m.iter_mut().find(|(k, _)| *k == n) {
                Some((_, old)) => *old = vec![v],
                None => m.push((n, vec![v])),
            }
        }
        for i in 0..count {
            self.operations += 1;
            let more = i * 5 / count % 2 == 0;
            let (n, op) = (self.next(keys), self.next(40));
            let at = a.iter().position(|(k, _)| *k == n);
            let touch = |v: &mut Vec<i64>| v.push(v.len() as i64);
            match (op, at) {
                (..10, _) => put(&mut a, n, i),
                (..20, _) if more => put(&mut a, n, i),
                (..20, Some(at)) => {
                    let (_, v) = a.remove(at);
                    self.print((self.value)(&v));
                }
                (..20, None) => self.print("none"),
                (..23, Some(at)) => self.print((self.value)(&a[at].1)),
                (..23, None) => self.print("no"),
                (..26, Some(at)) => touch(&mut a[at].1),
                (..26, None) => self.print(a.len()),
                (..28, Some(at)) => a[at].1 = vec![-i],
                (..28, None) => {}
                (..30, _) => {
                    for (k, v) in &mut a {
                        if self.next(3) == 0 {
                            touch(v);
                        }
                        if self.next(30) == 0 {
                            self.print((self.key)(*k));
                            break;
                        }
                    }
                }
                (30, _) => self.write_all(&a),
                (31, _) => b = a.clone(),
                (32, _) => std::mem::swap(&mut a, &mut b),
                (..36, _) => {
                    let same = self.same(&a, &b);
                    self.print(same);
                    self.print(!same);
                }
                (..38, _) => {
                    if let Some(at) = at {
                        let entry = a.remove(at);
                        a.push(entry);
                    }
                    self.print(true);
                }
                (38, _) => {
                    let mut c = vec![];
                    put(&mut c, n, 1);
                    put(&mut c, n / 2, 2);
                    put(&mut c, 0, 3);
                    self.write_all(&c);
                }
                (_, Some(at)) if bug == 1 && i > count / 2 => touch(&mut a[at].1),
                (_, None) if bug == 1 && i > count / 2 => return false,
                _ => {}
            }
        }
        self.write_all(&a);
        self.write_all(&b);
        true
    }
}

/// Both engines against the model: few keys, so that they meet, and many, so that maps grow and shrink.
#[test]
fn random_maps() {
    let seeds: i64 = std::env::var("VET_MAP_SEEDS").map_or(24, |n| n.parse().expect("a number"));
    let all: Vec<(usize, usize)> = (0..RANDOM_KEYS.len()).flat_map(|k| (0..RANDOM_VALUES.len()).map(move |v| (k, v))).collect();
    let (compared, bugs) = (std::sync::atomic::AtomicU64::new(0), std::sync::atomic::AtomicU64::new(0));
    for_all(&all, |&(k, v)| {
        let ((key, key_code, show_key), (value, value_code, show_value)) = (RANDOM_KEYS[k], RANDOM_VALUES[v]);
        // A plain value is copied without `copy`, and the checker refuses the word there.
        let own = |ty: &str| if ty == "Int" { "" } else { "copy" };
        let main = RANDOM.replace("OWN_KEY", own(key)).replace("OWN_VALUE", own(value)).replace("KEY", key).replace("VALUE", value);
        let code = format!("{main}\n{key_code}\n{value_code}");
        let program_file = build(&format!("random-{k}-{v}"), &code, "");
        let src = Source::new("t.vet", &code);
        let p = on_big_stack(|| strip(&program(&src))).expect("a thread");
        // Seeds, operations of each, keys, and whether a missing key may end the program.
        let mut runs = vec![];
        for from in (0..seeds).step_by(8) {
            runs.push([from, from + 8, 300, 2 + from % 11, 0]);
            runs.push([from, from + 2, 1500, 300, 0]);
            runs.push([from, from + 1, 200, 8, 1]);
        }
        for (i, run) in runs.iter().enumerate() {
            let [from, to, count, keys, bug] = *run;
            let mut model = Run { state: 0, out: String::new(), key: show_key, value: show_value, operations: 0 };
            let mut is_done = true;
            for seed in from..to {
                model.print(seed);
                model.state = seed;
                is_done = model.run(count, keys, bug);
            }
            let args: Vec<String> = run.iter().map(i64::to_string).collect();
            let args: Vec<&str> = args.iter().map(String::as_str).collect();
            let native = ends(&program_file, &args, b"");
            let values = Value::List(Items::new(args.iter().map(|a| Value::Text(Chars::new(a.to_string()), NOWHERE)).collect()), NOWHERE);
            let want = on_big_stack(|| expected(&p, &src, index_of(&p, "main"), vec![values], 1_000_000_000).expect("the program finishes")).expect("a thread");
            assert!(want.0 == model.out, "the interpreter and the model differ for {key}, {value} and {args:?}");
            assert!(native == want, "native code and the interpreter differ for {key}, {value} and {args:?}:\n{}\n{}", native.1, want.1);
            assert_eq!((is_done, want.2), (!want.1.starts_with("error R018"), if is_done { 0 } else { 101 }), "{}", want.1);
            bugs.fetch_add(!is_done as u64, std::sync::atomic::Ordering::Relaxed);
            compared.fetch_add(model.operations, std::sync::atomic::Ordering::Relaxed);
            // A quick build takes another way through the parts.
            if i < 3 {
                let quick = end(&vet(program_file.parent().expect("a folder"), &[&["run", "t.vet"], &args[..]].concat()));
                assert!(quick == want, "a quick build differs for {key}, {value} and {args:?}");
            }
        }
    });
    let (compared, bugs) = (compared.into_inner(), bugs.into_inner());
    println!("{compared} operations, {bugs} missing keys");
    assert!(bugs > 0);
}

/// A map without memory for its entries is R008, at the place that wanted it.
#[test]
fn a_map_without_memory_is_a_bug() {
    for (i, (body, at)) in [
        ("  var m = map<Int, Int> [];\n  while true {\n    insert(edit m, len(m), 1);\n  }", "insert(edit m, len(m), 1)"),
        ("  let m = map [1: [0; 3000]];\n  print(len(m));", "map [1: [0; 3000]]"),
    ]
    .iter()
    .enumerate()
    {
        let program_file = build(&format!("no-memory-{i}"), &main_with(&format!("  print(0);\n{body}")), "-DVET_LIMIT=100000");
        let (_, err, code) = ends(&program_file, &[], b"");
        assert_eq!(code, 101);
        assert!(err.starts_with("error R008: the program needs more memory than it can get\n") && err.contains(&format!(": {at}\n")), "{err}");
    }
}

// ---------------------------------------------------------------- generated maps

/// The input is small, the report says where the values come from, and the token repeats it.
#[test]
fn a_bug_with_a_generated_map_is_small() {
    for (i, (code, lines)) in [
        ("fn f(read m: Map<Text, Int>, read key: Text) -> Int {\n  return m[key];\n}\n", "error R018: the key \"\" is not in the map
  at        t.f, line 2: m[key]
  value     key = \"\"
  value     len(m) = 0
  value     m = map []
  created   t.f, generated input
  blame     f
  fix       add `requires has(m, key)` to `f`, or use `get(m, key)`, which gives an `Option`\n"),
        // The key must be in the map, and no number but this one shows the bug.
        ("fn f(take m: Map<Text, Int>, read key: Text) -> Int {\n  if has(m, key) {\n    return 10 / (m[key] - 7);\n  }\n  return 0;\n}\n", "error R002: division by zero: 10 / (m[key] - 7)
  at        t.f, line 3: 10 / (m[key] - 7)
  value     m[key] - 7 = 0
  value     m = map [\"\": 7]
  value     key = \"\"
  created   t.f, line 3: return 10 / (m[key] - 7)
  blame     f
  fix       check `m[key] - 7 != 0` before the division\n"),
        // The value of a key that the input has.
        ("fn f(edit m: Map<Int, Int>, n: Int) -> Int {\n  if has(m, n) {\n    let size = m[n];\n    return 1 / size;\n  }\n  return 0;\n}\n", "error R002: division by zero: 1 / size
  at        t.f, line 4: 1 / size
  value     size = 0
  value     m (input of f) = map [0: 0]
  value     n = 0
  created   t.f, generated input
  blame     f
  fix       check `size != 0` before the division\n"),
    ]
    .iter()
    .enumerate()
    {
        let name = format!("small-{i}");
        let out = checked(&name, code);
        assert!(out.starts_with(lines), "{out}");
        let dir = folder(&format!("{name}-again"));
        std::fs::write(dir.join("t.vet"), code).expect("writable");
        let token = out.split("--replay ").nth(1).and_then(|t| t.split_whitespace().next()).expect("a token");
        let (again, err, _) = end(&vet(&dir, &["check", "t.f", "--replay", token]));
        assert!(again.starts_with(lines), "{again}{err}");
    }
}

/// The unit tests of `inputs.rs` have the other wrong tokens, also one with two equal keys.
#[test]
fn a_token_for_another_map_is_refused() {
    let dir = folder("other-token");
    let file = |name: &str, key: &str| std::fs::write(dir.join(name), format!("fn f(read m: Map<{key}, Int>) -> Int {{\n  return 1 / len(m);\n}}\n")).expect("writable");
    file("t.vet", "Text");
    file("u.vet", "Int");
    let out = end(&vet(&dir, &["check", "t.vet"])).0;
    let token = out.split("--replay ").nth(1).and_then(|t| t.split_whitespace().next()).expect("a token");
    let (out, err, code) = end(&vet(&dir, &["check", "u.f", "--replay", token]));
    assert!(out.is_empty() && err.starts_with("vet: cannot use this replay token: ") && code == 2, "{out}{err}{code}");
}

/// The advice to add a `requires` is right: with it, nothing is wrong any more. The key is only
/// named in a `requires` if the caller can know it.
#[test]
fn a_requires_for_a_missing_key_works() {
    for (i, (code, rule)) in [
        ("fn f(read m: Map<Text, Int>, read key: Text) -> Int#\n{\n  return m[key];\n}\n", "has(m, key)"),
        ("fn f(read m: Map<Text, Int>) -> Int#\n  requires len(m) > 1\n{\n  return m[\"a\"];\n}\n", "has(m, \"a\")"),
        ("struct Shop {\n  prices: Map<Int, Int>,\n  best: Int,\n}\n\nfn f(read shop: Shop) -> Int#\n{\n  return shop.prices[shop.best];\n}\n", "has(shop.prices, shop.best)"),
        ("fn f(read m: Map<Text, Int>, read key: Text) -> Int#\n  requires m[key] > 0\n{\n  return m[key];\n}\n", "has(m, key)"),
    ]
    .iter()
    .enumerate()
    {
        let out = checked(&format!("requires-{i}"), &code.replace('#', ""));
        assert!(out.contains("error R018") && out.contains(&format!("  fix       add `requires {rule}` ")), "{out}");
        let out = checked(&format!("required-{i}"), &code.replace('#', &format!("\n  requires {rule}")));
        assert!(out.ends_with(": no problems\n"), "{out}");
    }
    let out = checked("requires-not", "fn f(read m: Map<Int, Int>, n: Int) -> Int {\n  return m[n % 100];\n}\n");
    assert!(out.contains("  fix       check `has(m, n % 100)` before this access, or use"), "{out}");
}

/// Two examples give `first` equal maps in two orders. Only the one of `b` leads to the bug, and the
/// one of `a` comes first. Both must be inputs, because a loop sees the order.
#[test]
fn the_order_of_a_map_from_an_example_counts() {
    let first = "fn first(read m: Map<Text, Int>) -> Int {\n  for key in m {\n    if len(key) == 17 {\n      return 10 / (m[key] - 301);\n    }\n    return 0;\n  }\n  return 0;\n}\n";
    let caller = |name: &str, entries: &str| format!("\nfn {name}(n: Int) -> Int\n  example {name}(0) != 500\n{{\n  if n != 0 {{\n    return 0;\n  }}\n  return first(map [{entries}]);\n}}\n");
    let (a, b) = (caller("a", "\"ab\": 5, \"bcdefghijklmnopqr\": 300"), caller("b", "\"bcdefghijklmnopqr\": 300, \"ab\": 5"));
    let dir = folder("two-orders");
    std::fs::write(dir.join("t.vet"), format!("{first}{a}{b}")).expect("writable");
    let found = (1..=30).filter(|seed| end(&vet(&dir, &["check", "t.vet", "--seed", &seed.to_string()])).0.contains("error R002")).count();
    assert!(found >= 15, "only {found} of 30 seeds");
}

/// A map that grows for ever is no bug but a run without an end, as for a list. Maps with few
/// possible keys end.
#[test]
fn a_map_that_only_grows_does_not_finish() {
    let out = checked("grows", "fn f(edit m: Map<Int, Int>) {\n  var n = 0;\n  while true {\n    insert(edit m, n, n);\n    n = n + 1;\n  }\n}\n\nfn g(edit m: Map<Bool, Int>, on: Bool) {\n  insert(edit m, on, 1);\n}\n");
    assert!(out.starts_with("note N001: 20 of 20 inputs did not finish in 100000 steps;") && out.ends_with("checked 2 functions with 270 inputs: no errors\n"), "{out}");
}

/// The same seed gives the same output, with each number of jobs.
#[test]
fn jobs_and_maps() {
    let functions = |i: usize| format!("fn f{i}(edit m: Map<Text, Int>, read words: List<Text>, n: Int) -> Int {{\n  for word in words {{\n    m[word] = m[word] + {i};\n  }}\n  return n / (len(m) - {});\n}}\n\n", i % 4);
    let dir = folder("jobs");
    std::fs::write(dir.join("t.vet"), (0..12).map(functions).collect::<String>()).expect("writable");
    let run = |args: &[&str]| end(&vet(&dir, &[&["check", "t.vet"], args].concat())).0;
    for seed in ["0", "7"] {
        let one = run(&["--seed", seed, "--jobs", "1"]);
        assert!(one.contains("error R018") && one.contains("error R002"), "{one}");
        for jobs in ["2", "5", "16"] {
            assert_eq!(run(&["--seed", seed, "--jobs", jobs]), one, "{jobs} jobs");
        }
    }
}
