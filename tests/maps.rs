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
// - `random_maps` compares both engines and a plain model in this file, with programs that are
//   made here. A new operation needs an arm in `Op`, in `write` and in `Model::apply`.

mod common;

use common::*;
use vet::format::format;
use vet::lexer::Source;
use vet::parser::parse;
use vet::report::Report;
use vet::types::check_types;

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
        ("wait(edit m[n]); return 1;", "  fix       check `has(m, n)` before it, or first add the key with `insert(edit m, ..)`\n"),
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

#[test]
fn a_report_cuts_a_long_map() {
    let entries = |from: i64| (from..from + 10).map(|n| format!("{n}: \"v{n}\"")).collect::<Vec<_>>().join(", ");
    let out = checked("long", &format!("fn f() -> Map<Int, Text>\n  example f() == map [{}]\n{{\n  return map [{}];\n}}\n", entries(1), entries(0)));
    assert!(out.contains("  value     f() = map [0: \"v0\", 1: \"v1\", 2: \"v2\", 3: \"v3\", 4: \"v4\", 5: \"v5\", 6: \"v6\", 7: \"v7\", ... 2 more]\n"), "{out}");
}

/// A map in a parameter gets no generated inputs yet, and the user must see it.
#[test]
fn a_function_with_a_map_says_that_it_has_no_inputs() {
    let code = "struct Bag {\n  counts: List<Map<Text, Int>>,\n}\n\nfn f(read bag: Bag) -> Int\n  example f(Bag { counts: list [map [\"a\": 1]] }) == 1\n{\n  return bag.counts[0][\"a\"];\n}\n";
    let out = checked("no-inputs", code);
    assert!(out.contains("note N002: `f` has a map in its parameters, and `vet check` generates no maps yet, so only examples test it\n"), "{out}");
    let dir = folder("no-token");
    std::fs::write(dir.join("t.vet"), code).expect("writable");
    std::fs::write(dir.join("u.vet"), "fn f(n: Int) -> Int {\n  return 1 / n;\n}\n").expect("writable");
    let other = end(&vet(&dir, &["check", "u.vet"])).0;
    let token = other.split("--replay ").nth(1).and_then(|t| t.split_whitespace().next()).expect("a token");
    let (_, err, code) = end(&vet(&dir, &["check", "t.f", "--replay", token]));
    assert_eq!((err.as_str(), code), ("vet: cannot use this replay token: `f` has a map in its parameters, and `vet check` generates no maps yet, so no token can be for it\n", 2));
}
