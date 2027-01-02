# The program of `files.py` in the language Blood: the third form of each template of `edit.py`, and
# the tests, which Blood needs because its `check` runs no code. Also the settings of its compiler.
#
# Called by: `files.py`, which chooses the templates and the numbers and writes the files, and
# `run.py` for the settings.
# Depends on: nothing. Read it next to `edit.py`, because each text here must do the same as the
# template with the same place there. `files.py` compares the output of the programs.
#
# - The names `@N`, `@n`, `@A` to `@D` and `@mix` mean the same as in `edit.py`.
# - The calculations already have the limits that `LIMITS` in `files.py` puts into the other two.
# - It is written as its authors do it: the last expression is the result, no semicolons, views of
#   lists as parameters, and `@derive` for what the Rust version derives too.
# - The tests are in files of their own, so the lines of the program stay comparable. Each function
#   has one test with generated inputs, as `vet check` runs each function with them. Vet makes these
#   inputs itself, and here somebody writes the tests.

TYPES = """\
// @N: one of the records of part @k.
@derive(Eq, Show)
pub struct @N {
    id: i64,
    name: str,
    count: i64,
    price: i64,
    rate: f64,
    tags: Vec<i64>,
}

@derive(Eq, Show)
pub enum @NState {
    Open,
    Waiting { days: i64 },
    Closed { reason: str, code: i64 },
}

@derive(Eq, Show)
pub enum @NError {
    Empty,
    TooLarge { count: i64 },
}
"""

# In the order of `BASE` in `edit.py`.
BASE = ["""\
fn make_@n(id: i64, name: str) -> @N {
    let tags: Vec<i64> = []
    let x = id % @A
    for i in 0..@Bi64 {
        @mix
        tags.push(x + i)
    }
    @N {
        id,
        name: name.clone(),
        count: x % @C,
        price: @D,
        rate: x.to_f64() / 8.0,
        tags,
    }
}
""", """\
pub fn score_@n(item: @N) -> i64
    requires item.count >= 0
    ensures { r => r >= 0 }
{
    let x = item.count % 1000
    @mix
    for tag in item.tags {
        if tag % 2 == 0 {
            x = (x % 1000 + tag % 1000 + 1000) % 1000
        } else {
            x = (x + @B) % 1000
        }
    }
    x
}
""", """\
fn check_@n(item: @N, limit: i64) -> i64 fails { @NError } {
    if item.tags.len() == 0 {
        fail .Empty
    }
    if item.count > limit {
        fail .TooLarge { count: item.count }
    }
    let x = item.count % 1000
    @mix
    x
}
""", """\
// A change of a body in the measurement replaces the number in `step`.
pub fn step_@n(x: i64) -> i64 {
    let step = @A
    (x % 1000 + step) % 1000
}
"""]

# In the order of `MORE` in `edit.py`, each with its line for `run_@n`.
MORE = [("""\
fn describe_@n(item: @N) -> str {
    let out = item.name.clone()
    out.push(" #")
    out.push_i64(item.id)
    if item.count > @A {
        out.push(" many")
    } else {
        out.push(" few")
    }
    for tag in item.tags {
        out.push(",")
        out.push_i64(tag)
    }
    out
}
""", "describe_@n(items[0]).len().to_i64()"), ("""\
fn checked_@n(items: [@N], limit: i64) -> i64 fails { @NError } {
    let sum: i64 = 0
    for item in items {
        sum = sum + check_@n(item, limit)?
    }
    sum
}

fn safe_@n(items: [@N]) -> i64 {
    try { checked_@n(items, @A)? } catch {
        @NError.Empty => 0,
        @NError.TooLarge { count } => count % 1000 + @B,
    }
}
""", "safe_@n(items)"), ("""\
fn sorted_@n(values: [i64]) -> Vec<i64> {
    let out: Vec<i64> = []
    for value in values {
        let at = out.len()
        while at > 0 && value < out[at - 1] {
            at = at - 1
        }
        out.insert(at, value) ?? ()
    }
    out
}

fn middle_@n(values: [i64]) -> i64 {
    if values.len() == 0 {
        return @A
    }
    let all = sorted_@n(values)
    all[all.len() / 2]
}
""", "middle_@n(items[1].tags)"), ("""\
fn update_@n(mut item: @N, amount: i64) {
    let x = item.count % 1000
    @mix
    item.count = x
    item.price = item.price % 1000 + amount % 1000
    if item.tags.len() > @B {
        let _ = item.tags.try_remove(0)
    }
    item.tags.push(amount)
}

fn updated_@n(item: @N) -> i64 {
    let next = item.clone()
    update_@n(mut next, @A)
    update_@n(mut next, @C)
    next.count + next.price + next.tags.len().to_i64()
}
""", "updated_@n(items[0])"), ("""\
fn moved_@n(point: shared.Point, steps: i64) -> shared.Point {
    let out = shared.Point { x: point.x % 1000, y: point.y % 1000 }
    for i in 0..steps % 50 {
        if i % 2 == 0 {
            out.x = out.x + @A
        } else {
            out.y = out.y - @B
        }
    }
    out
}

fn far_@n(steps: i64) -> i64 {
    let end = moved_@n(shared.origin(), steps)
    shared.distance(end, shared.origin())
}
""", "far_@n(@B)")]

RUN = """\
pub fn run_@n(seed: i64) -> i64
    requires seed >= 0 && seed < 1000000
{
    let items: Vec<@N> = []
    for i in 0..3i64 {
        items.push(make_@n(seed + i, "item @A"))
    }
    let sum = step_@n(seed)
@calls    sum
}
"""

SHARED = """\
@derive(Copy, Eq, Show)
pub struct Point {
    x: i64,
    y: i64,
}

pub fn origin() -> Point {
    Point { x: 0, y: 0 }
}

pub fn distance(a: Point, b: Point) -> i64 {
    let x = a.x % 1000 - b.x % 1000
    let y = a.y % 1000 - b.y % 1000
    if x < 0 {
        x = -x
    }
    if y < 0 {
        y = -y
    }
    x + y
}
"""



def case(name, *lines):
    """One test of `blood test`, with 256 inputs. `vet check` uses about 250.

    It is one case with a loop. A test with a parameter `seed: u64` is 8 cases, and each one costs a
    new process. With the same number of inputs, the first `blood test` then took about seven
    times as long. The library can also make the inputs itself (`std.Tape`) and then makes a wrong
    one small, as Vet does, but those tests run in an interpreter and were much slower."""
    body = "".join(f"        {line}\n" for line in lines)
    return f'test "inputs of {name}" {{\n    let r = std.rand.seeded(1)\n    for _ in 0..256u64 {{\n{body}    }}\n}}\n'


def test(function, *lines):
    return case(function + "_@n", *lines)


# A record with any values that the contracts permit, and one test for each function of `BASE`
# and of `RUN`.
TESTS = "\n".join(["""\
fn number_@n(mut r: std.rand.Rng) -> i64 {
    r.range_i64(-1000000, 1000000)
}

fn any_@n(mut r: std.rand.Rng) -> @N {
    let tags: Vec<i64> = []
    for _ in 0..r.below(6) {
        tags.push(number_@n(mut r))
    }
    @N {
        id: number_@n(mut r),
        name: "name",
        count: r.range_i64(0, 100000),
        price: number_@n(mut r),
        rate: 0.5,
        tags,
    }
}
""",
    test("make", 'assert make_@n(number_@n(mut r), "name").tags.len() > 0'),
    test("score", "assert score_@n(any_@n(mut r)) >= 0"),
    test("check", "let item = any_@n(mut r)", "let limit = number_@n(mut r)", "assert (try { check_@n(item, limit)? } catch { _ => 0 }) < 1000"),
    test("step", "assert step_@n(number_@n(mut r)) < 1000"),
    test("run", "let _ = run_@n(r.range_i64(0, 999999)).black_box()"),
])

# In the order of `MORE`. A function without a contract has nothing to compare, so the test only
# runs it: an overflow or a wrong index stops it, as in `vet check`.
MORE_TESTS = ["\n".join(tests) for tests in [
    [test("describe", "assert describe_@n(any_@n(mut r)).len() > 0")],
    [
        test("checked", "let items = [any_@n(mut r), any_@n(mut r)]", "let limit = number_@n(mut r)", "assert (try { checked_@n(items, limit)? } catch { _ => 0 }) < 2000"),
        test("safe", "let _ = safe_@n([any_@n(mut r), any_@n(mut r)]).black_box()"),
    ],
    [
        test("sorted", "let item = any_@n(mut r)", "assert sorted_@n(item.tags).len() == item.tags.len()"),
        test("middle", "let item = any_@n(mut r)", "let _ = middle_@n(item.tags).black_box()", "assert middle_@n([]) == @A"),
    ],
    [
        test("update", "let item = any_@n(mut r)", "update_@n(mut item, number_@n(mut r))", "assert item.tags.len() > 0"),
        test("updated", "let _ = updated_@n(any_@n(mut r)).black_box()"),
    ],
    [
        test("moved", "let point = shared.Point { x: number_@n(mut r), y: number_@n(mut r) }", "let _ = moved_@n(point, number_@n(mut r)).x.black_box()"),
        test("far", "let _ = far_@n(number_@n(mut r)).black_box()"),
    ],
]]

NUMBER = "r.range_i64(-1000000, 1000000)"
POINT_TESTS = "\n".join([
    case("origin", "assert origin().x == 0"),
    case("distance", f"let a = Point {{ x: {NUMBER}, y: {NUMBER} }}", f"let b = Point {{ x: {NUMBER}, y: {NUMBER} }}", "assert distance(a, b) >= 0"),
])


def scale_test(params):
    """`scale` gets one more parameter with each change of the signature, and its test too."""
    numbers = [f"let n{i} = {NUMBER}" for i in range(params + 1)]
    return case("scale", *numbers, f"let _ = scale({', '.join(f'n{i}' for i in range(params + 1))}).black_box()")


def group_tests(count):
    return "\n".join(case(f"group_{i}", f"let _ = group_{i}(r.range_i64(0, 999999)).black_box()") for i in range(count))


def settings(cache):
    """The environment for the compiler, also for `run.py`: everything that it writes goes to `cache`
    or next to it, and it uses no network."""
    return {"BLOOD_CACHE_DIR": str(cache), "TMPDIR": str(cache.parent), "BLOOD_CALLS": "off", "BLOOD_TOOLCHAIN": "local", "BLOOD_OFFLINE": "1"}
