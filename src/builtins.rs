// Built-in functions: their names and signatures in one table, and the checks of a
// call of one of them.
//
// Called by: `types.rs`, which asks whether a name is reserved and hands over each
// call of a built-in function. `own.rs` uses `builtin_name` in its messages.
// Depends on: `Checker` of `types.rs`, `typed.rs` (the result), `infer.rs` for the `Option`
// that `pop` and `wait_byte` give, and `foreign.rs` for a `print` with several values.
//
// Constraints:
// - C012 for `print`, `write` and `print_error` is found here and not in `rules.rs`, see
//   `types.rs`.
// - `append`, `push`, `pop`, `insert`, `remove`, `swap` and `wait_byte` change their first
//   argument, `push` and `insert` keep the value, and all other arguments are only looked at.
//   `own.rs` checks the words with `Builtin::holds`. Only `swap` takes a run, a part or an
//   array there.
// - `push` works on a list and on a text. The type of its first argument decides, also in
//   the later stages.
// - `insert` and `remove` work on a list and on a map. Here the type of the first argument
//   decides, and the tree has another `Builtin` for a map, because nothing later is the same.

use crate::ast::ExprKind;
use crate::foreign::Refused;
use crate::infer::OPTION;
use crate::lexer::Span;
use crate::limits::FROM;
use crate::typed::{self, *};
use crate::types::{place_name, plural, Checker, Part};

/// All reserved names of functions, in the order in which a fix looks for a similar one.
pub(crate) const FUNC_NAMES: [&str; 19] = [
    "print", "write", "print_error", "len", "sqrt", "to_float", "to_int", "copy", "push", "pop", "insert", "remove", "append", "byte_at", "to_text", "swap", "wait_byte", "get", "has",
];

/// What `print`, `write` and `print_error` take.
const PRINTABLE: &str = "an `Int`, a `Float`, a `Bool` or a text";

/// Name, function, result type, and what the argument can be, for messages. The
/// results of `copy`, `pop`, `remove` and `get` follow from the argument, and the type of `wait_byte`
/// is made when a program uses it, so their entries here are not used. `Builtin::holds` has the
/// number of arguments and the word for each. Of two entries with one name, `builtin` finds the
/// first one.
const TABLE: [(&str, Builtin, TyId, &str); 21] = [
    ("print", Builtin::Print(PrintTo::Line), UNIT, PRINTABLE),
    ("write", Builtin::Print(PrintTo::Part), UNIT, PRINTABLE),
    ("print_error", Builtin::Print(PrintTo::Error), UNIT, PRINTABLE),
    ("len", Builtin::Len, INT, "an array, a list, a map or a text"),
    ("sqrt", Builtin::Sqrt, FLOAT, "a `Float`"),
    ("to_float", Builtin::ToFloat, FLOAT, "an `Int`"),
    ("to_int", Builtin::ToInt, INT, "a `Float`"),
    ("copy", Builtin::Copy, UNKNOWN, "an owned value"),
    ("to_text", Builtin::ToText, TEXT, "an `Int`, a `Float` or a `Bool`"),
    ("append", Builtin::Append, UNIT, "two texts"),
    ("push", Builtin::Push, UNIT, "a list or a text first"),
    ("pop", Builtin::Pop, UNKNOWN, "a list"),
    ("insert", Builtin::Insert, UNIT, "a list or a map first"),
    ("remove", Builtin::Remove, UNKNOWN, "a list or a map first"),
    ("byte_at", Builtin::ByteAt, INT, "a text first"),
    ("swap", Builtin::Swap, UNIT, "a list or an array"),
    ("wait_byte", Builtin::WaitByte, UNKNOWN, "an `Int`"),
    ("get", Builtin::Get, UNKNOWN, "a map first"),
    ("has", Builtin::Has, BOOL, "a map first"),
    ("insert", Builtin::MapInsert, UNIT, "a list or a map first"),
    ("remove", Builtin::MapRemove, UNKNOWN, "a list or a map first"),
];

pub(crate) fn builtin(name: &str) -> Option<Builtin> {
    TABLE.iter().find(|row| row.0 == name).map(|row| row.1)
}

pub(crate) fn builtin_name(func: Builtin) -> &'static str {
    // It has no row, because a function of the program can have this name. `limits.rs` checks its call.
    if func == Builtin::From {
        return FROM;
    }
    TABLE.iter().find(|row| row.1 == func).expect("each function has a row").0
}

impl Checker<'_> {
    /// `want` is the type that the position of the call has, which only `copy` can use.
    pub(crate) fn builtin_call(&mut self, func: Builtin, name: &str, args: &[typed::ExprId], at: Span, want: Option<TyId>) -> typed::ExprId {
        let (_, _, mut ret, takes) = *TABLE.iter().find(|row| row.1 == func).expect("each function has a row");
        let wanted = func.holds().len();
        let is_named = |e: &&typed::ExprId| matches!(self.ast.exprs[**e as usize].kind, ExprKind::Named { .. });
        if let Some(named) = args.iter().find(is_named) {
            let refused = Refused { code: "C001", message: "Vet has no named arguments".to_string(), call: at, mark: self.span(*named) };
            return self.foreign_output(refused, name, args);
        }
        if args.len() != wanted {
            if let Builtin::Print(_) = func {
                let message = format!("`{name}` takes {}, found {}", plural(wanted, "argument"), args.len());
                return self.foreign_output(Refused { code: "C003", message, call: at, mark: at }, name, args);
            }
            let inside = self.values_of_mistake(args.iter().copied());
            let map = args.first().filter(|_| self.p.map_parts(self.value_ty(inside[0])).is_some()).map(|map| self.source(*map));
            let map = map.as_deref().map(|map| map.strip_prefix("edit ").unwrap_or(map));
            let fix = match func {
                Builtin::Push | Builtin::Append | Builtin::Pop if map.is_some() => map.map(|map| match (func, args) {
                    (Builtin::Pop, [_, key]) => format!("write `remove(edit {map}, {})`", self.source(*key)),
                    (Builtin::Pop, _) => format!("write `remove(edit {map}, key)`"),
                    (_, [_, key, value]) => format!("write `insert(edit {map}, {}, {})`", self.source(*key), self.source(*value)),
                    _ => format!("write `insert(edit {map}, key, value)`"),
                }),
                Builtin::Append => Some("write `append(edit text, more)`".to_string()),
                Builtin::Push => Some("write `push(edit items, value)`, or `push(edit text, c)`".to_string()),
                Builtin::Pop => Some("write `pop(edit items)`".to_string()),
                Builtin::Insert => Some("write `insert(edit items, i, value)`, or `insert(edit counts, key, value)` for a map".to_string()),
                Builtin::Remove => Some("write `remove(edit items, i)`, or `remove(edit counts, key)` for a map".to_string()),
                Builtin::Get => Some(match args {
                    [map, key, other] => format!("write `match get({}, {}) {{ Option.Some {{ value }} => value, Option.None => {} }}`", self.source(*map), self.source(*key), self.source(*other)),
                    _ => "write `get(counts, key)`".to_string(),
                }),
                Builtin::Has => Some("write `has(counts, key)`".to_string()),
                Builtin::ByteAt => Some("write `byte_at(text, i)`".to_string()),
                Builtin::Swap => Some(format!("write `{}`", self.swap_of_elements(args).unwrap_or("swap(edit items, i, j)".to_string()))),
                Builtin::WaitByte => Some("write `wait_byte(edit left)`".to_string()),
                _ => None,
            };
            self.report("C003", format!("`{name}` takes {}, found {}", plural(wanted, "argument"), args.len()), at, fix);
            return self.hole(UNKNOWN, at, inside);
        }
        if func == Builtin::Append {
            return self.append_call(args, at);
        }
        if matches!(func, Builtin::Push | Builtin::Pop | Builtin::Insert | Builtin::Remove) {
            return self.list_call(func, name, args, at);
        }
        if matches!(func, Builtin::Get | Builtin::Has) {
            let (map, ty) = self.looked(args[0], None);
            return self.map_call(func, map, ty, args, at);
        }
        if func == Builtin::Swap {
            let (items, ty) = self.run_argument(args[0], None);
            let [i, j] = [args[1], args[2]].map(|index| self.wanted(index, INT));
            if ty == UNKNOWN || self.p.list_elem(ty).is_none() {
                if ty != UNKNOWN {
                    self.wrong_argument(name, takes, args[0], ty);
                }
                return self.hole(UNKNOWN, at, vec![items, i, j]);
            }
            return self.change_call(func, UNIT, args, vec![items, i, j], at);
        }
        if func == Builtin::WaitByte {
            return self.wait_call(args[0], at);
        }
        if func == Builtin::ByteAt {
            let (text, ty) = self.looked(args[0], Some(TEXT));
            if !matches!(ty, TEXT | UNKNOWN) {
                self.wrong_argument(name, takes, args[0], ty);
            }
            let index = self.wanted(args[1], INT);
            return self.add(TExprKind::Builtin { func, args: vec![text, index] }, INT, at);
        }
        let arg = args[0];
        let want = match func {
            Builtin::Copy => want,
            Builtin::ToFloat => Some(INT),
            Builtin::Sqrt | Builtin::ToInt => Some(FLOAT),
            // They take several types, so no type can be missing: C019 would lead to a
            // value that they do not take either.
            _ if self.source(arg) == "Option.None" => {
                self.report("C003", format!("`{name}` takes {takes}, not `Option.None`"), self.span(arg), None);
                return self.hole(ret, at, vec![]);
            }
            _ => None,
        };
        let (e, ty) = self.looked(arg, want);
        if func == Builtin::Copy && self.is_plain_copy(ty) {
            return e;
        }
        let limited = self.limit_of(ty).is_some();
        let ty = if func == Builtin::Copy { ty } else { self.read_as_int(e, ty) };
        let is_wrong = match func {
            Builtin::Print(_) => {
                let is_wrong = !matches!(ty, INT | FLOAT | BOOL | TEXT | UNKNOWN);
                if self.part != Part::Body {
                    if is_wrong {
                        self.wrong_argument(name, takes, arg, ty);
                    }
                    self.report("C012", format!("a contract cannot call `{name}`, because it has the effect `Console`"), at, None);
                    return self.hole(UNKNOWN, at, vec![e]);
                }
                is_wrong
            }
            Builtin::Len => !matches!(ty, TEXT | UNKNOWN) && !matches!(self.p.types[ty as usize], Ty::Array { .. } | Ty::List { .. } | Ty::Map { .. }),
            Builtin::Sqrt => {
                self.expect(arg, ty, FLOAT);
                false
            }
            // Not a type error for a plain value: it is copied anyway.
            Builtin::Copy => {
                ret = ty;
                if ty != UNKNOWN && !self.p.is_owned(ty) {
                    let text = self.source(arg);
                    self.report("C021", format!("`{text}` is plain, so it is copied"), at, Some("remove `copy`".to_string()));
                }
                false
            }
            Builtin::ToInt if limited => {
                let text = self.source(arg);
                self.report("C003", format!("`{name}` takes {takes}, and `{text}` is a whole number already"), self.span(arg), Some(format!("write `Int({text})`")));
                false
            }
            Builtin::ToFloat | Builtin::ToInt | Builtin::ToText if ty == ret => {
                let message = format!("this is already of type `{}`", self.p.type_name(ty));
                self.report("C003", message, self.span(arg), Some(format!("remove the call of `{name}`")));
                false
            }
            Builtin::ToFloat | Builtin::ToInt => {
                self.expect(arg, ty, if ret == INT { FLOAT } else { INT });
                false
            }
            Builtin::ToText => !matches!(ty, INT | FLOAT | BOOL | UNKNOWN),
            Builtin::Append | Builtin::Push | Builtin::Pop | Builtin::Insert | Builtin::Remove | Builtin::ByteAt | Builtin::Swap | Builtin::WaitByte => unreachable!("they have their own functions"),
            Builtin::Get | Builtin::Has | Builtin::MapInsert | Builtin::MapRemove => unreachable!("they have `map_call`"),
            Builtin::From => unreachable!("it has `limit_call`"),
        };
        if is_wrong {
            self.wrong_argument(name, takes, arg, ty);
        }
        self.add(TExprKind::Builtin { func, args: vec![e] }, ret, at)
    }

    /// `wait_byte(edit left)`. A contract cannot have the word `edit`, so it needs no check here.
    fn wait_call(&mut self, arg: typed::ExprId, at: Span) -> typed::ExprId {
        let is_edit = matches!(self.ast.exprs[arg as usize].kind, ExprKind::Edit(_));
        let (left, ty) = if is_edit { self.as_is(arg, Some(INT)) } else { self.value(arg, Some(INT)) };
        self.expect(arg, ty, INT);
        let func = self.func;
        self.p.funcs[func].waits = true;
        let ret = self.copy_of(OPTION, &[INT], at);
        let ret = self.sized(ret, at);
        self.add(TExprKind::Builtin { func: Builtin::WaitByte, args: vec![left] }, ret, at)
    }

    /// The right form of `swap(edit xs[i], edit xs[j])`, as in Rust and C++.
    fn swap_of_elements(&self, args: &[typed::ExprId]) -> Option<String> {
        let element = |arg: typed::ExprId| {
            let ExprKind::Edit(x) = self.ast.exprs[arg as usize].kind else { return None };
            let ExprKind::Index { base, index } = self.ast.exprs[x as usize].kind else { return None };
            Some((self.source(base), self.source(index)))
        };
        let [a, b] = args else { return None };
        let ((of, i), (other, j)) = (element(*a)?, element(*b)?);
        // A call in the text of the list would run once and not two times.
        (of == other && !of.contains('(')).then(|| format!("swap(edit {of}, {i}, {j})"))
    }

    fn append_call(&mut self, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        let (text, to) = self.value(args[0], Some(TEXT));
        if self.p.list_elem(to).is_some() {
            return self.append_to_list(args, text, to, at);
        }
        if self.p.map_parts(to).is_some() {
            self.wrong_argument("append", "two texts", args[0], to);
            let more = self.values_of_mistake([args[1]]);
            return self.hole(UNKNOWN, at, vec![text, more[0]]);
        }
        self.expect(args[0], to, TEXT);
        let (more, ty) = self.looked(args[1], Some(TEXT));
        if ty == INT && self.is_named_character(args[1]) {
            let fix = format!("write `push({}, {})`", self.source(args[0]), self.source(args[1]));
            self.expect_with(args[1], ty, TEXT, Some(fix));
        } else {
            self.expect(args[1], ty, TEXT);
        }
        self.change_call(Builtin::Append, UNIT, args, vec![text, more], at)
    }

    /// The report for `append(edit xs, x)` on a list of the type `ty`. `list` is its first
    /// argument, checked.
    fn append_to_list(&mut self, args: &[typed::ExprId], list: typed::ExprId, ty: TyId, at: Span) -> typed::ExprId {
        let elem = self.p.list_elem(ty).expect("a list");
        let is_list = matches!(self.ast.exprs[args[1] as usize].kind, ExprKind::List { .. } | ExprKind::ListRepeat { .. });
        let (more, got) = self.value(args[1], Some(if is_list { ty } else { elem }));
        let to = self.source(args[0]);
        let to = if to.starts_with("edit ") { to } else { format!("edit {to}") };
        let is_owned = self.p.is_owned(elem);
        let kept = |x: String, is_place: bool| if is_owned && is_place { format!("copy({x})") } else { x };
        let is_many = self.p.list_elem(got) == Some(elem) || matches!(self.p.types.get(got as usize), Some(Ty::Array { elem: x, .. }) if *x == elem);
        let fix = if is_many {
            // The loop only looks at the elements, so `take` has nothing to do there.
            let source = match self.ast.exprs[args[1] as usize].kind {
                ExprKind::Take(x) => x,
                _ => args[1],
            };
            let is_place = place_name(self.ast, source);
            let (start, items) = if is_place {
                (String::new(), self.source(source))
            } else {
                let items = self.new_name("items");
                (format!("`let {items} = {};` and ", self.source(source)), items)
            };
            let i = self.new_name("i");
            format!("write {start}`for {i} in 0..len({items}) {{ push({to}, {}); }}`", kept(format!("{items}[{i}]"), true))
        } else {
            format!("write `push({to}, {})`", kept(self.source(args[1]), place_name(self.ast, args[1])))
        };
        self.report("C003", format!("`append` takes two texts, not `{}`", self.p.type_name(ty)), self.span(args[0]), Some(fix));
        self.hole(UNKNOWN, at, vec![list, more])
    }

    /// The functions that change the length of a list. `push` also works on a text.
    fn list_call(&mut self, func: Builtin, name: &str, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        let (items, ty) = self.value(args[0], None);
        if func == Builtin::Push && matches!(ty, TEXT | UNKNOWN) {
            return self.push_character(items, ty, args, at);
        }
        if self.p.map_parts(ty).is_some() {
            match func {
                Builtin::Insert => return self.map_call(Builtin::MapInsert, items, ty, args, at),
                Builtin::Remove => return self.map_call(Builtin::MapRemove, items, ty, args, at),
                _ => {}
            }
        }
        let Some(elem) = self.p.list_elem(ty) else {
            let mut inside = vec![items];
            inside.extend(self.values_of_mistake(args[1..].iter().copied()));
            if ty != UNKNOWN {
                let takes = match func {
                    Builtin::Push => "a list or a text first",
                    Builtin::Insert | Builtin::Remove => "a list or a map first",
                    _ => "a list",
                };
                self.wrong_argument(name, takes, args[0], ty);
            }
            return self.hole(UNKNOWN, at, inside);
        };
        let mut values = vec![items];
        let mut index = None;
        if matches!(func, Builtin::Insert | Builtin::Remove) {
            let (i, got) = self.value(args[1], Some(INT));
            values.push(i);
            index = Some(got);
        }
        if let (Builtin::Push | Builtin::Insert, Some(value)) = (func, args.last()) {
            let (e, got) = self.value(*value, Some(elem));
            values.push(e);
            // One report, because a conversion of each argument compiles and does something else.
            if index == Some(elem) && got == INT && elem != INT {
                let fix = format!("write `{name}({}, {}, {})`", self.source(args[0]), self.source(args[2]), self.source(args[1]));
                self.report("C003", format!("`{name}` takes the index before the element"), at, Some(fix));
                return self.hole(UNKNOWN, at, values);
            }
            if let Some(ty) = index {
                self.expect(args[1], ty, INT);
            }
            self.expect_kept(*value, e, got, elem);
        } else if let Some(ty) = index {
            self.expect(args[1], ty, INT);
        }
        let ret = match func {
            Builtin::Pop => {
                let ty = self.copy_of(OPTION, &[elem], at);
                self.sized(ty, at)
            }
            Builtin::Remove => elem,
            _ => UNIT,
        };
        if ret == UNKNOWN {
            return self.hole(UNKNOWN, at, values);
        }
        self.change_call(func, ret, args, values, at)
    }

    /// `get`, `has`, `insert` and `remove` on a map. `map` is the first argument, checked, and
    /// `ty` its type.
    fn map_call(&mut self, func: Builtin, map: typed::ExprId, ty: TyId, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        let mut values = vec![map];
        let Some((key, value)) = self.p.map_parts(ty) else {
            values.extend(self.values_of_mistake(args[1..].iter().copied()));
            if ty != UNKNOWN {
                self.wrong_argument(builtin_name(func), "a map first", args[0], ty);
            }
            return self.hole(UNKNOWN, at, values);
        };
        if func == Builtin::MapInsert {
            for (arg, want) in args[1..].iter().zip([key, value]) {
                let (e, got) = self.value(*arg, Some(want));
                values.push(e);
                self.expect_kept(*arg, e, got, want);
            }
        } else {
            let (e, got) = self.looked(args[1], Some(key));
            values.push(e);
            self.expect(args[1], got, key);
        }
        let ret = match func {
            Builtin::MapInsert => UNIT,
            Builtin::Has => BOOL,
            _ => {
                let ty = self.copy_of(OPTION, &[value], at);
                self.sized(ty, at)
            }
        };
        if ret == UNKNOWN {
            return self.hole(UNKNOWN, at, values);
        }
        if matches!(func, Builtin::Get | Builtin::Has) {
            return self.add(TExprKind::Builtin { func, args: values }, ret, at);
        }
        self.change_call(func, ret, args, values, at)
    }

    /// `push(edit text, c)`. Whether `c` is the number of a character is known only when the
    /// program runs (R010).
    fn push_character(&mut self, text: typed::ExprId, ty: TyId, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        // Without the type of the first argument, nobody knows what the second one must be.
        let (c, got) = self.value(args[1], Some(if ty == TEXT { INT } else { UNKNOWN }));
        if ty == UNKNOWN {
            return self.hole(UNKNOWN, at, vec![text, c]);
        }
        match self.convert(args[1], got, INT) {
            // A text that is no literal of one character.
            None if got == TEXT && ty == TEXT => {
                let fix = format!("write `append({}, {})`", self.source(args[0]), self.source(args[1]));
                self.expect_with(args[1], got, INT, Some(fix));
                // `append` only looks at the text, so a report about its owner would be wrong.
                return self.hole(UNKNOWN, at, vec![text, c]);
            }
            _ => self.expect(args[1], got, INT),
        }
        self.change_call(Builtin::Push, UNIT, args, vec![text, c], at)
    }

    /// The call of a function that changes its first argument.
    fn change_call(&mut self, func: Builtin, ret: TyId, args: &[typed::ExprId], values: Vec<typed::ExprId>, at: Span) -> typed::ExprId {
        if matches!(self.part, Part::Requires | Part::Ensures) {
            self.no_change(builtin_name(func), args[0], at);
            return self.hole(UNKNOWN, at, values);
        }
        self.add(TExprKind::Builtin { func, args: values }, ret, at)
    }

    /// C012 for a call in a contract that changes the argument `arg`. An argument with
    /// `edit` has its report already.
    pub(crate) fn no_change(&mut self, name: &str, arg: typed::ExprId, at: Span) {
        if !matches!(self.ast.exprs[arg as usize].kind, ExprKind::Edit(_)) {
            self.report("C012", format!("a contract cannot call `{name}`, because it changes `{}`", self.source(arg)), at, None);
        }
    }

    fn wrong_argument(&mut self, name: &str, takes: &str, arg: typed::ExprId, ty: TyId) {
        // Only when the function takes the value inside.
        let inner = self.inside_option(ty).filter(|inner| match name {
            "len" => *inner == TEXT || matches!(self.p.types[*inner as usize], Ty::Array { .. } | Ty::List { .. } | Ty::Map { .. }),
            "byte_at" => *inner == TEXT,
            "get" | "has" => self.p.map_parts(*inner).is_some(),
            // The text inside a value that `match` took apart is no longer in the variable.
            "push" | "pop" | "insert" | "remove" | "swap" | "append" => false,
            "to_text" => matches!(*inner, INT | FLOAT | BOOL),
            _ => matches!(*inner, INT | FLOAT | BOOL | TEXT),
        });
        let mut fix = inner.map(|inner| self.unwrapped(arg, inner));
        if matches!((name, &self.p.types[ty as usize]), ("push" | "pop" | "insert" | "remove", Ty::Array { .. })) {
            fix = Some("an array keeps its length: make it a list, such as `list [1, 2]`".to_string());
        }
        if self.p.map_parts(ty).is_some() {
            let map = match self.ast.exprs[arg as usize].kind {
                ExprKind::Edit(x) => self.source(x),
                _ => self.source(arg),
            };
            fix = match name {
                "push" | "append" => Some(format!("write `insert(edit {map}, key, value)`")),
                "pop" => Some(format!("write `remove(edit {map}, key)`")),
                _ => fix,
            };
        }
        if name == "has" && self.p.elem(ty).is_some() {
            fix = Some("compare each element in a loop".to_string());
        }
        if name == "get" && self.p.elem(ty).is_some() {
            let items = self.source(arg);
            fix = Some(format!("write `{items}[i]`, after a check that the index `i` is less than `len({items})`"));
        }
        if matches!(name, "print" | "write" | "print_error" | "to_text") {
            if let Some(param) = self.type_param_in(ty) {
                fix = Some(format!("`{param}` can be any type: let the caller make the text and pass it as another parameter, such as `read shown: Text`"));
            }
        }
        self.report("C003", format!("`{name}` takes {takes}, not `{}`", self.p.type_name(ty)), self.span(arg), fix);
    }
}
