// Built-in functions: their names and signatures in one table, and the checks of a
// call of one of them.
//
// Called by: `types.rs`, which asks whether a name is reserved and hands over each
// call of a built-in function. `own.rs` uses `builtin_name` in its messages,
// and `parser.rs` reads `FUNC_NAMES` for its fixes.
// Depends on: `Checker` of `types.rs`, `typed.rs` (the result).
//
// Constraints:
// - C012 for `print` is found here and not in `rules.rs`, see `types.rs`.
// - No function here keeps an argument: each looks at it, and `append` and `push` change
//   their first one. `own.rs` checks the words with `Builtin::holds`.

use crate::ast::ExprKind;
use crate::lexer::Span;
use crate::typed::{self, *};
use crate::types::{plural, Checker, Part};

/// All reserved names, also of functions that this version does not have yet. So a
/// program needs no other names when they come.
pub(crate) const FUNC_NAMES: [&str; 14] = [
    "print", "len", "sqrt", "to_float", "to_int", "copy", "push", "pop", "insert", "remove", "append", "byte_at", "to_text", "swap",
];

/// Name, function, result type, and what the argument can be, for messages. The
/// result of `copy` has the type of its argument, so its entry here is not used.
/// `Builtin::holds` has the number of arguments and the word for each.
const TABLE: [(&str, Builtin, TyId, &str); 10] = [
    ("print", Builtin::Print, UNIT, "an `Int`, a `Float`, a `Bool` or a text"),
    ("len", Builtin::Len, INT, "an array or a text"),
    ("sqrt", Builtin::Sqrt, FLOAT, "a `Float`"),
    ("to_float", Builtin::ToFloat, FLOAT, "an `Int`"),
    ("to_int", Builtin::ToInt, INT, "a `Float`"),
    ("copy", Builtin::Copy, UNKNOWN, "a text, or a value with a text inside"),
    ("to_text", Builtin::ToText, TEXT, "an `Int`, a `Float` or a `Bool`"),
    ("append", Builtin::Append, UNIT, "two texts"),
    ("push", Builtin::Push, UNIT, "a text first"),
    ("byte_at", Builtin::ByteAt, INT, "a text first"),
];

/// `None` also for a reserved name whose function does not exist yet.
pub(crate) fn builtin(name: &str) -> Option<Builtin> {
    TABLE.iter().find(|row| row.0 == name).map(|row| row.1)
}

pub(crate) fn builtin_name(func: Builtin) -> &'static str {
    TABLE.iter().find(|row| row.1 == func).expect("each function has a row").0
}

impl Checker<'_> {
    /// `want` is the type that the position of the call has, which only `copy` can use.
    pub(crate) fn builtin_call(&mut self, func: Builtin, name: &str, args: &[typed::ExprId], at: Span, want: Option<TyId>) -> typed::ExprId {
        let (_, _, mut ret, takes) = *TABLE.iter().find(|row| row.1 == func).expect("each function has a row");
        let wanted = func.holds().len();
        if args.len() != wanted {
            let inside = self.values_of_mistake(args.iter().copied());
            let fix = match func {
                Builtin::Append => Some("write `append(edit text, more)`".to_string()),
                Builtin::Push => Some("write `push(edit text, c)`".to_string()),
                Builtin::ByteAt => Some("write `byte_at(text, i)`".to_string()),
                _ => None,
            };
            self.report("C003", format!("`{name}` takes {}, found {}", plural(wanted, "argument"), args.len()), at, fix);
            return self.hole(UNKNOWN, at, inside);
        }
        if func == Builtin::Append {
            return self.append_call(args, at);
        }
        if func == Builtin::Push {
            return self.push_call(args, at);
        }
        if func == Builtin::ByteAt {
            let (text, ty) = self.value(args[0], Some(TEXT));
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
        let (e, ty) = self.value(arg, want);
        let is_wrong = match func {
            Builtin::Print => {
                let is_wrong = !matches!(ty, INT | FLOAT | BOOL | TEXT | UNKNOWN);
                if self.part != Part::Body {
                    if is_wrong {
                        self.wrong_argument(name, takes, arg, ty);
                    }
                    self.report("C012", "a contract cannot call `print`, because it has the effect `Console`".to_string(), at, None);
                    return self.hole(UNKNOWN, at, vec![e]);
                }
                is_wrong
            }
            Builtin::Len => !matches!(ty, TEXT | UNKNOWN) && !matches!(self.p.types[ty as usize], Ty::Array { .. }),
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
            Builtin::Append | Builtin::Push | Builtin::ByteAt => unreachable!("they have two arguments"),
        };
        if is_wrong {
            self.wrong_argument(name, takes, arg, ty);
        }
        self.add(TExprKind::Builtin { func, args: vec![e] }, ret, at)
    }

    fn append_call(&mut self, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        let text = self.wanted(args[0], TEXT);
        let (more, ty) = self.value(args[1], Some(TEXT));
        if ty == INT && self.is_character_in_a_loop(args[1]) {
            let fix = format!("write `push({}, {})`", self.source(args[0]), self.source(args[1]));
            self.expect_with(args[1], ty, TEXT, Some(fix));
        } else {
            self.expect(args[1], ty, TEXT);
        }
        self.change_call(Builtin::Append, args, vec![text, more], at)
    }

    /// `push(edit text, c)`. Whether `c` is the number of a character is known only when the
    /// program runs (R010).
    fn push_call(&mut self, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        let (text, ty) = self.value(args[0], Some(TEXT));
        if !matches!(ty, TEXT | UNKNOWN) {
            self.wrong_argument("push", "a text first", args[0], ty);
        }
        let (c, got) = self.value(args[1], Some(INT));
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
        self.change_call(Builtin::Push, args, vec![text, c], at)
    }

    /// The call of a function that changes its first argument and gives no value.
    fn change_call(&mut self, func: Builtin, args: &[typed::ExprId], values: Vec<typed::ExprId>, at: Span) -> typed::ExprId {
        if matches!(self.part, Part::Requires | Part::Ensures) {
            self.no_change(builtin_name(func), args[0], at);
            return self.hole(UNKNOWN, at, values);
        }
        self.add(TExprKind::Builtin { func, args: values }, UNIT, at)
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
        let fix = self.inside_option(ty).filter(|inner| match name {
            "len" => *inner == TEXT || matches!(self.p.types[*inner as usize], Ty::Array { .. }),
            "byte_at" => *inner == TEXT,
            // The text inside a value that `match` took apart is no longer in the variable.
            "push" => false,
            "to_text" => matches!(*inner, INT | FLOAT | BOOL),
            _ => matches!(*inner, INT | FLOAT | BOOL | TEXT),
        });
        let fix = fix.map(|inner| self.unwrapped(arg, inner));
        self.report("C003", format!("`{name}` takes {takes}, not `{}`", self.p.type_name(ty)), self.span(arg), fix);
    }
}
