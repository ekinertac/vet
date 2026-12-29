// Built-in functions: their names and signatures in one table, and the checks of a
// call of one of them.
//
// Called by: `types.rs`, which asks whether a name is reserved and hands over each
// call of a built-in function. `own.rs` uses `builtin_name` in its messages.
// Depends on: `Checker` of `types.rs`, `typed.rs` (the result).
//
// Constraints:
// - C012 for `print` is found here and not in `rules.rs`, see `types.rs`.
// - All functions here only look at their argument. `own.rs` relies on it.

use crate::lexer::Span;
use crate::typed::{self, *};
use crate::types::{Checker, Part};

/// All reserved names, also of functions that this version does not have yet. So a
/// program needs no other names when they come.
pub(crate) const FUNC_NAMES: [&str; 14] = [
    "print", "len", "sqrt", "to_float", "to_int", "copy", "push", "pop", "insert", "remove", "append", "byte_at", "to_text", "swap",
];

/// Name, function, result type, and what the argument can be, for messages. The
/// result of `copy` has the type of its argument, so its entry here is not used.
const TABLE: [(&str, Builtin, TyId, &str); 7] = [
    ("print", Builtin::Print, UNIT, "an `Int`, a `Float`, a `Bool` or a text"),
    ("len", Builtin::Len, INT, "an array or a text"),
    ("sqrt", Builtin::Sqrt, FLOAT, "a `Float`"),
    ("to_float", Builtin::ToFloat, FLOAT, "an `Int`"),
    ("to_int", Builtin::ToInt, INT, "a `Float`"),
    ("copy", Builtin::Copy, UNKNOWN, "a text, or a value with a text inside"),
    ("to_text", Builtin::ToText, TEXT, "an `Int`, a `Float` or a `Bool`"),
];

/// `None` also for a reserved name whose function does not exist yet.
pub(crate) fn builtin(name: &str) -> Option<Builtin> {
    TABLE.iter().find(|row| row.0 == name).map(|row| row.1)
}

pub(crate) fn builtin_name(func: Builtin) -> &'static str {
    TABLE.iter().find(|row| row.1 == func).expect("each function has a row").0
}

impl Checker<'_> {
    pub(crate) fn builtin_call(&mut self, func: Builtin, name: &str, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        let (_, _, mut ret, takes) = *TABLE.iter().find(|row| row.1 == func).expect("each function has a row");
        let [arg] = *args else {
            let inside = args.iter().map(|a| self.value(*a).0).collect();
            self.report("C003", format!("`{name}` takes 1 argument, found {}", args.len()), at, None);
            return self.hole(UNKNOWN, at, inside);
        };
        let (e, ty) = self.value(arg);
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
        };
        if is_wrong {
            self.wrong_argument(name, takes, arg, ty);
        }
        self.add(TExprKind::Builtin { func, args: vec![e] }, ret, at)
    }

    fn wrong_argument(&mut self, name: &str, takes: &str, arg: typed::ExprId, ty: TyId) {
        self.report("C003", format!("`{name}` takes {takes}, not `{}`", self.p.type_name(ty)), self.span(arg), None);
    }
}
