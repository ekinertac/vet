// Built-in functions: their names, and the checks of a call of one of them.
//
// Called by: `types.rs`, which asks whether a name is reserved and hands over each
// call of a built-in function.
// Depends on: `Checker` of `types.rs`, `typed.rs` (the result).
//
// Constraints:
// - C012 for `print` is found here and not in `rules.rs`, see `types.rs`.

use crate::ast::ExprKind;
use crate::lexer::Span;
use crate::typed::{self, *};
use crate::types::{Checker, Part};

/// All reserved names, also of functions that this version does not have yet. So a
/// program needs no other names when they come.
pub(crate) const FUNC_NAMES: [&str; 14] = [
    "print", "len", "sqrt", "to_float", "to_int", "copy", "push", "pop", "insert", "remove", "append", "byte_at", "to_text", "swap",
];

/// `None` also for a reserved name whose function does not exist yet.
pub(crate) fn builtin(name: &str) -> Option<Builtin> {
    Some(match name {
        "print" => Builtin::Print,
        "len" => Builtin::Len,
        "sqrt" => Builtin::Sqrt,
        "to_float" => Builtin::ToFloat,
        "to_int" => Builtin::ToInt,
        _ => return None,
    })
}

impl Checker<'_> {
    pub(crate) fn builtin_call(&mut self, func: Builtin, name: &str, args: &[typed::ExprId], at: Span) -> typed::ExprId {
        let ret = match func {
            Builtin::Print => UNIT,
            Builtin::Len | Builtin::ToInt => INT,
            Builtin::Sqrt | Builtin::ToFloat => FLOAT,
        };
        let [arg] = args else {
            let mut inside = vec![];
            for a in args {
                if !matches!(self.ast.exprs[*a as usize].kind, ExprKind::Text(_)) {
                    inside.push(self.value(*a).0);
                }
            }
            self.report("C003", format!("`{name}` takes 1 argument, found {}", args.len()), at, None);
            return self.hole(UNKNOWN, at, inside);
        };
        let arg = *arg;
        let (e, ty) = match &self.ast.exprs[arg as usize].kind {
            ExprKind::Text(t) if func == Builtin::Print => (self.add(TExprKind::Text(t.clone()), TEXT, self.span(arg)), TEXT),
            _ => self.value(arg),
        };
        match func {
            Builtin::Print => {
                if !matches!(ty, INT | FLOAT | BOOL | TEXT | UNKNOWN) {
                    let message = format!("`print` takes an `Int`, a `Float`, a `Bool` or a text, not `{}`", self.p.type_name(ty));
                    self.report("C003", message, self.span(arg), None);
                }
                if self.part != Part::Body {
                    self.report("C012", "a contract cannot call `print`, because it has the effect `Console`".to_string(), at, None);
                    return self.hole(UNKNOWN, at, vec![e]);
                }
            }
            Builtin::Len => {
                if ty != UNKNOWN && !matches!(self.p.types[ty as usize], Ty::Array { .. }) {
                    self.report("C003", format!("`len` takes an array, not `{}`", self.p.type_name(ty)), self.span(arg), None);
                }
            }
            Builtin::Sqrt => self.expect(arg, ty, FLOAT),
            Builtin::ToFloat | Builtin::ToInt => {
                if ty == ret {
                    let message = format!("this is already of type `{}`", self.p.type_name(ty));
                    self.report("C003", message, self.span(arg), Some(format!("remove the call of `{name}`")));
                } else {
                    self.expect(arg, ty, if ret == INT { FLOAT } else { INT });
                }
            }
        }
        self.add(TExprKind::Builtin { func, args: vec![e] }, ret, at)
    }
}
