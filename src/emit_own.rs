// The part of the C output that owns memory: how a value is freed, copied and looked
// at, and the list of temporaries that must be freed.
//
// Called by: `emit_c.rs`. The functions are methods of its `Emitter`.
// Depends on: `typed.rs`, and the parts "memory" and "text" of `runtime/vet_rt.h`.
//
// Who frees what:
// - Variables: `own.rs` has decided it, and the tree holds the lists. `frees` writes one.
// - Temporaries: `Emitter::alive` holds each owned one that has a value, in the order
//   in which they were made. `value` adds a value that a call or an operation made, or
//   that `take` moved out of a variable. A position that keeps the value removes it
//   with `given`. The end of the statement frees what is left with `free_down_to`.
// - A way out of a function frees everything in `alive`, also what belongs to a `match`
//   or `for` around it, and `break` and `continue` free what the loop body made. The
//   list itself stays, because the code after it belongs to another way.
//
// Constraints:
// - A plain result must be ready before the first free, or it could read freed memory.
//   Today no plain value is inside an owned one, and `len` always makes a temporary.
//   With owned structs and lists, a path such as `s.i` needs a temporary here.
// - Only this file and `Emitter::type_name` know how an owned type looks in C.

use crate::emit_c::{sized, Emitter};
use crate::lexer::Span;
use crate::typed::*;

impl Emitter<'_> {
    /// The C type for looking at an owned value.
    pub(crate) fn look_type(&self, ty: TyId) -> &'static str {
        match self.p.types[ty as usize] {
            Ty::Text => "vet_str",
            _ => unreachable!("only a text is owned"),
        }
    }

    /// Looks at the owned value in a C place.
    pub(crate) fn look_at(&self, ty: TyId, place: &str) -> String {
        match self.p.types[ty as usize] {
            Ty::Text => format!("vet_look({place})"),
            _ => unreachable!("only a text is owned"),
        }
    }

    /// Looks at an owned variable. A `read` parameter is already a look.
    pub(crate) fn look_at_local(&mut self, l: LocalId) -> String {
        let local = &self.p.funcs[self.func as usize].locals[l as usize];
        let place = self.local(l);
        if local.hold == Hold::Look { place } else { self.look_at(local.ty, &place) }
    }

    /// Writes the code for an owned expression in a position that only looks. A value
    /// that is made here stays in `alive`.
    pub(crate) fn look(&mut self, id: ExprId) -> String {
        let e = &self.p.exprs[id as usize];
        match &e.kind {
            TExprKind::Local(l) => self.look_at_local(*l),
            TExprKind::Text(text) => format!("(vet_str){{{}}}", sized(text)),
            _ => {
                let value = self.value(id);
                self.look_at(e.ty, &value)
            }
        }
    }

    /// The statement that frees the value in a C place.
    pub(crate) fn free_value(&mut self, ty: TyId, place: &str) {
        match self.p.types[ty as usize] {
            Ty::Text => self.line(&format!("vet_free_text({place});")),
            _ => unreachable!("only a text is owned"),
        }
    }

    /// A C expression with a copy of the value that `looked` looks at.
    pub(crate) fn copy_value(&mut self, ty: TyId, looked: &str, at: Span) -> String {
        let site = self.memory_site(at);
        match self.p.types[ty as usize] {
            Ty::Text => format!("vet_copy_text({looked}, {site})"),
            _ => unreachable!("only a text is owned"),
        }
    }

    /// `to_text` of a plain value.
    pub(crate) fn to_text(&mut self, ty: TyId, value: &str, at: Span) -> String {
        match ty {
            BOOL => format!("vet_bool_to_text({value})"),
            _ => {
                let site = self.memory_site(at);
                format!("vet_{}_to_text({value}, {site})", if ty == INT { "int" } else { "float" })
            }
        }
    }

    /// Only native programs can have this bug: the interpreter stops at its step limit
    /// long before.
    fn memory_site(&mut self, at: Span) -> String {
        let head = self.head("R008", "the program needs more memory than it can get".to_string(), at);
        let blame = self.blame();
        self.site(&head, ["", ""], &blame)
    }

    /// Frees variables, as `own.rs` decided.
    pub(crate) fn frees(&mut self, paths: &[OwnPath]) {
        for path in paths {
            let ty = self.p.funcs[self.func as usize].locals[path.local as usize].ty;
            let place = self.local(path.local);
            self.free_value(ty, &place);
        }
    }

    /// A new temporary for an owned value.
    pub(crate) fn owned_temp(&mut self, ty: TyId, value: &str) -> String {
        let name = self.temp(ty, value);
        self.alive.push((ty, name.clone()));
        name
    }

    /// Something keeps the value now, so it is no temporary any more. A literal never
    /// was one.
    pub(crate) fn given(&mut self, place: &str) {
        if let Some(i) = self.alive.iter().rposition(|(_, p)| p == place) {
            self.alive.remove(i);
        }
    }

    /// Writes the frees of all temporaries after the first `height` ones, which stay
    /// alive for the code that comes next.
    pub(crate) fn free_above(&mut self, height: usize) {
        for (ty, place) in self.alive[height..].to_vec() {
            self.free_value(ty, &place);
        }
    }

    /// The same at the end of a statement or a case: they are gone after it.
    pub(crate) fn free_down_to(&mut self, height: usize) {
        self.free_above(height);
        self.alive.truncate(height);
    }
}
