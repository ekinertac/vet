// Functions with type parameters, such as `fn exchange<T>(edit a: T, edit b: T)`: which
// types a call gives to `T`, and the copy of the function that the program runs for them.
//
// Called by: `types.rs`, for the signatures, for each call and for the second round. This is
// a part of the type checker that has its own file, as `infer.rs` for types with type
// parameters, which it uses. Depends on: `typed.rs` (`Func::type_args`, `Program::declared`).
//
// Constraints:
// - A program with such a function is checked in two rounds. In the first one `T` is a type
//   that nobody knows and that counts as owned. All reports come from this round, so they
//   are the same for each caller, and a function that nobody calls has them too. The second
//   round checks the same tree again with real types and builds the program that runs.
//   A program without such a function has only the first round.
// - In the second round `T` can be plain. Then `take` and `copy` in the body mean what a
//   plain value does anyway, a copy (`is_plain_copy`), so the later stages never see them.
//   Only a type that is too large can be a mistake here. Each other report would be about a
//   body that the first round accepted, so it is a mistake of the compiler.
// - Each call compares its arguments with the signature as it is written, in both rounds. So
//   the second round finds the types of a call in the same way as the first one.
// - A copy gets its number when the first call asks for it, and its body later, from a list.
//   So the depth of the calls does not matter here. `check_endless` has refused each program
//   whose list would not end.
// - The parameters of two functions with the same name and place are the same `Ty::Param`.
//   So a type with a parameter of the called function must never be seen in the caller.

use crate::ast::FnDecl;
use crate::infer::{matches, MAX_COPIES};
use crate::lexer::Span;
use crate::typed::*;
use crate::types::Checker;
use std::collections::{HashMap, HashSet};

/// What the checker knows about functions with type parameters.
#[derive(Default)]
pub(crate) struct Copies {
    pub(crate) is_second_round: bool,
    /// By the number of the declared function.
    signatures: HashMap<u32, Signature>,
    /// The number in `Program::funcs` for a declared function and its types. Not for `Int`
    /// alone, because this copy is the declared function.
    numbers: HashMap<(u32, Vec<TyId>), u32>,
    /// Where each copy after `Program::declared` comes from.
    asked: Vec<Asked>,
    /// How types go from function to function, for `check_endless`.
    steps: Vec<Step>,
    /// The report of the second round is complete.
    is_blamed: bool,
}

/// A signature as it is written, with `Ty::Param` where a parameter stands.
#[derive(Clone, Default)]
struct Signature {
    count: usize,
    params: Vec<Local>,
    ret: TyId,
    /// A type parameter has a report, so the calls have none.
    is_refused: bool,
}

/// The first call that needs a copy.
struct Asked {
    declared: u32,
    by: u32,
    at: Span,
}

/// A parameter of a function: the number of the function, and its place.
type ParamOf = (u32, u32);

/// A call that gives a type with the parameter `from` to the parameter `to`.
struct Step {
    from: ParamOf,
    to: ParamOf,
    /// The type is more than the parameter alone, such as `List<T>`.
    grows: bool,
    at: Span,
}

impl<'a> Checker<'a> {
    // ------------------------------------------------------------ signatures

    /// Makes the type parameters of the function `n` known while its signature is read.
    pub(crate) fn read_params_of_function(&mut self, n: u32, f: &'a FnDecl) {
        self.type_params.clear();
        let (Some(first), Some(last)) = (f.type_params.first(), f.type_params.last()) else { return };
        let is_main = f.name.name == "main";
        let mut is_refused = is_main;
        for (place, p) in f.type_params.iter().enumerate() {
            if let Some(message) = self.taken_for_param(&p.name) {
                is_refused = true;
                self.report("C010", message, p.span, Some("choose another name".to_string()));
                // Nobody knows which of the two a place with this name means.
                self.type_params.push((&p.name, UNKNOWN));
                continue;
            }
            if !is_main && !f.params.iter().any(|x| self.names_type(x.ty, &p.name)) {
                is_refused = true;
                if !f.params.iter().any(|x| self.needs_types(x.ty)) {
                    self.no_parameter_uses(f, &p.name, p.span);
                }
            }
            let ty = self.param_type(&p.name, place as u32, true);
            self.type_params.push((&p.name, ty));
        }
        if is_main {
            let names: Vec<&str> = f.type_params.iter().map(|p| p.name.as_str()).collect();
            let at = Span { start: first.span.start, end: last.span.end };
            self.report("C015", "`main` cannot have type parameters".to_string(), at, Some(format!("remove `<{}>`", names.join(", "))));
        }
        self.copies_of_functions.signatures.insert(n, Signature { count: f.type_params.len(), is_refused, ..Signature::default() });
    }

    /// The report for a type that no argument can give. Without a type between `<` and `>`,
    /// the function must have another type in each place where the name stands, and only the
    /// writer knows it.
    fn no_parameter_uses(&mut self, f: &FnDecl, name: &str, at: Span) {
        let text = self.source_of(f.span);
        let is_only_declared = text.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|word| *word == name).count() == 1;
        let fix = if is_only_declared {
            format!("{}, or use `{name}` as the type of a parameter", Self::without_param(&f.type_params, name))
        } else {
            format!("a call never names types, so `{name}` must follow from an argument: use `{name}` as the type of a parameter, or write the right type for each `{name}` and remove `<{name}>`")
        };
        self.report("C019", format!("no parameter of `{}` uses the type parameter `{name}`", f.name.name), at, Some(fix));
    }

    /// Keeps the signature that a call compares its arguments with.
    pub(crate) fn keep_signature(&mut self, n: u32) {
        let func = &self.p.funcs[n as usize];
        if let Some(signature) = self.copies_of_functions.signatures.get_mut(&n) {
            signature.params.clone_from(&func.params);
            signature.ret = func.ret;
        }
    }

    /// Gives each declared function with type parameters the type `Int` for all of them.
    /// `vet check` runs this copy: the body can only move and copy a `T`, so another type
    /// would show the same bugs.
    pub(crate) fn declare_with_int(&mut self) {
        for n in 0..self.p.declared {
            if let Some(signature) = self.copies_of_functions.signatures.get(&n) {
                let types = vec![INT; signature.count];
                let at = self.p.funcs[n as usize].span;
                self.p.funcs[n as usize] = self.copy_with(n, types, at);
                self.blame_call(n);
            }
        }
    }

    // ------------------------------------------------------------ calls

    pub(crate) fn has_type_params(&self, func: u32) -> bool {
        self.copies_of_functions.signatures.contains_key(&func)
    }

    /// The name of a type parameter that this type of the first round holds.
    pub(crate) fn type_param_in(&self, ty: TyId) -> Option<String> {
        if !*self.open.get(ty as usize)? {
            return None;
        }
        self.p.params_in(ty).first().map(|i| self.p.params[*i as usize].name.clone())
    }

    /// Whether `take` and `copy` of a value with this type stand in a copy for a plain type,
    /// so that they mean nothing.
    pub(crate) fn is_plain_copy(&self, ty: TyId) -> bool {
        self.copies_of_functions.is_second_round && !self.type_params.is_empty() && !self.p.is_owned(ty)
    }

    /// The arguments of a call of the declared function `f`, one for each parameter, and
    /// the copy that it calls with its result. The arguments fix the types from the left to
    /// the right. `None` if they cannot, after a report.
    pub(crate) fn call_with_types(&mut self, f: u32, args: &[ExprId], at: Span, want: Option<TyId>) -> (Vec<(ExprId, TyId)>, Option<(u32, TyId)>) {
        let signature = self.copies_of_functions.signatures[&f].clone();
        if signature.is_refused {
            let values = self.values_of_mistake(args.iter().copied());
            return (values.into_iter().map(|e| (e, UNKNOWN)).collect(), None);
        }
        let mut hidden = want.filter(|ty| *ty == UNKNOWN);
        // What the position wants gives a type to a value such as `list []`. It decides
        // nothing, because the arguments do.
        let mut hint = vec![None; signature.count];
        if want.is_some_and(|ty| ty != UNKNOWN && !matches(&self.p, signature.ret, ty, &mut hint)) {
            hint = vec![None; signature.count];
        }
        let mut known = vec![None; signature.count];
        let mut values = vec![];
        for (n, (arg, p)) in args.iter().zip(&signature.params).enumerate() {
            if *self.open.get(p.ty as usize).unwrap_or(&false) {
                let earlier = signature.params[..n].iter().position(|before| before.ty == p.ty);
                self.typed_by = Some(earlier.map(|i| args[i]));
            } else {
                self.typed_by = None;
            }
            let whole = self.substitute(p.ty, &known, at);
            let guess: Vec<Option<TyId>> = known.iter().zip(&hint).map(|(known, hint)| known.or(*hint)).collect();
            let wish = whole.or_else(|| self.substitute(p.ty, &guess, at)).or(hidden);
            let (e, got) = self.value(*arg, wish);
            values.push((e, got));
            // This one could fix the type of a later `list []`, so that has no report.
            if got == UNKNOWN {
                hidden = Some(UNKNOWN);
            }
            let (reports, before) = (self.reports.len(), known.clone());
            let looks = p.hold == Hold::Look;
            match whole {
                Some(ty) => self.expect_argument(*arg, e, got, ty, looks),
                None => self.infer_from(*arg, e, p.ty, &mut known, looks),
            }
            if self.reports.len() > reports {
                self.name_earlier_types(p.ty, &before);
            }
        }
        self.typed_by = None;
        let Some(types) = known.into_iter().collect::<Option<Vec<TyId>>>().filter(|types| !types.contains(&UNKNOWN)) else { return (values, None) };
        self.note_steps(f, &types, at);
        let known: Vec<Option<TyId>> = types.iter().map(|ty| Some(*ty)).collect();
        let ret = self.substitute(signature.ret, &known, at).unwrap_or(UNKNOWN);
        let reports = self.reports.len();
        let ret = self.sized(ret, at);
        if self.reports.len() > reports {
            let refused = self.refused_types(f, &types);
            self.reports[reports].message.insert_str(0, &refused);
        }
        let callee = if self.copies_of_functions.is_second_round { self.copy_of_function(f, types, at) } else { f };
        (values, Some((callee, ret)))
    }

    /// Says in the last report, which is about an argument, which types in the type `wanted`
    /// of its parameter the arguments before it have fixed.
    fn name_earlier_types(&mut self, wanted: TyId, known: &[Option<TyId>]) {
        let names: Vec<String> = self.p.params_in(wanted).into_iter().filter_map(|i| {
            let ty = known[self.p.params[i as usize].place as usize]?;
            Some(format!("`{}` = `{}`", self.p.params[i as usize].name, self.p.type_name(ty)))
        }).collect();
        let Some(r) = self.reports.last_mut().filter(|_| !names.is_empty()) else { return };
        r.message.push_str(&format!(": an earlier argument makes {}", names.join(", ")));
    }

    // ------------------------------------------------------------ copies

    /// The number of the copy of the declared function `f` for these types.
    fn copy_of_function(&mut self, f: u32, types: Vec<TyId>, at: Span) -> u32 {
        if types.iter().all(|ty| *ty == INT) {
            return f;
        }
        if let Some(n) = self.copies_of_functions.numbers.get(&(f, types.clone())) {
            return *n;
        }
        if self.copies_of_functions.asked.len() >= MAX_COPIES {
            if !self.copies_of_functions.is_blamed {
                self.copies_of_functions.is_blamed = true;
                let message = format!("the program needs more than {MAX_COPIES} copies of its functions with type parameters");
                self.report("C013", message, at, Some("call them with fewer types".to_string()));
            }
            return f;
        }
        let n = self.p.funcs.len() as u32;
        let func = self.copy_with(f, types.clone(), at);
        self.p.funcs.push(func);
        self.copies_of_functions.asked.push(Asked { declared: f, by: self.func as u32, at });
        self.copies_of_functions.numbers.insert((f, types), n);
        self.blame_call(n);
        n
    }

    /// The declared function `f` with these types and without its contracts and its body.
    fn copy_with(&mut self, f: u32, types: Vec<TyId>, at: Span) -> Func {
        let Signature { mut params, ret, .. } = self.copies_of_functions.signatures[&f].clone();
        let known: Vec<Option<TyId>> = types.iter().map(|ty| Some(*ty)).collect();
        for p in &mut params {
            let ty = self.substitute(p.ty, &known, at).unwrap_or(UNKNOWN);
            p.ty = self.sized(ty, at);
            // The later stages get what somebody would write for this type.
            if p.hold == Hold::Look && !self.p.is_owned(p.ty) {
                p.hold = Hold::Own;
            }
        }
        let ret = self.substitute(ret, &known, at).unwrap_or(UNKNOWN);
        let ret = self.sized(ret, at);
        let declared = &self.p.funcs[f as usize];
        Func {
            name: declared.name.clone(),
            span: declared.span,
            is_pub: declared.is_pub,
            type_params: declared.type_params.clone(),
            type_args: types,
            params,
            locals: vec![],
            ret,
            errors: declared.errors.clone(),
            error_spans: declared.error_spans.clone(),
            uses_console: declared.uses_console,
            console_span: declared.console_span,
            requires: vec![],
            ensures: vec![],
            examples: vec![],
            body: vec![],
        }
    }

    /// The declared function that the function `n` is a copy of, or `n` itself.
    pub(crate) fn declared_function(&self, n: u32) -> u32 {
        match n.checked_sub(self.p.declared) {
            Some(copy) => self.copies_of_functions.asked[copy as usize].declared,
            None => n,
        }
    }

    /// Moves the first report of the second round, about a type in the copy `n`, to the call
    /// that is written with real types: only there somebody chose them. The declared
    /// function keeps its report, because `vet check` needs it with `Int`.
    pub(crate) fn blame_call(&mut self, mut n: u32) {
        let copies = &mut self.copies_of_functions;
        if self.reports.is_empty() || copies.is_blamed || self.p.funcs[n as usize].type_args.is_empty() {
            return;
        }
        copies.is_blamed = true;
        let mut place = None;
        while let Some(copy) = n.checked_sub(self.p.declared) {
            let asked = &copies.asked[copy as usize];
            place = Some((asked.at, self.p.funcs[asked.by as usize].name.clone()));
            if asked.by < self.p.declared {
                break;
            }
            n = asked.by;
        }
        let refused = self.refused_types(n, &self.p.funcs[n as usize].type_args);
        self.reports.truncate(1);
        let r = &mut self.reports[0];
        r.message.insert_str(0, &refused);
        if let Some((at, by)) = place {
            r.at = at;
            r.func = Some(by);
        }
    }

    /// The start of a message about a function that cannot have these types.
    fn refused_types(&self, f: u32, types: &[TyId]) -> String {
        let func = &self.p.funcs[f as usize];
        let types: Vec<String> = func.type_params.iter().zip(types).map(|(name, ty)| format!("`{name}` = `{}`", self.p.type_name(*ty))).collect();
        format!("`{}` cannot have {}: ", func.name, types.join(", "))
    }

    // ------------------------------------------------------------ endless types

    /// Remembers which parameters of the function that is checked now go into the types of
    /// this call.
    fn note_steps(&mut self, f: u32, types: &[TyId], at: Span) {
        if self.copies_of_functions.is_second_round {
            return;
        }
        for (from, (_, param)) in self.type_params.iter().enumerate() {
            let Some(Ty::Param(i)) = self.p.types.get(*param as usize).copied() else { continue };
            for (to, ty) in types.iter().enumerate() {
                if self.open[*ty as usize] && self.p.params_in(*ty).contains(&i) {
                    let from = (self.func as u32, from as u32);
                    self.copies_of_functions.steps.push(Step { from, to: (f, to as u32), grows: ty != param, at });
                }
            }
        }
    }

    /// C013 for each call that makes a type larger and leads back to itself: with
    /// `fn f<T>(take x: T) { f(list [take x]); }`, each copy needs one more. All other
    /// programs need a number of copies that ends, because a type gets larger only on a way
    /// that no copy goes twice.
    pub(crate) fn check_endless(&mut self) {
        let steps = std::mem::take(&mut self.copies_of_functions.steps);
        let mut next: HashMap<ParamOf, Vec<ParamOf>> = HashMap::new();
        for s in &steps {
            next.entry(s.from).or_default().push(s.to);
        }
        let mut reported = HashSet::new();
        // shortcut: one search for each call that makes a type larger, fine under ~1k calls.
        for s in steps.iter().filter(|s| s.grows) {
            let mut seen = HashSet::from([s.to]);
            let mut open = vec![s.to];
            while let Some(param) = open.pop() {
                open.extend(next.get(&param).into_iter().flatten().filter(|to| seen.insert(**to)));
            }
            if seen.contains(&s.from) && reported.insert(s.at.start) {
                self.func_name = Some(self.p.funcs[s.from.0 as usize].name.clone());
                let fix = "give this call values of the types that its own function has, or use a loop";
                self.report("C013", "this call needs endless many types".to_string(), s.at, Some(fix.to_string()));
            }
        }
        self.func_name = None;
    }
}
