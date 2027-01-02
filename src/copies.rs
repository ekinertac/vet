// Functions with type parameters, such as `fn exchange<T>(edit a: T, edit b: T)`: which
// types a call gives to `T`, and the copy of the function that the program runs for them.
//
// Called by: `types.rs`, for the signatures, for each call and for the second round. This is
// a part of the type checker that has its own file, as `infer.rs` for types with type
// parameters, which it uses. Depends on: `typed.rs` (`Func::type_args`, `Program::declared`)
// and `parser.rs` (`ability` and the text of a right `where`).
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
//   For the same reason `where` belongs to the signature and not to the type.
// - `where` is checked only in the first round (C020), for each comparison and for each call.
//   So a copy never compares a type without an order, and `emit_c.rs` relies on this.

use crate::ast::{BinOp, Clause, FnDecl, Ident};
use crate::infer::{matches, MAX_COPIES};
use crate::lexer::Span;
use crate::parser::{ability, right_where, where_line, Ability};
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
    /// Of the function that is checked now.
    lacks: Vec<Lack>,
    /// The report of the second round is complete.
    is_blamed: bool,
}

/// A signature as it is written, with `Ty::Param` where a parameter stands.
#[derive(Clone, Default)]
struct Signature {
    count: usize,
    params: Vec<Local>,
    ret: TyId,
    /// What `where` promises, by the place of the type parameter.
    abilities: Vec<Ability>,
    /// A type parameter or the `where` has a report, so the calls have none.
    is_refused: bool,
}

/// A place in a body or a contract that needs more than `where` promises. The reports wait
/// until the end of the function, because the fix is one `where` for all of them.
struct Lack {
    /// The places of the type parameters.
    params: Vec<usize>,
    ability: Ability,
    message: String,
    at: Span,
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

fn all_of(names: Vec<&str>) -> String {
    format!("`{}`", names.join("` and `"))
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
                let fix = self.free_name(&p.name, "choose another name");
                self.report("C010", message, p.span, Some(fix));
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
        let abilities = vec![Ability::Nothing; f.type_params.len()];
        self.copies_of_functions.signatures.insert(n, Signature { count: f.type_params.len(), abilities, is_refused, ..Signature::default() });
    }

    /// Reads the `where` of the function `n`, after `read_params_of_function`. All wrong
    /// names in it are one mistake, because the fix is the whole line.
    pub(crate) fn read_where(&mut self, n: u32, f: &'a FnDecl) {
        let Some((bounds, span)) = f.clauses.iter().find_map(|c| if let Clause::Where { bounds, span } = c { Some((bounds, *span)) } else { None }) else { return };
        // C015 removes the type parameters of `main`, and then this line has its own report.
        if f.name.name == "main" && !f.type_params.is_empty() {
            return;
        }
        let place_of = |name: &str| f.type_params.iter().position(|p| p.name == name);
        let mut abilities = vec![Ability::Nothing; f.type_params.len()];
        let mut is_wrong = false;
        for (name, word) in bounds {
            let meant = ability(&word.name).unwrap_or(Ability::Nothing);
            let (code, message, at, fix) = match place_of(&name.name) {
                None => ("C002", format!("unknown type parameter `{}`", name.name), name.span, self.unknown_param(f, &name.name, bounds, span)),
                Some(_) if meant.word() != word.name => ("C002", format!("unknown ability `{}`", word.name), word.span, self.meant_where(bounds, span)),
                Some(place) if abilities[place] != Ability::Nothing => {
                    ("C010", format!("`{}` appears twice in this `where`: one name has one ability", name.name), name.span, self.meant_where(bounds, span))
                }
                Some(place) => {
                    abilities[place] = meant;
                    continue;
                }
            };
            self.report(code, message, at, Some(fix));
            // With the right line the body can perhaps do all that it does.
            abilities.fill(Ability::Order);
            is_wrong = true;
            break;
        }
        if let Some(signature) = self.copies_of_functions.signatures.get_mut(&n) {
            signature.is_refused |= is_wrong;
            signature.abilities = abilities;
        }
    }

    /// The fix for a `where` with wrong abilities.
    fn meant_where(&self, bounds: &[(Ident, Ident)], at: Span) -> String {
        let meant: Option<Vec<(String, Ability)>> = bounds.iter().map(|(name, word)| Some((name.name.clone(), ability(&word.name)?))).collect();
        right_where(&self.source_of(at), meant.as_deref())
    }

    /// The fix for a `where` with a name that is no type parameter of `f`.
    fn unknown_param(&mut self, f: &FnDecl, name: &str, bounds: &[(Ident, Ident)], at: Span) -> String {
        let owner = &f.name.name;
        let params: Vec<&str> = f.type_params.iter().map(|p| p.name.as_str()).collect();
        let is_free = self.taken_for_param(name).is_none();
        if is_free && f.params.iter().any(|p| self.names_type(p.ty, name)) {
            // One declaration is the fix for all such names in the `where`.
            let mut all = params;
            for (other, _) in bounds {
                let other = other.name.as_str();
                let is_missing = !all.contains(&other) && self.taken_for_param(other).is_none();
                if is_missing && f.params.iter().any(|p| self.names_type(p.ty, other)) {
                    // The declaration is the only mistake, so the type itself has no report.
                    self.once(&format!("type {other}"));
                    all.push(other);
                }
            }
            return format!("write `{owner}<{}>`", all.join(", "));
        }
        if params.is_empty() {
            return format!("remove `{}`: `{owner}` has no type parameters", self.source_of(at));
        }
        let mut right = bounds.to_vec();
        match params[..] {
            _ if !is_free => right.retain(|(other, _)| other.name != name),
            [param] => right.iter_mut().filter(|(other, _)| other.name == name).for_each(|(other, _)| other.name = param.to_string()),
            _ => return format!("the type parameters of `{owner}` are {}", all_of(params)),
        }
        self.meant_where(&right, at)
    }

    // ------------------------------------------------------------ abilities

    /// The places of the type parameters in this type that have less than `needed` in the
    /// function that is checked now.
    fn lacking(&self, ty: TyId, needed: Ability) -> Vec<usize> {
        // The first round has checked all of this.
        if self.copies_of_functions.is_second_round || self.type_param_in(ty).is_none() {
            return vec![];
        }
        let Some(signature) = self.copies_of_functions.signatures.get(&(self.func as u32)) else { return vec![] };
        let mut places: Vec<usize> = self.p.params_in(ty).into_iter().map(|i| self.p.params[i as usize].place as usize).collect();
        places.retain(|place| signature.abilities[*place] < needed);
        places.sort_unstable();
        places
    }

    /// Checks that `where` allows a comparison of two values with the type `ty`. `is_none`
    /// is the comparison with `Option.None` as a `match`, which needs no ability.
    pub(crate) fn need_for_operator(&mut self, op: BinOp, ty: TyId, at: Span, is_none: Option<String>) {
        let needed = if matches!(op, BinOp::Eq | BinOp::Ne) { Ability::Equal } else { Ability::Order };
        let params = self.lacking(ty, needed);
        if params.is_empty() {
            return;
        }
        let mut message = format!("`{}` on `{}` needs `{}`", op.symbol(), self.p.type_name(ty), needed.word());
        if !matches!(self.p.types[ty as usize], Ty::Param(_)) {
            message.push_str(&format!(" for {}", all_of(params.iter().map(|place| self.type_params[*place].0).collect())));
        }
        match is_none {
            Some(code) => self.report("C020", message, at, Some(format!("write `{code}`"))),
            None => self.copies_of_functions.lacks.push(Lack { params, ability: needed, message, at }),
        }
    }

    /// Checks that the types of a call have the abilities that the called function needs.
    fn need_for_call(&mut self, f: u32, types: &[TyId], at: Span) {
        if self.copies_of_functions.is_second_round {
            return;
        }
        let abilities = self.copies_of_functions.signatures[&f].abilities.clone();
        for (place, (ty, needed)) in types.iter().zip(abilities).enumerate() {
            let (func, shown) = (&self.p.funcs[f as usize], self.p.type_name(*ty));
            let (name, param) = (self.p.name_for(self.p.viewer, func.span, &func.name), func.type_params[place].clone());
            let mut message = format!("`{name}` needs `{}` for `{param}`", needed.word());
            if needed == Ability::Order && !matches!(self.p.types[*ty as usize], Ty::Int | Ty::Float | Ty::Text | Ty::Param(_) | Ty::Limited(_)) {
                message.push_str(&format!(", but `{shown}` has none"));
                let how = match self.field_with_order(*ty) {
                    Some(field) => format!("compare a field there, such as `{field}`"),
                    None => "decide there which value comes first".to_string(),
                };
                let fix = format!("only `Int`, `Float` and `Text` have an order: write a function such as `{name}` for `{shown}`, and {how}");
                self.report("C020", message, at, Some(fix));
                continue;
            }
            let params = self.lacking(*ty, needed);
            if !params.is_empty() {
                if shown != param {
                    message.push_str(&format!(", which is `{shown}` here"));
                }
                self.copies_of_functions.lacks.push(Lack { params, ability: needed, message, at });
            }
        }
    }

    fn field_with_order(&self, ty: TyId) -> Option<&str> {
        let Ty::Struct(s) = self.p.types[ty as usize] else { return None };
        self.p.structs[s as usize].fields.iter().find(|f| matches!(f.ty, INT | FLOAT | TEXT) || self.p.limit(f.ty).is_some()).map(|f| f.name.as_str())
    }

    /// C020 at the end of the function `f`. Each type parameter has one report, at the first
    /// place that needs the most, and each fix is the `where` for all places together. So
    /// one correction is enough, and two fixes never disagree.
    pub(crate) fn report_lacks(&mut self, f: &FnDecl) {
        let lacks = std::mem::take(&mut self.copies_of_functions.lacks);
        if lacks.is_empty() {
            return;
        }
        let mut most = vec![Ability::Nothing; f.type_params.len()];
        for (lack, place) in lacks.iter().flat_map(|lack| lack.params.iter().map(move |place| (lack, *place))) {
            if most[place] < lack.ability {
                most[place] = lack.ability;
            }
        }
        let old = f.clauses.iter().find_map(|c| if let Clause::Where { bounds, span } = c { Some((bounds, *span)) } else { None });
        let mut bounds: Vec<(String, Ability)> = vec![];
        if let Some((old, _)) = old {
            bounds.extend(old.iter().map(|(name, word)| (name.name.clone(), ability(&word.name).unwrap_or(Ability::Nothing))));
        }
        bounds.extend(f.type_params.iter().map(|p| p.name.clone()).zip(most.iter().copied()));
        let line = where_line(&bounds);
        let fix = match old {
            Some((_, at)) => format!("write `{line}` instead of `{}`", self.source_of(at)),
            None if f.clauses.is_empty() => format!("add `{line}` to the signature of `{}`", f.name.name),
            None => format!("add `{line}` to the signature of `{}`, before its other clauses", f.name.name),
        };
        for lack in lacks {
            let mut is_first = false;
            for place in lack.params {
                if most[place] == lack.ability {
                    most[place] = Ability::Nothing;
                    is_first = true;
                }
            }
            if is_first {
                self.report("C020", lack.message, lack.at, Some(fix.clone()));
            }
        }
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
    /// `vet check` runs this copy: the body can only move, copy and compare a `T`, so another
    /// type would show the same bugs.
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
            let (e, got) = self.argument(f, n, *arg, wish);
            values.push((e, got));
            // This one could fix the type of a later `list []`, so that has no report.
            if got == UNKNOWN {
                hidden = Some(UNKNOWN);
            }
            let (reports, before) = (self.reports.len(), known.clone());
            let looks = p.hold == Hold::Look;
            match whole {
                _ if p.hold == Hold::EditRun => self.expect_run(*arg, e, whole.unwrap_or(p.ty), &mut known),
                Some(ty) => self.expect_argument(*arg, e, got, ty, looks),
                None => {
                    // What the position wants can have given it the check. Who calls has the
                    // blame, as if an earlier argument had fixed the type.
                    self.note_argument(e);
                    self.infer_from(*arg, e, p.ty, &mut known, looks);
                }
            }
            if self.reports.len() > reports {
                self.name_earlier_types(p.ty, &before);
            }
        }
        self.typed_by = None;
        let Some(types) = known.into_iter().collect::<Option<Vec<TyId>>>().filter(|types| !types.contains(&UNKNOWN)) else { return (values, None) };
        self.note_steps(f, &types, at);
        self.need_for_call(f, &types, at);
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
            waits: false,
            requires: vec![],
            ensures: vec![],
            olds: vec![],
            examples: vec![],
            body: vec![],
            exprs: 0..0,
            stmts: 0..0,
            is_stub: false,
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
        let viewer = self.p.viewer;
        if let Some((at, _)) = place {
            self.enter(at);
        }
        let refused = self.refused_types(n, &self.p.funcs[n as usize].type_args);
        self.p.viewer = viewer;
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
        format!("`{}` cannot have {}: ", self.p.name_for(self.p.viewer, func.span, &func.name), types.join(", "))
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
