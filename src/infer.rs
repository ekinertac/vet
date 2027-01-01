// Types with type parameters, such as `struct Pair<A, B>`: which types a value gives to
// `A` and `B`, and the copy of the declaration that each use with other types gets.
//
// Called by: `types.rs`, which declares the types and checks their sizes, `copies.rs` for
// the calls of functions with type parameters, and `builtins.rs` for the `Option` of `pop`.
// This is a part of the type checker that has its own file. Depends on: `typed.rs`
// (`Ty::Param`, `CopyOf`).
//
// Constraints:
// - A declaration (`Generic`) is no type. Only its copies are in `Program::structs` and
//   `Program::enums`, so all later stages see normal types and know nothing about
//   parameters.
// - `Option` is the first declaration of every program, and it has no other code. Its
//   types appear when the program uses it for the first time, so the types of a program
//   without it keep their numbers.
// - The fields of the declarations can name each other in any order. So a copy that a field
//   names gets its own fields only in the search for types that contain themselves
//   (`check_layouts`), when the parts of its declaration are right. Each later copy gets
//   them at once.
// - That search refuses each declaration that comes back to itself, also with other types,
//   as in `struct A<T> { next: Option<A<Option<T>>> }`. So `fill` ends, and its recursion is
//   not deeper than the 200 levels of a type. But the number of copies can double with
//   each level, so it has a limit of its own.
// - Types follow from values from the left to the right: the first one that fixes `T`
//   decides, and a later one must fit.

use crate::ast::{ExprId, FieldInit, TypeId};
use crate::lexer::Span;
use crate::typed::*;
use crate::types::Checker;

/// The number of `Option<T> { None, Some { value: T } }`. `None` comes first, because the
/// first variant is the simplest value for `vet check`.
pub(crate) const OPTION: u32 = 0;
/// The most copies of types in one program, and the most of functions. No normal program
/// comes near it.
pub(crate) const MAX_COPIES: usize = 10_000;
/// The most characters of the types in the name of a copy. Each level can double them.
/// `Checker::report` leaves out a fix with a name that was cut.
pub(crate) const MAX_NAME: usize = 200;

/// A struct or an enum with type parameters, as it is declared.
pub(crate) struct Generic {
    pub(crate) name: String,
    pub(crate) span: Span,
    pub(crate) is_struct: bool,
    pub(crate) params: Vec<String>,
    /// The fields have `Ty::Param` where a parameter stands. A struct is one variant.
    pub(crate) variants: Vec<VariantDef>,
    /// Whether each copy is owned, whatever its types are.
    pub(crate) is_owned: bool,
    /// The declaration has a report, so its copies have none.
    pub(crate) is_refused: bool,
}

impl Generic {
    pub(crate) fn option() -> Generic {
        let nowhere = Span { start: 0, end: 0 };
        // `template` gives it the right type.
        let value = FieldDef { name: "value".to_string(), span: nowhere, ty: UNKNOWN };
        let variant = |name: &str, fields| VariantDef { name: name.to_string(), span: nowhere, fields };
        Generic {
            name: "Option".to_string(),
            span: nowhere,
            is_struct: false,
            params: vec!["T".to_string()],
            variants: vec![variant("None", vec![]), variant("Some", vec![value])],
            is_owned: false,
            is_refused: false,
        }
    }
}

/// Whether a value of the type `found` can stand where a declaration wants `wanted`.
/// `known` has the type of each parameter, by its place, and gets those that this value
/// fixes. After `false` it can have some of them.
pub(crate) fn matches(p: &Program, wanted: TyId, found: TyId, known: &mut Vec<Option<TyId>>) -> bool {
    if wanted == UNKNOWN || found == UNKNOWN {
        return true;
    }
    match (p.types[wanted as usize], p.types[found as usize]) {
        (Ty::Param(i), _) => {
            let place = p.params[i as usize].place as usize;
            *known[place].get_or_insert(found) == found
        }
        (Ty::Array { elem, len }, Ty::Array { elem: inside, len: length }) => len == length && matches(p, elem, inside, known),
        (Ty::List { elem }, Ty::List { elem: inside }) => matches(p, elem, inside, known),
        (Ty::Map { key, value }, Ty::Map { key: k, value: v }) => matches(p, key, k, known) && matches(p, value, v, known),
        _ => match (p.copy_of(wanted), p.copy_of(found)) {
            (Some(a), Some(b)) => a.generic == b.generic && a.args.iter().zip(&b.args).all(|(a, b)| matches(p, *a, *b, known)),
            _ => wanted == found,
        },
    }
}

impl Checker<'_> {
    /// The type of the parameter with this name and place. One of a function counts as
    /// owned, because the body must be right for each type.
    pub(crate) fn param_type(&mut self, name: &str, place: u32, of_function: bool) -> TyId {
        let param = TypeParam { name: name.to_string(), place, of_function };
        // shortcut: a search, fine under ~1k names of parameters.
        if let Some(i) = self.p.params.iter().position(|p| *p == param) {
            return self.param_types[i];
        }
        let ty = self.new_type(Ty::Param(self.p.params.len() as u32), of_function, true);
        self.p.params.push(param);
        self.param_types.push(ty);
        ty
    }

    /// The fields of a variant as declared, or of a struct with the variant 0.
    fn template(&mut self, generic: u32, variant: u32) -> Vec<FieldDef> {
        if generic == OPTION && self.generics[0].variants[1].fields[0].ty == UNKNOWN {
            self.generics[0].variants[1].fields[0].ty = self.param_type("T", 0, false);
        }
        self.generics[generic as usize].variants[variant as usize].fields.clone()
    }

    /// The copy of a declaration for these types, without a check of its size. Makes it when
    /// the program uses it for the first time. `at` is for the report about too many.
    pub(crate) fn copy_of(&mut self, generic: u32, args: &[TyId], at: Span) -> TyId {
        let decl = &self.generics[generic as usize];
        debug_assert!(args.len() == decl.params.len() && !args.contains(&UNKNOWN));
        if decl.is_refused {
            return UNKNOWN;
        }
        let copy = CopyOf { generic, args: args.to_vec() };
        if let Some(ty) = self.copies.get(&copy) {
            return *ty;
        }
        if self.copies.len() >= MAX_COPIES {
            if self.once("copies") {
                let message = format!("the program needs more than {MAX_COPIES} types that are made from types with parameters");
                self.report("C013", message, at, Some("use fewer types inside each other".to_string()));
            }
            return UNKNOWN;
        }
        let names: Vec<String> = args.iter().map(|a| self.p.stored_type_name(*a)).collect();
        let decl = &self.generics[generic as usize];
        let (name, span, is_struct) = (with_types(&decl.name, &names.join(", ")), decl.span, decl.is_struct);
        // While fields are declared this is not final: `find_owned` corrects it.
        let is_owned = decl.is_owned || args.iter().any(|a| self.p.is_owned(*a));
        let is_open = args.iter().any(|a| self.open[*a as usize]);
        let ty = if is_struct {
            let ty = self.new_type(Ty::Struct(self.p.structs.len() as u32), is_owned, is_open);
            self.p.structs.push(StructDef { name, span, ty, copy_of: Some(copy.clone()), fields: vec![] });
            ty
        } else {
            let ty = self.new_type(Ty::Enum(self.p.enums.len() as u32), is_owned, is_open);
            self.p.enums.push(EnumDef { name, span, ty, is_error: false, copy_of: Some(copy.clone()), variants: vec![] });
            ty
        };
        self.copies.insert(copy, ty);
        if self.has_fields {
            self.fill(ty, at);
        }
        ty
    }

    /// Gives a copy its fields and its layout, and first each copy in its types. Does
    /// nothing for a copy that has them.
    pub(crate) fn fill(&mut self, ty: TyId, at: Span) {
        if let Some(Ty::Array { elem, .. } | Ty::List { elem }) = self.p.types.get(ty as usize) {
            return self.fill(*elem, at);
        }
        if let Some((key, value)) = self.p.map_parts(ty) {
            self.fill(key, at);
            return self.fill(value, at);
        }
        let Some(copy) = self.p.copy_of(ty).cloned() else { return };
        if self.layouts.contains_key(&ty) {
            return;
        }
        for arg in &copy.args {
            self.fill(*arg, at);
        }
        let known: Vec<Option<TyId>> = copy.args.iter().map(|a| Some(*a)).collect();
        let is_refused = self.generics[copy.generic as usize].is_refused;
        for variant in 0..self.generics[copy.generic as usize].variants.len() as u32 {
            let mut fields = self.template(copy.generic, variant);
            for f in &mut fields {
                f.ty = if is_refused { UNKNOWN } else { self.substitute(f.ty, &known, at).unwrap_or(UNKNOWN) };
            }
            match self.p.types[ty as usize] {
                Ty::Struct(s) => self.p.structs[s as usize].fields = fields,
                Ty::Enum(e) => {
                    let declared = &self.generics[copy.generic as usize].variants[variant as usize];
                    let (name, span) = (declared.name.clone(), declared.span);
                    self.p.enums[e as usize].variants.push(VariantDef { name, span, fields });
                }
                _ => unreachable!("a copy is a struct or an enum"),
            }
        }
        let layout = self.layout_of_copy(ty);
        self.layouts.insert(ty, layout);
    }

    /// The type with the types in `known` for its parameters. `None` if one is missing, and
    /// `UNKNOWN` if the result was refused.
    pub(crate) fn substitute(&mut self, ty: TyId, known: &[Option<TyId>], at: Span) -> Option<TyId> {
        if !self.open.get(ty as usize).is_some_and(|o| *o) {
            return Some(ty);
        }
        match self.p.types[ty as usize] {
            Ty::Param(i) => known[self.p.params[i as usize].place as usize],
            Ty::Array { elem, len } => {
                let elem = self.substitute(elem, known, at)?;
                Some(self.array(elem, len as u64, at))
            }
            Ty::List { elem } => match self.substitute(elem, known, at)? {
                UNKNOWN => Some(UNKNOWN),
                elem => Some(self.list_of(elem)),
            },
            // No key holds a parameter.
            Ty::Map { key, value } => match self.substitute(value, known, at)? {
                UNKNOWN => Some(UNKNOWN),
                value => Some(self.map_of(key, value)),
            },
            _ => {
                let CopyOf { generic, args } = self.p.copy_of(ty)?.clone();
                let mut types = vec![];
                for arg in args {
                    types.push(self.substitute(arg, known, at)?);
                }
                Some(if types.contains(&UNKNOWN) { UNKNOWN } else { self.copy_of(generic, &types, at) })
            }
        }
    }

    /// `Pair<Int, Text>` as written, `UNKNOWN` after a mistake.
    pub(crate) fn generic_type(&mut self, generic: u32, args: &[TypeId], at: Span) -> TyId {
        let decl = &self.generics[generic as usize];
        let (name, count) = (self.p.name_for(self.p.viewer, decl.span, &decl.name), decl.params.len());
        match self.types_between(&name, count, args, at) {
            Some(types) => self.copy_of(generic, &types, at),
            None => UNKNOWN,
        }
    }

    /// `Pair { .. }`, `Option.None` or `Option<Int>.Some { .. }`. `name` is the text without
    /// types, `name_at` its place, and `want` as in `Checker::expr`. The written types
    /// come first, then those of the position, then those of the fields.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn generic_value(&mut self, generic: u32, variant: u32, name: &str, name_at: Span, types: &[TypeId], inits: &[FieldInit], at: Span, want: Option<TyId>) -> ExprId {
        let want = if types.is_empty() {
            want
        } else {
            let ty = self.generic_type(generic, types, name_at);
            Some(self.sized(ty, name_at))
        };
        if let Some(ty) = want.filter(|ty| self.p.copy_of(*ty).is_some_and(|c| c.generic == generic)) {
            return self.literal(ty, variant, name, inits, at);
        }
        if !types.is_empty() {
            let inside = self.values_of_mistake(inits.iter().map(|f| f.value));
            return self.hole(UNKNOWN, at, inside);
        }
        let fields = self.template(generic, variant);
        let mut known = vec![None; self.generics[generic as usize].params.len()];
        let values = match self.field_values(name, &fields, inits, at, Some((&mut known, want))) {
            Ok(values) => values,
            Err(inside) => return self.hole(UNKNOWN, at, inside),
        };
        let args: Vec<TyId> = known.iter().flatten().copied().collect();
        let ty = if args.len() < known.len() {
            // A value with a mistake can be the one that would fix the type.
            if !self.generics[generic as usize].is_refused && values.iter().all(|f| self.value_ty(f.value) != UNKNOWN) {
                self.type_not_known(generic, name, name_at, &known, want);
            }
            UNKNOWN
        } else {
            let ty = self.copy_of(generic, &args, at);
            self.sized(ty, at)
        };
        match ty {
            UNKNOWN => self.hole(UNKNOWN, at, values.iter().map(|f| f.value).collect()),
            ty => self.made(ty, variant, values, at),
        }
    }

    /// The report for a value such as `Option.None` that does not fix all types.
    fn type_not_known(&mut self, generic: u32, name: &str, at: Span, known: &[Option<TyId>], want: Option<TyId>) {
        match want {
            None => {
                // The right type is not known, so the text says that this one is an example.
                let types: Vec<String> = known.iter().map(|t| t.map_or(self.example_type().to_string(), |t| self.p.type_name(t))).collect();
                // Not at the first `.`, because `name` can begin with a file.
                let variant = if self.generics[generic as usize].is_struct { None } else { name.rsplit_once('.') };
                let (ty, variant) = variant.map_or((name, String::new()), |(ty, v)| (ty, format!(".{v}")));
                let word = if types.len() == 1 { "type" } else { "types" };
                let fix = format!("write `{ty}<{}>{variant}` with the right {word}", types.join(", "));
                self.report("C019", format!("the type of `{name}` is not known here"), at, Some(fix));
            }
            Some(UNKNOWN) => {}
            Some(UNIT) => self.report("C003", format!("expected a call without a result, found `{name}`"), at, None),
            Some(ty) => {
                let fix = if generic == OPTION { self.none_for(want) } else { None };
                self.report("C003", format!("expected `{}`, found `{name}`", self.p.type_name(ty)), at, fix);
            }
        }
    }

    /// Lets the value `e` of a field or a parameter with the type `wanted` fix types in
    /// `known`, or reports that it does not fit. `looks` as in `expect_argument`.
    pub(crate) fn infer_from(&mut self, id: ExprId, e: ExprId, wanted: TyId, known: &mut Vec<Option<TyId>>, looks: bool) {
        let got = self.value_ty(e);
        let before = known.clone();
        if got == UNKNOWN || matches(&self.p, wanted, got, known) {
            return;
        }
        known.clone_from(&before);
        // An array for a list, or a value for its `Option`, has a fix that needs the type.
        let inside = match (self.p.types[wanted as usize], self.p.types[got as usize]) {
            (Ty::List { elem }, Ty::Array { elem: found, .. }) => Some((elem, found)),
            _ => self.inside_option(wanted).map(|inner| (inner, got)),
        };
        if let Some((inner, found)) = inside {
            if matches(&self.p, inner, found, known) {
                if let Some(ty) = self.substitute(wanted, known, self.span(id)) {
                    return self.expect_argument(id, e, got, ty, looks);
                }
            }
        }
        // The types that are known help to see the mistake: `Pair<Int, B>`, not `Pair<A, B>`.
        let mut shown = before;
        self.keep_open(wanted, &mut shown);
        let shown = self.substitute(wanted, &shown, self.span(id)).filter(|ty| *ty != UNKNOWN);
        self.expect_with(id, got, shown.unwrap_or(wanted), None);
        // One report: the types that it leaves open have none.
        self.p.exprs[e as usize].ty = UNKNOWN;
    }

    /// Lets each parameter in `ty` that is not known stand for itself.
    pub(crate) fn keep_open(&self, ty: TyId, known: &mut [Option<TyId>]) {
        match self.p.types[ty as usize] {
            Ty::Param(i) => {
                known[self.p.params[i as usize].place as usize].get_or_insert(ty);
            }
            Ty::Array { elem, .. } | Ty::List { elem } | Ty::Map { value: elem, .. } => self.keep_open(elem, known),
            _ => {
                for arg in self.p.copy_of(ty).iter().flat_map(|c| &c.args) {
                    self.keep_open(*arg, known);
                }
            }
        }
    }
}
