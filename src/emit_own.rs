// The part of the C output that owns memory: how a value is freed, copied and looked
// at, and the list of temporaries that must be freed.
//
// Called by: `emit_c.rs`. The functions are methods of its `Emitter`.
// Depends on: `typed.rs`, and the parts "memory" and "text" of `runtime/vet_rt.h`.
//
// Who frees what:
// - Variables: `own.rs` has decided it, and the tree holds the lists. `frees` writes one.
//   After `take s.a`, the list has the other owned fields of `s` one by one.
//   An `edit` parameter is freed only before it gets a new value: the rest belongs to
//   the caller. `append` and `push` can move its text to larger memory.
// - The value of an `old(..)`: `Emitter::function` after the last `ensures`, and `frees` when
//   an error leaves the function.
// - Temporaries: `Emitter::alive` holds each owned one that has a value, in the order
//   in which they were made. `value` adds a value that a call or an operation made, or
//   that `take` moved out of a variable. A position that keeps the value removes it
//   with `given`. The end of the statement frees what is left with `free_down_to`.
// - A `match` or `catch` that owns its value takes it apart: the value is no temporary
//   any more, and each case frees at its start what has no name there (`free_rest`).
//   The names are variables, and `own.rs` frees them.
// - The old value of an element: `Emitter::assign`, because `OwnPath` cannot say which
//   element.
// - A way out of a function frees everything in `alive`, also what belongs to a `match`
//   or `for` around it, and `break` and `continue` free what the loop body made. The
//   list itself stays, because the code after it belongs to another way.
//
// How an owned value looks in C:
// - A `Text` is a `vet_text`, and a look at one is a `vet_str`. A part of a text is only a
//   look: it is in no list here, because it owns nothing.
// - A list of type N is an `LN`, and a look at one is a `V` with the pointer and the length.
//   Both have `a` and `len`, so the code for an index is the same. A part of a list or an
//   array is a `V` too, and so is a run, the `[T]` of an `edit` parameter. Only through a run
//   does code write to the elements. It owns nothing: the list or array of the caller does.
// - A map is an `MN`, and a look at one is its place. `emit_map.rs` writes everything for it.
// - All other owned types are arrays, structs and enums with one of these somewhere inside,
//   laid out as the plain ones. A look is the place itself, which goes to a function as a
//   pointer. `freeN` and `copyN` do the work for type N.
// - A name of a pattern is a copy of the field without its bytes, also when it only
//   looks. So the variable can get a new value while the names of the old one live.
//
// Constraints:
// - A plain result must be ready before the first free, or it could read freed memory.
//   So a number inside an owned value goes into a temporary (`settled`). A larger plain
//   part can be an element of a list, so it is in memory that a free or a growth ends. It
//   stays a path, because each reader copies it before that: `into` at once, `return`
//   before its frees, a case into its names at the start, and `value_before` if a later part
//   of the expression changes the variable. The temporaries of a statement live until its
//   end.
// - Growth moves all elements, so no pointer to an element may live next to a change of the
//   list. `edit xs[0]` is such a pointer, and C018 refuses each `edit` or `take` of `xs` next
//   to it. A name that looks at an owned element has a copy of its pointers, and the list
//   cannot change in that case.
// - Only this file, `emit_map.rs` and `Emitter::type_name` know how an owned type looks in C.

use crate::emit_c::{sized, Emitter, NUMBER};
use crate::lexer::Span;
use crate::typed::*;

impl Emitter<'_> {
    // ------------------------------------------------------------ looking

    /// The C parameter for a look at an owned value.
    pub(crate) fn look_param(&self, ty: TyId, name: &str) -> String {
        match self.p.types[ty as usize] {
            Ty::Text => format!("vet_str {name}"),
            Ty::List { elem } => format!("V{elem} {name}"),
            _ => self.param(ty, name),
        }
    }

    /// Looks at the value in a C place. A plain value stays as it is.
    pub(crate) fn look_at(&self, ty: TyId, place: &str) -> String {
        match self.p.types[ty as usize] {
            Ty::Text => format!("vet_look({place})"),
            Ty::List { elem } => format!("(V{elem}){{{place}.a, {place}.len}}"),
            _ => place.to_string(),
        }
    }

    /// Looks at an owned variable. A `read` parameter is already a look.
    pub(crate) fn look_at_local(&mut self, l: LocalId) -> String {
        let func = &self.p.funcs[self.func as usize];
        let local = &func.locals[l as usize];
        let is_look = local.hold == Hold::Look && (l as usize) < func.params.len();
        let place = self.local(l);
        if is_look { place } else { self.look_at(local.ty, &place) }
    }

    /// Writes the code for an owned expression in a position that only looks. A value
    /// that is made here stays in `alive`.
    pub(crate) fn look(&mut self, id: ExprId) -> String {
        let e = &self.p.exprs[id as usize];
        match &e.kind {
            TExprKind::Local(l) | TExprKind::Old(l) => self.look_at_local(*l),
            TExprKind::Text(text) => format!("(vet_str){{{}}}", sized(text)),
            TExprKind::Part { base, from, to } => self.part(id, *base, *from, *to),
            _ => {
                let value = self.value(id);
                self.look_at(e.ty, &value)
            }
        }
    }

    // ------------------------------------------------------------ freeing and copying

    /// The statement that frees the value in a C place.
    pub(crate) fn free_value(&mut self, ty: TyId, place: &str) {
        if ty == TEXT {
            return self.line(&format!("vet_free_text({place});"));
        }
        let place = self.arg(ty, place);
        self.line(&format!("free{ty}({place});"));
    }

    /// A C expression with a copy of the value that `looked` looks at.
    pub(crate) fn copy_value(&mut self, ty: TyId, looked: &str, at: Span) -> String {
        let site = self.memory_site(at);
        self.copy_with(ty, looked, &site)
    }

    pub(crate) fn copy_with(&self, ty: TyId, looked: &str, site: &str) -> String {
        if ty == TEXT { format!("vet_copy_text({looked}, {site})") } else { format!("copy{ty}({}, {site})", self.arg(ty, looked)) }
    }

    pub(crate) fn free_signature(&self, ty: TyId) -> String {
        format!("static void free{ty}({})", self.param(ty, "x"))
    }

    pub(crate) fn copy_signature(&self, ty: TyId) -> String {
        format!("static {} copy{ty}({}, const vet_site *site)", self.type_name(ty), self.look_param(ty, "x"))
    }

    /// `freeN` and `copyN` for an owned type with parts.
    pub(crate) fn owner_functions(&mut self, ty: TyId) {
        let x = self.param_place(ty, "x");
        let list = self.p.list_elem(ty);
        if self.p.map_parts(ty).is_some() {
            self.open(&format!("{} {{", self.free_signature(ty)));
            self.map_free(ty, &x);
            self.close("}");
            self.open(&format!("{} {{", self.copy_signature(ty)));
            self.map_copy(ty, &x);
            return self.close("}");
        }
        self.open(&format!("{} {{", self.free_signature(ty)));
        self.owned_parts(ty, &x, &|e, part, path| e.free_value(part, &format!("{x}{path}")));
        if list.is_some() {
            self.line("if (x.cap != 0) vet_free(x.a);");
        }
        self.close("}");
        self.open(&format!("{} {{", self.copy_signature(ty)));
        match list {
            None => self.line(&format!("{} out = {x};", self.type_name(ty))),
            Some(elem) => {
                self.line(&format!("if (x.len == 0) return {};", self.empty_list(ty)));
                self.line(&format!("{} out = {{.cap = x.len, .a = vet_alloc((size_t)x.len * sizeof *x.a, site), .len = x.len}};", self.type_name(ty)));
                if !self.p.is_owned(elem) {
                    self.line("memcpy(out.a, x.a, (size_t)x.len * sizeof *x.a);");
                }
            }
        }
        self.owned_parts(ty, &x, &|e, part, path| {
            let looked = e.look_at(part, &format!("{x}{path}"));
            let copy = e.copy_with(part, &looked, "site");
            e.line(&format!("out{path} = {copy};"));
        });
        self.line("return out;");
        self.close("}");
    }

    /// Runs `write` for each owned part of the value in `x`, with the type of the part
    /// and its path in C.
    fn owned_parts(&mut self, ty: TyId, x: &str, write: &dyn Fn(&mut Self, TyId, &str)) {
        let p = self.p;
        let fields = |e: &mut Self, fields: &[FieldDef], at: &str| {
            for f in fields.iter().filter(|f| p.is_owned(f.ty)) {
                write(e, f.ty, &format!("{at}.v_{}", f.name));
            }
        };
        match p.types[ty as usize] {
            // A list is owned also when its elements are plain.
            Ty::List { elem } if !p.is_owned(elem) => {}
            Ty::Array { .. } | Ty::List { .. } => {
                let (elem, len) = self.elements(ty, x);
                self.open(&format!("for (int64_t i = 0; i < {len}; i++) {{"));
                write(self, elem, ".a[i]");
                self.close("}");
            }
            Ty::Struct(s) => fields(self, &p.structs[s as usize].fields, ""),
            Ty::Enum(id) | Ty::Error(id) => {
                self.open(&format!("switch ({x}.tag) {{"));
                for (i, v) in p.enums[id as usize].variants.iter().enumerate().filter(|(_, v)| v.fields.iter().any(|f| p.is_owned(f.ty))) {
                    self.open(&format!("case {i}:"));
                    fields(self, &v.fields, &format!(".u.v_{}", v.name));
                    self.close("break;");
                }
                self.line("default: break;");
                self.close("}");
            }
            _ => unreachable!("a text has no parts, a map has its own code, and other types are plain"),
        }
    }

    // ------------------------------------------------------------ lists

    /// Without memory, so nothing must be freed.
    fn empty_list(&self, ty: TyId) -> String {
        format!("({}){{.cap = 0, .a = (void *)vet_empty, .len = 0}}", self.type_name(ty))
    }

    /// `growN`, `pushN`, `insertN` and `removeN`. The new element comes by value: it can be read
    /// from this list, and more memory moves all elements. The runtime explains the form of
    /// `growN` at `vet_grow_text`.
    pub(crate) fn list_functions(&mut self, ty: TyId, elem: TyId) {
        let (list, item) = (self.type_name(ty), self.type_name(elem));
        self.open(&format!("static VET_APART {list} grow{ty}({list} l, const vet_site *memory) {{"));
        self.line("int64_t next = vet_next_cap(l.cap, l.len + 1);");
        self.line("l.a = vet_grow(l.a, l.len, l.cap, next, sizeof *l.a, memory);");
        self.line("l.cap = next;");
        self.line("return l;");
        self.close("}");
        // A list with `cap` 0 is empty.
        let grow = format!("if (VET_RARE(l->len == l->cap)) *l = grow{ty}(*l, memory);");
        self.open(&format!("static void insert{ty}({list} *restrict l, int64_t i, {item} x, const vet_text_site *site, const vet_site *memory) {{"));
        self.line("if (VET_RARE((uint64_t)i > (uint64_t)l->len)) vet_bug_insert(i, l->len, site);");
        self.line(&grow);
        self.line("memmove(l->a + i + 1, l->a + i, (size_t)(l->len - i) * sizeof *l->a);");
        self.line("l->a[i] = x;");
        self.line("l->len += 1;");
        self.close("}");
        self.open(&format!("static void push{ty}({list} *restrict l, {item} x, const vet_site *memory) {{"));
        self.line(&grow);
        self.line("l->a[l->len] = x;");
        self.line("l->len += 1;");
        self.close("}");
        self.open(&format!("static {item} remove{ty}({list} *restrict l, int64_t i, const vet_text_site *site) {{"));
        self.line("vet_at(i, l->len, site);");
        self.line(&format!("{item} out = l->a[i];"));
        self.line("l->len -= 1;");
        self.line("memmove(l->a + i, l->a + i + 1, (size_t)(l->len - i) * sizeof *l->a);");
        self.line("return out;");
        self.close("}");
    }

    /// A list literal. It is a temporary before its first element is ready, and `len` counts
    /// the ones that are. So a `?` in an element frees exactly the elements before it.
    pub(crate) fn list(&mut self, ty: TyId, items: &[ExprId], at: Span) -> String {
        if items.is_empty() {
            let empty = self.empty_list(ty);
            return self.temp(ty, &empty);
        }
        let site = self.memory_site(at);
        let (count, elem) = (items.len(), self.p.list_elem(ty).expect("the type of a list"));
        let item = self.stored_name(elem);
        let list = self.owned_temp(ty, &format!("{{.cap = {count}, .a = vet_alloc({count} * sizeof({item}), {site}), .len = 0}}"));
        if let Some(numbers) = self.constants(items) {
            let table = self.table(|name| format!("{item} {name}[{count}]"), &format!("{{{numbers}}}"));
            self.line(&format!("memcpy({list}.a, {table}, sizeof {table});"));
            self.line(&format!("{list}.len = {count};"));
            return list;
        }
        for (i, x) in items.iter().enumerate() {
            self.into(*x, &format!("{list}.a[{i}]"));
            self.line(&format!("{list}.len = {};", i + 1));
        }
        list
    }

    /// `list [x; n]`. `x` is plain, so nothing here can stop early after the memory is there.
    pub(crate) fn repeated_list(&mut self, id: ExprId, elem: ExprId, count: ExprId) -> String {
        let e = &self.p.exprs[id as usize];
        let x = self.value_before(elem, &[count]);
        let n = self.value(count);
        let head = self.head("R009", format!("a list cannot have the length {NUMBER}"), e.span);
        let (line, blame) = (self.operand_line(count), self.blame());
        let (site, memory) = (self.site(&head, [&line, ""], &blame), self.memory_site(e.span));
        // The type of the list and not of `x`, which can be an `Int` with a check.
        let item = self.stored_name(self.p.list_elem(e.ty).expect("the type of a list"));
        let list = self.owned_temp(e.ty, &format!("{{.cap = {n}, .a = vet_alloc_list({n}, sizeof({item}), {site}, {memory}), .len = {n}}}"));
        self.line(&format!("for (int64_t i = 0; i < {n}; i++) {list}.a[i] = {x};"));
        list
    }

    /// The elements of a list or an array in the place `target` as an argument for a run.
    pub(crate) fn run(&self, target: &str, ty: TyId) -> String {
        let (elem, len) = self.elements(ty, target);
        format!("(V{elem}){{{target}.a, {len}}}")
    }

    /// `swap`. `target` is the C place of the elements, of type `ty`, and `name` its source
    /// text. As in `change_list`, the indexes are ready before the place is read.
    pub(crate) fn swap(&mut self, id: ExprId, (target, ty, name): (&str, TyId, &str), i: ExprId, j: ExprId) {
        let at = self.p.exprs[id as usize].span;
        let first = self.value_before(i, &[j]);
        let second = self.value(j);
        let site = self.length_site(at, name, &[i, j]);
        let (elem, len) = self.elements(ty, target);
        // `a[a[0]]` reads its index from an element that changes here.
        let first = self.temp(INT, &first);
        let second = self.temp(INT, &second);
        self.line(&format!("vet_check_swap({first}, {second}, {len}, {}, {site});", self.p.list_elem(ty).is_some()));
        let kept = self.temp(elem, &format!("{target}.a[{first}]"));
        self.line(&format!("{target}.a[{first}] = {target}.a[{second}];"));
        self.line(&format!("{target}.a[{second}] = {kept};"));
    }

    /// `push`, `pop`, `insert` and `remove`. `list` is the place of the list, its type, the
    /// type of its elements and its source text. `args` are the other arguments. All of them
    /// are ready before the list is read, because they can change it.
    pub(crate) fn change_list(&mut self, id: ExprId, func: Builtin, (place, ty, elem, name): (&str, TyId, TyId, &str), args: &[ExprId]) -> String {
        let e = &self.p.exprs[id as usize];
        let given: Vec<String> = args.iter().enumerate().map(|(i, a)| self.value_before(*a, &args[i + 1..])).collect();
        given.iter().for_each(|value| self.given(value));
        match func {
            Builtin::Push => {
                let memory = self.memory_site(e.span);
                self.line(&format!("push{ty}(&{place}, {}, {memory});", given[0]));
                String::new()
            }
            Builtin::Insert => {
                let (site, memory) = (self.length_site(e.span, name, &args[..1]), self.memory_site(e.span));
                self.line(&format!("insert{ty}(&{place}, {}, {}, {site}, {memory});", given[0], given[1]));
                String::new()
            }
            Builtin::Remove => {
                let site = self.length_site(e.span, name, args);
                let call = format!("remove{ty}(&{place}, {}, {site})", given[0]);
                if self.p.is_owned(elem) { self.owned_temp(elem, &call) } else { self.temp(elem, &call) }
            }
            _ => {
                let option = self.temp(e.ty, "{0}");
                self.open(&format!("if ({place}.len > 0) {{"));
                self.line(&format!("{place}.len -= 1;"));
                self.line(&format!("{option}.tag = 1;"));
                self.line(&format!("{option}.u.v_Some.v_value = {place}.a[{place}.len];"));
                self.close("}");
                if self.p.is_owned(e.ty) {
                    self.alive.push((e.ty, option.clone()));
                }
                option
            }
        }
    }

    /// Whether the expression is a path through the elements of a list or the values of a map.
    pub(crate) fn is_in_list(&self, id: ExprId) -> bool {
        match self.p.exprs[id as usize].kind {
            TExprKind::Key { .. } => true,
            TExprKind::Field { base, .. } | TExprKind::Index { base, .. } => self.p.list_elem(self.p.exprs[base as usize].ty).is_some() || self.is_in_list(base),
            _ => false,
        }
    }

    // ------------------------------------------------------------ texts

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

    /// The statement for `append` to the text in a C place.
    pub(crate) fn append(&mut self, place: &str, more: &str, at: Span) -> String {
        let site = self.memory_site(at);
        format!("vet_append(&{place}, {more}, {site});")
    }

    /// The same for `push`. `site` has the report for a number without a character.
    pub(crate) fn push(&mut self, place: &str, c: &str, site: &str, at: Span) -> String {
        let memory = self.memory_site(at);
        format!("vet_push(&{place}, {c}, {site}, {memory});")
    }

    /// Only native programs can have this bug: the interpreter stops at its step limit
    /// long before.
    pub(crate) fn memory_site(&mut self, at: Span) -> String {
        let head = self.head("R008", "the program needs more memory than it can get".to_string(), at);
        let blame = self.blame();
        self.site(&head, ["", ""], &blame)
    }

    // ------------------------------------------------------------ variables

    /// Frees variables and fields, as `own.rs` decided. In a contract, the report must not show a
    /// name after its value has ended. There the list also has names that only look. The list of
    /// an error has each `old(..)`, also one that native code does not calculate.
    pub(crate) fn frees(&mut self, paths: &[OwnPath]) {
        let func = &self.p.funcs[self.func as usize];
        for path in paths {
            if func.olds.iter().any(|o| o.local == path.local && !self.has_old(self.func, o)) {
                continue;
            }
            let local = &func.locals[path.local as usize];
            if local.hold != Hold::Look {
                let (mut place, mut ty) = (self.local(path.local), local.ty);
                for f in &path.fields {
                    let field = self.p.field(ty, *f);
                    place.push_str(&format!(".v_{}", field.name));
                    ty = field.ty;
                }
                self.free_value(ty, &place);
            }
            if self.bound.contains(&path.local) {
                self.line(&format!("h{} = false;", path.local));
            }
        }
    }

    // ------------------------------------------------------------ values that are taken apart

    /// Called with the C place of what a `match` looks at. If the cases own the value,
    /// it is no temporary from now on, and the result is its type.
    pub(crate) fn taken_apart(&mut self, scrutinee: ExprId, place: &str) -> Option<TyId> {
        let ty = self.p.exprs[scrutinee as usize].ty;
        if !self.p.is_owned(ty) || !self.p.makes_value(scrutinee) {
            return None;
        }
        self.given(place);
        Some(ty)
    }

    /// At the start of a case that owns the value in `place`: frees what gets no name.
    pub(crate) fn free_rest(&mut self, pattern: &TPattern, ty: TyId, place: &str) {
        let TPatternKind::Variant { id, variant, binds } = &pattern.kind else { return self.free_value(ty, place) };
        let variant = &self.p.enums[*id as usize].variants[*variant as usize];
        for (i, f) in variant.fields.iter().enumerate() {
            if self.p.is_owned(f.ty) && binds.iter().all(|b| b.field != i as u32) {
                self.free_value(f.ty, &format!("{place}.u.v_{}.v_{}", variant.name, f.name));
            }
        }
    }

    /// The same for `_` or several patterns in a `catch`, where the error can have each type. `result`
    /// is the result of a call of function `f`.
    pub(crate) fn free_error(&mut self, result: &str, f: u32) {
        let p = self.p;
        let types: Vec<TyId> = p.funcs[f as usize].errors.iter().map(|e| p.enums[*e as usize].ty).collect();
        if !types.iter().any(|ty| p.is_owned(*ty)) {
            return;
        }
        self.open(&format!("switch ({result}.tag) {{"));
        for (i, ty) in types.into_iter().enumerate().filter(|(_, ty)| p.is_owned(*ty)) {
            self.open(&format!("case {}:", i + 1));
            self.free_value(ty, &format!("{result}.u.e{i}"));
            self.close("break;");
        }
        self.line("default: break;");
        self.close("}");
    }

    // ------------------------------------------------------------ parts

    /// The value before a field, an index or a part. After `take`, it moves out of the variable:
    /// it lives until the end of the statement, and the variable can get a new value
    /// before that, as in `x = f((take x).name)`.
    pub(crate) fn whole(&mut self, id: ExprId) -> String {
        let place = self.value(id);
        if !matches!(self.p.exprs[id as usize].kind, TExprKind::Take(_)) {
            return place;
        }
        self.given(&place);
        self.owned_temp(self.p.exprs[id as usize].ty, &place)
    }

    /// Whether the expression is a plain field or element of an owned value.
    pub(crate) fn is_inside_owned(&self, id: ExprId) -> bool {
        let e = &self.p.exprs[id as usize];
        match e.kind {
            TExprKind::Field { base, .. } | TExprKind::Index { base, .. } | TExprKind::Key { base, .. } => !self.p.is_owned(e.ty) && (self.p.is_owned(self.p.exprs[base as usize].ty) || self.is_inside_owned(base)),
            _ => false,
        }
    }

    /// The value of a field or an element, from its path. A number inside an owned value
    /// is read now: later the value can be gone.
    pub(crate) fn settled(&mut self, id: ExprId, path: String) -> String {
        let ty = self.p.exprs[id as usize].ty;
        if (matches!(ty, INT | FLOAT | BOOL) || self.p.limit(ty).is_some()) && self.is_inside_owned(id) { self.temp(ty, &path) } else { path }
    }

    // ------------------------------------------------------------ temporaries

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
