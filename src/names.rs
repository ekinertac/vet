// Names over files: what a name such as `Token` or `lexer.Token` means in the file where it
// stands, and what must be `pub` before another file can use a name.
//
// Called by: `types.rs`, `consts.rs` and `copies.rs`. This is a part of the type checker that
// has its own file. Depends on: `files.rs` (which file a `use` line names, and what else is in
// the folder), `uses.rs` (new `use` lines for a fix), `typed.rs` (`Program::name_for`, the
// opposite way from a declaration to a text).
// Reports C002 for a name of another file, C008 for a `use` line without a use, C010 for a
// name that a `use` line has, and C023 for private names. `files.rs` has reported missing files
// and circles before this runs.
//
// Constraints:
// - `Program::viewer` is the file that is checked now. Whoever starts with another item calls
//   `enter` first, and all names, also those in messages, are for that file.
// - Two files can declare the same name, so each file has its own table. Nothing is passed on:
//   a file sees only the names of the files that it uses itself.
// - Only the text before the `.` belongs to a file. So `lexer` is a name like others, and no
//   variable, function or type can have it.
// - Who uses a name must also be able to write the types that it shows, and to check its
//   `requires`. So C023 comes at the use, and names every `pub` that is missing behind it
//   (`find_hidden`). A file that nobody uses never gets it: there a missing `pub` harms nobody.
// - `find_hidden` reads declarations and signatures, never a body. A later version can so skip a
//   used file that did not change.

use crate::ast::*;
use crate::lexer::Span;
use crate::report::line_mark;
use crate::types::{similar, Checker, Sym};
use crate::uses::{add_line, chain, file_in_chain};
use std::collections::{HashMap, HashSet};

/// What a file declares under one name.
#[derive(Clone, Copy)]
pub(crate) struct Declared {
    pub(crate) sym: Sym,
    /// Of the name.
    pub(crate) span: Span,
    pub(crate) is_pub: bool,
}

pub(crate) type Names<'a> = HashMap<&'a str, Declared>;

/// What stands between a declaration and its use in another file.
#[derive(Default)]
pub(crate) struct Hidden<'a> {
    /// The names of the same file that a declaration shows, by the place of its own name.
    shows: HashMap<u32, Vec<&'a str>>,
    /// The places of the names that are private, or that show such a name, maybe through others.
    places: HashSet<u32>,
}

/// What stands before the first `.`, and the rest. `None` for a name of this file.
fn parts(name: &str) -> Option<(&str, &str)> {
    name.split_once('.')
}

/// The names in types. An array has the length of a constant also when nobody can name it, so
/// `[Int; SIZE]` does not show `SIZE`.
fn names_in_types<'a>(ast: &'a Ast, mut types: Vec<TypeId>, out: &mut Vec<&'a str>) {
    while let Some(id) = types.pop() {
        match &ast.types[id as usize].kind {
            TypeKind::Named { name, args } => {
                out.push(name);
                types.extend(args);
            }
            TypeKind::Array { elem, .. } | TypeKind::Run(elem) => types.push(*elem),
        }
    }
}

fn names_in_pattern<'a>(pat: &'a Pattern, out: &mut Vec<&'a str>) {
    match &pat.kind {
        PatternKind::Const(name) => out.push(name),
        PatternKind::Variant { path, .. } => out.push(&path.ty.name),
        PatternKind::Or(sides) => sides.iter().for_each(|side| names_in_pattern(side, out)),
        PatternKind::Wildcard | PatternKind::Int { .. } | PatternKind::Bool(_) | PatternKind::Char(_) | PatternKind::Text(_) => {}
    }
}

/// The names that a reader of these expressions must know: functions, constants, types and the
/// types of variants. Locals are among them, and no declaration can have the name of one.
fn names_in_exprs<'a>(ast: &'a Ast, mut exprs: Vec<ExprId>, out: &mut Vec<&'a str>) {
    let mut types = vec![];
    while let Some(id) = exprs.pop() {
        match &ast.exprs[id as usize].kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Text(_) | ExprKind::Char(_) => {}
            ExprKind::Name(name) => out.push(name),
            ExprKind::TypedName { name, args } => {
                out.push(&name.name);
                types.extend(args);
            }
            ExprKind::Take(e) | ExprKind::Edit(e) | ExprKind::Try(e) | ExprKind::Fail(e) => exprs.push(*e),
            ExprKind::Named { value, .. } => exprs.push(*value),
            ExprKind::Array(items) => exprs.extend(items),
            ExprKind::List { elem, items } => {
                types.extend(elem);
                exprs.extend(items);
            }
            ExprKind::ListRepeat { elem, value, count } => {
                types.extend(elem);
                exprs.extend([value, count]);
            }
            ExprKind::Map { types: written, entries } => {
                types.extend(written.iter().flat_map(|(key, value)| [key, value]));
                exprs.extend(entries);
            }
            ExprKind::Repeat { elem, len } => {
                exprs.push(*elem);
                if let ArrayLen::Const(name) = len {
                    out.push(&name.name);
                }
            }
            ExprKind::StructLit { path, args, fields } => {
                out.push(&path[0].name);
                types.extend(args);
                exprs.extend(fields.iter().map(|f| f.value));
            }
            ExprKind::Unary { operand, .. } => exprs.push(*operand),
            ExprKind::Binary { lhs, rhs, .. } => exprs.extend([lhs, rhs]),
            ExprKind::Field { base, .. } => exprs.push(*base),
            ExprKind::Index { base, index } => exprs.extend([base, index]),
            ExprKind::Part { base, from, to } => exprs.extend([base, from, to]),
            ExprKind::Call { callee, args } => {
                out.push(&callee.name);
                // `Month.from(n)` shows the type. A name with `::` always has its own report.
                out.extend(callee.name.rsplit_once('.').filter(|_| !callee.name.contains("::")).map(|(ty, _)| ty));
                exprs.extend(args);
            }
            ExprKind::Catch { call: value, arms } | ExprKind::Match { scrutinee: value, arms } => {
                exprs.push(*value);
                for arm in arms {
                    names_in_pattern(&arm.pat, out);
                    exprs.push(arm.value);
                }
            }
        }
    }
    names_in_types(ast, types, out);
}

/// The place of the name of a declaration, and the names that a user of it must know too.
fn shown_by<'a>(ast: &'a Ast, item: &'a Item) -> Option<(u32, Vec<&'a str>)> {
    let mut out = vec![];
    let name = match item {
        Item::Use(_) => return None,
        // A user gets only its value.
        Item::Const(c) => &c.name,
        // A report shows the condition, but a user of the type writes none of its constants.
        Item::Limit(l) => &l.name,
        Item::Struct(s) => {
            names_in_types(ast, s.fields.iter().map(|f| f.ty).collect(), &mut out);
            &s.name
        }
        Item::Enum(e) | Item::Error(e) => {
            names_in_types(ast, e.variants.iter().flat_map(|v| &v.fields).map(|f| f.ty).collect(), &mut out);
            &e.name
        }
        Item::Fn(f) => {
            names_in_types(ast, f.params.iter().map(|p| p.ty).chain(f.ret).collect(), &mut out);
            for clause in &f.clauses {
                match clause {
                    Clause::Errors { names, .. } => out.extend(names.iter().map(|n| n.name.as_str())),
                    Clause::Requires { expr, .. } => names_in_exprs(ast, vec![*expr], &mut out),
                    Clause::Where { .. } | Clause::Effects { .. } | Clause::Ensures { .. } | Clause::Example { .. } => {}
                }
            }
            &f.name
        }
    };
    Some((name.span.start, out))
}

impl<'a> Checker<'a> {
    /// The names after this belong to the file with the place `at`.
    pub(crate) fn enter(&mut self, at: Span) {
        if self.p.files.len() > 1 {
            self.p.viewer = self.p.file_at(at.start);
        }
    }

    fn own_names(&self) -> &Names<'a> {
        &self.names[self.p.viewer as usize]
    }

    /// The `use` line of this file whose names begin with `prefix`.
    pub(crate) fn use_of(&self, prefix: &str) -> Option<&crate::files::Use> {
        self.p.files[self.p.viewer as usize].uses.iter().find(|u| u.prefix == prefix)
    }

    /// What the name means here. `None` also for a name of another file that C023 refuses.
    pub(crate) fn declared(&self, name: &str) -> Option<Declared> {
        match parts(name) {
            None => self.own_names().get(name).copied(),
            Some((prefix, inside)) => self.names[self.use_of(prefix)?.file? as usize].get(inside).copied().filter(|d| !self.hidden.places.contains(&d.span.start)),
        }
    }

    pub(crate) fn sym(&self, name: &str) -> Option<Sym> {
        self.declared(name).map(|d| d.sym)
    }

    /// Whether this file declares what stands there, for a list of similar names.
    pub(crate) fn is_own(&self, span: Span) -> bool {
        self.p.files.len() < 2 || self.p.file_at(span.start) == self.p.viewer
    }

    /// Why `name` cannot be declared in this file, apart from locals and built-in names.
    pub(crate) fn taken_here(&self, name: &str) -> Option<String> {
        if let Some(u) = self.use_of(name) {
            return Some(format!("`{name}` is the file of `{}` on line {}", self.source_of(u.span), line_mark(u.span.start)));
        }
        let at = self.declared(name)?.span;
        Some(format!("the name `{name}` is already used on line {}", line_mark(at.start)))
    }

    /// How the file with this name gets another one.
    pub(crate) fn rename_file(&self, name: &str) -> Option<String> {
        self.use_of(name).map(|u| format!("write `use {} as {name}_file;` and `{name}_file.` before each name of that file", u.path))
    }

    /// The fix for a name that is taken. `other` is the usual one. A file can get another name
    /// too, and that is often less to change.
    pub(crate) fn free_name(&self, name: &str, other: &str) -> String {
        match self.rename_file(name) {
            Some(rename) => format!("{other}, or {rename}"),
            None => other.to_string(),
        }
    }

    // ------------------------------------------------------------ `use` lines

    /// C010 for `use` lines whose names cannot stand in a file together.
    pub(crate) fn check_uses(&mut self) {
        for file in 0..self.p.files.len() {
            self.p.viewer = file as u32;
            let uses = self.p.files[file].uses.clone();
            for (i, u) in uses.iter().enumerate() {
                let line = self.source_of(u.span);
                let first = uses[..i].iter().find(|other| other.prefix == u.prefix);
                let is_result = u.prefix == "result";
                let message = match first {
                    Some(first) if first.path == u.path => {
                        self.report("C010", format!("`{line}` appears twice"), u.span, Some("remove this line".to_string()));
                        continue;
                    }
                    Some(first) => format!("two files have the name `{}` here: the other one is on line {}", u.prefix, line_mark(first.span.start)),
                    None if is_result => "`result` is the returned value in `ensures`, so no file can have this name".to_string(),
                    None => match self.built_in(&u.prefix) {
                        Some(message) => message,
                        None => continue,
                    },
                };
                let fix = format!("write `{}`", add_line(&u.path, self.p.text_of_file(file as u32)).0);
                self.report("C010", message, u.span, Some(fix));
            }
        }
    }

    /// C008 for each `use` line that nothing in its file needs.
    pub(crate) fn check_unused(&mut self) {
        for (file, f) in self.p.files.clone().iter().enumerate() {
            self.p.viewer = file as u32;
            for u in f.uses.iter().filter(|u| !u.is_used && u.file.is_some()) {
                // A report has the fix that needs this line.
                if !self.needed.contains(&(file as u32, u.prefix.clone())) {
                    self.report("C008", format!("this file never uses a name of `{}`", u.prefix), u.span, Some(format!("remove `{}`", self.source_of(u.span))));
                }
            }
        }
    }

    // ------------------------------------------------------------ private names

    /// Finds the names that other files cannot use. Only files that somebody uses count, and a
    /// program with one file has none.
    pub(crate) fn find_hidden(&mut self) {
        let Some(start) = self.p.files.last().map(|f| f.start) else { return };
        let mut users: HashMap<u32, Vec<u32>> = HashMap::new();
        let mut open = vec![];
        for item in self.ast.items.iter().take_while(|i| i.span().start < start) {
            let Some((place, shown)) = shown_by(self.ast, item) else { continue };
            let names = &self.names[self.p.file_at(place) as usize];
            // A name with a file in front is checked where it stands. The others are locals.
            let shown: Vec<&str> = shown.into_iter().filter(|name| names.contains_key(name)).collect();
            shown.iter().for_each(|name| users.entry(names[name].span.start).or_default().push(place));
            self.hidden.shows.insert(place, shown);
        }
        for d in self.names.iter().flat_map(|names| names.values()).filter(|d| !d.is_pub && d.span.start < start) {
            self.hidden.places.insert(d.span.start);
            open.push(d.span.start);
        }
        while let Some(place) = open.pop() {
            for user in users.get(&place).into_iter().flatten() {
                if self.hidden.places.insert(*user) {
                    open.push(*user);
                }
            }
        }
    }

    /// The private names of `file` that a user of `first` needs, in the order of the file.
    fn private_behind(&self, file: u32, first: &str) -> Vec<(String, Declared)> {
        let names = &self.names[file as usize];
        let mut seen = HashSet::from([first]);
        let mut open = vec![first];
        let mut out = vec![];
        while let Some(name) = open.pop() {
            let d = names[name];
            if !d.is_pub {
                out.push((name.to_string(), d));
            }
            open.extend(self.hidden.shows.get(&d.span.start).into_iter().flatten().copied().filter(|n| seen.insert(n)));
        }
        out.sort_by_key(|(_, d)| d.span.start);
        out
    }

    /// The word that declares it.
    fn word_of(&self, sym: Sym) -> &'static str {
        match sym {
            Sym::Const(_) => "const",
            Sym::Func(_) => "fn",
            Sym::Limit(_) => "type",
            Sym::Struct(_) => "struct",
            Sym::Enum(e) if self.p.enums[e as usize].is_error => "error",
            Sym::Enum(_) => "enum",
            Sym::Generic(g) if self.generics[g as usize].is_struct => "struct",
            Sym::Generic(_) => "enum",
        }
    }

    /// C023 for `prefix.inside` with every `pub` that is missing in the file of it, so that one
    /// correction is enough. Nothing if other reports of this file have named all of them.
    fn report_hidden(&mut self, file: u32, prefix: &str, inside: &str, at: Span) {
        let missing = self.private_behind(file, inside);
        // The place and not the name, because two files can have the same private name.
        if missing.iter().filter(|(_, d)| self.once(&format!("private {}", d.span.start))).count() == 0 {
            return;
        }
        let path = &self.p.files[file as usize].name;
        let is_private = missing.iter().any(|(name, _)| name == inside);
        let others = words(missing.iter().filter(|(name, _)| name != inside).map(|(name, _)| format!("`{name}`")).collect());
        let are = if missing.len() - usize::from(is_private) == 1 { "is" } else { "are" };
        let message = match (is_private, others.is_empty()) {
            (true, true) => format!("`{inside}` is private in `{path}`"),
            (true, false) => format!("`{inside}` is private in `{path}`, and so {are} {others}, which it shows"),
            _ => format!("`{prefix}.{inside}` shows {others}, which {are} private in `{path}`"),
        };
        let mut fix = format!("write {}", words(missing.iter().map(|(name, d)| format!("`pub {} {name}` on line {}", self.word_of(d.sym), line_mark(d.span.start))).collect()));
        if is_private && matches!(self.names[file as usize][inside].sym, Sym::Func(_)) {
            fix += ", or call a `pub` function";
        }
        self.report("C023", message, at, Some(fix));
    }

    // ------------------------------------------------------------ names that are not known

    /// Reports a name that nothing here declares, if the files explain it: a private or an
    /// unknown name of another file, or a name of another file without the prefix. `what` is the
    /// word for the message, such as `function`. `false` if the usual report is right.
    /// One report for each name in a file.
    pub(crate) fn is_name_of_files(&mut self, name: &str, what: &str, at: Span) -> bool {
        let Some((prefix, inside)) = parts(name) else { return self.is_without_prefix(name, what, at) };
        // The variable with this name has its C010.
        if self.is_local(prefix) {
            return true;
        }
        let Some(u) = self.use_of(prefix) else { return false };
        // Its C022 is the only report.
        let Some(file) = u.file else { return true };
        if self.names[file as usize].get(inside).is_some_and(|d| self.hidden.places.contains(&d.span.start)) {
            self.report_hidden(file, prefix, inside, at);
            return true;
        }
        if !self.once(&format!("name {name}")) {
            return true;
        }
        let path = &self.p.files[file as usize].name;
        // `lexer.Token` when `lexer.vet` only uses the file with `Token`. After a mistake, `skip.rs`
        // reads these files too. A message that looks further needs a change in `wants` there.
        let from = self.p.files[file as usize].uses.iter().filter_map(|u| u.file).find(|f| self.names[*f as usize].get(inside).is_some_and(|d| d.is_pub));
        let (message, fix) = match from {
            Some(from) => {
                let message = format!("unknown {what} `{name}`: `{path}` uses it from `{}`, but passes nothing on", self.p.files[from as usize].name);
                (message, self.p.write_name(self.p.viewer, from, inside))
            }
            None => {
                let mut near: Vec<(u32, String)> = self.names[file as usize].iter().filter(|(_, d)| d.is_pub).map(|(n, d)| (d.span.start, format!("{prefix}.{n}"))).collect();
                near.sort();
                let fix = if self.own_names().contains_key(inside) { Some(format!("write `{inside}`, which this file declares")) } else { similar(name, near.iter().map(|(_, n)| n.as_str())) };
                let fix = fix.unwrap_or_else(|| format!("write the right name, or declare `{inside}` with `pub` in `{path}`"));
                (format!("unknown {what} `{name}`: `{path}` does not declare it"), fix)
            }
        };
        self.report("C002", message, at, Some(fix));
        true
    }

    /// `is_name_of_files` for a name without a `.`.
    fn is_without_prefix(&mut self, name: &str, what: &str, at: Span) -> bool {
        let viewer = self.p.viewer;
        if self.use_of(name).is_some() {
            self.needed.insert((viewer, name.to_string()));
            let what = if what == "name" { "value" } else { what };
            self.report("C003", format!("`{name}` is a file, not a {what}"), at, Some(format!("write `{name}.` and then a name that this file declares with `pub`")));
            return true;
        }
        let ast = self.ast;
        let file = &ast.files[viewer as usize];
        // `lexer.MAX` without the `use` line, `use lexer as lx;` and then `lexer.MAX`, and
        // `app.lexer.MAX`. A call or a type `lexer` would mean something else.
        if what == "name" {
            let parts = chain(&ast.text[at.start as usize..]);
            if let Some(found) = file_in_chain(&parts, file, self.p.text_of_file(viewer)) {
                if found.line.is_none() {
                    self.needed.insert((viewer, found.prefix.clone()));
                }
                if self.once(&format!("name {name}")) {
                    self.report("C002", format!("unknown name `{name}`"), at, Some(found.fix(name)));
                }
                return true;
            }
        }
        let found = file.uses.iter().find_map(|u| Some((u.prefix.clone(), u.file.filter(|f| self.names[*f as usize].contains_key(name))?)));
        let Some((prefix, from)) = found else { return false };
        self.needed.insert((viewer, prefix.clone()));
        if !self.once(&format!("name {name}")) {
            return true;
        }
        let missing = self.private_behind(from, name);
        missing.iter().for_each(|(_, d)| {
            self.once(&format!("private {}", d.span.start));
        });
        let more: Vec<String> = missing.iter().map(|(name, d)| format!("`pub {} {name}` on line {}", self.word_of(d.sym), line_mark(d.span.start))).collect();
        let more = if more.is_empty() { String::new() } else { format!(", and {}", words(more)) };
        self.report("C002", format!("unknown {what} `{name}`"), at, Some(format!("write `{prefix}.{name}`{more}")));
        true
    }
}

/// `a, b and c`.
fn words(mut all: Vec<String>) -> String {
    match all.pop() {
        Some(last) if !all.is_empty() => format!("{} and {last}", all.join(", ")),
        last => last.unwrap_or_default(),
    }
}

#[cfg(test)]
mod tests {
    use super::words;

    #[test]
    fn lists_read_like_a_sentence() {
        let of = |n: usize| words(["a", "b", "c"][..n].iter().map(|w| w.to_string()).collect());
        assert_eq!([of(0), of(1), of(2), of(3)], ["", "a", "a and b", "a, b and c"]);
    }
}
