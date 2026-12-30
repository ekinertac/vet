// Names over files: what a name such as `Token` or `lexer.Token` means in the file where it
// stands, and what a `pub` declaration may show to other files.
//
// Called by: `types.rs`, `consts.rs` and `copies.rs`. This is a part of the type checker that
// has its own file. Depends on: `files.rs` (which file a `use` line names, and what else is in
// the folder), `typed.rs` (`Program::name_for`, the opposite way from a declaration to a text).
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
// - A `pub` declaration may name only `pub` types, and its `requires` only `pub` functions and
//   constants: the caller must be able to write the type and to check the condition. Both rules
//   also hold in a program with one file, so that it can be used by another one later.

use crate::ast::*;
use crate::lexer::Span;
use crate::report::line_mark;
use crate::rules::children;
use crate::typed::{self, *};
use crate::types::{similar, Checker, Sym};
use crate::uses::last_part;
use std::collections::HashMap;

/// What a file declares under one name.
#[derive(Clone, Copy)]
pub(crate) struct Declared {
    pub(crate) sym: Sym,
    /// Of the name.
    pub(crate) span: Span,
    pub(crate) is_pub: bool,
}

pub(crate) type Names<'a> = HashMap<&'a str, Declared>;

/// What stands before the first `.`, and the rest. `None` for a name of this file.
fn parts(name: &str) -> Option<(&str, &str)> {
    name.split_once('.')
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
    fn use_of(&self, prefix: &str) -> Option<&crate::files::Use> {
        self.p.files[self.p.viewer as usize].uses.iter().find(|u| u.prefix == prefix)
    }

    /// What the name means here. `None` also for a private name of another file.
    pub(crate) fn declared(&self, name: &str) -> Option<Declared> {
        match parts(name) {
            None => self.own_names().get(name).copied(),
            Some((prefix, inside)) => self.names[self.use_of(prefix)?.file? as usize].get(inside).copied().filter(|d| d.is_pub),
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

    /// The fix for a name that is taken. `other` is the usual one. A file can get another name
    /// too, and that is often less to change.
    pub(crate) fn free_name(&self, name: &str, other: &str) -> String {
        match self.use_of(name) {
            Some(u) => format!("{other}, or write `use {} as {name}_file;` and `{name}_file.` before each name of that file", u.path),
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
                let (message, fix) = match first {
                    Some(first) if first.path == u.path => (format!("`{line}` appears twice"), "remove this line".to_string()),
                    Some(first) => {
                        let message = format!("two files have the name `{}` here: the other one is on line {}", u.prefix, line_mark(first.span.start));
                        // The folder tells the two apart, if there is one.
                        let folder = u.path.rsplit('/').nth(1).filter(|f| *f != "..").unwrap_or("other");
                        (message, format!("write `use {} as {folder}_{};`", u.path, last_part(&u.path)))
                    }
                    None => match self.built_in(&u.prefix) {
                        Some(message) => (message, format!("write `use {} as {}_file;`", u.path, u.prefix)),
                        None => continue,
                    },
                };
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

    // ------------------------------------------------------------ names that are not known

    /// The word that declares it.
    fn word_of(&self, sym: Sym) -> &'static str {
        match sym {
            Sym::Const(_) => "const",
            Sym::Func(_) => "fn",
            Sym::Struct(_) => "struct",
            Sym::Enum(e) if self.p.enums[e as usize].is_error => "error",
            Sym::Enum(_) => "enum",
            Sym::Generic(g) if self.generics[g as usize].is_struct => "struct",
            Sym::Generic(_) => "enum",
        }
    }

    /// How to make it `pub`.
    fn make_pub(&self, name: &str, declared: Declared) -> String {
        format!("write `pub {} {name}` on line {}", self.word_of(declared.sym), line_mark(declared.span.start))
    }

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
        let path = &self.p.files[file as usize].name;
        let (code, message, fix) = match self.names[file as usize].get(inside) {
            Some(d) => {
                let other = if matches!(d.sym, Sym::Func(_)) { ", or call a `pub` function" } else { "" };
                ("C023", format!("`{inside}` is private in `{path}`"), self.make_pub(inside, *d) + other)
            }
            None => {
                let mut near: Vec<(u32, String)> = self.names[file as usize].iter().filter(|(_, d)| d.is_pub).map(|(n, d)| (d.span.start, format!("{prefix}.{n}"))).collect();
                near.sort();
                let fix = if self.own_names().contains_key(inside) { Some(format!("write `{inside}`, which this file declares")) } else { similar(name, near.iter().map(|(_, n)| n.as_str())) };
                let fix = fix.unwrap_or_else(|| format!("write the right name, or declare `{inside}` with `pub` in `{path}`"));
                ("C002", format!("unknown {what} `{name}`: `{path}` does not declare it"), fix)
            }
        };
        if self.once(&format!("{what} {name}")) {
            self.report(code, message, at, Some(fix));
        }
        true
    }

    /// `is_name_of_files` for a name without a `.`.
    fn is_without_prefix(&mut self, name: &str, what: &str, at: Span) -> bool {
        let viewer = self.p.viewer;
        if self.use_of(name).is_some() {
            self.report("C003", format!("`{name}` is a file, not a {what}"), at, Some(format!("write `{name}.` and then a name that this file declares with `pub`")));
            return true;
        }
        let uses = &self.p.files[viewer as usize].uses;
        // `use lexer as lx;` and then `lexer.MAX`.
        if let Some(prefix) = uses.iter().find(|u| u.path == name).map(|u| u.prefix.clone()) {
            self.report("C002", format!("unknown {what} `{name}`"), at, Some(format!("write `{prefix}.`, the name of this file in its `use` line")));
            self.needed.insert((viewer, prefix));
            return true;
        }
        let found = uses.iter().find_map(|u| Some((u.prefix.clone(), *self.names[u.file? as usize].get(name)?)));
        let fix = match found {
            Some((prefix, d)) => {
                self.needed.insert((viewer, prefix.clone()));
                let more = if d.is_pub { String::new() } else { format!(", and {}", self.make_pub(name, d)) };
                format!("write `{prefix}.{name}`{more}")
            }
            // `lexer.MAX` without the `use` line. A call or a type `lexer` would mean something else.
            None if what == "name" && self.p.files[viewer as usize].near.has(name) => format!("add `use {name};` at the top of the file"),
            None => return false,
        };
        if self.once(&format!("{what} {name}")) {
            self.report("C002", format!("unknown {what} `{name}`"), at, Some(fix));
        }
        true
    }

    // ------------------------------------------------------------ what `pub` shows

    /// C023 for each private type in this written type of a `pub` declaration.
    pub(crate) fn no_private_types(&mut self, id: TypeId, owner: &str) {
        let ast = self.ast;
        let t = &ast.types[id as usize];
        match &t.kind {
            TypeKind::Named { name, args } => {
                // The whole `Pair<Int, Text>` is the place of the type, but the name is enough.
                let at = Span { start: t.span.start, end: t.span.end.min(t.span.start + name.len() as u32) };
                self.no_private_type(name, at, owner);
                args.iter().for_each(|a| self.no_private_types(*a, owner));
            }
            TypeKind::Array { elem, .. } | TypeKind::Run(elem) => self.no_private_types(*elem, owner),
        }
    }

    /// Only the first place of each type: one word is the fix for all of them.
    pub(crate) fn no_private_type(&mut self, name: &str, at: Span, owner: &str) {
        let is_param = self.is_type_param(name);
        let Some(d) = self.declared(name).filter(|d| !d.is_pub && !is_param) else { return };
        if matches!(d.sym, Sym::Func(_) | Sym::Const(_)) || !self.once(&format!("private {name}")) {
            return;
        }
        let message = format!("`{owner}` is `pub`, but the type `{name}` in it is private");
        self.report("C023", message, at, Some(self.make_pub(name, d)));
    }

    /// C023 for what a caller in another file cannot call or name in the `requires` of the `pub`
    /// function `f`.
    pub(crate) fn no_private_conditions(&mut self, f: usize) {
        let func = &self.p.funcs[f];
        if !func.is_pub {
            return;
        }
        let owner = func.name.clone();
        let mut open: Vec<typed::ExprId> = func.requires.iter().rev().map(|c| c.expr).collect();
        while let Some(id) = open.pop() {
            open.extend(children(&self.p, id).into_iter().rev());
            let at = self.p.exprs[id as usize].span;
            let (name, span) = match &self.p.exprs[id as usize].kind {
                TExprKind::Call { func, .. } if !self.p.funcs[*func as usize].is_pub => (self.p.funcs[*func as usize].name.clone(), self.p.funcs[*func as usize].span),
                _ => match self.p.const_at(at) {
                    Some((_, c)) if !c.is_pub => (c.name.clone(), c.span),
                    _ => continue,
                },
            };
            let Some(d) = self.declared(&name).filter(|d| d.span == span) else { continue };
            if self.once(&format!("private {name}")) {
                let message = format!("a `requires` of the `pub` function `{owner}` needs `{name}`, which is private, so another file cannot check it");
                self.report("C023", message, at, Some(self.make_pub(&name, d)));
            }
        }
    }
}
