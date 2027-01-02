// Formatter: prints a syntax tree back as the one canonical text of a program,
// and puts every comment back.
//
// Called by: `cli.rs` (`vet fmt`), `types.rs` and `parser.rs` (literals and `output_texts` in a `fix`) and tests. Depends on: `ast.rs` only. It works
// from the tree and `Ast::line_starts`, and never copies from `Ast::text`.
// Related: `parser.rs` (`dump` is the test of meaning: format, parse again,
// compare the dumps) and `design.md` "Language" (the reference layout).
//
// Layout rules:
// - 2 spaces per level, at most 100 columns, `{` on the same line, except a
//   function with clauses: its `{` is alone on a line.
// - A list that does not fit on a line gets one item per line and a trailing
//   comma. A `match` or `catch` with arms always has one arm per line.
//   Arms of a `match` statement are blocks and have no comma.
// - `prints` and `prints_error` of an `example` each get a line when the clause does not
//   fit on one line.
// - Blank lines, one rule: exactly one blank line between top-level items, except
//   between two constants or two `use` lines, where the source decides as below. In
//   every other place the source keeps at most one blank line between two
//   lines of output, and a blank line directly after `{` or before `}` is
//   dropped. Blank lines inside an expression are dropped.
//
// Parentheses are not in the tree, so they are added from the tree alone, where
// the meaning needs them: precedence, left associativity (`a - (b - c)`),
// comparisons that do not chain, an operator expression under a unary operator,
// `?`, `catch`, `.` or `[`, a `take` before `.` or `[`, and a struct literal in the header of `if`, `while`,
// `for` and `match` (the `ns` flag below, the parser's `no_struct`).
//
// Comments: every `//` comment is placed exactly once, so none is lost. A
// comment on the line of code before it stays at the end of that line. A
// comment on its own line stays above the next statement, item, field, variant,
// clause or arm. A comment that sits inside something that is printed on one
// line (an expression, a signature, a header, a variant) moves above its
// statement or item. Comments before `else` move above the `if`. Comments
// between the arms of a `match` or `catch` stay between the arms.
//
// Constraints:
// - Layout depends on the tree and the comments only, so formatting twice
//   gives the same text as once.
// - Shortcut: a line that cannot be broken (a long name or text, a long `a.b.c` chain)
//   stays too wide. Break points are call arguments, elements of arrays and lists,
//   struct literal fields, signature parameters and binary operators.
// - This file is ported to Vet next, so new code here has no closures and no macros.

use crate::ast::*;
use crate::lexer::Span;

const WIDTH: usize = 100;

pub fn format(ast: &Ast) -> String {
    let mut f = Fmt { ast, done: vec![false; ast.comments.len()], out: Vec::new(), last_end: None };
    f.file();
    f.finish()
}

fn pad(n: usize) -> String {
    " ".repeat(n)
}

fn width(s: &str) -> usize {
    s.chars().count()
}

/// The column behind `text`, which starts at column `col`.
fn column_after(text: &str, col: usize) -> usize {
    match text.rfind('\n') {
        Some(i) => width(&text[i + 1..]),
        None => col + width(text),
    }
}

fn in_any(pos: u32, ranges: &[(u32, u32)]) -> bool {
    ranges.iter().any(|(lo, hi)| *lo <= pos && pos < *hi)
}

/// Digits only, never an exponent, and always a `.`: the lexer has no exponent form.
/// Also for a `fix` that shows a Float. The one in `value.rs` is for output.
pub fn float_text(f: f64) -> String {
    let s = format!("{f}");
    if s.contains('.') { s } else { format!("{s}.0") }
}

pub fn text_lit(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `'c'`. The lexer made the number from a character, so there always is one.
pub fn char_lit(number: u32) -> String {
    let mut out = String::from("'");
    match char::from_u32(number) {
        Some('\n') => out.push_str("\\n"),
        Some('\t') => out.push_str("\\t"),
        Some('\r') => out.push_str("\\r"),
        Some('\\') => out.push_str("\\\\"),
        Some('\'') => out.push_str("\\'"),
        Some(c) => out.push(c),
        None => {}
    }
    out.push('\'');
    out
}

fn pub_word(is_pub: bool) -> &'static str {
    if is_pub { "pub " } else { "" }
}

/// `Pair<A, B>` as a declaration writes it, or only the name.
fn with_type_params(name: &Ident, params: &[Ident]) -> String {
    let mut text = name.name.clone();
    for (i, param) in params.iter().enumerate() {
        text.push_str(if i == 0 { "<" } else { ", " });
        text.push_str(&param.name);
    }
    if !params.is_empty() {
        text.push('>');
    }
    text
}

/// `prints "b\n"` and `prints_error ""`, those that are there. Also for a `fix`.
pub fn output_texts(output: &Output) -> Vec<String> {
    let mut texts = Vec::new();
    if let Some(prints) = &output.prints {
        let mut text = String::from("prints ");
        text.push_str(&text_lit(prints));
        texts.push(text);
    }
    if let Some(prints_error) = &output.prints_error {
        let mut text = String::from("prints_error ");
        text.push_str(&text_lit(prints_error));
        texts.push(text);
    }
    texts
}

fn path_text(p: &VariantPath) -> String {
    format!("{}.{}", p.ty.name, p.variant.name)
}

fn pattern_text(p: &Pattern) -> String {
    match &p.kind {
        PatternKind::Wildcard => "_".to_string(),
        PatternKind::Int { negative, magnitude } => format!("{}{}", if *negative { "-" } else { "" }, magnitude),
        PatternKind::Bool(b) => b.to_string(),
        PatternKind::Char(c) => char_lit(*c),
        PatternKind::Text(s) => text_lit(s),
        PatternKind::Const(name) => name.clone(),
        PatternKind::Variant { path, fields } if fields.is_empty() => path_text(path),
        PatternKind::Variant { path, fields } => {
            let mut out = path_text(path);
            let mut before = " { ";
            for f in fields {
                out.push_str(before);
                out.push_str(&f.field.name);
                if f.name.name != f.field.name {
                    out.push_str(": ");
                    out.push_str(&f.name.name);
                }
                before = ", ";
            }
            out.push_str(" }");
            out
        }
        PatternKind::Or(sides) => {
            let mut out = String::new();
            for (i, side) in sides.iter().enumerate() {
                if i > 0 {
                    out.push_str(" | ");
                }
                out.push_str(&pattern_text(side));
            }
            out
        }
    }
}

/// How tightly an expression binds: binary operators 1 to 5 (`BinOp::prec`),
/// unary 6, `take` 7, everything else (names, literals, calls, `.`, `[`, `?`) 8.
/// `take x?` is `(take x)?`, but `take x.a` is not `(take x).a`: only `.` and `[`
/// need parentheses around a `take`.
fn class(e: &Expr) -> u8 {
    match &e.kind {
        ExprKind::Binary { op, .. } => op.prec(),
        ExprKind::Unary { .. } => 6,
        ExprKind::Take(_) => 7,
        _ => 8,
    }
}

struct Fmt<'a> {
    ast: &'a Ast,
    /// Per comment: already placed in the output.
    done: Vec<bool>,
    /// Output, one entry per statement, item or comment line. An entry can hold
    /// several physical lines (a broken list), each with its own indent.
    out: Vec<String>,
    /// Source line where the last entry ended. `None` right after a `{` or a
    /// forced separation, so no blank line is added there.
    last_end: Option<u32>,
}

impl<'a> Fmt<'a> {
    // ------------------------------------------------------------ output

    fn line(&self, pos: u32) -> u32 {
        self.ast.line_of(pos)
    }

    /// Adds an entry. A blank line comes first when the source had one between
    /// this entry's start and the end of the one before.
    fn put(&mut self, text: String, start: u32, end: u32) {
        if let Some(prev) = self.last_end {
            if self.line(start) >= prev + 2 && self.out.last().is_some_and(|l| !l.is_empty()) {
                self.out.push(String::new());
            }
        }
        self.out.push(text);
        self.last_end = Some(self.line(end));
    }

    /// Adds an entry that ends with `{`: no blank line may follow it.
    fn open(&mut self, text: String, start: u32) {
        self.put(text, start, start);
        self.last_end = None;
    }

    /// A blank line between top-level items.
    fn sep(&mut self) {
        if self.out.last().is_some_and(|l| !l.is_empty()) {
            self.out.push(String::new());
        }
        self.last_end = None;
    }

    fn finish(mut self) -> String {
        // Every comment is placed by now; this only guards against a lost one.
        let rest: Vec<usize> = (0..self.done.len()).filter(|i| !self.done[*i]).collect();
        for i in rest {
            self.done[i] = true;
            let c = &self.ast.comments[i];
            let (text, s, e) = (c.text.trim_end().to_string(), c.span.start, c.span.end);
            self.put(text, s, e);
        }
        while self.out.last().is_some_and(|l| l.is_empty()) {
            self.out.pop();
        }
        if self.out.is_empty() { String::new() } else { self.out.join("\n") + "\n" }
    }

    // ------------------------------------------------------------ comments

    fn has_pending(&self, before: u32) -> bool {
        self.ast.comments.iter().zip(&self.done).any(|(c, d)| !*d && c.span.start < before)
    }

    /// Takes the comments that come before `pos`, in order, as text lines.
    fn take_before(&mut self, pos: u32) -> Vec<String> {
        let mut out = Vec::new();
        for (i, c) in self.ast.comments.iter().enumerate() {
            if !self.done[i] && c.span.start < pos {
                self.done[i] = true;
                out.push(c.text.trim_end().to_string());
            }
        }
        out
    }

    /// The first comment not placed yet, if it starts at `p` or later, before
    /// `limit`, and on the same source line as `p`.
    fn take_trailing(&mut self, p: u32, limit: u32) -> Option<String> {
        let from = self.ast.comments.partition_point(|c| c.span.start < p);
        let i = (from..self.done.len()).find(|i| !self.done[*i])?;
        let c = &self.ast.comments[i];
        if c.span.start < limit && self.line(c.span.start) == self.line(p) {
            self.done[i] = true;
            Some(c.text.trim_end().to_string())
        } else {
            None
        }
    }

    /// Puts a comment at the end of the last output line.
    fn trailing(&mut self, p: u32, limit: u32) {
        if let Some(c) = self.take_trailing(p, limit) {
            if let Some(last) = self.out.last_mut() {
                last.push(' ');
                last.push_str(&c);
            }
        }
    }

    /// Own-line comments above a node. Takes every comment before `anchor`, and
    /// the comments inside `regions` (not inside `exempt`), which move up here.
    /// The blank-line check treats moved comments as if they sat at `anchor`.
    fn lead(&mut self, ind: usize, anchor: u32, regions: &[(u32, u32)], exempt: &[(u32, u32)]) {
        let ast = self.ast;
        for (i, c) in ast.comments.iter().enumerate() {
            let s = c.span.start;
            if self.done[i] || !(s < anchor || (in_any(s, regions) && !in_any(s, exempt))) {
                continue;
            }
            self.done[i] = true;
            self.put(format!("{}{}", pad(ind), c.text.trim_end()), s.min(anchor), c.span.end.min(anchor));
        }
    }

    /// Own-line comments that remain before `until` (the `}` of a block).
    fn rest(&mut self, ind: usize, until: u32) {
        let ast = self.ast;
        for (i, c) in ast.comments.iter().enumerate() {
            if !self.done[i] && c.span.start < until {
                self.done[i] = true;
                self.put(format!("{}{}", pad(ind), c.text.trim_end()), c.span.start, c.span.end);
            }
        }
    }

    // ------------------------------------------------------------ items

    fn file(&mut self) {
        let ast = self.ast;
        for (i, item) in ast.items.iter().enumerate() {
            let limit = ast.items.get(i + 1).map_or(u32::MAX, |n| n.span().start);
            // Constants stand in one block, and so do limited types and `use` lines. `put` keeps a blank line
            // between them. The order of the `use` lines stays, because the order of the reports
            // depends on it.
            let mut is_in_block = false;
            if i > 0 {
                is_in_block = matches!((&ast.items[i - 1], item), (Item::Const(_), Item::Const(_)) | (Item::Limit(_), Item::Limit(_)) | (Item::Use(_), Item::Use(_)));
            }
            if !is_in_block {
                self.sep();
            }
            match item {
                Item::Use(u) => {
                    let mut line = "use ".to_string();
                    line.push_str(&u.path);
                    if let Some(alias) = &u.alias {
                        line.push_str(" as ");
                        line.push_str(alias);
                    }
                    line.push(';');
                    self.lead(0, u.span.start, &[], &[]);
                    self.put(line, u.span.start, u.span.end);
                }
                Item::Const(c) => {
                    let mut head = pub_word(c.is_pub).to_string();
                    head.push_str("const ");
                    head.push_str(&c.name.name);
                    head.push_str(" = ");
                    self.leaf_with(0, c.span, &head, c.value);
                }
                Item::Limit(l) => {
                    let mut head = pub_word(l.is_pub).to_string();
                    head.push_str("type ");
                    head.push_str(&l.name.name);
                    head.push_str(" = ");
                    head.push_str(&self.ty(l.base));
                    head.push_str(" where ");
                    self.leaf_with(0, l.span, &head, l.condition);
                }
                Item::Struct(s) => {
                    let members = s.fields.iter().map(|f| (self.field_text(f), f.span)).collect();
                    let mut word = pub_word(s.is_pub).to_string();
                    word.push_str("struct ");
                    self.braced(&word, &s.name, &s.type_params, s.span, members);
                }
                Item::Enum(d) | Item::Error(d) => {
                    let mut word = pub_word(d.is_pub).to_string();
                    word.push_str(if matches!(item, Item::Error(_)) { "error " } else { "enum " });
                    let members = d.variants.iter().map(|v| (self.variant_text(v), v.span)).collect();
                    self.braced(&word, &d.name, &d.type_params, d.span, members);
                }
                Item::Fn(f) => self.func(f),
            }
            self.trailing(item.span().end, limit);
        }
        self.rest(0, u32::MAX);
    }

    fn ty(&self, t: TypeId) -> String {
        match &self.ast.types[t as usize].kind {
            TypeKind::Named { name, args } => self.with_types(name, args),
            TypeKind::Array { elem, len } => format!("[{}; {}]", self.ty(*elem), len),
            TypeKind::Run(elem) => {
                let mut out = String::from("[");
                out.push_str(&self.ty(*elem));
                out.push(']');
                out
            }
        }
    }

    /// `Name`, or `Name<A, B>`.
    fn with_types(&self, name: &str, args: &[TypeId]) -> String {
        let mut out = String::from(name);
        if args.is_empty() {
            return out;
        }
        for (i, arg) in args.iter().enumerate() {
            out.push_str(if i == 0 { "<" } else { ", " });
            out.push_str(&self.ty(*arg));
        }
        out.push('>');
        out
    }

    /// `n: Int` or `edit out: Text`.
    fn param_text(&self, p: &Param) -> String {
        let mut out = String::from(p.mode.word());
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(&p.name.name);
        out.push_str(": ");
        out.push_str(&self.ty(p.ty));
        out
    }

    /// What stands before the elements of a list: `list [` or `list<Int> [`.
    fn list_head(&self, elem: Option<TypeId>) -> String {
        let mut out = String::from("list");
        if let Some(ty) = elem {
            out.push('<');
            out.push_str(&self.ty(ty));
            out.push('>');
        }
        out.push_str(" [");
        out
    }

    /// What stands before the entries of a map: `map [` or `map<Text, Int> [`.
    fn map_head(&self, types: Option<(TypeId, TypeId)>) -> String {
        match types {
            Some((key, value)) => format!("map<{}, {}> [", self.ty(key), self.ty(value)),
            None => "map [".to_string(),
        }
    }

    fn field_text(&self, f: &FieldDecl) -> String {
        format!("{}: {}", f.name.name, self.ty(f.ty))
    }

    /// `A` or `A { x: Int }`, split over lines when it does not fit.
    fn variant_text(&self, v: &VariantDecl) -> String {
        if v.fields.is_empty() {
            return v.name.name.clone();
        }
        let fields: Vec<String> = v.fields.iter().map(|f| self.field_text(f)).collect();
        let flat = format!("{} {{ {} }}", v.name.name, fields.join(", "));
        if 2 + width(&flat) + 1 <= WIDTH {
            return flat;
        }
        let mut s = format!("{} {{", v.name.name);
        for f in &fields {
            s += &format!("\n{}{f},", pad(4));
        }
        s + &format!("\n{}}}", pad(2))
    }

    /// A struct, enum or error: header, one member per line, `}`. The parser
    /// refuses a declaration without members.
    fn braced(&mut self, word: &str, name: &Ident, params: &[Ident], span: Span, members: Vec<(String, Span)>) {
        let mut header = String::from(word);
        header.push_str(&with_type_params(name, params));
        header.push_str(" {");
        let mut header_end = name.span.end;
        if let Some(last) = params.last() {
            header_end = last.span.end;
        }
        self.lead(0, span.start, &[(span.start, header_end)], &[]);
        self.open(header, span.start);
        let close = span.end - 1;
        self.trailing(header_end, members.first().map_or(close, |m| m.1.start));
        for (i, (text, m)) in members.iter().enumerate() {
            self.lead(2, m.start, &[(m.start, m.end)], &[]);
            self.put(format!("{}{text},", pad(2)), m.start, m.end);
            self.trailing(m.end, members.get(i + 1).map_or(close, |n| n.1.start));
        }
        self.rest(2, close);
        self.last_end = None;
        self.put("}".to_string(), close, span.end);
    }

    fn func(&mut self, f: &FnDecl) {
        let first_inner = f.clauses.first().map_or(f.body.span.start, |c| c.span().start);
        let mut name_end = f.name.span.end;
        if let Some(last) = f.type_params.last() {
            name_end = last.span.end;
        }
        let header_end = f.ret.map(|t| self.ast.types[t as usize].span.end)
            .or_else(|| f.params.last().map(|p| p.span.end))
            .unwrap_or(name_end);
        // Comments inside the header move above the function. With clauses, a
        // comment after the header on its line stays at the end of that line;
        // without clauses `{` ends the header line, so nothing can stay.
        let lead_end = if f.clauses.is_empty() { f.body.span.start } else { header_end };
        self.lead(0, f.span.start, &[(f.span.start, lead_end)], &[]);
        let header = self.fn_header(f);
        let has_clauses = !f.clauses.is_empty();
        if has_clauses {
            self.put(header, f.span.start, f.span.start);
            // The header can take several output lines (a broken parameter
            // list), so the source line of its start says nothing about where
            // it ends. Nothing separates it from the first clause.
            self.last_end = None;
            self.trailing(header_end, first_inner);
            for (i, c) in f.clauses.iter().enumerate() {
                let next = f.clauses.get(i + 1).map_or(f.body.span.start, |n| n.span().start);
                self.clause(c, next);
            }
            // Own-line comments between the last clause and `{`.
            self.lead(2, f.body.span.start, &[], &[]);
            self.last_end = None;
            self.put("{".to_string(), f.body.span.start, f.body.span.start);
            self.last_end = None;
        } else {
            self.open(format!("{header} {{"), f.span.start);
        }
        self.block(&f.body, 0, "");
    }

    fn fn_header(&self, f: &FnDecl) -> String {
        let mut params: Vec<String> = Vec::new();
        for p in &f.params {
            params.push(self.param_text(p));
        }
        let ret = f.ret.map_or(String::new(), |t| format!(" -> {}", self.ty(t)));
        let head = format!("{}fn {}(", if f.is_pub { "pub " } else { "" }, with_type_params(&f.name, &f.type_params));
        let flat = format!("{head}{}){ret}", params.join(", "));
        // A function without clauses also needs room for ` {`.
        let room = if f.clauses.is_empty() { 2 } else { 0 };
        if width(&flat) + room <= WIDTH {
            return flat;
        }
        let mut s = head;
        for p in &params {
            s += &format!("\n{}{p},", pad(2));
        }
        s + &format!("\n){ret}")
    }

    fn clause(&mut self, c: &Clause, limit: u32) {
        let span = c.span();
        let (prefix, expr, suffix) = match c {
            Clause::Where { bounds, .. } => {
                let mut line = pad(2);
                line.push_str("where ");
                for (i, (name, ability)) in bounds.iter().enumerate() {
                    if i > 0 {
                        line.push_str(", ");
                    }
                    line.push_str(&name.name);
                    line.push_str(": ");
                    line.push_str(&ability.name);
                }
                self.lead(2, span.start, &[(span.start, span.end)], &[]);
                self.put(line, span.start, span.end);
                self.trailing(span.end, limit);
                return;
            }
            Clause::Effects { names, .. } | Clause::Errors { names, .. } => {
                let kw = if matches!(c, Clause::Effects { .. }) { "effects" } else { "errors" };
                let list: Vec<&str> = names.iter().map(|n| n.name.as_str()).collect();
                self.lead(2, span.start, &[(span.start, span.end)], &[]);
                self.put(format!("{}{kw} {}", pad(2), list.join(", ")), span.start, span.end);
                self.trailing(span.end, limit);
                return;
            }
            Clause::Requires { debug, expr, .. } => (format!("{}requires ", if *debug { "debug " } else { "" }), *expr, String::new()),
            Clause::Ensures { debug, expr, .. } => (format!("{}ensures ", if *debug { "debug " } else { "" }), *expr, String::new()),
            Clause::Example { expr, output: Some(output), .. } => {
                self.output_example(*expr, output, span, limit);
                return;
            }
            Clause::Example { expr, fails, .. } => {
                ("example ".to_string(), *expr, fails.as_ref().map_or(String::new(), |p| format!(" fails {}", path_text(p))))
            }
        };
        let mut exempt = Vec::new();
        self.arm_gaps(expr, &mut exempt);
        self.lead(2, span.start, &[(span.start, span.end)], &exempt);
        let col = 2 + width(&prefix);
        let e = self.render(expr, 2, col, width(&suffix), true);
        self.put(format!("{}{prefix}{e}{suffix}", pad(2)), span.start, span.end);
        self.trailing(span.end, limit);
    }

    /// An example with expected output: all on one line if it fits, else each text on a line
    /// of its own. A long text stays whole, because its literal has only one form.
    fn output_example(&mut self, expr: ExprId, output: &Output, span: Span, limit: u32) {
        let mut exempt = Vec::new();
        self.arm_gaps(expr, &mut exempt);
        self.lead(2, span.start, &[(span.start, span.end)], &exempt);
        let mut line = pad(2);
        line.push_str("example ");
        let col = width(&line);
        let texts = output_texts(output);
        let mut fits = false;
        if let Some(flat) = self.flat(expr, true) {
            let mut all = col + width(&flat);
            for text in &texts {
                all += 1 + width(text);
            }
            fits = all <= WIDTH;
        }
        line.push_str(&self.render(expr, 2, col, 0, true));
        for text in &texts {
            if fits {
                line.push(' ');
            } else {
                line.push('\n');
                line.push_str(&pad(4));
            }
            line.push_str(text);
        }
        self.put(line, span.start, span.end);
        self.trailing(span.end, limit);
    }

    // ------------------------------------------------------------ statements

    /// Contents and closing line of a block whose opening line (ending in `{`)
    /// is already written. `tail` follows the `}` (` else {`).
    fn block(&mut self, b: &Block, ind: usize, tail: &str) {
        let ast = self.ast;
        let close = b.span.end - 1;
        let reopens = tail.ends_with('{');
        if b.stmts.is_empty() && !self.has_pending(b.span.end) {
            if let Some(last) = self.out.last_mut() {
                last.push('}');
                last.push_str(tail);
            }
            self.last_end = if reopens { None } else { Some(self.line(b.span.end)) };
            return;
        }
        let first = b.stmts.first().map_or(close, |s| ast.stmts[*s as usize].span.start);
        self.trailing(b.span.start + 1, first);
        for (i, sid) in b.stmts.iter().enumerate() {
            let limit = b.stmts.get(i + 1).map_or(close, |n| ast.stmts[*n as usize].span.start);
            self.stmt(*sid, ind + 2, limit);
        }
        self.rest(ind + 2, close);
        self.last_end = None;
        self.put(format!("{}}}{tail}", pad(ind)), close, b.span.end);
        self.last_end = if reopens { None } else { Some(self.line(b.span.end)) };
    }

    fn stmt(&mut self, sid: StmtId, ind: usize, limit: u32) {
        let ast = self.ast;
        let s = &ast.stmts[sid as usize];
        let span = s.span;
        match &s.kind {
            StmtKind::Let { is_var, name, init } => {
                let prefix = format!("{} {} = ", if *is_var { "var" } else { "let" }, name.name);
                self.leaf_comments(ind, span, &[*init]);
                let e = self.render(*init, ind, ind + width(&prefix), 1, false);
                self.leaf(ind, span, &format!("{prefix}{e};"));
            }
            StmtKind::Assign { target, value } => {
                self.leaf_comments(ind, span, &[*target, *value]);
                let t = self.render(*target, ind, ind, 3, false);
                let col = ind + width(t.lines().last().unwrap_or("")) + 3;
                let v = self.render(*value, ind, col, 1, false);
                self.leaf(ind, span, &format!("{t} = {v};"));
            }
            StmtKind::Expr(e) => self.leaf_with(ind, span, "", *e),
            StmtKind::Return(Some(e)) => self.leaf_with(ind, span, "return ", *e),
            StmtKind::Fail(e) => self.leaf_with(ind, span, "fail ", *e),
            StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {
                let text = match &s.kind {
                    StmtKind::Break => "break;",
                    StmtKind::Continue => "continue;",
                    _ => "return;",
                };
                self.leaf_comments(ind, span, &[]);
                self.leaf(ind, span, text);
            }
            StmtKind::If { .. } => self.if_stmt(sid, ind),
            StmtKind::While { cond, body } => {
                let mut exempt = Vec::new();
                self.arm_gaps(*cond, &mut exempt);
                self.lead(ind, span.start, &[(span.start, body.span.start)], &exempt);
                let c = self.render(*cond, ind, ind + 6, 2, true);
                self.open(format!("{}while {c} {{", pad(ind)), span.start);
                self.block(body, ind, "");
            }
            StmtKind::For { var, start, end, body } => {
                let mut exempt = Vec::new();
                self.arm_gaps(*start, &mut exempt);
                self.arm_gaps(*end, &mut exempt);
                self.lead(ind, span.start, &[(span.start, body.span.start)], &exempt);
                let prefix = format!("for {} in ", var.name);
                let a = self.render(*start, ind, ind + width(&prefix), 2, true);
                let b = self.render(*end, ind, ind + width(&prefix) + width(&a) + 2, 2, true);
                self.open(format!("{}{prefix}{a}..{b} {{", pad(ind)), span.start);
                self.block(body, ind, "");
            }
            StmtKind::ForEach { var, items, body } => {
                let mut exempt = Vec::new();
                self.arm_gaps(*items, &mut exempt);
                self.lead(ind, span.start, &[(span.start, body.span.start)], &exempt);
                let mut text = pad(ind);
                text.push_str("for ");
                text.push_str(&var.name);
                text.push_str(" in ");
                let items = self.render(*items, ind, width(&text), 2, true);
                text.push_str(&items);
                text.push_str(" {");
                self.open(text, span.start);
                self.block(body, ind, "");
            }
            StmtKind::Match { scrutinee, arms } => self.match_stmt(span, *scrutinee, arms, ind),
        }
        self.trailing(span.end, limit);
    }

    /// Call this before `render` of the parts of a statement that `leaf` prints.
    /// Comments inside it move above it, except the ones between the arms of a
    /// `match` or `catch`, which `render` places itself.
    fn leaf_comments(&mut self, ind: usize, span: Span, exprs: &[ExprId]) {
        let mut exempt = Vec::new();
        for e in exprs {
            self.arm_gaps(*e, &mut exempt);
        }
        self.lead(ind, span.start, &[(span.start, span.end)], &exempt);
    }

    /// A statement printed as one entry.
    fn leaf(&mut self, ind: usize, span: Span, text: &str) {
        self.put(format!("{}{text}", pad(ind)), span.start, span.end);
    }

    /// A statement that is a keyword, or nothing, and one expression.
    fn leaf_with(&mut self, ind: usize, span: Span, keyword: &str, e: ExprId) {
        self.leaf_comments(ind, span, &[e]);
        let e = self.render(e, ind, ind + width(keyword), 1, false);
        self.leaf(ind, span, &format!("{keyword}{e};"));
    }

    fn if_stmt(&mut self, sid: StmtId, ind: usize) {
        let ast = self.ast;
        let top = ast.stmts[sid as usize].span;
        // Everything between `if` and a `{`, and between a `}` and the next
        // `else`, moves above the statement: it cannot stay in `} else {`.
        let mut regions = Vec::new();
        let mut exempt = Vec::new();
        let mut cur = sid;
        loop {
            let StmtKind::If { cond, then, otherwise } = &ast.stmts[cur as usize].kind else { unreachable!() };
            regions.push((ast.stmts[cur as usize].span.start, then.span.start));
            self.arm_gaps(*cond, &mut exempt);
            match otherwise {
                Some(Else::Block(b)) => {
                    regions.push((then.span.end, b.span.start));
                    break;
                }
                Some(Else::If(n)) => {
                    regions.push((then.span.end, ast.stmts[*n as usize].span.start));
                    cur = *n;
                }
                None => break,
            }
        }
        self.lead(ind, top.start, &regions, &exempt);
        let StmtKind::If { cond, .. } = &ast.stmts[sid as usize].kind else { unreachable!() };
        let c = self.render(*cond, ind, ind + 3, 2, true);
        self.open(format!("{}if {c} {{", pad(ind)), top.start);
        self.else_chain(sid, ind);
    }

    /// The rest of an `if` chain whose head is already written.
    fn else_chain(&mut self, sid: StmtId, ind: usize) {
        let ast = self.ast;
        let StmtKind::If { then, otherwise, .. } = &ast.stmts[sid as usize].kind else { unreachable!() };
        match otherwise {
            None => self.block(then, ind, ""),
            Some(Else::Block(b)) => {
                self.block(then, ind, " else {");
                self.block(b, ind, "");
            }
            Some(Else::If(n)) => {
                let StmtKind::If { cond, .. } = &ast.stmts[*n as usize].kind else { unreachable!() };
                let c = self.render(*cond, ind, ind + 10, 2, true);
                self.block(then, ind, &format!(" else if {c} {{"));
                self.else_chain(*n, ind);
            }
        }
    }

    fn match_stmt(&mut self, span: Span, scrutinee: ExprId, arms: &[StmtArm], ind: usize) {
        let ast = self.ast;
        let mut exempt = Vec::new();
        self.arm_gaps(scrutinee, &mut exempt);
        let scrut_end = ast.exprs[scrutinee as usize].span.end;
        self.lead(ind, span.start, &[(span.start, scrut_end)], &exempt);
        let s = self.render(scrutinee, ind, ind + 6, 2, true);
        let head = format!("{}match {s} {{", pad(ind));
        let close = span.end - 1;
        if arms.is_empty() && !self.has_pending(span.end) {
            self.put(format!("{head}}}"), span.start, span.end);
            return;
        }
        self.open(head, span.start);
        self.trailing(scrut_end, arms.first().map_or(close, |a| a.span.start));
        for (i, a) in arms.iter().enumerate() {
            let limit = arms.get(i + 1).map_or(close, |n| n.span.start);
            self.lead(ind + 2, a.span.start, &[(a.span.start, a.body.span.start)], &[]);
            self.open(format!("{}{} => {{", pad(ind + 2), pattern_text(&a.pat)), a.span.start);
            self.block(&a.body, ind + 2, "");
            self.trailing(a.span.end, limit);
        }
        self.rest(ind + 2, close);
        self.last_end = None;
        self.put(format!("{}}}", pad(ind)), close, span.end);
    }

    // ------------------------------------------------------------ expressions

    /// Source ranges where a comment stays between the arms of a `match` or
    /// `catch` inside `id`: before each arm, and before the closing `}`.
    fn arm_gaps(&self, id: ExprId, out: &mut Vec<(u32, u32)>) {
        let ast = self.ast;
        let e = &ast.exprs[id as usize];
        if let ExprKind::Catch { call: first, arms } | ExprKind::Match { scrutinee: first, arms } = &e.kind {
            let mut lo = ast.exprs[*first as usize].span.end;
            for a in arms {
                out.push((lo, a.span.start));
                lo = a.span.end;
            }
            if !arms.is_empty() {
                out.push((lo, e.span.end));
            }
        }
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Text(_) | ExprKind::Name(_) => {}
            ExprKind::Char(_) | ExprKind::TypedName { .. } => {}
            ExprKind::Take(x) | ExprKind::Edit(x) | ExprKind::Named { value: x, .. } => self.arm_gaps(*x, out),
            ExprKind::List { items, .. } | ExprKind::Map { entries: items, .. } => {
                for x in items {
                    self.arm_gaps(*x, out);
                }
            }
            ExprKind::ListRepeat { value, count, .. } => {
                self.arm_gaps(*value, out);
                self.arm_gaps(*count, out);
            }
            ExprKind::Part { base, from, to } => {
                self.arm_gaps(*base, out);
                self.arm_gaps(*from, out);
                self.arm_gaps(*to, out);
            }
            ExprKind::Array(xs) => xs.iter().for_each(|x| self.arm_gaps(*x, out)),
            ExprKind::Call { args, .. } => args.iter().for_each(|x| self.arm_gaps(*x, out)),
            ExprKind::Repeat { elem, .. } => self.arm_gaps(*elem, out),
            ExprKind::StructLit { fields, .. } => fields.iter().for_each(|f| self.arm_gaps(f.value, out)),
            ExprKind::Unary { operand, .. } => self.arm_gaps(*operand, out),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.arm_gaps(*lhs, out);
                self.arm_gaps(*rhs, out);
            }
            ExprKind::Field { base, .. } => self.arm_gaps(*base, out),
            ExprKind::Index { base, index } => {
                self.arm_gaps(*base, out);
                self.arm_gaps(*index, out);
            }
            ExprKind::Try(x) | ExprKind::Fail(x) => self.arm_gaps(*x, out),
            ExprKind::Catch { call, arms } => {
                self.arm_gaps(*call, out);
                arms.iter().for_each(|a| self.arm_gaps(a.value, out));
            }
            ExprKind::Match { scrutinee, arms } => {
                self.arm_gaps(*scrutinee, out);
                arms.iter().for_each(|a| self.arm_gaps(a.value, out));
            }
        }
    }

    /// The expression on one line, or `None` when it holds a `match` or `catch`
    /// with arms (those always take several lines). `ns` is true where the
    /// parser refuses a bare struct literal.
    fn flat(&self, id: ExprId, ns: bool) -> Option<String> {
        let ast = self.ast;
        let list = |xs: &[ExprId]| -> Option<String> {
            Some(xs.iter().map(|x| self.flat(*x, false)).collect::<Option<Vec<_>>>()?.join(", "))
        };
        Some(match &ast.exprs[id as usize].kind {
            ExprKind::Int(n) => n.to_string(),
            ExprKind::Float(f) => float_text(*f),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Text(s) => text_lit(s),
            ExprKind::Char(c) => char_lit(*c),
            ExprKind::Name(n) => n.clone(),
            ExprKind::TypedName { name, args } => self.with_types(&name.name, args),
            ExprKind::Take(x) => {
                let mut out = String::from("take ");
                out.push_str(&self.flat(*x, ns)?);
                out
            }
            ExprKind::Edit(x) => {
                let mut out = String::from("edit ");
                out.push_str(&self.flat(*x, ns)?);
                out
            }
            ExprKind::List { elem, items } => {
                let mut out = self.list_head(*elem);
                for (i, x) in items.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&self.flat(*x, false)?);
                }
                out.push(']');
                out
            }
            ExprKind::Map { types, entries } => {
                let entry = |e: &[ExprId]| Some(format!("{}: {}", self.flat(e[0], false)?, self.flat(e[1], false)?));
                let entries: Vec<String> = entries.chunks(2).map(entry).collect::<Option<_>>()?;
                format!("{}{}]", self.map_head(*types), entries.join(", "))
            }
            ExprKind::ListRepeat { elem, value, count } => {
                let mut out = self.list_head(*elem);
                out.push_str(&self.flat(*value, false)?);
                out.push_str("; ");
                out.push_str(&self.flat(*count, false)?);
                out.push(']');
                out
            }
            ExprKind::Part { base, from, to } => {
                let mut out = self.operand(*base, 8, ns)?;
                out.push('[');
                out.push_str(&self.flat(*from, false)?);
                out.push_str("..");
                out.push_str(&self.flat(*to, false)?);
                out.push(']');
                out
            }
            ExprKind::Array(xs) => format!("[{}]", list(xs)?),
            ExprKind::Repeat { elem, len } => format!("[{}; {}]", self.flat(*elem, false)?, len),
            ExprKind::StructLit { path, args, fields } => {
                let p = self.lit_path(path, args);
                let body = if fields.is_empty() {
                    format!("{p} {{}}")
                } else {
                    let fs = fields
                        .iter()
                        .map(|f| Some(format!("{}: {}", f.name.name, self.flat(f.value, false)?)))
                        .collect::<Option<Vec<_>>>()?;
                    format!("{p} {{ {} }}", fs.join(", "))
                };
                if ns { format!("({body})") } else { body }
            }
            ExprKind::Unary { op, operand } => format!("{}{}", op.symbol(), self.operand(*operand, 6, ns)?),
            ExprKind::Binary { op, lhs, rhs } => {
                let (l, r) = Self::needs(*op);
                format!("{} {} {}", self.operand(*lhs, l, ns)?, op.symbol(), self.operand(*rhs, r, ns)?)
            }
            ExprKind::Field { base, name } => format!("{}.{}", self.operand(*base, 8, ns)?, name.name),
            ExprKind::Index { base, index } => format!("{}[{}]", self.operand(*base, 8, ns)?, self.flat(*index, false)?),
            ExprKind::Call { callee, args } => format!("{}({})", callee.name, list(args)?),
            ExprKind::Named { name, value } => format!("{}={}", name.name, self.flat(*value, false)?),
            ExprKind::Try(x) => format!("{}?", self.operand(*x, 7, ns)?),
            ExprKind::Fail(x) => format!("fail {}", self.flat(*x, ns)?),
            ExprKind::Catch { call, arms } if arms.is_empty() => format!("{} catch {{}}", self.operand(*call, 7, ns)?),
            ExprKind::Match { scrutinee, arms } if arms.is_empty() => format!("match {} {{}}", self.flat(*scrutinee, true)?),
            ExprKind::Catch { .. } | ExprKind::Match { .. } => return None,
        })
    }

    /// `Name`, `Name.Variant` or `Name<A>.Variant` before the fields of a literal.
    fn lit_path(&self, path: &[Ident], args: &[TypeId]) -> String {
        let mut out = String::new();
        for (i, part) in path.iter().enumerate() {
            if i == 0 {
                out.push_str(&self.with_types(&part.name, args));
            } else {
                out.push('.');
                out.push_str(&part.name);
            }
        }
        out
    }

    /// Lowest `class` the left and right operand of `op` may have without
    /// parentheses. Operators are left associative, so the right side needs a
    /// higher class. Comparisons do not chain, so both sides do.
    fn needs(op: BinOp) -> (u8, u8) {
        let p = op.prec();
        (if p == 3 { p + 1 } else { p }, p + 1)
    }

    fn operand(&self, id: ExprId, min_class: u8, ns: bool) -> Option<String> {
        if class(&self.ast.exprs[id as usize]) < min_class {
            Some(format!("({})", self.flat(id, false)?))
        } else {
            self.flat(id, ns)
        }
    }

    /// Like `operand`, with line breaking.
    fn child(&mut self, id: ExprId, min_class: u8, ind: usize, col: usize, tail: usize, ns: bool) -> String {
        if class(&self.ast.exprs[id as usize]) < min_class {
            format!("({})", self.render(id, ind, col + 1, tail + 1, false))
        } else {
            self.render(id, ind, col, tail, ns)
        }
    }

    /// The expression as text. `ind` is the indent of the line it starts on,
    /// `col` the column where it starts, `tail` the width of what follows it on
    /// its last line. Later lines of the result carry their own indent.
    fn render(&mut self, id: ExprId, ind: usize, col: usize, tail: usize, ns: bool) -> String {
        if let Some(f) = self.flat(id, ns) {
            if col + width(&f) + tail <= WIDTH {
                return f;
            }
        }
        let ast = self.ast;
        let e = &ast.exprs[id as usize];
        match &e.kind {
            ExprKind::Call { callee, args } => {
                let items: Vec<String> = args.iter().map(|a| self.render(*a, ind + 2, ind + 2, 1, false)).collect();
                Self::broken(format!("{}(", callee.name), items, ")", ind)
            }
            ExprKind::Array(xs) => {
                let items: Vec<String> = xs.iter().map(|a| self.render(*a, ind + 2, ind + 2, 1, false)).collect();
                Self::broken("[".to_string(), items, "]", ind)
            }
            ExprKind::Repeat { elem, len } => {
                let el = self.render(*elem, ind, col + 1, 2 + width(&len.to_string()), false);
                format!("[{el}; {len}]")
            }
            ExprKind::Edit(x) => {
                let mut out = String::from("edit ");
                out.push_str(&self.render(*x, ind, col + 5, tail, ns));
                out
            }
            ExprKind::Named { name, value } => {
                let start = format!("{}=", name.name);
                let value = self.render(*value, ind, col + width(&start), tail, ns);
                start + &value
            }
            ExprKind::List { elem, items } if !items.is_empty() => {
                let mut texts = Vec::new();
                for x in items {
                    texts.push(self.render(*x, ind + 2, ind + 2, 1, false));
                }
                Self::broken(self.list_head(*elem), texts, "]", ind)
            }
            ExprKind::Map { types, entries } if !entries.is_empty() => {
                let mut texts = Vec::new();
                for entry in entries.chunks(2) {
                    let mut text = self.render(entry[0], ind + 2, ind + 2, 1, false);
                    text.push_str(": ");
                    text.push_str(&self.render(entry[1], ind + 2, column_after(&text, ind + 2), 1, false));
                    texts.push(text);
                }
                Self::broken(self.map_head(*types), texts, "]", ind)
            }
            ExprKind::ListRepeat { elem, value, count } => {
                // As `[value; 3]`: the line breaks inside the value, and then inside the number.
                let mut after_value = 2;
                if let Some(count) = self.flat(*count, false) {
                    after_value = width(&count) + 3 + tail;
                }
                let mut out = self.list_head(*elem);
                out.push_str(&self.render(*value, ind, col + width(&out), after_value, false));
                out.push_str("; ");
                out.push_str(&self.render(*count, ind, column_after(&out, col), tail + 1, false));
                out.push(']');
                out
            }
            ExprKind::Part { base, from, to } => {
                // The base breaks first, if the ends then fit behind its last line.
                let mut ends = 0;
                let mut after_from = 2;
                if let Some(to) = self.flat(*to, false) {
                    after_from = width(&to) + 3 + tail;
                    if let Some(from) = self.flat(*from, false) {
                        ends = 1 + width(&from) + after_from;
                    }
                }
                if ind + 1 + ends > WIDTH {
                    ends = 0;
                }
                let mut out = self.child(*base, 8, ind, col, ends, ns);
                out.push('[');
                out.push_str(&self.render(*from, ind, column_after(&out, col), after_from, false));
                out.push_str("..");
                out.push_str(&self.render(*to, ind, column_after(&out, col), tail + 1, false));
                out.push(']');
                out
            }
            ExprKind::StructLit { path, args, fields } => {
                let p = self.lit_path(path, args);
                let items: Vec<String> = fields
                    .iter()
                    .map(|f| {
                        let prefix = format!("{}: ", f.name.name);
                        let v = self.render(f.value, ind + 2, ind + 2 + width(&prefix), 1, false);
                        format!("{prefix}{v}")
                    })
                    .collect();
                let (open, close) = if ns { ("(", "})") } else { ("", "}") };
                Self::broken(format!("{open}{p} {{"), items, close, ind)
            }
            ExprKind::Unary { op, operand } => {
                format!("{}{}", op.symbol(), self.child(*operand, 6, ind, col + 1, tail, ns))
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let (ln, rn) = Self::needs(*op);
                let l = self.child(*lhs, ln, ind, col, 0, ns);
                let rcol = ind + 2 + width(op.symbol()) + 1;
                let r = self.child(*rhs, rn, ind + 2, rcol, tail, ns);
                format!("{l}\n{}{} {r}", pad(ind + 2), op.symbol())
            }
            ExprKind::Field { base, name } => format!("{}.{}", self.child(*base, 8, ind, col, 0, ns), name.name),
            ExprKind::Index { base, index } => {
                let b = self.child(*base, 8, ind, col, 0, ns);
                let i = self.render(*index, ind, col + 1, 2, false);
                format!("{b}[{i}]")
            }
            ExprKind::Try(x) => format!("{}?", self.child(*x, 7, ind, col, 1, ns)),
            ExprKind::Fail(x) => format!("fail {}", self.render(*x, ind, col + 5, tail, ns)),
            ExprKind::Catch { call, arms } => {
                let c = self.child(*call, 7, ind, col, 8, ns);
                format!("{c} catch {{{}", self.arms(arms, e.span.end, ind))
            }
            ExprKind::Match { scrutinee, arms } => {
                let s = self.render(*scrutinee, ind, col + 6, 2, true);
                format!("match {s} {{{}", self.arms(arms, e.span.end, ind))
            }
            _ => self.flat(id, ns).unwrap_or_default(),
        }
    }

    /// One item per line with a trailing comma, then the closing text.
    fn broken(head: String, items: Vec<String>, close: &str, ind: usize) -> String {
        let mut s = head;
        for item in items {
            s += &format!("\n{}{item},", pad(ind + 2));
        }
        s + &format!("\n{}{close}", pad(ind))
    }

    /// The arms of a `match` or `catch`, from the first newline to the closing
    /// `}`, with the comments between them.
    fn arms(&mut self, arms: &[ExprArm], end: u32, ind: usize) -> String {
        let mut s = String::new();
        let close = end - 1;
        for (i, a) in arms.iter().enumerate() {
            for c in self.take_before(a.span.start) {
                s += &format!("\n{}{c}", pad(ind + 2));
            }
            let prefix = format!("{} => ", pattern_text(&a.pat));
            let v = self.render(a.value, ind + 2, ind + 2 + width(&prefix), 1, false);
            s += &format!("\n{}{prefix}{v},", pad(ind + 2));
            let limit = arms.get(i + 1).map_or(close, |n| n.span.start);
            if let Some(c) = self.take_trailing(a.span.end, limit) {
                s += &format!(" {c}");
            }
        }
        for c in self.take_before(close) {
            s += &format!("\n{}{c}", pad(ind + 2));
        }
        s + &format!("\n{}}}", pad(ind))
    }
}
