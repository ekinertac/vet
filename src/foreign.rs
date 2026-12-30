// The advice for a call of an output function of another language, such as `eprintln!`,
// `printf` or `console.error`, and for a `print` with several values or with the named
// arguments of Python.
//
// Called by: `types.rs` and `builtins.rs` with each such call. `parser.rs` asks `form`
// whether a name with a `!` or a `.` is one of them, and then keeps the call in the tree. It
// also keeps `end=""` in a `print`.
// Depends on: `Checker` of `types.rs`, `text_lit` of `format.rs` and `is_seen` of `advice.rs`.
//
// How it works: the arguments become a list of `Piece`s, which is what the call prints, and
// `code_for` writes Vet code that prints the same.
//
// Constraints:
// - An agent follows a fix literally. So the code of a fix compiles, prints the same text to
//   the same output, and the fix says what it cannot keep: a format such as `{:.2}`, and a
//   standard error without a line end.
// - `write` and `print` take each value, so several pieces need no variable. The standard
//   error has only `print_error`, so there the pieces are first joined into one text. So are
//   the values that can print or fail: all of them come before the first part of the line.
// - This is no translator. If the code is not surely right, the fix is in words.

use crate::advice::is_seen;
use crate::ast::{BinOp, ExprId, ExprKind, StmtKind};
use crate::format::text_lit;
use crate::lexer::Span;
use crate::typed::{ExprId as TypedId, TyId, INT, TEXT, UNKNOWN};
use crate::types::Checker;

#[derive(Clone, Copy, PartialEq)]
enum Style {
    /// All values, with a space between them.
    Values,
    /// `{}` in the first text.
    Braces,
    /// `%d` in the first text.
    Percent,
    /// One value, which is the number of a character.
    Character,
}

#[derive(Clone, Copy)]
pub(crate) struct Form {
    style: Style,
    to_error: bool,
    ends_line: bool,
    /// An argument that names the output: `fprintf(stderr, ..)` has it in front, and
    /// `fputs(.., stderr)` at the end.
    stream: Option<Place>,
}

#[derive(Clone, Copy, PartialEq)]
enum Place {
    First,
    Last,
}

/// What a call prints, in parts.
enum Piece {
    Text(String),
    Value { source: String, ty: TyId },
    /// The number of a character that must appear as the character.
    Character(String),
}

/// `name` is as the parser keeps it: `println!`, or `sys.stderr.write` without spaces.
pub(crate) fn form(name: &str) -> Option<Form> {
    let (style, to_error, ends_line) = match name {
        "println!" => (Style::Braces, false, true),
        "print!" => (Style::Braces, false, false),
        "eprintln!" => (Style::Braces, true, true),
        "eprint!" => (Style::Braces, true, false),
        "print" | "println" | "puts" | "console.log" | "console.info" | "console.debug" | "fmt.Println" | "System.out.println" => (Style::Values, false, true),
        "print_error" | "eprintln" | "console.error" | "console.warn" | "System.err.println" => (Style::Values, true, true),
        "write" | "sys.stdout.write" | "process.stdout.write" | "System.out.print" => (Style::Values, false, false),
        "eprint" | "sys.stderr.write" | "process.stderr.write" | "System.err.print" => (Style::Values, true, false),
        "printf" | "fmt.Printf" | "System.out.printf" => (Style::Percent, false, false),
        "putchar" => (Style::Character, false, false),
        "fprintf" | "fmt.Fprintf" => return Some(Form { style: Style::Percent, to_error: false, ends_line: false, stream: Some(Place::First) }),
        "fmt.Fprintln" => return Some(Form { style: Style::Values, to_error: false, ends_line: true, stream: Some(Place::First) }),
        "fputs" => return Some(Form { style: Style::Values, to_error: false, ends_line: false, stream: Some(Place::Last) }),
        _ => return None,
    };
    Some(Form { style, to_error, ends_line, stream: None })
}

/// Whether the argument names an output, and then whether it is the standard error.
fn stream(source: &str) -> Option<bool> {
    match source {
        "stderr" | "os.Stderr" | "sys.stderr" => Some(true),
        "stdout" | "os.Stdout" | "sys.stdout" => Some(false),
        _ => None,
    }
}

/// The report of a call, without its fix.
pub(crate) struct Refused {
    pub code: &'static str,
    pub message: String,
    /// The whole call.
    pub call: Span,
    /// The place that the report shows.
    pub mark: Span,
}

impl Checker<'_> {
    /// Reports the call `name(args)`, with the code that prints the same.
    pub(crate) fn foreign_output(&mut self, refused: Refused, name: &str, args: &[ExprId]) -> TypedId {
        let mut form = form(name).expect("the caller has asked");
        let mut args = args.to_vec();
        if let ("write", [first, text, size @ ..]) = (name, &args[..]) {
            if let (ExprKind::Int(n @ 1..=2), true) = (&*self.meant(*first), size.len() < 2) {
                return self.write_of_c(refused, *n, *text, size.first().copied());
            }
        }
        let at_stream = match form.stream {
            Some(Place::First) => args.first(),
            Some(Place::Last) => args.last(),
            None => None,
        };
        if let Some(to_error) = at_stream.and_then(|e| stream(&self.source(*e))) {
            form.to_error = to_error;
            args.remove(if form.stream == Some(Place::First) { 0 } else { args.len() - 1 });
        }
        let mut inside = vec![];
        let mut space = if name.contains("write") { "" } else { " " }.to_string();
        // What stands in the place of the line end.
        let mut end = None;
        let mut is_sure = true;
        let (named, args): (Vec<ExprId>, Vec<ExprId>) = args.into_iter().partition(|e| matches!(self.ast.exprs[*e as usize].kind, ExprKind::Named { .. }));
        for argument in &named {
            let ExprKind::Named { name, value } = &self.ast.exprs[*argument as usize].kind else { continue };
            let source = self.source(*value);
            match (name.name.as_str(), &*self.meant(*value)) {
                // `None` stands for the usual value.
                ("flush", _) => {}
                (_, ExprKind::Name(n)) if n == "None" => {}
                ("end", _) => end = Some(*value),
                ("sep", ExprKind::Text(t)) => space = t.clone(),
                ("sep", ExprKind::Char(c)) => space = char::from_u32(*c).map_or(String::new(), String::from),
                ("file", _) if stream(&source).is_some() => form.to_error = stream(&source) == Some(true),
                ("sep", _) => is_sure = false,
                _ => {
                    // A file, which Vet does not have, or a name that Python does not have.
                    inside.extend(self.values_of_mistake(args.iter().copied()));
                    self.report(refused.code, refused.message, refused.mark, None);
                    return self.hole(UNKNOWN, refused.call, inside);
                }
            }
        }
        form.ends_line &= end.is_none();
        let first = match args.first().map(|e| self.meant(*e)).as_deref() {
            Some(ExprKind::Text(t)) => Some(t.clone()),
            _ => None,
        };
        // Agents forget the `!`, and `print("x = {}", x)` has no other meaning in any language.
        if let (Style::Values, Some(text), false) = (form.style, &first, name.contains('.')) {
            if args.len() > 1 && holes(text, Style::Braces).is_some_and(|h| h.len() == args.len() - 1) {
                form.style = Style::Braces;
            }
        }
        // In `printf`, a character is a number, and only `%c` shows it as a character. `%s` is
        // a mistake there, and means the character.
        let is_c = form.style == Style::Percent;
        let places = first.as_ref().filter(|_| is_c).and_then(|text| holes(text, Style::Percent)).unwrap_or_default();
        let is_code = |i: usize| i > 0 && places.get(i - 1).is_some_and(|h| !"cs".contains(h.kind));
        // The console of Node knows these places, but not the other ones of `printf`.
        if let (true, Some(text), true) = (name.starts_with("console."), &first, args.len() > 1) {
            if ["%s", "%d", "%i"].iter().any(|place| text.contains(place)) {
                form.style = Style::Percent;
                is_sure &= holes(text, Style::Percent).is_some_and(|all| all.iter().all(|h| h.end - h.start == 2 && "sdi".contains(h.kind)));
            }
        }
        // `print(c)` of Vet prints the number of a character, so the same is meant here.
        let is_number = is_c || crate::builtins::builtin(name).is_some() && named.is_empty();
        let mut values: Vec<Vec<Piece>> = vec![];
        for (i, arg) in args.iter().enumerate() {
            values.push(match *self.meant(*arg) {
                ExprKind::Char(_) if is_code(i) => vec![Piece::Value { source: self.source(*arg), ty: INT }],
                _ => self.pieces_of(*arg, is_number, &mut inside),
            });
        }
        let end = end.map_or(vec![], |e| self.pieces_of(e, false, &mut inside));
        let has_places = matches!(form.style, Style::Braces | Style::Percent);
        let filled = match first {
            _ if !is_sure => None,
            Some(text) if has_places => self.filled(&text, form.style, values),
            _ => {
                let mut all = vec![];
                for (i, value) in values.into_iter().enumerate() {
                    if i > 0 {
                        all.push(Piece::Text(space.clone()));
                    }
                    for piece in value {
                        all.push(match piece {
                            Piece::Value { source, ty: INT } if form.style == Style::Character => Piece::Character(source),
                            other => other,
                        });
                    }
                }
                Some((all, None))
            }
        };
        let Some((mut pieces, lost)) = filled else {
            let words = match (form.to_error, form.ends_line) {
                (true, _) => "join all parts into one text with `append`, and give it to `print_error(..)`",
                (false, true) => "write each part with its own `write(..)`, and the last one with `print(..)`",
                (false, false) => "write each part with its own `write(..)`",
            };
            self.report(refused.code, refused.message, refused.mark, Some(words.to_string()));
            return self.hole(UNKNOWN, refused.call, inside);
        };
        pieces.extend(end);
        self.output_report(refused, form, pieces, lost, inside)
    }

    /// `write(1, text)` and `write(1, text, size)` of C, where `output` is 1 or 2. If the
    /// second value is no text, all of them are values to print.
    fn write_of_c(&mut self, refused: Refused, output: u64, arg: ExprId, size: Option<ExprId>) -> TypedId {
        let mut form = form("write").expect("it is in the table");
        let mut inside = vec![];
        let mut pieces = self.pieces_of(arg, true, &mut inside);
        if matches!(&pieces[..], [Piece::Value { ty, .. }] if !matches!(*ty, TEXT | UNKNOWN)) {
            pieces.insert(0, Piece::Text(output.to_string()));
            if let Some(more) = size {
                pieces.extend(self.pieces_of(more, true, &mut inside));
            }
            return self.output_report(refused, form, pieces, None, inside);
        }
        form.to_error = output == 2;
        if let Some(size) = size {
            let text = self.source(arg);
            let is_whole = match (&*self.meant(arg), &*self.meant(size)) {
                (ExprKind::Text(t), ExprKind::Int(n)) => *n == t.len() as u64,
                (_, ExprKind::Call { callee, args }) => matches!(callee.name.as_str(), "len" | "strlen" | "sizeof") && args.len() == 1 && self.source(args[0]) == text,
                _ => false,
            };
            if !is_whole {
                inside.extend(self.values_of_mistake([size]));
                pieces = vec![Piece::Value { source: format!("{text}[0..{}]", self.source(size)), ty: TEXT }];
            }
        }
        self.output_report(refused, form, pieces, None, inside)
    }

    /// `lost` is a format that Vet does not have, and `inside` the checked values.
    fn output_report(&mut self, refused: Refused, form: Form, pieces: Vec<Piece>, lost: Option<String>, inside: Vec<TypedId>) -> TypedId {
        let Refused { code, message, call, mark } = refused;
        let is_statement = self.ast.stmts.iter().any(|s| matches!(s.kind, StmtKind::Expr(e) if self.span(e) == call));
        // Other languages calculate all values before they print the first part.
        let is_seen = inside.iter().any(|e| is_seen(&self.p, *e));
        let (new, adds_end) = self.code_for(form, pieces, is_seen);
        let mut fix = if is_statement || !new.contains("; ") {
            format!("write `{new}`")
        } else {
            // A case of `catch` is one expression.
            format!("call a function with `effects Console` here, and write `{new};` in it")
        };
        if adds_end {
            fix.push_str(", which also ends the line: the standard error has no `write`");
        }
        if let Some(format) = lost {
            fix.push_str(&format!(". Vet has no format such as `{format}`, so the value looks as in `print`"));
        }
        self.report(code, message, mark, Some(fix));
        self.hole(UNKNOWN, call, inside)
    }

    /// Code that prints the pieces, and whether it adds a line end that the call does not have.
    /// The last `;` is missing, because the one of the call stays. `is_seen` tells whether a
    /// value can print or fail.
    fn code_for(&self, form: Form, pieces: Vec<Piece>, is_seen: bool) -> (String, bool) {
        let mut all: Vec<Piece> = vec![];
        for piece in pieces {
            match (all.last_mut(), piece) {
                (Some(Piece::Text(before)), Piece::Text(more)) => before.push_str(&more),
                (_, piece) => all.push(piece),
            }
        }
        let mut ends_line = form.ends_line;
        if let (false, Some(Piece::Text(last))) = (ends_line, all.last_mut()) {
            if last.ends_with('\n') {
                last.pop();
                ends_line = true;
            }
        }
        all.retain(|p| !matches!(p, Piece::Text(t) if t.is_empty()));
        if all.is_empty() {
            all.push(Piece::Text(String::new()));
        }
        let last = match (form.to_error, ends_line) {
            (true, _) => "print_error",
            (false, true) => "print",
            (false, false) => "write",
        };
        let has_character = all.iter().any(|p| matches!(p, Piece::Character(_)));
        let code = if has_character || (form.to_error || is_seen) && all.len() > 1 {
            self.joined(all, last)
        } else {
            let end = all.len() - 1;
            let calls: Vec<String> = all.into_iter().enumerate().map(|(i, p)| {
                let value = match p {
                    Piece::Text(t) => text_lit(&t),
                    Piece::Value { source, .. } | Piece::Character(source) => source,
                };
                format!("{}({value})", if i == end { last } else { "write" })
            }).collect();
            calls.join("; ")
        };
        (code, form.to_error && !ends_line)
    }

    /// Code that puts all pieces into one text and gives it to the function `last`.
    fn joined(&self, pieces: Vec<Piece>, last: &str) -> String {
        let name = self.variable_for_fix("line");
        let mut start = "\"\"".to_string();
        let mut code = String::new();
        for (i, piece) in pieces.into_iter().enumerate() {
            match piece {
                Piece::Text(t) if i == 0 => start = text_lit(&t),
                Piece::Text(t) => code.push_str(&format!(" append(edit {name}, {});", text_lit(&t))),
                Piece::Value { source, ty: TEXT | UNKNOWN } => code.push_str(&format!(" append(edit {name}, {source});")),
                Piece::Value { source, .. } => code.push_str(&format!(" append(edit {name}, to_text({source}));")),
                Piece::Character(c) => code.push_str(&format!(" push(edit {name}, {c});")),
            }
        }
        format!("var {name} = {start};{code} {last}({name})")
    }

    /// The pieces of one argument, which is checked here. `"x: " + str(x)` of Python and
    /// JavaScript has several. With `is_number`, the character of a loop stays a number.
    fn pieces_of(&mut self, arg: ExprId, is_number: bool, inside: &mut Vec<TypedId>) -> Vec<Piece> {
        let ast = self.ast;
        match &ast.exprs[arg as usize].kind {
            ExprKind::Text(t) => return vec![Piece::Text(t.clone())],
            ExprKind::Char(c) => return vec![Piece::Text(char::from_u32(*c).map_or(String::new(), String::from))],
            ExprKind::Binary { op: BinOp::Add, lhs, rhs } if self.is_text(*lhs) || self.is_text(*rhs) => {
                let mut all = self.pieces_of(*lhs, is_number, inside);
                all.extend(self.pieces_of(*rhs, is_number, inside));
                return all;
            }
            ExprKind::Call { callee, args } if self.is_conversion(&callee.name, args) => return self.pieces_of(args[0], is_number, inside),
            _ => {}
        }
        let (e, ty) = self.value(arg, Some(UNKNOWN));
        inside.push(e);
        let source = self.source(arg);
        // A constant is meant as its literal is, so it is a character also there.
        let is_const = matches!(*self.meant(arg), ExprKind::Char(_));
        vec![if is_const || !is_number && self.is_named_character(arg) { Piece::Character(source) } else { Piece::Value { source, ty } }]
    }

    /// `str(x)` of Python and `String(x)` of JavaScript. `write` and `print` need no text.
    fn is_conversion(&self, name: &str, args: &[ExprId]) -> bool {
        matches!(name, "str" | "String") && args.len() == 1 && !self.is_declared(name)
    }

    /// Whether the expression is surely a text, before it is checked.
    fn is_text(&self, e: ExprId) -> bool {
        match &self.ast.exprs[e as usize].kind {
            ExprKind::Text(_) => true,
            ExprKind::Name(n) => self.type_of_name(n) == Some(TEXT),
            ExprKind::Binary { op: BinOp::Add, lhs, rhs } => self.is_text(*lhs) || self.is_text(*rhs),
            ExprKind::Call { callee, args } => self.is_conversion(&callee.name, args),
            _ => false,
        }
    }

    /// Puts the values into the places of the format, and gives the first format that Vet does
    /// not have. `values` starts with the format itself. `None` if places and values do not fit.
    fn filled(&self, format: &str, style: Style, values: Vec<Vec<Piece>>) -> Option<(Vec<Piece>, Option<String>)> {
        let mut values: Vec<Option<Vec<Piece>>> = values.into_iter().skip(1).map(Some).collect();
        let mut pieces = vec![];
        let mut lost = None;
        let mut next = 0;
        let mut end = 0;
        for hole in holes(format, style)? {
            pieces.push(Piece::Text(plain(&format[end..hole.start], style)));
            end = hole.end;
            if hole.is_lossy && lost.is_none() {
                lost = Some(format[hole.start..hole.end].to_string());
            }
            let index = match hole.name.parse::<usize>() {
                Ok(n) => n,
                Err(_) if hole.name.is_empty() => {
                    next += 1;
                    next - 1
                }
                Err(_) => {
                    let ty = self.type_of_name(&hole.name).unwrap_or(UNKNOWN);
                    let is_character = self.is_name_of_character(&hole.name);
                    pieces.push(if is_character { Piece::Character(hole.name) } else { Piece::Value { source: hole.name, ty } });
                    continue;
                }
            };
            // Each value has one place. A second one would need the value twice.
            let value = values.get_mut(index)?.take()?;
            for piece in value {
                pieces.push(match piece {
                    // Other languages show something else for these, such as 1 for `true`.
                    Piece::Text(_) | Piece::Character(_) if "di".contains(hole.kind) => return None,
                    Piece::Value { ty, .. } if "di".contains(hole.kind) && !matches!(ty, INT | UNKNOWN) => return None,
                    Piece::Value { source, ty } if hole.kind == 'c' && ty != TEXT => Piece::Character(source),
                    other => other,
                });
            }
        }
        if values.iter().any(Option::is_some) {
            return None;
        }
        pieces.push(Piece::Text(plain(&format[end..], style)));
        Some((pieces, lost))
    }
}

/// A place for a value in a format.
struct Hole {
    start: usize,
    end: usize,
    /// The name or the number between the braces.
    name: String,
    /// The letter after the `%`, or a space for braces.
    kind: char,
    is_lossy: bool,
}

/// The text between two places, without the doubled signs.
fn plain(text: &str, style: Style) -> String {
    if style == Style::Percent { text.replace("%%", "%") } else { text.replace("{{", "{").replace("}}", "}") }
}

/// `None` if the format is broken.
fn holes(format: &str, style: Style) -> Option<Vec<Hole>> {
    let sign = if style == Style::Percent { '%' } else { '{' };
    let mut out = vec![];
    let mut at = 0;
    while let Some(found) = format[at..].find(sign) {
        let start = at + found;
        let rest = &format[start + 1..];
        if rest.starts_with(sign) {
            at = start + 2;
            continue;
        }
        let hole = if style == Style::Percent {
            let size = rest.find(|c: char| c.is_ascii_alphabetic() && !"hlLzjt".contains(c))?;
            let kind = rest[size..].chars().next()?;
            let is_plain = rest[..size].chars().all(|c| c.is_ascii_alphabetic());
            Hole { start, end: start + 1 + size + 1, name: String::new(), kind, is_lossy: !is_plain || !"dicsuv".contains(kind) }
        } else {
            let size = rest.find('}')?;
            let (name, format) = rest[..size].split_once(':').unwrap_or((&rest[..size], ""));
            Hole { start, end: start + 1 + size + 1, name: name.trim().to_string(), kind: ' ', is_lossy: !format.is_empty() }
        };
        at = hole.end;
        out.push(hole);
    }
    Some(out)
}
