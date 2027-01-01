// Lexer: turns source text into tokens and comments. Also owns `Span` and
// `Source`, the position types every later stage shares.
//
// Called by: the parser (Task 2), the formatter (comments are kept so it can
// put them back), and `report.rs` (which turns a `Span` into line and column).
// Depends on: `report.rs` for the C001 error it returns.
//
// Constraints:
// - Spans are byte offsets into `Source::text`, as u32. Programs over 4 GiB are
//   not supported.
// - A `Source` can hold all files of a program one after the other (`add`, called by
//   `files.rs`). Then only it knows which file and which line a place belongs to.
// - An integer token holds a u64, not an i64. The literal 9223372036854775808
//   must lex, so a later stage can accept the lowest Int as a negated literal.
//   Whether a number fits an Int is not the lexer's decision.
// - `\r` before `\n` is whitespace, so CRLF and LF files give the same tokens. Any
//   other `\r` is an error: a comment ends at `\n`, so in a file with only `\r` the
//   first comment would hide the rest of the program.
// - `Source` drops a byte order mark at the start of a file, so no position counts it.
// - A character literal such as `'a'` becomes the number of its character, because it
//   is an `Int` in Vet. The token does not keep how it was written.
// - `list` is a keyword: `list [0]` would else look like an element of a local `list`.
//   `read`, `edit` and `take` are names, and the parser knows them by their place.
// - `compiler/lexer.vet` is the port of this file to Vet, and `tests/port_lexer.rs` compares
//   the two. So a change of `lex` or of a report needs the same change there, and new code
//   here has no closures and no macros.
// - An error stops the lexer, but the tokens before it stay. The parser uses them to
//   report the errors that come first in the file.

use crate::report::Report;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Debug)]
pub struct Source {
    pub name: String,
    pub text: String,
    /// Where each line starts. The C output asks for the line of every operation, so
    /// counting from the start each time took 6 s for 100,000 lines.
    line_starts: Vec<u32>,
    /// The files, if `text` holds the text of several ones. See `files.rs`.
    parts: Vec<Part>,
}

/// One file in the text of a program.
#[derive(Clone, Debug)]
struct Part {
    name: String,
    /// Where it begins in the text.
    start: u32,
    /// The index of its first line in `Source::line_starts`.
    line: u32,
}

/// A piece of source that starts and ends with whole tokens, on one line and without
/// comments, for a report.
pub(crate) fn one_line(text: &str) -> String {
    let mut out = String::new();
    for line in text.lines() {
        let code = line[..comment_start(line.as_bytes())].trim();
        if !code.is_empty() {
            if !out.is_empty() {
                out.push(' ');
            }
            out.push_str(code);
        }
    }
    out
}

/// Where the `//` of a line begins, or the end of the line. A `//` inside a text or
/// character literal is no comment. A literal never goes over a line end.
fn comment_start(line: &[u8]) -> usize {
    let mut quote = 0;
    let mut i = 0;
    while i < line.len() {
        let b = line[i];
        if quote != 0 && b == b'\\' {
            i += 1;
        } else if b == quote {
            quote = 0;
        } else if quote == 0 && (b == b'"' || b == b'\'') {
            quote = b;
        } else if quote == 0 && line[i..].starts_with(b"//") {
            return i;
        }
        i += 1;
    }
    line.len()
}

/// Some editors on Windows write this at the start of a UTF-8 file.
pub const BYTE_ORDER_MARK: &str = "\u{feff}";

impl Source {
    pub fn new(name: &str, text: &str) -> Source {
        let text = text.strip_prefix(BYTE_ORDER_MARK).unwrap_or(text).to_string();
        let mut line_starts = vec![0];
        for (i, b) in text.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i as u32 + 1);
            }
        }
        Source { name: name.to_string(), text, line_starts, parts: Vec::new() }
    }

    /// For `add`. `name` is the start file, for an error without a place.
    pub fn empty(name: &str) -> Source {
        Source { name: name.to_string(), text: String::new(), line_starts: Vec::new(), parts: Vec::new() }
    }

    /// Puts another file behind the ones before, and returns where it begins. A line end is
    /// between two files, so no line belongs to both.
    pub fn add(&mut self, file: &Source) -> u32 {
        let start = self.text.len() as u32;
        self.parts.push(Part { name: file.name.clone(), start, line: self.line_starts.len() as u32 });
        self.text.push_str(&file.text);
        self.text.push('\n');
        for line in &file.line_starts {
            self.line_starts.push(start + line);
        }
        start
    }

    fn part_at(&self, offset: u32) -> Option<&Part> {
        let after = self.parts.partition_point(|p| p.start <= offset);
        self.parts.get(after.checked_sub(1)?)
    }

    /// The path of the file with this place.
    pub fn name_at(&self, offset: u32) -> &str {
        self.part_at(offset).map_or(&self.name, |p| &p.name)
    }

    /// A file that is not UTF-8 is a syntax error (C001), not a crash.
    pub fn from_bytes(name: &str, bytes: Vec<u8>) -> Result<Source, Report> {
        match String::from_utf8(bytes) {
            Ok(text) => Ok(Source::new(name, &text)),
            Err(e) => Err(c001(format!("source is not valid UTF-8 (first bad byte at offset {})", e.utf8_error().valid_up_to()), 0, 0)),
        }
    }

    /// 1-based line and column of a byte offset, in the file of this place. The column counts
    /// characters, so a reader sees the same number as in an editor.
    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let mut end = (offset as usize).min(self.text.len());
        // An offset inside a multi-byte character counts as that character.
        while !self.text.is_char_boundary(end) {
            end -= 1;
        }
        let line = match self.line_starts.binary_search(&(end as u32)) {
            Ok(line) => line,
            // The place where `end` would stand, so the line before it holds `end`. The first
            // line starts at 0, so there always is one.
            Err(next) => next - 1,
        };
        let start = self.line_starts[line] as usize;
        let first = self.part_at(offset).map_or(0, |p| p.line);
        (line as u32 - first + 1, self.text[start..end].chars().count() as u32 + 1)
    }

    /// Text of a 1-based line of a source with one file, without the line ending. Empty when
    /// past the end.
    pub fn line_text(&self, line: u32) -> &str {
        let Some(start) = self.line_starts.get(line.saturating_sub(1) as usize) else { return "" };
        self.line_from(*start)
    }

    /// Text of the line with this place, without the line ending.
    pub fn line_at(&self, offset: u32) -> &str {
        let after = self.line_starts.partition_point(|start| *start <= offset);
        after.checked_sub(1).map_or("", |line| self.line_from(self.line_starts[line]))
    }

    fn line_from(&self, start: u32) -> &str {
        let l = self.text[start as usize..].split('\n').next().unwrap_or("");
        l.strip_suffix('\r').unwrap_or(l)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum TokenKind {
    Ident(String),
    Int(u64),
    Float(f64),
    Text(String),
    /// The number of the character: 97 for `'a'`.
    Char(u32),
    // Keywords
    Struct, Enum, Error, Fn, Pub, Effects, Errors, Requires, Ensures, Example,
    Fails, Debug, Let, Var, If, Else, While, For, In, Match, Return, Fail,
    Break, Continue, Catch, True, False, List, Map,
    // Punctuation and operators
    LParen, RParen, LBrace, RBrace, LBracket, RBracket,
    Comma, Colon, Semi, Dot, DotDot, Arrow, FatArrow, Question, Underscore,
    Plus, Minus, Star, Slash, Percent,
    Eq, EqEq, NotEq, Lt, Le, Gt, Ge, AndAnd, OrOr, Bar, Bang,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// `text` includes the leading `//` and no line ending.
#[derive(Clone, Debug, PartialEq)]
pub struct Comment {
    pub span: Span,
    pub text: String,
}

#[derive(Debug)]
pub struct Lexed {
    pub tokens: Vec<Token>,
    pub comments: Vec<Comment>,
    /// What stopped the lexer. The tokens and comments are the ones before it.
    pub error: Option<Report>,
}

fn keyword(word: &str) -> Option<TokenKind> {
    use TokenKind::*;
    Some(match word {
        "struct" => Struct, "enum" => Enum, "error" => Error, "fn" => Fn,
        "pub" => Pub, "effects" => Effects, "errors" => Errors,
        "requires" => Requires, "ensures" => Ensures, "example" => Example,
        "fails" => Fails, "debug" => Debug, "let" => Let, "var" => Var,
        "if" => If, "else" => Else, "while" => While, "for" => For, "in" => In,
        "match" => Match, "return" => Return, "fail" => Fail, "break" => Break,
        "continue" => Continue, "catch" => Catch, "true" => True, "false" => False,
        "list" => List, "map" => Map,
        _ => return None,
    })
}

pub(crate) fn is_keyword(word: &str) -> bool {
    keyword(word).is_some()
}

fn c001(message: String, start: usize, end: usize) -> Report {
    Report::error("C001", message, Span { start: start as u32, end: end as u32 }, None)
}

/// `None` when a line feed follows, as in a file from Windows.
fn lone_cr(bytes: &[u8], i: usize) -> Option<Report> {
    if bytes[i] != b'\r' || bytes.get(i + 1) == Some(&b'\n') {
        return None;
    }
    let mut report = c001("a line ends with CR and not with LF or CRLF".into(), i, i + 1);
    report.fix = Some("save the file with LF line ends".into());
    Some(report)
}

/// Whether a value can end with this token, so that an operator can follow.
fn ends_value(kind: &TokenKind) -> bool {
    use TokenKind::*;
    matches!(kind, Ident(_) | Int(_) | Float(_) | Text(_) | Char(_) | True | False | RParen | RBracket | RBrace | Question)
}

/// Whether the innermost open bracket is a `(`, so that an argument or a parameter
/// stands here, and not a field.
fn is_in_parentheses(before: &[Token]) -> bool {
    let mut closed = 0;
    for token in before.iter().rev() {
        match token.kind {
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => closed += 1,
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace if closed > 0 => closed -= 1,
            TokenKind::LParen => return true,
            TokenKind::LBracket | TokenKind::LBrace => return false,
            _ => {}
        }
    }
    false
}

/// The argument or the type at the start of `text`: up to the `,` or the `)` after it.
fn first_part(text: &str) -> &str {
    let mut open = 0;
    for (i, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => open += 1,
            ')' | ']' | '}' if open > 0 => open -= 1,
            ')' | ']' | '}' | '\n' => return text[..i].trim(),
            ',' | ';' if open == 0 => return text[..i].trim(),
            _ => {}
        }
    }
    text.trim()
}

/// Whether the text ends with a part such as `x[a..b]`. Only for a fix, so a `..` in an
/// inner bracket or in a text can also count.
fn is_part(text: &str) -> bool {
    let Some(open) = text.find('[') else { return false };
    text.ends_with(']') && text[open..].contains("..")
}

/// What to write in place of `&mut`. `rest` is the text after it.
fn reference_fix(before: &[Token], rest: &str) -> String {
    let what = first_part(rest);
    if !what.is_empty() && is_in_parentheses(before) {
        match before {
            [.., Token { kind: TokenKind::Ident(name), .. }, Token { kind: TokenKind::Colon, .. }] => return format!("write `edit {name}: {what}`"),
            [.., Token { kind: TokenKind::LParen | TokenKind::Comma, .. }] => return format!("write `edit {what}`"),
            _ => {}
        }
    }
    MUT_REFERENCE.to_string()
}

/// What a `for` goes over: the text up to the `{` of its body.
fn loop_items(rest: &str) -> &str {
    let mut end = rest.len();
    for (i, c) in rest.char_indices() {
        if c == '{' || c == '\n' {
            end = i;
            break;
        }
    }
    rest[..end].trim()
}

/// The start of the last bracket in `xs[a..b]`. `None` if the text is no part.
fn part_bracket(text: &str) -> Option<usize> {
    let mut open = 0;
    let mut last = None;
    for (i, c) in text.char_indices() {
        match c {
            '[' | '(' => {
                if open == 0 && c == '[' {
                    last = Some(i);
                }
                open += 1;
            }
            ']' | ')' => open -= 1,
            _ => {}
        }
    }
    let start = last?;
    if is_part(&text[start..]) { Some(start) } else { None }
}

/// What to write in place of `for x in &xs` and `for x in &mut xs`. `rest` is the text
/// after the `&`.
fn loop_reference_fix(rest: &str) -> String {
    let Some(after) = rest.strip_prefix("mut ") else {
        if is_part(loop_items(rest)) {
            return PART_REFERENCE.to_string();
        }
        return "remove the `&`: a loop only looks at its value".to_string();
    };
    let items = loop_items(after);
    // The index form would make the value of a call again in each round.
    if items.is_empty() || items.contains('(') {
        return MUT_REFERENCE.to_string();
    }
    // The lexer knows no names, but `grid[i]` shows that `i` is used.
    let index = if items.contains("[i]") { "[j]`" } else { "[i]`" };
    if let Some(start) = part_bracket(items) {
        let range = &items[start + 1..items.len() - 1];
        return ["loop over `", range, "` and change `", &items[..start], index].concat();
    }
    ["loop over `0..len(", items, ")` and change `", items, index].concat()
}

const PART_REFERENCE: &str = "remove the `&`: a part is not copied. To keep it, write `copy(..)`";
const MUT_REFERENCE: &str = "remove the `&mut`: Vet has no references, and only a parameter can be an `edit`";

/// What to write in place of `&` and `#define`, which other languages have. `rest` is the
/// text after the character.
fn single_operator_fix(c: char, before: &[Token], rest: &str) -> Option<String> {
    let is_operator = before.last().is_some_and(|t| ends_value(&t.kind));
    match c {
        '&' if is_operator => Some("for two conditions write `&&`; Vet has no operators on bits".to_string()),
        '&' => {
            if let Some(Token { kind: TokenKind::In, .. }) = before.last() {
                return Some(loop_reference_fix(rest));
            }
            if let Some(after) = rest.strip_prefix("mut ") {
                return Some(reference_fix(before, after));
            }
            if is_part(first_part(rest)) {
                return Some(PART_REFERENCE.to_string());
            }
            Some("remove the `&`: Vet has no references, and a call never copies a text or a list".to_string())
        }
        '#' if rest.starts_with("define ") => Some("write a constant as `const NAME = value;`".to_string()),
        _ => None,
    }
}

struct CharLiteral {
    number: u32,
    /// Offset behind the closing `'`.
    end: usize,
}

/// The character at `i`, or `None` at the end of the line or of the file.
fn char_in_line(text: &str, i: usize) -> Result<Option<char>, Report> {
    let Some(c) = text[i..].chars().next() else {
        return Ok(None);
    };
    if let Some(report) = lone_cr(text.as_bytes(), i) {
        return Err(report);
    }
    if c == '\n' || c == '\r' {
        return Ok(None);
    }
    Ok(Some(c))
}

/// The literal whose opening `'` is at `start`.
fn char_literal(text: &str, start: usize) -> Result<CharLiteral, Report> {
    let mut i = start + 1;
    let Some(first) = char_in_line(text, i)? else {
        return Err(open_char(text, start, i));
    };
    i += first.len_utf8();
    if first == '\'' {
        // `'''` is a quote without its escape, and `''` is an empty text elsewhere.
        if text[i..].starts_with('\'') {
            return Err(bad_char(start, i + 1, "write `'\\''`"));
        }
        return Err(bad_char(start, i, "write `\"\"` for an empty text"));
    }
    let mut number = first as u32;
    if first == '\\' {
        let Some(escape) = char_in_line(text, i)? else {
            return Err(open_char(text, start, i));
        };
        i += escape.len_utf8();
        number = match escape {
            'n' => 10,
            't' => 9,
            'r' => 13,
            '\\' | '\'' => escape as u32,
            _ => return Err(bad_escape(escape, start + 1, i)),
        };
    }
    if text[i..].starts_with('\'') {
        return Ok(CharLiteral { number, end: i + 1 });
    }
    // Agents write texts between `'` in other languages, so look for the other end.
    let mut end = i;
    while let Some(c) = char_in_line(text, end)? {
        end += c.len_utf8();
        if c == '\'' {
            let inside = &text[start + 1..end - 1];
            if inside.contains('"') || inside.contains('\\') {
                return Err(bad_char(start, end, "write a text between `\"`, with `\\\"` for each `\"` in it"));
            }
            let mut fix = String::from("write `\"");
            fix.push_str(inside);
            fix.push_str("\"` for a text");
            return Err(bad_char(start, end, &fix));
        }
    }
    Err(open_char(text, start, i))
}

/// Often the writer put a real line end into the text, which other languages allow.
fn open_text(start: usize, end: usize) -> Report {
    let mut report = c001(String::from("text is not closed"), start, end);
    report.fix = Some(String::from("close it with `\"` on the same line; a line end inside a text is `\\n`"));
    report
}

fn bad_char(start: usize, end: usize, fix: &str) -> Report {
    let mut report = c001(String::from("a character literal holds exactly one character"), start, end);
    report.fix = Some(String::from(fix));
    report
}

/// `end` is the offset behind the first character of the literal, if there is one.
fn open_char(text: &str, start: usize, end: usize) -> Report {
    let mut report = c001(String::from("a character literal is not closed"), start, end);
    let inside = &text[start + 1..end];
    let mut is_word = false;
    if let Some(next) = text[end..].chars().next() {
        is_word = next.is_alphanumeric();
    }
    // `'abc` can be a text, and `'` or `'\` alone does not say which character it is.
    if inside.is_empty() || inside == "\\" || is_word {
        report.fix = Some(String::from("write one character between `'`, or a text between `\"`"));
    } else {
        let mut fix = String::from("write `'");
        fix.push_str(inside);
        fix.push_str("'`");
        report.fix = Some(fix);
    }
    report
}

fn bad_escape(escape: char, start: usize, end: usize) -> Report {
    let mut message = String::from("unknown escape `\\");
    message.push(escape);
    message.push('`');
    let mut report = c001(message, start, end);
    // Only a text needs this one.
    let fix = if escape == '"' { "write `'\"'`" } else { "the escapes of a character are `\\n`, `\\t`, `\\r`, `\\\\` and `\\'`" };
    report.fix = Some(String::from(fix));
    report
}

pub fn lex(src: &Source) -> Lexed {
    let mut out = Lexed { tokens: Vec::new(), comments: Vec::new(), error: None };
    out.error = lex_into(src.text.as_str(), &mut out.tokens, &mut out.comments).err();
    out
}

fn lex_into(text: &str, tokens: &mut Vec<Token>, comments: &mut Vec<Comment>) -> Result<(), Report> {
    let bytes = text.as_bytes();
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        let start = i;
        let span = |end: usize| Span { start: start as u32, end: end as u32 };

        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            if let Some(report) = lone_cr(bytes, i) {
                return Err(report);
            }
            i += 1;
            continue;
        }
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                if let Some(report) = lone_cr(bytes, i) {
                    return Err(report);
                }
                i += 1;
            }
            // Keep a trailing `\r` out of the comment text.
            let mut end = i;
            if end > start && bytes[end - 1] == b'\r' {
                end -= 1;
            }
            comments.push(Comment { span: span(end), text: text[start..end].to_string() });
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &text[start..i];
            let kind = if word == "_" {
                TokenKind::Underscore
            } else {
                keyword(word).unwrap_or_else(|| TokenKind::Ident(word.to_string()))
            };
            tokens.push(Token { kind, span: span(i) });
            continue;
        }
        if b.is_ascii_digit() {
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            // A `.` makes a Float only when a digit follows, so `0..5` is a range
            // and `a.0` style access is not swallowed.
            let is_float = bytes.get(i) == Some(&b'.') && bytes.get(i + 1).is_some_and(|c| c.is_ascii_digit());
            let kind = if is_float {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                let f: f64 = text[start..i].parse().expect("digits.digits is a valid f64");
                // 400 digits parse to infinity; no later stage should see one.
                if f.is_infinite() {
                    return Err(c001("number is too large".into(), start, i));
                }
                TokenKind::Float(f)
            } else {
                match text[start..i].parse::<u64>() {
                    Ok(n) => TokenKind::Int(n),
                    Err(_) => return Err(c001("number is too large".into(), start, i)),
                }
            };
            tokens.push(Token { kind, span: span(i) });
            continue;
        }
        if b == b'"' {
            i += 1;
            let mut value = String::new();
            loop {
                let Some(c) = text[i..].chars().next() else {
                    return Err(open_text(start, i));
                };
                if let Some(report) = lone_cr(bytes, i) {
                    return Err(report);
                }
                if c == '\n' || c == '\r' {
                    return Err(open_text(start, i));
                }
                i += c.len_utf8();
                match c {
                    '"' => break,
                    '\\' => {
                        let esc_start = i - 1;
                        let Some(e) = text[i..].chars().next() else {
                            return Err(open_text(start, i));
                        };
                        i += e.len_utf8();
                        match e {
                            'n' => value.push('\n'),
                            't' => value.push('\t'),
                            'r' => value.push('\r'),
                            '"' => value.push('"'),
                            '\\' => value.push('\\'),
                            _ => return Err(c001(format!("unknown escape `\\{e}`"), esc_start, i)),
                        }
                    }
                    c => value.push(c),
                }
            }
            tokens.push(Token { kind: TokenKind::Text(value), span: span(i) });
            continue;
        }
        if b == b'\'' {
            let literal = char_literal(text, start)?;
            i = literal.end;
            tokens.push(Token { kind: TokenKind::Char(literal.number), span: span(i) });
            continue;
        }

        // Punctuation: try the two-character forms first.
        use TokenKind::*;
        let next = bytes.get(i + 1).copied();
        let two = match (b, next) {
            (b'.', Some(b'.')) => Some(DotDot),
            (b'-', Some(b'>')) => Some(Arrow),
            (b'=', Some(b'>')) => Some(FatArrow),
            (b'=', Some(b'=')) => Some(EqEq),
            (b'!', Some(b'=')) => Some(NotEq),
            (b'<', Some(b'=')) => Some(Le),
            (b'>', Some(b'=')) => Some(Ge),
            (b'&', Some(b'&')) => Some(AndAnd),
            (b'|', Some(b'|')) => Some(OrOr),
            _ => None,
        };
        if let Some(kind) = two {
            i += 2;
            tokens.push(Token { kind, span: span(i) });
            continue;
        }
        let one = match b {
            b'(' => LParen, b')' => RParen, b'{' => LBrace, b'}' => RBrace,
            b'[' => LBracket, b']' => RBracket, b',' => Comma, b':' => Colon,
            b';' => Semi, b'.' => Dot, b'?' => Question, b'+' => Plus,
            b'-' => Minus, b'*' => Star, b'/' => Slash, b'%' => Percent,
            b'=' => Eq, b'<' => Lt, b'>' => Gt, b'!' => Bang, b'|' => Bar,
            _ => {
                let c = text[i..].chars().next().expect("i is inside the text");
                let mut report = c001(format!("unexpected character `{c}`"), i, i + c.len_utf8());
                report.fix = single_operator_fix(c, &tokens,&text[i + c.len_utf8()..]);
                return Err(report);
            }
        };
        i += 1;
        tokens.push(Token { kind: one, span: span(i) });
    }

    Ok(())
}
