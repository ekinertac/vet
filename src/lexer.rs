// Lexer: turns source text into tokens and comments. Also owns `Span` and
// `Source`, the position types every later stage shares.
//
// Called by: the parser (Task 2), the formatter (comments are kept so it can
// put them back), and `report.rs` (which turns a `Span` into line and column).
// Depends on: `report.rs` for the C001 error it returns.
//
// Constraints:
// - Spans are byte offsets into `Source::text`, as u32. Files over 4 GiB are
//   not supported.
// - An integer token holds a u64, not an i64. The literal 9223372036854775808
//   must lex, so a later stage can accept the lowest Int as a negated literal.
//   Whether a number fits an Int is not the lexer's decision.
// - `\r` before `\n` is whitespace, so CRLF and LF files give the same tokens. Any
//   other `\r` is an error: a comment ends at `\n`, so in a file with only `\r` the
//   first comment would hide the rest of the program.
// - `Source` drops a byte order mark at the start of a file, so no position counts it.
// - An error stops the lexer, but the tokens before it stay. The parser uses them to
//   report the errors that come first in the file.

use crate::report::{Report, Severity};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Debug)]
pub struct Source {
    pub name: String,
    pub text: String,
}

/// Some editors on Windows write this at the start of a UTF-8 file.
pub const BYTE_ORDER_MARK: &str = "\u{feff}";

impl Source {
    pub fn new(name: &str, text: &str) -> Source {
        Source { name: name.to_string(), text: text.strip_prefix(BYTE_ORDER_MARK).unwrap_or(text).to_string() }
    }

    /// A file that is not UTF-8 is a syntax error (C001), not a crash.
    pub fn from_bytes(name: &str, bytes: Vec<u8>) -> Result<Source, Report> {
        match String::from_utf8(bytes) {
            Ok(text) => Ok(Source::new(name, &text)),
            Err(e) => Err(Report {
                code: "C001",
                severity: Severity::Error,
                message: format!("source is not valid UTF-8 (first bad byte at offset {})", e.utf8_error().valid_up_to()),
                at: Span { start: 0, end: 0 },
                func: None,
                values: vec![],
                created: None,
                blame: None,
                fix: None,
                replay: None,
            }),
        }
    }

    /// 1-based line and column of a byte offset. The column counts characters,
    /// so a reader sees the same number as in an editor.
    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let mut end = (offset as usize).min(self.text.len());
        // An offset inside a multi-byte character counts as that character.
        while !self.text.is_char_boundary(end) {
            end -= 1;
        }
        let before = &self.text[..end];
        let line = before.bytes().filter(|b| *b == b'\n').count() as u32 + 1;
        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
        let column = before[line_start..].chars().count() as u32 + 1;
        (line, column)
    }

    /// Text of a 1-based line, without the line ending. Empty when past the end.
    pub fn line_text(&self, line: u32) -> &str {
        let l = self.text.split('\n').nth(line.saturating_sub(1) as usize).unwrap_or("");
        l.strip_suffix('\r').unwrap_or(l)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum TokenKind {
    Ident(String),
    Int(u64),
    Float(f64),
    Text(String),
    // Keywords
    Struct, Enum, Error, Fn, Pub, Effects, Errors, Requires, Ensures, Example,
    Fails, Debug, Let, Var, If, Else, While, For, In, Match, Return, Fail,
    Break, Continue, Catch, True, False,
    // Punctuation and operators
    LParen, RParen, LBrace, RBrace, LBracket, RBracket,
    Comma, Colon, Semi, Dot, DotDot, Arrow, FatArrow, Question, Underscore,
    Plus, Minus, Star, Slash, Percent,
    Eq, EqEq, NotEq, Lt, Le, Gt, Ge, AndAnd, OrOr, Bang,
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
        _ => return None,
    })
}

fn c001(message: String, start: usize, end: usize) -> Report {
    Report {
        code: "C001",
        severity: Severity::Error,
        message,
        at: Span { start: start as u32, end: end as u32 },
        func: None,
        values: vec![],
        created: None,
        blame: None,
        fix: None,
        replay: None,
    }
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
    matches!(kind, Ident(_) | Int(_) | Float(_) | Text(_) | True | False | RParen | RBracket | RBrace | Question)
}

/// What to write in place of `&` and `|`, which other languages have. `rest` is the
/// text after the character.
fn single_operator_fix(c: char, before: Option<&Token>, rest: &str) -> Option<String> {
    let is_operator = before.is_some_and(|t| ends_value(&t.kind));
    match c {
        '&' if is_operator => Some("for two conditions write `&&`; Vet has no operators on bits".to_string()),
        '&' => {
            let is_mut = rest.strip_prefix("mut").is_some_and(|r| r.starts_with(' '));
            let sign = if is_mut { "&mut" } else { "&" };
            Some(format!("remove the `{sign}`: Vet has no references, and a function gets a copy"))
        }
        '|' if is_operator => Some("for two conditions write `||`, and in a `match` write a case for each pattern; Vet has no operators on bits".to_string()),
        _ => None,
    }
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
                    return Err(c001("text is not closed".into(), start, i));
                };
                if let Some(report) = lone_cr(bytes, i) {
                    return Err(report);
                }
                if c == '\n' || c == '\r' {
                    return Err(c001("text is not closed".into(), start, i));
                }
                i += c.len_utf8();
                match c {
                    '"' => break,
                    '\\' => {
                        let esc_start = i - 1;
                        let Some(e) = text[i..].chars().next() else {
                            return Err(c001("text is not closed".into(), start, i));
                        };
                        i += e.len_utf8();
                        match e {
                            'n' => value.push('\n'),
                            't' => value.push('\t'),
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
            b'=' => Eq, b'<' => Lt, b'>' => Gt, b'!' => Bang,
            _ => {
                let c = text[i..].chars().next().expect("i is inside the text");
                let mut report = c001(format!("unexpected character `{c}`"), i, i + c.len_utf8());
                report.fix = single_operator_fix(c, tokens.last(), &text[i + c.len_utf8()..]);
                return Err(report);
            }
        };
        i += 1;
        tokens.push(Token { kind: one, span: span(i) });
    }

    Ok(())
}
