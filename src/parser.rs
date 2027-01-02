// Parser: turns the lexer's tokens into the syntax tree of `ast.rs`, and `dump`
// prints a tree as nested text for tests.
//
// Called by: the CLI and the formatter (Task 3), the type checker (Task 4),
// tests. Depends on: `lexer.rs` (tokens), `ast.rs` (tree), `report.rs` (C001
// and C014 errors, and C021 for `read`, `edit` and `take` in a wrong place), `foreign.rs`
// (which calls such as `println!(..)` stay in the tree for the type checker), `format.rs`
// (the literal of a text in a fix, and the output of an `example` in `dump`).
//
// Constraints:
// - `read`, `edit` and `take` are names. They mean something else only before a name:
//   the first two tokens of a parameter, of an argument (`edit`) or of a value (`take`).
//   `use`, `as` and the words of other languages for it are names too: `uses.rs` reads a line
//   that begins with one of them from the text.
// - A name of another file is one token, `lexer.lex` (`joined`), so each place that takes a
//   name takes it too. Only `own_part` and `types.rs` look at the two parts. A new name and a
//   field have no file before them (`NamePlace::Plain`).
// - One tree has the items of all files. `parse_file` adds a file behind those before it, and
//   the places in it are places in the text of the whole program. `files.rs` does the two steps
//   of it alone: `read_tokens` for several files at the same time, and then `add_tokens`.
// - `where` is a name too, and starts a clause only where a clause can start. `prints` and
//   `prints_error` are words only behind the expression of an `example`.
// - `Name <` starts types only if the matching `>` stands before a `.` or a `{`, which can
//   follow no comparison. Before a `(` it is C001 if the names between can only be types. Everything else is a
//   comparison, so no program without types changes its meaning.
// - The tree has no parentheses, and the formatter writes only the needed ones. So no
//   decision about names may depend on parentheses (`no_types_as_values`, and `edit`
//   in an example).
// - Recursive descent. Every recursive path counts against `MAX_DEPTH` (200):
//   `expr`, unary operators, `stmt` (nested blocks, `else if` chains) and `ty`.
//   Long left-leaning chains (`a + b + ..`, `a.b.c..`) use loops, not
//   recursion, but they build a deep tree that later stages walk recursively.
//   So `mk` also refuses an expression tree higher than `MAX_DEPTH`.
// - After an error the parser skips to the next top-level `fn`, `pub`,
//   `struct`, `enum` or `error`, so one run reports an error per item.
//   Keywords that start an item never appear inside a body, so this is safe. `const` and `type`
//   are names, so they count only at the start of a line and before another name.
// - `self` is a name everywhere. `limits.rs` gives it its meaning in the condition of a `type`.
// - Struct literals are not allowed in the header of `if`, `while`, `for`,
//   `match` and in clauses (`no_struct`), because `{` starts a block there.
//   Any bracket pair turns the rule off again: `f(R { a: 1 })` is fine.
// - A wrong clause order (C014) is recorded and parsing goes on, so the
//   function still gets its other checks.
// - A bad character ends the tokens. The errors before it are reported too, but not
//   an error that depends on what follows (`looked_past_end`). So a look at a token
//   goes through `peek_at`.
// - The names in a `where` are checked in `copies.rs`, so the body still gets its reports.
//   Only a form that is no name, such as `Ord + Clone`, is C001 here. Both use `ability`
//   and `right_where`.
// - Forms of other languages for a value that can be missing (`if let`, `T?`,
//   `Some(x) =>`) are refused here, because they are no Vet syntax. A call such as
//   `Some(x)` or `o.unwrap()` parses or is C001 as any other call, and `types.rs`
//   refuses the names that it can look up.
//   The parser does not know which names are used, so its fixes keep the name of the
//   writer. If that one is used, the C010 of `types.rs` gives a free one. Only an index
//   that the writer did not name is chosen here, by the tokens (`free_index`).
// - Reports have no `func`: the parser does not know the function for a
//   syntax error, and the lexer's C001 has none either.
// - Layout of `dump`: one top-level form per item; a function has its clauses
//   and one line per statement inside `(body ..)`; the closing `)` of the body
//   is alone on a line. Everything below statement level is on one line.

use std::cell::Cell;

use crate::ast::*;
use crate::files::{alone, Near, Use};
use crate::foreign::form;
use crate::format::{output_texts, text_lit};
use crate::lexer::{lex, one_line, Comment, Source, Span, Token, TokenKind as T};
use crate::limits::{is_inside, is_of_limit, right_call, EXAMPLE, FROM};
use crate::report::Report;
use crate::types::{contains_in, foreign_type};
use crate::uses::{chain, file_in_chain, right_line, wrong_line, wrong_pub, InChain, Wrong};

const MAX_DEPTH: u32 = 200;
const LIST_AS_NAME: &str = "`list` makes a list; choose another name";
/// The parser does not know the type of the elements.
const EMPTY_LIST: &str = "write `list<Int> []` with the right type for an empty list";
const MAP_AS_NAME: &str = "`map` makes a map; choose another name";
const EMPTY_MAP: &str = "write `map<Text, Int> []` with the right types for an empty map";
const ARRAY_LENGTH: &str = "the length of an array is a number";
/// The advice for a call that reads the arguments or the input, or ends the program. In Vet
/// these are the parameters and the result of `main`.
pub(crate) const ARGS_OF_MAIN: &str = "give `main` the parameter `read args: List<Text>`, and use `args`, which has no program name, so the first argument is `args[0]`; another function gets it from its caller";
pub(crate) const INPUT_OF_MAIN: &str = "give `main` the parameter `read input: Text`, and use `input`, which has the whole standard input; another function gets it from its caller";
/// The advice in the place of `INPUT_OF_MAIN` for a program that calls `wait_byte`. C015 would
/// refuse the parameter.
pub(crate) const BYTES_OF_INPUT: &str = "use the bytes from `wait_byte`: `push(edit all, value)` collects them in a `var all = list<Int> [];`";
pub(crate) const CODE_OF_MAIN: &str = "end the program with a `return` of the exit code, such as `return 1;` in `main`, which needs the result `-> Int`";
/// What other languages write for `Option.None`. They are free names in Vet.
pub(crate) const NULLS: [&str; 7] = ["None", "none", "null", "NULL", "nil", "undefined", "nullptr"];

/// What other languages write for `Option`, `List` and `Map`. They are free names in Vet.
pub(crate) fn foreign_generic(name: &str) -> Option<&'static str> {
    match name {
        "Optional" | "Maybe" | "Nullable" => Some("Option"),
        "Vec" | "Vector" | "ArrayList" | "Array" => Some("List"),
        "HashMap" | "BTreeMap" | "TreeMap" | "LinkedHashMap" | "IndexMap" | "Dict" | "Dictionary" | "dict" => Some("Map"),
        _ => None,
    }
}

/// Whether the writer means the type `Map` with this name.
fn is_map(name: &str) -> bool {
    name == "Map" || foreign_generic(name) == Some("Map")
}

/// What `where` promises about a type. Each one also gives those before it.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub(crate) enum Ability {
    /// Move, copy and drop, as each type.
    Nothing,
    Equal,
    Order,
}

impl Ability {
    pub(crate) fn word(self) -> &'static str {
        match self {
            Ability::Nothing => "",
            Ability::Equal => "Equal",
            Ability::Order => "Order",
        }
    }
}

/// The ability that a writer means with this name, also from Rust, Go, Java, C# and Swift.
/// `None` for a name that nobody knows. A `Hash` of Rust says nothing about `==`.
pub(crate) fn ability(name: &str) -> Option<Ability> {
    match name {
        "Equal" | "equal" | "Eq" | "PartialEq" | "Equatable" | "Hashable" | "IEquatable" | "comparable" => Some(Ability::Equal),
        "Order" | "order" | "Ord" | "PartialOrd" | "Ordered" | "Comparable" | "IComparable" => Some(Ability::Order),
        "Copy" | "Clone" | "Cloneable" | "Sized" | "Send" | "Sync" | "Default" | "Hash" | "Debug" | "Display" | "any" | "Any" => Some(Ability::Nothing),
        _ => None,
    }
}

/// The whole `where` for these type parameters, each once with its strongest ability.
/// Empty if none has one.
pub(crate) fn where_line(bounds: &[(String, Ability)]) -> String {
    let mut out: Vec<(&str, Ability)> = vec![];
    for (name, ability) in bounds.iter().filter(|(_, ability)| *ability != Ability::Nothing) {
        match out.iter_mut().find(|(other, _)| other == name) {
            Some((_, known)) if *known < *ability => *known = *ability,
            Some(_) => {}
            None => out.push((name, *ability)),
        }
    }
    let out: Vec<String> = out.into_iter().map(|(name, ability)| format!("{name}: {}", ability.word())).collect();
    if out.is_empty() { String::new() } else { format!("where {}", out.join(", ")) }
}

/// The fix for the wrong `where` with the text `old`. `None` for bounds that nobody knows.
pub(crate) fn right_where(old: &str, bounds: Option<&[(String, Ability)]>) -> String {
    let Some(bounds) = bounds else {
        return "the abilities are `Equal` for `==`, and `Order` for `==` and `<`: write one of them, such as `where T: Order`".to_string();
    };
    match where_line(bounds) {
        line if !line.is_empty() => format!("write `{line}`"),
        _ if old.contains("Display") || old.contains("Debug") => format!("remove `{old}`, and let the caller make the text of a `T`"),
        _ => format!("remove `{old}`"),
    }
}

/// The parts between the commas outside all brackets.
fn split_at_commas(tokens: &[Token]) -> Vec<&[Token]> {
    let mut out = vec![];
    let mut rest = tokens;
    while let Some(end) = find_in_types(rest, &T::Comma) {
        out.push(&rest[..end]);
        rest = &rest[end + 1..];
    }
    out.push(rest);
    out
}

/// The first place of a token outside all brackets, where `<` and `>` are brackets too.
fn find_in_types(tokens: &[Token], wanted: &T) -> Option<usize> {
    let mut open = 0;
    for (n, t) in tokens.iter().enumerate() {
        if open == 0 && t.kind == *wanted {
            return Some(n);
        }
        match t.kind {
            T::Lt | T::LParen | T::LBracket => open += 1,
            T::Gt | T::RParen | T::RBracket => open -= 1,
            _ => {}
        }
    }
    None
}

/// Whether this token follows a complete `where`.
fn ends_where(t: &T) -> bool {
    matches!(t, T::LBrace | T::Effects | T::Errors | T::Requires | T::Ensures | T::Example | T::Debug) || matches!(t, T::Ident(word) if word == "where")
}

/// The ability in `Ord + Clone`,`Comparable<T>` or `cmp.Ordered`: the strongest one.
fn ability_in(tokens: &[Token]) -> Option<Ability> {
    let mut best = Ability::Nothing;
    let mut rest = tokens;
    loop {
        let end = find_in_types(rest, &T::Plus).unwrap_or(rest.len());
        // The types behind the name say nothing that Vet needs.
        let path = &rest[..find_in_types(&rest[..end], &T::Lt).unwrap_or(end)];
        let is_name = |t: &Token| matches!(t.kind, T::Ident(_));
        if path.iter().any(|t| !is_name(t) && !matches!(t.kind, T::Dot | T::Colon)) || path.windows(2).any(|t| is_name(&t[0]) && is_name(&t[1])) {
            return None;
        }
        let T::Ident(name) = &path.last()?.kind else { return None };
        let found = ability(name)?;
        if found > best {
            best = found;
        }
        if end == rest.len() {
            return Some(best);
        }
        rest = &rest[end + 1..];
    }
}

/// The first place where the tokens from there on fit, outside all brackets in `tokens`.
fn find_outside(tokens: &[Token], fits: impl Fn(&[Token]) -> bool) -> Option<usize> {
    let mut open = 0;
    for (k, t) in tokens.iter().enumerate() {
        if open == 0 && fits(&tokens[k..]) {
            return Some(k);
        }
        match t.kind {
            T::LParen | T::LBracket | T::LBrace => open += 1,
            T::RParen | T::RBracket | T::RBrace => open -= 1,
            _ => {}
        }
    }
    None
}

/// The place of the `)` for a `(` that stands right before `tokens`.
fn closing(tokens: &[Token]) -> Option<usize> {
    find_outside(tokens, |t| t[0].kind == T::RParen)
}

/// Splits `xs.iter().skip(1)` into `xs` and the calls with their arguments.
fn iterator_calls(tokens: &[Token]) -> (&[Token], Vec<(&str, &[Token])>) {
    let is_call = |t: &[Token]| {
        matches!(t, [Token { kind: T::Dot, .. }, Token { kind: T::Ident(n), .. }, Token { kind: T::LParen, .. }, ..]
            if matches!(n.as_str(), "iter" | "into_iter" | "iter_mut" | "enumerate" | "zip" | "rev" | "skip" | "take" | "step_by" | "filter" | "map"))
    };
    let Some(start) = find_outside(tokens, is_call) else { return (tokens, vec![]) };
    let (mut rest, mut calls) = (&tokens[start..], vec![]);
    while let [Token { kind: T::Dot, .. }, Token { kind: T::Ident(n), .. }, Token { kind: T::LParen, .. }, inside @ ..] = rest {
        let Some(end) = closing(inside) else { break };
        calls.push((n.as_str(), &inside[..end]));
        rest = &inside[end + 1..];
    }
    (&tokens[..start], calls)
}

// Boxed so a `Result` stays small: debug builds keep one per recursion frame.
type R<X> = Result<X, Box<Report>>;

fn report(code: &'static str, message: String, at: Span, fix: Option<String>) -> Box<Report> {
    Box::new(Report::error(code, message, at, fix))
}

fn c001(message: String, at: Span, fix: Option<String>) -> Box<Report> {
    report("C001", message, at, fix)
}

/// How a token is named in a message.
fn show(k: &T) -> String {
    let s = match k {
        T::Ident(n) => return format!("`{n}`"),
        T::Int(n) => return format!("`{n}`"),
        T::Float(f) => return format!("`{f:?}`"),
        T::Text(_) => return "a text".to_string(),
        T::Char(_) => return "a character".to_string(),
        T::LParen => "(", T::RParen => ")", T::LBrace => "{", T::RBrace => "}",
        T::LBracket => "[", T::RBracket => "]", T::Comma => ",", T::Colon => ":",
        T::Semi => ";", T::Dot => ".", T::DotDot => "..", T::Arrow => "->",
        T::FatArrow => "=>", T::Question => "?", T::Underscore => "_",
        T::Plus => "+", T::Minus => "-", T::Star => "*", T::Slash => "/",
        T::Percent => "%", T::Eq => "=", T::EqEq => "==", T::NotEq => "!=",
        T::Lt => "<", T::Le => "<=", T::Gt => ">", T::Ge => ">=",
        T::AndAnd => "&&", T::OrOr => "||", T::Bar => "|", T::Bang => "!",
        // Keywords: the Debug name in lower case is the keyword.
        other => return format!("`{}`", format!("{other:?}").to_lowercase()),
    };
    format!("`{s}`")
}

/// These names cannot be the name of a value, so `f(a < Int, B > (c))` is no pair of
/// comparisons.
fn is_built_in_type(name: &str) -> bool {
    matches!(name, "Int" | "Float" | "Bool" | "Text" | "List" | "Map" | "Option")
}

/// The name without its file: `Token` for `lexer.Token`.
pub(crate) fn own_part(name: &str) -> &str {
    name.rsplit_once('.').map_or(name, |(_, own)| own)
}

fn is_upper(name: &str) -> bool {
    own_part(name).starts_with(char::is_uppercase)
}

/// Capital letters, digits and `_`. No variable or function of a careful writer looks so, and
/// `types.rs` refuses the same name for two things.
fn is_const_name(name: &str) -> bool {
    let name = own_part(name);
    is_upper(name) && name.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
}

/// `maxSize`, `MaxSize` and `max_size` give `MAX_SIZE`, and `parseURL` gives `PARSE_URL`.
fn right_const_name(name: &str) -> String {
    let mut out = String::new();
    let mut was_small = false;
    for c in name.trim_start_matches('_').chars() {
        if c.is_uppercase() && was_small {
            out.push('_');
        }
        was_small = c.is_lowercase();
        out.extend(c.to_uppercase());
    }
    if is_const_name(&out) { out } else { "NAME".to_string() }
}

/// Whether this is the name of a type of one value, here or in another language: `Int`,
/// `string`, `int64`. In Go it stands behind the name of a constant.
fn is_type_name(name: &str) -> bool {
    let small = name.to_ascii_lowercase();
    let known = ["int", "uint", "float", "bool", "text", "char", "byte", "rune", "short"];
    foreign_type(name).is_some() || known.contains(&small.trim_end_matches(|c: char| c.is_ascii_digit()))
}

/// `Int` and the names of other languages for it, such as `i32` and `uint8_t`.
fn is_whole_number(ty: &str) -> bool {
    let small = ty.to_ascii_lowercase();
    let word = small.trim_end_matches("_t").trim_end_matches(|c: char| c.is_ascii_digit());
    ["int", "uint", "integer", "number", "i", "u", "usize", "isize", "long", "short", "byte"].contains(&word)
}

/// What a constant can be, and what to do with any other value.
pub(crate) const CONST_VALUES: &str = "a constant is a number, a character, a text, `true` or `false`, or arithmetic with them and other constants";
pub(crate) const NO_CONST: &str = "write a function that returns the value";

/// Whether the writer of a pattern means a variant or a constant with this name, as in
/// `Some(None)`. As a new name it would fit each value without a report.
pub(crate) fn is_variant(name: &str) -> bool {
    is_upper(name) || NULLS.contains(&name)
}

/// How a pattern binds a field under this name.
pub(crate) fn bound(field: &str, name: &str) -> String {
    if field == name { field.to_string() } else { format!("{field}: {name}") }
}

/// The fix for a field whose name cannot be bound. The rest of the case must change too:
/// the old name there can mean another variable now.
pub(crate) fn other_name(field: &str, name: &str) -> String {
    format!("write `{}`, and use `{name}` for this field in the case", bound(field, name))
}

/// The fix for a variant where only a new name can stand.
pub(crate) fn second_match(field: &str, name: &str) -> String {
    format!("write `{}`, and use a second `match` on `{name}` inside the case", bound(field, name))
}

fn misplaced_edit(at: Span, fix: &str) -> Box<Report> {
    report("C021", "`edit` stands only before a variable in a call".to_string(), at, Some(fix.to_string()))
}

const STORE_FOR_EDIT: &str = "store the value in a `var` first, and write `edit` before its name";
const EDIT_IN_EXAMPLE: &str = "in an `example`, `edit` marks an argument that can change";

pub(crate) const TEXT_IN_QUOTES: &str = "write the expected text itself in quotes, with `\\n` at the end of each line";

fn is_item_start(k: &T) -> bool {
    matches!(k, T::Fn | T::Pub | T::Struct | T::Enum | T::Error)
}

/// Where a name stands. It decides which form of a name is right there.
#[derive(Clone, Copy)]
enum NamePlace {
    /// An expression, a pattern, or the variant after `fails`.
    Value,
    Type,
    Effects,
    Errors,
    /// A declaration or a field: always one name.
    Plain,
}

/// What a pattern such as `Some(x)` of other languages does with the value.
#[derive(PartialEq)]
enum Inside {
    /// It has no name for it: `Some(_)`.
    Nothing,
    Name(String),
    /// It tests it: `Some(1)`, `Some(None)`.
    Test,
}

/// A variant of `Option`, as Vet or another language writes it.
struct OptionPattern {
    is_some: bool,
    inside: Inside,
    /// `Option.None`, `Option.Some { x }` or `Option.Some { x: y }`. The type checker knows
    /// whether `x` is right.
    is_right: bool,
    /// The place behind it.
    end: usize,
}

struct Parser<'a> {
    toks: &'a [Token],
    pos: usize,
    eof: Span,
    depth: u32,
    no_struct: bool,
    /// Inside an `example`, where `edit` can stand before a made value.
    in_example: bool,
    /// The token where a type `[T]` can start: right behind the name of an `edit` parameter.
    run_at: Option<usize>,
    ast: Ast,
    /// The first expression of this file. The ones before it are of other files.
    first_expr: u32,
    /// Height of each expression of this file.
    heights: Vec<u32>,
    reports: Vec<Report>,
    /// A decision needed a token after the last one.
    looked_past_end: Cell<bool>,
    /// The names of the used files. A token such as `lexer.lex` begins with one of them.
    prefixes: &'a [String],
    /// Only `use` lines stand before this place.
    is_header: bool,
    near: Near,
    /// See `add_tokens`.
    has_body: Option<&'a dyn Fn(&str) -> bool>,
}

/// One text without the files that it uses.
pub fn parse(src: &Source) -> Result<Ast, Vec<Report>> {
    let mut ast = Ast { text: src.text.clone(), files: vec![alone(src)], ..Ast::default() };
    let (comments, reports) = add_file(&mut ast, src);
    if !reports.is_empty() {
        return Err(reports);
    }
    ast.comments = comments;
    ast.line_starts = std::iter::once(0)
        .chain(src.text.bytes().enumerate().filter(|(_, b)| *b == b'\n').map(|(i, _)| i as u32 + 1))
        .collect();
    Ok(ast)
}

/// Puts the items of the last file in `ast.files` behind those of the files before it.
/// `ast.text` has the text of all files, and `src` only that of this one.
pub(crate) fn parse_file(ast: &mut Ast, src: &Source) -> Vec<Report> {
    add_file(ast, src).1
}

fn add_file(ast: &mut Ast, src: &Source) -> (Vec<Comment>, Vec<Report>) {
    let file = ast.files.last().expect("the caller added this file");
    let mut tokens = read_tokens(src, &file.uses, file.start);
    let comments = std::mem::take(&mut tokens.comments);
    (comments, add_tokens(ast, tokens, None))
}

/// The tokens of one file, in their places in the text of all files. Each file can have them from
/// another thread. Only the tree grows one file after the other.
pub(crate) struct Tokens {
    tokens: Vec<Token>,
    comments: Vec<Comment>,
    error: Option<Report>,
    prefixes: Vec<String>,
    end: u32,
}

/// `uses` are the `use` lines of this file, and `start` is its place.
pub(crate) fn read_tokens(src: &Source, uses: &[Use], start: u32) -> Tokens {
    let mut lexed = lex(src);
    let prefixes: Vec<String> = uses.iter().map(|u| u.prefix.clone()).collect();
    if start > 0 {
        let error = lexed.error.iter_mut().map(|e| &mut e.at);
        for span in lexed.tokens.iter_mut().map(|t| &mut t.span).chain(error) {
            *span = Span { start: span.start + start, end: span.end + start };
        }
    }
    Tokens { tokens: joined(lexed.tokens, &prefixes), comments: lexed.comments, error: lexed.error, prefixes, end: start + src.text.len() as u32 }
}

/// The same as `parse_file` from the tokens. With `has_body`, a function without type parameters
/// that it refuses gets an empty body, and nothing looks at what stands there.
pub(crate) fn add_tokens(ast: &mut Ast, tokens: Tokens, has_body: Option<&dyn Fn(&str) -> bool>) -> Vec<Report> {
    let Tokens { tokens, error, prefixes, end, .. } = tokens;
    let file = ast.files.last_mut().expect("the caller added this file");
    let near = file.near.clone();
    if !prefixes.is_empty() {
        let names = tokens.iter().filter_map(|t| if let T::Ident(name) = &t.kind { name.split_once('.') } else { None });
        let named: std::collections::HashSet<&str> = names.map(|(prefix, _)| prefix).collect();
        file.uses.iter_mut().for_each(|u| u.is_used = named.contains(u.prefix.as_str()));
    }
    let mut reports = items(ast, &tokens, &prefixes, end, error.as_ref(), &near, has_body);
    if !reports.is_empty() {
        // A wrong or late `use` line also names a file. Without this, each `lexer.lex(x)` in
        // the file would be one more mistake.
        let more = named_files(&tokens, &ast.text[..end as usize], &near);
        if more.iter().any(|name| !prefixes.contains(name)) {
            let all = [prefixes, more].concat();
            let tokens = joined(tokens, &all);
            reports = items(ast, &tokens, &all, end, error.as_ref(), &near, has_body);
        }
    }
    reports
}

/// The items behind each other, and the reports. After a report the tree is not complete.
fn items(ast: &mut Ast, tokens: &[Token], prefixes: &[String], end: u32, error: Option<&Report>, near: &Near, has_body: Option<&dyn Fn(&str) -> bool>) -> Vec<Report> {
    let mut p = Parser {
        has_body,
        toks: tokens,
        pos: 0,
        eof: Span { start: end, end },
        depth: 0,
        no_struct: false,
        in_example: false,
        run_at: None,
        first_expr: ast.exprs.len() as u32,
        ast: std::mem::take(ast),
        heights: Vec::new(),
        reports: Vec::new(),
        looked_past_end: Cell::new(false),
        prefixes,
        is_header: true,
        near: near.clone(),
    };
    while p.pos < p.toks.len() {
        let start = p.pos;
        match p.item() {
            Ok(item) => p.ast.items.push(item),
            // The tokens end at a bad character, not at the end of the program. An
            // error that depends on that end would be false.
            Err(_) if error.is_some() && p.looked_past_end.get() => break,
            Err(r) => {
                let r = p.missing_use(r.at).unwrap_or(r);
                p.reports.push(*r);
                p.recover(start);
            }
        }
    }
    // A report about more text around the bad character has a fix for both.
    let is_inside = |outer: Span, inner: Span| outer.start <= inner.start && inner.end <= outer.end;
    let bad = error.filter(|e| !p.reports.iter().any(|r| is_inside(r.at, e.at)));
    p.reports.extend(bad.cloned());
    *ast = p.ast;
    p.reports
}

/// The tokens with one name for each `lexer.lex`. Then a name of another file can stand where
/// any name can, and only the type checker looks inside. The span can hold spaces and a comment.
fn joined(mut tokens: Vec<Token>, prefixes: &[String]) -> Vec<Token> {
    if prefixes.is_empty() {
        return tokens;
    }
    let mut out: Vec<Token> = Vec::with_capacity(tokens.len());
    let mut n = 0;
    while n < tokens.len() {
        if let [Token { kind: T::Ident(file), span: a }, Token { kind: T::Dot, .. }, Token { kind: T::Ident(name), span: b }, ..] = &tokens[n..] {
            let is_field = out.last().is_some_and(|t| t.kind == T::Dot);
            if !is_field && prefixes.contains(file) {
                out.push(Token { kind: T::Ident(format!("{file}.{name}")), span: Span { start: a.start, end: b.end } });
                n += 3;
                continue;
            }
        }
        // Nothing looks back at this one.
        let Token { kind, span } = &mut tokens[n];
        out.push(Token { kind: std::mem::replace(kind, T::Dot), span: *span });
        n += 1;
    }
    out
}

/// The words that begin a `use` line, also in other languages.
const USE_WORDS: [&str; 5] = ["use", "mod", "import", "from", "package"];

/// The names that the wrong lines give to files.
fn named_files(tokens: &[Token], text: &str, near: &Near) -> Vec<String> {
    let mut out = vec![];
    for t in tokens {
        let start = t.span.start as usize;
        let is_line = matches!(&t.kind, T::Ident(word) if USE_WORDS.contains(&word.as_str())) && (start == 0 || text[..start].ends_with(['\n', ' ']));
        if !is_line {
            continue;
        }
        match right_line(text, start) {
            Some(line) => out.push(line.prefix().to_string()),
            None => out.extend(wrong_line(text, start, near).into_iter().flat_map(|w| w.prefixes)),
        }
    }
    out
}

impl<'a> Parser<'a> {
    // ------------------------------------------------------------ tokens

    fn peek(&self) -> Option<&T> {
        self.peek_at(0)
    }

    fn peek_at(&self, n: usize) -> Option<&T> {
        let token = self.toks.get(self.pos + n);
        if token.is_none() {
            self.looked_past_end.set(true);
        }
        token.map(|t| &t.kind)
    }

    /// Two equal tokens without a space between them, such as `::` and `++`, which
    /// are one operator in other languages. `n` is the place of the first one.
    /// Not through `peek_at`: a bad character between the two also separates them, so
    /// the answer does not depend on the missing tokens.
    fn is_double(&self, n: usize, k: &T) -> bool {
        match self.toks.get(self.pos + n..self.pos + n + 2) {
            Some([a, b]) => a.kind == *k && b.kind == *k && a.span.end == b.span.start,
            _ => false,
        }
    }

    fn here(&self) -> Span {
        self.toks.get(self.pos).map_or(self.eof, |t| t.span)
    }

    fn start(&self) -> u32 {
        self.here().start
    }

    fn prev_end(&self) -> u32 {
        if self.pos == 0 { 0 } else { self.toks[self.pos - 1].span.end }
    }

    fn span_from(&self, start: u32) -> Span {
        Span { start, end: self.prev_end() }
    }

    fn at(&self, k: &T) -> bool {
        self.peek() == Some(k)
    }

    fn eat(&mut self, k: &T) -> bool {
        let hit = self.at(k);
        if hit {
            self.pos += 1;
        }
        hit
    }

    fn found(&self) -> String {
        self.peek().map_or("the end of the file".to_string(), show)
    }

    fn expected(&self, what: &str) -> Box<Report> {
        c001(format!("expected {what}, found {}", self.found()), self.here(), None)
    }

    fn expect(&mut self, k: &T) -> R<Span> {
        if self.at(k) {
            let span = self.here();
            self.pos += 1;
            Ok(span)
        } else {
            Err(self.expected(&show(k)))
        }
    }

    fn ident(&mut self) -> R<Ident> {
        self.ident_at(NamePlace::Plain)
    }

    fn ident_at(&mut self, place: NamePlace) -> R<Ident> {
        if let Some(T::Ident(n)) = self.peek() {
            let name = n.clone();
            let span = self.here();
            if let (NamePlace::Plain, Some((_, own))) = (place, name.rsplit_once('.')) {
                return Err(c001(format!("a new name and a field have no file before them, found `{name}`"), span, Some(format!("write only `{own}`"))));
            }
            self.pos += 1;
            self.no_double_colon(place)?;
            Ok(Ident { name, span })
        } else {
            self.no_double_colon(place)?;
            let mut r = self.expected("a name");
            if self.at(&T::List) {
                r.fix = Some(LIST_AS_NAME.to_string());
            } else if self.at(&T::Map) {
                r.fix = Some(MAP_AS_NAME.to_string());
            }
            Err(r)
        }
    }

    /// Whether the token at `n` starts a name. `list` and `map` count, because the report
    /// about them is better than one about the word before it.
    fn is_name(&self, n: usize) -> bool {
        matches!(self.peek_at(n), Some(T::Ident(_) | T::List | T::Map))
    }

    /// Whether `list` or `map` stands at `n`, and what follows cannot make a value with it.
    fn is_maker_as_name(&self, n: usize) -> bool {
        matches!(self.peek_at(n), Some(T::List | T::Map)) && !matches!(self.peek_at(n + 1), Some(T::LBracket | T::Lt))
    }

    /// Whether the token at `n` starts a value and cannot follow a name. So `take 5` is
    /// no use of a variable with the name `take`, but `take [0]` and `take - 5` are.
    fn is_value(&self, n: usize) -> bool {
        self.is_name(n) || matches!(self.peek_at(n), Some(T::Int(_) | T::Float(_) | T::Text(_) | T::Char(_) | T::True | T::False))
    }

    /// `{ name :`, which cannot start a block. But `{ Color::Red` can: it is a block
    /// with a wrong pattern.
    fn at_fields(&self) -> bool {
        // `{ x }` and `{ x, ..` are fields without a value. No block starts so: a
        // statement has a `;`.
        let is_field = matches!(self.peek_at(2), Some(T::Colon | T::Comma | T::RBrace)) && !self.is_double(2, &T::Colon);
        self.at(&T::LBrace) && matches!(self.peek_at(1), Some(T::Ident(_))) && is_field
    }

    fn at_word(&self, word: &str) -> bool {
        matches!(self.peek(), Some(T::Ident(n)) if n == word)
    }

    fn text(&self, span: Span) -> &str {
        &self.ast.text[span.start as usize..span.end as usize]
    }

    fn expr_text(&self, e: ExprId) -> &str {
        self.text(self.ast.exprs[e as usize].span)
    }

    /// A name, a field or an element: a place that has a name in the source.
    fn is_place(&self, e: ExprId) -> bool {
        matches!(self.ast.exprs[e as usize].kind, ExprKind::Name(_) | ExprKind::Field { .. } | ExprKind::Index { .. })
    }

    /// Called after a name, and where a name is missing, because of `::Color`. Agents
    /// know `Color::Red` from other languages, so the report shows the names as Vet
    /// writes them at this place.
    fn no_double_colon(&self, place: NamePlace) -> R<()> {
        if !self.is_double(0, &T::Colon) {
            return Ok(());
        }
        let at = Span { start: self.here().start, end: self.toks[self.pos + 1].span.end };
        // `Pair::<Int, Bool>` of Rust.
        let before = self.pos.checked_sub(1).map(|n| &self.toks[n].kind);
        let types_end = if self.peek_at(2) == Some(&T::Lt) { self.type_args_end(2, 1) } else { None };
        if let (Some(T::Ident(name)), Some(end), NamePlace::Type | NamePlace::Value) = (before, types_end, place) {
            let types = self.text_of(&self.toks[self.pos + 2..self.pos + end]);
            let fix = match self.peek_at(end) {
                _ if matches!(place, NamePlace::Type) => format!("write `{name}{types}`"),
                Some(T::LParen) => format!("remove `::{types}`: the types follow from the arguments"),
                _ if self.is_double(end, &T::Colon) => self.variant_with_types(name, types, end),
                _ => format!("write `{name}{types}`"),
            };
            return Err(c001("Vet has no `::`".to_string(), at, Some(fix)));
        }
        // The names around each `::`. No name can stand before a `::` at the start.
        let mut names = vec![];
        let mut n = 0;
        if let T::Ident(first) = &self.toks[self.pos - 1].kind {
            names.push(first.as_str());
        }
        while self.is_double(n, &T::Colon) {
            let Some(T::Ident(name)) = self.peek_at(n + 2) else {
                names.clear();
                break;
            };
            names.push(name);
            n += 3;
        }
        let is_declared = |name: &str, has_kind: fn(&T) -> bool| {
            self.toks.windows(2).any(|t| has_kind(&t[0].kind) && matches!(&t[1].kind, T::Ident(n) if n == name))
        };
        if let (NamePlace::Value, [.., ty, name], Some((value, _))) = (place, &names[..], self.in_parentheses(n)) {
            if self.is_limit(ty) {
                return Err(c001("Vet has no `::`".to_string(), at, Some(right_call(ty, name, value, true))));
            }
        }
        let has_variants = |name: &str| is_declared(name, |k| matches!(k, T::Enum | T::Error));
        // `crate::lexer::lex` and `lexer::lex`.
        let path = match &names[..] {
            ["crate" | "self" | "super", rest @ ..] => rest,
            all => all,
        };
        if let ([file, _, ..], false) = (path, matches!(place, NamePlace::Plain | NamePlace::Effects)) {
            // All variants of an error stand in the clause together.
            let path = if matches!(place, NamePlace::Errors) { &path[..2] } else { path };
            let fix = match self.prefixes.iter().any(|p| p == file) {
                true => Some(format!("write `{}`", path.join("."))),
                false if is_upper(file) => None,
                false => self.file_in(path).map(|found| found.right_name()),
            };
            if fix.is_some() {
                return Err(c001("Vet has no `::`".to_string(), at, fix));
            }
        }
        let fix = match (place, &names[..]) {
            // `lexer.Kind::Word`: the first name has its file.
            (NamePlace::Type, [ty, _]) if ty.contains('.') => format!("write `{ty}`"),
            (NamePlace::Errors, [ty, _]) if ty.contains('.') => format!("write only `{ty}`, one time for all its variants"),
            (NamePlace::Value, [ty, variant]) if ty.contains('.') => match self.peek_at(n) {
                Some(T::LParen) => format!("write `{ty}.{variant} {{ .. }}` with the name of each field"),
                _ => format!("write `{ty}.{variant}`"),
            },
            (NamePlace::Type, [name]) if is_upper(name) => format!("write `{name}`"),
            (NamePlace::Type, [.., module, name]) if !is_upper(module) && is_upper(name) => format!("write `{name}`"),
            (NamePlace::Type, _) => "write only the name of the type".to_string(),
            // The only effect.
            (NamePlace::Effects, _) => "write only `Console`".to_string(),
            (NamePlace::Errors, [.., ty, _]) if has_variants(ty) || is_upper(ty) => format!("write only `{ty}`, one time for all its variants"),
            (NamePlace::Errors, [.., ty]) => format!("write only `{ty}`, one time for all its variants"),
            (NamePlace::Plain, [.., name]) => format!("write only `{name}`"),
            (NamePlace::Errors | NamePlace::Plain, []) => "write one name without `::`".to_string(),
            // `::Red` alone does not say which type it belongs to.
            (NamePlace::Value, [name]) if !is_upper(name) || is_declared(name, is_item_start) => format!("write `{name}`"),
            (NamePlace::Value, [.., "Option", "None"]) => "write `Option.None`".to_string(),
            (NamePlace::Value, [.., "Option", "Some"]) => match self.in_parentheses(n) {
                Some((value, _)) => self.some_of("Option", value),
                None => "write `Option.Some { value: .. }`".to_string(),
            },
            (NamePlace::Value, ["Vec" | "List", "new" | "with_capacity" | "default"]) => EMPTY_LIST.to_string(),
            (NamePlace::Value, [.., ty, "new" | "with_capacity" | "default"]) if is_map(ty) => EMPTY_MAP.to_string(),
            // Only for a type of this program: `Int::MAX` is not `Int.MAX`.
            (NamePlace::Value, [.., ty, variant]) if has_variants(ty) && is_upper(variant) => {
                if self.peek_at(n) == Some(&T::LParen) {
                    format!("write `{ty}.{variant} {{ .. }}` with the name of each field")
                } else {
                    format!("write `{ty}.{variant}`")
                }
            }
            (NamePlace::Value, [.., "env", "args" | "args_os"]) => ARGS_OF_MAIN.to_string(),
            (NamePlace::Value, [.., "io", "stdin" | "read_to_string"]) => {
                let waits = self.toks.iter().any(|t| matches!(&t.kind, T::Ident(name) if name == "wait_byte"));
                if waits { BYTES_OF_INPUT } else { INPUT_OF_MAIN }.to_string()
            }
            (NamePlace::Value, [.., "process", "exit"] | [.., "ExitCode", _]) => CODE_OF_MAIN.to_string(),
            (NamePlace::Value, _) => "write a variant as `Type.Variant`, and call a function by its plain name".to_string(),
        };
        Err(c001("Vet has no `::`".to_string(), at, Some(fix)))
    }

    /// The text between the `(` at `n` and its `)`, and the place behind.
    fn in_parentheses(&self, n: usize) -> Option<(&str, usize)> {
        if self.peek_at(n) != Some(&T::LParen) {
            return None;
        }
        let mut open = 1;
        let mut end = n + 1;
        loop {
            match self.peek_at(end)? {
                T::LParen => open += 1,
                T::RParen if open == 1 => break,
                T::RParen => open -= 1,
                _ => {}
            }
            end += 1;
        }
        let inside = Span { start: self.toks[self.pos + n].span.end, end: self.toks[self.pos + end].span.start };
        Some((self.text(inside).trim(), end + 1))
    }

    /// The fix for `Option.Some(value)`. `name` can have types: `Option<Int>`.
    fn some_of(&self, name: &str, value: &str) -> String {
        let (open, close) = if self.no_struct { ("(", ")") } else { ("", "") };
        format!("write `{open}{name}.Some {{ value: {value} }}{close}`")
    }

    /// How a case gives the value of the `Option` `of`, which it calls `name`, away if it is
    /// owned. The parser does not know the type, so the fix names both ways.
    fn for_owned(&self, of: ExprId, name: &str) -> String {
        match &self.ast.exprs[of as usize].kind {
            ExprKind::Name(n) => format!("`match take {n}` and `take {name}`"),
            // `take` works for a field only if the function owns the variable, and never for
            // an element. The parser does not know who owns it.
            ExprKind::Field { .. } | ExprKind::Index { .. } => format!("`copy({name})`"),
            _ => format!("`take {name}`"),
        }
    }

    /// A variant of `Option` at the token `n`, where a pattern stands. Names that this
    /// program can give a meaning, such as `Some.A`, are none.
    fn option_pattern(&self, n: usize) -> Option<OptionPattern> {
        let Some(T::Ident(first)) = self.peek_at(n) else { return None };
        let (at, has_dot) = if first == "Option" {
            let behind = if self.peek_at(n + 1) == Some(&T::Lt) { self.type_args_end(n + 1, 1)? } else { n + 1 };
            match self.peek_at(behind) {
                Some(T::Dot) => (behind + 1, behind == n + 1),
                Some(T::Colon) if self.is_double(behind, &T::Colon) => (behind + 2, false),
                _ => return None,
            }
        } else if self.peek_at(n + 1) == Some(&T::Dot) || self.is_double(n + 1, &T::Colon) {
            return None;
        } else {
            (n, false)
        };
        let Some(T::Ident(name)) = self.peek_at(at) else { return None };
        let end = at + 1;
        if name == "None" || (first != "Option" && NULLS.contains(&name.as_str())) {
            return Some(OptionPattern { is_some: false, inside: Inside::Nothing, is_right: has_dot, end });
        }
        if name != "Some" {
            return None;
        }
        let of_name = |x: &str| if is_variant(x) { Inside::Test } else { Inside::Name(x.to_string()) };
        // `pattern_field` reports what is wrong behind a colon.
        let mut is_right = has_dot;
        let (inside, end) = match (self.peek_at(end), self.peek_at(end + 1), self.peek_at(end + 2)) {
            (Some(T::LParen), Some(T::Underscore), Some(T::RParen)) => (Inside::Nothing, end + 3),
            (Some(T::LParen), Some(T::Ident(x)), Some(T::RParen)) => (of_name(x), end + 3),
            (Some(T::LParen), ..) => (Inside::Test, self.in_parentheses(end)?.1),
            (Some(T::LBrace), Some(T::Ident(x)), Some(T::RBrace)) => (of_name(x), end + 3),
            (Some(T::LBrace), Some(T::Ident(_)), Some(T::Colon)) => {
                let close = end + 4 + usize::from(self.peek_at(end + 4) == Some(&T::Comma));
                match (self.peek_at(end + 3), self.peek_at(close)) {
                    (Some(T::Ident(x)), Some(T::RBrace)) => (of_name(x), close + 1),
                    (Some(T::Underscore), Some(T::RBrace)) => (Inside::Nothing, close + 1),
                    _ => (Inside::Test, end + 3),
                }
            }
            _ => (Inside::Nothing, end),
        };
        is_right &= self.peek_at(at + 1) != Some(&T::LParen);
        Some(OptionPattern { is_some: true, inside, is_right, end })
    }

    /// The report for a pattern of other languages, such as `Some(x)`.
    fn no_foreign_pattern(&self) -> R<()> {
        let Some(found) = self.option_pattern(0).filter(|f| !f.is_right) else { return Ok(()) };
        let fix = match found.inside {
            _ if !found.is_some => "write `Option.None`".to_string(),
            Inside::Nothing => "write `Option.Some`".to_string(),
            Inside::Name(x) => format!("write `Option.Some {{ {} }}`", bound("value", &x)),
            Inside::Test => "write `Option.Some { value }`, and test `value` inside the case".to_string(),
        };
        if self.is_double(1, &T::Colon) {
            let at = Span { start: self.toks[self.pos + 1].span.start, end: self.toks[self.pos + 2].span.end };
            return Err(c001("Vet has no `::`".to_string(), at, Some(fix)));
        }
        let at = Span { start: self.start(), end: self.toks[self.pos + found.end - 1].span.end };
        Err(c001("a case names the variant as `Type.Variant { field }`".to_string(), at, Some(fix)))
    }

    /// The report for `if let`, `while let` and `let Some(x) = ..`, at the `let`. `start` is
    /// where the statement begins.
    fn let_with_pattern(&mut self, start: u32, word: &str) -> R<Box<Report>> {
        self.pos += 1;
        let found = self.option_pattern(0);
        let name = match (&found, self.peek(), self.peek_at(1)) {
            (Some(OptionPattern { inside: Inside::Name(x), .. }), ..) => Some(x.clone()),
            // `if let x = f()`.
            (None, Some(T::Ident(x)), Some(T::Eq)) => Some(x.clone()),
            _ => None,
        };
        let is_known = found.is_some() || name.is_some();
        self.pos += found.as_ref().map_or(usize::from(self.peek().is_some()), |f| f.end);
        let at = self.span_from(start);
        let message = match word {
            "let" => "Vet has no `let` with a pattern".to_string(),
            _ => format!("Vet has no `{word} let`"),
        };
        if !is_known || !self.eat(&T::Eq) {
            return Ok(c001(message, at, Some("write a `match`".to_string())));
        }
        let of = self.header_expr()?;
        let x = self.expr_text(of);
        if let Some(OptionPattern { is_some: false, .. }) = found {
            return Ok(c001(message, at, Some(format!("write `{word} {x} == Option.None`"))));
        }
        let found = found.map(|f| f.inside);
        let name = name.unwrap_or("value".to_string());
        let cases = |none: &str| format!("match {x} {{ Option.Some {{ {} }} => {{ .. }} Option.None => {{ {none} }} }}", bound("value", &name));
        let mut fix = match word {
            "while" => format!("write `while true {{ {} }}`", cases("break;")),
            _ => format!("write `{}`", cases("..")),
        };
        if word == "let" {
            fix += " with the rest of the block in the first case";
        }
        if found == Some(Inside::Test) {
            fix += ", and test `value` inside the first case";
        }
        if found != Some(Inside::Nothing) {
            fix += &format!(". To give an owned `{name}` away, write {}", self.for_owned(of, &name));
        }
        Ok(c001(message, at, Some(fix)))
    }

    fn int_literal(&mut self) -> R<u64> {
        if let Some(T::Int(n)) = self.peek() {
            let n = *n;
            self.pos += 1;
            Ok(n)
        } else {
            Err(self.expected("a number"))
        }
    }

    fn at_const(&self) -> bool {
        matches!(self.peek(), Some(T::Ident(n)) if is_const_name(n))
    }

    /// The `N` of `[T; N]` and `[value; N]`: a number or the name of a constant.
    fn array_len(&mut self) -> R<ArrayLen> {
        let at = self.here();
        let len = match self.peek() {
            Some(T::Ident(n)) if is_const_name(n) => ArrayLen::Const(self.ident_at(NamePlace::Value)?),
            _ => match self.int_literal()? {
                0 => return Err(c001("an array needs at least one element".to_string(), at, None)),
                n => ArrayLen::Number(n),
            },
        };
        if let Some(T::Plus | T::Minus | T::Star | T::Slash) = self.peek() {
            let mut r = self.expected("`]`");
            r.fix = Some("declare a `const` with this value, and write its name".to_string());
            return Err(r);
        }
        Ok(len)
    }

    /// Skip to the next item start. Always moves past the item that failed, so
    /// the loop in `parse` ends.
    fn recover(&mut self, item_start: usize) {
        self.depth = 0;
        self.no_struct = false;
        self.in_example = false;
        self.pos = self.pos.max(item_start + 1);
        while self.pos < self.toks.len() && !is_item_start(&self.toks[self.pos].kind) && !self.is_line_with("const") && !self.is_line_with("type") && !self.is_use_line() {
            self.pos += 1;
        }
    }

    /// Whether a `use` or a word for it stands at the start of a line, as none in a body does.
    fn is_use_line(&self) -> bool {
        let start = self.start() as usize;
        USE_WORDS.iter().any(|w| self.at_word(w)) && (start == 0 || self.ast.text.as_bytes()[start - 1] == b'\n') && !matches!(self.peek_at(1), Some(T::Eq | T::Dot))
    }

    /// The report for a name of a file that this one does not use, close to a mistake at `at`:
    /// `lexer.lex(x)` and `lexer.Token` are no Vet without the `use` line.
    fn missing_use(&self, at: Span) -> Option<Box<Report>> {
        let end = self.toks.partition_point(|t| t.span.start <= at.start);
        // `app.text.words.split(` has eight tokens, and the mistake is the last one.
        for n in end.saturating_sub(8)..end {
            let Some([Token { kind: T::Ident(file), span }, Token { kind: T::Dot, .. }, Token { kind: T::Ident(_), .. }]) = self.toks.get(n..n + 3) else { continue };
            let is_field = n > 0 && self.toks[n - 1].kind == T::Dot;
            // The parser knows no variables, but each one is new somewhere.
            let is_new = |t: &[Token]| match t {
                [Token { kind: T::Let | T::Var | T::For, .. }, Token { kind: T::Ident(name), .. }] | [Token { kind: T::Ident(name), .. }, Token { kind: T::Colon, .. }] => name == file,
                [Token { kind: T::LBrace | T::Comma, .. }, Token { kind: T::Ident(name), .. }] => name == file,
                _ => false,
            };
            if is_field || self.toks.windows(2).any(is_new) {
                continue;
            }
            let Some(found) = self.file_in(&chain(&self.ast.text[span.start as usize..])) else { continue };
            return Some(report("C002", format!("unknown name `{file}`"), *span, Some(found.fix(file))));
        }
        None
    }

    fn file_in(&self, parts: &[&str]) -> Option<InChain> {
        let file = self.ast.files.last()?;
        file_in_chain(parts, file, &self.ast.text[file.start as usize..self.eof.end as usize])
    }

    /// Goes behind this place in the text.
    fn skip_to(&mut self, end: usize) {
        while self.toks.get(self.pos).is_some_and(|t| (t.span.start as usize) < end) {
            self.pos += 1;
        }
    }

    fn wrong(&mut self, start: u32, wrong: Wrong) -> Box<Report> {
        self.skip_to(wrong.end);
        c001(wrong.message, Span { start, end: wrong.end as u32 }, Some(wrong.fix))
    }

    /// `use lexer;`, or the report for the same in another form. `None` if the item is
    /// something else.
    fn use_line(&mut self) -> R<Option<UseDecl>> {
        let start = self.start();
        let at = start as usize;
        let word = match (self.peek(), self.toks.get(self.pos + 1).map(|t| &t.kind)) {
            (Some(T::Ident(w)), _) | (Some(T::Pub), Some(T::Ident(w))) => w.as_str(),
            (Some(T::Let), _) => "let",
            (Some(T::Var), _) => "var",
            _ => return Ok(None),
        };
        let is_require = |line: &str| line.lines().next().is_some_and(|l| l.contains("require("));
        if !(USE_WORDS.contains(&word) || matches!(word, "const" | "let" | "var") && is_require(&self.ast.text[at..])) {
            return Ok(None);
        }
        let Some(line) = right_line(&self.ast.text, at) else {
            return match wrong_line(&self.ast.text[..self.eof.end as usize], at, &self.near) {
                Some(wrong) => Err(self.wrong(start, wrong)),
                None => Ok(None),
            };
        };
        self.skip_to(line.end);
        let span = self.span_from(start);
        if !self.is_header {
            let fix = format!("move `{}` to the top of the file", self.text(span));
            self.reports.push(*report("C014", "a `use` line stands before everything else".to_string(), span, Some(fix)));
        }
        Ok(Some(UseDecl { path: line.path, alias: line.alias, span }))
    }

    /// Whether `const` or `type` stands at the start of a line, as none in a body does.
    fn is_line_with(&self, word: &str) -> bool {
        let start = self.start() as usize;
        self.at_word(word) && self.is_name(1) && (start == 0 || self.ast.text.as_bytes()[start - 1] == b'\n')
    }

    // ------------------------------------------------------------ limits

    fn nested<X>(&mut self, f: impl FnOnce(&mut Self) -> R<X>) -> R<X> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(c001(
                format!("code is nested deeper than {MAX_DEPTH} levels"),
                self.here(),
                Some("split it into smaller functions or steps".to_string()),
            ));
        }
        let r = f(self);
        self.depth -= 1;
        r
    }

    fn mk(&mut self, kind: ExprKind, span: Span, kids: &[ExprId]) -> R<ExprId> {
        let h = 1 + kids.iter().map(|k| self.heights[(*k - self.first_expr) as usize]).max().unwrap_or(0);
        if h > MAX_DEPTH {
            return Err(c001(
                // Recursion is guarded by `nested`, so a tree this high is a
                // flat chain (`a + b + ..`, `a.b.c..`) built by a loop.
                format!("a chain of operators or accesses is longer than {MAX_DEPTH}"),
                span,
                Some("split it into steps with `let`".to_string()),
            ));
        }
        self.ast.exprs.push(Expr { kind, span });
        self.heights.push(h);
        Ok(self.ast.exprs.len() as u32 - 1)
    }

    fn push_stmt(&mut self, kind: StmtKind, start: u32) -> StmtId {
        let span = self.span_from(start);
        self.ast.stmts.push(Stmt { kind, span });
        self.ast.stmts.len() as u32 - 1
    }

    /// Items inside `open .. close` separated by commas, with an optional
    /// trailing comma. The opening token is already consumed. Brackets allow
    /// struct literals again.
    fn delimited<X>(&mut self, close: &T, mut item: impl FnMut(&mut Self) -> R<X>) -> R<Vec<X>> {
        let saved = std::mem::replace(&mut self.no_struct, false);
        let mut out = Vec::new();
        loop {
            if self.eat(close) {
                break;
            }
            out.push(item(self)?);
            if self.eat(&T::Comma) {
                continue;
            }
            self.expect(close)?;
            break;
        }
        self.no_struct = saved;
        Ok(out)
    }

    // ------------------------------------------------------------ items

    /// `const NAME = value;`. `None` if no constant of any language starts here.
    fn const_decl(&mut self) -> R<Option<ConstDecl>> {
        let start = self.start();
        let is_pub = self.at(&T::Pub);
        let word = usize::from(is_pub);
        if matches!(self.peek_at(word), Some(T::Ident(w)) if w == "const") && self.is_name(word + 1) && self.peek_at(word + 2) == Some(&T::Eq) {
            self.pos += word + 1;
            let name = self.ident()?;
            if !is_const_name(&name.name) {
                let fix = format!("write `{}`, also where it is used", right_const_name(&name.name));
                let message = "the name of a constant has only capital letters, digits and `_`".to_string();
                return Err(c001(message, name.span, Some(fix)));
            }
            self.expect(&T::Eq)?;
            let value = self.expr()?;
            self.expect(&T::Semi)?;
            return Ok(Some(ConstDecl { is_pub, name, value, span: self.span_from(start) }));
        }
        // `pub const x: T =`, `static final int X =` and `let X =`: words, a name and maybe a type.
        let is_word = |t: &Token| matches!(t.kind, T::Ident(_) | T::Let | T::Var | T::Pub);
        let end = self.toks[self.pos..].iter().position(|t| !is_word(t)).unwrap_or(self.toks.len() - self.pos);
        // Behind a `:` anything can follow, such as `&str` and `[Text; 2]`.
        if !matches!(self.peek_at(end), Some(T::Eq | T::Colon)) {
            return Ok(None);
        }
        let head = &self.toks[self.pos..self.pos + end];
        let mut name_at = end.wrapping_sub(1);
        if let (Some(T::Eq), [.., Token { kind: T::Ident(_), .. }, Token { kind: T::Ident(ty), .. }]) = (self.peek_at(end), head) {
            let is_name = !["const", "static", "final", "constexpr"].contains(&self.text(head[end - 2].span));
            if is_name && is_type_name(ty) {
                name_at = end - 2;
            }
        }
        let Some(Token { kind: T::Ident(name), .. }) = head.get(name_at) else { return Ok(None) };
        let words: Vec<&str> = head[..name_at].iter().map(|t| self.text(t.span)).collect();
        if !["const", "static", "final", "constexpr", "let", "var"].iter().any(|w| words.contains(w)) {
            return Ok(None);
        }
        let is_pub = ["pub", "public", "export"].iter().any(|w| words.contains(w));
        let message = if words == ["const"] || words == ["pub", "const"] {
            "a constant has no type, because its value shows it"
        } else {
            "a value at the top level is a constant, as `const NAME = value;`"
        };
        let mut at = Span { start, end: head[end - 1].span.end };
        // The type goes too. It is read from the text, because `&` in it is no token.
        if self.peek_at(end) == Some(&T::Colon) {
            let from = self.toks[self.pos + end].span.end;
            let line = self.ast.text[from as usize..].lines().next().unwrap_or("");
            let ty = line.split('=').next().unwrap_or("");
            at.end = from + ty.trim_end().len() as u32;
            // Without the type of `[Text; 2]` or `List<Int>`, the value would be the next mistake.
            if ty.contains(['[', '<']) {
                return Err(c001(CONST_VALUES.to_string(), at, Some(NO_CONST.to_string())));
            }
        }
        let word = if is_pub { "pub " } else { "" };
        Err(c001(message.to_string(), at, Some(format!("write `{word}const {}`", right_const_name(name)))))
    }

    /// Whether this file declares a limited type with this name.
    fn is_limit(&self, name: &str) -> bool {
        self.toks.windows(3).any(|t| matches!((&t[0].kind, &t[1].kind, &t[2].kind), (T::Ident(word), T::Ident(n), T::Eq) if word == "type" && n == name))
    }

    /// `type Month = Int where self >= 1 && self <= 12;`. `None` if no type with one value
    /// inside starts here, as other languages write it.
    fn limit_decl(&mut self) -> R<Option<LimitDecl>> {
        let start = self.start();
        let is_pub = self.at(&T::Pub);
        let word = usize::from(is_pub);
        // A look at more tokens than needed would hide an error at the end of the file.
        let first = match self.peek_at(word) {
            Some(T::Struct) => "struct",
            Some(T::Ident(w)) => w,
            _ => return Ok(None),
        };
        if !["type", "struct", "newtype", "typedef", "subtype", "alias", "typealias"].contains(&first) {
            return Ok(None);
        }
        let Some(T::Ident(name)) = self.peek_at(word + 1) else { return Ok(None) };
        let name = name.clone();
        let behind = self.peek_at(word + 2);
        let pub_word = if is_pub { "pub " } else { "" };
        let right = |limit: &str| format!("write `{pub_word}type {name} = Int where {limit};`");
        let example = right(EXAMPLE) + " with the right limit";
        match first {
            "type" => {}
            // `struct Month(Int);` and `newtype Month = Int;`
            "struct" if behind == Some(&T::LParen) => {
                let end = self.toks[self.pos..].iter().position(|t| matches!(t.kind, T::RParen | T::Semi | T::LBrace)).unwrap_or(word + 3);
                let inside = self.text_of(&self.toks[self.pos + word + 3..self.pos + end.max(word + 3)]);
                let inside = inside.trim_start_matches("pub ");
                let fix = match inside {
                    "" => None,
                    _ if inside.contains(',') => Some(format!("give each field a name, as in `{pub_word}struct {name} {{ value: Int, .. }}`")),
                    _ if is_whole_number(inside) => Some(example),
                    _ => Some(format!("write `{pub_word}struct {name} {{ value: {inside} }}`")),
                };
                let at = self.toks[self.pos + word + 2].span;
                // A `struct` or `pub` before the end would start the next item.
                self.pos += end;
                return Err(c001("each field of a struct has a name".to_string(), at, fix));
            }
            "struct" => return Ok(None),
            _ => return Err(c001(format!("Vet has no `{first}`"), self.toks[self.pos + word].span, Some(example))),
        }
        match behind {
            Some(kind) if matches!(kind, T::Struct | T::LBrace) || *kind == T::Eq && matches!(self.peek_at(word + 3), Some(T::Struct | T::LBrace)) => {
                let at = self.toks[self.pos + word].span;
                // The `struct` in the middle would start the next item.
                self.pos += word + 4;
                return Err(c001("`type` is only for an `Int` with a limit".to_string(), at, Some(format!("write `{pub_word}struct {name} {{`"))));
            }
            Some(T::Lt) => {
                return Err(c001("a type with a limit has no type parameters".to_string(), self.toks[self.pos + word + 2].span, Some(example)));
            }
            _ => {}
        }
        self.pos += word + 1;
        let name = self.ident()?;
        if !self.eat(&T::Eq) {
            let mut r = self.expected("`=`");
            r.fix = Some(example);
            return Err(r);
        }
        // `type Month = 1..12;`
        let behind = self.toks[self.pos..].iter().take_while(|t| t.kind != T::Semi).count();
        if let Some(limit) = self.limit_of_range(&self.toks[self.pos..self.pos + behind], "<=") {
            let at = Span { start: self.start(), end: self.toks[self.pos + behind - 1].span.end };
            return Err(c001("the type of a number is `Int`, and its limit is a condition".to_string(), at, Some(right(&limit))));
        }
        let base = self.ty()?;
        if !self.at_word("where") {
            let found = self.text(self.ast.types[base as usize].span).to_string();
            let mut r = self.expected("`where`");
            if self.at(&T::Semi) {
                r = c001(format!("another name for `{found}` checks nothing, so Vet has none"), self.span_from(start), None);
            }
            let other = if self.at(&T::Semi) { format!(", or write `{found}` where you use `{}`", name.name) } else { String::new() };
            r.fix = Some(if is_whole_number(&found) { example + &other } else { format!("write `{found}` where you use `{}`: only an `Int` can have a limit", name.name) });
            return Err(r);
        }
        self.pos += 1;
        if self.at_word("self") && self.peek_at(1) == Some(&T::In) {
            let behind = self.toks[self.pos + 2..].iter().take_while(|t| t.kind != T::Semi).count();
            if let Some(limit) = self.limit_of_range(&self.toks[self.pos + 2..self.pos + 2 + behind], "<") {
                return Err(c001("`in` stands only in a `for`".to_string(), self.toks[self.pos + 1].span, Some(right(&limit))));
            }
        }
        let condition = self.expr()?;
        for (word, symbol) in [("and", "&&"), ("or", "||")] {
            if self.at_word(word) {
                return Err(c001(format!("Vet has no `{word}`"), self.here(), Some(format!("write `{symbol}`"))));
            }
        }
        self.expect(&T::Semi)?;
        Ok(Some(LimitDecl { is_pub, name, base, condition, span: self.span_from(start) }))
    }

    /// The condition for `1..12` and `1..=12`. `below` is the operator for the first one: behind
    /// `in` the end is outside, as in a loop, but as a whole type it is mostly meant as a part of it.
    fn limit_of_range(&self, tokens: &[Token], mut below: &'static str) -> Option<String> {
        let dots = tokens.iter().position(|t| t.kind == T::DotDot)?;
        let (low, mut high) = (&tokens[..dots], &tokens[dots + 1..]);
        if let [Token { kind: T::Eq, .. }, rest @ ..] = high {
            (high, below) = (rest, "<=");
        }
        let is_number = |side: &[Token]| matches!(side, [Token { kind: T::Int(_) | T::Ident(_), .. }] | [Token { kind: T::Minus, .. }, Token { kind: T::Int(_), .. }]);
        (is_number(low) && is_number(high)).then(|| format!("self >= {} && self {below} {}", self.text_of(low), self.text_of(high)))
    }

    /// The text of the tokens with another name for a value.
    fn renamed(&self, tokens: &[Token], from: &str, to: &str) -> String {
        let (Some(first), Some(last)) = (tokens.first(), tokens.last()) else { return String::new() };
        let (mut out, mut at) = (String::new(), first.span.start);
        for t in tokens.iter().filter(|t| matches!(&t.kind, T::Ident(n) if n == from)) {
            out.push_str(self.text(Span { start: at, end: t.span.start }));
            out.push_str(to);
            at = t.span.end;
        }
        out + self.text(Span { start: at, end: last.span.end })
    }

    /// The report for `month: Int where self <= 12`, behind the type. `where` is there.
    /// `clause` is what a parameter and a result can have in the signature.
    fn limit_at_type(&self, name: &str, clause: Option<&str>) -> Box<Report> {
        let mut level = 0;
        let is_inside = |t: &&Token| {
            match t.kind {
                T::LParen => level += 1,
                T::RParen => level -= 1,
                _ => {}
            }
            level >= 0 && !(level == 0 && matches!(t.kind, T::Comma | T::RBrace | T::LBrace | T::Requires | T::Ensures | T::Example | T::Effects | T::Errors))
        };
        let count = self.toks[self.pos + 1..].iter().take_while(is_inside).count();
        let tokens = &self.toks[self.pos + 1..self.pos + 1 + count];
        let condition = self.renamed(tokens, name, "self");
        // `first_month` gives `FirstMonth`.
        let type_name: String = name.split('_').flat_map(|part| part.chars().take(1).flat_map(char::to_uppercase).chain(part.chars().skip(1))).collect();
        let what = if name == "result" { "-> " } else { &format!("{name}: ") };
        let mut fix = format!("declare `type {type_name} = Int where {condition};` and write `{what}{type_name}`");
        if let Some(clause) = clause {
            fix += &format!(", or write `{clause} {}` in the signature", self.renamed(tokens, "self", name));
        }
        c001("a limit belongs to a declared type".to_string(), self.here(), Some(fix))
    }

    fn item(&mut self) -> R<Item> {
        if let Some(u) = self.use_line()? {
            return Ok(Item::Use(u));
        }
        self.is_header = false;
        let start = self.start();
        if let Some(c) = self.const_decl()? {
            return Ok(Item::Const(c));
        }
        if let Some(l) = self.limit_decl()? {
            return Ok(Item::Limit(l));
        }
        let is_pub = self.at(&T::Pub);
        let kind = self.peek_at(usize::from(is_pub));
        if !matches!(kind, Some(T::Fn | T::Struct | T::Enum | T::Error)) {
            if let Some(wrong) = wrong_pub(&self.ast.text[..self.eof.end as usize], start as usize) {
                return Err(self.wrong(start, wrong));
            }
        }
        self.pos += usize::from(is_pub);
        match self.peek() {
            Some(T::Struct) => {
                self.pos += 1;
                let name = self.ident()?;
                let type_params = self.type_params(false)?;
                self.expect(&T::LBrace)?;
                let fields = self.delimited(&T::RBrace, |p| p.field_decl())?;
                if fields.is_empty() {
                    return Err(c001("a struct needs at least one field".to_string(), self.span_from(start), None));
                }
                Ok(Item::Struct(StructDecl { is_pub, name, type_params, fields, span: self.span_from(start) }))
            }
            Some(T::Enum) | Some(T::Error) => {
                let is_error = self.at(&T::Error);
                self.pos += 1;
                let name = self.ident()?;
                if is_error && self.at(&T::Lt) {
                    let types = self.text_of(self.up_to_block(0));
                    let fix = if types.is_empty() { None } else { Some(format!("remove `{types}`, and give each field a type such as `Int` or `Text`")) };
                    return Err(c001("an `error` has no type parameters".to_string(), self.here(), fix));
                }
                let type_params = self.type_params(false)?;
                self.expect(&T::LBrace)?;
                let variants = self.delimited(&T::RBrace, |p| p.variant_decl())?;
                if variants.is_empty() {
                    let what = if is_error { "error" } else { "enum" };
                    return Err(c001(format!("an {what} needs at least one variant"), self.span_from(start), None));
                }
                let decl = EnumDecl { is_pub, name, type_params, variants, span: self.span_from(start) };
                Ok(if is_error { Item::Error(decl) } else { Item::Enum(decl) })
            }
            Some(T::Fn) => self.fn_decl(is_pub, start).map(Item::Fn),
            _ if is_pub => Err(self.expected("`fn`, `struct`, `enum`, `error`, `type` or `const` after `pub`")),
            _ => {
                if self.at_word("const") && self.is_name(1) {
                    self.pos += 2;
                    return Err(self.expected("`=`"));
                }
                let mut r = self.expected("`fn`, `struct`, `enum`, `error`, `type` or `const`");
                if self.at_word("impl") {
                    r.fix = Some("Vet has no `impl`: write each function at the top level, with the value as a parameter".to_string());
                }
                if ["func", "function", "def"].iter().any(|word| self.at_word(word)) && self.is_name(1) {
                    r.fix = Some("write `fn`".to_string());
                }
                // `template<typename T>` of C++ and its brackets, which hold no `{`.
                if self.at_word("template") && self.peek_at(1) == Some(&T::Lt) {
                    let end = self.toks[self.pos..].iter().position(|t| matches!(t.kind, T::Gt | T::LBrace));
                    if let Some(end) = end.filter(|end| self.peek_at(*end) == Some(&T::Gt)) {
                        let all = self.text_of(&self.toks[self.pos..=self.pos + end]);
                        r.fix = Some(format!("remove `{all}`, and write the type parameters after the name, as in `fn name<T>(..)`"));
                    }
                }
                Err(r)
            }
        }
    }

    /// `<A, B>` after the name of a struct, an enum or a function, or nothing. Only a
    /// function can have a `where`.
    fn type_params(&mut self, is_fn: bool) -> R<Vec<Ident>> {
        let start = self.pos;
        let mut out = Vec::new();
        // `[T]`, and `[K comparable, V any]` of Go.
        if self.at(&T::LBracket) {
            if let Some(fix) = self.only_names(start, is_fn) {
                return Err(c001("type parameters stand between `<` and `>`".to_string(), self.here(), Some(fix)));
            }
        }
        if self.eat(&T::Lt) {
            if self.at(&T::Gt) {
                self.pos += 1;
                let at = self.span_from(self.toks[start].span.start);
                return Err(c001("`<>` needs at least one type parameter".to_string(), at, Some("remove `<>`".to_string())));
            }
            loop {
                out.push(self.ident()?);
                // `<T: Ord>`, `<T = Int>`, `<T extends Foo>` and `<typename T>`.
                if matches!(self.peek(), Some(T::Colon | T::Eq | T::Ident(_))) {
                    return Err(c001("a type parameter is only a name".to_string(), self.here(), self.only_names(start, is_fn)));
                }
                let comma = self.here();
                if !self.eat(&T::Comma) {
                    break;
                }
                if self.at(&T::Gt) {
                    return Err(c001("no `,` stands before the `>` of type parameters".to_string(), comma, self.only_names(start, is_fn)));
                }
            }
            self.expect(&T::Gt)?;
        }
        if self.at_word("where") {
            if is_fn {
                return Err(self.where_is_early());
            }
            let conditions = one_line(self.text_of(self.up_to_block(0)));
            let fix = if conditions.is_empty() { None } else { Some(format!("remove `{conditions}`")) };
            return Err(c001("only a function has `where`".to_string(), self.here(), fix));
        }
        Ok(out)
    }

    fn where_is_early(&self) -> Box<Report> {
        let fix = "write `where` after the `)` and the result type, before the other clauses";
        c001("`where` stands after the result type".to_string(), self.here(), Some(fix.to_string()))
    }

    /// How to write the type parameters whose first bracket is the token `open`, without
    /// what stands behind a name. For a function, also the `where` with the same meaning.
    fn only_names(&self, open: usize, is_fn: bool) -> Option<String> {
        let names = self.names_of_params(open)?;
        let mut fix = format!("write `<{}>`", names.join(", "));
        let inside = &self.toks[open + 1..];
        let close = if self.toks[open].kind == T::Lt { T::Gt } else { T::RBracket };
        let end = find_in_types(inside, &close).unwrap_or(0);
        let inside = &inside[..end];
        let mut bounds = vec![];
        for (name, part) in names.iter().zip(split_at_commas(inside)) {
            // `T: Ord`, `T extends Ord` and `T Ord`.
            let ability = match part {
                [_, colon, rest @ ..] if colon.kind == T::Colon || matches!(&colon.kind, T::Ident(n) if n == "extends") => ability_in(rest),
                [_, rest @ ..] => ability_in(rest),
                [] => None,
            };
            bounds.push((name.to_string(), ability.unwrap_or(Ability::Nothing)));
        }
        if !is_fn {
            return Some(fix);
        }
        // A function has one `where`, so the one that follows gets these abilities too.
        let old = self.next_where(open + 1 + end).map(|start| self.where_at(start));
        let line = where_line(&[bounds, old.iter().flat_map(|(_, bounds)| bounds.clone()).flatten().collect()].concat());
        match old {
            None if line.is_empty() => {}
            None => fix.push_str(&format!(", and add `{line}` to the signature, before its other clauses")),
            // This one has its own report later, or it is right.
            Some((_, None)) => {}
            Some((old, _)) if old == line => {}
            Some((old, _)) if line.is_empty() => fix.push_str(&format!(", and remove `{old}`")),
            Some((old, _)) => fix.push_str(&format!(", and write `{line}` instead of `{old}`")),
        }
        Some(fix)
    }

    /// The `where` of the signature that goes on at the token `from`. In a contract,
    /// `where` can be a variable, but then no name follows it.
    fn next_where(&self, from: usize) -> Option<usize> {
        let rest = &self.toks[from..];
        let is_where = |t: &[Token]| matches!(t, [Token { kind: T::Ident(word), .. }, Token { kind: T::Ident(_), .. }, ..] if word == "where");
        let found = find_outside(rest, |t| matches!(t[0].kind, T::LBrace | T::Fn) || is_where(t));
        if found.is_none() {
            self.looked_past_end.set(true);
        }
        found.filter(|n| is_where(&rest[*n..])).map(|n| from + n)
    }

    /// `T: Equal, K: Order`, behind the `where` that is the token `start`.
    fn bounds(&mut self, start: usize) -> R<Vec<(Ident, Ident)>> {
        let form = |mut r: Box<Report>| {
            r.fix = Some("write the name of a type parameter, `:` and its ability, as in `where T: Order`".to_string());
            r
        };
        let mut out = vec![];
        loop {
            let name = self.ident().map_err(form)?;
            self.expect(&T::Colon).map_err(form)?;
            let ability = self.ident().map_err(form)?;
            match self.peek() {
                Some(T::Comma) => {}
                Some(t) if ends_where(t) => {}
                Some(T::Ident(_)) | None => return Err(self.expected("`,`, a clause or `{`")),
                Some(T::Arrow) => return Err(self.where_is_early()),
                Some(t @ (T::Semi | T::AndAnd)) => {
                    let word = if *t == T::Semi { ";" } else { "&&" };
                    let fix = match (self.peek_at(1), self.peek_at(2)) {
                        (Some(T::Ident(_)), Some(T::Colon)) => format!("separate the names with `,`: write `,` instead of `{word}`"),
                        (Some(next), _) if word == ";" && ends_where(next) => "remove `;`".to_string(),
                        _ => self.meant_where(start),
                    };
                    return Err(c001(format!("no `{word}` stands in a `where`"), self.here(), Some(fix)));
                }
                Some(T::Plus) => return Err(c001("a type parameter has one ability".to_string(), self.here(), Some(self.meant_where(start)))),
                _ => return Err(c001("an ability is only a name".to_string(), self.here(), Some(self.meant_where(start)))),
            }
            out.push((name, ability));
            let comma = self.here();
            if !self.eat(&T::Comma) {
                return Ok(out);
            }
            if self.peek().is_some_and(ends_where) {
                return Err(c001("no `,` stands at the end of `where`".to_string(), comma, Some(self.meant_where(start))));
            }
        }
    }

    /// The fix for the wrong `where` that is the token `start`: the whole line as Vet writes
    /// it.
    fn meant_where(&self, start: usize) -> String {
        let (old, bounds) = self.where_at(start);
        right_where(&old, bounds.as_deref())
    }

    /// The text of the `where` that is the token `start`, and what it means. `None` for
    /// bounds that nobody knows.
    fn where_at(&self, start: usize) -> (String, Option<Vec<(String, Ability)>>) {
        let inside = &self.toks[start + 1..];
        let end = inside.iter().position(|t| ends_where(&t.kind));
        if end.is_none() {
            self.looked_past_end.set(true);
        }
        let all = &self.toks[start..=start + end.unwrap_or(inside.len())];
        let mut parts = split_at_commas(&all[1..]);
        if parts.last().is_some_and(|part| part.is_empty()) {
            parts.pop();
        }
        let bounds = parts.into_iter().map(|part| match part {
            [name, colon, rest @ ..] if colon.kind == T::Colon => ability_in(rest).map(|ability| (self.text(name.span).to_string(), ability)),
            _ => None,
        });
        (one_line(self.text_of(all)), bounds.collect())
    }

    /// The names in `<T: Copy, U = Int>` or `[T any]`, whose first bracket is the token
    /// `open` of the file. `None` also for `<const N: usize>`: a number is no type.
    fn names_of_params(&self, open: usize) -> Option<Vec<&str>> {
        let mut names = vec![];
        let mut level = 0;
        for (n, t) in self.toks[open..].iter().enumerate() {
            match t.kind {
                T::LBrace | T::Semi => return None,
                T::Lt | T::LParen | T::LBracket => level += 1,
                T::Gt | T::RBracket if level == 1 => return Some(names).filter(|n| !n.is_empty()),
                T::Gt | T::RParen | T::RBracket => level -= 1,
                _ => {}
            }
            if level != 1 || !matches!(t.kind, T::Lt | T::LBracket | T::Comma) {
                continue;
            }
            match (&self.toks.get(open + n + 1)?.kind, self.toks.get(open + n + 2).map(|t| &t.kind)) {
                (T::Ident(word), Some(T::Ident(_))) if word == "const" => return None,
                (T::Ident(word), Some(T::Ident(name))) if word == "typename" || word == "class" => names.push(name.as_str()),
                (T::Ident(name), _) => names.push(name.as_str()),
                _ => {}
            }
        }
        None
    }

    fn field_decl(&mut self) -> R<FieldDecl> {
        let start = self.start();
        let name = self.ident()?;
        self.expect(&T::Colon)?;
        let ty = self.ty()?;
        if self.at_word("where") {
            return Err(self.limit_at_type(&name.name, None));
        }
        Ok(FieldDecl { name, ty, span: self.span_from(start) })
    }

    fn variant_decl(&mut self) -> R<VariantDecl> {
        let start = self.start();
        let name = self.ident()?;
        let mut fields = Vec::new();
        if self.eat(&T::LBrace) {
            fields = self.delimited(&T::RBrace, |p| p.field_decl())?;
            if fields.is_empty() {
                return Err(c001(
                    "a variant with braces needs at least one field".to_string(),
                    self.span_from(start),
                    Some(format!("write `{}` without braces", name.name)),
                ));
            }
        }
        Ok(VariantDecl { name, fields, span: self.span_from(start) })
    }

    /// At the `fn`. `start` is the place of its `pub`, if it has one.
    fn fn_decl(&mut self, is_pub: bool, start: u32) -> R<FnDecl> {
        self.expect(&T::Fn)?;
        let name = self.ident()?;
        let type_params = self.type_params(true)?;
        let header = self.params_and_result();
        // `main` has only one form, so the report shows it and not a step on the way to it.
        let (params, ret) = header.map_err(|mut r| {
            if name.name == "main" {
                r.fix = Some("write `fn main(read args: List<Text>, read input: Text) -> Int` without the parts that you do not need".to_string());
            }
            r
        })?;
        let clauses = self.clauses()?;
        let is_empty = type_params.is_empty() && self.has_body.is_some_and(|has_body| !has_body(&name.name));
        let body = if is_empty { self.skipped_block()? } else { self.block()? };
        Ok(FnDecl { is_pub, name, type_params, params, ret, clauses, body, span: self.span_from(start) })
    }

    /// Goes to the end of a block that was right before.
    fn skipped_block(&mut self) -> R<Block> {
        let start = self.start();
        let mut level = 0;
        loop {
            match self.peek() {
                Some(T::LBrace) => level += 1,
                Some(T::RBrace) => level -= 1,
                Some(_) => {}
                None => return Err(self.expected("`}`")),
            }
            self.pos += 1;
            if level == 0 {
                return Ok(Block { stmts: vec![], span: self.span_from(start) });
            }
        }
    }

    fn params_and_result(&mut self) -> R<(Vec<Param>, Option<TypeId>)> {
        self.expect(&T::LParen)?;
        let params = self.delimited(&T::RParen, |p| p.param())?;
        let ret = if self.eat(&T::Arrow) { Some(self.ty()?) } else { None };
        // `where` stands here for type parameters too.
        if self.at_word("where") && matches!(self.peek_at(1), Some(T::Ident(n)) if n == "self" || n == "result") {
            return Err(self.limit_at_type("result", Some("ensures")));
        }
        Ok((params, ret))
    }

    fn param(&mut self) -> R<Param> {
        let start = self.start();
        // `read: Int` is a parameter with the name `read`.
        let mode = if !self.is_name(1) {
            Mode::None
        } else if self.at_word("read") {
            Mode::Read
        } else if self.at_word("edit") {
            Mode::Edit
        } else if self.at_word("take") {
            Mode::Take
        } else {
            Mode::None
        };
        if mode != Mode::None {
            self.pos += 1;
        }
        let name = self.ident()?;
        self.expect(&T::Colon)?;
        self.run_at = (mode == Mode::Edit).then_some(self.pos);
        let ty = self.ty()?;
        if self.at_word("where") {
            return Err(self.limit_at_type(&name.name, Some("requires")));
        }
        Ok(Param { mode, name, ty, span: self.span_from(start) })
    }

    fn clauses(&mut self) -> R<Vec<Clause>> {
        const ORDER: &str = "where, effects, errors, requires, ensures, example";
        let mut out = Vec::new();
        let mut last: Option<(u8, &str)> = None;
        loop {
            let first = self.pos;
            let cstart = self.start();
            let kw_span = self.here();
            let debug = self.eat(&T::Debug);
            let (rank, name) = match self.peek() {
                Some(T::Ident(word)) if !debug && word == "where" => (0u8, "where"),
                Some(T::Effects) => (1, "effects"),
                Some(T::Errors) => (2, "errors"),
                Some(T::Requires) => (3, "requires"),
                Some(T::Ensures) => (4, "ensures"),
                Some(T::Example) => (5, "example"),
                _ if debug => return Err(self.expected("`requires` or `ensures` after `debug`")),
                _ => break,
            };
            if debug && !(rank == 3 || rank == 4) {
                return Err(c001("only `requires` and `ensures` can be marked `debug`".to_string(), kw_span, None));
            }
            if let Some((l, lname)) = last {
                if rank < l {
                    self.reports.push(*report(
                        "C014",
                        format!("`{name}` must not come after `{lname}`"),
                        kw_span,
                        Some(format!("write the clauses in this order: {ORDER}")),
                    ));
                } else if rank == l && rank < 3 {
                    let merged = if rank == 0 { self.merged_where(&out, first) } else { None };
                    let fix = merged.unwrap_or_else(|| format!("list all names on one `{name}` line, separated by commas"));
                    self.reports.push(*report("C014", format!("`{name}` appears twice"), kw_span, Some(fix)));
                }
            }
            if last.is_none_or(|(l, _)| rank > l) {
                last = Some((rank, name));
            }
            self.pos += 1;
            let clause = match rank {
                0 => {
                    let bounds = self.bounds(first)?;
                    Clause::Where { bounds, span: self.span_from(cstart) }
                }
                1 | 2 => {
                    let place = if rank == 1 { NamePlace::Effects } else { NamePlace::Errors };
                    let mut names = vec![self.ident_at(place)?];
                    while self.eat(&T::Comma) {
                        names.push(self.ident_at(place)?);
                    }
                    let span = self.span_from(cstart);
                    if rank == 1 { Clause::Effects { names, span } } else { Clause::Errors { names, span } }
                }
                3 | 4 => {
                    let expr = self.header_expr()?;
                    let span = self.span_from(cstart);
                    if rank == 3 { Clause::Requires { debug, expr, span } } else { Clause::Ensures { debug, expr, span } }
                }
                _ => {
                    self.in_example = true;
                    let expr = self.header_expr()?;
                    self.in_example = false;
                    let fails = if self.eat(&T::Fails) { Some(self.failed_variant()?) } else { None };
                    let output = self.output(expr, fails.is_some())?;
                    Clause::Example { expr, fails, output, span: self.span_from(cstart) }
                }
            };
            out.push(clause);
        }
        Ok(out)
    }

    /// The variant behind `fails`. No statement starts with `name:`, so `{ at: 3 }` is no body.
    fn failed_variant(&mut self) -> R<VariantPath> {
        let path = self.variant_path()?;
        if self.at(&T::LBrace) && self.is_name(1) && self.peek_at(2) == Some(&T::Colon) {
            let start = self.start();
            let end = self.toks[self.pos..].iter().position(|t| t.kind == T::RBrace).map_or(self.pos, |n| self.pos + n);
            let at = Span { start, end: self.toks[end].span.end };
            return Err(c001("`fails` takes only the variant, without its fields".to_string(), at, Some(format!("write `fails {}`", vpath(&path)))));
        }
        Ok(path)
    }

    // ------------------------------------------------------------ output of an example

    /// The name of an output text here: `prints` or `prints_error`.
    fn output_word(&self) -> Option<&'static str> {
        [PRINTS, PRINTS_ERROR].into_iter().find(|word| self.at_word(word))
    }

    /// `prints "b\n" prints_error ""` behind the expression of an `example`. No expression goes
    /// on with a name, so both words stay free as names.
    fn output(&mut self, expr: ExprId, has_fails: bool) -> R<Option<Output>> {
        let start = self.start();
        let mut out = Output { prints: None, prints_error: None, span: self.here() };
        loop {
            self.no_other_word(expr)?;
            let Some(word) = self.output_word() else { break };
            let at = self.here();
            self.pos += 1;
            let text = self.output_text(word)?;
            let is_late = word == PRINTS && out.prints_error.is_some();
            let place = if word == PRINTS { &mut out.prints } else { &mut out.prints_error };
            if place.is_some() {
                return Err(c001(format!("`{word}` stands twice"), at, Some(TEXT_IN_QUOTES.to_string())));
            }
            *place = Some(text);
            out.span = self.span_from(start);
            if is_late {
                let fix = format!("write `{}`", output_texts(&out).join(" "));
                return Err(c001(format!("`{PRINTS}` stands before `{PRINTS_ERROR}`"), at, Some(fix)));
            }
        }
        let texts = output_texts(&out);
        if texts.is_empty() {
            return Ok(None);
        }
        let word = out.word();
        if has_fails || self.at(&T::Fails) {
            let fix = format!("for `main`, state the exit code with `==` and not with `fails`; for another function, remove `{word}`");
            return Err(c001(format!("`fails` and `{word}` cannot stand together, because `main` has no errors"), out.span, Some(fix)));
        }
        if let (true, Some(T::Int(code)), true) = (self.at(&T::EqEq), self.peek_at(1), matches!(self.ast.exprs[expr as usize].kind, ExprKind::Call { .. })) {
            let fix = format!("write `== {code} {}`", texts.join(" "));
            return Err(c001(format!("the exit code stands before `{word}`"), self.here(), Some(fix)));
        }
        if self.at(&T::Semi) {
            return Err(c001("no `;` stands after a clause".to_string(), self.here(), Some("remove `;`".to_string())));
        }
        Ok(Some(out))
    }

    /// The text after `prints`, which is behind the current place. One literal, so that nobody
    /// can calculate the expected text with the code that it tests.
    fn output_text(&mut self, word: &str) -> R<String> {
        let at = self.here();
        let words = || Some(TEXT_IN_QUOTES.to_string());
        let direct = |text: &str| Some(format!("write `{word} {}`", text_lit(text)));
        if !matches!(self.peek(), Some(T::Text(_))) {
            return Err(match self.text_near(0) {
                Some((text, is_whole)) => {
                    let fix = if is_whole { direct(text) } else { words() };
                    c001(format!("the text stands directly after `{word}`"), at, fix)
                }
                None => c001(format!("`{word}` needs a text literal, found {}", self.found()), at, words()),
            });
        }
        let mut text = String::new();
        let mut count = 0;
        // `"a" + "b"` has one meaning. `"a" "b"` can also mean two lines.
        while let Some(T::Text(part)) = self.peek() {
            text.push_str(part);
            count += 1;
            self.pos += 1;
            if self.at(&T::Plus) && matches!(self.peek_at(1), Some(T::Text(_))) {
                self.pos += 1;
            } else {
                break;
            }
        }
        let is_open = matches!(self.peek(), Some(T::Plus | T::Text(_)));
        if count > 1 || is_open {
            let fix = if is_open { words() } else { direct(&text) };
            return Err(c001(format!("`{word}` takes one text literal"), at, fix));
        }
        Ok(text)
    }

    /// The text of `"b"`, `("b")`, `: "b"` or `= "b"` at place `n`, and whether no more
    /// belongs to it.
    fn text_near(&self, n: usize) -> Option<(&str, bool)> {
        match (self.peek_at(n), self.peek_at(n + 1)) {
            (Some(T::Text(text)), _) => Some((text, true)),
            (Some(T::LParen), Some(T::Text(text))) => Some((text, self.peek_at(n + 2) == Some(&T::RParen))),
            (Some(T::Colon | T::Eq), Some(T::Text(text))) => Some((text, true)),
            _ => None,
        }
    }

    /// Refuses other words for `prints`, such as `outputs "b\n"`, and a word or an operator that
    /// joins it to the part before, such as `&& prints "b\n"`.
    fn no_other_word(&self, expr: ExprId) -> R<()> {
        let at = self.here();
        let joiner = match self.peek() {
            Some(T::Comma) => "comma",
            Some(T::AndAnd) => "`&&`",
            Some(T::Ident(word)) if word == "and" => "`and`",
            _ => "",
        };
        if let (false, Some(T::Ident(word))) = (joiner.is_empty(), self.peek_at(1)) {
            if [PRINTS, PRINTS_ERROR].contains(&word.as_str()) {
                let fix = if joiner == "comma" { "remove the comma".to_string() } else { format!("remove {joiner}") };
                return Err(c001(format!("no {joiner} stands before `{word}`"), at, Some(fix)));
            }
        }
        if let (Some(T::Ident(word)), Some((text, is_whole)), None) = (self.peek(), self.text_near(1), self.output_word()) {
            let right = match word.as_str() {
                "print" | "printed" | "output" | "outputs" | "stdout" | "write" | "writes" => Some(PRINTS),
                "print_error" | "print_errors" | "prints_errors" | "stderr" => Some(PRINTS_ERROR),
                _ => None,
            };
            let fix = match right {
                Some(right) if is_whole => format!("write `{right} {}`", text_lit(text)),
                _ => format!("only `{PRINTS}` and `{PRINTS_ERROR}` can stand here, each with a text"),
            };
            return Err(c001(format!("`{word}` is no word of an `example`"), at, Some(fix)));
        }
        if let (ExprKind::Binary { rhs, .. }, Some(T::Text(_))) = (&self.ast.exprs[expr as usize].kind, self.peek()) {
            let rhs = &self.ast.exprs[*rhs as usize];
            if let ExprKind::Name(word) = &rhs.kind {
                if [PRINTS, PRINTS_ERROR].contains(&word.as_str()) {
                    let fix = format!("remove the operator before `{word}`");
                    return Err(c001(format!("`{word}` is no part of the condition"), rhs.span, Some(fix)));
                }
            }
        }
        Ok(())
    }

    /// The fix for a second `where`, which is the token `start`: one line for both.
    fn merged_where(&self, clauses: &[Clause], start: usize) -> Option<String> {
        let [Clause::Where { bounds, span }] = clauses else { return None };
        let (later, more) = self.where_at(start);
        let mut all = vec![];
        for (name, word) in bounds {
            all.push((name.name.clone(), ability(&word.name)?));
        }
        all.extend(more?);
        let (old, line) = (one_line(self.text(*span)), where_line(&all));
        match line.is_empty() {
            true => None,
            false if line == old => Some(format!("remove the later `{later}`")),
            false => Some(format!("write `{line}` instead of `{old}`, and remove the later `{later}`")),
        }
    }

    fn variant_path(&mut self) -> R<VariantPath> {
        let start = self.start();
        // `Either<Int, Bool>.Left`, also with the `::` of Rust in front of the types.
        let types = if self.peek_at(1) == Some(&T::Lt) { 1 } else { 3 };
        let end = if types == 1 || self.is_double(1, &T::Colon) && self.peek_at(3) == Some(&T::Lt) { self.type_args_end(types, 1) } else { None };
        if let (Some(T::Ident(ty)), Some(end)) = (self.peek(), end) {
            let behind = end + if self.is_double(end, &T::Colon) { 2 } else { 1 };
            if let (Some(T::Dot | T::Colon), Some(T::Ident(variant))) = (self.peek_at(end), self.peek_at(behind)) {
                let at = Span { start: self.toks[self.pos + types].span.start, end: self.toks[self.pos + end - 1].span.end };
                let fix = format!("write `{ty}.{variant}`");
                return Err(c001("no types stand here: they follow from the value".to_string(), at, Some(fix)));
            }
        }
        let ty = self.ident_at(NamePlace::Value)?;
        self.expect(&T::Dot)?;
        let variant = self.ident()?;
        Ok(VariantPath { ty, variant, span: self.span_from(start) })
    }

    // ------------------------------------------------------------ types

    fn ty(&mut self) -> R<TypeId> {
        self.nested(|p| {
            let start = p.start();
            let kind = match p.peek().cloned() {
                Some(T::Ident(n)) => {
                    p.pos += 1;
                    p.no_double_colon(NamePlace::Type)?;
                    let args = if p.at(&T::Lt) { p.type_args()? } else { Vec::new() };
                    TypeKind::Named { name: n, args }
                }
                Some(T::LBracket) => {
                    let can_be_run = p.run_at == Some(p.pos);
                    p.pos += 1;
                    let elem_start = p.start();
                    let elem = p.ty()?;
                    let elem_text = p.text(p.span_from(elem_start)).to_string();
                    if p.eat(&T::RBracket) {
                        if !can_be_run {
                            let message = format!("`[{elem_text}]` has no length, so only an `edit` parameter can have this type");
                            return Err(c001(message, p.span_from(start), Some(format!("write `List<{elem_text}>`"))));
                        }
                        TypeKind::Run(elem)
                    } else {
                        p.expect(&T::Semi)?;
                        if !p.at_const() && !matches!(p.peek(), None | Some(T::Int(_) | T::RBracket)) {
                            let any = if can_be_run { format!("[{elem_text}]") } else { format!("List<{elem_text}>") };
                            return Err(c001(ARRAY_LENGTH.to_string(), p.here(), Some(format!("write `{any}` for any length"))));
                        }
                        let len = p.array_len()?;
                        p.expect(&T::RBracket)?;
                        TypeKind::Array { elem, len }
                    }
                }
                _ => {
                    p.no_double_colon(NamePlace::Type)?;
                    let mut r = p.expected("a type");
                    if p.at(&T::List) {
                        r.fix = Some("write the type as `List<..>`".to_string());
                    } else if p.at(&T::Map) {
                        r.fix = Some("write the type as `Map<Key, Value>`".to_string());
                    }
                    return Err(r);
                }
            };
            if p.at(&T::LBracket) {
                return Err(p.no_brackets_after_type(start));
            }
            if p.at(&T::Question) {
                let fix = format!("write `Option<{}>`", p.text(p.span_from(start)));
                return Err(c001("Vet has no `?` after a type".to_string(), p.here(), Some(fix)));
            }
            p.ast.types.push(Type { kind, span: p.span_from(start) });
            Ok(p.ast.types.len() as u32 - 1)
        })
    }

    /// The report for `Pair[Int]`, `Int[]`, `Int[3]` and `Int[N]`, at the `[` behind a type
    /// that begins at `start`.
    fn no_brackets_after_type(&self, start: u32) -> Box<Report> {
        let ty = self.text(self.span_from(start));
        // The program can have its own `struct Vector`.
        let is_own = self.toks.windows(2).any(|t| matches!(t[0].kind, T::Struct | T::Enum) && matches!(&t[1].kind, T::Ident(n) if n == ty));
        let generic = if matches!(ty, "List" | "Map") || self.is_generic(ty) { Some(ty) } else { foreign_generic(ty).filter(|_| !is_own) };
        // In `Int[N]` the `N` is a length and no type, and `Int<N>` would lead to one number.
        let array = format!("an array is `[{ty}; 3]`, and its length is a number");
        let (end, fix) = match (self.peek_at(1), self.peek_at(2), self.types_in_brackets(0), generic) {
            (Some(T::RBracket), ..) => (2, format!("write `List<{ty}>`")),
            (Some(T::Int(n)), Some(T::RBracket), ..) => (3, format!("write `[{ty}; {n}]`")),
            (.., Some((types, end)), Some(generic)) => (end, format!("write `{generic}<{types}>`")),
            (.., Some((_, end)), None) => (end, array),
            _ => return c001("no `[` can follow a type".to_string(), self.here(), generic.is_none().then_some(array)),
        };
        let at = Span { start, end: self.toks[self.pos + end - 1].span.end };
        c001(format!("Vet has no type of the form `{}`", self.text(at)), at, Some(fix))
    }

    /// The text of the types between the `[` at `n` and its `]`, and the place behind.
    fn types_in_brackets(&self, n: usize) -> Option<(&str, usize)> {
        if self.peek_at(n) != Some(&T::LBracket) {
            return None;
        }
        let mut end = n;
        loop {
            end = self.type_end(end + 1, 1)?;
            match self.peek_at(end)? {
                T::Comma => {}
                T::RBracket => return Some((self.text_of(&self.toks[self.pos + n + 1..self.pos + end]), end + 1)),
                _ => return None,
            }
        }
    }

    /// `<A, B>`, at least one type and no comma at the end.
    fn type_args(&mut self) -> R<Vec<TypeId>> {
        self.expect(&T::Lt)?;
        let mut args = vec![self.ty()?];
        while self.eat(&T::Comma) {
            args.push(self.ty()?);
        }
        self.expect(&T::Gt)?;
        Ok(args)
    }

    /// For a `<` after a name, at the token `n` in an expression: the place behind the
    /// matching `>`, if types stand between. The limit of levels also keeps the search
    /// short in a long list of comparisons.
    fn type_args_end(&self, mut n: usize, level: u32) -> Option<usize> {
        if level > MAX_DEPTH {
            return None;
        }
        loop {
            n = self.type_end(n + 1, level)?;
            match self.peek_at(n)? {
                T::Comma => {}
                T::Gt => return Some(n + 1),
                _ => return None,
            }
        }
    }

    /// The place behind the type at `n`.
    fn type_end(&self, n: usize, level: u32) -> Option<usize> {
        match self.peek_at(n)? {
            T::Ident(_) if self.peek_at(n + 1) == Some(&T::Lt) => self.type_args_end(n + 1, level + 1),
            T::Ident(_) => Some(n + 1),
            T::LBracket if level < MAX_DEPTH => {
                let end = self.type_end(n + 1, level + 1)?;
                let has_len = self.peek_at(end) == Some(&T::Semi) && matches!(self.peek_at(end + 1), Some(T::Int(_)));
                (has_len && self.peek_at(end + 2) == Some(&T::RBracket)).then_some(end + 3)
            }
            _ => None,
        }
    }

    /// Called with the place that `type_args_end` gave, when a `(` stands there.
    /// `f(a < B, C > (d))` has the same tokens as a call with types and is valid, so a
    /// comma needs a name that can only be a type.
    fn is_call_with_types(&self, end: usize) -> bool {
        let inside = &self.toks[self.pos..self.pos + end];
        let has_comma = inside.iter().any(|t| t.kind == T::Comma);
        let names = || inside.iter().filter_map(|t| if let T::Ident(n) = &t.kind { Some(n) } else { None });
        names().all(|n| is_upper(n)) && (!has_comma || names().any(|n| is_built_in_type(n)))
    }

    /// Called with the elements of a list. `a < Int, B > c` can never be right, and its
    /// text can look like a call with types after the formatter removed parentheses:
    /// `(a < Int), (B > (c + 1) * 2)`. So this looks at the tree, which has none.
    fn no_types_as_values(&self, items: &[ExprId]) -> R<()> {
        let kind = |e: ExprId| &self.ast.exprs[e as usize].kind;
        // The built-in type names since the last `<`.
        let mut found: Option<Vec<ExprId>> = None;
        for item in items {
            let mut first = *item;
            while let ExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, .. } = kind(first) {
                first = *lhs;
            }
            if let (Some(names), ExprKind::Binary { op: BinOp::Gt, lhs, .. }) = (&mut found, kind(first)) {
                if self.is_like_type(*lhs, names) {
                    if let Some(name) = names.first() {
                        let span = self.ast.exprs[*name as usize].span;
                        return Err(c001(format!("`{}` is a type, not a value", self.text(span)), span, Some("compare with a value".to_string())));
                    }
                }
            }
            found = found.and_then(|mut names| self.is_like_type(*item, &mut names).then_some(names));
            let mut last = *item;
            while let ExprKind::Binary { op: BinOp::And | BinOp::Or, rhs: next, .. } | ExprKind::Edit(next) = kind(last) {
                last = *next;
            }
            if let ExprKind::Binary { op: BinOp::Lt, rhs, .. } = kind(last) {
                let mut names = Vec::new();
                found = self.is_like_type(*rhs, &mut names).then_some(names);
            }
        }
        Ok(())
    }

    /// Whether the text of `e` can also be a type: `Kind` or `[Kind; 2]`. Adds a
    /// built-in name to `found`.
    fn is_like_type(&self, mut e: ExprId, found: &mut Vec<ExprId>) -> bool {
        while let ExprKind::Repeat { elem, .. } = &self.ast.exprs[e as usize].kind {
            e = *elem;
        }
        let ExprKind::Name(name) = &self.ast.exprs[e as usize].kind else { return false };
        if is_built_in_type(name) {
            found.push(e);
        }
        is_upper(name)
    }

    // ------------------------------------------------------------ statements

    fn block(&mut self) -> R<Block> {
        let start = self.start();
        self.expect(&T::LBrace)?;
        let saved = std::mem::replace(&mut self.no_struct, false);
        let mut stmts = Vec::new();
        loop {
            if self.eat(&T::RBrace) {
                break;
            }
            if self.peek().is_none() {
                return Err(self.expected("`}`"));
            }
            stmts.push(self.stmt()?);
        }
        self.no_struct = saved;
        Ok(Block { stmts, span: self.span_from(start) })
    }

    /// An expression in a header, where `{` starts a block.
    fn header_expr(&mut self) -> R<ExprId> {
        let saved = std::mem::replace(&mut self.no_struct, true);
        let e = self.expr()?;
        self.no_struct = saved;
        Ok(e)
    }

    fn stmt(&mut self) -> R<StmtId> {
        self.nested(|p| p.stmt_inner())
    }

    fn stmt_inner(&mut self) -> R<StmtId> {
        let start = self.start();
        match self.peek().cloned() {
            Some(T::Let) | Some(T::Var) => {
                let is_var = self.at(&T::Var);
                // `let none = 1;` is a name.
                if self.option_pattern(1).is_some_and(|f| f.is_some && f.end > 2) {
                    return Err(self.let_with_pattern(start, "let")?);
                }
                self.pos += 1;
                let name = self.ident()?;
                // Not with `peek_at`: the report below is right without the tokens behind the `:`.
                if let Some([Token { kind: T::Colon, span: at }, Token { kind: T::Ident(ty), .. }, Token { kind: T::Eq, .. }]) = self.toks.get(self.pos..self.pos + 3) {
                    let (at, ty) = (*at, ty.clone());
                    if self.is_limit(&ty) {
                        self.pos += 3;
                        let init = self.expr()?;
                        let word = if is_var { "var" } else { "let" };
                        let fix = format!("write `{word} {} = {ty}({});`", name.name, self.expr_text(init));
                        return Err(c001("a local has no type annotation, its type is inferred".to_string(), at, Some(fix)));
                    }
                }
                if self.at(&T::Colon) {
                    return Err(c001(
                        "a local has no type annotation, its type is inferred".to_string(),
                        self.here(),
                        Some("remove `: Type`".to_string()),
                    ));
                }
                self.expect(&T::Eq)?;
                let init = self.expr()?;
                self.expect(&T::Semi)?;
                Ok(self.push_stmt(StmtKind::Let { is_var, name, init }, start))
            }
            Some(T::If) => self.if_stmt(),
            Some(T::While) => {
                self.pos += 1;
                if self.at(&T::Let) {
                    return Err(self.let_with_pattern(start, "while")?);
                }
                let cond = self.header_expr()?;
                let body = self.block()?;
                Ok(self.push_stmt(StmtKind::While { cond, body }, start))
            }
            Some(T::For) => {
                self.pos += 1;
                if let Some(other) = self.loop_of_two().or_else(|| self.other_loop()) {
                    return Err(other);
                }
                let var = self.ident()?;
                self.expect(&T::In)?;
                let from = self.header_expr()?;
                if self.at(&T::LBrace) {
                    if let Expr { kind: ExprKind::Int(n), span } = &self.ast.exprs[from as usize] {
                        return Err(c001("`for` needs a range or a list, not a number".to_string(), *span, Some(format!("write `0..{n}`"))));
                    }
                    let body = self.block()?;
                    return Ok(self.push_stmt(StmtKind::ForEach { var, items: from, body }, start));
                }
                if !self.eat(&T::DotDot) {
                    return Err(self.expected("`..` or `{`"));
                }
                self.no_end_inside(Some(from))?;
                let to = self.header_expr()?;
                let body = self.block()?;
                Ok(self.push_stmt(StmtKind::For { var, start: from, end: to, body }, start))
            }
            Some(T::Match) => {
                self.pos += 1;
                let scrutinee = self.header_expr()?;
                self.expect(&T::LBrace)?;
                let mut arms = Vec::new();
                while !self.eat(&T::RBrace) {
                    let astart = self.start();
                    let pat = self.pattern()?;
                    self.expect(&T::FatArrow)?;
                    if !self.at(&T::LBrace) {
                        return Err(self.expected("a block `{ .. }` after `=>` in a `match` statement"));
                    }
                    let body = self.block()?;
                    self.eat(&T::Comma);
                    arms.push(StmtArm { pat, body, span: self.span_from(astart) });
                }
                Ok(self.push_stmt(StmtKind::Match { scrutinee, arms }, start))
            }
            Some(T::Return) => {
                self.pos += 1;
                let value = if self.at(&T::Semi) { None } else { Some(self.expr()?) };
                self.expect(&T::Semi)?;
                Ok(self.push_stmt(StmtKind::Return(value), start))
            }
            Some(T::Fail) => {
                self.pos += 1;
                let e = self.expr()?;
                self.expect(&T::Semi)?;
                Ok(self.push_stmt(StmtKind::Fail(e), start))
            }
            Some(T::Break) | Some(T::Continue) => {
                let kind = if self.at(&T::Break) { StmtKind::Break } else { StmtKind::Continue };
                self.pos += 1;
                self.expect(&T::Semi)?;
                Ok(self.push_stmt(kind, start))
            }
            Some(T::Ident(word)) if word == "const" && self.is_name(1) => {
                let names = 1 + usize::from(self.is_name(2));
                let Some(T::Ident(name)) = self.peek_at(names) else { return Err(self.expected("a statement")) };
                let fix = match names {
                    1 => "write `let`, or move the constant to the top level".to_string(),
                    _ => format!("write `let {name} = ..`, or move the constant to the top level"),
                };
                Err(c001("a `const` stands only at the top level".to_string(), self.here(), Some(fix)))
            }
            _ => {
                self.no_foreign_fail()?;
                self.no_foreign_entry()?;
                let first = self.pos;
                if self.at(&T::LParen) || self.at(&T::LBracket) {
                    if let Some(r) = self.two_assignments(first) {
                        return Err(r);
                    }
                }
                let e = self.expr()?;
                let espan = self.ast.exprs[e as usize].span;
                if self.at(&T::Comma) {
                    if let Some(r) = self.two_assignments(first) {
                        return Err(r);
                    }
                }
                if self.eat(&T::Eq) {
                    if !self.is_place(e) {
                        let is_part = matches!(self.ast.exprs[e as usize].kind, ExprKind::Part { .. });
                        let fix = if is_part { "change its elements one by one, or build a new value and assign it to the whole variable" } else { "assign to a name, a field or an element" };
                        return Err(c001("cannot assign to this expression".to_string(), espan, Some(fix.to_string())));
                    }
                    let value = self.expr()?;
                    self.expect(&T::Semi)?;
                    Ok(self.push_stmt(StmtKind::Assign { target: e, value }, start))
                } else {
                    if !self.is_call_like(e) {
                        return Err(c001(
                            "this is not a statement: only calls can stand alone".to_string(),
                            espan,
                            Some("use `let`, assign it, or call a function".to_string()),
                        ));
                    }
                    self.expect(&T::Semi)?;
                    Ok(self.push_stmt(StmtKind::Expr(e), start))
                }
            }
        }
    }

    /// The report for `xs[i], xs[j] = xs[j], xs[i];`, `(a, b) = (b, a);` and `[a, b] = [b, a];`
    /// of other languages, for the statement that starts at the token `first`. `None` for everything else.
    fn two_assignments(&self, first: usize) -> Option<Box<Report>> {
        let all = &self.toks[first..];
        let end = find_outside(all, |t| t[0].kind == T::Semi)?;
        let equal = find_outside(&all[..end], |t| t[0].kind == T::Eq)?;
        let pair = |mut side: &'a [Token]| {
            if let [Token { kind: T::LParen | T::LBracket, .. }, inside @ .., Token { kind: T::RParen | T::RBracket, .. }] = side {
                if find_outside(inside, |t| matches!(t[0].kind, T::RParen | T::RBracket)).is_none() {
                    side = inside;
                }
            }
            let comma = find_outside(side, |t| t[0].kind == T::Comma)?;
            Some((&side[..comma], &side[comma + 1..]))
        };
        let (a, b) = pair(&all[..equal])?;
        let (c, d) = pair(&all[equal + 1..end]).unwrap_or_default();
        // `xs[i]` as `xs` and `i`.
        let element = |tokens: &'a [Token]| {
            let mut open = 0;
            let bracket = tokens.iter().rposition(|t| {
                open += i32::from(t.kind == T::RBracket) - i32::from(t.kind == T::LBracket);
                open == 0
            })?;
            let is_element = tokens.last().is_some_and(|t| t.kind == T::RBracket) && bracket > 0;
            is_element.then(|| (self.text_of(&tokens[..bracket]), self.text_of(&tokens[bracket + 1..tokens.len() - 1])))
        };
        let fix = match (element(a), element(b)) {
            (Some((xs, i)), Some((ys, j))) if xs == ys && self.text_of(a) == self.text_of(d) && self.text_of(b) == self.text_of(c) => format!("write `swap(edit {xs}, {i}, {j})`"),
            _ => "write one assignment for each, and store a value that is needed later in a `let` first".to_string(),
        };
        Some(c001("an assignment has one target".to_string(), self.span_from(all[0].span.start), Some(fix)))
    }

    /// A call, or a call followed by `?` or `catch`.
    fn is_call_like(&self, mut e: ExprId) -> bool {
        loop {
            match &self.ast.exprs[e as usize].kind {
                ExprKind::Call { .. } => return true,
                ExprKind::Try(inner) => e = *inner,
                ExprKind::Catch { call, .. } => e = *call,
                _ => return false,
            }
        }
    }

    fn if_stmt(&mut self) -> R<StmtId> {
        let start = self.start();
        self.expect(&T::If)?;
        if self.at(&T::Let) {
            return Err(self.let_with_pattern(start, "if")?);
        }
        let cond = self.header_expr()?;
        let then = self.block()?;
        let otherwise = if self.eat(&T::Else) {
            if self.at(&T::If) {
                Some(Else::If(self.nested(|p| p.if_stmt())?))
            } else {
                Some(Else::Block(self.block()?))
            }
        } else {
            None
        };
        Ok(self.push_stmt(StmtKind::If { cond, then, otherwise }, start))
    }

    // ------------------------------------------------------------ patterns

    /// What stands before the `=>` of a case: a pattern, or several with `|` between them.
    fn pattern(&mut self) -> R<Pattern> {
        let start = self.start();
        self.no_foreign_case()?;
        let mut sides = vec![self.one_pattern()?];
        while self.eat(&T::Bar) {
            sides.push(self.one_pattern()?);
        }
        if self.is_foreign_bar() {
            return Err(self.foreign_bar(start, sides));
        }
        let span = self.span_from(start);
        if sides.len() == 1 {
            return Ok(sides.remove(0));
        }
        let all = self.without_names(&sides);
        if all == "_" {
            return Err(c001("`_` covers the other patterns of this case".to_string(), span, Some("write `_`".to_string())));
        }
        if sides.iter().any(has_names) {
            let fix = if self.case_uses_names_of(&sides) { "write one case for each pattern".to_string() } else { format!("write `{all}`") };
            return Err(c001("a case with `|` gives no names".to_string(), span, Some(fix)));
        }
        Ok(Pattern { kind: PatternKind::Or(sides), span })
    }

    /// Whether the case behind these patterns has one of their names. By its tokens, because
    /// the parser stops here.
    fn case_uses_names_of(&self, sides: &[Pattern]) -> bool {
        let mut names = vec![];
        for side in sides {
            if let PatternKind::Variant { fields, .. } = &side.kind {
                names.extend(fields.iter().map(|f| f.name.name.as_str()));
            }
        }
        let mut open = 0;
        for t in &self.toks[self.pos..] {
            match &t.kind {
                T::LBrace | T::LParen | T::LBracket => open += 1,
                T::RBrace | T::RParen | T::RBracket if open == 0 => return false,
                T::RBrace if open == 1 && self.peek_at(1) == Some(&T::LBrace) => return false,
                T::RBrace | T::RParen | T::RBracket => open -= 1,
                T::Comma | T::FatArrow if open == 0 && t.span.start > self.start() => return false,
                T::Ident(n) if names.contains(&n.as_str()) => return true,
                _ => {}
            }
        }
        false
    }

    /// The right text for these patterns in one case.
    fn without_names(&self, sides: &[Pattern]) -> String {
        if sides.iter().any(|p| matches!(p.kind, PatternKind::Wildcard)) {
            return "_".to_string();
        }
        let text = |p: &Pattern| if let PatternKind::Variant { path, .. } = &p.kind { vpath(path) } else { self.text(p.span).to_string() };
        sides.iter().map(text).collect::<Vec<_>>().join(" | ")
    }

    /// What stands between two patterns in other languages. Here nothing can follow a
    /// pattern but `=>`.
    fn is_foreign_bar(&self) -> bool {
        matches!(self.peek(), Some(T::Comma | T::OrOr)) || self.at_word("or")
    }

    /// The report for `A, B =>`. `sides` are the patterns before this place. It has code
    /// only if the case ends where it should and uses no names.
    fn foreign_bar(&mut self, start: u32, mut sides: Vec<Pattern>) -> Box<Report> {
        let at = self.here();
        let message = "the patterns of one case have a `|` between them".to_string();
        while self.is_foreign_bar() || self.at(&T::Bar) {
            self.pos += 1;
            let Ok(side) = self.one_pattern() else { return c001(message, at, Some("write `|` between the patterns".to_string())) };
            sides.push(side);
        }
        if sides.iter().any(has_names) {
            return c001(message, at, Some("write a case for each pattern".to_string()));
        }
        c001(message, self.span_from(start), Some(format!("write `{}`", self.without_names(&sides))))
    }

    /// The report for `case 1, 2:` and `default:`.
    fn no_foreign_case(&mut self) -> R<()> {
        let is_default = self.at_word("default") && matches!(self.peek_at(1), Some(T::Colon | T::Arrow | T::FatArrow));
        let is_case = self.at_word("case") && !matches!(self.peek_at(1), Some(T::Dot | T::Colon | T::FatArrow) | None);
        if !is_default && !is_case {
            return Ok(());
        }
        let (start, word) = (self.start(), self.here());
        self.pos += 1;
        let message = format!("Vet has no `{}` in a `match`", self.text(word));
        let mut sides = vec![];
        while is_case {
            let Ok(side) = self.one_pattern() else { break };
            sides.push(side);
            if !self.is_foreign_bar() && !self.at(&T::Bar) {
                break;
            }
            self.pos += 1;
        }
        let is_whole = is_default || (!sides.is_empty() && !(sides.len() > 1 && sides.iter().any(has_names)));
        if !is_whole || !matches!(self.peek(), Some(T::Colon | T::Arrow | T::FatArrow)) {
            return Err(c001(message, word, Some("write a case as `pattern => ..`".to_string())));
        }
        self.pos += 1;
        let pattern = match &sides[..] {
            [] => "_".to_string(),
            [one] => self.text(one.span).to_string(),
            _ => self.without_names(&sides),
        };
        Err(c001(message, self.span_from(start), Some(format!("write `{pattern} =>`"))))
    }

    fn one_pattern(&mut self) -> R<Pattern> {
        let start = self.start();
        let kind = match self.peek().cloned() {
            Some(T::Underscore) => {
                self.pos += 1;
                PatternKind::Wildcard
            }
            Some(T::Int(n)) => {
                self.pos += 1;
                PatternKind::Int { negative: false, magnitude: n }
            }
            Some(T::Minus) => {
                self.pos += 1;
                PatternKind::Int { negative: true, magnitude: self.int_literal()? }
            }
            Some(T::True) | Some(T::False) => {
                let v = self.at(&T::True);
                self.pos += 1;
                PatternKind::Bool(v)
            }
            Some(T::Char(c)) => {
                self.pos += 1;
                PatternKind::Char(c)
            }
            Some(T::Text(s)) => {
                self.pos += 1;
                PatternKind::Text(s)
            }
            Some(T::Ident(name)) if is_const_name(&name) && !matches!(self.peek_at(1), Some(T::Dot | T::Colon | T::LParen | T::LBrace)) => {
                self.pos += 1;
                PatternKind::Const(name)
            }
            Some(T::Ident(_)) => {
                self.no_foreign_pattern()?;
                self.no_parentheses()?;
                let path = self.variant_path()?;
                let mut fields = Vec::new();
                if self.eat(&T::LBrace) {
                    fields = self.delimited(&T::RBrace, |p| p.pattern_field(&path))?;
                    if fields.is_empty() {
                        return Err(c001(
                            "a pattern with braces needs at least one field".to_string(),
                            self.span_from(start),
                            Some("remove the empty braces".to_string()),
                        ));
                    }
                    // `g(edit - 1)` in the arm would have two meanings.
                    if let Some(PatternField { field, name }) = fields.iter().find(|f| self.in_example && f.name.name == "edit") {
                        return Err(c001(EDIT_IN_EXAMPLE.to_string(), name.span, Some(other_name(&field.name, "x"))));
                    }
                }
                PatternKind::Variant { path, fields }
            }
            _ => {
                self.no_double_colon(NamePlace::Value)?;
                return Err(self.expected("a pattern (`Type.Variant`, a number, a character, a text, `true`, `false` or `_`)"));
            }
        };
        Ok(Pattern { kind, span: self.span_from(start) })
    }

    /// `radius` or `radius: r`.
    fn pattern_field(&mut self, path: &VariantPath) -> R<PatternField> {
        let field = self.ident()?;
        let name = if self.eat(&T::Colon) {
            self.only_a_name(path, &field.name)?;
            self.ident()?
        } else {
            field.clone()
        };
        Ok(PatternField { field, name })
    }

    /// Called behind the colon of a field in a pattern. Other languages have more forms
    /// there, and each gets a fix.
    fn only_a_name(&self, path: &VariantPath, field: &str) -> R<()> {
        // The place of the `,` or `}` behind it. Without one, the next error is another one.
        let mut end = 0;
        let mut open = 0;
        loop {
            match self.peek_at(end) {
                Some(T::Comma | T::RBrace) if open == 0 => break,
                Some(T::LBrace | T::LParen | T::LBracket) => open += 1,
                Some(T::RBrace | T::RParen | T::RBracket) if open > 0 => open -= 1,
                None | Some(T::Semi | T::FatArrow | T::RParen | T::RBracket) => return Ok(()),
                _ => {}
            }
            end += 1;
        }
        let at = Span { start: self.start(), end: self.toks[self.pos + end.max(1) - 1].span.end };
        let message = format!("after `{field}:` a pattern has only a new name");
        let word = self.text(self.here());
        // The place of the name, behind a word such as `take` or `mut`.
        let n = usize::from(matches!(word, "read" | "edit" | "take" | "mut" | "ref" | "let" | "var") && self.is_name(1));
        let (code, message, fix) = match self.peek_at(n) {
            _ if end == 0 => return Ok(()),
            Some(T::Ident(name)) if end == 1 && (name == field || !is_variant(name)) => return Ok(()),
            Some(T::Ident(name)) if end == n + 1 && !is_variant(name) => {
                let code = if matches!(word, "read" | "edit" | "take") { "C021" } else { "C001" };
                (code, format!("`{word}` cannot stand in a pattern"), format!("write `{}`", bound(field, name)))
            }
            Some(T::Ident(name)) if is_variant(name) => {
                let message = if end == 1 && is_upper(name) { format!("`{name}` reads as a variant: a new name starts with a small letter") } else { message };
                ("C001", message, second_match(field, field))
            }
            Some(T::Underscore) if end == 1 => {
                let is_first = self.toks[self.pos - 3].kind == T::LBrace;
                let is_last = self.peek_at(1) == Some(&T::RBrace) || self.peek_at(2) == Some(&T::RBrace);
                let fix = if is_first && is_last { format!("write `{}`", vpath(path)) } else { format!("remove `{field}: _`, because a pattern can leave out fields") };
                ("C001", "`_` is not a name".to_string(), fix)
            }
            _ => ("C001", message, format!("write `{field}`, and test `{field}` inside the case")),
        };
        Err(report(code, message, at, Some(fix)))
    }

    /// The report for `Shape::Circle(r)` and `Shape.Circle(r)` where a pattern stands, if
    /// this file declares the variant with so many fields. Else the next check has one
    /// without their names.
    fn no_parentheses(&self) -> R<()> {
        let mut n = 0;
        while self.is_double(n + 1, &T::Colon) {
            n += 3;
        }
        let has_dot = self.peek_at(n + 1) == Some(&T::Dot);
        let (ty, variant) = if has_dot { (n, n + 2) } else { (n.saturating_sub(3), n) };
        let (Some(T::Ident(ty)), Some(T::Ident(variant_name)), Some((_, end))) = (self.peek_at(ty), self.peek_at(variant), self.in_parentheses(variant + 1)) else {
            return Ok(());
        };
        let parts: Vec<&[Token]> = self.toks[self.pos + variant + 2..self.pos + end - 1].split(|t| t.kind == T::Comma).collect();
        let Some(fields) = self.fields_of(ty, variant_name).filter(|f| f.len() == parts.len()) else { return Ok(()) };
        let mut binds = vec![];
        for (part, field) in parts.into_iter().zip(fields) {
            match part {
                [Token { kind: T::Underscore, .. }] => {}
                [Token { kind: T::Ident(x), .. }] if !is_variant(x) => binds.push(bound(field, x)),
                _ => return Ok(()),
            }
        }
        let binds = if binds.is_empty() { String::new() } else { format!(" {{ {} }}", binds.join(", ")) };
        let fix = format!("write `{ty}.{variant_name}{binds}`");
        if self.is_double(1, &T::Colon) {
            let at = Span { start: self.toks[self.pos + 1].span.start, end: self.toks[self.pos + 2].span.end };
            return Err(c001("Vet has no `::`".to_string(), at, Some(fix)));
        }
        let at = Span { start: self.start(), end: self.toks[self.pos + end - 1].span.end };
        Err(c001("a case names the variant as `Type.Variant { field }`".to_string(), at, Some(fix)))
    }

    /// The fields that the program declares for a variant. The declaration can come later,
    /// so this reads the tokens.
    fn fields_of(&self, ty: &str, variant: &str) -> Option<Vec<&str>> {
        let is_name = |t: &Token, name: &str| matches!(&t.kind, T::Ident(n) if n == name);
        let start = self.toks.windows(3).position(|t| matches!(t[0].kind, T::Enum | T::Error) && is_name(&t[1], ty) && matches!(t[2].kind, T::LBrace | T::Lt))?;
        let mut fields = vec![];
        let mut open = 0;
        let mut is_inside = false;
        for t in self.toks[start + 2..].windows(2) {
            match (&t[0].kind, &t[1].kind) {
                (T::LBrace, _) => open += 1,
                (T::RBrace, _) if is_inside => return Some(fields),
                (T::RBrace, _) if open == 1 => return None,
                (T::RBrace, _) => open -= 1,
                (T::Ident(n), T::LBrace) if open == 1 => is_inside = n == variant,
                (T::Ident(n), T::Colon) if is_inside => fields.push(n.as_str()),
                _ => {}
            }
        }
        None
    }

    fn expr_arm(&mut self) -> R<ExprArm> {
        let start = self.start();
        let pat = self.pattern()?;
        self.expect(&T::FatArrow)?;
        if self.at(&T::LBrace) {
            return Err(self.block_as_value());
        }
        self.no_foreign_fail()?;
        if let Some(T::Return | T::Break | T::Continue) = self.peek() {
            let word = self.text(self.here());
            let fix = format!("give a value here, and write the `{word}` in an `if` or a `match` statement");
            return Err(c001(format!("`{word}` cannot be the value of a case"), self.here(), Some(fix)));
        }
        let begin = self.start();
        let value = if self.eat(&T::Fail) {
            let e = self.expr()?;
            let span = self.span_from(begin);
            self.mk(ExprKind::Fail(e), span, &[e])?
        } else {
            self.expr()?
        };
        Ok(ExprArm { pat, value, span: self.span_from(start) })
    }

    /// The report for `Pat => { .. }` where a value stands. It has code if the block holds
    /// only a value or a `fail`.
    fn block_as_value(&mut self) -> Box<Report> {
        let message = "an arm of a `match` or `catch` used as a value is an expression, not a block".to_string();
        let (start, at) = (self.start(), self.here());
        self.pos += 1;
        let begin = self.start();
        let fails = self.eat(&T::Fail);
        if self.expr().is_ok() {
            let inside = self.span_from(begin);
            // `{ f(); }` gives no value.
            if (!fails || self.eat(&T::Semi) || self.at(&T::RBrace)) && self.eat(&T::RBrace) {
                // Behind a block an agent leaves out the comma that a value needs.
                let comma = if matches!(self.peek(), Some(T::Comma | T::RBrace)) { "" } else { "," };
                return c001(message, self.span_from(start), Some(format!("write `{}{comma}`", one_line(self.text(inside)))));
            }
        }
        c001(message, at, None)
    }

    /// The report for `throw e` and `raise e`, where a statement or the value of a case
    /// starts.
    fn no_foreign_fail(&self) -> R<()> {
        let is_foreign = (self.at_word("throw") || self.at_word("raise")) && matches!(self.peek_at(1), Some(T::Ident(_)));
        if !is_foreign {
            return Ok(());
        }
        Err(c001(format!("Vet has no `{}`", self.text(self.here())), self.here(), Some("write `fail`".to_string())))
    }

    // ------------------------------------------------------------ expressions

    fn expr(&mut self) -> R<ExprId> {
        self.nested(|p| p.or_expr())
    }

    fn binary(&mut self, op: BinOp, lhs: ExprId, rhs: ExprId, start: u32) -> R<ExprId> {
        let span = self.span_from(start);
        self.mk(ExprKind::Binary { op, lhs, rhs }, span, &[lhs, rhs])
    }

    fn or_expr(&mut self) -> R<ExprId> {
        let start = self.start();
        let mut lhs = self.and_expr()?;
        while self.eat(&T::OrOr) {
            let rhs = self.and_expr()?;
            lhs = self.binary(BinOp::Or, lhs, rhs, start)?;
        }
        if self.at(&T::Bar) {
            let fix = "for two conditions write `||`; Vet has no operators on bits";
            return Err(c001("unexpected character `|`".to_string(), self.here(), Some(fix.to_string())));
        }
        Ok(lhs)
    }

    fn and_expr(&mut self) -> R<ExprId> {
        let start = self.start();
        let mut lhs = self.cmp_expr()?;
        while self.eat(&T::AndAnd) {
            let rhs = self.cmp_expr()?;
            lhs = self.binary(BinOp::And, lhs, rhs, start)?;
        }
        Ok(lhs)
    }

    fn cmp_op(&self) -> Option<BinOp> {
        Some(match self.peek()? {
            T::EqEq => BinOp::Eq,
            T::NotEq => BinOp::Ne,
            T::Lt => BinOp::Lt,
            T::Le => BinOp::Le,
            T::Gt => BinOp::Gt,
            T::Ge => BinOp::Ge,
            _ => return None,
        })
    }

    fn cmp_expr(&mut self) -> R<ExprId> {
        let start = self.start();
        let lhs = self.add_expr()?;
        self.no_in(lhs)?;
        let Some(op) = self.cmp_op() else { return Ok(lhs) };
        self.pos += 1;
        let rhs = self.add_expr()?;
        if self.cmp_op().is_some() {
            return Err(c001(
                "comparisons do not chain".to_string(),
                self.here(),
                Some("join two comparisons with `&&`, for example `a < b && b < c`".to_string()),
            ));
        }
        self.binary(op, lhs, rhs, start)
    }

    /// Called after an operator such as `+`. An `=` there is the `+=` of other
    /// languages, which agents write often, so the report shows the long form.
    fn no_compound_assignment(&mut self, target: ExprId) -> R<()> {
        if !self.at(&T::Eq) {
            return Ok(());
        }
        let op = self.toks[self.pos - 1].span;
        let at = Span { start: op.start, end: self.here().end };
        self.pos += 1;
        let value = self.expr()?;
        let sign = self.text(op);
        let fix = self.is_place(target).then(|| {
            let (name, right) = (self.expr_text(target), self.expr_text(value));
            // `a -= b - 1` means `a - (b - 1)`.
            let is_binary = matches!(self.ast.exprs[value as usize].kind, ExprKind::Binary { .. });
            let right = if is_binary { format!("({right})") } else { right.to_string() };
            format!("write `{name} = {name} {sign} {right}`")
        });
        Err(c001(format!("Vet has no `{sign}=`"), at, fix))
    }

    /// Called at a `+` or `-` after a value. `a++` and `a--` end there, but `a--b` is
    /// `a - (-b)` and stays valid.
    fn no_increment(&self, target: ExprId) -> R<()> {
        let sign = if self.at(&T::Plus) { T::Plus } else { T::Minus };
        if !self.is_double(0, &sign) {
            return Ok(());
        }
        let next = self.peek_at(2);
        let has_value = matches!(
            next,
            Some(T::Ident(_) | T::Int(_) | T::Float(_) | T::Text(_) | T::Char(_) | T::List | T::Map | T::True | T::False | T::LParen | T::LBracket | T::Match | T::Minus | T::Bang)
        );
        if next.is_none() || (has_value && sign == T::Minus) {
            return Ok(());
        }
        let is_place = self.is_place(target);
        let target = &self.ast.exprs[target as usize];
        let fix = (is_place && !has_value).then(|| {
            let name = self.text(target.span);
            let sign = if sign == T::Plus { '+' } else { '-' };
            let before = self.toks[..self.pos].iter().rfind(|t| t.span.start < target.span.start).map(|t| &t.kind);
            let is_statement = matches!(before, Some(T::LBrace | T::RBrace | T::Semi)) && next == Some(&T::Semi);
            let place = if is_statement { "" } else { " as a statement of its own" };
            format!("write `{name} = {name} {sign} 1`{place}")
        });
        let at = Span { start: self.here().start, end: self.toks[self.pos + 1].span.end };
        let double = if sign == T::Plus { "++" } else { "--" };
        Err(c001(format!("Vet has no `{double}`"), at, fix))
    }

    fn add_expr(&mut self) -> R<ExprId> {
        let start = self.start();
        let mut lhs = self.mul_expr()?;
        loop {
            let op = match self.peek() {
                Some(T::Plus) => BinOp::Add,
                Some(T::Minus) => BinOp::Sub,
                _ => return Ok(lhs),
            };
            self.no_increment(lhs)?;
            self.pos += 1;
            self.no_compound_assignment(lhs)?;
            let rhs = self.mul_expr()?;
            lhs = self.binary(op, lhs, rhs, start)?;
        }
    }

    fn mul_expr(&mut self) -> R<ExprId> {
        let start = self.start();
        let mut lhs = self.unary()?;
        loop {
            let op = match self.peek() {
                Some(T::Star) => BinOp::Mul,
                Some(T::Slash) => BinOp::Div,
                Some(T::Percent) => BinOp::Rem,
                _ => return Ok(lhs),
            };
            self.pos += 1;
            self.no_compound_assignment(lhs)?;
            let rhs = self.unary()?;
            lhs = self.binary(op, lhs, rhs, start)?;
        }
    }

    fn unary(&mut self) -> R<ExprId> {
        let start = self.start();
        let op = match self.peek() {
            Some(T::Minus) => UnOp::Neg,
            Some(T::Bang) => UnOp::Not,
            _ => return self.postfix(),
        };
        self.pos += 1;
        let operand = self.nested(|p| p.unary())?;
        let span = self.span_from(start);
        self.mk(ExprKind::Unary { op, operand }, span, &[operand])
    }

    /// `Name` or `Name.Variant` as a list of names, for a struct literal, with the
    /// types of `Name<..>`.
    fn path_of(&self, e: ExprId) -> Option<(Vec<Ident>, Vec<TypeId>)> {
        let ex = &self.ast.exprs[e as usize];
        match &ex.kind {
            ExprKind::Name(n) => Some((vec![Ident { name: n.clone(), span: ex.span }], Vec::new())),
            ExprKind::TypedName { name, args } => Some((vec![name.clone()], args.clone())),
            ExprKind::Field { base, name } => match &self.ast.exprs[*base as usize] {
                Expr { kind: ExprKind::Name(n), span } => Some((vec![Ident { name: n.clone(), span: *span }, name.clone()], Vec::new())),
                Expr { kind: ExprKind::TypedName { name: ty, args }, .. } => Some((vec![ty.clone(), name.clone()], args.clone())),
                _ => None,
            },
            _ => None,
        }
    }

    /// One argument of a call. `edit` is a word of the language only if a value
    /// follows it: `edit (x)` is a call, and `edit - 5` is a subtraction. No value in
    /// an example has the name `edit`, so there `edit -5` can only be a changed value.
    fn argument(&mut self) -> R<ExprId> {
        let is_edit = self.at_word("edit")
            && (self.is_value(1) || (self.in_example && matches!(self.peek_at(1), Some(T::Minus | T::LBracket))));
        if !is_edit {
            return self.expr();
        }
        // `edit list` alone gets the report about the name `list`.
        let is_made = matches!(self.peek_at(1), Some(T::List | T::Map)) && !self.is_maker_as_name(1);
        if !self.in_example && (is_made || !self.is_name(1)) {
            return Err(misplaced_edit(self.here(), STORE_FOR_EDIT));
        }
        let start = self.start();
        self.pos += 1;
        let e = self.expr()?;
        let span = self.span_from(start);
        self.mk(ExprKind::Edit(e), span, &[e])
    }

    /// `take x` or `take x.a.b`, at the `take`.
    fn take(&mut self) -> R<ExprId> {
        let start = self.start();
        self.pos += 1;
        let path_start = self.start();
        if self.is_maker_as_name(0) {
            // The word was meant as a name, so this always gives the report about it.
            self.ident_at(NamePlace::Value)?;
        }
        let mut path = match self.peek().cloned() {
            // Not `primary`: in `take take x`, the second word is a name.
            Some(T::Ident(n)) => self.name(n)?,
            _ => self.primary()?,
        };
        let is_made = !matches!(self.ast.exprs[path as usize].kind, ExprKind::Name(_));
        while self.eat(&T::Dot) {
            let name = self.ident()?;
            let span = self.span_from(path_start);
            path = self.mk(ExprKind::Field { base: path, name }, span, &[path])?;
        }
        let is_literal = self.path_of(path).is_some() && (self.at_fields() || (!self.no_struct && self.at(&T::LBrace)));
        if is_made || is_literal || self.at(&T::LParen) || self.at(&T::LBracket) {
            return Err(self.bad_take(start, path_start, path, is_made || is_literal)?);
        }
        let span = self.span_from(start);
        self.mk(ExprKind::Take(path), span, &[path])
    }

    /// The report for `take f()`, `take xs[0]` and `take list [1]`, behind the path or
    /// the made value. The rest of the expression decides what to write instead, so an
    /// error in it comes first.
    fn bad_take(&mut self, start: u32, path_start: u32, path: ExprId, is_made: bool) -> R<Box<Report>> {
        let is_made = is_made || self.at(&T::LParen);
        let in_header = self.no_struct && self.at_fields();
        if in_header {
            // Not the report about parentheses: with them, `take (..)` is a call.
            self.no_struct = false;
        }
        let whole = self.postfix_from(path_start, path)?;
        self.no_struct |= in_header;
        let text = self.expr_text(whole);
        let (message, fix) = if is_made {
            let is_variant = |e: ExprId| matches!(self.ast.exprs[e as usize].kind, ExprKind::TypedName { .. });
            let fix = match &self.ast.exprs[whole as usize].kind {
                // The parser does not know whether the value is owned.
                ExprKind::Call { callee, .. } if callee.name == "get" => {
                    let fix = format!("write `copy({text})` for an owned value, because `get` only looks at it, or remove `take` for a plain one");
                    return Ok(report("C021", "`take` works on a variable or on a field of one, not on a value in a map".to_string(), self.span_from(start), Some(fix)));
                }
                ExprKind::Call { .. } | ExprKind::Try(_) | ExprKind::Catch { .. } => "remove `take`: a call already gives its value away",
                ExprKind::StructLit { .. } if in_header => "remove `take`, and write the made value in parentheses",
                ExprKind::Field { base, .. } if !is_variant(*base) => "store the made value in a `let` first",
                ExprKind::Index { .. } | ExprKind::Part { .. } => "store the made value in a `let` first",
                _ => "remove `take`: a made value needs no `take`",
            };
            ("`take` works on a variable or on a field of one, not on a made value", fix.to_string())
        } else {
            let fix = match self.ast.exprs[whole as usize].kind {
                ExprKind::Index { base, index } if base == path => {
                    let (xs, i) = (self.expr_text(path), self.expr_text(index));
                    format!("write `copy({text})`, or `remove(edit {xs}, {i})` if `{xs}` is a list or a map")
                }
                _ => format!("write `copy({text})`"),
            };
            ("`take` cannot take an element or a part out of its place", fix)
        };
        Ok(report("C021", message.to_string(), self.span_from(start), Some(fix)))
    }

    /// `[index]` or `[from..to]` after `base`, at the `[`.
    fn index_or_part(&mut self, start: u32, base: ExprId) -> R<ExprId> {
        // With the parentheses of `(a + b)[..2]`, which are not in the span of `base`.
        let base_span = self.span_from(start);
        let is_edit = matches!(&self.ast.exprs[base as usize].kind, ExprKind::Name(n) if n == "edit");
        self.pos += 1;
        if is_edit && self.at(&T::RBracket) {
            return Err(misplaced_edit(base_span, STORE_FOR_EDIT));
        }
        let saved = std::mem::replace(&mut self.no_struct, false);
        let from = if self.at(&T::DotDot) || self.at(&T::Colon) { None } else { Some(self.expr()?) };
        if is_edit && (self.at(&T::Comma) || self.at(&T::Semi)) {
            // `edit [1, 2]` is an array, and not an element of a variable `edit`.
            return Err(misplaced_edit(base_span, STORE_FOR_EDIT));
        }
        // `xs[1:3]` is a part in Python.
        let has_colon = self.eat(&T::Colon);
        let e = if has_colon || self.eat(&T::DotDot) {
            self.no_end_inside(from)?;
            let to = if self.at(&T::RBracket) { None } else { Some(self.expr()?) };
            self.expect(&T::RBracket)?;
            let span = self.span_from(start);
            let (Some(from), Some(to), false) = (from, to, has_colon) else {
                let x = self.text(base_span);
                let from = from.map_or("0", |e| self.expr_text(e));
                let is_in_base = |t: &Token| t.span.start >= base_span.start && t.span.end <= base_span.end;
                let has_call = self.toks.windows(2).any(|t| {
                    t.iter().all(is_in_base) && matches!(t[0].kind, T::Ident(_) | T::RParen) && t[1].kind == T::LParen
                });
                let fix = match to {
                    Some(to) => format!("write `{x}[{from}..{}]`", self.expr_text(to)),
                    None if self.is_place(base) && !has_call => format!("write `{x}[{from}..len({x})]`"),
                    // The long form would make the value two times, and call its
                    // functions two times.
                    None => "store the value before the `[` in a `let` first, and write its length with `len(..)`".to_string(),
                };
                let message = if has_colon { "a part has `..` between its ends, not `:`" } else { "a part needs both ends" };
                return Err(c001(message.to_string(), span, Some(fix)));
            };
            self.mk(ExprKind::Part { base, from, to }, span, &[base, from, to])?
        } else {
            self.expect(&T::RBracket)?;
            let span = self.span_from(start);
            // `from` is missing only before a `..`.
            let Some(index) = from else { return Err(self.expected("an expression")) };
            self.mk(ExprKind::Index { base, index }, span, &[base, index])?
        };
        self.no_struct = saved;
        Ok(e)
    }

    /// Called after the `..` of a range or a part. Agents know `a..=b` from Rust.
    fn no_end_inside(&mut self, from: Option<ExprId>) -> R<()> {
        if !self.at(&T::Eq) {
            return Ok(());
        }
        let at = self.here();
        self.pos += 1;
        let to = self.header_expr()?;
        let end = match self.ast.exprs[to as usize].kind {
            ExprKind::Int(n) if n < i64::MAX as u64 => (n + 1).to_string(),
            _ => format!("{} + 1", self.expr_text(to)),
        };
        let from = from.map_or("0", |e| self.expr_text(e));
        Err(c001("Vet has no `..=`".to_string(), at, Some(format!("write `{from}..{end}`: the end is behind the last one"))))
    }

    /// Called after `for`: the report for `for (i, x) in ..` and `for i, x in ..`, which
    /// other languages have. `None` for everything else, also if the names are no plain ones.
    fn loop_of_two(&self) -> Option<Box<Report>> {
        let first = usize::from(self.at(&T::LParen));
        let name = |n: usize| match self.peek_at(n)? {
            T::Ident(name) => Some(Some(name.as_str())),
            T::Underscore => Some(None),
            _ => None,
        };
        let (i, x) = (name(first)?, name(first + 2)?);
        let items = first * 2 + 3;
        if self.peek_at(first + 1) != Some(&T::Comma) || first == 1 && self.peek_at(4) != Some(&T::RParen) || self.peek_at(items) != Some(&T::In) {
            return None;
        }
        let (mut over, mut calls) = iterator_calls(self.up_to_block(items + 1));
        let (mut is_counted, mut start, mut other) = (false, None, None);
        // `enumerate(xs)`, `enumerate(xs, 1)` and `zip(xs, ys)`.
        if let ([Token { kind: T::Ident(n), .. }, Token { kind: T::LParen, .. }, inside @ .., Token { kind: T::RParen, .. }], true) = (over, calls.is_empty()) {
            let (one, two) = match find_outside(inside, |t| t[0].kind == T::Comma) {
                Some(comma) => (&inside[..comma], Some(&inside[comma + 1..])),
                None => (inside, None),
            };
            if n == "enumerate" || n == "zip" && two.is_some() {
                (over, calls) = iterator_calls(one);
                is_counted = n == "enumerate";
                if is_counted { start = two } else { other = two }
            }
        }
        is_counted |= calls.iter().any(|(n, _)| *n == "enumerate");
        other = other.or(calls.iter().find(|(n, _)| *n == "zip").map(|(_, args)| *args));
        // What the fix below does not do. Without it, the program would mean something else.
        let more: Vec<String> = calls.iter().filter(|(n, _)| !matches!(*n, "iter" | "into_iter" | "iter_mut" | "enumerate" | "zip" | "cloned" | "copied")).map(|(n, _)| format!("`{n}`")).collect();
        let more = match more.len() {
            0 => String::new(),
            n => format!(". Then do in the loop what {} {}", more.join(" and "), if n == 1 { "does" } else { "do" }),
        };
        let has_call = |tokens: &[Token]| tokens.is_empty() || tokens.iter().any(|t| t.kind == T::LParen);
        let of_text = match over {
            [rest @ .., Token { kind: T::Dot, .. }, Token { kind: T::Ident(n), .. }, Token { kind: T::LParen, .. }, Token { kind: T::RParen, .. }] => Some((self.text_of(rest), n.as_str())),
            _ => None,
        };
        let items = self.text_of(over);
        // `items` of Python and `entries` of Java and JavaScript stand only behind a map.
        let of_map = of_text.filter(|(_, n)| matches!(*n, "items" | "entries" | "entrySet")).map(|(map, _)| map);
        let fix = if let Some(other) = other {
            let (other, its_calls) = iterator_calls(other);
            let (a, b) = (i.unwrap_or("_"), x.unwrap_or("_"));
            let is_part = |tokens: &[Token]| tokens.iter().any(|t| t.kind == T::DotDot);
            if has_call(over) || has_call(other) || is_part(over) || is_part(other) || its_calls.iter().any(|(n, _)| !matches!(*n, "iter" | "into_iter")) || is_counted {
                format!("store both lists in a `let` each, and use one index for `{a}` and `{b}`")
            } else {
                let (i, other) = (self.free_index(), self.text_of(other));
                format!("write `for {i} in 0..len({items}) {{ if {i} >= len({other}) {{ break; }} .. }}`, and use `{items}[{i}]` for `{a}` and `{other}[{i}]` for `{b}`")
            }
        } else if !is_counted {
            let over_map = |map: &str| {
                let key = i.unwrap_or("key");
                let value = x.map_or(String::new(), |x| format!(", and use `{map}[{key}]` for `{x}`"));
                format!("write `for {key} in {map}`{value}")
            };
            match of_map {
                Some(map) if !map.contains('(') => over_map(map),
                Some(_) => "store the map in a `let` first. Then write `for key in ..`, and use the key as an index for the value".to_string(),
                None if has_call(over) => format!("a loop has one name: write `for item in {items}`, and read the parts from `item`"),
                None => format!("a loop has one name: write `for item in {items}`, and read the parts from `item`. For a map, {}", over_map(items)),
            }
        } else if let (Some(i), Some((t, "chars"))) = (i, of_text) {
            // A text has no index for a character.
            format!("write `for {} in {t}`, and count `{i}` in a `var`", x.unwrap_or("c"))
        } else if let (Some(i), Some((t, "bytes"))) = (i, of_text) {
            format!("write `for {i} in 0..len({t})`, and use `byte_at({t}, {i})` for `{}`", x.unwrap_or("_"))
        } else {
            match (i, x) {
                (Some(i), None) => format!("write `for {i} in 0..len({items})`"),
                (None, _) => format!("write `for {} in {}`", x.unwrap_or("item"), of_text.filter(|(_, n)| *n == "chars").map_or(items, |(t, _)| t)),
                // The index form would make the value of a call in each round.
                (Some(i), Some(x)) if has_call(over) => format!("store the list in a `let` first. Then write `for {i} in 0..len(..)`, and use an index for `{x}`"),
                (Some(i), Some(x)) => {
                    // Of a part `xs[a..b]`, element `i` is `xs[a + i]`.
                    let element = match over.iter().rposition(|t| t.kind == T::DotDot).filter(|_| over.last().is_some_and(|t| t.kind == T::RBracket)) {
                        Some(dots) => {
                            let mut open = 0;
                            let bracket = over[..dots].iter().rposition(|t| {
                                open += i32::from(t.kind == T::RBracket) - i32::from(t.kind == T::LBracket);
                                open < 0
                            })?;
                            format!("{}[{} + {i}]", self.text_of(&over[..bracket]), self.text_of(&over[bracket + 1..dots]))
                        }
                        None => format!("{items}[{i}]"),
                    };
                    format!("write `for {i} in 0..len({items})`, and use `{element}` for `{x}`")
                }
            }
        };
        let start = match (i, start) {
            (Some(i), Some(start)) => format!(", and `{i} + {}` for `{i}`", self.text_of(start)),
            _ => String::new(),
        };
        Some(c001("a `for` has one name".to_string(), self.here(), Some(fix + &start + &more)))
    }

    /// Called after `for`: the report for `for (x in xs)`, `for x of xs`, `for x: Int in xs`
    /// and `for i in (0..n).rev()`, which other languages have. `None` for everything else.
    fn other_loop(&self) -> Option<Box<Report>> {
        let first = usize::from(self.at(&T::LParen));
        let has_word = matches!(self.peek_at(first), Some(T::Let | T::Var)) || matches!(self.peek_at(first), Some(T::Ident(n)) if n == "const" && self.is_name(first + 1));
        let at = first + usize::from(has_word);
        let Some(T::Ident(x)) = self.peek_at(at) else { return None };
        let has_type = self.peek_at(at + 1) == Some(&T::Colon);
        let is_of = matches!(self.peek_at(at + 1), Some(T::Ident(n)) if n == "of");
        let mut items = at + 1;
        while has_type && !matches!(self.peek_at(items), None | Some(T::In | T::LBrace)) {
            items += 1;
        }
        if !is_of && self.peek_at(items) != Some(&T::In) {
            return None;
        }
        let mut over = self.up_to_block(items + 1);
        if first == 1 {
            let [inside @ .., Token { kind: T::RParen, .. }] = over else { return None };
            over = inside;
        }
        let mut fix = None;
        if let [Token { kind: T::LParen, .. }, rest @ ..] = over {
            let (inside, behind) = rest.split_at(closing(rest)?);
            if let Some(dots) = find_outside(inside, |t| t[0].kind == T::DotDot) {
                let (from, to) = (self.text_of(&inside[..dots]), &inside[dots + 1..]);
                // `(a..=b)`.
                let (to, is_whole) = if let [Token { kind: T::Eq, .. }, to @ ..] = to { (self.text_of(to), true) } else { (self.text_of(to), false) };
                let (end, last) = if is_whole { (format!("{to} + 1"), to.to_string()) } else { (to.to_string(), format!("{to} - 1")) };
                fix = match behind {
                    _ if from.is_empty() || to.is_empty() || to.contains("..") => None,
                    [_] => Some(format!("write `for {x} in {from}..{end}`")),
                    [_, Token { kind: T::Dot, .. }, Token { kind: T::Ident(n), .. }, Token { kind: T::LParen, .. }, Token { kind: T::RParen, .. }] if n == "rev" => {
                        let i = self.free_index();
                        let sum = if from == "0" { last } else { format!("{from} + {last}") };
                        Some(format!("write `for {i} in {from}..{end}`, and use `{sum} - {i}` for `{x}`"))
                    }
                    _ => None,
                };
            }
        }
        if fix.is_none() && (at > 0 || is_of || has_type) && !over.is_empty() {
            let why = if has_type { ": the type follows from the value" } else { "" };
            fix = Some(format!("write `for {x} in {}`{why}", self.text_of(over)));
        }
        Some(c001("a loop has the form `for x in xs { .. }`".to_string(), self.here(), Some(fix?)))
    }

    /// The tokens from `n` up to the next `{`. Empty if the statement ends before one.
    fn up_to_block(&self, n: usize) -> &[Token] {
        let mut end = n;
        loop {
            match self.peek_at(end) {
                Some(T::LBrace) => return &self.toks[self.pos + n..self.pos + end],
                None | Some(T::RBrace | T::Semi) => return &[],
                _ => end += 1,
            }
        }
    }

    fn text_of(&self, tokens: &[Token]) -> &str {
        match tokens {
            [] => "",
            [a, .., b] => self.text(Span { start: a.span.start, end: b.span.end }),
            [a] => self.text(a.span),
        }
    }

    /// A name for an index that this function does not have. Only for a loop that the fix
    /// adds an index to, where the writer gave none.
    fn free_index(&self) -> &'static str {
        let is_fn = |t: &Token| t.kind == T::Fn;
        let start = self.toks[..self.pos].iter().rposition(is_fn).unwrap_or(0);
        let end = self.toks[self.pos..].iter().position(is_fn).map_or(self.toks.len(), |n| self.pos + n);
        let is_used = |name: &str| self.toks[start..end].iter().any(|t| matches!(&t.kind, T::Ident(n) if n == name));
        ["i", "j", "k"].into_iter().find(|n| !is_used(n)).unwrap_or("index")
    }

    /// Called at a `[` or a `.`: a part can only be passed on, not read further.
    fn nothing_after_part(&self, base: ExprId) -> R<()> {
        if !matches!(self.ast.exprs[base as usize].kind, ExprKind::Part { .. }) {
            return Ok(());
        }
        let part = self.expr_text(base);
        let is_method = |names: &[&str]| self.at(&T::Dot) && matches!(self.peek_at(1), Some(T::Ident(n)) if names.contains(&n.as_str()));
        if is_method(&["iter", "into_iter", "iter_mut"]) && self.peek_at(2) == Some(&T::LParen) {
            // `function_for` has a better fix.
            return Ok(());
        }
        let is_length = is_method(&["len", "length", "size"]);
        let fix = if is_length { format!("write `len({part})`") } else { format!("read from the whole value, or store `copy({part})` in a `let` first") };
        Err(c001("nothing can be read from a part".to_string(), self.here(), Some(fix)))
    }

    /// `list [a, b]`, `list [a; n]`, or one of them with `list<T>`, at the `list`.
    fn list(&mut self) -> R<ExprId> {
        let start = self.start();
        self.pos += 1;
        let elem = if self.eat(&T::Lt) {
            let ty = self.ty()?;
            self.expect(&T::Gt)?;
            Some(ty)
        } else if self.at(&T::LBracket) {
            None
        } else {
            let mut r = self.expected("`[` or `<` after `list`");
            r.fix = Some(LIST_AS_NAME.to_string());
            return Err(r);
        };
        self.expect(&T::LBracket)?;
        let (items, count) = self.list_items(&T::RBracket)?;
        self.no_types_as_values(&items)?;
        let span = self.span_from(start);
        match count {
            Some(count) => self.mk(ExprKind::ListRepeat { elem, value: items[0], count }, span, &[items[0], count]),
            None => self.mk(ExprKind::List { elem, items: items.clone() }, span, &items),
        }
    }

    /// The elements up to `close`, or the one value and the number of `value; count`. The
    /// opening token is already consumed.
    fn list_items(&mut self, close: &T) -> R<(Vec<ExprId>, Option<ExprId>)> {
        let mut count = None;
        let mut is_first = true;
        let items = self.delimited(close, |p| {
            let item = p.expr()?;
            if is_first && p.eat(&T::Semi) {
                count = Some(p.expr()?);
                if !p.at(close) {
                    return Err(p.expected(&show(close)));
                }
            }
            is_first = false;
            Ok(item)
        })?;
        Ok((items, count))
    }

    /// What to write in place of the list of another language, behind its last bracket.
    fn right_list(&self, items: &[ExprId], count: Option<ExprId>) -> String {
        let texts: Vec<&str> = items.iter().map(|i| self.expr_text(*i)).collect();
        match count {
            Some(count) => format!("write `list [{}; {}]`", texts[0], self.expr_text(count)),
            None if items.is_empty() => EMPTY_LIST.to_string(),
            None => format!("write `list [{}]`", texts.join(", ")),
        }
    }

    /// `map [k: v]` or `map<K, V> [k: v]`, at the `map`.
    fn map(&mut self) -> R<ExprId> {
        let start = self.start();
        self.pos += 1;
        let types = if self.eat(&T::Lt) {
            let key = self.ty()?;
            if self.at(&T::Gt) {
                let fix = format!("write `map<{}, Int>` with the right type of the values", self.text(self.ast.types[key as usize].span));
                return Err(c001("a map has a type for its keys and one for its values".to_string(), self.here(), Some(fix)));
            }
            self.expect(&T::Comma)?;
            let value = self.ty()?;
            self.expect(&T::Gt)?;
            Some((key, value))
        } else if self.at(&T::LBracket) || self.at(&T::LBrace) {
            self.no_map_of_go()?;
            None
        } else {
            let mut r = self.expected("`[` or `<` after `map`");
            r.fix = Some(if self.at(&T::LParen) { EMPTY_MAP } else { MAP_AS_NAME }.to_string());
            return Err(r);
        };
        if self.at(&T::LParen) {
            let head = self.text(self.span_from(start)).to_string();
            let mut r = self.expected("`[`");
            r.fix = Some(format!("write `{head} []` for an empty map"));
            return Err(r);
        }
        if self.at(&T::LBrace) {
            let head = self.text(self.span_from(start)).to_string();
            return Err(self.entries_in_braces(&head)?);
        }
        self.expect(&T::LBracket)?;
        let entries = self.entries(&T::RBracket)?;
        self.no_types_as_values(&entries)?;
        let span = self.span_from(start);
        self.mk(ExprKind::Map { types, entries: entries.clone() }, span, &entries)
    }

    /// The keys and values up to `close`, each key before its value. The opening token is
    /// already consumed.
    fn entries(&mut self, close: &T) -> R<Vec<ExprId>> {
        let entries = self.delimited(close, |p| {
            let key = p.expr()?;
            if !p.at(&T::Colon) {
                let mut r = p.expected("`:` and a value after the key of a map");
                let name = p.expr_text(key);
                r.fix = Some(match p.peek() {
                    Some(T::Eq | T::FatArrow | T::Arrow) => format!("write `{name}: ..`"),
                    Some(T::Semi) => "a map has no form with a number of times: write each key with its value, such as `map [1: 0, 2: 0]`".to_string(),
                    _ => format!("write `map [{name}: ..]` with the value of the key, or `list [..]` for values without keys"),
                });
                return Err(r);
            }
            p.pos += 1;
            Ok([key, p.expr()?])
        })?;
        Ok(entries.concat())
    }

    /// The report for `{"a": 1}` and `map {"a": 1}`, at the `{`. `head` is what stands before
    /// the brackets in the right form.
    fn entries_in_braces(&mut self, head: &str) -> R<Box<Report>> {
        let start = self.start();
        self.pos += 1;
        let entries = self.entries(&T::RBrace)?;
        let at = self.span_from(start);
        let fix = if entries.is_empty() && !head.contains('<') { EMPTY_MAP.to_string() } else { self.right_map(head, &entries) };
        Ok(c001("the entries of a map stand between `[` and `]`".to_string(), at, Some(fix)))
    }

    /// The literal of a map with these entries, as a fix.
    fn right_map(&self, head: &str, entries: &[ExprId]) -> String {
        let texts: Vec<String> = entries.chunks(2).map(|e| format!("{}: {}", self.expr_text(e[0]), self.expr_text(e[1]))).collect();
        format!("write `{head} [{}]`", texts.join(", "))
    }

    /// Whether a map of Python or JavaScript starts at this `{`. A key that is a name looks
    /// like the field of a struct, so it does not count.
    fn at_map_in_braces(&self) -> bool {
        match self.peek_at(1) {
            Some(T::RBrace) => matches!(self.peek_at(2), Some(T::Semi | T::Comma | T::RParen)),
            Some(T::Text(_) | T::Int(_) | T::Char(_) | T::True | T::False) => self.peek_at(2) == Some(&T::Colon),
            _ => false,
        }
    }

    /// At a statement: the reports for `delete m[key]`, `del m[key]` and `*m.entry(key).or_insert(0) += 1`.
    /// Each other statement that starts like these gets its usual report.
    fn no_foreign_entry(&mut self) -> R<()> {
        let word = match (self.peek(), self.peek_at(1)) {
            (Some(T::Ident(word)), Some(T::Ident(_))) if matches!(word.as_str(), "delete" | "del") => word.clone(),
            (Some(T::Star), Some(T::Ident(_))) => {
                let mut rest = self.toks[self.pos..].iter().take_while(|t| t.kind != T::Semi);
                if !rest.any(|t| matches!(&t.kind, T::Ident(n) if n == "entry")) {
                    return Ok(());
                }
                String::new()
            }
            _ => return Ok(()),
        };
        let (first, at) = (self.pos, self.here());
        self.pos += 1;
        let e = self.postfix()?;
        if let (false, ExprKind::Index { base, index }) = (word.is_empty(), &self.ast.exprs[e as usize].kind) {
            let fix = format!("write `remove(edit {}, {})`", self.expr_text(*base), self.expr_text(*index));
            return Err(c001(format!("Vet has no `{word}`"), at, Some(fix)));
        }
        self.pos = first;
        Ok(())
    }

    /// The report for `map[K]V`, `make(map[K]V)` and `map[K]V{..}` of Go, behind the word `map`.
    fn no_map_of_go(&mut self) -> R<()> {
        let Some((key, end)) = self.types_in_brackets(0) else { return Ok(()) };
        let Some(behind) = self.type_end(end, 1) else { return Ok(()) };
        let right = |name: &str| {
            let own = match name {
                "int" => "Int",
                "bool" => "Bool",
                other => other,
            };
            foreign_type(name).unwrap_or(own).to_string()
        };
        let (key, value) = (right(key), right(self.text_of(&self.toks[self.pos + end..self.pos + behind])));
        let head = format!("map<{key}, {value}>");
        if self.peek_at(behind) == Some(&T::LBrace) {
            self.pos += behind;
            return Err(self.entries_in_braces(&head)?);
        }
        let at = self.here();
        Err(c001("the types of a map stand between `<` and `>`".to_string(), at, Some(format!("write `{head} []` for an empty map"))))
    }

    /// Called behind the sides of a comparison, where `in` cannot stand: the report for
    /// `key in m` and `key not in m` of Python, and for `n is Month` and `n in Month`.
    fn no_in(&mut self, key: ExprId) -> R<()> {
        let is_not = self.at_word("not") && self.peek_at(1) == Some(&T::In);
        let word = usize::from(is_not || self.at_word("is") && self.peek_at(1) == Some(&T::Ident("not".to_string())));
        // No map has a name such as `Month`.
        let limit = match self.peek_at(word + 1) {
            Some(T::Ident(ty)) if (is_not || self.at(&T::In) || self.at_word("is")) && (self.is_limit(ty) || ty.contains('.') && is_upper(ty) && !is_const_name(own_part(ty))) => Some(ty.clone()),
            _ => None,
        };
        // `k is geo.Kind.A` names a variant, so the type has no limit.
        if let Some(ty) = limit.filter(|_| self.peek_at(word + 2) != Some(&T::Dot)) {
            let message = if self.at_word("is") { "Vet has no `is`" } else { "`in` stands only in a `for`" };
            // In Python, `!` and `not` at the start are for the whole question.
            let (key, wanted) = match self.ast.exprs[key as usize].kind {
                ExprKind::Unary { op: UnOp::Not, operand } => (operand, word != 0),
                _ => (key, word == 0),
            };
            let fix = format!("write `{}`", is_inside(&ty, self.expr_text(key), wanted, false));
            return Err(c001(message.to_string(), self.here(), Some(fix)));
        }
        if !is_not && !self.at(&T::In) {
            return Ok(());
        }
        let at = self.here();
        self.pos += 1 + usize::from(is_not);
        let map = self.add_expr()?;
        let not = if is_not { "!" } else { "" };
        let fix = format!("write `{not}has({}, {})` for the keys of a map. In a list, look for the value with a loop", self.expr_text(map), self.expr_text(key));
        Err(c001("`in` stands only in a `for`".to_string(), at, Some(fix)))
    }

    /// The report for `vec![1, 2]`, at the `!`.
    fn vec_macro(&mut self, start: u32) -> R<Box<Report>> {
        let close = if self.peek_at(1) == Some(&T::LParen) { T::RParen } else { T::RBracket };
        self.pos += 2;
        let (items, count) = self.list_items(&close)?;
        let fix = self.right_list(&items, count);
        Ok(c001("Vet has no macros".to_string(), self.span_from(start), Some(fix)))
    }

    /// A name, or a name with types such as `Option<Int>` before a `.` or a `{`.
    fn name(&mut self, name: String) -> R<ExprId> {
        let span = self.here();
        if self.in_example && name == "edit" {
            // The formatter writes `(edit) - 5` without parentheses, and the start of an
            // argument would then change its meaning. No value has this name here.
            let mut n = 1;
            while self.peek_at(n) == Some(&T::RParen) {
                n += 1;
            }
            if matches!(self.peek_at(n), Some(T::Minus | T::LBracket)) {
                let fix = "write `edit` only at the start of an argument, before its value";
                return Err(c001(EDIT_IN_EXAMPLE.to_string(), span, Some(fix.to_string())));
            }
        }
        self.pos += 1;
        if let (true, Some(T::Ident(word)), Some(T::LParen)) = (name.contains('.') && is_upper(&name) && self.is_double(0, &T::Colon), self.peek_at(2), self.peek_at(3)) {
            if is_of_limit(word) {
                // Only the type checker knows whether `geo.Point` is a limit or a struct. The name
                // keeps its `::`, so it is never the one of a right call.
                let name = format!("{name}::{word}");
                self.pos += 3;
                return self.mk(ExprKind::Name(name), self.span_from(span.start), &[]);
            }
        }
        self.no_double_colon(NamePlace::Value)?;
        if name == "vec" && self.at(&T::Bang) && matches!(self.peek_at(1), Some(T::LBracket | T::LParen)) {
            return Err(self.vec_macro(span.start)?);
        }
        if self.at(&T::Bang) && self.peek_at(1) == Some(&T::LParen) && form(&format!("{name}!")).is_some() {
            // The type checker has the fix, because it needs the types of the values.
            self.pos += 1;
            let span = self.span_from(span.start);
            return self.mk(ExprKind::Name(format!("{name}!")), span, &[]);
        }
        // No value can have the name `List`.
        if name == "List" && (self.at(&T::LBracket) || self.at(&T::LBrace) && self.peek_at(1) == Some(&T::RBrace) && !self.no_struct) {
            let close = if self.eat(&T::LBracket) { T::RBracket } else { T::RBrace };
            self.pos += usize::from(close == T::RBrace);
            let (items, count) = self.list_items(&close)?;
            let fix = self.right_list(&items, count);
            return Err(c001("`List` is a type, not a value".to_string(), span, Some(fix)));
        }
        let is_empty_map = self.at(&T::LBrace) && self.peek_at(1) == Some(&T::RBrace) && !self.no_struct;
        if name == "Map" && (self.at(&T::LBracket) || is_empty_map) {
            let close = if self.eat(&T::LBracket) { T::RBracket } else { T::RBrace };
            self.pos += usize::from(close == T::RBrace);
            let entries = self.entries(&close)?;
            let fix = if entries.is_empty() { EMPTY_MAP.to_string() } else { self.right_map("map", &entries) };
            return Err(c001("`Map` is a type, not a value".to_string(), span, Some(fix)));
        }
        // `f[Int](1)` of Go. No value of a Vet program can be called.
        if self.at(&T::LBracket) && matches!(self.peek_at(1), Some(T::Ident(ty)) if is_upper(ty)) {
            if let Some((_, end)) = self.types_in_brackets(0).filter(|(_, end)| self.peek_at(*end) == Some(&T::LParen)) {
                let types = Span { start: self.start(), end: self.toks[self.pos + end - 1].span.end };
                let fix = format!("remove `{}`: the types follow from the arguments", self.text(types));
                return Err(c001("a call does not name types".to_string(), types, Some(fix)));
            }
        }
        if self.at(&T::LBracket) && self.is_generic(&name) {
            if let Some((types, end)) = self.types_in_brackets(0) {
                let is_variant = self.peek_at(end) == Some(&T::Dot) && matches!(self.peek_at(end + 1), Some(T::Ident(v)) if is_upper(v));
                if self.peek_at(end) == Some(&T::LBrace) || is_variant {
                    let at = Span { start: span.start, end: self.toks[self.pos + end - 1].span.end };
                    let fix = format!("write `{name}<{types}>`");
                    return Err(c001("the types of a type stand between `<` and `>`".to_string(), at, Some(fix)));
                }
            }
        }
        if self.at(&T::Lt) {
            if let Some(end) = self.type_args_end(0, 1) {
                let types = Span { start: self.start(), end: self.toks[self.pos + end - 1].span.end };
                let has_comma = self.toks[self.pos..self.pos + end].iter().any(|t| t.kind == T::Comma);
                match self.peek_at(end) {
                    // With a comma, `g(List < A, B > [1])` is a pair of comparisons.
                    Some(T::LBracket) if name == "List" && !has_comma => {
                        self.pos += end;
                        let start = self.start();
                        self.pos += 1;
                        self.list_items(&T::RBracket)?;
                        let items = self.text(self.span_from(start));
                        let fix = format!("write `list{} {items}`", self.text(types));
                        let ty = Span { start: span.start, end: types.end };
                        return Err(c001(format!("`{}` is a type, not a value", self.text(ty)), ty, Some(fix)));
                    }
                    Some(T::LBrace) if matches!(&name[..], "List" | "Vec") && self.peek_at(end + 1) == Some(&T::RBrace) && !self.no_struct => {
                        let ty = Span { start: span.start, end: types.end };
                        return Err(c001(format!("`{}` is a type, not a value", self.text(ty)), ty, Some(format!("write `list{} []`", self.text(types)))));
                    }
                    Some(open @ (T::LBracket | T::LBrace)) if is_map(&name) && !(self.no_struct && *open == T::LBrace) => {
                        let ty = Span { start: span.start, end: types.end };
                        let close = if *open == T::LBrace { T::RBrace } else { T::RBracket };
                        self.pos += end + 1;
                        let entries = self.entries(&close)?;
                        let fix = self.right_map(&format!("map{}", self.text(types)), &entries);
                        return Err(c001(format!("`{}` is a type, not a value", self.text(ty)), ty, Some(fix)));
                    }
                    Some(T::Colon) if self.is_double(end, &T::Colon) => {
                        let at = Span { start: self.toks[self.pos + end].span.start, end: self.toks[self.pos + end + 1].span.end };
                        let fix = self.variant_with_types(&name, self.text(types), end);
                        return Err(c001("Vet has no `::`".to_string(), at, Some(fix)));
                    }
                    // `a < B > {` is no comparison, so `{` needs no care here.
                    Some(T::Dot | T::LBrace) => {
                        let args = self.type_args()?;
                        let all = self.span_from(span.start);
                        if self.no_struct && self.at(&T::LBrace) && !self.at_fields() {
                            return Err(c001(format!("`{}` is a type, not a value", self.text(all)), all, None));
                        }
                        return self.mk(ExprKind::TypedName { name: Ident { name, span }, args }, all, &[]);
                    }
                    Some(T::LParen) if self.is_call_with_types(end) => {
                        let fix = format!("remove `{}`: the types follow from the arguments", self.text(types));
                        return Err(c001("a call does not name types".to_string(), types, Some(fix)));
                    }
                    _ => {}
                }
            }
        }
        self.mk(ExprKind::Name(name), span, &[])
    }

    /// Whether the program declares a struct or an enum `name` with type parameters.
    fn is_generic(&self, name: &str) -> bool {
        name == "Option" || is_upper(name) && self.toks.windows(3).any(|t| matches!(t[0].kind, T::Struct | T::Enum) && matches!(&t[1].kind, T::Ident(n) if n == name) && t[2].kind == T::Lt)
    }

    /// The fix for `Name<..>::Variant`, whose `::` stands at `n`. `types` has its `<` and `>`.
    fn variant_with_types(&self, name: &str, types: &str, n: usize) -> String {
        match self.peek_at(n + 2) {
            _ if name == "List" || name == "Vec" => format!("write `list{types} []`"),
            _ if is_map(name) => format!("write `map{types} []`"),
            Some(T::Ident(v)) if is_upper(v) && self.peek_at(n + 3) == Some(&T::LParen) => match self.in_parentheses(n + 3) {
                Some((value, _)) if name == "Option" && v == "Some" => self.some_of(&format!("{name}{types}"), value),
                _ => format!("write `{name}{types}.{v} {{ .. }}` with the name of each field"),
            },
            Some(T::Ident(v)) if is_upper(v) => format!("write `{name}{types}.{v}`"),
            _ => "write a variant as `Type.Variant`, and call a function by its plain name".to_string(),
        }
    }

    /// The report for a call of something that is no name, at the `(`. Agents know
    /// `Option.Some(1)` from other languages, so for a variant it shows the braces.
    fn bad_callee(&mut self, e: ExprId) -> R<Box<Report>> {
        let at = self.here();
        let message = "only a function name can be called".to_string();
        let is_variant = self.path_of(e).is_some_and(|(path, _)| path.len() == 2 && path.iter().all(|p| is_upper(&p.name)));
        let method = match &self.ast.exprs[e as usize].kind {
            ExprKind::Field { base, name } if !is_variant => Some((*base, name.name.clone())),
            _ => None,
        };
        if !is_variant && method.is_none() {
            return Ok(c001(message, at, None));
        }
        self.pos += 1;
        let args = self.delimited(&T::RParen, |p| p.argument())?;
        if let Some((base, name)) = method {
            let start = self.ast.exprs[base as usize].span.start;
            let before = self.toks[..self.pos].iter().rfind(|t| t.span.start < start).map(|t| &t.kind);
            let is_compared = |k: Option<&T>| matches!(k, Some(T::EqEq | T::NotEq));
            let is_operand = before == Some(&T::Bang) || is_compared(before) || is_compared(self.peek());
            // `Month.new(n)` and `Month.is_valid(n)`.
            let fix = match args[..] {
                [n] if self.is_limit(self.expr_text(base)) => Some(right_call(self.expr_text(base), &name, self.expr_text(n), is_operand)),
                _ => self.function_for(&name, base, &args, is_operand),
            };
            return Ok(c001(message, at, fix));
        }
        let name = self.expr_text(e);
        let option = name.strip_suffix(".Some").filter(|n| n.starts_with("Option"));
        let (open, close) = if self.no_struct { ("(", ")") } else { ("", "") };
        let fix = match (&args[..], option) {
            ([], _) => format!("write `{name}`"),
            ([value], Some(option)) => self.some_of(option, self.expr_text(*value)),
            _ => format!("write `{open}{name} {{ .. }}{close}` with the name of each field"),
        };
        Ok(c001(message, at, Some(fix)))
    }

    /// What to write in place of a method of other languages, `x.name(args)`. `None` for a
    /// name that has no clear match. A comparison gets parentheses if `is_operand`.
    fn function_for(&self, name: &str, base: ExprId, args: &[ExprId], is_operand: bool) -> Option<String> {
        let x = self.expr_text(base);
        let (open, close) = if is_operand { ("(", ")") } else { ("", "") };
        let unwrap = |other: &str| {
            format!("write `match {x} {{ Option.Some {{ value }} => value, Option.None => {other} }}`, and for an owned value write {}", self.for_owned(base, "value"))
        };
        Some(match (name, args) {
            ("args", []) if x == "env" || x.ends_with(".env") => ARGS_OF_MAIN.to_string(),
            ("exit", _) if matches!(x, "sys" | "process" | "os") => CODE_OF_MAIN.to_string(),
            ("is_some", []) => format!("write `{open}{x} != Option.None{close}`"),
            ("is_none", []) => format!("write `{open}{x} == Option.None{close}`"),
            ("unwrap" | "unwrap_or_default", []) | ("expect", [_]) => unwrap(".."),
            ("unwrap_or", [other]) => unwrap(self.expr_text(*other)),
            ("len" | "length" | "size", []) => format!("write `len({x})`"),
            ("is_empty", []) => format!("write `{open}len({x}) == 0{close}`"),
            ("clone" | "copy", []) => format!("write `copy({x})`"),
            // A text gives its characters only from the start.
            ("chars", []) if self.is_before_rev() => format!("start with `var items = list<Int> [];`, write `for c in {x} {{ push(edit items, c); }}`, and read `items` from its end"),
            ("bytes" | "as_bytes", []) if self.is_before_rev() => format!("loop over `0..len({x})` and use `byte_at({x}, len({x}) - 1 - i)`"),
            ("chars", []) => format!("write `for c in {x}`: a loop over a text gives its characters"),
            ("bytes" | "as_bytes", []) => format!("loop over `0..len({x})` and use `byte_at({x}, i)`"),
            ("push_str", [more]) => format!("write `append(edit {x}, {})`", self.expr_text(*more)),
            // The same for a list and a text.
            ("push", [value]) => format!("write `push(edit {x}, {})`", self.expr_text(*value)),
            ("append", [value]) => format!("write `push(edit {x}, {0})` for a list, or `append(edit {x}, {0})` for a text", self.expr_text(*value)),
            ("pop", []) => format!("write `pop(edit {x})`"),
            ("pop" | "remove" | "delete" | "erase", [i]) => format!("write `remove(edit {x}, {})`", self.expr_text(*i)),
            ("insert", [i, value]) => format!("write `insert(edit {x}, {}, {})`", self.expr_text(*i), self.expr_text(*value)),
            ("swap" | "swapAt", [i, j]) => format!("write `swap(edit {x}, {}, {})`", self.expr_text(*i), self.expr_text(*j)),
            ("iter" | "into_iter" | "iter_mut", []) if name != "iter_mut" || self.is_before_rev() => {
                let start = self.ast.exprs[base as usize].span.start;
                let first = self.toks[..self.pos].partition_point(|t| t.span.start < start);
                let name = match &self.toks[..first] {
                    [.., Token { kind: T::For, .. }, Token { kind: T::Ident(n), .. }, Token { kind: T::In, .. }] => Some(n.as_str()),
                    _ => None,
                };
                match name {
                    _ if self.is_before_rev() => {
                        let of = name.map_or(String::new(), |n| format!(" for `{n}`"));
                        let more = if self.peek_at(4) == Some(&T::LBrace) { "" } else { ", and do the rest in the loop" };
                        let i = self.free_index();
                        // The index form would make the value of a call in each round.
                        if x.contains('(') {
                            return Some(format!("store the list in a `let` first. Then write `for {i} in 0..len(..)`, and use an index from the end{of}{more}"));
                        }
                        let element = match self.ast.exprs[base as usize].kind {
                            ExprKind::Part { base, to, .. } => format!("{}[{} - 1 - {i}]", self.expr_text(base), self.expr_text(to)),
                            _ => format!("{x}[len({x}) - 1 - {i}]"),
                        };
                        format!("write `for {i} in 0..len({x})`, and use `{element}`{of}{more}")
                    }
                    Some(n) if self.at(&T::LBrace) => format!("write `for {n} in {x}`: a loop needs no iterator"),
                    _ => format!("Vet has no iterators: loop with `for {} in {x}`, and do the rest in the loop", name.unwrap_or("item")),
                }
            }
            ("iter_mut", []) => {
                let i = self.free_index();
                match self.ast.exprs[base as usize].kind {
                    ExprKind::Part { base, from, to } => format!("loop over `{}..{}` and use `{}[{i}]`", self.expr_text(from), self.expr_text(to), self.expr_text(base)),
                    _ => format!("loop over `0..len({x})` and use `{x}[{i}]`"),
                }
            }
            // No list has a text as an index.
            ("get", [key]) if matches!(self.ast.exprs[*key as usize].kind, ExprKind::Text(_)) => format!("write `get({x}, {})`", self.expr_text(*key)),
            ("get", [i]) => format!("write `{x}[{0}]`, after a check that `{0}` is less than `len({x})`, or `get({x}, {0})` if `{x}` is a map", self.expr_text(*i)),
            ("get" | "getOrDefault" | "get_or", [key, other]) => {
                let (key, other) = (self.expr_text(*key), self.expr_text(*other));
                format!("write `match get({x}, {key}) {{ Option.Some {{ value }} => value, Option.None => {other} }}`")
            }
            ("has" | "contains_key" | "containsKey" | "has_key" | "ContainsKey", [key]) => format!("write `has({x}, {})`", self.expr_text(*key)),
            ("contains", [part]) => contains_in(x, self.expr_text(*part)),
            ("entry", [key]) => {
                // `m.entry(key).or_insert(0)` has the first value behind it.
                let first = match [1, 2, 3, 4].map(|n| self.peek_at(n)) {
                    [Some(T::Ident(or)), Some(T::LParen), Some(_), Some(T::RParen)] if or == "or_insert" => self.text(self.toks[self.pos + 3].span),
                    _ => "..",
                };
                let is_name = !matches!(self.ast.exprs[*key as usize].kind, ExprKind::Text(_) | ExprKind::Int(_));
                let key = self.expr_text(*key);
                let owned = if is_name { format!(" An owned key needs `copy({key})` in `insert`") } else { String::new() };
                format!("write `if !has({x}, {key}) {{ insert(edit {x}, {key}, {first}); }}`, and then change `{x}[{key}]`.{owned}").trim_end_matches('.').to_string()
            }
            ("set" | "put", [key, value]) => format!("write `insert(edit {x}, {}, {})`", self.expr_text(*key), self.expr_text(*value)),
            ("keys", []) => format!("write `for key in {x}`: a loop over a map gives its keys"),
            ("values", []) if !x.contains('(') => format!("write `for key in {x}`, and use `{x}[key]` for the value"),
            _ => return None,
        })
    }

    /// Whether `.rev()` comes next: then the fix must keep the order.
    fn is_before_rev(&self) -> bool {
        self.at(&T::Dot) && matches!(self.peek_at(1), Some(T::Ident(n)) if n == "rev") && self.peek_at(2) == Some(&T::LParen) && self.peek_at(3) == Some(&T::RParen)
    }

    /// Whether the callee is `Month.from`, or `dates.Month.try_from`, for which the type checker has the
    /// fix: only it knows the types of other files. All other names are in `bad_callee`.
    fn is_type_call(&self, callee: ExprId) -> bool {
        let ExprKind::Field { base, name } = &self.ast.exprs[callee as usize].kind else { return false };
        matches!(&self.ast.exprs[*base as usize].kind, ExprKind::Name(ty) if is_upper(ty) && (name.name == FROM || ty.contains('.') && is_of_limit(&name.name)))
    }

    /// `a.b.c` as one text. `None` if the expression is not made of names only.
    fn dotted(&self, e: ExprId) -> Option<String> {
        match &self.ast.exprs[e as usize].kind {
            ExprKind::Name(n) => Some(n.clone()),
            ExprKind::Field { base, name } => Some(format!("{}.{}", self.dotted(*base)?, name.name)),
            _ => None,
        }
    }

    /// `end=""` in a `print` of Python. It stays in the tree as `println!` does.
    fn named_argument(&mut self) -> R<ExprId> {
        let name = self.ident()?;
        self.expect(&T::Eq)?;
        let value = self.expr()?;
        let span = self.span_from(name.span.start);
        self.mk(ExprKind::Named { name, value }, span, &[value])
    }

    fn postfix(&mut self) -> R<ExprId> {
        let start = self.start();
        let e = self.primary()?;
        self.postfix_from(start, e)
    }

    /// Everything that can follow the value `e`, which begins at `start`.
    fn postfix_from(&mut self, start: u32, mut e: ExprId) -> R<ExprId> {
        loop {
            match self.peek().cloned() {
                Some(T::LParen) => {
                    let callee = match &self.ast.exprs[e as usize] {
                        Expr { kind: ExprKind::Name(n), span } => Ident { name: n.clone(), span: *span },
                        // As for `println!`, see `name`.
                        Expr { span, .. } => match self.dotted(e).filter(|n| form(n).is_some() || self.is_type_call(e)) {
                            Some(name) => Ident { name, span: *span },
                            None => return Err(self.bad_callee(e)?),
                        },
                    };
                    self.pos += 1;
                    let args = self.delimited(&T::RParen, |p| {
                        let is_named = callee.name == "print" && matches!(p.peek(), Some(T::Ident(_))) && p.peek_at(1) == Some(&T::Eq);
                        if is_named { p.named_argument() } else { p.argument() }
                    })?;
                    self.no_types_as_values(&args)?;
                    let span = self.span_from(start);
                    e = self.mk(ExprKind::Call { callee, args: args.clone() }, span, &args)?;
                }
                Some(T::LBracket) => {
                    self.nothing_after_part(e)?;
                    e = self.index_or_part(start, e)?;
                }
                Some(T::Dot) => {
                    self.nothing_after_part(e)?;
                    self.pos += 1;
                    // `error` is a keyword, so `console.error(..)` needs its own way in.
                    let is_console = self.at(&T::Error) && self.peek_at(1) == Some(&T::LParen) && self.expr_text(e) == "console";
                    let name = if is_console {
                        self.pos += 1;
                        Ident { name: "error".to_string(), span: self.toks[self.pos - 1].span }
                    } else {
                        self.ident()?
                    };
                    let span = self.span_from(start);
                    e = self.mk(ExprKind::Field { base: e, name }, span, &[e])?;
                }
                Some(T::Ident(word)) if word == "as" => {
                    let Some(T::Ident(ty)) = self.peek_at(1) else { break };
                    let x = self.expr_text(e);
                    let fix = match ty.as_str() {
                        ty if is_whole_number(ty) => Some(format!("write `Int({x})` for a value with a limit, and `to_int({x})` for a `Float`")),
                        "Float" | "f32" | "f64" | "float" | "double" => Some(format!("write `to_float({x})`")),
                        "Text" | "String" | "str" | "string" => Some(format!("write `to_text({x})`")),
                        ty if is_upper(ty) => Some(format!("write `{ty}({x})`")),
                        _ => None,
                    };
                    return Err(c001("Vet has no `as` for a value".to_string(), self.here(), fix));
                }
                Some(T::Question) => {
                    self.pos += 1;
                    let span = self.span_from(start);
                    e = self.mk(ExprKind::Try(e), span, &[e])?;
                }
                Some(T::Catch) => {
                    self.pos += 1;
                    self.expect(&T::LBrace)?;
                    let arms = self.delimited(&T::RBrace, |p| p.expr_arm())?;
                    let kids: Vec<ExprId> = std::iter::once(e).chain(arms.iter().map(|a| a.value)).collect();
                    let span = self.span_from(start);
                    e = self.mk(ExprKind::Catch { call: e, arms }, span, &kids)?;
                }
                Some(T::LBrace) => {
                    let Some((path, types)) = self.path_of(e) else { break };
                    if self.no_struct {
                        // The writer meant a literal.
                        if self.at_fields() {
                            let at = self.ast.exprs[e as usize].span;
                            return Err(c001(
                                "a struct literal here needs parentheses, because `{` starts a block".to_string(),
                                at,
                                Some("wrap the literal in parentheses: `(Name { field: value })`".to_string()),
                            ));
                        }
                        break;
                    }
                    self.pos += 1;
                    let is_some = matches!(&path[..], [ty, variant] if ty.name == "Option" && variant.name == "Some");
                    let fields = self.delimited(&T::RBrace, |p| {
                        let fstart = p.start();
                        let name = p.ident()?;
                        if matches!(p.peek(), Some(T::Comma | T::RBrace)) {
                            let mut r = p.expected(&show(&T::Colon));
                            let field = if is_some { "value" } else { &name.name };
                            r.fix = Some(format!("write `{field}: {}`", name.name));
                            return Err(r);
                        }
                        p.expect(&T::Colon)?;
                        let value = p.expr()?;
                        Ok(FieldInit { name, value, span: p.span_from(fstart) })
                    })?;
                    let kids: Vec<ExprId> = fields.iter().map(|f| f.value).collect();
                    let span = self.span_from(start);
                    e = self.mk(ExprKind::StructLit { path, args: types, fields }, span, &kids)?;
                }
                _ => break,
            }
        }
        Ok(e)
    }

    fn primary(&mut self) -> R<ExprId> {
        let start = self.start();
        let span = self.here();
        match self.peek().cloned() {
            Some(T::Int(n)) => {
                self.pos += 1;
                self.mk(ExprKind::Int(n), span, &[])
            }
            Some(T::Float(f)) => {
                self.pos += 1;
                self.mk(ExprKind::Float(f), span, &[])
            }
            Some(T::Text(s)) => {
                self.pos += 1;
                self.mk(ExprKind::Text(s), span, &[])
            }
            Some(T::True) | Some(T::False) => {
                let v = self.at(&T::True);
                self.pos += 1;
                self.mk(ExprKind::Bool(v), span, &[])
            }
            Some(T::Char(c)) => {
                self.pos += 1;
                self.mk(ExprKind::Char(c), span, &[])
            }
            Some(T::List) => self.list(),
            Some(T::Map) => self.map(),
            Some(T::LBrace) if self.at_map_in_braces() => Err(self.entries_in_braces("map")?),
            Some(T::Ident(n)) if n == "take" && self.is_value(1) => self.take(),
            // `argument` and `param` read these two words at their right places.
            Some(T::Ident(n)) if n == "edit" && self.is_value(1) => {
                self.pos += 1;
                // Without the word, the writer would get a copy whose changes nobody sees.
                match self.postfix().map(|e| (e, &self.ast.exprs[e as usize].kind)) {
                    Ok((e, ExprKind::Part { base, .. })) => {
                        let fix = format!("write `edit {}` as an argument of a call, or change `{}` by its indexes", self.expr_text(e), self.expr_text(*base));
                        Err(misplaced_edit(span, &fix))
                    }
                    _ => Err(misplaced_edit(span, "remove `edit`")),
                }
            }
            Some(T::Ident(n)) if n == "read" && self.is_value(1) => {
                let message = "`read` stands only before a parameter, and a call has no word for it";
                Err(report("C021", message.to_string(), span, Some("remove `read`".to_string())))
            }
            Some(T::Ident(n)) => self.name(n),
            Some(T::LParen) => {
                self.pos += 1;
                let saved = std::mem::replace(&mut self.no_struct, false);
                let e = self.expr()?;
                self.no_struct = saved;
                self.expect(&T::RParen)?;
                // No node for the parentheses: the shape of the tree is the grouping.
                Ok(e)
            }
            Some(T::LBracket) => {
                self.pos += 1;
                let saved = std::mem::replace(&mut self.no_struct, false);
                if self.at(&T::RBracket) {
                    return Err(c001("an array needs at least one element".to_string(), self.span_from(start), Some(EMPTY_LIST.to_string())));
                }
                let first = self.expr()?;
                let id = if self.eat(&T::Semi) {
                    let is_number = self.at_const() || matches!(self.peek(), Some(T::Int(_))) && self.peek_at(1) == Some(&T::RBracket);
                    if !is_number && !matches!(self.peek(), None | Some(T::RBracket)) {
                        let at = self.here();
                        let len = self.expr()?;
                        self.expect(&T::RBracket)?;
                        return Err(c001(ARRAY_LENGTH.to_string(), at, Some(self.right_list(&[first], Some(len)))));
                    }
                    let len = self.array_len()?;
                    self.expect(&T::RBracket)?;
                    let span = self.span_from(start);
                    self.mk(ExprKind::Repeat { elem: first, len }, span, &[first])?
                } else {
                    let mut elems = vec![first];
                    while self.eat(&T::Comma) {
                        if self.at(&T::RBracket) {
                            break;
                        }
                        elems.push(self.expr()?);
                    }
                    self.expect(&T::RBracket)?;
                    self.no_types_as_values(&elems)?;
                    let span = self.span_from(start);
                    self.mk(ExprKind::Array(elems.clone()), span, &elems)?
                };
                self.no_struct = saved;
                Ok(id)
            }
            Some(T::Match) => {
                self.pos += 1;
                let scrutinee = self.header_expr()?;
                self.expect(&T::LBrace)?;
                let arms = self.delimited(&T::RBrace, |p| p.expr_arm())?;
                let kids: Vec<ExprId> = std::iter::once(scrutinee).chain(arms.iter().map(|a| a.value)).collect();
                let span = self.span_from(start);
                self.mk(ExprKind::Match { scrutinee, arms }, span, &kids)
            }
            Some(T::Fail) => Err(c001("`fail` stands only at the start of a statement or a case".to_string(), self.here(), None)),
            _ => {
                self.no_double_colon(NamePlace::Value)?;
                Err(self.expected("an expression"))
            }
        }
    }
}

// ---------------------------------------------------------------- dump

fn ty_str(ast: &Ast, t: TypeId) -> String {
    match &ast.types[t as usize].kind {
        TypeKind::Named { name, args } => name.clone() + &args_str(ast, args),
        TypeKind::Array { elem, len } => format!("[{}; {}]", ty_str(ast, *elem), len),
        TypeKind::Run(elem) => format!("[{}]", ty_str(ast, *elem)),
    }
}

/// `<Int, Text>`, or nothing without types.
fn args_str(ast: &Ast, args: &[TypeId]) -> String {
    if args.is_empty() {
        return String::new();
    }
    format!("<{}>", args.iter().map(|t| ty_str(ast, *t)).collect::<Vec<_>>().join(", "))
}

fn param_str(ast: &Ast, p: &Param) -> String {
    let mode = if p.mode == Mode::None { String::new() } else { format!("{} ", p.mode.word()) };
    format!("({mode}{} {})", p.name.name, ty_str(ast, p.ty))
}

fn field_str(ast: &Ast, f: &FieldDecl) -> String {
    format!("({} {})", f.name.name, ty_str(ast, f.ty))
}

fn names(list: &[Ident]) -> String {
    list.iter().map(|i| i.name.as_str()).collect::<Vec<_>>().join(" ")
}

fn vpath(p: &VariantPath) -> String {
    format!("{}.{}", p.ty.name, p.variant.name)
}

fn has_names(p: &Pattern) -> bool {
    matches!(&p.kind, PatternKind::Variant { fields, .. } if !fields.is_empty())
}

fn pat_str(p: &Pattern) -> String {
    match &p.kind {
        PatternKind::Or(sides) => format!("(or {})", sides.iter().map(pat_str).collect::<Vec<_>>().join(" ")),
        PatternKind::Wildcard => "_".to_string(),
        PatternKind::Int { negative, magnitude } => format!("{}{}", if *negative { "-" } else { "" }, magnitude),
        PatternKind::Bool(b) => b.to_string(),
        PatternKind::Char(c) => format!("(char {c})"),
        PatternKind::Text(s) => format!("{s:?}"),
        PatternKind::Const(name) => name.clone(),
        PatternKind::Variant { path, fields } if fields.is_empty() => format!("({})", vpath(path)),
        PatternKind::Variant { path, fields } => {
            let field = |f: &PatternField| if f.name.name == f.field.name { f.name.name.clone() } else { format!("({} {})", f.field.name, f.name.name) };
            format!("({} {})", vpath(path), fields.iter().map(field).collect::<Vec<_>>().join(" "))
        }
    }
}

fn expr_str(ast: &Ast, id: ExprId) -> String {
    let e = |i: ExprId| expr_str(ast, i);
    let list = |ids: &[ExprId]| ids.iter().map(|i| format!(" {}", e(*i))).collect::<String>();
    let arms = |arms: &[ExprArm]| arms.iter().map(|a| format!(" (arm {} {})", pat_str(&a.pat), e(a.value))).collect::<String>();
    match &ast.exprs[id as usize].kind {
        ExprKind::Int(n) => n.to_string(),
        ExprKind::Float(f) => format!("{f:?}"),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Text(s) => format!("{s:?}"),
        ExprKind::Char(c) => format!("(char {c})"),
        ExprKind::Name(n) => n.clone(),
        ExprKind::TypedName { name, args } => name.name.clone() + &args_str(ast, args),
        ExprKind::Take(x) => format!("(take {})", e(*x)),
        ExprKind::Edit(x) => format!("(edit {})", e(*x)),
        ExprKind::Named { name, value } => format!("(named {} {})", name.name, e(*value)),
        ExprKind::Array(items) => format!("(array{})", list(items)),
        ExprKind::List { elem, items } => {
            let elem = elem.map_or(String::new(), |t| format!("<{}>", ty_str(ast, t)));
            format!("(list{elem}{})", list(items))
        }
        ExprKind::ListRepeat { elem, value, count } => {
            let elem = elem.map_or(String::new(), |t| format!("<{}>", ty_str(ast, t)));
            format!("(listrepeat{elem} {} {})", e(*value), e(*count))
        }
        ExprKind::Map { types, entries } => {
            let types = types.map_or(String::new(), |(key, value)| args_str(ast, &[key, value]));
            format!("(map{types}{})", entries.chunks(2).map(|entry| format!(" ({} {})", e(entry[0]), e(entry[1]))).collect::<String>())
        }
        ExprKind::Repeat { elem, len } => format!("(repeat {} {})", e(*elem), len),
        ExprKind::StructLit { path, args, fields } => {
            let variant = path.get(1).map_or(String::new(), |v| format!(".{}", v.name));
            let path = format!("{}{}{variant}", path[0].name, args_str(ast, args));
            let fields: String = fields.iter().map(|f| format!(" ({} {})", f.name.name, e(f.value))).collect();
            format!("(lit {path}{fields})")
        }
        ExprKind::Unary { op: UnOp::Neg, operand } => format!("(neg {})", e(*operand)),
        ExprKind::Unary { op: UnOp::Not, operand } => format!("(! {})", e(*operand)),
        ExprKind::Binary { op, lhs, rhs } => format!("({} {} {})", op.symbol(), e(*lhs), e(*rhs)),
        ExprKind::Field { base, name } => format!("(. {} {})", e(*base), name.name),
        ExprKind::Index { base, index } => format!("(idx {} {})", e(*base), e(*index)),
        ExprKind::Part { base, from, to } => format!("(part {} {} {})", e(*base), e(*from), e(*to)),
        ExprKind::Call { callee, args } => format!("(call {}{})", callee.name, list(args)),
        ExprKind::Try(x) => format!("(? {})", e(*x)),
        ExprKind::Fail(x) => format!("(fail {})", e(*x)),
        ExprKind::Catch { call, arms: a } => format!("(catch {}{})", e(*call), arms(a)),
        ExprKind::Match { scrutinee, arms: a } => format!("(match {}{})", e(*scrutinee), arms(a)),
    }
}

fn stmts_str(ast: &Ast, ids: &[StmtId]) -> String {
    ids.iter().map(|s| format!(" {}", stmt_str(ast, *s))).collect()
}

fn stmt_str(ast: &Ast, id: StmtId) -> String {
    let e = |i: ExprId| expr_str(ast, i);
    match &ast.stmts[id as usize].kind {
        StmtKind::Let { is_var, name, init } => format!("({} {} {})", if *is_var { "var" } else { "let" }, name.name, e(*init)),
        StmtKind::Assign { target, value } => format!("(assign {} {})", e(*target), e(*value)),
        StmtKind::Expr(x) => e(*x),
        StmtKind::If { cond, then, otherwise } => {
            let els = match otherwise {
                None => String::new(),
                Some(Else::Block(b)) => format!(" (else{})", stmts_str(ast, &b.stmts)),
                Some(Else::If(s)) => format!(" (else {})", stmt_str(ast, *s)),
            };
            format!("(if {} (then{}){})", e(*cond), stmts_str(ast, &then.stmts), els)
        }
        StmtKind::While { cond, body } => format!("(while {} (body{}))", e(*cond), stmts_str(ast, &body.stmts)),
        StmtKind::For { var, start, end, body } => {
            format!("(for {} {} {} (body{}))", var.name, e(*start), e(*end), stmts_str(ast, &body.stmts))
        }
        StmtKind::ForEach { var, items, body } => format!("(each {} {} (body{}))", var.name, e(*items), stmts_str(ast, &body.stmts)),
        StmtKind::Match { scrutinee, arms } => {
            let arms: String = arms
                .iter()
                .map(|a| format!(" (arm {} (body{}))", pat_str(&a.pat), stmts_str(ast, &a.body.stmts)))
                .collect();
            format!("(match {}{})", e(*scrutinee), arms)
        }
        StmtKind::Return(None) => "(return)".to_string(),
        StmtKind::Return(Some(x)) => format!("(return {})", e(*x)),
        StmtKind::Fail(x) => format!("(fail {})", e(*x)),
        StmtKind::Break => "(break)".to_string(),
        StmtKind::Continue => "(continue)".to_string(),
    }
}

fn pub_str(is_pub: bool) -> &'static str {
    if is_pub { "pub " } else { "" }
}

fn enum_str(ast: &Ast, keyword: &str, d: &EnumDecl) -> String {
    let variants: String = d
        .variants
        .iter()
        .map(|v| {
            if v.fields.is_empty() {
                format!(" {}", v.name.name)
            } else {
                format!(" ({} {})", v.name.name, v.fields.iter().map(|f| field_str(ast, f)).collect::<Vec<_>>().join(" "))
            }
        })
        .collect();
    format!("({}{keyword} {}{}{variants})\n", pub_str(d.is_pub), d.name.name, type_params_str(&d.type_params))
}

/// `<A, B>`, or nothing.
fn type_params_str(params: &[Ident]) -> String {
    let names: Vec<&str> = params.iter().map(|p| p.name.as_str()).collect();
    if names.is_empty() { String::new() } else { format!("<{}>", names.join(", ")) }
}

/// The tree as nested text without spans or comments, for tests.
pub fn dump(ast: &Ast) -> String {
    let mut out = String::new();
    for item in &ast.items {
        match item {
            Item::Struct(s) => {
                let fields: String = s.fields.iter().map(|f| format!(" {}", field_str(ast, f))).collect();
                out.push_str(&format!("({}struct {}{}{fields})\n", pub_str(s.is_pub), s.name.name, type_params_str(&s.type_params)));
            }
            Item::Const(c) => out.push_str(&format!("({}const {} {})\n", pub_str(c.is_pub), c.name.name, expr_str(ast, c.value))),
            Item::Limit(l) => out.push_str(&format!("({}type {} {} {})\n", pub_str(l.is_pub), l.name.name, ty_str(ast, l.base), expr_str(ast, l.condition))),
            Item::Use(u) => out.push_str(&format!("(use {}{})\n", u.path, u.alias.as_ref().map_or(String::new(), |a| format!(" as {a}")))),
            Item::Enum(d) => out.push_str(&enum_str(ast, "enum", d)),
            Item::Error(d) => out.push_str(&enum_str(ast, "error", d)),
            Item::Fn(f) => {
                let params = f.params.iter().map(|p| param_str(ast, p)).collect::<Vec<_>>().join(" ");
                let ret = f.ret.map_or(String::new(), |t| format!(" -> {}", ty_str(ast, t)));
                out.push_str(&format!("(fn {}{} ({params}){ret}\n", pub_str(f.is_pub), f.name.name.clone() + &type_params_str(&f.type_params)));
                for c in &f.clauses {
                    let line = match c {
                        Clause::Where { bounds, .. } => {
                            let bounds: Vec<String> = bounds.iter().map(|(name, ability)| format!("{}: {}", name.name, ability.name)).collect();
                            format!("(where {})", bounds.join(", "))
                        }
                        Clause::Effects { names: n, .. } => format!("(effects {})", names(n)),
                        Clause::Errors { names: n, .. } => format!("(errors {})", names(n)),
                        Clause::Requires { debug, expr, .. } => {
                            format!("({}requires {})", if *debug { "debug " } else { "" }, expr_str(ast, *expr))
                        }
                        Clause::Ensures { debug, expr, .. } => {
                            format!("({}ensures {})", if *debug { "debug " } else { "" }, expr_str(ast, *expr))
                        }
                        Clause::Example { expr, fails, output, .. } => {
                            let fails = fails.as_ref().map_or(String::new(), |p| format!(" fails {}", vpath(p)));
                            let texts = output.as_ref().map_or(vec![], output_texts);
                            let output: String = texts.iter().map(|t| format!(" {t}")).collect();
                            format!("(example {}{fails}{output})", expr_str(ast, *expr))
                        }
                    };
                    out.push_str(&format!("  {line}\n"));
                }
                out.push_str("  (body\n");
                for s in &f.body.stmts {
                    out.push_str(&format!("    {}\n", stmt_str(ast, *s)));
                }
                out.push_str("  )\n)\n");
            }
        }
    }
    out
}
