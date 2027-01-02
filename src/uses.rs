// `use` lines: reads the right ones from the text, and says what to write in place of the
// forms of other languages, such as `import { lex } from "./lexer";` and `mod lexer;`.
//
// Called by: `files.rs` (which files a file needs, before it is parsed), `parser.rs` (the same
// lines as items, and the reports for wrong ones), `names.rs` and `typed.rs` (new lines for a
// fix, and the file in a name such as `app.lexer.MAX`).
// Depends on: `files.rs` for `Near`, which knows what is on the disk, and `File`; `builtins.rs`
// for the names that no file can have.
//
// Constraints:
// - This reads text and not tokens. `'./lexer'` of JavaScript is an error of the lexer, and
//   the report about the whole line is the better one.
// - `header` and the parser must agree on what a right line is, so both call `right_line`.
// - A fix names a file only if it exists, because the path of another language can begin with
//   the name of a package. Without a folder (`Near::nowhere`) every file counts as there.

use crate::builtins::FUNC_NAMES;
use crate::files::{File, Near};
use crate::lexer::is_keyword;

/// `use text/words as w;`. The places are offsets in the text.
#[derive(Clone, Debug, PartialEq)]
pub struct Line {
    /// As written: `text/words`, `../common/ids`.
    pub path: String,
    pub alias: Option<String>,
    pub start: usize,
    /// Behind the `;`.
    pub end: usize,
}

impl Line {
    /// The name that stands before each name of the file.
    pub fn prefix(&self) -> &str {
        self.alias.as_deref().unwrap_or_else(|| last_part(&self.path))
    }
}

pub fn last_part(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

fn is_file_char(c: char) -> bool {
    c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_'
}

/// Whether this can stand before a `.` as the name of a file.
fn is_prefix(name: &str) -> bool {
    !name.is_empty() && name.chars().all(is_file_char) && !name.starts_with(|c: char| c.is_ascii_digit()) && !is_keyword(name) && name != "_"
}

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The word at the start of `text`, maybe empty.
fn word(text: &str) -> &str {
    &text[..text.find(|c| !is_word_char(c)).unwrap_or(text.len())]
}

/// `text` without the word and the blanks behind it. `None` if it starts with something else.
fn after_word<'t>(text: &'t str, wanted: &str) -> Option<&'t str> {
    (word(text) == wanted).then(|| text[wanted.len()..].trim_start_matches([' ', '\t']))
}

/// A name for the file `last.vet` that can stand before a `.`, when `last` itself cannot.
fn as_file(last: &str) -> String {
    if last.starts_with(|c: char| c.is_ascii_lowercase()) { format!("{last}_file") } else { format!("file_{last}") }
}

/// The end of a fix that adds `use` lines.
pub const AT_THE_TOP: &str = " at the top of the file";

/// Whether something else in the text of a file has this name. The name of a field also counts,
/// because a pattern makes a local of it.
fn is_taken(text: &str, name: &str) -> bool {
    let code = text.lines().map(|line| line.split("//").next().unwrap_or(""));
    code.flat_map(|line| line.match_indices(name).map(move |(at, _)| (&line[..at], &line[at + name.len()..]))).any(|(before, behind)| {
        !before.ends_with(|c| is_word_char(c) || matches!(c, '.' | '/')) && !behind.starts_with(|c| is_word_char(c) || matches!(c, '.' | '/')) && !behind.starts_with("::")
            || before.ends_with('/') && before.trim_start().starts_with("use ") && behind.starts_with(';')
    })
}

/// A new line for the file with the text `own`, and the name that it gives to the file `path`.
pub fn add_line(path: &str, own: &str) -> (String, String) {
    let last = last_part(path);
    let mut names = vec![last.to_string()];
    names.extend(path.rsplit('/').nth(1).filter(|folder| *folder != "..").map(|folder| format!("{folder}_{last}")));
    names.push(as_file(last));
    let is_free = |n: &String| is_prefix(n) && n != "result" && !FUNC_NAMES.contains(&n.as_str()) && !is_taken(own, n);
    let more = (2..).map(|n| format!("{}{n}", as_file(last)));
    let name = names.into_iter().chain(more).find(|n| is_free(n)).expect("one of so many names is free");
    let line = if name == last { format!("use {path};") } else { format!("use {path} as {name};") };
    (line, name)
}

/// The names at the start of the text with a `.` between them.
pub fn chain(text: &str) -> Vec<&str> {
    let mut parts = vec![word(text)];
    let mut rest = &text[parts[0].len()..];
    while let Some(behind) = rest.strip_prefix('.').filter(|b| !word(b).is_empty()) {
        parts.push(word(behind));
        rest = &behind[word(behind).len()..];
    }
    parts
}

/// A file in the wrong form of a name, such as `text.words.split` or `lexer::lex`.
pub struct InChain {
    pub prefix: String,
    /// The names behind the file.
    rest: String,
    /// The `use` line that is missing.
    pub line: Option<String>,
}

impl InChain {
    /// `first` is the first name as it was written.
    pub fn fix(&self, first: &str) -> String {
        match &self.line {
            Some(line) if self.prefix == first => format!("add `{line}`{AT_THE_TOP}"),
            _ => self.right_name(),
        }
    }

    pub fn right_name(&self) -> String {
        let more = self.line.as_ref().map_or(String::new(), |line| format!(", and add `{line}`{AT_THE_TOP}"));
        format!("write `{}.{}`{more}", self.prefix, self.rest)
    }
}

/// The file that these names mean, with at least one name behind it. `own` is the text of
/// `file`, where they stand.
pub fn file_in_chain(parts: &[&str], file: &File, own: &str) -> Option<InChain> {
    // Each way can ask the disk, and a chain of 1,500 names has a million ways: 36 seconds for a
    // text that is wrong in any case. Without the limit, generated code could stop the check.
    // shortcut: a path with more than 16 names gets no fix line
    const MOST: usize = 16;
    let ways = || (1..parts.len().min(MOST + 1)).flat_map(|end| (0..end).map(move |start| (start, end)));
    let rest = |end: usize| parts[end..].join(".");
    for (start, end) in ways() {
        let path = parts[start..end].join("/");
        if let Some(u) = file.uses.iter().find(|u| u.path == path || u.prefix == path) {
            return Some(InChain { prefix: u.prefix.clone(), rest: rest(end), line: None });
        }
    }
    let (path, end) = ways().map(|(start, end)| (parts[start..end].join("/"), end)).find(|(path, _)| path.chars().all(|c| is_file_char(c) || c == '/') && file.near.has(path))?;
    let (line, prefix) = add_line(&path, own);
    Some(InChain { prefix, rest: rest(end), line: Some(line) })
}

/// The right `use` line that begins at `start`.
pub fn right_line(text: &str, start: usize) -> Option<Line> {
    let rest = after_word(&text[start..], "use")?;
    let end = rest.find(|c| !is_file_char(c) && c != '/' && c != '.')?;
    let path = &rest[..end];
    let mut names = path;
    while let Some(more) = names.strip_prefix("../") {
        names = more;
    }
    if !names.split('/').all(|part| !part.is_empty() && !part.contains('.')) {
        return None;
    }
    let mut rest = rest[end..].trim_start_matches([' ', '\t']);
    let mut alias = None;
    if let Some(behind) = after_word(rest, "as") {
        let name = word(behind);
        alias = Some(name.to_string());
        rest = behind[name.len()..].trim_start_matches([' ', '\t']);
    }
    let rest = rest.strip_prefix(';')?;
    let line = Line { path: path.to_string(), alias, start, end: text.len() - rest.len() };
    is_prefix(line.prefix()).then_some(line)
}

/// The right `use` lines before everything else in the file.
pub fn header(text: &str) -> Vec<Line> {
    let mut lines = vec![];
    let mut at = 0;
    loop {
        at = text.len() - text[at..].trim_start().len();
        if text[at..].starts_with("//") {
            at += text[at..].find('\n').unwrap_or(text.len() - at);
            continue;
        }
        let Some(line) = right_line(text, at) else { return lines };
        at = line.end;
        lines.push(line);
    }
}

/// What is wrong with a line, and what to write.
#[derive(Debug, PartialEq)]
pub struct Wrong {
    pub message: String,
    pub fix: String,
    /// The place behind the wrong text.
    pub end: usize,
    /// The names that the writer uses for the files, so that `lexer.lex(x)` below gives no
    /// second report.
    pub prefixes: Vec<String>,
}

/// One file that a line of another language names.
#[derive(Default)]
struct Want {
    /// How many folders up.
    up: usize,
    /// Folders, a file, and maybe a name in it: only the disk tells them apart.
    parts: Vec<String>,
    /// The names that the line takes out of the file.
    items: Vec<String>,
    alias: Option<String>,
}

const ONE_LINE: &str = "a file is used with `use NAME;`, one line for each file";
const PASSES_NOTHING: &str = "a file passes on no names of another one";

/// The report for a line at `start` that begins with a word such as `use`, `mod`, `import` or
/// `from`. `None` if it is something else.
pub fn wrong_line(text: &str, start: usize, near: &Near) -> Option<Wrong> {
    let end = start + statement(&text[start..]);
    let all = text[start..end].trim_end_matches(';').trim();
    let line = without_pub(all);
    let first = word(line);
    let body = line[first.len()..].trim();
    if body.is_empty() && first == "use" {
        return Some(Wrong { message: ONE_LINE.to_string(), fix: elsewhere(None), end, prefixes: vec![] });
    }
    if body.is_empty() || body.starts_with(['=', ':', '<']) && !body.starts_with("::") {
        return None;
    }
    if first == "package" {
        let fix = "remove this line: the name of the file is enough".to_string();
        return Some(Wrong { message: "Vet has no packages".to_string(), fix, end, prefixes: vec![] });
    }
    let wants = match first {
        "mod" if body.contains('{') => {
            let name = word(body);
            let fix = format!("write what is in `{name}` into a file `{}.vet`, and `use {0};` here", snake(name));
            return Some(Wrong { message: "a module is a file".to_string(), fix, end: start + text[start..].find('{')?, prefixes: vec![name.to_string()] });
        }
        "mod" => vec![path_of(body, "::")],
        "use" | "import" | "from" if quoted(body).next().is_some() => from_quotes(body),
        "const" | "let" | "var" if body.contains("require(") => {
            let names = body.split('=').next().unwrap_or("").trim();
            let mut want = from_quotes(body);
            if let (Some(want), false) = (want.first_mut(), names.starts_with('{')) {
                want.alias = Some(names.to_string());
            }
            want
        }
        "from" => from_python(body),
        "use" | "import" => body_wants(first, body),
        _ => return None,
    };
    if wants.is_empty() || wants.iter().any(|w| w.parts.is_empty()) {
        return Some(Wrong { message: ONE_LINE.to_string(), fix: elsewhere(None), end, prefixes: vec![] });
    }
    Some(right_form(wants, all, near, end))
}

fn right_form(wants: Vec<Want>, all: &str, near: &Near, end: usize) -> Wrong {
    let (mut lines, mut then, mut prefixes, mut missing) = (vec![], vec![], vec![], None);
    let mut capital = None;
    // The path of each line with its prefix: `from .lexer import MAX, lex` is one line.
    let mut found: Vec<(String, String)> = vec![];
    for want in &wants {
        let Some((path, rest)) = find(want, near) else {
            missing = Some(if want.parts.len() == 1 && want.up == 0 { Some(snake(&want.parts[0])) } else { None });
            prefixes.extend(want.alias.clone().or(want.parts.last().cloned()));
            continue;
        };
        // `use Lexer;` with a file of that name: the path is right only after a new name.
        if want.parts.last().is_some_and(|p| *p != snake(p)) && near.has(&with_ups(want.up, &want.parts)) {
            capital = Some(format!("rename the file to `{}.vet`, and write `use {path};`", last_part(&path)));
        }
        let known = found.iter().find(|(other, _)| *other == path).map(|(_, prefix)| prefix.clone());
        let prefix = known.unwrap_or_else(|| {
            let own = last_part(&path).to_string();
            let alias = want.alias.clone().filter(|a| *a != own && is_prefix(a)).or_else(|| (!is_prefix(&own)).then(|| as_file(&own)));
            lines.push(match &alias {
                Some(alias) => format!("`use {path} as {alias};`"),
                None => format!("`use {path};`"),
            });
            let prefix = alias.unwrap_or(own);
            prefixes.push(prefix.clone());
            found.push((path.clone(), prefix.clone()));
            prefix
        });
        // `self` in `use lexer::{self, Token};` is the file.
        then.extend(rest.iter().chain(&want.items).filter(|i| !matches!(i.as_str(), "*" | "self")).map(|item| format!("`{prefix}.{item}`")));
    }
    let message = if all.starts_with("pub") {
        PASSES_NOTHING.to_string()
    } else if capital.is_some() || missing.is_none() && (all.starts_with("use") && wants.iter().all(|w| w.parts.iter().any(|p| p.contains(char::is_uppercase)) && w.items.is_empty()) && then.is_empty()) {
        "the name of a file in `use` has only small letters, digits and `_`".to_string()
    } else {
        ONE_LINE.to_string()
    };
    let fix = match (missing, capital) {
        (Some(name), _) if lines.is_empty() => elsewhere(name),
        // The line names other files too, and those are here.
        (Some(name), _) => format!("write {}, and {}", lines.join(" and "), elsewhere(name)),
        (_, Some(fix)) => fix,
        _ => {
            let mut fix = format!("write {}", lines.join(" and "));
            if lines.len() > 1 {
                fix.push_str(", each on its own line");
            }
            if !then.is_empty() {
                fix.push_str(&format!(", and then {}", then.join(" and ")));
            }
            if all.starts_with("pub") {
                fix.push_str(": each file names what it uses itself");
            }
            fix
        }
    };
    Wrong { message, fix, end, prefixes }
}

/// The fix when no such file exists. It can be a library of the other language.
fn elsewhere(name: Option<String>) -> String {
    match name {
        Some(name) if name.chars().all(is_file_char) => {
            let line = if is_prefix(&name) { format!("use {name};") } else { format!("use {name} as {};", as_file(&name)) };
            format!("write `{line}` if a file `{name}.vet` is next to this one, or remove this line: Vet has no libraries")
        }
        _ => "write `use NAME;`, with the path from this file, or remove this line if it names no file of this program".to_string(),
    }
}

/// The path of the first file that these parts can mean, and the parts that are names in it.
fn find<'w>(want: &'w Want, near: &Near) -> Option<(String, &'w [String])> {
    let n = want.parts.len();
    if !near.is_known() {
        // The last part with a capital letter is a type.
        let is_type = n > 1 && want.parts[n - 1].starts_with(char::is_uppercase);
        let end = n - usize::from(is_type);
        return Some((with_ups(want.up, &names(&want.parts[..end])), &want.parts[end..]));
    }
    for start in 0..n {
        for end in (start + 1..=n).rev() {
            let path = with_ups(want.up, &names(&want.parts[start..end]));
            if near.has(&path) || near.has(&with_ups(want.up, &want.parts[start..end])) {
                return Some((path, &want.parts[end..]));
            }
        }
    }
    None
}

fn names(parts: &[String]) -> Vec<String> {
    parts.iter().map(|p| snake(p)).collect()
}

fn with_ups(up: usize, parts: &[String]) -> String {
    "../".repeat(up) + &parts.join("/")
}

/// `WordCount` gives `word_count`.
fn snake(name: &str) -> String {
    let mut out = String::new();
    let mut was_small = false;
    for c in name.chars() {
        if c.is_uppercase() && was_small {
            out.push('_');
        }
        was_small = c.is_lowercase();
        out.extend(c.to_lowercase());
    }
    out.replace('-', "_")
}

/// The length of the statement at the start of the text: up to a `;` or the end of the line
/// outside brackets.
fn statement(text: &str) -> usize {
    let (mut open, mut quote) = (0, None);
    for (i, c) in text.char_indices() {
        match (quote, c) {
            (Some(_), '\n') => quote = None,
            (Some(q), _) if q == c => quote = None,
            (Some(_), _) => {}
            (None, '"' | '\'') => quote = Some(c),
            (None, '{' | '(') => open += 1,
            (None, '}' | ')') => open -= 1,
            (None, ';') if open <= 0 => return i + 1,
            (None, '\n') if open <= 0 => return text[..i].trim_end().len(),
            (None, '/') if open <= 0 && text[i..].starts_with("//") => return text[..i].trim_end().len(),
            _ => {}
        }
    }
    text.trim_end().len()
}

fn without_pub(line: &str) -> &str {
    let Some(rest) = after_word(line, "pub").or_else(|| after_word(line, "export")) else { return line };
    match rest.strip_prefix('(').and_then(|inside| inside.split_once(')')) {
        Some((_, rest)) => rest.trim_start(),
        None => rest,
    }
}

/// The texts between quotes.
fn quoted(line: &str) -> impl Iterator<Item = &str> {
    line.split(['"', '\'']).skip(1).step_by(2)
}

/// `a.b.c`, `crate::a::b` or `./a/b.ts`, cut at `by`.
fn path_of(path: &str, by: &str) -> Want {
    let mut want = Want::default();
    for part in path.split(by).map(str::trim) {
        match part {
            "" | "." | "crate" | "self" => {}
            ".." | "super" => want.up += 1,
            _ => want.parts.push(part.trim_start_matches('@').to_string()),
        }
    }
    want
}

/// `lex as l, Token` as the names in the file.
fn items(list: &str) -> Vec<String> {
    let names = list.split(',').map(|item| item.trim().trim_start_matches("type "));
    names.filter(|n| !n.is_empty()).map(|n| n.split_whitespace().next().unwrap_or("").to_string()).collect()
}

/// `{ lex } from "./lexer"`, `* as lx from "../lexer"`, `lx "app/lexer"` and `( "a" "b" )`.
fn from_quotes(body: &str) -> Vec<Want> {
    let mut wants: Vec<Want> = quoted(body).map(|path| {
        let path = ["vet", "ts", "tsx", "js", "mjs", "jsx", "go", "py", "rs"].iter().find_map(|end| path.strip_suffix(end)?.strip_suffix('.')).unwrap_or(path);
        path_of(path, "/")
    }).collect();
    if let [want] = &mut wants[..] {
        let before = body.split(['"', '\'']).next().unwrap_or("").trim();
        let before = before.strip_suffix("from").unwrap_or(before).trim();
        if let Some((_, inside)) = before.split_once('{') {
            want.items = items(inside.split('}').next().unwrap_or(""));
        } else if let Some(alias) = before.strip_prefix('*').and_then(|b| after_word(b.trim_start(), "as")) {
            want.alias = Some(alias.trim().to_string());
        } else if !before.is_empty() && before.chars().all(is_word_char) {
            want.alias = Some(before.to_string());
        }
    }
    wants
}

/// `..common import ids, names as n`, behind the `from`.
fn from_python(body: &str) -> Vec<Want> {
    let Some((module, list)) = body.split_once("import") else { return vec![] };
    let module = module.trim();
    let dots = module.len() - module.trim_start_matches('.').len();
    let mut want = path_of(&module[dots..], ".");
    want.up = dots.saturating_sub(1);
    let list = list.trim().trim_matches(['(', ')']);
    // `from . import lexer` names files, and so does `from ..common import ids` as a rule: `find`
    // looks at the last part first, so the name goes there when it is the only one.
    if dots > 0 {
        return list.split(',').map(str::trim).filter(|l| !l.is_empty()).map(|item| {
            let (name, alias) = with_alias(item);
            let parts = want.parts.iter().cloned().chain([name]).collect();
            Want { up: want.up, parts, items: vec![], alias }
        }).collect();
    }
    want.items = items(list);
    vec![want]
}

fn with_alias(item: &str) -> (String, Option<String>) {
    match item.split_once(" as ") {
        Some((name, alias)) => (name.trim().to_string(), Some(alias.trim().to_string())),
        None => (item.trim().to_string(), None),
    }
}

/// `use` of Rust and wrong forms of Vet, and `import` of Python and Java without quotes.
fn body_wants(first: &str, body: &str) -> Vec<Want> {
    let body = after_word(body, "static").unwrap_or(body);
    if let Some((path, group)) = body.split_once('{') {
        let want = path_of(path, "::");
        let names = items(group.trim_end().trim_end_matches('}'));
        // `use crate::{lexer, parser};` names files.
        if want.parts.is_empty() {
            return names.into_iter().map(|name| Want { up: want.up, ..path_of(&name, "::") }).collect();
        }
        return vec![Want { items: names, ..want }];
    }
    // `use lexer: MAX, Token;`
    if let (Some((path, list)), false) = (body.split_once(':'), body.contains("::")) {
        return vec![Want { items: items(list), ..path_of(path, if path.contains('/') { "/" } else { "." }) }];
    }
    body.split(',').map(str::trim).filter(|p| !p.is_empty()).map(|part| {
        let (path, alias) = with_alias(part);
        // `use text\words;`
        let path = path.replace('\\', "/");
        let by = match () {
            _ if path.contains("::") => "::",
            _ if first == "use" && path.contains('/') => "/",
            _ => ".",
        };
        let path = if by == "::" { &path } else { path.strip_suffix(".vet").unwrap_or(&path) };
        let mut want = path_of(path, by);
        if want.parts.last().is_some_and(|p| p == "*") {
            want.parts.pop();
            want.items.push("*".to_string());
            // The folder is known, but not the file.
            if first == "import" {
                want.parts.push("*".to_string());
            }
        }
        want.alias = alias;
        want
    }).collect()
}

/// The report for `pub(crate) fn f`, `export function f`, `public static int f` and the same
/// before a type. `None` if no such words begin at `start`.
pub fn wrong_pub(text: &str, start: usize) -> Option<Wrong> {
    let line = text[start..].lines().next().unwrap_or("");
    let (mut rest, mut is_pub, mut is_wrong) = (line, false, false);
    loop {
        let first = word(rest);
        match first {
            "pub" | "export" | "public" => is_pub = true,
            "default" | "static" | "private" | "protected" | "internal" | "async" | "final" => {}
            _ => break,
        }
        is_wrong |= first != "pub";
        rest = rest[first.len()..].trim_start();
        if let Some((_, behind)) = rest.strip_prefix('(').filter(|_| first == "pub").and_then(|inside| inside.split_once(')')) {
            is_wrong = true;
            rest = behind.trim_start();
        }
    }
    if !is_wrong {
        return None;
    }
    // `export * from "./lexer";` and `export { lex } from "./lexer";`
    if rest.starts_with(['*', '{']) {
        let end = start + statement(&text[start..]);
        let fix = "remove this line: each file names what it uses itself".to_string();
        return Some(Wrong { message: PASSES_NOTHING.to_string(), fix, end, prefixes: vec![] });
    }
    let first = word(rest);
    let behind = rest[first.len()..].trim_start();
    let named = |kind: &str| Some((kind.to_string(), word(behind), behind));
    let (kind, name, at) = match first {
        "fn" | "function" | "func" | "def" => named("fn"),
        "struct" | "enum" | "error" | "const" => named(first),
        "type" if behind.contains('=') && !behind.contains('{') => named("type"),
        "class" | "interface" | "type" | "record" => named("struct"),
        // `int f(` of Java and C#.
        _ => {
            let before = rest[..rest.find('(')?].trim_end();
            let from = before.rfind(|c| !is_word_char(c)).map_or(0, |i| i + 1);
            Some(("fn".to_string(), &before[from..], &rest[from..]))
        }
    }?;
    if name.is_empty() {
        return None;
    }
    let end = start + (line.len() - at.len()) + name.len();
    let word = if is_pub { "pub " } else { "" };
    let message = "`pub` alone makes a name visible to other files".to_string();
    Some(Wrong { message, fix: format!("write `{word}{kind} {name}`"), end, prefixes: vec![] })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn right_lines_have_a_path_and_a_prefix() {
        let line = |text| right_line(text, 0).map(|l| (l.path.clone(), l.prefix().to_string(), l.end));
        let of = |path: &str, prefix: &str, end| Some((path.to_string(), prefix.to_string(), end));
        assert_eq!(line("use lexer;"), of("lexer", "lexer", 10));
        assert_eq!(line("use  text/words ; // why"), of("text/words", "words", 17));
        assert_eq!(line("use ../../common/ids as i;"), of("../../common/ids", "i", 26));
        for wrong in ["use lexer", "use Lexer;", "use lexer.vet;", "use ./lexer;", "use a//b;", "use /a;", "use ..;", "use a/../b;", "use error;", "use 2d;", "use lexer as Lx;", "use lexer as;", "used lexer;", "use a, b;", "use lexer\n;"] {
            assert_eq!(line(wrong), None, "{wrong}");
        }
        // A word of the language is no prefix, but it can be a file.
        assert_eq!(line("use error as errors_of;"), of("error", "errors_of", 23));
    }

    #[test]
    fn the_header_ends_at_the_first_other_thing() {
        let text = "// about\n\nuse a; // one\nuse b/c as d;\n\n// f\nfn f() { }\nuse e;\n";
        let lines = header(text);
        assert_eq!(lines.iter().map(Line::prefix).collect::<Vec<_>>(), ["a", "d"]);
        assert_eq!(&text[lines[1].start..lines[1].end], "use b/c as d;");
        assert!(header("").is_empty() && header("// only this").is_empty());
    }
}
