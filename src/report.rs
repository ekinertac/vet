// Reports: the one shape every compile error, runtime bug and note takes, with
// text and JSON output. Format is fixed by "Reports" in docs/design.md.
//
// Called by: every stage that returns an error, `verify.rs` for runtime bugs, and
// the CLI that prints.
// Depends on: `lexer.rs` for `Span` and `Source`, `typed.rs` for the functions of a place.
//
// Constraints:
// - No report holds the number of a line. A place is a `Span` or, inside a message or a fix, a
//   `line_mark`, and only printing makes a line of it. So a report that `vet check` remembers
//   stays right when lines are added above its function (`Kept`).
// - `func` is the bare function name; text output prints `target`, so the reader
//   can copy it into a command. The file comes from the place, so no report holds one.
// - Text output has no trailing blank line; each report ends with one `\n`.
// - JSON is a single line with a fixed field order. Missing optional fields
//   are `null`, so a reader never has to test for a missing key.
// - No JSON library: the crate has no outside dependencies.

use crate::lexer::{Source, Span};
use crate::typed::Program;
use std::borrow::Cow;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

impl Severity {
    fn word(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Created {
    At { func: String, span: Span },
    /// A generated input of this function, whose name stands at `at`: its file is the one of
    /// the function.
    Input { func: String, at: Span },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stream {
    Out,
    Error,
}

/// One line that the program wrote, next to the line that its `example` expects. Both are
/// literals or `(no more output)`, and `output.rs` has cut them.
#[derive(Clone, Debug, PartialEq)]
pub struct OutputLine {
    pub stream: Stream,
    /// From 1.
    pub line: usize,
    pub found: String,
    /// `None` if the example does not state this output.
    pub expected: Option<String>,
    /// The two outputs are equal except for one `\n` at the end. Only the `fix` uses it.
    pub is_only_end: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    pub code: &'static str,
    pub severity: Severity,
    pub message: String,
    pub at: Span,
    pub func: Option<String>,
    pub values: Vec<(String, String)>,
    /// The types that a checked function with type parameters had.
    pub types: Option<String>,
    pub created: Option<Created>,
    /// Only for an `example` with `prints` or `prints_error`.
    pub output: Vec<OutputLine>,
    pub blame: Option<String>,
    pub fix: Option<String>,
    pub replay: Option<String>,
}

/// Stands for the number of the line at this place, in a message or a fix. Printing puts the
/// number there. It is the place between two `\r`: a `\r` without a `\n` is an error in Vet,
/// so no name or piece of source in a report can look like this.
pub fn line_mark(at: u32) -> String {
    format!("\r{at}\r")
}

/// The text with something else for each mark, given its place.
fn with_marks(text: &str, new: &mut dyn FnMut(u32) -> String) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((before, behind)) = rest.split_once('\r') {
        out.push_str(before);
        let mark = behind.split_once('\r').and_then(|(at, rest)| Some((at.parse().ok()?, rest)));
        match mark {
            Some((at, behind)) => {
                out.push_str(&new(at));
                rest = behind;
            }
            None => {
                out.push('\r');
                rest = behind;
            }
        }
    }
    out + rest
}

/// A report whose places are functions and distances from their names, so it stays right when
/// the source above them changes. `verify.rs` makes one of each report that a run gives, and
/// the text gets its numbers of lines only when `to_text` or `to_json` prints it.
#[derive(Debug)]
pub struct Kept {
    /// Each place in it is a distance, also in the marks.
    pub(crate) report: Report,
    /// The function of each place, in the order of `Report::move_places`: `Program::full_name`,
    /// because two files can have functions with one name.
    pub(crate) funcs: Vec<String>,
}

impl Kept {
    /// Each place of the report must be in a function, as the place of every run is.
    pub fn new(mut report: Report, p: &Program) -> Kept {
        let mut funcs = vec![];
        report.move_places(&mut |at| {
            let func = &p.funcs[p.function_at(Span { start: at.start, end: at.start }).expect("a place in a function") as usize];
            funcs.push(p.full_name(func).into_owned());
            at.start - func.span.start
        });
        Kept { report, funcs }
    }

    /// The report for a source where the functions start at `starts`. `None` if one is gone.
    pub fn report(self, starts: &HashMap<Cow<str>, u32>) -> Option<Report> {
        let starts: Vec<u32> = self.funcs.iter().map(|f| starts.get(f.as_str()).copied()).collect::<Option<_>>()?;
        let (mut report, mut starts) = (self.report, starts.into_iter());
        report.move_places(&mut |at| at.start + starts.next().expect("one for each place"));
        Some(report)
    }

    /// Whether `report` gives a report with all its places inside a source of `size` bytes. Only
    /// a damaged one does not. Every place stays as it is.
    pub(crate) fn fits(&mut self, starts: &HashMap<Cow<str>, u32>, size: u32) -> bool {
        let (mut funcs, mut fits) = (self.funcs.iter(), true);
        self.report.move_places(&mut |at| {
            let start = funcs.next().and_then(|f| starts.get(f.as_str()));
            fits &= at.start <= at.end && start.and_then(|start| start.checked_add(at.end)).is_some_and(|end| end <= size);
            at.start
        });
        fits && funcs.next().is_none()
    }
}

impl Report {
    /// Gives each place to `new`, which returns its new start: `at`, `created`, and the marks in
    /// the message and the fix.
    fn move_places(&mut self, new: &mut dyn FnMut(Span) -> u32) {
        let mut move_span = |span: &mut Span| {
            let start = new(*span);
            // `fits` also gives damaged places, where the end can be before the start.
            *span = Span { start, end: start + span.end.saturating_sub(span.start) };
        };
        move_span(&mut self.at);
        if let Some(Created::At { span, .. } | Created::Input { at: span, .. }) = &mut self.created {
            move_span(span);
        }
        for text in [Some(&mut self.message), self.fix.as_mut()].into_iter().flatten() {
            *text = with_marks(text, &mut |at| line_mark(new(Span { start: at, end: at })));
        }
    }

    /// A compile error: only a code, a message, a place and maybe a fix.
    pub fn error(code: &'static str, message: String, at: Span, fix: Option<String>) -> Report {
        Report {
            code,
            severity: Severity::Error,
            message,
            at,
            func: None,
            values: vec![],
            types: None,
            created: None,
            output: vec![],
            blame: None,
            fix,
            replay: None,
        }
    }
}

/// What the user types after `vet check` for a function: `dir/report.build` for
/// `build` in `dir/report.vet`.
pub fn target(file: &str, func: Option<&str>) -> String {
    let path = file.strip_suffix(".vet").unwrap_or(file);
    match func {
        // `report.vet` would be the whole file, so this one needs the full name.
        Some("vet") => format!("{file}.vet"),
        Some(f) => format!("{path}.{f}"),
        None => path.to_string(),
    }
}

/// The text of a report at `from` with the number of the line for each mark. A line of another
/// file gets the name of the file.
pub fn lines(text: &str, from: Span, src: &Source) -> String {
    with_marks(text, &mut |at| {
        let (line, file) = (src.line_col(at).0, src.name_at(at));
        if file == src.name_at(from.start) { line.to_string() } else { format!("{line} in {file}") }
    })
}

fn place(src: &Source, at: Span, func: Option<&str>) -> String {
    target(src.name_at(at.start), func)
}

fn span_text(src: &Source, span: Span) -> &str {
    let end = (span.end as usize).min(src.text.len());
    let start = (span.start as usize).min(end);
    src.text.get(start..end).unwrap_or("")
}

/// The whole source line of an origin, trimmed, without `let `/`var ` and `;`.
fn origin_text(src: &Source, span: Span) -> String {
    let t = src.line_at(span.start).trim();
    let t = t.strip_prefix("let ").or_else(|| t.strip_prefix("var ")).unwrap_or(t);
    t.strip_suffix(';').unwrap_or(t).trim().to_string()
}

/// A hidden character as text. Vet has no such escape, and a report shows a real
/// backslash of a value as `\\`, so nobody takes one for the other.
/// `vet_err_quoted` in the C runtime writes the same.
pub(crate) fn control_text(c: char) -> String {
    format!("\\u{{{:x}}}", c as u32)
}

/// The first and the last of the characters that nobody can see, or that a terminal obeys:
/// control characters, characters without width, spaces other than the usual one, and those
/// that change the direction of text. They are `Default_Ignorable_Code_Point` and
/// `White_Space` of Unicode, the marks U+FFF9 to U+FFFB and the blank of Braille.
/// `vet_hidden` in the C runtime has the same numbers, because both write the same reports.
const HIDDEN: [(u32, u32); 22] = [
    (0, 0x1F), (0x7F, 0xA0), (0xAD, 0xAD), (0x34F, 0x34F), (0x61C, 0x61C), (0x115F, 0x1160), (0x1680, 0x1680),
    (0x17B4, 0x17B5), (0x180B, 0x180F), (0x2000, 0x200F), (0x2028, 0x202F), (0x205F, 0x206F), (0x2800, 0x2800),
    (0x3000, 0x3000), (0x3164, 0x3164), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFA0, 0xFFA0), (0xFFF0, 0xFFFB),
    (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A), (0xE0000, 0xE0FFF),
];

fn is_hidden(c: char) -> bool {
    HIDDEN.iter().any(|(first, last)| (*first..=*last).contains(&(c as u32)))
}

/// The text with each hidden character as a number. A literal or comment in the source can
/// hold them, and two texts that differ must not look equal. Line ends and tabs stay.
pub(crate) fn visible(text: &str) -> String {
    // Nearly every text, and a large program has a hundred thousand of them.
    if text.bytes().all(|b| matches!(b, b' '..=b'~' | b'\n' | b'\t')) {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if is_hidden(c) && c != '\n' && c != '\t' {
            out.push_str(&control_text(c));
        } else {
            out.push(c);
        }
    }
    out
}

pub fn to_text(report: &Report, src: &Source) -> String {
    to_text_at(report, src, &src.line_col(report.at.start).0.to_string())
}

/// `to_text` with this text as the number of the line. A quick build knows the number only
/// when the program runs.
pub(crate) fn to_text_at(report: &Report, src: &Source, line: &str) -> String {
    let mut out = format!("{} {}: {}\n", report.severity.word(), report.code, lines(&report.message, report.at, src));
    let place_at = place(src, report.at, report.func.as_deref());
    // Only the first line of the span: a multi-line call would break the layout.
    let at_text = span_text(src, report.at).lines().next().unwrap_or("").trim_end();
    if at_text.is_empty() {
        out.push_str(&format!("  at        {}, line {}\n", place_at, line));
    } else {
        out.push_str(&format!("  at        {}, line {}: {}\n", place_at, line, at_text));
    }
    for (name, value) in &report.values {
        out.push_str(&format!("  value     {name} = {value}\n"));
    }
    if let Some(types) = &report.types {
        out.push_str(&format!("  types     {types}\n"));
    }
    match &report.created {
        Some(Created::At { func, span }) => {
            let (cline, _) = src.line_col(span.start);
            out.push_str(&format!(
                "  created   {}, line {}: {}\n",
                place(src, *span, Some(func)),
                cline,
                origin_text(src, *span)
            ));
        }
        Some(Created::Input { func, at }) => {
            out.push_str(&format!("  created   {}, generated input\n", place(src, *at, Some(func))));
        }
        None => {}
    }
    for line in &report.output {
        let label = match line.stream {
            Stream::Out => format!("line {}", line.line),
            Stream::Error => format!("stderr {}", line.line),
        };
        out.push_str(&format!("  {label:<9} {}\n", line.found));
        if let Some(expected) = &line.expected {
            out.push_str(&format!("  expected  {expected}\n"));
        }
    }
    let fix = report.fix.as_ref().map(|fix| lines(fix, report.at, src));
    for (label, field) in [("blame", &report.blame), ("fix", &fix), ("replay", &report.replay)] {
        if let Some(v) = field {
            out.push_str(&format!("  {label:<10}{v}\n"));
        }
    }
    visible(&out)
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            // JSON needs this only below 0x20. The others are for a terminal and a reader.
            c if is_hidden(c) => c.encode_utf16(&mut [0; 2]).iter().for_each(|unit| out.push_str(&format!("\\u{unit:04x}"))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn json_opt(s: &Option<String>) -> String {
    s.as_deref().map_or("null".to_string(), json_str)
}

pub fn to_json(report: &Report, src: &Source) -> String {
    let (line, column) = src.line_col(report.at.start);
    let values: Vec<String> = report.values.iter().map(|(k, v)| format!("{}:{}", json_str(k), json_str(v))).collect();
    let created = match &report.created {
        None => "null".to_string(),
        Some(Created::At { func, span }) => {
            let (l, c) = src.line_col(span.start);
            format!(
                "{{\"kind\":\"at\",\"file\":{},\"func\":{},\"line\":{},\"column\":{},\"text\":{}}}",
                json_str(src.name_at(span.start)),
                json_str(func),
                l,
                c,
                json_str(&origin_text(src, *span))
            )
        }
        Some(Created::Input { func, at }) => format!("{{\"kind\":\"input\",\"file\":{},\"func\":{}}}", json_str(src.name_at(at.start)), json_str(func)),
    };
    let output: Vec<String> = report.output.iter().map(|l| {
        let stream = if l.stream == Stream::Out { "stdout" } else { "stderr" };
        format!("{{\"stream\":\"{stream}\",\"line\":{},\"found\":{},\"expected\":{}}}", l.line, json_str(&l.found), json_opt(&l.expected))
    }).collect();
    format!(
        "{{\"code\":{},\"severity\":{},\"message\":{},\"file\":{},\"line\":{},\"column\":{},\"func\":{},\"values\":{{{}}},\"types\":{},\"created\":{},\"output\":{},\"blame\":{},\"fix\":{},\"replay\":{}}}\n",
        json_str(report.code),
        json_str(report.severity.word()),
        json_str(&lines(&report.message, report.at, src)),
        json_str(src.name_at(report.at.start)),
        line,
        column,
        json_opt(&report.func),
        values.join(","),
        json_opt(&report.types),
        created,
        if output.is_empty() { "null".to_string() } else { format!("[{}]", output.join(",")) },
        json_opt(&report.blame),
        json_opt(&report.fix.as_ref().map(|fix| lines(fix, report.at, src))),
        json_opt(&report.replay),
    )
}
