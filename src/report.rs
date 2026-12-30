// Reports: the one shape every compile error, runtime bug and note takes, with
// text and JSON output. Format is fixed by "Reports" in docs/design.md.
//
// Called by: every stage that returns an error, `verify.rs` for runtime bugs, and
// the CLI that prints.
// Depends on: `lexer.rs` for `Span` and `Source`.
//
// Constraints:
// - `func` is the bare function name; text output prints `target`, so the reader
//   can copy it into a command.
// - Text output has no trailing blank line; each report ends with one `\n`.
// - JSON is a single line with a fixed field order. Missing optional fields
//   are `null`, so a reader never has to test for a missing key.
// - No JSON library: the crate has no outside dependencies.

use crate::lexer::{Source, Span};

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
    Input { func: String },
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

impl Report {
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

fn place(src: &Source, func: Option<&str>) -> String {
    target(&src.name, func)
}

fn span_text(src: &Source, span: Span) -> &str {
    let end = (span.end as usize).min(src.text.len());
    let start = (span.start as usize).min(end);
    src.text.get(start..end).unwrap_or("")
}

/// The whole source line of an origin, trimmed, without `let `/`var ` and `;`.
fn origin_text(src: &Source, span: Span) -> String {
    let (line, _) = src.line_col(span.start);
    let t = src.line_text(line).trim();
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
    let mut out = format!("{} {}: {}\n", report.severity.word(), report.code, report.message);
    let place_at = place(src, report.func.as_deref());
    let (line, _) = src.line_col(report.at.start);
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
                place(src, Some(func)),
                cline,
                origin_text(src, *span)
            ));
        }
        Some(Created::Input { func }) => {
            out.push_str(&format!("  created   {}, generated input\n", place(src, Some(func))));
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
    for (label, field) in [("blame", &report.blame), ("fix", &report.fix), ("replay", &report.replay)] {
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
                "{{\"kind\":\"at\",\"func\":{},\"line\":{},\"column\":{},\"text\":{}}}",
                json_str(func),
                l,
                c,
                json_str(&origin_text(src, *span))
            )
        }
        Some(Created::Input { func }) => format!("{{\"kind\":\"input\",\"func\":{}}}", json_str(func)),
    };
    let output: Vec<String> = report.output.iter().map(|l| {
        let stream = if l.stream == Stream::Out { "stdout" } else { "stderr" };
        format!("{{\"stream\":\"{stream}\",\"line\":{},\"found\":{},\"expected\":{}}}", l.line, json_str(&l.found), json_opt(&l.expected))
    }).collect();
    format!(
        "{{\"code\":{},\"severity\":{},\"message\":{},\"file\":{},\"line\":{},\"column\":{},\"func\":{},\"values\":{{{}}},\"types\":{},\"created\":{},\"output\":{},\"blame\":{},\"fix\":{},\"replay\":{}}}\n",
        json_str(report.code),
        json_str(report.severity.word()),
        json_str(&report.message),
        json_str(&src.name),
        line,
        column,
        json_opt(&report.func),
        values.join(","),
        json_opt(&report.types),
        created,
        if output.is_empty() { "null".to_string() } else { format!("[{}]", output.join(",")) },
        json_opt(&report.blame),
        json_opt(&report.fix),
        json_opt(&report.replay),
    )
}
