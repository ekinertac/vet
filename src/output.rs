// Compares what `main` wrote in an `example` with the texts after `prints` and
// `prints_error`, and makes the lines of R014 that show the difference.
//
// Called by: `interp.rs`, when an example with such a text has ended normally or has no steps
// left.
// Depends on: `ast.rs` (`Output`), `report.rs` (`OutputLine`), and `value.rs` for literals.
//
// Constraints:
// - The texts are equal only if each byte is. There is no pattern and no ignored space.
// - A report shows one line of each output and never all of it. The expected text must come
//   from the requirement, and a complete new output would invite the reader to paste it.
// - A line is shown as a literal, so a tab, a space at the end and a missing `\n` can be
//   seen. A long line is cut around the first difference, at the same place on both sides.
//   `report.rs` shows the hidden characters of the whole report as numbers.

use crate::ast::Output;
use crate::report::{OutputLine, Stream};
use crate::value::quoted_text;

/// How many characters stand before the first difference in a cut line, and the length from
/// which a line is cut in front.
const BEFORE: usize = 20;
const LONG: usize = 60;

/// The first line that differs in each output that the example states. Empty if both are right.
pub fn differences(output: &Output, out: &str, errors: &str) -> Vec<OutputLine> {
    let mut lines = vec![];
    if let Some(expected) = &output.prints {
        lines.extend(difference(Stream::Out, out, expected));
    }
    if let Some(expected) = &output.prints_error {
        lines.extend(difference(Stream::Error, errors, expected));
    }
    lines
}

/// The same for a run that was stopped. More output can follow, but it cannot repair a wrong
/// start. An output that is a right start is no difference.
pub fn wrong_starts(output: &Output, out: &str, errors: &str) -> Vec<OutputLine> {
    let mut lines = differences(output, out, errors);
    lines.retain(|line| {
        let (expected, found) = if line.stream == Stream::Out { (&output.prints, out) } else { (&output.prints_error, errors) };
        expected.as_ref().is_some_and(|text| !text.starts_with(found))
    });
    for line in &mut lines {
        // Nobody knows the end.
        line.is_only_end = false;
    }
    lines
}

/// The start of the standard error if the example does not state it. A program that fails
/// says there why.
pub fn first_error(output: &Output, errors: &str) -> Option<OutputLine> {
    if output.prints_error.is_some() {
        return None;
    }
    let line = errors.split_inclusive('\n').next()?;
    Some(OutputLine { stream: Stream::Error, line: 1, found: shown(line, 0), expected: None, is_only_end: false })
}

fn difference(stream: Stream, found: &str, expected: &str) -> Option<OutputLine> {
    let (mut left, mut right) = (found.split_inclusive('\n'), expected.split_inclusive('\n'));
    let mut line = 0;
    loop {
        line += 1;
        let (a, b) = (left.next(), right.next());
        if a.is_none() && b.is_none() {
            return None;
        }
        if a == b {
            continue;
        }
        let from = cut(a.unwrap_or(""), b.unwrap_or(""));
        let side = |text: Option<&str>| text.map_or("(no more output)".to_string(), |t| shown(t, from));
        let is_only_end = found.strip_suffix('\n') == Some(expected) || expected.strip_suffix('\n') == Some(found);
        return Some(OutputLine { stream, line, found: side(a), expected: Some(side(b)), is_only_end });
    }
}

/// The number of characters to leave out in front of two different lines.
fn cut(a: &str, b: &str) -> usize {
    let same = a.chars().zip(b.chars()).take_while(|(a, b)| a == b).count();
    let is_long = |t: &str| t.chars().nth(LONG).is_some();
    if (is_long(a) || is_long(b)) && same > 2 * BEFORE { same - BEFORE } else { 0 }
}

/// The line as a literal without its first `from` characters. `quoted_text` cuts the end.
fn shown(line: &str, from: usize) -> String {
    let start = line.char_indices().nth(from).map_or(line.len(), |(i, _)| i);
    let before = if start > 0 { format!("(after {start} bytes) ") } else { String::new() };
    before + &quoted_text(&line[start..])
}
