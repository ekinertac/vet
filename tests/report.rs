// Tests for report output: the exact R012 text block from the design spec,
// and the JSON form. Calls `vet::report`; depends on `vet::lexer::Source`.

use vet::lexer::{Source, Span};
use vet::report::{to_json, to_text, Created, Report, Severity};

const TEXT: &str = "\
fn build() {
  let found = 5;
  let skipped = 5;
  let count = found - skipped;
  let avg = average(total, count);
}
";

fn span_of(text: &str, needle: &str) -> Span {
    let start = text.find(needle).unwrap() as u32;
    Span { start, end: start + needle.len() as u32 }
}

fn r012() -> (Report, Source) {
    let src = Source::new("report.vet", TEXT);
    let report = Report {
        code: "R012",
        severity: Severity::Error,
        message: "contract broken: count > 0".into(),
        at: span_of(TEXT, "average(total, count)"),
        func: Some("build".into()),
        values: vec![("count".into(), "0".into())],
        created: Some(Created::At { func: "build".into(), span: span_of(TEXT, "found - skipped") }),
        blame: Some("caller".into()),
        fix: Some("check count before the call".into()),
        replay: Some("vet check report.build --replay r1_8f2c".into()),
    };
    (report, src)
}

#[test]
fn text_matches_spec() {
    let (report, src) = r012();
    let want = "\
error R012: contract broken: count > 0
  at        report.build, line 5: average(total, count)
  value     count = 0
  created   report.build, line 4: count = found - skipped
  blame     caller
  fix       check count before the call
  replay    vet check report.build --replay r1_8f2c
";
    assert_eq!(to_text(&report, &src), want);
}

#[test]
fn text_omits_missing_fields() {
    let src = Source::new("a.vet", "let a = #;\n");
    let report = Report {
        code: "C001",
        severity: Severity::Error,
        message: "unexpected character".into(),
        at: Span { start: 8, end: 9 },
        func: None,
        values: vec![],
        created: None,
        blame: None,
        fix: None,
        replay: None,
    };
    assert_eq!(to_text(&report, &src), "error C001: unexpected character\n  at        a, line 1: #\n");
}

#[test]
fn created_input_text() {
    let (mut report, src) = r012();
    report.created = Some(Created::Input { func: "build".into() });
    assert!(to_text(&report, &src).contains("  created   report.build, generated input\n"));
}

/// Tiny JSON reader, enough to prove the output is valid JSON. The crate
/// has no outside dependencies, so the test brings its own.
mod json {
    #[derive(Debug, PartialEq)]
    pub enum J {
        Null,
        Num(f64),
        Str(String),
        Obj(Vec<(String, J)>),
    }
    impl J {
        pub fn get(&self, k: &str) -> &J {
            match self {
                J::Obj(v) => &v.iter().find(|(n, _)| n == k).unwrap_or_else(|| panic!("missing {k}")).1,
                _ => panic!("not an object"),
            }
        }
    }
    pub fn parse(s: &str) -> J {
        let b: Vec<char> = s.chars().collect();
        let mut i = 0;
        let v = value(&b, &mut i);
        ws(&b, &mut i);
        assert_eq!(i, b.len(), "trailing text");
        v
    }
    fn ws(b: &[char], i: &mut usize) {
        while *i < b.len() && b[*i].is_whitespace() {
            *i += 1;
        }
    }
    fn value(b: &[char], i: &mut usize) -> J {
        ws(b, i);
        match b[*i] {
            '{' => {
                *i += 1;
                let mut out = vec![];
                loop {
                    ws(b, i);
                    if b[*i] == '}' {
                        *i += 1;
                        return J::Obj(out);
                    }
                    if b[*i] == ',' {
                        *i += 1;
                        ws(b, i);
                    }
                    let k = string(b, i);
                    ws(b, i);
                    assert_eq!(b[*i], ':');
                    *i += 1;
                    out.push((k, value(b, i)));
                }
            }
            '"' => J::Str(string(b, i)),
            'n' => {
                *i += 4;
                J::Null
            }
            _ => {
                let st = *i;
                while *i < b.len() && (b[*i].is_ascii_digit() || b[*i] == '-') {
                    *i += 1;
                }
                J::Num(b[st..*i].iter().collect::<String>().parse().unwrap())
            }
        }
    }
    fn string(b: &[char], i: &mut usize) -> String {
        assert_eq!(b[*i], '"');
        *i += 1;
        let mut s = String::new();
        loop {
            let c = b[*i];
            *i += 1;
            match c {
                '"' => return s,
                '\\' => {
                    let e = b[*i];
                    *i += 1;
                    match e {
                        'n' => s.push('\n'),
                        't' => s.push('\t'),
                        'r' => s.push('\r'),
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        'u' => {
                            let h: String = b[*i..*i + 4].iter().collect();
                            *i += 4;
                            s.push(char::from_u32(u32::from_str_radix(&h, 16).unwrap()).unwrap());
                        }
                        _ => panic!("bad escape"),
                    }
                }
                c => {
                    assert!(c >= ' ', "raw control character in JSON string");
                    s.push(c)
                }
            }
        }
    }
}

#[test]
fn json_escapes_quotes() {
    let (mut report, src) = r012();
    report.message = "say \"hi\"\nthen \\ go".into();
    let out = to_json(&report, &src);
    assert!(!out.trim_end().contains('\n'), "one line");
    let j = json::parse(&out);
    for k in ["code", "severity", "message", "file", "line", "column", "func", "values", "created", "blame", "fix", "replay"] {
        j.get(k);
    }
    assert_eq!(j.get("message"), &json::J::Str("say \"hi\"\nthen \\ go".into()));
    assert_eq!(j.get("code"), &json::J::Str("R012".into()));
    assert_eq!(j.get("severity"), &json::J::Str("error".into()));
    assert_eq!(j.get("file"), &json::J::Str("report.vet".into()));
    assert_eq!(j.get("line"), &json::J::Num(5.0));
    assert_eq!(j.get("column"), &json::J::Num(13.0));
    assert_eq!(j.get("values").get("count"), &json::J::Str("0".into()));
    assert_eq!(j.get("created").get("line"), &json::J::Num(4.0));
}

#[test]
fn json_nulls_for_missing_fields() {
    let (mut report, src) = r012();
    report.func = None;
    report.created = None;
    report.blame = None;
    report.fix = None;
    report.replay = None;
    let j = json::parse(&to_json(&report, &src));
    for k in ["func", "created", "blame", "fix", "replay"] {
        assert_eq!(j.get(k), &json::J::Null);
    }
}
