// Tests for the lexer: token kinds, spans, comments and the C001 error.
// Also the line ends and the byte order mark of a file.
// Calls `vet::lexer::lex`; depends on nothing else in the crate but `Report`.

use vet::lexer::{lex, Lexed, Source, Span, TokenKind as T};
use vet::report::Report;

fn lexed(text: &str) -> Lexed {
    let lexed = lex(&Source::new("t.vet", text));
    assert_eq!(lexed.error, None, "{text:?}");
    lexed
}

fn kinds(text: &str) -> Vec<T> {
    lexed(text).tokens.into_iter().map(|t| t.kind).collect()
}

#[test]
fn lexes_function_header() {
    assert_eq!(
        kinds("pub fn f(a: Int) -> Int"),
        vec![
            T::Pub,
            T::Fn,
            T::Ident("f".into()),
            T::LParen,
            T::Ident("a".into()),
            T::Colon,
            T::Ident("Int".into()),
            T::RParen,
            T::Arrow,
            T::Ident("Int".into()),
        ]
    );
}

#[test]
fn range_is_not_float() {
    assert_eq!(kinds("0..5"), vec![T::Int(0), T::DotDot, T::Int(5)]);
}

#[test]
fn floats_and_big_int() {
    assert_eq!(kinds("2.5"), vec![T::Float(2.5)]);
    assert_eq!(kinds("9223372036854775808"), vec![T::Int(9223372036854775808)]);
    assert_eq!(kinds("a.b"), vec![T::Ident("a".into()), T::Dot, T::Ident("b".into())]);
}

#[test]
fn operators_and_text() {
    assert_eq!(
        kinds("=> == != <= >= && || ? ! = < > % _"),
        vec![
            T::FatArrow, T::EqEq, T::NotEq, T::Le, T::Ge, T::AndAnd, T::OrOr,
            T::Question, T::Bang, T::Eq, T::Lt, T::Gt, T::Percent, T::Underscore,
        ]
    );
    assert_eq!(kinds(r#""a\"b\n""#), vec![T::Text("a\"b\n".into())]);
}

#[test]
fn keeps_comments() {
    let lexed = lexed("let a = 1; // note\nlet b = 2;");
    assert_eq!(lexed.comments.len(), 1);
    assert_eq!(lexed.comments[0].span, Span { start: 11, end: 18 });
    assert_eq!(lexed.comments[0].text, "// note");
    assert_eq!(lexed.tokens.len(), 10);
}

#[test]
fn crlf_equals_lf() {
    let lf = kinds("let a = 1; // c\nlet b = 2;\n");
    let crlf = kinds("let a = 1; // c\r\nlet b = 2;\r\n");
    assert_eq!(lf, crlf);
    assert_eq!(lexed("// c\r\n").comments[0].text, "// c");
}

/// The error that stopped the lexer.
fn error(text: &str) -> Report {
    lex(&Source::new("t.vet", text)).error.unwrap_or_else(|| panic!("no error in {text:?}"))
}

#[test]
fn bad_character_is_c001() {
    let report = error("let a = #;");
    assert_eq!(report.code, "C001");
    assert_eq!(report.at, Span { start: 8, end: 9 });
}

#[test]
fn tokens_before_an_error_are_kept() {
    let lexed = lex(&Source::new("t.vet", "let a = #;"));
    assert_eq!(lexed.tokens.iter().map(|t| t.kind.clone()).collect::<Vec<_>>(), [T::Let, T::Ident("a".into()), T::Eq]);
}

#[test]
fn unterminated_text_is_c001() {
    assert_eq!(error("print(\"abc").code, "C001");
}

#[test]
fn number_too_large_for_u64_is_c001() {
    assert_eq!(error("99999999999999999999").code, "C001");
}

/// A comment runs to the next LF. In a file with only CR line ends, the first comment
/// would hide the rest of the program.
#[test]
fn a_cr_without_lf_is_c001() {
    for (text, at) in [("fn f() {\r}\r", 8), ("// note\rfn f() { }\r", 7), ("\r", 0), ("print(\"a\rb\");\n", 8), ("// a\r\n// b\r", 10), ("let a = 1;\r\r\n", 10)] {
        let report = error(text);
        assert_eq!((report.code, report.at), ("C001", Span { start: at, end: at + 1 }), "{text:?}");
        assert_eq!(report.message, "a line ends with CR and not with LF or CRLF", "{text:?}");
        assert_eq!(report.fix.as_deref(), Some("save the file with LF line ends"), "{text:?}");
    }
    assert!(error("print(\"a\r\n\");").message.contains("not closed"));
}

#[test]
fn a_byte_order_mark_is_skipped() {
    let bytes = b"\xef\xbb\xbflet a = 1;".to_vec();
    let src = Source::from_bytes("t.vet", bytes).expect("UTF-8");
    assert_eq!(src.text, "let a = 1;");
    assert_eq!(Source::new("t.vet", "\u{feff}let").text, "let");
    // Anywhere else it is a bad character.
    assert_eq!(error("let \u{feff}a").at, Span { start: 4, end: 7 });
}

#[test]
fn not_utf8_is_c001() {
    let report = Source::from_bytes("t.vet", vec![b'l', 0xff, 0xfe]).unwrap_err();
    assert_eq!(report.code, "C001");
    assert!(Source::from_bytes("t.vet", b"let".to_vec()).is_ok());
}

#[test]
fn line_col_inside_multibyte_character_does_not_panic() {
    let src = Source::new("t.vet", "é = 1\n");
    // Offset 1 is in the middle of the two-byte `é`: it counts as that character.
    assert_eq!(src.line_col(1), (1, 1));
    assert_eq!(src.line_col(2), (1, 2));
}

#[test]
fn line_col_and_line_text() {
    let src = Source::new("t.vet", "ab\r\ncdé f\nx");
    assert_eq!(src.line_col(0), (1, 1));
    assert_eq!(src.line_col(4), (2, 1));
    // `f` comes after a two-byte character: column counts characters.
    assert_eq!(src.line_col(9), (2, 5));
    assert_eq!(src.line_text(1), "ab");
    assert_eq!(src.line_text(2), "cdé f");
    assert_eq!(src.line_text(3), "x");
    assert_eq!(src.line_text(9), "");
}

#[test]
fn float_literal_that_becomes_infinite_is_c001() {
    let r = error(&format!("{}.0", "9".repeat(400)));
    assert_eq!(r.code, "C001");
    assert!(r.message.contains("too large"), "{}", r.message);
    assert_eq!(kinds("1.5"), vec![T::Float(1.5)]);
}
