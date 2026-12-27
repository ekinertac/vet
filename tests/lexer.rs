// Tests for the lexer: token kinds, spans, comments and the C001 error.
// Calls `vet::lexer::lex`; depends on nothing else in the crate.

use vet::lexer::{lex, Source, Span, TokenKind as T};

fn kinds(text: &str) -> Vec<T> {
    let src = Source::new("t.vet", text);
    lex(&src).expect("lexes").tokens.into_iter().map(|t| t.kind).collect()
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
    let src = Source::new("t.vet", "let a = 1; // note\nlet b = 2;");
    let lexed = lex(&src).unwrap();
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
    let lexed = lex(&Source::new("t.vet", "// c\r\n")).unwrap();
    assert_eq!(lexed.comments[0].text, "// c");
}

#[test]
fn bad_character_is_c001() {
    let src = Source::new("t.vet", "let a = #;");
    let report = lex(&src).unwrap_err();
    assert_eq!(report.code, "C001");
    assert_eq!(report.at, Span { start: 8, end: 9 });
}

#[test]
fn unterminated_text_is_c001() {
    let src = Source::new("t.vet", "print(\"abc");
    assert_eq!(lex(&src).unwrap_err().code, "C001");
}

#[test]
fn number_too_large_for_u64_is_c001() {
    let src = Source::new("t.vet", "99999999999999999999");
    assert_eq!(lex(&src).unwrap_err().code, "C001");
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
    let src = Source::new("t.vet", &format!("{}.0", "9".repeat(400)));
    let r = lex(&src).expect_err("infinite literal is refused");
    assert_eq!(r.code, "C001");
    assert!(r.message.contains("too large"), "{}", r.message);
    assert_eq!(kinds("1.5"), vec![T::Float(1.5)]);
}
