// Speed test: splits 8 MB of source text into tokens. Measures index checks, small functions
// that can fail, `match` on a text and `push` of structs. The Vet version is lexer.vet, and
// run.py compares both.
//
// A token holds positions and no text. Each round starts at another place of the source, so no
// round can use the result of an earlier one.

const SIZE: usize = 8_000_000;

#[derive(Clone, Copy)]
enum Kind {
    Name,
    Keyword,
    Number,
    Quote,
    Symbol,
}

#[derive(Clone, Copy)]
struct Token {
    kind: Kind,
    start: usize,
    end: usize,
}

struct Lexed {
    tokens: Vec<Token>,
    comments: Vec<Token>,
    problem: String,
}

enum LexError {
    NotClosed { start: usize },
    BadCharacter { start: usize },
}

fn is_digit(byte: u8) -> bool {
    byte >= b'0' && byte <= b'9'
}

/// The comparisons of lexer.vet. With `is_ascii_alphanumeric`, rustc makes a loop without
/// branches, and this program needs more cycles.
fn is_word(byte: u8) -> bool {
    byte >= b'a' && byte <= b'z' || byte >= b'A' && byte <= b'Z' || byte == b'_' || is_digit(byte)
}

fn word_end(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len() && is_word(bytes[i]) {
        i += 1;
    }
    i
}

fn quote_end(bytes: &[u8], start: usize) -> Result<usize, LexError> {
    let mut i = start + 1;
    while i < bytes.len() && bytes[i] != b'\n' {
        match bytes[i] {
            b'"' => return Ok(i + 1),
            b'\\' => i += 2,
            _ => i += 1,
        }
    }
    Err(LexError::NotClosed { start })
}

fn symbol_size(first: u8, second: Option<u8>) -> usize {
    match (first, second) {
        (b'-', Some(b'>')) | (b'=', Some(b'>' | b'=')) | (b'.', Some(b'.')) => 2,
        (b'!'..=b'~', _) => 1,
        _ => 0,
    }
}

fn next_token(source: &str, start: usize) -> Result<Token, LexError> {
    let bytes = source.as_bytes();
    let byte = bytes[start];
    if is_digit(byte) {
        return Ok(Token { kind: Kind::Number, start, end: word_end(bytes, start) });
    } else if is_word(byte) {
        let end = word_end(bytes, start);
        let kind = match &source[start..end] {
            "fn" | "let" => Kind::Keyword,
            _ => Kind::Name,
        };
        return Ok(Token { kind, start, end });
    } else if byte == b'"' {
        return Ok(Token { kind: Kind::Quote, start, end: quote_end(bytes, start)? });
    }
    let size = symbol_size(byte, bytes.get(start + 1).copied());
    if size == 0 {
        return Err(LexError::BadCharacter { start });
    }
    Ok(Token { kind: Kind::Symbol, start, end: start + size })
}

fn lex_into(out: &mut Lexed, source: &str) -> Result<(), LexError> {
    let bytes = source.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i];
        if byte == b' ' || byte == b'\n' {
            i += 1;
        } else if byte == b'/' && bytes.get(i + 1) == Some(&b'/') {
            let start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.comments.push(Token { kind: Kind::Quote, start, end: i });
        } else {
            let token = next_token(source, i)?;
            out.tokens.push(token);
            i = token.end;
        }
    }
    Ok(())
}

fn lex(source: &str) -> Lexed {
    let mut out = Lexed { tokens: Vec::new(), comments: Vec::new(), problem: String::new() };
    match lex_into(&mut out, source) {
        Ok(()) => {}
        Err(LexError::NotClosed { start }) => out.problem = format!("text is not closed at byte {start}"),
        Err(LexError::BadCharacter { start }) => out.problem = format!("unexpected character at byte {start}"),
    }
    out
}

fn kind_number(kind: Kind) -> usize {
    match kind {
        Kind::Name => 1,
        Kind::Keyword => 2,
        Kind::Number => 3,
        Kind::Quote => 4,
        Kind::Symbol => 5,
    }
}

/// The sum of all kinds and lengths.
fn total(tokens: &[Token]) -> usize {
    let mut sum = 0;
    for token in tokens {
        sum += kind_number(token.kind) + token.end - token.start;
    }
    sum
}

const PIECE: &str = "// Adds the price of each order, without the ones that were sent back.\nfn total_price(read orders: List<Order>, limit: Int) -> Int {\n  let first = orders[0].price; // the lowest one\n  var sum = 0;\n  for order in orders {\n    if order.price >= first && order.name != \"sent \\\"back\\\"\" {\n      sum = sum + order.price * 100 / limit;\n    }\n  }\n  write(\"The total is \");\n  print(sum);\n  return match sum {\n    0 => 12345,\n    _ => sum,\n  };\n}\n\n";

fn make_source() -> String {
    let mut source = String::new();
    while source.len() < SIZE {
        source.push_str(PIECE);
    }
    source
}

fn main() {
    let source = make_source();
    for round in 0..23 {
        let lexed = lex(&source[round * 3..]);
        println!("{}", lexed.tokens.len());
        println!("{}", lexed.comments.len());
        println!("{}", lexed.problem);
        println!("{}", total(&lexed.tokens) + total(&lexed.comments));
    }
}
