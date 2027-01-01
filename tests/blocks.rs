// Tests for the game with falling blocks in `programs/blocks`: the check, the rules with fixed
// keys, times, seeds and states, and the whole game with keys from a pipe and from a terminal.
//
// Uses `tests/common` for the `vet` binary, for both engines and for the pseudo terminal. The
// header of `tests/data/steps.vet` has the arguments and the output of the program for the rules.
//
// - `Players` runs each step in the interpreter and in both native builds, which must agree.
// - Each step gets the state that the step before printed.
// - The expected fields and points were worked out by hand from the rules, not copied from the
//   output of the program.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

use common::*;
use vet::keys::timed;
use vet::value::{Chars, Items, Value, NOWHERE};

const FILES: [&str; 7] = ["pieces.vet", "fields.vet", "bags.vet", "keys.vet", "games.vet", "screens.vet", "main.vet"];

fn sources() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("programs/blocks")
}

/// A folder of its own, because `vet` writes its cache there.
fn copied(name: &str) -> PathBuf {
    let dir = folder(name);
    for file in FILES {
        std::fs::copy(sources().join(file), dir.join(file)).expect("a file of the game");
    }
    dir
}

/// The value of the parameter `args`.
fn arguments(args: &[&str]) -> Value {
    Value::List(Items::new(args.iter().map(|a| Value::Text(Chars::new(a.to_string()), NOWHERE)).collect()), NOWHERE)
}

struct Players {
    dir: PathBuf,
    native: Vec<PathBuf>,
}

/// What a step gives: the wait, the words of the state, and the picture without colors.
struct Seen {
    wait: i64,
    state: String,
    picture: Vec<String>,
}

impl Seen {
    fn word(&self, at: usize) -> &str {
        self.state.split(' ').nth(at).expect("a word of the state")
    }

    fn numbers(&self, words: [usize; 3]) -> [i64; 3] {
        words.map(|at| self.word(at).parse().expect("a number"))
    }

    fn status(&self) -> &str {
        self.word(0)
    }

    /// The turn, the column and the row of the piece.
    fn piece(&self) -> [i64; 3] {
        self.numbers([6, 7, 8])
    }

    fn points(&self) -> i64 {
        self.numbers([2, 2, 2])[0]
    }

    fn lines(&self) -> i64 {
        self.numbers([3, 3, 3])[0]
    }

    /// The rows of the field that are not empty, from the top.
    fn rows(&self) -> Vec<&str> {
        let cells = self.word(11);
        (0..20).map(|r| &cells[r * 10..r * 10 + 10]).skip_while(|r| *r == "..........").collect()
    }
}

impl Players {
    fn new(name: &str) -> Players {
        let dir = copied(name);
        std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/steps.vet"), dir.join("steps.vet")).expect("the program for the rules");
        let native = [&["build", "steps.vet", "-o", "steps"][..], &["build", "--quick", "steps.vet", "-o", "quick"]].map(|args| {
            assert_eq!(end(&vet(&dir, args)), (String::new(), String::new(), 0));
            dir.join(args[args.len() - 1])
        });
        Players { dir, native: native.to_vec() }
    }

    fn run(&self, args: &[&str]) -> End {
        let want = interpreted(&self.dir, "steps.vet", vec![arguments(args)]).expect("it finishes");
        for program in &self.native {
            assert_eq!(ends(program, args, b""), want, "{} {args:?}", program.display());
        }
        want
    }

    fn seen(&self, args: &[&str]) -> Seen {
        let (out, err, code) = self.run(args);
        assert_eq!((&err[..], code), ("", 0), "{args:?}");
        let mut parts = out.splitn(3, '\n');
        let mut part = || parts.next().expect("three parts").to_string();
        let (wait, state, picture) = (part(), part(), part());
        Seen { wait: wait.parse().expect("a number"), state, picture: plain(&picture) }
    }

    fn new_game(&self, seed: &str) -> Seen {
        self.seen(&[seed])
    }

    fn step(&self, state: &str, time: i64, keys: &str) -> Seen {
        self.seen(&[state, &time.to_string(), keys])
    }
}

/// The rows of a picture without the commands to the terminal.
fn plain(picture: &str) -> Vec<String> {
    let mut out = String::new();
    let mut rest = picture.chars();
    while let Some(c) = rest.next() {
        if c == '\x1b' {
            assert_eq!(rest.next(), Some('['));
            rest.find(|c| c.is_ascii_alphabetic());
        } else {
            out.push(c);
        }
    }
    out.split("\r\n").map(|row| row.trim_end().to_string()).collect()
}

/// A game with these rows at the bottom. `piece` is the kind, the turn, the column and the row.
fn state(lines: i64, piece: &str, bottom: &[&str]) -> String {
    let empty = "..........".repeat(20 - bottom.len());
    format!("p 0 0 {lines} 1 {piece} O :SZ {empty}{}", bottom.concat())
}

#[test]
fn the_check_finds_nothing() {
    let dir = copied("check");
    assert_eq!(end(&vet(&dir, &[&["fmt", "--check"], &FILES[..]].concat())), (String::new(), String::new(), 0));
    for file in FILES {
        let (out, err, code) = end(&vet(&dir, &["check", file]));
        assert!(code == 0 && err.is_empty() && out.starts_with("note N") || out.ends_with(": no problems\n"), "{file}: {out}");
        // N003 says that a function is slow, and N001 that a run was long. All else is a problem.
        let notes: Vec<&str> = out.lines().filter(|l| ["note", "warning", "error"].iter().any(|s| l.starts_with(s))).collect();
        assert!(notes.iter().all(|n| n.starts_with("note N003") || n.starts_with("note N001")), "{file}: {out}");
    }
}

/// Seed 7 gives T, S, J, Z, L, O and I. Three pieces fill the last row and four lie on them.
#[test]
fn a_game_with_one_full_row() {
    let players = Players::new("one-row");
    let mut seen = players.new_game("7");
    assert_eq!((seen.wait, seen.word(5), seen.word(9)), (800, "T", "S"));
    for (keys, points) in [("aaa ", 36), ("\x1b[D\x1b[D\x1b[D ", 32), (" ", 36), (" ", 34), (" ", 30), ("A ", 28), ("d\x1b[CDd ", 36 + 100)] {
        let before = seen.points();
        seen = players.step(&seen.state, 0, keys);
        assert_eq!(seen.points() - before, points, "{}", seen.state);
    }
    assert_eq!(seen.rows(), ["...OO.....", "...OOL....", ".SSLLL....", "SS.ZZ.....", ".T.JZZ...."]);
    assert_eq!((seen.status(), seen.points(), seen.lines()), ("p", 332, 1));
    // The same keys in one step give the same game.
    let first = players.new_game("7");
    assert_eq!(players.step(&first.state, 0, "aaa aaa    a dddd ").state, seen.state);
}

#[test]
fn full_rows_give_points_and_levels() {
    let players = Players::new("rows");
    // Four rows with the long piece in the gap: 16 rows of falling, and 800 for each level.
    let four = [".ZZZZZZZZZ"; 4];
    let seen = players.step(&state(0, "I 1 -2 0", &four), 0, " ");
    assert_eq!((seen.rows().len(), seen.points(), seen.lines(), seen.wait), (0, 832, 4, 800));
    let seen = players.step(&state(18, "I 1 -2 0", &four), 0, " ");
    assert_eq!((seen.points(), seen.lines(), seen.wait), (32 + 1600, 22, 578));
    // Rows 1 and 3 from the bottom are full, and what lies between and above moves down.
    let seen = players.step(&state(0, "I 1 -2 0", &["..L.......", ".ZZZZZZZZZ", ".T.T.T.T.T", ".JJJJJJJJJ"]), 0, " ");
    assert_eq!((seen.rows(), seen.points(), seen.lines()), (vec!["I.L.......", "IT.T.T.T.T"], 332, 2));
    // Blocks in the first and the fourth row move down too, and the first four rows are empty then.
    let (empty, full) = ("..........", "ZZZZZZZZZ.");
    let high = [&["Z.........", empty, empty, "T........."][..], &[empty; 12], &[full; 4]].concat();
    let seen = players.step(&state(0, "I 1 7 0", &high), 0, " ");
    let want = [&["Z.........", empty, empty, "T........."][..], &[empty; 12]].concat();
    assert_eq!(seen.rows(), want);
    // The soft drop gives one point for each row and never locks the piece.
    let seen = players.step(&state(0, "O 0 0 15", &[]), 0, "sssss\x1b[B");
    assert_eq!((seen.piece(), seen.points(), seen.rows().len()), ([0, 0, 18], 3, 0));
}

#[test]
fn a_piece_moves_a_little_to_turn() {
    let players = Players::new("turns");
    let well = ["..........", ".ZZZZZZZZZ", ".ZZZZZZZZZ", ".ZZZZZZZZZ", ".ZZZZZZZZZ", ".ZZZZZZZZZ", ".ZZZZZZZZZ", ".ZZZZZZZZZ"];
    for (piece, bottom, keys, want) in [
        ("T 0 3 5", &[][..], "w", [1, 3, 5]),
        ("T 0 3 5", &[], "www\x1b[A", [0, 3, 5]),
        // At the left wall, at the right wall, and on the floor.
        ("T 1 -1 5", &[], "w", [2, 0, 5]),
        ("I 1 -2 5", &[], "w", [2, 0, 5]),
        ("I 1 7 5", &[], "w", [2, 6, 5]),
        ("I 0 3 18", &[], "w", [1, 3, 16]),
        // No place for it.
        ("I 1 -2 14", &well, "w", [1, -2, 14]),
        // A wall and a block stop a move.
        ("T 0 0 5", &[], "a", [0, 0, 5]),
        ("O 0 8 5", &[], "d", [0, 8, 5]),
        ("I 1 -2 14", &well, "d", [1, -2, 14]),
    ] {
        let seen = players.step(&state(0, piece, bottom), 0, keys);
        assert_eq!(seen.piece(), want, "{piece} {keys}");
    }
}

#[test]
fn time_moves_the_piece() {
    let players = Players::new("time");
    let seen = players.step(&players.new_game("7").state, 799, "");
    assert_eq!((seen.piece()[2], seen.wait), (0, 1));
    let seen = players.step(&seen.state, 1, "");
    assert_eq!((seen.piece()[2], seen.wait), (1, 800));
    // A computer that slept for a minute, and a clock that went back.
    assert_eq!(players.step(&seen.state, 60000, "").piece()[2], 2);
    assert_eq!(players.step(&seen.state, -60000, "").state, seen.state);
    // On the floor, the piece stays for ever after the same time, but not before.
    let low = state(0, "O 0 4 18", &[]);
    assert!(players.step(&low, 799, "").rows().is_empty());
    assert_eq!(players.step(&low, 800, "").rows(), ["....OO....", "....OO...."]);
    // Level 20 falls many rows in half a second, and a piece on the floor still has that time.
    let low = state(190, "O 0 4 18", &[]);
    let seen = players.step(&low, 499, "a");
    assert_eq!((seen.rows().len(), seen.piece(), seen.wait), (0, [0, 3, 18], 1));
    assert_eq!(players.step(&low, 500, "").rows().len(), 2);
    assert!(players.step(&state(190, "O 0 4 0", &[]), 500, "").piece()[2] >= 13);
}

#[test]
fn pause_new_game_and_end() {
    let players = Players::new("status");
    let first = players.new_game("7");
    let paused = players.step(&first.state, 100, "p");
    assert_eq!((paused.status(), paused.wait), ("w", 3600000));
    assert_eq!(players.step(&paused.state, 5000, "a wsx").state, paused.state);
    let again = players.step(&paused.state, 5000, "P");
    assert_eq!((again.status(), again.wait), ("p", 700));
    // The next piece finds no place.
    let tower = ["...ZZZZ..."; 18];
    let over = players.step(&state(0, "I 0 3 0", &tower), 0, " ");
    assert_eq!((over.status(), over.rows().len()), ("o", 19));
    assert_eq!(over.picture[10], "│     GAME  OVER     │");
    assert_eq!(players.step(&over.state, 5000, "p ad").state, over.state);
    let new = players.step(&over.state, 0, "r");
    assert_eq!((new.status(), new.points(), new.rows().len()), ("p", 0, 0));
    for (from, keys) in [(&first, " xq   "), (&paused, "q"), (&over, "Q")] {
        let end = players.step(&from.state, 0, keys);
        assert_eq!((end.status(), end.points()), ("q", if keys.len() > 1 { 36 } else { from.points() }));
    }
    // An arrow in two parts, an arrow with Shift, another key with the same start, and Escape.
    assert_eq!(players.seen(&[&first.state, "0", "\x1b", "0", "[D"]).piece()[1], 2);
    assert_eq!(players.step(&first.state, 0, "\x1b[1;2D").piece()[1], 2);
    assert_eq!(players.step(&first.state, 0, "\x1b[3~\x1b\x1ba").piece()[1], 2);
    // A pasted text is no key, and the next key is one again.
    let pasted = players.step(&first.state, 0, "\x1b[200~q a~ 200~\x1b[201~a");
    assert_eq!((pasted.status(), pasted.piece()[1], pasted.points()), ("p", 2, 0));
}

/// Each seven pieces are different, no block gets lost, and both engines agree for a long time.
#[test]
fn a_long_game_keeps_the_rules() {
    let players = Players::new("long");
    for seed in ["0", "-5", "9999999999"] {
        let mut seen = players.new_game(seed);
        let (mut order, mut locked) = (seen.word(5).to_string(), 0);
        for i in 0..40i64 {
            let keys = [" ", "a", "wd", "www", "aaaa", "ddddd"][(i * i % 6) as usize].to_string() + &"d".repeat((i * 7 % 10) as usize) + " ";
            seen = players.step(&seen.state, i * 13 % 90, &keys);
            locked += keys.matches(' ').count();
            if seen.status() != "p" {
                break;
            }
            let blocks = seen.word(11).chars().filter(|c| *c != '.').count();
            assert_eq!(blocks, 4 * locked - 10 * seen.lines() as usize, "{}", seen.state);
            order.push_str(if keys.len() > 1 && keys.starts_with(' ') { "?" } else { "" });
            order.push_str(seen.word(5));
        }
        assert!(locked > 7, "{}", seen.state);
        for bag in order.as_bytes().chunks(7).filter(|b| b.len() == 7) {
            let mut kinds: Vec<u8> = bag.iter().copied().filter(|b| *b != b'?').collect();
            let all = kinds.len();
            kinds.sort();
            kinds.dedup();
            assert_eq!(kinds.len(), all, "{seed}: {order}");
        }
    }
}

#[test]
fn the_picture_shows_the_game() {
    let players = Players::new("picture");
    let seen = players.step(&state(12, "T 0 0 1", &["IIII......", "ZZ..LLLL.."]), 0, "");
    let empty = "│ . . . . . . . . . .│";
    let mut want = vec!["┌────────────────────┐".to_string()];
    want.extend((0..20).map(|_| empty.to_string()));
    want.push("└────────────────────┘".to_string());
    want[2] = "│ .[] . . . . . . . .│".to_string();
    want[3] = "│[][][] . . . . . . .│".to_string();
    want[17] = "│ .:: . . . . . . . .│".to_string();
    want[18] = "│:::::: . . . . . . .│".to_string();
    want[19] = "│[][][][] . . . . . .│".to_string();
    want[20] = "│[][] . .[][][][] . .│".to_string();
    for (row, text) in [
        (1, "Next"), (3, "[][]"), (4, "[][]"), (7, "Points  0"), (8, "Lines   12"), (9, "Level   2"), (13, "A D  move"), (14, "W    turn"),
        (15, "S    down"), (16, "or the arrows"), (17, "Space  drop"), (18, "P    pause"), (19, "R    new game"), (20, "Q    end"),
    ] {
        want[row] = format!("{}   {text}", want[row]);
    }
    assert_eq!(seen.picture, want);
    // One row above its place, the piece covers a part of where it will land.
    let seen = players.step(&state(0, "O 0 0 17", &[]), 0, "");
    assert_eq!(seen.picture[18..21].iter().map(|r| &r[3..7]).collect::<Vec<_>>(), ["[][]", "[][]", "::::"]);
}

// ---------------------------------------------------------------- the whole game

/// The output of the game in the interpreter, where the times of the keys are exact.
fn timed_game(dir: &Path, args: &[&str], keys: &[(i64, &str)]) -> String {
    let (out, err, code) = interpreted(dir, "main.vet", vec![arguments(args), timed(keys)]).expect("it finishes");
    assert_eq!((&err[..], code), ("", 0), "{keys:?}");
    out
}

/// The line after the game. It stands on the first screen.
fn last_words(out: &str) -> &str {
    out.rsplit_once("\x1b[?1049l").expect("the first screen comes back").1
}

/// The pictures of a game without colors, and not the screen before them.
fn pictures(out: &str) -> Vec<Vec<String>> {
    out.split("\x1b[?2026h").skip(1).map(|picture| plain(picture.split("\x1b[?2026l").next().expect("a picture"))).collect()
}

/// All keys come at once, so time changes nothing, and both engines print the same pictures.
#[test]
fn a_game_from_a_pipe() {
    let dir = copied("pipe");
    for args in [&["build", "main.vet", "-o", "game"][..], &["build", "--quick", "main.vet", "-o", "quick"]] {
        assert_eq!(end(&vet(&dir, args)), (String::new(), String::new(), 0));
    }
    // The game of `a_game_with_one_full_row`, and a last key that no longer counts.
    for (keys, last) in [("aaa aaa    a dddd q ", "Points 332, lines 1, level 1\n"), ("\x1b[D\x1b[D ", "Points 36, lines 0, level 1\n"), ("", "Points 0, lines 0, level 1\n")] {
        let want = timed_game(&dir, &["7"], &[(0, keys)]);
        assert_eq!(last_words(&want), last);
        for program in ["game", "quick"] {
            let got = ends(&dir.join(program), &["7"], keys.as_bytes());
            // Without a Q, the end of the pipe can come a moment later, after one more picture.
            let is_same = if keys.ends_with("q ") { got.0 == want } else { last_words(&got.0) == last };
            assert!(is_same && got.1.is_empty() && got.2 == 0, "{program} {keys:?} {got:?}");
        }
    }
}

#[test]
fn the_loop_keeps_the_time() {
    let dir = copied("loop");
    let last = |keys: &[(i64, &str)]| last_words(&timed_game(&dir, &["7"], keys)).to_string();
    // The first piece falls by itself after 800 ms, and then the drop is one row shorter.
    assert_eq!(last(&[(799, " "), (0, "q")]), "Points 36, lines 0, level 1\n");
    assert_eq!(last(&[(801, " "), (0, "q")]), "Points 34, lines 0, level 1\n");
    // Keys that do nothing do not stop the clock. After each, the game looks for more keys, and
    // here one look costs 1 ms that the game does not see.
    assert_eq!(last(&[(300, "x"), (300, "x"), (201, " "), (0, "q")]), "Points 36, lines 0, level 1\n");
    assert_eq!(last(&[(300, "x"), (300, "x"), (202, " "), (0, "q")]), "Points 34, lines 0, level 1\n");
    // A pause does, and the picture comes again in it.
    assert_eq!(last(&[(300, "p"), (5000, "p"), (500, " "), (0, "q")]), "Points 36, lines 0, level 1\n");
    let out = timed_game(&dir, &["7"], &[(300, "p"), (5000, "p"), (501, " "), (0, "q")]);
    assert_eq!(last_words(&out), "Points 34, lines 0, level 1\n");
    assert_eq!(pictures(&out).iter().filter(|p| p[10].contains("PAUSED")).count(), 5);
    // All keys that are there get one picture.
    assert_eq!(pictures(&timed_game(&dir, &["7"], &[(10, "aaddaadd"), (10, "q")])).len(), 2);
}

#[test]
fn the_first_key_gives_the_seed() {
    let dir = copied("seed");
    let first = |args: &[&str], keys: &[(i64, &str)]| pictures(&timed_game(&dir, args, keys))[0].clone();
    for time in ["1234", "987", "50021"] {
        assert_eq!(first(&[], &[(time.parse().expect("a number"), "x"), (5, "q")]), first(&[time], &[]));
    }
    // An arrow as the first key is no other key, and Q ends before the game.
    let out = timed_game(&dir, &[], &[(1234, "\x1b[B"), (5, "q")]);
    assert_eq!(last_words(&out), "Points 1, lines 0, level 1\n");
    assert_eq!(last_words(&timed_game(&dir, &[], &[(1234, "Q")])), "");
}

/// Plays in a pseudo terminal. Each way out leaves the terminal as it was.
#[test]
fn a_game_in_a_terminal() {
    let dir = copied("terminal");
    assert_eq!(end(&vet(&dir, &["build", "main.vet", "-o", "game"])), (String::new(), String::new(), 0));
    // The drop gives 36 points, and 2 less for each 800 ms that a busy computer needs before it.
    let game = ["want:Q    end", "want:\\e[?2026l", "keys", "send:\\e[D é", "want:Points  3", "send:\\e[200~q\\e[201~p", "want:PAUSED"];
    for (way, code, last) in [(&["send:p", "want:\\e[?2026l", "send:q"][..], 0, "Points 3_, lines 0, level 1\r\n"), (&["send:\x03"], -2, ""), (&["send:p", "signal:SIGTERM"], -15, "")] {
        let built = Command::new(dir.join("game"));
        for mut command in [vet_command(&dir, &["run", "main.vet"]), vet_command(&dir, &["run", "--release", "main.vet"]), built] {
            command.arg("7");
            let Some(played) = play(&[&game, way].concat(), &mut command) else { return };
            assert!(played.is_same && played.code == code, "{way:?} {command:?} {played:?}");
            // The runtime also cleans up, and that shows nothing after the last line.
            let (_, shown) = played.output.split_once("\x1b[?1049l").expect("the first screen comes back");
            let shown = shown.split("\x1b[?2026l").next().expect("the first part");
            let is_last = shown.len() == last.len() && shown.bytes().zip(last.bytes()).all(|(a, b)| a == b || b == b'_' && b"0246".contains(&a));
            assert!(is_last, "{way:?} {command:?} {shown:?}");
        }
    }
}
