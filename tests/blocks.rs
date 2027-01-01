// Tests for the game with falling blocks in `programs/blocks`: the check, games with fixed keys,
// times and seeds, states from elsewhere, and `play.sh` in a pseudo terminal.
//
// Uses `tests/common` for the `vet` binary and for both engines. The header of
// `programs/blocks/main.vet` has the arguments and the output of the program.
//
// - `Players` runs each step in the interpreter and in both native builds, which must agree.
// - Each step gets the state line that the step before printed, as in `play.sh`.
// - The expected fields and points were worked out by hand from the rules, not copied from the
//   output of the program.
// - `play.sh` needs `expect` and `zsh`. Without them its test is skipped with a reason.

mod common;

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use common::*;
use vet::value::{Chars, Items, Value, NOWHERE};

const FILES: [&str; 8] = ["pieces.vet", "fields.vet", "bags.vet", "keys.vet", "games.vet", "states.vet", "screens.vet", "main.vet"];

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
        self.word(1)
    }

    /// The turn, the column and the row of the piece.
    fn piece(&self) -> [i64; 3] {
        self.numbers([7, 8, 9])
    }

    fn points(&self) -> i64 {
        self.numbers([3, 3, 3])[0]
    }

    fn lines(&self) -> i64 {
        self.numbers([4, 4, 4])[0]
    }

    /// The rows of the field that are not empty, from the top.
    fn rows(&self) -> Vec<&str> {
        let cells = self.word(13);
        (0..20).map(|r| &cells[r * 10..r * 10 + 10]).skip_while(|r| *r == "..........").collect()
    }
}

impl Players {
    fn new(name: &str) -> Players {
        let dir = copied(name);
        let native = [&["build", "main.vet", "-o", "game"][..], &["build", "--quick", "main.vet", "-o", "quick"]].map(|args| {
            assert_eq!(end(&vet(&dir, args)), (String::new(), String::new(), 0));
            dir.join(args[args.len() - 1])
        });
        Players { dir, native: native.to_vec() }
    }

    fn run(&self, args: &[&str]) -> End {
        let list = args.iter().map(|a| Value::Text(Chars::new(a.to_string()), NOWHERE)).collect();
        let want = interpreted(&self.dir, "main.vet", vec![Value::List(Items::new(list), NOWHERE)]).expect("it finishes");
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
        self.seen(&["new", seed])
    }

    fn step(&self, state: &str, time: i64, keys: &str) -> Seen {
        self.seen(&["step", state, &time.to_string(), keys])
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
    format!("blocks1 p 0 0 {lines} 1 {piece} O :SZ n {empty}{}", bottom.concat())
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
    assert_eq!((seen.wait, seen.word(6), seen.word(10)), (800, "T", "S"));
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
        let points = if keys.len() > 1 { 36 } else { from.points() };
        assert_eq!(players.run(&["step", &from.state, "0", keys]), (format!("Points {points}, lines 0, level 1\n"), String::new(), 3));
    }
    // An arrow in two parts, an arrow with Shift, another key with the same start, and Escape.
    let half = players.step(&first.state, 0, "\x1b");
    assert_eq!(players.step(&half.state, 0, "[D").piece()[1], 2);
    assert_eq!(players.step(&first.state, 0, "\x1b[1;2D").piece()[1], 2);
    assert_eq!(players.step(&first.state, 0, "\x1b[3~\x1b\x1ba").piece()[1], 2);
}

/// Each seven pieces are different, no block gets lost, and both engines agree for a long time.
#[test]
fn a_long_game_keeps_the_rules() {
    let players = Players::new("long");
    for seed in ["0", "-5", "9999999999"] {
        let mut seen = players.new_game(seed);
        let (mut order, mut locked) = (seen.word(6).to_string(), 0);
        for i in 0..40i64 {
            let keys = [" ", "a", "wd", "www", "aaaa", "ddddd"][(i * i % 6) as usize].to_string() + &"d".repeat((i * 7 % 10) as usize) + " ";
            seen = players.step(&seen.state, i * 13 % 90, &keys);
            locked += keys.matches(' ').count();
            if seen.status() != "p" {
                break;
            }
            let blocks = seen.word(13).chars().filter(|c| *c != '.').count();
            assert_eq!(blocks, 4 * locked - 10 * seen.lines() as usize, "{}", seen.state);
            order.push_str(if keys.len() > 1 && keys.starts_with(' ') { "?" } else { "" });
            order.push_str(seen.word(6));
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

#[test]
fn a_wrong_state_is_an_error() {
    let players = Players::new("wrong");
    let good = state(0, "T 0 3 5", &["ZZZ......."]);
    players.step(&good, 0, "");
    let with = |at: usize, word: &str| {
        let mut words: Vec<&str> = good.split(' ').collect();
        words[at] = word;
        words.join(" ")
    };
    let cells = good.split(' ').nth(13).expect("the cells").to_string();
    for (state, reason) in [
        (String::new(), "this is no state of this game"),
        ("hello".to_string(), "this is no state of this game"),
        (good[..100].to_string(), "wrong number of cells"),
        (format!("{good} "), "this is no state of this game"),
        (format!("{good}\n"), "wrong number of cells"),
        (with(0, "blocks2"), "this is no state of this game"),
        (with(1, "x"), "wrong status"),
        (with(2, "1.5"), "wrong time"),
        (with(2, "1001"), "the rules cannot give this state"),
        (with(3, "99999999999999999999999"), "wrong points"),
        (with(3, "9999999999"), "the rules cannot give this state"),
        (with(4, "-1"), "the rules cannot give this state"),
        (with(5, "0"), "the rules cannot give this state"),
        (with(6, "X"), "wrong piece"),
        (with(7, "4"), "the rules cannot give this state"),
        (with(8, "-9"), "the rules cannot give this state"),
        (with(9, "19"), "the rules cannot give this state"),
        // The piece covers a block.
        (state(0, "T 0 2 18", &["ZZZ......."]), "the rules cannot give this state"),
        (with(10, "é"), "wrong next piece"),
        (with(11, ":SS"), "the rules cannot give this state"),
        (with(11, "S"), "wrong bag"),
        (with(12, ""), "wrong keys"),
        (with(13, &cells.replace("ZZZ", "ZéZ")), "wrong number of cells"),
        (with(13, &cells.replace("ZZZ", "Z#Z")), "wrong cell"),
        (with(13, &cells.replace("ZZZ.......", "ZZZZZZZZZZ")), "the rules cannot give this state"),
    ] {
        assert_eq!(players.run(&["step", &state, "0", "a"]), (String::new(), format!("blocks: {reason}\n"), 1), "{state}");
    }
    assert_eq!(players.run(&["step", &good, "soon", ""]).1, "blocks: wrong time\n");
    assert_eq!(players.run(&["new", "x"]).1, "blocks: wrong seed\n");
    for args in [&[][..], &["new"], &["new", "1", "2"], &["step", "a", "b"], &["go", "1"]] {
        assert_eq!(players.run(args), (String::new(), "use: blocks new SEED, or blocks step STATE MS KEYS\n".to_string(), 1));
    }
}

/// Plays in a pseudo terminal. Each way out must leave the terminal as it was.
const PLAY: &str = r#"
set timeout 30
set stty_init "rows 24 columns 80"
proc want {text} {
  global expect_out spawn_id
  expect -ex $text {} timeout { puts "\nMISSING $text"; exit 9 } eof { puts "\nENDED before $text"; exit 9 }
}
foreach {way code} {q 0 int 130 paused 130 term 143} {
  spawn sh -c {trap : INT; stty -g; echo ready; "$PLAY" 7; echo "code $?"; read line; echo "got $line"; stty -g; echo done}
  want ready
  regexp {[a-z0-9]*:?[^\r\n]*lflag=[^\r\n]*} $expect_out(buffer) before
  want "Q    end"
  want "\033\[?2026l"
  send "\033\[D \xc3\xa9"
  want "Points  36"
  send "p"
  want "PAUSED"
  if {$way ne "paused"} { send "p"; want "\033\[?2026l" }
  switch $way {
    q { send "q"; want "\033\[?1049l"; want "Points 36, lines 0, level 1" }
    term { exec pkill -TERM -P [exp_pid] }
    default { send "\003" }
  }
  want "code $code"
  # A line with an echo works again. The system also marks the return to lines in the settings,
  # until the first line is read.
  send "hello\r"
  want "hello"
  want "got hello"
  want done
  regexp {[a-z0-9]*:?[^\r\n]*lflag=[^\r\n]*} $expect_out(buffer) after
  if {$before ne $after} { puts "\nCHANGED $before $after"; exit 9 }
  expect eof
  wait
}
"#;

#[test]
fn the_script_plays_and_cleans_up() {
    if !["/usr/bin/expect", "/bin/zsh"].iter().all(|p| Path::new(p).exists()) {
        let _ = writeln!(std::io::stderr(), "SKIPPED: play.sh is not tested without expect and zsh");
        return;
    }
    let dir = folder("play");
    // The script puts the game next to `vet`, so this one gets a folder of its own.
    std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_vet"), dir.join("vet")).expect("a link");
    let mut command = Command::new("/usr/bin/expect");
    command.args(["-c", PLAY]).current_dir(&dir).env("PLAY", sources().join("play.sh")).env("VET", dir.join("vet")).env("VET_CACHE", dir.join("cache"));
    let (out, err, code) = end(&command.output().expect("expect runs"));
    assert_eq!((&err[..], code), ("", 0), "{out}");
    // Not in a terminal, it says so and changes nothing.
    let (_, err, code) = end(&feed(&mut Command::new(sources().join("play.sh")), b""));
    assert_eq!((&err[..], code), ("play.sh: this needs a terminal\n", 1));
}
