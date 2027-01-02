// Speed and memory test: numbers with a limit, in a large list and in the fields of structs.
// Measures reads and writes of small numbers, and the memory of the lists. The Vet version is
// small.vet, and run.py compares both.
//
// Rust has no types with a limit. So each place that stores a number has the check that Vet makes
// by itself, and the types are the smallest ones that fit.

const PIXELS: usize = 16_000_000;
const RECORDS: i64 = 1_000_000;
const SENSORS: usize = 5000;

#[derive(Clone, Copy, PartialEq)]
enum State {
    Good,
    Old,
    Broken,
}

struct Record {
    state: State,
    time: i64,
    hour: u8,
    minute: u8,
    sensor: u16,
    warmth: i16,
}

/// A number that is checked before it gets its small type.
fn limited(n: i64, low: i64, high: i64) -> i64 {
    assert!(n >= low && n <= high, "{} is outside {}..={}", n, low, high);
    n
}

fn next_random(seed: &mut i64) -> i64 {
    *seed = (*seed * 1_103_515_245 + 12_345) % 2_147_483_648;
    *seed
}

/// Each pixel becomes the mean of itself and its two neighbours.
fn blur(image: &mut [u8]) {
    let mut before = 0;
    for i in 1..image.len() - 1 {
        let here = i64::from(image[i]);
        image[i] = limited((before + here + i64::from(image[i + 1])) / 3, 0, 255) as u8;
        before = here;
    }
}

fn sum_of(image: &[u8]) -> i64 {
    let mut sum = 0;
    for pixel in image {
        sum += i64::from(*pixel);
    }
    sum
}

fn record_of(time: i64, n: i64) -> Record {
    let state = match n % 16 {
        0 => State::Broken,
        1 | 2 => State::Old,
        _ => State::Good,
    };
    Record {
        state,
        time,
        hour: limited(time / 60 % 24, 0, 23) as u8,
        minute: limited(time % 60, 0, 59) as u8,
        sensor: limited(n / 16 % SENSORS as i64, 0, SENSORS as i64 - 1) as u16,
        warmth: limited(n / 1024 % 1101 - 500, -500, 600) as i16,
    }
}

/// The sum of the good values in the morning.
fn morning(records: &[Record]) -> i64 {
    let mut sum = 0;
    for r in records {
        if r.state == State::Good && r.hour >= 6 && r.hour < 12 {
            sum += i64::from(r.warmth) * (i64::from(r.minute) + 1);
        }
    }
    sum
}

/// How many records are not good, for each sensor.
fn problems(records: &[Record]) -> Vec<i64> {
    let mut counts = vec![0; SENSORS];
    for r in records {
        if r.state != State::Good {
            counts[usize::from(r.sensor)] += 1;
        }
    }
    counts
}

fn main() {
    let mut seed = 1;
    let mut image = vec![0u8; PIXELS];
    for round in 0..3 {
        for i in 0..image.len() {
            let n = i as i64;
            image[i] = limited((n * (round + 7) + n / 1000) % 256, 0, 255) as u8;
        }
        blur(&mut image);
        println!("{}", sum_of(&image));
        println!("{}", image[PIXELS / 3]);
    }
    for round in 0..3usize {
        let mut records = Vec::new();
        for i in 0..RECORDS {
            records.push(record_of(i * 7, next_random(&mut seed)));
        }
        for again in 0..10usize {
            println!("{}", morning(&records));
            records[again].hour = limited(again as i64, 0, 23) as u8;
        }
        let counts = problems(&records);
        println!("{}", counts[round] + counts[SENSORS - 1]);
        println!("{}", records[RECORDS as usize - 1].time);
    }
}
