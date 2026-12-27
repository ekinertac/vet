// Speed test: the Mandelbrot set. Measures f64 arithmetic in a loop that the compiler
// cannot count in advance. The Vet version is mandelbrot.vet, and run.py compares both.

/// How many steps the point (cx, cy) stays near zero, at most `limit`.
fn steps(cx: f64, cy: f64, limit: i64) -> i64 {
    let mut x = 0.0;
    let mut y = 0.0;
    let mut n = 0;
    while n < limit && x * x + y * y <= 4.0 {
        let next = x * x - y * y + cx;
        y = 2.0 * x * y + cy;
        x = next;
        n += 1;
    }
    n
}

fn main() {
    let size: i64 = 1400;
    let limit = 200;
    let mut inside: i64 = 0;
    let mut total = 0;
    for row in 0..size {
        let cy = 2.0 * row as f64 / size as f64 - 1.0;
        for column in 0..size {
            let cx = 2.0 * column as f64 / size as f64 - 1.5;
            let n = steps(cx, cy, limit);
            total += n;
            if n == limit {
                inside += 1;
            }
        }
    }
    println!("{}", inside);
    println!("{}", total);
}
