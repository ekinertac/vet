// Kernel mandelbrot in Rust: the same steps as main.vet, line for line. run.rs builds and compares
// them, with and without overflow checks. Prints the number of points in the set and a checksum,
// because Vet cannot print a bitmap.

// Whether the point stays near zero for 50 steps.
fn is_inside(cx: f64, cy: f64) -> bool {
    let (mut x, mut y, mut xx, mut yy) = (0.0, 0.0, 0.0, 0.0);
    for _ in 0..50 {
        y = 2.0 * x * y + cy;
        x = xx - yy + cx;
        xx = x * x;
        yy = y * y;
        if xx + yy > 4.0 {
            return false;
        }
    }
    true
}

fn draw(size: i64) {
    let (mut inside, mut checksum) = (0i64, 0i64);
    for row in 0..size {
        let cy = 2.0 * row as f64 / size as f64 - 1.0;
        let mut bits = 0i64;
        for column in 0..size {
            let cx = 2.0 * column as f64 / size as f64 - 1.5;
            bits = bits * 2;
            if is_inside(cx, cy) {
                bits = bits + 1;
                inside = inside + 1;
            }
            if column % 8 == 7 || column == size - 1 {
                checksum = (checksum * 31 + bits) % 1000000007;
                bits = 0;
            }
        }
    }
    println!("{inside}\n{checksum}");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let n: i64 = args.first().map_or(4000, |a| a.parse().unwrap_or(0));
    if args.len() > 1 || n < 1 || n > 100000 {
        println!("usage: mandelbrot [SIZE]");
        std::process::exit(2);
    }
    draw(n);
}
