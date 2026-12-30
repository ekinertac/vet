// Kernel spectral-norm in Rust: the same steps as main.vet, line for line. run.rs builds and
// compares them, with and without overflow checks.

// The element of the matrix in row `i` and column `j`.
fn element(i: i64, j: i64) -> f64 {
    1.0 / ((i + j) * (i + j + 1) / 2 + i + 1) as f64
}

fn times_matrix(v: &[f64], out: &mut [f64]) {
    for i in 0..v.len() {
        let mut sum = 0.0;
        for j in 0..v.len() {
            sum = sum + element(i as i64, j as i64) * v[j];
        }
        out[i] = sum;
    }
}

fn times_turned_matrix(v: &[f64], out: &mut [f64]) {
    for i in 0..v.len() {
        let mut sum = 0.0;
        for j in 0..v.len() {
            sum = sum + element(j as i64, i as i64) * v[j];
        }
        out[i] = sum;
    }
}

fn times_both(v: &[f64], out: &mut [f64], between: &mut [f64]) {
    times_matrix(v, between);
    times_turned_matrix(between, out);
}

fn norm(n: usize) -> f64 {
    let mut u = vec![1.0; n];
    let mut v = vec![0.0; n];
    let mut between = vec![0.0; n];
    for _ in 0..10 {
        times_both(&u, &mut v, &mut between);
        times_both(&v, &mut u, &mut between);
    }
    let (mut uv, mut vv) = (0.0, 0.0);
    for i in 0..n {
        uv = uv + u[i] * v[i];
        vv = vv + v[i] * v[i];
    }
    f64::sqrt(uv / vv)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let n: usize = args.first().map_or(2500, |a| a.parse().unwrap_or(0));
    if args.len() > 1 || n < 1 || n > 100000 {
        println!("usage: spectral-norm [SIZE]");
        std::process::exit(2);
    }
    println!("{}", (norm(n) * 1000000000.0) as i64);
}
