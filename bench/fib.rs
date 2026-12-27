// Speed test: naive Fibonacci. Measures calls, returns and checked arithmetic on i64.
// The Vet version is fib.vet, and run.py compares both.

fn fib(n: i64) -> i64 {
    if n < 2 {
        return n;
    }
    fib(n - 1) + fib(n - 2)
}

fn main() {
    println!("{}", fib(41));
}
