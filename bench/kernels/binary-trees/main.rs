// Kernel binary-trees in Rust with indexes: the same steps and the same layout as main.vet, line
// for line. run.rs builds and compares them, with and without overflow checks. A `Vec` grows as a
// list of Vet does: 4 elements, then double.

#[derive(Clone, Copy)]
struct Node {
    left: i64,
    right: i64,
}

// Adds a tree with this depth to `nodes`, the children before their node. The result is the index
// of its top node. A node without children has the index -1 twice.
fn build(nodes: &mut Vec<Node>, depth: i64) -> i64 {
    if depth == 0 {
        nodes.push(Node { left: -1, right: -1 });
        return nodes.len() as i64 - 1;
    }
    let left = build(nodes, depth - 1);
    let right = build(nodes, depth - 1);
    nodes.push(Node { left, right });
    nodes.len() as i64 - 1
}

fn count(nodes: &[Node], top: i64) -> i64 {
    let node = nodes[top as usize];
    if node.left < 0 {
        return 1;
    }
    1 + count(nodes, node.left) + count(nodes, node.right)
}

// The nodes of a new tree with this depth, which is gone after this.
fn count_new(depth: i64) -> i64 {
    let mut nodes = Vec::new();
    let top = build(&mut nodes, depth);
    count(&nodes, top)
}

fn run(size: i64) {
    let mut most = size;
    if most < 6 {
        most = 6;
    }
    println!("{}", count_new(most + 1));
    let mut long_lived = Vec::new();
    let top = build(&mut long_lived, most);
    let mut depth = 4;
    let mut trees = 1i64;
    for _ in 0..most {
        trees = trees * 2;
    }
    while depth <= most {
        let mut sum = 0i64;
        for _ in 0..trees {
            sum = sum + count_new(depth);
        }
        println!("{trees}\n{sum}");
        depth = depth + 2;
        trees = trees / 4;
    }
    println!("{}", count(&long_lived, top));
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let n: i64 = args.first().map_or(16, |a| a.parse().unwrap_or(0));
    if args.len() > 1 || n < 1 || n > 24 {
        println!("usage: binary-trees [DEPTH]");
        std::process::exit(2);
    }
    run(n);
}
