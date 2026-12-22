const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Node {
    left: u32,
    right: u32,
}

fn build(nodes: &mut Vec<Node>, depth: u32) -> u32 {
    let mut node = Node { left: NONE, right: NONE };
    if depth > 0 {
        node.left = build(nodes, depth - 1);
        node.right = build(nodes, depth - 1);
    }
    nodes.push(node);
    nodes.len() as u32 - 1
}

fn count(nodes: &[Node], at: u32) -> u32 {
    let n = nodes[at as usize];
    if n.left == NONE { 1 } else { 1 + count(nodes, n.left) + count(nodes, n.right) }
}

fn tree(depth: u32) -> u32 {
    let mut nodes = vec![];
    let root = build(&mut nodes, depth);
    count(&nodes, root)
}

fn main() {
    let deepest = std::env::args().nth(1).map_or(18, |a| a.parse::<u32>().unwrap());
    println!("stretch tree of depth {}: {}", deepest + 1, tree(deepest + 1));
    let mut long = vec![];
    let root = build(&mut long, deepest);
    for depth in (4..=deepest).step_by(2) {
        let rounds = 1u32 << (deepest - depth + 4);
        let total: u32 = (0..rounds).map(|_| tree(depth)).sum();
        println!("{rounds} trees of depth {depth}: {total}");
    }
    println!("long lived tree of depth {deepest}: {}", count(&long, root));
}
