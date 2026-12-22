use std::cmp::Reverse;
use std::collections::BinaryHeap;

#[derive(Clone, Copy)]
struct Edge {
    to: u32,
    cost: u32,
}

struct Graph {
    first: Vec<u32>,
    edges: Vec<Edge>,
}

impl Graph {
    fn random(nodes: usize, degree: usize) -> Graph {
        let mut state = 17u64;
        let mut g = Graph { first: Vec::with_capacity(nodes + 1), edges: Vec::with_capacity(nodes * degree) };
        for node in 0..nodes {
            g.first.push(g.edges.len() as u32);
            for k in 0..degree {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let to = if k == 0 { (node + 1) % nodes } else { (state >> 33) as usize % nodes };
                g.edges.push(Edge { to: to as u32, cost: (state >> 20) as u32 % 1000 + 1 });
            }
        }
        g.first.push(g.edges.len() as u32);
        g
    }
    fn distances(&self, start: usize) -> Vec<u64> {
        let mut best = vec![u64::MAX; self.first.len() - 1];
        let mut todo = BinaryHeap::new();
        best[start] = 0;
        todo.push(Reverse((0, start as u32)));
        while let Some(Reverse((d, node))) = todo.pop() {
            let node = node as usize;
            if d > best[node] {
                continue;
            }
            for &Edge { to, cost } in &self.edges[self.first[node] as usize..self.first[node + 1] as usize] {
                let through = d + cost as u64;
                if through < best[to as usize] {
                    best[to as usize] = through;
                    todo.push(Reverse((through, to)));
                }
            }
        }
        best
    }
}

fn main() {
    let nodes = std::env::args().nth(1).map_or(200000, |a| a.parse::<usize>().unwrap());
    let g = Graph::random(nodes, 6);
    let (mut sum, mut furthest) = (0u64, 0u64);
    for start in 0..3 {
        for d in g.distances(start) {
            sum += d;
            furthest = furthest.max(d);
        }
    }
    println!("{sum} {furthest}");
}
