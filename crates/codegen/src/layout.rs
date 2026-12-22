use crate::flow::Flow;
use crate::mir::*;
use crate::resolve::Allocation;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Terminal {
    None,
    Jump(u32),
    Branch(u8, u32, u32),
    Table,
}

pub struct Node {
    pub block: Option<MBlock>,
    pub enter: Option<u32>,
    pub leave: Option<u32>,
    pub term: Terminal,
    pub align: bool,
    freq: f32,
}

pub struct Layout {
    pub nodes: Vec<Node>,
    pub order: Vec<u32>,
    pub target: Vec<u32>,
}

const NONE: u32 = u32::MAX;
const ALIGN_FREQUENCY: f32 = 2.0;
const BACK_EDGE_BONUS: f32 = 1.5;

pub fn layout(f: &MFunc, fl: &Flow, a: &Allocation) -> Layout {
    let nb = f.blocks.len();
    let mut nodes: Vec<Node> = f.blocks.iter_enumerated().map(|(b, d)| Node { block: Some(b), enter: None, leave: None, term: Terminal::None, align: false, freq: d.freq }).collect();
    let mut target: Vec<u32> = f.succs.raw.iter().map(|s| s.block.0).collect();
    for (b, d) in f.blocks.iter_enumerated() {
        let single = d.succs.len() == 1;
        for s in d.succs.range() {
            if a.edge(s as u32).is_empty() {
                continue;
            }
            let t = f.succs.raw[s].block;
            if single {
                nodes[b.0 as usize].leave = Some(s as u32);
            } else if fl.preds(t).len() == 1 {
                nodes[t.0 as usize].enter = Some(s as u32);
            } else {
                target[s] = nodes.len() as u32;
                nodes.push(Node { block: None, enter: None, leave: Some(s as u32), term: Terminal::Jump(t.0), align: false, freq: d.freq * f.succs.raw[s].prob });
            }
        }
    }
    let empty = |n: u32| {
        let node = &nodes[n as usize];
        let Some(b) = node.block else { return None };
        let d = &f.blocks[b];
        let at = a.before.partition_point(|x| x.0 < d.insts.start);
        let quiet = a.before.get(at).is_none_or(|x| x.0 != d.insts.start);
        let jump = d.insts.len() == 1 && f.insts[d.insts.start as usize].op == Op::Jmp;
        if n != 0 && jump && quiet && node.enter.is_none() && node.leave.is_none() { Some(target[d.succs.range().start]) } else { None }
    };
    let forward = |mut n: u32| {
        for _ in 0..8 {
            match empty(n) {
                Some(t) => n = t,
                None => break,
            }
        }
        n
    };
    let target: Vec<u32> = target.iter().map(|t| forward(*t)).collect();
    let edge_targets: Vec<Terminal> = nodes[nb..].iter().map(|n| if let Terminal::Jump(t) = n.term { Terminal::Jump(forward(t)) } else { unreachable!() }).collect();
    for (n, t) in nodes[nb..].iter_mut().zip(edge_targets) {
        n.term = t;
    }
    let mut edges: Vec<(f32, u32, u32)> = vec![];
    for (b, d) in f.blocks.iter_enumerated() {
        let last = &f.insts[d.insts.end as usize - 1];
        let s = d.succs.range();
        let term = match last.op {
            Op::Jmp => Terminal::Jump(target[s.start]),
            Op::Jcc => Terminal::Branch(last.sub, target[s.start], target[s.start + 1]),
            Op::Table => Terminal::Table,
            _ => Terminal::None,
        };
        nodes[b.0 as usize].term = term;
        if term != Terminal::Table {
            edges.extend(s.map(|k| {
                let back = last.op == Op::Jmp && target[k] <= b.0;
                (d.freq * f.succs.raw[k].prob * if back { BACK_EDGE_BONUS } else { 1.0 }, b.0, target[k])
            }));
        }
    }
    for (i, n) in nodes.iter().enumerate().skip(nb) {
        if let Terminal::Jump(t) = n.term {
            edges.push((n.freq, i as u32, t));
        }
    }
    let reached = reachable(&nodes, f, &target);
    edges.retain(|e| reached[e.1 as usize]);
    edges.sort_by(|a, b| b.0.total_cmp(&a.0));
    let order = place(&nodes, &edges, &reached);
    let mut out = Layout { nodes, order, target };
    mark_aligned(&mut out, &edges, fl);
    out
}

fn reachable(nodes: &[Node], f: &MFunc, target: &[u32]) -> Vec<bool> {
    let mut seen = vec![false; nodes.len()];
    let mut work = vec![0u32];
    seen[0] = true;
    while let Some(n) = work.pop() {
        let mut go = |t: u32| {
            if !seen[t as usize] {
                seen[t as usize] = true;
                work.push(t);
            }
        };
        match nodes[n as usize].term {
            Terminal::None => {}
            Terminal::Jump(t) => go(t),
            Terminal::Branch(_, t, e) => {
                go(e);
                go(t);
            }
            Terminal::Table => f.blocks[nodes[n as usize].block.unwrap()].succs.range().for_each(|s| go(target[s])),
        }
    }
    seen
}

fn place(nodes: &[Node], edges: &[(f32, u32, u32)], reached: &[bool]) -> Vec<u32> {
    let n = nodes.len();
    let mut next = vec![NONE; n];
    let mut prev = vec![NONE; n];
    let mut chain: Vec<u32> = (0..n as u32).collect();
    fn find(c: &mut [u32], mut x: u32) -> u32 {
        while c[x as usize] != x {
            c[x as usize] = c[c[x as usize] as usize];
            x = c[x as usize];
        }
        x
    }
    for &(_, a, b) in edges {
        if b == 0 || next[a as usize] != NONE || prev[b as usize] != NONE {
            continue;
        }
        let (x, y) = (find(&mut chain, a), find(&mut chain, b));
        if x == y {
            continue;
        }
        next[a as usize] = b;
        prev[b as usize] = a;
        chain[y as usize] = x;
    }
    let mut weight = vec![0.0f32; n];
    let mut out_edges: Vec<Vec<(f32, u32)>> = vec![vec![]; n];
    for &(w, a, b) in edges {
        let (x, y) = (find(&mut chain, a), find(&mut chain, b));
        if x != y {
            out_edges[x as usize].push((w, y));
            out_edges[y as usize].push((w, x));
        }
    }
    let mut heads = vec![NONE; n];
    for i in 0..n as u32 {
        if reached[i as usize] && prev[i as usize] == NONE {
            heads[find(&mut chain, i) as usize] = i;
        }
    }
    let mut left: Vec<u32> = (0..n as u32).filter(|i| heads[*i as usize] != NONE).collect();
    let mut order = Vec::with_capacity(n);
    let mut current = find(&mut chain, 0);
    loop {
        left.retain(|c| *c != current);
        let mut i = heads[current as usize];
        while i != NONE {
            order.push(i);
            i = next[i as usize];
        }
        for &(w, c) in &out_edges[current as usize] {
            weight[c as usize] += w;
        }
        let Some(&best) = left.iter().max_by(|a, b| weight[**a as usize].total_cmp(&weight[**b as usize]).then(heads[**b as usize].cmp(&heads[**a as usize]))) else { break };
        current = best;
    }
    order
}

fn mark_aligned(l: &mut Layout, edges: &[(f32, u32, u32)], fl: &Flow) {
    let mut above = vec![NONE; l.nodes.len()];
    for w in l.order.windows(2) {
        above[w[1] as usize] = w[0];
    }
    let mut fall = vec![0.0f32; l.nodes.len()];
    let mut taken = vec![0.0f32; l.nodes.len()];
    for &(w, a, b) in edges {
        if above[b as usize] == a {
            fall[b as usize] += w;
        } else {
            taken[b as usize] += w;
        }
    }
    for (i, n) in l.nodes.iter_mut().enumerate() {
        let looping = n.block.is_none_or(|b| fl.depth(b) > 0);
        n.align = i != 0 && looping && taken[i] >= ALIGN_FREQUENCY && taken[i] > 4.0 * fall[i];
    }
}
