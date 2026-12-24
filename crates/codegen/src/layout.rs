use crate::flow::{Flow, NO_LOOP};
use crate::frame::{Needs, is_short_tail};
use crate::mir::*;
use crate::resolve::Allocation;
use std::cmp::{Ordering, Reverse};
use std::collections::BinaryHeap;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Terminal {
    None,
    Jump(u32),
    Branch(u32, u32),
    Table,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum FrameState {
    None,
    Starts,
    Built,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Any,
    Within,
    Aligned,
}

#[derive(Clone)]
pub struct Node {
    pub block: Option<MBlock>,
    pub enter: Option<u32>,
    pub leave: Option<u32>,
    pub term: Terminal,
    pub place: Place,
    pub leads: bool,
    pub repeats: u32,
    pub frame: FrameState,
    pub freq: f32,
}

pub struct Layout {
    pub nodes: Vec<Node>,
    pub order: Vec<u32>,
    pub target: Vec<u32>,
}

pub const NONE: u32 = u32::MAX;
const ALIGN_FREQUENCY: f32 = 2.0;
const WITHIN_FREQUENCY: f32 = 0.0625;
const WRAP_FREQUENCY: f32 = 0.95;
const BACK_EDGE_BONUS: f32 = 1.5;
const FEWEST_HANDLERS: usize = 4;
const LONGEST_DISPATCH: usize = 32;
const MOST_REPEATED: usize = 4096;
const LONGEST_SHARED: usize = 6;
const MOST_SHARING: usize = 16;
const LONGEST_TEST: usize = 6;
const LONGEST_TESTS: usize = 12;
const SMALL_CHANCE: f32 = 0.2;
const REPEAT_FREQUENCY: f32 = 1.0;

pub fn layout<M: Machine>(f: &MFunc<M>, fl: &Flow, a: &Allocation, needs: &Needs, small: bool) -> Layout {
    let nb = f.blocks.len();
    let mut nodes: Vec<Node> = f.blocks.iter_enumerated().map(|(b, d)| Node { block: Some(b), enter: None, leave: None, term: Terminal::None, place: Place::Any, leads: false, repeats: NONE, frame: FrameState::Built, freq: d.freq }).collect();
    let mut target: Vec<u32> = f.succs.raw.iter().map(|s| s.block.0).collect();
    for (b, d) in f.blocks.iter_enumerated() {
        let single = d.succs.len() == 1;
        let own = nodes.len();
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
                let freq = d.freq * f.succs.raw[s].prob;
                let same = nodes[own..].iter().position(|n| n.term == Terminal::Jump(t.0) && a.edge(n.leave.unwrap()) == a.edge(s as u32));
                target[s] = (own + same.unwrap_or(nodes.len() - own)) as u32;
                match same {
                    Some(k) => nodes[own + k].freq += freq,
                    None => nodes.push(Node { block: None, enter: None, leave: Some(s as u32), term: Terminal::Jump(t.0), place: Place::Any, leads: false, repeats: NONE, frame: FrameState::Built, freq }),
                }
            }
        }
    }
    let empty = |n: u32| {
        let node = &nodes[n as usize];
        let Some(b) = node.block else { return None };
        let d = &f.blocks[b];
        let at = a.before.partition_point(|x| x.0 < d.insts.start);
        let quiet = a.before.get(at).is_none_or(|x| x.0 != d.insts.start);
        let jump = d.insts.len() == 1 && f.insts[d.insts.start as usize].op == M::Op::JMP;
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
    let mut target: Vec<u32> = target.iter().map(|t| forward(*t)).collect();
    let edge_targets: Vec<Terminal> = nodes[nb..].iter().map(|n| if let Terminal::Jump(t) = n.term { Terminal::Jump(forward(t)) } else { unreachable!() }).collect();
    for (n, t) in nodes[nb..].iter_mut().zip(edge_targets) {
        n.term = t;
    }
    for (b, d) in f.blocks.iter_enumerated() {
        let last = &f.insts[d.insts.end as usize - 1];
        let s = d.succs.range();
        nodes[b.0 as usize].term = match last.op {
            o if o == M::Op::JMP => Terminal::Jump(target[s.start]),
            o if o == M::Op::JCC => Terminal::Branch(target[s.start], target[s.start + 1]),
            o if o == M::Op::TABLE => Terminal::Table,
            _ => Terminal::None,
        };
    }
    place_frame(f, fl, &mut nodes, &mut target, needs);
    if !small {
        repeat_dispatch(f, fl, &mut nodes, &target);
        repeat_tests(f, fl, &mut nodes, &target);
    }
    let mut edges: Vec<(f32, u32, u32)> = vec![];
    for (b, d) in f.blocks.iter_enumerated() {
        let last = &f.insts[d.insts.end as usize - 1];
        let s = d.succs.range();
        let to = match nodes[b.0 as usize].term {
            Terminal::Jump(t) => [t, NONE],
            Terminal::Branch(t, e) => [t, e],
            Terminal::Table | Terminal::None => continue,
        };
        edges.extend(s.zip(to).map(|(k, t)| {
            let back = last.op == M::Op::JMP && t <= b.0;
            (nodes[b.0 as usize].freq * f.succs.raw[k].prob * if back { BACK_EDGE_BONUS } else { 1.0 }, b.0, t)
        }));
    }
    for (i, n) in nodes.iter().enumerate().skip(nb) {
        match (n.term, n.block) {
            (Terminal::Jump(t), _) => edges.push((n.freq, i as u32, t)),
            (Terminal::Branch(t, e), Some(b)) => {
                let s = f.blocks[b].succs.range().start;
                edges.push((n.freq * f.succs.raw[s].prob, i as u32, t));
                edges.push((n.freq * f.succs.raw[s + 1].prob, i as u32, e));
            }
            _ => {}
        }
    }
    let reached = reachable(&nodes, f, &target);
    edges.retain(|e| reached[e.1 as usize]);
    let mut enters = vec![0u32; nodes.len()];
    edges.iter().for_each(|e| enters[e.2 as usize] += 1);
    let shared = |n: u32| M::ONE_WAY_FIRST && enters[n as usize] > 1;
    edges.sort_by(|a, b| b.0.total_cmp(&a.0).then(shared(a.2).cmp(&shared(b.2))));
    let order = place(&nodes, &edges, &reached);
    let mut out = Layout { nodes, order, target };
    mark_aligned(&mut out, &edges, fl);
    out
}

fn each_next<M: Machine>(node: &Node, f: &MFunc<M>, target: &[u32], mut go: impl FnMut(u32)) {
    match node.term {
        Terminal::None => {}
        Terminal::Jump(t) => go(t),
        Terminal::Branch(t, e) => {
            go(e);
            go(t);
        }
        Terminal::Table => f.blocks[node.block.unwrap()].succs.range().for_each(|s| go(target[s])),
    }
}

fn spread<M: Machine>(nodes: &[Node], f: &MFunc<M>, target: &[u32], mut work: Vec<u32>, enters: impl Fn(u32) -> bool) -> Vec<bool> {
    let mut seen = vec![false; nodes.len()];
    work.iter().for_each(|n| seen[*n as usize] = true);
    while let Some(n) = work.pop() {
        each_next(&nodes[n as usize], f, target, |t| {
            if !seen[t as usize] && enters(t) {
                seen[t as usize] = true;
                work.push(t);
            }
        });
    }
    seen
}

fn reachable<M: Machine>(nodes: &[Node], f: &MFunc<M>, target: &[u32]) -> Vec<bool> {
    spread(nodes, f, target, vec![0], |_| true)
}

fn place_frame<M: Machine>(f: &MFunc<M>, fl: &Flow, nodes: &mut Vec<Node>, target: &mut [u32], needs: &Needs) {
    let reached = reachable(nodes, f, target);
    let need = |n: &Node| n.block.is_some_and(|b| needs.blocks[b.0 as usize]) || [n.enter, n.leave].into_iter().flatten().any(|e| needs.edges[e as usize]);
    let mut seeds: Vec<u32> = (0..nodes.len() as u32).filter(|n| reached[*n as usize] && need(&nodes[*n as usize])).collect();
    if seeds.is_empty() {
        nodes.iter_mut().for_each(|n| n.frame = FrameState::None);
        return;
    }
    let tail: Vec<bool> = nodes.iter().map(|n| n.enter.is_none() && !need(n) && n.block.is_some_and(|b| b.0 != 0 && is_short_tail(f, b))).collect();
    let source = |n: u32| match nodes[n as usize].block {
        Some(b) => b,
        None => fl.edge_source(nodes[n as usize].leave.unwrap()),
    };
    let (start, mixed, framed) = loop {
        let framed = spread(nodes, f, target, seeds.clone(), |t| !tail[t as usize]);
        if framed[0] {
            nodes[0].frame = FrameState::Starts;
            return;
        }
        let mut inside = vec![false; nodes.len()];
        let mut entered = vec![false; nodes.len()];
        for (i, n) in nodes.iter().enumerate().filter(|n| reached[n.0]) {
            let from = if framed[i] { &mut inside } else { &mut entered };
            each_next(n, f, target, |t| from[t as usize] = true);
        }
        let entries: Vec<u32> = (0..nodes.len() as u32).filter(|&n| framed[n as usize] && entered[n as usize]).collect();
        if let [only] = entries[..] {
            break (only, inside[only as usize], framed);
        }
        let mut above = entries.iter().map(|&n| if nodes[n as usize].block.is_some() { fl.idom[source(n)] } else { source(n) }).reduce(|a, b| fl.intersect(a, b)).unwrap();
        while !reached[above.0 as usize] || framed[above.0 as usize] {
            above = fl.idom[above];
        }
        seeds.push(above.0);
    };
    let probability = |n: &Node, k: usize| n.block.map_or(1.0, |b| f.succs.raw[f.blocks[b].succs.range().start + k].prob);
    let mut freq = 0.0;
    for (_, n) in nodes.iter().enumerate().filter(|n| reached[n.0] && !framed[n.0]) {
        match n.term {
            Terminal::Branch(t, e) => freq += n.freq * [(t, 0), (e, 1)].iter().filter(|x| x.0 == start).map(|x| probability(n, x.1)).sum::<f32>(),
            _ => each_next(n, f, target, |t| if t == start { freq += n.freq }),
        }
    }
    if freq > WRAP_FREQUENCY {
        nodes[0].frame = FrameState::Starts;
        return;
    }
    for (n, inside) in nodes.iter_mut().zip(&framed) {
        n.frame = if *inside { FrameState::Built } else { FrameState::None };
    }
    if mixed {
        let edge = nodes.len() as u32;
        nodes.push(Node { block: None, enter: None, leave: None, term: Terminal::Jump(start), place: Place::Any, leads: false, repeats: NONE, frame: FrameState::Starts, freq });
        for i in (0..edge as usize).filter(|i| !framed[*i]) {
            redirect(f, nodes, target, i, |_, t| if t == start { edge } else { t });
        }
    } else {
        nodes[start as usize].frame = FrameState::Starts;
    }
    let mut copies = vec![NONE; tail.len()];
    for i in (0..tail.len()).filter(|i| framed[*i]) {
        redirect(f, nodes, target, i, |nodes, t| {
            if t as usize >= tail.len() || !tail[t as usize] {
                return t;
            }
            if copies[t as usize] == NONE {
                copies[t as usize] = nodes.len() as u32;
                nodes.push(Node { frame: FrameState::Built, freq: 0.0, ..nodes[t as usize].clone() });
            }
            copies[t as usize]
        });
    }
}

fn repeat_dispatch<M: Machine>(f: &MFunc<M>, fl: &Flow, nodes: &mut Vec<Node>, target: &[u32]) {
    let tables: Vec<MBlock> = f.blocks.iter_enumerated().filter(|(b, d)| nodes[b.0 as usize].term == Terminal::Table && fl.depth(*b) > 0 && d.succs.len() >= FEWEST_HANDLERS).map(|(b, _)| b).collect();
    for table in tables {
        let above = match fl.preds(table) {
            [p] if matches!(nodes[p.0.0 as usize].term, Terminal::Branch(t, e) if t != e && (t == table.0 || e == table.0)) => Some(p.0),
            [_] => continue,
            _ => None,
        };
        let head = above.unwrap_or(table);
        let size = f.blocks[table].insts.len() + above.map_or(0, |b| f.blocks[b].insts.len());
        let state = nodes[head.0 as usize].frame;
        if head.0 == 0 || state == FrameState::Starts || nodes[table.0 as usize].frame != state || size > LONGEST_DISPATCH {
            continue;
        }
        if nodes.iter().filter(|n| n.term == Terminal::Jump(head.0)).count() < FEWEST_HANDLERS {
            continue;
        }
        let same = |s: FrameState| (s == FrameState::None) == (state == FrameState::None);
        let ways = own_ways(f, nodes, target, head.0, |s| same(s));
        if ways.len() < FEWEST_HANDLERS || ways.len() * size > MOST_REPEATED {
            continue;
        }
        for &(i, second, freq) in &ways[1..] {
            let first = nodes.len() as u32;
            aim(&mut nodes[i as usize], second, first);
            nodes.push(Node { freq, ..nodes[head.0 as usize].clone() });
            if above.is_some() {
                let to = |t: u32| if t == table.0 { first + 1 } else { t };
                if let Terminal::Branch(t, e) = nodes[first as usize].term {
                    nodes[first as usize].term = Terminal::Branch(to(t), to(e));
                }
                nodes.push(Node { freq, ..nodes[table.0 as usize].clone() });
            }
        }
    }
}

fn aim(n: &mut Node, second: bool, to: u32) {
    n.term = match n.term {
        Terminal::Branch(_, e) if !second => Terminal::Branch(to, e),
        Terminal::Branch(t, _) => Terminal::Branch(t, to),
        _ => Terminal::Jump(to),
    };
}

fn ways_into<M: Machine>(f: &MFunc<M>, nodes: &[Node], reached: &[bool], to: u32, same: impl Fn(FrameState) -> bool) -> Vec<(u32, bool, f32)> {
    let mut out = vec![];
    for (i, n) in nodes.iter().enumerate().take(reached.len()).filter(|(i, n)| reached[*i] && same(n.frame)) {
        match (n.term, n.block) {
            (Terminal::Jump(t), _) if t == to => out.push((i as u32, false, n.freq)),
            (Terminal::Branch(t, e), Some(b)) if t != e => {
                let s = f.blocks[b].succs.range().start;
                out.extend([(t, false), (e, true)].iter().filter(|x| x.0 == to).map(|x| (i as u32, x.1, n.freq * f.succs.raw[s + x.1 as usize].prob)));
            }
            _ => {}
        }
    }
    out
}

fn own_ways<M: Machine>(f: &MFunc<M>, nodes: &mut Vec<Node>, target: &[u32], head: u32, same: impl Fn(FrameState) -> bool) -> Vec<(u32, bool, f32)> {
    let short = |n: &Node| n.enter.is_none() && n.frame != FrameState::Starts && n.block.is_some_and(|b| b.0 != 0 && f.blocks[b].insts.len() <= LONGEST_SHARED);
    let reached = reachable(nodes, f, target);
    for (i, _, _) in ways_into(f, nodes, &reached, head, &same) {
        if i == head || nodes[i as usize].term != Terminal::Jump(head) || !short(&nodes[i as usize]) {
            continue;
        }
        let into = ways_into(f, nodes, &reached, i, &same);
        if into.len() > MOST_SHARING {
            continue;
        }
        let from_table = f.blocks.iter_enumerated().any(|(b, d)| nodes[b.0 as usize].term == Terminal::Table && target[d.succs.range()].contains(&i));
        for &(from, second, freq) in into.iter().skip(!from_table as usize) {
            let copy = nodes.len() as u32;
            aim(&mut nodes[from as usize], second, copy);
            nodes.push(Node { freq, ..nodes[i as usize].clone() });
            nodes[i as usize].freq = (nodes[i as usize].freq - freq).max(0.0);
        }
    }
    let reached = reachable(nodes, f, target);
    ways_into(f, nodes, &reached, head, same)
}

fn repeat_tests<M: Machine>(f: &MFunc<M>, fl: &Flow, nodes: &mut Vec<Node>, target: &[u32]) {
    let size = |n: &Node| n.block.map_or(0, |b| f.blocks[b].insts.len());
    let is_test = |n: &Node| {
        let Some(b) = n.block.filter(|_| matches!(n.term, Terminal::Branch(t, e) if t != e)) else { return false };
        let l = fl.loop_of[b];
        let goes_on = || f.succs.raw[f.blocks[b].succs.range()].iter().all(|s| fl.loop_of[s.block] == l && !fl.is_header(s.block));
        n.enter.is_none() && n.frame != FrameState::Starts && size(n) <= LONGEST_TEST && l != NO_LOOP && fl.loops.iter().all(|x| x.parent != l) && goes_on()
    };
    let count = nodes.len();
    if !(1..count).any(|i| nodes[i].freq >= REPEAT_FREQUENCY && matches!(nodes[i].term, Terminal::Jump(t) if is_test(&nodes[t as usize]))) {
        return;
    }
    let reached = reachable(nodes, f, target);
    let mut falls = vec![false; count];
    let mut best = vec![NONE; count];
    for i in (0..count).filter(|i| reached[*i]) {
        match nodes[i].term {
            Terminal::Branch(t, e) => [t, e].into_iter().for_each(|t| falls[t as usize] = true),
            Terminal::Jump(t) if best[t as usize] == NONE || nodes[best[t as usize] as usize].freq < nodes[i].freq => best[t as usize] = i as u32,
            _ => {}
        }
    }
    for i in (0..count).filter(|i| reached[*i]) {
        let Terminal::Jump(mut t) = nodes[i].term else { continue };
        let freq = nodes[i].freq;
        if freq < REPEAT_FREQUENCY || falls[t as usize] || best[t as usize] == i as u32 {
            continue;
        }
        let (mut from, mut total) = (i, 0);
        loop {
            let test = &nodes[t as usize];
            total += size(test);
            if !is_test(test) || total > LONGEST_TESTS || test.frame != nodes[i].frame {
                break;
            }
            let Terminal::Branch(x, y) = test.term else { break };
            let probability = f.succs.raw[f.blocks[test.block.unwrap()].succs.range().start].prob;
            let copy = nodes.len() as u32;
            nodes.push(Node { freq, ..test.clone() });
            nodes[t as usize].freq = (nodes[t as usize].freq - freq).max(0.0);
            nodes[from].term = match nodes[from].term {
                Terminal::Branch(a, b) => Terminal::Branch(if a == t { copy } else { a }, if b == t { copy } else { b }),
                _ => Terminal::Jump(copy),
            };
            from = copy as usize;
            let next = [(x, probability), (y, 1.0 - probability)].into_iter().filter(|(t, p)| *p >= SMALL_CHANCE && is_test(&nodes[*t as usize])).max_by(|a, b| a.1.total_cmp(&b.1));
            let Some(next) = next else { break };
            t = next.0;
        }
    }
}

fn redirect<M: Machine>(f: &MFunc<M>, nodes: &mut Vec<Node>, target: &mut [u32], n: usize, mut to: impl FnMut(&mut Vec<Node>, u32) -> u32) {
    let term = match nodes[n].term {
        Terminal::None => Terminal::None,
        Terminal::Jump(t) => Terminal::Jump(to(nodes, t)),
        Terminal::Branch(t, e) => Terminal::Branch(to(nodes, t), to(nodes, e)),
        Terminal::Table => {
            for s in f.blocks[nodes[n].block.unwrap()].succs.range() {
                target[s] = to(nodes, target[s]);
            }
            Terminal::Table
        }
    };
    nodes[n].term = term;
}
struct Candidate {
    weight: f32,
    head: Reverse<u32>,
    chain: u32,
}
impl Ord for Candidate {
    fn cmp(&self, o: &Candidate) -> Ordering {
        self.weight.total_cmp(&o.weight).then(self.head.cmp(&o.head))
    }
}
impl PartialOrd for Candidate {
    fn partial_cmp(&self, o: &Candidate) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl PartialEq for Candidate {
    fn eq(&self, o: &Candidate) -> bool {
        self.cmp(o).is_eq()
    }
}
impl Eq for Candidate {}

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
    let candidate = |chain: u32, weight: f32| Candidate { weight, head: Reverse(heads[chain as usize]), chain };
    let mut left: BinaryHeap<Candidate> = (0..n as u32).filter(|i| heads[*i as usize] != NONE).map(|i| candidate(i, 0.0)).collect();
    let mut placed = vec![false; n];
    let mut order = Vec::with_capacity(n);
    let mut current = find(&mut chain, 0);
    loop {
        placed[current as usize] = true;
        let mut i = heads[current as usize];
        while i != NONE {
            order.push(i);
            i = next[i as usize];
        }
        for &(w, c) in &out_edges[current as usize] {
            if w > 0.0 && !placed[c as usize] {
                weight[c as usize] += w;
                left.push(candidate(c, weight[c as usize]));
            }
        }
        let next = std::iter::from_fn(|| left.pop()).find(|c| !placed[c.chain as usize]);
        let Some(best) = next else { break };
        current = best.chain;
    }
    order
}

fn mark_aligned(l: &mut Layout, edges: &[(f32, u32, u32)], fl: &Flow) {
    let mut above = vec![NONE; l.nodes.len()];
    for w in l.order.windows(2) {
        above[w[1] as usize] = w[0];
    }
    let mut place = vec![0u32; l.nodes.len()];
    l.order.iter().enumerate().for_each(|(k, n)| place[*n as usize] = k as u32);
    let mut last = vec![NONE; l.nodes.len()];
    for &(_, a, b) in edges {
        let (p, q) = (place[a as usize], place[b as usize]);
        if p >= q && (last[b as usize] == NONE || last[b as usize] < p) {
            last[b as usize] = p;
        }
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
    let mut entered: Vec<bool> = vec![false; l.nodes.len()];
    edges.iter().filter(|(_, a, b)| above[*b as usize] == *a).for_each(|(_, _, b)| entered[*b as usize] = true);
    for (i, n) in l.nodes.iter_mut().enumerate() {
        let looping = n.block.is_none_or(|b| fl.depth(b) > 0);
        n.repeats = last[i];
        n.place = if i == 0 || !looping || taken[i] <= fall[i] {
            Place::Any
        } else if taken[i] >= ALIGN_FREQUENCY && taken[i] > 4.0 * fall[i] {
            Place::Aligned
        } else if taken[i] >= WITHIN_FREQUENCY && n.repeats != NONE {
            Place::Within
        } else {
            Place::Any
        };
    }
    for w in l.order.windows(2).skip(1) {
        let (a, b) = (w[0] as usize, w[1] as usize);
        l.nodes[a].leads = !entered[a] && entered[b] && l.nodes[a].place == Place::Any && l.nodes[b].place != Place::Any;
    }
}
