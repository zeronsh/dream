use crate::flow::{Flow, NO_LOOP};
use crate::frame::{Needs, Passage, Places, RARELY, is_short_tail, may_come_and_go, passages};
use crate::mir::*;
use crate::resolve::Allocation;
use dream_base::{BitSet, FxHashMap, FxHashSet};
use dream_ir::FuncId;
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
    Ends,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Any,
    Within,
    Aligned,
    OnALine,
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
    pub apart: Apart,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Apart {
    No,
    Unknown,
    GoesOn,
    GoesElsewhere,
}

pub struct Layout {
    pub nodes: Vec<Node>,
    pub order: Vec<u32>,
    pub target: Vec<u32>,
    pub elsewhere: Vec<Option<FuncId>>,
}

impl Layout {
    pub fn falls_into(&self, n: u32, next: u32) -> bool {
        match self.nodes[n as usize].term {
            Terminal::None | Terminal::Table => false,
            Terminal::Jump(t) => t == next,
            Terminal::Branch(t, e) => t == next || e == next,
        }
    }
}

pub const NONE: u32 = u32::MAX;
const ALIGN_FREQUENCY: f32 = 2.0;
const WITHIN_FREQUENCY: f32 = 0.0625;
const WRAP_FREQUENCY: f32 = 0.95;
const BACK_EDGE_BONUS: f32 = 1.5;
const MOST_WAYS_PAST_A_LOOP: f32 = 2.1;
const MOST_WAYS_PAST_A_BRANCH: f32 = 1.34;
const FEWEST_HANDLERS: usize = 4;
const LONGEST_DISPATCH: usize = 32;
const MOST_REPEATED: usize = 4096;
const LONGEST_SHARED: usize = 6;
const MOST_SHARING: usize = 16;
const LONGEST_TEST: usize = 6;
const LONGEST_TESTS: usize = 12;
const SMALL_CHANCE: f32 = 0.2;
const REPEAT_FREQUENCY: f32 = 1.0;
const MOST_ELSEWHERE: usize = 3;
const MOST_SPREAD: usize = 16;
const LONGEST_WAY: usize = 6;
const MOST_LOOKED_AT: usize = 64;

pub fn layout<M: Machine>(f: &MFunc<M>, fl: &Flow, a: &Allocation, needs: &Needs, small: bool) -> Layout {
    let nb = f.blocks.len();
    let mut nodes: Vec<Node> = f.blocks.iter_enumerated().map(|(b, d)| Node { block: Some(b), enter: None, leave: None, term: Terminal::None, place: Place::Any, leads: false, repeats: NONE, frame: FrameState::Built, freq: d.freq, apart: Apart::No }).collect();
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
                    None => nodes.push(Node { block: None, enter: None, leave: Some(s as u32), term: Terminal::Jump(t.0), place: Place::Any, leads: false, repeats: NONE, frame: FrameState::Built, freq, apart: Apart::No }),
                }
            }
        }
    }
    let empty = |n: u32| {
        let node = &nodes[n as usize];
        let Some(b) = node.block else { return None };
        let d = &f.blocks[b];
        let at = a.before.partition_point(|x| x.0 < d.insts.start);
        let quiet = a.before.get(at).is_none_or(|x| x.0 != d.insts.start || x.1 == x.2);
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
    place_frame(f, fl, a, &mut nodes, &mut target, needs, small);
    let mut handlers = vec![];
    if !small {
        handlers = repeat_dispatch(f, fl, &mut nodes, &target);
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
    let mut reached = reachable(&nodes, f, &target);
    let calls_on: Vec<Option<FuncId>> = nodes.iter().enumerate().map(|(n, node)| if n == 0 { None } else { only_calls_on(f, a, node) }).collect();
    let usual: Vec<bool> = nodes.iter().map(|n| if let Terminal::Branch(t, e) = n.term { calls_on[t as usize].is_some() != calls_on[e as usize].is_some() } else { false }).collect();
    edges.iter_mut().filter(|e| usual[e.1 as usize] && calls_on[e.2 as usize].is_some()).for_each(|e| e.0 = 0.0);
    let elsewhere = if M::BRANCHES_LEAVE { calls_on } else { vec![None; nodes.len()] };
    let mut in_tables = vec![false; nodes.len()];
    for b in f.blocks.ids().filter(|b| nodes[b.0 as usize].term == Terminal::Table) {
        f.blocks[b].succs.range().for_each(|s| in_tables[target[s] as usize] = true);
    }
    for n in (0..nodes.len()).filter(|n| elsewhere[*n].is_some() && !in_tables[*n]) {
        reached[n] = false;
    }
    edges.retain(|e| reached[e.1 as usize] && elsewhere[e.2 as usize].is_none());
    let mut enters = vec![0u32; nodes.len()];
    edges.iter().for_each(|e| enters[e.2 as usize] += 1);
    let shared = |n: u32| M::ONE_WAY_FIRST && enters[n as usize] > 1;
    edges.sort_by(|a, b| b.0.total_cmp(&a.0).then(shared(a.2).cmp(&shared(b.2))));
    let depth: Vec<u32> = nodes.iter().map(|n| if let (None, Terminal::Jump(t)) = (n.block, n.term) { t } else { NONE }).enumerate().map(|(i, t)| nodes[if t == NONE { i } else { t as usize }].block.map_or(0, |b| fl.depth(b))).collect();
    let order = place(&nodes, &edges, &reached, &depth);
    let mut out = Layout { nodes, order, target, elsewhere };
    let handlers = if M::LOG2_OF_HANDLERS != 0 { handlers_of(&handlers, f, &out) } else { vec![] };
    mark_aligned(&mut out, &edges, &handlers, fl);
    tell_apart(&mut out);
    if M::TELLS_JUMPS_APART && !small && f.chained() {
        tell_handlers_apart(f, fl, &mut out);
    }
    out
}

pub fn each_next<M: Machine>(node: &Node, f: &MFunc<M>, target: &[u32], mut go: impl FnMut(u32)) {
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

struct OneFrame {
    start: u32,
    mixed: bool,
    framed: Vec<bool>,
    freq: f32,
}

fn each_way<M: Machine>(n: &Node, f: &MFunc<M>, target: &[u32], mut go: impl FnMut(u32, f32)) {
    let mut ways = n.block.map_or(0..0, |b| f.blocks[b].succs.range());
    let mut freq = || ways.next().map_or(n.freq, |s| n.freq * f.succs.raw[s].prob);
    match n.term {
        Terminal::None => {}
        Terminal::Jump(t) => go(t, n.freq),
        Terminal::Branch(t, e) => {
            go(t, freq());
            go(e, freq());
        }
        Terminal::Table => ways.for_each(|s| go(target[s], n.freq * f.succs.raw[s].prob)),
    }
}

fn frame_where_needed_first<M: Machine>(f: &MFunc<M>, fl: &Flow, nodes: &[Node], target: &[u32], reached: &[bool], mut seeds: Vec<u32>, tail: &[bool]) -> Option<OneFrame> {
    let source = |n: u32| match nodes[n as usize].block {
        Some(b) => b,
        None => fl.edge_source(nodes[n as usize].leave.unwrap()),
    };
    let (start, mixed, framed) = loop {
        let framed = spread(nodes, f, target, seeds.clone(), |t| !tail[t as usize]);
        if framed[0] {
            return None;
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
    let freq = builds(f, nodes, target, reached, &framed, |t| t == start);
    (freq <= WRAP_FREQUENCY).then_some(OneFrame { start, mixed, framed, freq })
}

fn framed_in_places<M: Machine>(f: &MFunc<M>, a: &Allocation, nodes: &[Node], target: &[u32], reached: &[bool], need: &[bool]) -> Option<Vec<bool>> {
    let (blocks, edges) = passages(f, a)?;
    let parts: Vec<[Option<Passage>; 3]> = nodes.iter().map(|n| [n.enter.map(|e| edges[e as usize]), n.block.map(|b| blocks[b.0 as usize]), n.leave.map(|e| edges[e as usize])]).collect();
    let mut before = vec![Places::default(); nodes.len()];
    let mut wanted = vec![Places::default(); nodes.len()];
    let written: Vec<Places> = parts.iter().map(|p| p.iter().flatten().fold(Places::default(), |all, x| all.with(x.written))).collect();
    let live: Vec<usize> = (0..nodes.len()).filter(|n| reached[*n]).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for &n in &live {
            let after = before[n].with(written[n]);
            each_next(&nodes[n], f, target, |t| {
                let all = before[t as usize].with(after);
                changed |= all != before[t as usize];
                before[t as usize] = all;
            });
        }
    }
    let wanted_after = |wanted: &[Places], n: usize| {
        let mut all = Places::default();
        each_next(&nodes[n], f, target, |t| all = all.with(wanted[t as usize]));
        all
    };
    changed = true;
    while changed {
        changed = false;
        for &n in live.iter().rev() {
            let all = parts[n].iter().rev().flatten().fold(wanted_after(&wanted, n), |after, p| p.needed_before(after));
            changed |= all != wanted[n];
            wanted[n] = all;
        }
    }
    Some((0..nodes.len()).map(|n| reached[n] && (need[n] || before[n].meets(wanted[n]) || before[n].with(written[n]).meets(wanted_after(&wanted, n)))).collect())
}

fn builds<M: Machine>(f: &MFunc<M>, nodes: &[Node], target: &[u32], reached: &[bool], framed: &[bool], enters: impl Fn(u32) -> bool) -> f32 {
    let mut sum = 0.0;
    for (_, n) in nodes.iter().enumerate().filter(|n| reached[n.0] && !framed[n.0]) {
        each_way(n, f, target, |t, freq| if enters(t) { sum += freq });
    }
    sum
}

fn come_and_go<M: Machine>(f: &MFunc<M>, nodes: &mut Vec<Node>, target: &mut [u32], reached: &[bool], framed: &[bool]) {
    for (n, inside) in nodes.iter_mut().zip(framed) {
        n.frame = if *inside { FrameState::Built } else { FrameState::None };
    }
    let mut doors = vec![NONE; framed.len()];
    for i in (0..framed.len()).filter(|i| reached[*i]) {
        redirect(f, nodes, target, i, |nodes, t| {
            if t as usize >= framed.len() || framed[t as usize] == framed[i] {
                return t;
            }
            if doors[t as usize] == NONE {
                doors[t as usize] = nodes.len() as u32;
                let frame = if framed[i] { FrameState::Ends } else { FrameState::Starts };
                nodes.push(Node { block: None, enter: None, leave: None, term: Terminal::Jump(t), place: Place::Any, leads: false, repeats: NONE, frame, freq: 0.0, apart: Apart::No });
            }
            doors[t as usize]
        });
    }
    let mut freq = vec![0.0; nodes.len()];
    nodes[..framed.len()].iter().zip(reached).filter(|n| *n.1).for_each(|n| each_way(n.0, f, target, |t, w| freq[t as usize] += w));
    nodes.iter_mut().zip(freq).skip(framed.len()).for_each(|(n, freq)| n.freq = freq);
}

fn place_frame<M: Machine>(f: &MFunc<M>, fl: &Flow, a: &Allocation, nodes: &mut Vec<Node>, target: &mut [u32], needs: &Needs, small: bool) {
    let reached = reachable(nodes, f, target);
    let need = |n: &Node| n.block.is_some_and(|b| needs.blocks[b.0 as usize]) || [n.enter, n.leave].into_iter().flatten().any(|e| needs.edges[e as usize]);
    let need: Vec<bool> = nodes.iter().zip(&reached).map(|(n, reached)| *reached && need(n)).collect();
    let seeds: Vec<u32> = (0..nodes.len() as u32).filter(|n| need[*n as usize]).collect();
    if seeds.is_empty() {
        nodes.iter_mut().for_each(|n| n.frame = FrameState::None);
        return;
    }
    let tail: Vec<bool> = nodes.iter().zip(&need).map(|(n, need)| n.enter.is_none() && !need && n.block.is_some_and(|b| b.0 != 0 && is_short_tail(f, b))).collect();
    let one = frame_where_needed_first(f, fl, nodes, target, &reached, seeds, &tail);
    let most = one.as_ref().map_or(1.0, |o| o.freq) * RARELY;
    if !need[0] && may_come_and_go(f, small) && builds(f, nodes, target, &reached, &need, |t| need[t as usize]) < most
        && let Some(framed) = framed_in_places(f, a, nodes, target, &reached, &need)
        && !framed[0]
        && builds(f, nodes, target, &reached, &framed, |t| framed[t as usize]) < most
    {
        return come_and_go(f, nodes, target, &reached, &framed);
    }
    let Some(OneFrame { start, mixed, framed, freq }) = one else {
        nodes[0].frame = FrameState::Starts;
        return;
    };
    for (n, inside) in nodes.iter_mut().zip(&framed) {
        n.frame = if *inside { FrameState::Built } else { FrameState::None };
    }
    if mixed {
        let edge = nodes.len() as u32;
        nodes.push(Node { block: None, enter: None, leave: None, term: Terminal::Jump(start), place: Place::Any, leads: false, repeats: NONE, frame: FrameState::Starts, freq, apart: Apart::No });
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

fn only_calls_on<M: Machine>(f: &MFunc<M>, a: &Allocation, n: &Node) -> Option<FuncId> {
    let b = n.block.filter(|_| n.frame == FrameState::None && n.enter.is_none() && n.leave.is_none())?;
    let d = &f.blocks[b];
    let ins = &f.insts[d.insts.start as usize];
    let at = a.before.partition_point(|x| x.0 < d.insts.start);
    let quiet = a.before.get(at).is_none_or(|x| x.0 != d.insts.start || x.1 == x.2);
    if d.insts.len() != 1 || ins.op != M::Op::TAIL_CALL || !quiet || ins.disp != 0 || ins.has(MInst::<M>::HAS_MEM) {
        return None;
    }
    let call = &f.calls[ins.imm as usize];
    call.target.filter(|_| !call.through_slot)
}

fn repeat_dispatch<M: Machine>(f: &MFunc<M>, fl: &Flow, nodes: &mut Vec<Node>, target: &[u32]) -> Vec<MBlock> {
    let mut repeated = vec![];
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
        let mut entered = vec![];
        let ways = own_ways(f, nodes, target, head.0, |s| same(s), &mut entered);
        if ways.len() < FEWEST_HANDLERS || ways.len() * size > MOST_REPEATED {
            continue;
        }
        let steers = M::TELLS_JUMPS_APART.then(|| Steers::new(f, fl, head, table));
        let goes: Vec<Apart> = ways.iter().map(|w| steers.as_ref().map_or(Apart::No, |s| s.of(&entered, nodes, w.0, w.1))).collect();
        nodes[table.0 as usize].apart = goes[0];
        for (&(i, second, freq), goes) in ways[1..].iter().zip(&goes[1..]) {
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
            nodes.last_mut().unwrap().apart = *goes;
        }
        repeated.push(table);
    }
    repeated
}

struct Steers<'a, M: Machine> {
    f: &'a MFunc<M>,
    fl: &'a Flow,
    head: MBlock,
    made: FxHashMap<VReg, Made>,
    index: Vec<usize>,
    own: Option<VReg>,
    changing: Vec<VReg>,
}

const OWN: u8 = 1;
const LOADED: u8 = 2;
const OTHER: u8 = 4;
const UNKNOWN: u8 = 8;

#[derive(Clone, Copy)]
enum Made {
    Inst(u32),
    Param(MBlock, usize),
}

fn makers<M: Machine>(f: &MFunc<M>) -> FxHashMap<VReg, Made> {
    let mut made = FxHashMap::default();
    for (b, d) in f.blocks.iter_enumerated() {
        made.extend(f.regs[d.params].iter().enumerate().map(|(k, v)| (*v, Made::Param(b, k))));
        for i in d.insts.clone() {
            let ins = &f.insts[i as usize];
            made.extend(f.opnds(ins)[..ins.ndefs as usize].iter().map(|o| (o.v, Made::Inst(i))));
        }
    }
    made
}

impl<'a, M: Machine> Steers<'a, M> {
    fn new(f: &'a MFunc<M>, fl: &'a Flow, head: MBlock, table: MBlock) -> Self {
        let mut s = Steers { f, fl, head, made: makers(f), index: vec![], own: None, changing: vec![] };
        let jump = f.blocks[table].insts.end as usize - 1;
        let mut work = vec![f.ops[f.insts[jump].ops as usize].v];
        let mut seen = FxHashSet::default();
        while let Some(v) = work.pop() {
            if !seen.insert(v) || seen.len() > MOST_LOOKED_AT {
                continue;
            }
            match s.made.get(&v) {
                Some(Made::Param(b, k)) if *b == head => s.index.push(*k),
                Some(Made::Inst(i)) if [head, table].iter().any(|b| f.blocks[*b].insts.contains(i)) => work.extend(s.uses(*i)),
                _ => {}
            }
        }
        s
    }
    fn uses(&self, i: u32) -> impl Iterator<Item = VReg> {
        let ins = &self.f.insts[i as usize];
        self.f.opnds(ins)[ins.ndefs as usize..].iter().map(|o| o.v)
    }
    fn of(&self, entered: &[(u32, u32, bool)], nodes: &[Node], node: u32, second: bool) -> Apart {
        let edge = |n: u32, second: bool| match nodes[n as usize].block {
            Some(b) => Some(self.f.blocks[b].succs.range().start + second as usize),
            None => nodes[n as usize].leave.map(|s| s as usize),
        };
        let above = entered.iter().find(|e| e.0 == node).and_then(|e| edge(e.1, e.2));
        let mut way: Vec<usize> = above.into_iter().chain(edge(node, second)).collect();
        if way.is_empty() {
            return Apart::GoesElsewhere;
        }
        let mut last = self.f.succs.raw[*way.last().unwrap()].block;
        while last != self.head && way.len() < LONGEST_WAY {
            let Some(s) = self.f.blocks[last].succs.range().next() else { break };
            way.push(s);
            last = self.f.succs.raw[s].block;
        }
        if last != self.head {
            return Apart::GoesElsewhere;
        }
        let (into, before) = way.split_last().unwrap();
        let args = &self.f.regs[self.f.succs.raw[*into].args];
        let goes_on = self.index.iter().all(|k| {
            let mut left = MOST_LOOKED_AT;
            self.follows(args[*k], before, &mut left) == OWN
        });
        if goes_on { Apart::GoesOn } else { Apart::GoesElsewhere }
    }
    fn hands_on(&mut self, last: &MInst<M>) -> Apart {
        let f = self.f;
        let all = f.opnds(last);
        let mut work: Vec<VReg> = match last.has(MInst::<M>::HAS_MEM) {
            true => [last.mbase, last.mindex].iter().filter(|k| **k != NO_OPND).map(|k| all[*k as usize].v).collect(),
            false => all.last().map(|o| o.v).into_iter().collect(),
        };
        let mut seen = FxHashSet::default();
        let mut handed: &[Opnd] = &[];
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            if seen.len() > MOST_LOOKED_AT {
                return Apart::Unknown;
            }
            match self.made.get(&v) {
                Some(Made::Param(b, k)) => work.extend(self.fl.preds(*b).iter().map(|p| f.regs[f.succs.raw[p.1 as usize].args][*k])),
                Some(Made::Inst(i)) if f.insts[*i as usize].op == M::Op::ARGS => handed = f.opnds(&f.insts[*i as usize]),
                Some(Made::Inst(i)) => work.extend(self.uses(*i)),
                None => {}
            }
        }
        let own = |o: &Opnd| handed.iter().find(|own| own.con == Con::Fixed && own.arg == o.arg).map(|own| own.v);
        let given: Vec<(Option<VReg>, VReg)> = all.iter().filter(|o| o.con == Con::Fixed).map(|o| (own(o), self.copied(o.v))).collect();
        self.changing = given.iter().filter(|(own, now)| *own != Some(*now)).filter_map(|g| g.0).collect();
        let mut goes = Apart::Unknown;
        let mut constant = false;
        for (own, now) in given {
            if own == Some(now) {
                continue;
            }
            self.own = own;
            let steers = seen.contains(&now) || own.is_some_and(|own| seen.contains(&own));
            match self.follows(now, &[], &mut { MOST_LOOKED_AT }) {
                0 => constant = true,
                _ if !steers => {}
                OWN => goes = Apart::GoesOn,
                x if x & UNKNOWN != 0 || x & (OWN | LOADED) == LOADED => {}
                _ => return Apart::GoesElsewhere,
            }
        }
        if goes == Apart::Unknown && constant { Apart::GoesElsewhere } else { goes }
    }
    fn copied(&self, mut v: VReg) -> VReg {
        while let Some(Made::Inst(i)) = self.made.get(&v) && self.f.insts[*i as usize].op == M::Op::COPY {
            v = self.uses(*i).next().unwrap();
        }
        v
    }
    fn sources(&self, v: VReg) -> Option<Vec<VReg>> {
        let mut seen = FxHashSet::default();
        let mut own = vec![];
        let mut work = vec![v];
        while let Some(v) = work.pop() {
            if !seen.insert(v) {
                continue;
            }
            match self.made.get(&v) {
                Some(&Made::Param(b, k)) if b != self.head => {
                    if seen.len() + self.fl.preds(b).len() > MOST_LOOKED_AT {
                        return None;
                    }
                    work.extend(self.fl.preds(b).iter().map(|p| self.f.regs[self.f.succs.raw[p.1 as usize].args][k]));
                }
                _ => own.push(v),
            }
        }
        Some(own)
    }
    fn follows(&self, v: VReg, before: &[usize], left: &mut usize) -> u8 {
        if *left == 0 {
            return UNKNOWN;
        }
        *left -= 1;
        let Some(made) = self.made.get(&v) else { return 0 };
        match *made {
            Made::Param(b, k) if b == self.head => if self.index.contains(&k) { OWN } else { OTHER },
            Made::Param(b, k) => {
                if let Some(at) = before.iter().rposition(|s| self.f.succs.raw[*s].block == b) {
                    return self.follows(self.f.regs[self.f.succs.raw[before[at]].args][k], &before[..at], left);
                }
                let Some(sources) = self.sources(v) else { return UNKNOWN };
                let all: Vec<u8> = sources.into_iter().map(|v| self.follows(v, &[], left)).collect();
                if all.iter().all(|x| *x == OWN) { OWN } else { all.iter().fold(OTHER, |a, b| a | b) }
            }
            Made::Inst(i) => {
                let ins = &self.f.insts[i as usize];
                if ins.op == M::Op::ARGS {
                    return if self.own == Some(v) { OWN } else if self.changing.contains(&v) { OTHER } else { 0 };
                }
                if ins.op.is_call() || ins.op.is_machine() {
                    return UNKNOWN;
                }
                let reads = ins.has(MInst::<M>::READS);
                let itself = if reads { LOADED } else { 0 } | if ins.reads_flags() { OTHER } else { 0 };
                let place = |k: usize| reads && ins.has(MInst::<M>::HAS_MEM) && (k == ins.mbase as usize || k == ins.mindex as usize);
                let uses = self.f.opnds(ins).iter().enumerate().skip(ins.ndefs as usize).filter(|o| !place(o.0));
                uses.fold(itself, |parts, (_, o)| parts | self.follows(o.v, before, left))
            }
        }
    }
}

fn tell_handlers_apart<M: Machine>(f: &MFunc<M>, fl: &Flow, l: &mut Layout) {
    let mut steers = Steers { f, fl, head: MBlock(u32::MAX), made: makers(f), index: vec![], own: None, changing: vec![] };
    for n in &mut l.nodes {
        let Some(b) = n.block else { continue };
        let last = &f.insts[f.blocks[b].insts.end as usize - 1];
        if last.op == M::Op::TAIL_CALL_IND {
            n.apart = steers.hands_on(last);
        }
    }
}

fn tell_apart(l: &mut Layout) {
    let mut tables: FxHashMap<MBlock, (usize, usize)> = FxHashMap::default();
    let jumps: Vec<u32> = l.order.iter().copied().filter(|n| l.nodes[*n as usize].apart != Apart::No).collect();
    for node in jumps.iter().map(|n| &l.nodes[*n as usize]) {
        let (elsewhere, all) = tables.entry(node.block.unwrap()).or_default();
        *elsewhere += (node.apart == Apart::GoesElsewhere) as usize;
        *all += 1;
    }
    for n in jumps {
        let node = &mut l.nodes[n as usize];
        let (elsewhere, all) = tables[&node.block.unwrap()];
        if elsewhere == 0 || elsewhere * MOST_ELSEWHERE > all {
            node.apart = if all <= MOST_SPREAD { Apart::Unknown } else { Apart::No };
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

fn own_ways<M: Machine>(f: &MFunc<M>, nodes: &mut Vec<Node>, target: &[u32], head: u32, same: impl Fn(FrameState) -> bool, entered: &mut Vec<(u32, u32, bool)>) -> Vec<(u32, bool, f32)> {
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
        entered.extend(into.first().filter(|_| !from_table).map(|w| (i, w.0, w.1)));
        for &(from, second, freq) in into.iter().skip(!from_table as usize) {
            let copy = nodes.len() as u32;
            entered.push((copy, from, second));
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
    let mut nesting = BitSet::new(fl.loops.len());
    fl.loops.iter().filter(|x| x.parent != NO_LOOP).for_each(|x| _ = nesting.insert(x.parent as usize));
    let is_test = |n: &Node| {
        let Some(b) = n.block.filter(|_| matches!(n.term, Terminal::Branch(t, e) if t != e)) else { return false };
        let l = fl.loop_of[b];
        let goes_on = || f.succs.raw[f.blocks[b].succs.range()].iter().all(|s| fl.loop_of[s.block] == l && !fl.is_header(s.block));
        n.enter.is_none() && n.frame != FrameState::Starts && size(n) <= LONGEST_TEST && l != NO_LOOP && !nesting.contains(l as usize) && goes_on()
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

fn find(c: &mut [u32], mut x: u32) -> u32 {
    while c[x as usize] != x {
        c[x as usize] = c[c[x as usize] as usize];
        x = c[x as usize];
    }
    x
}

fn lay_ways_between(edges: &[(f32, u32, u32)], chain: &mut [u32], next: &mut [u32], prev: &mut [u32]) {
    let mut leaving: Vec<u32> = (0..edges.len() as u32).collect();
    leaving.sort_by_key(|e| edges[*e as usize].1);
    let weight = |a: u32, b: u32| {
        let from = leaving.partition_point(|e| edges[*e as usize].1 < a);
        leaving[from..].iter().map(|e| edges[*e as usize]).take_while(|e| e.1 == a).filter(|e| e.2 == b).map(|e| e.0).sum::<f32>()
    };
    for &(w, a, b) in edges {
        let after = next[a as usize];
        if b == 0 || after == NONE || prev[b as usize] != NONE || find(chain, a) == find(chain, b) {
            continue;
        }
        let mut last = b;
        while next[last as usize] != NONE {
            last = next[last as usize];
        }
        let back = weight(last, after);
        if back > 0.0 && w + back > weight(a, after) {
            next[a as usize] = b;
            prev[b as usize] = a;
            next[last as usize] = after;
            prev[after as usize] = last;
            let (x, y) = (find(chain, a), find(chain, b));
            chain[y as usize] = x;
        }
    }
}

fn end_with_the_way_out(nodes: &[Node], edges: &[(f32, u32, u32)], depth: &[u32], next: &mut [u32], prev: &mut [u32]) {
    let ends: Vec<(f32, u32, u32)> = edges
        .iter()
        .filter(|&&(_, end, head)| {
            let jumps = match nodes[end as usize].term {
                Terminal::Jump(_) => true,
                Terminal::Branch(t, e) => t != e && (t == end || e == end),
                _ => false,
            };
            jumps && head != 0 && head != end && next[end as usize] == NONE && prev[head as usize] == NONE
        })
        .copied()
        .collect();
    let mut leaves: FxHashMap<u32, (f32, u32)> = FxHashMap::default();
    edges.iter().filter(|e| depth[e.2 as usize] < depth[e.1 as usize]).for_each(|e| _ = leaves.insert(e.1, (e.0, e.2)));
    let mut into = vec![0.0f32; nodes.len()];
    edges.iter().for_each(|e| into[e.2 as usize] += e.0);
    for (often, end, head) in ends {
        let most = if matches!(nodes[end as usize].term, Terminal::Jump(_)) { MOST_WAYS_PAST_A_BRANCH } else { MOST_WAYS_PAST_A_LOOP };
        if often * most < into[head as usize] {
            continue;
        }
        let (mut last, mut at) = (None, head);
        while next[at as usize] != NONE {
            let below = next[at as usize];
            if let (Terminal::Branch(t, e), Some(&(way, out))) = (nodes[at as usize].term, leaves.get(&at))
                && t != e
                && out != below
                && way < often
                && last.is_none_or(|(most, _)| way > most)
            {
                last = Some((way, at));
            }
            at = below;
        }
        let Some((_, last)) = last.filter(|_| at == end) else { continue };
        let first = next[last as usize];
        (next[end as usize], prev[head as usize]) = (head, end);
        (next[last as usize], prev[first as usize]) = (NONE, NONE);
    }
}

fn place(nodes: &[Node], edges: &[(f32, u32, u32)], reached: &[bool], depth: &[u32]) -> Vec<u32> {
    let n = nodes.len();
    let mut next = vec![NONE; n];
    let mut prev = vec![NONE; n];
    let mut chain: Vec<u32> = (0..n as u32).collect();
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
    lay_ways_between(edges, &mut chain, &mut next, &mut prev);
    end_with_the_way_out(nodes, edges, depth, &mut next, &mut prev);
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

fn handlers_of<M: Machine>(tables: &[MBlock], f: &MFunc<M>, l: &Layout) -> Vec<bool> {
    let mut found = vec![false; if tables.is_empty() { 0 } else { l.nodes.len() }];
    tables.iter().flat_map(|b| f.blocks[*b].succs.range()).for_each(|s| found[l.target[s] as usize] = true);
    found
}

fn mark_aligned(l: &mut Layout, edges: &[(f32, u32, u32)], handlers: &[bool], fl: &Flow) {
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
        n.place = if i == 0 || !looping {
            Place::Any
        } else if handlers.get(i) == Some(&true) && !entered[i] {
            Place::OnALine
        } else if taken[i] <= fall[i] {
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
