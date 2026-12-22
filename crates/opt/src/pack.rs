use crate::alias::{Place, Pointers, meet, overlap_for_sure};
use crate::loops::edit::{Subst, replace_uses};
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const PACK: Pass = Pass { name: "pack", run };

const WIDTHS: [u32; 2] = [32, 16];
const LARGEST_BLOCK: usize = 4096;
const MOST_ACCESSES: usize = 512;
const FEWEST_INT_LANES: usize = 4;
const DEEPEST: u32 = 24;
const PARTNERS: usize = 4;
const BUDGET: usize = 40_000;
const WORTH: f32 = 1.0;

fn run(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let f = &body.f;
    let seeds = |b: Block| f.blocks[b].insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Store(v, ..) if packable(f.ty(v))) || is_slow(&f.insts[**i].op)).nth(1).is_some();
    let blocks: Vec<Block> = cfg.rpo.iter().copied().filter(|b| f.blocks[*b].insts.len() <= LARGEST_BLOCK && seeds(*b)).collect();
    if blocks.is_empty() {
        return Change::None;
    }
    let mut uses = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    let pointers = Pointers::compute(f, &cfg, body.cx);
    let plans: Vec<(Block, Packs)> = blocks.into_iter().filter_map(|b| Some((b, plan(f, &pointers, &uses, b)?))).collect();
    if plans.is_empty() {
        return Change::None;
    }
    let mut with = Subst::default();
    for (b, p) in &plans {
        emit(&mut body.f, *b, p, &mut with);
    }
    replace_uses(&mut body.f, cfg.rpo.iter().copied(), &with);
    Change::Insts
}

fn packable(ty: Type) -> bool {
    !ty.is_vector() && ty != Type::B1 && (ty.is_int() || ty.is_float())
}
fn is_slow(op: &Inst) -> bool {
    matches!(op, Inst::Bin(BinOp::FDiv, ..) | Inst::Un(UnOp::FSqrt, _))
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Op,
    Load,
    Store,
    Dropped,
}

struct Node {
    kind: Kind,
    lanes: Vec<Value>,
    at: Vec<u32>,
    ty: Type,
    parts: Vec<Vec<Value>>,
}

struct Packs {
    nodes: Vec<Node>,
    order: Vec<u32>,
    insts: Vec<InstId>,
    scalars: FxHashSet<Value>,
    lane_of: FxHashMap<Value, (usize, usize)>,
}

enum Source {
    Node(usize),
    Const,
    Splat,
    Shuffle(usize, usize),
    Gather,
}

struct Packer<'a> {
    f: &'a Function,
    uses: &'a [u32],
    insts: &'a [InstId],
    local: FxHashMap<Value, u32>,
    places: Vec<Option<(Place, bool)>>,
    deps: Vec<Vec<u32>>,
    nodes: Vec<Node>,
    by_lanes: FxHashMap<Vec<Value>, usize>,
    lane_of: FxHashMap<Value, (usize, usize)>,
    node_at: Vec<u32>,
    spent: usize,
    careful: bool,
}

fn plan(f: &Function, pointers: &Pointers, uses: &[u32], b: Block) -> Option<Packs> {
    let insts = &f.blocks[b].insts;
    let mut p = Packer {
        f,
        uses,
        insts,
        local: FxHashMap::default(),
        places: vec![None; insts.len()],
        deps: vec![vec![]; insts.len()],
        nodes: vec![],
        by_lanes: FxHashMap::default(),
        lane_of: FxHashMap::default(),
        node_at: vec![u32::MAX; insts.len()],
        spent: 0,
        careful: false,
    };
    p.order_of_effects(pointers)?;
    p.stores();
    p.slow();
    p.drop_stalled();
    if p.nodes.iter().all(|n| n.kind != Kind::Op) {
        return None;
    }
    let mut scalars = FxHashSet::default();
    if p.cost(Some(&mut scalars)) > -WORTH {
        return None;
    }
    let order = p.schedule()?;
    Some(Packs { nodes: p.nodes, order, insts: insts.clone(), scalars, lane_of: p.lane_of })
}

impl Packer<'_> {
    fn op(&self, at: u32) -> Inst {
        self.f.insts[self.insts[at as usize]].op
    }

    fn order_of_effects(&mut self, pointers: &Pointers) -> Option<()> {
        let f = self.f;
        let mut barrier = None;
        let mut open: Vec<u32> = vec![];
        let mut accesses = 0;
        for (at, i) in self.insts.iter().enumerate() {
            let node = &f.insts[*i];
            let mut deps = vec![];
            f.operands(&node.op, |v| deps.extend(self.local.get(&v)));
            node.results().for_each(|r| _ = self.local.insert(r, at as u32));
            let access = match node.op {
                Inst::Load(ty, p, off, m) if !m.has(Mem::VOLATILE) => Some((pointers.place(f, p, off as i64, ty.bytes() as u64, m), false)),
                Inst::Store(v, p, off, m) if !m.has(Mem::VOLATILE) => Some((pointers.place(f, p, off as i64, f.ty(v).bytes() as u64, m), true)),
                _ => None,
            };
            if let Some((place, write)) = access {
                accesses += 1;
                deps.extend(barrier);
                deps.extend(open.iter().filter(|o| self.places[**o as usize].as_ref().is_some_and(|(q, w)| (write || *w) && meet(f, &place, q))));
                self.places[at] = Some((place, write));
                open.push(at as u32);
            } else if node.op.has_effect() || node.op.reads_mem() {
                deps.extend(barrier);
                deps.append(&mut open);
                barrier = Some(at as u32);
            } else if node.op.may_ub() {
                deps.extend(barrier);
            }
            self.deps[at] = deps;
        }
        (accesses <= MOST_ACCESSES).then_some(())
    }

    fn schedule(&self) -> Option<Vec<u32>> {
        let n = self.insts.len();
        let unit = |at: u32| match self.node_at[at as usize] {
            u32::MAX => at as usize,
            k => n + k as usize,
        };
        let mut key = vec![0u32; n + self.nodes.len()];
        let mut waits = vec![0u32; n + self.nodes.len()];
        let mut heads = vec![u32::MAX; n + self.nodes.len()];
        let mut edges: Vec<(u32, u32)> = vec![];
        for at in 0..n as u32 {
            let u = unit(at);
            key[u] = key[u].max(at);
            for d in &self.deps[at as usize] {
                let from = unit(*d);
                if from == u {
                    return None;
                }
                waits[u] += 1;
                edges.push((u as u32, heads[from]));
                heads[from] = edges.len() as u32 - 1;
            }
        }
        let units: Vec<usize> = (0..n).filter(|at| self.node_at[*at] == u32::MAX).chain((0..self.nodes.len()).filter(|k| self.nodes[*k].kind != Kind::Dropped).map(|k| n + k)).collect();
        let mut ready: BinaryHeap<Reverse<(u32, u32)>> = units.iter().filter(|u| waits[**u] == 0).map(|u| Reverse((key[*u], *u as u32))).collect();
        let mut order = Vec::with_capacity(units.len());
        while let Some(Reverse((_, u))) = ready.pop() {
            order.push(u);
            let mut e = heads[u as usize];
            while e != u32::MAX {
                let (to, next) = edges[e as usize];
                waits[to as usize] -= 1;
                if waits[to as usize] == 0 {
                    ready.push(Reverse((key[to as usize], to)));
                }
                e = next;
            }
        }
        (order.len() == units.len()).then_some(order)
    }

    fn stores(&mut self) {
        let f = self.f;
        let mut groups: FxHashMap<(Value, Value, u32, Type), Vec<(i64, u32)>> = FxHashMap::default();
        let mut keys = vec![];
        for at in 0..self.insts.len() as u32 {
            let (Inst::Store(v, _, _, m), Some((place, _))) = (self.op(at), &self.places[at as usize]) else { continue };
            if !packable(f.ty(v)) || m.has(Mem::NONTEMPORAL | Mem::AHEAD) {
                continue;
            }
            let (base, index, scale, offset) = place.parts();
            let key = (base, index, scale, f.ty(v));
            groups.entry(key).or_insert_with(|| {
                keys.push(key);
                vec![]
            }).push((offset, at));
        }
        for key in keys {
            let size = key.3.bytes() as i64;
            let mut all = groups.remove(&key).unwrap();
            all.sort();
            let mut k = 0;
            while k < all.len() {
                let run = (k + 1..all.len()).take_while(|j| all[*j].0 == all[j - 1].0 + size).count() + 1;
                let found = WIDTHS.iter().map(|w| (*w as i64 / size) as usize).find(|n| *n <= run && self.tree(all[k..k + n].iter().map(|s| s.1).collect()));
                k += found.unwrap_or(1);
            }
        }
    }

    fn slow(&mut self) {
        for sqrt in [false, true] {
            let mut open: Vec<u32> = (0..self.insts.len() as u32)
                .filter(|at| {
                    let op = self.op(*at);
                    is_slow(&op) && matches!(op, Inst::Un(..)) == sqrt && packable(self.f.ty(self.f.insts[self.insts[*at as usize]].first))
                })
                .collect();
            while let Some(first) = open.first().copied() {
                open.remove(0);
                if self.node_at[first as usize] != u32::MAX {
                    continue;
                }
                let ty = self.result_ty(first);
                let lanes = (16 / ty.bytes()) as usize;
                let rest: Vec<usize> = (0..open.len()).filter(|k| self.node_at[open[*k] as usize] == u32::MAX && self.result_ty(open[*k]) == ty).collect();
                let tries = if lanes == 2 { PARTNERS } else { 1 };
                for t in 0..tries {
                    let Some(partners) = rest.get(t..t + lanes - 1) else { break };
                    let group: Vec<u32> = std::iter::once(first).chain(partners.iter().map(|k| open[*k])).collect();
                    if self.tree(group.clone()) {
                        open.retain(|at| !group.contains(at));
                        break;
                    }
                }
            }
        }
    }
    fn result_ty(&self, at: u32) -> Type {
        self.f.ty(self.f.insts[self.insts[at as usize]].first)
    }

    fn tree(&mut self, at: Vec<u32>) -> bool {
        if self.spent > BUDGET {
            return false;
        }
        let (mark, before) = (self.nodes.len(), self.cost(None));
        for careful in [false, true] {
            self.careful = careful;
            let good = self.node(at.clone(), DEEPEST) && self.cost(None) <= before - WORTH;
            if good && careful {
                return true;
            }
            self.undo(mark);
            if !good {
                break;
            }
        }
        false
    }
    fn undo(&mut self, mark: usize) {
        for n in self.nodes.drain(mark..) {
            n.at.iter().for_each(|at| self.node_at[*at as usize] = u32::MAX);
            n.lanes.iter().for_each(|v| _ = self.lane_of.remove(v));
            self.by_lanes.remove(&n.lanes);
        }
    }

    fn value_node(&mut self, lanes: &[Value], depth: u32) {
        if depth == 0 || self.spent > BUDGET || self.by_lanes.contains_key(lanes) {
            return;
        }
        let Some(at) = lanes.iter().map(|v| self.local.get(v).copied()).collect::<Option<Vec<u32>>>() else { return };
        let (mark, before) = (self.nodes.len(), self.cost(None));
        if self.node(at, depth) && self.cost(None) >= before {
            self.undo(mark);
        }
    }

    fn node(&mut self, at: Vec<u32>, depth: u32) -> bool {
        let Some((node, order)) = self.alike(&at) else { return false };
        let k = self.nodes.len();
        for a in &at {
            self.node_at[*a as usize] = k as u32;
        }
        for (n, v) in node.lanes.iter().enumerate().filter(|_| node.kind != Kind::Store) {
            self.lane_of.insert(*v, (k, n));
        }
        if node.kind != Kind::Store {
            self.by_lanes.insert(node.lanes.clone(), k);
        }
        self.nodes.push(node);
        if self.careful {
            self.spent += self.insts.len() / 8 + 1;
            if self.schedule().is_none() {
                self.undo(k);
                return false;
            }
        }
        for part in order {
            let lanes = self.nodes[k].parts[part].clone();
            self.value_node(&lanes, depth - 1);
        }
        true
    }

    fn alike(&self, at: &[u32]) -> Option<(Node, Vec<usize>)> {
        let f = self.f;
        let ops: Vec<Inst> = at.iter().map(|a| self.op(*a)).collect();
        if at.iter().enumerate().any(|(k, a)| self.node_at[*a as usize] != u32::MAX || at[..k].contains(a)) {
            return None;
        }
        let results = || -> Vec<Value> { at.iter().map(|a| f.insts[self.insts[*a as usize]].first).collect() };
        let small = |ty: Type| ty.is_int() && at.len() < FEWEST_INT_LANES;
        if let Inst::Store(v, ..) = ops[0] {
            let ty = f.ty(v);
            let stored = ops.iter().map(|o| if let Inst::Store(v, ..) = o { Some(*v) } else { None }).collect::<Option<Vec<Value>>>()?;
            if small(ty) {
                return None;
            }
            return Some((Node { kind: Kind::Store, lanes: vec![], at: at.to_vec(), ty, parts: vec![stored] }, vec![0]));
        }
        let ty = f.ty(f.insts[self.insts[at[0] as usize]].first.some()?);
        if !packable(ty) || small(ty) || !matches!(at.len() as u32 * ty.bytes(), 16 | 32) || results().iter().any(|v| f.ty(*v) != ty) {
            return None;
        }
        let made = |kind, parts| Node { kind, lanes: results(), at: at.to_vec(), ty, parts };
        match ops[0] {
            Inst::Load(..) => {
                let fine = |o: &Inst| matches!(o, Inst::Load(.., m) if !m.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD));
                let next = (1..at.len()).all(|k| self.follows(at[0], at[k], k as i64));
                (ops.iter().all(fine) && next).then(|| (made(Kind::Load, vec![]), vec![]))
            }
            Inst::Bin(o, a, _) => {
                let lanewise = match o {
                    BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv | BinOp::FMin | BinOp::FMax => true,
                    BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor => true,
                    BinOp::Mul => matches!(ty, Type::I16 | Type::I32),
                    _ => false,
                };
                if !lanewise || f.ty(a) != ty {
                    return None;
                }
                let mut parts = vec![vec![], vec![]];
                for op in &ops {
                    let Inst::Bin(p, mut a, mut b) = *op else { return None };
                    if p != o {
                        return None;
                    }
                    if let (true, Some((x, y))) = (o.commutative(), parts[0].first().copied().zip(parts[1].first().copied())) {
                        let k = parts[0].len() as i64;
                        let fit = |p: Value, q: Value| self.fit(p, q, k, 2);
                        if fit(x, b) + fit(y, a) > fit(x, a) + fit(y, b) {
                            (a, b) = (b, a);
                        }
                    }
                    parts[0].push(a);
                    parts[1].push(b);
                }
                Some((made(Kind::Op, parts), vec![0, 1]))
            }
            Inst::Un(o @ (UnOp::FSqrt | UnOp::FNeg | UnOp::FAbs | UnOp::Not), _) => {
                let part = ops.iter().map(|x| if let Inst::Un(p, a) = x { (*p == o).then_some(*a) } else { None }).collect::<Option<Vec<Value>>>()?;
                Some((made(Kind::Op, vec![part]), vec![0]))
            }
            Inst::Fma(..) => {
                let mut parts = vec![vec![]; 3];
                for op in &ops {
                    let Inst::Fma(a, b, c) = *op else { return None };
                    [a, b, c].into_iter().zip(&mut parts).for_each(|(v, p)| p.push(v));
                }
                Some((made(Kind::Op, parts), vec![0, 1, 2]))
            }
            _ => None,
        }
    }

    fn follows(&self, first: u32, other: u32, k: i64) -> bool {
        let (Some((a, false)), Some((b, false))) = (&self.places[first as usize], &self.places[other as usize]) else { return false };
        let (x, y) = (a.parts(), b.parts());
        (x.0, x.1, x.2) == (y.0, y.1, y.2) && a.size == b.size && x.3.checked_add(k * a.size as i64) == Some(y.3)
    }

    fn fit(&self, first: Value, other: Value, k: i64, depth: u32) -> u32 {
        if first == other {
            return 3;
        }
        if let (Some(a), Some(b)) = (self.lane_of.get(&first), self.lane_of.get(&other)) {
            if a.0 == b.0 && b.1 as i64 == a.1 as i64 + k {
                return 5;
            }
        }
        let f = self.f;
        let (Some(x), Some(y)) = (f.def_inst(first), f.def_inst(other)) else { return 0 };
        let deeper = |p: Value, q: Value| if depth > 0 { self.fit(p, q, k, depth - 1) } else { 0 };
        match (x, y) {
            (Inst::Iconst(..), Inst::Iconst(..)) | (Inst::Fconst(..), Inst::Fconst(..)) => 3,
            (Inst::Load(..), Inst::Load(..)) => match (self.local.get(&first), self.local.get(&other)) {
                (Some(a), Some(b)) if self.follows(*a, *b, k) => 4,
                _ => 1,
            },
            (Inst::Bin(o, a, b), Inst::Bin(p, c, d)) if o == p => {
                let straight = deeper(a, c) + deeper(b, d);
                2 + if o.commutative() { straight.max(deeper(a, d) + deeper(b, c)) } else { straight }
            }
            (Inst::Un(o, a), Inst::Un(p, b)) if o == p => 2 + deeper(a, b),
            _ => 0,
        }
    }

    fn source(&self, lanes: &[Value], ty: Type) -> Source {
        source(self.f, &self.by_lanes, &self.lane_of, &self.nodes, lanes, ty)
    }

    fn cost(&mut self, scalars: Option<&mut FxHashSet<Value>>) -> f32 {
        let f = self.f;
        let mut total = 0.0;
        let mut taken: FxHashMap<Value, u32> = FxHashMap::default();
        let mut wanted: FxHashSet<Value> = FxHashSet::default();
        let mut seen: FxHashSet<&[Value]> = FxHashSet::default();
        self.spent += self.nodes.len();
        for n in self.nodes.iter().filter(|n| n.kind != Kind::Dropped) {
            let wide = n.at.len() as u32 * n.ty.bytes() > 16;
            for (k, a) in n.at.iter().enumerate() {
                let op = f.insts[self.insts[*a as usize]].op;
                total -= weight(&op, n.ty, 1);
                match op {
                    Inst::Load(_, p, ..) if k > 0 => *taken.entry(p).or_default() += 1,
                    Inst::Store(v, p, ..) => {
                        *taken.entry(v).or_default() += 1;
                        *taken.entry(p).or_default() += (k > 0) as u32;
                    }
                    Inst::Load(..) => {}
                    op => f.operands(&op, |v| *taken.entry(v).or_default() += 1),
                }
            }
            total += weight(&f.insts[self.insts[n.at[0] as usize]].op, n.ty, n.at.len() as u32);
            let int = n.ty.is_int();
            for lanes in &n.parts {
                if !seen.insert(lanes) {
                    continue;
                }
                total += match self.source(lanes, n.ty) {
                    Source::Node(_) | Source::Const => 0.0,
                    Source::Splat => {
                        wanted.insert(lanes[0]);
                        1.0 + int as u32 as f32
                    }
                    Source::Shuffle(..) => 1.0 + wide as u32 as f32,
                    Source::Gather => {
                        wanted.extend(lanes);
                        lanes.len() as f32 * if int { 1.5 } else { 1.0 } - !int as u32 as f32 + 2.0 * wide as u32 as f32
                    }
                };
            }
        }
        for n in self.nodes.iter().filter(|n| n.kind != Kind::Dropped) {
            for (k, v) in n.lanes.iter().enumerate() {
                if self.uses[v.0 as usize] > taken.get(v).copied().unwrap_or(0) {
                    wanted.insert(*v);
                }
                if wanted.contains(v) {
                    total += (k > 0) as u32 as f32 + (k as u32 * n.ty.bytes() >= 16) as u32 as f32 + n.ty.is_int() as u32 as f32;
                }
            }
        }
        if let Some(s) = scalars {
            wanted.retain(|v| self.lane_of.contains_key(v));
            *s = wanted;
        }
        total
    }

    fn drop_stalled(&mut self) {
        let stalled: Vec<usize> = (0..self.nodes.len()).filter(|k| self.nodes[*k].kind == Kind::Load && self.stalls(&self.nodes[*k])).collect();
        for k in stalled {
            let n = &mut self.nodes[k];
            n.kind = Kind::Dropped;
            for (v, at) in n.lanes.iter().zip(&n.at) {
                self.node_at[*at as usize] = u32::MAX;
                self.lane_of.remove(v);
            }
            self.by_lanes.remove(&n.lanes);
        }
    }
    fn stalls(&self, n: &Node) -> bool {
        let whole = |at: &[u32]| {
            let mut first = self.places[at[0] as usize].as_ref().unwrap().0;
            first.size *= at.len() as u64;
            first
        };
        let read = whole(&n.at);
        (0..self.insts.len()).any(|at| {
            let Some((place, true)) = &self.places[at] else { return false };
            let written = match self.node_at[at] {
                u32::MAX => *place,
                k => whole(&self.nodes[k as usize].at),
            };
            overlap_for_sure(&read, &written) && !written.covers(&read)
        })
    }
}

fn weight(op: &Inst, ty: Type, lanes: u32) -> f32 {
    let halves = if lanes * ty.bytes() > 16 { 2.0 } else { 1.0 };
    match op {
        op if is_slow(op) => if ty == Type::F64 { 5.0 * halves } else { 3.0 * halves },
        Inst::Load(..) => 0.5,
        _ => 1.0,
    }
}

fn source(f: &Function, by_lanes: &FxHashMap<Vec<Value>, usize>, lane_of: &FxHashMap<Value, (usize, usize)>, nodes: &[Node], lanes: &[Value], ty: Type) -> Source {
    if let Some(k) = by_lanes.get(lanes) {
        return Source::Node(*k);
    }
    if lanes.iter().all(|v| bits(f, *v).is_some()) {
        return Source::Const;
    }
    if lanes.iter().all(|v| *v == lanes[0]) {
        return Source::Splat;
    }
    let mut from: Vec<usize> = vec![];
    for v in lanes {
        let Some((n, _)) = lane_of.get(v) else { return Source::Gather };
        if !from.contains(n) {
            from.push(*n);
        }
    }
    if from.len() > 2 || from.iter().any(|n| nodes[*n].lanes.len() != lanes.len() || nodes[*n].ty != ty) {
        return Source::Gather;
    }
    Source::Shuffle(from[0], *from.last().unwrap())
}

fn bits(f: &Function, v: Value) -> Option<u64> {
    match f.def_inst(v)? {
        Inst::Iconst(_, k) => Some(k as u64),
        Inst::Fconst(_, k) => Some(k),
        _ => None,
    }
}

struct Emitter<'a> {
    f: &'a mut Function,
    p: &'a Packs,
    out: Vec<InstId>,
    vectors: Vec<Value>,
    made: FxHashMap<Vec<Value>, Value>,
    by_lanes: FxHashMap<Vec<Value>, usize>,
}

fn emit(f: &mut Function, b: Block, p: &Packs, with: &mut Subst) {
    let by_lanes = p.nodes.iter().enumerate().filter(|(_, n)| n.kind != Kind::Dropped && n.kind != Kind::Store).map(|(k, n)| (n.lanes.clone(), k)).collect();
    let mut e = Emitter { f, p, out: vec![], vectors: vec![Value::NONE; p.nodes.len()], made: FxHashMap::default(), by_lanes };
    for &u in &p.order {
        match (u as usize).checked_sub(p.insts.len()) {
            None => e.out.push(p.insts[u as usize]),
            Some(k) => e.node(k, with),
        }
    }
    let out = e.out;
    f.blocks[b].insts = out;
}

impl Emitter<'_> {
    fn ins(&mut self, op: Inst, ty: Type, span: Span) -> Value {
        let i = self.f.make_inst(op, &[ty], span);
        self.out.push(i);
        self.f.insts[i].first
    }

    fn node(&mut self, k: usize, with: &mut Subst) {
        let n = &self.p.nodes[k];
        let count = n.at.len();
        let ty = n.ty.vec(count as u32);
        let ids: Vec<InstId> = n.at.iter().map(|a| self.p.insts[*a as usize]).collect();
        let span = self.f.spans[ids[0]];
        let parts: Vec<Value> = n.parts.iter().map(|lanes| self.part(lanes, n.ty, span)).collect();
        let first = self.f.insts[ids[0]].op;
        let shared = |f: &Function| {
            let mut all = ids.iter().map(|i| match f.insts[*i].op {
                Inst::Load(.., m) | Inst::Store(.., m) => m,
                _ => unreachable!(),
            });
            let mut m = all.next().unwrap();
            for x in all {
                m.flags &= x.flags;
                let (a, b) = (m.alias, x.alias);
                m.alias = if a == b { a } else { AliasId::NONE };
            }
            m
        };
        let op = match first {
            Inst::Load(_, p, off, _) => Inst::Load(ty, p, off, shared(self.f)),
            Inst::Store(_, p, off, _) => Inst::Store(parts[0], p, off, shared(self.f)),
            Inst::Bin(o, ..) => Inst::Bin(o, parts[0], parts[1]),
            Inst::Un(o, _) => Inst::Un(o, parts[0]),
            Inst::Fma(..) => Inst::Fma(parts[0], parts[1], parts[2]),
            _ => unreachable!(),
        };
        if n.kind == Kind::Store {
            let i = self.f.make_inst(op, &[], span);
            self.out.push(i);
            return;
        }
        let v = self.ins(op, ty, span);
        self.vectors[k] = v;
        for (at, lane) in n.lanes.iter().enumerate() {
            if self.p.scalars.contains(lane) {
                let x = self.ins(Inst::Extract(v, at as u8), n.ty, span);
                with.insert(*lane, x);
            }
        }
    }

    fn part(&mut self, lanes: &[Value], ty: Type, span: Span) -> Value {
        if let Some(v) = self.made.get(lanes) {
            return *v;
        }
        let wide = ty.vec(lanes.len() as u32);
        let v = match source(self.f, &self.by_lanes, &self.p.lane_of, &self.p.nodes, lanes, ty) {
            Source::Node(k) => return self.vectors[k],
            Source::Const => {
                let size = ty.bytes() as usize;
                let data = lanes.iter().flat_map(|v| bits(self.f, *v).unwrap().to_le_bytes()[..size].to_vec()).collect();
                let c = self.f.consts.push(data);
                self.ins(Inst::Vconst(wide, c), wide, span)
            }
            Source::Splat => self.ins(Inst::Splat(wide, lanes[0]), wide, span),
            Source::Shuffle(a, b) => {
                let picks = lanes.iter().map(|v| self.p.lane_of[v]).map(|(n, k)| (k + if n == a { 0 } else { lanes.len() }) as u8).collect();
                let c = self.f.consts.push(picks);
                self.ins(Inst::Shuffle(self.vectors[a], self.vectors[b], c), wide, span)
            }
            Source::Gather => {
                let first = self.ins(Inst::Splat(wide, lanes[0]), wide, span);
                lanes.iter().enumerate().skip(1).fold(first, |acc, (k, x)| self.ins(Inst::Insert(acc, *x, k as u8), wide, span))
            }
        };
        self.made.insert(lanes.to_vec(), v);
        v
    }
}
