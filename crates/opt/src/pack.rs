use crate::alias::{Place, Pointers, meet, overlap_for_sure};
use crate::loops::edit::{Subst, push_args, remove_params, replace_uses};
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_cpu::Cpu;
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const PACK: Pass = Pass { name: "pack", run };

const WIDTHS: [u32; 2] = [32, 16];
const ROW_WIDTHS: [u32; 2] = [64, 32];
const LARGEST_BLOCK: usize = 4096;
const MOST_ACCESSES: usize = 512;
const FEWEST_INT_LANES: usize = 4;
const DEEPEST: u32 = 24;
const PARTNERS: usize = 4;
const PARAM_PARTNERS: usize = 6;
const PARAM_DEPTH: u32 = 4;
const BUDGET: usize = 40_000;
const WORTH: f32 = 1.0;
const FAR_APART: u32 = 160;
const FEWEST_COMPARED: usize = 4;
const HELD: f32 = 0.5;

fn run(body: &mut Body) -> Change {
    if body.f.attrs.scalar || !pack(body, false) {
        return Change::None;
    }
    if body.cx.opts.cpu.vector_bytes() >= 32 {
        pack(body, true);
    }
    Change::Insts
}

fn pack(body: &mut Body, again: bool) -> bool {
    let cfg = body.cfg();
    let cpu = body.cx.opts.cpu;
    let widest = cpu.vector_bytes();
    if widest == 0 {
        return false;
    }
    let f = &body.f;
    let joins = |i: &InstId| is_slow(&f.insts[*i].op) && goes_in_twos(cpu, &f.insts[*i].op, f.ty(f.insts[*i].first));
    let seeds = |b: Block| if again { f.blocks[b].insts.iter().filter(|i| joins(i)).nth(1).is_some() } else { turning(f, &cfg, b).is_some() || f.blocks[b].insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Store(v, ..) if packable(f.ty(v)) || is_row(f.ty(v), widest)) || is_slow(&f.insts[**i].op)).nth(1).is_some() || compares(f, b) };
    let blocks: Vec<Block> = cfg.rpo.iter().copied().filter(|b| f.blocks[*b].insts.len() <= LARGEST_BLOCK && seeds(*b)).collect();
    if blocks.is_empty() {
        return false;
    }
    let loops = (!again && blocks.iter().any(|b| compares(f, *b))).then(|| body.loops());
    let f = &body.f;
    let mut uses = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    let pointers = Pointers::compute(f, &cfg, body.cx);
    let around = loops.as_ref().map(|l| Around::of(f, &cfg, l));
    let mut notes = Notes { lanes: vec![(u32::MAX, 0); f.values.len()], marks: vec![Mark::default(); f.values.len()], turn: 0, local: vec![(0, 0); f.values.len()], plans: 0 };
    let plans: Vec<(Block, Packs)> = blocks.into_iter().filter_map(|b| Some((b, plan(f, &mut notes, &pointers, &uses, around.as_ref(), b, if again { None } else { turning(f, &cfg, b) }, cpu, again)?))).collect();
    if plans.is_empty() {
        return false;
    }
    let mut with = Subst::default();
    for (b, p) in &plans {
        emit(&mut body.f, *b, p, &cfg.preds[*b], around.as_ref(), &mut with);
    }
    replace_uses(&mut body.f, cfg.rpo.iter().copied(), &with);
    true
}

fn packable(ty: Type) -> bool {
    !ty.is_vector() && ty != Type::B1 && (ty.is_int() || ty.is_float())
}
fn is_row(ty: Type, widest: u32) -> bool {
    ty.is_vector() && ty.scalar() != Type::B1 && (16..=widest / 2).contains(&ty.bytes())
}
fn joined(ty: Type, count: usize) -> Type {
    ty.scalar().vec(ty.lanes() * count.next_power_of_two() as u32)
}
fn compares(f: &Function, b: Block) -> bool {
    let compared = |i: &&InstId| matches!(f.insts[**i].op, Inst::Fcmp(_, x, _) if packable(f.ty(x)));
    f.blocks[b].insts.iter().filter(compared).nth(FEWEST_COMPARED - 1).is_some()
}

struct Around<'a> {
    loops: &'a Loops,
    home: Vec<Block>,
    before: Vec<Block>,
}
impl Around<'_> {
    fn of<'a>(f: &Function, cfg: &Cfg, loops: &'a Loops) -> Around<'a> {
        let mut home = vec![Block::NONE; f.values.len()];
        for &b in &cfg.rpo {
            f.blocks[b].params.iter().for_each(|v| home[v.0 as usize] = b);
            f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results()).for_each(|v| home[v.0 as usize] = b);
        }
        let before = loops.loops.ids().map(|l| {
            let mut from = cfg.preds[loops.loops[l].header].iter().filter(|p| !loops.contains(l, **p));
            match (from.next(), from.next()) {
                (Some(p), None) if !matches!(f.blocks[*p].term, Term::Invoke { .. }) => *p,
                _ => Block::NONE,
            }
        });
        Around { loops, home, before: before.collect() }
    }
    fn still(&self, b: Block, lanes: &[Value]) -> Option<Block> {
        let mut found = None;
        let mut l = self.loops.of[b];
        while l != LoopId::NONE && self.before[l.0 as usize].is_some() && lanes.iter().all(|v| self.home.get(v.0 as usize).is_some_and(|h| h.is_some() && !self.loops.contains(l, *h))) {
            found = Some(self.before[l.0 as usize]);
            l = self.loops.loops[l].parent;
        }
        found
    }
}
fn turning(f: &Function, cfg: &Cfg, b: Block) -> Option<Vec<Value>> {
    let params = &f.blocks[b].params;
    let preds = &cfg.preds[b];
    let twice = |p: &Block| preds.iter().filter(|q| *q == p).count() != 1;
    if !preds.contains(&b) || preds.iter().any(twice) || params.iter().filter(|p| f.ty(**p).is_float()).nth(1).is_none() || preds.iter().any(|p| matches!(f.blocks[*p].term, Term::Invoke { .. })) {
        return None;
    }
    let before = cfg.rpo.iter().take_while(|x| **x != b);
    (before.filter(|x| preds.contains(x)).count() == preds.len() - 1).then(|| given(f, b, b))
}
fn given(f: &Function, from: Block, to: Block) -> Vec<Value> {
    let mut args = vec![];
    f.successors(from, |t| if t.block == to { args = f.vals[t.args].to_vec() });
    args
}
fn is_slow(op: &Inst) -> bool {
    matches!(op, Inst::Bin(BinOp::FDiv, ..) | Inst::Un(UnOp::FSqrt, _))
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Op,
    Load,
    Store,
    Param,
    Dropped,
    Splat,
    Verdict,
    Copy,
}

struct Node {
    kind: Kind,
    lanes: Vec<Value>,
    at: Vec<u32>,
    ty: Type,
    parts: Vec<Vec<Value>>,
    rest: Vec<Value>,
}
impl Node {
    fn width(&self) -> usize {
        self.parts.iter().map(Vec::len).chain([if self.kind == Kind::Verdict { 0 } else { self.at.len().max(self.lanes.len()) }]).max().unwrap().next_power_of_two()
    }
}

struct Packs {
    params: Vec<Value>,
    nodes: Vec<Node>,
    order: Vec<u32>,
    insts: Vec<InstId>,
    scalars: FxHashSet<Value>,
    lane_of: FxHashMap<Value, (usize, usize)>,
    copies: FxHashMap<Vec<Value>, usize>,
    joined: bool,
}

enum Source {
    Node(usize),
    Const,
    Splat,
    Shuffle(usize, usize),
    Gather,
}

#[derive(Clone, Copy, Default)]
struct Mark {
    turn: u32,
    taken: u32,
    wanted: bool,
}
struct Notes {
    lanes: Vec<(u32, u32)>,
    marks: Vec<Mark>,
    turn: u32,
    local: Vec<(u32, u32)>,
    plans: u32,
}
impl Notes {
    fn local(&self, v: Value) -> Option<u32> {
        let (plan, at) = self.local[v.0 as usize];
        (plan == self.plans).then_some(at)
    }
    fn lane(&self, v: Value) -> Option<(usize, usize)> {
        let (n, k) = self.lanes[v.0 as usize];
        (n != u32::MAX).then_some((n as usize, k as usize))
    }
    fn mark(&mut self, v: Value) -> &mut Mark {
        let m = &mut self.marks[v.0 as usize];
        if m.turn != self.turn {
            *m = Mark { turn: self.turn, taken: 0, wanted: false };
        }
        m
    }
}

struct Packer<'a> {
    notes: &'a mut Notes,
    known: Option<f32>,
    f: &'a Function,
    uses: &'a [u32],
    insts: &'a [InstId],
    places: Vec<Option<(Place, bool)>>,
    deps: Vec<u32>,
    deps_of: Vec<std::ops::Range<u32>>,
    nodes: Vec<Node>,
    copies: FxHashMap<Vec<Value>, usize>,
    dead: FxHashSet<u32>,
    node_at: Vec<u32>,
    spent: usize,
    careful: bool,
    again: Vec<Value>,
    param: FxHashMap<Value, usize>,
    inside: FxHashMap<Value, u32>,
    widest: u32,
    cpu: &'a Cpu,
    loads: Option<FxHashMap<(Value, Value, u32, Type, i64), u32>>,
    splats: FxHashMap<Value, u32>,
    lowest: FxHashMap<(Value, Value, u32, Type), i64>,
    around: Option<&'a Around<'a>>,
    b: Block,
    joined: bool,
}

#[derive(Clone)]
struct Verdict {
    at: Vec<u32>,
    ty: Type,
    parts: Vec<Vec<Value>>,
    rest: Vec<Value>,
}

enum Seed {
    Verdict(Verdict),
    At(Vec<u32>),
    Params(Vec<Value>),
}

fn plan(f: &Function, notes: &mut Notes, pointers: &Pointers, uses: &[u32], around: Option<&Around>, b: Block, again: Option<Vec<Value>>, cpu: &Cpu, rows: bool) -> Option<Packs> {
    let insts = &f.blocks[b].insts;
    let mut inside: FxHashMap<Value, u32> = FxHashMap::default();
    if again.is_some() {
        insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| *inside.entry(v).or_default() += 1));
        f.term_operands(&f.blocks[b].term, |v| *inside.entry(v).or_default() += 1);
    }
    let params: &[Value] = if again.is_some() { &f.blocks[b].params } else { &[] };
    notes.plans += 1;
    let mut p = Packer {
        notes,
        known: None,
        f,
        uses,
        insts,
        places: vec![None; insts.len()],
        deps: vec![],
        deps_of: Vec::with_capacity(insts.len()),
        nodes: vec![],
        copies: FxHashMap::default(),
        dead: FxHashSet::default(),
        node_at: vec![u32::MAX; insts.len()],
        spent: 0,
        careful: false,
        again: again.unwrap_or_default(),
        param: params.iter().enumerate().map(|(k, v)| (*v, k)).collect(),
        inside,
        widest: cpu.vector_bytes(),
        cpu,
        loads: None,
        splats: FxHashMap::default(),
        lowest: FxHashMap::default(),
        around,
        b,
        joined: false,
    };
    p.order_of_effects(pointers)?;
    if !rows {
        p.stores();
        p.params(params);
        if compares(f, b) {
            p.joins(true);
            p.verdicts();
            let found = p.nodes.iter().any(|n| n.kind == Kind::Verdict);
            p.joins(found);
        }
    }
    p.slow(rows);
    p.drop_stalled();
    let mut scalars = FxHashSet::default();
    if !p.nodes.iter().any(|n| matches!(n.kind, Kind::Op | Kind::Verdict)) || p.cost(Some(&mut scalars)) > -WORTH {
        p.undo(0);
        p.dead.clear();
    }
    let urgent = p.ahead_of_slow();
    if p.nodes.is_empty() && urgent.is_none() {
        return None;
    }
    let order = p.schedule(&urgent.unwrap_or_default()).map(|all| all.into_iter().filter(|u| !p.dead.contains(u)).collect());
    let lane_of = p.nodes.iter().flat_map(|n| &n.lanes).filter_map(|v| Some((*v, p.notes.lane(*v)?))).collect();
    p.nodes.iter().flat_map(|n| &n.lanes).for_each(|v| p.notes.lanes[v.0 as usize] = (u32::MAX, 0));
    let (nodes, copies) = (std::mem::take(&mut p.nodes), std::mem::take(&mut p.copies));
    Some(Packs { params: params.to_vec(), nodes, copies, order: order?, insts: insts.clone(), scalars, lane_of, joined: p.joined })
}

impl Packer<'_> {
    fn op(&self, at: u32) -> Inst {
        self.f.insts[self.insts[at as usize]].op
    }

    fn deps(&self, at: u32) -> &[u32] {
        let of = &self.deps_of[at as usize];
        &self.deps[of.start as usize..of.end as usize]
    }
    fn order_of_effects(&mut self, pointers: &Pointers) -> Option<()> {
        let f = self.f;
        let mut barrier = None;
        let mut open: Vec<u32> = vec![];
        let mut accesses = 0;
        for (at, i) in self.insts.iter().enumerate() {
            let node = &f.insts[*i];
            let first = self.deps.len() as u32;
            f.operands(&node.op, |v| self.deps.extend(self.notes.local(v)));
            node.results().for_each(|r| self.notes.local[r.0 as usize] = (self.notes.plans, at as u32));
            let access = match node.op {
                Inst::Load(ty, p, off, m) if !m.has(Mem::VOLATILE) => Some((pointers.place(f, p, off as i64, ty.bytes() as u64, m), false)),
                Inst::Store(v, p, off, m) if !m.has(Mem::VOLATILE) => Some((pointers.place(f, p, off as i64, f.ty(v).bytes() as u64, m), true)),
                _ => None,
            };
            if let Some((place, write)) = access {
                accesses += 1;
                self.deps.extend(barrier);
                self.deps.extend(open.iter().filter(|o| self.places[**o as usize].as_ref().is_some_and(|(q, w)| (write || *w) && meet(f, &place, q))));
                self.places[at] = Some((place, write));
                open.push(at as u32);
            } else if node.op.has_effect() || node.op.reads_mem() {
                self.deps.extend(barrier);
                self.deps.append(&mut open);
                barrier = Some(at as u32);
            } else if node.op.may_ub() {
                self.deps.extend(barrier);
            }
            self.deps_of.push(first..self.deps.len() as u32);
        }
        (accesses <= MOST_ACCESSES).then_some(())
    }

    fn ahead_of_slow(&self) -> Option<FxHashSet<u32>> {
        let slow: Vec<u32> = (0..self.insts.len() as u32).filter(|at| is_slow(&self.op(*at))).collect();
        let (first, last) = (*slow.first()?, *slow.last()?);
        if last - first < FAR_APART {
            return None;
        }
        let mut urgent: FxHashSet<u32> = FxHashSet::default();
        let mut open = slow;
        while let Some(at) = open.pop() {
            if urgent.insert(at) {
                open.extend(self.deps(at));
                if let Some(n) = self.nodes.get(self.node_at[at as usize] as usize) {
                    open.extend(&n.at);
                }
            }
        }
        Some(urgent)
    }

    fn schedule(&self, urgent: &FxHashSet<u32>) -> Option<Vec<u32>> {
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
            key[u] = key[u].max(at + if urgent.is_empty() || urgent.contains(&at) { 0 } else { n as u32 });
            for d in self.deps(at) {
                let from = unit(*d);
                if from == u {
                    if self.nodes[u - n].kind == Kind::Verdict {
                        continue;
                    }
                    return None;
                }
                waits[u] += 1;
                edges.push((u as u32, heads[from]));
                heads[from] = edges.len() as u32 - 1;
            }
        }
        for (k, node) in self.nodes.iter().enumerate().filter(|(_, n)| !self.copies.is_empty() && !matches!(n.kind, Kind::Dropped | Kind::Param | Kind::Splat)) {
            let mut after = |from: usize| {
                waits[n + k] += 1;
                edges.push(((n + k) as u32, heads[from]));
                heads[from] = edges.len() as u32 - 1;
            };
            for lanes in &node.parts {
                match self.source(lanes, node.ty) {
                    Source::Node(m) if self.nodes[m].kind == Kind::Copy => after(n + m),
                    _ if node.kind == Kind::Copy => lanes.iter().filter_map(|v| self.notes.local(*v)).for_each(|at| after(unit(at))),
                    _ => {}
                }
            }
            if node.kind == Kind::Copy {
                key[n + k] = node.at.iter().map(|at| at + if urgent.is_empty() || urgent.contains(at) { 0 } else { n as u32 }).max().unwrap();
            }
        }
        let units: Vec<usize> = (0..n).filter(|at| self.node_at[*at] == u32::MAX).chain((0..self.nodes.len()).filter(|k| !matches!(self.nodes[*k].kind, Kind::Dropped | Kind::Param)).map(|k| n + k)).collect();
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
            if !packable(f.ty(v)) && !is_row(f.ty(v), self.widest) || m.has(Mem::NONTEMPORAL | Mem::AHEAD) {
                continue;
            }
            let (base, index, scale, offset) = place.parts();
            let key = (base, index, scale, f.ty(v));
            groups.entry(key).or_insert_with(|| {
                keys.push(key);
                vec![]
            }).push((offset, at));
        }
        if keys.iter().any(|k| k.3.is_vector()) {
            self.find_loads();
        }
        for key in keys {
            let size = key.3.bytes() as i64;
            let mut all = groups.remove(&key).unwrap();
            all.sort();
            let mut k = 0;
            while k < all.len() {
                let run = (k + 1..all.len()).take_while(|j| all[*j].0 == all[j - 1].0 + size).count() + 1;
                let widths = if packable(key.3) { WIDTHS } else { ROW_WIDTHS };
                let found = widths.iter().map(|w| (*w as i64 / size) as usize).find(|n| (2..=run).contains(n) && self.tree(Seed::At(all[k..k + n].iter().map(|s| s.1).collect())));
                k += found.unwrap_or(1);
            }
        }
    }

    fn slow(&mut self, rows: bool) {
        for sqrt in [false, true] {
            let mut open: Vec<u32> = (0..self.insts.len() as u32)
                .filter(|at| {
                    let op = self.op(*at);
                    is_slow(&op) && matches!(op, Inst::Un(..)) == sqrt && if rows { goes_in_twos(self.cpu, &op, self.result_ty(*at)) } else { packable(self.result_ty(*at)) }
                })
                .collect();
            while let Some(first) = open.first().copied() {
                open.remove(0);
                if self.node_at[first as usize] != u32::MAX {
                    continue;
                }
                let ty = self.result_ty(first);
                let rest: Vec<u32> = open.iter().copied().filter(|at| self.node_at[*at as usize] == u32::MAX && self.result_ty(*at) == ty).collect();
                let op = self.op(first);
                let widths = WIDTHS.into_iter().filter(|w| *w == 16 || *w <= self.widest && times_as_long(self.cpu, &op, ty, *w) == 1.0);
                let groups = widths.flat_map(|w| {
                    let lanes = (w / ty.bytes()) as usize;
                    (0..if lanes == 1 { 0 } else if lanes == 2 { PARTNERS } else { 1 }).map_while(|t| Some([&[first], rest.get(t..t + lanes - 1)?].concat())).collect::<Vec<Vec<u32>>>()
                });
                for group in groups.collect::<Vec<_>>() {
                    if self.tree(Seed::At(group.clone())) {
                        open.retain(|at| !group.contains(at));
                        break;
                    }
                }
            }
        }
    }
    fn joins(&mut self, joined: bool) {
        self.joined = joined;
        self.known = None;
    }
    fn verdicts(&mut self) {
        let mut inner: FxHashSet<u32> = FxHashSet::default();
        for at in (0..self.insts.len() as u32).rev() {
            let Inst::Bin(o @ (BinOp::And | BinOp::Or), ..) = self.op(at) else { continue };
            if self.result_ty(at) != Type::B1 || inner.contains(&at) {
                continue;
            }
            let (mut joins, mut leaves, mut rest) = (vec![at], vec![], vec![]);
            let mut k = 0;
            while let Some(j) = joins.get(k).copied() {
                k += 1;
                let Inst::Bin(_, x, y) = self.op(j) else { unreachable!() };
                for v in [x, y] {
                    let own = self.notes.local(v).filter(|a| self.uses[v.0 as usize] == 1 && self.node_at[*a as usize] == u32::MAX);
                    match own.map(|a| (a, self.op(a))) {
                        Some((a, Inst::Bin(p, ..))) if p == o => joins.push(a),
                        Some((a, Inst::Fcmp(_, x, _))) if packable(self.f.ty(x)) => leaves.push(a),
                        _ => rest.push(v),
                    }
                }
            }
            inner.extend(&joins);
            leaves.sort_unstable();
            let Some(first) = leaves.first() else { continue };
            let Inst::Fcmp(cc, x, _) = self.op(*first) else { unreachable!() };
            let ty = self.f.ty(x);
            let (mut taken, mut pairs) = (vec![], vec![]);
            for a in leaves {
                match self.op(a) {
                    Inst::Fcmp(c, x, y) if c == cc && self.f.ty(x) == ty => {
                        taken.push(a);
                        pairs.push([x, y]);
                    }
                    _ => rest.push(self.f.insts[self.insts[a as usize]].first),
                }
            }
            if taken.len() < FEWEST_COMPARED {
                continue;
            }
            let widest = self.widest;
            for w in WIDTHS.into_iter().filter(|w| *w <= widest) {
                let lanes = (w / ty.bytes()) as usize;
                if taken.len() <= lanes / 2 {
                    continue;
                }
                let whole = if taken.len() % lanes == 1 { taken.len() - 1 } else { taken.len() };
                let parts = pairs[..whole].chunks(lanes).flat_map(|c| [0, 1].map(|side| (0..lanes).map(|k| c[k.min(c.len() - 1)][side]).collect())).collect();
                let left = taken[whole..].iter().map(|a| self.f.insts[self.insts[*a as usize]].first);
                let verdict = Verdict { at: joins.iter().chain(&taken[..whole]).copied().collect(), ty, parts, rest: rest.iter().copied().chain(left).collect() };
                if self.tree(Seed::Verdict(verdict)) {
                    break;
                }
            }
        }
    }
    fn params(&mut self, params: &[Value]) {
        for ty in [Type::F64, Type::F32] {
            let all: Vec<Value> = params.iter().copied().filter(|p| self.f.ty(*p) == ty).collect();
            let lanes = (16 / ty.bytes()) as usize;
            for k in 0..all.len() {
                if self.taken(all[k]) {
                    continue;
                }
                let tries = if lanes == 2 { PARAM_PARTNERS } else { 1 };
                let groups = (0..tries).map_while(|t| Some([&all[k..=k], all.get(k + 1 + t..k + t + lanes)?].concat()));
                let free = groups.filter(|g| g.iter().all(|v| !self.taken(*v)));
                let score = |g: &Vec<Value>| (1..lanes).map(|n| self.fit(self.after(g[0]), self.after(g[n]), n as i64, PARAM_DEPTH)).sum::<u32>();
                let best = free.map(|g| (score(&g), g)).reduce(|a, b| if b.0 > a.0 { b } else { a });
                if let Some((_, best)) = best {
                    self.tree(Seed::Params(best));
                }
            }
        }
    }
    fn after(&self, param: Value) -> Value {
        self.again[self.param[&param]]
    }
    fn result_ty(&self, at: u32) -> Type {
        self.f.ty(self.f.insts[self.insts[at as usize]].first)
    }

    fn taken(&self, v: Value) -> bool {
        self.notes.lane(v).is_some()
    }
    fn claim(&mut self, lanes: &[Value]) {
        let n = self.nodes.len() as u32;
        lanes.iter().enumerate().for_each(|(k, v)| self.notes.lanes[v.0 as usize] = (n, k as u32));
    }
    fn start(&mut self, seed: &Seed) -> bool {
        match seed {
            Seed::At(at) => self.node(at.clone(), DEEPEST),
            Seed::Verdict(Verdict { at, ty, parts, rest }) => {
                let order = (0..parts.len()).collect();
                self.put(Node { kind: Kind::Verdict, lanes: vec![], at: at.clone(), ty: *ty, parts: parts.clone(), rest: rest.clone() }, order, DEEPEST)
            }
            Seed::Params(lanes) => self.param_node(lanes),
        }
    }
    fn try_out(&mut self, seed: &Seed) -> Option<f32> {
        if self.spent > BUDGET {
            return None;
        }
        let (mark, before) = (self.nodes.len(), self.cost(None));
        self.careful = false;
        let made = self.start(seed);
        let cost = self.cost(None);
        self.undo(mark);
        (made && cost <= before - WORTH).then_some(cost)
    }
    fn tree(&mut self, seed: Seed) -> bool {
        if self.try_out(&seed).is_none() {
            return false;
        }
        let (mark, before) = (self.nodes.len(), self.cost(None));
        self.careful = true;
        let good = self.start(&seed) && self.cost(None) <= before - WORTH;
        if !good {
            self.undo(mark);
        }
        good
    }
    fn undo(&mut self, mark: usize) {
        for n in self.nodes.drain(mark..) {
            if n.kind == Kind::Copy {
                self.copies.remove(&n.lanes);
                continue;
            }
            n.at.iter().for_each(|at| self.node_at[*at as usize] = u32::MAX);
            n.lanes.iter().for_each(|v| self.notes.lanes[v.0 as usize] = (u32::MAX, 0));
        }
        self.known = None;
    }

    fn value_node(&mut self, lanes: &[Value], depth: u32) {
        if depth == 0 || self.spent > BUDGET || matches!(self.source(lanes, self.f.ty(lanes[0])), Source::Node(_)) {
            return;
        }
        let at = lanes.iter().map(|v| self.notes.local(*v)).collect::<Option<Vec<u32>>>();
        if at.is_none() && !lanes.iter().all(|v| self.param.contains_key(v)) {
            return;
        }
        let (mark, before) = (self.nodes.len(), self.cost(None));
        let made = match at {
            Some(at) => self.node(at.clone(), depth) || self.joined && self.copy(at, depth),
            None => self.param_node(lanes),
        };
        if made && self.cost(None) >= before {
            self.undo(mark);
        }
    }

    fn param_node(&mut self, lanes: &[Value]) -> bool {
        let ty = self.f.ty(lanes[0]);
        if !ty.is_float() || !lanes.len().is_power_of_two() || lanes.iter().enumerate().any(|(k, v)| self.f.ty(*v) != ty || self.taken(*v) || lanes[..k].contains(v)) {
            return false;
        }
        self.known = None;
        self.claim(lanes);
        let again: Vec<Value> = lanes.iter().map(|v| self.after(*v)).collect();
        self.nodes.push(Node { kind: Kind::Param, lanes: lanes.to_vec(), at: vec![], ty, parts: vec![again.clone()], rest: vec![] });
        self.value_node(&again, DEEPEST);
        true
    }

    fn node(&mut self, at: Vec<u32>, depth: u32) -> bool {
        if at.iter().enumerate().any(|(k, a)| self.node_at[*a as usize] != u32::MAX || at[..k].contains(a)) {
            return false;
        }
        let Some((node, order)) = self.alike(&at) else { return false };
        self.put(node, order, depth)
    }
    fn copy(&mut self, at: Vec<u32>, depth: u32) -> bool {
        if at.iter().all(|a| *a == at[0]) || !matches!(self.op(at[0]), Inst::Bin(..) | Inst::Un(..) | Inst::Fma(..)) {
            return false;
        }
        let Some((node, order)) = self.alike(&at) else { return false };
        self.put(Node { kind: Kind::Copy, ..node }, order, depth)
    }
    fn put(&mut self, node: Node, order: Vec<usize>, depth: u32) -> bool {
        let k = self.nodes.len();
        self.known = None;
        if node.kind == Kind::Copy {
            self.copies.insert(node.lanes.clone(), k);
        } else {
            for a in &node.at {
                self.node_at[*a as usize] = k as u32;
            }
            self.claim(&node.lanes);
        }
        self.nodes.push(node);
        if self.careful {
            self.spent += self.insts.len() / 8 + 1;
            if self.schedule(&FxHashSet::default()).is_none() {
                self.undo(k);
                return false;
            }
        }
        if self.nodes[k].kind == Kind::Splat {
            self.loads_behind(k, depth);
            return true;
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
        let results = || -> Vec<Value> { at.iter().map(|a| f.insts[self.insts[*a as usize]].first).collect() };
        let small = |ty: Type| !ty.is_vector() && ty.is_int() && at.len() < FEWEST_INT_LANES;
        if let Inst::Store(v, ..) = ops[0] {
            let ty = f.ty(v);
            let stored = ops.iter().map(|o| if let Inst::Store(v, ..) = o { Some(*v) } else { None }).collect::<Option<Vec<Value>>>()?;
            if small(ty) {
                return None;
            }
            return Some((Node { kind: Kind::Store, lanes: vec![], at: at.to_vec(), ty, parts: vec![stored], rest: vec![] }, vec![0]));
        }
        let ty = f.ty(f.insts[self.insts[at[0] as usize]].first.some()?);
        let row = is_row(ty, self.widest);
        let whole = at.len().next_power_of_two() as u32 * ty.bytes();
        let even = at.len().is_power_of_two() || packable(ty) && !matches!(ops[0], Inst::Load(..));
        let fits = matches!(whole, 16 | 32) || whole == 64 && self.widest == 64 && matches!(ops[0], Inst::Load(..));
        if !even || !(packable(ty) && fits || row && whole <= self.widest) || small(ty) || results().iter().any(|v| f.ty(*v) != ty) {
            return None;
        }
        let made = |kind, parts| Node { kind, lanes: results(), at: at.to_vec(), ty, parts, rest: vec![] };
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
                    BinOp::Mul => matches!(ty.scalar(), Type::I16 | Type::I32),
                    BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax => row && ty.scalar_bytes() < 8,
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
            Inst::Splat(..) => {
                let part = ops.iter().map(|x| if let Inst::Splat(_, a) = x { Some(*a) } else { None }).collect::<Option<Vec<Value>>>()?;
                let same = part.iter().all(|v| *v == part[0]);
                (same || self.behind(&part, ty).is_some()).then(|| (made(Kind::Splat, vec![part]), vec![]))
            }
            Inst::Shuffle(a, b, picks) if f.ty(a) == ty => {
                let mut parts = vec![vec![], vec![]];
                for op in &ops {
                    let Inst::Shuffle(p, q, m) = *op else { return None };
                    if f.ty(p) != ty || f.consts[m] != f.consts[picks] {
                        return None;
                    }
                    parts[0].push(p);
                    parts[1].push(if a == b { p } else { q });
                    if a == b && p != q {
                        return None;
                    }
                }
                Some((made(Kind::Op, parts), vec![0, 1]))
            }
            _ => None,
        }
    }

    fn behind(&self, lanes: &[Value], ty: Type) -> Option<Vec<u32>> {
        let loads = self.loads.as_ref()?;
        let place = |v: Value| self.places[self.notes.local(v)? as usize].as_ref().filter(|p| !p.1).map(|p| p.0);
        let first = place(lanes[0])?;
        let (base, index, scale, from) = first.parts();
        let (one, row) = (ty.scalar_bytes() as i64, ty.bytes() as i64);
        for (k, v) in lanes.iter().enumerate() {
            let (b, i, s, at) = place(*v)?.parts();
            if (b, i, s) != (base, index, scale) || at != from.checked_add(k as i64 * row)? {
                return None;
            }
        }
        let lowest = self.lowest.get(&(base, index, scale, ty.scalar())).copied()?;
        let starts = (0..row / one).filter_map(|j| from.checked_sub(j * one));
        let (even, odd): (Vec<i64>, Vec<i64>) = starts.partition(|s| s.wrapping_sub(lowest) % row == 0);
        even.into_iter().chain(odd).find_map(|start| {
            (0..lanes.len() as i64 * row / one).map(|k| loads.get(&(base, index, scale, ty.scalar(), start.checked_add(k * one)?)).copied()).collect()
        })
    }
    fn loads_behind(&mut self, k: usize, depth: u32) {
        let (lanes, ty) = (self.nodes[k].parts[0].clone(), self.nodes[k].ty);
        if lanes.iter().any(|v| self.taken(*v)) || lanes.iter().all(|v| *v == lanes[0]) {
            return;
        }
        let Some(at) = self.behind(&lanes, ty) else { return };
        let row = ty.lanes() as usize;
        let columns: Vec<Vec<u32>> = (0..row).filter_map(|j| at.iter().skip(j).step_by(row).map(|a| self.splats.get(&self.f.insts[self.insts[*a as usize]].first).copied()).collect()).collect();
        if self.node(at, depth) {
            for c in columns {
                self.node(c, depth);
            }
        }
    }
    fn find_loads(&mut self) {
        let mut loads = FxHashMap::default();
        for at in 0..self.insts.len() as u32 {
            if let Inst::Splat(_, x) = self.op(at) {
                self.splats.insert(x, at);
            }
            let (Inst::Load(ty, .., m), Some((place, false))) = (self.op(at), &self.places[at as usize]) else { continue };
            if packable(ty) && !m.has(Mem::NONTEMPORAL | Mem::AHEAD) {
                let (base, index, scale, from) = place.parts();
                loads.entry((base, index, scale, ty, from)).or_insert(at);
                self.lowest.entry((base, index, scale, ty)).and_modify(|l| *l = from.min(*l)).or_insert(from);
            }
        }
        self.loads = Some(loads);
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
        if let (Some(a), Some(b)) = (self.notes.lane(first), self.notes.lane(other)) {
            if a.0 == b.0 && b.1 as i64 == a.1 as i64 + k {
                return 5;
            }
        }
        if self.param.contains_key(&first) && self.param.contains_key(&other) {
            return 1;
        }
        let f = self.f;
        let (Some(x), Some(y)) = (f.def_inst(first), f.def_inst(other)) else { return 0 };
        let deeper = |p: Value, q: Value| if depth > 0 { self.fit(p, q, k, depth - 1) } else { 0 };
        match (x, y) {
            (Inst::Iconst(..), Inst::Iconst(..)) | (Inst::Fconst(..), Inst::Fconst(..)) => 3,
            (Inst::Load(..), Inst::Load(..)) => match (self.notes.local(first), self.notes.local(other)) {
                (Some(a), Some(b)) if self.follows(a, b, k) => 4,
                _ => 1,
            },
            (Inst::Bin(o, a, b), Inst::Bin(p, c, d)) if o == p => {
                let straight = deeper(a, c) + deeper(b, d);
                2 + if o.commutative() { straight.max(deeper(a, d) + deeper(b, c)) } else { straight }
            }
            (Inst::Un(o, a), Inst::Un(p, b)) if o == p => 2 + deeper(a, b),
            (Inst::Splat(..), Inst::Splat(..)) => 2,
            _ => 0,
        }
    }

    fn splat_of(&self, n: &Node) -> Option<Wide> {
        wide_splat(|v| self.notes.lane(v), &self.nodes, n)
    }
    fn source(&self, lanes: &[Value], ty: Type) -> Source {
        source(self.f, |v| self.notes.lane(v), &self.nodes, &self.copies, lanes, ty)
    }

    fn cost(&mut self, scalars: Option<&mut FxHashSet<Value>>) -> f32 {
        if let (Some(known), None) = (self.known, &scalars) {
            return known;
        }
        let f = self.f;
        let mut total = 0.0;
        let mut seen: FxHashSet<&[Value]> = FxHashSet::default();
        self.spent += self.nodes.len();
        self.notes.turn += 1;
        for n in self.nodes.iter().filter(|n| n.kind != Kind::Dropped) {
            let wide = n.width() as u32 * n.ty.bytes() > 16;
            for (k, a) in n.at.iter().enumerate().filter(|_| n.kind != Kind::Copy) {
                let op = f.insts[self.insts[*a as usize]].op;
                total -= weight(self.cpu, &op, n.ty, 1);
                match op {
                    Inst::Load(_, p, ..) if k > 0 => self.notes.mark(p).taken += 1,
                    Inst::Store(v, p, ..) => {
                        self.notes.mark(v).taken += 1;
                        self.notes.mark(p).taken += (k > 0) as u32;
                    }
                    Inst::Load(..) => {}
                    op => f.operands(&op, |v| self.notes.mark(v).taken += 1),
                }
            }
            match n.at.first() {
                Some(_) if n.kind == Kind::Splat => {
                    let from = self.splat_of(n);
                    if !matches!(from, Some(Wide::Picks(_))) {
                        n.parts[0].iter().for_each(|v| self.notes.mark(*v).wanted = true);
                    }
                    total += if from.is_some() { 1.0 } else { 2.0 * n.at.len() as f32 };
                    continue;
                }
                Some(_) if n.kind == Kind::Verdict => total += (n.parts.len() + n.rest.len()) as f32 + 2.0,
                Some(at) => total += weight(self.cpu, &f.insts[self.insts[*at as usize]].op, n.ty, n.width() as u32),
                None => n.parts[0].iter().for_each(|v| self.notes.mark(*v).taken += 1),
            }
            let int = n.ty.is_int();
            for lanes in &n.parts {
                let from = self.source(lanes, n.ty);
                if matches!(from, Source::Node(_) | Source::Const) || !seen.insert(lanes) {
                    continue;
                }
                if self.joined && matches!(from, Source::Splat | Source::Gather) && self.around.is_some_and(|a| a.still(self.b, lanes).is_some()) {
                    lanes.iter().for_each(|v| self.notes.mark(*v).wanted = true);
                    total += HELD;
                    continue;
                }
                total += match from {
                    Source::Node(_) | Source::Const => 0.0,
                    Source::Splat => {
                        self.notes.mark(lanes[0]).wanted = true;
                        1.0 + int as u32 as f32
                    }
                    Source::Shuffle(..) => 1.0 + wide as u32 as f32,
                    Source::Gather => {
                        lanes.iter().for_each(|v| self.notes.mark(*v).wanted = true);
                        lanes.len() as f32 * if int { 1.5 } else { 1.0 } - !int as u32 as f32 + 2.0 * wide as u32 as f32
                    }
                };
            }
        }
        let mut copied: Vec<u32> = self.copies.values().flat_map(|k| &self.nodes[*k].at).copied().filter(|at| self.node_at[*at as usize] == u32::MAX).collect();
        copied.sort_unstable();
        copied.dedup();
        self.dead.clear();
        for at in copied.into_iter().rev() {
            let inst = &f.insts[self.insts[at as usize]];
            let Mark { taken, wanted, .. } = *self.notes.mark(inst.first);
            if !wanted && taken == self.uses[inst.first.0 as usize] {
                total -= weight(self.cpu, &inst.op, f.ty(inst.first), 1);
                f.operands(&inst.op, |v| self.notes.mark(v).taken += 1);
                self.dead.insert(at);
            }
        }
        let mut alone = FxHashSet::default();
        for n in self.nodes.iter().filter(|n| !matches!(n.kind, Kind::Dropped | Kind::Copy)) {
            for (k, v) in n.lanes.iter().enumerate() {
                let Mark { taken, wanted, .. } = *self.notes.mark(*v);
                let inside = if self.again.is_empty() { self.uses[v.0 as usize] } else { self.inside.get(v).copied().unwrap_or(0) };
                let near = wanted || inside > taken;
                if scalars.is_some() && (near || self.uses[v.0 as usize] > taken) {
                    alone.insert(*v);
                }
                if near {
                    total += (k > 0) as u32 as f32 + (k as u32 * n.ty.bytes() >= 16) as u32 as f32 + n.ty.is_int() as u32 as f32;
                }
            }
        }
        if let Some(s) = scalars {
            *s = alone;
        }
        self.known = Some(total);
        total
    }

    fn drop_stalled(&mut self) {
        let stalled: Vec<usize> = (0..self.nodes.len()).filter(|k| self.nodes[*k].kind == Kind::Load && self.stalls(&self.nodes[*k])).collect();
        for k in stalled {
            let n = &mut self.nodes[k];
            n.kind = Kind::Dropped;
            for (v, at) in n.lanes.iter().zip(&n.at) {
                self.node_at[*at as usize] = u32::MAX;
                self.notes.lanes[v.0 as usize] = (u32::MAX, 0);
            }
        }
        self.known = None;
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

enum Wide {
    Same,
    Picks(usize),
}
fn wide_splat(lane: impl Fn(Value) -> Option<(usize, usize)>, nodes: &[Node], n: &Node) -> Option<Wide> {
    let lanes = &n.parts[0];
    if lanes.iter().all(|v| *v == lanes[0]) {
        return Some(Wide::Same);
    }
    let (from, _) = lane(lanes[0])?;
    let whole = lanes.len() as u32 * n.ty.bytes();
    (nodes[from].lanes.len() as u32 * nodes[from].ty.bytes() == whole && lanes.iter().all(|v| lane(*v).is_some_and(|x| x.0 == from))).then_some(Wide::Picks(from))
}

fn weight(cpu: &Cpu, op: &Inst, ty: Type, lanes: u32) -> f32 {
    match op {
        op if is_slow(op) => (if ty.scalar() == Type::F64 { 5.0 } else { 3.0 }) * times_as_long(cpu, op, ty.scalar(), lanes * ty.bytes()),
        Inst::Load(..) => 0.5,
        _ => 1.0,
    }
}

fn goes_in_twos(cpu: &Cpu, op: &Inst, ty: Type) -> bool {
    is_row(ty, 32) && times_as_long(cpu, op, ty.scalar(), 2 * ty.bytes()) == 1.0
}

fn times_as_long(cpu: &Cpu, op: &Inst, ty: Type, bytes: u32) -> f32 {
    let kind = match (op, ty) {
        (Inst::Un(..), Type::F64) => dream_cpu::Kind::FSqrt64,
        (Inst::Un(..), _) => dream_cpu::Kind::FSqrt32,
        (_, Type::F64) => dream_cpu::Kind::FDiv64,
        _ => dream_cpu::Kind::FDiv32,
    };
    if !cpu.supports(kind, dream_cpu::Width::of_bytes(bytes)) {
        return bytes as f32 / 16.0;
    }
    cpu.busy(kind, dream_cpu::Width::of_bytes(bytes)) as f32 / cpu.busy(kind, dream_cpu::Width::B16) as f32
}

fn source(f: &Function, lane: impl Fn(Value) -> Option<(usize, usize)>, nodes: &[Node], copies: &FxHashMap<Vec<Value>, usize>, lanes: &[Value], ty: Type) -> Source {
    if let Some((n, 0)) = lane(lanes[0])
        && nodes[n].lanes == lanes
    {
        return Source::Node(n);
    }
    if let Some(n) = copies.get(lanes) {
        return Source::Node(*n);
    }
    if lanes.iter().all(|v| constant(f, *v).is_some()) {
        return Source::Const;
    }
    if lanes.iter().all(|v| *v == lanes[0]) {
        return Source::Splat;
    }
    let mut from: Vec<usize> = vec![];
    for v in lanes {
        let Some((n, _)) = lane(*v) else { return Source::Gather };
        if !from.contains(&n) {
            from.push(n);
        }
    }
    if from.len() > 2 || from.iter().any(|n| nodes[*n].lanes.len() != lanes.len() || nodes[*n].ty != ty) {
        return Source::Gather;
    }
    Source::Shuffle(from[0], *from.last().unwrap())
}

fn constant(f: &Function, v: Value) -> Option<Vec<u8>> {
    match f.def_inst(v)? {
        Inst::Iconst(ty, k) => Some(k.to_le_bytes()[..ty.bytes() as usize].to_vec()),
        Inst::Fconst(ty, k) => Some(k.to_le_bytes()[..ty.bytes() as usize].to_vec()),
        Inst::Vconst(_, c) => Some(f.consts[c].to_vec()),
        _ => None,
    }
}

struct Emitter<'a> {
    f: &'a mut Function,
    b: Block,
    p: &'a Packs,
    out: Vec<InstId>,
    vectors: Vec<Value>,
    made: FxHashMap<Vec<Value>, Value>,
    around: Option<&'a Around<'a>>,
}

fn emit(f: &mut Function, b: Block, p: &Packs, preds: &[Block], around: Option<&Around>, with: &mut Subst) {
    let mut e = Emitter { around, f, b, p, out: vec![], vectors: vec![Value::NONE; p.nodes.len()], made: FxHashMap::default() };
    (0..p.nodes.len()).filter(|k| p.nodes[*k].kind == Kind::Param).for_each(|k| e.param(k, with));
    for &u in &p.order {
        match (u as usize).checked_sub(p.insts.len()) {
            None => e.out.push(p.insts[u as usize]),
            Some(k) => e.node(k, with),
        }
    }
    let carried: Vec<&Node> = p.nodes.iter().filter(|n| n.kind == Kind::Param).collect();
    let span = p.insts.first().map_or(Span::NONE, |i| e.f.spans[*i]);
    let again: Vec<Value> = carried.iter().map(|n| e.part(&n.parts[0], n.ty, span)).collect();
    let out = e.out;
    f.blocks[b].insts = out;
    if carried.is_empty() {
        return;
    }
    for &from in preds.iter().filter(|p| **p != b) {
        let args = given(f, from, b);
        let mut added = vec![];
        for n in &carried {
            let lanes: Vec<Value> = n.lanes.iter().map(|v| args[p.params.iter().position(|q| q == v).unwrap()]).collect();
            let mut out = std::mem::take(&mut f.blocks[from].insts);
            added.push(together(f, &mut out, &lanes, n.ty, span));
            f.blocks[from].insts = out;
        }
        push_args(f, from, b, &added);
    }
    push_args(f, b, b, &again);
    let gone: Vec<bool> = f.blocks[b].params.iter().map(|v| p.params.contains(v) && carried.iter().any(|n| n.lanes.contains(v))).collect();
    remove_params(f, b, preds, &gone);
}

fn put(f: &mut Function, out: &mut Vec<InstId>, op: Inst, ty: Type, span: Span) -> Value {
    let i = f.make_inst(op, &[ty], span);
    out.push(i);
    f.insts[i].first
}

fn together(f: &mut Function, out: &mut Vec<InstId>, lanes: &[Value], ty: Type, span: Span) -> Value {
    let wide = joined(ty, lanes.len());
    let filled: Vec<Value>;
    let lanes = if lanes.len().is_power_of_two() {
        lanes
    } else {
        filled = (0..lanes.len().next_power_of_two()).map(|k| lanes[k.min(lanes.len() - 1)]).collect();
        &filled
    };
    if let Some(known) = lanes.iter().map(|v| constant(f, *v)).collect::<Option<Vec<Vec<u8>>>>() {
        let c = f.consts.push(known.concat().into());
        return put(f, out, Inst::Vconst(wide, c), wide, span);
    }
    if ty.is_vector() {
        let row = ty.lanes();
        let mut mix = |f: &mut Function, a: Value, b: Value, picks: Vec<u8>| {
            let to = ty.scalar().vec(picks.len() as u32);
            let c = f.consts.push(picks.into());
            put(f, out, Inst::Shuffle(a, b, c), to, span)
        };
        if lanes.iter().all(|v| *v == lanes[0]) {
            return mix(f, lanes[0], lanes[0], (0..wide.lanes()).map(|k| (k % row) as u8).collect());
        }
        let mut parts = lanes.to_vec();
        while parts.len() > 1 {
            let both = 2 * f.ty(parts[0]).lanes();
            parts = parts.chunks(2).map(|c| mix(f, c[0], c[1], (0..both as u8).collect())).collect();
        }
        return parts[0];
    }
    if wide.bytes() > 16 && lanes.iter().any(|v| *v != lanes[0]) {
        let (low, high) = lanes.split_at(lanes.len() / 2);
        let halves = [together(f, out, low, ty, span), together(f, out, high, ty, span)];
        let c = f.consts.push((0..lanes.len() as u8).collect());
        return put(f, out, Inst::Shuffle(halves[0], halves[1], c), wide, span);
    }
    let first = put(f, out, Inst::Splat(wide, lanes[0]), wide, span);
    let others = if lanes.iter().all(|v| *v == lanes[0]) { &[] } else { &lanes[1..] };
    others.iter().enumerate().fold(first, |acc, (k, x)| put(f, out, Inst::Insert(acc, *x, k as u8 + 1), wide, span))
}

impl Emitter<'_> {
    fn ins(&mut self, op: Inst, ty: Type, span: Span) -> Value {
        put(self.f, &mut self.out, op, ty, span)
    }

    fn node(&mut self, k: usize, with: &mut Subst) {
        let n = &self.p.nodes[k];
        let count = n.at.len();
        let ty = joined(n.ty, count);
        let ids: Vec<InstId> = n.at.iter().map(|a| self.p.insts[*a as usize]).collect();
        let span = self.f.spans[ids[0]];
        if n.kind == Kind::Splat {
            self.vectors[k] = self.splat(n, ty, span);
            self.lanes_alone(k, span, with);
            return;
        }
        let parts: Vec<Value> = n.parts.iter().map(|lanes| self.part(lanes, n.ty, span)).collect();
        if n.kind == Kind::Verdict {
            self.verdict(&ids, &parts, &n.rest, span, with);
            return;
        }
        let first = self.f.insts[ids[0]].op;
        let shared = |f: &Function| {
            let mut all = ids.iter().map(|i| match f.insts[*i].op {
                Inst::Load(.., m) | Inst::Store(.., m) => m,
                _ => unreachable!(),
            });
            let mut m = all.next().unwrap();
            for x in all {
                m.flags = Mem::claims_of_both(m.flags, x.flags);
                m.alias = f.shared_alias(m.alias, x.alias);
            }
            m
        };
        let op = match first {
            Inst::Load(_, p, off, _) => Inst::Load(ty, p, off, shared(self.f)),
            Inst::Store(_, p, off, _) => Inst::Store(parts[0], p, off, shared(self.f)),
            Inst::Bin(o, ..) => Inst::Bin(o, parts[0], parts[1]),
            Inst::Un(o, _) => Inst::Un(o, parts[0]),
            Inst::Fma(..) => Inst::Fma(parts[0], parts[1], parts[2]),
            Inst::Shuffle(.., m) => {
                let row = n.ty.lanes() as u8;
                let one = self.f.consts[m].clone();
                let all = (0..count as u8).flat_map(|k| one.iter().map(move |x| if *x < row { x + k * row } else { x - row + (k + count as u8) * row })).collect();
                Inst::Shuffle(parts[0], parts[1], self.f.consts.push(all))
            }
            _ => unreachable!(),
        };
        if n.kind == Kind::Store {
            let i = self.f.make_inst(op, &[], span);
            self.out.push(i);
            return;
        }
        self.vectors[k] = self.ins(op, ty, span);
        if n.kind != Kind::Copy {
            self.lanes_alone(k, span, with);
        }
    }
    fn verdict(&mut self, ids: &[InstId], parts: &[Value], rest: &[Value], span: Span, with: &mut Subst) {
        let Inst::Bin(o, ..) = self.f.insts[ids[0]].op else { unreachable!() };
        let Inst::Fcmp(cc, ..) = self.f.insts[*ids.last().unwrap()].op else { unreachable!() };
        let mask = self.f.ty(parts[0]).mask();
        let one = |e: &mut Self, p: &[Value]| e.ins(Inst::Fcmp(cc, p[0], p[1]), mask, span);
        let mut all = one(self, &parts[..2]);
        for p in parts[2..].chunks(2) {
            let next = one(self, p);
            all = self.ins(Inst::Bin(o, all, next), mask, span);
        }
        let bits = if mask.lanes() > 32 { Type::I64 } else { Type::I32 };
        let set = self.ins(Inst::Un(UnOp::MoveMask, all), bits, span);
        let (cc, k) = if o == BinOp::And { (Cc::Eq, (1i64 << mask.lanes()) - 1) } else { (Cc::Ne, 0) };
        let k = self.ins(Inst::Iconst(bits, k), bits, span);
        let mut said = self.ins(Inst::Cmp(cc, set, k), Type::B1, span);
        for r in rest {
            said = self.ins(Inst::Bin(o, said, *r), Type::B1, span);
        }
        with.insert(self.f.insts[ids[0]].first, said);
    }
    fn lanes_alone(&mut self, k: usize, span: Span, with: &mut Subst) {
        let n = &self.p.nodes[k];
        for (at, lane) in n.lanes.iter().enumerate() {
            if self.p.scalars.contains(lane) {
                let x = if n.ty.is_vector() {
                    let row = n.ty.lanes() as usize;
                    let c = self.f.consts.push((at * row..(at + 1) * row).map(|k| k as u8).collect());
                    self.ins(Inst::Shuffle(self.vectors[k], self.vectors[k], c), n.ty, span)
                } else {
                    self.ins(Inst::Extract(self.vectors[k], at as u8), n.ty, span)
                };
                with.insert(*lane, x);
            }
        }
    }
    fn param(&mut self, k: usize, with: &mut Subst) {
        let n = &self.p.nodes[k];
        self.vectors[k] = self.f.add_param(self.b, joined(n.ty, n.lanes.len()));
        let span = self.p.insts.first().map_or(Span::NONE, |i| self.f.spans[*i]);
        self.lanes_alone(k, span, with);
    }

    fn splat(&mut self, n: &Node, ty: Type, span: Span) -> Value {
        let lanes = &n.parts[0];
        match wide_splat(|v| self.p.lane_of.get(&v).copied(), &self.p.nodes, n) {
            Some(Wide::Same) => self.ins(Inst::Splat(ty, lanes[0]), ty, span),
            Some(Wide::Picks(from)) => {
                let picks = lanes.iter().flat_map(|v| std::iter::repeat_n(self.p.lane_of[v].1 as u8, n.ty.lanes() as usize)).collect();
                let c = self.f.consts.push(picks);
                self.ins(Inst::Shuffle(self.vectors[from], self.vectors[from], c), ty, span)
            }
            None => {
                let alone: Vec<Value> = lanes.iter().map(|v| self.ins(Inst::Splat(n.ty, *v), n.ty, span)).collect();
                together(self.f, &mut self.out, &alone, n.ty, span)
            }
        }
    }

    fn part(&mut self, lanes: &[Value], ty: Type, span: Span) -> Value {
        if let Some(v) = self.made.get(lanes) {
            return *v;
        }
        let wide = joined(ty, lanes.len());
        let row = ty.lanes() as usize;
        let v = match source(self.f, |v| self.p.lane_of.get(&v).copied(), &self.p.nodes, &self.p.copies, lanes, ty) {
            Source::Node(k) => return self.vectors[k],
            from @ (Source::Const | Source::Splat | Source::Gather) => match self.around.filter(|_| self.p.joined && !matches!(from, Source::Const)).and_then(|a| a.still(self.b, lanes)) {
                Some(b) => {
                    let mut out = std::mem::take(&mut self.f.blocks[b].insts);
                    let v = together(self.f, &mut out, lanes, ty, span);
                    self.f.blocks[b].insts = out;
                    v
                }
                None => together(self.f, &mut self.out, lanes, ty, span),
            },
            Source::Shuffle(a, b) => {
                let picks = lanes.iter().map(|v| self.p.lane_of[v]).flat_map(|(n, k)| (0..row).map(move |j| ((k + if n == a { 0 } else { lanes.len().next_power_of_two() }) * row + j) as u8)).collect::<Vec<u8>>();
                let picks = (0..wide.lanes() as usize).map(|k| picks[if k < picks.len() { k } else { picks.len() - row + k % row }]).collect();
                let c = self.f.consts.push(picks);
                self.ins(Inst::Shuffle(self.vectors[a], self.vectors[b], c), wide, span)
            }
        };
        self.made.insert(lanes.to_vec(), v);
        v
    }
}
