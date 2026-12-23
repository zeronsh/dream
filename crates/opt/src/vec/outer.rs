use super::{AROUND_VECTORS, Costs};
use super::cost;
use super::jam::{Built, Jam, Mode};
use crate::loops::alias::*;
use crate::loops::edit::*;
use crate::loops::known::Known;
use crate::loops::poly::*;
use crate::loops::scev::*;
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::Cpu;
use dream_ir::cfg::LoopId;
use dream_ir::*;
use std::rc::Rc;

const MAX_SIZE: usize = 160;
const MAX_BLOCKS: usize = 16;
const SHORT_TRIP: u64 = 16;
const SHORT_SIZE: u64 = 128;
const GUESSED_TRIP: u64 = 32;
const GUESSED_ROWS: f64 = 64.0;
const LEFT_FOR_SCALARS: u32 = 2;
const WORTH: f64 = 0.85;
const LARGER_IS_BETTER_BY: f64 = 0.95;
const REUSED: u32 = 4;
const MOST_TURNS: i64 = 1 << 31;
const LONGEST_STEP: i64 = 1 << 29;
const NEAR: i64 = 1 << 20;
const MOST_CONFLICTS: usize = 8;

#[derive(Clone)]
pub struct Reach {
    base: Poly,
    lo: i64,
    hi: i64,
    steps: Vec<(Poly, LoopId, Trip)>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Class {
    Uniform,
    Affine(i64),
    Varying,
}
impl Class {
    fn join(self, o: Class) -> Class {
        if self == o { self } else { Class::Varying }
    }
}

pub struct Nested {
    pub l: LoopId,
    pub shape: LoopShape,
    pub exit: Block,
    pub blocks: Vec<Block>,
    pub children: Vec<(LoopId, u64)>,
    pub short: Vec<LoopId>,
    pub runs: FxHashSet<InstId>,
    pub trip: Trip,
    pub conflicts: Vec<(Reach, Reach)>,
    pub class: FxHashMap<Value, Class>,
    pub steps: Vec<Poly>,
    pub wide: FxHashSet<Value>,
    pub halves: FxHashSet<Value>,
    pub small: FxHashMap<Value, bool>,
    pub sums: Vec<Sum>,
    pub apart: FxHashSet<InstId>,
    pub reuses: bool,
}

pub struct Sum {
    pub child: LoopId,
    pub load: InstId,
    pub store: InstId,
    pub along: FxHashSet<Value>,
    costs: [Option<f64>; 2],
}

impl Nested {
    fn unrolled(&self, l: LoopId) -> bool {
        self.short.contains(&l)
    }
    fn joined(&self, c: LoopId, rows: u32) -> Option<f64> {
        self.sums.iter().find(|s| s.child == c)?.costs.get(rows.trailing_zeros() as usize - 1).copied().flatten()
    }
    pub fn class(&self, v: Value) -> Class {
        self.class.get(&v).copied().unwrap_or(Class::Uniform)
    }
}

macro_rules! no {
    ($($t:tt)*) => {{
        if std::env::var_os("DREAM_VEC_DEBUG").is_some() { eprintln!("outer loop left alone: {}", format!($($t)*)); }
        return None;
    }};
}

pub struct Done {
    pub kept: Vec<Block>,
}

fn surveyed(f: &Function, n: &Rc<Nest>, m: &Module, cpu: &Cpu, wanted: impl Fn(Block) -> bool) -> Vec<(Nested, Option<f64>)> {
    let mut costs = Costs::new(f, n.clone(), m);
    let mut s = Scev::new(f, n);
    let ids: Vec<LoopId> = n.loops.loops.ids().filter(|l| n.shape[*l].as_ref().is_some_and(|x| !x.innermost && wanted(x.header))).collect();
    let mut alias = Alias::new(f, n, m);
    ids.into_iter()
        .filter_map(|l| {
            alias.depth = n.loops.loops[l].depth;
            let mut x = survey(&mut s, &alias, l, 2)?;
            if cost::converts_long(cpu) {
                x.small.clear();
            }
            let mem: Vec<(LoopId, [InstId; 2])> = x.sums.iter().map(|s| (s.child, [s.load, s.store])).collect();
            for sum in &mut x.sums {
                let shared: Vec<InstId> = mem.iter().filter(|m| m.0 == sum.child).flat_map(|m| m.1).collect();
                let p = costs.plan(cpu, n.shape[sum.child].as_ref().unwrap().header);
                sum.costs = std::array::from_fn(|k| p.as_ref().map(|p| cost::joined(cpu, f, p, 2 << k, &shared)));
            }
            let base = price(f, n, cpu, &x, &x.blocks.iter().map(|b| (*b, *b)).collect::<Vec<_>>(), &[], |c, turns| costs.cycles_of_all_turns(cpu, n.shape[c].as_ref().unwrap().header, turns));
            Some((x, base))
        })
        .collect()
}

pub fn cycles(f: &mut Function, known: &mut Known, m: &Module, cpu: &Cpu, header: Block) -> Option<f64> {
    let n = known.nest(f);
    let (x, base) = surveyed(f, &n, m, cpu, |h| h == header).pop()?;
    choose(f, &n, cpu, &x, base?, 128).map(|c| c.0)
}

fn reused(f: &mut Function, known: &mut Known, m: &Module, done: &mut Done) -> Vec<Block> {
    let n = known.nest(f);
    let depth = |l: LoopId| n.loops.loops[l].depth;
    let found: Vec<Nested> = {
        let mut alias = Alias::new(f, &n, m);
        let mut s = Scev::new(f, &n);
        let outermost = n.loops.loops.ids().filter(|l| n.loops.loops.ids().any(|c| depth(c) == depth(*l) + 2 && n.within(c, *l)));
        outermost
            .filter_map(|l| {
                alias.depth = depth(l);
                survey(&mut s, &alias, l, 3).filter(|x| x.reuses)
            })
            .collect()
    };
    if found.is_empty() {
        return vec![];
    }
    let mut left = vec![];
    for x in &found {
        let Some(b) = Jam::build(f, &n, x, Mode::Copies, REUSED) else { continue };
        link(f, x, REUSED, &b);
        done.kept.push(b.blocks[&x.shape.header]);
        left.extend(x.children.iter().map(|c| n.shape[c.0].as_ref().unwrap().header));
    }
    known.blocks();
    crate::loops::canon::simplify(f, known);
    left
}

pub fn run(f: &mut Function, known: &mut Known, m: &Module, cpu: &Cpu) -> Done {
    let mut done = Done { kept: vec![] };
    let left = reused(f, known, m, &mut done);
    let mut again: FxHashMap<Block, u32> = FxHashMap::default();
    for round in 0..2 {
        let n = known.nest(f);
        if n.shape.iter().flatten().all(|x| x.innermost) {
            return done;
        }
        let nests = surveyed(f, &n, m, cpu, |h| round == 0 && !left.contains(&h) || again.contains_key(&h));
        let mut changed = false;
        let mut rows = vec![];
        let mut next: FxHashMap<Block, u32> = FxHashMap::default();
        for (x, base) in &nests {
            let most = again.get(&x.shape.header).copied().unwrap_or(128);
            let Some((_, mode, vf)) = base.and_then(|b| choose(f, &n, cpu, x, b, most)) else { continue };
            let b = Jam::build(f, &n, x, mode, vf).unwrap();
            if vf > 4 && x.trip.known.is_none_or(|k| k % vf as u64 >= 2) {
                next.insert(x.shape.header, vf / 2);
            }
            link(f, x, vf, &b);
            done.kept.extend(x.children.iter().filter(|c| !x.unrolled(c.0)).map(|c| b.blocks[&n.shape[c.0].as_ref().unwrap().header]));
            done.kept.push(b.blocks[&x.shape.header]);
            rows.extend(b.rows);
            changed = true;
        }
        if !changed {
            break;
        }
        known.blocks();
        if !rows.is_empty() {
            let tiles = super::tiles::run(f, &known.nest(f), rows);
            done.kept.extend(tiles);
            known.blocks();
        }
        crate::loops::canon::simplify(f, known);
        again = next;
        if again.is_empty() {
            break;
        }
    }
    done
}

pub(super) struct Mark {
    blocks: usize,
    insts: usize,
    values: usize,
    vals: usize,
    consts: usize,
}
impl Mark {
    pub(super) fn of(f: &Function) -> Mark {
        Mark { blocks: f.blocks.len(), insts: f.insts.len(), values: f.values.len(), vals: f.vals.raw.len(), consts: f.consts.len() }
    }
    pub(super) fn restore(&self, f: &mut Function) {
        f.blocks.raw.truncate(self.blocks);
        f.insts.raw.truncate(self.insts);
        f.spans.raw.truncate(self.insts);
        f.values.raw.truncate(self.values);
        f.vals.raw.truncate(self.vals);
        f.consts.raw.truncate(self.consts);
    }
}

fn any() -> bool {
    static ANY: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("DREAM_VEC_ANY").is_some());
    *ANY
}

fn choose(f: &mut Function, n: &Nest, cpu: &Cpu, x: &Nested, base: f64, most: u32) -> Option<(f64, Mode, u32)> {
    let mark = Mark::of(f);
    let mut best: Option<(f64, Mode, u32)> = None;
    for mode in cost::widths_of(cpu).map(Mode::Vectors).chain([Mode::Copies]) {
        let top = if mode == Mode::Copies { 8 } else { 128 }.min(most);
        let mut vf = if mode == Mode::Copies { 2 } else { 4 };
        let mut worse = 0;
        while vf <= top && worse < 2 {
            if x.trip.known.is_some_and(|k| k < vf as u64) {
                break;
            }
            let per = Jam::build(f, n, x, mode, vf).and_then(|b| {
                let blocks: Vec<(Block, Block)> = x.blocks.iter().map(|o| (*o, b.blocks[o])).collect();
                price(f, n, cpu, x, &blocks, &b.rows, |c, turns| x.joined(c, vf).map(|k| k * turns as f64 + AROUND_VECTORS))
            });
            mark.restore(f);
            if per.is_some() && any() {
                if best.is_none() || (f.insts.len() as u32).wrapping_add(vf).wrapping_mul(0x9e37_79b9) >> 30 == 0 {
                    best = Some((0.0, mode, vf));
                }
                vf *= 2;
                continue;
            }
            let Some(cost) = per else {
                worse += 1;
                vf *= 2;
                continue;
            };
            let rows = x.trip.known.map_or(GUESSED_ROWS.max(2.0 * vf as f64), |k| k as f64);
            let rest = x.trip.known.map_or(vf / 2, |k| (k % vf as u64) as u32);
            let single = rest.min(LEFT_FOR_SCALARS);
            let own = cost / vf as f64;
            let per = (own * (rows + (rest - single) as f64) + base * single as f64) / rows;
            if best.is_none_or(|b| per < b.0 * LARGER_IS_BETTER_BY) {
                best = Some((per, mode, vf));
                worse = 0;
            } else {
                worse += 1;
            }
            vf *= 2;
        }
    }
    if std::env::var_os("DREAM_VEC_DEBUG").is_some() {
        eprintln!("outer loop {}: {best:?} against {base:.1}", x.shape.header);
    }
    let (per, mode, vf) = best?;
    (per < base * WORTH).then_some((per, mode, vf))
}

fn price(f: &Function, n: &Nest, cpu: &Cpu, x: &Nested, blocks: &[(Block, Block)], rows: &[super::tiles::Rows], mut inner: impl FnMut(LoopId, u64) -> Option<f64>) -> Option<f64> {
    let turned: FxHashSet<InstId> = rows.iter().flat_map(|r| r.chain(f)).collect();
    let sides: Vec<(InstId, u32)> = rows.iter().map(|r| (r.maker(f), r.loads.len() as u32)).collect();
    let turned = cost::Turned { insts: &turned, sides: &sides };
    let mut total = cost::nest_part(cpu, f, &blocks.iter().filter(|b| n.loops.of[b.0] == x.l).map(|b| b.1).collect::<Vec<_>>(), None, false, &turned)?;
    for &(c, trip) in &x.children {
        let own: Vec<Block> = blocks.iter().filter(|b| n.loops.of[b.0] == c).map(|b| b.1).collect();
        let shape = n.shape[c].as_ref().unwrap();
        let now = |b: Block| blocks.iter().find(|p| p.0 == b).unwrap().1;
        let plain = cost::nest_part(cpu, f, &own, Some((now(shape.header), now(shape.latch))), x.unrolled(c), &turned).map(|p| p * trip as f64);
        let vectors = inner(c, trip);
        total += match (plain, vectors) {
            (None, Some(_)) if blocks.iter().any(|b| b.0 != b.1) => return None,
            (Some(a), Some(b)) => a.min(b),
            (a, b) => a.or(b)?,
        };
    }
    Some(total)
}

fn survey(s: &mut Scev, alias: &Alias, l: LoopId, levels: u32) -> Option<Nested> {
    let (f, n) = (s.f, s.n);
    let shape = n.shape[l].clone()?;
    let blocks = n.loops.loops[l].blocks.clone();
    if n.cold.contains(shape.header.0 as usize) || blocks.len() > MAX_BLOCKS || blocks.iter().map(|b| f.blocks[*b].insts.len()).sum::<usize>() > MAX_SIZE {
        no!("{} is cold or too large", shape.header);
    }
    let kids: Vec<LoopId> = n.loops.loops.ids().filter(|c| n.loops.loops[*c].parent == l).collect();
    let [(from, exit)] = shape.exits[..] else { no!("several exits of {}", shape.header) };
    if from != shape.latch {
        no!("{} is not left at its end", shape.header);
    }
    let below: Vec<LoopId> = n.loops.loops.ids().filter(|c| *c != l && n.within(*c, l)).collect();
    if levels == 3 && (below.len() != 2 || kids.len() != 1) {
        no!("{} is not around two loops", shape.header);
    }
    for c in &below {
        let Some(k) = n.shape[*c].as_ref().filter(|k| k.innermost || levels == 3) else { no!("{} is not the second level", shape.header) };
        if k.exits.len() != 1 || k.exits[0].0 != k.latch {
            no!("several exits of {}", k.header);
        }
    }
    for &b in &blocks {
        if !matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. }) {
            no!("control flow in {b}");
        }
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            let fine = match op {
                Inst::Load(ty, _, _, m) => !m.has(Mem::VOLATILE | Mem::NONTEMPORAL) && !ty.is_vector() && ty != Type::B1,
                Inst::Store(v, _, _, m) => !m.has(Mem::VOLATILE | Mem::NONTEMPORAL) && !f.ty(v).is_vector() && f.ty(v) != Type::B1,
                Inst::Assume(_) | Inst::Valid(..) | Inst::Nop => true,
                _ => !op.has_effect() && !op.reads_mem() && f.insts[i].count == 1 && !f.ty(f.insts[i].first).is_vector(),
            };
            if !fine {
                no!("{op:?}");
            }
        }
    }
    s.focus(l);
    let Some(trip) = s.exit_trip(l, shape.latch) else { no!("{} is not countable", shape.header) };
    if trip.known.is_some_and(|k| k < 4) {
        no!("{} is short", shape.header);
    }
    let mut steps = vec![];
    for &p in &f.blocks[shape.header].params {
        let poly = s.poly(p);
        let step = poly.split_iter(l).filter(|(r, d)| n.invariant(l, r) && n.invariant(l, d)).map(|x| x.1);
        let Some(step) = step.filter(|_| poly != Poly::atom(FacKind::Val(p)) && !f.ty(p).is_float()) else { no!("{p} is carried from row to row") };
        steps.push(step);
    }
    let (mut children, mut short, mut inner) = (vec![], vec![], vec![]);
    for c in below {
        s.focus(c);
        let trip = s.exit_trip(c, n.shape[c].as_ref().unwrap().latch);
        inner.extend(trip.map(|t| (c, t)));
        let trip = trip.and_then(|t| t.known);
        let size: usize = n.loops.loops[c].blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
        if levels == 2 && trip.is_some_and(|t| t <= SHORT_TRIP && t * size as u64 <= SHORT_SIZE) {
            short.push(c);
        }
        children.push((c, trip.unwrap_or(GUESSED_TRIP)));
    }
    let mut whole = Scev::new(f, n);
    whole.focus_nest(l);
    let mut reuses = false;
    let sums = if levels == 3 {
        let leaf = children.iter().find(|c| n.shape[c.0].as_ref().unwrap().innermost)?.0;
        reuses = !sums(&mut whole, kids[0], &[(leaf, 0)], &[]).is_empty();
        vec![]
    } else {
        sums(&mut whole, l, &children, &short)
    };
    let class = classes(&mut whole, l, &shape, &blocks, &steps, &sums);
    let of = |v: Value| class.get(&v).copied().unwrap_or(Class::Uniform);
    for &b in &blocks {
        if let Term::Br { cond, .. } = f.blocks[b].term
            && b != shape.latch
            && of(cond) != Class::Uniform
        {
            no!("{b} branches differently for each row");
        }
    }
    let (free, apart, conflicts) = separate(&mut whole, alias, l, &blocks, &trip, &inner, &sums)?;
    if levels == 3 {
        let leaves = blocks.iter().filter(|b| ![l, kids[0]].contains(&n.loops.of[**b]));
        reuses &= leaves.flat_map(|b| &f.blocks[*b].insts).any(|i| {
            let Inst::Load(_, p, ..) = f.insts[*i].op else { return false };
            of(p) == Class::Uniform && whole.poly(p).split_iter(kids[0]).is_some_and(|x| x.1.as_const() != Some(0))
        });
    }
    let mut runs = FxHashSet::default();
    let (mut wide, mut halves, mut small) = (FxHashSet::default(), FxHashSet::default(), FxHashMap::default());
    for &b in &blocks {
        for &i in &f.blocks[b].insts {
            let v = f.insts[i].first;
            match f.insts[i].op {
                Inst::Bin(BinOp::Mul, x, y) if f.ty(v) == Type::I64 && [x, y].iter().all(|o| whole.range(*o, false).1 < 1 << 32) => {
                    halves.insert(v);
                }
                Inst::Cast(o @ (CastOp::UiToFp | CastOp::SiToFp), _, x) if f.ty(x) == Type::I64 => {
                    let signed = o == CastOp::SiToFp;
                    let r = whole.range(x, signed);
                    if r.0 >= 0 && r.1 < 1 << 52 {
                        small.insert(v, false);
                    } else if signed && r.0 >= -(1 << 51) && r.1 < 1 << 51 {
                        small.insert(v, true);
                    }
                }
                Inst::Load(ty, p, _, _) if free.contains(&i) && n.loops.of[b] != l && n.loops.loops[n.loops.of[b]].blocks.len() == 1 => {
                    if whole.poly(p).split_iter(n.loops.of[b]).is_some_and(|(_, d)| d.as_const() == Some(ty.bytes() as i64)) {
                        runs.insert(i);
                    }
                }
                _ => {}
            }
        }
    }
    for &(c, _) in &children {
        let k = n.shape[c].as_ref().unwrap();
        for &p in &f.blocks[k.header].params {
            if f.ty(p).is_int()
                && f.ty(p) != Type::B1
                && let Some((rest, step)) = whole.poly(p).split_iter(c)
                && n.invariant(c, &rest)
                && step.as_const().is_some_and(|d| d != 0)
            {
                wide.insert(p);
            }
        }
    }
    Some(Nested { l, shape, exit, blocks, children, short, runs, trip, conflicts, class, steps, wide, halves, small, sums, apart, reuses })
}

fn sums(s: &mut Scev, l: LoopId, children: &[(LoopId, u64)], short: &[LoopId]) -> Vec<Sum> {
    let (f, n) = (s.f, s.n);
    let mut found: Vec<Sum> = vec![];
    for &(c, _) in children.iter().filter(|c| !short.contains(&c.0)) {
        let [b] = n.loops.loops[c].blocks[..] else { continue };
        let insts = &f.blocks[b].insts;
        for (at, &store) in insts.iter().enumerate() {
            let Inst::Store(sum, to, off, _) = f.insts[store].op else { continue };
            let ty = f.ty(sum);
            let same = |i: &&InstId| matches!(f.insts[**i].op, Inst::Load(t, p, o, _) if t == ty && o == off && s.poly(p) == s.poly(to));
            let Some(&load) = insts[..at].iter().find(same) else { continue };
            let apart = s.poly(to).split_iter(c).is_some_and(|(base, step)| n.invariant(l, &base) && step.as_const().is_some_and(|d| (ty.bytes() as u64..1 << 32).contains(&d.unsigned_abs())));
            if !apart {
                continue;
            }
            let mut along = FxHashSet::default();
            along.insert(f.insts[load].first);
            let mut alone = true;
            for &i in insts {
                let op = &f.insts[i].op;
                let mut uses = false;
                f.operands(op, |v| uses |= along.contains(&v));
                if uses && i != store {
                    alone &= !op.has_effect() && !op.reads_mem() && f.insts[i].count == 1;
                    along.extend(f.insts[i].results());
                }
            }
            f.successors(b, |t| alone &= !f.vals[t.args].iter().any(|v| along.contains(v)));
            alone &= !matches!(f.blocks[b].term, Term::Br { cond, .. } if along.contains(&cond));
            if alone && !along.contains(&to) && along.contains(&sum) {
                found.push(Sum { child: c, load, store, along, costs: [None; 2] });
            }
        }
    }
    found
}

fn classes(s: &mut Scev, l: LoopId, shape: &LoopShape, blocks: &[Block], steps: &[Poly], sums: &[Sum]) -> FxHashMap<Value, Class> {
    let (f, n) = (s.f, s.n);
    let mut class: FxHashMap<Value, Class> = FxHashMap::default();
    for (p, d) in f.blocks[shape.header].params.iter().zip(steps) {
        class.insert(*p, d.as_const().map_or(Class::Varying, Class::Affine));
    }
    loop {
        let mut changed = false;
        for &b in blocks {
            if b != shape.header {
                for (k, &p) in f.blocks[b].params.iter().enumerate() {
                    let mut all: Option<Class> = None;
                    for &q in &n.cfg.preds[b] {
                        let a = edge_args(f, q, b)[k];
                        let known = if n.defined_in(l, a) { class.get(&a).copied() } else { Some(Class::Uniform) };
                        if let Some(c) = known {
                            all = Some(all.map_or(c, |x| x.join(c)));
                        }
                    }
                    let c = all.unwrap_or(Class::Uniform);
                    changed |= class.insert(p, c) != Some(c);
                }
            }
            for &i in &f.blocks[b].insts {
                let node = &f.insts[i];
                if node.count == 1 {
                    let summed = sums.iter().any(|s| s.load == i);
                    let c = if summed { Class::Varying } else { derive(s, l, &class, &node.op, node.first) };
                    changed |= class.insert(node.first, c) != Some(c);
                }
            }
        }
        if !changed {
            return class;
        }
    }
}

fn derive(s: &mut Scev, l: LoopId, class: &FxHashMap<Value, Class>, op: &Inst, v: Value) -> Class {
    use Class::*;
    let f = s.f;
    let of = |v: Value| class.get(&v).copied().unwrap_or(Uniform);
    let mut uniform = true;
    f.operands(op, |x| uniform &= of(x) == Uniform);
    if uniform {
        return Uniform;
    }
    let slope = |v: Value| match of(v) {
        Uniform => Some(0),
        Affine(d) => Some(d),
        Varying => None,
    };
    let bits = f.ty(v).scalar_bits();
    let step = match *op {
        _ if f.ty(v).is_float() || f.ty(v) == Type::B1 => None,
        Inst::Bin(BinOp::Add, a, b) => slope(a).zip(slope(b)).map(|(a, b)| a.wrapping_add(b)),
        Inst::Bin(BinOp::Sub, a, b) => slope(a).zip(slope(b)).map(|(a, b)| a.wrapping_sub(b)),
        Inst::Bin(BinOp::Mul, a, b) => match (f.as_iconst(a), f.as_iconst(b)) {
            (_, Some(c)) => slope(a).map(|a| a.wrapping_mul(c)),
            (Some(c), _) => slope(b).map(|b| b.wrapping_mul(c)),
            _ => None,
        },
        Inst::Bin(BinOp::Shl, a, b) => f.as_iconst(b).and_then(|k| slope(a).map(|a| a.wrapping_shl(k as u32 & (bits - 1)))),
        Inst::Addr { base, index, scale, .. } => {
            let by = if index.is_some() { slope(index) } else { Some(0) };
            slope(base).zip(by).map(|(a, b)| a.wrapping_add(b.wrapping_mul(scale as i64)))
        }
        Inst::Cast(CastOp::Trunc | CastOp::PtrToInt | CastOp::IntToPtr, _, a) => slope(a),
        Inst::Cast(CastOp::Zext | CastOp::Sext, Type::I64, _) => {
            let p = s.poly(v);
            let even = p.all_factors(|x| x.value().is_none_or(|v| of(v) == Uniform));
            p.split_iter(l).filter(|_| even).and_then(|x| x.1.as_const())
        }
        _ => None,
    };
    match step.map(|d| wrap(Type::int_of_bytes(bits.max(8) / 8), d)) {
        None => Varying,
        Some(0) => Uniform,
        Some(d) => Affine(d),
    }
}

fn never_met(s: &mut Scev, l: LoopId, trip: &Trip, inner: &[(LoopId, Trip)], addr: &Poly, size: i64) -> bool {
    let n = s.n;
    let Some((across, step)) = addr.split_iter(l) else { return false };
    let Some(d) = step.as_const().filter(|d| *d >= size && *d < 1 << 32) else { return false };
    let mut varying = inner.iter().filter(|(c, _)| !n.invariant(*c, &across));
    let (Some((c, count)), None) = (varying.next(), varying.next()) else { return false };
    let Some((base, stride)) = across.split_iter(*c) else { return false };
    if ![&base, &stride].iter().all(|p| n.invariant(l, p)) || trip.den != 1 || count.den != 1 {
        return false;
    }
    let most = |s: &mut Scev, p: &Poly| s.poly_range(p, false).1;
    let (rows, far, times) = (most(s, &trip.num), most(s, &stride), most(s, &count.num));
    let covers = stride.sub(&trip.num.scale(d)).and_then(|x| x.as_const()).is_some_and(|x| x >= 0);
    covers && rows * (d as i128) < 1 << 62 && far < 1 << 62 && times < 1 << 62 && far * times <= 1 << 64
}

fn rows_apart(s: &mut Scev, l: LoopId, inner: &[(LoopId, Trip)], addr: &Poly, size: i64) -> bool {
    let n = s.n;
    let Some((across, row)) = addr.split_iter(l) else { return false };
    let mut varying = inner.iter().filter(|(c, _)| across.split_iter(*c).is_none_or(|x| x.1.as_const() != Some(0)));
    let (Some((c, count)), None) = (varying.next(), varying.next()) else { return false };
    let Some((base, step)) = across.split_iter(*c) else { return false };
    let Some(d) = step.as_const().filter(|d| *d >= size && *d < 1 << 32) else { return false };
    if ![&base, &row].iter().all(|p| n.invariant(l, p)) || count.den != 1 {
        return false;
    }
    let far = s.poly_range(&row, false).1;
    let covers = row.sub(&count.num.scale(d)).and_then(|x| x.as_const()).is_some_and(|x| x >= 0);
    covers && far < 1 << 55
}

fn reach(s: &Scev, l: LoopId, b: Block, trip: &Trip, inner: &[(LoopId, Trip)], addr: &Poly, size: i64) -> Option<Reach> {
    let n = s.n;
    let mut base = *addr;
    let mut steps = vec![];
    let own = n.loops.of[b];
    for (c, t) in inner.iter().filter(|x| x.0 == own).chain([&(l, *trip)]) {
        let (rest, step) = base.split_iter(*c)?;
        if step.as_const() == Some(0) {
            continue;
        }
        let fixed = |p: &Poly| n.invariant(l, p);
        if !fixed(&step) || !fixed(&t.num) || t.clamp.as_ref().is_some_and(|(_, x, y)| !fixed(x) || !fixed(y)) || step.as_const().is_some_and(|d| d.abs() >= LONGEST_STEP) {
            return None;
        }
        steps.push((step, *c, *t));
        base = rest;
    }
    n.invariant(l, &base).then_some(Reach { base, lo: 0, hi: size, steps })
}

fn kept_apart(conflicts: &mut Vec<(Reach, Reach)>, a: Reach, b: Reach) -> bool {
    let near = |x: &Reach, y: &Reach| {
        let same = x.steps.len() == y.steps.len() && x.steps.iter().zip(&y.steps).all(|(p, q)| p.0 == q.0 && p.1 == q.1);
        y.base.sub(&x.base).and_then(|d| d.as_const()).filter(|d| same && d.unsigned_abs() < NEAR as u64)
    };
    if a.base.sub(&b.base).and_then(|d| d.as_const()).is_some_and(|d| d.unsigned_abs() < NEAR as u64) {
        return false;
    }
    for (x, y) in conflicts.iter_mut() {
        for (p, q) in [(&a, &b), (&b, &a)] {
            if let (Some(d), Some(e)) = (near(x, p), near(y, q)) {
                (x.lo, x.hi) = (x.lo.min(d + p.lo), x.hi.max(d + p.hi));
                (y.lo, y.hi) = (y.lo.min(e + q.lo), y.hi.max(e + q.hi));
                return true;
            }
        }
    }
    conflicts.push((a, b));
    conflicts.len() <= MOST_CONFLICTS
}

fn emit_ends(e: &mut Emit, r: &Reach, ok: &mut Value) -> (Value, Value) {
    let base = emit_int(e, &r.base);
    let (mut lo, mut hi) = (base, base);
    for (step, _, trip) in &r.steps {
        let turns = emit_trip(e, trip);
        let most = e.iconst(Type::I64, MOST_TURNS);
        let few = e.cmp(Cc::Ult, turns, most);
        *ok = e.and(*ok, few);
        let last = e.bini(BinOp::Add, turns, -1);
        let by = emit_int(e, step);
        if step.as_const().is_none() {
            let shifted = e.bini(BinOp::Add, by, LONGEST_STEP);
            let most = e.iconst(Type::I64, 2 * LONGEST_STEP);
            let short = e.cmp(Cc::Ult, shifted, most);
            *ok = e.and(*ok, short);
        }
        let far = e.bin(BinOp::Mul, last, by);
        match step.as_const() {
            Some(d) if d > 0 => hi = e.bin(BinOp::Add, hi, far),
            Some(_) => lo = e.bin(BinOp::Add, lo, far),
            None => {
                let none = e.iconst(Type::I64, 0);
                let (down, up) = (e.bin(BinOp::SMin, far, none), e.bin(BinOp::SMax, far, none));
                (lo, hi) = (e.bin(BinOp::Add, lo, down), e.bin(BinOp::Add, hi, up));
            }
        }
    }
    (e.bini(BinOp::Add, lo, r.lo), e.bini(BinOp::Add, hi, r.hi))
}

fn separate(s: &mut Scev, alias: &Alias, l: LoopId, blocks: &[Block], trip: &Trip, inner: &[(LoopId, Trip)], sums: &[Sum]) -> Option<(FxHashSet<InstId>, FxHashSet<InstId>, Vec<(Reach, Reach)>)> {
    let (f, n) = (s.f, s.n);
    let mut all: Vec<(Loc, i64, bool, bool, InstId, Block)> = vec![];
    let mut conflicts = vec![];
    for &b in blocks {
        for &i in &f.blocks[b].insts {
            let Effect::Access([Some(a), None]) = effect_of(f, &f.insts[i].op) else { continue };
            let loc = alias.loc(s, &a);
            let size = a.size.unwrap() as i64;
            let private = loc.addr.split_iter(l).is_some_and(|(r, d)| n.invariant(l, &r) && d.as_const().is_some_and(|d| d.unsigned_abs() >= size as u64 && d.unsigned_abs() < 1 << 40)) || never_met(s, l, trip, inner, &loc.addr, size) || rows_apart(s, l, inner, &loc.addr, size);
            all.push((loc, size, a.write, private, i, b));
        }
    }
    let mut free: FxHashSet<InstId> = all.iter().filter(|a| !a.2).map(|a| a.4).collect();
    for (k, a) in all.iter().enumerate() {
        for b in &all[k..] {
            if !a.2 && !b.2 || a.0.frozen || b.0.frozen {
                continue;
            }
            let own = std::ptr::eq(a, b);
            if !own && alias.never_overlap(f, &a.0, &b.0) {
                continue;
            }
            let summed = sums.iter().any(|s| b.4 == s.store && (own || a.4 == s.load) || a.4 == s.store && b.4 == s.load);
            if !summed && !(a.3 && b.3 && a.0.addr == b.0.addr && a.1 == b.1) {
                let ends = |x: &(Loc, i64, bool, bool, InstId, Block)| reach(s, l, x.5, trip, inner, &x.0.addr, x.1);
                if let (Some(x), Some(y)) = (ends(a), ends(b))
                    && kept_apart(&mut conflicts, x, y)
                {
                    continue;
                }
                no!("rows may share memory at {:?} and {:?}", a.0.addr, b.0.addr);
            }
            free.remove(&a.4);
            free.remove(&b.4);
        }
    }
    let written: Vec<&(Loc, i64, bool, bool, InstId, Block)> = all.iter().filter(|a| a.2 && a.3).collect();
    let apart = all.iter().filter(|a| written.iter().any(|w| w.0.addr == a.0.addr && w.1 == a.1)).map(|a| a.4).collect();
    Some((free, apart, conflicts))
}

fn link(f: &mut Function, x: &Nested, vf: u32, b: &Built) {
    let sh = &x.shape;
    let span = f.blocks[sh.latch].term_span;
    let h = sh.header;
    let entry = edge_args(f, sh.pre, h).to_vec();
    let tys: Vec<Type> = f.blocks[h].params.iter().map(|p| f.ty(*p)).collect();
    let rest = f.add_block();
    let params: Vec<Value> = tys.iter().map(|t| f.add_param(rest, *t)).collect();
    let mut e = Emit::new(f, span);
    let into = e.target(h, &params);
    let trip = emit_trip(&mut e, &x.trip);
    let whole = e.bini(BinOp::And, trip, -(vf as i64));
    let few = e.iconst(Type::I64, vf as i64);
    let mut ok = e.cmp(Cc::Uge, trip, few);
    for (a, b) in &x.conflicts {
        let (alo, ahi) = emit_ends(&mut e, a, &mut ok);
        let (blo, bhi) = emit_ends(&mut e, b, &mut ok);
        let (before, after) = (e.cmp(Cc::Sle, ahi, blo), e.cmp(Cc::Sle, bhi, alo));
        let apart = e.bin(BinOp::Or, before, after);
        ok = e.and(ok, apart);
    }
    let (go, skip) = (e.target(b.pre, &[]), e.target(rest, &entry));
    e.append_to(sh.pre);
    f.blocks[rest].term = Term::Jump(into);
    f.blocks[sh.pre].term = match f.as_iconst(ok) {
        Some(1) => Term::Jump(go),
        Some(_) => Term::Jump(skip),
        None => Term::Br { cond: ok, then: go, els: skip, hint: Hint::None },
    };
    let mut e = Emit::new(f, span);
    let more = e.ins(Inst::Cmp(Cc::Ne, b.count, whole));
    let (again, out) = (e.target(b.blocks[&h], &b.back), e.target(b.middle, &b.out));
    let latch = b.blocks[&sh.latch];
    e.append_to(latch);
    f.blocks[latch].term = Term::Br { cond: more, then: again, els: out, hint: Hint::None };
    let arrived = f.blocks[b.middle].params.clone();
    let (resumed, left) = arrived.split_at(tys.len());
    let mut e = Emit::new(f, span);
    let all = e.cmp(Cc::Eq, whole, trip);
    let (done, more) = (e.target(x.exit, left), e.target(rest, resumed));
    e.append_to(b.middle);
    f.blocks[b.middle].term = Term::Br { cond: all, then: done, els: more, hint: Hint::None };
    for b in [rest, latch, b.middle] {
        f.blocks[b].term_span = span;
    }
}
