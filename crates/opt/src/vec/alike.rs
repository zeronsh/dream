use super::cost;
use super::{Narrower, widen};
use crate::loops::alias::*;
use crate::loops::edit::*;
use crate::loops::known::Known;
use crate::loops::licm::{speculative, unclaimed};
use crate::loops::scev::*;
use crate::loops::poly::Poly;
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::Cpu;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const MAX_SIZE: usize = 128;
const MAX_NODES: usize = 64;
const MOST_MEMBERS: i64 = 16;
const MOST_VECTORS: u32 = 4;
const FARTHEST: i64 = 1 << 20;
const STILL_BEING_WRITTEN: u64 = 1024;
const LINE: i64 = 64;
const FARTHEST_READ: i64 = 512;
const DEPTH_OF_LIKENESS: u32 = 3;
const IDENTICAL: u32 = 64;
const WORTH: f64 = 0.7;
const BETTER_THAN_MEMBERS: f64 = 0.95;
const LARGER_IS_BETTER_BY: f64 = 0.95;

macro_rules! no {
    ($($t:tt)*) => {{
        if super::tells() { eprintln!("not taken alike: {}", format!($($t)*)); }
        return None;
    }};
}

type Each<T> = Vec<Option<T>>;

struct Access {
    inst: InstId,
    base: Poly,
    stride: i64,
    size: i64,
    mem: Mem,
    loc: Loc,
    stored: Option<Value>,
}

struct Array {
    base: Poly,
    stride: i64,
    first: i64,
    last: i64,
    mem: Mem,
}

enum Node {
    Same(Value),
    Fixed(Each<Value>),
    Loaded { array: usize, from: Each<i64> },
    Done { op: Inst, args: Vec<usize> },
    Either { one: usize, other: usize, second: Vec<bool> },
}

struct Group {
    base: Poly,
    stride: i64,
    root: usize,
    stored: Vec<bool>,
    mem: Mem,
    owned: bool,
    within: Option<usize>,
}

pub(super) struct Turns {
    shape: LoopShape,
    exit: Block,
    trip: Trip,
    steps: Vec<i64>,
    resumed: Option<(usize, Cc, Value)>,
    lane: Type,
    members: u32,
    arrays: Vec<Array>,
    nodes: Vec<Node>,
    types: Vec<Type>,
    groups: Vec<Group>,
}

struct Survey<'a, 'b> {
    s: &'b mut Scev<'a>,
    l: LoopId,
    accesses: Vec<Access>,
    arrays: Vec<Array>,
    nodes: Vec<Node>,
    types: Vec<Type>,
    seen: FxHashMap<Each<Value>, usize>,
    bytes: u32,
}

pub(super) fn survey(s: &mut Scev, alias: &Alias, l: LoopId) -> Option<Turns> {
    let (f, n) = (s.f, s.n);
    let shape = n.shape[l].clone()?;
    let h = shape.header;
    if shape.latch != h || n.cold.contains(h.0 as usize) || f.blocks[h].insts.len() > MAX_SIZE && n.claims(f).size(f, &[h]) > MAX_SIZE {
        return None;
    }
    let stores = f.blocks[h].insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Store(..))).count();
    let [(_, exit)] = shape.exits[..] else { return None };
    if stores < 2 {
        return None;
    }
    let mut accesses = vec![];
    for &i in &f.blocks[h].insts {
        let op = f.insts[i].op;
        let (mem, stored) = match op {
            Inst::Load(_, _, _, m) => (m, None),
            Inst::Store(v, _, _, m) => (m, Some(v)),
            Inst::Assume(_) | Inst::Valid(..) | Inst::Nop => continue,
            _ if !op.has_effect() && !op.reads_mem() && !op.may_trap() => continue,
            _ => no!("{op:?}"),
        };
        let ty = stored.map_or_else(|| f.ty(f.insts[i].first), |v| f.ty(v));
        if mem.has(Mem::VOLATILE | Mem::NONTEMPORAL) || ty.is_vector() {
            no!("{op:?}");
        }
        let Effect::Access([Some(a), None]) = effect_of(f, &op) else { no!("{op:?}") };
        let loc = alias.loc(s, &a);
        let Some((base, step)) = loc.addr.split_iter(l) else { no!("the address of {i}") };
        let Some(stride) = step.as_const().filter(|d| n.invariant(l, &base) && d.unsigned_abs() < FARTHEST as u64) else { no!("the steps of {i}") };
        accesses.push(Access { inst: i, base, stride, size: ty.bytes() as i64, mem, loc, stored });
    }
    let first = accesses.iter().find(|a| a.stored.is_some())?;
    let (stride, bytes) = (first.stride, first.size);
    let ty = f.ty(first.stored?);
    if stride < 2 * bytes || stride % bytes != 0 || stride / bytes > MOST_MEMBERS || ty == Type::B1 || ty.is_ptr() {
        return None;
    }
    s.focus(l);
    let Some(trip) = s.exit_trip(l, h) else { no!("{h} is not countable") };
    if trip.known.is_some_and(|k| k.saturating_mul(stride as u64) < STILL_BEING_WRITTEN) {
        no!("{h} may read what was written a moment ago in smaller parts");
    }
    let mut steps = vec![];
    for &p in &f.blocks[h].params {
        let poly = s.poly(p);
        let step = poly.split_iter(l).filter(|(r, _)| n.invariant(l, r)).and_then(|x| x.1.as_const());
        let Some(d) = step.filter(|_| f.ty(p).is_ptr() || f.ty(p).is_int()) else { no!("{p} is carried from turn to turn") };
        steps.push(d);
    }
    if edge_args(f, h, exit).iter().any(|v| n.defined_in(l, *v)) {
        no!("a result of {h}");
    }
    let depth = n.loops.loops[l].depth;
    let bits = f.pointer().scalar_bits();
    let mut heads: Vec<(usize, Vec<(i64, usize)>)> = vec![];
    for (k, a) in accesses.iter().enumerate().filter(|(_, a)| a.stored.is_some()) {
        if a.stride != stride || a.size != bytes {
            no!("stores of different steps or sizes");
        }
        let near = heads.iter_mut().find_map(|(head, list)| {
            let d = a.base.distance_from(&accesses[*head].base, bits)?;
            let low = list.iter().map(|x| x.0).min().unwrap().min(d);
            let high = list.iter().map(|x| x.0).max().unwrap().max(d);
            (d % bytes == 0 && high - low < stride).then_some((list, d))
        });
        match near {
            Some((list, d)) if !list.iter().any(|x| x.0 == d) => list.push((d, k)),
            Some(_) => no!("two stores to one place"),
            None => heads.push((k, vec![(0, k)])),
        }
    }
    let members = (stride / bytes) as usize;
    let resumed = s.resumption(l);
    let mut x = Survey { s, l, accesses, arrays: vec![], nodes: vec![], types: vec![], seen: FxHashMap::default(), bytes: bytes as u32 };
    let mut groups = vec![];
    for (head, list) in heads {
        let low = list.iter().map(|x| x.0).min().unwrap();
        let mut values: Each<Value> = vec![None; members];
        let mut mem: Option<Mem> = None;
        let mut unseen = true;
        for (d, k) in list {
            let a = &x.accesses[k];
            values[((d - low) / bytes) as usize] = a.stored;
            mem = Some(mem.map_or(a.mem, |m| together(m, a.mem)));
            unseen &= alias.unseen(f, &a.loc, a.mem, depth);
        }
        if values.iter().flatten().count() < 2 {
            no!("a single member is written");
        }
        let base = x.accesses[head].base.plus(low);
        let stored: Vec<bool> = values.iter().map(|v| v.is_some()).collect();
        let read = |d: i64| x.accesses.iter().any(|a| a.stored.is_none() && a.stride == stride && a.size == bytes && !a.mem.has(Mem::AHEAD) && a.base.sub(&base).and_then(|b| b.as_const()) == Some(d));
        let owned = unseen || stored.iter().enumerate().all(|(k, s)| *s || read(k as i64 * bytes));
        let root = x.node(values, 0)?;
        let within = x.arrays.iter().position(|a| a.stride == stride && base.distance_from(&a.base, bits).is_some_and(|d| d.unsigned_abs() < FARTHEST as u64 && d % bytes == 0));
        groups.push(Group { base, stride, root, stored, mem: mem?, owned, within });
    }
    let Survey { accesses, arrays, nodes, types, .. } = x;
    let whole = groups.iter().all(|g| g.stored.iter().all(|s| *s));
    if !whole && groups.len() > 1 {
        no!("members are left out of one of several groups");
    }
    keep_their_order(f, alias, &accesses)?;
    Some(Turns { shape, exit, trip, steps, resumed, lane: ty, members: members as u32, arrays, nodes, types, groups })
}

fn together(a: Mem, b: Mem) -> Mem {
    if { a.alias } == { b.alias } && { a.flags } == { b.flags } { Mem { align_log2: a.align_log2.min(b.align_log2), ..a } } else { unclaimed(a).with(b.flags & Mem::ONCE) }
}

fn keep_their_order(f: &Function, alias: &Alias, all: &[Access]) -> Option<()> {
    let most = 64 * MOST_VECTORS as i64;
    for (k, a) in all.iter().enumerate() {
        for b in &all[k + 1..] {
            if a.stored.is_none() && b.stored.is_none() || a.loc.frozen || b.loc.frozen || alias.never_overlap(f, &a.loc, &b.loc) {
                continue;
            }
            let Some(d) = b.base.distance_from(&a.base, f.pointer().scalar_bits()).filter(|_| a.stride == b.stride) else { no!("{} and {} may meet", a.inst, b.inst) };
            let hits = |turns: i64| {
                let x = d.wrapping_add(b.stride.wrapping_mul(turns));
                x > -b.size && x < a.size
            };
            let met = match (a.stored, b.stored) {
                (None, _) => (1 - most..0).any(hits),
                (Some(_), None) => (0..most).any(hits),
                _ => (1 - most..most).any(hits),
            };
            if met {
                no!("{} and {} meet", a.inst, b.inst);
            }
        }
    }
    Some(())
}

impl Survey<'_, '_> {
    fn inside(&self, v: Value) -> bool {
        self.s.n.defined_in(self.l, v)
    }
    fn access(&self, v: Value) -> Option<&Access> {
        let Def::Inst(i, 0) = self.s.f.values[v].def else { return None };
        self.accesses.iter().find(|a| a.inst == i)
    }
    fn like(&self, a: Value, b: Value, depth: u32) -> u32 {
        let f = self.s.f;
        if a == b {
            return IDENTICAL;
        }
        match (self.inside(a), self.inside(b)) {
            (false, false) => return 2,
            (true, true) => {}
            _ => return 0,
        }
        if let (Some(x), Some(y)) = (self.access(a), self.access(b)) {
            return if x.stride == y.stride && y.base.distance_from(&x.base, f.pointer().scalar_bits()).is_some() { 3 } else { 0 };
        }
        let (Some(x), Some(y)) = (f.def_inst(a), f.def_inst(b)) else { return 0 };
        match (x, y) {
            (Inst::Bin(o, a, b), Inst::Bin(p, c, d)) if o == p || mixed(o, p) => {
                if depth == 0 {
                    return 1;
                }
                let straight = self.like(a, c, depth - 1) + self.like(b, d, depth - 1);
                let crossed = if p.commutative() { self.like(a, d, depth - 1) + self.like(b, c, depth - 1) } else { 0 };
                1 + straight.max(crossed)
            }
            (Inst::Un(o, _), Inst::Un(p, _)) if o == p => 2,
            (Inst::Cast(o, ..), Inst::Cast(p, ..)) if o == p => 2,
            (Inst::Fma(..), Inst::Fma(..)) => 2,
            _ => 0,
        }
    }
    fn add(&mut self, node: Node, ty: Type) -> Option<usize> {
        if self.nodes.len() >= MAX_NODES {
            no!("too many operations");
        }
        self.nodes.push(node);
        self.types.push(ty);
        Some(self.nodes.len() - 1)
    }
    fn node(&mut self, all: Each<Value>, depth: u32) -> Option<usize> {
        if let Some(&k) = self.seen.get(&all) {
            return Some(k);
        }
        let f = self.s.f;
        let some: Vec<Value> = all.iter().flatten().copied().collect();
        let ty = f.ty(some[0]);
        if depth > MAX_NODES as u32 || some.iter().any(|v| f.ty(*v) != ty) || ty.is_vector() || ty.is_ptr() || ty == Type::B1 || ty.bytes() != self.bytes {
            no!("{all:?} are not alike");
        }
        let k = if some.iter().all(|v| !self.inside(*v)) {
            let node = if some.iter().all(|v| *v == some[0]) { Node::Same(some[0]) } else { Node::Fixed(all.clone()) };
            self.add(node, ty)?
        } else if some.iter().all(|v| self.access(*v).is_some()) {
            let (array, from) = self.loaded(&all)?;
            self.add(Node::Loaded { array, from }, ty)?
        } else {
            self.computed(&all, &some, ty, depth)?
        };
        self.seen.insert(all, k);
        Some(k)
    }
    fn loaded(&mut self, all: &[Option<Value>]) -> Option<(usize, Each<i64>)> {
        let bytes = self.bytes as i64;
        let first = self.access(all.iter().flatten().copied().next()?)?;
        let (stride, base) = (first.stride, first.base);
        if stride < bytes || stride % bytes != 0 || stride > FARTHEST_READ {
            no!("{} is not read forwards", first.inst);
        }
        let bits = self.s.f.pointer().scalar_bits();
        let near = |a: &Array| a.stride == stride && base.distance_from(&a.base, bits).is_some_and(|d| d.unsigned_abs() < stride as u64 && d % bytes == 0);
        let k = self.arrays.iter().position(near).unwrap_or(self.arrays.len());
        if k == self.arrays.len() {
            self.arrays.push(Array { base, stride, first: 0, last: 0, mem: first.mem });
        }
        let mut from = vec![];
        for v in all {
            let Some(v) = v else {
                from.push(None);
                continue;
            };
            let a = self.access(*v)?;
            let d = a.base.distance_from(&self.arrays[k].base, bits).filter(|d| a.stride == stride && d.unsigned_abs() < stride as u64 && d % bytes == 0);
            let Some(d) = d else { no!("{v} is read from another place") };
            from.push(Some(d / bytes));
            let mem = a.mem;
            let array = &mut self.arrays[k];
            array.first = array.first.min(d / bytes);
            array.last = array.last.max(d / bytes);
            array.mem = together(array.mem, mem);
        }
        Some((k, from))
    }
    fn computed(&mut self, all: &[Option<Value>], some: &[Value], ty: Type, depth: u32) -> Option<usize> {
        let f = self.s.f;
        if some.iter().any(|v| !self.inside(*v)) {
            no!("{some:?} are computed in different ways");
        }
        let ops: Vec<Inst> = some.iter().map(|v| f.def_inst(*v)).collect::<Option<_>>()?;
        if !cost::supported(f, &ops[0]) {
            no!("{:?} has no vector form", ops[0]);
        }
        let spread = |s: &mut Self, args: Vec<Value>| {
            let mut args = args.into_iter();
            s.node(all.iter().map(|v| v.and_then(|_| args.next())).collect(), depth + 1)
        };
        match ops[0] {
            Inst::Bin(o, x, y) if !(o.is_div() && ty.is_int()) => {
                let (mut left, mut right, mut second) = (vec![], vec![], vec![]);
                for op in &ops {
                    let Inst::Bin(p, a, b) = *op else { no!("{o:?} beside {op:?}") };
                    if p != o && !mixed(o, p) {
                        no!("{o:?} beside {p:?}");
                    }
                    let like = |a: Value, b: Value| self.like(x, a, DEPTH_OF_LIKENESS) + self.like(y, b, DEPTH_OF_LIKENESS);
                    let (a, b) = if p.commutative() && like(b, a) > like(a, b) { (b, a) } else { (a, b) };
                    left.push(a);
                    right.push(b);
                    second.push(p != o);
                }
                let args = vec![spread(self, left)?, spread(self, right)?];
                let one = self.add(Node::Done { op: ops[0], args: args.clone() }, ty)?;
                let Some(k) = second.iter().position(|s| *s) else { return Some(one) };
                let other = self.add(Node::Done { op: ops[k], args }, ty)?;
                let mut second = second.into_iter();
                let second = all.iter().map(|v| v.is_some() && second.next().unwrap()).collect();
                self.add(Node::Either { one, other, second }, ty)
            }
            Inst::Un(o, _) => {
                let args = ops.iter().map(|p| if let Inst::Un(q, a) = *p { (q == o).then_some(a) } else { None }).collect::<Option<_>>()?;
                let args = vec![spread(self, args)?];
                self.add(Node::Done { op: ops[0], args }, ty)
            }
            Inst::Fma(..) => {
                let each = |k: usize| ops.iter().map(|p| if let Inst::Fma(a, b, c) = *p { Some([a, b, c][k]) } else { None }).collect::<Option<Vec<Value>>>();
                let args = (0..3).map(|k| spread(self, each(k)?)).collect::<Option<_>>()?;
                self.add(Node::Done { op: ops[0], args }, ty)
            }
            Inst::Cast(o, to, x) if f.ty(x).bytes() == self.bytes && f.ty(x) != Type::B1 => {
                let same = |p: &Inst| if let Inst::Cast(q, t, a) = *p { (q == o && t == to && f.ty(a) == f.ty(x)).then_some(a) } else { None };
                let args = vec![spread(self, ops.iter().map(same).collect::<Option<_>>()?)?];
                self.add(Node::Done { op: ops[0], args }, ty)
            }
            op => no!("{op:?} has no form for members"),
        }
    }
}

fn mixed(a: BinOp, b: BinOp) -> bool {
    matches!((a, b), (BinOp::FAdd, BinOp::FSub) | (BinOp::FSub, BinOp::FAdd) | (BinOp::Add, BinOp::Sub) | (BinOp::Sub, BinOp::Add))
}

fn fewest(t: &Turns, turns: u32) -> u64 {
    STILL_BEING_WRITTEN.div_ceil(t.groups[0].stride as u64).max(turns as u64)
}

struct Made {
    pre: Block,
    body: Block,
    middle: Block,
}

struct Maker<'a> {
    e: Emit<'a>,
    t: &'a Turns,
    before: Vec<InstId>,
    lanes: u32,
    turns: u32,
    at: Vec<Value>,
    strides: Vec<i64>,
    bases: Vec<(Poly, Value)>,
    done: FxHashMap<(usize, u32), Value>,
    read: FxHashMap<(usize, i64), Value>,
    fixed: FxHashMap<Vec<Option<Value>>, Value>,
}

impl Maker<'_> {
    fn ahead<T>(&mut self, g: impl FnOnce(&mut Emit) -> T) -> T {
        let own = std::mem::replace(&mut self.e.out, std::mem::take(&mut self.before));
        let r = g(&mut self.e);
        self.before = std::mem::replace(&mut self.e.out, own);
        r
    }
    fn place(&mut self, base: Poly, stride: i64, off: i64) -> Option<(Value, i32)> {
        let near = self.bases.iter().find_map(|(p, v)| Some((*v, base.sub(p)?.as_const()?)));
        let (from, d) = match near {
            Some(x) => x,
            None => {
                let v = self.ahead(|e| emit_ptr(e, &base));
                self.bases.push((base, v));
                (v, 0)
            }
        };
        let disp = i32::try_from(d + off).ok()?;
        let index = self.at[self.strides.iter().position(|s| *s == stride)?];
        Some((self.e.ins(Inst::Addr { base: from, index, scale: 1, disp }), 0))
    }
    fn lane(&self, k: u32, j: u32) -> (i64, usize) {
        let at = k * self.lanes + j;
        ((at / self.t.members) as i64, (at % self.t.members) as usize)
    }
    fn whole(&mut self, array: usize, first: i64) -> Option<Value> {
        if let Some(&x) = self.read.get(&(array, first)) {
            return Some(x);
        }
        let a = &self.t.arrays[array];
        let (p, o) = self.place(a.base, a.stride, first * self.t.lane.bytes() as i64)?;
        let x = self.e.ins(Inst::Load(self.t.lane.vec(self.lanes), p, o, speculative(a.mem)));
        self.read.insert((array, first), x);
        Some(x)
    }
    fn loaded(&mut self, array: usize, from: &[Option<i64>], k: u32) -> Option<Value> {
        let a = &self.t.arrays[array];
        let width = self.t.lane.bytes() as i64;
        let lanes = self.lanes as i64;
        let per = a.stride / width;
        let want: Each<i64> = (0..self.lanes)
            .map(|j| {
                let (t, m) = self.lane(k, j);
                from[m].map(|o| t * per + o)
            })
            .collect();
        let (low, high) = (*want.iter().flatten().min()?, *want.iter().flatten().max()?);
        let (first, last) = (a.first, (self.turns as i64 - 1) * per + a.last + 1 - lanes);
        if low == high {
            let (p, o) = self.place(a.base, a.stride, low * width)?;
            let x = self.e.ins(Inst::Load(self.t.lane, p, o, speculative(a.mem)));
            return Some(self.e.ins(Inst::Splat(self.t.lane.vec(self.lanes), x)));
        }
        if last < first {
            return None;
        }
        let covers = |s: i64| s >= first && s <= last && s <= low && s + lanes > high;
        let own = want.iter().enumerate().find_map(|(j, w)| w.map(|w| w - j as i64)).unwrap();
        let straight = |s: i64| want.iter().enumerate().all(|(j, w)| w.is_none_or(|w| w == s + j as i64));
        if straight(own) && covers(own) {
            return self.whole(array, own);
        }
        let even = first + (low - first) / lanes * lanes;
        let crosses_lines = lanes * width == LINE && !covers(even) && even + 2 * lanes > high && even + lanes <= last && even >= first;
        if let Some(s) = [even, low, last].into_iter().find(|s| covers(*s) && !crosses_lines) {
            let x = self.whole(array, s)?;
            let mask = want.iter().enumerate().map(|(j, w)| w.map_or(j as i64, |w| w - s) as u8).collect();
            return Some(self.e.shuffle(x, x, mask));
        }
        let s = if crosses_lines { even } else { low.min(last) };
        let next = (s + lanes).min(last);
        if s < first || high - next >= lanes {
            return None;
        }
        let (x, y) = (self.whole(array, s)?, self.whole(array, next)?);
        let mask = want.iter().enumerate().map(|(j, w)| w.map_or(j as i64, |w| if w - s < lanes { w - s } else { w - next + lanes }) as u8).collect();
        Some(self.e.shuffle(x, y, mask))
    }
    fn fixed(&mut self, all: &[Option<Value>], ty: Type, k: u32) -> Value {
        let some = all.iter().flatten().copied().next().unwrap();
        let each: Vec<Option<Value>> = (0..self.lanes).map(|j| all[self.lane(k, j).1]).collect();
        if let Some(&x) = self.fixed.get(&each) {
            return x;
        }
        let bits = |f: &Function, v: Value| match f.def_inst(v) {
            Some(Inst::Iconst(_, c)) => Some(c),
            Some(Inst::Fconst(_, c)) => Some(c as i64),
            _ => None,
        };
        let known: Option<Vec<i64>> = each.iter().map(|v| bits(self.e.f, v.unwrap_or(some))).collect();
        let (lanes, members) = (self.lanes, self.t.members);
        let width = ty.bytes() as usize;
        let x = if let Some(c) = known {
            let bytes = c.iter().flat_map(|c| c.to_le_bytes()[..width].to_vec()).collect();
            self.ahead(|e| e.vconst(ty.vec(lanes), bytes))
        } else if members <= lanes {
            let spread = members.next_power_of_two().max(16 / width as u32).min(lanes);
            let first: Vec<Option<Value>> = (0..spread).map(|j| all[(j % members) as usize]).collect();
            let mask: Vec<u8> = (0..lanes).map(|j| self.lane(k, j).1 as u8).collect();
            let base = match self.fixed.get(&first) {
                Some(&x) => x,
                None => {
                    let list: Vec<Value> = first.iter().map(|v| v.unwrap_or(some)).collect();
                    let x = self.ahead(|e| {
                        let mut x = widen::collect(e, &list);
                        let mut now = spread;
                        while now < lanes {
                            x = e.shuffle(x, x, (0..2 * now as u8).collect());
                            now *= 2;
                        }
                        x
                    });
                    self.fixed.insert(first, x);
                    x
                }
            };
            self.ahead(|e| e.shuffle(base, base, mask))
        } else {
            let list: Vec<Value> = each.iter().map(|v| v.unwrap_or(some)).collect();
            self.ahead(|e| widen::collect(e, &list))
        };
        self.fixed.insert(each, x);
        x
    }
    fn value(&mut self, node: usize, k: u32) -> Option<Value> {
        if let Some(&x) = self.done.get(&(node, k)) {
            return Some(x);
        }
        let t = self.t;
        let ty = t.types[node];
        let wide = ty.vec(self.lanes);
        let x = match &t.nodes[node] {
            Node::Same(v) => {
                let v = *v;
                match self.done.get(&(node, u32::MAX)) {
                    Some(&x) => x,
                    None => {
                        let x = self.ahead(|e| e.ins(Inst::Splat(wide, v)));
                        self.done.insert((node, u32::MAX), x);
                        x
                    }
                }
            }
            Node::Fixed(all) => self.fixed(all, ty, k),
            Node::Loaded { array, from } => {
                let x = self.loaded(*array, from, k)?;
                if self.e.f.ty(x) == wide { x } else { self.e.ins(Inst::Cast(CastOp::Bitcast, wide, x)) }
            }
            Node::Done { op, args } => {
                let a: Vec<Value> = args.iter().map(|a| self.value(*a, k)).collect::<Option<_>>()?;
                self.e.ins(match *op {
                    Inst::Bin(o, ..) => Inst::Bin(o, a[0], a[1]),
                    Inst::Un(o, _) => Inst::Un(o, a[0]),
                    Inst::Fma(..) => Inst::Fma(a[0], a[1], a[2]),
                    Inst::Cast(o, ..) => Inst::Cast(o, wide, a[0]),
                    _ => unreachable!(),
                })
            }
            Node::Either { one, other, second } => {
                let (a, b) = (self.value(*one, k)?, self.value(*other, k)?);
                let of = |j: u32| second[self.lane(k, j).1];
                let l = self.lanes;
                match (0..l).filter(|j| of(*j)).count() as u32 {
                    0 => a,
                    c if c == l => b,
                    _ => {
                        let mask = (0..l).map(|j| (j + if of(j) { l } else { 0 }) as u8).collect();
                        self.e.shuffle(a, b, mask)
                    }
                }
            }
        };
        self.done.insert((node, k), x);
        Some(x)
    }
}

fn body(f: &mut Function, t: &Turns, lanes: u32, vectors: u32, masks: bool) -> Option<Made> {
    let h = t.shape.header;
    let span = f.blocks[h].term_span;
    let (pre, body, middle) = (f.add_block(), f.add_block(), f.add_block());
    let turns = vectors * lanes / t.members;
    let width = t.lane.bytes();
    let mut strides: Vec<i64> = t.groups.iter().map(|g| g.stride).collect();
    for a in &t.arrays {
        if !strides.contains(&a.stride) {
            strides.push(a.stride);
        }
    }
    let at: Vec<Value> = strides.iter().map(|_| f.add_param(body, Type::I64)).collect();
    let e = Emit::new(f, span);
    let mut m = Maker { e, t, before: vec![], lanes, turns, at, strides, bases: vec![], done: FxHashMap::default(), read: FxHashMap::default(), fixed: FxHashMap::default() };
    let mut out = vec![];
    for g in &t.groups {
        for k in 0..vectors {
            let kept: Vec<bool> = (0..lanes).map(|j| g.stored[m.lane(k, j).1]).collect();
            if !kept.iter().any(|x| *x) {
                continue;
            }
            let x = m.value(g.root, k)?;
            let off = (k * lanes * width) as i64;
            if kept.iter().all(|x| *x) {
                out.push((g, off, x, None));
            } else if masks {
                let bytes = kept.iter().flat_map(|x| vec![if *x { 0xff } else { 0 }; width as usize]).collect();
                let mask = m.ahead(|e| e.vconst(t.lane.vec(lanes).mask(), bytes));
                out.push((g, off, x, Some(mask)));
            } else {
                let from = g.within.filter(|_| g.owned)?;
                let a = &t.arrays[from];
                let first = (g.base.distance_from(&a.base, m.e.f.pointer().scalar_bits())? + off) / width as i64;
                if first < a.first || first + lanes as i64 > (turns as i64 - 1) * (a.stride / width as i64) + a.last + 1 {
                    return None;
                }
                let old = m.whole(from, first)?;
                let ty = m.e.f.ty(x);
                let old = if m.e.f.ty(old) == ty { old } else { m.e.ins(Inst::Cast(CastOp::Bitcast, ty, old)) };
                let mask = kept.iter().enumerate().map(|(j, x)| (j as u32 + if *x { lanes } else { 0 }) as u8).collect();
                let x = m.e.shuffle(old, x, mask);
                out.push((g, off, x, None));
            }
        }
    }
    let mut stores = vec![];
    for (g, off, x, mask) in out {
        let (p, o) = m.place(g.base, g.stride, off)?;
        let mem = Mem { align_log2: g.mem.align_log2.min(width.trailing_zeros() as u8), ..g.mem };
        let op = match mask {
            Some(k) => Inst::MaskStore(x, k, p, o, Mem { flags: mem.flags & !Mem::HEADER, ..mem }),
            None => Inst::Store(x, p, o, mem),
        };
        stores.push(op);
    }
    for op in stores {
        let i = m.e.f.make_inst(op, &[], span);
        m.e.out.push(i);
    }
    let Maker { mut e, before, at, strides, .. } = m;
    let next: Vec<Value> = at.iter().zip(&strides).map(|(v, s)| e.bini(BinOp::Add, *v, s * turns as i64)).collect();
    let again = e.target(body, &next);
    let leave = e.target(middle, &[]);
    let never = e.iconst(Type::B1, 0);
    e.append_to(body);
    f.blocks[body].term = Term::Br { cond: never, then: again, els: leave, hint: Hint::None };
    f.blocks[pre].insts = before;
    for b in [pre, body, middle] {
        f.blocks[b].term_span = span;
    }
    Some(Made { pre, body, middle })
}

fn link(f: &mut Function, t: &Turns, b: &Made, turns: u32) {
    let sh = &t.shape;
    let h = sh.header;
    let span = f.blocks[h].term_span;
    let entry = edge_args(f, sh.pre, h).to_vec();
    let tys: Vec<Type> = f.blocks[h].params.iter().map(|p| f.ty(*p)).collect();
    let rest = f.add_block();
    f.blocks[rest].term_span = span;
    let params: Vec<Value> = tys.iter().map(|t| f.add_param(rest, *t)).collect();
    let mut e = Emit::new(f, span);
    let into = e.target(h, &params);
    let trip = emit_trip(&mut e, &t.trip);
    let whole = e.bini(BinOp::And, trip, -(turns as i64));
    let few = e.iconst(Type::I64, fewest(t, turns) as i64);
    let ok = e.cmp(Cc::Uge, trip, few);
    let (go, skip) = (e.target(b.pre, &[]), e.target(rest, &entry));
    e.append_to(sh.pre);
    f.blocks[rest].term = Term::Jump(into);
    f.blocks[sh.pre].term = match f.as_iconst(ok) {
        Some(1) => Term::Jump(go),
        Some(_) => Term::Jump(skip),
        None => Term::Br { cond: ok, then: go, els: skip, hint: Hint::None },
    };
    let at = f.blocks[b.body].params.clone();
    let mut e = Emit::new(f, span);
    let stride = t.groups[0].stride;
    let end = e.bini(BinOp::Mul, whole, stride);
    let zero = e.iconst(Type::I64, 0);
    let start = e.target(b.body, &vec![zero; at.len()]);
    e.append_to(b.pre);
    f.blocks[b.pre].term = Term::Jump(start);
    let Term::Br { then, els, .. } = f.blocks[b.body].term else { unreachable!() };
    let next = f.vals[then.args][0];
    let mut e = Emit::new(f, span);
    let more = e.ins(Inst::Cmp(Cc::Ne, next, end));
    e.append_to(b.body);
    f.blocks[b.body].term = Term::Br { cond: more, then, els, hint: Hint::None };
    let left = edge_args(f, h, t.exit).to_vec();
    let mut e = Emit::new(f, span);
    let resumed: Vec<Value> = entry
        .iter()
        .zip(&t.steps)
        .zip(&tys)
        .map(|((v, d), ty)| {
            let by = e.bini(BinOp::Mul, whole, *d);
            if ty.is_ptr() {
                return e.ins(Inst::Addr { base: *v, index: by, scale: 1, disp: 0 });
            }
            let by = e.cast(CastOp::Trunc, *ty, by);
            e.bin(BinOp::Add, *v, by)
        })
        .collect();
    let all = e.cmp(Cc::Eq, whole, trip);
    let (done, more) = (e.target(t.exit, &left), e.target(rest, &resumed));
    e.append_to(b.middle);
    f.blocks[b.middle].term = Term::Br { cond: all, then: done, els: more, hint: Hint::None };
    assume_resumed(f, rest, t.resumed, span);
}

fn choose(f: &mut Function, t: &Turns, cpu: &Cpu, members: Option<f64>) -> Option<(f64, u32, u32)> {
    let none = cost::Turned { insts: &FxHashSet::default(), sides: &[] };
    let h = t.shape.header;
    let single = cost::nest_part(cpu, f, &[h], Some((h, h)), false, &none)?;
    let limit = members.map_or(f64::MAX, |m| m * BETTER_THAN_MEMBERS).min(single * WORTH);
    let mark = super::outer::Mark::of(f);
    let mut best: Option<(f64, u32, u32)> = None;
    for bytes in std::iter::once(16).chain(cost::widths_of(cpu)) {
        let lanes = bytes / t.lane.bytes();
        let shared = gcd(lanes, t.members);
        if lanes < 2 || lanes / shared < 2 {
            continue;
        }
        let round = t.members / shared;
        for vectors in [round, 2 * round, 4 * round] {
            let turns = vectors * lanes / t.members;
            if vectors > MOST_VECTORS.max(round) || turns > 64 || t.trip.known.is_some_and(|k| k < turns as u64) {
                break;
            }
            let made = body(f, t, lanes, vectors, cost::has_masks(cpu));
            let cycles = made.and_then(|b| cost::nest_part(cpu, f, &[b.body], Some((b.body, b.body)), false, &none));
            mark.restore(f);
            let Some(cycles) = cycles else { break };
            let left = t.trip.known.map_or(0.0, |k| (k % turns as u64) as f64 * single / k as f64);
            let per = cycles / turns as f64 + left;
            if best.is_none_or(|b| per < b.0 * LARGER_IS_BETTER_BY) {
                best = Some((per, lanes, vectors));
            }
        }
    }
    if super::tells() {
        eprintln!("members of {h} alike: {best:?} against {single:.1} and {members:?}");
    }
    let (per, lanes, vectors) = best?;
    (per < limit).then_some((per, lanes, vectors))
}

fn gcd(a: u32, b: u32) -> u32 {
    if b == 0 { a } else { gcd(b, a % b) }
}

pub(super) struct Abreast {
    pub header: Block,
    pub vector: Block,
    pub rest: Narrower,
}

pub(super) fn build(f: &mut Function, t: &Turns, members: Option<f64>, cpu: &Cpu) -> Option<Abreast> {
    let (_, lanes, vectors) = choose(f, t, cpu, members)?;
    let turns = vectors * lanes / t.members;
    let b = body(f, t, lanes, vectors, cost::has_masks(cpu)).unwrap();
    link(f, t, &b, turns);
    let few = fewest(t, turns);
    let left = t.trip.known.map_or(few - 1, |k| k % turns as u64);
    let vf = if left >= turns as u64 { turns } else { turns / 2 };
    Some(Abreast { header: t.shape.header, vector: b.body, rest: Narrower { vf, most_left: left, wide: None } })
}

pub(super) fn cycles(f: &mut Function, k: &mut Known, m: &Module, cpu: &Cpu, header: Block, members: Option<f64>) -> Option<f64> {
    let n = k.nest(f);
    let l = n.loops.of[header].some().filter(|l| n.shape[*l].as_ref().is_some_and(|s| s.header == header && s.innermost))?;
    let t = {
        let mut alias = Alias::new(f, &n, m);
        alias.depth = n.loops.loops[l].depth;
        let mut s = Scev::new(f, &n);
        s.focus(l);
        survey(&mut s, &alias, l)?
    };
    choose(f, &t, cpu, members).map(|b| b.0)
}
