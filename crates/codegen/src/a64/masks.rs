use dream_base::{FxHashMap, FxHashSet};
use dream_ir::build::Builder;
use dream_ir::*;
use std::cell::Cell;
use std::cmp::Ordering;
use std::collections::BTreeMap;

const STEPS: u32 = 64;

#[derive(Clone, Copy, PartialEq)]
enum Role {
    Moved(Value),
    Cleared(Value),
    Kept(Value, i64),
    Flipped(Value, i64),
    Paired(BinOp, Value, Value),
    Joined,
}
#[derive(Clone, Copy)]
struct Mask {
    lanes: u32,
    role: Role,
    single: bool,
}

pub fn spread(f: &Function) -> Option<Function> {
    if !f
        .insts
        .iter()
        .any(|i| matches!(i.op, Inst::Un(UnOp::MoveMask, _)))
    {
        return None;
    }
    let mut masks = candidates(f);
    if masks.is_empty() {
        return None;
    }
    keep_whole_webs(f, &mut masks);
    if masks.is_empty() {
        return None;
    }
    spread_single(f, &mut masks);
    let mut f = f.clone();
    rewrite(&mut f, &masks);
    Some(f)
}

fn every_lane(lanes: u32) -> i64 {
    (u64::MAX >> (64 - lanes)) as i64
}
fn first_bits(lanes: u32) -> i64 {
    let step = 64 / lanes;
    (0..lanes).fold(0u64, |m, k| m | 1 << (k * step)) as i64
}
fn is_set_of(k: i64, lanes: u32) -> bool {
    k & !every_lane(lanes) == 0
}
fn spread_set(k: i64, lanes: u32) -> i64 {
    let step = 64 / lanes;
    (0..lanes).filter(|l| k >> l & 1 != 0).fold(0u64, |m, l| m | u64::MAX >> (64 - step) << (l * step)) as i64
}

fn lowered_by_one(f: &Function, v: Value) -> Option<Value> {
    match f.def_inst(v)? {
        Inst::Bin(BinOp::Add, x, k) if f.as_iconst(k) == Some(-1) => Some(x),
        Inst::Bin(BinOp::Sub, x, k) if f.as_iconst(k) == Some(1) => Some(x),
        _ => None,
    }
}
fn flipped(f: &Function, v: Value) -> Option<Value> {
    match f.def_inst(v)? {
        Inst::Un(UnOp::Not, x) => Some(x),
        Inst::Bin(BinOp::Xor, x, k) if f.as_iconst(k) == Some(-1) => Some(x),
        _ => None,
    }
}

fn helped(f: &Function, v: Value) -> Option<Value> {
    if v.is_none() {
        return None;
    }
    lowered_by_one(f, v).or(flipped(f, v))
}
fn passed(f: &Function, t: Target) -> impl Iterator<Item = (Value, Value)> + '_ {
    let (params, args) = (&f.blocks[t.block].params, &f.vals[t.args]);
    params[params.len() - args.len()..]
        .iter()
        .copied()
        .zip(args.iter().copied())
}

fn paired(masks: &FxHashMap<Value, Mask>, o: BinOp, x: Value, y: Value) -> Option<Mask> {
    let (a, b) = (masks.get(&x)?, masks.get(&y)?);
    (a.lanes == b.lanes).then_some(Mask { lanes: a.lanes, role: Role::Paired(o, x, y), single: false })
}

fn candidates(f: &Function) -> FxHashMap<Value, Mask> {
    let mut masks: FxHashMap<Value, Mask> = FxHashMap::default();
    let mut joined: BTreeMap<Value, Vec<Value>> = BTreeMap::new();
    for b in f.blocks.ids() {
        f.successors(b, |t| {
            for (p, a) in passed(f, t).filter(|(p, _)| f.ty(*p) == Type::I32) {
                joined.entry(p).or_default().push(a);
            }
        });
    }
    loop {
        let before = masks.len();
        for b in f.blocks.iter() {
            for i in &b.insts {
                let i = &f.insts[*i];
                let found = match i.op {
                    Inst::Un(UnOp::MoveMask, a) => {
                        let ty = f.ty(a);
                        (matches!(ty.lanes(), 2 | 4 | 8 | 16) && ty.bytes() <= 16).then_some(Mask {
                            lanes: ty.lanes(),
                            role: Role::Moved(a),
                            single: false,
                        })
                    }
                    Inst::Bin(BinOp::And, x, y) if f.ty(x) == Type::I32 => {
                        [(x, y), (y, x)].iter().find_map(|&(x, y)| {
                            if lowered_by_one(f, y) == Some(x) {
                                return masks.get(&x).map(|m| Mask {
                                    lanes: m.lanes,
                                    role: Role::Cleared(x),
                                    single: true,
                                });
                            }
                            let k = f.as_iconst(y)?;
                            let of = flipped(f, x);
                            let m = masks.get(&of.unwrap_or(x)).filter(|m| is_set_of(k, m.lanes))?;
                            Some(Mask {
                                lanes: m.lanes,
                                role: of.map_or(Role::Kept(x, k), |of| Role::Flipped(of, k)),
                                single: false,
                            })
                        })
                        .or_else(|| paired(&masks, BinOp::And, x, y))
                    }
                    Inst::Bin(o @ (BinOp::Or | BinOp::Xor), x, y) => paired(&masks, o, x, y),
                    _ => None,
                };
                if let Some(m) = found {
                    masks.entry(i.first).or_insert(m);
                }
            }
        }
        for (p, args) in &joined {
            if !masks.contains_key(p)
                && let Some(m) = args.iter().find_map(|a| masks.get(a))
            {
                let m = Mask {
                    lanes: m.lanes,
                    role: Role::Joined,
                    single: false,
                };
                masks.insert(*p, m);
            }
        }
        if masks.len() == before {
            return masks;
        }
    }
}

fn keep_whole_webs(f: &Function, masks: &mut FxHashMap<Value, Mask>) {
    let nonzero = Nonzero::new(f);
    loop {
        let mut out: FxHashSet<Value> = FxHashSet::default();
        for (b, d) in f.blocks.iter_enumerated() {
            for i in &d.insts {
                let i = &f.insts[*i];
                f.operands(&i.op, |v| {
                    if let Some(x) = helped(f, v)
                        && !masks.get(&i.first).is_some_and(
                            |m| matches!(m.role, Role::Cleared(y) | Role::Flipped(y, _) if x == y),
                        )
                    {
                        out.insert(x);
                    }
                    let Some(m) = masks.get(&v) else { return };
                    let fine = match i.op {
                        Inst::Cmp(Cc::Eq | Cc::Ne, x, k) => {
                            x == v
                                && f.as_iconst(k)
                                    .is_some_and(|k| is_set_of(k, m.lanes))
                        }
                        Inst::Un(UnOp::Ctz, _) => nonzero.within(v, b),
                        _ if helped(f, i.first) == Some(v) => true,
                        Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor, ..) => masks.get(&i.first).is_some_and(|m| match m.role {
                            Role::Cleared(x) | Role::Kept(x, _) => x == v,
                            Role::Paired(_, x, y) => x == v || y == v,
                            _ => false,
                        }),
                        _ => false,
                    };
                    if !fine {
                        out.insert(v);
                    }
                });
            }
            let mut handed: Vec<Value> = vec![];
            f.successors(b, |t| {
                let params = &f.blocks[t.block].params;
                out.extend(&params[..params.len() - t.args.len()]);
                for (p, a) in passed(f, t) {
                    handed.push(a);
                    match (masks.get(&p), masks.get(&a)) {
                        (Some(x), Some(y)) if x.lanes == y.lanes => {}
                        (None, None) => {}
                        _ => out.extend([p, a]),
                    }
                }
            });
            f.term_operands(&d.term, |v| {
                match handed.iter().position(|h| *h == v) {
                    Some(at) => {
                        handed.swap_remove(at);
                    }
                    None => {
                        out.insert(v);
                    }
                }
                out.extend(helped(f, v));
            });
        }
        out.extend(&f.blocks[Function::ENTRY].params);
        for (v, m) in masks.iter() {
            let whole = |x: Value| masks.get(&x).is_some_and(|x| x.lanes == m.lanes);
            let from = match m.role {
                Role::Cleared(x) | Role::Kept(x, _) | Role::Flipped(x, _) => whole(x),
                Role::Paired(_, x, y) => whole(x) && whole(y),
                _ => true,
            };
            if !from {
                out.insert(*v);
            }
        }
        let before = masks.len();
        masks.retain(|v, _| !out.contains(v));
        if masks.len() == before {
            return;
        }
    }
}

fn spread_single(f: &Function, masks: &mut FxHashMap<Value, Mask>) {
    let mut linked: Vec<(Value, Value)> = vec![];
    let mut flips: Vec<(Value, Value)> = vec![];
    for (v, m) in masks.iter() {
        match m.role {
            Role::Cleared(x) => linked.push((*v, x)),
            Role::Paired(_, x, y) => linked.extend([(*v, x), (*v, y)]),
            Role::Kept(x, _) | Role::Flipped(x, _) => flips.push((*v, x)),
            _ => {}
        }
    }
    linked.sort_unstable();
    flips.sort_unstable();
    for b in f.blocks.ids() {
        f.successors(b, |t| {
            linked.extend(passed(f, t).filter(|(p, _)| masks.contains_key(p)))
        });
    }
    loop {
        let mut changed = false;
        for (x, y) in &linked {
            if masks[x].single != masks[y].single {
                masks.get_mut(x).unwrap().single = true;
                masks.get_mut(y).unwrap().single = true;
                changed = true;
            }
        }
        for (v, of) in &flips {
            if masks[of].single && !masks[v].single {
                masks.get_mut(v).unwrap().single = true;
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
}

struct Nonzero<'a> {
    f: &'a Function,
    before: FxHashMap<Block, Vec<Block>>,
    left: Cell<u32>,
}
impl<'a> Nonzero<'a> {
    fn new(f: &'a Function) -> Nonzero<'a> {
        let mut before: FxHashMap<Block, Vec<Block>> = FxHashMap::default();
        for b in f.blocks.ids() {
            f.successors(b, |t| before.entry(t.block).or_default().push(b));
        }
        Nonzero {
            f,
            before,
            left: Cell::new(0),
        }
    }
    fn within(&self, v: Value, b: Block) -> bool {
        self.left.set(STEPS);
        self.at(v, b)
    }
    fn at(&self, v: Value, b: Block) -> bool {
        let Some(left) = self.left.get().checked_sub(1) else {
            return false;
        };
        self.left.set(left);
        let index = self.f.blocks[b].params.iter().position(|p| *p == v);
        let Some(before) = self.before.get(&b) else {
            return false;
        };
        if index.is_none()
            && (before.len() != 1
                || matches!(self.f.values[v].def, Def::Inst(i, _) if self.f.blocks[b].insts.contains(&i)))
        {
            return false;
        }
        before.iter().all(|p| {
            let mut fine = true;
            self.f.successors(*p, |t| {
                if t.block == b {
                    let v = if index.is_some() {
                        passed(self.f, t).find(|x| x.0 == v).map(|x| x.1)
                    } else {
                        Some(v)
                    };
                    fine = fine && v.is_some_and(|v| self.taken(v, *p, t) || self.at(v, *p));
                }
            });
            fine
        })
    }
    fn taken(&self, v: Value, p: Block, t: Target) -> bool {
        let Term::Br {
            cond, then, els, ..
        } = self.f.blocks[p].term
        else {
            return false;
        };
        if then.block == els.block {
            return false;
        }
        match self.f.def_inst(cond) {
            Some(Inst::Cmp(k @ (Cc::Eq | Cc::Ne), x, z))
                if x == v && self.f.as_iconst(z) == Some(0) =>
            {
                (k == Cc::Ne) == (t.block == then.block)
            }
            _ => false,
        }
    }
}

fn rewrite(f: &mut Function, masks: &FxHashMap<Value, Mask>) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let insts = std::mem::take(&mut f.blocks[b].insts);
        let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
        let mut x = Builder::at(f, b);
        for i in insts {
            let (op, first) = (x.f.insts[i].op, x.f.insts[i].first);
            if helped(x.f, first).is_some_and(|v| masks.contains_key(&v)) {
                continue;
            }
            x.span = x.f.spans[i];
            let new = match op {
                Inst::Cmp(k, v, z) if let Some(m) = masks.get(&v) => {
                    let k0 = x.f.as_iconst(z).unwrap();
                    let set = spread_set(k0, m.lanes);
                    let z = x.i64(if m.single { set & first_bits(m.lanes) } else { set });
                    Some(Inst::Cmp(k, v, z))
                }
                Inst::Un(UnOp::Ctz, v) if let Some(m) = masks.get(&v) => {
                    let n = x.un(UnOp::Ctz, v);
                    let by = x.i64((64 / m.lanes).trailing_zeros() as i64);
                    let n = x.bin(BinOp::LShr, n, by);
                    Some(Inst::Cast(CastOp::Trunc, Type::I32, n))
                }
                _ if let Some(m) = masks.get(&first) => {
                    let new = x.lower(*m);
                    x.f.values[first].ty = Type::I64;
                    new
                }
                _ => None,
            };
            if let Some(new) = new {
                x.f.insts[i].op = new;
            }
            x.f.blocks[b].insts.push(i);
        }
        f.blocks[b].term = term;
    }
    for (v, m) in masks {
        if m.role == Role::Joined {
            f.values[*v].ty = Type::I64;
        }
    }
}

pub fn leaves(
    f: &Function,
    v: Value,
    least: u32,
    free: &impl Fn(Value) -> bool,
    out: &mut Vec<(Value, u32)>,
) -> Option<u32> {
    let bits = f.ty(v).scalar_bits();
    if !free(v) || f.ty(v).is_vector() {
        return None;
    }
    match f.def_inst(v)? {
        Inst::Un(UnOp::MoveMask, x) if f.ty(x).lanes() >= least && f.ty(x).bytes() <= 16 => {
            out.push((x, 0));
            Some(f.ty(x).lanes())
        }
        Inst::Cast(CastOp::Zext, _, x) => leaves(f, x, least, free, out),
        Inst::Bin(BinOp::Or, x, y) => {
            let n = leaves(f, x, least, free, out)?;
            Some(n.max(leaves(f, y, least, free, out)?))
        }
        Inst::Bin(BinOp::Shl, x, k) => {
            let by = f.as_iconst(k)? as u32 & (bits - 1);
            let from = out.len();
            let n = leaves(f, x, least, free, out)? + by;
            out[from..].iter_mut().for_each(|l| l.1 += by);
            (n <= bits).then_some(n)
        }
        _ => None,
    }
}

pub fn narrow(b: &mut Builder, a: Value) -> Value {
    b.narrow(a)
}

trait Lower {
    fn lower(&mut self, m: Mask) -> Option<Inst>;
    fn narrow(&mut self, a: Value) -> Value;
}
impl Lower for Builder<'_> {
    fn lower(&mut self, m: Mask) -> Option<Inst> {
        let all = match m.role {
            Role::Moved(a) => {
                let v = self.narrow(a);
                if !m.single {
                    return Some(Inst::Cast(CastOp::Bitcast, Type::I64, v));
                }
                self.cast(CastOp::Bitcast, Type::I64, v)
            }
            Role::Kept(x, k) | Role::Flipped(x, k) => {
                let flips = matches!(m.role, Role::Flipped(..));
                let set = spread_set(k, m.lanes);
                if !m.single && set == -1 && flips {
                    return Some(Inst::Un(UnOp::Not, x));
                }
                let x = if flips { self.un(UnOp::Not, x) } else { x };
                let set = self.i64(set);
                if !m.single {
                    return Some(Inst::Bin(BinOp::And, x, set));
                }
                if self.f.as_iconst(set) == Some(-1) { x } else { self.bin(BinOp::And, x, set) }
            }
            Role::Paired(o, x, y) => return Some(Inst::Bin(o, x, y)),
            Role::Cleared(x) => {
                let one = self.i64(-1);
                let less = self.bin(BinOp::Add, x, one);
                return Some(Inst::Bin(BinOp::And, x, less));
            }
            Role::Joined => unreachable!(),
        };
        let k = self.i64(first_bits(m.lanes));
        Some(Inst::Bin(BinOp::And, all, k))
    }
    fn narrow(&mut self, a: Value) -> Value {
        let ty = self.f.ty(a);
        let lanes = ty.lanes();
        let truth = if ty.scalar() == Type::B1 {
            self.cast(CastOp::Sext, lane((8 / lanes).max(1)).vec(lanes), a)
        } else {
            let x = if ty.is_float() {
                self.cast(CastOp::Bitcast, lane(ty.scalar_bytes()).vec(lanes), a)
            } else {
                a
            };
            if self.f.holds_whole_lanes(a, 4) {
                x
            } else {
                let zeros = vec![0u8; ty.bytes() as usize];
                let z = self.vconst(self.f.ty(x), &zeros);
                self.cmp(Cc::Slt, x, z)
            }
        };
        if lanes < 16 {
            let to = lane(8 / lanes).vec(lanes);
            return match self.f.ty(truth).scalar_bytes().cmp(&to.scalar_bytes()) {
                Ordering::Less => self.cast(CastOp::Sext, to, truth),
                Ordering::Equal => truth,
                Ordering::Greater => self.cast(CastOp::Trunc, to, truth),
            };
        }
        let pairs = self.cast(CastOp::Bitcast, Type::I16.vec(8), truth);
        let four: Vec<u8> = [4u8, 0].repeat(8);
        let by = self.vconst(Type::I16.vec(8), &four);
        let half = self.bin(BinOp::LShr, pairs, by);
        self.cast(CastOp::Trunc, Type::I8.vec(8), half)
    }
}
pub fn lane(bytes: u32) -> Type {
    match bytes {
        1 => Type::I8,
        2 => Type::I16,
        4 => Type::I32,
        _ => Type::I64,
    }
}
