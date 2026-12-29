use super::divide;
use super::r#gen::Gen;
use super::plan::{Overflow, Plan, Planner, Red, User};
use crate::loops::scev::{Fact, edge_args};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::*;

const DEPTH: u32 = 16;

#[derive(Clone, Copy)]
pub struct Slim {
    pub lane: Type,
    exact: u32,
}

#[derive(Clone, Copy)]
pub struct Product {
    pub signed: bool,
    pub summed: bool,
    pub small: Option<Small>,
    pub of_squares: bool,
    pub gate: Option<Gate>,
}

#[derive(Clone, Copy, PartialEq)]
pub struct Gate {
    when: When,
    link: Value,
    choice: Value,
}

#[derive(Clone, Copy, PartialEq)]
enum When {
    Is(Value, bool),
    Runs(Block),
}

#[derive(Clone, Copy, PartialEq)]
pub enum Small {
    First,
    Second,
}

impl Plan {
    pub fn slim_lane(&self, to: Type, a: Value) -> Option<Type> {
        self.slim.get(&a).filter(|s| to != Type::B1 && to.scalar_bits() <= s.exact).map(|s| s.lane)
    }
}

#[derive(Clone, Copy)]
enum Idiom {
    Mean,
    AddSat,
    SubSat,
}

fn idiom(f: &Function, p: &Plan, v: Value, lane: Type) -> Option<(Idiom, Value, Value)> {
    use BinOp::*;
    let bin = |v: Value| match f.def_inst(v)? {
        Inst::Bin(o, a, b) => Some((o, a, b)),
        Inst::Ck(o, a, b) if !p.flagged.iter().any(|i| f.insts[*i].first == v) => Some((o.wrapping(), a, b)),
        _ => None,
    };
    let widened = |v: Value| match f.def_inst(v)? {
        Inst::Cast(CastOp::Zext, _, x) if f.ty(x) == lane => Some(x),
        _ => None,
    };
    let is = |v: Value, k: i64| f.as_iconst(v) == Some(k);
    let sum = |v: Value| bin(v).filter(|b| b.0 == Add).map(|b| (b.1, b.2));
    let (o, a, b) = match p.minmax.get(&v) {
        Some(m) => *m,
        None => bin(v)?,
    };
    match o {
        LShr | AShr | UDiv | SDiv if is(b, if matches!(o, LShr | AShr) { 1 } else { 2 }) => {
            let (x, y) = sum(a)?;
            let pairs = [(x, y), (y, x)];
            let (x, y) = pairs.iter().find_map(|&(one, both)| if is(one, 1) { sum(both) } else { None }).or_else(|| {
                pairs.iter().find_map(|&(part, other)| {
                    let (p, q) = sum(part)?;
                    if is(q, 1) { Some((p, other)) } else if is(p, 1) { Some((q, other)) } else { None }
                })
            })?;
            Some((Idiom::Mean, widened(x)?, widened(y)?))
        }
        SMin | UMin => {
            let top = (1i64 << lane.scalar_bits()) - 1;
            let (x, y) = sum(if is(b, top) { a } else if is(a, top) { b } else { return None })?;
            Some((Idiom::AddSat, widened(x)?, widened(y)?))
        }
        SMax => {
            let (Sub, x, y) = bin(if is(b, 0) { a } else if is(a, 0) { b } else { return None })? else { return None };
            Some((Idiom::SubSat, widened(x)?, widened(y)?))
        }
        _ => None,
    }
}

pub fn find(pl: &mut Planner, p: &mut Plan) {
    let f = pl.function();
    let cast = |v: &Value| if let Some(Inst::Cast(CastOp::Trunc, to, a)) = f.def_inst(*v) { Some((*v, to, a)) } else { None };
    let counted = |v: Value| f.ty(v) == Type::F64 && f.def_inst(v).is_some_and(|op| matches!(op, Inst::Cast(_, _, a) if p.polys.contains_key(&a)));
    if p.converts_directly() {
        let direct: Vec<Value> = p.of_i32.keys().copied().filter(|v| counted(*v)).collect();
        direct.iter().for_each(|v| {
            p.of_i32.remove(v);
        });
    }
    let mut roots: Vec<(Value, Type, Value)> = p.need.iter().filter_map(cast).chain(p.tables.values().map(|t| (t.index, Type::I8, t.index))).collect();
    let converted = |v: Value| if let Some(Inst::Cast(_, _, a)) = f.def_inst(v) { (v, Type::I32, a) } else { unreachable!() };
    roots.extend(p.of_i32.keys().map(|v| converted(*v)));
    roots.sort_unstable_by_key(|r| r.0);
    for (_, to, a) in roots {
        if p.cuts.contains_key(&a) ||  to == Type::B1 || !pl.inside(a) || p.slim_lane(to, a).is_some() {
            continue;
        }
        for lane in [Type::I8, Type::I16, Type::I32] {
            if lane.scalar_bits() < to.scalar_bits() || lane.scalar_bits() >= f.ty(a).scalar_bits() {
                continue;
            }
            let mut found = FxHashMap::default();
            if exact(pl, p, a, lane, DEPTH, &mut found).is_some_and(|n| n >= to.scalar_bits()) {
                p.slim.extend(found);
                break;
            }
        }
    }
    let kept = |v: &Value, signed: bool| {
        let (_, _, a) = converted(*v);
        f.ty(*v) == Type::F32 || signed && p.slim_lane(Type::I32, a).is_some()
    };
    let of_i32 = p.of_i32.iter().filter(|(v, signed)| kept(v, **signed)).map(|(v, s)| (*v, *s)).collect();
    p.of_i32 = of_i32;
}

fn gate_of(pl: &Planner, p: &Plan, r: &Red, link: Value) -> Option<Option<Gate>> {
    let f = pl.function();
    let Some(Inst::Bin(BinOp::Add | BinOp::Sub, before, term)) = f.def_inst(link) else { return None };
    let before = if r.chain.contains(&before) { before } else { term };
    let mut with: FxHashSet<Value> = FxHashSet::default();
    with.insert(link);
    let is_alone = pl.users.get(&link).is_some_and(|u| u.len() == 1);
    let mut gate = None;
    for &q in &r.chain {
        if q == r.param || q == link {
            continue;
        }
        match f.values[q].def {
            Def::Param(b, k) => {
                let args: Vec<(Block, Value)> = pl.s.n.cfg.preds[b].iter().map(|x| (*x, edge_args(f, *x, b)[k as usize])).collect();
                let bring: Vec<(Block, Value)> = args.iter().copied().filter(|x| with.contains(&x.1)).collect();
                if bring.is_empty() {
                    continue;
                }
                if bring.len() < args.len() {
                    let &[(from, more)] = &bring[..] else { return None };
                    let ends_there = matches!(f.values[link].def, Def::Inst(i, _) if f.blocks[from].insts.contains(&i)) && matches!(f.blocks[from].term, Term::Jump(_));
                    let less = args.iter().all(|x| x.0 == from || x.1 == before);
                    if gate.is_some() || more != link || !less || !is_alone || !ends_there || from == p.shape.header {
                        return None;
                    }
                    gate = Some(Gate { when: When::Runs(from), link, choice: q });
                }
                with.insert(q);
            }
            Def::Inst(i, _) => match f.insts[i].op {
                Inst::Select(cond, x, y) if with.contains(&x) != with.contains(&y) => {
                    let lets_in = with.contains(&x);
                    let (more, less) = if lets_in { (x, y) } else { (y, x) };
                    if gate.is_some() || more != link || less != before || !is_alone || p.minmax.contains_key(&q) {
                        return None;
                    }
                    gate = Some(Gate { when: When::Is(cond, lets_in), link, choice: q });
                    with.insert(q);
                }
                op => {
                    let mut holds = false;
                    f.operands(&op, |x| holds |= with.contains(&x));
                    if holds {
                        with.insert(q);
                    }
                }
            },
        }
    }
    with.contains(&r.next).then_some(gate)
}

fn has_no_sign(pl: &mut Planner, v: Value, facts: &[Fact]) -> bool {
    let most = (1i128 << (pl.function().ty(v).scalar_bits() - 1)) - 1;
    facts.iter().any(|x| {
        let (cc, other) = if x.a == v { (x.cc, x.b) } else { (x.cc.swap(), x.a) };
        if x.a != v && x.b != v {
            return false;
        }
        match cc {
            Cc::Sgt => pl.s.range(other, true).0 >= -1,
            Cc::Sge | Cc::Eq => pl.s.range(other, true).0 >= 0,
            Cc::Ult => pl.s.range(other, false).1 <= most + 1,
            Cc::Ule => pl.s.range(other, false).1 <= most,
            _ => false,
        }
    })
}

pub fn products(pl: &mut Planner, p: &mut Plan) {
    let f = pl.function();
    let stores_pay = pl.cpu.arch == dream_cpu::Arch::X64;
    if pl.cpu.arch == dream_cpu::Arch::A64 || !p.scans.is_empty() {
        return;
    }
    let mut wide: Vec<(Value, Value, Value)> = p
        .need
        .iter()
        .filter(|v| f.ty(**v) == Type::I32 && !p.slim.contains_key(v) && !p.polys.contains_key(v) && !p.minmax.contains_key(v))
        .filter_map(|v| match f.def_inst(*v)? {
            Inst::Bin(BinOp::Mul, a, b) => Some((*v, a, b)),
            Inst::Ck(o, a, b) if o.wrapping() == BinOp::Mul && !p.flagged.iter().any(|i| f.insts[*i].first == *v) => Some((*v, a, b)),
            _ => None,
        })
        .collect();
    wide.sort_unstable_by_key(|x| x.0);
    for (v, a, b) in wide {
        let Def::Inst(own, _) = f.values[v].def else { continue };
        let only = |pl: &Planner, x: Value, i: InstId| pl.users.get(&x).is_some_and(|u| u.iter().all(|u| *u == User::Inst(i)));
        let as_term = |pl: &Planner, p: &Plan, v: Value| -> Option<Option<Gate>> {
            let chained = |r: &&Red| r.op == RedOp::Add && r.count.is_none() && r.overflow == Overflow::Impossible && r.terms.iter().any(|t| t.0 == v);
            let Some(&[User::Inst(i)]) = pl.users.get(&v).map(|u| &u[..]) else { return None };
            let link = f.insts[i].first;
            p.reds.iter().filter(chained).filter(|r| r.chain.contains(&link)).find_map(|r| gate_of(pl, p, r, link))
        };
        let widened = match pl.users.get(&v).map(|u| &u[..]) {
            Some(&[User::Inst(i)]) if stores_pay && as_term(pl, p, f.insts[i].first).is_some() => match f.insts[i].op {
                Inst::Cast(o @ (CastOp::Sext | CastOp::Zext), Type::I64, _) => Some(o),
                _ => None,
            },
            _ => None,
        };
        let of_squares = widened.is_some() && a == b;
        let term = match pl.users.get(&v).map(|u| &u[..]) {
            Some(&[User::Inst(i)]) if widened.is_some() => f.insts[i].first,
            _ => v,
        };
        let gate = as_term(pl, p, term);
        let (least, most) = pl.s.range(v, true);
        let two_fit = match widened {
            Some(CastOp::Sext) => 2 * least >= i32::MIN as i128 && 2 * most <= i32::MAX as i128,
            Some(_) => least >= 0,
            None => false,
        };
        let summed = p.masked.is_none() && (widened.is_none() && gate.is_some() || of_squares || two_fit);
        let fixed = |x: Value| !pl.inside(x);
        let trivial = |x: Value| f.as_iconst(x).is_some_and(|c| c == 0 || c.unsigned_abs().is_power_of_two());
        if trivial(a) || trivial(b) || (fixed(a) || fixed(b)) && !summed || ![a, b].iter().all(|x| fixed(*x) || only(pl, *x, own)) {
            continue;
        }
        if !summed && (a == b || p.masks || !stores_pay) {
            continue;
        }
        let gate = gate.flatten().filter(|_| summed);
        if summed && gate.is_none() && pl.cpu.features.has(dream_cpu::Feature::RelaxedSimd) && !fixed(a) && !fixed(b) {
            let mut found = FxHashMap::default();
            let mut of_bytes = |pl: &mut Planner, x: Value| holds(pl, x, Type::I8, true) && exact(pl, p, x, Type::I8, DEPTH, &mut found) == Some(8);
            if of_bytes(pl, a) && of_bytes(pl, b) {
                let small = [(b, Small::Second), (a, Small::First)].into_iter().find(|(x, _)| pl.s.range(*x, true).0 >= 0).map(|x| x.1);
                if small.is_some() {
                    p.slim.extend(found);
                    p.products.insert(v, Product { signed: true, summed, small, of_squares: false, gate: None });
                    continue;
                }
            }
        }
        let mut facts = vec![];
        match gate.map(|g| g.when) {
            Some(When::Is(cond, lets_in)) => pl.s.learn(cond, lets_in, &mut facts, 0),
            Some(When::Runs(b)) => pl.s.facts_at(b, &mut facts),
            None => {}
        }
        let positive = |pl: &mut Planner, x: Value| match f.def_inst(x) {
            Some(Inst::Cast(CastOp::Zext, _, x)) if f.ty(x) == Type::I16 => has_no_sign(pl, x, &facts),
            _ => false,
        };
        for signed in [true, false] {
            if !signed && summed {
                continue;
            }
            let mut found = FxHashMap::default();
            let mut fits = |pl: &mut Planner, x: Value| (holds(pl, x, Type::I16, signed) || positive(pl, x)) && exact(pl, p, x, Type::I16, DEPTH, &mut found) == Some(16);
            if fits(pl, a) && fits(pl, b) {
                p.slim.extend(found);
                p.products.insert(v, Product { signed, summed, small: None, of_squares, gate });
                p.let_in.extend(gate.map(|g| (g.choice, g.link)));
                break;
            }
        }
    }
}

pub(super) fn product(g: &mut Gen, a: Value, b: Value, how: Product) -> Vec<Value> {
    let (x, y) = match how.small {
        Some(small) => factors(g, a, b, small),
        None => (vector(g, a, Type::I16), vector(g, b, Type::I16)),
    };
    let mask = match how.gate.map(|h| h.when) {
        Some(When::Is(cond, lets_in)) => Some((g.mask(cond, 2), lets_in)),
        Some(When::Runs(b)) => g.block_mask(b, 2).map(|m| (m, true)),
        None => None,
    };
    let x = match mask {
        Some((mask, lets_in)) => {
            let none = g.splat_const(Type::I16, g.f.ty(x[0]).lanes(), 0);
            x.into_iter().zip(mask).map(|(x, m)| g.ins(if lets_in { Inst::Select(m, x, none) } else { Inst::Select(m, none, x) })).collect()
        }
        None => x,
    };
    let (count, lanes) = g.split(4);
    let half = g.f.ty(x[0]).lanes();
    let high = if how.signed { BinOp::SMulHi } else { BinOp::UMulHi };
    let ty = Type::I32.vec(lanes);
    let mut out = vec![];
    for (x, y) in x.into_iter().zip(y) {
        let low = g.ins(Inst::Bin(BinOp::Mul, x, y));
        let high = g.ins(Inst::Bin(high, x, y));
        let pairs = |g: &mut Gen, from: u32, step: u32| {
            let mask = (0..lanes).flat_map(|j| [(from + j * step) as u8, (half + from + j * step) as u8]).collect();
            let both = g.emit(|e| e.shuffle(low, high, mask));
            g.ins(Inst::Cast(CastOp::Bitcast, ty, both))
        };
        if half == lanes {
            out.push(pairs(g, 0, 1));
        } else if how.summed {
            let (even, odd) = (pairs(g, 0, 2), pairs(g, 1, 2));
            out.push(g.ins(Inst::Bin(BinOp::Add, even, odd)));
            out.push(g.splat_const(Type::I32, lanes, 0));
        } else if half == 16 {
            let rows = |g: &mut Gen, from: u8| {
                let mask = [0u8, 8].iter().flat_map(|row| (0..4).flat_map(move |j| [row + from + j, 16 + row + from + j])).collect();
                let both = g.emit(|e| e.shuffle(low, high, mask));
                g.ins(Inst::Cast(CastOp::Bitcast, ty, both))
            };
            let (near, far) = (rows(g, 0), rows(g, 4));
            for row in [0u8, 4] {
                let mask = (0..4).map(|j| row + j).chain((0..4).map(|j| 8 + row + j)).collect();
                out.push(g.emit(|e| e.shuffle(near, far, mask)));
            }
        } else {
            out.extend([pairs(g, 0, 1), pairs(g, lanes, 1)]);
        }
    }
    if how.small.is_some() && out.len() % 4 == 0 {
        for of_bytes in out.chunks_mut(4) {
            let zero = of_bytes[1];
            let [even, odd] = [vec![0, 2, 4, 6], vec![1, 3, 5, 7]].map(|lanes| g.emit(|e| e.shuffle(of_bytes[0], of_bytes[2], lanes)));
            of_bytes[0] = g.ins(Inst::Bin(BinOp::Add, even, odd));
            of_bytes[2] = zero;
        }
    }
    debug_assert_eq!(out.len(), count as usize);
    out
}

fn halves(g: &mut Gen, v: Value) -> Vec<Value> {
    let n = g.f.ty(v).lanes() as u8;
    if n <= 8 {
        return vec![g.ins(Inst::Cast(CastOp::Sext, Type::I16.vec(n as u32), v))];
    }
    [0..n / 2, n / 2..n]
        .map(|lanes| {
            let half = g.emit(|e| e.shuffle(v, v, lanes.collect()));
            g.ins(Inst::Cast(CastOp::Sext, Type::I16.vec(n as u32 / 2), half))
        })
        .to_vec()
}

fn factors(g: &mut Gen, a: Value, b: Value, small: Small) -> (Vec<Value>, Vec<Value>) {
    let (large, small) = if small == Small::First { (b, a) } else { (a, b) };
    let (x, y) = (vector(g, large, Type::I8), vector(g, small, Type::I8));
    let most = g.splat_const(Type::I8, g.f.ty(y[0]).lanes(), 127);
    let y: Vec<Value> = y.into_iter().map(|y| g.ins(Inst::Bin(BinOp::And, y, most))).collect();
    let [x, y] = [x, y].map(|v| v.into_iter().flat_map(|v| halves(g, v)).collect());
    (x, y)
}

fn holds(pl: &mut Planner, v: Value, lane: Type, signed: bool) -> bool {
    let r = pl.s.range(v, signed);
    let bits = lane.scalar_bits();
    if signed { r.0 >= -(1i128 << (bits - 1)) && r.1 < 1i128 << (bits - 1) } else { r.1 < 1i128 << bits }
}

fn exact(pl: &mut Planner, p: &Plan, v: Value, lane: Type, depth: u32, found: &mut FxHashMap<Value, Slim>) -> Option<u32> {
    use BinOp::*;
    let whole = lane.scalar_bits();
    if !pl.inside(v) || pl.function().as_iconst(v).is_some() {
        return Some(whole);
    }
    if let Some(s) = found.get(&v) {
        return Some(s.exact);
    }
    if depth == 0 || p.slim.get(&v).is_some_and(|s| s.lane != lane) {
        return None;
    }
    let f = pl.function();
    if p.polys.contains_key(&v) {
        found.insert(v, Slim { lane, exact: whole });
        return Some(whole);
    }
    if idiom(f, p, v, lane).is_some() {
        found.insert(v, Slim { lane, exact: whole });
        return Some(whole);
    }
    let small = |c: Value| f.as_iconst(c).filter(|k| (0..whole as i64).contains(k));
    let op = match f.def_inst(v)? {
        Inst::Ck(o, a, b) if !p.flagged.iter().any(|i| f.insts[*i].first == v) => Inst::Bin(o.wrapping(), a, b),
        op => op,
    };
    if lane == Type::I8 && matches!(op, Inst::Bin(Mul | Shl | LShr | AShr | UDiv | URem | SDiv | SRem, ..)) {
        return None;
    }
    let mut part = |pl: &mut Planner, x: Value| exact(pl, p, x, lane, depth - 1, found);
    let mut full = |pl: &mut Planner, x: Value, signed: bool| (holds(pl, x, lane, signed) && part(pl, x)? == whole).then_some(whole);
    let exact = match op {
        _ if p.minmax.contains_key(&v) => {
            let (o, a, b) = p.minmax[&v];
            let signed = matches!(o, SMin | SMax);
            full(pl, a, signed)?.min(full(pl, b, signed)?)
        }
        Inst::Cast(CastOp::Zext | CastOp::Sext, _, a) if f.ty(a) != Type::B1 && f.ty(a).scalar_bits() <= whole => whole,
        Inst::Bin(o @ (SMin | SMax | UMin | UMax), a, b) => {
            let signed = matches!(o, SMin | SMax);
            full(pl, a, signed)?.min(full(pl, b, signed)?)
        }
        Inst::Bin(o @ (UDiv | URem | SDiv | SRem), a, c) => {
            let signed = matches!(o, SDiv | SRem);
            if !holds(pl, c, lane, signed) || !divide::by_known(f, o, c, lane) {
                return None;
            }
            full(pl, a, signed)?
        }
        Inst::Un(UnOp::Abs, a) => full(pl, a, true)?,
        Inst::Bin(Add | Sub | Mul | And | Or | Xor, a, b) | Inst::Select(_, a, b) => part(pl, a)?.min(part(pl, b)?),
        Inst::Bin(Shl, a, c) if small(c).is_some() => part(pl, a)?,
        Inst::Bin(o @ (LShr | AShr), a, c) => {
            let by = small(c)? as u32;
            let right = part(pl, a)?;
            if right == whole && holds(pl, a, lane, o == AShr) { whole } else { right.checked_sub(by)? }
        }
        Inst::Un(UnOp::Neg | UnOp::Not, a) => part(pl, a)?,
        _ => return None,
    };
    found.insert(v, Slim { lane, exact });
    Some(exact)
}

pub(super) fn vector(g: &mut Gen, v: Value, lane: Type) -> Vec<Value> {
    if let Some(parts) = g.slim.get(&(v, lane)) {
        return parts.clone();
    }
    let parts = build(g, v, lane);
    g.slim.insert((v, lane), parts.clone());
    parts
}

fn build(g: &mut Gen, v: Value, lane: Type) -> Vec<Value> {
    let (count, lanes) = g.split(lane.scalar_bytes());
    if let Some(c) = g.f.as_iconst(v) {
        return vec![g.splat_const(lane, lanes, c); count as usize];
    }
    if !g.inside(v) {
        let low = g.hoisted(|g| g.ins(Inst::Cast(CastOp::Trunc, lane, v)));
        return vec![g.splat(low, lanes); count as usize];
    }
    let zip = |g: &mut Gen, o: BinOp, a: Value, b: Value| {
        let (x, y) = (vector(g, a, lane), vector(g, b, lane));
        x.into_iter().zip(y).map(|(x, y)| g.ins(Inst::Bin(o, x, y))).collect::<Vec<_>>()
    };
    if let Some((what, a, b)) = idiom(g.f, g.p, v, lane) {
        let (x, y) = (g.vec(a), g.vec(b));
        let one = g.splat_const(lane, lanes, 1);
        return x
            .into_iter()
            .zip(y)
            .map(|(x, y)| match what {
                Idiom::AddSat => g.ins(Inst::Bin(BinOp::UAddSat, x, y)),
                Idiom::SubSat => g.ins(Inst::Bin(BinOp::USubSat, x, y)),
                Idiom::Mean => {
                    let (all, odd) = (g.ins(Inst::Bin(BinOp::Or, x, y)), g.ins(Inst::Bin(BinOp::Xor, x, y)));
                    let half = g.ins(Inst::Bin(BinOp::LShr, odd, one));
                    g.ins(Inst::Bin(BinOp::Sub, all, half))
                }
            })
            .collect();
    }
    if let Some(&(o, a, b)) = g.p.minmax.get(&v) {
        return zip(g, o, a, b);
    }
    if g.p.polys.contains_key(&v) {
        return g.vector_iv(v, lane);
    }
    match g.f.def_inst(v).unwrap() {
        Inst::Cast(o, _, a) => {
            let x = g.vec(a);
            g.resize_int(x, lane, o == CastOp::Sext)
        }
        Inst::Bin(o, a, c) if o.is_div() => {
            let d = g.f.as_iconst(c).unwrap();
            let most = g.p.dividends.get(&a).copied();
            vector(g, a, lane).into_iter().map(|x| divide::by_constant(g, o, x, d, most)).collect()
        }
        Inst::Bin(o, a, b) => zip(g, o, a, b),
        Inst::Ck(o, a, b) => zip(g, o.wrapping(), a, b),
        Inst::Un(o, a) => vector(g, a, lane).into_iter().map(|x| g.ins(Inst::Un(o, x))).collect(),
        Inst::Select(c, a, b) => {
            let (x, y) = (vector(g, a, lane), vector(g, b, lane));
            let m = g.mask(c, lane.scalar_bytes());
            (0..x.len()).map(|j| g.ins(Inst::Select(m[j], x[j], y[j]))).collect()
        }
        op => unreachable!("{op:?} in narrow lanes"),
    }
}
