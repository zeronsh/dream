use super::divide;
use super::r#gen::Gen;
use super::plan::{Plan, Planner};
use dream_base::FxHashMap;
use dream_ir::*;

const DEPTH: u32 = 16;

#[derive(Clone, Copy)]
pub struct Slim {
    pub lane: Type,
    exact: u32,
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
            vector(g, a, lane).into_iter().map(|x| divide::by_constant(g, o, x, d)).collect()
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
