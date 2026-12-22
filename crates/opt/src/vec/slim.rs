use super::divide;
use super::r#gen::Gen;
use super::plan::{Plan, Planner, User};
use dream_base::FxHashMap;
use dream_ir::*;

const DEPTH: u32 = 16;

impl Plan {
    pub fn slim_lane(&self, to: Type, a: Value) -> Option<Type> {
        self.slim.get(&a).copied().filter(|lane| to != Type::B1 && to.scalar_bits() <= lane.scalar_bits())
    }
}

pub fn find(pl: &mut Planner, p: &mut Plan) {
    let f = pl.function();
    let mut roots: Vec<Value> = p.need.iter().copied().filter(|v| matches!(f.def_inst(*v), Some(Inst::Cast(CastOp::Trunc, ..)))).collect();
    roots.sort_unstable();
    for v in roots {
        let Some(Inst::Cast(_, to, a)) = f.def_inst(v) else { continue };
        let from = f.ty(a);
        let lane = if to.scalar_bits() <= 16 { Type::I16 } else { to };
        if to == Type::B1 || lane.scalar_bits() >= from.scalar_bits() || !pl.inside(a) || p.slim.contains_key(&a) {
            continue;
        }
        let mut found = FxHashMap::default();
        if let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, x, c)) = f.def_inst(a)
            && f.as_iconst(c).is_some_and(|c| c >= 0 && c + to.scalar_bits() as i64 <= lane.scalar_bits() as i64)
            && only_cut_to(pl, a, to)
            && fits(pl, p, x, lane, DEPTH, &mut found)
        {
            found.insert(a, lane);
            p.slim.extend(found);
            continue;
        }
        found = FxHashMap::default();
        if fits(pl, p, a, lane, DEPTH, &mut found) {
            p.slim.extend(found);
        }
    }
}

fn only_cut_to(pl: &Planner, v: Value, to: Type) -> bool {
    let f = pl.s.f;
    let cut = |u: &User| matches!(u, User::Inst(i) if matches!(f.insts[*i].op, Inst::Cast(CastOp::Trunc, t, _) if t.scalar_bits() <= to.scalar_bits()));
    pl.users.get(&v).is_some_and(|us| us.iter().all(cut))
}

fn holds(pl: &mut Planner, v: Value, lane: Type, signed: bool) -> bool {
    let r = pl.s.range(v, signed);
    let bits = lane.scalar_bits();
    if signed { r.0 >= -(1i128 << (bits - 1)) && r.1 < 1i128 << (bits - 1) } else { r.1 < 1i128 << bits }
}

fn fits(pl: &mut Planner, p: &Plan, v: Value, lane: Type, depth: u32, found: &mut FxHashMap<Value, Type>) -> bool {
    use BinOp::*;
    if !pl.inside(v) || found.contains_key(&v) || pl.function().as_iconst(v).is_some() {
        return true;
    }
    if depth == 0 || p.polys.contains_key(&v) || p.slim.get(&v).is_some_and(|t| *t != lane) {
        return false;
    }
    let f = pl.function();
    let Some(op) = f.def_inst(v) else { return false };
    let small = |c: Value| f.as_iconst(c).is_some_and(|k| (0..lane.scalar_bits() as i64).contains(&k));
    let op = match op {
        Inst::Ck(o, a, b) if !p.flagged.iter().any(|i| f.insts[*i].first == v) => Inst::Bin(o.wrapping(), a, b),
        op => op,
    };
    let parts: Vec<Value> = match op {
        _ if p.minmax.contains_key(&v) => {
            let (o, a, b) = p.minmax[&v];
            let signed = matches!(o, SMin | SMax);
            if !holds(pl, a, lane, signed) || !holds(pl, b, lane, signed) {
                return false;
            }
            vec![a, b]
        }
        Inst::Cast(CastOp::Zext | CastOp::Sext, _, a) if f.ty(a) != Type::B1 && f.ty(a).scalar_bits() <= lane.scalar_bits() => vec![],
        Inst::Bin(Add | Sub | Mul | And | Or | Xor, a, b) => vec![a, b],
        Inst::Bin(Shl, a, c) if small(c) => vec![a],
        Inst::Bin(LShr, a, c) if small(c) && holds(pl, a, lane, false) => vec![a],
        Inst::Bin(AShr, a, c) if small(c) && holds(pl, a, lane, true) => vec![a],
        Inst::Bin(o @ (SMin | SMax | UMin | UMax), a, b) => {
            let signed = matches!(o, SMin | SMax);
            if !holds(pl, a, lane, signed) || !holds(pl, b, lane, signed) {
                return false;
            }
            vec![a, b]
        }
        Inst::Bin(o @ (UDiv | URem | SDiv | SRem), a, c) => {
            let signed = matches!(o, SDiv | SRem);
            if !holds(pl, a, lane, signed) || !holds(pl, c, lane, signed) || !divide::by_known(f, o, c, lane) {
                return false;
            }
            vec![a]
        }
        Inst::Un(UnOp::Neg | UnOp::Not, a) => vec![a],
        Inst::Un(UnOp::Abs, a) if holds(pl, a, lane, true) => vec![a],
        Inst::Select(_, a, b) => vec![a, b],
        _ => return false,
    };
    found.insert(v, lane);
    parts.into_iter().all(|x| fits(pl, p, x, lane, depth - 1, found))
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
    if let Some(&(o, a, b)) = g.p.minmax.get(&v) {
        return zip(g, o, a, b);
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
