use dream_base::FxHashMap;
use dream_ir::build::Builder;
use dream_ir::*;

const DEPTH: u32 = 4;

pub fn narrow(f: &Function) -> Option<Function> {
    let mut found: FxHashMap<InstId, (Value, Value)> = FxHashMap::default();
    for b in f.blocks.iter() {
        for &i in &b.insts {
            let Inst::Bin(BinOp::Mul, x, y) = f.insts[i].op else { continue };
            if f.ty(x).bytes() == 16
                && let Some(pair) = [(x, y), (y, x)].into_iter().find(|p| fits(f, p.0, p.1))
            {
                found.insert(i, pair);
            }
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut f = f.clone();
    let mut whole: FxHashMap<Value, Value> = found.values().map(|p| (p.1, Value::NONE)).collect();
    rebuild(&mut f, |e, i| {
        let (Inst::Splat(ty, s), first) = (e.f.insts[i].op, e.f.insts[i].first) else { return };
        if whole.contains_key(&first) {
            let lane = lane_of(ty.scalar_bytes() / 2);
            let s = e.cast(CastOp::Trunc, lane, s);
            whole.insert(first, e.ins(Inst::Splat(lane.vec(16 / lane.bytes()), s)));
        }
    });
    rebuild(&mut f, |e, i| {
        let Some((x, y)) = found.get(&i) else { return };
        let Some(Inst::Cast(o, to, n)) = e.f.def_inst(*x) else { unreachable!() };
        let first: Vec<u8> = (0..e.f.ty(n).lanes() as u8).collect();
        let first = e.f.consts.push(first.into());
        let part = e.ins(Inst::Shuffle(whole[y], whole[y], first));
        let wide = e.cast(o, to, part);
        e.f.insts[i].op = Inst::Bin(BinOp::Mul, *x, wide);
    });
    Some(f)
}

pub fn rebuild(f: &mut Function, mut change: impl FnMut(&mut Builder, InstId)) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let insts = std::mem::take(&mut f.blocks[b].insts);
        let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
        let mut e = Builder::at(f, b);
        for i in insts {
            e.span = e.f.spans[i];
            let splat = matches!(e.f.insts[i].op, Inst::Splat(..));
            if splat {
                e.f.blocks[b].insts.push(i);
            }
            change(&mut e, i);
            if !splat {
                e.f.blocks[b].insts.push(i);
            }
        }
        f.blocks[b].term = term;
    }
}

fn lane_of(bytes: u32) -> Type {
    match bytes {
        1 => Type::I8,
        2 => Type::I16,
        _ => Type::I32,
    }
}
fn fits(f: &Function, x: Value, y: Value) -> bool {
    let Some(Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), to, n)) = f.def_inst(x) else { return false };
    let Some(Inst::Splat(_, s)) = f.def_inst(y) else { return false };
    let bits = f.ty(n).scalar_bits();
    f.ty(n).scalar() != Type::B1 && 2 * bits == to.scalar_bits() && f.as_iconst(s).is_none() && most(f, s, DEPTH) <= every_bit(bits) >> (o == CastOp::Sext) as u32
}
fn every_bit(bits: u32) -> u64 {
    u64::MAX >> (64 - bits)
}
fn most(f: &Function, v: Value, left: u32) -> u64 {
    let all = every_bit(f.ty(v).scalar_bits());
    let Some(op) = f.def_inst(v).filter(|_| left > 0) else { return all };
    let of = |v: Value| most(f, v, left - 1);
    match op {
        Inst::Iconst(_, k) => k as u64 & all,
        Inst::Cast(CastOp::Zext, _, x) => of(x),
        Inst::Cast(CastOp::Trunc, _, x) if of(x) <= all => of(x),
        Inst::Bin(BinOp::And | BinOp::UMin, x, y) => of(x).min(of(y)),
        Inst::Bin(BinOp::LShr, x, k) => of(x) >> f.as_iconst(k).map_or(0, |k| k as u32 & (f.ty(v).scalar_bits() - 1)),
        Inst::Bin(BinOp::Sub, k, x) => f.as_iconst(k).map(|k| k as u64 & all).filter(|k| of(x) <= *k).unwrap_or(all),
        _ => all,
    }
}
