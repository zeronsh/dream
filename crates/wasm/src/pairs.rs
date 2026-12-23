use crate::lanes::uniform;
use dream_ir::{BinOp, CastOp, Function, Inst, Type, Value};

const BYTES: Type = Type::I8.vec(16);
const HALVES: Type = Type::I16.vec(8);
const WORDS: Type = Type::I32.vec(4);

pub fn join_products(f: &mut Function, relaxed: bool) {
    if !f.insts.iter().any(|i| matches!(i.op, Inst::Bin(BinOp::SMulHi, a, _) if f.ty(a) == HALVES)) {
        return;
    }
    for b in f.blocks.ids() {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            if let Some((x, y)) = sum_of_products(f, &f.insts[i].op) {
                f.insts[i].op = Inst::Bin(BinOp::Mul, x, y);
            } else if relaxed && let Some((x, y, more)) = sum_of_bytes(f, &f.insts[i].op) {
                f.insts[i].op = Inst::Fma(x, y, more);
            }
        }
    }
}

fn sum_of_products(f: &Function, op: &Inst) -> Option<(Value, Value)> {
    const LANES: usize = 8;
    let &Inst::Bin(BinOp::Add, a, b) = op else { return None };
    let halves = |v: Value, odd: usize| {
        let Inst::Cast(CastOp::Bitcast, to, x) = f.def_inst(v)? else { return None };
        let Inst::Shuffle(low, high, picks) = f.def_inst(x)? else { return None };
        let picks = &f.consts[picks];
        let is_paired = to == WORDS && picks.len() == LANES && picks.iter().enumerate().all(|(k, p)| *p as usize == k / 2 * 2 + odd + k % 2 * LANES);
        is_paired.then_some((low, high))
    };
    let (low, high) = halves(a, 0)?;
    if halves(b, 1)? != (low, high) {
        return None;
    }
    match (f.def_inst(low)?, f.def_inst(high)?) {
        (Inst::Bin(BinOp::Mul, x, y), Inst::Bin(BinOp::SMulHi, z, w)) if (x, y) == (z, w) && f.ty(x) == HALVES => Some((x, y)),
        _ => None,
    }
}

fn sum_of_bytes(f: &Function, op: &Inst) -> Option<(Value, Value, Value)> {
    let sides = |op: Option<Inst>| match op {
        Some(Inst::Bin(BinOp::Add, a, b)) => Some([(a, b), (b, a)]),
        _ => None,
    };
    sides(Some(*op))?.into_iter().find_map(|(one, both)| {
        sides(f.def_inst(both))?.into_iter().find_map(|(p, q)| {
            let with = |(x, y), more| (x, y, more);
            products_of_bytes(f, p, q).map(|x| with(x, one)).or_else(|| products_of_bytes(f, p, one).map(|x| with(x, q)))
        })
    })
}

fn products_of_bytes(f: &Function, a: Value, b: Value) -> Option<(Value, Value)> {
    let every_other = |v: Value, from: u8| match f.def_inst(v)? {
        Inst::Shuffle(low, high, picks) if f.ty(low) == WORDS && f.consts[picks].iter().copied().eq((from..8).step_by(2)) => Some((low, high)),
        _ => None,
    };
    let (low, high) = every_other(a, 0).or_else(|| every_other(b, 0))?;
    if every_other(b, 1).or_else(|| every_other(a, 1)) != Some((low, high)) {
        return None;
    }
    let of_pairs = |v: Value| match f.def_inst(v)? {
        Inst::Bin(BinOp::Mul, x, y) if f.ty(v) == WORDS && f.ty(x) == HALVES => Some((x, y)),
        _ => None,
    };
    let half = |v: Value, from: u8| {
        let Inst::Cast(CastOp::Sext | CastOp::Zext, _, x) = f.def_inst(v)? else { return None };
        let Inst::Shuffle(all, _, picks) = f.def_inst(x)? else { return None };
        let is_half = f.ty(all) == BYTES && f.consts[picks].iter().copied().eq(from..from + 8);
        let is_signed = matches!(f.def_inst(v), Some(Inst::Cast(CastOp::Sext, ..))) || is_small(f, all);
        (is_half && is_signed).then_some(all)
    };
    let ((x, y), (z, w)) = (of_pairs(low)?, of_pairs(high)?);
    let (x, y) = (half(x, 0).filter(|v| half(z, 8) == Some(*v))?, half(y, 0).filter(|v| half(w, 8) == Some(*v))?);
    let (x, y) = if is_small(f, y) { (x, y) } else { (y, x) };
    is_small(f, y).then_some((x, y))
}

fn is_small(f: &Function, v: Value) -> bool {
    match f.def_inst(v) {
        Some(Inst::Bin(BinOp::And, a, b)) => [a, b].iter().any(|k| matches!(uniform(f, *k), Some(Err(k)) if k & 0x80 == 0)),
        _ => false,
    }
}
