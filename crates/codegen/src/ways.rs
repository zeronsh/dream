use dream_ir::build::Builder;
use dream_ir::*;

const DEPTH: usize = 4;

#[derive(Clone, Copy)]
struct Pair {
    x: Value,
    y: Value,
    signed: Option<bool>,
}

fn truth(f: &Function, c: Value, pair: &mut Option<Pair>) -> Option<[bool; 3]> {
    let Some(Inst::Cmp(k, a, b)) = f.def_inst(c) else { return None };
    if f.ty(a).is_vector() {
        return None;
    }
    let p = pair.get_or_insert(Pair { x: a, y: b, signed: None });
    let turned = match (a, b) {
        (a, b) if (a, b) == (p.x, p.y) => false,
        (a, b) if (a, b) == (p.y, p.x) => true,
        _ => return None,
    };
    let signed = match k {
        Cc::Eq | Cc::Ne => None,
        Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge => Some(true),
        _ => Some(false),
    };
    if signed.is_some() && p.signed.is_some_and(|s| Some(s) != signed) {
        return None;
    }
    p.signed = p.signed.or(signed);
    let [less, same, more] = match k {
        Cc::Eq => [false, true, false],
        Cc::Ne => [true, false, true],
        Cc::Ult | Cc::Slt => [true, false, false],
        Cc::Ule | Cc::Sle => [true, true, false],
        Cc::Ugt | Cc::Sgt => [false, false, true],
        Cc::Uge | Cc::Sge => [false, true, true],
    };
    Some(if turned { [more, same, less] } else { [less, same, more] })
}

fn ways(f: &Function, v: Value, depth: usize, pair: &mut Option<Pair>) -> Option<[i64; 3]> {
    if let Some(c) = f.as_iconst(v) {
        return Some([c; 3]);
    }
    if depth == 0 {
        return None;
    }
    let each = |a: [i64; 3], b: [i64; 3], of: fn(i64, i64) -> i64| std::array::from_fn(|k| of(a[k], b[k]));
    match f.def_inst(v)? {
        Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), _, c) if f.ty(c) == Type::B1 => Some(truth(f, c, pair)?.map(|yes| if o == CastOp::Zext { yes as i64 } else { -(yes as i64) })),
        Inst::Bin(BinOp::Add, a, b) => Some(each(ways(f, a, depth - 1, pair)?, ways(f, b, depth - 1, pair)?, i64::wrapping_add)),
        Inst::Bin(BinOp::Sub, a, b) => Some(each(ways(f, a, depth - 1, pair)?, ways(f, b, depth - 1, pair)?, i64::wrapping_sub)),
        Inst::Select(c, a, b) => {
            let c = truth(f, c, pair)?;
            let (a, b) = (ways(f, a, depth - 1, pair)?, ways(f, b, depth - 1, pair)?);
            Some(std::array::from_fn(|k| if c[k] { a[k] } else { b[k] }))
        }
        _ => None,
    }
}

struct Three {
    from: i64,
    x: Value,
    y: Value,
    signed: bool,
}

fn three(f: &Function, i: InstId) -> Option<Three> {
    let r = f.insts[i].first;
    let Inst::Select(_, a, b) = f.insts[i].op else { return None };
    let ty = f.ty(r);
    if !ty.is_int() || ty.is_vector() || ty == Type::B1 || f.as_iconst(a).is_some() && matches!(f.def_inst(b), Some(Inst::Cast(CastOp::Zext, ..))) {
        return None;
    }
    let mut pair = None;
    let bits = 64 - ty.scalar_bits();
    let found = ways(f, r, DEPTH, &mut pair)?.map(|k| k << bits >> bits);
    let Pair { x, y, signed } = pair?;
    let signed = signed?;
    match found {
        [0, 1, 2] | [-1, 0, 1] => Some(Three { from: found[0], x, y, signed }),
        [2, 1, 0] | [1, 0, -1] => Some(Three { from: found[2], x: y, y: x, signed }),
        _ => None,
    }
}

pub fn of_comparing(f: &Function) -> Option<Function> {
    let mut new: Option<Function> = None;
    for b in f.blocks.ids() {
        for (k, &i) in f.blocks[b].insts.iter().enumerate() {
            let Some(Three { from, x, y, signed }) = three(f, i) else { continue };
            let at = new.as_ref().map_or(k, |n| n.blocks[b].insts.iter().position(|j| *j == i).unwrap());
            let mut e = Builder::at(new.get_or_insert_with(|| f.clone()), b);
            let rest = e.f.blocks[b].insts.split_off(at);
            let ty = e.f.ty(e.f.insts[i].first);
            let more = e.ins(Inst::Cmp(if signed { Cc::Sgt } else { Cc::Ugt }, x, y));
            let more = e.cast(CastOp::Zext, ty, more);
            e.f.insts[i].op = if from == 0 {
                let least = e.ins(Inst::Cmp(if signed { Cc::Sge } else { Cc::Uge }, x, y));
                let least = e.cast(CastOp::Zext, ty, least);
                Inst::Bin(BinOp::Add, more, least)
            } else {
                let less = e.ins(Inst::Cmp(if signed { Cc::Slt } else { Cc::Ult }, x, y));
                let below = e.iconst(ty, -1);
                Inst::Select(less, below, more)
            };
            e.f.blocks[b].insts.extend(rest);
        }
    }
    new
}
