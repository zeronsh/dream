use crate::loops::edit::Emit;
use dream_ir::*;

pub type Parts = Vec<Value>;

pub fn regroup(e: &mut Emit, parts: Parts, to: u32) -> Parts {
    let from = e.f.ty(parts[0]).lanes();
    if from > to {
        let piece = |k: u32| (0..to).map(|j| (k * to + j) as u8).collect::<Vec<u8>>();
        return parts.into_iter().flat_map(|p| (0..from / to).map(|k| e.shuffle(p, p, piece(k))).collect::<Parts>()).collect();
    }
    let mut cur = parts;
    let mut l = from;
    while l < to {
        let mask: Vec<u8> = (0..2 * l as u8).collect();
        cur = cur.chunks(2).map(|c| e.shuffle(c[0], c[1], mask.clone())).collect();
        l *= 2;
    }
    cur
}

pub fn repeat(e: &mut Emit, x: Value, lanes: u32) -> Value {
    let l = e.f.ty(x).lanes();
    if l == lanes { x } else { regroup(e, vec![x; (lanes / l) as usize], lanes)[0] }
}

pub fn extend(e: &mut Emit, parts: Parts, to: Type, lanes: u32, signed: bool) -> Parts {
    let op = if signed { CastOp::Sext } else { CastOp::Zext };
    regroup(e, parts, lanes).into_iter().map(|x| e.ins(Inst::Cast(op, to.vec(lanes), x))).collect()
}

pub fn extend_in_steps(e: &mut Emit, parts: Parts, to: Type, lanes: u32, signed: bool) -> Parts {
    let mut cur = parts;
    loop {
        let bytes = 2 * e.f.ty(cur[0]).scalar_bytes();
        let step = lanes * to.scalar_bytes() / bytes;
        if bytes >= to.scalar_bytes() {
            return extend(e, cur, to, lanes, signed);
        }
        let step = step.min(e.f.ty(cur[0]).lanes());
        cur = extend(e, cur, Type::int_of_bytes(bytes), step, signed);
    }
}

pub fn truncate(e: &mut Emit, parts: Parts, to: Type) -> Parts {
    let mut cur = parts;
    let mut b = e.f.ty(cur[0]).scalar_bytes();
    while b > to.scalar_bytes() {
        b /= 2;
        let half = Type::int_of_bytes(b);
        let l = e.f.ty(cur[0]).lanes();
        if cur.len() == 1 {
            cur = vec![e.ins(Inst::Cast(CastOp::Trunc, half.vec(l), cur[0]))];
            continue;
        }
        let wide = half.vec(2 * l);
        let cast: Parts = cur.iter().map(|x| e.ins(Inst::Cast(CastOp::Bitcast, wide, *x))).collect();
        let mask: Vec<u8> = (0..2 * l as u16).map(|j| (2 * j) as u8).collect();
        cur = cast.chunks(2).map(|c| e.shuffle(c[0], c[1], mask.clone())).collect();
    }
    cur
}

pub fn convert(e: &mut Emit, parts: Parts, o: CastOp, to: Type, lanes: u32) -> Parts {
    let common = e.f.ty(parts[0]).lanes().min(lanes);
    let x = regroup(e, parts, common);
    let y = x.into_iter().map(|x| e.ins(Inst::Cast(o, to.vec(common), x))).collect();
    regroup(e, y, lanes)
}

pub fn float_to_narrow_int(e: &mut Emit, parts: Parts, to: Type, ints: u32, signed: bool) -> Parts {
    let bits = to.scalar_bits();
    if parts.iter().all(|x| floats::span(e.f, *x).holds(signed, bits)) {
        let y = convert(e, parts, CastOp::FpToSi, Type::I32, ints);
        return truncate(e, y, to);
    }
    let (lo, hi) = if signed { (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1) } else { (0, (1i64 << bits) - 1) };
    let ty = Type::I32.vec(ints);
    let (lo, hi) = (e.vconst(ty, splat_bytes(Type::I32, ints, lo)), e.vconst(ty, splat_bytes(Type::I32, ints, hi)));
    let y = convert(e, parts, CastOp::FpToSi, Type::I32, ints);
    let y = y.into_iter().map(|x| e.bin(BinOp::SMin, x, hi)).collect::<Parts>();
    let y = y.into_iter().map(|x| e.bin(BinOp::SMax, x, lo)).collect();
    truncate(e, y, to)
}

pub fn splat_bytes(ty: Type, lanes: u32, c: i64) -> Vec<u8> {
    steps_bytes(ty, lanes, c, 0)
}

pub fn steps_bytes(ty: Type, lanes: u32, from: i64, step: i64) -> Vec<u8> {
    (0..lanes as i64).flat_map(|j| from.wrapping_add(j.wrapping_mul(step)).to_le_bytes()[..ty.scalar_bytes() as usize].to_vec()).collect()
}

pub fn collect(e: &mut Emit, each: &[Value]) -> Value {
    collect_in(e, each, 16)
}
pub fn collect_in(e: &mut Emit, each: &[Value], bytes: u32) -> Value {
    let ty = e.f.ty(each[0]);
    let quarter = (bytes / ty.scalar_bytes()).min(each.len() as u32);
    let pieces: Parts = each
        .chunks(quarter as usize)
        .map(|c| {
            let first = e.ins(Inst::Splat(ty.vec(quarter), c[0]));
            c.iter().enumerate().skip(1).fold(first, |acc, (k, x)| e.ins(Inst::Insert(acc, *x, k as u8)))
        })
        .collect();
    regroup(e, pieces, each.len() as u32)[0]
}
