use crate::sem;
use crate::val::*;
use crate::wide;
use dream_ir::*;

pub fn eval(f: &Function, op: &Inst, ty: Type, get: impl Fn(Value) -> Val) -> Res<(Val, Val)> {
    use Inst::*;
    let mut second = Val::new(Type::B1, 0);
    let first = match *op {
        Iconst(ty, v) => Val::new(ty, v as u64 & sem::mask(ty.scalar_bits())),
        Fconst(ty, b) => Val::new(ty, b & sem::mask(ty.scalar_bits())),
        Vconst(ty, c) => Val::from_bytes(ty, &f.consts[c]),
        Bin(op, a, b) => bin(op, get(a), get(b))?,
        Un(op, a) => un(op, get(a)),
        Cast(op, ty, a) => cast(op, ty, get(a)),
        Cmp(cc, a, b) => cmp(cc, ty, get(a), get(b)),
        Fcmp(cc, a, b) => fcmp(cc, ty, get(a), get(b)),
        Select(c, a, b) => select(get(c), get(a), get(b))?,
        Fma(a, b, c) => {
            let (a, b, c) = (get(a), get(b), get(c));
            Val::build(ty, |i| (sem::fma(ty, a.lane(i), b.lane(i), c.lane(i)), whole(ty, a.lane_undef(i) | b.lane_undef(i) | c.lane_undef(i))))
        }
        Ck(op, a, b) => {
            let (a, b) = (get(a), get(b));
            if a.is_undef() || b.is_undef() {
                return ub("checked arithmetic on an uninitialized value");
            }
            let (v, o) = sem::ovf(op, ty.scalar_bits(), a.w[0], b.w[0]);
            if o {
                return Err(Stop::Trap(TrapCode::Overflow));
            }
            Val::new(ty, v)
        }
        Ovf(op, a, b) => {
            let (a, b) = (get(a), get(b));
            let u = a.is_undef() || b.is_undef();
            let (v, o) = sem::ovf(op, ty.scalar_bits(), a.w[0], b.w[0]);
            second = if u { Val::uninit(Type::B1) } else { Val::b1(o) };
            Val::build(ty, |_| (v, sem::bin_undef(op.wrapping(), ty, a.w[0], a.undef[0], b.w[0], b.undef[0])))
        }
        MulWide(s, a, b) => {
            let (a, b) = (get(a), get(b));
            let (lo, hi) = sem::mul_wide(s, a.w[0], b.w[0]);
            let u = a.is_undef() || b.is_undef();
            second = if u { Val::uninit(Type::I64) } else { Val::i64(hi as i64) };
            Val::build(ty, |_| (lo, sem::bin_undef(BinOp::Mul, ty, a.w[0], a.undef[0], b.w[0], b.undef[0])))
        }
        Carry(subtracts, a, b, c) => {
            let (a, b, c) = (get(a), get(b), get(c));
            let (v, out) = sem::carry(subtracts, a.w[0], b.w[0], c.w[0] & 1 != 0);
            let (undef, out_undef) = sem::carry_undef(subtracts, (a.w[0], a.undef[0]), (b.w[0], b.undef[0]), (c.w[0] & 1 != 0, c.undef[0] != 0));
            second = if out_undef { Val::uninit(Type::B1) } else { Val::b1(out) };
            Val::build(ty, |_| (v, undef))
        }
        Addr { base, index, scale, disp } => {
            let mut p = get(base);
            let mut d = disp as i64 as u64;
            if index.is_some() {
                let ix = get(index);
                d = d.wrapping_add(ix.w[0].wrapping_mul(scale as u64));
                if ix.is_undef() {
                    p.undef[0] = u64::MAX;
                }
            }
            offset(p, d as i64)
        }
        Splat(ty, a) => {
            let a = get(a);
            wide::splat(ty, a.w[0], a.undef[0])
        }
        Extract(a, l) => {
            let a = get(a);
            Val::build(ty, |_| (a.lane(l as u32), a.lane_undef(l as u32)))
        }
        Insert(a, x, l) => {
            let (mut a, x) = (get(a), get(x));
            a.set_lane(l as u32, x.w[0]);
            a.set_lane_undef(l as u32, x.undef[0]);
            a
        }
        Shuffle(a, b, c) => {
            let (a, b) = (get(a), get(b));
            let lanes = a.ty.lanes();
            Val::build(ty, |i| {
                let k = f.consts[c][i as usize] as u32;
                if k < lanes { (a.lane(k), a.lane_undef(k)) } else { (b.lane(k - lanes), b.lane_undef(k - lanes)) }
            })
        }
        ShuffleBytes(a, ix) => {
            let (a, ix) = (get(a), get(ix));
            if let Some(v) = wide::shuffle_bytes(ty, &a, &ix) {
                return Ok((v, second));
            }
            Val::build(ty, |i| {
                let (k, u) = (ix.lane(i), ix.lane_undef(i));
                let from = i & !15 | (k & 15) as u32;
                if u != 0 {
                    (0, 0xff)
                } else if k & 0x80 != 0 {
                    (0, 0)
                } else {
                    (a.lane(from), a.lane_undef(from))
                }
            })
        }
        Reduce(op, a) => reduce(op, get(a)),
        Digest(op, a, b) => crate::digest::digest(op, get(a), get(b)),
        Sha(o, a, b, c) => crate::digest::sha(o, get(a), get(b), get(c)),
        BlackBox(a) => get(a),
        _ => return Err(Stop::Unsupported(format!("{op:?} is not a pure operation"))),
    };
    Ok((first, second))
}

#[inline]
fn lane(v: Small) -> (u64, u64) {
    let m = sem::mask(v.ty().scalar_bytes() * 8);
    (v.w & m, v.undef & m)
}

#[inline(always)]
pub fn quick(op: &Inst, ty: Type, first: Value, regs: &mut [Small]) -> Res<bool> {
    use Inst::*;
    if ty.is_vector() {
        return Ok(false);
    }
    let get = |v: Value| regs[v.0 as usize];
    let out = match *op {
        Iconst(ty, v) => Small::new(ty, v as u64 & sem::mask(ty.scalar_bits())),
        Fconst(ty, b) => Small::new(ty, b & sem::mask(ty.scalar_bits())),
        Bin(op, a, b) if !op.is_div() => {
            let (a, b) = (get(a), get(b));
            let ((x, ux), (y, uy)) = (lane(a), lane(b));
            Small::known(a.ty(), sem::bin(op, a.ty(), x, y).unwrap_or(0), if ux | uy == 0 { 0 } else { sem::bin_undef(op, a.ty(), x, ux, y, uy) })
        }
        Un(op, a) if op != UnOp::MoveMask => {
            let a = get(a);
            let (x, u) = lane(a);
            Small::known(a.ty(), sem::un(op, a.ty(), x), sem::un_undef(op, a.ty(), u))
        }
        Cast(op, to, a) => {
            let a = get(a);
            if a.ty().is_vector() {
                return Ok(false);
            }
            if op == CastOp::Bitcast {
                a.typed(to).from_nowhere()
            } else {
                let (x, u) = lane(a);
                if op == CastOp::Exact && x > u32::MAX as u64 {
                    return Ok(false);
                }
                Small::known(to, sem::cast(op, a.ty(), to, x), if u == 0 { 0 } else { sem::cast_undef(op, a.ty(), to, u) })
            }
        }
        Cmp(cc, a, b) => {
            let (a, b) = (get(a), get(b));
            let ((x, ux), (y, uy)) = (lane(a), lane(b));
            let m = sem::mask(ty.scalar_bits());
            Small::known(ty, if sem::cmp(cc, a.ty().scalar_bits(), x, y) { m } else { 0 }, if sem::cmp_undef(cc, a.ty().scalar_bits(), x, ux, y, uy) { m } else { 0 })
        }
        Fcmp(cc, a, b) => {
            let (a, b) = (get(a), get(b));
            let ((x, ux), (y, uy)) = (lane(a), lane(b));
            let m = sem::mask(ty.scalar_bits());
            Small::known(ty, if sem::fcmp(cc, a.ty(), x, y) { m } else { 0 }, whole(ty, ux | uy))
        }
        Select(c, a, b) => {
            let (c, a, b) = (get(c), get(a), get(b));
            if c.ty() != Type::B1 {
                return Ok(false);
            }
            if c.is_undef() {
                let ((x, ux), (y, uy)) = (lane(a), lane(b));
                Small::known(a.ty(), x, ux | uy | (x ^ y))
            } else if c.w != 0 {
                a
            } else {
                b
            }
        }
        Ck(op, a, b) => {
            let (a, b) = (get(a), get(b));
            if a.is_undef() || b.is_undef() {
                return ub("checked arithmetic on an uninitialized value");
            }
            let (v, o) = sem::ovf(op, ty.scalar_bits(), a.w, b.w);
            if o {
                return Err(Stop::Trap(TrapCode::Overflow));
            }
            Small::new(ty, v)
        }
        Ovf(op, a, b) => {
            let (a, b) = (get(a), get(b));
            let (v, o) = sem::ovf(op, ty.scalar_bits(), a.w, b.w);
            let u = (a.is_undef() || b.is_undef()) as u64;
            regs[first.0 as usize + 1] = Small::known(Type::B1, o as u64, u);
            Small::known(ty, v, sem::bin_undef(op.wrapping(), ty, a.w, a.undef, b.w, b.undef))
        }
        Addr { base, index, scale, disp } => {
            let mut p = get(base);
            let mut d = disp as i64 as u64;
            if index.is_some() {
                let ix = get(index);
                d = d.wrapping_add(ix.w.wrapping_mul(scale as u64));
                if ix.is_undef() {
                    p.undef = u64::MAX;
                }
            }
            p.moved(d as i64)
        }
        BlackBox(a) => get(a),
        _ => return Ok(false),
    };
    regs[first.0 as usize] = out;
    Ok(true)
}

pub fn natural(ty: Type) -> u8 {
    ty.bytes().trailing_zeros() as u8
}
pub fn whole(ty: Type, u: u64) -> u64 {
    if u == 0 { 0 } else { sem::mask(ty.scalar_bits()) }
}
pub fn offset(mut p: Val, d: i64) -> Val {
    p.w[0] = p.w[0].wrapping_add(d as u64) & sem::mask(p.ty.scalar_bits());
    p
}

pub fn bin(op: BinOp, a: Val, b: Val) -> Res<Val> {
    let ty = a.ty;
    if op.is_div() {
        for i in 0..ty.lanes() {
            let n = ty.scalar_bits();
            let signed = matches!(op, BinOp::SDiv | BinOp::SRem);
            let maybe_min = a.lane_undef(i) != 0 || a.lane(i) == 1 << (n - 1);
            if b.lane_undef(i) != 0 || b.lane(i) == 0 || signed && maybe_min && b.lane(i) == sem::mask(n) {
                return ub(format!("undefined division: {op} {:?}, {:?}", a, b));
            }
        }
    }
    if ty.is_vector()
        && let Some(v) = wide::bin(op, &a, &b)
    {
        return Ok(v);
    }
    Ok(Val::build(ty, |i| {
        let (x, y) = (a.lane(i), b.lane(i));
        (sem::bin(op, ty, x, y).unwrap_or(0), sem::bin_undef(op, ty, x, a.lane_undef(i), y, b.lane_undef(i)))
    }))
}
pub fn un(op: UnOp, a: Val) -> Val {
    if op == UnOp::MoveMask {
        let top = a.ty.scalar_bits() - 1;
        let bits = |get: &dyn Fn(u32) -> u64| (0..a.ty.lanes()).fold(0, |m, i| m | (get(i) >> top & 1) << i);
        return Val::build(if a.ty.lanes() > 32 { Type::I64 } else { Type::I32 }, |_| (bits(&|i| a.lane(i)), bits(&|i| a.lane_undef(i))));
    }
    Val::build(a.ty, |i| (sem::un(op, a.ty, a.lane(i)), sem::un_undef(op, a.ty, a.lane_undef(i))))
}
pub fn cast(op: CastOp, to: Type, a: Val) -> Val {
    if op == CastOp::Bitcast {
        return Val { ty: to, prov: 0, w: a.w, undef: a.undef };
    }
    Val::build(to, |i| (sem::cast(op, a.ty, to, a.lane(i)), sem::cast_undef(op, a.ty, to, a.lane_undef(i))))
}
pub fn cmp(cc: Cc, ty: Type, a: Val, b: Val) -> Val {
    let m = sem::mask(ty.scalar_bits());
    let bits = a.ty.scalar_bits();
    if ty.is_vector()
        && let Some(v) = wide::cmp(cc, ty, &a, &b)
    {
        return v;
    }
    Val::build(ty, |i| {
        let (x, y) = (a.lane(i), b.lane(i));
        let u = sem::cmp_undef(cc, bits, x, a.lane_undef(i), y, b.lane_undef(i));
        (if sem::cmp(cc, bits, x, y) { m } else { 0 }, if u { m } else { 0 })
    })
}
pub fn fcmp(cc: Fcc, ty: Type, a: Val, b: Val) -> Val {
    let m = sem::mask(ty.scalar_bits());
    Val::build(ty, |i| (if sem::fcmp(cc, a.ty, a.lane(i), b.lane(i)) { m } else { 0 }, whole(ty, a.lane_undef(i) | b.lane_undef(i))))
}
fn either(a: &Val, b: &Val, i: u32) -> (u64, u64) {
    (a.lane(i), a.lane_undef(i) | b.lane_undef(i) | (a.lane(i) ^ b.lane(i)))
}
pub fn select(c: Val, a: Val, b: Val) -> Res<Val> {
    if c.ty == Type::B1 {
        if c.is_undef() {
            return Ok(Val::build(a.ty, |i| either(&a, &b, i)));
        }
        return Ok(if c.w[0] != 0 { a } else { b });
    }
    if let Some(v) = wide::select(&c, &a, &b) {
        return Ok(v);
    }
    let m = sem::mask(c.ty.scalar_bits());
    if (0..c.ty.lanes()).any(|i| c.lane_undef(i) == 0 && c.lane(i) != 0 && c.lane(i) != m) {
        return ub("vector select with a mask lane that is neither all ones nor zero");
    }
    Ok(Val::build(a.ty, |i| {
        if c.lane_undef(i) != 0 {
            either(&a, &b, i)
        } else if c.lane(i) != 0 {
            (a.lane(i), a.lane_undef(i))
        } else {
            (b.lane(i), b.lane_undef(i))
        }
    }))
}
pub fn active_lanes(mask: &Val) -> Res<u64> {
    let m = sem::mask(mask.ty.scalar_bits());
    let mut active = 0;
    for i in 0..mask.ty.lanes() {
        match mask.lane(i) {
            _ if mask.lane_undef(i) != 0 => return ub("masked access with an uninitialized mask lane"),
            0 => {}
            x if x == m => active |= 1 << i,
            _ => return ub("masked access with a mask lane that is neither all ones nor zero"),
        }
    }
    Ok(active)
}
pub fn reduce(op: RedOp, a: Val) -> Val {
    let (ty, op) = (a.ty.scalar(), op.bin());
    let mut v: Vec<(u64, u64)> = (0..a.ty.lanes()).map(|i| (a.lane(i), a.lane_undef(i))).collect();
    while v.len() > 1 {
        let h = v.len() / 2;
        v = (0..h).map(|i| (sem::bin(op, ty, v[i].0, v[i + h].0).unwrap(), sem::bin_undef(op, ty, v[i].0, v[i].1, v[i + h].0, v[i + h].1))).collect();
    }
    Val::build(ty, |_| v[0])
}
