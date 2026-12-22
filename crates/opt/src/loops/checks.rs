use super::poly::*;
use super::scev::*;
use dream_ir::cfg::LoopId;
use dream_ir::*;

#[derive(Clone, Copy, Debug)]
pub enum Safe {
    Always,
    First(Trip),
    Unknown,
}

pub fn last_value(t0: &Poly, d: i64, trip: &Trip) -> Option<Poly> {
    if let Some(k) = trip.known {
        return Some(t0.plus(d.wrapping_mul(k as i64 - 1)));
    }
    if trip.den != 1 || trip.clamp.is_some() {
        return None;
    }
    t0.add_scaled(&trip.num.plus(-1), d)
}

pub fn stays_exact(s: &mut Scev, l: LoopId, a: Value, b: Value, op: CkOp, trip: Option<&Trip>) -> Safe {
    let signed = matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
    let ty = s.f.ty(a);
    let all = full(ty, signed);
    let (ra, rb) = (s.range(a, signed), s.range(b, signed));
    let r = match op.wrapping() {
        BinOp::Add => Some((ra.0 + rb.0, ra.1 + rb.1)),
        BinOp::Sub => Some((ra.0 - rb.1, ra.1 - rb.0)),
        _ => {
            let c = [ra.0.checked_mul(rb.0), ra.0.checked_mul(rb.1), ra.1.checked_mul(rb.0), ra.1.checked_mul(rb.1)];
            if c.iter().all(|x| x.is_some()) {
                let c = c.map(|x| x.unwrap());
                Some((*c.iter().min().unwrap(), *c.iter().max().unwrap()))
            } else {
                None
            }
        }
    };
    if r.is_some_and(|r| r.0 >= all.0 && r.1 <= all.1) {
        return Safe::Always;
    }
    let (x, y) = (s.ext(a, signed), s.ext(b, signed));
    let (base, c) = match (op.wrapping(), x.as_const(), y.as_const()) {
        (BinOp::Add, _, Some(c)) => (x, c as i128),
        (BinOp::Add, Some(c), _) => (y, c as i128),
        (BinOp::Sub, _, Some(c)) => (x, -(c as i128)),
        _ => return Safe::Unknown,
    };
    let c = if !signed && op.wrapping() == BinOp::Add { c as i64 as u64 as i128 } else { c };
    let Some((a0, d)) = base.split_iter(l) else { return Safe::Unknown };
    let Some(d) = d.as_const() else { return Safe::Unknown };
    if d == 0 || !s.n.invariant(l, &a0) || c.unsigned_abs() > 1 << 32 {
        return Safe::Unknown;
    }
    let r = s.poly_range(&a0, signed);
    let start_ok = r.0 + c >= all.0 && r.1 + c <= all.1;
    if let (Some(t), Some(k)) = (trip.and_then(|t| t.known), a0.as_const()) {
        let k = if signed { k as i128 } else { k as u64 as i128 };
        let (first, last) = (k + c, k + c + d as i128 * (t as i128 - 1));
        if first.min(last) >= all.0 && first.max(last) <= all.1 {
            return Safe::Always;
        }
    }
    if ty.scalar_bits() != 64 || (d > 0) != (c > 0) {
        return Safe::Unknown;
    }
    if let Some(t) = trip
        && d.unsigned_abs() == 1
        && let Some(last) = last_value(&a0, d, t)
    {
        let cc = match (signed, d > 0) {
            (true, true) => Cc::Sge,
            (false, true) => Cc::Uge,
            (true, false) => Cc::Sle,
            (false, false) => Cc::Ule,
        };
        if s.prove(l, cc, &last.plus(c as i64), &a0) {
            return Safe::Always;
        }
    }
    if !start_ok || d.unsigned_abs() != 1 {
        return Safe::Unknown;
    }
    let edge = Poly::konst(if d > 0 { all.1 } else { all.0 } as u64 as i64);
    let r0 = a0.plus(c as i64);
    let room = if d > 0 { edge.sub(&r0) } else { r0.sub(&edge) };
    let Some(room) = room else { return Safe::Unknown };
    Safe::First(Trip { num: room.plus(1), den: 1, clamp: None, known: room.as_const().map(|c| (c as u64).saturating_add(1)) })
}

pub fn check_holds(s: &mut Scev, l: LoopId, cond: Value, truth: bool, trip: Option<&Trip>) -> Safe {
    let Some(Inst::Cmp(cc, x, y)) = s.f.def_inst(cond) else { return Safe::Unknown };
    if s.f.ty(x).is_vector() {
        return Safe::Unknown;
    }
    let cc = if truth { cc } else { cc.negate() };
    let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
    let (rx, ry) = (s.range(x, signed), s.range(y, signed));
    let always = match cc {
        Cc::Ult | Cc::Slt => rx.1 < ry.0,
        Cc::Ule | Cc::Sle => rx.1 <= ry.0,
        Cc::Ugt | Cc::Sgt => rx.0 > ry.1,
        Cc::Uge | Cc::Sge => rx.0 >= ry.1,
        _ => false,
    };
    if always {
        return Safe::Always;
    }
    let (px, py) = (s.ext(x, signed), s.ext(y, signed));
    if s.n.invariant(l, &px) && s.n.invariant(l, &py) {
        return if s.prove(l, cc, &px, &py) { Safe::Always } else { Safe::Unknown };
    }
    let Some(t) = s.cond_trip(l, cond, truth) else { return Safe::Unknown };
    if let (Some(a), Some(b)) = (t.known, trip.and_then(|t| t.known))
        && a > b
    {
        return Safe::Always;
    }
    let (cc, t0, d, n) = {
        let inv = s.n.invariant(l, &px);
        let (cc, v, n) = if inv { (cc.swap(), py, px) } else { (cc, px, py) };
        match v.split_iter(l).and_then(|(a, d)| d.as_const().map(|d| (a, d))) {
            Some((a, d)) => (cc, a, d, n),
            None => return Safe::First(t),
        }
    };
    if let Some(trip) = trip
        && let Some(last) = last_value(&t0, d, trip)
        && d.unsigned_abs() == 1
        && !matches!(cc, Cc::Eq | Cc::Ne)
    {
        let upper = matches!(cc, Cc::Ult | Cc::Ule | Cc::Slt | Cc::Sle);
        let (lo, hi) = if d > 0 { (t0, last) } else { (last, t0) };
        let extreme = if upper { hi } else { lo };
        if s.prove(l, if signed { Cc::Sle } else { Cc::Ule }, &lo, &hi) && s.prove(l, cc, &extreme, &n) {
            return Safe::Always;
        }
    }
    Safe::First(t)
}
