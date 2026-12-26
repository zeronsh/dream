use super::alias::{Alias, Loc, Root};
use super::poly::*;
use super::scev::*;
use dream_ir::cfg::LoopId;
use dream_ir::*;

#[derive(Clone, Copy, Debug)]
pub enum Safe {
    Always,
    Iff(Cc, Poly, Poly, Option<Trip>),
    Both([(Cc, Poly, Poly); 2], Option<Trip>),
    First(Trip),
    AtLeast(Trip),
    Climbing(Climb),
    Unknown,
}

#[derive(Clone, Copy, Debug)]
pub struct Climb {
    pub from: Poly,
    pub start: Poly,
    pub step: Poly,
    pub turns: Poly,
    pub end: Option<(Cc, Poly)>,
}

impl Safe {
    pub fn limit(&self) -> Option<Trip> {
        match self {
            Safe::Iff(_, _, _, t) | Safe::Both(_, t) => *t,
            Safe::First(t) | Safe::AtLeast(t) => Some(*t),
            _ => None,
        }
    }
}

fn steps_of(turns: u64) -> i64 {
    turns.wrapping_sub(1) as i64
}

pub fn last_value(t0: &Poly, d: i64, trip: &Trip) -> Option<Poly> {
    if let Some(k) = trip.known {
        return Some(t0.plus(d.wrapping_mul(steps_of(k))));
    }
    if trip.den != 1 || trip.clamp.is_some() {
        return None;
    }
    t0.add_scaled(&trip.num.plus(-1), d)
}

pub fn covers(s: &mut Scev, alias: &Alias, l: LoopId, first: &Loc, stride: i64, trip: &Trip, bytes: u32) -> Option<Root> {
    if let Some(k) = trip.known {
        if stride.unsigned_abs() as u128 * k as u128 > i64::MAX as u128 {
            return None;
        }
        let last = Loc { addr: first.addr.plus(stride.wrapping_mul(steps_of(k))), ..*first };
        if [first, &last].iter().all(|e| alias.dereferenceable(s.f, e)) {
            return Some(first.root);
        }
    }
    let last = last_value(&first.addr, stride, trip)?;
    let (lo, hi) = if stride >= 0 { (first.addr, last) } else { (last, first.addr) };
    let ptr = s.mapped(l, &lo, &hi, Some((stride.unsigned_abs(), trip)), bytes)?;
    Some(alias.root[ptr])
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
    let sum = (matches!(op, CkOp::UAdd) && ty.scalar_bits() == 64).then(|| growing_sum(s, l, &x, &y, trip)).flatten();
    if let Some(r) = sum {
        return r;
    }
    let real = |c: i64| if signed { c as i128 } else { c as u64 as i128 };
    let (base, c) = match (op.wrapping(), x.as_const(), y.as_const()) {
        (BinOp::Add, _, Some(c)) => (x, real(c)),
        (BinOp::Add, Some(c), _) => (y, real(c)),
        (BinOp::Sub, _, Some(c)) => (x, -real(c)),
        _ => return Safe::Unknown,
    };
    let Some((a0, d)) = base.split_iter(l) else { return Safe::Unknown };
    let Some(d) = d.as_const() else { return Safe::Unknown };
    if d == 0 || !s.n.invariant(l, &a0) || c.unsigned_abs() > 1 << 32 {
        return Safe::Unknown;
    }
    let r = s.poly_range(&a0, signed);
    let start_ok = r.0 + c >= all.0 && r.1 + c <= all.1;
    if let (Some(t), Some(k)) = (trip.and_then(|t| t.known), a0.as_const()) {
        let k = if signed { k as i128 } else { k as u64 as i128 };
        let end = k + d as i128 * (t as i128 - 1);
        if k.min(end) + c.min(0) >= all.0 && k.max(end) + c.max(0) <= all.1 {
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
        let (first, last) = (a0.plus(c as i64), last.plus(c as i64));
        let near = c.unsigned_abs() == 1 || s.prove(l, Cc::Ule, &t.num.plus(-1), &Poly::konst(-1 - c.unsigned_abs() as i64));
        if near && s.prove(l, cc, &last, &a0) || start_ok && s.prove(l, cc, &last, &first) {
            return Safe::Always;
        }
    }
    let may_wrap = !start_ok;
    if d.unsigned_abs() != 1 || may_wrap && (signed || d < 0) {
        return Safe::Unknown;
    }
    let edge = Poly::konst(if d > 0 { all.1 } else { all.0 } as u64 as i64);
    let r0 = a0.plus(c as i64);
    let room = if d > 0 { edge.sub(&r0) } else { r0.sub(&edge) };
    let Some(room) = room else { return Safe::Unknown };
    if may_wrap {
        return Safe::AtLeast(Trip { num: room, den: 1, clamp: Some((Cc::Ule, a0, r0)), known: None });
    }
    let limit = Trip { num: room.plus(1), den: 1, clamp: None, known: room.as_const().map(|c| (c as u64).saturating_add(1)) };
    match trip.and_then(|t| last_value(&a0, d, t)) {
        Some(last) => {
            let cc = match (signed, d > 0) {
                (true, true) => Cc::Sle,
                (false, true) => Cc::Ule,
                (true, false) => Cc::Sge,
                (false, false) => Cc::Uge,
            };
            Safe::Iff(cc, r0, last.plus(c as i64), Some(limit))
        }
        None => Safe::AtLeast(limit),
    }
}

fn growing_sum(s: &mut Scev, l: LoopId, x: &Poly, y: &Poly, trip: Option<&Trip>) -> Option<Safe> {
    if x.as_const().is_some() || y.as_const().is_some() {
        return None;
    }
    let ((a, d), (b, e)) = (x.split_iter(l)?, y.split_iter(l)?);
    if !s.n.invariant(l, &a) || !s.n.invariant(l, &b) {
        return None;
    }
    let (fixed, first) = match (d.as_const(), e.as_const()) {
        (Some(0), Some(1)) => (a, b),
        (Some(1), Some(0)) => (b, a),
        (Some(0), None) => return sum_of_a_climb(s, l, &a, &b, &e, trip?),
        (None, Some(0)) => return sum_of_a_climb(s, l, &b, &a, &d, trip?),
        _ => return None,
    };
    let start = a.add(&b)?;
    let fits = s.prove(l, Cc::Ule, &a, &start);
    let clamp = (!fits).then_some((Cc::Ule, a, start));
    let limit = Trip { num: start.scale(-1), den: 1, clamp, known: None };
    if let Some(last) = trip.and_then(|t| last_value(&start, 1, t))
        && fits
    {
        if s.prove(l, Cc::Ule, &start, &last) {
            return Some(Safe::Always);
        }
        let ascends = |s: &mut Scev| trip.and_then(|t| last_value(&first, 1, t)).is_some_and(|end| s.prove(l, Cc::Ule, &first, &end));
        if ascends(s) || s.prove(l, Cc::Ult, &Poly::konst(0), &fixed) {
            return Some(Safe::Iff(Cc::Ule, start, last, Some(limit)));
        }
    }
    Some(Safe::AtLeast(limit))
}

fn sum_of_a_climb(s: &mut Scev, l: LoopId, fixed: &Poly, first: &Poly, step: &Poly, trip: &Trip) -> Option<Safe> {
    let r = s.poly_range(first, true);
    if r.0 < 0 || r.1 > ROOM {
        return None;
    }
    climb(s, l, *fixed, fixed.add(first)?, step, None, trip)
}

fn climb(s: &mut Scev, l: LoopId, from: Poly, start: Poly, step: &Poly, end: Option<(Cc, Poly)>, trip: &Trip) -> Option<Safe> {
    if step.as_const().is_some() || !s.n.invariant(l, step) {
        return None;
    }
    let turns = match trip.known {
        Some(k) if (1..CLIMB as u64).contains(&k) => Poly::konst(steps_of(k)),
        None if trip.den == 1 && trip.clamp.is_none() => trip.num.plus(-1),
        _ => return None,
    };
    start.add(&step.mul(&turns)?)?;
    Some(Safe::Climbing(Climb { from, start, step: *step, turns, end }))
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
        return if s.prove(l, cc, &px, &py) { Safe::Always } else { Safe::Iff(cc, px, py, None) };
    }
    let t = s.cond_limit(l, cond, truth);
    let otherwise = t.map_or(Safe::Unknown, Safe::First);
    if let (Some(a), Some(b)) = (t.and_then(|t| t.known), trip.and_then(|t| t.known))
        && a > b
    {
        return Safe::Always;
    }
    let (cc, t0, d, n) = {
        let inv = s.n.invariant(l, &px);
        if !inv && !s.n.invariant(l, &py) {
            return otherwise;
        }
        let (cc, v, n) = if inv { (cc.swap(), py, px) } else { (cc, px, py) };
        let Some((a, d)) = v.split_iter(l).filter(|(a, d)| s.n.invariant(l, a) && s.n.invariant(l, d)) else { return otherwise };
        if let Some(r) = trip.and_then(|x| ascending(s, l, cc, &a, &d, &n, x, t)) {
            return r;
        }
        match d.as_const() {
            Some(d) if d < 0 && matches!(cc, Cc::Ult | Cc::Ule) && s.is_checked_step(if inv { y } else { x }, false).0 => {
                return if s.prove(l, cc, &a, &n) { Safe::Always } else { Safe::Iff(cc, a, n, t) };
            }
            Some(d) => (cc, a, d, n),
            None if matches!(cc, Cc::Ult | Cc::Ule) => return trip.and_then(|x| climb(s, l, a, a, &d, Some((cc, n)), x)).unwrap_or(otherwise),
            None => return otherwise,
        }
    };
    if let Some(trip) = trip
        && let Some(last) = last_value(&t0, d, trip)
        && !matches!(cc, Cc::Eq | Cc::Ne)
    {
        let upper = matches!(cc, Cc::Ult | Cc::Ule | Cc::Slt | Cc::Sle);
        let (lo, hi) = if d > 0 { (t0, last) } else { (last, t0) };
        let extreme = if upper { hi } else { lo };
        let whole = trip.known.filter(|k| *k > 0).is_some_and(|k| {
            let (r, all) = (s.poly_range(&t0, signed), full(Type::I64, signed));
            let reach = d as i128 * (k as i128 - 1);
            r.0 + reach >= all.0 && r.1 + reach <= all.1
        });
        if whole || d.unsigned_abs() == 1 && s.prove(l, if signed { Cc::Sle } else { Cc::Ule }, &lo, &hi) {
            let (below, upto) = if signed { (Cc::Slt, Cc::Sle) } else { (Cc::Ult, Cc::Ule) };
            let past = extreme.plus(1);
            let within = cc == below && s.prove(l, upto, &past, &n) && s.prove(l, below, &lo, &past);
            return if within || s.prove(l, cc, &extreme, &n) { Safe::Always } else { Safe::Iff(cc, extreme, n, t) };
        }
    }
    otherwise
}

const ROOM: i128 = 1 << 62;
pub const CLIMB: i64 = 1 << 31;

#[allow(clippy::too_many_arguments)]
fn ascending(s: &mut Scev, l: LoopId, cc: Cc, a: &Poly, d: &Poly, n: &Poly, trip: &Trip, limit: Option<Trip>) -> Option<Safe> {
    if matches!(cc, Cc::Eq | Cc::Ne) {
        return None;
    }
    let steps = match trip.known {
        Some(0) => return None,
        Some(k) => Poly::konst(steps_of(k)),
        None if trip.den == 1 && trip.clamp.is_none() => trip.num.plus(-1),
        None => return None,
    };
    let last = a.add(&d.mul(&steps)?)?;
    let (start, step, count, bound) = (s.poly_range(a, true), s.poly_range(d, true), s.poly_range(&steps, true), s.poly_range(n, true));
    let far = start.1 + step.1.checked_mul(count.1.max(0))?;
    let runs = count.0 >= -1 || (steps.c as i128).abs() <= ROOM && s.prove(l, Cc::Sle, &Poly::konst(steps.c.wrapping_neg()), &steps.plus(steps.c.wrapping_neg()));
    if !runs || step.0 < 0 || start.0 < -ROOM || start.1 > ROOM || far > ROOM {
        return None;
    }
    let lower = matches!(cc, Cc::Ugt | Cc::Uge | Cc::Sgt | Cc::Sge);
    let extreme = if lower { *a } else { last };
    if s.prove(l, cc, &extreme, n) && start.0 >= 0 {
        return Some(Safe::Always);
    }
    if matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge) || start.0 >= 0 {
        return Some(Safe::Iff(cc, extreme, *n, limit));
    }
    (bound.0 >= 0 && !lower).then(|| Safe::Both([(Cc::Sge, *a, Poly::konst(0)), (cc, last, *n)], limit))
}
