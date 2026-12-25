use crate::term::{Arena, K, Op, Sort, T, end_of, int_bounds, int_ty_of};

pub const WRAP_QUOTIENT: u64 = u64::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Rule {
    Trichotomy(T, T),
    IteThen(T),
    IteElse(T),
    DivLow(T),
    DivHigh(T),
    DivNegLow(T),
    DivNegHigh(T),
    DivNonNeg(T),
    DivShrinks(T),
    DivAtMost(T),
    DivOfWholes(T),
    RemDef(T),
    RemSmall(T),
    WrapExact(T),
    WrapDef(T),
    ShlGrows(T),
    ShrLow(T),
    ShrHigh(T),
    ShrBelow(T),
    AndBelow(T, bool),
    OrAbove(T, bool),
    OrBelow(T),
    Joined(T, bool),
    Runs(T),
    RunsAbove(T, T),
    RunFits(T, T, bool),
    XorBelow(T),
    Bit(T, T, u8),
    Masked(T, bool, bool),
    OneFits(T),
    Observe(T, T),
    MkInjective(T, T),
    Parts(T, u32),
    LenSub(T),
    LenRep(T),
    SelStoreSame(T),
    SelStoreOther(T),
    SelSub(T),
    SelCatLeft(T),
    SelCatRight(T),
    SelRep(T),
    SelLit(T, u32),
    SeqExt(T, T),
    CntStore(T),
    CntCat(T),
    CntRep(T),
    CntLit(T),
    CntEmpty(T),
    CntWhole(T),
    CntSingle(T),
    CntJoin(T, T),
    CntSel(T, T),
    CntIdx(T),
    SortedPos(T),
    SortedNeg(T),
    PermPos(T, T),
    PermNeg(T),
    PermLen(T),
    MulPos(T, T),
    MulZero(T, T),
    Factor(T, T, T),
    Scaled(T, T),
    SubSub(T),
    SubWhole(T),
    SubStore(T, bool),
    SubCatLeft(T),
    SubCatRight(T),
    Skolem(T),
    RankInjective(T, T),
}

struct B<'a> {
    ar: &'a mut Arena,
    out: Vec<T>,
}
impl B<'_> {
    fn unless(&mut self, c: T) -> &mut Self {
        let n = self.ar.not(c);
        self.out.push(n);
        self
    }
    fn or(&mut self, c: T) -> &mut Self {
        self.out.push(c);
        self
    }
    fn k(&mut self, k: i128) -> T {
        self.ar.int(k)
    }
    fn when_nonneg(&mut self, x: T) -> &mut Self {
        let z = self.k(0);
        let c = self.ar.le(z, x);
        self.unless(c)
    }
    fn when_neg(&mut self, x: T) -> &mut Self {
        let z = self.k(0);
        let c = self.ar.le(z, x);
        self.or(c)
    }
    fn when_pos(&mut self, x: T) -> &mut Self {
        let z = self.k(1);
        let c = self.ar.le(z, x);
        self.unless(c)
    }
    fn when_le(&mut self, x: T, y: T) -> &mut Self {
        let c = self.ar.le(x, y);
        self.unless(c)
    }
    fn when_lt(&mut self, x: T, y: T) -> &mut Self {
        let c = self.ar.lt(x, y);
        self.unless(c)
    }
    fn le(&mut self, x: T, y: T) -> &mut Self {
        let c = self.ar.le(x, y);
        self.or(c)
    }
    fn eq(&mut self, x: T, y: T) -> &mut Self {
        let c = self.ar.eq(x, y);
        self.or(c)
    }
    fn when_in(&mut self, i: T, s: T) -> &mut Self {
        let n = self.ar.seq_len(s);
        self.when_nonneg(i).when_lt(i, n)
    }
    fn when_slice(&mut self, s: T, lo: T, hi: T) -> &mut Self {
        let n = self.ar.seq_len(s);
        self.when_nonneg(lo).when_le(lo, hi).when_le(hi, n)
    }
    fn bit(&mut self, x: T, j: T) -> T {
        let two = self.k(2);
        let v = self.ar.bit(Op::Shr, x, j);
        self.ar.rem(v, two)
    }
    fn indicator(&mut self, a: T, b: T) -> T {
        let c = self.ar.eq(a, b);
        let (o, z) = (self.k(1), self.k(0));
        self.ar.ite(c, o, z)
    }
}

impl Rule {
    pub fn descends(self) -> bool {
        use Rule::*;
        matches!(self, Observe(..) | SubSub(_) | SubWhole(_) | SubStore(..) | SubCatLeft(_) | SubCatRight(_) | SelStoreSame(_) | SelStoreOther(_) | SelSub(_) | SelCatLeft(_) | SelCatRight(_) | SelRep(_) | SelLit(..) | LenSub(_) | LenRep(_) | CntStore(_) | CntCat(_) | CntRep(_) | CntLit(_))
    }
}

pub fn bit_of(ar: &Arena, t: T) -> Option<(T, T)> {
    let ok = ar.op(t) == Op::Div && ar.as_int(ar.arg(t, 1)) == Some(2) && ar.op(ar.arg(t, 0)) == Op::Shr;
    ok.then(|| (ar.arg(ar.arg(t, 0), 0), ar.arg(ar.arg(t, 0), 1)))
}
pub fn kept_of(ar: &Arena, t: T) -> Option<(T, i128, i128)> {
    if ar.op(t) == Op::Lin {
        let l = ar.lin(t);
        let [(part, by)] = l.v[..] else { return None };
        let (x, at) = part_at(ar, part)?;
        let most = ar.range(x).1;
        return (l.k == 0 && by == 1 << at && most < 1 << 100).then(|| (x, end_of(most) - 1 & !(by - 1), 0));
    }
    if !matches!(ar.op(t), Op::BitAnd | Op::BitOr) {
        return None;
    }
    let (x, k) = (ar.arg(t, 0), ar.as_int(ar.arg(t, 1)).filter(|k| (0..1 << 100).contains(k))?);
    let (least, most) = ar.range(x);
    if ar.op(t) == Op::BitAnd {
        return (least >= 0).then_some((x, k, 0));
    }
    (least >= 0 && most < 1 << 100).then(|| (x, end_of(most) - 1 & !k, k))
}
pub fn left_of(ar: &Arena, u: T) -> Option<(T, T, i128)> {
    if ar.op(u) != Op::Lin || ar.args(u).len() != 2 {
        return None;
    }
    let l = ar.lin(u);
    let (part, by) = *l.v.iter().find(|x| x.1 != 1)?;
    let (left, _) = *l.v.iter().find(|x| x.1 == 1)?;
    let (whole, at) = part_at(ar, part)?;
    (l.k == 0 && by == 1 << at && ar.range(left).0 >= 0).then_some((left, whole, by - 1))
}
pub fn part_at(ar: &Arena, t: T) -> Option<(T, u32)> {
    let d = (ar.op(t) == Op::Div).then(|| ar.as_int(ar.arg(t, 1))).flatten()?;
    (d > 1 && d < 1 << 100 && d.count_ones() == 1 && ar.range(ar.arg(t, 0)).0 >= 0).then(|| (ar.arg(t, 0), d.trailing_zeros()))
}
pub fn ends_of_runs(mask: i128) -> i128 {
    mask ^ mask << 1
}
fn kept_from(ar: &mut Arena, (x, mask, more): (T, i128, i128), from: u32) -> T {
    let mask = mask >> from;
    let mut sum = ar.int(more >> from);
    for at in (0..127).filter(|at| ends_of_runs(mask) >> at & 1 == 1) {
        let end = ar.int(1 << (at + from));
        let part = ar.div(x, end);
        let part = ar.scale(if mask >> at & 1 == 1 { 1 << at } else { -(1 << at) }, part);
        sum = ar.add(sum, part);
    }
    sum
}
pub fn one_shifted(ar: &Arena, u: T) -> bool {
    ar.op(u) == Op::Shl && ar.as_int(ar.arg(u, 0)) == Some(1)
}
pub fn masks_one(ar: &Arena, m: T) -> bool {
    one_shifted(ar, if ar.op(m) == Op::Wrap { ar.arg(m, 0) } else { m })
}
pub fn complement(ar: &Arena, u: T) -> Option<(T, u32)> {
    if ar.op(u) != Op::Lin {
        return None;
    }
    let l = ar.lin(u);
    let full = l.k > 0 && l.k < 1 << 64 && (l.k + 1) & l.k == 0;
    (full && l.v.len() == 1 && l.v[0].1 == -1).then(|| (l.v[0].0, l.k.count_ones()))
}
pub fn bit_parts(ar: &Arena, u: T) -> u8 {
    match ar.op(u) {
        Op::BitOr | Op::BitAnd => 3,
        Op::BitXor => 4,
        Op::Shl if one_shifted(ar, u) => 2,
        _ => complement(ar, u).is_some() as u8,
    }
}

pub fn wrap_quotient(ar: &mut Arena, w: T) -> T {
    let (x, ty) = (ar.arg(w, 0), ar.payload(w));
    ar.app(WRAP_QUOTIENT - ty, &[x], K::MATH)
}

pub fn clause(ar: &mut Arena, r: Rule) -> Vec<T> {
    let mut b = B { ar, out: vec![] };
    match r {
        Rule::Trichotomy(x, y) => {
            let e = b.ar.eq_raw(x, y);
            let (p, q) = (b.ar.lt(x, y), b.ar.lt(y, x));
            b.or(e).or(p).or(q);
        }
        Rule::IteThen(t) => {
            let (c, x) = (b.ar.arg(t, 0), b.ar.arg(t, 1));
            let e = b.ar.eq_raw(t, x);
            b.unless(c).or(e);
        }
        Rule::IteElse(t) => {
            let (c, x) = (b.ar.arg(t, 0), b.ar.arg(t, 2));
            let e = b.ar.eq_raw(t, x);
            b.or(c).or(e);
        }
        Rule::DivLow(q) | Rule::DivHigh(q) | Rule::DivNegLow(q) | Rule::DivNegHigh(q) => {
            let (x, d) = (b.ar.arg(q, 0), b.ar.arg(q, 1));
            let p = b.ar.mul(q, d);
            let d1 = b.ar.add_k(d, -1);
            let up = b.ar.add(p, d1);
            let down = b.ar.sub(p, d1);
            b.when_pos(d);
            match r {
                Rule::DivLow(_) => b.when_nonneg(x).le(p, x),
                Rule::DivHigh(_) => b.when_nonneg(x).le(x, up),
                Rule::DivNegLow(_) => b.when_neg(x).le(x, p),
                _ => b.when_neg(x).le(down, x),
            };
        }
        Rule::DivNonNeg(q) => {
            let (x, d) = (b.ar.arg(q, 0), b.ar.arg(q, 1));
            let z = b.k(0);
            b.when_nonneg(x).when_pos(d).le(z, q);
        }
        Rule::DivShrinks(q) => {
            let (x, d) = (b.ar.arg(q, 0), b.ar.arg(q, 1));
            let two = b.k(2);
            let q1 = b.ar.add_k(q, 1);
            b.when_pos(x).when_le(two, d).le(q1, x);
        }
        Rule::DivAtMost(q) => {
            let (x, d) = (b.ar.arg(q, 0), b.ar.arg(q, 1));
            b.when_nonneg(x).when_pos(d).le(q, x);
        }
        Rule::DivOfWholes(q) => {
            let (x, d) = (b.ar.arg(q, 0), b.ar.arg(q, 1));
            let (many, lin) = (b.ar.as_int(d).unwrap(), b.ar.lin(x));
            for (a, _) in lin.v.iter().filter(|x| x.1 % many != 0) {
                let part = b.ar.div(*a, d);
                let whole = b.ar.scale(many, part);
                let is = b.ar.eq(*a, whole);
                b.unless(is);
            }
            let whole = b.ar.scale(many, q);
            let all = b.ar.add_k(whole, lin.k.rem_euclid(many));
            b.when_nonneg(x).eq(x, all);
        }
        Rule::RemDef(m) => {
            let (x, d) = (b.ar.arg(m, 0), b.ar.arg(m, 1));
            let q = b.ar.div(x, d);
            let p = b.ar.mul(q, d);
            let v = b.ar.sub(x, p);
            let z = b.k(0);
            b.eq(d, z).eq(m, v);
        }
        Rule::RemSmall(m) => {
            let (x, d) = (b.ar.arg(m, 0), b.ar.arg(m, 1));
            b.when_nonneg(x).when_lt(x, d).eq(m, x);
        }
        Rule::WrapExact(w) => {
            let x = b.ar.arg(w, 0);
            let (lo, hi) = int_bounds(int_ty_of(b.ar.payload(w)));
            let (lo, hi) = (b.k(lo), b.k(hi));
            b.when_le(lo, x).when_le(x, hi).eq(w, x);
        }
        Rule::WrapDef(w) => {
            let x = b.ar.arg(w, 0);
            let bits = int_ty_of(b.ar.payload(w)).bits();
            let q = wrap_quotient(b.ar, w);
            let p = b.ar.scale(1 << bits, q);
            let v = b.ar.add(w, p);
            b.eq(x, v);
        }
        Rule::ShlGrows(t) => {
            let (x, n) = (b.ar.arg(t, 0), b.ar.arg(t, 1));
            b.when_nonneg(x).when_nonneg(n).le(x, t);
        }
        Rule::ShrLow(t) | Rule::ShrHigh(t) => {
            let (x, n) = (b.ar.arg(t, 0), b.ar.arg(t, 1));
            match b.ar.as_int(n) {
                Some(n @ 0..=64) => {
                    let p = b.ar.scale(1 << n, t);
                    let up = b.ar.add_k(p, (1 << n) - 1);
                    if matches!(r, Rule::ShrLow(_)) { b.le(p, x) } else { b.le(x, up) };
                }
                _ => {
                    b.or(Arena::TRUE);
                }
            }
        }
        Rule::ShrBelow(t) => {
            let (x, n) = (b.ar.arg(t, 0), b.ar.arg(t, 1));
            b.when_nonneg(x).when_nonneg(n).le(t, x);
        }
        Rule::AndBelow(t, second) => {
            let x = b.ar.arg(t, second as usize);
            b.when_nonneg(x).le(t, x);
        }
        Rule::OrAbove(t, second) => {
            let (x, y) = (b.ar.arg(t, 0), b.ar.arg(t, 1));
            let z = if second { y } else { x };
            b.when_nonneg(x).when_nonneg(y).le(z, t);
        }
        Rule::OrBelow(t) | Rule::XorBelow(t) => {
            let (x, y) = (b.ar.arg(t, 0), b.ar.arg(t, 1));
            let s = b.ar.add(x, y);
            b.when_nonneg(x).when_nonneg(y).le(t, s);
        }
        Rule::Joined(t, second) => {
            let (high, low) = (b.ar.arg(t, second as usize), b.ar.arg(t, !second as usize));
            let Some(end) = b.ar.lowest_bit(high) else { return vec![Arena::TRUE] };
            let (least, most) = b.ar.range(low);
            let fits = least >= 0 && most < end;
            let end = b.k(end);
            let high = if fits && b.ar.op(high) == Op::Wrap {
                let part = b.ar.div(high, end);
                b.ar.mul(end, part)
            } else {
                high
            };
            let both = b.ar.add(high, low);
            b.when_nonneg(low).when_lt(low, end).eq(t, both);
        }
        Rule::Runs(t) => {
            let Some(kept) = kept_of(b.ar, t) else { return vec![Arena::TRUE] };
            let runs = kept_from(b.ar, kept, 0);
            b.eq(t, runs);
        }
        Rule::RunsAbove(t, u) => {
            let Some((x, at)) = part_at(b.ar, t) else { return vec![Arena::TRUE] };
            let (is, kept) = match left_of(b.ar, u) {
                Some((left, whole, mask)) if left == x => (whole, Some((whole, mask, 0))),
                _ => (x, kept_of(b.ar, u)),
            };
            let Some(kept) = kept else { return vec![Arena::TRUE] };
            let runs = kept_from(b.ar, kept, at);
            let same = b.ar.eq_raw(is, u);
            b.unless(same).eq(t, runs);
        }
        Rule::RunFits(low, high, above) => {
            let Some((x, to)) = part_at(b.ar, high) else { return vec![Arena::TRUE] };
            let from = match part_at(b.ar, low) {
                Some((y, from)) if x == y && from < to => from,
                _ if low == x => 0,
                _ => return vec![Arena::TRUE],
            };
            let end = 1 << (to - from);
            let below = b.ar.combine(low, -end, high);
            if above {
                let most = b.k(end - 1);
                b.le(below, most);
            } else {
                let zero = b.k(0);
                b.le(zero, below);
            }
        }
        Rule::Bit(half, u, part) => {
            let Some((w, j)) = bit_of(b.ar, half) else { return vec![Arena::TRUE] };
            let t = b.bit(w, j);
            if w != u {
                let same = b.ar.eq_raw(w, u);
                b.unless(same);
            }
            let (one, zero) = (b.k(1), b.k(0));
            b.when_nonneg(j);
            if let Some((x, width)) = complement(b.ar, u) {
                let (most, bits) = (b.k((1 << width) - 1), b.k(width as i128));
                let v = b.bit(x, j);
                let v = b.ar.sub(one, v);
                b.when_nonneg(x).when_le(x, most).when_lt(j, bits).eq(t, v);
                return b.out;
            }
            let (x, y) = (b.ar.arg(u, 0), b.ar.arg(u, 1));
            if b.ar.op(u) == Op::Shl {
                let here = b.ar.eq(y, j);
                b.when_nonneg(y);
                if part == 0 { b.unless(here).eq(t, one) } else { b.or(here).eq(t, zero) };
                return b.out;
            }
            let (p, q) = (b.bit(x, j), b.bit(y, j));
            let both = b.ar.add(p, q);
            b.when_nonneg(x).when_nonneg(y);
            match (b.ar.op(u), part) {
                (Op::BitOr | Op::BitXor, 0) => b.le(t, both),
                (Op::BitOr, 1) => b.le(p, t),
                (Op::BitOr, _) => b.le(q, t),
                (Op::BitAnd, 0) => {
                    let v = b.ar.sub(both, one);
                    b.le(v, t)
                }
                (Op::BitAnd, 1) => b.le(t, p),
                (Op::BitAnd, _) => b.le(t, q),
                (_, 1) => {
                    let v = b.ar.add(t, both);
                    let two = b.k(2);
                    b.le(v, two)
                }
                (_, 2) => {
                    let v = b.ar.add(t, q);
                    b.le(p, v)
                }
                _ => {
                    let v = b.ar.add(t, p);
                    b.le(q, v)
                }
            };
        }
        Rule::OneFits(w) => {
            let x = b.ar.arg(w, 0);
            let n = b.ar.arg(x, 1);
            let ty = int_ty_of(b.ar.payload(w));
            let bits = b.k(ty.bits() as i128 - ty.signed() as i128);
            b.when_nonneg(n).when_lt(n, bits).eq(w, x);
        }
        Rule::Masked(t, second, set) => {
            let (m, x) = (b.ar.arg(t, second as usize), b.ar.arg(t, !second as usize));
            let wraps = b.ar.op(m) == Op::Wrap;
            let one = if wraps { b.ar.arg(m, 0) } else { m };
            let n = b.ar.arg(one, 1);
            if wraps {
                let ty = int_ty_of(b.ar.payload(m));
                let bits = b.k(ty.bits() as i128 - ty.signed() as i128);
                b.when_lt(n, bits);
            }
            let (v, r) = (b.bit(x, n), b.k(set as i128));
            let is = b.ar.eq(v, r);
            let zero = b.k(0);
            b.when_nonneg(x).when_nonneg(n).unless(is).eq(t, if set { m } else { zero });
        }
        Rule::Observe(o, u) => {
            let x = b.ar.arg(o, 0);
            let mut a = b.ar.args(o).to_vec();
            a[0] = u;
            let v = b.ar.remake(o, &a);
            if !b.ar.comparable(x, u) || !b.ar.comparable(o, v) {
                return vec![Arena::TRUE];
            }
            let e = b.ar.eq_raw(x, u);
            if b.ar.sort(o) == b.ar.sort(v) {
                b.unless(e).eq(o, v);
            } else {
                b.or(Arena::TRUE);
            }
        }
        Rule::MkInjective(x, y) => {
            if !b.ar.comparable(x, y) {
                return vec![Arena::TRUE];
            }
            let e = b.ar.eq_raw(x, y);
            b.unless(e).eq(x, y);
        }
        Rule::Parts(x, variant) => {
            let shape = b.ar.shape(x);
            let n = shape.len() as u32;
            let Some(kinds) = shape.get(variant as usize).cloned() else { return vec![Arena::TRUE] };
            let fields: Vec<T> = kinds.iter().enumerate().map(|(i, k)| b.ar.fld(variant, i as u32, x, *k)).collect();
            let whole = b.ar.mk(variant, n, &fields);
            let (tag, v) = (b.ar.tag(x, n), b.k(variant as i128));
            let here = b.ar.eq(tag, v);
            b.unless(here).eq(x, whole);
        }
        Rule::LenSub(n) => {
            let u = b.ar.arg(n, 0);
            let (s, lo, hi) = (b.ar.arg(u, 0), b.ar.arg(u, 1), b.ar.arg(u, 2));
            let v = b.ar.sub(hi, lo);
            b.when_slice(s, lo, hi).eq(n, v);
        }
        Rule::LenRep(n) => {
            let u = b.ar.arg(n, 0);
            let m = b.ar.arg(u, 1);
            let top = b.k(dream_base::word::longest());
            b.when_nonneg(m).when_le(m, top).eq(n, m);
        }
        Rule::SelStoreSame(o) => {
            let (u, j) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (s, i, v) = (b.ar.arg(u, 0), b.ar.arg(u, 1), b.ar.arg(u, 2));
            let e = b.ar.eq(i, j);
            b.unless(e).when_in(i, s).eq(o, v);
        }
        Rule::SelStoreOther(o) => {
            let (u, j) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (s, i) = (b.ar.arg(u, 0), b.ar.arg(u, 1));
            let w = b.ar.sel(s, j);
            b.eq(i, j).eq(o, w);
        }
        Rule::SelSub(o) => {
            let (u, j) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (s, lo, hi) = (b.ar.arg(u, 0), b.ar.arg(u, 1), b.ar.arg(u, 2));
            let k = b.ar.add(lo, j);
            let w = b.ar.sel(s, k);
            b.when_slice(s, lo, hi).when_nonneg(j).when_lt(k, hi).eq(o, w);
        }
        Rule::SelCatLeft(o) => {
            let (u, j) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let s = b.ar.arg(u, 0);
            let n = b.ar.seq_len(s);
            let w = b.ar.sel(s, j);
            b.when_nonneg(j).when_lt(j, n).eq(o, w);
        }
        Rule::SelCatRight(o) => {
            let (u, j) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (s, t) = (b.ar.arg(u, 0), b.ar.arg(u, 1));
            let n = b.ar.seq_len(s);
            let m = b.ar.seq_len(t);
            let k = b.ar.sub(j, n);
            let w = b.ar.sel(t, k);
            b.when_nonneg(k).when_lt(k, m).eq(o, w);
        }
        Rule::SelRep(o) => {
            let (u, j) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (v, n) = (b.ar.arg(u, 0), b.ar.arg(u, 1));
            let top = b.k(dream_base::word::longest());
            b.when_nonneg(j).when_lt(j, n).when_le(n, top).eq(o, v);
        }
        Rule::SelLit(o, k) => {
            let (u, j) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let k = b.k(k as i128);
            let v = b.ar.sel(u, k);
            let e = b.ar.eq(j, k);
            b.unless(e).eq(o, v);
        }
        Rule::SeqExt(x, y) => {
            let e = b.ar.eq_raw(x, y);
            let (n, m) = (b.ar.seq_len(x), b.ar.seq_len(y));
            let same = b.ar.eq(n, m);
            let d = b.ar.diff(x, y);
            let z = b.k(0);
            let (p, q) = (b.ar.le(z, d), b.ar.lt(d, n));
            let (u, v) = (b.ar.sel(x, d), b.ar.sel(y, d));
            let differ = b.ar.eq(u, v);
            let differ = b.ar.not(differ);
            let all = b.ar.and(&[p, q, differ]);
            b.or(e).unless(same).or(all);
        }
        Rule::CntStore(o) => {
            let (u, w) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (s, i, v) = (b.ar.arg(u, 0), b.ar.arg(u, 1), b.ar.arg(u, 2));
            let old = b.ar.sel(s, i);
            let (minus, plus) = (b.indicator(old, w), b.indicator(v, w));
            let base = b.ar.cnt(s, w);
            let t = b.ar.sub(base, minus);
            let t = b.ar.add(t, plus);
            b.when_in(i, s).eq(o, t);
        }
        Rule::CntCat(o) => {
            let (u, w) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (x, y) = (b.ar.arg(u, 0), b.ar.arg(u, 1));
            let (p, q) = (b.ar.cnt(x, w), b.ar.cnt(y, w));
            let t = b.ar.add(p, q);
            b.eq(o, t);
        }
        Rule::CntRep(o) => {
            let (u, w) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let v = b.ar.arg(u, 0);
            let n = b.ar.seq_len(u);
            let c = b.ar.eq(v, w);
            let z = b.k(0);
            let t = b.ar.ite(c, n, z);
            b.eq(o, t);
        }
        Rule::CntLit(o) => {
            let (u, w) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let mut t = b.k(0);
            for e in b.ar.args(u).to_vec() {
                let i = b.indicator(e, w);
                t = b.ar.add(t, i);
            }
            b.eq(o, t);
        }
        Rule::CntEmpty(o) => {
            let s = b.ar.arg(o, 0);
            let n = b.ar.seq_len(s);
            let z = b.k(0);
            b.when_pos_or(n).eq(o, z);
        }
        Rule::CntWhole(o) => {
            let (u, w) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (s, lo, hi) = (b.ar.arg(u, 0), b.ar.arg(u, 1), b.ar.arg(u, 2));
            let n = b.ar.seq_len(s);
            let z = b.k(0);
            let (p, q) = (b.ar.eq(lo, z), b.ar.eq(hi, n));
            let c = b.ar.cnt(s, w);
            b.unless(p).unless(q).eq(o, c);
        }
        Rule::CntSingle(o) => {
            let (u, w) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (s, lo, hi) = (b.ar.arg(u, 0), b.ar.arg(u, 1), b.ar.arg(u, 2));
            let lo1 = b.ar.add_k(lo, 1);
            let one = b.ar.eq(lo1, hi);
            let e = b.ar.sel(s, lo);
            let i = b.indicator(e, w);
            b.when_slice(s, lo, hi).unless(one).eq(o, i);
        }
        Rule::CntJoin(o, p) => {
            let (u, v, w) = (b.ar.arg(o, 0), b.ar.arg(p, 0), b.ar.arg(o, 1));
            let (s, lo, mid) = (b.ar.arg(u, 0), b.ar.arg(u, 1), b.ar.arg(u, 2));
            let (mid2, hi) = (b.ar.arg(v, 1), b.ar.arg(v, 2));
            if b.ar.arg(v, 0) != s || b.ar.arg(p, 1) != w {
                b.or(Arena::TRUE);
            } else {
                let touch = b.ar.eq(mid, mid2);
                let whole = b.ar.sub_seq(s, lo, hi);
                let c = b.ar.cnt(whole, w);
                let t = b.ar.add(o, p);
                b.unless(touch).when_slice(s, lo, mid).when_slice(s, mid2, hi).eq(c, t);
            }
        }
        Rule::CntSel(s, i) => {
            let e = b.ar.sel(s, i);
            let c = b.ar.cnt(s, e);
            let one = b.k(1);
            b.when_in(i, s).le(one, c);
        }
        Rule::CntIdx(o) => {
            let (s, w) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let i = b.ar.idx(s, w);
            let e = b.ar.sel(s, i);
            let (n, z) = (b.ar.seq_len(s), b.k(0));
            let all = [b.ar.le(z, i), b.ar.lt(i, n), b.ar.eq(e, w)];
            let all = b.ar.and(&all);
            b.when_pos(o).or(all);
        }
        Rule::SortedPos(o) | Rule::SortedNeg(o) => {
            let s = b.ar.arg(o, 0);
            let key = b.ar.payload(o);
            let n = b.ar.seq_len(s);
            let i = b.ar.sym(K::MATH, dream_base::sym::EMPTY);
            let z = b.k(0);
            if matches!(r, Rule::SortedPos(_)) {
                let j = b.ar.sym(K::MATH, dream_base::sym::EMPTY);
                let guard = [b.ar.le(z, i), b.ar.lt(i, j), b.ar.lt(j, n)];
                let guard = b.ar.and(&guard);
                let (x, y) = (b.ar.sel(s, i), b.ar.sel(s, j));
                let (x, y) = (b.ar.rank(key, x), b.ar.rank(key, y));
                let le = b.ar.le(x, y);
                let body = b.ar.implies(guard, le);
                let f = b.ar.forall(&[i, j], body);
                b.unless(o).or(f);
            } else {
                let next = b.ar.add_k(i, 1);
                let guard = [b.ar.le(z, i), b.ar.lt(next, n)];
                let guard = b.ar.and(&guard);
                let (x, y) = (b.ar.sel(s, i), b.ar.sel(s, next));
                let (x, y) = (b.ar.rank(key, x), b.ar.rank(key, y));
                let le = b.ar.le(x, y);
                let body = b.ar.implies(guard, le);
                let f = b.ar.forall(&[i], body);
                b.or(o).unless(f);
            }
        }
        Rule::PermPos(o, w) => {
            let (x, y) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (p, q) = (b.ar.cnt(x, w), b.ar.cnt(y, w));
            b.unless(o).eq(p, q);
        }
        Rule::PermNeg(o) => {
            let (x, y) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let w = b.ar.witness(o);
            let (p, q) = (b.ar.cnt(x, w), b.ar.cnt(y, w));
            let e = b.ar.eq(p, q);
            b.or(o).unless(e);
        }
        Rule::PermLen(o) => {
            let (x, y) = (b.ar.arg(o, 0), b.ar.arg(o, 1));
            let (n, m) = (b.ar.seq_len(x), b.ar.seq_len(y));
            b.unless(o).eq(n, m);
        }
        Rule::MulPos(p, q) => {
            let m = b.ar.mul(p, q);
            let z = b.k(0);
            b.when_nonneg(p).when_nonneg(q).le(z, m);
        }
        Rule::MulZero(p, q) => {
            let m = b.ar.mul(p, q);
            let z = b.k(0);
            let c = b.ar.eq(p, z);
            b.unless(c).eq(m, z);
        }
        Rule::Factor(m, s, t) => {
            let mut rest = if b.ar.op(m) == Op::Mul { b.ar.args(m).to_vec() } else { vec![m] };
            let parts = if b.ar.op(s) == Op::Mul { b.ar.args(s).to_vec() } else { vec![s] };
            for p in parts {
                match rest.iter().position(|r| *r == p) {
                    Some(i) => {
                        rest.remove(i);
                    }
                    None => return vec![Arena::TRUE],
                }
            }
            let product = rest.iter().fold(t, |x, y| b.ar.mul(x, *y));
            let c = b.ar.eq(s, t);
            b.unless(c).eq(m, product);
        }
        Rule::Scaled(e, q) => {
            let (x, y) = (b.ar.arg(e, 0), b.ar.arg(e, 1));
            let (left, right) = (b.ar.mul(x, q), b.ar.mul(y, q));
            b.unless(e).eq(left, right);
        }
        Rule::SubSub(t) => {
            let (inner, lo, hi) = (b.ar.arg(t, 0), b.ar.arg(t, 1), b.ar.arg(t, 2));
            let (s, a, z) = (b.ar.arg(inner, 0), b.ar.arg(inner, 1), b.ar.arg(inner, 2));
            let n = b.ar.sub(z, a);
            let (from, to) = (b.ar.add(a, lo), b.ar.add(a, hi));
            let r = b.ar.sub_seq(s, from, to);
            b.when_slice(s, a, z).when_nonneg(lo).when_le(lo, hi).when_le(hi, n).eq(t, r);
        }
        Rule::SubWhole(t) => {
            let (s, lo, hi) = (b.ar.arg(t, 0), b.ar.arg(t, 1), b.ar.arg(t, 2));
            let (z, n) = (b.k(0), b.ar.seq_len(s));
            let (first, last) = (b.ar.eq(lo, z), b.ar.eq(hi, n));
            b.unless(first).unless(last).eq(t, s);
        }
        Rule::SubStore(t, below) => {
            let (st, lo, hi) = (b.ar.arg(t, 0), b.ar.arg(t, 1), b.ar.arg(t, 2));
            let (s, i) = (b.ar.arg(st, 0), b.ar.arg(st, 1));
            let r = b.ar.sub_seq(s, lo, hi);
            b.when_slice(s, lo, hi);
            if below { b.when_lt(i, lo) } else { b.when_le(hi, i) }.eq(t, r);
        }
        Rule::SubCatLeft(t) => {
            let (cat, lo, hi) = (b.ar.arg(t, 0), b.ar.arg(t, 1), b.ar.arg(t, 2));
            let s = b.ar.arg(cat, 0);
            let r = b.ar.sub_seq(s, lo, hi);
            b.when_slice(s, lo, hi).eq(t, r);
        }
        Rule::SubCatRight(t) => {
            let (cat, lo, hi) = (b.ar.arg(t, 0), b.ar.arg(t, 1), b.ar.arg(t, 2));
            let (s, u) = (b.ar.arg(cat, 0), b.ar.arg(cat, 1));
            let (n, m) = (b.ar.seq_len(s), b.ar.seq_len_valid(s));
            let known = b.ar.eq(n, m);
            let (from, to) = (b.ar.sub(lo, m), b.ar.sub(hi, m));
            let r = b.ar.sub_seq(u, from, to);
            b.unless(known).when_slice(u, from, to).eq(t, r);
        }
        Rule::Skolem(f) => {
            let (_, n) = b.ar.forall_shape(f);
            let ws: Vec<T> = (0..n).map(|i| b.ar.choice(f, i)).collect();
            let body = b.ar.instantiate(f, &ws);
            b.or(f).unless(body);
        }
        Rule::RankInjective(x, y) => {
            let (p, q) = (b.ar.arg(x, 0), b.ar.arg(y, 0));
            if b.ar.payload(x) & 1 == 0 || b.ar.payload(x) != b.ar.payload(y) || b.ar.sort(p) != Sort::Val {
                b.or(Arena::TRUE);
            } else {
                let c = b.ar.eq(x, y);
                b.unless(c).eq(p, q);
            }
        }
    }
    b.out
}

impl B<'_> {
    fn when_pos_or(&mut self, n: T) -> &mut Self {
        let one = self.k(1);
        let c = self.ar.le(one, n);
        self.or(c)
    }
}

pub fn definition(ar: &mut Arena, t: T) -> Vec<Vec<T>> {
    let nt = ar.not(t);
    let a = ar.args(t).to_vec();
    let mut out = vec![];
    match ar.op(t) {
        Op::True => out.push(vec![t]),
        Op::False => out.push(vec![nt]),
        Op::And => {
            let mut last = vec![t];
            for x in a {
                out.push(vec![nt, x]);
                last.push(ar.not(x));
            }
            out.push(last);
        }
        Op::Or => {
            let mut last = vec![nt];
            for &x in &a {
                let n = ar.not(x);
                out.push(vec![t, n]);
            }
            last.extend(a);
            out.push(last);
        }
        Op::Iff => {
            let (x, y) = (a[0], a[1]);
            let (nx, ny) = (ar.not(x), ar.not(y));
            out.extend([vec![nt, nx, y], vec![nt, x, ny], vec![t, x, y], vec![t, nx, ny]]);
        }
        Op::Ite => {
            let (c, x, y) = (a[0], a[1], a[2]);
            let (nc, nx, ny) = (ar.not(c), ar.not(x), ar.not(y));
            out.extend([vec![nc, nt, x], vec![nc, t, nx], vec![c, nt, y], vec![c, t, ny]]);
        }
        _ => {}
    }
    out
}
