use super::fuzz::Rand;
use crate::quick::Quick;
use crate::recall::WAYS;
use crate::smt::rules::WRAP_QUOTIENT;
use crate::smt::{Limits, Solver, Verdict, check::check, sat::Origin};
use crate::term::{Arena, INF, K, NEG_INF, Op, T, int_ty_of};
use dream_base::{FxHashMap, sym};
use dream_thir::IntTy;
use std::cmp::Ordering;

const LIMBS: usize = 8;
const MOST_BITS: u32 = 500;
const TYPES: [IntTy; 10] = [IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64, IntTy::Isize, IntTy::U8, IntTy::U16, IntTy::U32, IntTy::U64, IntTy::Usize];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Wide([u64; LIMBS]);
impl Wide {
    fn of(v: i128) -> Wide {
        let mut w = [(v >> 127) as u64; LIMBS];
        (w[0], w[1]) = (v as u64, (v >> 64) as u64);
        Wide(w)
    }
    fn is_neg(self) -> bool {
        self.0[LIMBS - 1] >> 63 == 1
    }
    fn small(self) -> Option<i128> {
        let v = (self.0[1] as i128) << 64 | self.0[0] as i128;
        (Wide::of(v) == self).then_some(v)
    }
    fn add(self, o: Wide) -> Wide {
        let (mut out, mut carry) = ([0; LIMBS], 0u128);
        for i in 0..LIMBS {
            carry += self.0[i] as u128 + o.0[i] as u128;
            out[i] = carry as u64;
            carry >>= 64;
        }
        Wide(out)
    }
    fn neg(self) -> Wide {
        Wide(self.0.map(|x| !x)).add(Wide::of(1))
    }
    fn abs(self) -> Wide {
        if self.is_neg() { self.neg() } else { self }
    }
    fn bits(self) -> u32 {
        let a = self.abs().0;
        (0..LIMBS).rev().find(|&i| a[i] != 0).map_or(0, |i| i as u32 * 64 + 64 - a[i].leading_zeros())
    }
    fn mul(self, o: Wide) -> Wide {
        let mut out = [0u64; LIMBS];
        for i in 0..LIMBS {
            let mut carry = 0u128;
            for j in 0..LIMBS - i {
                carry += out[i + j] as u128 + self.0[i] as u128 * o.0[j] as u128;
                out[i + j] = carry as u64;
                carry >>= 64;
            }
        }
        Wide(out)
    }
    fn half(self) -> Wide {
        let top = self.0[LIMBS - 1];
        Wide(std::array::from_fn(|i| self.0[i] >> 1 | if i + 1 < LIMBS { self.0[i + 1] << 63 } else { top & 1 << 63 }))
    }
    fn divided(self, o: Wide) -> (Wide, Wide) {
        let (a, b) = (self.abs(), o.abs());
        let (mut q, mut r) = (Wide::of(0), Wide::of(0));
        for i in (0..a.bits()).rev() {
            r = r.add(r).add(Wide::of((a.0[i as usize / 64] >> (i % 64) & 1) as i128));
            q = q.add(q);
            let left = r.add(b.neg());
            if !left.is_neg() {
                (r, q) = (left, q.add(Wide::of(1)));
            }
        }
        (if self.is_neg() == o.is_neg() { q } else { q.neg() }, if self.is_neg() { r.neg() } else { r })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Num {
    Small(i128),
    Large(Wide),
}
use Num::*;
impl Num {
    fn wide(self) -> Wide {
        match self {
            Small(v) => Wide::of(v),
            Large(w) => w,
        }
    }
    fn of(w: Wide) -> Option<Num> {
        (w.bits() < MOST_BITS).then(|| w.small().map_or(Large(w), Small))
    }
    fn add(self, o: Num) -> Option<Num> {
        if let (Small(a), Small(b)) = (self, o)
            && let Some(c) = a.checked_add(b)
        {
            return Some(Small(c));
        }
        Num::of(self.wide().add(o.wide()))
    }
    fn mul(self, o: Num) -> Option<Num> {
        if let (Small(a), Small(b)) = (self, o)
            && let Some(c) = a.checked_mul(b)
        {
            return Some(Small(c));
        }
        let (a, b) = (self.wide(), o.wide());
        (a.bits() + b.bits() < MOST_BITS).then(|| Num::of(a.mul(b)))?
    }
    fn sub(self, o: Num) -> Option<Num> {
        self.add(o.mul(Small(-1))?)
    }
    fn divided(self, o: Num) -> Option<(Num, Num)> {
        if o == Small(0) {
            return None;
        }
        if let (Small(a), Small(b)) = (self, o)
            && let Some(q) = a.checked_div(b)
        {
            return Some((Small(q), Small(a - q * b)));
        }
        let (q, r) = self.wide().divided(o.wide());
        Some((Num::of(q)?, Num::of(r)?))
    }
    fn cmp(self, o: Num) -> Ordering {
        if let (Small(a), Small(b)) = (self, o) {
            return a.cmp(&b);
        }
        let d = self.wide().add(o.wide().neg());
        if d.is_neg() { Ordering::Less } else if d == Wide::of(0) { Ordering::Equal } else { Ordering::Greater }
    }
    fn low(self) -> u64 {
        self.wide().0[0]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val {
    N(Num),
    B(bool),
}
use Val::*;
impl Val {
    fn num(self) -> Num {
        if let N(n) = self { n } else { panic!("{self:?} is no number") }
    }
    fn bool(self) -> bool {
        if let B(b) = self { b } else { panic!("{self:?} is no truth") }
    }
}

fn ends(t: IntTy) -> (i128, i128) {
    match (t.signed(), t.bits()) {
        (false, n) => (0, 2i128.pow(n) - 1),
        (true, n) => (-(2i128.pow(n - 1)), 2i128.pow(n - 1) - 1),
    }
}
fn wrapped(t: IntTy, v: Num) -> i128 {
    let v = v.low();
    match (t.signed(), t.bits()) {
        (false, 8) => v as u8 as i128,
        (false, 16) => v as u16 as i128,
        (false, 32) => v as u32 as i128,
        (false, _) => v as i128,
        (true, 8) => v as i8 as i128,
        (true, 16) => v as i16 as i128,
        (true, 32) => v as i32 as i128,
        (true, _) => v as i64 as i128,
    }
}
fn number(op: Op, a: Num, b: Num) -> Option<Num> {
    let each = |f: fn(u64, u64) -> u64| {
        let (x, y) = (a.wide().0, b.wide().0);
        Num::of(Wide(std::array::from_fn(|i| f(x[i], y[i]))))
    };
    let by = |b: Num| if let Small(n @ 0..=63) = b { Some(n as u32) } else { None };
    match op {
        Op::Mul => a.mul(b),
        Op::Div => a.divided(b).map(|x| x.0),
        Op::Rem => a.divided(b).map(|x| x.1),
        Op::BitAnd => each(|x, y| x & y),
        Op::BitOr => each(|x, y| x | y),
        Op::BitXor => each(|x, y| x ^ y),
        Op::Shl => a.mul(Small(1 << by(b)?)),
        Op::Shr => Num::of((0..by(b)?).fold(a.wide(), |w, _| w.half())),
        _ => None,
    }
}
fn any_is(vs: impl Iterator<Item = Option<Val>>, stop: bool) -> Option<Val> {
    let mut unknown = false;
    for v in vs {
        match v {
            Some(B(b)) if b == stop => return Some(B(stop)),
            None => unknown = true,
            _ => {}
        }
    }
    (!unknown).then_some(B(!stop))
}

struct Reading<'a> {
    ar: &'a Arena,
    of: FxHashMap<T, Option<Val>>,
}
impl Reading<'_> {
    fn read(&mut self, t: T) -> Option<Val> {
        if let Some(v) = self.of.get(&t) {
            return *v;
        }
        let v = self.compute(t);
        self.of.insert(t, v);
        v
    }
    fn compute(&mut self, t: T) -> Option<Val> {
        let ar = self.ar;
        let arg = |i| ar.arg(t, i);
        let zero = Small(0);
        Some(match ar.op(t) {
            Op::True => B(true),
            Op::False => B(false),
            Op::Lin => {
                let mut sum = Small(ar.lin_const(t));
                for (x, c) in ar.args(t).iter().zip(ar.lin_coefs(t)) {
                    sum = sum.add(self.read(*x)?.num().mul(Small(*c))?)?;
                }
                N(sum)
            }
            Op::Big => {
                let [a, c, b] = [0, 1, 2].map(|i| self.read(arg(i)));
                N(a?.num().add(c?.num().mul(b?.num())?)?)
            }
            Op::Mul => {
                let mut all = Small(1);
                for x in ar.args(t) {
                    all = all.mul(self.read(*x)?.num())?;
                }
                N(all)
            }
            Op::Wrap => N(Small(wrapped(int_ty_of(ar.payload(t)), self.read(arg(0))?.num()))),
            Op::App if ar.payload(t) > WRAP_QUOTIENT - 10 => {
                let (ty, x) = (int_ty_of(WRAP_QUOTIENT - ar.payload(t)), self.read(arg(0))?.num());
                N(x.sub(Small(wrapped(ty, x)))?.divided(Small(1 << ty.bits()))?.0)
            }
            Op::Not => B(!self.read(arg(0))?.bool()),
            Op::And | Op::Or => return any_is(ar.args(t).iter().map(|x| self.read(*x)), ar.op(t) == Op::Or),
            Op::Iff => B(self.read(arg(0))? == self.read(arg(1))?),
            Op::Eq => B(self.read(arg(0))? == self.read(arg(1))?),
            Op::Le => B(self.read(arg(0))?.num().cmp(zero).is_le()),
            Op::Ite => return if self.read(arg(0))?.bool() { self.read(arg(1)) } else { self.read(arg(2)) },
            op @ (Op::Div | Op::Rem | Op::BitAnd | Op::BitOr | Op::BitXor | Op::Shl | Op::Shr) => N(number(op, self.read(arg(0))?.num(), self.read(arg(1))?.num())?),
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug)]
enum How {
    Free(usize),
    Is(i128),
    Add,
    Sub,
    Of(Op),
    Fit(IntTy),
    Le,
    Lt,
    Same,
    Not,
    And,
    Or,
    Alike,
    If,
}
#[derive(Clone, Copy)]
struct Made {
    how: How,
    of: [usize; 3],
    t: T,
}
type Model = Vec<Option<Val>>;

struct World {
    ar: Arena,
    r: Rand,
    all: Vec<Made>,
    kinds: Vec<K>,
    ints: Vec<usize>,
    said: Vec<i128>,
}

impl World {
    fn new(seed: u64) -> World {
        let mut w = World { ar: Arena::new(), r: Rand(seed), all: vec![], kinds: vec![], ints: vec![], said: vec![] };
        let small = w.r.below(3) == 0;
        for _ in 0..2 + w.r.below(4) {
            let k = match w.r.below(if small { 4 } else { 14 }) {
                0 | 1 => K::int(IntTy::U8),
                2 | 3 => K::int(IntTy::I8),
                4 => K::MATH,
                5 => [K::CHAR, K::LEN, K::NAT][w.r.below(3) as usize],
                _ => K::int(TYPES[w.r.below(10) as usize]),
            };
            let i = w.free(k);
            w.ints.push(i);
        }
        w.free(K::BOOL);
        w
    }
    fn free(&mut self, k: K) -> usize {
        self.kinds.push(k);
        let t = self.ar.sym(k, sym::EMPTY);
        self.put(How::Free(self.kinds.len() - 1), [0; 3], t)
    }
    fn put(&mut self, how: How, of: [usize; 3], t: T) -> usize {
        self.all.push(Made { how, of, t });
        self.all.len() - 1
    }
    fn make(&mut self, how: How, of: [usize; 3]) -> usize {
        let [a, b, c] = of.map(|i| self.all[i].t);
        let t = match how {
            How::Free(_) => unreachable!(),
            How::Is(k) => self.ar.int(k),
            How::Add => self.ar.add(a, b),
            How::Sub => self.ar.sub(a, b),
            How::Of(Op::Mul) => self.ar.mul(a, b),
            How::Of(Op::Div) => self.ar.div(a, b),
            How::Of(Op::Rem) => self.ar.rem(a, b),
            How::Of(op) => self.ar.bit(op, a, b),
            How::Fit(ty) => self.ar.wrap(ty, a),
            How::Le => self.ar.le(a, b),
            How::Lt => self.ar.lt(a, b),
            How::Same => self.ar.eq(a, b),
            How::Not => self.ar.not(a),
            How::And => self.ar.and(&[a, b]),
            How::Or => self.ar.or(&[a, b]),
            How::Alike => self.ar.iff(a, b),
            How::If => self.ar.ite(a, b, c),
        };
        self.put(how, of, t)
    }
    fn two(&mut self, how: How, a: usize, b: usize) -> usize {
        self.make(how, [a, b, 0])
    }
    fn is(&mut self, k: i128) -> usize {
        self.said.push(k);
        self.make(How::Is(k), [0; 3])
    }
    fn finish(&self, free: &[Val], m: &mut Model) {
        for x in &self.all[m.len()..] {
            let [a, b, c] = x.of.map(|i| m.get(i).copied().flatten());
            let v = (|| {
                Some(match x.how {
                    How::Free(i) => free[i],
                    How::Is(k) => N(Small(k)),
                    How::Add => N(a?.num().add(b?.num())?),
                    How::Sub => N(a?.num().sub(b?.num())?),
                    How::Of(op) => N(number(op, a?.num(), b?.num())?),
                    How::Fit(t) => N(Small(wrapped(t, a?.num()))),
                    How::Le => B(a?.num().cmp(b?.num()).is_le()),
                    How::Lt => B(a?.num().cmp(b?.num()).is_lt()),
                    How::Same | How::Alike => B(a? == b?),
                    How::Not => B(!a?.bool()),
                    How::And => return any_is([a, b].into_iter(), false),
                    How::Or => return any_is([a, b].into_iter(), true),
                    How::If => return if a?.bool() { b } else { c },
                })
            })();
            m.push(v);
        }
    }
    fn some(&mut self) -> i128 {
        let near = self.r.below(3) as i128 - 1;
        let sign = if self.r.below(3) == 0 { -1 } else { 1 };
        match self.r.below(24) {
            0..=7 => self.r.below(12) as i128 - 3,
            8..=11 => sign * (1i128 << self.r.below(9)) + near,
            12..=14 => sign * (1i128 << self.r.below(66)) + near,
            15 | 16 => {
                let (lo, hi) = ends(TYPES[self.r.below(10) as usize]);
                (if self.r.below(3) == 0 { lo } else { hi }) + near
            }
            17 => ((1i128 << self.r.below(12)) - 1) << self.r.below(50),
            18 => !((1i128 << self.r.below(12)) - 1),
            19 => self.r.next() as i64 as i128,
            20 if self.r.below(4) == 0 => sign * (1i128 << (90 + self.r.below(36))) + near,
            _ => self.r.below(300) as i128,
        }
    }
    fn small_or_free(&mut self) -> usize {
        if self.r.below(2) == 0 {
            let k = self.r.below(9) as i128;
            return self.is(k);
        }
        self.any()
    }
    fn int(&mut self, d: u32) -> usize {
        if d == 0 || self.r.below(5) == 0 {
            if self.r.below(3) == 0 {
                let k = self.some();
                return self.is(k);
            }
            return self.any();
        }
        let how = match self.r.below(26) {
            0..=4 => How::Add,
            5..=8 => How::Sub,
            9..=11 => How::Of(Op::Mul),
            12 | 13 => How::Of(Op::Div),
            14 | 15 => How::Of(Op::Rem),
            16 => How::Of(Op::BitAnd),
            17 => How::Of(Op::BitOr),
            18 => How::Of(Op::BitXor),
            19 => {
                let (a, n) = (self.int(d - 1), self.small_or_free());
                let r = self.two(How::Of(Op::Shl), a, n);
                return if self.r.below(3) == 0 { r } else { self.fit(r) };
            }
            20 => {
                let (a, n) = (self.int(d - 1), self.small_or_free());
                return self.two(How::Of(Op::Shr), a, n);
            }
            21 => {
                let (c, a, b) = (self.claim(d - 1), self.int(d - 1), self.int(d - 1));
                return self.make(How::If, [c, a, b]);
            }
            _ => {
                let a = self.int(d - 1);
                return self.fit(a);
            }
        };
        let (a, b) = (self.int(d - 1), if self.r.below(2) == 0 { self.int(0) } else { self.int(d - 1) });
        self.two(how, a, b)
    }
    fn fit(&mut self, a: usize) -> usize {
        let t = TYPES[self.r.below(10) as usize];
        self.make(How::Fit(t), [a, 0, 0])
    }
    fn claim(&mut self, d: u32) -> usize {
        if d == 0 {
            return self.ints.len();
        }
        let how = match self.r.below(12) {
            0..=3 => How::Le,
            4..=6 => How::Lt,
            7 | 8 => How::Same,
            9 => How::And,
            10 => How::Or,
            _ => How::Alike,
        };
        match how {
            How::And | How::Or | How::Alike => {
                let (a, b) = (self.claim(d - 1), self.claim(d - 1));
                self.two(how, a, b)
            }
            _ => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                self.two(how, a, b)
            }
        }
    }
    fn alike(&mut self, a: usize, b: usize) -> (usize, usize) {
        let k = 1i128 << self.r.below(9);
        let ty = TYPES[self.r.below(10) as usize];
        let of = |w: &mut World, op: Op, x: usize, y: usize| w.two(How::Of(op), x, y);
        match self.r.below(14) {
            0 => {
                let (q, m) = (of(self, Op::Div, a, b), of(self, Op::Rem, a, b));
                let p = of(self, Op::Mul, q, b);
                (self.two(How::Add, p, m), a)
            }
            1 => {
                let k = self.is(k);
                (of(self, Op::Div, a, k), of(self, Op::Shr, a, k))
            }
            2 => {
                let (n, m) = (self.is(k.trailing_zeros() as i128), self.is(k));
                (of(self, Op::Div, a, m), of(self, Op::Shr, a, n))
            }
            3 => {
                let (l, m) = (self.is(k - 1), self.is(k));
                (of(self, Op::BitAnd, a, l), of(self, Op::Rem, a, m))
            }
            4 => {
                let (x, y) = (self.make(How::Fit(ty), [a, 0, 0]), self.make(How::Fit(ty), [b, 0, 0]));
                let how = [How::Add, How::Sub, How::Of(Op::Mul)][self.r.below(3) as usize];
                let (p, q) = (self.two(how, x, y), self.two(how, a, b));
                (self.make(How::Fit(ty), [p, 0, 0]), self.make(How::Fit(ty), [q, 0, 0]))
            }
            5 => {
                let x = self.make(How::Fit(ty), [a, 0, 0]);
                let from = self.fit(a);
                (self.make(How::Fit(ty), [from, 0, 0]), x)
            }
            6 => {
                let (x, y) = (of(self, Op::BitAnd, a, b), of(self, Op::BitOr, a, b));
                (self.two(How::Add, x, y), self.two(How::Add, a, b))
            }
            7 => {
                let (x, y) = (of(self, Op::BitAnd, a, b), of(self, Op::BitXor, a, b));
                (of(self, Op::BitOr, x, y), of(self, Op::BitOr, a, b))
            }
            8 => {
                let (n, m) = (self.is(k), self.is(k));
                let (p, s) = (of(self, Op::Mul, b, n), of(self, Op::Div, a, n));
                let sum = self.two(How::Add, a, p);
                (of(self, Op::Div, sum, m), self.two(How::Add, s, b))
            }
            9 => {
                let n = self.is(k);
                let s = self.two(How::Add, a, n);
                (of(self, Op::Rem, s, n), of(self, Op::Rem, a, n))
            }
            10 => {
                let (n, zero) = (self.is(k), self.is(0));
                let (q, less) = (of(self, Op::Div, a, n), self.two(How::Sub, zero, a));
                let other = of(self, Op::Div, less, n);
                (self.two(How::Sub, zero, q), other)
            }
            11 => {
                let full = self.is(ends(IntTy::U64).1);
                let x = self.two(How::Sub, full, a);
                (of(self, Op::BitXor, a, full), x)
            }
            12 => {
                let (n, other) = (self.small_or_free(), self.make(How::Fit(ty), [a, 0, 0]));
                let (x, y) = (of(self, Op::Shl, a, n), of(self, Op::Shl, other, n));
                (self.make(How::Fit(ty), [x, 0, 0]), self.make(How::Fit(ty), [y, 0, 0]))
            }
            _ => (self.make(How::Fit(ty), [a, 0, 0]), a),
        }
    }
    fn any(&mut self) -> usize {
        self.ints[self.r.below(self.ints.len() as u64) as usize]
    }
    fn edge(&mut self) -> usize {
        let up = 60 + self.r.below(6);
        let whole = 126 + self.r.below(2);
        let [a, b] = [up, whole - up].map(|n| {
            let (x, k) = (self.any(), self.is(1 << n));
            if self.r.below(6) == 0 { x } else { self.two(How::Add, x, k) }
        });
        let mut e = self.two(How::Of(Op::Mul), a, b);
        for _ in 0..self.r.below(3) {
            let (x, how) = (if self.r.below(3) == 0 { self.edge() } else { self.small_or_free() }, [How::Add, How::Sub][self.r.below(2) as usize]);
            e = self.two(how, e, x);
        }
        if self.r.below(4) == 0 {
            let (x, y, k) = (self.any(), self.any(), self.is(1 << up));
            let x = self.two(How::Of(Op::Mul), k, x);
            e = self.two(How::Add, x, y);
        }
        let zero = self.is(0);
        let e = if self.r.below(3) == 0 { self.two(How::Sub, zero, e) } else { e };
        let (lo, hi) = self.ar.range(self.all[e].t);
        let end = if self.r.below(2) == 0 { lo } else { hi };
        let to = [INF, NEG_INF + 1][(end < 0) as usize] - end.signum() * self.r.below(2) as i128;
        match to.checked_sub(end) {
            Some(k) if k != 0 && k.abs() < 1 << 120 && self.r.below(2) == 0 => {
                let k = self.is(k);
                self.two(How::Add, e, k)
            }
            _ => e,
        }
    }
    fn huge(&mut self) -> usize {
        let a = self.edge();
        let k = 1 << self.r.below(12);
        let b = match self.r.below(3) {
            0 => self.is(k),
            1 => self.small_or_free(),
            _ => self.edge(),
        };
        let op = [Op::Div, Op::Div, Op::Rem, Op::Mul, Op::Shl, Op::Shr, Op::BitAnd, Op::BitOr, Op::BitXor][self.r.below(9) as usize];
        self.two(How::Of(op), a, b)
    }
    fn guarded(&mut self) -> usize {
        let ty = TYPES[self.r.below(10) as usize];
        let (a, n) = (if self.r.below(2) == 0 { self.int(1) } else { self.int(0) }, self.any());
        let (zero, one, two) = (self.is(0), self.is(1), self.is(2));
        let (e, (lo, hi), then) = match self.r.below(3) {
            0 => {
                let x = self.make(How::Fit(ty), [a, 0, 0]);
                (a, ends(ty), self.two(How::Same, x, a))
            }
            which => {
                let s = self.two(How::Of(Op::Shl), one, n);
                let m = self.make(How::Fit(ty), [s, 0, 0]);
                let bits = ty.bits() as i128 - self.r.below(2) as i128;
                let then = if which == 1 {
                    self.two(How::Same, m, s)
                } else {
                    let set = self.r.below(2) == 0;
                    let moved = self.two(How::Of(Op::Shr), a, n);
                    let bit = self.two(How::Of(Op::Rem), moved, two);
                    let (both, least) = (self.two(How::Of(Op::BitAnd), a, m), self.two(How::Lt, a, zero));
                    let (other, r) = (self.two(How::Same, bit, if set { zero } else { one }), self.two(How::Same, both, if set { m } else { zero }));
                    let r = self.two(How::Or, other, r);
                    self.two(How::Or, least, r)
                };
                (n, (0, bits - 1), then)
            }
        };
        let mut near = |k: i128| k + [0, 0, 0, 1, -1][self.r.below(5) as usize];
        let (lo, hi) = (near(lo), near(hi));
        let (lo, hi) = (self.is(lo), self.is(hi));
        let (under, over) = (self.two(How::Lt, e, lo), self.two(How::Lt, hi, e));
        let out = self.two(How::Or, under, over);
        self.two(How::Or, out, then)
    }
    fn value(&mut self, k: K, end: bool) -> Val {
        if k == K::BOOL {
            return B(self.r.below(2) == 0);
        }
        let (lo, hi) = if k == K::MATH {
            let top = 1i128 << [6, 40, 66, 120][self.r.below(4) as usize];
            (-top, top)
        } else if k == K::NAT {
            (0, 1i128 << 100)
        } else {
            (3..13).find(|i| K(*i) == k).map_or_else(|| (0, if k == K::CHAR { 0x10ffff } else { i64::MAX as i128 }), |i| ends(int_ty_of(i as u64 - 3)))
        };
        if k == K::MATH && self.r.below(8) == 0 {
            return N(Small([i128::MIN, i128::MAX][self.r.below(2) as usize] ^ self.r.below(4) as i128));
        }
        if end {
            return N(Small([lo, hi][self.r.below(2) as usize]));
        }
        let v = match self.r.below(10) {
            0 => lo + self.r.below(3) as i128,
            1 | 2 => hi - self.r.below(3) as i128,
            3 | 4 if !self.said.is_empty() => self.said[self.r.below(self.said.len() as u64) as usize].saturating_add(self.r.below(3) as i128 - 1),
            5 => (self.r.next() as i64 >> self.r.below(64)) as i128,
            6 => self.r.next() as i128,
            _ => self.some(),
        };
        N(Small(if v < lo || v > hi { lo + (v.wrapping_sub(lo) as u128 % (hi - lo + 1) as u128) as i128 } else { v }))
    }
    fn free_values(&mut self, near: Option<&[Val]>) -> Vec<Val> {
        let mut m: Vec<Val> = match near {
            Some(v) => v.to_vec(),
            None => {
                let ends = self.r.below(4) == 0;
                (0..self.kinds.len()).map(|i| self.value(self.kinds[i], ends)).collect()
            }
        };
        if near.is_some() {
            for _ in 0..1 + self.r.below(2) {
                let i = self.r.below(m.len() as u64) as usize;
                m[i] = self.value(self.kinds[i], false);
            }
        }
        m
    }
    fn show(&self, facts: &[usize], goal: Option<usize>, m: &[Val]) -> String {
        let mut out: Vec<String> = facts.iter().map(|f| self.told(*f)).collect();
        out.extend(goal.map(|g| format!("|- {}", self.told(g))));
        format!("{}\nfor {m:?}", out.join("\n"))
    }
    fn told(&self, i: usize) -> String {
        let x = &self.all[i];
        let [a, b, c] = x.of;
        match x.how {
            How::Free(i) => format!("x{i}:k{}", self.kinds[i].0),
            How::Is(k) => k.to_string(),
            How::Fit(t) => format!("{t:?}({})", self.told(a)),
            How::Not => format!("!({})", self.told(a)),
            How::If => format!("if({}, {}, {})", self.told(a), self.told(b), self.told(c)),
            how => format!("({} {how:?} {})", self.told(a), self.told(b)),
        }
    }
}

#[derive(Default, Clone, Copy)]
pub struct Count {
    asked: usize,
    proven: usize,
    known_false: usize,
    read: usize,
    clauses: usize,
}

fn round(seed: u64) -> Count {
    let mut w = World::new(seed);
    let mut count = Count::default();
    let anchor = w.free_values(None);
    let mut first = vec![];
    let mut facts = vec![];
    for _ in 0..w.r.below(5) {
        let f = w.claim(3);
        w.finish(&anchor, &mut first);
        match first[f] {
            Some(B(true)) => facts.push(f),
            Some(B(false)) => facts.push(w.make(How::Not, [f, 0, 0])),
            _ => {}
        }
    }
    let mut models: Vec<(Vec<Val>, Model)> = vec![(anchor.clone(), first)];
    let fits = |w: &World, v: Vec<Val>| {
        let mut m = vec![];
        w.finish(&v, &mut m);
        facts.iter().all(|f| m[*f] == Some(B(true))).then_some((v, m))
    };
    for i in 0..120 {
        let near = i % 3 > 0;
        let from = w.r.below(models.len() as u64) as usize;
        let v = w.free_values(near.then_some(&models[from].0.clone()));
        models.extend(fits(&w, v));
        if models.len() > 40 {
            break;
        }
    }
    let mut goals = vec![];
    for _ in 0..8 {
        let e = if w.r.below(12) == 0 { w.huge() } else { w.int(3) };
        let zero = w.is(0);
        let e = if w.r.below(6) == 0 { w.two(How::Of(Op::Rem), e, zero) } else { e };
        models.iter_mut().for_each(|m| w.finish(&m.0, &mut m.1));
        let mut seen: Vec<Num> = models.iter().filter_map(|m| m.1[e]).map(|v| v.num()).collect();
        seen.sort_by(|a, b| a.cmp(*b));
        let (Some(Small(least)), Some(Small(most))) = (seen.first(), seen.last()) else { continue };
        let (least, most) = (*least, *most);
        let by = w.r.below(2) as i128;
        goals.push(match w.r.below(5) {
            0 | 1 => {
                let k = w.is(most.saturating_sub(by));
                w.two(How::Le, e, k)
            }
            2 | 3 => {
                let k = w.is(least.saturating_add(by));
                w.two(How::Le, k, e)
            }
            _ => {
                let k = w.is(most);
                let s = w.two(How::Same, e, k);
                if w.r.below(2) == 0 { s } else { w.make(How::Not, [s, 0, 0]) }
            }
        });
    }
    for _ in 0..4 {
        goals.push(w.claim(3));
    }
    for _ in 0..4 {
        goals.push(w.guarded());
    }
    for _ in 0..2 {
        let (a, b) = (w.huge(), w.edge());
        let (a, b) = if w.r.below(2) == 0 { (a, b) } else { (b, a) };
        goals.push(w.two([How::Le, How::Lt][(seed % 2) as usize], a, b));
    }
    for _ in 0..6 {
        let (a, b) = (w.int(1), w.int(1));
        let (x, y) = w.alike(a, b);
        let how = [How::Same, How::Same, How::Le, How::Lt][w.r.below(4) as usize];
        goals.push(w.two(how, x, y));
        let t = TYPES[w.r.below(10) as usize];
        let (lo, hi) = (w.is(ends(t).0), w.is(ends(t).1));
        let how = [How::Add, How::Sub, How::Of(Op::Mul), How::Of(Op::Div)][w.r.below(4) as usize];
        let r = w.two(how, a, b);
        let (p, q) = (w.two(How::Le, lo, r), w.two(How::Le, r, hi));
        goals.push(if w.r.below(3) == 0 { w.two(How::And, p, q) } else { [p, q][w.r.below(2) as usize] });
    }
    models.iter_mut().for_each(|m| w.finish(&m.0, &mut m.1));
    for (i, x) in w.all.iter().enumerate() {
        let (lo, hi) = w.ar.range(x.t);
        for (v, m) in &models {
            if let Some(N(n)) = m[i] {
                assert!((lo == NEG_INF || n.cmp(Small(lo)).is_ge()) && (hi == INF || n.cmp(Small(hi)).is_le()), "seed {seed}: {n:?} is outside of {lo}..={hi}: {}", w.show(&[i], None, v));
            }
        }
    }
    for (v, m) in models.iter().take(5) {
        let mut reading = w.reading(v);
        for (i, x) in w.all.iter().enumerate() {
            if let Some(v) = m[i] {
                count.read += 1;
                let now = reading.read(x.t);
                assert!(now == Some(v), "seed {seed}: {v:?} was built, {now:?} stands there: {}\n{}", crate::show::raw(&w.ar, x.t), w.show(&[i], None, &models[0].0));
            }
        }
    }
    let mut quick = Quick::default();
    let given: Vec<T> = facts.iter().map(|f| w.all[*f].t).collect();
    assert!(given.iter().all(|f| quick.assume(&mut w.ar, *f)), "seed {seed}: the quick tier refutes {}", w.show(&facts, None, &anchor));
    let mut solver = Solver::default();
    for &g in &goals {
        let goal = w.all[g].t;
        let wrong = models.iter().position(|m| m.1[g] == Some(B(false)));
        count.asked += 1;
        count.known_false += wrong.is_some() as usize;
        let by_quick = quick.proves(&mut w.ar, goal);
        let way = if w.r.below(40) == 0 { Limits::FULL } else { Limits { work: 20_000, ..WAYS[w.r.below(WAYS.len() as u64) as usize] } };
        let mut asked = given.clone();
        asked.push(w.ar.not(goal));
        let (v, p) = solver.solve_with_proof(&mut w.ar, &asked, &mut (), way);
        let by_solver = matches!(v, Verdict::Unsat);
        if by_quick || by_solver {
            count.proven += 1;
            let who = if by_quick { "the quick tier" } else { "the solver" };
            if let Some(i) = wrong {
                panic!("seed {seed}: {who} proves {} with {way:?}", w.show(&facts, Some(g), &models[i].0));
            }
            for i in 0..60 {
                let v = w.free_values((i % 2 > 0).then_some(&models[i % models.len()].0.clone()));
                if let Some((v, m)) = fits(&w, v) {
                    assert!(m[g] != Some(B(false)), "seed {seed}: {who} proves {} with {way:?}", w.show(&facts, Some(g), &v));
                }
            }
        }
        let v = if w.r.below(3) > 0 { models[w.r.below(models.len() as u64) as usize].0.clone() } else { w.free_values(None) };
        let mut reading = w.reading(&v);
        for s in p.steps.iter().filter(|s| !matches!(s.origin, Origin::Input(_) | Origin::Learned)) {
            count.clauses += 1;
            let c = p.clause(s);
            if c.iter().all(|&l| reading.read(p.atoms[l as usize / 2]) == Some(B(l & 1 == 1))) {
                let shown: Vec<String> = c.iter().map(|&l| format!("{}{}", if l & 1 == 1 { "!" } else { "" }, crate::show::raw(&w.ar, p.atoms[l as usize / 2]))).collect();
                panic!("seed {seed}: {:?} is false: {shown:?} for {v:?}", s.origin);
            }
        }
        if by_solver && w.r.below(4) == 0 {
            check(&mut w.ar, &asked, &p).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
        }
    }
    count
}
impl World {
    fn reading(&self, v: &[Val]) -> Reading<'_> {
        let free = self.all.iter().filter_map(|x| if let How::Free(i) = x.how { Some((x.t, Some(v[i]))) } else { None });
        Reading { ar: &self.ar, of: free.collect() }
    }
}

#[test]
fn nothing_false_is_proven_about_numbers_of_any_width() {
    let number = |name: &str, or: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(or);
    let (rounds, start) = (number("PROVE_FUZZ", 300), number("PROVE_SEED", 0));
    let all = dream_base::par::par_map(rounds as usize, 16, |i| round(start + i as u64));
    let sum = |f: fn(&Count) -> usize| all.iter().map(f).sum::<usize>();
    let (asked, proven, wrong) = (sum(|c| c.asked), sum(|c| c.proven), sum(|c| c.known_false));
    eprintln!("{rounds} rounds: {asked} claims, {wrong} known to be false, {proven} proven, {} terms and {} clauses read", sum(|c| c.read), sum(|c| c.clauses));
    assert!(proven * 20 > asked && wrong * 10 > asked);
}
