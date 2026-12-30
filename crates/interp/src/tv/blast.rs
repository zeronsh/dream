use super::sat::*;
use super::term::*;
use crate::Val;
use dream_base::FxHashMap;
use dream_ir::*;
use std::rc::Rc;

pub const TOP: Lit = 0;
pub const BOT: Lit = 1;
const LIMIT: usize = 60_000;

pub struct Blaster<'a> {
    t: &'a Terms,
    pub sat: Solver,
    memo: FxHashMap<T, Rc<[Lit]>>,
    gates: FxHashMap<(Lit, Lit, bool), Lit>,
    apps: FxHashMap<(String, Vec<Lit>), Vec<Lit>>,
    bytes: FxHashMap<(T, Vec<(T, u64)>, u64), Vec<Lit>>,
    pub full: bool,
}

#[derive(Default)]
pub struct Spare {
    sat: Solver,
    gates: FxHashMap<(Lit, Lit, bool), Lit>,
}

impl<'a> Blaster<'a> {
    #[cfg(test)]
    pub fn new(t: &'a Terms) -> Self {
        Blaster::with(t, Spare::default())
    }
    pub fn with(t: &'a Terms, spare: Spare) -> Self {
        let mut sat = spare.sat.again();
        let mut gates = spare.gates;
        gates.clear();
        let top = sat.var();
        sat.add(&[top]);
        Blaster { t, sat, memo: FxHashMap::default(), gates, apps: FxHashMap::default(), bytes: FxHashMap::default(), full: false }
    }
    pub fn spare(self) -> Spare {
        Spare { sat: self.sat, gates: self.gates }
    }
    fn fresh(&mut self, n: u32) -> Vec<Lit> {
        self.full |= self.sat.size() > LIMIT;
        (0..n).map(|_| if self.full { BOT } else { self.sat.var() }).collect()
    }
    fn and(&mut self, a: Lit, b: Lit) -> Lit {
        let (a, b) = (a.min(b), a.max(b));
        match (a, b) {
            (TOP, x) => return x,
            (BOT, _) => return BOT,
            _ if a == b => return a,
            _ if a == neg(b) => return BOT,
            _ => {}
        }
        if let Some(l) = self.gates.get(&(a, b, false)) {
            return *l;
        }
        let o = self.fresh(1)[0];
        if !self.full {
            self.sat.add_of_apart([neg(o), a]);
            self.sat.add_of_apart([neg(o), b]);
            self.sat.add_of_apart([o, neg(a), neg(b)]);
        }
        self.gates.insert((a, b, false), o);
        o
    }
    fn or(&mut self, a: Lit, b: Lit) -> Lit {
        neg(self.and(neg(a), neg(b)))
    }
    fn xor(&mut self, a: Lit, b: Lit) -> Lit {
        let flip = (a ^ b) & 1;
        let (a, b) = ((a & !1).min(b & !1), (a & !1).max(b & !1));
        if a == TOP {
            return neg(b) ^ flip;
        }
        if a == b {
            return BOT ^ flip;
        }
        if let Some(l) = self.gates.get(&(a, b, true)) {
            return *l ^ flip;
        }
        let o = self.fresh(1)[0];
        if !self.full {
            self.sat.add_of_apart([neg(o), a, b]);
            self.sat.add_of_apart([neg(o), neg(a), neg(b)]);
            self.sat.add_of_apart([o, neg(a), b]);
            self.sat.add_of_apart([o, a, neg(b)]);
        }
        self.gates.insert((a, b, true), o);
        o ^ flip
    }
    fn mux(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        if a == b {
            return a;
        }
        let (x, y) = (self.and(c, a), self.and(neg(c), b));
        self.or(x, y)
    }
    fn pick(&mut self, c: Lit, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        a.iter().zip(b).map(|(x, y)| self.mux(c, *x, *y)).collect()
    }
    fn add(&mut self, a: &[Lit], b: &[Lit], carry: Lit) -> (Vec<Lit>, Lit) {
        let mut c = carry;
        let mut out = vec![];
        for (x, y) in a.iter().zip(b) {
            let p = self.xor(*x, *y);
            out.push(self.xor(p, c));
            let (g, h) = (self.and(*x, *y), self.and(p, c));
            c = self.or(g, h);
        }
        (out, c)
    }
    fn not(a: &[Lit]) -> Vec<Lit> {
        a.iter().map(|l| neg(*l)).collect()
    }
    fn sub(&mut self, a: &[Lit], b: &[Lit]) -> (Vec<Lit>, Lit) {
        self.add(a, &Self::not(b), TOP)
    }
    pub fn same(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        a.iter().zip(b).fold(TOP, |r, (x, y)| {
            let d = self.xor(*x, *y);
            self.and(r, neg(d))
        })
    }
    fn less(&mut self, a: &[Lit], b: &[Lit], signed: bool) -> Lit {
        let (mut a, mut b) = (a.to_vec(), b.to_vec());
        if signed {
            let k = a.len() - 1;
            a[k] = neg(a[k]);
            b[k] = neg(b[k]);
        }
        let (_, c) = self.sub(&a, &b);
        neg(c)
    }
    fn mul(&mut self, a: &[Lit], b: &[Lit], n: usize) -> Vec<Lit> {
        let constant = |v: &[Lit]| v.iter().filter(|l| **l > BOT).count();
        let (a, b) = if constant(a) < constant(b) { (b, a) } else { (a, b) };
        let mut sum = vec![BOT; n];
        for (k, y) in b.iter().enumerate().take(n) {
            if *y == BOT {
                continue;
            }
            let row: Vec<Lit> = (0..n).map(|i| if i >= k && i - k < a.len() { self.and(a[i - k], *y) } else { BOT }).collect();
            sum = self.add(&sum, &row, BOT).0;
        }
        sum
    }
    fn shift(&mut self, a: &[Lit], by: &[Lit], op: BinOp) -> Vec<Lit> {
        let n = a.len();
        let mut v = a.to_vec();
        for k in 0..n.ilog2() as usize {
            let s = 1 << k;
            let fill = if op == BinOp::AShr { v[n - 1] } else { BOT };
            let moved: Vec<Lit> = (0..n)
                .map(|i| match op {
                    BinOp::Shl => if i >= s { v[i - s] } else { BOT },
                    BinOp::Rotl => v[(i + n - s) % n],
                    BinOp::Rotr => v[(i + s) % n],
                    _ => if i + s < n { v[i + s] } else { fill },
                })
                .collect();
            v = self.pick(by[k], &moved, &v);
        }
        v
    }
    fn extend(a: &[Lit], n: usize, signed: bool) -> Vec<Lit> {
        let top = if signed { *a.last().unwrap() } else { BOT };
        (0..n).map(|i| a.get(i).copied().unwrap_or(top)).collect()
    }
    fn app(&mut self, name: String, args: Vec<Lit>, n: u32) -> Vec<Lit> {
        if let Some(r) = self.apps.get(&(name.clone(), args.clone())) {
            return r.clone();
        }
        let v = self.fresh(n);
        self.apps.insert((name, args), v.clone());
        v
    }
    fn number(n: usize, v: u64) -> Vec<Lit> {
        (0..n).map(|i| if i < 64 && v >> i & 1 == 1 { TOP } else { BOT }).collect()
    }

    fn lane(&mut self, op: BinOp, a: &[Lit], b: &[Lit], ty: Type) -> Vec<Lit> {
        use BinOp::*;
        let n = a.len();
        let bitwise = |s: &mut Self, f: fn(&mut Self, Lit, Lit) -> Lit| a.iter().zip(b).map(|(x, y)| f(s, *x, *y)).collect::<Vec<_>>();
        match op {
            Add => self.add(a, b, BOT).0,
            Sub => self.sub(a, b).0,
            And => bitwise(self, Self::and),
            Or => bitwise(self, Self::or),
            Xor => bitwise(self, Self::xor),
            AndNot => bitwise(self, |s, x, y| s.and(x, neg(y))),
            Shl | LShr | AShr | Rotl | Rotr => self.shift(a, b, op),
            SMin | UMin | SMax | UMax => {
                let l = self.less(a, b, matches!(op, SMin | SMax));
                if matches!(op, SMin | UMin) { self.pick(l, a, b) } else { self.pick(l, b, a) }
            }
            UAddSat => {
                let (s, c) = self.add(a, b, BOT);
                s.iter().map(|x| self.or(*x, c)).collect()
            }
            USubSat => {
                let (s, c) = self.sub(a, b);
                s.iter().map(|x| self.and(*x, c)).collect()
            }
            SAddSat | SSubSat => {
                let (x, y) = (Self::extend(a, n + 1, true), Self::extend(b, n + 1, true));
                let s = if op == SAddSat { self.add(&x, &y, BOT).0 } else { self.sub(&x, &y).0 };
                let over = self.xor(s[n], s[n - 1]);
                let limit: Vec<Lit> = (0..n).map(|i| if i == n - 1 { s[n] } else { neg(s[n]) }).collect();
                self.pick(over, &limit, &s[..n])
            }
            UDiv | URem | SDiv | SRem if n <= 16 || b.iter().all(|l| *l <= BOT) => self.divide(op, a, b),
            Mul if n <= 16 || a.iter().chain(b).filter(|l| **l > BOT).count() <= n + 8 => self.mul(a, b, n),
            SMulHi | UMulHi if n <= 16 => {
                let s = op == SMulHi;
                let (x, y) = (Self::extend(a, 2 * n, s), Self::extend(b, 2 * n, s));
                self.mul(&x, &y, 2 * n)[n..].to_vec()
            }
            _ => {
                let (a, b) = if op.commutative() && a > b { (b, a) } else { (a, b) };
                self.app(format!("{op}{}", ty.0), [a, b].concat(), n as u32)
            }
        }
    }

    fn magnitude(&mut self, a: &[Lit]) -> Vec<Lit> {
        let m = self.sub(&vec![BOT; a.len()], a).0;
        self.pick(a[a.len() - 1], &m, a)
    }
    fn divide(&mut self, op: BinOp, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let n = a.len();
        let signed = matches!(op, BinOp::SDiv | BinOp::SRem);
        let (x, y) = if signed { (self.magnitude(a), self.magnitude(b)) } else { (a.to_vec(), b.to_vec()) };
        let zero = self.same(&y, &vec![BOT; n]);
        let q = self.app("quotient".into(), [x.clone(), y.clone()].concat(), n as u32);
        let r = self.app("remainder".into(), [x.clone(), y.clone()].concat(), n as u32);
        if !self.full {
            let p = self.mul(&Self::extend(&q, 2 * n, false), &Self::extend(&y, 2 * n, false), 2 * n);
            let (sum, _) = self.add(&p, &Self::extend(&r, 2 * n, false), BOT);
            let exact = self.same(&sum, &Self::extend(&x, 2 * n, false));
            let small = self.less(&r, &y, false);
            if !self.full {
                self.sat.add(&[zero, exact]);
                self.sat.add(&[zero, small]);
            }
        }
        let (v, flip) = match op {
            BinOp::UDiv => return q,
            BinOp::URem => return r,
            BinOp::SDiv => (q, self.xor(a[n - 1], b[n - 1])),
            _ => (r, a[n - 1]),
        };
        let m = self.sub(&vec![BOT; n], &v).0;
        self.pick(flip, &m, &v)
    }

    fn overflow(&mut self, op: CkOp, a: &[Lit], b: &[Lit]) -> Lit {
        let n = a.len();
        match op {
            CkOp::UAdd => self.add(a, b, BOT).1,
            CkOp::USub => neg(self.sub(a, b).1),
            CkOp::SAdd | CkOp::SSub => {
                let (x, y) = (Self::extend(a, n + 1, true), Self::extend(b, n + 1, true));
                let s = if op == CkOp::SAdd { self.add(&x, &y, BOT).0 } else { self.sub(&x, &y).0 };
                self.xor(s[n], s[n - 1])
            }
            CkOp::SMul | CkOp::UMul if n <= 16 || a.iter().chain(b).filter(|l| **l > BOT).count() <= n => {
                let s = op == CkOp::SMul;
                let (x, y) = (Self::extend(a, 2 * n, s), Self::extend(b, 2 * n, s));
                let r = self.mul(&x, &y, 2 * n);
                let top = if s { r[n - 1] } else { BOT };
                r[n..].iter().fold(BOT, |o, l| {
                    let d = self.xor(*l, top);
                    self.or(o, d)
                })
            }
            _ => self.app(format!("ovf{op}{n}"), if a > b { [b, a].concat() } else { [a, b].concat() }, 1)[0],
        }
    }

    pub fn bits(&mut self, t: T) -> Rc<[Lit]> {
        if let Some(b) = self.memo.get(&t) {
            return b.clone();
        }
        let b: Rc<[Lit]> = if self.full { vec![BOT; self.width(t)] } else { self.build(t) }.into();
        debug_assert_eq!(b.len(), self.width(t), "{}", self.t.show(t, 3));
        self.memo.insert(t, b.clone());
        b
    }
    pub fn found(&self, t: T) -> Option<Val> {
        let (b, ty) = (self.memo.get(&t)?, self.t.ty(t));
        let w = ty.scalar_bits() as usize;
        Some(Val::build(ty, |l| ((0..w).fold(0, |v, i| v | (self.sat.model(b[l as usize * w + i]) as u64) << i), 0)))
    }
    fn width(&self, t: T) -> usize {
        let ty = self.t.ty(t);
        (ty.scalar_bits() * ty.lanes()) as usize
    }

    fn build(&mut self, t: T) -> Vec<Lit> {
        let n = &self.t.nodes[t as usize];
        let ty = n.ty;
        let w = ty.scalar_bits() as usize;
        match n.op {
            Op::Const(c) => (0..ty.lanes()).flat_map(|l| Self::number(w, crate::val::get_lane(&c, ty, l))).collect(),
            Op::Lin(c) => {
                let parts: Vec<(T, i64)> = n.args.iter().zip(&n.coefs).map(|(a, k)| (*a, crate::sem::sx(*k, w as u32))).collect();
                self.sum(c, &parts, w)
            }
            Op::Load if ty.scalar() != Type::B1 => {
                let (mem, addr) = (n.args[0], n.args[1]);
                let (off, parts) = self.t.split(addr);
                (0..ty.bytes() as u64)
                    .flat_map(|i| {
                        let key = (mem, parts.clone(), off.wrapping_add(i));
                        if !self.bytes.contains_key(&key) {
                            let v = self.fresh(8);
                            self.bytes.insert(key.clone(), v);
                        }
                        self.bytes[&key].clone()
                    })
                    .collect()
            }
            Op::Concat if ty.scalar() != Type::B1 => n.args.iter().flat_map(|a| self.bits(*a).to_vec()).collect(),
            Op::Pure(i) => self.instruction(t, &i, ty, w),
            _ => self.fresh((w as u32) * ty.lanes()),
        }
    }

    fn sum(&mut self, c: u64, parts: &[(T, i64)], w: usize) -> Vec<Lit> {
        let mut sum = Self::number(w, c);
        for (a, k) in parts {
            let a = self.bits(*a);
            let m = Self::number(w, k.unsigned_abs());
            let p = self.mul(&a, &m, w);
            sum = if *k < 0 { self.sub(&sum, &p).0 } else { self.add(&sum, &p, BOT).0 };
        }
        sum
    }
    fn balanced(&mut self, a: T, b: T, w: usize) -> Lit {
        let ((x, left), (y, right)) = (self.t.split(a), self.t.split(b));
        let signed = |list: Vec<(T, u64)>, flip: i64| list.into_iter().map(move |(t, k)| (t, crate::sem::sx(k, w as u32).wrapping_mul(flip)));
        let parts: Vec<(T, i64)> = signed(left, 1).chain(signed(right, -1)).collect();
        let c = crate::sem::sx(x.wrapping_sub(y), w as u32);
        let side = |sign: i64| -> (u64, Vec<(T, i64)>) {
            let list = parts.iter().filter(|p| p.1.signum() == sign).map(|p| (p.0, p.1.wrapping_mul(sign))).collect();
            (if c.signum() == sign { c.wrapping_mul(sign) as u64 } else { 0 }, list)
        };
        let ((p, over), (q, under)) = (side(1), side(-1));
        let (l, r) = (self.sum(p, &over, w), self.sum(q, &under, w));
        self.same(&l, &r)
    }

    fn instruction(&mut self, t: T, op: &Inst, ty: Type, w: usize) -> Vec<Lit> {
        let terms = self.t;
        let args = &terms.nodes[t as usize].args;
        let from = terms.ty(args[0]);
        let fw = from.scalar_bits() as usize;
        let a: Vec<Rc<[Lit]>> = args.iter().map(|x| self.bits(*x)).collect();
        let lanes = ty.lanes() as usize;
        let of = |v: &[Lit], l: usize, w: usize| v[l * w..(l + 1) * w].to_vec();
        let uniform = |s: &mut Self, name: String, f: Vec<usize>| -> Vec<Lit> {
            (0..lanes).flat_map(|l| {
                let x = a.iter().zip(&f).flat_map(|(v, w)| of(v, l, *w)).collect();
                s.app(name.clone(), x, w as u32)
            }).collect()
        };
        match *op {
            Inst::Bin(o, ..) => (0..lanes).flat_map(|l| self.lane(o, &of(&a[0], l, w), &of(&a[1], l, w), ty.scalar())).collect(),
            Inst::Un(UnOp::MoveMask, _) => (0..w).map(|l| if l < from.lanes() as usize { a[0][l * fw + fw - 1] } else { BOT }).collect(),
            Inst::Un(o, _) => (0..lanes)
                .flat_map(|l| {
                    let x = of(&a[0], l, w);
                    match o {
                        UnOp::Not => Self::not(&x),
                        UnOp::Neg => self.sub(&vec![BOT; w], &x).0,
                        UnOp::FNeg => (0..w).map(|i| if i + 1 == w { neg(x[i]) } else { x[i] }).collect(),
                        UnOp::FAbs => (0..w).map(|i| if i + 1 == w { BOT } else { x[i] }).collect(),
                        UnOp::Abs => {
                            let m = self.sub(&vec![BOT; w], &x).0;
                            self.pick(x[w - 1], &m, &x)
                        }
                        UnOp::Bswap if w >= 8 => (0..w).map(|i| x[(w / 8 - 1 - i / 8) * 8 + i % 8]).collect(),
                        UnOp::Bitrev => x.into_iter().rev().collect(),
                        UnOp::Clz | UnOp::Ctz if w >= 8 && w.is_power_of_two() => {
                            let mut rest: Vec<Lit> = if o == UnOp::Clz { x.iter().rev().copied().collect() } else { x };
                            let mut count = vec![BOT; w];
                            let mut half = w / 2;
                            let mut none = TOP;
                            while half > 0 {
                                let empty = rest[..half].iter().fold(TOP, |e, b| self.and(e, neg(*b)));
                                none = self.and(none, empty);
                                count[half.trailing_zeros() as usize] = empty;
                                rest = self.pick(empty, &rest[half..], &rest[..half]);
                                half /= 2;
                            }
                            none = self.and(none, neg(rest[0]));
                            let some = neg(none);
                            count.iter_mut().for_each(|b| *b = self.and(*b, some));
                            count[w.trailing_zeros() as usize] = none;
                            count
                        }
                        UnOp::Popcnt | UnOp::Clz | UnOp::Ctz => {
                            let mut sum = vec![BOT; w];
                            let mut open = TOP;
                            for i in 0..w {
                                let b = if o == UnOp::Clz { x[w - 1 - i] } else { x[i] };
                                let one = if o == UnOp::Popcnt {
                                    b
                                } else {
                                    open = self.and(open, neg(b));
                                    open
                                };
                                sum = self.add(&sum, &vec![BOT; w], one).0;
                            }
                            sum
                        }
                        _ => self.app(format!("{o}{}", ty.scalar().0), x, w as u32),
                    }
                })
                .collect(),
            Inst::Cast(o, ..) => match o {
                CastOp::Bitcast if from.scalar() == Type::B1 || ty.scalar() == Type::B1 => self.app("b1cast".into(), a[0].to_vec(), (w * lanes) as u32),
                CastOp::Bitcast => a[0].to_vec(),
                CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::Exact => (0..lanes).flat_map(|l| Self::extend(&of(&a[0], l, fw), w, o == CastOp::Sext)).collect(),
                _ => uniform(self, format!("{o}{}.{}", from.scalar().0, ty.scalar().0), vec![fw]),
            },
            Inst::Cmp(Cc::Eq, ..) if !from.is_vector() && from != Type::B1 => vec![self.balanced(args[0], args[1], fw)],
            Inst::Cmp(cc, ..) => {
                let k = from.lanes() as usize;
                (0..k)
                    .flat_map(|l| {
                        let (x, y) = (of(&a[0], l, fw), of(&a[1], l, fw));
                        let r = match cc {
                            Cc::Eq | Cc::Ne => self.same(&x, &y),
                            Cc::Slt | Cc::Sge => self.less(&x, &y, true),
                            Cc::Sgt | Cc::Sle => self.less(&y, &x, true),
                            Cc::Ult | Cc::Uge => self.less(&x, &y, false),
                            Cc::Ugt | Cc::Ule => self.less(&y, &x, false),
                        };
                        let r = if matches!(cc, Cc::Ne | Cc::Sge | Cc::Sle | Cc::Uge | Cc::Ule) { neg(r) } else { r };
                        vec![r; w]
                    })
                    .collect()
            }
            Inst::Fcmp(cc, ..) => (0..from.lanes() as usize)
                .flat_map(|l| {
                    let (mut x, mut y) = (of(&a[0], l, fw), of(&a[1], l, fw));
                    let (base, flip) = match cc {
                        Fcc::Ne => (Fcc::Eq, 1),
                        Fcc::Ord => (Fcc::Uno, 1),
                        Fcc::Gt => (Fcc::Lt, 0),
                        Fcc::Ge => (Fcc::Le, 0),
                        c => (c, 0),
                    };
                    if matches!(cc, Fcc::Gt | Fcc::Ge) || matches!(base, Fcc::Eq | Fcc::Uno) && x > y {
                        std::mem::swap(&mut x, &mut y);
                    }
                    let r = self.app(format!("{base}{}", from.scalar().0), [x, y].concat(), 1)[0] ^ flip;
                    vec![r; w]
                })
                .collect(),
            Inst::Select(..) => (0..lanes)
                .flat_map(|l| {
                    let c = if fw == 1 && !from.is_vector() { a[0][0] } else { a[0][l * fw] };
                    self.pick(c, &of(&a[1], l, w), &of(&a[2], l, w))
                })
                .collect(),
            Inst::Fma(..) => uniform(self, format!("fma{}", ty.scalar().0), vec![w; 3]),
            Inst::Ovf(o, ..) => vec![self.overflow(o, &a[0], &a[1])],
            Inst::Splat(..) => (0..lanes).flat_map(|_| a[0].to_vec()).collect(),
            Inst::Extract(_, l) => of(&a[0], l as usize, w),
            Inst::Insert(_, _, l) => (0..lanes).flat_map(|k| if k == l as usize { a[1].to_vec() } else { of(&a[0], k, w) }).collect(),
            Inst::Shuffle(_, _, c) => {
                let both = [&a[0][..], &a[1][..]].concat();
                terms.masks.consts[c].iter().flat_map(|k| of(&both, *k as usize, w)).collect()
            }
            Inst::Reduce(o, _) => {
                let mut v: Vec<Vec<Lit>> = (0..from.lanes() as usize).map(|l| of(&a[0], l, w)).collect();
                while v.len() > 1 {
                    let h = v.split_off(v.len() / 2);
                    v = v.iter().zip(&h).map(|(x, y)| self.lane(o.bin(), x, y, ty)).collect();
                }
                v.pop().unwrap()
            }
            _ => self.app(format!("{op:?}{}", ty.0), a.concat(), (w * lanes) as u32),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::Rng;
    use crate::val::Val;

    #[test]
    fn circuits_agree_with_the_evaluator() {
        let mut r = Rng::new(3);
        let ints = [Type::I8, Type::I16, Type::I32, Type::I64, Type::I8.vec(16), Type::I32.vec(4), Type::I64.vec(4)];
        let (x, y) = (Value(0), Value(1));
        let mut checked = 0;
        for _ in 0..6000 {
            let ty = ints[r.below(ints.len())];
            let mut t = Terms::default();
            let vals: Vec<Val> = (0..2).map(|_| Val::build(ty, |_| (r.int(ty.scalar_bits()), 0))).collect();
            let a = t.intern(Op::Param(0), ty, &[]);
            let b = if r.below(2) == 0 { t.constant(ty, vals[1].w) } else { t.intern(Op::Param(1), ty, &[]) };
            let (op, out) = match r.below(6) {
                0..3 => (Inst::Bin(BinOp::ALL[r.below(BinOp::ALL.len())], x, y), ty),
                3 => (Inst::Un(UnOp::ALL[r.below(UnOp::ALL.len())], x), ty),
                4 => (Inst::Cmp(Cc::ALL[r.below(10)], x, y), if ty.is_vector() { ty } else { Type::B1 }),
                _ if ty.is_vector() => (Inst::Reduce(RedOp::ALL[r.below(9)], x), ty.scalar()),
                _ => (Inst::Ovf(CkOp::ALL[r.below(6)], x, y), Type::B1),
            };
            if matches!(op, Inst::Bin(o, ..) if o.is_float() || o.is_div() && ty.scalar_bits() > 16) || matches!(op, Inst::Un(o, _) if o == UnOp::MoveMask || o >= UnOp::FNeg) {
                continue;
            }
            let raw = t.intern(Op::Pure(op), out, &[a, b][..if matches!(op, Inst::Un(..) | Inst::Reduce(..)) { 1 } else { 2 }]);
            let nice = t.pure(op, out, &t.args(raw).to_vec());
            if matches!(op, Inst::Bin(o, ..) if o.is_div()) && (ty.is_vector() || vals[1].w[0] == 0 || vals[1].w[0] == crate::sem::mask(ty.scalar_bits())) {
                continue;
            }
            let want = t.value(raw, &mut |l| vals[(l == b) as usize], &mut FxHashMap::default()).unwrap();
            let also = t.value(nice, &mut |l| vals[(l == b) as usize], &mut FxHashMap::default()).unwrap();
            assert!(want == also, "{op:?} {ty:?} {vals:?}: {want:?} but simplified {also:?} {}", t.show(nice, 4));
            let (ca, cb) = (t.constant(ty, vals[0].w), t.constant(ty, vals[1].w));
            let mut z = Blaster::new(&t);
            let (ba, va) = (z.bits(a), z.bits(ca));
            let (bb, vb) = (z.bits(b), z.bits(cb));
            for (p, q) in ba.iter().chain(bb.iter()).zip(va.iter().chain(vb.iter())) {
                z.sat.add(&[*p ^ q ^ TOP]);
                if *q == BOT { z.sat.add(&[neg(*p)]) } else { z.sat.add(&[*p]) }
            }
            for term in [raw, nice] {
                let got = z.bits(term);
                assert_eq!(z.sat.solve(1_000_000), Answer::Sat);
                let w = out.scalar_bits();
                if z.apps.keys().all(|k| k.0 == "quotient" || k.0 == "remainder") {
                    checked += 1;
                    for (i, l) in got.iter().enumerate() {
                        let bit = want.lane(i as u32 / w) >> (i as u32 % w) & 1 == 1;
                        assert_eq!(*l == TOP || *l != BOT && z.sat.model(*l), bit, "{op:?} {ty:?} bit {i}");
                    }
                }
            }
        }
        assert!(checked > 6000, "{checked}");
    }

    #[test]
    fn a_bound_of_a_number_is_a_bound_of_what_it_is_made_of() {
        let mut r = Rng::new(11);
        let mut found = 0;
        for _ in 0..6000 {
            let ty = [Type::I8, Type::I16, Type::I32, Type::I64][r.below(4)];
            let w = ty.scalar_bits();
            let small = |r: &mut Rng| if r.below(2) == 0 { r.below(w as usize + 3) as u64 } else { r.int(w) };
            let mut t = Terms::default();
            let a = t.intern(Op::Param(0), ty, &[]);
            let mut x = a;
            for _ in 0..r.range(1, 4) {
                let k = small(&mut r);
                let kt = t.int(ty, k);
                x = match r.below(6) {
                    0 => t.bin(BinOp::UMin, ty, x, kt),
                    1 => t.bin(BinOp::UMax, ty, x, kt),
                    2 => t.bin(BinOp::USubSat, ty, x, kt),
                    3 => t.bin(BinOp::USubSat, ty, kt, x),
                    4 => t.add(x, k),
                    _ => t.pure(Inst::Un(UnOp::Clz, Value(0)), ty, &[x]),
                };
            }
            let k = small(&mut r);
            let Some(short) = t.below(x, k) else { continue };
            found += 1;
            for _ in 0..30 {
                let v = small(&mut r) >> r.below(w as usize);
                let mut of = |x: T| t.value(x, &mut |_| Val::new(ty, v), &mut FxHashMap::default()).unwrap().w[0];
                assert_eq!(of(x) < k, of(short) == 1, "{v} in {} below {k}: {}", t.show(x, 5), t.show(short, 5));
            }
        }
        assert!(found > 2000, "{found}");
    }

    #[test]
    fn what_is_said_of_a_number_and_a_constant_holds() {
        let mut r = Rng::new(12);
        for _ in 0..8000 {
            let ty = [Type::I8, Type::I16, Type::I32, Type::I64][r.below(4)];
            let w = ty.scalar_bits();
            let k = match r.below(3) {
                0 => 1u64 << r.below(w as usize),
                1 => r.below(200) as u64 & crate::sem::mask(w),
                _ => r.int(w),
            };
            let mut t = Terms::default();
            let a = t.intern(Op::Param(0), ty, &[]);
            let kt = t.int(ty, k);
            let more = t.add(a, k);
            let (x, y) = [(a, kt), (kt, a), (a, more), (more, a)][r.below(4)];
            let op = if r.below(2) == 0 { Inst::Ovf(CkOp::ALL[r.below(6)], Value(0), Value(1)) } else { Inst::Cmp(Cc::ALL[r.below(10)], Value(0), Value(1)) };
            let raw = t.intern(Op::Pure(op), Type::B1, &[x, y]);
            let nice = t.pure(op, Type::B1, &[x, y]);
            let edges = [0, 1, k, k.wrapping_neg(), k.wrapping_neg().wrapping_sub(1), crate::sem::mask(w) / k.max(1), (crate::sem::mask(w) / k.max(1)).wrapping_add(1), crate::sem::mask(w) >> 1];
            for v in edges.into_iter().chain((0..10).map(|_| r.int(w))) {
                let mut of = |x: T| t.value(x, &mut |_| Val::new(ty, v & crate::sem::mask(w)), &mut FxHashMap::default()).unwrap();
                assert!(of(raw) == of(nice), "{v:#x}: {} became {}", t.show(raw, 4), t.show(nice, 5));
            }
        }
    }

    #[test]
    fn zeros_are_counted_from_both_ends() {
        for ty in [Type::I8, Type::I16, Type::I32, Type::I64] {
            let w = ty.scalar_bits();
            for v in (0..w).flat_map(|k| [1u64 << k, crate::sem::mask(w) >> k, 5 << k & crate::sem::mask(w)]).chain([0]) {
                let mut t = Terms::default();
                let (a, c) = (t.intern(Op::Param(0), ty, &[]), t.int(ty, v));
                for (o, want) in [(UnOp::Clz, (v << (64 - w)).leading_zeros().min(w)), (UnOp::Ctz, v.trailing_zeros().min(w))] {
                    let n = t.intern(Op::Pure(Inst::Un(o, Value(0))), ty, &[a]);
                    let k = t.int(ty, want as u64);
                    let mut z = Blaster::new(&t);
                    let (n, k, a, c) = (z.bits(n), z.bits(k), z.bits(a), z.bits(c));
                    let (given, same) = (z.same(&a, &c), z.same(&n, &k));
                    z.sat.assume(given, 0);
                    z.sat.assume(neg(same), 1);
                    assert_eq!(z.sat.solve(1_000_000), Answer::Unsat, "{o:?} {ty:?} {v:#x}");
                }
            }
        }
    }

    #[test]
    fn division_by_constants_is_recognized() {
        let mut r = Rng::new(9);
        for round in 0..4000 {
            let signed = round % 2 == 1;
            let ty = [Type::I8, Type::I16, Type::I32, Type::I64][r.below(4)];
            let w = ty.scalar_bits();
            let d = r.int(w).max(2);
            let mut t = Terms::default();
            let a = t.intern(Op::Param(0), ty, &[]);
            let dt = t.int(ty, d);
            let op = [[BinOp::UDiv, BinOp::URem], [BinOp::SDiv, BinOp::SRem]][signed as usize][r.below(2)];
            let q = t.bin(op, ty, a, dt);
            for _ in 0..20 {
                let x = r.int(w);
                let want = crate::sem::bin(op, ty, x, d);
                let got = t.value(q, &mut |_| Val::new(ty, x), &mut FxHashMap::default()).unwrap();
                assert!(want.is_none() || want == Some(got.w[0]), "{op} {x} {d} {}", t.show(q, 5));
            }
            let m = r.int(64);
            let k = r.below(64) as u64;
            let (mt, kt) = (t.int(Type::I64, m), t.int(Type::I64, k));
            let wide = t.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, a);
            let near = ((1u128 << (r.below(63) + 1)) / d as u128) as u64 + 1;
            let nt = t.int(Type::I64, near);
            let (high, down) = if signed { (BinOp::SMulHi, BinOp::AShr) } else { (BinOp::UMulHi, BinOp::LShr) };
            for (f, times) in [(m, mt), (near, nt)] {
                for mul in [BinOp::Mul, high] {
                    let p = t.bin(mul, Type::I64, wide, times);
                    let e = t.bin(down, Type::I64, p, kt);
                    for _ in 0..8 {
                        let x = r.int(w);
                        let xw = crate::sem::cast(if signed { CastOp::Sext } else { CastOp::Zext }, ty, Type::I64, x);
                        let want = crate::sem::bin(mul, Type::I64, xw, f).and_then(|p| crate::sem::bin(down, Type::I64, p, k)).unwrap();
                        let got = t.value(e, &mut |_| Val::new(ty, x), &mut FxHashMap::default()).unwrap();
                        assert_eq!(want, got.w[0], "{mul} {down} {x} {f} {k} {}", t.show(e, 5));
                    }
                }
            }
        }
    }
}
