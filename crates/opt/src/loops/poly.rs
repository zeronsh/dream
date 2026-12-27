use dream_ir::cfg::LoopId;
use dream_ir::{Function, GlobalId, Slot, Value};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Fac(u32);
const TAG: u32 = 29;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FacKind {
    One,
    Val(Value),
    Zext(Value),
    Sext(Value),
    Iter(LoopId),
    Slot(Slot),
    Global(GlobalId),
}
impl Fac {
    pub const ONE: Fac = Fac(0);
    pub fn is_ptr(self, f: &Function) -> bool {
        match self.kind() {
            FacKind::Slot(_) | FacKind::Global(_) => true,
            FacKind::Val(v) => f.ty(v).is_ptr(),
            _ => false,
        }
    }
    pub fn new(k: FacKind) -> Fac {
        let (t, i) = match k {
            FacKind::One => (0, 0),
            FacKind::Val(v) => (1, v.0),
            FacKind::Zext(v) => (2, v.0),
            FacKind::Sext(v) => (3, v.0),
            FacKind::Iter(l) => (4, l.0),
            FacKind::Slot(s) => (5, s.0),
            FacKind::Global(g) => (6, g.0),
        };
        debug_assert!(i < 1 << TAG);
        Fac(t << TAG | i)
    }
    pub fn kind(self) -> FacKind {
        let i = self.0 & ((1 << TAG) - 1);
        match self.0 >> TAG {
            0 => FacKind::One,
            1 => FacKind::Val(Value(i)),
            2 => FacKind::Zext(Value(i)),
            3 => FacKind::Sext(Value(i)),
            4 => FacKind::Iter(LoopId(i)),
            5 => FacKind::Slot(Slot(i)),
            _ => FacKind::Global(GlobalId(i)),
        }
    }
    pub fn value(self) -> Option<Value> {
        match self.kind() {
            FacKind::Val(v) | FacKind::Zext(v) | FacKind::Sext(v) => Some(v),
            _ => None,
        }
    }
}
impl std::fmt::Debug for Fac {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.kind() {
            FacKind::One => write!(f, "1"),
            FacKind::Val(v) => write!(f, "{v}"),
            FacKind::Zext(v) => write!(f, "z{v}"),
            FacKind::Sext(v) => write!(f, "s{v}"),
            FacKind::Iter(l) => write!(f, "{l}"),
            FacKind::Slot(s) => write!(f, "&{s}"),
            FacKind::Global(g) => write!(f, "&{g}"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Mono {
    pub a: Fac,
    pub b: Fac,
    pub k: i64,
}
pub const MAX_TERMS: usize = 6;

#[derive(Clone, Copy)]
pub struct Poly {
    pub c: i64,
    n: u8,
    t: [Mono; MAX_TERMS],
}
impl PartialEq for Poly {
    fn eq(&self, o: &Poly) -> bool {
        self.c == o.c && self.terms() == o.terms()
    }
}
impl Eq for Poly {}
impl std::fmt::Debug for Poly {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.c)?;
        for m in self.terms() {
            write!(f, " + {}*{:?}", m.k, m.a)?;
            if m.b != Fac::ONE {
                write!(f, "*{:?}", m.b)?;
            }
        }
        Ok(())
    }
}

impl Poly {
    pub fn konst(c: i64) -> Poly {
        Poly { c, n: 0, t: [Mono { a: Fac::ONE, b: Fac::ONE, k: 0 }; MAX_TERMS] }
    }
    pub fn atom(k: FacKind) -> Poly {
        let mut p = Poly::konst(0);
        p.t[0] = Mono { a: Fac::new(k), b: Fac::ONE, k: 1 };
        p.n = 1;
        p
    }
    pub fn terms(&self) -> &[Mono] {
        &self.t[..self.n as usize]
    }
    pub fn single(&self) -> Option<Value> {
        match self.terms() {
            [Mono { a, b: Fac::ONE, k: 1 }] => match a.kind() {
                FacKind::Val(v) => Some(v),
                _ => None,
            },
            _ => None,
        }
    }
    pub fn as_const(&self) -> Option<i64> {
        (self.n == 0).then_some(self.c)
    }
    fn add_mono(&mut self, m: Mono) -> Option<()> {
        if m.k == 0 {
            return Some(());
        }
        if m.a == Fac::ONE {
            self.c = self.c.wrapping_add(m.k);
            return Some(());
        }
        let n = self.n as usize;
        let at = self.t[..n].partition_point(|x| (x.a, x.b) < (m.a, m.b));
        if at < n && (self.t[at].a, self.t[at].b) == (m.a, m.b) {
            self.t[at].k = self.t[at].k.wrapping_add(m.k);
            if self.t[at].k == 0 {
                self.t.copy_within(at + 1..n, at);
                self.n -= 1;
            }
            return Some(());
        }
        if n == MAX_TERMS {
            return None;
        }
        self.t.copy_within(at..n, at + 1);
        self.t[at] = m;
        self.n += 1;
        Some(())
    }
    pub fn add_scaled(&self, o: &Poly, k: i64) -> Option<Poly> {
        let mut r = *self;
        r.c = r.c.wrapping_add(o.c.wrapping_mul(k));
        for m in o.terms() {
            r.add_mono(Mono { k: m.k.wrapping_mul(k), ..*m })?;
        }
        Some(r)
    }
    pub fn add(&self, o: &Poly) -> Option<Poly> {
        self.add_scaled(o, 1)
    }
    pub fn sub(&self, o: &Poly) -> Option<Poly> {
        self.add_scaled(o, -1)
    }
    pub fn beyond(&self, o: &Poly) -> Option<i64> {
        (self.terms() == o.terms()).then(|| self.c.wrapping_sub(o.c))
    }
    pub fn plus(&self, c: i64) -> Poly {
        let mut r = *self;
        r.c = r.c.wrapping_add(c);
        r
    }
    pub fn scale(&self, k: i64) -> Poly {
        Poly::konst(0).add_scaled(self, k).unwrap()
    }
    pub fn mul(&self, o: &Poly) -> Option<Poly> {
        let mut r = self.scale(o.c);
        for m in o.terms() {
            r.add_mono(Mono { k: m.k.wrapping_mul(self.c), ..*m })?;
            for x in self.terms() {
                if x.b != Fac::ONE || m.b != Fac::ONE {
                    return None;
                }
                let (a, b) = if x.a > m.a { (x.a, m.a) } else { (m.a, x.a) };
                r.add_mono(Mono { a, b, k: x.k.wrapping_mul(m.k) })?;
            }
        }
        Some(r)
    }
    pub fn wrapped(&self, bits: u32) -> Poly {
        if bits >= 64 {
            return *self;
        }
        let w = |v: i64| v << (64 - bits) >> (64 - bits);
        let mut r = Poly::konst(w(self.c));
        for m in self.terms() {
            r.add_mono(Mono { k: w(m.k), ..*m });
        }
        r
    }
    pub fn distance_from(&self, other: &Poly, bits: u32) -> Option<i64> {
        self.sub(other)?.wrapped(bits).as_const()
    }
    pub fn split_iter(&self, l: LoopId) -> Option<(Poly, Poly)> {
        let it = Fac::new(FacKind::Iter(l));
        let (mut rest, mut step) = (Poly::konst(self.c), Poly::konst(0));
        for m in self.terms() {
            if m.a == it && m.b == it {
                return None;
            }
            if m.a == it {
                step.add_mono(Mono { a: m.b, b: Fac::ONE, k: m.k })?;
            } else if m.b == it {
                step.add_mono(Mono { a: m.a, b: Fac::ONE, k: m.k })?;
            } else {
                rest.add_mono(*m)?;
            }
        }
        Some((rest, step))
    }
    pub fn all_factors(&self, mut f: impl FnMut(Fac) -> bool) -> bool {
        self.terms().iter().all(|m| f(m.a) && (m.b == Fac::ONE || f(m.b)))
    }
    pub fn map_coefficients(&self, f: impl Fn(i64) -> i64) -> Poly {
        let mut r = Poly::konst(f(self.c));
        for m in self.terms() {
            r.add_mono(Mono { k: f(m.k), ..*m });
        }
        r
    }
    pub fn divisible(&self, d: i64) -> bool {
        self.c % d == 0 && self.terms().iter().all(|m| m.k % d == 0)
    }
}
