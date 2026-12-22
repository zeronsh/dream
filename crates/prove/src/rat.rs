use crate::term::gcd;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rat {
    pub n: i128,
    pub d: i128,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TooBig;
pub type R<X> = Result<X, TooBig>;

impl Rat {
    pub const ZERO: Rat = Rat { n: 0, d: 1 };
    pub const ONE: Rat = Rat { n: 1, d: 1 };
    pub fn int(n: i128) -> Rat {
        Rat { n, d: 1 }
    }
    pub fn new(n: i128, d: i128) -> R<Rat> {
        if n == i128::MIN || d == i128::MIN {
            return Err(TooBig);
        }
        if d == 1 {
            return Ok(Rat { n, d });
        }
        let g = gcd(n, d);
        let s = if d < 0 { -g } else { g };
        Ok(Rat { n: n / s, d: d / s })
    }
    pub fn is_zero(self) -> bool {
        self.n == 0
    }
    pub fn is_int(self) -> bool {
        self.d == 1
    }
    pub fn floor(self) -> i128 {
        self.n.div_euclid(self.d)
    }
    pub fn neg(self) -> Rat {
        Rat { n: -self.n, d: self.d }
    }
    pub fn add(self, o: Rat) -> R<Rat> {
        if self.d == 1 && o.d == 1 {
            return Rat::new(self.n.checked_add(o.n).ok_or(TooBig)?, 1);
        }
        let g = gcd(self.d, o.d);
        let a = self.n.checked_mul(o.d / g).ok_or(TooBig)?;
        let b = o.n.checked_mul(self.d / g).ok_or(TooBig)?;
        let n = a.checked_add(b).ok_or(TooBig)?;
        let h = gcd(n, g).max(1);
        Rat::new(n / h, (self.d / g).checked_mul(o.d / h).ok_or(TooBig)?)
    }
    pub fn sub(self, o: Rat) -> R<Rat> {
        self.add(o.neg())
    }
    pub fn mul(self, o: Rat) -> R<Rat> {
        if self.d == 1 && o.d == 1 {
            return Rat::new(self.n.checked_mul(o.n).ok_or(TooBig)?, 1);
        }
        let g = gcd(self.n, o.d).max(1);
        let h = gcd(o.n, self.d).max(1);
        Rat::new((self.n / g).checked_mul(o.n / h).ok_or(TooBig)?, (self.d / h).checked_mul(o.d / g).ok_or(TooBig)?)
    }
    pub fn div(self, o: Rat) -> R<Rat> {
        if o.n == 0 {
            return Err(TooBig);
        }
        self.mul(if o.n < 0 { Rat { n: -o.d, d: -o.n } } else { Rat { n: o.d, d: o.n } })
    }
    pub fn less(self, o: Rat) -> R<bool> {
        if self.d == o.d {
            return Ok(self.n < o.n);
        }
        if let (Some(a), Some(b)) = (self.n.checked_mul(o.d), o.n.checked_mul(self.d)) {
            return Ok(a < b);
        }
        let (mut a, mut b) = ((self.n, self.d), (o.n, o.d));
        loop {
            let (x, y) = (a.0.div_euclid(a.1), b.0.div_euclid(b.1));
            if x != y {
                return Ok(x < y);
            }
            let (r, s) = (a.0 - x * a.1, b.0 - y * b.1);
            if r == 0 || s == 0 {
                return Ok(r == 0 && s != 0);
            }
            (a, b) = ((b.1, s), (a.1, r));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn huge_denominators() {
        let w = 1i128 << 64;
        let near = |k: i128| Rat::new(w * (w >> 2) + k, w).unwrap();
        assert!(near(1).less(near(3)).unwrap() && !near(3).less(near(1)).unwrap() && !near(3).less(near(3)).unwrap());
        let (a, b) = (Rat::new(i128::MAX - 2, w - 1).unwrap(), Rat::new(i128::MAX - 1, w - 1).unwrap());
        assert!(a.less(b).unwrap() && !b.less(a).unwrap());
        assert!(!Rat::new(i128::MAX, 3).unwrap().less(Rat::new(i128::MAX - 1, 5).unwrap()).unwrap());
        assert!(b.neg().less(a.neg()).unwrap() && a.neg().less(b).unwrap());
        assert_eq!(Rat::new(1, w).unwrap().add(Rat::new(w - 1, w).unwrap()), Ok(Rat::ONE));
        assert_eq!(Rat::new(1, 6).unwrap().add(Rat::new(1, 10).unwrap()), Rat::new(4, 15));
        assert_eq!(Rat::new(w + 1, w).unwrap().sub(Rat::new(1, w).unwrap()), Ok(Rat::ONE));
    }
}
