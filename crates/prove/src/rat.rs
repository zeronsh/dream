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
        let a = self.n.checked_mul(o.d).ok_or(TooBig)?;
        let b = o.n.checked_mul(self.d).ok_or(TooBig)?;
        Rat::new(a.checked_add(b).ok_or(TooBig)?, self.d.checked_mul(o.d).ok_or(TooBig)?)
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
        Ok(self.n.checked_mul(o.d).ok_or(TooBig)? < o.n.checked_mul(self.d).ok_or(TooBig)?)
    }
}
