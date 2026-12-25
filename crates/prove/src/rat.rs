use crate::term::gcd;
use dream_base::FxHashMap;
use std::cell::RefCell;
use std::cmp::Ordering;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rat {
    pub n: i128,
    pub d: i128,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TooBig;
pub type R<X> = Result<X, TooBig>;

type Digits = Vec<u32>;
const MOST_DIGITS: usize = 40;
const MOST_KEPT: usize = 1 << 16;
const WORK_OF_ONE: u64 = 40;

#[derive(Default)]
struct Kept {
    all: Vec<(Digits, Digits)>,
    at: FxHashMap<(Digits, Digits), usize>,
    work: u64,
}

thread_local! {
    static KEPT: RefCell<Kept> = RefCell::default();
}

pub fn forget_large() {
    KEPT.with_borrow_mut(|k| {
        if !k.all.is_empty() {
            *k = Kept::default();
        }
    });
}
pub fn work_of_large() -> u64 {
    KEPT.with_borrow_mut(|k| std::mem::take(&mut k.work))
}

fn digits(mut x: u128) -> Digits {
    let mut v = vec![];
    while x != 0 {
        v.push(x as u32);
        x >>= 32;
    }
    v
}
fn trim(mut v: Digits) -> Digits {
    while v.last() == Some(&0) {
        v.pop();
    }
    v
}
fn small(v: &[u32]) -> Option<i128> {
    if v.len() > 4 {
        return None;
    }
    i128::try_from(v.iter().rev().fold(0u128, |x, &d| x << 32 | d as u128)).ok()
}
fn order(a: &[u32], b: &[u32]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}
fn sum(a: &[u32], b: &[u32]) -> Digits {
    let mut out = vec![];
    let mut carry = 0u64;
    for i in 0..a.len().max(b.len()) {
        carry += *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
        out.push(carry as u32);
        carry >>= 32;
    }
    out.push(carry as u32);
    trim(out)
}
fn difference(a: &[u32], b: &[u32]) -> Digits {
    let mut out = vec![];
    let mut borrow = 0i64;
    for i in 0..a.len() {
        borrow += a[i] as i64 - *b.get(i).unwrap_or(&0) as i64;
        out.push(borrow as u32);
        borrow >>= 32;
    }
    trim(out)
}
fn product(a: &[u32], b: &[u32]) -> Digits {
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &y) in b.iter().enumerate() {
            carry += x as u64 * y as u64 + out[i + j] as u64;
            out[i + j] = carry as u32;
            carry >>= 32;
        }
        out[i + b.len()] = carry as u32;
    }
    trim(out)
}
fn divide(a: &[u32], b: &[u32]) -> (Digits, Digits) {
    if order(a, b) == Ordering::Less {
        return (vec![], a.to_vec());
    }
    if let [d] = *b {
        let (mut q, mut rest) = (vec![0; a.len()], 0u64);
        for i in (0..a.len()).rev() {
            let x = rest << 32 | a[i] as u64;
            q[i] = (x / d as u64) as u32;
            rest = x % d as u64;
        }
        return (trim(q), digits(rest as u128));
    }
    let (n, shift) = (b.len(), b[b.len() - 1].leading_zeros());
    let up = |v: &[u32]| -> Digits {
        let mut out: Digits = (0..v.len()).map(|i| v[i] << shift | if i > 0 { (v[i - 1] as u64 >> (32 - shift)) as u32 } else { 0 }).collect();
        out.push((v[v.len() - 1] as u64 >> (32 - shift)) as u32);
        out
    };
    let (mut u, v) = (up(a), up(b));
    let mut q = vec![0u32; a.len() - n + 1];
    for j in (0..q.len()).rev() {
        let top = (u[j + n] as u64) << 32 | u[j + n - 1] as u64;
        let (mut guess, mut rest) = (top / v[n - 1] as u64, top % v[n - 1] as u64);
        while guess >> 32 != 0 || guess * v[n - 2] as u64 > (rest << 32 | u[j + n - 2] as u64) {
            guess -= 1;
            rest += v[n - 1] as u64;
            if rest >> 32 != 0 {
                break;
            }
        }
        let mut borrow = 0i64;
        let mut carry = 0u64;
        for i in 0..=n {
            carry += guess * if i < n { v[i] as u64 } else { 0 };
            borrow += u[i + j] as i64 - (carry as u32) as i64;
            u[i + j] = borrow as u32;
            borrow >>= 32;
            carry >>= 32;
        }
        if borrow < 0 {
            guess -= 1;
            let mut carry = 0u64;
            for i in 0..=n {
                carry += u[i + j] as u64 + if i < n { v[i] as u64 } else { 0 };
                u[i + j] = carry as u32;
                carry >>= 32;
            }
        }
        q[j] = guess as u32;
    }
    u.truncate(n);
    let rest = (0..n).map(|i| (u[i] as u64 >> shift | if i + 1 < n { (u[i + 1] as u64) << (32 - shift) } else { 0 }) as u32).collect();
    (trim(q), trim(rest))
}
fn common(a: &[u32], b: &[u32]) -> Digits {
    let (mut a, mut b) = (a.to_vec(), b.to_vec());
    while !b.is_empty() {
        let rest = divide(&a, &b).1;
        (a, b) = (b, rest);
    }
    a
}

struct Large {
    negative: bool,
    n: Digits,
    d: Digits,
}
impl Large {
    fn reduced(self) -> R<Rat> {
        let g = common(&self.n, &self.d);
        let (n, d) = if g == [1] { (self.n, self.d) } else { (divide(&self.n, &g).0, divide(&self.d, &g).0) };
        if let (Some(n), Some(d)) = (small(&n), small(&d)) {
            return Ok(Rat { n: if self.negative { -n } else { n }, d });
        }
        if n.len() > MOST_DIGITS || d.len() > MOST_DIGITS {
            return Err(TooBig);
        }
        KEPT.with_borrow_mut(|k| {
            k.work += WORK_OF_ONE;
            let next = k.all.len();
            if next >= MOST_KEPT {
                return Err(TooBig);
            }
            let key = (n, d);
            let at = *k.at.entry(key.clone()).or_insert(next);
            if at == next {
                k.all.push(key);
            }
            let at = at as i128 + 1;
            Ok(Rat { n: if self.negative { -at } else { at }, d: 0 })
        })
    }
}

impl Rat {
    pub const ZERO: Rat = Rat { n: 0, d: 1 };
    pub const ONE: Rat = Rat { n: 1, d: 1 };
    pub fn int(n: i128) -> Rat {
        debug_assert!(n != i128::MIN);
        Rat { n, d: 1 }
    }
    pub fn whole(n: i128) -> R<Rat> {
        Rat::new(n, 1)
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
    fn large(self) -> Large {
        let negative = self.n < 0;
        if self.d != 0 {
            return Large { negative, n: digits(self.n.unsigned_abs()), d: digits(self.d as u128) };
        }
        KEPT.with_borrow(|k| {
            let (n, d) = k.all[self.n.unsigned_abs() as usize - 1].clone();
            Large { negative, n, d }
        })
    }
    pub fn is_zero(self) -> bool {
        self.n == 0
    }
    pub fn is_int(self) -> bool {
        self.d == 1 || self.d == 0 && self.large().d == [1]
    }
    pub fn as_int(self) -> Option<i128> {
        (self.d == 1).then_some(self.n)
    }
    pub fn floor(self) -> Option<i128> {
        if self.d != 0 {
            return Some(self.n.div_euclid(self.d));
        }
        let x = self.large();
        let (q, rest) = divide(&x.n, &x.d);
        let q = small(&q)?;
        let q = if !x.negative { q } else { -q - !rest.is_empty() as i128 };
        (q != i128::MIN).then_some(q)
    }
    pub fn neg(self) -> Rat {
        Rat { n: -self.n, d: self.d }
    }
    pub fn add(self, o: Rat) -> R<Rat> {
        if self.d == 1 && o.d == 1 {
            if let Some(n) = self.n.checked_add(o.n).filter(|n| *n != i128::MIN) {
                return Ok(Rat { n, d: 1 });
            }
        } else if self.d != 0
            && o.d != 0
            && let Some(r) = self.add_small(o)
        {
            return Ok(r);
        }
        let (a, b) = (self.large(), o.large());
        let (x, y, d) = (product(&a.n, &b.d), product(&b.n, &a.d), product(&a.d, &b.d));
        if a.negative == b.negative {
            return Large { negative: a.negative, n: sum(&x, &y), d }.reduced();
        }
        let less = order(&x, &y) == Ordering::Less;
        let n = if less { difference(&y, &x) } else { difference(&x, &y) };
        Large { negative: a.negative != less, n, d }.reduced()
    }
    fn add_small(self, o: Rat) -> Option<Rat> {
        let g = gcd(self.d, o.d);
        let n = self.n.checked_mul(o.d / g)?.checked_add(o.n.checked_mul(self.d / g)?)?;
        let h = gcd(n, g).max(1);
        Rat::new(n / h, (self.d / g).checked_mul(o.d / h)?).ok()
    }
    pub fn sub(self, o: Rat) -> R<Rat> {
        self.add(o.neg())
    }
    pub fn mul(self, o: Rat) -> R<Rat> {
        if self.d == 1 && o.d == 1 {
            if let Some(n) = self.n.checked_mul(o.n).filter(|n| *n != i128::MIN) {
                return Ok(Rat { n, d: 1 });
            }
        } else if self.d != 0
            && o.d != 0
            && let Some(r) = self.mul_small(o)
        {
            return Ok(r);
        }
        let (a, b) = (self.large(), o.large());
        Large { negative: a.negative != b.negative, n: product(&a.n, &b.n), d: product(&a.d, &b.d) }.reduced()
    }
    fn mul_small(self, o: Rat) -> Option<Rat> {
        let g = gcd(self.n, o.d).max(1);
        let h = gcd(o.n, self.d).max(1);
        Rat::new((self.n / g).checked_mul(o.n / h)?, (self.d / h).checked_mul(o.d / g)?).ok()
    }
    pub fn div(self, o: Rat) -> R<Rat> {
        if o.n == 0 {
            return Err(TooBig);
        }
        if o.d == 0 {
            let x = o.large();
            return self.mul(Large { negative: x.negative, n: x.d, d: x.n }.reduced()?);
        }
        self.mul(if o.n < 0 { Rat { n: -o.d, d: -o.n } } else { Rat { n: o.d, d: o.n } })
    }
    pub fn less(self, o: Rat) -> bool {
        if self.d == o.d && self.d != 0 {
            return self.n < o.n;
        }
        if self.d != 0
            && o.d != 0
            && let (Some(a), Some(b)) = (self.n.checked_mul(o.d), o.n.checked_mul(self.d))
        {
            return a < b;
        }
        if (self.n < 0) != (o.n < 0) {
            return self.n < 0;
        }
        let (a, b) = (self.large(), o.large());
        let found = order(&product(&a.n, &b.d), &product(&b.n, &a.d));
        found == if a.negative { Ordering::Greater } else { Ordering::Less }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn huge_denominators() {
        let w = 1i128 << 64;
        let near = |k: i128| Rat::new(w * (w >> 2) + k, w).unwrap();
        assert!(near(1).less(near(3)) && !near(3).less(near(1)) && !near(3).less(near(3)));
        let (a, b) = (Rat::new(i128::MAX - 2, w - 1).unwrap(), Rat::new(i128::MAX - 1, w - 1).unwrap());
        assert!(a.less(b) && !b.less(a));
        assert!(!Rat::new(i128::MAX, 3).unwrap().less(Rat::new(i128::MAX - 1, 5).unwrap()));
        assert!(b.neg().less(a.neg()) && a.neg().less(b));
        assert_eq!(Rat::new(1, w).unwrap().add(Rat::new(w - 1, w).unwrap()), Ok(Rat::ONE));
        assert_eq!(Rat::new(1, 6).unwrap().add(Rat::new(1, 10).unwrap()), Rat::new(4, 15));
        assert_eq!(Rat::new(w + 1, w).unwrap().sub(Rat::new(1, w).unwrap()), Ok(Rat::ONE));
    }
    #[test]
    fn numbers_past_two_words() {
        let mut state = 0x9e3779b97f4a7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for round in 0..20000 {
            let mut some = || {
                let (bits, by) = (next() % 126 + 1, next() % 100 + 1);
                let n = ((next() as i128) << 64 | next() as i128) >> (127 - bits);
                let d = ((next() as i128 & i64::MAX as i128) << 64 | next() as i128) >> (127 - by);
                Rat::new(n, d.max(1)).unwrap()
            };
            let (a, b, c) = (some(), some(), some());
            let (s, p) = (a.add(b).unwrap(), a.mul(b).unwrap());
            assert_eq!(s.sub(b), Ok(a), "{round}");
            assert_eq!(s.mul(c), a.mul(c).unwrap().add(b.mul(c).unwrap()), "{round}");
            assert_eq!(p.mul(c), a.mul(b.mul(c).unwrap()), "{round}");
            if !b.is_zero() {
                assert_eq!(p.div(b), Ok(a));
                assert_eq!(a.div(b).unwrap().mul(b), Ok(a));
            }
            assert_eq!(a.less(b), a.sub(b).unwrap().less(Rat::ZERO));
            assert_eq!(p.less(s), p.sub(s).unwrap().less(Rat::ZERO));
            if let Some(f) = p.floor() {
                let f = Rat::int(f);
                assert!(!p.less(f) && p.less(f.add(Rat::ONE).unwrap()));
                assert_eq!(p.is_int(), p == f);
            }
            if round % 100 == 0 {
                forget_large();
            }
        }
    }
}
