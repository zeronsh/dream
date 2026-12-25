use dream_base::hash::FxHasher;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

pub use dream_base::word::longest;

#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum V {
    Int(i128),
    Bool(bool),
    Seq(Seq),
    Mk(u32, Rc<[V]>),
    Open(u64),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Seq(Rc<Vec<(V, i128)>>);

pub fn mix(parts: impl Hash) -> u64 {
    let mut h = FxHasher::default();
    parts.hash(&mut h);
    let mut z = h.finish().wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ z >> 31
}

impl V {
    pub fn below(self, whole: u64) -> V {
        match self {
            V::Open(n) => V::Open(whole.saturating_sub(1 + n % 4)),
            V::Seq(s) => V::Seq(Seq::of(s.0.iter().map(|(v, n)| (v.clone().below(whole), *n)))),
            V::Mk(i, fields) => V::Mk(i, fields.iter().map(|f| f.clone().below(whole)).collect()),
            v => v,
        }
    }
    pub fn int(&self) -> Option<i128> {
        if let V::Int(i) = self { Some(*i) } else { None }
    }
    pub fn truth(&self) -> Option<bool> {
        if let V::Bool(b) = self { Some(*b) } else { None }
    }
    pub fn seq(&self) -> Option<&Seq> {
        if let V::Seq(s) = self { Some(s) } else { None }
    }
    pub fn same(&self, o: &V) -> Option<bool> {
        match (self, o) {
            (V::Int(a), V::Int(b)) => Some(a == b),
            (V::Bool(a), V::Bool(b)) => Some(a == b),
            (V::Open(a), V::Open(b)) => Some(a == b),
            (V::Mk(a, x), V::Mk(b, y)) => {
                if a != b || x.len() != y.len() {
                    return Some(false);
                }
                all(x.iter().zip(y.iter()).map(|(x, y)| x.same(y)))
            }
            (V::Seq(a), V::Seq(b)) => {
                if a.len() != b.len() {
                    return Some(false);
                }
                all(a.together(b).map(|(x, y, ..)| x.same(y)))
            }
            _ => None,
        }
    }
}

pub fn all(xs: impl Iterator<Item = Option<bool>>) -> Option<bool> {
    let mut sure = Some(true);
    for x in xs {
        match x {
            Some(false) => return Some(false),
            None => sure = None,
            Some(true) => {}
        }
    }
    sure
}

impl Seq {
    pub fn of(runs: impl IntoIterator<Item = (V, i128)>) -> Seq {
        let mut out: Vec<(V, i128)> = vec![];
        for (v, n) in runs {
            match out.last_mut() {
                _ if n <= 0 => {}
                Some(last) if last.0 == v => last.1 += n,
                _ => out.push((v, n)),
            }
        }
        Seq(Rc::new(out))
    }
    pub fn runs(&self) -> &[(V, i128)] {
        &self.0
    }
    pub fn len(&self) -> i128 {
        self.0.iter().map(|r| r.1).sum()
    }
    pub fn at(&self, mut i: i128) -> Option<&V> {
        if i < 0 {
            return None;
        }
        for (v, n) in self.0.iter() {
            if i < *n {
                return Some(v);
            }
            i -= n;
        }
        None
    }
    pub fn part(&self, lo: i128, hi: i128) -> Seq {
        let mut start = 0;
        Seq::of(self.0.iter().map(|(v, n)| {
            let (from, to) = (start.max(lo), (start + n).min(hi));
            start += n;
            (v.clone(), to - from)
        }))
    }
    pub fn then(&self, o: &Seq) -> Seq {
        Seq::of(self.0.iter().chain(o.0.iter()).cloned())
    }
    pub fn blank(&self) -> Seq {
        Seq::of(self.0.iter().map(|(v, n)| {
            let v = match v {
                V::Int(_) => V::Int(0),
                V::Seq(s) => V::Seq(s.blank()),
                v => v.clone(),
            };
            (v, *n)
        }))
    }
    pub fn with(&self, i: i128, v: V) -> Seq {
        self.part(0, i).then(&Seq::of([(v, 1)])).then(&self.part(i + 1, self.len()))
    }
    pub fn count(&self, x: &V) -> Option<i128> {
        self.0.iter().try_fold(0, |n, r| Some(n + if r.0.same(x)? { r.1 } else { 0 }))
    }
    pub fn first(&self, x: &V) -> Option<Option<i128>> {
        let mut at = 0;
        for (v, n) in self.0.iter() {
            if v.same(x)? {
                return Some(Some(at));
            }
            at += n;
        }
        Some(None)
    }
    pub fn together<'a>(&'a self, o: &'a Seq) -> impl Iterator<Item = (&'a V, &'a V, i128)> {
        let (mut i, mut j, mut a, mut b, mut at) = (0, 0, 0, 0, 0);
        std::iter::from_fn(move || {
            let (x, y) = (self.0.get(i)?, o.0.get(j)?);
            let here = at;
            let step = (x.1 - a).min(y.1 - b);
            (a, b, at) = (a + step, b + step, at + step);
            if a == x.1 {
                (i, a) = (i + 1, 0);
            }
            if b == y.1 {
                (j, b) = (j + 1, 0);
            }
            Some((&x.0, &y.0, here))
        })
    }
}
