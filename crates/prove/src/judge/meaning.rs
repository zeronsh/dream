use super::value::{LONGEST, Seq, V, all, mix};
use crate::term::{Arena, K, Op, Sort, T};
use dream_base::{FxHashMap, Symbol};

const DEEPEST: u32 = 3;
const FUEL: u32 = 30_000;
const ROUNDS: usize = 6;
pub const DOMAIN: [i128; 9] = [0, 1, 2, 3, 4, -1, 5, 6, 9];
const BITS: [u32; 10] = [8, 16, 32, 64, 64, 8, 16, 32, 64, 64];

pub fn wrapped(ty: u64, x: i128) -> i128 {
    let size = 1i128 << BITS[ty as usize];
    let low = x.rem_euclid(size);
    if ty < 5 && low >= size / 2 { low - size } else { low }
}

pub struct Model<'a> {
    pub ar: &'a Arena,
    pub salt: u64,
    pub style: u8,
    pub vals: Vec<Option<V>>,
    results: FxHashMap<(u64, Vec<V>), V>,
    fuel: u32,
}

pub struct Unfolded {
    pub app: T,
    pub is: T,
    pub unless: Vec<T>,
}

pub struct Local {
    pub given: FxHashMap<T, V>,
    lowest: T,
    bound: Vec<(u32, V)>,
}
impl Local {
    pub fn new(given: FxHashMap<T, V>) -> Local {
        Local { lowest: given.keys().min().copied().unwrap_or(T(u32::MAX)), given, bound: vec![] }
    }
    pub fn bound(first: u32, vals: Vec<V>) -> Local {
        Local { bound: vals.into_iter().enumerate().map(|(i, v)| (first + i as u32, v)).collect(), ..Local::new(FxHashMap::default()) }
    }
}

impl<'a> Model<'a> {
    pub fn new(ar: &'a Arena, salt: u64, unfolded: &[Unfolded]) -> Option<Model<'a>> {
        let mut m = Model { ar, salt, style: (salt % 5) as u8, vals: vec![], results: FxHashMap::default(), fuel: FUEL };
        for _ in 0..ROUNDS {
            m.vals.clear();
            for i in 0..ar.len() {
                m.fuel = FUEL;
                let v = m.node(T(i as u32), &mut Local::new(FxHashMap::default()));
                m.vals.push(v);
            }
            let mut results = FxHashMap::default();
            for u in unfolded {
                let args: Option<Vec<V>> = ar.args(u.app).iter().map(|a| m.value(*a).cloned()).collect();
                let applies = u.unless.iter().all(|t| m.holds(*t) == Some(false));
                if let (true, Some(args), Some(v)) = (applies, args, m.value(u.is)) {
                    results.insert((ar.payload(u.app), args), v.clone());
                }
            }
            if results == m.results {
                return Some(m);
            }
            m.results = results;
        }
        None
    }
    pub fn value(&self, t: T) -> Option<&V> {
        self.vals[t.0 as usize].as_ref()
    }
    pub fn holds(&self, t: T) -> Option<bool> {
        self.value(t)?.truth()
    }

    fn integer(&self, lo: i128, hi: i128, seed: u64) -> i128 {
        let r = mix((seed, 1u8));
        let small = |n: u64| {
            let from = if lo > 0 { lo } else if lo < 0 { -2 } else { 0 };
            (from + (r >> 8) as i128 % n as i128).clamp(lo, hi)
        };
        let edge = || {
            let near = (r >> 16) as i128 % 3;
            let power = 1i128 << (r >> 24) % 66;
            match r >> 8 & 7 {
                0 | 1 if hi < 1 << 100 => hi - near,
                2 if lo > -(1 << 100) => lo + near,
                3 | 4 => power - 1 + near,
                5 => 1 - near - power,
                6 => (mix((r, 2u8)) as i128) >> ((r >> 32) % 60),
                _ => near,
            }
            .clamp(lo, hi)
        };
        match (self.style, r % 4) {
            (0, _) => small(8),
            (1, _) => small(4),
            (2, 0 | 1) | (3, _) => edge(),
            (4, 0) => edge(),
            _ => small(6),
        }
    }
    pub fn sample(&self, k: K, seed: u64, depth: u32) -> V {
        let kind = self.ar.kind(k);
        match kind.sort {
            Sort::Bool => V::Bool(mix((seed, 3u8)) & 1 == 1),
            Sort::Int => V::Int(self.integer(kind.lo, kind.hi, seed)),
            Sort::Val => {
                let pick = mix((self.salt, k.0, seed % 3));
                if k == K::SEQ || kind.elem != K::VAL {
                    let huge = matches!(self.style, 3 | 4) && pick & 7 == 0;
                    let runs = (pick >> 8) % 5;
                    let one = |i: u64| {
                        let n = if huge && i == 0 { [LONGEST - 8, 1 << 40, LONGEST / 2][(pick >> 16) as usize % 3] } else { 1 };
                        let of = mix((self.salt, kind.elem.0, (pick >> (20 + i * 4)) & if self.style == 1 { 1 } else { 3 }));
                        (self.sample(kind.elem, of, depth + 1), n)
                    };
                    return V::Seq(Seq::of((0..runs).map(one)));
                }
                let shape = self.ar.shape_of(k);
                if shape.is_empty() || depth >= DEEPEST {
                    return V::Open(pick % 4);
                }
                let variant = (pick >> 8) as usize % shape.len();
                let fields = shape[variant].iter().enumerate().map(|(i, k)| self.sample(*k, mix((pick, i)), depth + 1));
                V::Mk(variant as u32, fields.collect())
            }
        }
    }

    pub fn node(&mut self, t: T, l: &mut Local) -> Option<V> {
        let ar = self.ar;
        let nd = ar.node(t);
        match nd.op {
            Op::Sym => return Some(self.sample(nd.k, mix((self.salt, 0u8, nd.payload)), 0)),
            Op::BVar => {
                let bound = l.bound.iter().rev().find(|b| b.0 as u64 == nd.payload).map(|b| b.1.clone());
                return Some(bound.unwrap_or_else(|| self.sample(nd.k, mix((self.salt, 1u8, nd.payload)), 0)));
            }
            Op::Forall => return Some(V::Bool(self.counterexample(t, l)?.is_none())),
            Op::Choice => {
                let found = self.counterexample(ar.arg(t, 0), l)?;
                return Some(found.map_or_else(|| self.sample(nd.k, 0, 0), |v| v[nd.payload as usize].clone()));
            }
            Op::Wit => {
                let p = ar.arg(t, 0);
                let (a, b) = (self.eval(ar.arg(p, 0), l)?, self.eval(ar.arg(p, 1), l)?);
                let (a, b) = (a.seq()?, b.seq()?);
                for (x, _) in a.runs().iter().chain(b.runs()) {
                    if a.count(x)? != b.count(x)? {
                        return Some(x.clone());
                    }
                }
                return Some(self.sample(nd.k, 0, 0));
            }
            _ => {}
        }
        let vals: Vec<Option<V>> = (0..nd_len(ar, t)).map(|i| self.eval(ar.arg(t, i), l)).collect();
        if nd.op == Op::Lin {
            return self.sum(ar.lin_const(t), ar.lin_coefs(t), &vals);
        }
        self.apply(nd.op, nd.k, nd.payload, &vals)
    }
    pub fn sum(&self, k: i128, coefs: &[i128], vals: &[Option<V>]) -> Option<V> {
        coefs.iter().zip(vals).try_fold(k, |s, (c, v)| s.checked_add(c.checked_mul(v.as_ref()?.int()?)?)).map(V::Int)
    }

    pub fn eval(&mut self, t: T, l: &mut Local) -> Option<V> {
        if let Some(v) = l.given.get(&t) {
            return Some(v.clone());
        }
        let free = self.ar.node(t).free as u32;
        let inside = l.bound.iter().any(|b| b.0 < free);
        if !inside && t < l.lowest && (t.0 as usize) < self.vals.len() {
            return self.vals[t.0 as usize].clone();
        }
        self.fuel = self.fuel.checked_sub(1)?;
        let v = self.node(t, l)?;
        if !inside && l.lowest != T(u32::MAX) {
            l.given.insert(t, v.clone());
        }
        Some(v)
    }
    pub fn afresh(&mut self, t: T, l: &mut Local) -> Option<V> {
        self.fuel = FUEL;
        self.eval(t, l)
    }

    fn domain(&self, k: K) -> Vec<V> {
        match self.ar.kind(k).sort {
            Sort::Int => DOMAIN.map(V::Int).to_vec(),
            Sort::Bool => vec![V::Bool(false), V::Bool(true)],
            Sort::Val => (0..3).map(|i| self.sample(k, i, 0)).collect(),
        }
    }
    pub fn tuples(&self, kinds: &[K]) -> Vec<Vec<V>> {
        let mut out: Vec<Vec<V>> = vec![vec![]];
        for k in kinds {
            let all = self.domain(*k);
            out = out.into_iter().flat_map(|t| all.iter().map(move |v| [&t[..], &[v.clone()]].concat())).collect();
        }
        out
    }
    fn counterexample(&mut self, f: T, l: &mut Local) -> Option<Option<Vec<V>>> {
        let (first, _) = self.ar.forall_shape(f);
        let kinds = self.ar.bvar_kinds(f);
        if kinds.len() > 3 {
            return None;
        }
        let mut unsure = false;
        for t in self.tuples(&kinds) {
            let deep = l.bound.len();
            l.bound.extend(t.iter().enumerate().map(|(i, v)| (first + i as u32, v.clone())));
            let r = self.eval(self.ar.arg(f, 0), l).and_then(|v| v.truth());
            l.bound.truncate(deep);
            match r {
                Some(false) => return Some(Some(t)),
                None => unsure = true,
                Some(true) => {}
            }
        }
        (!unsure).then_some(None)
    }

    fn rank(&self, key: u64, v: &V) -> i128 {
        match v {
            V::Int(i) => *i,
            V::Bool(b) => *b as i128,
            _ if key & 1 == 1 => mix((key, v)) as i128,
            _ => (mix((self.salt, key, v)) % 4) as i128,
        }
    }
    fn anything(&self, k: K, of: impl std::hash::Hash) -> Option<V> {
        Some(self.sample(k, mix((self.salt, of)), 0))
    }

    pub fn apply(&self, op: Op, k: K, payload: u64, a: &[Option<V>]) -> Option<V> {
        match op {
            Op::And | Op::Or => {
                let unit = op == Op::And;
                let r = all(a.iter().map(|x| Some(x.as_ref()?.truth()? == unit)))?;
                return Some(V::Bool(r == unit));
            }
            Op::Ite => {
                let c = a[0].as_ref()?.truth()?;
                return a[if c { 1 } else { 2 }].clone();
            }
            _ => {}
        }
        let a: Vec<&V> = a.iter().map(|x| x.as_ref()).collect::<Option<_>>()?;
        let int = |i: usize| a[i].int();
        let seq = |i: usize| a[i].seq();
        let odd = |k: K| Some(V::Seq(Seq::of([(self.sample(self.ar.kind(k).elem, mix((self.salt, &a)), 1), 3)])));
        Some(match op {
            Op::True => V::Bool(true),
            Op::False => V::Bool(false),
            Op::Mul => V::Int((0..a.len()).try_fold(1i128, |p, i| p.checked_mul(int(i)?))?),
            Op::Div | Op::Rem => {
                let (x, d) = (int(0)?, int(1)?);
                if d == 0 {
                    return self.anything(K::MATH, (op as u8, x));
                }
                let size = x.unsigned_abs() / d.unsigned_abs();
                let q = i128::try_from(size).ok()? * if (x < 0) == (d < 0) { 1 } else { -1 };
                V::Int(if op == Op::Div { q } else { x - q * d })
            }
            Op::Wrap => V::Int(wrapped(payload, int(0)?)),
            Op::BitAnd => V::Int(int(0)? & int(1)?),
            Op::BitOr => V::Int(int(0)? | int(1)?),
            Op::BitXor => V::Int(int(0)? ^ int(1)?),
            Op::Shl => match (int(0)?, int(1)?) {
                (x, n) if n < 0 => return self.anything(K::MATH, (op as u8, x, n)),
                (0, _) => V::Int(0),
                (x, n) => V::Int(x.checked_mul(1i128.checked_shl(u32::try_from(n).ok()?).filter(|p| *p > 0)?)?),
            },
            Op::Shr => match (int(0)?, int(1)?) {
                (x, n) if n < 0 => return self.anything(K::MATH, (op as u8, x, n)),
                (x, n) => V::Int(x >> n.min(127)),
            },
            Op::Big => V::Int(int(0)?.checked_add(int(1)?.checked_mul(int(2)?)?)?),
            Op::Not => V::Bool(!a[0].truth()?),
            Op::Iff | Op::Eq => V::Bool(a[0].same(a[1])?),
            Op::Le => V::Bool(int(0)? <= 0),
            Op::Tag => V::Int(match a[0] {
                V::Mk(v, _) => *v as i128,
                _ if payload <= 1 => 0,
                x => (mix((self.salt, x, 5u8)) % payload) as i128,
            }),
            Op::Mk => V::Mk((payload >> 32) as u32, a.into_iter().cloned().collect()),
            Op::Fld => match a[0] {
                V::Mk(v, f) if *v as u64 == payload >> 32 => f[payload as u32 as usize].clone(),
                V::Mk(..) => return self.anything(k, payload),
                x => return self.anything(k, (x, payload)),
            },
            Op::Upd => match a[0] {
                V::Mk(v, f) if *v as u64 == payload >> 32 => {
                    let mut f = f.to_vec();
                    f[payload as u32 as usize] = a[1].clone();
                    V::Mk(*v, f.into())
                }
                _ => return None,
            },
            Op::Len => V::Int(match a[0] {
                V::Seq(s) if s.len() <= LONGEST => s.len(),
                V::Seq(_) => return None,
                x => (mix((self.salt, x, 6u8)) % 5) as i128,
            }),
            Op::Sel => match (a[0], int(1)?) {
                (V::Seq(s), i) => match s.at(i) {
                    Some(v) => v.clone(),
                    None if self.ar.kind(k).sort == Sort::Int => V::Int(0),
                    None => match self.anything(k, i)? {
                        V::Seq(s) => V::Seq(s.blank()),
                        v => v,
                    },
                },
                (x, i) => return self.anything(k, (x, i)),
            },
            Op::Store => {
                let (s, i) = (seq(0)?, int(1)?);
                V::Seq(if i < 0 || i >= s.len() { s.clone() } else { s.with(i, a[2].clone()) })
            }
            Op::Sub => {
                let (s, lo, hi) = (seq(0)?, int(1)?, int(2)?);
                if lo < 0 || lo > hi || hi > s.len() {
                    return odd(k);
                }
                V::Seq(s.part(lo, hi))
            }
            Op::Cat => V::Seq(seq(0)?.then(seq(1)?)),
            Op::Rep => match int(1)? {
                n if !(0..=LONGEST).contains(&n) => V::Seq(Seq::of([(a[0].clone(), (mix((self.salt, n)) % 4) as i128)])),
                n => V::Seq(Seq::of([(a[0].clone(), n)])),
            },
            Op::Lit => V::Seq(Seq::of(a.into_iter().map(|v| (v.clone(), 1)))),
            Op::Str => V::Seq(Seq::of(Symbol(payload as u32).as_str().bytes().map(|b| (V::Int(b as i128), 1)))),
            Op::Diff => {
                let (x, y) = (seq(0)?, seq(1)?);
                let mut at = 0;
                for (u, v, i) in x.together(y) {
                    if !u.same(v)? {
                        at = i;
                        break;
                    }
                }
                V::Int(at)
            }
            Op::Cnt => match a[0] {
                V::Seq(s) => V::Int(s.count(a[1])?),
                _ => return None,
            },
            Op::Idx => V::Int(match seq(0)?.first(a[1])? {
                Some(i) => i,
                None => return self.anything(K::MATH, (op as u8, a[0], a[1])),
            }),
            Op::Rank => V::Int(self.rank(payload, a[0])),
            Op::Perm => {
                let (x, y) = (seq(0)?, seq(1)?);
                V::Bool(x.len() == y.len() && all(x.runs().iter().map(|(v, _)| Some(x.count(v)? == y.count(v)?)))?)
            }
            Op::Sorted => V::Bool(seq(0)?.runs().windows(2).all(|w| self.rank(payload, &w[0].0) <= self.rank(payload, &w[1].0))),
            Op::App if payload > u64::MAX - 10 => {
                let (ty, x) = (u64::MAX - payload, int(0)?);
                V::Int((x - wrapped(ty, x)) >> BITS[ty as usize])
            }
            Op::App => {
                let args: Vec<V> = a.into_iter().cloned().collect();
                return match self.results.get(&(payload, args.clone())) {
                    Some(v) => Some(v.clone()),
                    None => self.anything(k, (payload, args)),
                };
            }
            _ => return None,
        })
    }
}

fn nd_len(ar: &Arena, t: T) -> usize {
    ar.args(t).len()
}
