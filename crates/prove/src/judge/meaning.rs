use super::value::{Seq, V, all, longest, mix};
use crate::term::{Arena, K, Op, Sort, T};
use dream_base::{FxHashMap, FxHashSet, Symbol};

const DEEPEST: u32 = 3;
const HIGHEST: u64 = 1 << 40;
const FUEL: u32 = 30_000;
const ROUNDS: usize = 64;
const ROUNDS_THAT_ADD: usize = 2048;
const ROUNDS_WITHOUT_OLD: usize = 6;
const FEW: usize = 4;
const MOST_NESTED: usize = 5;
pub const DOMAIN: [i128; 9] = [0, 1, 2, 3, 4, -1, 5, 6, 9];

fn bits(ty: u64) -> u32 {
    [8, 16, 32, 64, dream_base::word::bits()][ty as usize % 5]
}

pub fn wrapped(ty: u64, x: i128) -> i128 {
    let size = 1i128 << bits(ty);
    let low = x.rem_euclid(size);
    if ty < 5 && low >= size / 2 { low - size } else { low }
}

type Results = FxHashMap<(u64, Vec<V>), V>;

pub struct Model<'a> {
    pub ar: &'a Arena,
    pub salt: u64,
    pub style: u8,
    pub vals: Vec<Option<V>>,
    told: &'a [bool],
    results: Results,
    open: FxHashSet<u64>,
    given: Given,
    fuel: u32,
}

#[cfg_attr(test, derive(Clone))]
pub struct Unfolded {
    pub app: T,
    pub is: T,
    pub unless: Vec<T>,
}

#[derive(Default)]
pub struct Local {
    lowest: Option<T>,
    bound: Vec<(u32, V)>,
}
impl Local {
    pub fn bound(first: u32, vals: Vec<V>) -> Local {
        Local { bound: vals.into_iter().enumerate().map(|(i, v)| (first + i as u32, v)).collect(), lowest: None }
    }
}

struct Given {
    turn: u32,
    at: Vec<(u32, Option<V>)>,
}

impl<'a> Model<'a> {
    pub fn new(ar: &'a Arena, salt: u64, told: &'a [bool], unfolded: &[Unfolded]) -> Model<'a> {
        let mut m = Model { ar, salt, style: (salt % 5) as u8, vals: vec![], told, results: FxHashMap::default(), open: FxHashSet::default(), given: Given { turn: 0, at: vec![(0, None); ar.len()] }, fuel: FUEL };
        while let Err(turns) = m.settle(told, unfolded) {
            m.open.extend(turns);
            m.results.clear();
            m.vals.clear();
        }
        assert!(!cfg!(test) || !salt.is_multiple_of(8) || m.is_settled(told));
        m
    }
    pub fn holds_all_calls(&self) -> bool {
        self.open.is_empty()
    }
    fn settle(&mut self, told: &[bool], unfolded: &[Unfolded]) -> Result<(), Vec<u64>> {
        let ar = self.ar;
        let kinds: FxHashMap<u64, K> = unfolded.iter().map(|u| (ar.payload(u.app), ar.node(u.app).k)).collect();
        let mut left = ROUNDS;
        let mut round = 0;
        loop {
            let mut touched = vec![false; ar.len()];
            for (i, told) in told.iter().enumerate() {
                let t = T(i as u32);
                let nd = ar.node(t);
                let stays = round > 0 && nd.op != Op::App && !ar.args(t).iter().any(|a| touched[a.0 as usize]);
                if stays {
                    continue;
                }
                self.fuel = FUEL;
                let v = if *told { self.node(t, &mut Local::default()) } else { None };
                if round == 0 {
                    self.vals.push(v);
                    continue;
                }
                touched[i] = nd.free > 0 || matches!(nd.op, Op::Forall | Op::Perm) || v != self.vals[i];
                self.vals[i] = v;
            }
            let mut results = if round < ROUNDS_WITHOUT_OLD { FxHashMap::default() } else { self.results.clone() };
            results.retain(|(f, _), v| self.belongs(kinds[f], v));
            for u in unfolded.iter().filter(|u| !self.open.contains(&ar.payload(u.app))) {
                let args: Option<Vec<V>> = ar.args(u.app).iter().map(|a| self.value(*a).cloned()).collect();
                let applies = u.unless.iter().all(|t| self.holds(*t) == Some(false));
                if let (true, Some(args), Some(v)) = (applies, args, self.value(u.is)) {
                    results.insert((ar.payload(u.app), args), v.clone());
                }
            }
            if results == self.results {
                return Ok(());
            }
            let only_adds = self.results.iter().all(|(at, v)| results.get(at) == Some(v));
            left -= !only_adds as usize;
            round += 1;
            if left == 0 || round == ROUNDS_THAT_ADD {
                let turns = |(a, b): (&Results, &Results)| a.iter().filter(|(at, v)| b.get(at) != Some(v)).map(|(at, _)| at.0).collect::<Vec<u64>>();
                return Err([turns((&self.results, &results)), turns((&results, &self.results))].concat());
            }
            self.results = results;
        }
    }
    fn belongs(&self, k: K, v: &V) -> bool {
        let kind = self.ar.kind(k);
        match v {
            V::Int(i) => kind.sort != Sort::Int || (kind.lo..=kind.hi).contains(i),
            V::Seq(s) => s.runs().iter().all(|(x, _)| self.belongs(kind.elem, x)),
            V::Mk(variant, fields) => self.ar.shape_of(k).get(*variant as usize).is_none_or(|of| of.iter().zip(fields.iter()).all(|(k, x)| self.belongs(*k, x))),
            V::Bool(_) | V::Open(_) => true,
        }
    }
    fn is_settled(&mut self, told: &[bool]) -> bool {
        (0..told.len()).filter(|i| told[*i]).all(|i| {
            self.fuel = FUEL;
            self.node(T(i as u32), &mut Local::default()) == self.vals[i]
        })
    }
    pub fn value(&self, t: T) -> Option<&V> {
        assert!(self.told[t.0 as usize]);
        self.vals[t.0 as usize].as_ref()
    }
    pub fn values<R>(&self, ts: &[T], run: impl FnOnce(&[Option<&V>]) -> R) -> R {
        let mut few = [None; FEW];
        if ts.len() > FEW {
            return run(&ts.iter().map(|t| self.value(*t)).collect::<Vec<_>>());
        }
        few.iter_mut().zip(ts).for_each(|(v, t)| *v = self.value(*t));
        run(&few[..ts.len()])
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
                        let n = if huge && i == 0 { [longest() - 8, (longest() + 1) >> 23, longest() / 2][(pick >> 16) as usize % 3] } else { 1 };
                        let of = mix((self.salt, kind.elem.0, (pick >> (20 + i * 4)) & if self.style == 1 { 1 } else { 3 }));
                        (self.sample(kind.elem, of, depth + 1), n)
                    };
                    return V::Seq(Seq::of((0..runs).map(one)));
                }
                let shape = self.ar.shape_of(k);
                if shape.is_empty() || depth >= DEEPEST {
                    return V::Open(HIGHEST + pick % 4);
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
        let apply = |m: &Model, vals: &[Option<&V>]| if nd.op == Op::Lin { m.sum(ar.lin_const(t), ar.lin_coefs(t), vals) } else { m.apply(nd.op, nd.k, nd.payload, vals) };
        if l.bound.is_empty() && l.lowest.is_none() {
            return self.values(ar.args(t), |vals| apply(self, vals));
        }
        match nd.op {
            Op::And | Op::Or => {
                let unit = nd.op == Op::And;
                return all(ar.args(t).iter().map(|a| Some(self.eval(*a, l)?.truth()? == unit))).map(|r| V::Bool(r == unit));
            }
            Op::Ite => {
                let c = self.eval(ar.arg(t, 0), l)?.truth()?;
                return self.eval(ar.arg(t, if c { 1 } else { 2 }), l);
            }
            _ => {}
        }
        if ar.args(t).len() > FEW {
            let vals: Vec<Option<V>> = ar.args(t).iter().map(|a| self.eval(*a, l)).collect();
            return apply(self, &vals.iter().map(|v| v.as_ref()).collect::<Vec<_>>());
        }
        let mut vals = [const { None }; FEW];
        for (v, a) in vals.iter_mut().zip(ar.args(t)) {
            *v = self.eval(*a, l);
        }
        apply(self, &vals.each_ref().map(|v| v.as_ref())[..ar.args(t).len()])
    }
    pub fn sum(&self, k: i128, coefs: &[i128], vals: &[Option<&V>]) -> Option<V> {
        coefs.iter().zip(vals).try_fold(k, |s, (c, v)| s.checked_add(c.checked_mul((*v)?.int()?)?)).map(V::Int)
    }

    fn told_here(&self, t: T, l: &Local) -> Option<&V> {
        let (turn, v) = &self.given.at[t.0 as usize];
        v.as_ref().filter(|_| l.lowest.is_some() && *turn == self.given.turn)
    }
    pub fn eval(&mut self, t: T, l: &mut Local) -> Option<V> {
        if let Some(v) = self.told_here(t, l) {
            return Some(v.clone());
        }
        let free = self.ar.node(t).free as u32;
        let inside = l.bound.iter().any(|b| b.0 < free);
        if !inside && l.lowest.is_none_or(|low| t < low) && (t.0 as usize) < self.vals.len() {
            return self.value(t).cloned();
        }
        self.fuel = self.fuel.checked_sub(1)?;
        let v = self.node(t, l)?;
        if !inside && l.lowest.is_some() {
            self.given.at[t.0 as usize] = (self.given.turn, Some(v.clone()));
        }
        Some(v)
    }
    pub fn given(&mut self, of: impl IntoIterator<Item = (T, V)>) -> Local {
        self.given.turn += 1;
        let mut lowest = T(u32::MAX);
        for (t, v) in of {
            lowest = lowest.min(t);
            self.given.at[t.0 as usize] = (self.given.turn, Some(v));
        }
        Local { lowest: Some(lowest), bound: vec![] }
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
    pub fn tuples(&self, kinds: &[K]) -> impl Iterator<Item = Vec<V>> + use<> {
        let all: Vec<Vec<V>> = kinds.iter().map(|k| self.domain(*k)).collect();
        let many = all.iter().map(|d| d.len()).product();
        (0..many).map(move |mut i| {
            let mut t: Vec<V> = all.iter().rev().map(|d| (d[i % d.len()].clone(), i /= d.len()).0).collect();
            t.reverse();
            t
        })
    }
    fn counterexample(&mut self, f: T, l: &mut Local) -> Option<Option<Vec<V>>> {
        let (first, _) = self.ar.forall_shape(f);
        let kinds = self.ar.bvar_kinds(f);
        if kinds.len() > 3 || first as usize + kinds.len() > MOST_NESTED {
            return None;
        }
        let body = self.ar.arg(f, 0);
        let split = self.ar.op(body) == Op::Or && self.told_here(body, l).is_none();
        let parts = if split { self.ar.args(body) } else { &[body] };
        let from = |t: T| (self.ar.node(t).free as usize).saturating_sub(first as usize).min(kinds.len());
        let mut by = vec![vec![]; kinds.len() + 1];
        parts.iter().for_each(|t| by[from(*t)].push(*t));
        let domains: Vec<Vec<V>> = kinds.iter().map(|k| self.domain(*k)).collect();
        let deep = l.bound.len();
        let mut unsure = false;
        if self.is_false_for(&by, &domains, first, true, l, &mut unsure) {
            return Some(Some(l.bound.drain(deep..).map(|b| b.1).collect()));
        }
        (!unsure).then_some(None)
    }
    fn is_false_for(&mut self, by: &[Vec<T>], domains: &[Vec<V>], next: u32, sure: bool, l: &mut Local, unsure: &mut bool) -> bool {
        let mut sure = sure;
        for t in &by[0] {
            match self.eval(*t, l).and_then(|v| v.truth()) {
                Some(true) => return false,
                Some(false) => {}
                None => sure = false,
            }
        }
        let Some((domain, domains)) = domains.split_first() else {
            *unsure |= !sure;
            return sure;
        };
        for v in domain {
            if !sure && *unsure {
                return false;
            }
            l.bound.push((next, v.clone()));
            if self.is_false_for(&by[1..], domains, next + 1, sure, l, unsure) {
                return true;
            }
            l.bound.pop();
        }
        false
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

    fn part(&self, k: K, whole: &V, payload: u64) -> Option<V> {
        let v = self.anything(k, (whole, payload))?;
        Some(if let V::Open(n) = whole { v.below(*n) } else { v })
    }

    pub fn apply(&self, op: Op, k: K, payload: u64, a: &[Option<&V>]) -> Option<V> {
        match op {
            Op::And | Op::Or => {
                let unit = op == Op::And;
                let r = all(a.iter().map(|x| Some((*x)?.truth()? == unit)))?;
                return Some(V::Bool(r == unit));
            }
            Op::Ite => {
                let c = a[0]?.truth()?;
                return a[if c { 1 } else { 2 }].cloned();
            }
            _ => {}
        }
        let (mut few, mut many) = ([&V::Bool(false); FEW], vec![]);
        let a: &[&V] = if a.len() > FEW {
            many.extend(a.iter().copied().collect::<Option<Vec<_>>>()?);
            &many
        } else {
            for (v, x) in few.iter_mut().zip(a) {
                *v = (*x)?;
            }
            &few[..a.len()]
        };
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
                (x, n) if n < 0 => V::Int(x),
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
            Op::Mk => V::Mk((payload >> 32) as u32, a.iter().copied().cloned().collect()),
            Op::Fld => match a[0] {
                V::Mk(v, f) if *v as u64 == payload >> 32 => f[payload as u32 as usize].clone(),
                V::Mk(..) => return self.anything(k, payload),
                x => return self.part(k, x, payload),
            },
            Op::Upd => match a[0] {
                V::Mk(0, f) => {
                    let mut f = f.to_vec();
                    f[payload as usize] = a[1].clone();
                    V::Mk(0, f.into())
                }
                _ => return None,
            },
            Op::Len => V::Int(match a[0] {
                V::Seq(s) if s.len() <= longest() => s.len(),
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
                n if !(0..=longest()).contains(&n) => V::Seq(Seq::of([(a[0].clone(), (mix((self.salt, n)) % 4) as i128)])),
                n => V::Seq(Seq::of([(a[0].clone(), n)])),
            },
            Op::Lit => V::Seq(Seq::of(a.iter().map(|v| ((*v).clone(), 1)))),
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
                V::Int((x - wrapped(ty, x)) >> bits(ty))
            }
            Op::App if a.len() == 1 && self.ar.holds_a_part(payload) => return self.part(k, a[0], payload),
            Op::App if self.open.contains(&payload) => return None,
            Op::App => {
                let args: Vec<V> = a.iter().copied().cloned().collect();
                return match self.results.get(&(payload, args.clone())) {
                    Some(v) => Some(v.clone()),
                    None => self.anything(k, (payload, args)),
                };
            }
            _ => return None,
        })
    }
}
