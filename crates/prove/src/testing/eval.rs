use crate::smt::rules::WRAP_QUOTIENT;
use crate::term::{Arena, K, Op, Sort, T, int_ty_of, wrap_const};
use dream_base::{FxHashMap, Symbol};
use std::hash::{Hash, Hasher};

#[derive(Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum V {
    Int(i128),
    Bool(bool),
    Seq(Vec<V>),
    Mk(u32, Vec<V>),
    Elem(u32),
}
impl V {
    pub fn int(&self) -> i128 {
        if let V::Int(i) = self { *i } else { panic!("{self:?}") }
    }
    pub fn bool(&self) -> bool {
        if let V::Bool(b) = self { *b } else { panic!("{self:?}") }
    }
    pub fn seq(&self) -> &[V] {
        if let V::Seq(s) = self { s } else { panic!("{self:?}") }
    }
}

pub fn default_of(ar: &Arena, k: K) -> V {
    match ar.kind(k).sort {
        Sort::Int => V::Int(0),
        Sort::Bool => V::Bool(false),
        Sort::Val if k == K::VAL => V::Elem(0),
        Sort::Val => V::Seq(vec![]),
    }
}

pub struct Eval<'a> {
    pub ar: &'a Arena,
    pub env: FxHashMap<T, V>,
    memo: FxHashMap<T, V>,
    witness: FxHashMap<T, Vec<i128>>,
    pub seed: u64,
}

impl<'a> Eval<'a> {
    pub fn new(ar: &'a Arena, env: FxHashMap<T, V>, seed: u64) -> Self {
        Eval { ar, env, memo: FxHashMap::default(), witness: FxHashMap::default(), seed }
    }
    pub fn eval(&mut self, t: T) -> Option<V> {
        if let Some(v) = self.env.get(&t).or_else(|| self.memo.get(&t)) {
            return Some(v.clone());
        }
        let v = self.compute(t)?;
        if self.ar.node(t).free == 0 {
            self.memo.insert(t, v.clone());
        }
        Some(v)
    }
    fn compute(&mut self, t: T) -> Option<V> {
        let ar = self.ar;
        let nd = ar.node(t);
        if nd.op == Op::Forall {
            let (base, n) = ar.forall_shape(t);
            let body = ar.arg(t, 0);
            if ar.bvar_kinds(t).iter().any(|k| ar.kind(*k).sort != Sort::Int) {
                return None;
            }
            let vars: Vec<T> = (0..n).map(|i| find_bvar(ar, body, base + i)).collect();
            let saved: Vec<(T, Option<V>)> = vars.iter().map(|v| (*v, self.env.get(v).cloned())).collect();
            let restore = |env: &mut FxHashMap<T, V>| {
                for (v, x) in &saved {
                    match x {
                        Some(x) => env.insert(*v, x.clone()),
                        None => env.remove(v),
                    };
                }
            };
            let mut idx = vec![-1i128; n as usize];
            loop {
                for (v, i) in vars.iter().zip(&idx) {
                    self.env.insert(*v, V::Int(*i));
                }
                let r = self.eval(body)?.bool();
                if !r {
                    self.witness.insert(t, idx.clone());
                    restore(&mut self.env);
                    return Some(V::Bool(false));
                }
                let mut k = 0;
                while k < idx.len() {
                    idx[k] += 1;
                    if idx[k] < 14 {
                        break;
                    }
                    idx[k] = -1;
                    k += 1;
                }
                if k == idx.len() {
                    break;
                }
            }
            restore(&mut self.env);
            return Some(V::Bool(true));
        }
        if nd.op == Op::Choice {
            let f = ar.arg(t, 0);
            self.eval(f)?;
            return Some(V::Int(self.witness.get(&f).map_or(0, |w| w[nd.payload as usize])));
        }
        if nd.op == Op::Wit {
            let p = ar.arg(t, 0);
            let (a, b) = (self.eval(ar.arg(p, 0))?, self.eval(ar.arg(p, 1))?);
            let (a, b) = (a.seq(), b.seq());
            let count = |s: &[V], x: &V| s.iter().filter(|y| *y == x).count();
            return Some(a.iter().chain(b).find(|x| count(a, x) != count(b, x)).cloned().unwrap_or(default_of(ar, nd.k)));
        }
        if nd.op == Op::App && nd.payload > WRAP_QUOTIENT - 10 {
            let (ty, x) = (int_ty_of(WRAP_QUOTIENT - nd.payload), self.eval(ar.arg(t, 0))?.int());
            return Some(V::Int((x - wrap_const(ty, x)) >> ty.bits()));
        }
        if nd.op == Op::Ite {
            let c = self.eval(ar.arg(t, 0))?.bool();
            return self.eval(ar.arg(t, if c { 1 } else { 2 }));
        }
        let a: Vec<V> = ar.args(t).iter().map(|x| self.eval(*x)).collect::<Option<_>>()?;
        let elem = default_of(ar, nd.k);
        Some(match nd.op {
            Op::True => V::Bool(true),
            Op::False => V::Bool(false),
            Op::Lin => V::Int(a.iter().zip(ar.lin_coefs(t)).fold(ar.lin_const(t), |s, (v, c)| s + v.int() * c)),
            Op::Mul => V::Int(a.iter().try_fold(1i128, |p, v| p.checked_mul(v.int()))?),
            Op::Div => V::Int(if a[1].int() == 0 { 7 } else { a[0].int() / a[1].int() }),
            Op::Rem => V::Int(if a[1].int() == 0 { 3 } else { a[0].int() % a[1].int() }),
            Op::Wrap => V::Int(wrap_const(int_ty_of(nd.payload), a[0].int())),
            Op::BitAnd => V::Int(a[0].int() & a[1].int()),
            Op::BitOr => V::Int(a[0].int() | a[1].int()),
            Op::BitXor => V::Int(a[0].int() ^ a[1].int()),
            Op::Shl => V::Int(if (0..64).contains(&a[1].int()) { a[0].int() << a[1].int() } else { return None }),
            Op::Shr => V::Int(if (0..100).contains(&a[1].int()) { a[0].int() >> a[1].int() } else { return None }),
            Op::Not => V::Bool(!a[0].bool()),
            Op::And => V::Bool(a.iter().all(|x| x.bool())),
            Op::Or => V::Bool(a.iter().any(|x| x.bool())),
            Op::Iff | Op::Eq => V::Bool(a[0] == a[1]),
            Op::Le => V::Bool(a[0].int() <= 0),
            Op::Tag => V::Int(if let V::Mk(v, _) = a[0] { v as i128 } else { return None }),
            Op::Mk => V::Mk(ar.mk_shape(t).0, a),
            Op::Fld => match &a[0] {
                V::Mk(v, f) if *v as u64 == nd.payload >> 32 => f[nd.payload as u32 as usize].clone(),
                _ => elem,
            },
            Op::Upd => {
                let V::Mk(v, mut f) = a[0].clone() else { return None };
                let (variant, i) = ar.upd_place(t);
                if v == variant {
                    f[i as usize] = a[1].clone();
                }
                V::Mk(v, f)
            }
            Op::Len => V::Int(a[0].seq().len() as i128),
            Op::Sel => usize::try_from(a[1].int()).ok().and_then(|i| a[0].seq().get(i).cloned()).unwrap_or(elem),
            Op::Store => {
                let mut s = a[0].seq().to_vec();
                if let Some(x) = usize::try_from(a[1].int()).ok().and_then(|i| s.get_mut(i)) {
                    *x = a[2].clone();
                }
                V::Seq(s)
            }
            Op::Sub => {
                let s = a[0].seq();
                let (lo, hi) = (a[1].int(), a[2].int());
                if 0 <= lo && lo <= hi && hi <= s.len() as i128 { V::Seq(s[lo as usize..hi as usize].to_vec()) } else { V::Seq(vec![elem_default(ar, nd.k); 2]) }
            }
            Op::Cat => V::Seq([a[0].seq(), a[1].seq()].concat()),
            Op::Rep => V::Seq(if (0..300).contains(&a[1].int()) { vec![a[0].clone(); a[1].int() as usize] } else { vec![] }),
            Op::Lit => V::Seq(a),
            Op::Str => V::Seq(Symbol(nd.payload as u32).as_str().bytes().map(|b| V::Int(b as i128)).collect()),
            Op::Diff => {
                let (x, y) = (a[0].seq(), a[1].seq());
                V::Int((0..x.len().min(y.len())).find(|&i| x[i] != y[i]).unwrap_or(0) as i128)
            }
            Op::Cnt => V::Int(a[0].seq().iter().filter(|x| **x == a[1]).count() as i128),
            Op::Idx => V::Int(a[0].seq().iter().position(|x| *x == a[1]).map_or(-1, |i| i as i128)),
            Op::Rank => V::Int(if let V::Elem(e) = a[0] { e as i128 / 2 } else { return None }),
            Op::Perm => {
                let (mut x, mut y) = (a[0].seq().to_vec(), a[1].seq().to_vec());
                x.sort();
                y.sort();
                V::Bool(x == y)
            }
            Op::Sorted => {
                let key = |v: &V| match v {
                    V::Int(i) => *i,
                    V::Elem(e) => *e as i128 / 2,
                    _ => 0,
                };
                V::Bool(a[0].seq().windows(2).all(|w| key(&w[0]) <= key(&w[1])))
            }
            Op::App => {
                let mut h = dream_base::hash::FxHasher::default();
                (self.seed, nd.payload, &a).hash(&mut h);
                let r = h.finish();
                match nd.sort {
                    Sort::Bool => V::Bool(r & 1 == 1),
                    Sort::Int => V::Int((r % 5) as i128),
                    Sort::Val => V::Elem((r % 4) as u32),
                }
            }
            _ => return None,
        })
    }
}
fn elem_default(ar: &Arena, k: K) -> V {
    default_of(ar, ar.kind(k).elem)
}
fn find_bvar(ar: &Arena, t: T, i: u32) -> T {
    let nd = ar.node(t);
    if nd.op == Op::BVar && nd.payload == i as u64 {
        return t;
    }
    if nd.free as u32 <= i {
        return T::NONE;
    }
    ar.args(t).iter().map(|a| find_bvar(ar, *a, i)).find(|r| r.is_some()).unwrap_or(T::NONE)
}
