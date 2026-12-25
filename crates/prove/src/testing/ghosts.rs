use super::fuzz::Rand;
use super::program::{load, prove_only_the_program};
use crate::Options;
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Ty {
    Int(&'static str, i128, i128),
    Seq,
    Tree,
    Trees,
}
#[derive(Clone, PartialEq, Debug)]
enum V {
    Int(i128),
    Bool(bool),
    Leaf,
    Fork(Vec<V>),
    List(Vec<V>),
}
type B = Box<E>;
#[derive(Clone, Debug)]
enum E {
    Is(V),
    Var(usize),
    Plus(B, i128),
    Sum(B, B),
    Len(B),
    Front(B),
    Rest(B),
    Last(B),
    Test(&'static str, B, B),
    Leaf(B),
    Both(&'static str, B, B),
    Not(B),
    If(B, B, B),
    Kids(B, usize, B, B),
    Each(bool, usize, B, B, B),
    Call(usize, Vec<E>),
    At(B, B),
    Every(B, B),
    Sorted(B),
    Shuffled(B, B),
}
enum S {
    Set(E, E),
    Swap(E, E),
    Push(E),
    Pop,
    Truncate(E),
    If(E, Vec<S>, Vec<S>),
    Each(E, Vec<S>),
}
const NAMES: [&str; 6] = ["x", "y", "z", "i", "j", "ks"];
const CHANGED: [&str; 6] = ["x[..]", "y", "z", "i", "j", "old(x)[..]"];
const OLD: usize = 5;
const RESULT: usize = 6;
const NAT: Ty = Ty::Int("usize", 0, u64::MAX as i128);
const WHOLE: Ty = Ty::Int("i64", i64::MIN as i128, i64::MAX as i128);
const BYTE: Ty = Ty::Int("u8", 0, 255);

struct Function {
    params: Vec<Ty>,
    is_bool: bool,
    body: E,
    ensures: Option<E>,
}
struct Claim {
    name: String,
    params: Vec<Ty>,
    given: E,
    does: Vec<S>,
    says: E,
    text: String,
}

struct Machine<'a> {
    functions: &'a [Function],
    fuel: u32,
    open: Vec<(usize, Vec<V>)>,
    turned: Option<usize>,
}
type Env = [Option<V>; 7];

impl Machine<'_> {
    fn int(&mut self, e: &E, env: &mut Env) -> Option<i128> {
        let V::Int(n) = self.eval(e, env)? else { panic!("{e:?}") };
        Some(n)
    }
    fn holds(&mut self, e: &E, env: &mut Env) -> Option<bool> {
        let V::Bool(b) = self.eval(e, env)? else { panic!("{e:?}") };
        Some(b)
    }
    fn list(&mut self, e: &E, env: &mut Env) -> Option<Vec<V>> {
        let V::List(l) = self.eval(e, env)? else { panic!("{e:?}") };
        Some(l)
    }
    fn within<R>(&mut self, slot: usize, v: V, env: &mut Env, f: impl FnOnce(&mut Self, &mut Env) -> R) -> R {
        let before = env[slot].replace(v);
        let r = f(self, env);
        env[slot] = before;
        r
    }
    fn eval(&mut self, e: &E, env: &mut Env) -> Option<V> {
        self.fuel = self.fuel.checked_sub(1)?;
        Some(match e {
            E::Is(v) => v.clone(),
            E::Var(i) => env[*i].clone()?,
            E::Plus(a, k) => V::Int(self.int(a, env)? + k),
            E::Sum(a, b) => V::Int(self.int(a, env)?.checked_add(self.int(b, env)?)?),
            E::Len(a) => V::Int(self.list(a, env)?.len() as i128),
            E::Front(a) => V::List(self.list(a, env)?.split_last()?.1.to_vec()),
            E::Rest(a) => V::List(self.list(a, env)?.split_first()?.1.to_vec()),
            E::Last(a) => self.list(a, env)?.last()?.clone(),
            E::Test(op, a, b) => {
                let (a, b) = (self.eval(a, env)?, self.eval(b, env)?);
                V::Bool(match (*op, a, b) {
                    ("<", V::Int(a), V::Int(b)) => a < b,
                    ("<=", V::Int(a), V::Int(b)) => a <= b,
                    (op, a, b) => (a == b) == (op == "=="),
                })
            }
            E::Leaf(a) => V::Bool(self.eval(a, env)? == V::Leaf),
            E::Both(op, a, b) => {
                let a = self.holds(a, env)?;
                V::Bool(match *op {
                    "&&" => a && self.holds(b, env)?,
                    "||" => a || self.holds(b, env)?,
                    _ => !a || self.holds(b, env)?,
                })
            }
            E::Not(a) => V::Bool(!self.holds(a, env)?),
            E::If(c, a, b) => {
                let c = self.holds(c, env)?;
                self.eval(if c { a } else { b }, env)?
            }
            E::Kids(t, slot, a, b) => match self.eval(t, env)? {
                V::Fork(ks) => self.within(*slot, V::List(ks), env, |m, env| m.eval(b, env))?,
                _ => self.eval(a, env)?,
            },
            E::Each(all, slot, lo, hi, p) => {
                let (lo, hi) = (self.int(lo, env)?, self.int(hi, env)?);
                if hi - lo > 300 {
                    return None;
                }
                let mut found = false;
                for i in lo..hi {
                    found |= self.within(*slot, V::Int(i), env, |m, env| m.holds(p, env))? != *all;
                }
                V::Bool(found != *all)
            }
            E::Call(f, args) => {
                let functions = self.functions;
                let given = args.iter().map(|a| self.eval(a, env)).collect::<Option<Vec<V>>>()?;
                let fits = |(v, t): (&V, &Ty)| if let (V::Int(n), Ty::Int(_, lo, hi)) = (v, t) { lo <= n && n <= hi } else { true };
                if !given.iter().zip(&functions[*f].params).all(fits) {
                    return None;
                }
                let near = |v: &V| !matches!(v, V::Int(n) if n.abs() > 200);
                let too_deep = self.open.len() > 80;
                if self.open.iter().any(|o| o.0 == *f && o.1 == given) || too_deep && self.open.iter().all(|o| o.1.iter().all(near)) {
                    self.turned = Some(*f);
                    return None;
                }
                if too_deep {
                    return None;
                }
                let mut inner: Env = Default::default();
                given.iter().enumerate().for_each(|(i, v)| inner[i] = Some(v.clone()));
                self.open.push((*f, given));
                let r = self.eval(&functions[*f].body, &mut inner);
                self.open.pop();
                r?
            }
            E::At(a, i) => {
                let (a, i) = (self.list(a, env)?, self.int(i, env)?);
                a.get(usize::try_from(i).ok()?)?.clone()
            }
            E::Every(a, p) => {
                let mut all = true;
                for v in self.list(a, env)? {
                    all &= self.within(4, v, env, |m, env| m.holds(p, env))?;
                }
                V::Bool(all)
            }
            E::Sorted(a) => V::Bool(numbers(&self.list(a, env)?).is_sorted()),
            E::Shuffled(a, b) => {
                let (mut a, mut b) = (numbers(&self.list(a, env)?), numbers(&self.list(b, env)?));
                a.sort_unstable();
                b.sort_unstable();
                V::Bool(a == b)
            }
        })
    }
    fn run(&mut self, all: &[S], env: &mut Env) -> Option<()> {
        for s in all {
            let mut x = self.list(&E::Var(0), env)?;
            let at = |m: &mut Self, i: &E, env: &mut Env| usize::try_from(m.int(i, env)?).ok().filter(|i| *i < x.len());
            match s {
                S::Set(i, v) => {
                    let (i, v) = (at(self, i, env)?, self.eval(v, env)?);
                    x[i] = v;
                }
                S::Swap(i, j) => {
                    let (i, j) = (at(self, i, env)?, at(self, j, env)?);
                    x.swap(i, j);
                }
                S::Push(v) => x.push(self.eval(v, env)?),
                S::Pop => _ = x.pop(),
                S::Truncate(n) => x.truncate(usize::try_from(self.int(n, env)?).ok()?),
                S::If(c, a, b) => {
                    let c = self.holds(c, env)?;
                    self.run(if c { a } else { b }, env)?;
                    continue;
                }
                S::Each(_, all) => {
                    for i in 0..x.len() {
                        self.within(3, V::Int(i as i128), env, |m, env| m.run(all, env))?;
                    }
                    continue;
                }
            }
            env[0] = Some(V::List(x));
        }
        Some(())
    }
}
fn numbers(l: &[V]) -> Vec<i128> {
    l.iter().map(|v| if let V::Int(n) = v { *n } else { panic!("{v:?}") }).collect()
}

fn values(t: Ty) -> Vec<V> {
    let ints = |l: &[i128]| V::List(l.iter().map(|n| V::Int(*n)).collect());
    match t {
        Ty::Int(_, lo, hi) => [0, 1, 2, 3, 6, -1, -2, -4, hi, lo].into_iter().filter(|n| lo <= *n && *n <= hi).map(V::Int).collect(),
        Ty::Seq => vec![ints(&[]), ints(&[0]), ints(&[1]), ints(&[0, 1]), ints(&[2, 0]), ints(&[0, 0, 1])],
        Ty::Tree => {
            let small = [V::Leaf, V::Fork(vec![]), V::Fork(vec![V::Leaf])];
            let larger = [V::Fork(small[1..].to_vec()), V::Fork(vec![small[2].clone(); 2])];
            small.into_iter().chain(larger).collect()
        }
        Ty::Trees => vec![V::List(vec![]), V::List(vec![V::Leaf]), V::List(vec![V::Fork(vec![V::Leaf]), V::Leaf]), V::List(vec![V::Fork(vec![]); 3])],
    }
}

fn points(params: &[Ty]) -> Vec<Env> {
    let mut all: Vec<Env> = vec![Default::default()];
    for (k, t) in params.iter().enumerate() {
        let with = |e: &Env| {
            let one = |v| {
                let mut e = e.clone();
                e[k] = Some(v);
                e
            };
            values(*t).into_iter().map(one).collect::<Vec<_>>()
        };
        all = all.iter().flat_map(with).collect();
    }
    all
}

struct Gen {
    r: Rand,
    functions: Vec<Function>,
}
fn bx(e: E) -> B {
    Box::new(e)
}
fn int(n: i128) -> E {
    E::Is(V::Int(n))
}
fn test(op: &'static str, a: E, b: E) -> E {
    E::Test(op, bx(a), bx(b))
}
fn both(op: &'static str, a: E, b: E) -> E {
    E::Both(op, bx(a), bx(b))
}
fn len(e: E) -> E {
    E::Len(bx(e))
}
fn truth() -> E {
    test("==", int(1), int(1))
}

impl Gen {
    fn one_of<T: Clone>(&mut self, v: &[T]) -> T {
        v[self.r.below(v.len() as u64) as usize].clone()
    }
    fn chance(&mut self, of: u64) -> bool {
        self.r.below(of) == 0
    }
    fn ty(&mut self) -> Ty {
        self.one_of(&[NAT, NAT, NAT, WHOLE, WHOLE, BYTE, Ty::Seq, Ty::Seq, Ty::Tree, Ty::Trees])
    }
    fn constant(&mut self, t: Ty) -> E {
        E::Is(match t {
            Ty::Int(_, lo, hi) => V::Int(self.one_of(&[0, 0, 1, 1, 2, -1, lo, hi]).clamp(lo, hi)),
            Ty::Seq => V::List((0..self.r.below(3)).map(|_| V::Int(self.r.below(2) as i128)).collect()),
            Ty::Tree => V::Leaf,
            Ty::Trees => V::List(vec![V::Leaf; self.r.below(3) as usize]),
        })
    }
    fn small(&mut self, e: E, t: Ty) -> E {
        match t {
            Ty::Int(_, _, hi) => {
                let (op, k) = self.one_of(&[("==", 0), ("==", 0), ("<=", 1), ("!=", 3), ("<=", 0), ("<=", hi), ("!=", hi)]);
                test(op, e, int(k))
            }
            Ty::Seq | Ty::Trees => {
                let (op, k) = self.one_of(&[("==", 0), ("<=", 1), ("!=", 2)]);
                test(op, len(e), int(k))
            }
            Ty::Tree => E::Leaf(bx(e)),
        }
    }
    fn next(&mut self, e: E, t: Ty) -> (E, E) {
        match t {
            Ty::Int(..) => {
                let (op, by) = self.one_of(&[("<", -1), ("<", -1), ("<", -1), ("<=", -1), ("!=", -1), ("<", -2), ("!=", 1)]);
                if t == WHOLE && self.chance(3) { (test("<", e.clone(), int(0)), E::Plus(bx(e), 1)) } else { (test(op, int(0), e.clone()), E::Plus(bx(e), by)) }
            }
            Ty::Seq | Ty::Trees => {
                let less = if self.chance(2) { E::Front(bx(e.clone())) } else { E::Rest(bx(e.clone())) };
                (test("<", int(0), len(e)), less)
            }
            Ty::Tree => (E::Not(bx(E::Leaf(bx(e.clone())))), e),
        }
    }
    fn args(&mut self, params: &[Ty]) -> (E, Vec<E>) {
        let mut given = truth();
        let mut out = vec![];
        if self.chance(2) {
            let i = self.r.below(params.len() as u64) as usize;
            let (c, less) = self.next(E::Var(i), params[i]);
            return (c, (0..params.len()).map(|j| if i == j { less.clone() } else { E::Var(j) }).collect());
        }
        for (i, t) in params.iter().enumerate() {
            let me = E::Var(i);
            out.push(match self.r.below(7) {
                0 | 1 => me,
                6 if matches!(t, Ty::Int(..)) => E::Plus(bx(me), 1),
                2 => self.constant(*t),
                3 => {
                    let same: Vec<usize> = (0..params.len()).filter(|j| params[*j] == *t).collect();
                    E::Var(self.one_of(&same))
                }
                _ => {
                    let (c, less) = self.next(me, *t);
                    given = if matches!(given, E::Test(_, ref a, _) if matches!(**a, E::Is(V::Int(1)))) { c } else { both("&&", given, c) };
                    less
                }
            });
        }
        (given, out)
    }
    fn functions(&mut self) {
        while self.functions.len() < 3 {
            let (me, is_bool) = (self.functions.len(), !self.chance(3));
            let (t, u) = (self.ty(), self.ty());
            let pair = t == Ty::Tree || self.chance(2);
            let params = if t == Ty::Tree { [vec![Ty::Tree, u], vec![Ty::Trees, u]] } else { [vec![t, u], vec![t, u]] };
            for (i, params) in params.into_iter().enumerate().take(if pair { 2 } else { 1 }) {
                let (x, y) = (E::Var(0), E::Var(1));
                let other = if params[0] == u && self.chance(5) { x.clone() } else { y.clone() };
                let last = if !is_bool {
                    int(self.r.below(2) as i128)
                } else if self.chance(4) {
                    self.small(y.clone(), u)
                } else {
                    truth()
                };
                let whom = if pair { me + 1 - i } else { me };
                let body = if t == Ty::Tree && i == 0 {
                    E::Kids(bx(x), 5, bx(last), bx(E::Call(whom, vec![E::Var(5), other])))
                } else {
                    let (go, less) = self.next(x.clone(), params[0]);
                    let mut again = E::Call(if t == Ty::Tree { me + 1 } else { whom }, vec![less, other]);
                    if t == Ty::Tree {
                        let of_last = E::Call(me, vec![E::Last(bx(x)), y]);
                        again = if is_bool { both("&&", again, of_last) } else { E::Sum(bx(again), bx(of_last)) };
                    } else {
                        again = match self.r.below(5) {
                            0 if is_bool => E::Not(bx(again)),
                            1 if is_bool => both("&&", again, self.small(y, u)),
                            0 | 1 => E::Plus(bx(again), self.one_of(&[1, 1, 2, -1])),
                            2 if !is_bool && u == WHOLE => E::Sum(bx(again), bx(y)),
                            _ => again,
                        };
                    }
                    E::If(bx(go), bx(again), bx(last))
                };
                self.functions.push(Function { params, is_bool, body, ensures: None });
            }
        }
        for f in 0..self.functions.len() {
            if self.chance(3) {
                let mut e = self.promise(f);
                if self.chance(3) {
                    e = both("&&", e, self.promise(f));
                }
                self.functions[f].ensures = Some(e);
            }
        }
    }
    fn promise(&mut self, f: usize) -> E {
        let (params, is_bool) = (self.functions[f].params.clone(), self.functions[f].is_bool);
        let (given, args) = self.args(&params);
        let (r, again) = (E::Var(RESULT), E::Call(f, args));
        let says = match self.r.below(5) {
            0 | 1 if is_bool => r,
            0 => test("<=", int(self.r.below(2) as i128), r),
            1 => test("<=", r, int(3)),
            2 if is_bool => both("implies", again, r),
            2 => test("<=", again, r),
            3 if !is_bool => test("==", r, E::Plus(bx(again), self.one_of(&[0, 1]))),
            3 => test("==", r, again),
            _ => {
                let i = self.r.below(params.len() as u64) as usize;
                let small = self.small(E::Var(i), params[i]);
                let one = if is_bool { r } else { test("==", r, int(0)) };
                both("implies", one, small)
            }
        };
        both("implies", given, says)
    }
    fn about(&mut self, params: &[Ty], free: bool) -> Option<E> {
        let fit: Vec<usize> = (0..self.functions.len()).filter(|f| self.functions[*f].params.iter().all(|t| params.contains(t))).collect();
        if fit.is_empty() {
            return None;
        }
        let f = self.one_of(&fit);
        let mut args = vec![];
        for t in self.functions[f].params.clone() {
            let same: Vec<usize> = (0..params.len()).filter(|j| params[*j] == t).collect();
            args.push(if free { E::Var(self.one_of(&same)) } else { self.constant(t) });
        }
        let is_bool = self.functions[f].is_bool;
        let call = E::Call(f, args);
        Some(if is_bool {
            call
        } else {
            let op = self.one_of(&["==", "<=", "<="]);
            test(op, int(self.r.below(2) as i128), call)
        })
    }
    fn each(&mut self, params: &[Ty]) -> Option<E> {
        let ints: Vec<usize> = (0..params.len()).filter(|i| matches!(params[*i], Ty::Int(..))).collect();
        let lists: Vec<usize> = (0..params.len()).filter(|i| matches!(params[*i], Ty::Seq | Ty::Trees)).collect();
        let (n, k) = if !ints.is_empty() && (lists.is_empty() || self.chance(2)) {
            let i = self.one_of(&ints);
            (E::Var(i), params[i])
        } else if !lists.is_empty() {
            (len(E::Var(self.one_of(&lists))), NAT)
        } else {
            return None;
        };
        let slot = if self.chance(4) && !ints.is_empty() { self.one_of(&ints) } else { 3 };
        let mut own: Vec<(usize, Ty)> = params.iter().copied().enumerate().collect();
        own.retain(|o| o.0 != slot);
        own.push((slot, k));
        let fit: Vec<usize> = (0..self.functions.len()).filter(|f| self.functions[*f].is_bool && self.functions[*f].params.iter().all(|t| own.iter().any(|o| o.1 == *t))).collect();
        let args = |g: &mut Gen, inner: usize| {
            let f = *fit.get(g.r.below(fit.len().max(1) as u64) as usize)?;
            let tys = g.functions[f].params.clone();
            Some(E::Call(f, tys.iter().map(|t| if *t == k { E::Var(inner) } else { E::Var(own.iter().find(|o| o.1 == *t).unwrap().0) }).collect()))
        };
        let body = match args(self, slot) {
            Some(c) if !self.chance(4) => c,
            _ => self.small(E::Var(slot), k),
        };
        let body = if self.chance(3) {
            let inner = match args(self, 4) {
                Some(c) => c,
                None => self.small(E::Var(4), k),
            };
            let lo = if self.chance(2) { int(0) } else { E::Var(slot) };
            both("&&", body, E::Each(!self.chance(4), 4, bx(lo), bx(E::Plus(bx(E::Var(slot)), self.r.below(3) as i128)), bx(inner)))
        } else {
            body
        };
        let hi = if self.chance(3) { E::Plus(bx(n), 1) } else { n };
        Some(E::Each(!self.chance(5), slot, bx(int(self.r.below(2) as i128)), bx(hi), bx(body)))
    }
    fn of_lists(&mut self, all: &[usize], params: &[Ty]) -> E {
        let (a, b, i) = (E::Var(self.one_of(all)), E::Var(self.one_of(all)), E::Var(3));
        let (n, m) = (len(a.clone()), len(b.clone()));
        let at = |l: &E, i: &E| E::At(bx(l.clone()), bx(i.clone()));
        let each = |p: E| E::Each(true, 3, bx(int(0)), bx(n.clone()), bx(p));
        let ints = |t: Ty| (0..params.len()).find(|i| params[*i] == t).map(E::Var);
        match (self.r.below(9), ints(NAT), ints(WHOLE)) {
            (0, ..) => E::Sorted(bx(a)),
            (1, ..) => E::Shuffled(bx(a), bx(b)),
            (2, ..) => test(self.one_of(&["==", "<="]), n, m),
            (3, ..) => test("==", a, b),
            (4, _, Some(z)) => E::Every(bx(a), bx(test("<=", E::Var(4), z))),
            (5, Some(y), Some(z)) => both(self.one_of(&["&&", "implies"]), test("<", y.clone(), n), test("==", at(&a, &y), z)),
            (6, ..) => each(both("&&", test("<", i.clone(), m), test("==", at(&a, &i), at(&b, &i)))),
            (7, ..) => both("implies", E::Sorted(bx(a.clone())), each(test("<=", at(&a, &int(0)), at(&a, &i)))),
            _ => {
                let p = self.small(at(&a, &i), WHOLE);
                each(p)
            }
        }
    }
    fn goal(&mut self, params: &[Ty]) -> E {
        let i = self.r.below(params.len() as u64) as usize;
        let lists: Vec<usize> = (0..params.len()).filter(|i| params[*i] == Ty::Seq).collect();
        let other = match self.r.below(6) {
            0 | 1 => self.about(params, true),
            2 => self.each(params),
            3 if !lists.is_empty() => Some(self.of_lists(&lists, params)),
            _ => None,
        };
        match other {
            Some(e) => e,
            None => self.small(E::Var(i), params[i]),
        }
    }
    fn likely(&mut self, params: &[Ty], make: impl Fn(&mut Gen) -> E) -> E {
        let (all, is_true) = (points(params), self.chance(2));
        for _ in 0..30 {
            let e = make(self);
            let mut m = Machine { functions: &self.functions, fuel: 0, open: vec![], turned: None };
            let mut found = [0; 2];
            for at in all.iter().step_by(all.len() / 60 + 1) {
                m.fuel = 1000;
                m.open.clear();
                if let Some(holds) = m.holds(&e, &mut at.clone()) {
                    found[holds as usize] += 1;
                }
            }
            if is_true && found[0] == 0 && found[1] > 0 || found[0] > 0 && found[0] * 4 < found[1] {
                return e;
            }
        }
        make(self)
    }
    fn hints(&mut self, params: &[Ty], most: u64) -> E {
        let mut all = truth();
        for i in 0..self.r.below(most + 1) {
            if let Some(e) = self.about(params, i == 0) {
                all = both("&&", all, e);
            }
        }
        all
    }
    fn shape(&mut self) -> Vec<Ty> {
        let mut params = self.functions[self.r.below(self.functions.len() as u64) as usize].params.clone();
        if self.chance(4) {
            params.push(self.ty());
        }
        params
    }
    fn steps(&mut self, depth: u32, places: &[E]) -> Vec<S> {
        let x = || E::Var(0);
        (0..1 + self.r.below(2))
            .map(|_| {
                let (i, j) = (self.one_of(places), self.one_of(places));
                let there = |i: &E| test("<", i.clone(), len(x()));
                let v = if self.chance(4) { E::If(bx(there(&j)), bx(E::At(bx(x()), bx(j.clone()))), bx(E::Var(2))) } else { self.one_of(&[E::Var(2), E::Var(2), int(0)]) };
                match self.r.below(8) {
                    0 | 1 => S::If(there(&i), vec![S::Set(i, v)], vec![]),
                    2 | 3 => S::If(both("&&", there(&i), there(&j)), vec![S::Swap(i, j)], vec![]),
                    4 if depth > 0 => S::Push(v),
                    5 if depth > 0 => if self.chance(2) { S::Pop } else { S::Truncate(i) },
                    6 if depth > 0 => {
                        let inside = [places, &[E::Var(3), E::Var(3), E::Var(3)]].concat();
                        let kept = self.changed();
                        S::Each(kept, self.steps(0, &inside))
                    }
                    _ if depth > 0 => S::If(self.small(E::Var(2), WHOLE), self.steps(0, places), self.steps(0, places)),
                    _ => S::Set(i, v),
                }
            })
            .collect()
    }
    fn changed(&mut self) -> E {
        let params = [Ty::Seq, NAT, WHOLE];
        if self.chance(4) { self.about(&params, true).unwrap_or(truth()) } else { self.of_lists(&[0, OLD], &params) }
    }
    fn change(&mut self) -> Claim {
        let params = vec![Ty::Seq, NAT, WHOLE];
        let given = if self.chance(2) { self.of_lists(&[0], &params) } else { truth() };
        let does = self.steps(1, &[E::Var(1), int(0), int(1)]);
        let mut says = self.changed();
        for _ in 0..self.r.below(2) {
            says = both(self.one_of(&["&&", "implies"]), says, self.changed());
        }
        let mut body = String::new();
        write(&does, &mut body);
        let text = format!("fn c0(mut x: Vec<i64>, y: usize, z: i64)\n    needs Alloc\n    requires {}\n    ensures {}\n{{\n{body}}}\n", said(&given, &CHANGED), said(&says, &CHANGED));
        Claim { name: "c0".into(), params, given, does, says, text }
    }
    fn law(&mut self, i: usize) -> Claim {
        let params = self.shape();
        let mut stated = vec![];
        for _ in 0..1 + self.r.below(2) {
            stated.push(self.likely(&params, |g| {
                let hints = g.hints(&params, 4);
                let mut goal = g.goal(&params);
                for _ in 0..g.r.below(3) {
                    goal = both("&&", goal, g.goal(&params));
                }
                both("implies", hints, goal)
            }));
        }
        let lines: String = stated.iter().map(|e| format!("    {}\n", show(e))).collect();
        let text = format!("law l{i} {{\n    any {}\n{lines}}}\n", declared(&params));
        Claim { name: format!("l{i}"), params, given: truth(), does: vec![], says: stated.into_iter().reduce(|a, b| both("&&", a, b)).unwrap(), text }
    }
    fn lemmas(&mut self) -> Vec<Claim> {
        let params = self.shape();
        let n = 1 + self.r.below(3) as usize;
        let from = self.functions.len();
        for _ in 0..n {
            let body = self.likely(&params, |g| {
                let goal = g.goal(&params);
                if g.chance(2) { both("&&", goal, g.goal(&params)) } else { goal }
            });
            self.functions.push(Function { params: params.clone(), is_bool: true, body, ensures: None });
        }
        let own = |f: usize| E::Call(f, (0..params.len()).map(E::Var).collect());
        (0..n)
            .map(|i| {
                let is_law = self.chance(4);
                let given = if !is_law && self.chance(3) { self.goal(&params) } else { truth() };
                let mut steps = String::new();
                for _ in 0..1 + self.r.below(2) {
                    let to = self.r.below(n as u64) as usize;
                    let (guard, mut args) = self.args(&params);
                    let guard = if self.chance(8) { truth() } else { guard };
                    let list = |a: &[E]| a.iter().map(show).collect::<Vec<_>>().join(", ");
                    let int_at = (0..params.len()).find(|i| matches!(params[*i], Ty::Int(..)));
                    let _ = match (self.r.below(4), int_at) {
                        (0, Some(at)) => {
                            let hi = show(&E::Plus(bx(args[at].clone()), self.one_of(&[0, 0, 1])));
                            args[at] = E::Var(3);
                            let l = list(&args);
                            writeln!(steps, "    assert {} implies (forall i in 0..{hi}: g{}({l})) by m{to}({l})", show(&guard), from + to)
                        }
                        (1, _) if !is_law => writeln!(steps, "    if {} {{ assert g{}({l}) by m{to}({l}) }}", show(&guard), from + to, l = list(&args)),
                        _ => writeln!(steps, "    assert {} implies g{}({l}) by m{to}({l})", show(&guard), from + to, l = list(&args)),
                    };
                }
                let says = own(from + i);
                let (d, s) = (declared(&params), show(&says));
                let text = if is_law { format!("law m{i} {{\n    any {d}\n{steps}    {s}\n}}\n") } else { format!("ghost fn m{i}({d})\n    requires {}\n    ensures {s}\n{{\n{steps}}}\n", show(&given)) };
                Claim { name: format!("m{i}"), params: params.clone(), given, does: vec![], says, text }
            })
            .collect()
    }
}

fn write(all: &[S], out: &mut String) {
    let e = |e: &E| said(e, &CHANGED);
    for s in all {
        let _ = match s {
            S::Set(i, v) => writeln!(out, "x[{}] = {}", e(i), e(v)),
            S::Swap(i, j) => writeln!(out, "x.swap({}, {})", e(i), e(j)),
            S::Push(v) => writeln!(out, "x.push({})", e(v)),
            S::Pop => writeln!(out, "let _ = x.pop()"),
            S::Truncate(n) => writeln!(out, "x.truncate({})", e(n)),
            S::If(c, a, b) => {
                let _ = writeln!(out, "if {} {{", e(c));
                write(a, out);
                out.push_str("} else {\n");
                write(b, out);
                writeln!(out, "}}")
            }
            S::Each(kept, all) => {
                let _ = writeln!(out, "for i in 0..x.len\ninvariant {}\n{{", e(kept));
                write(all, out);
                writeln!(out, "}}")
            }
        };
    }
}
fn show(e: &E) -> String {
    said(e, &NAMES)
}
fn said(e: &E, names: &[&str; 6]) -> String {
    let s = |e: &E| said(e, names);
    match e {
        E::Is(V::Int(n)) if *n < 0 => format!("(0 - {} - 1)", -n - 1),
        E::Is(V::Int(n)) => n.to_string(),
        E::Is(V::List(l)) => format!("[{}]", l.iter().map(|v| s(&E::Is(v.clone()))).collect::<Vec<_>>().join(", ")),
        E::Is(_) => "Leaf".into(),
        E::Var(RESULT) => "result".into(),
        E::Var(i) => names[*i].into(),
        E::Plus(a, k) if *k < 0 => format!("({} - {})", s(a), -k),
        E::Plus(a, k) => format!("({} + {k})", s(a)),
        E::Sum(a, b) => format!("({} + {})", s(a), s(b)),
        E::Len(a) => format!("{}.len", s(a)),
        E::Front(a) => format!("{a}[..{a}.len - 1]", a = s(a)),
        E::Rest(a) => format!("{}[1..]", s(a)),
        E::Last(a) => format!("{a}[{a}.len - 1]", a = s(a)),
        E::Test(op, a, b) | E::Both(op, a, b) => format!("({} {op} {})", s(a), s(b)),
        E::Leaf(a) => format!("({} is Leaf)", s(a)),
        E::Not(a) => format!("!({})", s(a)),
        E::If(c, a, b) => format!("if {} {{ {} }} else {{ {} }}", s(c), s(a), s(b)),
        E::Kids(t, slot, a, b) => format!("match {} {{ Leaf => {}, Fork({}) => {} }}", s(t), s(a), names[*slot], s(b)),
        E::Each(all, slot, lo, hi, p) => format!("({} {} in {}..{}: {})", if *all { "forall" } else { "exists" }, names[*slot], s(lo), s(hi), s(p)),
        E::Call(f, args) => format!("g{f}({})", args.iter().map(s).collect::<Vec<_>>().join(", ")),
        E::At(a, i) => format!("{}[{}]", s(a), s(i)),
        E::Every(a, p) => format!("(forall j in {}: {})", s(a), s(p)),
        E::Sorted(a) => format!("sorted({})", s(a)),
        E::Shuffled(a, b) => format!("permutation({}, {})", s(a), s(b)),
    }
}
fn declared(params: &[Ty]) -> String {
    let ty = |t: &Ty| match t {
        Ty::Int(name, ..) => *name,
        Ty::Seq => "[i64]",
        Ty::Tree => "Tree",
        Ty::Trees => "[Tree]",
    };
    params.iter().enumerate().map(|(i, t)| format!("{}: {}", NAMES[i], ty(t))).collect::<Vec<_>>().join(", ")
}

fn lines_with_errors(text: &str, seed: u64) -> Vec<u32> {
    let (mut p, sm, diags) = load("ghosts", &format!("{text}fn main() {{}}\n"), false);
    assert!(diags.is_empty(), "seed {seed}: {}\n{text}", diags.iter().map(|d| d.render(&sm, false)).collect::<String>());
    let (diags, _) = prove_only_the_program(&mut p, Options { optimize: true, ..Options::default() }, None);
    let errors = diags.iter().filter(|d| d.code.to_string().starts_with('E') && d.code.to_string() != "E0706");
    errors.filter_map(|d| sm.loc(d.span.lo).filter(|l| l.file.module == "main").map(|l| l.line)).collect()
}

const QUICK: [u64; 10] = [1, 3, 6, 7, 8, 10, 11, 19, 20, 21];
const KINDS: [(&str, &str); 4] = [("l", "laws"), ("m", "lemmas"), ("g", "ghost functions"), ("c", "functions that change a list")];

fn round(seed: u64) -> ([[usize; 3]; 4], usize) {
    let mut g = Gen { r: Rand(seed), functions: vec![] };
    g.functions();
    let mut claims: Vec<Claim> = (0..3).map(|i| g.law(i)).collect();
    claims.extend(g.lemmas());
    claims.push(g.change());
    for (i, f) in g.functions.iter().enumerate() {
        let of = if f.is_bool { "bool" } else { "i64" };
        let ensures = f.ensures.as_ref().map_or(String::new(), |e| format!("\n    ensures {}\n", show(e)));
        let text = format!("ghost fn g{i}({}) -> {of}{ensures} {{ {} }}\n", declared(&f.params), show(&f.body));
        let own = E::Call(i, (0..f.params.len()).map(E::Var).collect());
        claims.push(Claim { name: format!("g{i}"), params: f.params.clone(), given: truth(), does: vec![], says: f.ensures.clone().unwrap_or(both("||", truth(), test("==", own.clone(), own))), text });
    }
    let mut text = String::from("enum Tree {\n    Leaf\n    Fork(Vec<Tree>)\n}\n");
    let mut at = vec![];
    for c in &claims {
        let from = text.lines().count() as u32 + 1;
        text += &c.text;
        at.push(from..text.lines().count() as u32 + 1);
    }
    let errors = lines_with_errors(&text, seed);
    let clean: Vec<bool> = at.iter().map(|at| !errors.iter().any(|l| at.contains(l))).collect();
    let rests_on = |of: usize| {
        let mut all = vec![of];
        let mut next = 0;
        while let Some(&c) = all.get(next) {
            next += 1;
            for (i, d) in claims.iter().enumerate() {
                if !all.contains(&i) && claims[c].text.contains(&format!("{}(", d.name)) {
                    all.push(i);
                }
            }
        }
        all
    };
    let (mut counts, mut holes) = ([[0; 3]; 4], 0);
    for (i, c) in claims.iter().enumerate() {
        let own = c.name.strip_prefix('g').map(|n| n.parse::<usize>().unwrap());
        let mut m = Machine { functions: &g.functions, fuel: 0, open: vec![], turned: None };
        let against = points(&c.params).into_iter().find_map(|mut at| {
            let env = &mut at;
            m.fuel = 3000;
            if let Some(f) = own {
                let args = (0..c.params.len()).map(E::Var).collect();
                env[RESULT] = m.eval(&E::Call(f, args), env);
            }
            let started = env.clone();
            let given = m.holds(&c.given, env) == Some(true);
            if !c.does.is_empty() {
                env[OLD] = env[0].clone();
            }
            (given && m.run(&c.does, env).is_some() && m.holds(&c.says, env) == Some(false)).then_some(started)
        });
        let turns = m.turned.is_some_and(|f| Some(f) == own);
        let accepted = clean[i] && rests_on(i).iter().all(|d| clean[*d]);
        let is_false = against.is_some() || turns;
        let kind = &mut counts[KINDS.iter().position(|k| c.name.starts_with(k.0)).unwrap()];
        *kind = [kind[0] + 1, kind[1] + is_false as usize, kind[2] + accepted as usize];
        if accepted && is_false {
            let program: String = rests_on(i).iter().map(|d| claims[*d].text.as_str()).collect();
            let how = if turns { "does not end".into() } else { format!("is false at {:?}", against.unwrap().iter().flatten().collect::<Vec<_>>()) };
            holes += 1;
            eprintln!("HOLE seed {seed}: `{}` is accepted and {how}\n{program}", c.name);
        }
    }
    (counts, holes)
}

#[test]
fn nothing_false_rests_on_itself() {
    let number = |name: &str| std::env::var(name).ok().and_then(|s| s.parse::<u64>().ok());
    let start = number("PROVE_SEED").unwrap_or(0);
    let seeds = number("PROVE_FUZZ").map_or(QUICK.to_vec(), |n| (start..start + n).collect());
    let all = dream_base::par::par_map(seeds.len(), 1, |i| {
        let (seed, from) = (seeds[i], std::time::Instant::now());
        let r = round(seed);
        if seeds.len() > QUICK.len() {
            eprintln!("seed {seed}: {:?} {:?}", from.elapsed(), r.0);
        }
        r
    });
    for (k, (_, name)) in KINDS.iter().enumerate() {
        let [claims, wrong, accepted] = [0, 1, 2].map(|n| all.iter().map(|r| r.0[k][n]).sum::<usize>());
        eprintln!("{claims} {name}: {wrong} false, {accepted} accepted");
        assert!(wrong > 0 && accepted > 0);
    }
    assert_eq!(all.iter().map(|r| r.1).sum::<usize>(), 0, "something false is proven, see above");
}
