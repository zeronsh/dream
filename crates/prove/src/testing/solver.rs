use crate::smt::{Limits, Solver, Verdict, check::check};
use crate::term::{Arena, K, T};
use dream_base::{Symbol, sym};
use dream_thir::IntTy;

pub struct Q {
    pub ar: Arena,
    pub facts: Vec<T>,
}
impl Q {
    pub fn new() -> Q {
        Q { ar: Arena::new(), facts: vec![] }
    }
    pub fn var(&mut self, k: K, n: &str) -> T {
        self.ar.sym(k, Symbol::intern(n))
    }
    pub fn usize(&mut self, n: &str) -> T {
        self.var(K::int(IntTy::Usize), n)
    }
    pub fn given(&mut self, t: T) {
        self.facts.push(t);
    }
    pub fn proves(&mut self, goal: T) -> bool {
        let n = self.ar.not(goal);
        let mut f = self.facts.clone();
        f.push(n);
        let mut s = Solver::default();
        let (v, p) = s.solve_with_proof(&mut self.ar, &f, &mut (), Limits::FULL);
        match v {
            Verdict::Unsat => {
                check(&mut self.ar, &f, &p).unwrap_or_else(|e| panic!("{e}"));
                true
            }
            Verdict::Unknown(_) => false,
            Verdict::Exhausted => {
                eprintln!("exhausted after {} conflicts, {} rounds", s.conflicts, s.rounds);
                false
            }
        }
    }
}

#[test]
fn midpoint() {
    let mut q = Q::new();
    let (lo, hi, n) = (q.usize("lo"), q.usize("hi"), q.usize("n"));
    let (a, b) = (q.ar.lt(lo, hi), q.ar.le(hi, n));
    q.given(a);
    q.given(b);
    let two = q.ar.int(2);
    let d = q.ar.sub(hi, lo);
    let h = q.ar.div(d, two);
    let mid = q.ar.add(lo, h);
    let g = q.ar.lt(mid, n);
    assert!(q.proves(g));
    let g = q.ar.le(lo, mid);
    assert!(q.proves(g));
    let g = q.ar.lt(lo, mid);
    assert!(!q.proves(g));
}

#[test]
fn congruence_with_arithmetic() {
    let mut q = Q::new();
    let (x, y) = (q.usize("x"), q.usize("y"));
    let (a, b) = (q.ar.le(x, y), q.ar.le(y, x));
    q.given(a);
    q.given(b);
    let (x1, y1) = (q.ar.add_k(x, 1), q.ar.add_k(y, 1));
    let (fx, fy) = (q.ar.app(1, &[x1], K::VAL), q.ar.app(1, &[y1], K::VAL));
    let g = q.ar.eq(fx, fy);
    assert!(q.proves(g));
}

#[test]
fn swap_is_permutation() {
    let mut q = Q::new();
    let s = q.var(K::SEQ, "s");
    let (i, j) = (q.usize("i"), q.usize("j"));
    let n = q.ar.seq_len(s);
    let (a, b) = (q.ar.lt(i, n), q.ar.lt(j, n));
    q.given(a);
    q.given(b);
    let (x, y) = (q.ar.sel(s, i), q.ar.sel(s, j));
    let t = q.ar.store(s, i, y);
    let t = q.ar.store(t, j, x);
    let g = q.ar.perm(s, t);
    assert!(q.proves(g));
    let t = q.ar.store(s, i, y);
    let g = q.ar.perm(s, t);
    assert!(!q.proves(g));
}

#[test]
fn sorted_elements_are_ordered() {
    let mut q = Q::new();
    let s = q.var(K::SEQ, "s");
    let (i, j) = (q.usize("i"), q.usize("j"));
    let n = q.ar.seq_len(s);
    let (a, b, c) = (q.ar.sorted(2, s), q.ar.le(i, j), q.ar.lt(j, n));
    q.given(a);
    q.given(b);
    q.given(c);
    let (x, y) = (q.ar.sel(s, i), q.ar.sel(s, j));
    let (x, y) = (q.ar.rank(2, x), q.ar.rank(2, y));
    let g = q.ar.le(x, y);
    assert!(q.proves(g));
    let g = q.ar.le(y, x);
    assert!(!q.proves(g));
}

#[test]
fn appending_a_maximum_keeps_order() {
    let mut q = Q::new();
    let s = q.var(K::SEQ, "s");
    let v = q.var(K::VAL, "v");
    let n = q.ar.seq_len(s);
    let last = q.ar.add_k(n, -1);
    let e = q.ar.sel(s, last);
    let (re, rv) = (q.ar.rank(2, e), q.ar.rank(2, v));
    let z = q.ar.int(0);
    let (empty, le) = (q.ar.eq(n, z), q.ar.le(re, rv));
    let c = q.ar.or(&[empty, le]);
    q.given(c);
    let a = q.ar.sorted(2, s);
    q.given(a);
    let one = q.ar.lit(&[v], K::SEQ);
    let t = q.ar.cat(s, one);
    let g = q.ar.sorted(2, t);
    assert!(q.proves(g));
}

#[test]
fn row_major_index() {
    let mut q = Q::new();
    let v: Vec<T> = ["i", "j", "w", "h"].iter().map(|n| q.usize(n)).collect();
    let (a, b) = (q.ar.lt(v[0], v[3]), q.ar.lt(v[1], v[2]));
    q.given(a);
    q.given(b);
    let iw = q.ar.mul(v[0], v[2]);
    let at = q.ar.add(iw, v[1]);
    let hw = q.ar.mul(v[3], v[2]);
    let g = q.ar.lt(at, hw);
    assert!(q.proves(g));
    let g = q.ar.le(hw, at);
    assert!(!q.proves(g));
}

#[test]
fn remainder_indexes() {
    let mut q = Q::new();
    let (h, n) = (q.usize("h"), q.usize("n"));
    let z = q.ar.int(1);
    let a = q.ar.le(z, n);
    q.given(a);
    let r = q.ar.rem(h, n);
    let g = q.ar.lt(r, n);
    assert!(q.proves(g));
    let one = q.ar.add_k(n, -1);
    let r = q.ar.bit(crate::term::Op::BitAnd, h, one);
    let g = q.ar.lt(r, n);
    assert!(q.proves(g));
}

#[test]
fn quantified_bound() {
    let mut q = Q::new();
    let s = q.ar.seq_kind(K::int(IntTy::Usize));
    let s = q.var(s, "next");
    let n = q.usize("n");
    let i = q.ar.sym(K::MATH, sym::EMPTY);
    let len = q.ar.seq_len(s);
    let z = q.ar.int(0);
    let (lo, hi) = (q.ar.le(z, i), q.ar.lt(i, len));
    let guard = q.ar.and(&[lo, hi]);
    let e = q.ar.sel(s, i);
    let p = q.ar.lt(e, n);
    let body = q.ar.implies(guard, p);
    let all = q.ar.forall(&[i], body);
    q.given(all);
    let k = q.usize("k");
    let c = q.ar.lt(k, len);
    q.given(c);
    let e = q.ar.sel(s, k);
    let g = q.ar.lt(e, n);
    assert!(q.proves(g));
    let c = q.ar.lt(e, len);
    q.given(c);
    let e2 = q.ar.sel(s, e);
    let g = q.ar.lt(e2, n);
    assert!(q.proves(g));
    let v = q.usize("v");
    let t = q.ar.store(s, k, v);
    let all2 = {
        let e = q.ar.sel(t, i);
        let p = q.ar.lt(e, n);
        let body = q.ar.implies(guard, p);
        q.ar.forall(&[i], body)
    };
    assert!(!q.proves(all2));
    let c = q.ar.lt(v, n);
    q.given(c);
    assert!(q.proves(all2));
}
