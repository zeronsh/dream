use crate::rat::Rat;
use crate::smt::sat::{Lit, Origin, Origin2, Proof};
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
                check(&mut self.ar, &f, &p.needed()).unwrap_or_else(|e| panic!("{e}"));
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
fn what_is_not_true_is_false_as_an_argument() {
    let mut q = Q::new();
    let (x, y, z) = (q.usize("x"), q.usize("y"), q.usize("z"));
    let smaller = q.ar.le(x, y);
    let greater = q.ar.not(smaller);
    q.given(greater);
    let one = q.ar.app(1, &[Arena::TRUE, z], K::BOOL);
    q.given(one);
    let g = q.ar.app(1, &[greater, z], K::BOOL);
    assert!(q.proves(g));
    let g = q.ar.app(1, &[smaller, z], K::BOOL);
    assert!(!q.proves(g));
    let two = q.ar.app(2, &[Arena::FALSE, z], K::BOOL);
    q.given(two);
    let g = q.ar.app(2, &[smaller, z], K::BOOL);
    assert!(q.proves(g));
    let g = q.ar.app(2, &[greater, z], K::BOOL);
    assert!(!q.proves(g));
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

#[test]
fn swapping_down_keeps_the_prefix_sorted() {
    let mut q = Q::new();
    let s = q.var(K::SEQ, "s");
    let j = q.usize("j");
    let n = q.ar.seq_len(s);
    let (zero, before) = (q.ar.int(0), q.ar.add_k(j, -1));
    let (a, b) = (q.ar.lt(zero, j), q.ar.lt(j, n));
    q.given(a);
    q.given(b);
    let p = q.ar.sub_seq(s, zero, j);
    let p = q.ar.sorted(2, p);
    q.given(p);
    let (x, y) = (q.ar.sel(s, before), q.ar.sel(s, j));
    let t = q.ar.store(s, before, y);
    let t = q.ar.store(t, j, x);
    let g = q.ar.sub_seq(t, zero, before);
    let g = q.ar.sorted(2, g);
    assert!(q.proves(g));
}

#[test]
fn a_wrapped_difference_in_range_is_exact() {
    let mut q = Q::new();
    let (len, extra) = (q.usize("len"), q.usize("extra"));
    let (before, after) = (q.usize("before"), q.usize("after"));
    let d = q.ar.sub(before, len);
    let free = q.ar.wrap(IntTy::Usize, d);
    let grows = q.ar.lt(free, extra);
    let need = q.ar.add(len, extra);
    let enough = q.ar.le(need, after);
    let cap = q.ar.ite(grows, after, before);
    let implied = q.ar.implies(grows, enough);
    q.given(implied);
    let d = q.ar.sub(cap, len);
    let free = q.ar.wrap(IntTy::Usize, d);
    let g = q.ar.le(extra, free);
    assert!(q.proves(g));
}

#[test]
fn sums_of_wrapped_values_stay_small() {
    let mut q = Q::new();
    let (a, b) = (q.usize("a"), q.usize("b"));
    let d = q.ar.sub(a, b);
    let w = q.ar.wrap(IntTy::Usize, d);
    let f = q.ar.le(b, a);
    q.given(f);
    let g = q.ar.eq(w, d);
    assert!(q.proves(g));
}

#[test]
fn what_many_branches_left_is_looked_through_once() {
    let mut q = Q::new();
    let list = q.ar.seq_kind(K::int(IntTy::I32));
    let (mut value, mut items) = (q.var(K::VAL, "value"), q.var(list, "items"));
    let (field, more) = (q.usize("field"), q.var(K::int(IntTy::I32), "more"));
    let first = q.ar.fld(0, 0, value, K::int(IntTy::Usize));
    for _ in 0..100 {
        let c = q.var(K::BOOL, "c");
        let changed = q.ar.upd(0, 1, value, field);
        value = q.ar.ite(c, value, changed);
        let one = q.ar.lit(&[more], list);
        let longer = q.ar.cat(items, one);
        items = q.ar.ite(c, items, longer);
    }
    assert!(q.ar.fld(0, 0, value, K::int(IntTy::Usize)) == first);
    let (n, zero, tag) = (q.ar.seq_len(items), q.ar.int(0), q.ar.tag(value, 3));
    let (not_below, known) = (q.ar.le(zero, n), q.ar.le(zero, tag));
    assert!(not_below == Arena::TRUE && known == Arena::TRUE);
}

#[test]
fn a_known_element_is_a_witness() {
    let mut q = Q::new();
    let k = q.ar.seq_kind(K::int(IntTy::I32));
    let xs = q.var(k, "xs");
    let n = q.ar.seq_len(xs);
    let zero = q.ar.int(0);
    let some = q.ar.lt(zero, n);
    q.given(some);
    let first = q.ar.sel(xs, zero);
    let i = q.var(K::MATH, "i");
    let x = q.ar.sel(xs, i);
    let (above, below, same) = (q.ar.le(zero, i), q.ar.lt(i, n), q.ar.eq(x, first));
    let within = q.ar.and(&[above, below]);
    let other = q.ar.not(same);
    let none = q.ar.implies(within, other);
    let none = q.ar.forall(&[i], none);
    let g = q.ar.not(none);
    assert!(q.proves(g));
}

#[test]
fn the_same_none_belongs_to_options_of_several_types() {
    for order in 0..8 {
        let mut q = Q::new();
        let (text, number) = (q.var(K::VAL, "text"), q.usize("number"));
        let (a, b, c) = (q.var(K::VAL, "a"), q.var(K::VAL, "b"), q.usize("c"));
        let none = q.ar.mk(0, 2, &[]);
        let (some_text, some_number) = (q.ar.mk(1, 2, &[text]), q.ar.mk(1, 2, &[number]));
        let sides = [(a, some_text), (a, none), (b, none), (b, some_number)];
        for i in 0..4 {
            let (x, y) = sides[if order & 1 == 0 { i } else { 3 - i }];
            let e = q.ar.eq(x, y);
            q.given(e);
        }
        let (of_a, of_b) = (q.ar.fld(1, 0, a, K::VAL), q.ar.fld(1, 0, b, K::int(IntTy::Usize)));
        let (is_text, is_c) = (q.ar.eq(of_a, text), q.ar.eq(of_b, c));
        if order & 2 != 0 {
            q.given(is_text);
        }
        if order & 4 != 0 {
            q.given(is_c);
        }
        assert!(q.proves(Arena::FALSE), "{order}");
    }
}

#[test]
fn a_remainder_that_moved_on_is_divided() {
    let mut q = Q::new();
    let (i, zero) = (q.var(K::MATH, "i"), q.ar.int(0));
    let (d, eight) = (q.ar.int(1021), q.ar.int(8));
    let f = q.ar.le(zero, i);
    q.given(f);
    let next = q.ar.add_k(i, 1);
    let turns = q.ar.div(next, d);
    let turns = q.ar.scale(1021, turns);
    let left = q.ar.sub(i, turns);
    let left = q.ar.add_k(left, 1);
    let e = q.ar.div(left, eight);
    let g = q.ar.le(zero, e);
    assert!(q.proves(g));
    let r = q.var(K::int(IntTy::U64), "r");
    let r = q.ar.scale(6364136223846793005, r);
    let r = q.ar.add_k(r, 1442695040888963407);
    let r = q.ar.wrap(IntTy::U64, r);
    let top = q.ar.int(1 << 58);
    let r = q.ar.div(r, top);
    let e = q.ar.add(e, r);
    let g = q.ar.le(zero, e);
    assert!(q.proves(g));
}

#[test]
fn half_of_twice() {
    for (exact, ty) in [(false, IntTy::Usize), (true, IntTy::Usize), (false, IntTy::I64), (true, IntTy::I64)] {
        let mut q = Q::new();
        let (own, p) = (q.var(K::int(ty), "own"), q.var(K::int(ty), "p"));
        let (zero, two) = (q.ar.int(0), q.ar.int(2));
        let twice = q.ar.scale(2, p);
        let next = q.ar.add_k(twice, 1);
        let positive = q.ar.le(zero, p);
        q.given(positive);
        if exact {
            let e = q.ar.eq(own, twice);
            q.given(e);
        } else {
            let (a, b) = (q.ar.le(twice, own), q.ar.le(own, next));
            q.given(a);
            q.given(b);
        }
        let h = q.ar.div(own, two);
        let g = q.ar.eq(p, h);
        assert!(q.proves(g), "{exact} {ty:?}");
    }
}

#[test]
fn a_quotient_of_two_numbers_is_a_number() {
    for (a, b) in (-9..10).flat_map(|a| (-9..10).filter(|b| *b != 0).map(move |b| (a, b))) {
        let mut q = Q::new();
        let (x, y) = (q.ar.int(a), q.ar.int(b));
        let (quotient, rest) = (q.ar.div(x, y), q.ar.rem(x, y));
        assert_eq!((q.ar.as_int(quotient), q.ar.as_int(rest)), (Some(a / b), Some(a % b)), "{a} {b}");
    }
}

struct Parts {
    origin: Origin,
    clause: Vec<Lit>,
    items: Vec<(Origin2, Rat)>,
    earlier: Vec<u32>,
}

fn changed(p: &Proof, at: usize, change: impl Fn(&mut Parts)) -> Proof {
    let mut out = Proof::default();
    out.atoms = p.atoms.clone();
    for (i, s) in p.steps.iter().enumerate() {
        let mut parts = Parts { origin: s.origin.clone(), clause: p.clause(s).to_vec(), items: p.items(s).to_vec(), earlier: p.earlier(s).to_vec() };
        if i == at {
            change(&mut parts);
        }
        match parts.origin {
            Origin::Learned => out.follow(&parts.clause, parts.earlier),
            Origin::Arithmetic => out.add_up(&parts.clause, parts.items),
            o => out.state(o, &parts.clause),
        };
    }
    out
}

#[test]
fn a_proof_with_a_mistake_is_refused() {
    let mut q = Q::new();
    let k = q.ar.seq_kind(K::int(IntTy::I64));
    let s = q.var(k, "s");
    let (i, j, n) = (q.usize("i"), q.usize("j"), q.usize("n"));
    let len = q.ar.seq_len(s);
    let (two, one) = (q.ar.int(2), q.ar.int(1));
    let half = q.ar.div(n, two);
    let (at_i, at_j) = (q.ar.sel(s, i), q.ar.sel(s, j));
    let (same, small, far) = (q.ar.eq(i, j), q.ar.le(n, one), q.ar.le(len, half));
    let either = q.ar.or(&[same, small]);
    let below = q.ar.lt(i, half);
    let beyond = q.ar.not(far);
    let same_there = q.ar.eq(at_i, at_j);
    let differs = q.ar.not(same_there);
    let inside = q.ar.lt(i, len);
    let outside = q.ar.not(inside);
    let wrong = q.ar.or(&[differs, outside]);
    let facts = [either, below, beyond, wrong];
    let (v, p) = Solver::default().solve_with_proof(&mut q.ar, &facts, &mut (), Limits::FULL);
    assert!(matches!(v, Verdict::Unsat));
    let p = p.needed();
    check(&mut q.ar, &facts, &p).unwrap();
    let mut refused = [0; 6];
    for at in 0..p.steps.len() {
        let step = &p.steps[at];
        let mut refuse = |kind: usize, wrong: Proof| {
            assert!(check(&mut q.ar, &facts, &wrong).is_err(), "step {at} of kind {kind} is believed: {:?} {:?} from {:?}", step.origin, wrong.clause(&wrong.steps[at]), wrong.earlier(&wrong.steps[at]));
            refused[kind] += 1;
        };
        for i in 0..p.earlier(step).len() {
            refuse(0, changed(&p, at, |s| _ = s.earlier.remove(i)));
            refuse(1, changed(&p, at, |s| s.earlier[i] = at as u32));
        }
        for i in 0..p.items(step).len() {
            refuse(2, changed(&p, at, |s| _ = s.items.remove(i)));
        }
        for i in 0..p.clause(step).len() {
            refuse(3, changed(&p, at, |s| _ = s.clause.remove(i)));
            refuse(4, changed(&p, at, |s| s.clause[i] ^= 1));
        }
        if p.clause(step).is_empty() {
            refuse(5, changed(&p, at, |s| s.clause.push(0)));
        }
    }
    assert!(refused.iter().all(|n| *n > 0), "{refused:?}");
}
