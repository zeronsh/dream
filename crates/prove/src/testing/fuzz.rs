use super::eval::{Eval, V};
use crate::judge::{Judge, Tally};
use crate::quick::Quick;
use crate::smt::rules::Rule;
use crate::smt::{Limits, Solver, Verdict, check::check, sat::Origin};
use crate::term::{Arena, INF, K, NEG_INF, Op, T, int_bounds};
use dream_base::{FxHashMap, FxHashSet, sym};
use dream_thir::IntTy;

pub struct Rand(pub u64);
impl Rand {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

struct Gen {
    ar: Arena,
    r: Rand,
    ints: Vec<T>,
    bools: Vec<T>,
    seqs: Vec<T>,
    generic: Vec<T>,
    elems: Vec<T>,
    structs: Vec<T>,
    choices: Vec<T>,
    bound: Vec<T>,
    shifts: bool,
}

const U8: K = K(3 + IntTy::U8 as u16);

impl Gen {
    fn new(seed: u64) -> Gen {
        let mut ar = Arena::new();
        let pair = ar.shaped();
        ar.give_shape(pair, vec![vec![K::MATH, K::MATH]]);
        let choice = ar.shaped();
        ar.give_shape(choice, vec![vec![K::MATH], vec![K::MATH, K::VAL], vec![]]);
        let mut mk = |k: K, n: usize| (0..n).map(|_| ar.sym(k, sym::EMPTY)).collect::<Vec<T>>();
        let mut ints = mk(K::MATH, 3);
        ints.extend(mk(U8, 2));
        let (bools, seqs, generic, elems, structs, choices) = (mk(K::BOOL, 2), mk(K::STR, 2), mk(K::SEQ, 2), mk(K::VAL, 2), mk(pair, 3), mk(choice, 3));
        Gen { ar, r: Rand(seed), ints, bools, seqs, generic, elems, structs, choices, bound: vec![], shifts: false }
    }
    fn one_bit(&mut self) -> T {
        let (one, two, full) = (self.ar.int(1), self.ar.int(2), self.ar.int(255));
        let (j, n) = (self.int(0), self.int(0));
        let set = self.ar.bit(Op::Shl, one, n);
        let set = if self.r.below(2) == 0 { self.ar.wrap(IntTy::U8, set) } else { set };
        let (x, y) = (self.int(0), if self.r.below(2) == 0 { set } else { self.int(0) });
        let op = [Op::BitAnd, Op::BitOr, Op::BitXor][self.r.below(3) as usize];
        let word = match self.r.below(5) {
            0 => set,
            1 => self.ar.sub(full, x),
            2 => {
                let rest = self.ar.sub(full, set);
                self.ar.bit(Op::BitAnd, x, rest)
            }
            _ => self.ar.bit(op, x, y),
        };
        if self.r.below(4) == 0 {
            return word;
        }
        let v = self.ar.bit(Op::Shr, word, j);
        self.ar.rem(v, two)
    }
    fn sum_of_wholes(&mut self) -> T {
        let by = self.ar.int(2 + self.r.below(2) as i128);
        let (ints, k) = (self.ints.clone(), self.r.below(3) as i128);
        let i = self.r.below(ints.len() as u64) as usize;
        let parts = [ints[i], ints[(i + 1) % ints.len()]];
        let sum = self.ar.add(parts[0], parts[1]);
        let sum = self.ar.add_k(sum, k);
        let all = self.ar.div(sum, by);
        let mut said = vec![];
        for x in [parts[0], parts[1], all] {
            let (some, q) = (self.int(0), if x == all { all } else { self.ar.div(x, by) });
            said.push(if self.r.below(2) == 0 { self.ar.le(q, some) } else { self.ar.le(some, q) });
        }
        self.ar.and(&said)
    }
    fn masks_of_a_word(&mut self) -> T {
        let (x, y) = (self.ints[3], self.ints[4]);
        let kept = self.r.below(8) as u32 + 1;
        let by = self.ar.int(if self.r.below(2) == 0 { (1 << kept) - 1 } else { 1 + self.r.below(254) as i128 });
        let op = if self.r.below(3) == 0 { Op::BitOr } else { Op::BitAnd };
        let part = self.ar.bit(op, x, by);
        let mut said = vec![self.ar.eq(y, part)];
        for _ in 0..3 {
            let k = 1 + self.r.below(254) as i128;
            let (word, mask, some) = (self.pick(&[x, y]), self.ar.int(k), self.ar.int(self.r.below(256) as i128 & k));
            let part = self.ar.bit(Op::BitAnd, word, mask);
            said.push(match self.r.below(4) {
                0 => self.ar.eq(part, some),
                1 => self.ar.le(part, some),
                2 => self.ar.le(some, part),
                _ => {
                    let same = self.ar.eq(part, some);
                    self.ar.not(same)
                }
            });
        }
        self.ar.and(&said)
    }
    fn pick(&mut self, v: &[T]) -> T {
        v[self.r.below(v.len() as u64) as usize]
    }
    fn int(&mut self, d: u32) -> T {
        if d == 0 || self.r.below(4) == 0 {
            if !self.bound.is_empty() && self.r.below(2) == 0 {
                let b = self.bound.clone();
                return self.pick(&b);
            }
            let k = self.r.below(6) as i128 - 2;
            let v = self.ints.clone();
            return if self.r.below(3) == 0 { self.ar.int(k) } else { self.pick(&v) };
        }
        match self.r.below(21) {
            0..=3 => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                self.ar.add(a, b)
            }
            4..=5 => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                self.ar.sub(a, b)
            }
            6 => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                self.ar.mul(a, b)
            }
            7 => {
                let a = self.int(d - 1);
                let b = if self.r.below(3) == 0 { self.int(d - 1) } else { self.ar.int(2) };
                if self.r.below(2) == 0 { self.ar.div(a, b) } else { self.ar.rem(a, b) }
            }
            8 => {
                let (c, a, b) = (self.formula(d - 1), self.int(d - 1), self.int(d - 1));
                self.ar.ite(c, a, b)
            }
            9 | 10 => {
                let s = self.any_seq(d - 1);
                self.ar.seq_len(s)
            }
            11..=13 => {
                let (s, i) = (self.seq(d - 1), self.int(d - 1));
                self.ar.sel(s, i)
            }
            14 => {
                let a = self.int(d - 1);
                self.ar.app(5, &[a], K::MATH)
            }
            15 => {
                let a = self.int(d - 1);
                self.ar.wrap(IntTy::U8, a)
            }
            16 if self.shifts && self.r.below(2) == 0 => self.one_bit(),
            16 => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                let op = [Op::BitAnd, Op::BitOr, Op::BitXor, Op::Shl, Op::Shr][self.r.below(if self.shifts { 5 } else { 3 }) as usize];
                self.ar.bit(op, a, b)
            }
            17 => {
                let (s, e) = (self.gen_seq(d - 1), self.elem(d - 1));
                if !self.shifts || self.r.below(3) > 0 {
                    return self.ar.cnt(s, e);
                }
                let (a, b, c) = (self.int(0), self.int(0), self.int(0));
                let from = if self.r.below(4) == 0 { self.int(0) } else { b };
                let (p, q) = (self.ar.sub_seq(s, a, b), self.ar.sub_seq(s, from, c));
                let (p, q) = (self.ar.cnt(p, e), self.ar.cnt(q, e));
                self.ar.sub(p, q)
            }
            18 if self.shifts && self.r.below(2) == 0 => {
                let x = self.choice(d - 1);
                match self.r.below(3) {
                    0 => self.ar.tag(x, 3),
                    v => self.ar.fld(v as u32 - 1, 0, x, K::MATH),
                }
            }
            18 => {
                let x = self.structure(d - 1);
                if self.r.below(2) == 0 { self.ar.fld(0, 0, x, K::MATH) } else { self.ar.fld(0, 1, x, K::MATH) }
            }
            19 => {
                let x = self.structure(d - 1);
                self.ar.app(6, &[x], K::MATH)
            }
            _ => {
                let e = self.elem(d - 1);
                let key = self.key();
                self.ar.rank(key, e)
            }
        }
    }
    fn key(&mut self) -> u64 {
        if self.shifts { 2 + self.r.below(2) } else { 2 }
    }
    fn choice(&mut self, d: u32) -> T {
        let v = self.choices.clone();
        if d == 0 || self.r.below(2) == 0 {
            return self.pick(&v);
        }
        match self.r.below(4) {
            0 => {
                let a = self.int(d - 1);
                self.ar.mk(0, 3, &[a])
            }
            1 => {
                let (a, e) = (self.int(d - 1), self.elem(d - 1));
                self.ar.mk(1, 3, &[a, e])
            }
            2 => self.ar.mk(2, 3, &[]),
            _ => {
                let (c, a, b) = (self.formula(d - 1), self.choice(d - 1), self.choice(d - 1));
                self.ar.ite(c, a, b)
            }
        }
    }
    fn structure(&mut self, d: u32) -> T {
        let v = self.structs.clone();
        if d == 0 || self.r.below(2) == 0 {
            return self.pick(&v);
        }
        match self.r.below(3) {
            0 => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                self.ar.mk(0, 1, &[a, b])
            }
            1 => {
                let (x, v, i) = (self.structure(d - 1), self.int(d - 1), self.r.below(2) as u32);
                self.ar.upd(i, x, v)
            }
            _ => {
                let (c, a, b) = (self.formula(d - 1), self.structure(d - 1), self.structure(d - 1));
                self.ar.ite(c, a, b)
            }
        }
    }
    fn elem(&mut self, d: u32) -> T {
        if d == 0 || self.r.below(3) == 0 {
            let v = self.elems.clone();
            return self.pick(&v);
        }
        if self.r.below(4) == 0 {
            let a = self.elem(d - 1);
            return self.ar.app(9, &[a], K::VAL);
        }
        let (s, i) = (self.gen_seq(d - 1), self.int(d - 1));
        self.ar.sel(s, i)
    }
    fn any_seq(&mut self, d: u32) -> T {
        if self.r.below(2) == 0 { self.seq(d) } else { self.gen_seq(d) }
    }
    fn seq(&mut self, d: u32) -> T {
        self.seq_of(d, false)
    }
    fn gen_seq(&mut self, d: u32) -> T {
        self.seq_of(d, true)
    }
    fn seq_of(&mut self, d: u32, generic: bool) -> T {
        let v = if generic { self.generic.clone() } else { self.seqs.clone() };
        let k = if generic { K::SEQ } else { K::STR };
        if d == 0 || self.r.below(3) == 0 {
            return self.pick(&v);
        }
        let item = |s: &mut Self| {
            if generic {
                s.elem(d - 1)
            } else {
                let i = s.int(0);
                s.ar.wrap(IntTy::U8, i)
            }
        };
        match self.r.below(6) {
            0 | 1 => {
                let (s, i) = (self.seq_of(d - 1, generic), self.int(d - 1));
                let e = item(self);
                self.ar.store(s, i, e)
            }
            2 => {
                let (s, i, j) = (self.seq_of(d - 1, generic), self.int(0), self.int(0));
                self.ar.sub_seq(s, i, j)
            }
            3 => {
                let (a, b) = (self.seq_of(d - 1, generic), self.seq_of(d - 1, generic));
                self.ar.cat(a, b)
            }
            4 => {
                let (e, f) = (item(self), item(self));
                self.ar.lit(&[e, f], k)
            }
            _ => {
                let (e, n) = (item(self), self.int(0));
                self.ar.rep(e, n, k)
            }
        }
    }
    fn formula(&mut self, d: u32) -> T {
        if d == 0 {
            let v = self.bools.clone();
            return self.pick(&v);
        }
        match self.r.below(22) {
            0..=4 => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                self.ar.le(a, b)
            }
            5..=6 => {
                let (a, b) = (self.int(d - 1), self.int(d - 1));
                self.ar.eq(a, b)
            }
            7 => {
                let f = self.formula(d - 1);
                self.ar.not(f)
            }
            8..=10 => {
                let (a, b) = (self.formula(d - 1), self.formula(d - 1));
                self.ar.and(&[a, b])
            }
            11..=12 => {
                let (a, b) = (self.formula(d - 1), self.formula(d - 1));
                self.ar.or(&[a, b])
            }
            13 => {
                let (a, b) = (self.formula(d - 1), self.formula(d - 1));
                self.ar.iff(a, b)
            }
            14 => {
                let g = self.r.below(2) == 0;
                let (a, b) = (self.seq_of(d - 1, g), self.seq_of(d - 1, g));
                self.ar.eq(a, b)
            }
            15 => {
                let (a, b) = (self.elem(d - 1), self.elem(d - 1));
                self.ar.eq(a, b)
            }
            16 => {
                let (a, b) = (self.gen_seq(d - 1), self.gen_seq(d - 1));
                self.ar.perm(a, b)
            }
            18 if self.shifts && self.r.below(2) == 0 => {
                let (a, b) = (self.choice(d - 1), self.choice(d - 1));
                self.ar.eq(a, b)
            }
            18..=19 => {
                let (a, b) = (self.structure(d - 1), self.structure(d - 1));
                self.ar.eq(a, b)
            }
            17 => {
                let a = self.any_seq(d - 1);
                let key = self.key();
                self.ar.sorted(key, a)
            }
            _ => {
                let i = self.ar.sym(K::MATH, sym::EMPTY);
                self.bound.push(i);
                let body = self.formula(d - 1);
                self.bound.pop();
                let (lo, hi) = (self.ar.int(0), self.ar.int(4));
                let hi = if self.r.below(2) == 0 { hi } else { self.ints[3] };
                let g = [self.ar.le(lo, i), self.ar.lt(i, hi)];
                let g = self.ar.and(&g);
                let b = self.ar.implies(g, body);
                self.ar.forall(&[i], b)
            }
        }
    }
    fn model(&mut self) -> FxHashMap<T, V> {
        let mut m = FxHashMap::default();
        for i in 0..self.ints.len() {
            let v = if i < 3 { self.r.below(9) as i128 - 4 } else { [0, 1, 2, 3, 4, 5, 6, 255][self.r.below(if i == 3 { 7 } else { 8 }) as usize] };
            m.insert(self.ints[i], V::Int(v));
        }
        for &b in &self.bools {
            m.insert(b, V::Bool(self.r.below(2) == 0));
        }
        let elem = |r: &mut Rand| V::Elem(r.below(4) as u32);
        for &s in &self.seqs {
            let n = self.r.below(4);
            m.insert(s, V::Seq((0..n).map(|_| V::Int(self.r.below(4) as i128)).collect()));
        }
        for &s in &self.generic {
            let n = self.r.below(4);
            m.insert(s, V::Seq((0..n).map(|_| elem(&mut self.r)).collect()));
        }
        for &s in &self.elems {
            m.insert(s, elem(&mut self.r));
        }
        for &s in &self.structs {
            let f = (0..2).map(|_| V::Int(self.r.below(5) as i128 - 1)).collect();
            m.insert(s, V::Mk(0, f));
        }
        m
    }
}

pub fn round(seed: u64) -> (bool, bool) {
    let mut g = Gen::new(seed);
    let n = 2 + g.r.below(5);
    let facts: Vec<T> = (0..n).map(|_| g.formula(3)).collect();
    let mut found = None;
    for _ in 0..400 {
        let m = g.model();
        let salt = g.r.next();
        let mut e = Eval::new(&g.ar, m, salt);
        if facts.iter().all(|f| e.eval(*f).is_some_and(|v| v.bool())) {
            found = Some(e.env);
            break;
        }
    }
    let mut s = Solver::default();
    let small = Limits { conflicts: 400, rounds: 60, instances: 100, work: 200_000, nodes: 3000, depth: 2, large: true, steps: true, alike: false, whole: false };
    let (v, p) = s.solve_with_proof(&mut g.ar, &facts, &mut (), small);
    let unsat = matches!(v, Verdict::Unsat);
    for _ in 0..3 {
        let m = g.model();
        let salt = g.r.next();
        let mut e = Eval::new(&g.ar, m, salt);
        for s in p.steps.iter().filter(|s| !matches!(s.origin, Origin::Input(_) | Origin::Learned)) {
            let values: Option<Vec<bool>> = p.clause(s).iter().map(|&l| Some(e.eval(p.atoms[l as usize / 2])?.bool() == (l & 1 == 0))).collect();
            if values.is_some_and(|v| v.iter().all(|b| !b)) {
                let shown: Vec<String> = p.clause(s).iter().map(|&l| format!("{}{}", if l & 1 == 1 { "!" } else { "" }, crate::show::raw(&g.ar, p.atoms[l as usize / 2]))).collect();
                panic!("seed {seed}: {:?} is false: {shown:?} in {:?}", s.origin, e.env);
            }
        }
    }
    if unsat {
        assert!(found.is_none(), "seed {seed}: refuted a satisfiable set, model {found:?}");
        for p in [&p, &p.needed()] {
            if let Err(e) = check(&mut g.ar, &facts, p) {
                panic!("seed {seed}: {e}");
            }
        }
    }
    (unsat, found.is_some())
}

#[test]
fn agrees_with_brute_force() {
    let rounds = std::env::var("PROVE_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(3000u64);
    let start = std::env::var("PROVE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0u64);
    let r = dream_base::par::par_map(rounds as usize, 16, |i| round(start + i as u64));
    let unsat = r.iter().filter(|x| x.0).count();
    let sat = r.iter().filter(|x| x.1).count();
    eprintln!("{rounds} rounds: {unsat} refuted, {sat} with a model, {} open", r.len() - unsat - sat);
    assert!(unsat * 20 > r.len());
}

fn quick_round(seed: u64) -> usize {
    let mut g = Gen::new(seed);
    let n = 1 + g.r.below(4);
    let facts: Vec<T> = (0..n)
        .map(|_| {
            let d = 1 + g.r.below(3) as u32;
            g.formula(d)
        })
        .collect();
    let mut models = vec![];
    for _ in 0..300 {
        let (m, salt) = (g.model(), g.r.next());
        let mut e = Eval::new(&g.ar, m.clone(), salt);
        if models.len() < 12 && facts.iter().all(|f| e.eval(*f).is_some_and(|v| v.bool())) {
            models.push((m, salt));
        }
    }
    let mut q = Quick::default();
    let possible = facts.iter().all(|f| q.assume(&mut g.ar, *f));
    assert!(possible || models.is_empty(), "seed {seed}: the facts were refuted but {:?} satisfies them", models[0]);
    if !possible {
        return 1;
    }
    let mut proven = 0;
    for _ in 0..12 {
        let d = 1 + g.r.below(3) as u32;
        let (goal, extra) = (g.formula(d), g.formula(d));
        let before = q.proves(&mut g.ar, goal);
        let mark = q.mark();
        q.assume(&mut g.ar, extra);
        q.pop(&mark);
        assert_eq!(before, q.proves(&mut g.ar, goal), "seed {seed}: undoing an assumption changed what is known");
        if before {
            proven += 1;
            for (m, salt) in &models {
                let mut e = Eval::new(&g.ar, m.clone(), *salt);
                assert!(e.eval(goal).is_none_or(|v| v.bool()), "seed {seed}: proved {} which is false in {m:?}", crate::show::raw(&g.ar, goal));
            }
        }
    }
    proven
}

#[test]
fn the_quick_tier_agrees_with_brute_force() {
    let rounds = std::env::var("PROVE_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(4000u64);
    let start = std::env::var("PROVE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0u64);
    let proven: usize = dream_base::par::par_map(rounds as usize, 16, |i| quick_round(start + i as u64)).into_iter().sum();
    eprintln!("{rounds} rounds: {proven} goals proven");
    assert!(proven as u64 > rounds / 2);
}

struct Sum {
    k: i128,
    c: Vec<i128>,
}
impl Sum {
    fn new(r: &mut Rand, n: usize) -> Sum {
        let near = |r: &mut Rand, x: i128| x + r.below(3) as i128 - 1;
        let least = i64::MIN as i128;
        let c = (0..n)
            .map(|_| match r.below(8) {
                0 | 1 => 0,
                2 => 1,
                3 => -1,
                4 => least,
                5 => near(r, -least),
                6 => near(r, least / 2),
                _ => near(r, 1 << 80),
            })
            .collect();
        let k = [0, 1, -1, least, -least, 1 << 100, -1 << 100][r.below(7) as usize];
        Sum { k, c }
    }
    fn term(&self, ar: &mut Arena, xs: &[T]) -> T {
        let mut sum = ar.int(self.k);
        for (x, c) in xs.iter().zip(&self.c) {
            let part = ar.scale(*c, *x);
            sum = ar.add(sum, part);
        }
        sum
    }
    fn order(&self, xs: &[i128], than: i128) -> std::cmp::Ordering {
        let low = |x: i128| x & u64::MAX as i128;
        let (mut above, mut below) = (0, 0);
        let halves = xs.iter().zip(&self.c).flat_map(|(x, c)| [(c * (x >> 32), 32), (c * (x & u32::MAX as i128), 0)]);
        for (part, up) in halves.chain([(self.k, 0), (-than.max(-i128::MAX), 0)]) {
            above += part >> (64 - up);
            below += low(part << up);
        }
        above += below >> 64;
        (above, low(below)).cmp(&(0, 0))
    }
}

fn largest_round(seed: u64) -> usize {
    let mut r = Rand(seed);
    let mut ar = Arena::new();
    let (xs, corners): (Vec<T>, Vec<[i128; 3]>) = (0..4)
        .map(|_| {
            let t = if r.below(2) == 0 { IntTy::I64 } else { IntTy::U64 };
            let (lo, hi) = int_bounds(t);
            if r.below(2) == 0 {
                return (ar.sym(K::int(t), sym::EMPTY), [lo, 0, hi]);
            }
            let end = if r.below(4) == 0 { lo } else { hi };
            let near = end - end.signum();
            let (which, a, b) = (ar.sym(K::BOOL, sym::EMPTY), ar.int(end), ar.int(near));
            (ar.ite(which, a, b), [end, near, near])
        })
        .unzip();
    let values: Vec<Vec<i128>> = (0..81).map(|i| corners.iter().enumerate().map(|(j, c)| c[i / 3usize.pow(j as u32) % 3]).collect()).collect();
    let mut q = Quick::default();
    let facts: Vec<Sum> = (0..1 + r.below(4)).map(|_| Sum::new(&mut r, xs.len())).collect();
    let zero = ar.int(0);
    let possible = facts.iter().all(|f| {
        let f = f.term(&mut ar, &xs);
        let f = ar.le(f, zero);
        q.assume(&mut ar, f)
    });
    let models: Vec<&Vec<i128>> = values.iter().filter(|v| facts.iter().all(|f| f.order(v, 0).is_le())).collect();
    assert!(possible || models.is_empty(), "seed {seed}: the facts were refuted but {:?} satisfies them", models[0]);
    let mut proven = 0;
    for _ in 0..12 {
        let goal = Sum::new(&mut r, xs.len());
        let t = goal.term(&mut ar, &xs);
        let (lo, hi) = ar.range(t);
        for v in &values {
            assert!(lo == NEG_INF || goal.order(v, lo).is_ge(), "seed {seed}: {v:?} is below the least value {lo}");
            assert!(hi == INF || goal.order(v, hi).is_le(), "seed {seed}: {v:?} is above the largest value {hi}");
        }
        let claim = ar.le(t, zero);
        if possible && q.proves(&mut ar, claim) {
            proven += 1;
            for v in &models {
                assert!(goal.order(v, 0).is_le(), "seed {seed}: proved {} which is false for {v:?}", crate::show::raw(&ar, claim));
            }
        }
    }
    proven
}

#[test]
fn the_quick_tier_is_right_about_the_largest_numbers() {
    let rounds = std::env::var("PROVE_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(20_000u64);
    let start = std::env::var("PROVE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0u64);
    let proven: usize = dream_base::par::par_map(rounds as usize, 16, |i| largest_round(start + i as u64)).into_iter().sum();
    eprintln!("{rounds} rounds: {proven} goals proven");
    assert!(proven as u64 > rounds / 2);
}

fn judged_round(seed: u64) -> (Option<String>, Tally) {
    let mut g = Gen::new(seed);
    g.ar.made = Some(FxHashSet::default());
    g.shifts = true;
    let n = 2 + g.r.below(5);
    let mut facts: Vec<T> = (0..n).map(|_| g.formula(3)).collect();
    if seed.is_multiple_of(8) {
        facts.push(g.sum_of_wholes());
    }
    if seed % 8 == 4 {
        facts = vec![g.masks_of_a_word()];
    }
    let small = Limits { conflicts: 100, rounds: 30, instances: 60, work: 50_000, nodes: 1000, depth: 2, large: true, steps: true, alike: false, whole: false };
    let mut judge = Judge::default();
    let (_, p) = Solver::default().solve_with_proof(&mut g.ar, &facts, &mut (), small);
    judge.hear(&mut g.ar, &p);
    for _ in 0..3 {
        let x = if g.r.below(3) == 0 { g.structure(2) } else { g.choice(2) };
        judge.hear_rule(&mut g.ar, Rule::Parts(x, g.r.below(3) as u32));
    }
    let wrong = judge.decide(&mut g.ar, seed).err().map(|e| format!("seed {seed}: {e}"));
    (wrong, judge.tally)
}

#[test]
fn every_rule_is_true_in_every_model() {
    let rounds = std::env::var("PROVE_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(1500u64);
    let start = std::env::var("PROVE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0u64);
    let mut all = dream_base::par::par_map(rounds as usize, 16, |i| judged_round(start + i as u64));
    let mut tally = Tally::default();
    all.iter().for_each(|x| tally.add(&x.1));
    tally.show();
    let rules = include_str!("../smt/rules.rs").split_once("pub enum Rule {").unwrap().1.split_once("\n}").unwrap().0;
    let never: Vec<&str> = rules.lines().filter_map(|l| l.trim().split_once('(')).map(|r| r.0).filter(|r| !tally.heard.keys().any(|k| k.0 == *r)).collect();
    assert!(rounds < 1500 || never.is_empty(), "no round makes the solver use {never:?}");
    let wrong: Vec<String> = all.iter_mut().filter_map(|x| x.0.take()).collect();
    assert!(wrong.is_empty(), "{} rounds are wrong\n{}", wrong.len(), wrong[..wrong.len().min(8)].join("\n"));
}
