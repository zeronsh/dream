use super::fuzz::Rand;
use crate::quick::Quick;
use crate::smt::{Limits, Solver, Verdict};
use crate::term::{Arena, INF, K, NEG_INF, Op, T, int_bounds, int_ty_of};
use dream_base::sym;
use std::cmp::Ordering;

const LIMBS: usize = 20;
const ROOM: u32 = 600;
const MODELS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Big([u32; LIMBS]);

impl Big {
    fn of(v: i128) -> Big {
        let above = if v < 0 { u32::MAX } else { 0 };
        Big(std::array::from_fn(|i| if i < 4 { (v >> (32 * i)) as u32 } else { above }))
    }
    fn is_negative(self) -> bool {
        self.0[LIMBS - 1] >> 31 == 1
    }
    fn is_zero(self) -> bool {
        self.0 == [0; LIMBS]
    }
    fn add(self, o: Big) -> Big {
        let mut carry = 0;
        Big(std::array::from_fn(|i| {
            let sum = self.0[i] as u64 + o.0[i] as u64 + carry;
            carry = sum >> 32;
            sum as u32
        }))
    }
    fn not(self) -> Big {
        Big(self.0.map(|x| !x))
    }
    fn neg(self) -> Big {
        self.not().add(Big::of(1))
    }
    fn sub(self, o: Big) -> Big {
        self.add(o.neg())
    }
    fn abs(self) -> Big {
        if self.is_negative() { self.neg() } else { self }
    }
    fn mul(self, o: Big) -> Big {
        let mut out = [0u32; LIMBS];
        for i in 0..LIMBS {
            let mut carry = 0;
            for j in 0..LIMBS - i {
                let sum = self.0[i] as u64 * o.0[j] as u64 + out[i + j] as u64 + carry;
                out[i + j] = sum as u32;
                carry = sum >> 32;
            }
        }
        Big(out)
    }
    fn bits(self) -> u32 {
        let x = self.abs().0;
        (0..LIMBS).rev().find(|i| x[*i] != 0).map_or(0, |i| 32 * i as u32 + 32 - x[i].leading_zeros())
    }
    fn order(self, o: Big) -> Ordering {
        o.is_negative().cmp(&self.is_negative()).then_with(|| self.0.iter().rev().cmp(o.0.iter().rev()))
    }
    fn divided(self, o: Big) -> (Big, Big) {
        let (a, b) = (self.abs(), o.abs());
        let (mut q, mut r) = (Big::of(0), Big::of(0));
        for i in (0..a.bits()).rev() {
            r = r.add(r).add(Big::of((a.0[i as usize / 32] >> (i % 32) & 1) as i128));
            q = q.add(q);
            if r.order(b).is_ge() {
                r = r.sub(b);
                q = q.add(Big::of(1));
            }
        }
        (if self.is_negative() != o.is_negative() { q.neg() } else { q }, if self.is_negative() { r.neg() } else { r })
    }
    fn with(self, o: Big, f: impl Fn(u32, u32) -> u32) -> Big {
        Big(std::array::from_fn(|i| f(self.0[i], o.0[i])))
    }
}

type Values<X> = [X; MODELS];

struct World {
    r: Rand,
    ar: Arena,
    numbers: Vec<(T, Values<Big>)>,
    claims: Vec<(T, Values<bool>)>,
    seed: u64,
}

impl World {
    fn edge(&mut self) -> i128 {
        let power = [0, 1, 3, 8, 31, 32, 62, 63, 64, 65, 96, 100, 119, 120, 121, 125, 126][self.r.below(17) as usize];
        let near = (1i128 << power) + self.r.below(3) as i128 - 1;
        let near = if self.r.below(9) == 0 { i128::MAX - self.r.below(2) as i128 } else { near };
        if self.r.below(2) == 0 { near } else { -near }
    }
    fn number(&mut self, t: T, values: Values<Big>) {
        if values.iter().any(|v| v.bits() > ROOM / 2) {
            return;
        }
        let (lo, hi) = self.ar.range(t);
        for v in values {
            assert!(lo == NEG_INF || v.order(Big::of(lo)).is_ge(), "seed {}: {} has the least value {lo}, and is {v:?}", self.seed, crate::show::raw(&self.ar, t));
            assert!(hi == INF || v.order(Big::of(hi)).is_le(), "seed {}: {} has the largest value {hi}, and is {v:?}", self.seed, crate::show::raw(&self.ar, t));
        }
        self.numbers.push((t, values));
    }
    fn claim(&mut self, t: T, values: Values<bool>) {
        let sure = [(Arena::TRUE, true), (Arena::FALSE, false)].into_iter().find(|x| x.0 == t);
        assert!(sure.is_none_or(|x| values.iter().all(|v| *v == x.1)), "seed {}: a comparison is {sure:?}, and is {values:?}", self.seed);
        self.claims.push((t, values));
    }
    fn begin(&mut self) {
        for i in 0..4 {
            let k = [K::int(int_ty_of(8)), K::int(int_ty_of(3)), K::NAT, K::MATH][(i + self.r.below(2) as usize) % 4];
            let t = self.ar.sym(k, sym::EMPTY);
            let (lo, hi) = self.ar.range(t);
            let values = std::array::from_fn(|_| {
                let v = self.edge();
                let v = if lo == 0 { v.abs() } else { v };
                if hi != INF && self.r.below(3) == 0 {
                    return Big::of([lo, hi, 0][self.r.below(3) as usize]);
                }
                let v = Big::of(if v < lo || v > hi { v % 1000 } else { v });
                let v = if lo == 0 { v.abs() } else { v };
                if hi == INF && self.r.below(3) == 0 { v.mul(Big::of(self.edge().abs())) } else { v }
            });
            self.number(t, values);
        }
        for _ in 0..3 {
            let k = self.edge();
            let t = self.ar.int(k);
            self.number(t, [Big::of(k); MODELS]);
        }
    }
    fn any(&mut self) -> (T, Values<Big>) {
        let n = self.numbers.len() as u64;
        let i = if self.r.below(2) == 0 { n - 1 - self.r.below(n.min(4)) } else { self.r.below(n) };
        self.numbers[i as usize]
    }
    fn step(&mut self) {
        let ((a, x), (b, y)) = (self.any(), self.any());
        let both = |f: &dyn Fn(Big, Big) -> Big| std::array::from_fn(|i| f(x[i], y[i]));
        match self.r.below(13) {
            0 | 1 => {
                let t = self.ar.add(a, b);
                self.number(t, both(&Big::add));
            }
            2 | 3 => {
                let t = self.ar.sub(a, b);
                self.number(t, both(&Big::sub));
            }
            4..=6 => {
                let t = self.ar.mul(a, b);
                self.number(t, both(&Big::mul));
            }
            7 if y.iter().all(|y| !y.is_zero()) => {
                let t = self.ar.div(a, b);
                self.number(t, both(&|x, y| x.divided(y).0));
            }
            8 if y.iter().all(|y| !y.is_zero()) => {
                let t = self.ar.rem(a, b);
                self.number(t, both(&|x, y| x.divided(y).1));
            }
            9 => {
                let ty = int_ty_of(self.r.below(10));
                let t = self.ar.wrap(ty, a);
                let whole = Big::of(1 << ty.bits());
                let end = Big::of(int_bounds(ty).1);
                self.number(
                    t,
                    x.map(|x| {
                        let low = x.with(whole.sub(Big::of(1)), |a, b| a & b);
                        if low.order(end).is_gt() { low.sub(whole) } else { low }
                    }),
                );
            }
            10 => {
                let which = self.r.below(3) as usize;
                let t = self.ar.bit([Op::BitAnd, Op::BitOr, Op::BitXor][which], a, b);
                self.number(t, both(&|x, y| x.with(y, |a, b| [a & b, a | b, a ^ b][which])));
            }
            11 => {
                let by = self.r.below(70) as i128;
                let by = self.ar.int(by.min(63));
                let k = self.ar.as_int(by).unwrap();
                let one = Big::of(1 << k);
                if self.r.below(2) == 0 {
                    let t = self.ar.bit(Op::Shl, a, by);
                    self.number(t, x.map(|x| x.mul(one)));
                } else {
                    let t = self.ar.bit(Op::Shr, a, by);
                    self.number(
                        t,
                        x.map(|x| {
                            let (q, r) = x.divided(one);
                            if r.is_negative() { q.sub(Big::of(1)) } else { q }
                        }),
                    );
                }
            }
            _ if !self.claims.is_empty() => {
                let (c, when) = self.claims[self.r.below(self.claims.len() as u64) as usize];
                let t = self.ar.ite(c, a, b);
                self.number(t, std::array::from_fn(|i| if when[i] { x[i] } else { y[i] }));
            }
            _ => {}
        }
        let ((a, x), (b, y)) = (self.any(), self.any());
        let (t, order): (T, fn(Ordering) -> bool) = match self.r.below(3) {
            0 => (self.ar.le(a, b), Ordering::is_le),
            1 => (self.ar.lt(a, b), Ordering::is_lt),
            _ => (self.ar.eq(a, b), Ordering::is_eq),
        };
        self.claim(t, std::array::from_fn(|i| order(x[i].order(y[i]))));
    }
}

fn round(seed: u64) -> usize {
    let mut w = World { r: Rand(seed), ar: Arena::new(), numbers: vec![], claims: vec![], seed };
    w.begin();
    for _ in 0..12 {
        w.step();
    }
    let mut proven = 0;
    let small = Limits { conflicts: 100, rounds: 30, instances: 60, work: 50_000, nodes: 1000, depth: 2, large: true, steps: true, alike: false, whole: false };
    for turn in 0..6 {
        let model = w.r.below(MODELS as u64) as usize;
        let mut facts = vec![];
        for _ in 0..1 + w.r.below(4) {
            let (t, values) = w.claims[w.r.below(w.claims.len() as u64) as usize];
            facts.push((if values[model] { t } else { w.ar.not(t) }, values.map(|v| v == values[model])));
        }
        let (goal, values) = w.claims[w.r.below(w.claims.len() as u64) as usize];
        let (goal, values) = if w.r.below(2) == 0 { (goal, values) } else { (w.ar.not(goal), values.map(|v| !v)) };
        let refuting = (0..MODELS).find(|i| facts.iter().all(|f| f.1[*i]) && !values[*i]);
        let mut q = Quick::default();
        let possible = facts.iter().all(|f| q.assume(&mut w.ar, f.0));
        let shown = |w: &World| facts.iter().map(|f| f.0).chain([goal]).map(|t| crate::show::raw(&w.ar, t)).collect::<Vec<_>>().join("\n    ");
        assert!(possible, "seed {seed}, turn {turn}: facts were refuted that a model satisfies:\n    {}", shown(&w));
        let is_quick = q.proves(&mut w.ar, goal);
        assert!(!is_quick || refuting.is_none(), "seed {seed}, turn {turn}: the quick tier proved what is false:\n    {}", shown(&w));
        let mut all: Vec<T> = facts.iter().map(|f| f.0).collect();
        all.push(w.ar.not(goal));
        let is_proven = matches!(Solver::default().solve_with_proof(&mut w.ar, &all, &mut (), small).0, Verdict::Unsat);
        assert!(!is_proven || refuting.is_none(), "seed {seed}, turn {turn}: the solver proved what is false:\n    {}", shown(&w));
        proven += (is_quick || is_proven) as usize;
    }
    proven
}

#[test]
fn numbers_past_all_words_are_never_proven_wrong() {
    let rounds = std::env::var("PROVE_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(20_000u64);
    let start = std::env::var("PROVE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0u64);
    let proven: usize = dream_base::par::par_map(rounds as usize, 16, |i| round(start + i as u64)).into_iter().sum();
    eprintln!("{rounds} rounds: {proven} goals proven");
    assert!(proven as u64 > rounds / 2);
}
