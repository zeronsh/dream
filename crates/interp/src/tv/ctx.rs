use super::blast::*;
use super::graph::Graph;
use super::mem::Write;
use super::sat::{Answer, neg};
use super::term::*;
use crate::val::{Val, Words};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::*;
use std::rc::Rc;

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Mask([u64; 4]);
const LAST: usize = 255;
impl Mask {
    pub fn one(i: usize) -> Mask {
        let i = i.min(LAST);
        let mut m = Mask::default();
        m.0[i / 64] |= 1 << (i % 64);
        m
    }
    pub fn or(mut self, o: Mask) -> Mask {
        self.0.iter_mut().zip(o.0).for_each(|(a, b)| *a |= b);
        self
    }
    pub fn has(&self, i: usize) -> bool {
        let i = i.min(LAST);
        self.0[i / 64] >> (i % 64) & 1 == 1
    }
    pub fn without(mut self, i: usize) -> Mask {
        if i < LAST {
            self.0[i / 64] &= !(1 << (i % 64));
        }
        self
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Fact {
    pub term: T,
    pub val: bool,
    reduced: T,
    pub deps: Mask,
}
#[derive(Clone, Copy)]
struct Readable {
    addr: T,
    size: u64,
    access: Access,
    deps: Mask,
}
#[derive(Clone, Copy)]
struct Extent {
    addr: T,
    len: T,
    access: Access,
    deps: Mask,
}

#[derive(Clone, Copy)]
struct Range {
    least: u64,
    most: u64,
    above: Mask,
    below: Mask,
}
impl Range {
    const ANY: Range = Range { least: 0, most: u64::MAX, above: Mask([0; 4]), below: Mask([0; 4]) };
    fn within(&mut self, other: Range, plus: u64) {
        let ((least, wraps), (most, wraps_too)) = (other.least.overflowing_add(plus), other.most.overflowing_add(plus));
        if wraps != wraps_too {
            return;
        }
        let deps = other.above.or(other.below);
        if least > self.least {
            (self.least, self.above) = (least, deps);
        }
        if most < self.most {
            (self.most, self.below) = (most, deps);
        }
    }
}

#[derive(Clone, Default)]
pub struct Ctx {
    pub facts: Vec<Fact>,
    known: FxHashMap<T, (T, Mask)>,
    sig: u64,
    memo: FxHashMap<T, (T, Mask)>,
    equals: FxHashMap<(T, T), Mask>,
    valid: Vec<Readable>,
    extents: Vec<Extent>,
    ranges: FxHashMap<T, Range>,
    open: Vec<(T, bool, Mask)>,
    fresh: u64,
    pub steps: u32,
    pub splits: u32,
    depth: u32,
    strict: bool,
}

pub enum Goal {
    Holds(T),
    Same(T, T),
    Never,
}

pub struct Mismatch {
    pub why: String,
    pub at: Option<(T, Type)>,
    pub slot: Option<u32>,
}
impl From<String> for Mismatch {
    fn from(why: String) -> Self {
        Mismatch { why, at: None, slot: None }
    }
}

#[derive(Clone, Copy)]
pub enum Slots<'a> {
    None,
    Private,
    Except(&'a FxHashSet<u32>),
}
#[derive(Clone, Copy)]
pub struct Region {
    pub below: T,
    pub to: T,
    pub from: T,
    pub len: T,
    pub copies: bool,
}
pub struct Excluded<'a> {
    pub at_exit: bool,
    pub ignored: Slots<'a>,
    pub differing: &'a [(T, Type)],
}

#[derive(Default)]
pub struct Engine {
    pub t: Terms,
    pub g: Graph,
    pub work: u64,
    pub sat_calls: u32,
    pub patience: u64,
    pub gave_up: bool,
    pub spare: Spare,
    asked: FxHashSet<(Vec<T>, T, T)>,
    cores: Vec<(Vec<T>, T, T)>,
    atoms: FxHashMap<T, Rc<[T]>>,
    examples: Vec<FxHashMap<T, Val>>,
}

pub const WORK: u64 = 1_500_000;
pub const PATIENCE: [u64; 2] = [40_000, 150_000];
const PATIENCE_IN_PART: u64 = 5_000;
const SAT_CALLS: u32 = 400;
const EXAMPLES: usize = 24;
const STEPS_PER_WORK: u64 = 16;

impl Engine {
    pub fn exhausted(&self) -> bool {
        self.work + self.t.steps / STEPS_PER_WORK > WORK
    }
    pub fn contains(&self, t: T, x: T) -> bool {
        self.mentions(t, bit(x), &mut |y| y == x)
    }
    pub fn mentions(&self, t: T, sig: u64, f: &mut dyn FnMut(T) -> bool) -> bool {
        let mut seen = FxHashSet::default();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if self.t.sigs[t as usize] & sig == 0 || !seen.insert(t) {
                continue;
            }
            if f(t) {
                return true;
            }
            stack.extend(self.t.args(t));
        }
        false
    }

    pub fn rewrite(&mut self, c: &mut Ctx, t: T) -> (T, Mask) {
        self.rewrite_at(c, t, 0)
    }
    fn rewrite_at(&mut self, c: &mut Ctx, t: T, depth: u32) -> (T, Mask) {
        if self.t.sigs[t as usize] & c.sig == 0 || depth > 40 || self.exhausted() {
            return (t, Mask::default());
        }
        if let Some(r) = c.memo.get(&t) {
            return *r;
        }
        self.work += 1;
        let r = if let Some((r, m)) = c.known.get(&t).copied() {
            let (r, n) = self.rewrite_at(c, r, depth + 1);
            (r, m.or(n))
        } else {
            let args = self.t.args(t).to_vec();
            let mut m = Mask::default();
            let skip = self.t.as_gamma(t).and_then(|(q, x, y)| {
                let (q, n) = self.rewrite_at(c, q, depth);
                self.t.as_int(q).map(|v| (if v == 1 { x } else { y }, n))
            });
            if let Some((arm, n)) = skip {
                let (r, m) = self.rewrite_at(c, arm, depth);
                (r, m.or(n))
            } else {
                let new: Vec<T> = args
                    .iter()
                    .map(|a| {
                        let (a, n) = self.rewrite_at(c, *a, depth);
                        m = m.or(n);
                        a
                    })
                    .collect();
                if new == args {
                    (t, Mask::default())
                } else {
                    let u = self.t.rebuild(t, &new);
                    let (r, n) = if u == t { (t, Mask::default()) } else { self.rewrite_at(c, u, depth + 1) };
                    (r, m.or(n))
                }
            }
        };
        let r = match self.settled(c, r.0) {
            Some((u, m)) => {
                let (u, n) = self.rewrite_at(c, u, depth + 1);
                (u, r.1.or(m).or(n))
            }
            None => r,
        };
        c.memo.insert(t, r);
        r
    }

    pub fn assume(&mut self, c: &Ctx, term: T, val: bool) -> Result<Ctx, Mask> {
        let mut c = c.clone();
        let (r, m) = self.rewrite(&mut c, term);
        let deps = m.or(Mask::one(c.facts.len()));
        c.facts.push(Fact { term, val, reduced: r, deps });
        self.learn(&mut c, r, val, deps)?;
        self.close(&mut c)?;
        Ok(c)
    }
    fn close(&mut self, c: &mut Ctx) -> Result<(), Mask> {
        while c.fresh != 0 && !self.exhausted() {
            let fresh = std::mem::take(&mut c.fresh);
            let (touched, others) = std::mem::take(&mut c.open).into_iter().partition(|o| self.t.sigs[o.0 as usize] & fresh != 0);
            c.open = others;
            for (t, v, m) in touched {
                let mut deps = m;
                let mut new = vec![];
                for a in self.t.args(t).to_vec() {
                    let (a, n) = self.rewrite(c, a);
                    deps = deps.or(n);
                    new.push(a);
                }
                if new == self.t.args(t) {
                    c.open.push((t, v, m));
                } else {
                    let u = self.t.rebuild(t, &new);
                    self.learn(c, u, v, deps)?;
                }
            }
        }
        Ok(())
    }
    pub fn replace(&mut self, c: &mut Ctx, from: T, to: T, m: Mask) {
        if from == to || self.contains(to, from) {
            return;
        }
        c.known.insert(from, (to, m));
        c.sig |= bit(from);
        c.fresh |= bit(from);
        let sigs = &self.t.sigs;
        let b = bit(from);
        c.memo.retain(|t, (r, _)| (sigs[*t as usize] | sigs[*r as usize]) & b == 0);
    }
    fn learn(&mut self, c: &mut Ctx, t: T, v: bool, m: Mask) -> Result<(), Mask> {
        if let Some(k) = self.t.as_int(t) {
            return if (k == 1) == v { Ok(()) } else { Err(m) };
        }
        if let Some(n) = self.t.as_not(t) {
            return self.learn(c, n, !v, m);
        }
        let truth = self.t.bool(v);
        let op = self.t.op(t);
        let args = self.t.args(t).to_vec();
        self.replace(c, t, truth, m);
        match op {
            Op::Pure(Inst::Cmp(cc @ (Cc::Ult | Cc::Eq), ..)) if self.t.as_int(args[1]).is_some_and(|k| if cc == Cc::Ult { !v || k > 0 } else { !v && k == 0 }) => {
                let k = self.t.as_int(args[1]).unwrap();
                self.between(c, args[0], if cc == Cc::Eq { Range { least: 1, ..Range::ANY } } else if v { Range { most: k - 1, ..Range::ANY } } else { Range { least: k, ..Range::ANY } }, m)?;
            }
            Op::Pure(Inst::Bin(BinOp::And, ..)) if v => return self.relearn(c, args[0], true, m).and_then(|_| self.relearn(c, args[1], true, m)),
            Op::Pure(Inst::Bin(BinOp::Or, ..)) if !v => return self.relearn(c, args[0], false, m).and_then(|_| self.relearn(c, args[1], false, m)),
            Op::Pure(Inst::Cmp(Cc::Eq, ..)) if v && self.t.ty(args[0]) != Type::B1 => return self.solve_for(c, args[0], args[1], m),
            Op::Pure(Inst::Cmp(cc @ (Cc::Ult | Cc::Slt), ..)) if v && self.t.as_int(args[1]).is_none() => {
                let back = self.t.pure(Inst::Cmp(cc, Value(0), Value(1)), Type::B1, &[args[1], args[0]]);
                let same = self.t.eq(args[0], args[1]);
                let (after, below) = (self.t.add(args[0], 1), self.t.add(args[1], u64::MAX));
                let next = self.t.pure(Inst::Cmp(cc, Value(0), Value(1)), Type::B1, &[args[1], after]);
                let prior = self.t.pure(Inst::Cmp(cc, Value(0), Value(1)), Type::B1, &[below, args[0]]);
                return [back, same, next, prior].into_iter().try_for_each(|t| self.relearn(c, t, false, m));
            }
            Op::Pure(Inst::Bin(BinOp::And | BinOp::Or, ..)) => c.open.push((t, v, m)),
            Op::Valid { size, access } if v => c.valid.push(Readable { addr: args[0], size, access, deps: m }),
            Op::ValidLen { access } if v => {
                c.extents.push(Extent { addr: args[0], len: args[1], access, deps: m });
                if self.t.as_int(args[1]).is_none() {
                    self.between(c, args[1], Range { most: i64::MAX as u64, ..Range::ANY }, m)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn between(&mut self, c: &mut Ctx, x: T, new: Range, m: Mask) -> Result<(), Mask> {
        let r = c.ranges.entry(x).or_insert(Range::ANY);
        if new.least > r.least {
            (r.least, r.above) = (new.least, m);
        }
        if new.most < r.most {
            (r.most, r.below) = (new.most, m);
        }
        let r = *r;
        c.sig |= bit(x);
        if self.t.limited.contains(&x) {
            let (sigs, b) = (&self.t.sigs, bit(x));
            c.memo.retain(|t, (r, _)| (sigs[*t as usize] | sigs[*r as usize]) & b == 0);
        }
        if r.least > r.most { Err(r.above.or(r.below)) } else { Ok(()) }
    }
    fn settled(&mut self, c: &Ctx, t: T) -> Option<(T, Mask)> {
        let Op::Pure(i @ Inst::Bin(BinOp::UMin | BinOp::UMax, ..)) = self.t.op(t) else { return None };
        let (x, y) = (self.t.arg(t, 0), self.t.arg(t, 1));
        let (r, k) = (c.ranges.get(&x)?, self.t.as_int(y)?);
        let (small, large) = match i {
            Inst::Bin(BinOp::UMin, ..) => (x, y),
            _ => (y, x),
        };
        if r.most <= k {
            Some((small, r.below))
        } else if r.least >= k {
            Some((large, r.above))
        } else {
            None
        }
    }
    fn relearn(&mut self, c: &mut Ctx, t: T, v: bool, m: Mask) -> Result<(), Mask> {
        let (r, n) = self.rewrite(c, t);
        self.learn(c, r, v, m.or(n))
    }
    fn solve_for(&mut self, c: &mut Ctx, a: T, b: T, m: Mask) -> Result<(), Mask> {
        let ty = self.t.ty(a);
        if ty.is_vector() || ty.is_float() {
            return Ok(());
        }
        let d = self.t.lin(ty, 0, [(a, 1), (b, u64::MAX)]);
        let (_, parts) = self.t.split(d);
        if parts.len() > 1 && parts.iter().any(|p| self.t.pointers.contains(&p.0)) {
            return Ok(());
        }
        let mut order: Vec<(T, u64)> = parts.into_iter().filter(|p| p.1 & 1 == 1).collect();
        order.sort_by_key(|p| std::cmp::Reverse(p.0));
        for (x, k) in order {
            let inv = (0..6).fold(1u64, |i, _| i.wrapping_mul(2u64.wrapping_sub(k.wrapping_mul(i))));
            let rest = self.t.lin(ty, 0, [(d, inv.wrapping_neg()), (x, 1)]);
            if self.contains(rest, x) {
                continue;
            }
            self.replace(c, x, rest, m);
            if let (Some(r), Some(v)) = (c.ranges.get(&x), self.t.as_int(rest)) && !(r.least..=r.most).contains(&v) {
                return Err(m.or(r.above).or(r.below));
            }
            if let (Op::Pure(Inst::Cast(CastOp::Zext, ..)), Some(v)) = (self.t.op(x), self.t.as_int(rest)) {
                let y = self.t.arg(x, 0);
                let narrow = self.t.ty(y);
                if v > crate::sem::mask(narrow.scalar_bits()) {
                    return Err(m);
                }
                let v = self.t.int(narrow, v);
                let e = self.t.eq(y, v);
                return self.relearn(c, e, true, m);
            }
            break;
        }
        Ok(())
    }
    pub fn forget_validity(&mut self, c: &Ctx) -> Ctx {
        let mut n = Ctx { steps: c.steps, splits: c.splits, strict: c.strict, ..Ctx::default() };
        let mut effects: Vec<(T, (T, Mask))> = c.known.iter().filter(|k| matches!(self.t.op(*k.0), Op::Effect(_))).map(|(k, v)| (*k, *v)).collect();
        effects.sort_by_key(|e| e.0);
        for (from, (to, m)) in effects {
            self.replace(&mut n, from, to, m);
        }
        for f in &c.facts {
            if matches!(self.t.op(f.term), Op::Valid { .. } | Op::ValidLen { .. }) {
                n.facts.push(Fact { term: self.t.bool(true), val: true, reduced: self.t.bool(true), deps: Mask::default() });
                continue;
            }
            match self.assume(&n, f.term, f.val) {
                Ok(x) => n = x,
                Err(_) => n.facts.push(*f),
            }
        }
        n
    }

    fn atoms(&mut self, t: T) -> Rc<[T]> {
        if let Some(known) = self.atoms.get(&t) {
            return known.clone();
        }
        let (mut stack, mut seen, mut out) = (vec![t], FxHashSet::default(), vec![]);
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match self.t.op(t) {
                Op::Const(_) => {}
                Op::Pure(_) | Op::Lin(_) | Op::Concat => stack.extend(self.t.args(t)),
                _ => out.push(t),
            }
        }
        let out: Rc<[T]> = out.into();
        self.atoms.insert(t, out.clone());
        out
    }
    fn solver(&mut self, c: &Ctx, goal: &Goal) -> Option<Mask> {
        if self.sat_calls >= SAT_CALLS || self.exhausted() {
            return None;
        }
        let mut atoms: FxHashSet<T> = FxHashSet::default();
        let every = matches!(goal, Goal::Never);
        match goal {
            Goal::Never => {}
            Goal::Holds(g) => atoms.extend(self.atoms(*g).iter()),
            Goal::Same(a, b) => {
                atoms.extend(self.atoms(*a).iter());
                atoms.extend(self.atoms(*b).iter());
            }
        }
        let mut sizes: Vec<Fact> = vec![];
        for e in &c.extents {
            if self.t.as_int(e.len).is_none() {
                let k = self.t.int(Type::I64, 1 << 63);
                let term = self.t.ult(e.len, k);
                sizes.push(Fact { term, val: true, reduced: term, deps: e.deps });
            }
        }
        let mut chosen: Vec<&Fact> = vec![];
        let mut rest: Vec<(&Fact, Rc<[T]>)> = vec![];
        for f in c.facts.iter().chain(&sizes) {
            if !matches!(self.t.op(f.reduced), Op::Valid { .. } | Op::ValidLen { .. } | Op::Defined | Op::Const(_)) {
                rest.push((f, self.atoms(f.reduced)));
            }
        }
        while chosen.len() < 80 {
            let n = chosen.len();
            rest.retain(|(f, s)| {
                let hit = every || s.iter().any(|a| atoms.contains(a));
                if hit {
                    chosen.push(f);
                    atoms.extend(s.iter());
                }
                !hit
            });
            if chosen.len() == n {
                break;
            }
        }
        self.ask(&chosen, goal)
    }
    fn strongest(&mut self, chosen: &[&Fact]) -> Result<Vec<(T, Mask)>, Mask> {
        let mut facts: Vec<(T, Mask)> = vec![];
        let mut limits: FxHashMap<T, Range> = FxHashMap::default();
        for f in chosen {
            let (mut t, mut val) = (f.reduced, f.val);
            if let Op::Pure(Inst::Cmp(Cc::Ult, ..)) = self.t.op(t) {
                if let Some(k) = self.t.as_int(self.t.arg(t, 1)) {
                    t = self.t.below(self.t.arg(t, 0), k).unwrap_or(t);
                }
            }
            if let Some(n) = self.t.as_not(t) {
                (t, val) = (n, !val);
            }
            match self.t.as_int(t) {
                Some(k) if (k == 1) == val => continue,
                Some(_) => return Err(f.deps),
                None => {}
            }
            match (self.t.op(t), self.t.args(t).get(1).and_then(|k| self.t.as_int(*k))) {
                (Op::Pure(Inst::Cmp(Cc::Ult, ..)), Some(k)) => {
                    let r = limits.entry(self.t.arg(t, 0)).or_insert(Range::ANY);
                    if val && k <= r.most {
                        (r.most, r.below) = (k - 1, f.deps);
                    } else if !val && k > r.least {
                        (r.least, r.above) = (k, f.deps);
                    }
                }
                _ => facts.push((t * 2 + val as T, f.deps)),
            }
        }
        for (x, r) in limits {
            if r.least > r.most {
                return Err(r.above.or(r.below));
            }
            let ends = [(r.least > 0).then_some((r.least, 0, r.above)), (r.most < u64::MAX).then(|| (r.most + 1, 1, r.below))];
            for (k, val, deps) in ends.into_iter().flatten() {
                let k = self.t.int(self.t.ty(x), k);
                let t = self.t.pure(Inst::Cmp(Cc::Ult, Value(0), Value(1)), Type::B1, &[x, k]);
                facts.push((t * 2 + val, deps));
            }
        }
        facts.sort_unstable_by_key(|f| f.0);
        facts.dedup_by_key(|f| f.0);
        Ok(facts)
    }
    fn ask(&mut self, chosen: &[&Fact], goal: &Goal) -> Option<Mask> {
        let facts = match self.strongest(chosen) {
            Ok(f) => f,
            Err(m) => return Some(m),
        };
        let (a, b) = match goal {
            Goal::Never => (T::MAX, T::MAX),
            Goal::Holds(g) => (*g, T::MAX),
            Goal::Same(a, b) => (*a.min(b), *a.max(b)),
        };
        let deps = |core: &[T]| core.iter().try_fold(Mask::default(), |m, f| facts.binary_search_by_key(f, |x| x.0).ok().map(|k| m.or(facts[k].1)));
        if let Some(m) = self.cores.iter().rev().filter(|(_, x, y)| (*x, *y) == (a, b) || *x == T::MAX).find_map(|(core, ..)| deps(core)) {
            return Some(m);
        }
        let question = (facts.iter().map(|f| f.0).collect::<Vec<T>>(), a, b);
        if self.asked.contains(&question) {
            return None;
        }
        if let Some(k) = (0..self.examples.len()).rev().find(|k| self.refutes(&self.examples[*k], &question)) {
            let e = self.examples.remove(k);
            self.examples.push(e);
            self.work += 20;
            return None;
        }
        let mut leaves: FxHashSet<T> = question.0.iter().flat_map(|f| self.atoms(f / 2).to_vec()).collect();
        for g in [a, b] {
            if g != T::MAX {
                leaves.extend(self.atoms(g).iter());
            }
        }
        self.sat_calls += 1;
        let mut z = Blaster::with(&self.t, std::mem::take(&mut self.spare));
        let given = question.0.len();
        let g = match goal {
            Goal::Never => BOT,
            Goal::Holds(g) => z.bits(*g)[0],
            Goal::Same(a, b) => {
                let (a, b) = (z.bits(*a), z.bits(*b));
                z.same(&a, &b)
            }
        };
        if !z.full {
            z.sat.assume(neg(g), given);
        }
        for (k, f) in question.0.iter().enumerate().rev() {
            if z.full || z.sat.broken {
                break;
            }
            let l = z.bits(f / 2)[0] ^ (f & 1 ^ 1);
            if !z.full {
                z.sat.assume(l, k);
            }
        }
        let patience = if z.full { self.patience.min(PATIENCE_IN_PART) } else { self.patience };
        let answer = match z.sat.solve(patience) {
            Answer::Sat if z.full => Answer::Unknown,
            a => a,
        };
        self.work += z.sat.size() as u64 + z.sat.spent;
        let example: Option<FxHashMap<T, Val>> = (answer == Answer::Sat).then(|| leaves.iter().filter_map(|t| Some((*t, z.found(*t)?))).collect());
        let core = z.sat.core;
        self.spare = z.spare();
        self.gave_up |= answer == Answer::Unknown;
        if let Some(e) = example.filter(|e| self.refutes(e, &question)) {
            self.examples.push(e);
            if self.examples.len() > EXAMPLES {
                self.examples.remove(0);
            }
        }
        if answer != Answer::Unsat {
            self.asked.insert(question);
            return None;
        }
        let used: Vec<T> = question.0.iter().enumerate().filter(|(k, _)| core.has(*k)).map(|(_, f)| *f).collect();
        let m = deps(&used);
        self.cores.push(if core.has(given) { (used, a, b) } else { (used, T::MAX, T::MAX) });
        m
    }

    fn refutes(&self, example: &FxHashMap<T, Val>, (facts, a, b): &(Vec<T>, T, T)) -> bool {
        let mut memo = FxHashMap::default();
        let mut lacks = false;
        let mut value = |t: T| {
            let v = self.t.value(
                t,
                &mut |l| {
                    let known = example.get(&l).copied();
                    lacks |= known.is_none() && !matches!(self.t.op(l), Op::Param(_) | Op::Mu(..));
                    known.unwrap_or(Val::new(self.t.ty(l), 0))
                },
                &mut memo,
            );
            v.filter(|v| !lacks && v.undef.iter().all(|u| *u == 0))
        };
        let is = |v: Option<Val>, k: u64| v.is_some_and(|v| v.w[0] & 1 == k);
        if !facts.iter().all(|f| self.t.op(f / 2) == Op::Pure(Inst::Nop) || is(value(f / 2), *f as u64 & 1)) {
            return false;
        }
        match (*a, *b) {
            (T::MAX, _) => true,
            (a, T::MAX) => is(value(a), 0),
            (a, b) => value(a).zip(value(b)).is_some_and(|(a, b)| a.w != b.w),
        }
    }
    pub fn infeasible(&mut self, c: &Ctx) -> Option<Mask> {
        self.solver(c, &Goal::Never)
    }

    pub fn prove(&mut self, c: &mut Ctx, goal: T) -> Option<Mask> {
        let (g, m) = self.rewrite(c, goal);
        self.prove_reduced(c, g).map(|n| m.or(n))
    }
    fn prove_reduced(&mut self, c: &mut Ctx, g: T) -> Option<Mask> {
        if let Some(v) = self.t.as_int(g) {
            return (v == 1).then(Mask::default);
        }
        let args = self.t.args(g).to_vec();
        match self.t.op(g) {
            Op::Valid { size, access } => self.covered(c, args[0], size, access).or_else(|| self.covered_by_another_name(c, args[0], size, access)).or_else(|| if access.in_page { self.within_a_page(c, args[0], size) } else { None }),
            Op::ValidLen { access } if access.align_log2 == 0 => {
                let same: Vec<Extent> = c.extents.iter().copied().filter(|e| e.addr == args[0] && self.t.allows(e.access, access)).collect();
                same.into_iter().find_map(|e| {
                    let less = self.t.ult(e.len, args[1]);
                    let fits = self.t.not(less);
                    self.prove(c, fits).map(|m| m.or(e.deps))
                })
            }
            Op::Defined => {
                let known: Vec<(T, Mask)> = c.facts.iter().filter(|f| f.val && self.t.op(f.term) == Op::Defined).map(|f| (self.t.arg(f.term, 0), f.deps)).collect();
                known.into_iter().find_map(|(t, m)| self.same(c, t, args[0]).ok().map(|n| m.or(n)))
            }
            Op::ValidLen { .. } | Op::Pure(Inst::Nop) => None,
            Op::Pure(Inst::Bin(BinOp::And, ..)) => {
                let m = self.prove(c, args[0])?;
                Some(m.or(self.prove(c, args[1])?))
            }
            Op::Pure(Inst::Cmp(cc @ (Cc::Ult | Cc::Slt), ..)) => {
                let back = self.t.pure(Inst::Cmp(cc, Value(0), Value(1)), Type::B1, &[args[1], args[0]]);
                let same = self.t.eq(args[0], args[1]);
                let ((x, m), (y, n)) = (self.rewrite(c, back), self.rewrite(c, same));
                if self.t.as_int(x) == Some(0) && self.t.as_int(y) == Some(0) {
                    return Some(m.or(n));
                }
                self.solver(c, &Goal::Holds(g))
            }
            _ => self.solver(c, &Goal::Holds(g)),
        }
    }
    pub fn evident(&mut self, c: &mut Ctx, need: T) -> Option<Mask> {
        let (g, m) = self.rewrite(c, need);
        if let Some(v) = self.t.as_int(g) {
            return (v == 1).then_some(m);
        }
        let Op::Valid { size, access } = self.t.op(g) else { return None };
        let addr = self.t.arg(g, 0);
        self.beside(&c.valid, addr, size, access).ok().map(|n| m.or(n))
    }
    fn covered(&mut self, c: &mut Ctx, addr: T, size: u64, access: Access) -> Option<Mask> {
        self.covered_by(c, c.valid.clone(), addr, size, access).or_else(|| {
            let mut valid = c.valid.clone();
            let mut is_new = false;
            for r in &mut valid {
                let (at, m) = self.rewrite(c, r.addr);
                is_new |= at != r.addr;
                (r.addr, r.deps) = (at, r.deps.or(m));
            }
            if is_new { self.covered_by(c, valid, addr, size, access) } else { None }
        })
    }
    pub fn reads_alike(&self, a: T, b: T) -> bool {
        self.alike(a, b, 6)
    }
    fn alike(&self, a: T, b: T, depth: u32) -> bool {
        let (x, y) = (&self.t.nodes[a as usize], &self.t.nodes[b as usize]);
        a == b
            || depth > 0
                && x.op == y.op
                && x.ty == y.ty
                && match x.op {
                    Op::Load => x.args[1] == y.args[1],
                    Op::Lin(_) | Op::Pure(_) => x.coefs == y.coefs && x.args.len() == y.args.len() && x.args.iter().zip(&y.args).all(|(a, b)| self.alike(*a, *b, depth - 1)),
                    _ => false,
                }
    }
    fn within_a_page(&mut self, c: &mut Ctx, addr: T, size: u64) -> Option<Mask> {
        const PAGE: u64 = 4096;
        let last = self.t.int(Type::I64, PAGE.checked_sub(size)?);
        let mask = self.t.int(Type::I64, PAGE - 1);
        let at = self.t.pure(Inst::Bin(BinOp::And, Value(0), Value(1)), Type::I64, &[addr, mask]);
        let over = self.t.ult(last, at);
        let stays = self.t.not(over);
        let m = self.prove(c, stays)?;
        let first = self.t.valid(addr, 1, Access::new(0, false, false));
        self.prove(c, first).map(|n| m.or(n))
    }
    fn covered_by_another_name(&mut self, c: &mut Ctx, addr: T, size: u64, access: Access) -> Option<Mask> {
        let (addr, m) = self.rewrite(c, addr);
        let mut tries = 0;
        for r in c.valid.clone().into_iter().rev() {
            if r.size < size || r.access.align_log2 < access.align_log2 || !self.t.allows(r.access, access) {
                continue;
            }
            let (at, n) = self.rewrite(c, r.addr);
            if tries >= 2 || !self.reads_alike(addr, at) {
                continue;
            }
            tries += 1;
            if let Ok(k) = self.same(c, addr, at) {
                return Some(m.or(n).or(k).or(r.deps));
            }
        }
        None
    }
    fn beside(&mut self, valid: &[Readable], addr: T, size: u64, access: Access) -> Result<Mask, (bool, Mask, Vec<Readable>)> {
        let align_log2 = access.align_log2;
        let mut m = Mask::default();
        if size > i64::MAX as u64 {
            return Err((false, m, vec![]));
        }
        let mut aligned = align_log2 == 0;
        let mut parts: Vec<(i64, i64, Mask)> = vec![];
        let mut regions: Vec<Readable> = vec![];
        for r in valid.iter().copied() {
            let d = self.t.lin(Type::I64, 0, [(r.addr, 1), (addr, u64::MAX)]);
            let Some(d) = self.t.as_int(d) else {
                if self.t.allows(r.access, access) && r.size >= size && self.t.root(r.addr).is_some() && self.t.root(r.addr) == self.t.root(addr) {
                    regions.push(r);
                }
                continue;
            };
            if !aligned && r.access.align_log2 >= align_log2 && d.trailing_zeros() >= align_log2 as u32 {
                aligned = true;
                m = m.or(r.deps);
            }
            if self.t.allows(r.access, access) {
                parts.push((d as i64, (d as i64).saturating_add(r.size as i64), r.deps));
            }
        }
        parts.sort_by_key(|p| p.0);
        let mut upto = 0;
        for (lo, hi, d) in parts {
            if lo <= upto && hi > upto && upto < size as i64 {
                upto = hi;
                m = m.or(d);
            }
        }
        if aligned && upto >= size as i64 {
            return Ok(m);
        }
        Err((aligned, m, regions))
    }
    fn covered_by(&mut self, c: &mut Ctx, valid: Vec<Readable>, addr: T, size: u64, access: Access) -> Option<Mask> {
        let align_log2 = access.align_log2;
        let (aligned, m, mut regions) = match self.beside(&valid, addr, size, access) {
            Ok(m) => return Some(m),
            Err(rest) => rest,
        };
        if size > i64::MAX as u64 {
            return None;
        }
        regions.sort_by_key(|r| std::cmp::Reverse(r.size));
        for r in regions.into_iter().take(3) {
            let d = self.t.lin(Type::I64, 0, [(addr, 1), (r.addr, u64::MAX)]);
            let (off, coefs) = self.t.split(d);
            if !aligned && (r.access.align_log2 < align_log2 || coefs.iter().map(|p| p.1).chain([off]).any(|k| k & ((1 << align_log2) - 1) != 0)) {
                continue;
            }
            let last = self.t.int(Type::I64, r.size - size);
            let beyond = self.t.ult(last, d);
            let inside = self.t.not(beyond);
            if let Some(n) = self.prove(c, inside) {
                return Some(m.or(n).or(r.deps));
            }
        }
        if !aligned {
            return None;
        }
        for e in c.extents.clone() {
            if !self.t.allows(e.access, access) || self.t.root(e.addr) != self.t.root(addr) {
                continue;
            }
            let off = self.t.lin(Type::I64, 0, [(addr, 1), (e.addr, u64::MAX)]);
            if let Some(n) = self.has_room(c, off, e.len, size) {
                return Some(m.or(n).or(e.deps));
            }
            let left = self.t.lin(Type::I64, 0, [(e.len, 1), (off, u64::MAX)]);
            let n = self.t.int(Type::I64, size);
            let (p, q) = (self.t.ult(e.len, off), self.t.ult(left, n));
            let (p, q) = (self.t.not(p), self.t.not(q));
            let both = self.t.and(p, q);
            if let Some(n) = self.prove(c, both) {
                return Some(m.or(n).or(e.deps));
            }
        }
        None
    }

    fn span(&self, c: &Ctx, t: T) -> Range {
        let mut r = Range::ANY;
        if let Some(k) = self.t.as_int(t) {
            return Range { least: k, most: k, ..r };
        }
        let mut near: Vec<(u64, Range)> = c.ranges.iter().filter_map(|(u, known)| Some((self.apart_by(t, *u)?, *known))).collect();
        near.sort_by_key(|n| n.0);
        for k in (0..near.len()).chain(0..near.len()) {
            for (d, known) in near.clone() {
                let at = near[k].0;
                near[k].1.within(known, d.wrapping_sub(at));
            }
        }
        near.into_iter().for_each(|(d, known)| r.within(known, d));
        r
    }
    fn apart_by(&self, t: T, from: T) -> Option<u64> {
        if t == from {
            return Some(0);
        }
        let ((x, p), (y, q)) = (self.t.split(t), self.t.split(from));
        (p == q && self.t.ty(t) == Type::I64 && self.t.ty(from) == Type::I64).then(|| x.wrapping_sub(y))
    }
    fn has_room(&mut self, c: &Ctx, off: T, len: T, size: u64) -> Option<Mask> {
        if let Op::Pure(Inst::Bin(BinOp::UMin, ..)) = self.t.op(off) {
            return self.t.args(off).to_vec().iter().find_map(|a| self.has_room(c, *a, len, size));
        }
        if let Some(d) = self.apart_by(len, off).filter(|d| *d >= size) {
            let r = self.span(c, off);
            if r.most.checked_add(d).is_some() {
                return Some(r.below);
            }
        }
        let (plus, parts) = self.t.split(len);
        if let ([(least, 1)], true) = (&parts[..], plus <= i64::MAX as u64) {
            if let Op::Pure(Inst::Bin(BinOp::UMin, ..)) = self.t.op(*least) {
                let (x, y) = (self.t.arg(*least, 0), self.t.arg(*least, 1));
                let r = self.span(c, x);
                r.most.checked_add(plus)?;
                let (x, y) = (self.t.add(x, plus), self.t.add(y, plus));
                let s = self.span(c, y);
                let m = self.has_room(c, off, x, size)?;
                return self.has_room(c, off, y, size).map(|n| m.or(n).or(r.below).or(s.below));
            }
        }
        for f in &c.facts {
            let Op::Pure(Inst::Cmp(Cc::Ult, ..)) = self.t.op(f.reduced) else { continue };
            let (x, y) = (self.t.arg(f.reduced, 0), self.t.arg(f.reduced, 1));
            let (low, high) = if f.val { (x, y) } else { (y, x) };
            let (Some(p), Some(q)) = (self.apart_by(off, low), self.apart_by(len, high)) else { continue };
            let (l, h) = (self.span(c, low), self.span(c, high));
            let shift = |r: &Range, d: u64| {
                let d = d as i64 as i128;
                (d >= 0 || r.least as i128 + d >= 0) && (d <= 0 || r.most as i128 + d <= u64::MAX as i128)
            };
            let top = Range { most: l.most.min(h.most), ..l };
            if shift(&top, p) && shift(&h, q) && q as i64 as i128 - p as i64 as i128 + f.val as i128 >= size as i128 {
                return Some([f.deps, l.above, l.below, h.above, h.below].into_iter().fold(Mask::default(), Mask::or));
            }
        }
        None
    }
    fn some_gamma(&mut self, t: T) -> Option<T> {
        let mut seen = FxHashSet::default();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            self.t.steps += 1;
            if !seen.insert(t) || seen.len() > 400 {
                continue;
            }
            if let Some((c, ..)) = self.t.as_gamma(t) {
                return Some(c);
            }
            if !matches!(self.t.op(t), Op::Effect(_)) {
                stack.extend(self.t.args(t));
            }
        }
        None
    }
    fn cases(&mut self, c: &Ctx, on: T, f: &mut dyn FnMut(&mut Self, &mut Ctx) -> Result<Mask, Mismatch>) -> Result<Mask, Mismatch> {
        let mut total = Mask::default();
        for v in [true, false] {
            let i = c.facts.len();
            match self.assume(c, on, v) {
                Err(m) => total = total.or(m.without(i)),
                Ok(mut n) => {
                    n.splits += 1;
                    let m = f(self, &mut n)?;
                    total = total.or(if m.has(i) { m.without(i).or(n.facts[i].deps.without(i)) } else { m });
                }
            }
        }
        Ok(total)
    }

    fn past_other_classes(&mut self, c: &mut Ctx, t: T) -> Option<(T, Mask)> {
        if let Op::Lin(_) = self.t.op(t) {
            let mut args = self.t.args(t).to_vec();
            let mut total = None;
            for a in &mut args {
                if let Some((u, m)) = self.past_other_classes(c, *a) {
                    *a = u;
                    total = Some(total.map_or(m, |n: Mask| n.or(m)));
                }
            }
            return total.map(|m| (self.t.rebuild(t, &args), m));
        }
        if self.t.op(t) != Op::Load || self.t.op(self.t.arg(t, 0)) != Op::Store {
            return None;
        }
        let (mem, at, ty) = (self.t.arg(t, 0), self.t.arg(t, 1), self.t.ty(t));
        let place = (at, ty.bytes() as u64);
        let mut made: Vec<(T, u64, Access, Mask)> = vec![];
        for f in c.facts.clone() {
            if let (true, Op::Valid { size, access }) = (f.val, self.t.op(f.term)) {
                if access.made && self.t.has_class(access) {
                    let (p, m) = self.rewrite(c, self.t.arg(f.term, 0));
                    made.push((p, size, access, m.or(f.deps)));
                }
            }
        }
        let reads: Vec<(Access, Mask)> = made.iter().filter(|r| self.t.inside(place, (r.0, r.1))).map(|r| (r.2, r.3)).collect();
        let (mut below, mut total) = (mem, None);
        while self.t.op(below) == Op::Store && !reads.is_empty() {
            let (to, size) = (self.t.arg(below, 1), self.t.ty(self.t.arg(below, 2)).bytes() as u64);
            let known = made.iter().filter(|w| w.2.write && self.t.inside((to, size), (w.0, w.1))).find_map(|w| reads.iter().find(|r| self.t.other_class(r.0, w.2)).map(|r| r.1.or(w.3)));
            let Some(m) = known else { break };
            total = Some(total.map_or(m, |n: Mask| n.or(m)));
            below = self.t.arg(below, 0);
        }
        total.map(|m| (self.t.load(below, at, ty), m))
    }

    fn equal_bytes(&mut self, args: &[T], at: T, size: u64) -> T {
        let mut all = self.t.bool(true);
        for k in 0..size {
            let [x, y] = [args[1], args[2]].map(|p| {
                let p = self.t.lin(Type::I64, k, [(p, 1), (at, 1)]);
                self.t.load(args[0], p, Type::I8)
            });
            let q = self.t.eq(x, y);
            all = self.t.and(all, q);
        }
        all
    }
    fn all_equal(&mut self, t: T) -> T {
        let zero = |s: &Self, t: T| s.t.as_int(t) == Some(0);
        if self.t.op(t) != Op::Pure(Inst::Cmp(Cc::Eq, Value(0), Value(1))) || !zero(self, self.t.arg(t, 1)) {
            return t;
        }
        let mut all = self.t.bool(true);
        let mut left = vec![self.t.arg(t, 0)];
        while let Some(x) = left.pop() {
            let args = self.t.args(x).to_vec();
            let q = match self.t.op(x) {
                Op::Pure(Inst::Bin(BinOp::Or, ..)) => {
                    left.extend(args);
                    continue;
                }
                Op::Pure(Inst::Bin(BinOp::Xor, ..)) => self.t.eq(args[0], args[1]),
                _ => {
                    let none = self.t.int(self.t.ty(x), 0);
                    self.t.eq(x, none)
                }
            };
            all = self.t.and(all, q);
        }
        all
    }
    fn equal_pieces(&mut self, args: &[T], pieces: &[(u64, Type)]) -> T {
        let mut all = self.t.bool(true);
        for (at, ty) in pieces {
            let [x, y] = [args[1], args[2]].map(|p| {
                let p = self.t.add(p, *at);
                self.t.load(args[0], p, *ty)
            });
            let q = self.t.eq(x, y);
            all = self.t.and(all, q);
        }
        all
    }
    fn pieces_read(&self, b: T, mem: T, p: T) -> Vec<(u64, Type)> {
        let mut found = vec![];
        let mut seen = FxHashSet::default();
        let mut stack = vec![b];
        while let Some(t) = stack.pop() {
            if !seen.insert(t) || seen.len() > 1000 {
                continue;
            }
            match self.t.op(t) {
                Op::Load if self.t.arg(t, 0) == mem => {
                    let (off, parts) = self.t.split(self.t.arg(t, 1));
                    if parts == [(p, 1)] {
                        found.push((off, self.t.ty(t)));
                    }
                }
                Op::Pure(_) | Op::Lin(_) | Op::Concat => stack.extend(self.t.args(t)),
                _ => {}
            }
        }
        found.sort();
        found.dedup();
        found
    }
    fn runs_read(&self, c: &Ctx, b: T, mem: T, p: T) -> Vec<(u64, Vec<(T, u64)>, u64)> {
        let mut found: Vec<(Vec<(T, u64)>, u64, u64)> = vec![];
        let mut seen = FxHashSet::default();
        let mut stack: Vec<T> = c.facts.iter().map(|f| f.reduced).chain([b]).collect();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) || seen.len() > 4000 {
                continue;
            }
            match self.t.op(t) {
                Op::Load if self.t.arg(t, 0) == mem => {
                    let (off, mut parts) = self.t.split(self.t.arg(t, 1));
                    if let Some(k) = parts.iter().position(|x| *x == (p, 1)) {
                        parts.remove(k);
                        found.push((parts, off, self.t.ty(t).bytes() as u64));
                    }
                }
                Op::Pure(_) | Op::Lin(_) | Op::Concat => stack.extend(self.t.args(t)),
                _ => {}
            }
        }
        found.sort_by(|a, b| (&a.0, a.1 as i64).cmp(&(&b.0, b.1 as i64)));
        let mut runs: Vec<(u64, Vec<(T, u64)>, u64)> = vec![];
        for (parts, off, n) in found {
            match runs.last_mut().filter(|r| r.1 == parts && off.wrapping_sub(r.0) <= r.2) {
                Some(r) => r.2 = r.2.max(off.wrapping_sub(r.0) + n),
                None => runs.push((off, parts, n)),
            }
        }
        runs
    }
    fn compare_bytes(&mut self, c: &mut Ctx, a: T, b: T) -> Option<Mask> {
        const MOST: u64 = 64;
        if self.t.op(a) != Op::MemFn(true) {
            return if self.t.op(b) == Op::MemFn(true) { self.compare_bytes(c, b, a) } else { None };
        }
        let args = self.t.args(a).to_vec();
        let (mem, p, n) = (args[0], args[1], args[3]);
        let zero = self.t.int(Type::I64, 0);
        if let Some(n) = self.t.as_int(n) {
            if n > MOST {
                return None;
            }
            let mut pieces = self.pieces_read(b, mem, p);
            pieces.retain(|(at, ty)| at.checked_add(ty.bytes() as u64).is_some_and(|end| end <= n));
            let covered = pieces.iter().fold(0, |upto: u64, (at, ty)| if *at <= upto { upto.max(at + ty.bytes() as u64) } else { upto });
            let all = if covered == n { self.equal_pieces(&args, &pieces) } else { self.equal_bytes(&args, zero, n) };
            let b = self.all_equal(b);
            return self.equal(c, all, b).ok();
        }
        let differs = self.t.as_int(b) == Some(0);
        let mut equal: Vec<(T, Mask)> = vec![(zero, Mask::default())];
        for f in c.facts.clone() {
            if f.val && self.t.op(f.term) == Op::MemFn(true) {
                let of = self.t.args(f.term).to_vec();
                if of[..3] == args[..3] {
                    let (upto, m) = self.rewrite(c, of[3]);
                    equal.push((upto, m.or(f.deps)));
                }
            }
        }
        let mut runs: Vec<(T, u64, T, Mask)> = vec![];
        for (off, parts, size) in self.runs_read(c, b, mem, p) {
            let at = self.t.lin(Type::I64, off, parts);
            if size > MOST {
                continue;
            }
            let Some(m) = self.lies_within(c, at, size, n) else { continue };
            let here = self.equal_bytes(&args, at, size);
            if differs {
                let no = self.t.not(here);
                if let Some(k) = self.prove(c, no) {
                    return Some(m.or(k));
                }
            } else {
                runs.push((at, size, here, m));
            }
        }
        let mut k = 0;
        while k < equal.len() && k < 8 {
            let (upto, m) = equal[k];
            k += 1;
            for (at, size, here, l) in runs.clone() {
                let gap = self.t.ult(upto, at);
                let joined = self.t.not(gap);
                let Some(j) = self.has_room(c, at, upto, 0).or_else(|| self.prove(c, joined)) else { continue };
                let known = m.or(l).or(j);
                if self.apart_by(n, at) == Some(size) {
                    return self.equal(c, here, b).ok().map(|o| known.or(o));
                }
                let end = self.t.add(at, size);
                if equal.iter().all(|e| e.0 != end) {
                    if let Some(o) = self.prove(c, here) {
                        equal.push((end, known.or(o)));
                    }
                }
            }
        }
        let r = self.span(c, n);
        if r.most <= MOST {
            let mut total = r.above.or(r.below);
            for k in r.least..=r.most {
                let k = self.t.int(Type::I64, k);
                let is = self.t.eq(n, k);
                let i = c.facts.len();
                match self.assume(c, is, true) {
                    Err(m) => total = total.or(m.without(i)),
                    Ok(mut d) => {
                        let m = self.equal(&mut d, a, b).ok()?;
                        total = total.or(if m.has(i) { m.without(i).or(d.facts[i].deps.without(i)) } else { m });
                    }
                }
            }
            return Some(total);
        }
        None
    }

    pub fn same(&mut self, c: &Ctx, a: T, b: T) -> Result<Mask, Mismatch> {
        self.equal(&mut Ctx { strict: true, equals: FxHashMap::default(), ..c.clone() }, a, b)
    }
    pub fn equal(&mut self, c: &mut Ctx, a: T, b: T) -> Result<Mask, Mismatch> {
        if a == b {
            return Ok(Mask::default());
        }
        if let Some(m) = c.equals.get(&(a, b)) {
            return Ok(*m);
        }
        self.work += 1;
        let m = self.compare(c, a, b)?;
        c.equals.insert((a, b), m);
        Ok(m)
    }
    fn compare(&mut self, c: &mut Ctx, a: T, b: T) -> Result<Mask, Mismatch> {
        let ((a, m), (b, n)) = (self.rewrite(c, a), self.rewrite(c, b));
        let m = m.or(n);
        if a == b || !c.strict && self.t.uninitialized(a) {
            return Ok(m);
        }
        let fail = |s: &Self| Mismatch::from(format!("values differ: {} and {}", s.t.show(a, 9), s.t.show(b, 9)));
        if self.t.ty(a) != self.t.ty(b) || self.exhausted() {
            return Err(fail(self));
        }
        if self.t.as_const(a).is_some() && self.t.as_const(b).is_some() {
            return self.infeasible(c).ok_or_else(|| fail(self));
        }
        let ((x, k), (y, l)) = [a, b].map(|t| self.past_other_classes(c, t).unwrap_or((t, Mask::default()))).into();
        if (x, y) != (a, b) {
            return self.equal(c, x, y).map(|n| m.or(n).or(k).or(l));
        }
        if let Some(n) = self.compare_bytes(c, a, b) {
            return Ok(m.or(n));
        }
        let gamma = match self.some_gamma(a) {
            None => self.some_gamma(b),
            found => found,
        };
        if let Some(q) = gamma {
            if c.splits < 6 {
                return self.cases(c, q, &mut |s, c| s.equal(c, a, b)).map(|n| m.or(n));
            }
        }
        let inner = self.congruent(c, a, b);
        if let Some(Ok(n)) = inner {
            return Ok(m.or(n));
        }
        if inner.is_none() || c.depth == 0 {
            if let Some(n) = self.solver(c, &Goal::Same(a, b)) {
                return Ok(m.or(n));
            }
        }
        if c.depth == 0 {
            if let Some(n) = self.sweep(c, a, b) {
                return Ok(m.or(n));
            }
        }
        if inner.is_none() && c.splits > 0 {
            if let Some(n) = self.infeasible(c) {
                return Ok(m.or(n));
            }
        }
        inner.unwrap_or_else(|| Err(fail(self)))
    }
    fn sample(&self, t: T, round: u64) -> Val {
        let n = &self.t.nodes[t as usize];
        let mix = |x: u64| {
            let h = (x ^ round.wrapping_mul(0x9e37_79b9_7f4a_7c15)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            (h ^ h >> 29).wrapping_mul(0x94d0_49bb_1331_11eb) >> 13
        };
        let bits = n.ty.scalar_bits();
        if n.op == Op::Load && bits >= 8 {
            let (off, parts) = self.t.split(n.args[1]);
            let place = parts.iter().fold(n.args[0] as u64, |h, (t, k)| mix(h ^ (*t as u64) << 32 ^ k));
            return Val::build(n.ty, |_| ((0..bits as u64 / 8).fold(0, |v, i| v | (mix(place ^ off.wrapping_add(i)) & 0xff) << (8 * i)), 0));
        }
        let edges = [0, 1, 2, 7, 8, 63, 64, u64::MAX, 1 << (bits - 1), crate::sem::mask(bits) >> 1];
        Val::build(n.ty, |l| {
            let h = mix((t as u64) << 8 | l as u64);
            let v = if h & 3 == 0 { edges[(h >> 2) as usize % edges.len()] } else { mix(h) << 17 ^ h >> (h & 31) };
            (v & crate::sem::mask(bits), 0)
        })
    }
    fn sweep(&mut self, c: &mut Ctx, a: T, b: T) -> Option<Mask> {
        const ROUNDS: usize = 24;
        let mut seen = FxHashSet::default();
        let mut stack = vec![a, b];
        while let Some(t) = stack.pop() {
            if seen.insert(t) {
                if matches!(self.t.op(t), Op::Pure(_) | Op::Lin(_) | Op::Concat) {
                    stack.extend(self.t.args(t));
                }
                if seen.len() > 1500 {
                    return None;
                }
            }
        }
        let mut order: Vec<T> = seen.into_iter().collect();
        order.sort();
        let mut memos: Vec<FxHashMap<T, Option<Val>>> = vec![FxHashMap::default(); ROUNDS];
        let mut print = |s: &Self, t: T| -> Option<Vec<Words>> { memos.iter_mut().enumerate().map(|(r, memo)| s.t.value(t, &mut |l| s.sample(l, r as u64 + 1), memo).map(|v| v.w)).collect() };
        if print(self, a) != print(self, b) {
            return None;
        }
        let mut homes: FxHashMap<(Type, Vec<Words>), T> = FxHashMap::default();
        let mut map: FxHashMap<T, T> = FxHashMap::default();
        let mut m = Mask::default();
        let mut calls = 0;
        for t in order {
            self.work += 20;
            let args = self.t.args(t).to_vec();
            let new: Vec<T> = args.iter().map(|x| map.get(x).copied().unwrap_or(*x)).collect();
            let mut u = if new == args || !matches!(self.t.op(t), Op::Pure(_) | Op::Lin(_) | Op::Concat) { t } else { self.t.rebuild(t, &new) };
            if let Some(p) = print(self, u) {
                let ty = self.t.ty(u);
                if self.t.as_const(u).is_none() && p.iter().all(|w| *w == p[0]) {
                    let k = self.t.constant(ty, p[0]);
                    homes.entry((ty, p.clone())).or_insert(k);
                }
                let home = *homes.entry((ty, p)).or_insert(u);
                if home != u && calls < 24 {
                    calls += 1;
                    if let Some(n) = self.solver(c, &Goal::Same(u, home)) {
                        m = m.or(n);
                        u = home;
                    }
                }
            }
            map.insert(t, u);
        }
        (map[&a] == map[&b]).then_some(m)
    }

    fn congruent(&mut self, c: &mut Ctx, a: T, b: T) -> Option<Result<Mask, Mismatch>> {
        let (x, y) = (&self.t.nodes[a as usize], &self.t.nodes[b as usize]);
        if x.op != y.op || x.coefs != y.coefs || x.args.len() != y.args.len() || !matches!(x.op, Op::Load | Op::Pure(_) | Op::Lin(_)) || c.depth > 80 {
            return None;
        }
        if x.op == Op::Load && self.t.is_private(x.args[1]) {
            return None;
        }
        let ignored = if x.op == Op::Load && (self.t.maybe_private(x.args[1]) || self.t.maybe_private(y.args[1])) { Slots::None } else { Slots::Private };
        let (u, mut v) = (x.args.to_vec(), y.args.to_vec());
        if matches!(x.op, Op::Pure(Inst::Bin(o, ..)) if o.commutative()) && (u[0] == v[1] || u[1] == v[0] || self.t.op(u[0]) == self.t.op(v[1]) && self.t.op(u[0]) != self.t.op(v[0])) {
            v.swap(0, 1);
        }
        let pairs: Vec<(T, T)> = u.into_iter().zip(v).filter(|(x, y)| x != y).collect();
        c.depth += 1;
        let all = pairs.into_iter().try_fold(Mask::default(), |m, (x, y)| {
            let n = if self.t.ty(x) == MEM { self.same_memory(c, x, y, &Excluded { at_exit: false, ignored, differing: &[] }) } else { self.equal(c, x, y) };
            n.map(|n| m.or(n))
        });
        c.depth -= 1;
        Some(all)
    }

    fn pruned(&mut self, m: T, skip: &dyn Fn(&Terms, &Write) -> bool) -> T {
        let (list, base) = self.t.writes(m);
        let below = list.last().map_or(m, |w| self.t.arg(w.node, 0));
        let mut read: Vec<(T, Option<u64>)> = vec![];
        let mut kept: Vec<T> = vec![];
        for w in list {
            if skip(&self.t, &w) && read.iter().all(|r| self.t.apart_from(*r, (w.addr, w.size))) {
                continue;
            }
            if matches!(self.t.op(w.node), Op::Copy(_)) {
                read.push((self.t.arg(w.node, 2), w.size));
            }
            kept.push(w.node);
        }
        let mut r = base;
        if read.iter().any(|r| self.t.maybe_private(r.0)) {
            r = self.t.strip(below, &read);
        }
        for k in kept.into_iter().rev() {
            let mut args = self.t.args(k).to_vec();
            args[0] = r;
            r = self.t.intern(self.t.op(k), MEM, &args);
        }
        r
    }

    fn moved(&mut self, m: T, from: T, to: T) -> T {
        let (list, _) = self.t.writes(m);
        let Some(last) = list.last() else { return m };
        let mut r = self.t.arg(last.node, 0);
        for w in list.iter().rev() {
            let mut args = self.t.args(w.node).to_vec();
            args[0] = r;
            if args[1] == from {
                args[1] = to;
            }
            r = self.t.intern(self.t.op(w.node), MEM, &args);
        }
        r
    }

    fn same_private(&mut self, c: &mut Ctx, a: T, b: T, ignored: &FxHashSet<u32>) -> Result<Mask, Mismatch> {
        let ((mut writes, mut bases), (more, others)) = (self.t.private_writes(a), self.t.private_writes(b));
        writes.extend(more);
        bases.extend(others);
        let mut slots: Vec<u32> = self.t.objects.private.iter().copied().filter(|s| !ignored.contains(s)).collect();
        slots.sort();
        let mut total = Mask::default();
        for s in slots {
            let own: Vec<Write> = writes.iter().copied().filter(|w| self.t.slot_of(w.addr).is_none_or(|x| x == s)).collect();
            let blurred = bases.iter().any(|b| self.t.objects.loose.get(b).is_some_and(|l| l.contains(&s)));
            if own.is_empty() && !blurred {
                continue;
            }
            let at = self.t.intern(Op::Slot(s), Type::I64, &[]);
            self.t.pointers.insert(at);
            let size = self.t.objects.slots[&s].size as u64;
            if self.t.strip(a, &[(at, Some(size))]) == self.t.strip(b, &[(at, Some(size))]) {
                continue;
            }
            let mut places: Vec<(T, Type)> = vec![];
            let mut whole = blurred;
            for w in &own {
                match (self.t.op(w.node), w.size) {
                    (Op::Store, _) if self.t.slot_of(w.addr).is_some() => places.push((w.addr, self.t.ty(self.t.arg(w.node, 2)))),
                    (_, Some(n)) if n <= 256 && self.t.slot_of(w.addr).is_some() => {
                        for (off, ty) in super::graph::chunks(n) {
                            places.push((self.t.add(w.addr, off), ty));
                        }
                    }
                    _ => whole = true,
                }
            }
            if whole {
                if size > 256 {
                    return Err(Mismatch { why: format!("the contents of slot {s} may differ"), at: None, slot: Some(s) });
                }
                places = super::graph::chunks(size).into_iter().map(|(off, ty)| (self.t.add(at, off), ty)).collect();
            }
            places.sort();
            places.dedup();
            for (p, ty) in places {
                let (x, y) = (self.t.load(a, p, ty), self.t.load(b, p, ty));
                let n = self.equal(c, x, y).map_err(|e| Mismatch { why: format!("memory at {}: {}", self.t.show(p, 4), e.why), at: None, slot: Some(s) })?;
                total = total.or(n);
            }
        }
        Ok(total)
    }

    pub fn region(&self, mem: T) -> Option<Region> {
        let mut mem = mem;
        while self.t.op(mem) == Op::Store && self.t.is_private(self.t.arg(mem, 1)) {
            mem = self.t.arg(mem, 0);
        }
        let copies = match self.t.op(mem) {
            Op::Copy(_) => true,
            Op::Fill => false,
            _ => return None,
        };
        let a = self.t.args(mem);
        self.t.as_int(a[3]).is_none().then_some(Region { below: a[0], to: a[1], from: a[2], len: a[3], copies })
    }
    pub fn lies_within(&mut self, c: &mut Ctx, off: T, size: u64, len: T) -> Option<Mask> {
        if let Some(m) = self.has_room(c, off, len, size) {
            return Some(m);
        }
        let n = self.t.int(Type::I64, size);
        let last = self.t.lin(Type::I64, 0, [(len, 1), (n, u64::MAX)]);
        let (short, beyond) = (self.t.ult(len, n), self.t.ult(last, off));
        let (fits, inside) = (self.t.not(short), self.t.not(beyond));
        let both = self.t.and(fits, inside);
        self.prove(c, both)
    }
    pub fn filled(&mut self, c: &mut Ctx, r: &Region, mem: T, (low, high): (T, T), passes: Option<bool>) -> Result<Mask, Mismatch> {
        let mut total = Mask::default();
        let mut stores: Vec<(T, T, u64)> = vec![];
        let mut done = None;
        let mut m = mem;
        while m != r.below {
            let a = self.t.args(m).to_vec();
            match self.t.op(m) {
                Op::Store if passes.is_some_and(|at_exit| self.t.slot_of(a[1]).is_some_and(|s| at_exit || self.t.objects.private.contains(&s))) => {}
                Op::Store => stores.push((a[1], a[2], self.t.ty(a[2]).bytes() as u64)),
                Op::Partway(_) if a[..4] == [r.below, r.to, r.from, r.len] => {
                    done = Some((a[4], a[5]));
                    break;
                }
                _ => return Err("bulk memory writes differ".to_string().into()),
            }
            m = a[0];
        }
        let mut spans: Vec<(T, T)> = done.into_iter().collect();
        let mut sound: Vec<(T, u64)> = vec![];
        for (p, _, size) in stores.iter().rev() {
            let off = self.t.lin(Type::I64, 0, [(*p, 1), (r.to, u64::MAX)]);
            let Some(k) = self.lies_within(c, off, *size, r.len) else {
                return Err(format!("nobody says that a write to {} stays within what is written", self.t.show(*p, 5)).into());
            };
            total = total.or(k);
            sound.push((*p, *size));
        }
        for (p, v, size) in stores.iter().rev() {
            let off = self.t.lin(Type::I64, 0, [(*p, 1), (r.to, u64::MAX)]);
            let ty = self.t.ty(*v);
            let source = self.t.lin(Type::I64, 0, [(r.from, 1), (off, 1)]);
            let want = if r.copies {
                self.t.load(r.below, source, ty)
            } else {
                self.t.repeated(r.from, ty)
            };
            let have = if r.copies { self.read_before(c, r, &sound, (source, *size), *v, &mut total, &mut FxHashMap::default()) } else { *v };
            let k = self.equal(c, have, want).map_err(|e| Mismatch { why: format!("what is written to {}: {}", self.t.show(*p, 4), e.why), at: None, slot: None })?;
            total = total.or(k);
            spans.push((off, self.t.add(off, *size)));
        }
        let mut reached = vec![low];
        loop {
            let last = *reached.last().unwrap();
            let (short, inside) = (self.t.ult(last, high), self.t.ult(last, r.len));
            let more = self.t.and(short, inside);
            let done = self.t.not(more);
            let known = self.has_room(c, high, last, 0).or_else(|| self.has_room(c, r.len, last, 0));
            if let Some(k) = known.or_else(|| self.prove(c, done)) {
                return Ok(total.or(k));
            }
            let next = (0..spans.len()).find_map(|k| {
                reached.iter().rev().find_map(|p| {
                    let gap = self.t.ult(*p, spans[k].0);
                    let joined = self.t.not(gap);
                    self.has_room(c, spans[k].0, *p, 0).or_else(|| self.prove(c, joined)).map(|m| (k, m))
                })
            });
            let Some((k, m)) = next else { return Err("nobody says that every byte is written".to_string().into()) };
            total = total.or(m);
            reached.push(spans.swap_remove(k).1);
        }
    }
    fn read_before(&mut self, c: &mut Ctx, r: &Region, sound: &[(T, u64)], given: (T, u64), t: T, used: &mut Mask, memo: &mut FxHashMap<T, T>) -> T {
        if let Some(u) = memo.get(&t) {
            return *u;
        }
        let args = self.t.args(t).to_vec();
        let mut u = t;
        if self.t.op(t) == Op::Load {
            let size = self.t.ty(t).bytes() as u64;
            let mut m = args[0];
            while m != r.below {
                let a = self.t.args(m);
                m = match self.t.op(m) {
                    Op::Store if sound.contains(&(a[1], self.t.ty(a[2]).bytes() as u64)) => a[0],
                    Op::Partway(_) if a[..4] == [r.below, r.to, r.from, r.len] => a[0],
                    _ => break,
                };
            }
            if m == r.below && m != args[0] && self.apart(c, r, used) {
                let off = self.t.lin(Type::I64, 0, [(args[1], 1), (r.from, u64::MAX)]);
                let into = self.t.lin(Type::I64, 0, [(args[1], 1), (given.0, u64::MAX)]);
                let is_given = self.t.as_int(into).is_some_and(|at| at.checked_add(size).is_some_and(|end| end <= given.1));
                if let Some(k) = if is_given { Some(Mask::default()) } else { self.lies_within(c, off, size, r.len) } {
                    *used = used.or(k);
                    u = self.t.load(m, args[1], self.t.ty(t));
                }
            }
        } else if matches!(self.t.op(t), Op::Pure(_) | Op::Concat | Op::Lin(_)) {
            let new: Vec<T> = args.iter().map(|a| self.read_before(c, r, sound, given, *a, used, memo)).collect();
            if new != args {
                u = self.t.rebuild(t, &new);
            }
        }
        memo.insert(t, u);
        u
    }
    fn apart(&mut self, c: &mut Ctx, r: &Region, used: &mut Mask) -> bool {
        if self.t.separate(r.to, r.from) {
            return true;
        }
        let known = c.facts.iter().find(|f| f.val && self.t.op(f.term) == Op::Pure(Inst::Nop) && self.t.args(f.term) == [r.to, r.from, r.len]);
        if let Some(f) = known {
            *used = used.or(f.deps);
        }
        known.is_some()
    }
    fn same_stores(&mut self, c: &mut Ctx, a: T, b: T, skip: &dyn Fn(&Terms, &Write) -> bool) -> Option<Mask> {
        let ((mut x, _), (mut y, _)) = (self.t.writes(a), self.t.writes(b));
        x.retain(|w| !skip(&self.t, w));
        y.retain(|w| !skip(&self.t, w));
        if x.len() != y.len() || x.len() < 2 || x.iter().zip(&y).any(|(v, w)| v.addr != w.addr || v.size != w.size || self.t.op(v.node) != Op::Store || self.t.op(w.node) != Op::Store) {
            return None;
        }
        let mut total = Mask::default();
        for (v, w) in x.iter().zip(&y) {
            let (v, mut w) = (self.t.arg(v.node, 2), self.t.arg(w.node, 2));
            let (to, from) = (self.t.ty(v), self.t.ty(w));
            if to != from && [to, from].iter().all(|t| t.scalar() != Type::B1) {
                w = self.t.cast(CastOp::Bitcast, to, w);
            }
            total = total.or(self.equal(c, v, w).ok()?);
        }
        Some(total)
    }
    pub fn same_memory(&mut self, c: &mut Ctx, a: T, b: T, ex: &Excluded) -> Result<Mask, Mismatch> {
        if a == b {
            return Ok(Mask::default());
        }
        let ((a, m), (b, n)) = (self.rewrite(c, a), self.rewrite(c, b));
        let m = m.or(n);
        if a == b {
            return Ok(m);
        }
        let m = match ex.ignored {
            Slots::Private => m,
            Slots::None => m.or(self.same_private(c, a, b, &FxHashSet::default())?),
            Slots::Except(list) => m.or(self.same_private(c, a, b, list)?),
        };
        let ((wa, ba), (wb, bb)) = (self.t.writes(a), self.t.writes(b));
        let (ba, bb) = (self.t.common(ba), self.t.common(bb));
        for g in [ba, bb] {
            if let Some((q, ..)) = self.t.as_gamma(g) {
                if c.splits >= 10 || self.exhausted() {
                    return Err("too many ways through memory".to_string().into());
                }
                let rest = Excluded { ignored: Slots::Private, ..*ex };
                return self.cases(c, q, &mut |s, c| s.same_memory(c, a, b, &rest)).map(|n| m.or(n));
            }
        }
        if ba != bb {
            return Err(format!("memory has a different origin: {} and {}", self.t.show(ba, 2), self.t.show(bb, 2)).into());
        }
        let skip = |t: &Terms, w: &Write| {
            let slot = t.slot_of(w.addr);
            slot.is_some_and(|s| ex.at_exit || t.objects.private.contains(&s))
                || ex.differing.iter().any(|(p, ty)| *p == w.addr && w.size == Some(ty.bytes() as u64))
        };
        if self.pruned(a, &skip) == self.pruned(b, &skip) {
            return Ok(m);
        }
        if let Some(whole) = self.region(a) {
            let zero = self.t.int(Type::I64, 0);
            return self.filled(c, &whole, b, (zero, whole.len), Some(ex.at_exit)).map(|n| m.or(n));
        }
        let mut places: Vec<(T, Type)> = vec![];
        for w in wa.iter().chain(&wb) {
            if skip(&self.t, w) {
                continue;
            }
            match (self.t.op(w.node), w.size) {
                (Op::Store, _) => places.push((w.addr, self.t.ty(self.t.arg(w.node, 2)))),
                (_, Some(n)) if n <= 256 => {
                    for (off, ty) in super::graph::chunks(n) {
                        places.push((self.t.add(w.addr, off), ty));
                    }
                }
                _ => return Err("bulk memory writes differ".to_string().into()),
            }
        }
        places.sort();
        places.dedup();
        let mut m = m;
        let mut b = b;
        let missing: Vec<T> = wb.iter().map(|w| w.addr).filter(|p| wa.iter().all(|w| w.addr != *p)).collect();
        for p in missing {
            let near: Vec<T> = wa.iter().map(|w| w.addr).filter(|q| self.t.root(*q) == self.t.root(p) && wb.iter().all(|w| w.addr != *q)).collect();
            for q in near {
                if let Ok(n) = self.same(c, q, p) {
                    m = m.or(n);
                    b = self.moved(b, p, q);
                    places.retain(|x| x.0 != p);
                    break;
                }
            }
        }
        if let Some(n) = self.same_stores(c, a, b, &skip) {
            return Ok(m.or(n));
        }
        for (p, ty) in places {
            if self.exhausted() {
                return Err("the search budget ran out".to_string().into());
            }
            let (x, y) = (self.t.load(a, p, ty), self.t.load(b, p, ty));
            let n = self.equal(c, x, y).map_err(|e| Mismatch { why: format!("memory at {}: {}", self.t.show(p, 4), e.why), at: Some((p, ty)), slot: None })?;
            m = m.or(n);
        }
        Ok(m)
    }
}
