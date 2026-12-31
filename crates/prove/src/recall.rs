use crate::course::Course;
use crate::ops::{Key, OWN_KEYS, Ops};
use crate::smt::Limits;
use crate::term::{Op, T};
use dream_base::{FxHashMap, FxHashSet, Symbol};

pub const WAYS: [Limits; 12] = [Limits::BARE, Limits::SOON, Limits::OPEN, Limits::LIKE, Limits::DEEP, Limits::NEAR, Limits::FULL, Limits::LITTLE, Limits::SHORT, Limits::PART, Limits::STEPS, Limits::WHOLE];
pub const SPLIT: u8 = 15;
pub const PROVER: u64 = include!(concat!(env!("OUT_DIR"), "/prover.rs"));
const MORE_TO_BE_ADDED: u64 = 4;
const MOST_FACTS: usize = 63;
const MOST_STEPS: usize = 255;
const EACH_BYTE: u64 = 1 << 8;

pub fn way(l: Limits) -> Option<u8> {
    WAYS.iter().position(|w| Limits { work: 0, ..*w } == Limits { work: 0, ..l }).map(|i| i as u8)
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Won {
    pub goal: u32,
    pub plan: Vec<u8>,
    pub facts: Vec<u16>,
}
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Trail {
    pub won: Vec<(u8, Won)>,
    pub lost: Vec<(u8, u32)>,
    pub courses: Vec<(u8, u32, Vec<u8>)>,
}
const A_COURSE: u8 = 128;

pub(crate) fn word(out: &mut Vec<u8>, mut v: usize) {
    while v > 127 {
        out.push(v as u8 | 128);
        v >>= 7;
    }
    out.push(v as u8);
}
pub(crate) struct Reader<'a>(pub &'a [u8]);
impl Reader<'_> {
    pub fn byte(&mut self) -> Option<u8> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }
    pub fn word(&mut self) -> Option<usize> {
        let mut v = 0;
        for shift in [0, 7, 14, 21] {
            let b = self.byte()?;
            v |= (b as usize & 127) << shift;
            if b < 128 {
                return Some(v);
            }
        }
        None
    }
    fn many<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (first, rest) = self.0.split_first_chunk()?;
        self.0 = rest;
        Some(*first)
    }
}

impl Trail {
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn len(&self) -> usize {
        self.won.len() + self.lost.len() + self.courses.len()
    }
    pub fn encode(&self) -> Vec<u8> {
        let mut out = vec![];
        word(&mut out, self.won.len());
        for (marks, w) in &self.won {
            out.push(marks << 6 | w.facts.len() as u8);
            out.extend(w.goal.to_le_bytes());
            if let [one] = w.plan[..] {
                out.push(one);
            } else {
                out.extend([SPLIT, w.plan.len() as u8]);
                out.extend(w.plan.chunks(2).map(|c| c[0] | c.get(1).copied().unwrap_or(0) << 4));
            }
            w.facts.iter().for_each(|f| out.extend(f.to_le_bytes()));
        }
        for (marks, l) in &self.lost {
            out.push(*marks);
            out.extend(l.to_le_bytes());
        }
        for (marks, guard, course) in &self.courses {
            out.push(marks | A_COURSE);
            out.extend(guard.to_le_bytes());
            word(&mut out, course.len());
            out.extend(course);
        }
        out
    }
    pub fn decode(data: &[u8]) -> Option<Trail> {
        let mut r = Reader(data);
        let mut out = Trail::default();
        for _ in 0..r.word()? {
            let first = r.byte()?;
            let goal = u32::from_le_bytes(r.many()?);
            let plan = match r.byte()? {
                SPLIT => {
                    let n = r.byte()? as usize;
                    let mut plan = vec![];
                    for _ in 0..n.div_ceil(2) {
                        let two = r.byte()?;
                        plan.extend([two & 15, two >> 4]);
                    }
                    plan.truncate(n);
                    plan
                }
                one => vec![one],
            };
            let facts = (0..first & 63).map(|_| r.many().map(u16::from_le_bytes)).collect::<Option<_>>()?;
            out.won.push((first >> 6, Won { goal, plan, facts }));
        }
        while !r.0.is_empty() {
            let (marks, hash) = (r.byte()?, u32::from_le_bytes(r.many()?));
            if marks & A_COURSE == 0 {
                out.lost.push((marks, hash));
                continue;
            }
            let n = r.word()?;
            let (course, rest) = r.0.split_at_checked(n)?;
            out.courses.push((marks & !A_COURSE, hash, course.to_vec()));
            r.0 = rest;
        }
        Some(out)
    }
    pub fn not_in(&self, old: &Trail) -> usize {
        let won = |w: &&(u8, Won)| !old.won.iter().any(|o| o.1.goal == w.1.goal && o.1.facts == w.1.facts);
        let lost = |l: &&(u8, u32)| old.lost.binary_search_by_key(&l.1, |o| o.1).is_err();
        self.won.iter().filter(won).count() + self.lost.iter().filter(lost).count()
    }
    pub fn has_course_for(&self, mark: u8) -> bool {
        self.courses.iter().any(|c| c.0 & mark != 0)
    }
    pub fn only_guard(&self, mark: u8) -> Option<u32> {
        let mut own = self.courses.iter().filter(|c| c.0 & mark != 0);
        own.next().filter(|_| own.next().is_none()).map(|c| c.1)
    }
    pub fn guard_with(&mut self, guard: Option<u32>) {
        match guard {
            Some(guard) => self.courses.iter_mut().for_each(|c| c.1 = guard),
            None => self.courses.clear(),
        }
    }
    pub fn has_another_course(&self, old: &Trail) -> bool {
        self.courses.iter().any(|c| !old.courses.contains(c))
    }
    pub fn without(&self, mark: u8) -> Trail {
        let won = self.won.iter().map(|w| (w.0 & !mark, w.1.clone())).filter(|w| w.0 != 0);
        let lost = self.lost.iter().map(|l| (l.0 & !mark, l.1)).filter(|l| l.0 != 0);
        let courses = self.courses.iter().filter(|c| c.0 & !mark != 0).cloned();
        Trail { won: won.collect(), lost: lost.collect(), courses: courses.collect() }
    }
    fn arrange(&mut self) {
        self.won.sort_by(|a, b| (a.1.goal, &a.1.plan, &a.1.facts).cmp(&(b.1.goal, &b.1.plan, &b.1.facts)));
        self.won.dedup_by(|b, a| a.1 == b.1 && {
            a.0 |= b.0;
            true
        });
        self.courses.sort_unstable();
        self.lost.sort_unstable_by_key(|l| l.1);
        self.lost.dedup_by(|b, a| a.1 == b.1 && {
            a.0 |= b.0;
            true
        });
    }
    pub fn and(mut self, other: Trail) -> Trail {
        self.won.extend(other.won);
        self.lost.extend(other.lost);
        self.courses.extend(other.courses);
        self.arrange();
        self
    }
}

#[inline]
fn mix(a: u64, b: u64) -> u64 {
    let x = (a ^ b.rotate_left(29)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    x ^ x >> 32
}

#[derive(Default)]
struct Hashes {
    of: Vec<u64>,
    syms: Vec<u32>,
    seen: FxHashMap<Symbol, u32>,
}
impl Hashes {
    fn clear(&mut self) {
        self.of.clear();
        self.syms.clear();
        self.seen.clear();
    }
    fn get(&mut self, o: &Ops, t: T) -> u64 {
        while self.of.len() <= t.0 as usize {
            let next = T(self.of.len() as u32);
            let h = self.next(o, next);
            self.of.push(h);
        }
        self.of[t.0 as usize]
    }
    fn next(&mut self, o: &Ops, t: T) -> u64 {
        let ar = &o.ar;
        let op = ar.op(t);
        let first = mix(op as u64 + 1, ar.args(t).len() as u64);
        let of = |x: &T| self.of[x.0 as usize];
        let together = |all: u64, x: &T| all.wrapping_add(mix(of(x), 3));
        let in_order = |all: u64, x: &T| mix(all, of(x));
        let payload = match op {
            Op::Sym => {
                while self.syms.len() <= ar.payload(t) as usize {
                    let nth = self.seen.entry(ar.hints[self.syms.len()]).or_default();
                    self.syms.push(*nth);
                    *nth += 1;
                }
                let i = ar.payload(t) as usize;
                mix(ar.hints[i].stable_hash(), self.syms[i] as u64)
            }
            Op::Lin => {
                let k = ar.lin_const(t);
                let sum = ar.args(t).iter().zip(ar.lin_coefs(t)).fold(0u64, |all, (x, c)| all.wrapping_add(mix(of(x), *c as u64 ^ (*c >> 64) as u64)));
                return mix(mix(first, k as u64 ^ (k >> 64) as u64), sum);
            }
            Op::Str => Symbol(ar.payload(t) as u32).stable_hash(),
            Op::App => match (ar.payload(t) as usize).checked_sub(OWN_KEYS).and_then(|i| o.keys.get(i).copied()) {
                Some(Key::Fn(d, _)) => o.sh.p.defs[d].name.stable_hash(),
                Some(Key::Ran(d, _)) => mix(o.sh.p.defs[d].name.stable_hash(), 7),
                Some(Key::Prim(name, _)) => name.bytes().fold(11, |h, b| mix(h, b as u64)),
                Some(Key::Behind(_)) => 13,
                None => ar.payload(t),
            },
            Op::Rank => 0,
            _ => ar.payload(t),
        };
        let first = mix(first, payload);
        match op {
            Op::Diff | Op::Mul | Op::And | Op::Or | Op::Eq | Op::Iff | Op::BitAnd | Op::BitOr | Op::BitXor => mix(first, ar.args(t).iter().fold(0, together)),
            _ => ar.args(t).iter().fold(first, in_order),
        }
    }
}

#[derive(Default)]
pub struct Recall {
    pub is_on: bool,
    pub keeps_all: bool,
    pub mark: u8,
    pub worth: u64,
    known: Trail,
    used: Vec<bool>,
    skipped: Vec<bool>,
    found: Trail,
    effort: u64,
    fresh: FxHashMap<u32, Vec<usize>>,
    failed: FxHashSet<u32>,
    gave_up: bool,
    was_followed: bool,
    leads_astray: bool,
    is_careful: bool,
    hashes: Hashes,
    guard: Option<u32>,
    course: Option<Course>,
    is_first: bool,
    strayed: bool,
    uses: Vec<Use>,
    noted: Option<Vec<u8>>,
    wasted: u64,
    #[cfg(test)]
    pub was_led: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Use {
    Won(usize),
    Lost(u32),
}
#[derive(Clone, Copy, Default)]
pub struct Effort {
    pub searched: u64,
    pub wasted: u64,
}

#[derive(Clone, Copy)]
pub enum Among {
    TheRelevant,
    All,
}

pub struct Asked {
    goal: u32,
    context: u32,
}

impl Recall {
    fn is_own(&self, course: &(u8, u32, Vec<u8>)) -> bool {
        course.0 & self.mark != 0 && Some(course.1) == self.guard
    }
    pub fn begin(&mut self, known: Trail, guard: Option<u32>) {
        let own = known.courses.iter().find(|c| c.0 & self.mark != 0 && Some(c.1) == guard);
        self.leads_astray = own.is_some_and(|c| c.2.is_empty());
        self.course = own.and_then(|c| Course::decode(&c.2));
        (self.guard, self.is_first, self.strayed, self.wasted, self.noted) = (guard, true, false, 0, None);
        self.uses.clear();
        #[cfg(test)]
        (self.was_led = false);
        self.used = vec![false; known.won.len()];
        self.skipped = vec![false; known.lost.len()];
        self.known = known;
        self.found = Trail::default();
        self.effort = 0;
        self.fresh.clear();
        self.failed.clear();
        (self.gave_up, self.was_followed, self.is_careful) = (false, false, false);
        self.hashes.clear();
    }
    pub fn clear_terms(&mut self) {
        self.hashes.clear();
    }
    pub fn must_start_over(&self, failed: bool) -> bool {
        !self.is_careful && (self.strayed || failed && (self.gave_up || self.was_followed))
    }
    pub fn first_run(&mut self) -> Option<(bool, Course)> {
        let is_first = self.is_on && std::mem::take(&mut self.is_first);
        let known = self.course.take();
        self.was_followed |= is_first && known.is_some();
        #[cfg(test)]
        (self.was_led |= is_first && known.is_some());
        is_first.then(|| known.map_or_else(|| (false, Course::default()), |c| (true, c)))
    }
    #[cfg(test)]
    pub fn has_strayed(&self) -> bool {
        self.strayed
    }
    pub fn stray(&mut self) {
        self.strayed = true;
    }
    pub fn uses(&self) -> usize {
        self.uses.len()
    }
    pub fn forget_uses(&mut self, since: usize) -> Vec<Use> {
        self.uses.split_off(since)
    }
    pub fn used_too(&mut self, uses: Vec<Use>) {
        self.uses.extend(uses);
    }
    pub fn forget_course(&mut self) {
        self.noted = None;
    }
    pub fn note(&mut self, course: &Course, wasted: u64) {
        let data = course.encode();
        if wasted >= self.worth.max(data.len() as u64 * EACH_BYTE.min(self.worth)) {
            (self.noted, self.wasted) = (Some(data), wasted);
        }
    }
    pub fn keep_course(&mut self) {
        let own = self.known.courses.iter().find(|c| self.is_own(c));
        self.noted = own.map(|c| c.2.clone());
        self.wasted = self.noted.as_ref().map_or(0, |c| c.len() as u64 * EACH_BYTE * MORE_TO_BE_ADDED);
    }
    pub fn end(&mut self) -> (Trail, Effort) {
        let mut found = std::mem::take(&mut self.found);
        if let Some(course) = self.noted.take() {
            let mut needed: FxHashSet<Use> = self.uses.drain(..).collect();
            if self.keeps_all {
                let used = self.used.iter().enumerate().filter(|u| *u.1).map(|u| Use::Won(u.0));
                let fresh = (0..found.won.len()).map(|i| Use::Won(self.known.won.len() + i));
                let skipped = self.skipped.iter().zip(&self.known.lost).filter(|s| *s.0).map(|s| Use::Lost(s.1.1));
                let lost = found.lost.iter().map(|l| Use::Lost(l.1));
                needed.extend(used.chain(fresh).chain(skipped).chain(lost));
            }
            let old = self.known.won.len();
            let mut i = 0;
            found.won.retain(|_| {
                i += 1;
                needed.contains(&Use::Won(old + i - 1))
            });
            found.lost.retain(|l| needed.contains(&Use::Lost(l.1)));
            self.used.iter_mut().enumerate().for_each(|(i, u)| *u &= needed.contains(&Use::Won(i)));
            self.skipped.iter_mut().zip(&self.known.lost).for_each(|(u, l)| *u &= needed.contains(&Use::Lost(l.1)));
            found.courses.push((self.mark, self.guard.unwrap_or_default(), course));
        }
        if self.keeps_all && self.leads_astray {
            found.courses.push((self.mark, self.guard.unwrap_or_default(), vec![]));
        }
        let known = self.used.iter().chain(&self.skipped).filter(|u| **u).count() as u64;
        let effort = Effort { searched: self.effort + known * self.worth * MORE_TO_BE_ADDED, wasted: self.wasted };
        let used = self.known.won.iter().zip(&self.used).filter(|w| *w.1).map(|w| (self.mark, w.0.1.clone()));
        found.won.extend(used);
        let skipped = self.known.lost.iter().zip(&self.skipped).filter(|l| *l.1).map(|l| (self.mark, l.0.1));
        found.lost.extend(skipped);
        found.arrange();
        (found, effort)
    }
    pub fn be_careful(&mut self) {
        self.is_careful = true;
        self.leads_astray |= self.known.courses.iter().any(|c| self.is_own(c));
        self.is_first = true;
        self.course = None;
        self.uses.clear();
        (self.noted, self.wasted) = (None, 0);
    }

    pub fn asked(&mut self, o: &Ops, facts: &[T], not_goal: T, limits: Limits, among: Among) -> Asked {
        let goal = self.hashes.get(o, not_goal);
        let all = facts.iter().fold(0u64, |all, f| all.wrapping_add(mix(self.hashes.get(o, *f), 5)));
        let how = mix(limits.work, limits.conflicts as u64 | (limits.depth as u64) << 32 | (among as u64) << 40);
        Asked { goal: (goal >> 16) as u32, context: (mix(mix(mix(goal, all), how), PROVER) >> 16) as u32 }
    }
    pub fn candidates(&mut self, asked: &Asked) -> Vec<usize> {
        if self.is_careful {
            return vec![];
        }
        let first = self.known.won.partition_point(|w| w.1.goal < asked.goal);
        let n = self.known.won[first..].iter().take_while(|w| w.1.goal == asked.goal).count();
        let fresh = self.fresh.get(&asked.goal).into_iter().flatten().map(|i| self.known.won.len() + i);
        (first..first + n).chain(fresh).collect()
    }
    fn way(&self, i: usize) -> &Won {
        let old = self.known.won.len();
        if i < old { &self.known.won[i].1 } else { &self.found.won[i - old].1 }
    }
    fn needed(&mut self, o: &Ops, i: usize, facts: &[T]) -> Option<Vec<T>> {
        let (mut found, mut core) = (0u64, vec![]);
        for f in facts {
            let h = (self.hashes.get(o, *f) >> 8) as u16;
            if let Some(at) = self.way(i).facts.iter().position(|x| *x == h) {
                found |= 1 << at;
                core.push(*f);
            }
        }
        (found.count_ones() as usize == self.way(i).facts.len()).then_some(core)
    }
    pub fn follow(&mut self, o: &Ops, i: usize, facts: &[T], not_goal: T) -> Option<(Vec<T>, Vec<u8>)> {
        let mut core = self.needed(o, i, facts)?;
        core.push(not_goal);
        Some((core, self.way(i).plan.clone()))
    }
    pub fn holds(&mut self, o: &Ops, asked: &Asked, facts: &[T]) {
        self.was_followed = true;
        for i in self.candidates(asked) {
            let is_noted = self.used.get(i).is_some_and(|u| *u);
            if is_noted || self.needed(o, i, facts).is_some() {
                self.used.get_mut(i).into_iter().for_each(|u| *u = true);
                self.uses.push(Use::Won(i));
            }
        }
    }
    pub fn is_lost(&mut self, asked: &Asked) -> bool {
        if self.is_careful {
            return false;
        }
        let old = self.known.lost.binary_search_by_key(&asked.context, |l| l.1);
        old.iter().for_each(|i| self.skipped[*i] = true);
        let is_lost = old.is_ok() || self.failed.contains(&asked.context);
        self.gave_up |= is_lost;
        if is_lost {
            self.uses.push(Use::Lost(asked.context));
        }
        is_lost
    }
    pub fn is_worth_keeping(&mut self, effort: u64) -> bool {
        let is_worth_it = self.is_on && effort >= if self.known.is_empty() { self.worth } else { self.worth * MORE_TO_BE_ADDED };
        self.effort += if is_worth_it { effort } else { 0 };
        is_worth_it
    }
    pub fn won(&mut self, o: &Ops, asked: &Asked, by: Option<(Vec<T>, Vec<u8>)>) {
        if self.is_careful {
            self.known.lost.binary_search_by_key(&asked.context, |l| l.1).into_iter().for_each(|i| self.skipped[i] = false);
            self.found.lost.retain(|l| l.1 != asked.context);
        }
        let Some((facts, plan)) = by else { return };
        let mut facts: Vec<u16> = facts.iter().map(|f| (self.hashes.get(o, *f) >> 8) as u16).collect();
        facts.sort_unstable();
        facts.dedup();
        if facts.len() <= MOST_FACTS && plan.len() <= MOST_STEPS {
            self.fresh.entry(asked.goal).or_default().push(self.found.won.len());
            self.uses.push(Use::Won(self.known.won.len() + self.found.won.len()));
            self.found.won.push((self.mark, Won { goal: asked.goal, plan, facts }));
        }
    }
    pub fn lost(&mut self, asked: &Asked) {
        self.failed.insert(asked.context);
        self.uses.push(Use::Lost(asked.context));
        self.found.lost.push((self.mark, asked.context));
    }
}
