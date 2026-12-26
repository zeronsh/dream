pub type Lit = u32;
pub fn neg(l: Lit) -> Lit {
    l ^ 1
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Unsat,
    Sat,
    Unknown,
}

const NONE: u32 = u32::MAX;
const UNSET: u8 = 2;

#[derive(Default)]
pub struct Solver {
    lits: Vec<Lit>,
    clauses: Vec<(u32, u32)>,
    room: Vec<Lit>,
    watches: Vec<Vec<u32>>,
    value: Vec<u8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    activity: Vec<f64>,
    phase: Vec<u8>,
    trail: Vec<Lit>,
    marks: Vec<usize>,
    head: usize,
    bump: f64,
    broken: bool,
    heap: Vec<u32>,
    place: Vec<u32>,
    seen: Vec<bool>,
    pub spent: u64,
}

impl Solver {
    pub fn new() -> Solver {
        Solver { bump: 1.0, ..Solver::default() }
    }
    pub fn again(mut self) -> Solver {
        let watched = self.value.len() * 2;
        self.watches[..watched].iter_mut().for_each(Vec::clear);
        self.lits.clear();
        self.clauses.clear();
        self.value.clear();
        self.level.clear();
        self.reason.clear();
        self.activity.clear();
        self.phase.clear();
        self.trail.clear();
        self.marks.clear();
        self.heap.clear();
        self.place.clear();
        (self.head, self.bump, self.broken, self.spent) = (0, 1.0, false, 0);
        self
    }
    pub fn var(&mut self) -> Lit {
        let v = self.value.len() as u32;
        self.value.push(UNSET);
        self.level.push(0);
        self.reason.push(NONE);
        self.activity.push(0.0);
        self.phase.push(0);
        if self.watches.len() == v as usize * 2 {
            self.watches.extend([vec![], vec![]]);
            self.seen.push(false);
        }
        self.place.push(NONE);
        self.offer(v);
        v * 2
    }
    pub fn size(&self) -> usize {
        self.clauses.len()
    }
    fn val(&self, l: Lit) -> u8 {
        match self.value[l as usize / 2] {
            UNSET => UNSET,
            v => v ^ (l & 1) as u8,
        }
    }
    pub fn add(&mut self, lits: &[Lit]) {
        let mut c = std::mem::take(&mut self.room);
        c.clear();
        c.extend_from_slice(lits);
        c.sort_unstable();
        c.dedup();
        if !c.windows(2).any(|w| w[0] == neg(w[1])) && c.iter().all(|l| self.val(*l) != 1) {
            c.retain(|l| self.val(*l) != 0);
            match c.len() {
                0 => self.broken = true,
                1 => {
                    self.assign(c[0], NONE);
                    self.broken |= self.propagate().is_some();
                }
                _ => {
                    self.attach(&c);
                }
            }
        }
        self.room = c;
    }
    #[inline]
    pub fn add_of_apart<const N: usize>(&mut self, mut c: [Lit; N]) {
        if c.iter().any(|l| self.value[*l as usize / 2] != UNSET) {
            return self.add(&c);
        }
        for i in 1..N {
            for j in (0..i).rev() {
                if c[j] > c[j + 1] {
                    c.swap(j, j + 1);
                }
            }
        }
        self.attach(&c);
    }
    #[inline]
    fn attach(&mut self, c: &[Lit]) -> u32 {
        let k = self.clauses.len() as u32;
        self.watches[neg(c[0]) as usize].push(k);
        self.watches[neg(c[1]) as usize].push(k);
        self.clauses.push((self.lits.len() as u32, c.len() as u32));
        self.lits.extend_from_slice(c);
        k
    }
    fn clause(&self, k: u32) -> std::ops::Range<usize> {
        let (at, n) = self.clauses[k as usize];
        at as usize..(at + n) as usize
    }
    fn assign(&mut self, l: Lit, why: u32) {
        let v = l as usize / 2;
        self.value[v] = 1 ^ (l & 1) as u8;
        self.level[v] = self.marks.len() as u32;
        self.reason[v] = why;
        self.phase[v] = self.value[v];
        self.trail.push(l);
    }
    fn propagate(&mut self) -> Option<u32> {
        while self.head < self.trail.len() {
            let l = self.trail[self.head];
            self.head += 1;
            let mut list = std::mem::take(&mut self.watches[l as usize]);
            self.spent += 1 + list.len() as u64;
            let mut kept = 0;
            let mut conflict = None;
            for n in 0..list.len() {
                let k = list[n];
                let r = self.clause(k);
                if self.lits[r.start] == neg(l) {
                    self.lits.swap(r.start, r.start + 1);
                }
                let first = self.lits[r.start];
                if self.val(first) == 1 {
                    list[kept] = k;
                    kept += 1;
                    continue;
                }
                let free = (r.start + 2..r.end).find(|&j| self.val(self.lits[j]) != 0);
                self.spent += (free.unwrap_or(r.end) - r.start) as u64 / 8;
                if let Some(j) = free {
                    self.lits.swap(r.start + 1, j);
                    let w = self.lits[r.start + 1];
                    self.watches[neg(w) as usize].push(k);
                    continue;
                }
                list[kept] = k;
                kept += 1;
                if self.val(first) == 0 {
                    list.copy_within(n + 1.., kept);
                    kept += list.len() - n - 1;
                    conflict = Some(k);
                    break;
                }
                self.assign(first, k);
            }
            list.truncate(kept);
            self.watches[l as usize] = list;
            if conflict.is_some() {
                self.head = self.trail.len();
                return conflict;
            }
        }
        None
    }
    fn touch(&mut self, v: u32) {
        let a = &mut self.activity[v as usize];
        *a += self.bump;
        if *a > 1e100 {
            self.activity.iter_mut().for_each(|x| *x *= 1e-100);
            self.bump *= 1e-100;
        }
        if self.place[v as usize] != NONE {
            self.rise(self.place[v as usize] as usize);
        }
    }
    fn offer(&mut self, v: u32) {
        if self.place[v as usize] == NONE {
            self.place[v as usize] = self.heap.len() as u32;
            self.heap.push(v);
            self.rise(self.heap.len() - 1);
        }
    }
    fn hotter(&self, i: usize, j: usize) -> bool {
        self.activity[self.heap[i] as usize] > self.activity[self.heap[j] as usize]
    }
    fn exchange(&mut self, i: usize, j: usize) {
        self.heap.swap(i, j);
        self.place[self.heap[i] as usize] = i as u32;
        self.place[self.heap[j] as usize] = j as u32;
    }
    fn rise(&mut self, mut i: usize) {
        while i > 0 && self.hotter(i, (i - 1) / 2) {
            self.exchange(i, (i - 1) / 2);
            i = (i - 1) / 2;
        }
    }
    fn hottest(&mut self) -> Option<u32> {
        let last = self.heap.len().checked_sub(1)?;
        self.exchange(0, last);
        let v = self.heap.pop().unwrap();
        self.place[v as usize] = NONE;
        let mut i = 0;
        loop {
            let mut best = i;
            for k in [2 * i + 1, 2 * i + 2] {
                if k < last && self.hotter(k, best) {
                    best = k;
                }
            }
            if best == i {
                return Some(v);
            }
            self.exchange(i, best);
            i = best;
        }
    }
    fn analyze(&mut self, conflict: u32) -> (Vec<Lit>, u32) {
        let mut seen = std::mem::take(&mut self.seen);
        self.spent += self.value.len() as u64 / 64;
        let mut out = vec![0];
        let mut open = 0;
        let mut at = self.trail.len();
        let mut clause = conflict;
        let here = self.marks.len() as u32;
        let mut pivot = NONE;
        loop {
            let r = self.clause(clause);
            self.spent += 1 + r.len() as u64;
            for k in r {
                let l = self.lits[k];
                let v = l / 2;
                if l == pivot || seen[v as usize] || self.level[v as usize] == 0 {
                    continue;
                }
                seen[v as usize] = true;
                self.touch(v);
                if self.level[v as usize] == here { open += 1 } else { out.push(l) }
            }
            loop {
                at -= 1;
                if seen[self.trail[at] as usize / 2] {
                    break;
                }
            }
            pivot = self.trail[at];
            open -= 1;
            if open == 0 {
                break;
            }
            clause = self.reason[pivot as usize / 2];
        }
        out[0] = neg(pivot);
        out[1..].iter().chain(&self.trail[at..]).for_each(|l| seen[*l as usize / 2] = false);
        self.seen = seen;
        let mut back = 0;
        for k in 1..out.len() {
            let l = self.level[out[k] as usize / 2];
            if l > back {
                back = l;
                out.swap(1, k);
            }
        }
        (out, back)
    }
    fn undo(&mut self, level: u32) {
        let n = self.marks[level as usize];
        for k in n..self.trail.len() {
            let v = self.trail[k] / 2;
            self.value[v as usize] = UNSET;
            self.offer(v);
        }
        self.trail.truncate(n);
        self.marks.truncate(level as usize);
        self.head = n;
    }
    fn decide(&mut self) -> Option<Lit> {
        while let Some(v) = self.hottest() {
            if self.value[v as usize] == UNSET {
                return Some(v * 2 + (1 ^ self.phase[v as usize] as u32));
            }
        }
        None
    }
    pub fn solve(&mut self, budget: u64) -> Answer {
        if self.broken {
            return Answer::Unsat;
        }
        let mut conflicts = 0;
        let mut restart = 64;
        let limit = self.spent + budget;
        loop {
            if self.spent > limit {
                return Answer::Unknown;
            }
            if let Some(c) = self.propagate() {
                if self.marks.is_empty() {
                    return Answer::Unsat;
                }
                conflicts += 1;
                let (learned, back) = self.analyze(c);
                self.undo(back);
                self.bump *= 1.05;
                let first = learned[0];
                let why = if learned.len() > 1 { self.attach(&learned) } else { NONE };
                self.assign(first, why);
            } else if conflicts >= restart && !self.marks.is_empty() {
                restart = conflicts + 64 + restart / 8;
                self.undo(0);
            } else {
                let Some(l) = self.decide() else { return Answer::Sat };
                self.marks.push(self.trail.len());
                self.assign(l, NONE);
            }
        }
    }
    #[cfg(test)]
    pub fn model(&self, l: Lit) -> bool {
        self.val(l) == 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::Rng;

    #[test]
    fn agrees_with_enumeration() {
        let mut r = Rng::new(7);
        for _ in 0..3000 {
            let n = r.range(1, 9);
            let clauses: Vec<Vec<Lit>> = (0..r.range(1, 40)).map(|_| (0..r.range(1, 3)).map(|_| r.below(2 * n) as Lit).collect()).collect();
            let holds = |bits: u32| clauses.iter().all(|c| c.iter().any(|l| (bits >> (l / 2) & 1) ^ (l & 1) == 1));
            let expect = (0..1 << n).any(holds);
            let mut s = Solver::new();
            (0..n).for_each(|_| {
                s.var();
            });
            clauses.iter().for_each(|c| s.add(c));
            let got = s.solve(100_000);
            assert_eq!(got, if expect { Answer::Sat } else { Answer::Unsat });
            if expect {
                assert!(holds((0..n as u32).fold(0, |b, v| b | (s.model(v * 2) as u32) << v)));
            }
        }
    }

    #[test]
    fn pigeons() {
        let mut s = Solver::new();
        let v: Vec<Vec<Lit>> = (0..6).map(|_| (0..5).map(|_| s.var()).collect()).collect();
        v.iter().for_each(|p| s.add(p));
        for h in 0..5 {
            for a in 0..6 {
                for b in 0..a {
                    s.add(&[neg(v[a][h]), neg(v[b][h])]);
                }
            }
        }
        assert_eq!(s.solve(100_000), Answer::Unsat);
    }
}
