use super::*;

const LONGEST_COUNT: u32 = 64;

#[derive(Clone, Copy)]
pub struct Parted {
    base: T,
    from: T,
    count: T,
    of: Ty,
    key: T,
    whole: T,
    known: T,
}

#[derive(Clone, Copy)]
pub struct Through {
    pub gains: bool,
    pub gives: bool,
}

#[derive(Default)]
pub struct Counted {
    pub any: bool,
    pub taking: bool,
    pub unbounded: bool,
    pub promised: bool,
    pub born: Option<T>,
    pub through: Option<Through>,
    pub noting: bool,
    pub there: Vec<[T; 3]>,
    wholes: Vec<(T, T)>,
    pub parted: Vec<Parted>,
}
impl Counted {
    pub fn seen_from(&self, now: T) -> T {
        if self.parted.is_empty() { Arena::TRUE } else { now }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Lent,
    Room,
    Loan,
}
pub struct Loan {
    root: ExprId,
    arg: usize,
    asked: Option<(Ty, [T; 2], Span, String)>,
}

impl<'p> Ops<'p> {
    pub(super) fn key_of(&mut self, p: T) -> T {
        let (base, from) = self.split(p);
        self.prim("word", Ty::UNIT, &[base, from], K::VAL)
    }
    fn is_the_whole(&mut self, key: T, whole: T) -> T {
        let all = self.prim("whole", Ty::UNIT, &[key], K::int(IntTy::Usize));
        self.ar.eq(all, whole)
    }
    fn is_the_word(&mut self, a: T, b: T) -> T {
        if a == b {
            return Arena::TRUE;
        }
        let [[p, i], [q, k]] = [a, b].map(|x| [0, 1].map(|n| self.ar.arg(x, n)));
        if self.distinct(p, q) {
            return Arena::FALSE;
        }
        let same = [self.ar.eq(p, q), self.ar.eq(i, k)];
        self.ar.and(&same)
    }
    fn near_quotients(&mut self, of: &[T]) {
        let mut found: Vec<T> = vec![];
        self.walk(of, false, |t| {
            if self.ar.op(t) == Op::Div && self.ar.as_int(self.ar.arg(t, 1)).is_some() && !found.contains(&t) {
                found.push(t);
            }
            true
        });
        found.truncate(MOST_NEAR);
        for (i, a) in found.iter().enumerate() {
            for b in found[..i].iter().filter(|b| self.ar.arg(**b, 1) == self.ar.arg(*a, 1)).copied().collect::<Vec<_>>() {
                let either = [self.ar.eq(*a, b), self.ar.lt(*a, b), self.ar.lt(b, *a)];
                let either = self.ar.or(&either);
                self.fact(either);
            }
        }
    }
    fn parts_since(&mut self, m: T, key: T, steps: u32) -> T {
        let Some(steps) = steps.checked_sub(1) else { return self.ar.int(-1) };
        if self.ar.op(m) == Op::Ite {
            let [c, a, b] = [0, 1, 2].map(|i| self.ar.arg(m, i));
            let (a, b) = (self.parts_since(a, key, steps / 2), self.parts_since(b, key, steps / 2));
            return self.ar.ite(c, a, b);
        }
        match self.prim_of(m) {
            Some((name @ ("got" | "gave"), _)) => {
                let [before, other, n] = [0, 1, 2].map(|i| self.ar.arg(m, i));
                let had = self.parts_since(before, key, steps);
                let (same, none) = (self.is_the_word(key, other), self.ar.int(0));
                let n = self.ar.ite(same, n, none);
                if name == "got" { self.ar.add(had, n) } else { self.ar.sub(had, n) }
            }
            Some((name, _)) if name != "forgotten" => {
                let before = self.ar.arg(m, 0);
                self.parts_since(before, key, steps + 1)
            }
            _ => {
                let had = self.prim("parts", Ty::UNIT, &[m, key], K::int(IntTy::Usize));
                let zero = self.ar.int(0);
                let some = self.ar.le(zero, had);
                self.fact(some);
                had
            }
        }
    }
    fn has_parts(&mut self, key: T, n: T) -> T {
        let had = self.parts_since(self.memory.now, key, LONGEST_COUNT);
        self.ar.le(n, had)
    }
    fn counts(&mut self, name: &'static str, key: T, when: T, n: T) {
        let zero = self.ar.int(0);
        let some = self.ar.le(zero, n);
        let when = self.ar.and(&[when, some]);
        let n = self.ar.ite(when, n, zero);
        if n == zero {
            return;
        }
        self.memory.counted.any = true;
        self.memory.now = self.after(name, &[self.memory.now, key, n]);
        if name == "got" {
            let all = self.prim("whole", Ty::UNIT, &[key], K::int(IntTy::Usize));
            let had = self.parts_since(self.memory.now, key, LONGEST_COUNT);
            let within = self.ar.le(had, all);
            self.fact(within);
        }
    }
    pub(super) fn parts(&mut self, p: T, n: T, whole: T) -> T {
        let (key, zero) = (self.key_of(p), self.ar.int(0));
        let none = self.ar.le(n, zero);
        if self.memory.counted.promised && self.memory.speaking.is_none() {
            let r = if self.memory.assuming { self.unknown() } else { Arena::FALSE };
            return self.ar.or(&[none, r]);
        }
        if self.memory.assuming {
            self.memory.counted.any = true;
            let sure = self.is_the_whole(key, whole);
            if self.memory.told {
                return self.ar.or(&[none, sure]);
            }
            let there = if self.memory.starts || self.memory.repeats {
                self.has_parts(key, n)
            } else {
                let known = self.prim("handed", Ty::UNIT, &[self.memory.now, key, n], K::BOOL);
                self.counts("got", key, known, n);
                if self.memory.counted.noting {
                    let n = self.ar.ite(known, n, zero);
                    self.memory.counted.there.push([key, whole, n]);
                }
                known
            };
            let r = self.ar.and(&[sure, there]);
            return self.ar.or(&[none, r]);
        }
        if self.memory.counted.born == Some(key) && !self.memory.counted.wholes.contains(&(key, whole)) {
            if self.memory.counted.wholes.iter().any(|x| x.0 == key) {
                return Arena::FALSE;
            }
            let all = self.is_the_whole(key, whole);
            let all = self.ar.implies(self.memory.provided, all);
            self.fact(all);
            self.memory.counted.wholes.push((key, whole));
            self.counts("got", key, self.memory.provided, whole);
        }
        let sure = self.is_the_whole(key, whole);
        if let Some(through) = self.memory.counted.through {
            let r = self.passes_through(key, n, whole, through);
            let r = self.ar.and(&[sure, r]);
            return self.ar.or(&[none, r]);
        }
        let enough = self.has_parts(key, n);
        self.near_quotients(&[enough]);
        if !self.memory.repeats {
            self.counts("gave", key, self.memory.provided, n);
        }
        let r = self.ar.and(&[sure, enough]);
        self.ar.or(&[none, r])
    }
    fn passes_through(&mut self, key: T, n: T, whole: T, through: Through) -> T {
        let zero = self.ar.int(0);
        let mut there = zero;
        for [other, all, k] in std::mem::take(&mut self.memory.counted.there) {
            if all == whole {
                let same = self.is_the_word(key, other);
                let k = self.ar.ite(same, k, zero);
                there = self.ar.add(there, k);
            }
        }
        let missing = self.ar.sub(n, there);
        let enough = if through.gives {
            let more = self.ar.le(zero, missing);
            let missing = self.ar.ite(more, missing, zero);
            let enough = self.has_parts(key, missing);
            self.counts("gave", key, self.memory.provided, missing);
            enough
        } else {
            if through.gains {
                self.counts("gave", key, self.memory.provided, n);
            }
            self.ar.le(missing, zero)
        };
        self.near_quotients(&[enough]);
        enough
    }
    pub(super) fn parted(&mut self, of: Ty, p: T, count: T, by: T, whole: T) -> T {
        let kind = self.bare(of);
        let (key, (base, from)) = (self.key_of(by), self.split(p));
        let known = self.prim("parted", kind, &[base, from, count, key, whole], K::BOOL);
        let sure = self.is_the_whole(key, whole);
        if self.memory.assuming {
            if !self.memory.counted.parted.iter().any(|x| x.known == known) {
                self.memory.answers.clear();
                self.memory.counted.parted.push(Parted { base, from, count, of: kind, key, whole, known });
            }
            return self.ar.and(&[known, sure]);
        }
        let end = self.ar.add(from, count);
        let mut ways = vec![];
        for x in self.memory.counted.parted.clone() {
            if (x.base, x.of, x.key, x.whole) == (base, kind, key, whole) {
                let stop = self.ar.add(x.from, x.count);
                let way = [self.memory.surely(x.known), self.ar.le(x.from, from), self.ar.le(end, stop)];
                ways.push(self.ar.and(&way));
            }
        }
        let had = self.ar.or(&ways);
        if had == Arena::TRUE || self.memory.counted.parted.iter().any(|x| x.known == had) {
            return had;
        }
        let made = self.gives_for_good(of, p, count, had, true);
        let made = self.ar.and(&[made, sure]);
        self.ar.or(&[had, made])
    }
    pub(super) fn by_parts_of(&mut self, state: State, base: T) -> Vec<Mark> {
        let mut found = vec![];
        for i in 0..self.memory.counted.parted.len() {
            let x = self.memory.counted.parted[i];
            if x.base != base || state == State::Ready && self.memory.counted.taking && self.moves(x.of) {
                continue;
            }
            let need = match state {
                State::Within => self.ar.int(0),
                State::Ready => self.ar.int(1),
                State::Inside | State::Lent | State::Alone => x.whole,
                _ => continue,
            };
            let enough = self.has_parts(x.key, need);
            let sure = self.is_the_whole(x.key, x.whole);
            let known = [self.memory.surely(x.known), sure, enough];
            let known = self.ar.and(&known);
            found.push(Mark { state, memory: Arena::TRUE, base, of: x.of, from: x.from, count: x.count, known, shown: false, whose: Whose::Lent, stays: true, told: false });
        }
        found
    }
    pub(super) fn alone(&mut self, of: Ty, p: T, count: T) -> T {
        if self.memory.assuming {
            self.own(p);
            return self.known_or_asked(State::Alone, of, p, count);
        }
        let from = self.origin(p);
        if self.memory.counted.unbounded || self.memory.repeats || self.memory.gave.contains(&from) || self.is_beside(from) || self.is_looked_at(from) {
            return Arena::FALSE;
        }
        let (now, gave, lent) = (self.memory.now, self.memory.gave.len(), std::mem::take(&mut self.memory.lent));
        let mut ways = vec![self.known_or_asked(State::Alone, of, p, count)];
        if ways[0] != Arena::TRUE {
            let [inside, owned] = self.inside_and_owned(of, p, count);
            ways.push(self.ar.and(&[inside, owned]));
            if !ways.contains(&Arena::TRUE) {
                ways.push(self.mine(of, p, count));
            }
        }
        self.memory.now = now;
        self.memory.gave.truncate(gave);
        self.memory.lent = lent;
        let alone = self.ar.or(&ways);
        if alone == Arena::FALSE {
            return alone;
        }
        self.memory.lent.push((from, true));
        let beside = self.beside_the_others(of, p, count, Kind::Loan);
        self.ar.and(&[alone, beside])
    }
}

fn lent_by(b: &Body, mut e: ExprId) -> Option<ExprId> {
    loop {
        match b.exprs[e].kind {
            ExprKind::Field(x, _) | ExprKind::Coerce(_, x) => e = x,
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad | Intrinsic::PtrPeek | Intrinsic::MutSliceFromRaw, .. } => return Some(e),
            _ => return None,
        }
    }
}

impl<'p> Exec<'_, 'p> {
    pub fn forgets_parts(&mut self) {
        if self.o.memory.on && self.o.memory.counted.any {
            let m = self.o.after("forgotten", &[self.o.memory.now]);
            self.set_memory(m);
        }
    }
    pub fn lends_to_a_call(&mut self, args: &[Arg]) -> usize {
        let before = self.o.memory.loans.len();
        if self.o.memory.on {
            let b = self.fr.body;
            for (arg, a) in args.iter().enumerate().filter(|x| x.1.mode == Mode::Mut) {
                if let Some(root) = lent_by(b, a.value).filter(|e| matches!(b.exprs[*e].ty.kind(), TyKind::MutRef(_))) {
                    self.o.memory.loans.push(Loan { root, arg, asked: None });
                }
            }
        }
        before
    }
    pub(super) fn is_a_loan(&mut self, e: ExprId, of: Ty, p: T, count: T, at: Span, what: &str) -> bool {
        let Some(loan) = self.o.memory.loans.iter_mut().rev().find(|x| x.root == e) else { return false };
        loan.asked = Some((of, [p, count], at, what.to_owned()));
        true
    }
    pub fn asks_for_loans(&mut self, from: usize, [passed, looked]: [&[(T, Ty, Mode)]; 2], args: usize) {
        let loans: Vec<Loan> = self.o.memory.loans.drain(from..).collect();
        if loans.iter().all(|x| x.asked.is_none()) {
            return;
        }
        let whole = (std::mem::take(&mut self.o.memory.beside), std::mem::take(&mut self.o.memory.looked_at));
        let lent: Vec<usize> = loans.iter().filter(|x| x.asked.is_some()).map(|x| x.arg).collect();
        let others: Vec<(T, Ty, Mode)> = passed.iter().enumerate().filter(|x| !lent.contains(&x.0)).map(|x| *x.1).collect();
        let args = args - lent.len();
        for loan in loans {
            let Some((of, [p, count], at, what)) = loan.asked else { continue };
            self.looks_beside(&others, args);
            self.looks_on(looked);
            let goal = self.o.alone(of, p, count);
            self.flush();
            self.ask(goal, Asker::Operation, at, what);
            self.o.memory.beside.clear();
            self.o.memory.looked_at.clear();
        }
        (self.o.memory.beside, self.o.memory.looked_at) = whole;
    }
    pub fn looks_at_a_field(&mut self, e: ExprId) {
        let b = self.fr.body;
        if !self.o.memory.on || self.o.memory.looks_at.as_ref().is_some_and(|x| x.1.first() == Some(&e)) {
            return;
        }
        let (mut fields, mut x) = (vec![], e);
        while let ExprKind::Field(y, i) = b.exprs[x].kind {
            fields.push((x, i));
            x = y;
        }
        let inner = |e: ExprId| self.o.memory.looks_at.as_ref().is_some_and(|y| y.0 == e);
        let ExprKind::Intrinsic { op, .. } = b.exprs[x].kind else { return };
        if (op == Intrinsic::PtrPeek || op == Intrinsic::PtrLoad && matches!(b.exprs[x].ty.kind(), TyKind::MutRef(_))) && !inner(x) {
            self.o.memory.looks_at = Some((x, fields.into_iter().map(|x| x.0).collect()));
        }
    }
    pub(super) fn field_looked_at(&mut self, e: ExprId, p: T) -> Option<(Ty, T)> {
        let (_, fields) = self.o.memory.looks_at.take_if(|x| x.0 == e)?;
        let b = self.fr.body;
        let mut at = p;
        for x in fields.iter().rev() {
            let ExprKind::Field(from, i) = b.exprs[*x].kind else { unreachable!() };
            at = self.o.field_at(at, self.fr.ty(from), i);
        }
        Some((self.fr.ty(fields[0]), at))
    }
}
