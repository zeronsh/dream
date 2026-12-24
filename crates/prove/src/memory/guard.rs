use super::*;
use crate::ops::Frame;

const DEEPEST_RULE: u32 = 2;

#[derive(Clone)]
pub struct Word<'p> {
    pub base: T,
    pub from: T,
    pub of: Ty,
    pub known: T,
    shape: T,
    fr: Frame<'p>,
    rule: ClosureId,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hands {
    Everything,
    WhatEndures,
    WhatIsThere,
    Nothing,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Speaking {
    Describes(Option<usize>),
    Rule(Hands),
}

#[derive(Default)]
pub struct Passed {
    rests: Vec<[T; 3]>,
    covers: Vec<[T; 3]>,
    closed: Vec<(Ty, [T; 3])>,
}
#[derive(Default)]
pub struct Gained {
    taking: bool,
    seen: Vec<(T, Ty, T)>,
}

struct Turn {
    old: Option<T>,
    new: Option<T>,
    done: T,
    gains: bool,
    sees: bool,
    gives: bool,
}

pub fn is_atomic(op: Intrinsic) -> bool {
    use Intrinsic::*;
    matches!(op, AtomicLoad | AtomicPeek | AtomicObserve | AtomicStore | AtomicPut | AtomicPublish | AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicCas | AtomicChange | AtomicReplace)
}

fn closure_of(b: &Body, mut e: ExprId) -> Option<ClosureId> {
    while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
        e = x;
    }
    if let ExprKind::Closure(c) = b.exprs[e].kind { Some(c) } else { None }
}

pub fn shares_by_rules(p: &Program, d: DefId) -> bool {
    let (Some(a), Some(b)) = (p.adts.get(&d), p.adts.get(&d).and_then(|a| p.contract(a.invariant?))) else { return false };
    let named = |i: u32| a.variants.iter().flat_map(|v| &v.fields).any(|f| f.ty.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if k == i)));
    let mut rules = 0;
    let mut open: Vec<(ExprId, bool)> = b.raw_requires.iter().map(|c| (*c, false)).collect();
    while let Some((e, ruled)) = open.pop() {
        let mut ruled = ruled;
        if let ExprKind::Call { callee: Callee::Fn { def, args }, .. } = b.exprs[e].kind
            && p.states_of_memory(def)
        {
            match p.defs[def].name.as_str() {
                "guards" => (rules, ruled) = (rules + 1, true),
                "guarded" | "held" | "fixed" | "parted" | "aligned" | "aligned_to" | "power_of_two" => {}
                _ if ruled => {}
                _ => return false,
            }
            if !args.iter().filter(|t| !matches!(t.kind(), TyKind::Closure(..))).all(|t| crosses(p, *t, &named, &mut FxHashSet::default())) {
                return false;
            }
        }
        if let ExprKind::Closure(c) = b.exprs[e].kind {
            open.push((b.closures[c].body, ruled));
        }
        children(b, e, &mut |x| open.push((x, ruled)));
    }
    rules > 0
}
fn crosses(p: &Program, t: Ty, named: &dyn Fn(u32) -> bool, seen: &mut FxHashSet<Ty>) -> bool {
    if !seen.insert(t) {
        return true;
    }
    match t.kind() {
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) => true,
        TyKind::Param(i, _) => named(i),
        TyKind::Array(x, _) => crosses(p, x, named, seen),
        TyKind::Tuple(ts) => ts.iter().all(|x| crosses(p, *x, named, seen)),
        TyKind::Adt(d, args) => {
            let confined = ["Confined", "OfTasks"].iter().any(|n| p.lang.items.get(&dream_base::Symbol::intern(n)) == Some(&d));
            let Some(a) = p.adts.get(&d).filter(|_| !confined && (!p.is_handle(d) || p.defs[d].shared)) else { return false };
            args.iter().all(|x| crosses(p, *x, named, seen)) && (p.defs[d].shared || a.variants.iter().flat_map(|v| &v.fields).all(|f| crosses(p, f.ty.subst(args), named, seen)))
        }
        _ => false,
    }
}

impl<'p> Ops<'p> {
    pub fn is_guard(&self, def: DefId) -> bool {
        self.sh.p.states_of_memory(def) && self.sh.p.defs[def].name.as_str() == "guards"
    }
    pub fn guards(&mut self, fr: &mut Frame<'p>, args: &'p [Arg], of: Ty) -> T {
        if self.memory.hidden {
            return self.unknown();
        }
        let p = self.eval(fr, args[0].value);
        let Some(rule) = closure_of(fr.body, args[1].value).filter(|_| self.bound.is_empty()) else { return Arena::boolean(self.memory.assuming) };
        let of = self.bare(of);
        let (base, from) = self.split(p);
        let mut word = Word { base, from, of, known: T::NONE, shape: T::NONE, fr: fr.now(), rule };
        let Some(shape) = self.shape_of(&word, None) else { return Arena::boolean(self.memory.assuming) };
        word.shape = shape;
        word.known = self.prim("guards", of, &[base, from, shape], K::BOOL);
        match self.memory.speaking {
            Some(Speaking::Describes(_)) => return word.known,
            Some(Speaking::Rule(Hands::Nothing | Hands::WhatIsThere)) => return if self.memory.assuming { self.unknown() } else { Arena::FALSE },
            _ => {}
        }
        if self.memory.assuming {
            let known = word.known;
            self.now_guards(word);
            return known;
        }
        let mut ways = vec![];
        for i in 0..self.words.len() {
            let w = self.words[i].clone();
            if w.base != base || w.of != of {
                continue;
            }
            let same = w.shape == shape || self.shape_of(&word, Some(i)).is_some_and(|s| s == w.shape);
            if same {
                let known = self.memory.surely(w.known);
                let here = self.ar.eq(w.from, from);
                ways.push(self.ar.and(&[known, here]));
            }
        }
        let known = self.ar.or(&ways);
        if known == Arena::TRUE || ways.iter().any(|w| self.words.iter().any(|x| x.known == *w)) {
            return known;
        }
        let made = self.turns_into_a_guard(&word, p, known);
        self.ar.or(&[known, made])
    }
    pub(super) fn is_a_token(&self, p: T) -> bool {
        matches!(self.prim_of(p), Some(("guarded", _)))
    }
    pub(super) fn unknown(&mut self) -> T {
        self.ar.sym(K::BOOL, sym::EMPTY)
    }
    fn now_guards(&mut self, word: Word<'p>) {
        self.memory.answers.clear();
        let one = self.ar.int(1);
        let Word { base, from, of, known, .. } = word;
        if !self.words.iter().any(|w| w.known == known) {
            self.memory.marks.push(Mark { state: State::Guards, memory: Arena::TRUE, base, of, from, count: one, known, shown: false, whose: Whose::Lent, stays: false, told: self.memory.told });
            self.words.push(word);
            self.never_both(base);
        }
    }
    pub(super) fn never_both(&mut self, base: T) {
        let one = self.ar.int(1);
        let marks: Vec<Mark> = self.memory.marks.iter().filter(|x| x.base == base && matches!(x.state, State::Guards | State::Lasting | State::Fixed)).copied().collect();
        for g in marks.iter().filter(|x| x.state == State::Guards) {
            let sized = self.sh.size(g.of).is_some_and(|n| n > 0);
            for x in marks.iter().filter(|x| x.state != State::Guards && x.of == g.of && sized) {
                let (end, stop) = (self.ar.add(g.from, one), self.ar.add(x.from, x.count));
                let both = [g.known, x.known, self.ar.le(x.from, g.from), self.ar.le(end, stop)];
                let both = self.ar.and(&both);
                let never = self.ar.not(both);
                self.fact(never);
            }
        }
    }
    fn shape_of(&mut self, word: &Word<'p>, through: Option<usize>) -> Option<T> {
        let kind = self.kind(word.of);
        let value = self.prim("value", word.of, &[], kind);
        let (from, side) = (self.ar.len() as u32, self.side.len());
        let speaking = self.memory.speaking.replace(Speaking::Describes(through));
        let shape = self.rule_for(word, value);
        self.memory.speaking = speaking;
        self.side.truncate(side);
        let mut stack = vec![shape];
        let mut seen = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if t.0 >= from && seen.insert(t) {
                if self.ar.op(t) == Op::Sym {
                    return None;
                }
                stack.extend_from_slice(self.ar.args(t));
            }
        }
        Some(shape)
    }
    fn rule_for(&mut self, word: &Word<'p>, value: T) -> T {
        let mut fr = word.fr.clone();
        let b: &'p Body = fr.body;
        let c = &b.closures[word.rule];
        let (param, body) = (&c.params[0], c.body);
        fr.env[param.local.0 as usize] = value;
        self.stated_openly(|o| {
            o.pattern(&mut fr, param.pat, value, None);
            o.eval(&mut fr, body)
        })
    }
    fn ruled(&mut self, word: &Word<'p>, value: T, hands: Hands) -> T {
        let speaking = self.memory.speaking.replace(Speaking::Rule(hands));
        let passed = std::mem::take(&mut self.memory.passed);
        let r = self.rule_for(word, value);
        let mut mine = std::mem::replace(&mut self.memory.passed, passed);
        self.memory.passed.closed.append(&mut mine.closed);
        self.memory.speaking = speaking;
        if self.memory.assuming {
            return r;
        }
        let mut all = vec![r];
        for [when, from, to] in mine.rests {
            let mut ways = vec![self.ar.not(when), self.ar.le(to, from)];
            for [there, first, last] in &mine.covers {
                let way = [*there, self.ar.le(*first, from), self.ar.le(to, *last)];
                ways.push(self.ar.and(&way));
            }
            all.push(self.ar.or(&ways));
        }
        self.ar.and(&all)
    }
    fn turns_into_a_guard(&mut self, word: &Word<'p>, p: T, known: T) -> T {
        let before = self.memory.provided;
        let not = self.ar.not(known);
        self.memory.provided = self.ar.and(&[before, not]);
        let plain = std::mem::replace(&mut self.memory.plain, false);
        let (now, one) = (self.memory.now, self.ar.int(1));
        let held = self.held_at(p, word.of);
        let handed = self.handed(word.of, p, one);
        let r = if handed == Arena::FALSE {
            handed
        } else {
            let value = held.unwrap_or_else(|| self.fresh(word.of, sym::EMPTY));
            self.memory.passed.closed.clear();
            let key = self.key_of(p);
            let born = self.memory.counted.born.replace(key);
            let kept = self.ruled(word, value, Hands::Everything);
            self.memory.counted.born = born;
            let mut closed = std::mem::take(&mut self.memory.passed.closed);
            closed.push((word.of, [p, one, self.memory.provided]));
            for (of, [p, count, when]) in closed {
                self.closes(of, p, count, when);
            }
            self.ar.and(&[handed, kept])
        };
        self.turned_since(now);
        (self.memory.provided, self.memory.plain) = (before, plain);
        r
    }
    pub(super) fn speaks(&mut self, def: DefId, targs: Tys, a: &[T]) -> Option<T> {
        let name = self.sh.p.defs[def].name;
        let hands = match self.memory.speaking? {
            Speaking::Describes(through) => {
                if name.as_str() == "guarded"
                    && let Some(i) = through
                    && self.split(a[0]) == (self.words[i].base, self.words[i].from)
                {
                    let word = self.words[i].clone();
                    self.memory.speaking = Some(Speaking::Describes(None));
                    let r = self.rule_for(&word, a[1]);
                    self.memory.speaking = Some(Speaking::Describes(through));
                    return Some(r);
                }
                let of = Ty::tuple(&[targs.first().map_or(Ty::UNIT, |t| self.bare(*t)), Ty::const_int(def.0 as i128)]);
                return Some(self.prim("says", of, a, K::BOOL));
            }
            Speaking::Rule(hands) => hands,
        };
        let name = name.as_str();
        let refused = match name {
            "aligned" | "aligned_to" | "power_of_two" => return None,
            "lasting" | "standing" | "fixed" | "parted" | "held" => matches!(hands, Hands::Nothing | Hands::WhatIsThere),
            "parts" => !matches!(hands, Hands::Everything | Hands::WhatIsThere),
            "mine" | "owned" | "ready" | "inside" | "within" | "guarded" => hands != Hands::Everything,
            _ => true,
        };
        if refused || !self.bound.is_empty() {
            return Some(if self.memory.assuming { self.unknown() } else { Arena::FALSE });
        }
        if !self.memory.assuming && matches!(name, "mine" | "owned" | "ready" | "inside" | "within") {
            let one = if a.len() > 1 { a[1] } else { self.ar.int(1) };
            let (from, to) = self.lies_between(targs[0], a[0], one);
            let part = [self.memory.provided, from, to];
            if matches!(name, "mine" | "owned") {
                self.memory.passed.covers.push(part);
                self.memory.passed.closed.push((targs[0], [a[0], one, self.memory.provided]));
            } else {
                self.memory.passed.rests.push(part);
            }
        }
        None
    }
    pub fn place_stated(&mut self, fr: &mut Frame<'p>, e: ExprId) -> Option<T> {
        let b = fr.body;
        match b.exprs[e].kind {
            ExprKind::Field(x, i) => {
                let p = self.place_stated(fr, x)?;
                Some(self.field_at(p, fr.ty(x), i))
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad | Intrinsic::PtrPeek, args, .. } => Some(self.eval(fr, b.expr_lists[args][0])),
            _ => None,
        }
    }
    pub fn seen_by_a_rule(&mut self, p: T, of: Ty) -> Option<T> {
        match self.memory.speaking {
            Some(Speaking::Describes(_)) => {
                let kind = self.kind(of);
                Some(self.prim("seen", self.bare(of), &[p], kind))
            }
            Some(Speaking::Rule(Hands::Everything)) => {
                if !self.memory.assuming {
                    let one = self.ar.int(1);
                    let (from, to) = self.lies_between(of, p, one);
                    self.memory.passed.rests.push([self.memory.provided, from, to]);
                }
                let of = self.bare(of);
                if let Some(x) = self.memory.gained.seen.iter().find(|x| (x.0, x.1) == (p, of)) {
                    return Some(x.2);
                }
                if !self.memory.gained.taking {
                    return Some(self.held_at(p, of).unwrap_or_else(|| self.fresh(of, sym::EMPTY)));
                }
                let v = self.fresh(of, sym::EMPTY);
                self.memory.gained.seen.push((p, of, v));
                Some(v)
            }
            Some(_) => Some(self.fresh(of, sym::EMPTY)),
            None => None,
        }
    }
    pub(super) fn held(&mut self, of: Ty, p: T, value: T) -> T {
        let ((base, from), of) = (self.split(p), self.bare(of));
        if self.memory.assuming {
            let known = self.prim("held", of, &[base, from, value], K::BOOL);
            if !self.memory.seen_there.iter().any(|x| x.4 == known) {
                self.memory.seen_there.push((base, from, of, value, known));
            }
            let word = self.words.iter().find(|w| (w.base, w.from, w.of) == (base, from, of)).cloned();
            let Some(word) = word.filter(|_| self.memory.speaking.is_none()) else { return known };
            let r = self.ruled(&word, value, Hands::WhatEndures);
            let sure = self.memory.surely(word.known);
            let r = self.ar.implies(sure, r);
            return self.ar.and(&[known, r]);
        }
        let mut ways = vec![];
        for (b, f, t, v, known) in self.memory.seen_there.clone() {
            if (b, f, t) == (base, from, of) {
                let same = self.equal(v, value, of);
                let known = self.memory.surely(known);
                ways.push(self.ar.and(&[known, same]));
            }
        }
        self.ar.or(&ways)
    }
    pub(super) fn guarded(&mut self, of: Ty, p: T, value: T) -> T {
        let (base, from) = self.split(p);
        let of = self.bare(of);
        let word = self.words.iter().find(|w| (w.base, w.from, w.of) == (base, from, of)).cloned();
        let id = self.prim("guarded", of, &[base, from, value], K::int(IntTy::Usize));
        let next = self.ar.add_k(id, 1);
        if self.memory.assuming {
            let deep = self.memory.speaking.is_some();
            if let Some(word) = word.filter(|_| !deep) {
                let r = self.ruled(&word, value, Hands::Everything);
                let known = self.memory.surely(word.known);
                return self.ar.implies(known, r);
            }
            let known = self.prim("mine", Ty::UNIT, &[self.memory.now, id, next], K::BOOL);
            if !self.memory.told && !self.memory.mine.iter().any(|x| x.known == known && !x.shown) {
                self.memory.mine.push(Mine { memory: self.memory.now, base: id, block: false, from: id, to: next, known, shown: self.memory.plain, whose: self.memory.whose });
            }
            return known;
        }
        let ways = self.ways_to_have(id, id, next);
        let mut all: Vec<T> = ways.iter().map(|w| w.1).collect();
        let when = self.memory.provided;
        let exact = ways.iter().any(|w| self.is_that(w.0[0], id, next));
        if !ways.is_empty() {
            self.gives(Given { from: id, to: next, when, base: id, ways });
        }
        if let Some(word) = word.filter(|_| !exact && self.memory.unfolds < DEEPEST_RULE) {
            let had = self.ar.or(&all);
            let not = self.ar.not(had);
            self.memory.provided = self.ar.and(&[when, not]);
            self.memory.unfolds += 1;
            let r = self.ruled(&word, value, Hands::Everything);
            self.memory.unfolds -= 1;
            self.memory.provided = when;
            let known = self.memory.surely(word.known);
            all.push(self.ar.and(&[known, r]));
        }
        self.ar.or(&all)
    }
}

impl<'p> Exec<'_, 'p> {
    pub(super) fn word_at(&mut self, p: T, of: Ty) -> Option<Word<'p>> {
        let (base, from) = self.o.split(p);
        let of = self.o.bare(of);
        let mut here: Vec<Word<'p>> = self.o.words.iter().filter(|w| (w.base, w.from, w.of) == (base, from, of)).cloned().collect();
        let sure = here.iter().position(|w| self.o.memory.surely(w.known) == Arena::TRUE).unwrap_or(0);
        (!here.is_empty()).then(|| here.swap_remove(sure))
    }
    fn order_of(&self, op: Intrinsic, targs: Tys) -> [bool; 2] {
        use Intrinsic::*;
        match op {
            AtomicPeek | AtomicPut | AtomicTally => [false, false],
            AtomicObserve => [true, false],
            AtomicPublish => [false, true],
            AtomicChange | AtomicReplace => match targs[if op == AtomicChange { 2 } else { 1 }].kind() {
                TyKind::ConstInt(1) => [true, false],
                TyKind::ConstInt(2) => [false, true],
                TyKind::ConstInt(3 | 4) => [true, true],
                _ => [false, false],
            },
            _ => [true, true],
        }
    }
    fn turn(&mut self, op: Intrinsic, targs: Tys, v: &[T], of: Ty) -> (Turn, T) {
        use Intrinsic::*;
        let targs: Vec<Ty> = targs.iter().map(|t| self.fr.subst(*t)).collect();
        let [acquires, releases] = self.order_of(op, intern_tys(&targs));
        let unit = self.o.unit();
        let old = self.o.fresh(of, sym::EMPTY);
        self.flush();
        let int = |s: &Self| if let TyKind::Int(i) = s.o.bare(of).kind() { Some(i) } else { None };
        let mut turn = Turn { old: Some(old), new: None, done: Arena::TRUE, gains: acquires, sees: false, gives: releases };
        let changed = |s: &mut Self, what: i128, by: T| {
            let ops = [BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor];
            match (int(s), usize::try_from(what).ok().and_then(|i| ops.get(i))) {
                _ if what == 5 => by,
                (Some(i), Some(op)) => s.o.arith(*op, Overflow::Wrap, old, by, i, true),
                _ => s.o.fresh(of, sym::EMPTY),
            }
        };
        let result = match op {
            AtomicLoad | AtomicPeek | AtomicObserve => {
                (turn.gains, turn.sees) = (false, acquires);
                old
            }
            AtomicStore | AtomicPut | AtomicPublish => {
                (turn.old, turn.new, turn.gains) = (None, Some(v[1]), false);
                unit
            }
            AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicChange => {
                let what = match op {
                    AtomicTally | AtomicAdd => 0,
                    AtomicSub => 1,
                    AtomicAnd => 2,
                    AtomicOr => 3,
                    AtomicXchg => 5,
                    _ => if let TyKind::ConstInt(n) = targs[1].kind() { n } else { -1 },
                };
                turn.new = Some(changed(self, what, v[1]));
                if op == AtomicTally { unit } else { old }
            }
            _ => {
                let done = self.o.ar.sym(K::BOOL, sym::EMPTY);
                let same = self.o.equal(old, v[1], of);
                for (a, b) in [(done, same), (same, done)] {
                    let f = self.o.ar.implies(a, b);
                    self.assume(f);
                }
                (turn.done, turn.new, turn.sees) = (done, Some(v[2]), op == AtomicCas);
                self.o.ar.mk(0, 1, &[old, done])
            }
        };
        (turn, result)
    }
    pub(super) fn takes_its_turn(&mut self, word: &Word<'p>, op: Intrinsic, targs: Tys, v: &[T], of: Ty, at: Span) -> T {
        let (Turn { old, new, done, gains, sees, gives }, result) = self.turn(op, targs, v, of);
        self.o.memory.passed.closed.clear();
        let there = self.o.memory.surely(word.known);
        let begin = self.o.memory.now;
        let through = (old.is_some() && new.is_some() && !(gains && gives)).then_some(Through { gains, gives });
        let mut supposed = Arena::TRUE;
        if gains || sees {
            let m = self.o.called(begin, Loses::Nothing, &[], &[], &[]);
            self.set_memory(m);
        }
        if let Some(old) = old {
            if gains || sees {
                let known = self.supposing(|x| x.o.held(of, v[0], old));
                self.flush();
                let known = self.o.ar.implies(there, known);
                self.assume(known);
            }
            let value = if done == Arena::TRUE { old } else { v[1] };
            self.o.memory.counted.noting = through.is_some();
            if gains {
                let got = self.gains(word, value, [there, done]);
                self.assume(got);
            } else if through.is_some() {
                let now = self.o.memory.now;
                supposed = self.gains(word, value, [there, done]);
                self.o.memory.gained.seen.clear();
                self.set_memory(now);
            }
            self.o.memory.counted.noting = false;
        }
        if let Some(new) = new {
            let now = self.o.memory.now;
            let before = self.o.memory.provided;
            self.o.memory.provided = self.o.ar.and(&[there, done]);
            let hands = match gives {
                true => Hands::Everything,
                false if through.is_some() => Hands::WhatIsThere,
                false => Hands::Nothing,
            };
            self.o.memory.counted.through = through;
            let kept = self.o.ruled(word, new, hands);
            self.o.memory.counted.through = None;
            self.o.memory.counted.there.clear();
            let kept = self.o.ar.implies(supposed, kept);
            let when = std::mem::replace(&mut self.o.memory.provided, before);
            self.flush();
            let goal = self.o.ar.implies(when, kept);
            let what = Words { p: self.o.sh.p, b: word.fr.body, names: &Names::default() }.whole(word.fr.body.closures[word.rule].body);
            let then = std::mem::replace(&mut self.o.memory.now, now);
            self.ask(goal, Asker::Operation, at, format!("the new value guards `{what}`"));
            self.o.memory.nothing_is_passed();
            if then != now {
                let (lost, when) = self.lost_since(then, now);
                let m = self.o.called(then, Loses::Everything, &lost, &[], &[]);
                let m = self.o.ar.ite(when, m, now);
                self.set_memory(m);
                if when == Arena::TRUE {
                    self.o.gone_from(then, now);
                }
            }
            self.contents_change();
            let one = self.o.ar.int(1);
            self.changes_what_is_shown(Some((v[0], of, one)), then != now);
            if gives {
                let known = self.told_already(|x| x.supposing(|x| x.o.held(of, v[0], new)));
                self.flush();
                let known = self.o.ar.implies(when, known);
                self.assume(known);
            }
        }
        let seen = std::mem::take(&mut self.o.memory.gained.seen);
        if !seen.is_empty() {
            let c = seen.into_iter().fold(self.o.memory.contents, |c, (p, of, v)| self.o.prim("holds", of, &[c, p, v], K::VAL));
            self.set_contents(c);
        }
        result
    }
    fn gains(&mut self, word: &Word<'p>, value: T, when: [T; 2]) -> T {
        let word = word.clone();
        let when = self.o.ar.and(&when);
        self.o.memory.gained.taking = true;
        let got = self.supposing(|x| x.o.ruled(&word, value, Hands::Everything));
        self.o.memory.gained.taking = false;
        self.flush();
        self.o.ar.implies(when, got)
    }
    fn lost_since(&mut self, mut m: T, before: T) -> (Vec<T>, T) {
        let (mut lost, mut when) = (vec![], vec![]);
        while m != before {
            let base = self.o.ar.arg(m, 1);
            match self.o.prim_of(m) {
                Some(("gives", _)) => {
                    let g = &self.o.memory.given[self.o.ar.as_int(base).unwrap() as usize];
                    lost.extend(g.ways.iter().flat_map(|w| w.0).map(|i| self.o.memory.mine[i].base).chain([g.base]));
                    when.push(g.when);
                }
                Some((name @ ("given" | "closed"), _)) => {
                    lost.push(base);
                    when.push(self.o.ar.arg(m, if name == "given" { 3 } else { 4 }));
                }
                Some(("gave", _)) => {
                    let (n, one) = (self.o.ar.arg(m, 2), self.o.ar.int(1));
                    when.push(self.o.ar.le(one, n));
                }
                _ => {}
            }
            m = self.o.ar.arg(m, 0);
        }
        (lost, self.o.ar.or(&when))
    }
}
