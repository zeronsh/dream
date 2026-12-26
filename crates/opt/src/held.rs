use crate::limits::Limits;
use crate::loops::known::Known;
use crate::loops::poly::{Fac, FacKind, Mono, Poly};
use crate::loops::scev::{Nest, Scev};
use crate::pm::{Body, Change, Pass};
use dream_base::FxHashSet;
use dream_ir::cfg::LoopId;
use dream_ir::*;

pub const WORK_IN_PLACE: Pass = Pass { name: "work-in-place", run };

const MOST_ACCESSES: usize = 64;
const MOST_TURNS: u64 = 1 << 32;
const FARTHEST: i128 = 1 << 62;

type Range = (i128, i128);

pub fn has_lent_slots(f: &Function) -> bool {
    f.slots.iter().any(|s| s.lent)
}

pub fn copies_what_others_change(f: &Function, next: Option<&InstId>) -> bool {
    next.is_some_and(|i| matches!(f.insts[*i].op, Inst::Fence(Order::Relaxed)))
}

fn run(b: &mut Body) -> Change {
    let mut changed = false;
    let mut k = Known::of(b);
    let f = &mut b.f;
    if !k.cfg(f).1.loops.is_empty() {
        changed |= crate::loops::canon::run(f, &mut k);
    }
    let slots: Vec<Slot> = f.slots.iter_enumerated().filter(|s| s.1.lent).map(|s| s.0).collect();
    for s in slots {
        let n = k.nest(f);
        let Some(plan) = plan(f, &n, s) else { continue };
        drop(n);
        plan.apply(f);
        k.insts();
        changed = true;
    }
    Change::cfg(changed)
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Spot {
    block: Block,
    pos: usize,
}

#[derive(Clone, Copy)]
struct Access {
    spot: Spot,
    inst: InstId,
    addr: Option<Poly>,
    size: Option<u64>,
    writes: bool,
}

struct Plan {
    slot: Slot,
    from: Value,
    align_log2: u8,
    take: Spot,
    given_back: Vec<InstId>,
    addresses: Vec<InstId>,
    early: Vec<InstId>,
    accesses: Vec<InstId>,
}

#[derive(Default)]
struct Web {
    values: FxHashSet<Value>,
    addresses: Vec<(Spot, InstId)>,
}

fn web(f: &Function, n: &Nest, slot: Slot) -> Option<Web> {
    let mut w = Web::default();
    loop {
        let before = w.values.len();
        w.addresses.clear();
        for &b in &n.cfg.rpo {
            for (pos, &i) in f.blocks[b].insts.iter().enumerate() {
                let is_one = match f.insts[i].op {
                    Inst::SlotAddr(s, _) => s == slot,
                    Inst::Addr { base, .. } => w.values.contains(&base),
                    _ => false,
                };
                if is_one {
                    w.values.insert(f.insts[i].first);
                    w.addresses.push((Spot { block: b, pos }, i));
                }
            }
            f.successors(b, |t| {
                for (v, p) in f.vals[t.args].iter().zip(&f.blocks[t.block].params) {
                    if w.values.contains(v) {
                        w.values.insert(*p);
                    }
                }
            });
        }
        if w.values.len() == before {
            break;
        }
    }
    let is_whole = n.cfg.rpo.iter().all(|b| {
        let mut fits = true;
        f.successors(*b, |t| fits &= f.vals[t.args].iter().zip(&f.blocks[t.block].params).all(|(v, p)| w.values.contains(v) == w.values.contains(p)));
        fits
    });
    is_whole.then_some(w)
}

fn plan(f: &Function, n: &Nest, slot: Slot) -> Option<Plan> {
    if n.cfg.has_loops_with_several_entries() || f.pointer().scalar_bits() != 64 {
        return None;
    }
    let w = web(f, n, slot)?;
    let size = f.slots[slot].size as u64;
    let ours = |v: Value| w.values.contains(&v);
    let mut s = Scev::new(f, n);
    let mut limits = Limits::default();
    let mut take: Option<(Spot, Value, u8)> = None;
    let mut copies = vec![];
    let mut accesses: Vec<Access> = vec![];
    let mut ends: Vec<Spot> = vec![];
    let mut others: Vec<Spot> = vec![];
    for &b in &n.cfg.rpo {
        let insts = &f.blocks[b].insts;
        for (pos, &i) in insts.iter().enumerate() {
            let spot = Spot { block: b, pos };
            let mut access = |s: &mut Scev, ptr: Value, off: i32, size: Option<u64>, writes: bool| accesses.push(Access { spot, inst: i, addr: place(s, slot, b, ptr, off), size, writes });
            let known = |v: Value| f.as_iconst(v).and_then(|n| u64::try_from(n).ok());
            let special = |m: &Mem| m.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD);
            match f.insts[i].op {
                Inst::SlotAddr(..) => {}
                Inst::Addr { index, .. } => {
                    if index.is_some() && ours(index) {
                        return None;
                    }
                }
                Inst::Load(ty, p, off, m) if ours(p) => {
                    if special(&m) {
                        return None;
                    }
                    access(&mut s, p, off, Some(ty.bytes() as u64), false);
                }
                Inst::Store(v, p, off, m) if ours(p) => {
                    if special(&m) || ours(v) {
                        return None;
                    }
                    access(&mut s, p, off, Some(f.ty(v).bytes() as u64), true);
                }
                Inst::MemSet(to, v, len, _) if ours(to) && !ours(v) && !ours(len) => access(&mut s, to, 0, known(len), true),
                op @ (Inst::MemCopy(to, from, len, align_log2) | Inst::MemMove(to, from, len, align_log2)) if ours(to) || ours(from) => {
                    if ours(to) && ours(from) || ours(len) {
                        return None;
                    }
                    let is_whole = |s: &mut Scev, v: Value| known(len) == Some(size) && place(s, slot, b, v, 0) == Some(Poly::konst(0));
                    let is_fenced = || copies_what_others_change(f, insts.get(pos + 1));
                    if matches!(op, Inst::MemCopy(..)) && ours(to) && is_whole(&mut s, to) && is_fenced() {
                        if take.replace((spot, from, align_log2)).is_some() {
                            return None;
                        }
                    } else if ours(from) && is_whole(&mut s, from) {
                        copies.push((spot, i, to));
                    } else {
                        access(&mut s, if ours(to) { to } else { from }, 0, known(len), ours(to));
                    }
                }
                Inst::Valid(p, ..) if ours(p) => others.push(spot),
                Inst::Cmp(_, x, y) if ours(x) && ours(y) => others.push(spot),
                Inst::Fence(Order::Relaxed) => ends.push(spot),
                Inst::Check(cond, _) | Inst::Assume(cond) => limits.learn(f, &n.cfg, cond, true, b),
                ref op => {
                    let mut is_kept = true;
                    f.operands(op, |v| is_kept &= !ours(v));
                    if !is_kept {
                        return None;
                    }
                }
            }
        }
        limits.learn_from_the_end(f, &n.cfg, b);
        let mut is_kept = true;
        let term = &f.blocks[b].term;
        let spot = Spot { block: b, pos: insts.len() };
        let mut passed = 0;
        f.successors(b, |t| passed += f.vals[t.args].iter().filter(|v| ours(**v)).count());
        let mut used = 0;
        f.term_operands(term, |v| used += ours(v) as usize);
        is_kept &= used == passed;
        if passed > 0 {
            is_kept &= matches!(term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. });
            others.push(spot);
        }
        if !is_kept {
            return None;
        }
    }
    let (taken, from, align_log2) = take?;
    ends.retain(|e| *e != Spot { block: taken.block, pos: taken.pos + 1 });
    let mut given_back = vec![];
    for (spot, i, to) in copies {
        if to == from {
            ends.push(spot);
            given_back.push(i);
        } else {
            accesses.push(Access { spot, inst: i, addr: Some(Poly::konst(0)), size: Some(size), writes: false });
        }
    }
    if accesses.len() > MOST_ACCESSES {
        return None;
    }
    let a = Judge { f, n, limits, taken, size };
    let after = |x: Spot| if x.block == taken.block { x.pos > taken.pos } else { n.cfg.dominates(taken.block, x.block) };
    if !accesses.iter().map(|x| x.spot).chain(others).chain(ends.iter().copied().filter(|e| given_back.contains(&f.blocks[e.block].insts[e.pos]))).all(after) {
        return None;
    }
    if ends.iter().any(|e| a.reaches_an_access(*e, &accesses)) || accesses.iter().any(|x| x.writes && a.returns_without(x.spot, &given_back)) {
        return None;
    }
    if accesses.iter().any(|l| !l.writes && accesses.iter().any(|e| a.is_seen_twice(&mut s, e, l))) {
        return None;
    }
    let made = match f.values[from].def {
        Def::Param(b, _) => (b, None),
        Def::Inst(i, _) => {
            let b = n.home[from];
            (b, f.blocks[b].insts.iter().position(|x| *x == i))
        }
    };
    let knows = |x: Spot| if x.block == made.0 { made.1.is_none_or(|p| x.pos > p) } else { n.cfg.dominates(made.0, x.block) };
    let mut early = vec![];
    for (spot, i) in &w.addresses {
        if knows(*spot) && early.is_empty() {
            continue;
        }
        if after(*spot) {
            continue;
        }
        if !n.cfg.dominates(spot.block, taken.block) {
            return None;
        }
        early.push(*i);
    }
    let addresses = w.addresses.iter().map(|x| x.1).collect();
    Some(Plan { slot, from, align_log2, take: taken, given_back, addresses, early, accesses: accesses.iter().map(|x| x.inst).collect() })
}

fn place(s: &mut Scev, slot: Slot, b: Block, ptr: Value, off: i32) -> Option<Poly> {
    let whole = s.poly(ptr);
    let own = whole.sub(&Poly::atom(FacKind::Slot(slot)))?;
    let n = s.n;
    let is_known = |x: Fac| match x.kind() {
        FacKind::Iter(l) => n.loops.contains(l, b),
        FacKind::Slot(_) | FacKind::Global(_) => false,
        _ => !x.is_ptr(s.f),
    };
    own.all_factors(is_known).then(|| own.plus(off as i64))
}

struct Judge<'a> {
    f: &'a Function,
    n: &'a Nest,
    limits: Limits,
    taken: Spot,
    size: u64,
}

impl Judge<'_> {
    fn walk(&self, from: Spot, closed: Block, mut visit: impl FnMut(Block, usize, usize) -> bool) -> bool {
        let mut seen = FxHashSet::default();
        let mut work = vec![(from.block, from.pos + 1)];
        while let Some((b, start)) = work.pop() {
            let end = if b == self.taken.block && start <= self.taken.pos { self.taken.pos } else { usize::MAX };
            if visit(b, start, end) {
                return true;
            }
            if end == usize::MAX {
                self.f.successors(b, |t| {
                    if t.block != closed && seen.insert(t.block) {
                        work.push((t.block, 0));
                    }
                });
            }
        }
        false
    }
    fn reaches_an_access(&self, from: Spot, accesses: &[Access]) -> bool {
        self.walk(from, Block::NONE, |b, start, end| accesses.iter().any(|x| x.spot.block == b && (start..end).contains(&x.spot.pos)))
    }
    fn returns_without(&self, from: Spot, given_back: &[InstId]) -> bool {
        let mut seen = FxHashSet::default();
        let mut work = vec![(from.block, from.pos + 1)];
        while let Some((b, start)) = work.pop() {
            let d = &self.f.blocks[b];
            let is_shown = |i: &&InstId| self.n.callees.shows_memory(&self.f.insts[**i].op);
            match d.insts.iter().skip(start).find(|i| given_back.contains(i) || is_shown(i)) {
                Some(i) if given_back.contains(i) => continue,
                Some(_) => return true,
                None if self.n.callees.traps_return => match d.term {
                    Term::Trap(_) => return true,
                    Term::Invoke { callee, args, .. } if self.n.callees.shows_memory(&Inst::Call(callee, args)) => return true,
                    _ => {}
                },
                None => {}
            }
            if b == self.taken.block && start <= self.taken.pos || matches!(d.term, Term::Ret(_) | Term::Fail(_) | Term::TailCall(..)) {
                return true;
            }
            self.f.successors(b, |t| {
                if seen.insert(t.block) {
                    work.push((t.block, 0));
                }
            });
        }
        false
    }
    fn comes_before(&self, e: Spot, l: Spot, closed: Block) -> bool {
        self.walk(e, closed, |b, start, end| b == l.block && (start..end).contains(&l.pos))
    }

    fn turns(&self, s: &mut Scev, l: LoopId) -> Option<u64> {
        let exits = self.n.shape[l].as_ref()?.exits.clone();
        let known = exits.iter().filter_map(|x| s.most_turns(l, x.0, MOST_TURNS)).min();
        [known, s.most_turns_in_a_slot(l)].into_iter().flatten().min()
    }
    fn factor(&self, s: &mut Scev, x: &Mono, b: Block) -> Option<Range> {
        let one = Poly::konst(0).add_scaled(&Poly::atom(x.a.kind()), 1)?;
        let (lo, hi) = match (x.a.kind(), x.b == Fac::ONE) {
            (FacKind::Iter(l), true) => (0, self.turns(s, l)? as i128 - 1),
            (_, false) => {
                let both = one.mul(&Poly::atom(x.b.kind()))?;
                s.poly_range(&both, true)
            }
            (kind, true) => {
                let r = s.poly_range(&one, true);
                let top = match kind {
                    FacKind::Val(v) | FacKind::Zext(v) => self.limits.at_most(self.f, &self.n.cfg, v, b),
                    _ => u64::MAX,
                };
                if top <= i64::MAX as u64 { (r.0.max(0), r.1.min(top as i128)) } else { r }
            }
        };
        let (a, z) = (lo.checked_mul(x.k as i128)?, hi.checked_mul(x.k as i128)?);
        Some((a.min(z), a.max(z)))
    }
    fn span<'m>(&self, s: &mut Scev, terms: impl Iterator<Item = &'m Mono>, b: Block) -> Option<Range> {
        let mut r = (0i128, 0i128);
        for m in terms {
            let x = self.factor(s, m, b)?;
            r = (r.0 + x.0, r.1 + x.1);
        }
        (r.0 > -FARTHEST && r.1 < FARTHEST).then_some(r)
    }
    fn whole(&self, s: &mut Scev, x: &Access) -> Range {
        let all = (0, self.size as i128);
        let Some(p) = x.addr else { return all };
        let Some(r) = self.span(s, p.terms().iter(), x.spot.block) else { return all };
        let lo = r.0 + p.c as i128;
        let hi = x.size.map_or(all.1, |n| r.1 + p.c as i128 + n as i128);
        (lo.max(0), hi.min(all.1))
    }

    fn apart(&self, s: &mut Scev, e: &Access, l: &Access, moves: impl Fn(&Self, &Access, &Mono) -> bool) -> Option<(Range, Range)> {
        let (p, q) = (e.addr?, l.addr?);
        let fixed = |x: &Access, p: &Poly| {
            let mut r = Poly::konst(p.c);
            for m in p.terms().iter().filter(|m| !moves(self, x, m)) {
                r = r.add(&term(m)?)?;
            }
            Some(r)
        };
        let apart = fixed(l, &q)?.sub(&fixed(e, &p)?)?.as_const()? as i128;
        let a = self.span(s, p.terms().iter().filter(|m| moves(self, e, m)), e.spot.block)?;
        let b = self.span(s, q.terms().iter().filter(|m| moves(self, l, m)), l.spot.block)?;
        Some(((a.0, a.1 + e.size? as i128), (b.0 + apart, b.1 + apart + l.size? as i128)))
    }

    fn is_seen_twice(&self, s: &mut Scev, e: &Access, l: &Access) -> bool {
        let (x, y) = (self.whole(s, e), self.whole(s, l));
        if x.1 <= y.0 || y.1 <= x.0 {
            return false;
        }
        let loops = &self.n.loops;
        let mut common = vec![];
        let mut at = loops.of[l.spot.block];
        while at.is_some() {
            if loops.contains(at, e.spot.block) && !loops.contains(at, self.taken.block) {
                common.push(at);
            }
            at = loops.loops[at].parent;
        }
        let closed = common.first().map_or(Block::NONE, |x| loops.loops[*x].header);
        if self.comes_before(e.spot, l.spot, closed) {
            let varies = |j: &Self, x: &Access, m: &Mono| {
                let mut inner = LoopId::NONE;
                let mut at = loops.of[x.spot.block];
                while at.is_some() && Some(&at) != common.first() && !loops.contains(at, j.taken.block) {
                    inner = at;
                    at = loops.loops[at].parent;
                }
                inner.is_some() && term(m).is_none_or(|p| !j.n.invariant(inner, &p))
            };
            match self.apart(s, e, l, varies) {
                Some((a, b)) if a.1 <= b.0 || b.1 <= a.0 => {}
                _ => return true,
            }
        }
        !common.iter().all(|c| self.moves_on(s, e, l, *c).is_some_and(|x| x))
    }

    fn moves_on(&self, s: &mut Scev, e: &Access, l: &Access, c: LoopId) -> Option<bool> {
        let shape = self.n.shape[c].as_ref()?;
        let ((_, k), (_, d)) = (e.addr?.split_iter(c)?, l.addr?.split_iter(c)?);
        let step = k.as_const().filter(|k| *k != 0 && d.as_const() == Some(*k))? as i128;
        let iter = Fac::new(FacKind::Iter(c));
        let ends = [e, l].iter().any(|x| self.n.cfg.dominates(x.spot.block, shape.latch) && self.n.loops.of[x.spot.block] == c && x.size.is_some());
        let most = if ends { 0 } else { self.turns(s, c)? as i128 };
        if step.abs() > self.size as i128 || step.abs().checked_mul(most)? >= FARTHEST {
            return None;
        }
        let of_the_step = |m: &Mono| m.a == iter && m.b == Fac::ONE;
        let without = |x: &Access| -> Option<Access> { Some(Access { addr: Some(x.addr?.split_iter(c)?.0), ..*x }) };
        let varies = |j: &Self, _: &Access, m: &Mono| !of_the_step(m) && term(m).is_none_or(|p| !j.n.invariant(c, &p));
        let (a, b) = self.apart(s, &without(e)?, &without(l)?, varies)?;
        Some(if step > 0 { step + b.0 >= a.1 } else { step + b.1 <= a.0 })
    }
}

fn term(m: &Mono) -> Option<Poly> {
    let a = Poly::atom(m.a.kind());
    Some(if m.b == Fac::ONE { a } else { a.mul(&Poly::atom(m.b.kind()))? }.scale(m.k))
}

impl Plan {
    fn apply(self, f: &mut Function) {
        let gone = |i: InstId| self.given_back.contains(&i);
        for &i in &self.addresses {
            if let Inst::SlotAddr(_, off) = f.insts[i].op {
                f.insts[i].op = Inst::Addr { base: self.from, index: Value::NONE, scale: 1, disp: off };
            }
        }
        let mut out = vec![];
        for &i in &self.accesses {
            match &mut f.insts[i].op {
                Inst::Load(.., m) => *m = Mem { align_log2: m.align_log2.min(self.align_log2), flags: Mem::ONCE, alias: AliasId::NONE },
                Inst::Store(.., m) => *m = Mem { align_log2: m.align_log2.min(self.align_log2), flags: 0, alias: AliasId::NONE },
                Inst::MemSet(.., a) => *a = (*a).min(self.align_log2),
                Inst::MemCopy(.., a) | Inst::MemMove(.., a) => {
                    *a = (*a).min(self.align_log2);
                    out.push(i);
                }
                _ => unreachable!(),
            }
        }
        let take = f.blocks[self.take.block].insts[self.take.pos];
        for b in f.blocks.ids() {
            let old = std::mem::take(&mut f.blocks[b].insts);
            let mut insts = Vec::with_capacity(old.len());
            for i in old {
                if i == take {
                    insts.extend(&self.early);
                } else if !gone(i) && !self.early.contains(&i) {
                    insts.push(i);
                    if out.contains(&i) {
                        insts.push(f.make_inst(Inst::Fence(Order::Relaxed), &[], f.spans[i]));
                    }
                }
            }
            f.blocks[b].insts = insts;
        }
        f.slots[self.slot] = SlotData { size: 0, align_log2: 0, lent: false };
    }
}
