mod blast;
mod ctx;
mod graph;
mod mem;
mod sat;
mod term;

use ctx::*;
use dream_base::{BitSet, FxHashMap, FxHashSet};
use dream_ir::*;
use graph::*;
use mem::{Objects, Strays};
use std::panic::{AssertUnwindSafe, catch_unwind};
use term::*;

const FAR: u32 = 1 << 16;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Stride {
    Unseen,
    By(u64),
    Irregular,
}
#[derive(Clone, Debug)]
struct Class {
    val: T,
    first: T,
    symbol: Option<T>,
    templated: bool,
    widened: bool,
    stride: Stride,
}
#[derive(Clone)]
struct Still {
    a: N,
    whole: Region,
    parts: Vec<(usize, u64)>,
    plus: u64,
    compares: Option<T>,
}
struct Pair {
    still: Option<Still>,
    cut: (Block, Block),
    counts: (usize, usize),
    of: Vec<usize>,
    classes: Vec<Class>,
    cells: Vec<(T, Type)>,
    differing: Vec<(T, Type)>,
    exact: bool,
    loose: FxHashSet<u32>,
    version: u32,
    memory: (T, T),
    facts: Vec<(T, bool)>,
    parent: usize,
    sources: FxHashSet<usize>,
    alive: bool,
    queued: bool,
    enriched: bool,
}

impl Pair {
    fn class_of(&mut self, v: T) -> usize {
        self.classes.iter().position(|c| c.first == v && (!c.templated || c.val == v)).unwrap_or_else(|| {
            self.classes.push(Class { val: v, first: v, symbol: None, templated: false, widened: false, stride: Stride::Unseen });
            self.classes.len() - 1
        })
    }
}

enum Stop {
    Fail(String),
    Changed,
}

struct Prover<'a> {
    e: Engine,
    a: Side<'a>,
    b: Side<'a>,
    pairs: Vec<Pair>,
    memo: FxHashMap<(N, N), Vec<Vec<(T, bool)>>>,
    walks: u32,
    fresh: u32,
    errors: u32,
    same_blocks: bool,
}

fn slot_map(a: &Function, b: &Function) -> Vec<u32> {
    let mut map = vec![u32::MAX; b.slots.len()];
    let mut used = BitSet::new(a.slots.len());
    let agree = |x: Slot, y: Slot| a.slots[x] == b.slots[y];
    let address = |f: &Function, v: Value| match f.def_inst(v) {
        Some(Inst::SlotAddr(s, _)) => Some(s),
        _ => None,
    };
    for v in a.values.ids().take(b.values.len()) {
        if let (Some(x), Some(y)) = (address(a, v), address(b, v)) {
            if map[y.0 as usize] == u32::MAX && !used.contains(x.0 as usize) && agree(x, y) {
                map[y.0 as usize] = x.0;
                used.insert(x.0 as usize);
            }
        }
    }
    for y in b.slots.ids() {
        if map[y.0 as usize] == u32::MAX {
            let found = a.slots.ids().find(|x| !used.contains(x.0 as usize) && agree(*x, y));
            map[y.0 as usize] = found.map_or(FAR + y.0, |x| x.0);
            found.map(|x| used.insert(x.0 as usize));
        }
    }
    map
}

fn objects(m: &Module, a: &Function, b: &Function, map: &[u32]) -> Objects {
    let mut o = Objects { globals: m.globals.raw.clone(), ..Objects::default() };
    let (ea, eb) = (escaping(a), escaping(b));
    for (s, d) in a.slots.iter_enumerated() {
        o.slots.insert(s.0, *d);
        if !ea.slots.contains(s.0 as usize) {
            o.private.insert(s.0);
        }
        if ea.wandering.contains(s.0 as usize) {
            o.wandering.insert(s.0);
        }
    }
    for (s, d) in b.slots.iter_enumerated() {
        let id = map[s.0 as usize];
        if o.slots.insert(id, *d).is_none() {
            o.private.insert(id);
        }
        if eb.slots.contains(s.0 as usize) {
            o.private.remove(&id);
        }
        if eb.wandering.contains(s.0 as usize) {
            o.wandering.insert(id);
        }
    }
    for (k, p) in a.sig.params.iter().enumerate() {
        let k = k as u32;
        if p.has(Param::NOALIAS) {
            o.exclusive.insert(k);
        }
        if p.has(Param::READONLY) {
            o.readonly.insert(k);
        }
        if p.has(Param::CTX) {
            o.context = Some(k);
        }
        if ea.params.contains(k as usize) || eb.params.contains(k as usize) {
            o.kept.insert(k);
        }
    }
    o
}

pub fn prove(m: &Module, before: &Function, after: &Function) -> Result<(), String> {
    prove_with(m, before, after, slot_map(before, after), true)
}

pub fn prove_same_slots(m: &Module, before: &Function, after: &Function) -> Result<(), String> {
    if before.slots.raw != after.slots.raw {
        return Err("the slots differ".into());
    }
    prove_with(m, before, after, (0..before.slots.len() as u32).collect(), false)
}

fn demands_no_more(a: &Sig, b: &Sig) -> bool {
    let less = |(p, q): (&Param, &Param)| p.ty == q.ty && q.flags & !p.flags == 0 && (p.flags ^ q.flags) & Param::CTX == 0 && q.align_log2 <= p.align_log2 && q.deref <= p.deref;
    a.rets == b.rets && a.errs == b.errs && a.params.len() == b.params.len() && a.params.iter().zip(&b.params).all(less)
}

fn prove_with(m: &Module, before: &Function, after: &Function, map: Vec<u32>, same_blocks: bool) -> Result<(), String> {
    if before.attrs != after.attrs || !demands_no_more(&before.sig, &after.sig) {
        return Err("the function promises something else".into());
    }
    let size = |f: &Function| f.blocks.iter().map(|b| b.insts.len() + 1).sum::<usize>();
    if size(before).max(size(after)) > 6000 {
        return Err("the function is too large".into());
    }
    let attempt = move |patience: u64, gave_up: &mut bool| {
        let mut strays = Strays::default();
        loop {
            let mut p = Prover::new(m, before, after, (headers(before), headers(after)), map.clone());
            p.same_blocks = same_blocks;
            if [&p.a, &p.b].into_iter().any(|s| redefines(s.f, &s.cuts, &s.live)) {
                return Err("a value is defined again between two loop heads".into());
            }
            p.e.t.objects.strays = strays.clone();
            p.e.patience = patience;
            let done = p.run();
            *gave_up = p.e.gave_up;
            if p.e.t.objects.strays == strays {
                return done;
            }
            strays = std::mem::take(&mut p.e.t.objects.strays);
        }
    };
    let run = move || {
        let mut gave_up = false;
        let done = attempt(PATIENCE[0], &mut gave_up);
        if done.is_err() && gave_up { attempt(PATIENCE[1], &mut gave_up) } else { done }
    };
    let done = dream_base::stack::on_a_thread("prover", 256 << 20, || catch_unwind(AssertUnwindSafe(|| dream_base::alloc::on_a_heap_that_stays(run))));
    done.unwrap_or_else(|e| {
        let text = e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()));
        Err(format!("the prover panicked: {}", text.unwrap_or_default()))
    })
}

fn claims_less(s: Op, t: Op, given: usize, left: usize) -> bool {
    let (Op::Effect(Eff::Masked(mut a)), Op::Effect(Eff::Masked(mut b))) = (s, t) else { return false };
    let own = 3 + matches!(a, Inst::MaskStore(..)) as usize;
    let (Inst::MaskLoad(.., m) | Inst::MaskStore(.., m), Inst::MaskLoad(.., n) | Inst::MaskStore(.., n)) = (&mut a, &mut b) else { return false };
    let claims = |m: &Mem| m.flags ^ Mem::AHEAD;
    let less = n.align_log2 <= m.align_log2 && claims(n) & !claims(m) == 0 && (left == given || left == own);
    *n = *m;
    less && a == b
}

impl<'a> Prover<'a> {
    fn new(m: &'a Module, before: &'a Function, after: &'a Function, cuts: (BitSet, BitSet), map: Vec<u32>) -> Self {
        let mut e = Engine::default();
        e.t.objects = objects(m, before, after, &map);
        let side = |f: &'a Function, first, slots, cuts| Side { m, f, first, slots, cuts, live: liveness(f), leaves_slots: escaping(f).slots.iter().next().is_some() };
        let own = (0..before.slots.len() as u32).collect();
        Prover { e, a: side(before, true, own, cuts.0), b: side(after, false, map, cuts.1), pairs: vec![], memo: FxHashMap::default(), walks: 0, fresh: 0, errors: 0, same_blocks: true }
    }

    fn run(&mut self) -> Result<(), String> {
        let f = self.a.f;
        let memory = self.e.t.intern(Op::MemInit, MEM, &[]);
        let mut facts = vec![];
        let mut args = vec![];
        for (k, p) in f.sig.params.iter().enumerate() {
            let v = self.e.t.intern(Op::Param(k as u32), plain(p.ty), &[]);
            if p.ty.is_ptr() {
                self.e.t.pointers.insert(v);
                if p.deref > 0 {
                    let access = Access::new(p.align_log2, false, p.has(Param::NOALIAS | Param::READONLY));
                    facts.push((self.e.t.valid(v, p.deref as u64, access), true));
                }
                if p.has(Param::NONNULL) {
                    let z = self.e.t.int(Type::I64, 0);
                    facts.push((self.e.t.eq(v, z), false));
                }
            }
            args.push(v);
        }
        let classes: Vec<Class> = args.iter().map(|v| Class { val: *v, first: *v, symbol: None, templated: true, widened: false, stride: Stride::Irregular }).collect();
        let n = args.len();
        self.pairs.push(Pair {
            still: None,
            cut: (Function::ENTRY, Function::ENTRY),
            counts: (n, n),
            of: (0..n).chain(0..n).collect(),
            classes,
            cells: vec![],
            differing: vec![],
            exact: true,
            loose: FxHashSet::default(),
            version: 0,
            memory: (memory, memory),
            facts,
            parent: usize::MAX,
            sources: FxHashSet::default(),
            alive: true,
            queued: true,
            enriched: true,
        });
        let mut rounds = 0;
        let mut failure: Option<String> = None;
        let mut first: Vec<usize> = vec![];
        while let Some(p) = std::iter::from_fn(|| first.pop()).chain((0..self.pairs.len()).rev()).find(|p| self.pairs[*p].alive && self.pairs[*p].queued) {
            rounds += 1;
            if rounds > 120 || self.e.exhausted() || self.pairs.len() > 60 {
                let why = if self.e.exhausted() { "the search budget ran out" } else { "too many places to compare" };
                return Err(failure.unwrap_or(why.into()));
            }
            self.pairs[p].queued = false;
            match self.visit(p) {
                Ok(()) => {}
                Err(Stop::Changed) => self.requeue(p),
                Err(Stop::Fail(why)) => {
                    let known: Vec<usize> = self.pairs.iter().map(|q| q.facts.len()).collect();
                    if !self.enrich() {
                        return Err(why);
                    }
                    let guessed = |k: &usize| self.pairs[*k].alive && self.pairs[*k].facts.len() > known[*k];
                    first = (0..self.pairs.len()).filter(guessed).flat_map(|k| self.pairs[k].sources.iter().copied()).filter(|s| !guessed(s)).collect();
                    failure = Some(why);
                    self.requeue(p);
                }
            }
        }
        Ok(())
    }

    fn requeue(&mut self, p: usize) {
        self.pairs[p].queued = true;
        let children: Vec<usize> = (0..self.pairs.len()).filter(|c| self.pairs[*c].alive && self.pairs[*c].parent == p).collect();
        for c in children {
            self.pairs[c].alive = false;
            self.requeue_sources(c);
            self.requeue(c);
            self.pairs[c].queued = false;
        }
    }

    fn requeue_sources(&mut self, p: usize) {
        let sources: Vec<usize> = self.pairs[p].sources.iter().copied().collect();
        for s in sources {
            self.pairs[s].queued = true;
        }
    }

    fn bases(&mut self, p: usize) -> (T, T) {
        let q = &self.pairs[p];
        let (k, loose) = (4 * q.version, q.loose.clone());
        let mut base = |k: u32| self.e.t.intern(Op::MuMem(p as u32, k), MEM, &[]);
        let (x, y) = (base(k), base(k + 1));
        if loose.is_empty() {
            return (x, x);
        }
        let z = base(k + 2);
        self.e.t.objects.loose.insert(y, loose.clone());
        self.e.t.objects.loose.insert(z, loose);
        (y, z)
    }
    fn loosen(&mut self, p: usize, slot: u32) {
        let q = &mut self.pairs[p];
        q.loose.insert(slot);
        q.version += 1;
    }

    fn cell_memory(&mut self, base: T, p: usize, side: bool) -> T {
        let q = &self.pairs[p];
        let from = q.counts.0 + q.counts.1 + if side { 0 } else { q.cells.len() };
        let list: Vec<(T, T, Type)> = q.cells.iter().enumerate().map(|(k, (a, ty))| (*a, q.classes[q.of[from + k]].val, *ty)).collect();
        list.into_iter().fold(base, |m, (a, v, _)| self.e.t.store(m, a, v))
    }

    fn visit(&mut self, p: usize) -> Result<(), Stop> {
        let q = &self.pairs[p];
        let (na, nb) = q.counts;
        let vals = |r: std::ops::Range<usize>| r.map(|k| q.classes[q.of[k]].val).collect::<Vec<T>>();
        let (va, vb) = (vals(0..na), vals(na..na + nb));
        let (cut, exact, memory, still) = (q.cut, q.exact, q.memory, q.still.clone());
        let (ma, mb) = if exact {
            memory
        } else {
            let (x, y) = self.bases(p);
            (self.cell_memory(x, p, true), self.cell_memory(y, p, false))
        };
        let mut equal_upto = None;
        let (a, b) = match still {
            Some(s) => {
                let (from, vb) = (vb[nb - 1], &vb[..nb - 1]);
                let (r, upto) = (s.whole, self.reached(&s, vb, s.whole.to));
                let mem = self.e.t.intern(Op::Partway(p as u32), MEM, &[r.below, r.to, r.from, r.len, from, upto]);
                let mem = if s.compares.is_some() { memory.1 } else { mem };
                equal_upto = s.compares.map(|_| (r, upto));
                (s.a, eval(&mut self.b, &mut self.e.t, &mut self.e.g, cut.1, vb, mem))
            }
            None => (eval(&mut self.a, &mut self.e.t, &mut self.e.g, cut.0, &va, ma), eval(&mut self.b, &mut self.e.t, &mut self.e.g, cut.1, &vb, mb)),
        };
        let mut c = Ctx::default();
        for (t, v) in self.pairs[p].facts.clone() {
            match self.e.assume(&c, t, v) {
                Ok(n) => c = n,
                Err(_) => return Ok(()),
            }
        }
        if let Some((r, upto)) = equal_upto {
            for t in self.compared(&r, upto) {
                match self.e.assume(&c, t, true) {
                    Ok(n) => c = n,
                    Err(_) => return Ok(()),
                }
            }
        }
        self.memo.clear();
        self.errors = 0;
        self.walk(p, a, b, &mut c).map(|_| ())
    }

    fn remember(&mut self, a: N, b: N, c: &Ctx, m: Mask) {
        let used = c.facts.iter().enumerate().filter(|(i, _)| m.has(*i)).map(|(_, f)| (f.term, f.val)).collect();
        let list = self.memo.entry((a, b)).or_default();
        if list.len() < 6 {
            list.push(used);
        }
    }
    fn recall(&mut self, a: N, b: N, c: &mut Ctx) -> Option<Mask> {
        for used in self.memo.get(&(a, b))?.clone() {
            let mut m = Some(Mask::default());
            for (t, v) in used {
                let (r, n) = self.e.rewrite(c, t);
                m = m.filter(|_| self.e.t.as_int(r) == Some(v as u64)).map(|m| m.or(n));
                if m.is_none() {
                    break;
                }
            }
            if m.is_some() {
                return m;
            }
        }
        None
    }

    fn walk(&mut self, p: usize, a: N, b: N, c: &mut Ctx) -> Result<Mask, Stop> {
        if let Some(m) = self.recall(a, b, c) {
            return Ok(m);
        }
        let m = self.compare(p, a, b, c)?;
        self.remember(a, b, c, m);
        Ok(m)
    }

    fn settle(&mut self, n: N, c: &mut Ctx) -> (N, Mask) {
        let mut n = n;
        let mut m = Mask::default();
        while let Out::If(q, t, e) = self.e.g.nodes[n as usize] {
            let (r, k) = self.e.rewrite(c, q);
            let Some(v) = self.e.t.as_int(r) else { break };
            m = m.or(k);
            n = if v == 1 { t } else { e };
        }
        (n, m)
    }

    fn split(&mut self, p: usize, on: T, c: &Ctx, then: (N, N), els: (N, N)) -> Result<Mask, Stop> {
        self.split_both(p, (on, None), c, then, els)
    }
    fn split_both(&mut self, p: usize, (on, same): (T, Option<T>), c: &Ctx, then: (N, N), els: (N, N)) -> Result<Mask, Stop> {
        let mut total = Mask::default();
        let mut failed = None;
        for (v, (a, b)) in [(true, then), (false, els)] {
            let i = c.facts.len();
            let known = self.e.assume(c, on, v);
            let known = match (known, same) {
                (Ok(n), Some(t)) => {
                    let of = n.facts[i].deps;
                    self.e.assume(&n, t, v).map_err(|m| if m.has(i) { m.or(of) } else { m }.without(i + 1))
                }
                (known, _) => known,
            };
            match known {
                Err(m) => total = total.or(m.without(i)),
                Ok(mut n) => match self.walk(p, a, b, &mut n) {
                    Ok(m) => {
                        let m = (i..n.facts.len().min(i + 2)).rev().fold(m, |m, k| if m.has(k) { m.without(k).or(n.facts[k].deps.without(k)) } else { m });
                        total = total.or(m.without(i));
                    }
                    Err(Stop::Changed) => return Err(Stop::Changed),
                    Err(e) => {
                        self.errors += 1;
                        if self.errors > 40 {
                            return Err(e);
                        }
                        failed = failed.or(Some(e));
                    }
                },
            }
        }
        failed.map_or(Ok(total), Err)
    }

    fn step(&mut self, first: bool, n: N, c: &mut Ctx) -> Option<N> {
        let Out::Goto(b, v, m) = self.e.g.nodes[n as usize].clone() else { return None };
        if c.steps >= 70 || self.e.exhausted() {
            return None;
        }
        c.steps += 1;
        self.e.work += 2000;
        let side = if first { &mut self.a } else { &mut self.b };
        Some(eval(side, &mut self.e.t, &mut self.e.g, b, &v, m))
    }

    fn compare(&mut self, p: usize, a: N, b: N, c: &mut Ctx) -> Result<Mask, Stop> {
        self.walks += 1;
        if self.walks > 20_000 {
            return Err(Stop::Fail("too many ways".into()));
        }
        if self.e.exhausted() {
            return Err(Stop::Fail("the search budget ran out".into()));
        }
        let ((a, ma), (b, mb)) = (self.settle(a, c), self.settle(b, c));
        let m = ma.or(mb);
        let (x, y) = (self.e.g.nodes[a as usize].clone(), self.e.g.nodes[b as usize].clone());
        self.compare_nodes(p, (a, x), (b, y), c).map(|n| m.or(n))
    }

    fn compare_nodes(&mut self, p: usize, (a, x): (N, Out), (b, y): (N, Out), c: &mut Ctx) -> Result<Mask, Stop> {
        let ub = |s: &Self, n: N| s.e.g.nodes[n as usize] == Out::Ub;
        match (&x, &y) {
            (Out::Ub, _) => return Ok(Mask::default()),
            (Out::If(q, t, e), Out::If(r, u, f)) => {
                let ((x, m), (y, n)) = (self.e.rewrite(c, *q), self.e.rewrite(c, *r));
                let deps = if q == r { Mask::default() } else { m.or(n) };
                if x != y && (ub(self, *u) || ub(self, *f)) {
                    let (need, next) = if ub(self, *f) { (*r, *u) } else { (self.e.t.not(*r), *f) };
                    if let Some(m) = self.e.evident(c, need) {
                        return self.walk(p, a, next, c).map(|n| m.or(n));
                    }
                }
                if x != y && self.e.reads_alike(x, y) {
                    if let Ok(m) = self.e.same(c, x, y) {
                        return self.split_both(p, (*q, Some(y)), c, (*t, *u), (*e, *f)).map(|n| n.or(m).or(deps));
                    }
                }
                return if x == y { self.split(p, *q, c, (*t, *u), (*e, *f)).map(|m| m.or(deps)) } else { self.split(p, *q, c, (*t, b), (*e, b)) };
            }
            (Out::If(q, t, e), _) => return self.split(p, *q, c, (*t, b), (*e, b)),
            (Out::Goto(..), Out::Goto(..)) => return self.meet(p, a, b, c),
            (Out::Goto(..), y) if !matches!(y, Out::If(_, u, f) if !ub(self, *u) && !ub(self, *f)) => {
                if let Out::If(r, u, f) = *y {
                    let (need, next) = if ub(self, f) { (r, u) } else { (self.e.t.not(r), f) };
                    if let Some(m) = self.e.prove(c, need) {
                        return self.walk(p, a, next, c).map(|n| m.or(n));
                    }
                }
                if let Some(a) = self.step(true, a, c) {
                    return self.walk(p, a, b, c);
                }
            }
            (_, Out::If(r, u, f)) => {
                if let Some(m) = self.e.prove(c, *r) {
                    return self.walk(p, a, *u, c).map(|n| m.or(n));
                }
                let no = self.e.t.not(*r);
                if let Some(m) = self.e.prove(c, no) {
                    return self.walk(p, a, *f, c).map(|n| m.or(n));
                }
                if ub(self, *u) || ub(self, *f) {
                    return self.dead(c, format!("the result needs {} to hold", self.e.t.show(*r, 5)));
                }
                return self.split(p, *r, c, (a, *u), (a, *f));
            }
            (_, Out::Goto(..)) => {
                if let Some(done) = self.lag(p, a, b, c) {
                    return done;
                }
                if let Some(done) = self.lag_comparing(p, a, b, c) {
                    return done;
                }
                if let Some(b) = self.step(false, b, c) {
                    return self.walk(p, a, b, c);
                }
            }
            (Out::Trap(s), Out::Trap(t)) if s == t => return Ok(Mask::default()),
            (Out::Ret(v, m), Out::Ret(w, n)) | (Out::Fail(v, m), Out::Fail(w, n)) => {
                let mut total = Mask::default();
                for (v, w) in v.iter().zip(w.iter()) {
                    match self.e.equal(c, *v, *w) {
                        Ok(m) => total = total.or(m),
                        Err(e) => return self.dead(c, format!("a result changed, {}", e.why)),
                    }
                }
                return match self.e.same_memory(c, *m, *n, &Excluded { at_exit: true, ignored: Slots::Private, differing: &[] }) {
                    Ok(m) => Ok(total.or(m)),
                    Err(e) => self.dead(c, format!("at the end, {}", e.why)),
                };
            }
            (Out::Do(s, m, k), Out::Do(t, n, l)) => return self.effects(p, (*s, *m, *k), (*t, *n, *l), c),
            _ => {}
        }
        self.dead(c, format!("{} became {}", self.describe(&x), self.describe(&y)))
    }
    fn describe(&self, o: &Out) -> String {
        match o {
            Out::Do(e, ..) => format!("{:?}", self.e.t.op(*e)),
            Out::Goto(b, ..) => format!("entering {b}"),
            Out::Ret(..) => "a return".into(),
            Out::Fail(..) => "a failure".into(),
            o => format!("{o:?}"),
        }
    }
    fn dead(&mut self, c: &Ctx, why: String) -> Result<Mask, Stop> {
        self.e.infeasible(c).ok_or(Stop::Fail(why))
    }

    fn effects(&mut self, p: usize, (s, m, k): (T, T, N), (t, n, l): (T, T, N), c: &mut Ctx) -> Result<Mask, Stop> {
        let (os, ot) = (self.e.t.op(s), self.e.t.op(t));
        let (x, y) = (self.e.t.args(s).to_vec(), self.e.t.args(t).to_vec());
        if (os != ot || x.len() != y.len()) && !claims_less(os, ot, x.len(), y.len()) {
            return self.dead(c, format!("the effect {os:?} became {ot:?}"));
        }
        let mut total = Mask::default();
        for (x, y) in x.iter().zip(&y).skip(1) {
            match self.e.equal(c, *x, *y) {
                Ok(m) => total = total.or(m),
                Err(e) => return self.dead(c, format!("an argument of {os:?} changed, {}", e.why)),
            }
        }
        let touches = matches!(os, Op::Effect(e) if e.touches_memory());
        if touches || matches!(os, Op::Effect(Eff::VolatileLoad(_))) {
            match self.e.same_memory(c, m, n, &Excluded { at_exit: false, ignored: Slots::Private, differing: &[] }) {
                Ok(m) => total = total.or(m),
                Err(e) => return self.dead(c, format!("at {os:?}, {}", e.why)),
            }
        }
        if s != t {
            self.e.replace(c, s, t, total);
        }
        let mut next = if touches { self.e.forget_validity(c) } else { c.clone() };
        self.walk(p, k, l, &mut next).map(|m| total.or(m))
    }

    fn meet(&mut self, p: usize, a: N, b: N, c: &mut Ctx) -> Result<Mask, Stop> {
        let (Out::Goto(x, va, ma), Out::Goto(y, vb, mb)) = (self.e.g.nodes[a as usize].clone(), self.e.g.nodes[b as usize].clone()) else { unreachable!() };
        let known = self.pairs.iter().position(|q| q.alive && q.still.is_none() && q.cut == (x, y) && q.parent != usize::MAX);
        if known.is_none() && x != y && self.same_blocks {
            let gone = |s: &Side, b: Block| (b.0 as usize) >= s.f.blocks.len() || !s.cuts.contains(b.0 as usize);
            let (ga, gb) = (gone(&self.b, x), gone(&self.a, y));
            if ga && !gb {
                if let Some(a) = self.step(true, a, c) {
                    return self.walk(p, a, b, c);
                }
            }
            if gb && !ga {
                if let Some(b) = self.step(false, b, c) {
                    return self.walk(p, a, b, c);
                }
            }
        }
        match known {
            Some(q) => self.arrive(p, q, (&va, ma), (&vb, mb), c),
            None => self.open(p, (x, y), (&va, ma), (&vb, mb), c),
        }
    }

    fn reached(&mut self, s: &Still, vb: &[T], to: T) -> T {
        self.e.t.lin(Type::I64, s.plus, s.parts.iter().map(|(k, n)| (vb[*k], *n)).chain([(to, u64::MAX)]))
    }
    fn any_values(&mut self, vb: &[T]) -> Vec<T> {
        (0..vb.len())
            .map(|k| {
                if self.e.t.as_int(vb[k]).is_some() {
                    return vb[k];
                }
                let s = self.e.t.intern(Op::Mu(u32::MAX, k as u32), self.e.t.ty(vb[k]), &[]);
                if self.e.t.pointers.contains(&vb[k]) {
                    self.e.t.pointers.insert(s);
                }
                s
            })
            .collect()
    }
    fn writes_on(&mut self, y: Block, vb: &[T]) -> Option<(Vec<(usize, u64)>, u64)> {
        let vars = self.any_values(vb);
        let base = self.e.t.intern(Op::MuMem(u32::MAX, 0), MEM, &[]);
        let mut stack = vec![eval(&mut self.b, &mut self.e.t, &mut self.e.g, y, &vars, base)];
        let mut seen = FxHashSet::default();
        let mut found: Vec<(Vec<(usize, u64)>, u64)> = vec![];
        while let Some(n) = stack.pop() {
            if !seen.insert(n) {
                continue;
            }
            match self.e.g.nodes[n as usize].clone() {
                Out::If(_, a, b) => stack.extend([a, b]),
                Out::Goto(b, next, mem) if b == y => {
                    for w in self.e.t.writes(mem).0 {
                        let (plus, parts) = self.e.t.split(w.addr);
                        let Some(parts) = parts.iter().map(|(t, n)| Some((vars.iter().position(|v| v == t)?, *n))).collect::<Option<Vec<_>>>() else { continue };
                        let by = self.e.t.lin(Type::I64, 0, parts.iter().flat_map(|(k, n)| [(next[*k], *n), (vars[*k], n.wrapping_neg())]));
                        if self.e.t.as_int(by).is_none_or(|by| by as i64 <= 0) {
                            continue;
                        }
                        match found.iter_mut().find(|f| f.0 == parts) {
                            Some(f) => f.1 = (f.1 as i64).min(plus as i64) as u64,
                            None => found.push((parts, plus)),
                        }
                    }
                }
                _ => {}
            }
        }
        found.into_iter().next()
    }
    fn leads_to(&self, from: Block, to: Block) -> bool {
        let f = self.b.f;
        let mut seen = BitSet::new(f.blocks.len());
        let mut stack = vec![from];
        let mut found = false;
        while let Some(b) = stack.pop() {
            f.successors(b, |t| {
                found |= t.block == to;
                if seen.insert(t.block.0 as usize) {
                    stack.push(t.block);
                }
            });
            if found {
                return true;
            }
        }
        false
    }
    fn lag(&mut self, p: usize, a: N, b: N, c: &mut Ctx) -> Option<Result<Mask, Stop>> {
        let Out::Goto(y, vb, mb) = self.e.g.nodes[b as usize].clone() else { return None };
        let (Out::Ret(_, ma) | Out::Fail(_, ma) | Out::Do(_, ma, _)) = self.e.g.nodes[a as usize] else { return None };
        let raw = self.e.region(ma)?;
        let known = self.pairs.iter().position(|q| q.alive && q.cut.1 == y && q.still.as_ref().is_some_and(|s| s.a == a && s.compares.is_none()));
        let still = match known {
            Some(q) => self.pairs[q].still.clone()?,
            None => {
                let (parts, plus) = self.writes_on(y, &vb)?;
                Still { a, whole: raw, parts, plus, compares: None }
            }
        };
        let ((ma, m), (mb, n)) = (self.e.rewrite(c, ma), self.e.rewrite(c, mb));
        let mut used = m.or(n);
        let whole = self.e.region(ma)?;
        let upto = self.reached(&still, &vb, raw.to);
        let last = |s: &Self, q: usize| s.pairs[q].classes[*s.pairs[q].of.last().unwrap()].val;
        let mut froms = vec![];
        if known == Some(p) {
            let vals: Vec<T> = self.pairs[p].of.iter().map(|k| self.pairs[p].classes[*k].val).collect();
            let before = self.reached(&still, &vals[..vals.len() - 1], raw.to);
            let grows = self.e.t.ult(before, upto);
            let Some(m) = self.e.prove(c, grows) else { return Some(self.dead(c, format!("nobody says that more is written each time {y} is entered"))) };
            used = used.or(m);
            froms.push(last(self, p));
        } else {
            if self.pairs[p].still.is_some() && self.leads_to(y, self.pairs[p].cut.1) {
                return None;
            }
            if let Some(q) = known {
                let l = last(self, q);
                if !self.belongs(l, q) {
                    froms.push(l);
                }
            }
            froms.push(self.e.t.int(Type::I64, 0));
            if self.pairs[p].still.is_some() {
                froms.push(last(self, p));
            }
            froms.push(upto);
        }
        let mut why = None;
        for from in froms {
            let (l, k) = (self.e.rewrite(c, from), self.e.rewrite(c, upto));
            match self.e.filled(c, &whole, mb, (l.0, k.0), None) {
                Ok(m) => {
                    used = used.or(m).or(l.1).or(k.1);
                    let vb: Vec<T> = vb.iter().copied().chain([from]).collect();
                    return Some(match known {
                        Some(q) => self.arrive(p, q, (&[], ma), (&vb, mb), c).map(|m| m.or(used)),
                        None => self.follow_on(p, still, (y, vb), c),
                    });
                }
                Err(e) => why = Some(e.why),
            }
        }
        Some(self.dead(c, format!("on entering {y} while {} waits, {}", self.describe(&self.e.g.nodes[a as usize]), why.unwrap_or_default())))
    }
    fn compared(&mut self, r: &Region, upto: T) -> [T; 2] {
        let beyond = self.e.t.ult(r.len, upto);
        [self.e.t.not(beyond), self.e.t.compare_memory(true, r.below, r.to, r.from, upto)]
    }
    fn lag_comparing(&mut self, p: usize, a: N, b: N, c: &mut Ctx) -> Option<Result<Mask, Stop>> {
        let Out::Goto(y, vb, mb) = self.e.g.nodes[b as usize].clone() else { return None };
        let Out::Ret(results, ma) = self.e.g.nodes[a as usize].clone() else { return None };
        let known = self.pairs.iter().position(|q| q.alive && q.cut.1 == y && q.still.as_ref().is_some_and(|s| s.a == a && s.compares.is_some()));
        let still = match known {
            Some(q) => self.pairs[q].still.clone()?,
            None => {
                let of = *results.iter().find(|t| self.e.t.op(**t) == Op::MemFn(true))?;
                let args = self.e.t.args(of).to_vec();
                if self.e.t.as_int(args[3]).is_some() {
                    return None;
                }
                let (parts, plus) = self.reads_on(y, &vb, args[1], c)?;
                Still { a, whole: Region { below: args[0], to: args[1], from: args[2], len: args[3], copies: false }, parts, plus, compares: Some(ma) }
            }
        };
        let ((ma, m), (mb, n)) = (self.e.rewrite(c, ma), self.e.rewrite(c, mb));
        let mut used = m.or(n);
        match self.e.same_memory(c, ma, mb, &Excluded { at_exit: false, ignored: Slots::None, differing: &[] }) {
            Ok(m) => used = used.or(m),
            Err(e) => return Some(self.dead(c, format!("on entering {y} while bytes are compared, {}", e.why))),
        }
        let upto = self.reached(&still, &vb, still.whole.to);
        if known == Some(p) {
            let vals: Vec<T> = self.pairs[p].of.iter().map(|k| self.pairs[p].classes[*k].val).collect();
            let before = self.reached(&still, &vals[..vals.len() - 1], still.whole.to);
            let grows = self.e.t.ult(before, upto);
            let Some(m) = self.e.prove(c, grows) else { return Some(self.dead(c, format!("nobody says that more is compared each time {y} is entered"))) };
            used = used.or(m);
        } else if self.pairs[p].still.is_some() && self.leads_to(y, self.pairs[p].cut.1) {
            return None;
        }
        let Some(m) = self.e.lies_within(c, upto, 0, still.whole.len) else { return Some(self.dead(c, format!("nobody says that no more is compared than there is when {y} is entered"))) };
        used = used.or(m);
        let (same, yes) = (self.compared(&still.whole, upto)[1], self.e.t.bool(true));
        match self.e.equal(c, same, yes) {
            Ok(m) => used = used.or(m),
            Err(e) => return Some(self.dead(c, format!("on entering {y} while bytes are compared, {}", e.why))),
        }
        let vb: Vec<T> = vb.iter().copied().chain([self.e.t.int(Type::I64, 0)]).collect();
        Some(match known {
            Some(q) => self.arrive(p, q, (&[], ma), (&vb, mb), c).map(|m| m.or(used)),
            None => self.follow_on(p, still, (y, vb), c),
        })
    }
    fn turns(&mut self, y: Block, vars: &[T]) -> (Vec<T>, Vec<Box<[T]>>) {
        let base = self.e.t.intern(Op::MuMem(u32::MAX, 0), MEM, &[]);
        let mut stack = vec![eval(&mut self.b, &mut self.e.t, &mut self.e.g, y, vars, base)];
        let mut seen = FxHashSet::default();
        let (mut conditions, mut nexts) = (vec![], vec![]);
        while let Some(n) = stack.pop() {
            if !seen.insert(n) {
                continue;
            }
            match self.e.g.nodes[n as usize].clone() {
                Out::If(q, a, b) => {
                    conditions.push(q);
                    stack.extend([a, b]);
                }
                Out::Goto(b, next, _) if b == y => nexts.push(next),
                _ => {}
            }
        }
        (conditions, nexts)
    }
    fn reads_on(&mut self, y: Block, vb: &[T], to: T, c: &mut Ctx) -> Option<(Vec<(usize, u64)>, u64)> {
        let mut vars = self.any_values(vb);
        for next in self.turns(y, &vars).1 {
            for k in (0..vb.len()).filter(|k| next[*k] != vars[*k] && self.e.t.as_int(vars[*k]).is_some()).collect::<Vec<_>>() {
                vars[k] = self.e.t.intern(Op::Mu(u32::MAX, k as u32), self.e.t.ty(vb[k]), &[]);
            }
        }
        let (mut conditions, nexts) = self.turns(y, &vars);
        let mut found: Vec<(Vec<(usize, u64)>, u64)> = vec![];
        let mut seen = FxHashSet::default();
        while let Some(t) = conditions.pop() {
            if !seen.insert(t) {
                continue;
            }
            conditions.extend(self.e.t.args(t).to_vec());
            if self.e.t.op(t) != Op::Load {
                continue;
            }
            let (plus, parts) = self.e.t.split(self.e.t.arg(t, 1));
            let Some(parts) = parts.iter().map(|(t, n)| Some((vars.iter().position(|v| v == t)?, *n))).collect::<Option<Vec<_>>>() else { continue };
            let grows = nexts.iter().all(|next| {
                let by = self.e.t.lin(Type::I64, 0, parts.iter().flat_map(|(k, n)| [(next[*k], *n), (vars[*k], n.wrapping_neg())]));
                self.e.t.as_int(by).is_some_and(|by| by as i64 > 0)
            });
            if !grows {
                continue;
            }
            match found.iter_mut().find(|f| f.0 == parts) {
                Some(f) => f.1 = (f.1 as i64).min(plus as i64) as u64,
                None => found.push((parts, plus)),
            }
        }
        found.into_iter().find(|(parts, plus)| {
            let first = self.e.t.lin(Type::I64, *plus, parts.iter().map(|(k, n)| (vb[*k], *n)).chain([(to, u64::MAX)]));
            let first = self.e.rewrite(c, first).0;
            self.e.t.as_int(first) == Some(0)
        })
    }
    fn follow_on(&mut self, p: usize, still: Still, (y, vb): (Block, Vec<T>), c: &mut Ctx) -> Result<Mask, Stop> {
        let at = self.pairs[p].cut.0;
        let below = still.compares.unwrap_or(still.whole.below);
        self.begin(p, (at, y), (&[], below), (&vb, below), c);
        self.pairs.last_mut().unwrap().still = Some(still);
        Ok(self.everything(c))
    }

    fn open(&mut self, p: usize, cut: (Block, Block), (va, ma): (&[T], T), (vb, mb): (&[T], T), c: &mut Ctx) -> Result<Mask, Stop> {
        if let Err(e) = self.e.same_memory(c, ma, mb, &Excluded { at_exit: false, ignored: Slots::Private, differing: &[] }) {
            return self.dead(c, format!("on entering {}, {}", cut.0, e.why));
        }
        let (ma, mb) = (self.e.rewrite(c, ma).0, self.e.rewrite(c, mb).0);
        self.begin(p, cut, (va, ma), (vb, mb), c);
        Ok(self.everything(c))
    }
    fn begin(&mut self, p: usize, cut: (Block, Block), (va, ma): (&[T], T), (vb, mb): (&[T], T), c: &mut Ctx) {
        let mut classes: Vec<Class> = vec![];
        let mut of = vec![];
        for v in va.iter().chain(vb) {
            let v = self.e.rewrite(c, *v).0;
            let k = classes.iter().position(|k| k.val == v).unwrap_or_else(|| {
                classes.push(Class { val: v, first: v, symbol: None, templated: false, widened: false, stride: Stride::Unseen });
                classes.len() - 1
            });
            of.push(k);
        }
        let facts = c.facts.iter().map(|f| (f.term, f.val)).filter(|f| self.e.t.as_int(f.0).is_none()).collect();
        self.pairs.push(Pair {
            still: None,
            cut,
            counts: (va.len(), vb.len()),
            of,
            classes,
            cells: vec![],
            differing: vec![],
            exact: true,
            loose: FxHashSet::default(),
            version: 0,
            memory: (ma, mb),
            facts,
            parent: p,
            sources: [p].into_iter().collect(),
            alive: true,
            queued: true,
            enriched: false,
        });
    }
    fn everything(&self, c: &Ctx) -> Mask {
        (0..c.facts.len()).fold(Mask::default(), |m, i| m.or(Mask::one(i)))
    }

    fn belongs(&self, t: T, p: usize) -> bool {
        self.e.mentions(t, u64::MAX, &mut |x| matches!(self.e.t.op(x), Op::Mu(q, _) | Op::MuMem(q, _) | Op::Partway(q) if q == p as u32))
    }
    fn substitute(&mut self, t: T, map: &FxHashMap<T, T>, memo: &mut FxHashMap<T, T>) -> T {
        if let Some(r) = map.get(&t).or_else(|| memo.get(&t)) {
            return *r;
        }
        let args = self.e.t.args(t).to_vec();
        let new: Vec<T> = args.iter().map(|a| self.substitute(*a, map, memo)).collect();
        let r = if new == args { t } else { self.e.t.rebuild(t, &new) };
        memo.insert(t, r);
        r
    }

    fn symbol(&mut self, p: usize, like: T, pointer: bool) -> T {
        self.fresh += 1;
        let s = self.e.t.intern(Op::Mu(p as u32, self.fresh), self.e.t.ty(like), &[]);
        if pointer {
            self.e.t.pointers.insert(s);
        }
        if self.e.t.doubtful(like) {
            self.e.t.soften(s);
        }
        if self.e.t.is_open(like) {
            self.e.t.open(s);
        }
        s
    }
    fn is_pointer(&self, p: usize, class: usize) -> bool {
        let q = &self.pairs[p];
        let (na, nb) = q.counts;
        let vars = [(&self.a, q.cut.0, 0, na), (&self.b, q.cut.1, na, nb)];
        vars.iter().any(|(s, b, from, n)| s.vars(*b).iter().take(*n).enumerate().any(|(k, v)| q.of[from + k] == class && s.f.ty(*v).is_ptr()))
            || q.cells.iter().enumerate().any(|(k, (_, ty))| ty.is_ptr() && (q.of[na + nb + k] == class || q.of[na + nb + q.cells.len() + k] == class))
    }

    fn add_cells(&mut self, p: usize, cells: &[(T, Type)]) {
        for (at, ty) in cells {
            if self.pairs[p].cells.iter().any(|c| c.0 == *at && c.1.bytes() >= ty.bytes()) {
                continue;
            }
            let (fa, fb) = self.pairs[p].memory;
            let (x, y) = (self.e.t.load(fa, *at, *ty), self.e.t.load(fb, *at, *ty));
            let q = &mut self.pairs[p];
            let n = q.cells.len();
            let fixed = q.counts.0 + q.counts.1;
            q.cells.push((*at, *ty));
            for (v, place) in [(x, fixed + n), (y, fixed + 2 * n + 1)] {
                let k = q.class_of(v);
                q.of.insert(place, k);
            }
        }
    }
    fn carry_bytes(&mut self, p: usize, cell: usize) {
        let (at, ty) = self.pairs[p].cells[cell];
        let ty = if ty.is_vector() { Type::I8.vec(ty.lanes()) } else { Type::I8 };
        let (fa, fb) = self.pairs[p].memory;
        let (x, y) = (self.e.t.load(fa, at, ty), self.e.t.load(fb, at, ty));
        let q = &mut self.pairs[p];
        q.cells[cell].1 = ty;
        let from = q.counts.0 + q.counts.1 + cell;
        for (v, place) in [(x, from), (y, from + q.cells.len())] {
            q.of[place] = q.class_of(v);
        }
    }
    fn holds_truths(&mut self, c: &mut Ctx, mem: T, (at, ty): (T, Type), first: bool) -> Option<Mask> {
        (0..ty.lanes()).try_fold(Mask::default(), |m, k| {
            let byte = self.e.t.byte_of(mem, at, k);
            if first && self.e.t.uninitialized(byte) {
                return Some(m);
            }
            let truth = self.e.t.is_truth(byte);
            self.e.prove(c, truth).map(|n| m.or(n))
        })
    }

    fn slot_cells(&self, p: usize) -> Vec<(T, Type)> {
        let mut out: Vec<(T, Type)> = vec![];
        let mut spans: Vec<(u32, u64, u64)> = vec![];
        let mut seen: FxHashSet<(T, Type)> = FxHashSet::default();
        let mut note = |t: &Terms, at: T, ty: Type| {
            if t.is_private(at) && seen.insert((at, ty)) && matches!(t.split(at).1[..], [(_, 1)]) {
                let (s, off) = (t.slot_of(at).unwrap(), t.split(at).0);
                let n = ty.bytes() as u64;
                if off.checked_add(n).is_some_and(|end| !spans.iter().any(|(r, lo, hi)| *r == s && off < *hi && *lo < end)) {
                    spans.push((s, off, off + n));
                    out.push((at, ty));
                }
            }
        };
        for n in &self.e.t.nodes {
            match n.op {
                Op::Load => note(&self.e.t, n.args[1], n.ty),
                Op::Store => note(&self.e.t, n.args[1], self.e.t.ty(n.args[2])),
                _ => {}
            }
        }
        out.retain(|o| self.pairs[p].cells.iter().all(|c| c.0 != o.0));
        out.truncate(64);
        out
    }

    fn join_widths(&mut self, p: usize, fresh: &[(usize, T)], c: &mut Ctx) {
        let whole = |ty: Type| ty.is_int() && !ty.is_vector();
        for ops in [&[CastOp::Zext, CastOp::Sext][..], &[CastOp::Trunc]] {
            for &(k, v) in fresh {
                let ty = self.e.t.ty(v);
                if !whole(ty) || self.pairs[p].classes[k].widened {
                    continue;
                }
                for &(j, w) in fresh {
                    let of = self.e.t.ty(w);
                    let base = self.pairs[p].classes[j].clone();
                    if j == k || !whole(of) || base.symbol != Some(base.val) || (of.scalar_bits() < ty.scalar_bits()) == (ops[0] == CastOp::Trunc) || of == ty {
                        continue;
                    }
                    if let Some(o) = ops.iter().find(|o| self.e.t.cast(**o, ty, w) == v) {
                        let val = self.e.t.cast(*o, ty, base.val);
                        let class = &mut self.pairs[p].classes[k];
                        (class.val, class.symbol, class.widened) = (val, None, true);
                        break;
                    }
                }
            }
        }
        for &(k, v) in fresh {
            if self.e.t.ty(v) != Type::B1 {
                continue;
            }
            for &(j, w) in fresh {
                let ty = self.e.t.ty(w);
                let base = self.pairs[p].classes[j].clone();
                if !whole(ty) || ty == Type::B1 || base.symbol != Some(base.val) || self.pairs[p].classes[k].widened {
                    continue;
                }
                let zero = self.e.t.int(ty, 0);
                let began = self.pairs[p].classes[k].first;
                for turned in [true, false] {
                    let [now, first, val] = [w, base.first, base.val].map(|x| {
                        let is = self.e.t.eq(x, zero);
                        if turned { self.e.t.not(is) } else { is }
                    });
                    let ((now, _), (then, _)) = (self.e.rewrite(c, now), self.e.rewrite(c, first));
                    if now == v && (then == began || self.e.t.as_int(then).is_none()) {
                        let class = &mut self.pairs[p].classes[k];
                        (class.val, class.symbol, class.widened) = (val, None, true);
                        break;
                    }
                }
            }
        }
    }

    fn arrive(&mut self, from: usize, p: usize, (va, ma): (&[T], T), (vb, mb): (&[T], T), c: &mut Ctx) -> Result<Mask, Stop> {
        self.pairs[p].sources.insert(from);
        let mut changed = false;
        let mut grown = false;
        let mut used = Mask::default();
        if self.pairs[p].exact && self.pairs[p].still.is_none() {
            let ((x, m), (y, n)) = (self.e.rewrite(c, ma), self.e.rewrite(c, mb));
            if (x, y) != self.pairs[p].memory {
                self.pairs[p].exact = false;
                let cells = self.slot_cells(p);
                self.add_cells(p, &cells);
                grown = true;
                changed = true;
            }
            used = used.or(m).or(n);
        }
        if !self.pairs[p].exact {
            loop {
                let (differing, loose) = (self.pairs[p].differing.clone(), self.pairs[p].loose.clone());
                match self.e.same_memory(c, ma, mb, &Excluded { at_exit: false, ignored: Slots::Except(&loose), differing: &differing }) {
                    Ok(m) => {
                        used = used.or(m);
                        break;
                    }
                    Err(Mismatch { slot: Some(s), .. }) => {
                        self.loosen(p, s);
                        changed = true;
                    }
                    Err(e) => {
                        let place = e.at.filter(|(at, ty)| !self.belongs(*at, p) && !differing.iter().any(|d| d.0 == *at && d.1.bytes() >= ty.bytes()) && differing.len() < 16);
                        let Some(place) = place else { return self.dead(c, format!("on returning to {}, {}", self.pairs[p].cut.0, e.why)) };
                        self.pairs[p].differing.push(place);
                        self.add_cells(p, &[place]);
                        grown = true;
                        changed = true;
                    }
                }
            }
        }
        for (k, cell) in self.pairs[p].cells.clone().into_iter().enumerate().filter(|(_, cell)| cell.1.scalar() == Type::B1) {
            let old = self.holds_truths(c, ma, cell, true);
            match old.and_then(|m| self.holds_truths(c, mb, cell, false).map(|n| m.or(n))) {
                Some(m) => used = used.or(m),
                None => {
                    self.carry_bytes(p, k);
                    grown = true;
                    changed = true;
                }
            }
        }
        let mut arrived = vec![];
        for v in va.iter().chain(vb) {
            let (v, m) = self.e.rewrite(c, *v);
            used = used.or(m);
            arrived.push(v);
        }
        for m in [ma, mb] {
            for (at, ty) in self.pairs[p].cells.clone() {
                let v = self.e.t.load(m, at, ty);
                let (v, m) = self.e.rewrite(c, v);
                used = used.or(m);
                arrived.push(v);
            }
        }
        let count = self.pairs[p].classes.len();
        let mut groups: Vec<Vec<(T, Vec<usize>)>> = vec![vec![]; count];
        for (k, v) in arrived.iter().enumerate() {
            let g = &mut groups[self.pairs[p].of[k]];
            match g.iter_mut().find(|(x, _)| x == v) {
                Some((_, l)) => l.push(k),
                None => g.push((*v, vec![k])),
            }
        }
        let fixed = self.pairs[p].counts.0;
        let nb = self.pairs[p].counts.1;
        let cells = self.pairs[p].cells.len();
        let of_first = |k: usize| k < fixed || k >= fixed + nb && k < fixed + nb + cells;
        let mut map: FxHashMap<T, T> = FxHashMap::default();
        for k in 0..count {
            let mut g = std::mem::take(&mut groups[k]);
            let loose: Vec<usize> = g.iter().filter(|(v, l)| self.e.t.uninitialized(*v) && l.iter().all(|x| of_first(*x))).flat_map(|(_, l)| l.clone()).collect();
            if g.len() > 1 && !loose.is_empty() {
                g.retain(|(_, l)| !loose.contains(&l[0]));
                if g.is_empty() {
                    g.push((arrived[loose[0]], loose));
                } else {
                    g[0].1.extend(loose);
                }
            }
            let mut merged: Vec<(T, Vec<usize>)> = vec![];
            for (v, l) in g {
                let mut home = None;
                for (i, (w, _)) in merged.iter().enumerate() {
                    if let Ok(m) = self.e.same(c, v, *w) {
                        home = Some((i, m));
                        break;
                    }
                }
                match home {
                    Some((i, m)) => {
                        used = used.or(m);
                        merged[i].1.extend(l);
                    }
                    None => merged.push((v, l)),
                }
            }
            if let (Some(s), Some((v, _))) = (self.pairs[p].classes[k].symbol, merged.first()) {
                map.insert(s, *v);
            }
            groups[k] = merged;
        }
        let mut memo = FxHashMap::default();
        let mut stale: Vec<T> = vec![];
        let mut fresh = vec![];
        for k in 0..count {
            let class = self.pairs[p].classes[k].clone();
            let g = std::mem::take(&mut groups[k]);
            if g.is_empty() {
                continue;
            }
            let expected = if class.symbol == Some(class.val) { None } else { Some(self.substitute(class.val, &map, &mut memo)) };
            let fits = match expected {
                None => g.len() == 1,
                Some(w) => {
                    g.len() == 1
                        && match self.e.same(c, g[0].0, w) {
                            Ok(m) => {
                                used = used.or(m);
                                true
                            }
                            Err(_) => false,
                        }
                }
            };
            if let Some(s) = class.symbol.filter(|_| g.iter().any(|(v, _)| self.e.t.doubtful(*v))) {
                changed |= self.e.t.soften(s);
            }
            if let Some(s) = class.symbol.filter(|_| g.iter().any(|(v, _)| self.e.t.is_open(*v))) {
                changed |= self.e.t.open(s);
            }
            if fits {
                if let Some(s) = class.symbol.filter(|_| from == p || self.belongs(g[0].0, p)) {
                    let by = self.stride(s, g[0].0);
                    let old = &mut self.pairs[p].classes[k].stride;
                    *old = if *old == Stride::Unseen || *old == by { by } else { Stride::Irregular };
                }
                continue;
            }
            changed = true;
            stale.extend(class.symbol);
            let pointer = self.is_pointer(p, k);
            for (i, (v, l)) in g.into_iter().enumerate() {
                let steady = expected.and_then(|w| self.e.same(c, v, w).ok()).inspect(|m| used = used.or(*m)).is_some();
                let s = if steady { class.val } else { self.symbol(p, v, pointer) };
                let new = if steady { Class { stride: Stride::Unseen, ..class.clone() } } else { Class { val: s, first: class.first, symbol: Some(s), templated: class.templated, widened: class.widened, stride: Stride::Unseen } };
                let at = if i == 0 {
                    self.pairs[p].classes[k] = new;
                    k
                } else {
                    self.pairs[p].classes.push(new);
                    self.pairs[p].classes.len() - 1
                };
                for x in l {
                    self.pairs[p].of[x] = at;
                }
                if !steady {
                    fresh.push((at, v));
                }
            }
        }
        self.join_widths(p, &fresh, c);
        while let Some(old) = stale.pop() {
            for k in 0..self.pairs[p].classes.len() {
                let class = self.pairs[p].classes[k].clone();
                if class.symbol != Some(class.val) && self.e.contains(class.val, old) {
                    stale.extend(class.symbol);
                    let pointer = self.is_pointer(p, k);
                    let s = self.symbol(p, class.val, pointer);
                    self.pairs[p].classes[k] = Class { val: s, symbol: Some(s), stride: Stride::Unseen, ..class };
                }
            }
            let mut facts = std::mem::take(&mut self.pairs[p].facts);
            facts.retain(|f| !self.e.contains(f.0, old));
            self.pairs[p].facts = facts;
        }
        let mut memo = FxHashMap::default();
        let mut kept = vec![];
        for (t, v) in self.pairs[p].facts.clone() {
            let mut g = self.substitute(t, &map, &mut memo);
            if !v {
                g = self.e.t.not(g);
            }
            match self.e.prove(c, g) {
                Some(m) => {
                    used = used.or(m);
                    kept.push((t, v));
                }
                None => changed = true,
            }
        }
        self.pairs[p].facts = kept;
        if grown {
            self.requeue_sources(p);
        }
        if changed {
            self.requeue(p);
            if from == p {
                return Err(Stop::Changed);
            }
        }
        Ok(used)
    }

    fn enrich(&mut self) -> bool {
        let mut any = false;
        for p in 0..self.pairs.len() {
            if !self.pairs[p].alive || self.pairs[p].enriched {
                continue;
            }
            self.pairs[p].enriched = true;
            self.find_strides(p);
            let mut added = self.relate_strides(p);
            added |= self.guess_bounds(p);
            added |= self.guess_parts(p);
            if !self.pairs[p].exact {
                let cells = self.steady_places(p);
                added |= !cells.is_empty();
                self.add_cells(p, &cells);
            }
            if added {
                any = true;
                self.requeue(p);
                self.requeue_sources(p);
            }
        }
        any
    }

    fn find_strides(&mut self, p: usize) {
        let q = &self.pairs[p];
        let (na, nb) = q.counts;
        let cut = q.cut;
        let vals: Vec<T> = (0..na + nb).map(|k| q.classes[q.of[k]].val).collect();
        let base = self.e.t.intern(Op::MuMem(p as u32, 0), MEM, &[]);
        let mut found: FxHashMap<T, Stride> = FxHashMap::default();
        let is_still = q.still.is_some();
        for (first, at, vals) in [(true, cut.0, &vals[..na]), (false, cut.1, &vals[na..na + nb - is_still as usize])] {
            if first && is_still {
                continue;
            }
            let side = if first { &mut self.a } else { &mut self.b };
            let mut stack = vec![eval(side, &mut self.e.t, &mut self.e.g, at, vals, base)];
            let mut seen = FxHashSet::default();
            while let Some(n) = stack.pop() {
                if !seen.insert(n) {
                    continue;
                }
                match self.e.g.nodes[n as usize].clone() {
                    Out::If(_, a, b) => stack.extend([a, b]),
                    Out::Do(_, _, k) => stack.push(k),
                    Out::Goto(b, next, _) if b == at => {
                        for (x, y) in vals.iter().zip(next.iter()) {
                            let by = self.stride(*x, *y);
                            let old = found.entry(*x).or_insert(by);
                            if *old != by {
                                *old = Stride::Irregular;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for c in &mut self.pairs[p].classes {
            if let (Stride::Unseen, Some(s)) = (c.stride, found.get(&c.val)) {
                c.stride = *s;
            }
        }
    }
    fn stride(&mut self, from: T, to: T) -> Stride {
        let ty = self.e.t.ty(from);
        if !ty.is_int() || ty.is_vector() || ty == Type::B1 {
            return Stride::Irregular;
        }
        let d = self.e.t.lin(ty, 0, [(to, 1), (from, u64::MAX)]);
        self.e.t.as_int(d).map_or(Stride::Irregular, Stride::By)
    }

    fn relate_strides(&mut self, p: usize) -> bool {
        let q = &self.pairs[p];
        let mut list: Vec<(usize, u64, T)> = q
            .classes
            .iter()
            .enumerate()
            .filter_map(|(k, c)| match (c.stride, c.symbol) {
                (Stride::By(s), Some(x)) if !c.templated && s != 0 && c.val == x => Some((k, s, x)),
                _ => None,
            })
            .collect();
        list.sort_by_key(|(k, s, x)| (crate::sem::sx(*s, self.e.t.ty(*x).scalar_bits()).unsigned_abs(), *k));
        let mut bases: Vec<(usize, u64, T)> = vec![];
        let mut any = false;
        for (k, s, x) in list {
            let ty = self.e.t.ty(x);
            let base = bases.iter().find(|b| self.e.t.ty(b.2) == ty && s % b.1 == 0).copied();
            let Some((j, d, y)) = base else {
                bases.push((k, s, x));
                continue;
            };
            let (fx, fy) = (self.pairs[p].classes[k].first, self.pairs[p].classes[j].first);
            let r = s / d;
            let val = self.e.t.lin(ty, 0, [(fx, 1), (y, r), (fy, r.wrapping_neg())]);
            let c = &mut self.pairs[p].classes[k];
            c.val = val;
            c.templated = true;
            any = true;
        }
        any
    }

    fn guess_parts(&mut self, p: usize) -> bool {
        let q = &self.pairs[p];
        let na = q.counts.0;
        let symbols: Vec<(usize, T, T)> = q.classes.iter().enumerate().filter(|(_, c)| c.symbol == Some(c.val)).map(|(k, c)| (k, c.val, c.first)).collect();
        let first_side = |k: usize| q.of[..na].contains(&k);
        let mut pairs = vec![];
        for &(k, narrow, before) in symbols.iter().filter(|s| first_side(s.0)) {
            for &(j, wide, start) in &symbols {
                if j != k && !first_side(j) {
                    pairs.push((narrow, before, wide, start));
                }
            }
        }
        let mut found = vec![];
        for (narrow, before, wide, start) in pairs {
            let (x, y) = (self.e.t.ty(narrow), self.e.t.ty(wide));
            let plain = |t: Type| t.is_int() && !t.is_vector();
            if !plain(x) || !plain(y) || x.scalar_bits() >= y.scalar_bits() || found.len() >= 24 {
                continue;
            }
            let mut low = |v: T| self.e.t.pure(Inst::Cast(CastOp::Trunc, x, Value(0)), x, &[v]);
            let (a, b) = (low(start), low(wide));
            if a == before {
                found.push((self.e.t.eq(narrow, b), true));
            }
        }
        found.retain(|f| self.e.t.as_int(f.0).is_none() && !self.pairs[p].facts.contains(f));
        let any = !found.is_empty();
        self.pairs[p].facts.extend(found);
        any
    }

    fn guess_bounds(&mut self, p: usize) -> bool {
        let mut found: Vec<(T, bool)> = vec![];
        let symbols: Vec<(T, T, Stride)> = self.pairs[p].classes.iter().filter(|c| c.symbol == Some(c.val)).map(|c| (c.val, c.first, c.stride)).collect();
        let less = |t: &mut Terms, cc: Cc, a: T, b: T| t.pure(Inst::Cmp(cc, Value(0), Value(1)), Type::B1, &[a, b]);
        let mut bounds: Vec<(Cc, T, T, bool)> = vec![];
        for n in &self.e.t.nodes {
            let Op::Pure(Inst::Cmp(cc @ (Cc::Ult | Cc::Slt), ..)) = n.op else { continue };
            for (i, other) in [(0, 1), (1, 0)] {
                if self.e.t.as_const(n.args[other]).is_some() && self.e.t.as_int(n.args[other]).is_none() {
                    continue;
                }
                let (_, parts) = self.e.t.split(n.args[i]);
                if let [(x, 1)] = parts[..] {
                    if symbols.iter().any(|s| s.0 == x) && !bounds.contains(&(cc, x, n.args[other], i == 0)) {
                        bounds.push((cc, x, n.args[other], i == 0));
                    }
                }
            }
        }
        for (cc, x, y, left) in bounds {
            if found.len() > 40 || self.belongs(y, p) {
                continue;
            }
            let (strict, loose) = if left { (less(&mut self.e.t, cc, x, y), less(&mut self.e.t, cc, y, x)) } else { (less(&mut self.e.t, cc, y, x), less(&mut self.e.t, cc, x, y)) };
            found.push((strict, true));
            found.push((loose, false));
            if !left {
                found.push((strict, false));
            }
        }
        for (x, f, s) in symbols {
            let ty = self.e.t.ty(x);
            if !ty.is_int() || ty.is_vector() || ty == Type::B1 || found.len() > 60 {
                continue;
            }
            let up = match s {
                Stride::By(s) => Some(crate::sem::sx(s, ty.scalar_bits()) > 0),
                _ => None,
            };
            for cc in [Cc::Slt, Cc::Ult] {
                if up != Some(false) {
                    found.push((less(&mut self.e.t, cc, x, f), false));
                }
                if up != Some(true) {
                    found.push((less(&mut self.e.t, cc, f, x), false));
                }
            }
        }
        found.retain(|f| self.e.t.as_int(f.0).is_none() && !self.pairs[p].facts.contains(f));
        found.sort();
        found.dedup();
        let any = !found.is_empty();
        self.pairs[p].facts.extend(found);
        any
    }

    fn steady_places(&mut self, p: usize) -> Vec<(T, Type)> {
        let ours = |t: &Terms, base: T| matches!(t.op(base), Op::MuMem(q, _) if q == p as u32);
        let loads: Vec<(T, Type)> = self.e.t.nodes.iter().filter(|n| n.op == Op::Load && ours(&self.e.t, self.e.t.writes(n.args[0]).1)).map(|n| (n.args[1], n.ty)).collect();
        let mut out: Vec<(T, Type)> = vec![];
        for (at, ty) in loads {
            if out.len() < 24 && !self.belongs(at, p) && !out.iter().any(|o| o.0 == at) && !self.pairs[p].cells.iter().any(|o| o.0 == at) {
                out.push((at, ty));
            }
        }
        out
    }
}
