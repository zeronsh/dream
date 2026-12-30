
use crate::Opts;
use crate::blocks::Shared;
use crate::filled::Filled;
use crate::ipo::graph::CallGraph;
use crate::ipo::summarize::Cost;
use crate::summary::{Summaries, Summary};
use dream_base::hash::FxHasher;
use dream_base::{FxHashMap, FxHashSet, par};
use dream_cpu::Cpu;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Conv, FuncId, Function, Global, GlobalId, Module, Term, print, verify};
use std::cell::RefCell;
use std::hash::Hasher as _;
use std::rc::Rc;
use std::sync::Mutex;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Change {
    None,
    Marks,
    Tidy,
    Insts,
    Cfg,
}
impl Change {
    pub fn insts(changed: bool) -> Change {
        if changed { Change::Insts } else { Change::None }
    }
    pub fn cfg(changed: bool) -> Change {
        if changed { Change::Cfg } else { Change::None }
    }
}

const FOR_LOOPS: [(&str, usize); 11] = [("part-loops", 1), ("join-states", 1), ("loops-early", 1), ("loops", 1), ("hoist-calls", 1), ("join-nests", 2), ("settle-states", 1), ("leap", 1), ("split-known-states", 1), ("split-states", 1), ("join-stores", 1)];

#[derive(Clone, Copy)]
pub struct Pass {
    pub name: &'static str,
    pub run: fn(&mut Body) -> Change,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Noted {
    Finished(FuncId, bool),
    Copies(FuncId, i64, i64),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Read {
    Summary(FuncId),
    Cost(FuncId),
    TooLarge(FuncId),
    Body(FuncId),
    Global(GlobalId),
}

pub struct ModCx<'a> {
    pub m: &'a Module,
    pub opts: &'a Opts<'a>,
    pub reference: Option<&'a Module>,
    pub timing: &'a Mutex<Timing>,
    pub summaries: &'a Summaries,
    pub inliner: Option<&'a Inliner<'a>>,
    pub shared: Shared,
    pub reads: Option<RefCell<FxHashSet<Read>>>,
    pub notes: RefCell<FxHashSet<Noted>>,
}

pub trait Finished: Sync {
    fn has(&self, g: FuncId) -> bool;
    fn body(&self, g: FuncId) -> Option<&Function>;
    fn cost(&self, g: FuncId) -> &Cost;
    fn comes_later(&self, g: FuncId) -> bool;
}

pub struct Inliner<'a> {
    pub graph: &'a CallGraph,
    pub finished: &'a dyn Finished,
}

impl<'a> ModCx<'a> {
    pub fn summary(&self, g: FuncId) -> &'a Summary {
        self.read(Read::Summary(g));
        self.told(g)
    }
    pub fn told(&self, g: FuncId) -> &'a Summary {
        if self.inliner.is_some_and(|i| i.finished.comes_later(g)) { Summary::unknown() } else { self.summaries.get(g) }
    }
    pub fn may_trap(&self, c: dream_ir::Callee) -> bool {
        !matches!(c, dream_ir::Callee::Func(g) if !self.summary(g).fails.some())
    }
    pub fn global(&self, g: GlobalId) -> &'a Global {
        self.read(Read::Global(g));
        &self.m.globals[g]
    }
    pub fn read(&self, r: Read) {
        if let Some(reads) = &self.reads {
            reads.borrow_mut().insert(r);
        }
    }
    pub fn note(&self, n: Noted) {
        if self.reads.is_some() {
            self.notes.borrow_mut().insert(n);
        }
    }
    pub fn into_reads(self) -> Vec<Read> {
        self.reads.map_or_else(Vec::new, |r| r.into_inner().into_iter().collect())
    }
}

#[derive(Default)]
struct Analyses {
    cfg: Option<Rc<Cfg>>,
    loops: Option<Rc<Loops>>,
    fits: Option<u64>,
}

fn ways_of(f: &Function) -> u64 {
    let mut hasher = FxHasher::default();
    for b in &f.blocks.raw {
        match b.term {
            Term::Jump(t) => hasher.write_u64(t.block.0 as u64),
            Term::Br { then, els, .. } | Term::Invoke { ok: then, err: els, .. } => hasher.write_u64((els.block.0 as u64 + 1) << 32 | then.block.0 as u64),
            Term::Switch { cases, default, .. } => {
                f.cases[cases].iter().for_each(|(_, t)| hasher.write_u64(t.block.0 as u64));
                hasher.write_u64(!(default.block.0 as u64));
            }
            _ => hasher.write_u64(u64::MAX),
        }
    }
    hasher.finish()
}

pub struct Body<'a> {
    pub f: Function,
    pub id: FuncId,
    pub cx: &'a ModCx<'a>,
    pub lawful: bool,
    pub quick_ways: bool,
    an: Analyses,
    filled: Option<Filled>,
    epoch: u32,
    ran: Vec<(&'static str, u32)>,
    timing: Timing,
}

impl<'a> Body<'a> {
    pub fn is_small(&self) -> bool {
        self.cx.opts.small || self.f.attrs.is_small()
    }
    pub fn new(cx: &'a ModCx<'a>, id: FuncId, f: Function) -> Self {
        Body { f, id, cx, lawful: false, quick_ways: false, an: Analyses::default(), filled: None, epoch: 0, ran: vec![], timing: Timing::default() }
    }

    pub fn after(cx: &'a ModCx<'a>, id: FuncId, f: Function, done: &[Pass]) -> Self {
        Body { ran: done.iter().filter(|p| p.name != crate::views::READ_IN_PLACE.name).map(|p| (p.name, 0)).collect(), ..Body::new(cx, id, f) }
    }

    pub fn cpu(&self) -> &'a Cpu {
        if self.f.attrs.newer { self.cx.opts.cpu.newer() } else { self.cx.opts.cpu }
    }

    pub fn cfg(&mut self) -> Rc<Cfg> {
        if self.an.cfg.is_none() {
            (self.an.cfg, self.an.fits) = (Some(Rc::new(Cfg::compute(&self.f))), Some(ways_of(&self.f)));
        }
        self.an.cfg.clone().unwrap()
    }
    pub fn loops(&mut self) -> Rc<Loops> {
        if self.an.loops.is_none() {
            let c = self.cfg();
            self.an.loops = Some(Rc::new(Loops::compute(&self.f, &c)));
        }
        self.an.loops.clone().unwrap()
    }

    pub fn absorb(&mut self, into: &[Block]) {
        self.an.fits = None;
        if let Some(c) = &mut self.an.cfg {
            Rc::make_mut(c).absorb(into);
        }
        if let Some(l) = &mut self.an.loops {
            Rc::make_mut(l).absorb(into);
        }
    }
    fn verify_graph(&mut self, pass: &str) {
        let Some(cfg) = &self.an.cfg else { return };
        let now = Some(ways_of(&self.f));
        if self.an.fits == now {
            return;
        }
        let fits = cfg.fits(&self.f) && self.an.loops.as_ref().is_none_or(|l| l.fits(&self.f, cfg));
        assert!(fits, "after `{pass}` the graph of @{} is not the one of its blocks", self.cx.m.decls[self.id].name);
        self.an.fits = now;
    }

    pub fn invalidate(&mut self, c: Change) {
        if c != Change::None {
            self.filled = None;
        }
        if c >= Change::Insts {
            self.epoch += 1;
        }
        if matches!(c, Change::Cfg | Change::Tidy) {
            self.an = Analyses::default();
        }
    }

    pub fn run_all(&mut self, passes: &[Pass]) {
        for p in passes {
            self.run(*p);
        }
        if let Some(last) = passes.last() {
            self.verify_graph(last.name);
        }
    }

    pub fn run(&mut self, p: Pass) -> bool {
        let opts = self.cx.opts;
        if self.f.sig.conv == Conv::Interrupt {
            return false;
        }
        if !self.f.counts_in_words() && crate::words::ONLY_NARROW.contains(&p.name) {
            return false;
        }
        if self.ran.iter().any(|r| *r == (p.name, self.epoch)) || opts.skip.iter().any(|s| s == p.name) {
            return false;
        }
        if p.name == "promote" && self.f.slots.is_empty() {
            return false;
        }
        if p.name == crate::abreast::ABREAST.name && self.cpu().vector_bytes() < crate::abreast::LEAST_VECTOR {
            return false;
        }
        if FOR_LOOPS.iter().any(|(name, least)| *name == p.name && self.loops().loops.len() < *least) {
            return false;
        }
        if p.name == crate::stores::JOIN_STORES.name && !crate::stores::has_work(self) {
            return false;
        }
        if p.name == crate::views::READ_IN_PLACE.name && (self.f.slots.is_empty() || !crate::views::fills_a_slot(&self.f)) {
            return false;
        }
        if p.name == crate::fields::JOIN_FIELDS.name && !crate::fields::compares_twice(&self.f) {
            return false;
        }
        if p.name == crate::held::WORK_IN_PLACE.name && !crate::held::has_lent_slots(&self.f) {
            return false;
        }
        if p.name == crate::standing::STANDING_WORDS.name && !crate::standing::reads_numbers_of_a_slot(&self.f) {
            return false;
        }
        let before = opts.validate.map(|_| self.f.clone());
        let filled = opts.verify.then(|| self.filled.take().unwrap_or_else(|| Filled::of(&self.f)));
        let start = opts.time.then(|| (Instant::now(), self.f.live_insts()));
        let ch = (p.run)(self);
        if let Some((t, n)) = start {
            self.timing.add(p.name, t.elapsed().as_nanos() as u64, n as u64, ch != Change::None);
        }
        self.invalidate(ch);
        if ch != Change::None || opts.verify {
            self.verify_graph(p.name);
        }
        match self.ran.iter_mut().find(|r| r.0 == p.name) {
            Some(r) => r.1 = self.epoch,
            None => self.ran.push((p.name, self.epoch)),
        }
        if ch != Change::None {
            self.report(p.name, before, filled);
        } else {
            self.filled = filled;
        }
        ch != Change::None
    }

    fn report(&mut self, pass: &str, before: Option<Function>, filled: Option<Filled>) {
        let opts = self.cx.opts;
        let name = || &self.cx.m.decls[self.id].name;
        let text = |f: &Function| print::function(Some(self.cx.m), name(), f);
        if let Some(p) = &opts.print_after {
            if (p == "all" || p.split(',').any(|n| n == pass)) && opts.print_func.as_ref().is_none_or(|n| name().contains(n.as_str())) {
                eprintln!("; after {pass}\n{}", text(&self.f));
            }
        }
        if opts.verify {
            if let Err(e) = verify::function(self.cx.m, &self.f) {
                panic!("pass `{pass}` broke @{}: {e}\n{}", name(), text(&self.f));
            }
        }
        if let Some(b) = filled {
            let now = Filled::of(&self.f);
            if let Some((s, at)) = b.is_lost_in(&now) {
                panic!("pass `{pass}` broke @{}: byte {at} of {s} is still read and no longer written\n{}", name(), text(&self.f));
            }
            self.filled = Some(now);
        }
        if let (Some(v), Some(b)) = (opts.validate, before) {
            if let Err(e) = v(self.cx.reference.unwrap_or(self.cx.m), self.id, pass, &b, &self.f) {
                panic!("pass `{pass}` miscompiled @{}: {e}\n; before\n{}\n; after\n{}", name(), text(&b), text(&self.f));
            }
        }
    }

    pub fn finish(self) -> Function {
        if self.cx.opts.time {
            self.cx.timing.lock().unwrap().merge(&self.timing);
        }
        self.f
    }
}

pub fn run_functions(m: &mut Module, opts: &Opts, timing: &mut Timing, pipelines: &[&[Pass]]) {
    let reference = opts.validate.map(|_| m.clone());
    let shared = Shared::find(m, m.bodies.iter_enumerated().filter(|b| b.1.is_some()).map(|b| b.0));
    let n = m.bodies.len();
    let bodies = std::mem::replace(&mut m.bodies, dream_base::IndexVec::from_raw((0..n).map(|_| None).collect()));
    let bodies: Vec<Mutex<Option<Function>>> = bodies.raw.into_iter().map(Mutex::new).collect();
    let (spent, summaries) = (Mutex::new(std::mem::take(timing)), Summaries::of_declared(m));
    par::par_for(n, 4, |i| {
        let mut slot = bodies[i].lock().unwrap();
        if let Some(f) = slot.take() {
            let cx = ModCx { m, opts, reference: reference.as_ref(), timing: &spent, summaries: &summaries, inliner: None, shared, reads: None, notes: Default::default() };
            let mut b = Body::new(&cx, FuncId(i as u32), f);
            pipelines.iter().for_each(|p| b.run_all(p));
            *slot = Some(b.finish());
        }
    });
    *timing = spent.into_inner().unwrap();
    m.bodies.raw = bodies.into_iter().map(|b| b.into_inner().unwrap()).collect();
}

#[derive(Default, Debug, Clone)]
pub struct Timing {
    pub passes: FxHashMap<&'static str, PassTime>,
}
#[derive(Default, Debug, Clone, Copy)]
pub struct PassTime {
    pub ns: u64,
    pub runs: u64,
    pub changed: u64,
    pub insts: u64,
}
impl Timing {
    pub fn add(&mut self, name: &'static str, ns: u64, insts: u64, changed: bool) {
        let e = self.passes.entry(name).or_default();
        e.ns += ns;
        e.runs += 1;
        e.changed += changed as u64;
        e.insts += insts;
    }
    pub fn merge(&mut self, o: &Timing) {
        for (n, t) in &o.passes {
            let e = self.passes.entry(n).or_default();
            e.ns += t.ns;
            e.runs += t.runs;
            e.changed += t.changed;
            e.insts += t.insts;
        }
    }
    pub fn total_ns(&self) -> u64 {
        self.passes.values().map(|p| p.ns).sum()
    }
}
impl std::fmt::Display for Timing {
    fn fmt(&self, o: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut v: Vec<_> = self.passes.iter().collect();
        v.sort_by_key(|(n, t)| (std::cmp::Reverse(t.ns), **n));
        writeln!(o, "{:<16} {:>10} {:>6} {:>9} {:>9} {:>12} {:>9}", "pass", "ms", "%", "runs", "changed", "insts", "ns/inst")?;
        let total = self.total_ns().max(1);
        for (n, t) in v {
            let (pc, per) = (t.ns as f64 * 100.0 / total as f64, t.ns as f64 / t.insts.max(1) as f64);
            writeln!(o, "{n:<16} {:>10.3} {pc:>6.1} {:>9} {:>9} {:>12} {per:>9.1}", t.ns as f64 / 1e6, t.runs, t.changed, t.insts)?;
        }
        writeln!(o, "{:<16} {:>10.3}", "total", total as f64 / 1e6)
    }
}
