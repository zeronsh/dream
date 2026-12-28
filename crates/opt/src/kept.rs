use crate::blocks::Shared;
use crate::ipo::graph::{CallGraph, Components, Order};
use crate::ipo::merge::{Merged, merge};
use crate::ipo::reach::reachable;
use crate::ipo::handover;
use crate::ipo::signature::{self, Scan};
use crate::ipo::inline::is_too_large;
use crate::ipo::schedule;
use crate::ipo::summarize::Cost;
use crate::pipeline::{Prepared, complete, middle, prepare};
use dream_ir::compact::pack;
use crate::pm::{Finished, Inliner, ModCx, Read, Timing};
use crate::grown::Grown;
use crate::stored::{Stored, bodies_of};
use crate::summary::{Machines, Summaries, Summary};
use crate::versions::{Version, Versions};
use crate::Opts;
use dream_base::crash::within;
use dream_base::progress::{Counter, Work, counted};
use dream_base::{BitSet, IndexVec, StableHasher, par};
use dream_ir::*;
use std::sync::{Arc, Mutex, OnceLock};

const SIGNATURE_ROUNDS: usize = 3;
const STAGES: usize = 3;
const HANDOVER: &str = "handover";

#[derive(Clone, Default)]
struct Reads {
    all: Vec<Read>,
    ends: Vec<u32>,
}
impl Reads {
    fn new(of: impl Iterator<Item = Vec<Read>>) -> Reads {
        let mut r = Reads::default();
        for reads in of {
            r.all.extend(reads);
            r.ends.push(r.all.len() as u32);
        }
        r
    }
    fn of(&self, i: usize) -> &[Read] {
        let start = if i == 0 { 0 } else { self.ends[i - 1] };
        &self.all[start as usize..self.ends[i] as usize]
    }
}

#[derive(Clone, Default)]
struct Middle {
    places: Vec<u64>,
    copies: Vec<u32>,
    summaries: Vec<Option<Summary>>,
    costs: Vec<Option<Cost>>,
    reads: Reads,
    made: Vec<Version>,
}

#[derive(Clone)]
struct Changes(Vec<(u32, signature::Change)>);
impl Changes {
    fn new(of: impl Iterator<Item = Option<signature::Change>>) -> Changes {
        Changes(of.enumerate().filter_map(|(i, c)| Some((i as u32, c?))).collect())
    }
    fn of(&self, i: usize) -> Option<&signature::Change> {
        self.0.binary_search_by_key(&(i as u32), |c| c.0).ok().map(|at| &self.0[at].1)
    }
}

#[derive(Clone)]
struct Round {
    given: Vec<Version>,
    open: Vec<bool>,
    scans: Vec<Option<Scan>>,
    scan_reads: Reads,
    changes: Changes,
    reads: Reads,
    made: Vec<Version>,
}

#[derive(Clone, Default)]
struct Last {
    given: Vec<Version>,
    prepared: Vec<Prepared>,
    reads: Reads,
    made: Vec<Version>,
}

#[derive(Clone)]
struct Graph {
    given: Vec<Version>,
    calls: CallGraph,
    components: Components,
}

#[derive(Clone, Default)]
struct Records {
    order: Order,
    machines: Machines,
    graphs: [Option<Arc<Graph>>; 4],
    lowered: Merged,
    middle: Middle,
    rounds: Vec<Round>,
    last: Last,
    finished: Merged,
    handed: Handed,
}

#[derive(Clone, Default)]
struct Handed {
    of: Vec<Version>,
    scans: Vec<Option<handover::Scan>>,
    given: Vec<(u32, Vec<u8>)>,
}

#[derive(Clone, Default)]
struct Undo {
    relocs: Vec<(GlobalId, u32, FuncId)>,
    sigs: Vec<(FuncId, Sig)>,
}

#[derive(Clone)]
pub struct Kept {
    versions: Versions,
    records: Records,
    undo: Undo,
    places: Vec<u64>,
}

pub struct Again {
    pub finished: Vec<Version>,
    graph: Arc<Graph>,
    pub places: Vec<u64>,
    pub resigned: BitSet,
}

struct Stages<'a> {
    m: &'a mut Module,
    opts: &'a Opts<'a>,
    spent: Mutex<Timing>,
    versions: &'a mut Versions,
    undo: &'a mut Undo,
    order: Option<&'a Order>,
    before: Option<&'a Records>,
    reference: Option<Module>,
    rehomed: bool,
    resigned: Option<BitSet>,
    news: News,
    shared: Shared,
}

#[derive(Default)]
struct News {
    some: bool,
    summaries: BitSet,
    globals: BitSet,
}
impl News {
    fn summary(&mut self, i: usize) {
        self.some = true;
        self.summaries.insert(i);
    }
    fn is_old(&self, reads: &Reads, i: usize) -> bool {
        !self.some
            || reads.of(i).iter().all(|r| match r {
                Read::Summary(g) => !self.summaries.contains(g.0 as usize),
                Read::Global(g) => !self.globals.contains(g.0 as usize),
                _ => true,
            })
    }
}

struct Done {
    f: Function,
    summary: Summary,
    cost: Cost,
    reads: Vec<Read>,
    same_body: bool,
    same_summary: bool,
    same_cost: bool,
}

struct Progress<'a> {
    done: Vec<OnceLock<Option<Box<Done>>>>,
    before: Option<&'a Middle>,
    versions: &'a Versions,
}
impl Finished for Progress<'_> {
    fn has(&self, g: FuncId) -> bool {
        self.done[g.0 as usize].get().is_some()
    }
    fn body(&self, g: FuncId) -> Option<&Function> {
        match self.done[g.0 as usize].get()? {
            Some(d) => Some(&d.f),
            None => Some(self.versions.get(self.before?.made[g.0 as usize])),
        }
    }
    fn cost(&self, g: FuncId) -> &Cost {
        match self.done[g.0 as usize].get().expect("only finished functions are weighed") {
            Some(d) => &d.cost,
            None => self.before.and_then(|b| b.costs[g.0 as usize].as_ref()).expect("what is taken over has a cost"),
        }
    }
}

fn places(comps: &Components, n: usize) -> (Vec<u64>, Vec<u32>) {
    let (mut places, mut component) = (vec![0; n], vec![u32::MAX; n]);
    for c in 0..comps.len() {
        let members = comps.members(c);
        members.iter().for_each(|f| component[f.0 as usize] = c as u32);
        if members.len() > 1 {
            let mut h = StableHasher::default();
            members.iter().for_each(|f| _ = h.u32(f.0));
            let all = h.finish().0;
            members.iter().enumerate().for_each(|(k, f)| places[f.0 as usize] = all.wrapping_add(k as u64) | 1 << 63);
        }
    }
    (places, component)
}

fn by_function(n: usize, which: Vec<usize>, new: Vec<(Scan, Vec<Read>)>) -> (Vec<Option<Scan>>, Reads) {
    let (mut scans, mut reads): (Vec<Option<Scan>>, _) = ((0..n).map(|_| None).collect(), vec![vec![]; n]);
    for (i, (s, r)) in which.into_iter().zip(new) {
        (scans[i], reads[i]) = (Some(s), r);
    }
    (scans, Reads::new(reads.into_iter()))
}

fn with_bodies(m: &Module, bodies: impl Iterator<Item = Option<Function>>) -> Module {
    Module { bodies: IndexVec::from_raw(bodies.collect()), ..m.clone() }
}

impl Stages<'_> {
    fn records(&self) -> bool {
        self.versions.keep && self.before.is_none()
    }

    fn graph(&self, which: usize, of: &[Version]) -> Arc<Graph> {
        let links = |f: usize| of[f].is_some().then(|| self.versions.links(of[f]));
        let before = self.before.filter(|b| self.order.is_some_and(|o| *o == b.order) && !self.rehomed).and_then(|b| b.graphs[which].as_ref());
        if let Some(g) = before {
            let same = |f: usize, v: Version| {
                let old = g.given.get(f).copied().unwrap_or(Version::NONE);
                v == old || v.is_some() == old.is_some() && self.versions.links(v) == self.versions.links(old)
            };
            if of.iter().enumerate().all(|(f, v)| same(f, *v)) {
                return g.clone();
            }
        }
        let calls = CallGraph::of(self.m, self.order, |f| links(f.0 as usize));
        let components = calls.components();
        Arc::new(Graph { given: of.to_vec(), calls, components })
    }

    fn cx<'s>(&'s self, summaries: &'s Summaries, inliner: Option<&'s Inliner<'s>>) -> ModCx<'s> {
        ModCx { m: self.m, opts: self.opts, reference: self.reference.as_ref(), timing: &self.spent, summaries, inliner, shared: self.shared, reads: (self.records() || inliner.is_some() && bodies_of(self.opts).is_some()).then(Default::default), notes: Default::default() }
    }

    fn calls_resigned(&self, v: Version) -> bool {
        self.resigned.as_ref().is_some_and(|r| self.versions.links(v).calls.iter().any(|g| r.contains(*g as usize)))
    }

    fn resign(&mut self, which: impl Iterator<Item = usize>) {
        for i in which {
            self.resigned.get_or_insert_with(|| BitSet::new(self.m.decls.len())).insert(i);
        }
    }

    fn snapshot(&mut self, of: &[Version]) {
        self.reference = self.opts.validate.map(|_| with_bodies(self.m, of.iter().map(|v| v.is_some().then(|| self.versions.get(*v).clone()))));
    }

    fn put(&mut self, jobs: &[(FuncId, Version)], bodies: Vec<Function>, before: Option<&[Version]>, made: &mut [Version]) {
        let was = |f: FuncId| before.and_then(|b| b.get(f.0 as usize)).copied().filter(|v| v.is_some());
        let versions = &*self.versions;
        let bodies: Vec<Mutex<Option<Function>>> = bodies.into_iter().map(|b| Mutex::new(Some(b))).collect();
        let new = par::par_map(jobs.len(), 16, |i| {
            let f = bodies[i].lock().unwrap().take()?;
            was(jobs[i].0).is_none_or(|v| *versions.get(v) != f).then_some(f)
        });
        for ((f, _), v) in jobs.iter().zip(self.versions.add_all(new)) {
            made[f.0 as usize] = if v.is_some() { v } else { was(*f).expect("a body that is the same was there before") };
        }
    }

    fn run(&mut self, given: Vec<Version>) -> Records {
        let before = self.before;
        let is_old = |g: &Arc<Graph>, which: usize| before.and_then(|b| b.graphs[which].as_ref()).is_some_and(|b| Arc::ptr_eq(b, g));
        let first = self.graph(0, &given);
        let lowered = merge(self.m, self.versions, given, &first.components, before.map(|b| (&b.lowered, is_old(&first, 0))), &mut self.undo.relocs);
        self.rehomed = before.is_some_and(|b| lowered.moved_since(&b.lowered));
        let second = self.graph(1, &lowered.kept);
        let (middle, summaries) = self.middle(&lowered, &second);
        let mut now = middle.made.clone();
        let (rounds, prepared, summaries) = self.rounds(&mut now, summaries);
        let last = self.last(now, prepared, summaries);
        let mut used = last.made.clone();
        for f in self.shared.functions() {
            let f_is_called = used.iter().any(|v| v.is_some() && self.versions.links(*v).calls.contains(&f.0));
            if !f_is_called {
                used[f.0 as usize] = Version::NONE;
            }
        }
        let third = self.graph(2, &used);
        let finished = merge(self.m, self.versions, used, &third.components, before.map(|b| (&b.finished, is_old(&third, 2))), &mut self.undo.relocs);
        self.rehomed |= before.is_some_and(|b| finished.moved_since(&b.finished));
        self.m.homes = lowered.home.iter().map(|h| finished.home[h.0 as usize]).collect();
        let graphs = if self.records() { [Some(first), Some(second), Some(third), None] } else { [const { None }; 4] };
        let handed = self.hand_over(&finished.kept);
        Records { order: Order::default(), machines: Machines::default(), graphs, lowered, middle, rounds, last, finished, handed }
    }

    fn hand_over(&mut self, of: &[Version]) -> Handed {
        if self.opts.skip.iter().any(|s| s == HANDOVER) {
            return Handed::default();
        }
        let before = self.before.map(|b| &b.handed);
        let scan_before = |i: usize| before.filter(|b| b.of.get(i) == Some(&of[i]))?.scans[i].as_ref();
        let (m, versions, small) = (&*self.m, &*self.versions, self.opts.small);
        let new = par::par_map(of.len(), 16, |i| {
            (of[i].is_some() && scan_before(i).is_none()).then(|| {
                let _within = within(&m.decls.raw[i].name, "handover");
                handover::scan(m, versions.get(of[i]), small)
            })
        });
        let open = signature::open(m, self.order, |f| of[f.0 as usize].is_some().then(|| versions.links(of[f.0 as usize])));
        let functions: Vec<u32> = match self.order {
            Some(o) => o.functions.iter().map(|f| f.0).collect(),
            None => (0..of.len() as u32).collect(),
        };
        let new: Vec<Option<handover::Scan>> = new.into_iter().enumerate().map(|(i, s)| s.or_else(|| scan_before(i).cloned())).collect();
        let given = handover::plan(m, self.opts.cpu.arch, &functions, &open, small, |i| new[i].as_ref());
        if let Some(b) = before {
            let mut places: Vec<[&[u8]; 2]> = vec![[&[]; 2]; of.len()];
            let mut either: Vec<usize> = vec![];
            for (which, given) in [&b.given, &given].into_iter().enumerate() {
                for (f, at) in given.iter().filter(|g| (g.0 as usize) < of.len()) {
                    places[*f as usize][which] = at;
                    either.push(*f as usize);
                }
            }
            let changed: Vec<usize> = either.into_iter().filter(|i| places[*i][0] != places[*i][1]).collect();
            self.resign(changed.into_iter());
        }
        self.m.decls.iter_mut().for_each(|d| d.given.clear());
        given.iter().for_each(|(f, places)| self.m.decls[FuncId(*f)].given = places.clone());
        if self.records() { Handed { of: of.to_vec(), scans: new, given } } else { Handed::default() }
    }

    fn rehomed_globals(&self, lowered: &Merged) -> BitSet {
        let mut out = BitSet::new(self.m.globals.len());
        let Some(before) = self.before else { return out };
        if !self.rehomed {
            return out;
        }
        let moved = |f: FuncId| before.lowered.home(f).is_some_and(|h| lowered.home(f) != Some(h));
        self.undo.relocs.iter().filter(|r| moved(r.2)).for_each(|r| _ = out.insert(r.0.0 as usize));
        for (g, global) in self.m.globals.iter_enumerated() {
            if global.relocs.iter().any(|r| matches!(r.1, Sym::Func(f) if moved(f))) {
                out.insert(g.0 as usize);
            }
        }
        out
    }

    fn middle(&mut self, lowered: &Merged, Graph { calls: graph, components: comps, .. }: &Graph) -> (Middle, Summaries) {
        let given = &lowered.kept;
        let n = given.len();
        self.snapshot(given);
        let before = self.before.map(|b| (&b.middle, &b.lowered.kept));
        let (places, component) = places(comps, n);
        let rehomed = self.rehomed_globals(lowered);
        let inputs: Vec<Mutex<Option<Function>>> = if !self.versions.are_new() { vec![] } else { given.iter().map(|v| Mutex::new(v.is_some().then(|| self.versions.lend(*v)))).collect() };
        let packed: Vec<OnceLock<Box<[u8]>>> = if self.records() { (0..n).map(|_| OnceLock::new()).collect() } else { vec![] };
        let summaries = self.before.map_or_else(|| Summaries::of_declared(self.m), |b| Summaries::after(self.m, &b.machines));
        let progress = Progress { done: (0..n).map(|_| OnceLock::new()).collect(), before: before.map(|b| b.0), versions: self.versions };
        let inliner = Inliner { graph, finished: &progress };
        let mut news = News { some: rehomed.iter().next().is_some(), summaries: BitSet::new(n), globals: rehomed.clone() };
        type Before<'a> = (&'a Middle, &'a Vec<Version>);
        let as_often = |b: &Before, g: FuncId| b.0.copies.get(g.0 as usize) == Some(&graph.copies(g));
        let same_input = |b: &Before, i: usize| b.1.get(i) == Some(&given[i]) && b.0.places[i] == places[i];
        let same = |b: &Before, r: &Read, c: usize| {
            let g = match r {
                Read::Global(g) => return !rehomed.contains(g.0 as usize),
                Read::Summary(g) | Read::Cost(g) | Read::TooLarge(g) | Read::Body(g) => *g,
            };
            let i = g.0 as usize;
            let copied = !matches!(r, Read::Cost(_) | Read::TooLarge(_)) || as_often(b, g);
            if component[i] == c as u32 {
                return copied;
            }
            match progress.done[i].get() {
                Some(None) => copied || matches!(r, Read::TooLarge(_)) && is_too_large(self.m, g, progress.cost(g), graph.copies(g)),
                Some(Some(d)) => match r {
                    Read::Summary(_) => d.same_summary,
                    Read::Cost(_) => copied && d.same_cost,
                    Read::TooLarge(_) => is_too_large(self.m, g, &d.cost, graph.copies(g)),
                    _ => d.same_body,
                },
                None => !given[i].is_some() && b.1.get(i).is_some_and(|v| !v.is_some()),
            }
        };
        let mut wanted = BitSet::new(comps.len());
        if let Some(b) = &before {
            for c in 0..comps.len() {
                let may_differ = |r: &Read| match r {
                    Read::Global(g) => rehomed.contains(g.0 as usize),
                    Read::Summary(g) | Read::Cost(g) | Read::TooLarge(g) | Read::Body(g) => match component[g.0 as usize] {
                        u32::MAX => true,
                        of => of != c as u32 && wanted.contains(of as usize) || matches!(r, Read::Cost(_) | Read::TooLarge(_)) && !as_often(b, *g),
                    },
                };
                let members = comps.members(c);
                if members.iter().any(|f| !same_input(b, f.0 as usize) || b.0.reads.of(f.0 as usize).iter().any(may_differ)) {
                    wanted.insert(c);
                    continue;
                }
                for f in members {
                    let summary = b.0.summaries[f.0 as usize].as_ref().expect("a function with a body has a summary");
                    summaries.set(*f, summary.clone());
                    let _ = progress.done[f.0 as usize].set(None);
                }
            }
        }
        let grown = if before.is_none() { Grown::new(self.m, self.opts) } else { None };
        let component_again = |count: &Counter, c: usize| {
            let members = comps.members(c);
            let mut again = false;
            for &id in members {
                let i = id.0 as usize;
                if let Some(b) = before.filter(|b| !again && same_input(b, i) && b.0.reads.of(i).iter().all(|r| same(b, r, c))) {
                    let summary = b.0.summaries[i].as_ref().expect("a function with a body has a summary");
                    summaries.set(id, summary.clone());
                    let _ = progress.done[i].set(None);
                    continue;
                }
                again = true;
                let _busy = count.at(id.0);
                let _within = within(&self.m.decls[id].name, "middle");
                let f = match inputs.get(i) {
                    Some(f) => f.lock().unwrap().take().expect("a function is in one component"),
                    None => self.versions.copy(given[i]),
                };
                packed.get(i).into_iter().for_each(|p| _ = p.set(pack(&f)));
                let cx = self.cx(&summaries, Some(&inliner));
                let (f, summary, cost) = match &grown {
                    Some(g) => g.middle(&cx, &inliner, id, f),
                    None => middle(&cx, id, f),
                };
                summaries.set(id, summary.clone());
                let same_summary = before.is_some_and(|b| b.0.summaries.get(i).is_some_and(|b| b.as_ref() == Some(&summary)));
                let same_cost = before.is_some_and(|b| b.0.costs.get(i).is_some_and(|b| b.as_ref() == Some(&cost)));
                let same_body = before.and_then(|b| b.0.made.get(i)).is_some_and(|v| v.is_some() && *self.versions.get(*v) == f);
                let _ = progress.done[i].set(Some(Box::new(Done { f, summary, cost, reads: cx.into_reads(), same_body, same_summary, same_cost })));
            }
        };
        let work = self.work();
        let weight = |f: FuncId| inputs.get(f.0 as usize).map_or(0, |f| f.lock().unwrap().as_ref().map_or(0, |f| f.insts.len()));
        counted(work, &|f| self.name_of(f), |count| match before {
            Some(_) => schedule::bottom_up_some(comps, &wanted, |c| component_again(count, c)),
            None => schedule::bottom_up(comps, weight, |c| component_again(count, c)),
        });
        let mut made = vec![Version::NONE; n];
        let records = self.records();
        let filled = if records { n } else { 0 };
        let (mut all_summaries, mut costs, mut reads) = (vec![None; filled], vec![None; filled], vec![vec![]; filled]);
        let (mut which, mut bodies) = (vec![], vec![]);
        for (i, d) in progress.done.into_iter().enumerate() {
            let d = d.into_inner();
            match &d {
                Some(Some(d)) if before.is_some() && !d.same_summary => news.summary(i),
                None if before.is_some_and(|b| b.1.get(i).is_some_and(|v| v.is_some())) => news.summary(i),
                _ => {}
            }
            match d {
                Some(Some(d)) if d.same_body => made[i] = before.expect("the same as before").0.made[i],
                Some(Some(d)) => {
                    which.push(i);
                    bodies.push(Some(d.f));
                    if records {
                        (all_summaries[i], costs[i], reads[i]) = (Some(d.summary), Some(d.cost), d.reads);
                    }
                }
                Some(None) => made[i] = before.expect("taken over from before").0.made[i],
                None => {}
            }
        }
        packed.into_iter().enumerate().filter_map(|(i, p)| Some((i, p.into_inner()?))).for_each(|(i, p)| self.versions.give_packed(given[i], p));
        for (i, v) in which.into_iter().zip(self.versions.add_all(bodies)) {
            made[i] = v;
        }
        self.news = news;
        let copies = if records { (0..n).map(|f| graph.copies(FuncId(f as u32))).collect() } else { vec![] };
        (Middle { places, copies, summaries: all_summaries, costs, reads: Reads::new(reads.into_iter()), made }, summaries)
    }

    fn rounds(&mut self, now: &mut Vec<Version>, mut summaries: Summaries) -> (Vec<Round>, Vec<Prepared>, Summaries) {
        let n = now.len();
        let records = self.records();
        let (mut rounds, mut prepared, mut ran) = (vec![], vec![Prepared::Not; n], 0);
        for r in 0..SIGNATURE_ROUNDS {
            let before = self.before.and_then(|b| b.rounds.get(r));
            let live = reachable(self.m, self.order, self.shared.functions(), |f| self.versions.links(now[f.0 as usize]));
            (0..n).filter(|i| !live.contains(*i)).for_each(|i| now[i] = Version::NONE);
            let is_taken = |i: usize| before.is_some_and(|b| b.given.get(i) == Some(&now[i]) && self.news.is_old(&b.scan_reads, i));
            let which: Vec<usize> = (0..n).filter(|i| now[*i].is_some() && !is_taken(*i)).collect();
            let new = par::par_map_heavy_first(which.len(), 8, |k| self.versions.size(now[which[k]]), |k| {
                let _within = within(&self.m.decls.raw[which[k]].name, "scan");
                let cx = self.cx(&summaries, None);
                let s = signature::scan(&cx, FuncId(which[k] as u32), self.versions.get(now[which[k]]));
                (s, cx.into_reads())
            });
            let mut fresh = vec![u32::MAX; n];
            which.iter().enumerate().for_each(|(k, i)| fresh[*i] = k as u32);
            let scan_before = |i: usize| before.filter(|b| b.given.get(i).is_some_and(|v| v.is_some()))?.scans[i].as_ref();
            let scan_of = |i: usize| match new.get(fresh[i] as usize) {
                Some(s) => Some(&s.0),
                None => scan_before(i).filter(|_| now[i].is_some()),
            };
            let calls = |i: usize| self.versions.links(now[i]).calls;
            let open = signature::open(self.m, self.order, |f| now[f.0 as usize].is_some().then(|| self.versions.links(now[f.0 as usize])));
            let last_plan = before.map(|b| {
                let mut affected = self.resigned.clone().unwrap_or_else(|| BitSet::new(n));
                let had = |i: usize| b.given.get(i).is_some_and(|v| v.is_some());
                for i in 0..n {
                    if b.open.get(i) != Some(&open[i]) {
                        affected.insert(i);
                    }
                    if fresh[i] == u32::MAX && had(i) == now[i].is_some() {
                        continue;
                    }
                    let (old, new) = (scan_before(i), scan_of(i));
                    if old == new {
                        continue;
                    }
                    affected.insert(i);
                    old.into_iter().chain(new).flat_map(|s| s.called()).for_each(|g| _ = affected.insert(g.0 as usize));
                }
                (affected, &b.changes)
            });
            let wanted: Vec<u32> = last_plan.as_ref().map_or_else(|| (0..n as u32).collect(), |(a, _)| a.iter().map(|i| i as u32).collect());
            let planned = signature::plan(self.m, self.opts.cpu.arch, &open, scan_of, calls, &wanted);
            let mut changes: Vec<Option<&signature::Change>> = vec![None; n];
            last_plan.iter().flat_map(|(_, c)| &c.0).for_each(|(i, c)| changes[*i as usize] = Some(c));
            wanted.iter().zip(&planned).for_each(|(i, c)| changes[*i as usize] = c.as_ref());
            if self.before.is_some() {
                let differs = |i: &usize| before.and_then(|b| b.changes.of(*i)) != changes[*i];
                let other: Vec<usize> = wanted.iter().map(|i| *i as usize).filter(differs).collect();
                other.iter().for_each(|i| self.news.summary(*i));
                self.resign(other.into_iter());
            }
            ran += 1;
            let none = changes.iter().all(|c| c.is_none());
            let given = if records { now.clone() } else { vec![] };
            if none {
                if records {
                    let (scans, scan_reads) = by_function(n, which, new);
                    rounds.push(Round { given, open, scans, scan_reads, changes: Changes::new(planned.into_iter()), reads: Reads::default(), made: vec![] });
                }
                break;
            }
            for (i, c) in changes.iter().enumerate() {
                if let Some(c) = c {
                    let old = std::mem::replace(&mut self.m.decls.raw[i].sig, c.sig().clone());
                    self.undo.sigs.push((FuncId(i as u32), old));
                    summaries.change(FuncId(i as u32), |s| signature::adjust(s, c));
                }
            }
            let before = before.filter(|b| !b.made.is_empty());
            let mut other_change = BitSet::new(n);
            if let Some(b) = before {
                wanted.iter().map(|i| *i as usize).filter(|i| *i >= b.given.len() || b.changes.of(*i) != changes[*i]).for_each(|i| _ = other_change.insert(i));
            }
            let same_change = |g: usize| !other_change.contains(g);
            let mut made = vec![Version::NONE; n];
            let mut jobs = vec![];
            for i in 0..n {
                let calls = self.versions.links(now[i]).calls;
                if !now[i].is_some() || changes[i].is_none() && !calls.iter().any(|g| changes[*g as usize].is_some()) {
                    continue;
                }
                let told = changes[i].is_some_and(|c| c.tells_itself()) || calls.iter().any(|g| changes[*g as usize].is_some_and(|c| c.tells_callers()));
                prepared[i] = prepared[i].max(if told { Prepared::Told } else { Prepared::Trimmed });
                let as_before = |b: &&Round| {
                    b.given.get(i) == Some(&now[i]) && b.made[i].is_some() && same_change(i) && calls.iter().all(|g| same_change(*g as usize)) && self.news.is_old(&b.reads, i) && !self.calls_resigned(now[i])
                };
                match before.filter(as_before) {
                    Some(b) => made[i] = b.made[i],
                    None => jobs.push((FuncId(i as u32), now[i])),
                }
            }
            let edited = self.versions.change(&jobs, |_, id, mut f| {
                let _within = within(&self.m.decls[id].name, "apply");
                let touched = signature::apply(&mut f, id, &changes);
                debug_assert!(touched);
                f
            });
            if self.opts.validate.is_some() {
                let mut all: Vec<Option<Function>> = (0..n).map(|i| (now[i].is_some() && !jobs.iter().any(|j| j.0.0 as usize == i)).then(|| self.versions.get(now[i]).clone())).collect();
                jobs.iter().zip(&edited).for_each(|(j, f)| all[j.0.0 as usize] = Some(f.clone()));
                self.reference = Some(with_bodies(self.m, all.into_iter()));
            }
            let mut reads: Vec<Vec<Read>> = vec![vec![]; if records { n } else { 0 }];
            let bodies = self.each(1, &jobs, edited, &summaries, &mut reads, |cx, id, f| prepare(cx, id, f));
            self.put(&jobs, bodies, before.map(|b| &b.made[..]), &mut made);
            (0..n).filter(|i| made[*i].is_some()).for_each(|i| now[i] = made[i]);
            if records {
                let (scans, scan_reads) = by_function(n, which, new);
                rounds.push(Round { given, open, scans, scan_reads, changes: Changes::new(planned.into_iter()), reads: Reads::new(reads.into_iter()), made });
            }
        }
        let before = self.before;
        for b in before.iter().flat_map(|b| b.rounds.iter().skip(ran)) {
            let changed = || b.changes.0.iter().map(|c| c.0 as usize).filter(|i| *i < n);
            changed().for_each(|i| self.news.summary(i));
            self.resign(changed());
        }
        (rounds, prepared, summaries)
    }

    fn work(&self) -> Work {
        Work { rounds: STAGES, ..Work::of(STAGES * self.m.decls.len(), "functions") }
    }
    fn name_of(&self, f: u32) -> String {
        self.m.decls[FuncId(f)].name.to_string()
    }

    fn each(&self, stage: usize, jobs: &[(FuncId, Version)], bodies: Vec<Function>, summaries: &Summaries, reads: &mut [Vec<Read>], run: impl Fn(&ModCx, FuncId, Function) -> Function + Sync) -> Vec<Function> {
        let sizes: Vec<usize> = bodies.iter().map(|b| b.insts.len()).collect();
        let bodies: Vec<Mutex<Option<Function>>> = bodies.into_iter().map(|b| Mutex::new(Some(b))).collect();
        let work = |count: &Counter, i: usize| {
            let _busy = count.at(jobs[i].0.0);
            let _within = within(&self.m.decls[jobs[i].0].name, if stage == 1 { "prepare" } else { "complete" });
            let cx = self.cx(summaries, None);
            let f = bodies[i].lock().unwrap().take().expect("a body is worked on once");
            let f = run(&cx, jobs[i].0, f);
            (f, cx.into_reads())
        };
        let n = self.m.decls.len();
        let all = Work { before: stage * n + n.saturating_sub(jobs.len()), ..self.work() };
        let done = counted(all, &|f| self.name_of(f), |count| if self.before.is_some() { par::par_map_large(jobs.len(), |i| work(count, i)) } else { par::par_map_heavy_first(jobs.len(), 4, |i| sizes[i], |i| work(count, i)) });
        let mut out = Vec::with_capacity(done.len());
        for ((f, r), (id, _)) in done.into_iter().zip(jobs) {
            out.push(f);
            if let Some(reads) = reads.get_mut(id.0 as usize) {
                *reads = r;
            }
        }
        out
    }

    fn last(&mut self, now: Vec<Version>, prepared: Vec<Prepared>, summaries: Summaries) -> Last {
        let n = now.len();
        let before = self.before.map(|b| &b.last);
        let mut made = vec![Version::NONE; n];
        let mut jobs = vec![];
        for i in 0..n {
            if !now[i].is_some() {
                continue;
            }
            match before.filter(|b| b.given.get(i) == Some(&now[i]) && b.prepared[i] == prepared[i] && self.news.is_old(&b.reads, i) && !self.calls_resigned(now[i])) {
                Some(b) => made[i] = b.made[i],
                None => jobs.push((FuncId(i as u32), now[i])),
            }
        }
        let bodies = self.versions.change(&jobs, |_, _, f| f);
        let mut reads: Vec<Vec<Read>> = vec![vec![]; if self.records() { n } else { 0 }];
        let stored = Stored::new(self.m, self.opts, &summaries, self.shared);
        let bodies = self.each(2, &jobs, bodies, &summaries, &mut reads, |cx, id, f| match &stored {
            Some(s) => s.complete(cx, id, f, prepared[id.0 as usize]),
            None => complete(cx, id, f, prepared[id.0 as usize]),
        });
        self.put(&jobs, bodies, before.map(|b| &b.made[..]), &mut made);
        Last { given: now, prepared, reads: Reads::new(reads.into_iter()), made }
    }
}

pub fn run(m: &mut Module, opts: &Opts, timing: &mut Timing, keep: bool) -> Option<Kept> {
    let _within = within(crate::WHOLE, "whole");
    let n = m.bodies.len();
    let mut versions = Versions::new(keep);
    let given = versions.add_all(std::mem::take(&mut m.bodies.raw));
    m.bodies.raw = (0..n).map(|_| None).collect();
    let mut undo = Undo::default();
    let shared = Shared::find(m, m.decls.ids());
    let mut stages = Stages { m, opts, spent: Mutex::new(std::mem::take(timing)), versions: &mut versions, undo: &mut undo, order: None, before: None, reference: None, rehomed: false, resigned: None, news: News::default(), shared };
    let records = stages.run(given);
    *timing = stages.spent.into_inner().unwrap();
    for (body, v) in m.bodies.iter_mut().zip(&records.finished.kept) {
        *body = v.is_some().then(|| versions.lend(*v));
    }
    keep.then_some(Kept { versions, records, undo, places: vec![] })
}

impl Again {
    pub fn components(&self) -> &Components {
        &self.graph.components
    }
}

impl Kept {
    pub fn settle(&mut self, m: &mut Module) {
        let calls = CallGraph::build(m);
        let components = calls.components();
        self.places = places(&components, m.decls.len()).0;
        self.records.graphs[3] = Some(Arc::new(Graph { given: self.records.finished.kept.clone(), calls, components }));
        self.records.machines = Machines::among(m);
        self.records.order = Order { functions: m.decls.ids().collect(), globals: m.globals.ids().collect() };
        for (body, v) in m.bodies.iter_mut().zip(&self.records.finished.kept) {
            if let Some(f) = body.take() {
                self.versions.give_back(*v, f);
            }
        }
        for (g, k, f) in std::mem::take(&mut self.undo.relocs).into_iter().rev() {
            m.globals[g].relocs[k as usize].1 = Sym::Func(f);
        }
        for (f, sig) in std::mem::take(&mut self.undo.sigs).into_iter().rev() {
            m.decls[f].sig = sig;
        }
        m.decls.iter_mut().for_each(|d| d.given = vec![]);
        let Records { lowered, middle, rounds, last, finished, .. } = &self.records;
        let stages = [&lowered.given, &lowered.kept, &middle.made, &last.given, &last.made, &finished.given, &finished.kept];
        self.versions.settle(stages.into_iter().chain(rounds.iter().flat_map(|r| [&r.given, &r.made])).map(|s| &s[..]));
        self.records.lowered.settle();
        self.records.finished.settle();
        let mut records = self.records.clone();
        records.graphs.iter_mut().flatten().for_each(|g| *g = Arc::new(Graph::clone(g)));
        self.records = records;
    }

    pub fn redo(&mut self, m: &mut Module, opts: &Opts, mut lowered: Vec<(FuncId, Function)>, order: &Order) -> Again {
        if !opts.cpu.has_vectors() {
            m.without_vectors();
            lowered.iter_mut().filter(|(_, f)| f.has_vectors()).for_each(|(_, f)| *f = f.without_vectors());
        }
        crate::say_for_size(m, opts);
        self.versions.wake();
        let given = &self.records.lowered.given;
        let (ids, bodies): (Vec<FuncId>, Vec<Option<Function>>) = lowered.into_iter().map(|(id, f)| (id, Some(f))).unzip();
        let mut now = vec![Version::NONE; m.decls.len()];
        order.functions.iter().for_each(|f| now[f.0 as usize] = given.get(f.0 as usize).copied().unwrap_or(Version::NONE));
        for (f, v) in ids.iter().zip(self.versions.add_all(bodies)) {
            now[f.0 as usize] = v;
        }
        let shared = Shared::find(m, order.functions.iter().copied());
        let mut stages = Stages { m, opts, spent: Mutex::default(), versions: &mut self.versions, undo: &mut self.undo, order: Some(order), before: Some(&self.records), reference: None, rehomed: false, resigned: None, news: News::default(), shared };
        let finished = stages.run(now).finished.kept;
        let graph = stages.graph(3, &finished);
        let resigned = stages.resigned.unwrap_or_else(|| BitSet::new(finished.len()));
        let places = places(&graph.components, finished.len()).0;
        Again { finished, graph, places, resigned }
    }

    pub fn finished(&self) -> &[Version] {
        &self.records.finished.kept
    }
    pub fn places(&self) -> &[u64] {
        &self.places
    }
    pub fn body(&self, v: Version) -> &Function {
        self.versions.get(v)
    }
    pub fn calls(&self, v: Version) -> &[u32] {
        self.versions.links(v).calls
    }
}
