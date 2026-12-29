use crate::blocks::Shared;
use crate::ipo::graph::{CallGraph, Components, Order, Outgoing};
use crate::ipo::graph;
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
use crate::versions::{Packed, Taken, Version, Versions};
use crate::Opts;
use dream_base::crash::within;
use dream_base::progress::{Counter, Work, counted};
use dream_base::{BitSet, IndexVec, StableHasher, par};
use dream_ir::*;
use std::sync::{Arc, Mutex, OnceLock};

pub const MERGE: &str = "merge";
pub const SIGNATURE: &str = "signature";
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
    scanned: Vec<Option<Scanned>>,
    for_handover: Vec<(Version, Option<handover::Scan>)>,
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

type Scanned = (Scan, Vec<Read>);

struct Progress<'a> {
    done: Vec<OnceLock<Option<Box<Done>>>>,
    before: Option<&'a Middle>,
    versions: &'a Versions,
}
impl Progress<'_> {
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

struct Seen<'a> {
    all: &'a Progress<'a>,
    component: &'a [u32],
    place: &'a [u32],
    own: usize,
}
impl Finished for Seen<'_> {
    fn has(&self, g: FuncId) -> bool {
        !self.comes_later(g) && self.all.has(g)
    }
    fn body(&self, g: FuncId) -> Option<&Function> {
        if self.comes_later(g) { None } else { self.all.body(g) }
    }
    fn cost(&self, g: FuncId) -> &Cost {
        self.all.cost(g)
    }
    fn comes_later(&self, g: FuncId) -> bool {
        let at = g.0 as usize;
        if self.component[at] != self.component[self.own] {
            return false;
        }
        let is_later = self.place[at] >= self.place[self.own];
        assert!(is_later || self.all.has(g), "a function of the same cycle was not waited for");
        is_later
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

    fn module_of(&self, of: &[Version]) -> Module {
        with_bodies(self.m, of.iter().map(|v| v.is_some().then(|| self.versions.get(*v).clone())))
    }

    fn snapshot(&mut self, of: &[Version]) {
        self.reference = self.opts.validate.map(|_| self.module_of(of));
    }

    fn followed(&self, stage: &str, changes: usize, before: &Module, after: &Module) {
        if let Some(Err(e)) = self.opts.validate_whole.filter(|_| changes > 0).map(|v| v(stage, changes, before, after)) {
            panic!("`{stage}` changed what the program does: {e}\n; before\n{before}\n; after\n{after}");
        }
    }

    fn merged(&mut self, given: Vec<Version>, comps: &Components, last: Option<(&Merged, bool)>) -> Merged {
        let before = self.opts.validate_whole.map(|_| self.module_of(&given));
        let all = merge(self.m, self.versions, given, comps, last, &mut self.undo.relocs);
        if let Some(before) = before {
            let moved = all.home.iter().enumerate().filter(|(f, h)| h.0 as usize != *f).count();
            self.followed(MERGE, moved, &before, &self.module_of(&all.kept));
        }
        all
    }

    fn put(&mut self, jobs: &[(FuncId, Version)], bodies: Vec<(Function, Outgoing)>, before: Option<&[Version]>, made: &mut [Version]) {
        let new = match before {
            None => self.versions.add_linked(bodies.into_iter().map(Some)),
            Some(b) => {
                let was = |f: FuncId| b.get(f.0 as usize).copied().filter(|v| v.is_some());
                let versions = &*self.versions;
                let is_new = par::par_map(jobs.len(), 16, |i| was(jobs[i].0).is_none_or(|v| *versions.get(v) != bodies[i].0));
                let new = self.versions.add_linked(bodies.into_iter().zip(is_new).map(|(b, is_new)| is_new.then_some(b)));
                let known = |(v, (f, _)): (Version, &(FuncId, Version))| if v.is_some() { v } else { was(*f).expect("a body that is the same was there before") };
                new.into_iter().zip(jobs).map(known).collect()
            }
        };
        jobs.iter().zip(new).for_each(|((f, _), v)| made[f.0 as usize] = v);
    }

    fn scan(&self, id: FuncId, f: &Function, summaries: &Summaries) -> Scanned {
        let _within = within(&self.m.decls[id].name, "scan");
        let cx = self.cx(summaries, None);
        let s = signature::scan(&cx, id, f);
        (s, cx.into_reads())
    }

    fn run(&mut self, given: Vec<Version>) -> Records {
        let before = self.before;
        let is_old = |g: &Arc<Graph>, which: usize| before.and_then(|b| b.graphs[which].as_ref()).is_some_and(|b| Arc::ptr_eq(b, g));
        let first = self.graph(0, &given);
        let lowered = self.merged(given, &first.components, before.map(|b| (&b.lowered, is_old(&first, 0))));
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
        let finished = self.merged(used, &third.components, before.map(|b| (&b.finished, is_old(&third, 2))));
        self.rehomed |= before.is_some_and(|b| finished.moved_since(&b.finished));
        self.m.homes = lowered.home.iter().map(|h| finished.home[h.0 as usize]).collect();
        let graphs = if self.records() { [Some(first), Some(second), Some(third), None] } else { [const { None }; 4] };
        let handed = self.hand_over(&finished.kept);
        Records { order: Order::default(), machines: Machines::default(), graphs, lowered, middle, rounds, last, finished, handed }
    }

    fn hands_over(&self) -> bool {
        !self.opts.skip.iter().any(|s| s == HANDOVER)
    }
    fn scan_for_handover(&self, id: FuncId, f: &Function) -> handover::Scan {
        let _within = within(&self.m.decls[id].name, "handover");
        handover::scan(self.m, f, self.opts.small)
    }

    fn hand_over(&mut self, of: &[Version]) -> Handed {
        if !self.hands_over() {
            return Handed::default();
        }
        let before = self.before.map(|b| &b.handed);
        let scan_before = |i: usize| before.filter(|b| b.of.get(i) == Some(&of[i]))?.scans[i].as_ref();
        let mut known: Vec<Option<handover::Scan>> = std::mem::take(&mut self.for_handover).into_iter().zip(of).map(|((v, s), now)| s.filter(|_| v == *now)).collect();
        let (m, versions, small) = (&*self.m, &*self.versions, self.opts.small);
        let missing: Vec<usize> = (0..of.len()).filter(|i| of[*i].is_some() && known[*i].is_none() && scan_before(*i).is_none()).collect();
        let new = par::par_map(missing.len(), 16, |k| self.scan_for_handover(FuncId(missing[k] as u32), versions.get(of[missing[k]])));
        missing.into_iter().zip(new).for_each(|(i, s)| known[i] = Some(s));
        let open = signature::open(m, self.order, |f| of[f.0 as usize].is_some().then(|| versions.links(of[f.0 as usize])));
        let functions: Vec<u32> = match self.order {
            Some(o) => o.functions.iter().map(|f| f.0).collect(),
            None => (0..of.len() as u32).collect(),
        };
        let new: Vec<Option<handover::Scan>> = known.into_iter().enumerate().map(|(i, s)| s.or_else(|| scan_before(i).cloned())).collect();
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
        let mut place = vec![0; n];
        comps.members.iter().enumerate().for_each(|(k, f)| place[f.0 as usize] = k as u32);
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
        let mut links: Vec<OnceLock<Outgoing>> = if before.is_none() { (0..n).map(|_| OnceLock::new()).collect() } else { vec![] };
        let scanned: Vec<OnceLock<Scanned>> = if before.is_none() { (0..n).map(|_| OnceLock::new()).collect() } else { vec![] };
        let component_again = |count: &Counter, members: &[FuncId], c: usize| {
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
                let seen = Seen { all: &progress, component: &component, place: &place, own: i };
                let inliner = Inliner { graph, finished: &seen };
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
            for &id in members.iter().filter(|_| before.is_none()) {
                let (i, f) = (id.0 as usize, progress.body(id).expect("it is finished now"));
                let _ = links[i].set(graph::scan(f));
                if comps.members(component[i] as usize).len() == 1 && is_too_large(self.m, id, progress.cost(id), graph.copies(id)) {
                    let _ = scanned[i].set(self.scan(id, f, &summaries));
                }
            }
        };
        let work = self.work();
        let weight = |f: FuncId| inputs.get(f.0 as usize).map_or(0, |f| f.lock().unwrap().as_ref().map_or(0, |f| f.insts.len()));
        counted(work, &|f| self.name_of(f), |count| match before {
            Some(_) => schedule::bottom_up_some(comps, &wanted, |c| component_again(count, comps.members(c), c)),
            None => {
                let apart = graph.cycles_apart(comps);
                schedule::bottom_up(&apart, weight, |c| component_again(count, apart.members(c), c));
            }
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
        let versions = match before {
            None => self.versions.add_linked(which.iter().zip(bodies).map(|(i, f)| f.zip(links[*i].take()))),
            Some(_) => self.versions.add_all(bodies),
        };
        which.into_iter().zip(versions).for_each(|(i, v)| made[i] = v);
        self.news = news;
        self.scanned = scanned.into_iter().map(OnceLock::into_inner).collect();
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
            let mut scanned = std::mem::take(&mut self.scanned);
            scanned.resize_with(n, || None);
            scanned.iter_mut().zip(&*now).filter(|(_, v)| self.before.is_some() || !v.is_some()).for_each(|(s, _)| *s = None);
            let is_taken = |i: usize| before.is_some_and(|b| b.given.get(i) == Some(&now[i]) && self.news.is_old(&b.scan_reads, i));
            let which: Vec<usize> = (0..n).filter(|i| now[*i].is_some() && scanned[*i].is_none() && !is_taken(*i)).collect();
            let new = par::par_map_heavy_first(which.len(), 8, |k| self.versions.size(now[which[k]]), |k| {
                self.scan(FuncId(which[k] as u32), self.versions.get(now[which[k]]), &summaries)
            });
            which.into_iter().zip(new).for_each(|(i, s)| scanned[i] = Some(s));
            let scan_before = |i: usize| before.filter(|b| b.given.get(i).is_some_and(|v| v.is_some()))?.scans[i].as_ref();
            let scan_of = |i: usize| match &scanned[i] {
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
                    if scanned[i].is_none() && had(i) == now[i].is_some() {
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
            let scans = || {
                let (scans, reads): (Vec<Option<Scan>>, Vec<Vec<Read>>) = scanned.iter().map(|s| s.clone().map_or((None, vec![]), |(s, r)| (Some(s), r))).unzip();
                (scans, Reads::new(reads.into_iter()))
            };
            if none {
                if records {
                    let (scans, scan_reads) = scans();
                    rounds.push(Round { given, open, scans, scan_reads, changes: Changes::new(planned.into_iter()), reads: Reads::default(), made: vec![] });
                }
                break;
            }
            let whole = self.opts.validate_whole.map(|_| self.module_of(now));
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
            let apply = |id: FuncId, f: &mut Function| {
                let _within = within(&self.m.decls[id].name, "apply");
                let touched = signature::apply(f, id, &changes);
                debug_assert!(touched);
            };
            if self.opts.validate.is_some() || whole.is_some() {
                let mut all: Vec<Option<Function>> = now.iter().map(|v| v.is_some().then(|| self.versions.get(*v).clone())).collect();
                jobs.iter().for_each(|(f, _)| apply(*f, all[f.0 as usize].as_mut().expect("it is among those that stay")));
                let applied = with_bodies(self.m, all.into_iter());
                if let Some(before) = &whole {
                    self.followed(SIGNATURE, changes.iter().flatten().count(), before, &applied);
                }
                self.reference = Some(applied);
            }
            let taken = self.versions.take(&jobs);
            let mut reads: Vec<Vec<Read>> = vec![vec![]; if records { n } else { 0 }];
            let is_scanned = self.before.is_none() && r + 1 < SIGNATURE_ROUNDS;
            let done = self.each(1, &jobs, &taken, &summaries, &mut reads, |cx, id, mut f| {
                apply(id, &mut f);
                prepare(cx, id, f)
            }, |id, f| is_scanned.then(|| self.scan(id, f, &summaries)));
            let (bodies, again): (Vec<_>, Vec<_>) = self.versions.give_all_packed(&jobs, done).into_iter().unzip();
            self.put(&jobs, bodies, before.map(|b| &b.made[..]), &mut made);
            if records {
                let (scans, scan_reads) = scans();
                rounds.push(Round { given, open, scans, scan_reads, changes: Changes::new(planned.into_iter()), reads: Reads::new(reads.into_iter()), made: made.clone() });
            }
            jobs.iter().zip(again).for_each(|((f, _), s)| scanned[f.0 as usize] = s);
            self.scanned = scanned;
            (0..n).filter(|i| made[*i].is_some()).for_each(|i| now[i] = made[i]);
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

    fn each<T: Send>(&self, stage: usize, jobs: &[(FuncId, Version)], taken: &[Taken], summaries: &Summaries, reads: &mut [Vec<Read>], run: impl Fn(&ModCx, FuncId, Function) -> Function + Sync, after: impl Fn(FuncId, &Function) -> T + Sync) -> Vec<(((Function, Outgoing), T), Packed)> {
        let work = |count: &Counter, i: usize| {
            let id = jobs[i].0;
            let _busy = count.at(id.0);
            let _within = within(&self.m.decls[id].name, if stage == 1 { "prepare" } else { "complete" });
            let cx = self.cx(summaries, None);
            let (f, packed) = self.versions.taken(taken, jobs, i);
            let f = run(&cx, id, f);
            let (links, more) = (graph::scan(&f), after(id, &f));
            (((f, links), more, cx.into_reads()), packed)
        };
        let n = self.m.decls.len();
        let all = Work { before: stage * n + n.saturating_sub(jobs.len()), ..self.work() };
        let done = counted(all, &|f| self.name_of(f), |count| {
            if self.before.is_some() { par::par_map_large(jobs.len(), |i| work(count, i)) } else { par::par_map_heavy_first(jobs.len(), 4, |i| self.versions.weight(taken, jobs, i), |i| work(count, i)) }
        });
        let mut out = Vec::with_capacity(done.len());
        for (((made, more, r), packed), (id, _)) in done.into_iter().zip(jobs) {
            out.push(((made, more), packed));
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
        let mut reads: Vec<Vec<Read>> = vec![vec![]; if self.records() { n } else { 0 }];
        let taken = self.versions.take(&jobs);
        let stored = Stored::new(self.m, self.opts, &summaries, self.shared);
        let hands_over = self.before.is_none() && self.hands_over();
        let done = self.each(2, &jobs, &taken, &summaries, &mut reads, |cx, id, f| match &stored {
            Some(s) => s.complete(cx, id, f, prepared[id.0 as usize]),
            None => complete(cx, id, f, prepared[id.0 as usize]),
        }, |id, f| hands_over.then(|| self.scan_for_handover(id, f)));
        let (bodies, scans): (Vec<_>, Vec<_>) = self.versions.give_all_packed(&jobs, done).into_iter().unzip();
        self.put(&jobs, bodies, before.map(|b| &b.made[..]), &mut made);
        self.for_handover = made.iter().map(|v| (*v, None)).collect();
        jobs.iter().zip(scans).for_each(|((f, _), s)| self.for_handover[f.0 as usize].1 = s);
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
    let mut stages = Stages { m, opts, spent: Mutex::new(std::mem::take(timing)), versions: &mut versions, undo: &mut undo, order: None, before: None, reference: None, rehomed: false, resigned: None, news: News::default(), shared, scanned: vec![], for_handover: vec![] };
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
        records.graphs.iter_mut().flatten().for_each(|g| {
            let mut own = Graph::clone(g);
            own.components.settle();
            *g = Arc::new(own);
        });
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
        let mut stages = Stages { m, opts, spent: Mutex::default(), versions: &mut self.versions, undo: &mut self.undo, order: Some(order), before: Some(&self.records), reference: None, rehomed: false, resigned: None, news: News::default(), shared, scanned: vec![], for_handover: vec![] };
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
