mod alike;
mod append;
pub mod arms;
pub mod answers;
pub mod cost;
mod cuts;
pub mod divide;
pub mod flags;
pub mod r#gen;
pub mod jam;
pub mod outer;
pub mod plan;
pub mod slim;
pub mod tiles;
pub mod weave;
pub mod widen;

use crate::loops::alias::Alias;
use crate::loops::known::Known;
use crate::loops::scev::{Nest, Scev};
use dream_base::FxHashMap;
use dream_cpu::Cpu;
use dream_ir::*;
use std::rc::Rc;

fn tells() -> bool {
    static ASKED: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("DREAM_VEC_DEBUG").is_some());
    *ASKED
}

pub struct Vectorized {
    pub remainders: Vec<Block>,
    pub vector_headers: Vec<Block>,
}

#[derive(Clone, Copy)]
struct Narrower {
    vf: u32,
    most_left: u64,
    wide: Option<Block>,
}

struct Built {
    header: Block,
    narrower: Option<Narrower>,
}

pub fn run(f: &mut Function, k: &mut Known, m: &Module, cpu: &Cpu) -> Vectorized {
    let mut out = Vectorized { remainders: vec![], vector_headers: vec![] };
    let mut built = round(f, k, m, cpu, &mut out, None);
    loop {
        let again: FxHashMap<Block, Narrower> = built.into_iter().filter_map(|b| Some((b.header, b.narrower?))).collect();
        if again.is_empty() {
            return out;
        }
        crate::loops::canon::simplify(f, k);
        built = round(f, k, m, cpu, &mut out, Some(&again));
    }
}

const NEST_TRIP: u64 = 16;
const FEWEST_TURNS: u64 = 4;
const AROUND_VECTORS: f64 = 12.0;
const FOLDING: f64 = 4.0;

struct Opening {
    outer: Block,
    inner: Vec<(Block, u64)>,
}

fn openings(f: &Function, n: &Nest) -> Vec<Opening> {
    let mut found = vec![];
    if n.shape.iter().flatten().all(|x| x.innermost) {
        return found;
    }
    let mut s = Scev::new(f, n);
    for l in n.loops.loops.ids() {
        let Some(shape) = n.shape[l].as_ref().filter(|x| !x.innermost) else { continue };
        let children: Vec<_> = n.loops.loops.ids().filter(|c| n.loops.loops[*c].parent == l).collect();
        if children.iter().any(|c| n.shape[*c].as_ref().is_none_or(|x| !x.innermost)) || n.loops.loops[l].blocks.iter().any(|b| never_vectorized(f, *b)) {
            continue;
        }
        s.focus(l);
        let turns: Vec<Option<u64>> = shape.exits.iter().filter_map(|e| Some(s.exit_trip(l, e.0)?.known)).collect();
        if turns.iter().all(|t| t.is_some_and(|k| k < FEWEST_TURNS)) {
            continue;
        }
        let mut inner = vec![];
        for c in &children {
            let child = n.shape[*c].as_ref().unwrap();
            s.focus(*c);
            let trip = child.exits.iter().filter_map(|e| s.exit_trip(*c, e.0)?.known).min();
            let Some(k) = trip.filter(|k| (1..=NEST_TRIP).contains(k)) else { break };
            inner.push((child.header, k));
        }
        if inner.len() == children.len() {
            found.push(Opening { outer: shape.header, inner });
        }
    }
    found
}

fn never_vectorized(f: &Function, b: Block) -> bool {
    !matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. }) || f.blocks[b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. }))
}

pub fn open_nests(f: &mut Function, k: &mut Known, m: &Module, cpu: &Cpu) -> bool {
    let mut nests = openings(f, &k.nest(f));
    while !nests.is_empty() {
        let mut trial = f.clone();
        let mut known = k.anew();
        crate::loops::unroll::full_where(&mut trial, &mut known, |h| nests.iter().any(|x| x.inner.iter().any(|i| i.0 == h)));
        crate::loops::canon::run(&mut trial, &mut known);
        answers::on_edges(&mut trial, &mut known);
        crate::loops::licm::run(&mut trial, &mut known, m);
        crate::loops::canon::simplify(&mut trial, &mut known);
        let cfg = known.cfg(&trial).0;
        crate::control::fold_constants(&mut trial, &cfg);
        known.insts();
        if crate::control::thread_edges(&mut trial, &cfg, false) {
            known = k.anew();
            crate::loops::canon::run(&mut trial, &mut known);
            crate::loops::canon::simplify(&mut trial, &mut known);
        }
        let mut open = Costs::new(&trial, known.nest(&trial), m);
        let open: Vec<Option<f64>> = nests.iter().map(|x| open.cycles(cpu, x.outer)).collect();
        let open: Vec<Option<f64>> = nests.iter().zip(open).map(|(x, o)| alike::cycles(&mut trial, &mut known, m, cpu, x.outer, o).or(o)).collect();
        let tried = nests.len();
        if open.iter().any(|o| o.is_some()) {
            let mut closed = Costs::new(f, k.nest(f), m);
            let better: Vec<Option<f64>> = nests
                .iter()
                .zip(open)
                .map(|(x, open)| {
                    let open = open?;
                    let closed: Option<f64> = x.inner.iter().map(|(h, k)| Some(closed.cycles(cpu, *h)? * *k as f64)).sum();
                    closed.is_none_or(|c| open < c).then_some(open)
                })
                .collect();
            let mut better = better.into_iter();
            nests.retain(|x| better.next().unwrap().is_some_and(|open| outer::cycles(f, k, m, cpu, x.outer).is_none_or(|rows| open < rows)));
        } else {
            nests.clear();
        }
        if nests.len() == tried {
            *f = trial;
            *k = known;
            return true;
        }
    }
    false
}

pub struct Costs<'a> {
    f: &'a Function,
    n: Rc<Nest>,
    alias: Alias<'a>,
}

impl<'a> Costs<'a> {
    pub fn new(f: &'a Function, n: Rc<Nest>, m: &'a Module) -> Costs<'a> {
        let alias = Alias::new(f, &n, m);
        Costs { f, n, alias }
    }
    pub fn cycles(&mut self, cpu: &Cpu, header: Block) -> Option<f64> {
        self.plan(cpu, header).map(|p| p.cycles)
    }
    fn plan(&mut self, cpu: &Cpu, header: Block) -> Option<plan::Plan> {
        let Costs { f, n, alias } = self;
        let l = n.loops.of[header].some().filter(|l| n.shape[*l].as_ref().is_some_and(|s| s.header == header && s.innermost))?;
        let mut s = Scev::new(f, n);
        s.focus(l);
        alias.depth = n.loops.loops[l].depth;
        plan::Planner { s: &mut s, alias, l, users: FxHashMap::default(), max_vf: u32::MAX, most_left: None, cpu }.plan()
    }
    pub fn cycles_of_all_turns(&mut self, cpu: &Cpu, header: Block, turns: u64) -> Option<f64> {
        let p = self.plan(cpu, header)?;
        let around = if p.disappears_at(p.vf) {
            FOLDING * p.reds.iter().filter(|r| r.bits.is_none()).count() as f64
        } else {
            AROUND_VECTORS
        };
        Some(p.cycles * turns as f64 + around)
    }
}

fn round(f: &mut Function, k: &mut Known, m: &Module, cpu: &Cpu, out: &mut Vectorized, only: Option<&FxHashMap<Block, Narrower>>) -> Vec<Built> {
    let n = k.nest(f);
    if n.loops.loops.is_empty() {
        return vec![];
    }
    let (mut plans, mut groups, mut appends) = (vec![], vec![], vec![]);
    {
        let mut alias = Alias::new(f, &n, m);
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            let rare = |h: Block| f.attrs.narrow && only.is_none() && n.cold.contains(h.0 as usize);
            let Some(shape) = n.shape[l].as_ref().filter(|x| x.innermost && !rare(x.header)) else { continue };
            let max_vf = match only {
                Some(o) => match o.get(&shape.header) {
                    Some(k) => k.vf,
                    None => continue,
                },
                None => u32::MAX,
            };
            s.focus(l);
            alias.depth = n.loops.loops[l].depth;
            let most_left = only.and_then(|o| o.get(&shape.header)).map(|x| x.most_left);
            let mut pl = plan::Planner { s: &mut s, alias: &alias, l, users: FxHashMap::default(), max_vf, most_left, cpu };
            let plan = pl.plan();
            if only.is_none() {
                s.assume_turns(l, None);
                groups.extend(alike::survey(&mut s, &alias, l).map(|t| (t, plan.as_ref().map(|p| p.cycles))));
                if plan.is_none() {
                    s.assume_turns(l, None);
                    appends.extend(append::survey(&mut s, &alias, l, cpu));
                }
            }
            plans.extend(plan);
        }
    }
    let mut built = vec![];
    for (t, cycles) in &groups {
        let Some(d) = alike::build(f, t, *cycles, cpu) else { continue };
        plans.retain(|p| p.shape.header != d.header);
        out.remainders.push(d.header);
        out.vector_headers.push(d.vector);
        built.push(Built { header: d.header, narrower: Some(d.rest) });
    }
    for t in &appends {
        let d = append::build(f, t);
        out.remainders.push(d.header);
        out.vector_headers.push(d.vector);
        built.push(Built { header: d.header, narrower: None });
    }
    if !plans.is_empty() || !built.is_empty() {
        k.blocks();
    }
    for p in &plans {
        let follows = only.and_then(|o| o[&p.shape.header].wide).filter(|_| p.masked.is_none() && p.covers_whole_trips());
        let d = r#gen::build(f, &n, p, follows);
        if only.is_none() {
            out.remainders.push(d.scalar_header);
        }
        out.vector_headers.push(d.vector_header);
        built.push(Built { header: d.scalar_header, narrower: cost::epilogue(cpu, f, p, n.loops.loops[p.l].depth > 1, only.is_some()).map(|vf| Narrower { vf, most_left: if p.clamp.is_some() || !p.flagged.is_empty() || !p.conflicts.is_empty() { u64::MAX } else { p.trip.known.map_or(p.vf as u64 - 1 + p.leave_one as u64, |k| p.left_of(k)) }, wide: p.covers_whole_trips().then_some(d.vector_header) }) });
    }
    built
}
