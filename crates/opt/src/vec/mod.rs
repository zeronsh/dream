pub mod cost;
pub mod divide;
pub mod r#gen;
pub mod plan;
pub mod slim;

use crate::loops::alias::Alias;
use crate::loops::scev::{Nest, Scev};
use dream_base::FxHashMap;
use dream_cpu::Cpu;
use dream_ir::{Block, Function, Module};

pub struct Vectorized {
    pub remainders: Vec<Block>,
    pub vector_headers: Vec<Block>,
}

struct Built {
    header: Block,
    narrower: Option<u32>,
}

pub fn run(f: &mut Function, m: &Module, cpu: &Cpu) -> Vectorized {
    let mut out = Vectorized { remainders: vec![], vector_headers: vec![] };
    let wide = round(f, m, cpu, &mut out, None);
    let again: FxHashMap<Block, u32> = wide.into_iter().filter_map(|b| Some((b.header, b.narrower?))).collect();
    if !again.is_empty() {
        crate::loops::canon::simplify(f);
        round(f, m, cpu, &mut out, Some(&again));
    }
    out
}

const NEST_TRIP: u64 = 16;

pub fn open_nests(f: &mut Function, m: &Module, cpu: &Cpu) -> bool {
    let n = Nest::compute(f);
    let mut nests: Vec<(Block, Vec<(Block, u64)>)> = vec![];
    {
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            let Some(shape) = n.shape[l].as_ref().filter(|x| !x.innermost) else { continue };
            let children: Vec<_> = n.loops.loops.ids().filter(|c| n.loops.loops[*c].parent == l).collect();
            let mut inner = vec![];
            for c in &children {
                let Some(child) = n.shape[*c].as_ref().filter(|x| x.innermost) else { break };
                s.focus(*c);
                let trip = child.exits.iter().filter_map(|e| s.exit_trip(*c, e.0)?.known).min();
                let Some(k) = trip.filter(|k| (1..=NEST_TRIP).contains(k)) else { break };
                inner.push((child.header, k));
            }
            if inner.len() == children.len() {
                nests.push((shape.header, inner));
            }
        }
    }
    let mut changed = false;
    for (outer, inner) in nests {
        let mut trial = f.clone();
        crate::loops::unroll::full_where(&mut trial, |h| inner.iter().any(|x| x.0 == h));
        crate::loops::canon::run(&mut trial);
        crate::loops::licm::run(&mut trial, m);
        crate::loops::canon::simplify(&mut trial);
        let Some(open) = cycles(&trial, m, cpu, outer) else { continue };
        let closed: Option<f64> = inner.iter().map(|(h, k)| Some(cycles(f, m, cpu, *h)? * *k as f64)).sum();
        if closed.is_none_or(|c| open < c) {
            *f = trial;
            changed = true;
        }
    }
    changed
}

fn cycles(f: &Function, m: &Module, cpu: &Cpu, header: Block) -> Option<f64> {
    let n = Nest::compute(f);
    let l = n.loops.loops.ids().find(|l| n.shape[*l].as_ref().is_some_and(|s| s.header == header && s.innermost))?;
    let mut alias = Alias::new(f, &n, m);
    let mut s = Scev::new(f, &n);
    s.focus(l);
    alias.depth = n.loops.loops[l].depth;
    plan::Planner { s: &mut s, alias: &alias, l, users: FxHashMap::default(), max_vf: u32::MAX, cpu }.plan().map(|p| p.cycles)
}

fn round(f: &mut Function, m: &Module, cpu: &Cpu, out: &mut Vectorized, only: Option<&FxHashMap<Block, u32>>) -> Vec<Built> {
    let n = Nest::compute(f);
    if n.loops.loops.is_empty() {
        return vec![];
    }
    let mut plans = vec![];
    {
        let mut alias = Alias::new(f, &n, m);
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            let Some(shape) = n.shape[l].as_ref().filter(|x| x.innermost) else { continue };
            let max_vf = match only {
                Some(o) => match o.get(&shape.header) {
                    Some(k) => *k,
                    None => continue,
                },
                None => u32::MAX,
            };
            s.focus(l);
            alias.depth = n.loops.loops[l].depth;
            let mut pl = plan::Planner { s: &mut s, alias: &alias, l, users: FxHashMap::default(), max_vf, cpu };
            plans.extend(pl.plan());
        }
    }
    let mut built = vec![];
    for p in &plans {
        let d = r#gen::build(f, &n, p);
        if only.is_none() {
            out.remainders.push(d.scalar_header);
        }
        out.vector_headers.push(d.vector_header);
        built.push(Built { header: d.scalar_header, narrower: cost::epilogue(f, p) });
    }
    built
}
