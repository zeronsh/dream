pub mod cost;
pub mod r#gen;
pub mod plan;

use crate::loops::alias::Alias;
use crate::loops::scev::{Nest, Scev};
use dream_base::FxHashMap;
use dream_ir::{Block, Function, Module};

pub struct Vectorized {
    pub remainders: Vec<Block>,
    pub vector_headers: Vec<Block>,
}

struct Built {
    header: Block,
    narrower: Option<u32>,
}

pub fn run(f: &mut Function, m: &Module) -> Vectorized {
    let mut out = Vectorized { remainders: vec![], vector_headers: vec![] };
    let wide = round(f, m, &mut out, None);
    let again: FxHashMap<Block, u32> = wide.into_iter().filter_map(|b| Some((b.header, b.narrower?))).collect();
    if !again.is_empty() {
        crate::loops::canon::simplify(f);
        round(f, m, &mut out, Some(&again));
    }
    out
}

fn round(f: &mut Function, m: &Module, out: &mut Vectorized, only: Option<&FxHashMap<Block, u32>>) -> Vec<Built> {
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
            let mut pl = plan::Planner { s: &mut s, alias: &alias, l, users: FxHashMap::default(), max_vf };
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
