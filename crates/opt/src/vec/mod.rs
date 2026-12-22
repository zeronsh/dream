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

pub fn run(f: &mut Function, m: &Module) -> Vectorized {
    let mut out = Vectorized { remainders: vec![], vector_headers: vec![] };
    let n = Nest::compute(f);
    if n.loops.loops.is_empty() {
        return out;
    }
    let mut plans = vec![];
    {
        let mut alias = Alias::new(f, &n, m);
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            if n.shape[l].as_ref().is_some_and(|x| x.innermost) {
                s.focus(l);
                alias.depth = n.loops.loops[l].depth;
                let mut pl = plan::Planner { s: &mut s, alias: &alias, l, users: FxHashMap::default() };
                plans.extend(pl.plan());
            }
        }
    }
    for p in &plans {
        let d = r#gen::build(f, &n, p);
        out.remainders.push(d.scalar_header);
        out.vector_headers.push(d.vector_header);
    }
    out
}
