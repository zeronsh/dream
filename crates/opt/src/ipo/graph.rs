use dream_base::par;
use dream_ir::*;

pub struct CallGraph {
    pub start: Vec<u32>,
    pub edges: Vec<u32>,
    pub sites: Vec<u32>,
    pub addressed: Vec<bool>,
    pub defined: Vec<bool>,
}

#[derive(Default)]
struct Outgoing {
    calls: Vec<u32>,
    refs: Vec<u32>,
}

pub struct Components {
    pub start: Vec<u32>,
    pub members: Vec<FuncId>,
    pub dependents: Vec<Vec<u32>>,
    pub pending: Vec<u32>,
}
impl Components {
    pub fn len(&self) -> usize {
        self.pending.len()
    }
    pub fn members(&self, c: usize) -> &[FuncId] {
        &self.members[self.start[c] as usize..self.start[c + 1] as usize]
    }
}

impl CallGraph {
    pub fn build(m: &Module) -> CallGraph {
        let nf = m.decls.len();
        let scan = |i: usize| {
            let mut out = Outgoing::default();
            let Some(f) = &m.bodies.raw[i] else { return out };
            for b in f.blocks.iter() {
                for i in &b.insts {
                    match f.insts[*i].op {
                        Inst::Call(Callee::Func(g), _) => out.calls.push(g.0),
                        Inst::FuncAddr(g) => out.refs.push(g.0),
                        Inst::GlobalAddr(g, _) => out.refs.push(nf as u32 + g.0),
                        _ => {}
                    }
                }
                if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = b.term {
                    out.calls.push(g.0);
                }
            }
            out
        };
        let outgoing = par::par_map(nf, 16, scan);
        let mut g = CallGraph { start: vec![0], edges: vec![], sites: vec![0; nf], addressed: vec![false; nf], defined: m.bodies.iter().map(|b| b.is_some()).collect() };
        for o in &outgoing {
            let from = g.edges.len();
            for &c in &o.calls {
                g.sites[c as usize] += 1;
                g.edges.push(c);
            }
            for &r in &o.refs {
                if (r as usize) < nf {
                    g.addressed[r as usize] = true;
                }
                g.edges.push(r);
            }
            g.edges[from..].sort_unstable();
            let mut kept = from;
            for k in from..g.edges.len() {
                if k == from || g.edges[k] != g.edges[k - 1] {
                    let e = g.edges[k];
                    g.edges[kept] = e;
                    kept += 1;
                }
            }
            g.edges.truncate(kept);
            g.start.push(kept as u32);
        }
        for global in m.globals.iter() {
            for (_, s, _) in &global.relocs {
                match s {
                    Sym::Func(f) => {
                        g.addressed[f.0 as usize] = true;
                        g.edges.push(f.0);
                    }
                    Sym::Global(x) => g.edges.push(nf as u32 + x.0),
                }
            }
            g.start.push(g.edges.len() as u32);
        }
        g
    }

    pub fn successors(&self, n: usize) -> &[u32] {
        &self.edges[self.start[n] as usize..self.start[n + 1] as usize]
    }

    pub fn components(&self, m: &Module) -> Components {
        let (n, nf) = (self.start.len() - 1, m.decls.len());
        const UNSEEN: u32 = u32::MAX;
        let (mut index, mut low) = (vec![UNSEEN; n], vec![0u32; n]);
        let mut comp = vec![UNSEEN; n];
        let mut stack: Vec<u32> = vec![];
        let mut walk: Vec<(u32, u32)> = vec![];
        let mut out = Components { start: vec![0], members: vec![], dependents: vec![], pending: vec![] };
        let (mut next, mut comps) = (0, 0);
        for root in 0..n {
            if index[root] != UNSEEN {
                continue;
            }
            walk.push((root as u32, 0));
            while let Some((v, k)) = walk.last_mut() {
                let v = *v as usize;
                if *k == 0 {
                    index[v] = next;
                    low[v] = next;
                    next += 1;
                    stack.push(v as u32);
                }
                if let Some(&w) = self.successors(v).get(*k as usize) {
                    *k += 1;
                    let w = w as usize;
                    if index[w] == UNSEEN {
                        walk.push((w as u32, 0));
                    } else if comp[w] == UNSEEN {
                        low[v] = low[v].min(index[w]);
                    }
                    continue;
                }
                walk.pop();
                if let Some((p, _)) = walk.last() {
                    let p = *p as usize;
                    low[p] = low[p].min(low[v]);
                }
                if low[v] == index[v] {
                    let from = out.members.len();
                    while let Some(w) = stack.pop() {
                        comp[w as usize] = comps;
                        if (w as usize) < nf && m.bodies.raw[w as usize].is_some() {
                            out.members.push(FuncId(w));
                        }
                        if w as usize == v {
                            break;
                        }
                    }
                    out.members[from..].sort_unstable();
                    out.start.push(out.members.len() as u32);
                    comps += 1;
                }
            }
        }
        out.dependents = vec![vec![]; comps as usize];
        out.pending = vec![0; comps as usize];
        for v in 0..n {
            for &w in self.successors(v) {
                let (from, to) = (comp[v], comp[w as usize]);
                if from != to && out.dependents[to as usize].last() != Some(&from) {
                    out.dependents[to as usize].push(from);
                    out.pending[from as usize] += 1;
                }
            }
        }
        out
    }
}
