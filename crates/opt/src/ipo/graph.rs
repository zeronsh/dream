use dream_base::par;
use dream_ir::*;

pub const GLOBAL: u32 = 1 << 31;

#[derive(Clone, Copy, Default, PartialEq)]
pub struct Links<'a> {
    pub calls: &'a [u32],
    pub refs: &'a [u32],
}
impl<'a> Links<'a> {
    pub fn functions(self) -> impl Iterator<Item = FuncId> + 'a {
        self.calls.iter().chain(self.refs).filter(|t| **t < GLOBAL).map(|t| FuncId(*t))
    }
}

#[derive(Default)]
pub struct Outgoing {
    pub calls: Vec<u32>,
    pub refs: Vec<u32>,
}

pub fn scan(f: &Function) -> Outgoing {
    let mut out = Outgoing::default();
    for b in f.blocks.iter() {
        for i in &b.insts {
            match f.insts[*i].op {
                Inst::Call(Callee::Func(g), _) => out.calls.push(g.0),
                Inst::FuncAddr(g) => out.refs.push(g.0),
                Inst::GlobalAddr(g, _) => out.refs.push(GLOBAL | g.0),
                _ => {}
            }
        }
        if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = b.term {
            out.calls.push(g.0);
        }
    }
    out
}

#[derive(Clone, Default, PartialEq)]
pub struct Order {
    pub functions: Vec<FuncId>,
    pub globals: Vec<GlobalId>,
}

struct Ranks {
    functions: Vec<u32>,
    globals: Vec<u32>,
}

#[derive(Clone)]
pub struct CallGraph {
    start: Vec<u32>,
    edges: Vec<u32>,
    pub sites: Vec<u32>,
    pub addressed: Vec<bool>,
    pub defined: Vec<bool>,
    nodes: Option<Vec<FuncId>>,
    functions: usize,
}

#[derive(Clone)]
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
        let outgoing = par::par_map(m.decls.len(), 16, |i| m.bodies.raw[i].as_ref().map(scan));
        CallGraph::of(m, None, |f| outgoing[f.0 as usize].as_ref().map(|o| Links { calls: &o.calls, refs: &o.refs }))
    }

    pub fn of<'l>(m: &Module, order: Option<&Order>, links: impl Fn(FuncId) -> Option<Links<'l>>) -> CallGraph {
        let nf = m.decls.len();
        let ranks = order.map(|o| {
            let mut r = Ranks { functions: vec![u32::MAX; nf], globals: vec![u32::MAX; m.globals.len()] };
            o.functions.iter().enumerate().for_each(|(k, f)| r.functions[f.0 as usize] = k as u32);
            o.globals.iter().enumerate().for_each(|(k, g)| r.globals[g.0 as usize] = k as u32);
            r
        });
        let functions = order.map_or(nf, |o| o.functions.len());
        let function = |f: u32| ranks.as_ref().map_or(f, |r| r.functions[f as usize]);
        let global = |g: u32| functions as u32 + ranks.as_ref().map_or(g, |r| r.globals[g as usize]);
        let node = |t: u32| if t < GLOBAL { function(t) } else { global(t & !GLOBAL) };
        let mut g = CallGraph { start: vec![0], edges: vec![], sites: vec![0; nf], addressed: vec![false; nf], defined: vec![false; nf], nodes: order.map(|o| o.functions.clone()), functions };
        for k in 0..functions {
            let f = order.map_or(FuncId(k as u32), |o| o.functions[k]);
            let Some(Links { calls, refs }) = links(f) else {
                g.start.push(g.edges.len() as u32);
                continue;
            };
            g.defined[f.0 as usize] = true;
            let from = g.edges.len();
            for &c in calls {
                g.sites[c as usize] += 1;
                g.edges.push(function(c));
            }
            for &r in refs {
                if r < GLOBAL {
                    g.addressed[r as usize] = true;
                }
                g.edges.push(node(r));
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
        let globals = order.map_or(m.globals.len(), |o| o.globals.len());
        for k in 0..globals {
            let id = order.map_or(GlobalId(k as u32), |o| o.globals[k]);
            for (_, s, _) in &m.globals[id].relocs {
                match s {
                    Sym::Func(f) => {
                        g.addressed[f.0 as usize] = true;
                        g.edges.push(function(f.0));
                    }
                    Sym::Global(x) => g.edges.push(global(x.0)),
                }
            }
            g.start.push(g.edges.len() as u32);
        }
        g
    }

    pub fn copies(&self, f: FuncId) -> u32 {
        let n = self.sites[f.0 as usize] + self.addressed[f.0 as usize] as u32;
        let large = n.next_power_of_two();
        if n <= large / 4 * 3 { large / 4 * 3 } else { large }
    }

    fn successors(&self, n: usize) -> &[u32] {
        &self.edges[self.start[n] as usize..self.start[n + 1] as usize]
    }

    fn callees_first(&self, nodes: &mut [u32], comp: &[u32], own: u32, placed: &mut [bool]) {
        let mut order = Vec::with_capacity(nodes.len());
        let mut walk: Vec<(u32, u32)> = vec![];
        for &root in nodes.iter() {
            if placed[root as usize] {
                continue;
            }
            placed[root as usize] = true;
            walk.push((root, 0));
            while let Some((v, k)) = walk.last_mut() {
                let v = *v;
                if let Some(&w) = self.successors(v as usize).get(*k as usize) {
                    *k += 1;
                    if (w as usize) < self.functions && comp[w as usize] == own && !placed[w as usize] {
                        placed[w as usize] = true;
                        walk.push((w, 0));
                    }
                    continue;
                }
                walk.pop();
                order.push(v);
            }
        }
        nodes.copy_from_slice(&order);
    }

    pub fn components(&self) -> Components {
        let (n, nf) = (self.start.len() - 1, self.functions);
        let function = |k: u32| self.nodes.as_ref().map_or(FuncId(k), |n| n[k as usize]);
        const UNSEEN: u32 = u32::MAX;
        let (mut index, mut low) = (vec![UNSEEN; n], vec![0u32; n]);
        let mut comp = vec![UNSEEN; n];
        let mut stack: Vec<u32> = vec![];
        let mut walk: Vec<(u32, u32)> = vec![];
        let mut nodes: Vec<u32> = vec![];
        let mut placed = vec![false; nf];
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
                    while let Some(w) = stack.pop() {
                        comp[w as usize] = comps;
                        if (w as usize) < nf {
                            nodes.push(w);
                        }
                        if w as usize == v {
                            break;
                        }
                    }
                    nodes.sort_unstable();
                    if nodes.len() > 1 {
                        self.callees_first(&mut nodes, &comp, comps, &mut placed);
                    }
                    out.members.extend(nodes.drain(..).map(function).filter(|f| self.defined[f.0 as usize]));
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
