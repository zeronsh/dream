use dream_base::{FxHashMap, par};
use dream_ir::*;

pub const GLOBAL: u32 = 1 << 31;
const LARGEST_APART: usize = 500;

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
    of: Vec<u32>,
}
impl Components {
    pub fn settle(&mut self) {
        self.of = vec![];
    }
    pub fn len(&self) -> usize {
        self.pending.len()
    }
    pub fn members(&self, c: usize) -> &[FuncId] {
        &self.members[self.start[c] as usize..self.start[c + 1] as usize]
    }
    pub fn one_by_one<'c>(self, calls: impl Fn(FuncId) -> &'c [u32]) -> Components {
        let n = self.members.len();
        let mut place: FxHashMap<u32, u32> = FxHashMap::with_capacity_and_hasher(n, Default::default());
        let (mut dependents, mut pending) = (vec![vec![]; n], vec![0; n]);
        for (k, f) in self.members.iter().enumerate() {
            for callee in calls(*f).iter().filter_map(|g| place.get(g)) {
                dependents[*callee as usize].push(k as u32);
                pending[k] += 1;
            }
            place.insert(f.0, k as u32);
        }
        Components { start: (0..=n as u32).collect(), members: self.members, dependents, pending, of: vec![] }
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
        let mut out = Components { start: vec![0], members: vec![], dependents: vec![], pending: vec![], of: vec![] };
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
        out.of = comp;
        out
    }

    pub fn earlier_in_the_cycle(&self, all: &Components, c: usize) -> Vec<Vec<u32>> {
        const UNKNOWN: u32 = u32::MAX;
        let members = all.members(c);
        let mut place: FxHashMap<u32, u32> = FxHashMap::default();
        members.iter().enumerate().for_each(|(k, f)| _ = place.insert(f.0, k as u32));
        let inside: Vec<u32> = members.iter().map(|f| f.0).collect();
        let mut around: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut work = inside.clone();
        while let Some(v) = work.pop() {
            if around.contains_key(&v) {
                continue;
            }
            let next: Vec<u32> = self.successors(v as usize).iter().copied().filter(|w| all.of[*w as usize] == all.of[v as usize]).collect();
            work.extend(&next);
            around.insert(v, next);
        }
        let mut seen: FxHashMap<u32, u32> = FxHashMap::default();
        inside.iter().enumerate().map(|(k, f)| {
            let mut found = vec![];
            work.push(*f);
            while let Some(v) = work.pop() {
                for w in &around[&v] {
                    let at = place.get(w).copied().unwrap_or(UNKNOWN);
                    if at != UNKNOWN && at >= k as u32 || seen.insert(*w, k as u32) == Some(k as u32) {
                        continue;
                    }
                    if at != UNKNOWN {
                        found.push(at);
                    }
                    work.push(*w);
                }
            }
            found
        }).collect()
    }

    pub fn cycles_apart(&self, all: &Components) -> Components {
        let is_apart = |c: usize| (2..=LARGEST_APART).contains(&all.members(c).len());
        let mut out = Components { start: vec![0], members: all.members.clone(), dependents: vec![], pending: vec![], of: vec![] };
        let (mut first, mut last) = (vec![], vec![]);
        let mut add = |out: &mut Components, members: usize| {
            out.start.push(out.start[out.start.len() - 1] + members as u32);
            out.dependents.push(vec![]);
            out.pending.push(0);
            out.pending.len() as u32 - 1
        };
        for c in 0..all.len() {
            if !is_apart(c) {
                let own = add(&mut out, all.members(c).len());
                (first.push(own), last.push(own));
                continue;
            }
            let begin = add(&mut out, 0);
            let earlier = self.earlier_in_the_cycle(all, c);
            let end = begin + 1 + earlier.len() as u32;
            for below in earlier {
                let own = add(&mut out, 1);
                for b in std::iter::once(begin).chain(below.into_iter().map(|b| begin + 1 + b)) {
                    out.dependents[b as usize].push(own);
                    out.pending[own as usize] += 1;
                }
                out.dependents[own as usize].push(end);
            }
            add(&mut out, 0);
            out.pending[end as usize] = end - begin - 1;
            (first.push(begin), last.push(end));
        }
        for c in 0..all.len() {
            for d in &all.dependents[c] {
                let to = first[*d as usize];
                out.dependents[last[c] as usize].push(to);
                out.pending[to as usize] += 1;
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::BitSet;

    #[test]
    fn one_by_one_a_function_waits_only_for_those_it_calls_that_come_earlier() {
        let m = dream_ir::parse::parse_module(
            "func @top() export {\nb0:\n  call @a()\n  call @leaf()\n  call @leaf()\n  v0 = funcaddr @shown\n  ret\n}\nfunc @a() {\nb0:\n  call @b()\n  ret\n}\nfunc @b() {\nb0:\n  call @a()\n  call @leaf()\n  ret\n}\nfunc @shown() {\nb0:\n  ret\n}\nfunc @leaf() {\nb0:\n  ret\n}\n",
        )
        .unwrap();
        let calls: Vec<Vec<u32>> = m.bodies.iter().map(|f| {
            let mut calls = scan(f.as_ref().unwrap()).calls;
            calls.sort_unstable();
            calls.dedup();
            calls
        }).collect();
        let alone = CallGraph::build(&m).components().one_by_one(|f| &calls[f.0 as usize]);
        let name = |k: u32| &*m.decls[alone.members(k as usize)[0]].name;
        let mut waits: Vec<(&str, Vec<&str>)> = (0..alone.len() as u32).map(|k| (name(k), (0..k).filter(|c| alone.dependents[*c as usize].contains(&k)).map(name).collect())).collect();
        assert!(waits.iter().enumerate().all(|(k, w)| alone.pending[k] as usize == w.1.len()));
        waits.iter_mut().for_each(|w| w.1.sort_unstable());
        waits.sort_unstable();
        assert_eq!(waits, [("a", vec!["b"]), ("b", vec!["leaf"]), ("leaf", vec![]), ("shown", vec![]), ("top", vec!["a", "leaf"])]);
    }

    #[test]
    fn in_a_cycle_a_function_waits_for_the_earlier_ones_it_can_come_to_see() {
        let m = dream_ir::parse::parse_module(
            "global $table align 8 x0000000000000000 reloc 0 @e+0\nglobal $other align 8 x0000000000000000 reloc 0 @f+0\nfunc @top() export {\nb0:\n  call @a()\n  ret\n}\nfunc @a() {\nb0:\n  call @b()\n  call @c()\n  call @d()\n  ret\n}\nfunc @b() {\nb0:\n  call @a()\n  ret\n}\nfunc @c() {\nb0:\n  call @a()\n  ret\n}\nfunc @d() {\nb0:\n  v0 = global $table+0\n  v1 = global $other+0\n  ret\n}\nfunc @e() {\nb0:\n  call @c()\n  call @leaf()\n  ret\n}\nfunc @f() {\nb0:\n  v0 = global $table+0\n  ret\n}\nfunc @leaf() {\nb0:\n  ret\n}\n",
        )
        .unwrap();
        let graph = CallGraph::build(&m);
        let all = graph.components();
        let apart = graph.cycles_apart(&all);
        assert_eq!(apart.members, all.members);
        let tasks = apart.len();
        let mut waits = vec![BitSet::new(tasks); tasks];
        for t in 0..tasks {
            assert_eq!(apart.pending[t] as usize, (0..t).map(|b| apart.dependents[b].iter().filter(|d| **d == t as u32).count()).sum::<usize>());
            for b in (0..t).filter(|b| apart.dependents[*b].contains(&(t as u32))) {
                let below = waits[b].clone();
                below.iter().for_each(|x| _ = waits[t].insert(x));
                waits[t].insert(b);
            }
        }
        let task = |name: &str| (0..tasks).find(|t| apart.members(*t).iter().any(|f| &*m.decls[*f].name == name)).unwrap();
        let waits_for = |a: &str, b: &str| waits[task(a)].contains(task(b));
        let order: Vec<&str> = all.members.iter().map(|f| &*m.decls[*f].name).collect();
        assert_eq!(order, ["leaf", "b", "c", "d", "a", "e", "f", "top"]);
        assert!(order[1..7].iter().all(|f| waits_for("top", f) && waits_for(f, "leaf")));
        let of_the_cycle = |f: &str| -> String { order[1..7].iter().copied().filter(|g| waits_for(f, g)).collect() };
        assert_eq!(order[1..7].iter().map(|f| of_the_cycle(f)).collect::<Vec<_>>(), ["", "", "", "bcd", "bcda", "bcdae"]);
    }
}
