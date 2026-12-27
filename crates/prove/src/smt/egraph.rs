use crate::term::{Arena, ByTerm, Op, Sort, T};
use dream_base::FxHashMap;

pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Reason {
    None,
    Lit(u32),
    Congruence,
    Swapped,
    SameSides,
    DistinctSides,
}

#[derive(Clone, Debug)]
pub struct ENode {
    pub t: T,
    pub root: u32,
    pub next: u32,
    size: u32,
    up: u32,
    why: Reason,
    pub parents: Vec<u32>,
    pub konst: u32,
    pub lit: u32,
    pub opaque: bool,
    args: u32,
}

enum Undo {
    Merge { small: u32, big: u32, parents: u32, konst: u32, edge: (u32, u32) },
    Sig { key: u64, old: u32 },
}

#[derive(Default)]
pub struct EGraph {
    pub nodes: Vec<ENode>,
    pub of: ByTerm,
    pub by_op: Vec<Vec<u32>>,
    args: Vec<u32>,
    sigs: FxHashMap<u64, u32>,
    undo: Vec<Undo>,
    queue: Vec<(u32, u32, Reason)>,
    pub truths: Vec<u32>,
    seen: Vec<u32>,
    walk: u32,
    explained: Vec<(u32, u32)>,
    stamp: u32,
}

pub fn is_constant(ar: &Arena, t: T) -> bool {
    matches!(ar.op(t), Op::True | Op::False | Op::Str) || ar.as_int(t).is_some()
}

pub fn is_opaque(ar: &Arena, t: T) -> bool {
    match ar.op(t) {
        Op::Not | Op::And | Op::Or | Op::Iff | Op::Le | Op::Forall | Op::Choice | Op::Wit => true,
        Op::Ite => ar.sort(t) == Sort::Bool,
        _ => ar.args(t).is_empty(),
    }
}

impl EGraph {
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.of.clear();
        self.by_op.iter_mut().for_each(|v| v.clear());
        self.by_op.resize(64, vec![]);
        self.args.clear();
        self.sigs.clear();
        self.undo.clear();
        self.queue.clear();
        self.truths.clear();
        self.seen.clear();
        self.explained.clear();
    }
    #[inline]
    pub fn root(&self, n: u32) -> u32 {
        self.nodes[n as usize].root
    }
    pub fn root_of(&self, t: T) -> Option<u32> {
        self.of.get(&t).map(|n| self.root(*n))
    }
    #[inline]
    pub fn node_arg(&self, n: u32, i: usize) -> u32 {
        self.args[self.nodes[n as usize].args as usize + i]
    }
    pub fn members(&self, n: u32) -> impl Iterator<Item = u32> + '_ {
        let mut c = Some(n);
        std::iter::from_fn(move || {
            let r = c?;
            let x = self.nodes[r as usize].next;
            c = (x != n).then_some(x);
            Some(r)
        })
    }
    pub fn add(&mut self, ar: &Arena, t: T, lit: u32) -> u32 {
        let id = self.nodes.len() as u32;
        let konst = if is_constant(ar, t) { id } else { NONE };
        let opaque = is_opaque(ar, t);
        self.nodes.push(ENode { t, root: id, next: id, size: 1, up: NONE, why: Reason::None, parents: vec![], konst, lit, opaque, args: self.args.len() as u32 });
        self.seen.push(0);
        self.of.insert(t, id);
        self.by_op[ar.op(t) as usize].push(id);
        if !opaque {
            for a in ar.args(t) {
                let a = self.of[a];
                self.args.push(a);
                let r = self.root(a) as usize;
                if self.nodes[r].parents.last() != Some(&id) {
                    self.nodes[r].parents.push(id);
                }
            }
            self.resign(ar, id);
        }
        id
    }
    fn signature(&self, ar: &Arena, n: u32) -> u64 {
        use std::hash::Hasher;
        let t = self.nodes[n as usize].t;
        let nd = ar.node(t);
        let mut h = dream_base::hash::FxHasher::default();
        h.write_u64(nd.op as u64 | (nd.k.0 as u64) << 8);
        if nd.op == Op::Lin {
            h.write_u64(ar.lin_const(t) as u64);
            for c in ar.lin_coefs(t) {
                h.write_u64(*c as u64);
            }
        } else {
            h.write_u64(nd.payload);
        }
        if nd.op == Op::Eq {
            let (a, b) = (self.root(self.node_arg(n, 0)), self.root(self.node_arg(n, 1)));
            h.write_u64((a.min(b) as u64) << 32 | a.max(b) as u64);
        } else {
            for i in 0..ar.args(t).len() {
                h.write_u32(self.root(self.node_arg(n, i)));
            }
        }
        h.finish()
    }
    pub fn congruent(&self, ar: &Arena, a: u32, b: u32) -> Option<Reason> {
        let (ta, tb) = (self.nodes[a as usize].t, self.nodes[b as usize].t);
        let (x, y) = (ar.node(ta), ar.node(tb));
        if x.op != y.op || x.k != y.k || ar.args(ta).len() != ar.args(tb).len() {
            return None;
        }
        let same = if x.op == Op::Lin { ar.lin_const(ta) == ar.lin_const(tb) && ar.lin_coefs(ta) == ar.lin_coefs(tb) } else { x.payload == y.payload };
        let agree = |i: usize, j: usize| self.root(self.node_arg(a, i)) == self.root(self.node_arg(b, j));
        if same && (0..ar.args(ta).len()).all(|i| agree(i, i)) {
            Some(Reason::Congruence)
        } else if x.op == Op::Eq && agree(0, 1) && agree(1, 0) {
            Some(Reason::Swapped)
        } else {
            None
        }
    }
    fn resign(&mut self, ar: &Arena, n: u32) {
        if ar.op(self.nodes[n as usize].t) == Op::Eq {
            let (a, b) = (self.root(self.node_arg(n, 0)), self.root(self.node_arg(n, 1)));
            if a == b {
                let t = self.of[&Arena::TRUE];
                self.queue.push((n, t, Reason::SameSides));
                return;
            }
            let (ka, kb) = (self.nodes[a as usize].konst, self.nodes[b as usize].konst);
            if ka != NONE && kb != NONE && ka != kb {
                let f = self.of[&Arena::FALSE];
                self.queue.push((n, f, Reason::DistinctSides));
            }
        }
        let key = self.signature(ar, n);
        if let Some(&m) = self.sigs.get(&key)
            && m != NONE
            && let Some(why) = self.congruent(ar, n, m)
        {
            if self.root(m) != self.root(n) {
                self.queue.push((n, m, why));
            }
            return;
        }
        let old = self.sigs.insert(key, n).unwrap_or(NONE);
        self.undo.push(Undo::Sig { key, old });
    }
    pub fn merge(&mut self, a: u32, b: u32, why: Reason) {
        self.queue.push((a, b, why));
    }
    pub fn propagate(&mut self, ar: &Arena) -> Result<(), Vec<u32>> {
        while let Some((a, b, why)) = self.queue.pop() {
            let (ra, rb) = (self.root(a), self.root(b));
            if ra == rb {
                continue;
            }
            let (a, b, small, big) = if self.nodes[ra as usize].size <= self.nodes[rb as usize].size { (a, b, ra, rb) } else { (b, a, rb, ra) };
            self.reroot(a);
            self.nodes[a as usize].up = b;
            self.nodes[a as usize].why = why;
            let (ks, kb) = (self.nodes[small as usize].konst, self.nodes[big as usize].konst);
            self.undo.push(Undo::Merge { small, big, parents: self.nodes[big as usize].parents.len() as u32, konst: kb, edge: (a, b) });
            if (ks != NONE) != (kb != NONE) {
                let side = if ks == NONE { small } else { big };
                let mut m = side;
                loop {
                    let n = &self.nodes[m as usize];
                    if n.lit != NONE {
                        self.truths.push(m);
                    }
                    m = n.next;
                    if m == side {
                        break;
                    }
                }
            }
            let mut m = small;
            loop {
                self.nodes[m as usize].root = big;
                m = self.nodes[m as usize].next;
                if m == small {
                    break;
                }
            }
            let (x, y) = (self.nodes[small as usize].next, self.nodes[big as usize].next);
            self.nodes[small as usize].next = y;
            self.nodes[big as usize].next = x;
            self.nodes[big as usize].size += self.nodes[small as usize].size;
            if kb == NONE {
                self.nodes[big as usize].konst = ks;
            }
            if ks != NONE && kb != NONE && ks != kb {
                self.queue.clear();
                let mut out = vec![];
                self.explain(ar, ks, kb, &mut out);
                self.backtrack(self.undo.len() - 1);
                return Err(out);
            }
            let ps = std::mem::take(&mut self.nodes[small as usize].parents);
            for &p in &ps {
                self.resign(ar, p);
            }
            if ks != NONE && kb == NONE || kb != NONE && ks == NONE {
                let of_big = if ks == NONE { vec![] } else { self.nodes[big as usize].parents.clone() };
                for &p in if ks == NONE { &ps } else { &of_big } {
                    if ar.op(self.nodes[p as usize].t) == Op::Eq {
                        self.resign(ar, p);
                    }
                }
            }
            self.nodes[big as usize].parents.extend_from_slice(&ps);
            self.nodes[small as usize].parents = ps;
        }
        Ok(())
    }
    fn reroot(&mut self, a: u32) {
        let (mut c, mut up, mut why) = (a, NONE, Reason::None);
        while c != NONE {
            let n = &mut self.nodes[c as usize];
            let (u, w) = (n.up, n.why);
            n.up = up;
            n.why = why;
            up = c;
            why = w;
            c = u;
        }
    }
    pub fn mark(&self) -> usize {
        self.undo.len()
    }
    pub fn backtrack(&mut self, mark: usize) {
        self.queue.clear();
        self.truths.clear();
        while self.undo.len() > mark {
            match self.undo.pop().unwrap() {
                Undo::Sig { key, old } => {
                    self.sigs.insert(key, old);
                }
                Undo::Merge { small, big, parents, konst, edge } => {
                    self.nodes[big as usize].parents.truncate(parents as usize);
                    self.nodes[big as usize].konst = konst;
                    self.nodes[big as usize].size -= self.nodes[small as usize].size;
                    let (x, y) = (self.nodes[small as usize].next, self.nodes[big as usize].next);
                    self.nodes[small as usize].next = y;
                    self.nodes[big as usize].next = x;
                    let mut m = small;
                    loop {
                        self.nodes[m as usize].root = small;
                        m = self.nodes[m as usize].next;
                        if m == small {
                            break;
                        }
                    }
                    let cut = if self.nodes[edge.0 as usize].up == edge.1 { edge.0 } else { edge.1 } as usize;
                    self.nodes[cut].up = NONE;
                    self.nodes[cut].why = Reason::None;
                }
            }
        }
    }
    fn unexplained(&mut self, from: u32) -> u32 {
        let mut end = from;
        while let (up, at) = self.explained[end as usize]
            && at == self.stamp
        {
            end = up;
        }
        let mut c = from;
        while c != end {
            c = std::mem::replace(&mut self.explained[c as usize].0, end);
        }
        end
    }
    pub fn explain(&mut self, ar: &Arena, a: u32, b: u32, out: &mut Vec<u32>) {
        let mut work = vec![(a, b)];
        self.stamp += 1;
        self.explained.resize(self.nodes.len(), (NONE, 0));
        while let Some((a, b)) = work.pop() {
            let (a, b) = (self.unexplained(a), self.unexplained(b));
            if a == b {
                continue;
            }
            self.walk += 1;
            let mut ends = [a, b];
            let mut lca = NONE;
            while lca == NONE {
                for c in &mut ends {
                    if *c == NONE {
                        continue;
                    }
                    if std::mem::replace(&mut self.seen[*c as usize], self.walk) == self.walk {
                        lca = *c;
                        break;
                    }
                    let up = self.nodes[*c as usize].up;
                    *c = if up == NONE { NONE } else { self.unexplained(up) };
                }
            }
            for s in [a, b] {
                let mut c = s;
                while c != lca {
                    let (up, why) = (self.nodes[c as usize].up, self.nodes[c as usize].why);
                    self.explained[c as usize] = (up, self.stamp);
                    match why {
                        Reason::Lit(l) => out.push(l),
                        Reason::Congruence => {
                            let n = ar.args(self.nodes[c as usize].t).len();
                            work.extend((0..n).map(|i| (self.node_arg(c, i), self.node_arg(up, i))));
                        }
                        Reason::Swapped => {
                            work.push((self.node_arg(c, 0), self.node_arg(up, 1)));
                            work.push((self.node_arg(c, 1), self.node_arg(up, 0)));
                        }
                        Reason::SameSides | Reason::DistinctSides => {
                            let e = if ar.op(self.nodes[c as usize].t) == Op::Eq { c } else { up };
                            let (x, y) = (self.node_arg(e, 0), self.node_arg(e, 1));
                            if why == Reason::SameSides {
                                work.push((x, y));
                            } else {
                                let k = |n: u32| self.nodes[self.root(n) as usize].konst;
                                work.push((x, k(x)));
                                work.push((y, k(y)));
                            }
                        }
                        Reason::None => unreachable!(),
                    }
                    c = self.unexplained(up);
                }
            }
        }
        out.sort();
        out.dedup();
    }
}
