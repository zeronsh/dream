use super::graph::Components;
use crate::versions::{Version, Versions};
use dream_base::hash::FxHasher;
use dream_base::{BitSet, FxHashMap, List, par};
use dream_ir::*;
use std::hash::{Hash, Hasher};

fn hash_ops(f: &Function) -> u64 {
    let mut h = FxHasher::default();
    f.sig.hash(&mut h);
    h.write_usize(f.insts.len());
    h.write_usize(f.blocks.len());
    for bd in f.blocks.iter() {
        h.write_usize(bd.insts.len());
        for &i in &bd.insts {
            match f.insts[i].op {
                Inst::Call(Callee::Func(_), l) => f.vals[l].hash(&mut h),
                Inst::FuncAddr(_) => {}
                op => op.hash(&mut h),
            }
            if f.insts[i].op.may_trap() {
                f.spans[i].hash(&mut h);
            }
        }
        std::mem::discriminant(&bd.term).hash(&mut h);
    }
    h.finish()
}

const FEW: usize = 8;
const OWN: u64 = u64::MAX;
const LARGEST_CYCLE: usize = 16;

struct Same<'a> {
    a: &'a Function,
    b: &'a Function,
    home: &'a [FuncId],
    pairs: &'a [(FuncId, FuncId)],
}
impl Same<'_> {
    fn func(&self, g: FuncId, h: FuncId) -> bool {
        self.home[g.0 as usize] == self.home[h.0 as usize] || self.pairs.contains(&(g, h))
    }
    fn list(&self, l: List<Value>, r: List<Value>) -> bool {
        self.a.vals[l] == self.b.vals[r]
    }
    fn target(&self, t: Target, u: Target) -> bool {
        t.block == u.block && self.list(t.args, u.args)
    }
    fn callee(&self, c: Callee, d: Callee) -> bool {
        match (c, d) {
            (Callee::Func(g), Callee::Func(h)) => self.func(g, h),
            _ => c == d,
        }
    }
    fn inst(&self, i: InstId, j: InstId) -> bool {
        let (m, n) = (&self.a.insts[i], &self.b.insts[j]);
        if m.first != n.first || m.count != n.count || m.op.may_trap() && self.a.spans[i] != self.b.spans[j] {
            return false;
        }
        match (m.op, n.op) {
            (Inst::Call(c, l), Inst::Call(d, r)) => self.callee(c, d) && self.list(l, r),
            (Inst::Syscall(l), Inst::Syscall(r)) => self.list(l, r),
            (Inst::FuncAddr(g), Inst::FuncAddr(h)) => self.func(g, h),
            (Inst::Vconst(t, c), Inst::Vconst(u, d)) => t == u && self.a.consts[c] == self.b.consts[d],
            (Inst::Shuffle(p, q, c), Inst::Shuffle(r, s, d)) => p == r && q == s && self.a.consts[c] == self.b.consts[d],
            (p, q) => p == q,
        }
    }
    fn term(&self, t: &Term, u: &Term) -> bool {
        match (*t, *u) {
            (Term::Jump(t), Term::Jump(u)) => self.target(t, u),
            (Term::Br { cond, then, els, .. }, Term::Br { cond: c, then: t, els: e, .. }) => cond == c && self.target(then, t) && self.target(els, e),
            (Term::Switch { val, cases, default }, Term::Switch { val: v, cases: c, default: d }) => {
                val == v && self.target(default, d) && cases.len() == c.len() && self.a.cases[cases].iter().zip(&self.b.cases[c]).all(|(p, q)| p.0 == q.0 && self.target(p.1, q.1))
            }
            (Term::Ret(l), Term::Ret(r)) | (Term::Fail(l), Term::Fail(r)) => self.list(l, r),
            (Term::Invoke { callee, args, ok, err }, Term::Invoke { callee: c, args: a, ok: o, err: e }) => self.callee(callee, c) && self.list(args, a) && self.target(ok, o) && self.target(err, e),
            (Term::TailCall(c, l), Term::TailCall(d, r)) => self.callee(c, d) && self.list(l, r),
            (Term::Trap(c), Term::Trap(d)) => c == d,
            (Term::Unreachable, Term::Unreachable) | (Term::None, Term::None) => true,
            _ => false,
        }
    }
    fn check(&self) -> bool {
        let (a, b) = (self.a, self.b);
        a.sig == b.sig
            && a.attrs == b.attrs
            && a.blocks.len() == b.blocks.len()
            && a.values.raw == b.values.raw
            && a.slots.raw == b.slots.raw
            && a.alias.raw == b.alias.raw
            && a.blocks.iter().zip(b.blocks.iter()).all(|(x, y)| {
                x.params == y.params
                    && x.insts.len() == y.insts.len()
                    && x.insts.iter().zip(&y.insts).all(|(i, j)| self.inst(*i, *j))
                    && self.term(&x.term, &y.term)
                    && (!matches!(x.term, Term::Trap(_)) || x.term_span == y.term_span)
            })
    }
}

#[derive(Clone, Default)]
pub struct Merged {
    pub given: Vec<Version>,
    hashes: Vec<u64>,
    pub home: Vec<FuncId>,
    keys: Vec<u64>,
    pub kept: Vec<Version>,
}

impl Merged {
    pub fn home(&self, f: FuncId) -> Option<FuncId> {
        self.home.get(f.0 as usize).copied()
    }
    fn moved(&self, f: FuncId) -> bool {
        self.home[f.0 as usize] != f
    }
    pub fn settle(&mut self) {
        self.keys.sort_unstable();
    }
    pub fn moved_since(&self, before: &Merged) -> bool {
        before.home.iter().zip(&self.home).any(|(a, b)| a != b)
    }
}

fn that_pick_the_next(m: &Module, versions: &Versions, given: &[Version]) -> BitSet {
    let mut picks = BitSet::new(given.len());
    let mut found = vec![];
    let mut handed_on: FxHashMap<FuncId, Vec<FuncId>> = FxHashMap::default();
    for (i, version) in given.iter().enumerate() {
        let f = FuncId(i as u32);
        if !version.is_some() || m.decls[f].sig.conv != Conv::Chain {
            continue;
        }
        for b in versions.get(*version).blocks.iter() {
            match b.term {
                Term::TailCall(Callee::Indirect(..), _) => found.push(f),
                Term::TailCall(Callee::Func(to), _) => handed_on.entry(to).or_default().push(f),
                _ => {}
            }
        }
    }
    while let Some(f) = found.pop() {
        if picks.insert(f.0 as usize) {
            found.extend(handed_on.remove(&f).unwrap_or_default());
        }
    }
    picks
}

fn is_merged_alone(m: &Module, f: FuncId, picks: &BitSet) -> bool {
    let d = &m.decls[f].attrs;
    d.is_told_apart || d.export || d.task_entry || d.block.is_some() || m.entry == Some(f) || picks.contains(f.0 as usize)
}

fn mixed(h: u64, x: u64) -> u64 {
    (h.rotate_left(5) ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn key(hash: u64, own: FuncId, functions: impl Iterator<Item = FuncId>, home: &[FuncId]) -> u64 {
    functions.fold(hash, |h, c| mixed(h, if c == own { OWN } else { home[c.0 as usize].0 as u64 }))
}

fn by_color(members: &[FuncId], versions: &Versions, given: &[Version], hashes: &[u64], home: &[FuncId]) -> Option<(u64, Vec<FuncId>)> {
    let place = |f: FuncId| members.iter().position(|m| *m == f);
    let links: Vec<Vec<Result<usize, u64>>> = members.iter().map(|f| versions.links(given[f.0 as usize]).functions().map(|c| place(c).ok_or(home[c.0 as usize].0 as u64)).collect()).collect();
    let mut colors: Vec<u64> = members.iter().map(|f| hashes[f.0 as usize]).collect();
    for _ in 0..members.len() {
        colors = links.iter().zip(&colors).map(|(l, own)| l.iter().fold(*own, |h, c| mixed(h, c.map_or_else(|x| x, |k| colors[k])))).collect();
    }
    let mut order: Vec<(u64, FuncId)> = colors.into_iter().zip(members.iter().copied()).collect();
    order.sort_unstable();
    let is_told_apart = order.windows(2).all(|w| w[0].0 != w[1].0);
    is_told_apart.then(|| (order.iter().fold(0, |h, c| mixed(h, c.0)), order.into_iter().map(|c| c.1).collect()))
}

fn with_the_same_homes(m: &mut Module, versions: &mut Versions, given: &[Version], comps: &Components, last: &Merged, undo: &mut Vec<(GlobalId, u32, FuncId)>) -> Option<Merged> {
    if given.len() != last.given.len() {
        return None;
    }
    let changed: Vec<FuncId> = (0..given.len()).filter(|i| given[*i] != last.given[*i]).map(|i| FuncId(i as u32)).take(FEW + 1).collect();
    if changed.len() > FEW {
        return None;
    }
    let home = &last.home;
    let picks = that_pick_the_next(m, versions, given);
    let mut hashes = vec![];
    for f in &changed {
        let i = f.0 as usize;
        let has_a_double = home.iter().enumerate().any(|(j, h)| (j == i) != (h == f));
        let at = comps.members.iter().position(|g| g == f)?;
        let c = comps.start.partition_point(|s| *s as usize <= at) - 1;
        if has_a_double || comps.members(c).len() > 1 {
            return None;
        }
        let hash = hash_ops(versions.get(given[i]));
        let key = key(hash, *f, versions.links(given[i]).functions(), home);
        if !is_merged_alone(m, *f, &picks) && last.keys.binary_search(&key).is_ok() {
            return None;
        }
        hashes.push((hash, key));
    }
    let is_new = |k: usize| !hashes[..k].iter().any(|h| h.1 == hashes[k].1);
    if !(0..hashes.len()).all(is_new) {
        return None;
    }
    let mut all = Merged { given: given.to_vec(), keys: vec![], ..last.clone() };
    for (f, (hash, _)) in changed.iter().zip(hashes) {
        all.hashes[f.0 as usize] = hash;
        all.kept[f.0 as usize] = given[f.0 as usize];
    }
    lead_home(m, versions, &changed, &mut all, undo);
    Some(all)
}

pub fn merge(m: &mut Module, versions: &mut Versions, given: Vec<Version>, comps: &Components, last: Option<(&Merged, bool)>, undo: &mut Vec<(GlobalId, u32, FuncId)>) -> Merged {
    if let Some((last, true)) = last
        && let Some(merged) = with_the_same_homes(m, versions, &given, comps, last, undo)
    {
        return merged;
    }
    let last = last.map(|l| l.0);
    let n = given.len();
    let same = |given: &[Version], f: usize| last.is_some_and(|l| l.given.get(f) == Some(&given[f]));
    let hashes = par::par_map(n, 16, |i| if same(&given, i) { last.unwrap().hashes[i] } else if given[i].is_some() { hash_ops(versions.get(given[i])) } else { 0 });
    let mut home: Vec<FuncId> = (0..n as u32).map(FuncId).collect();
    let mut first: FxHashMap<u64, FuncId> = FxHashMap::with_capacity_and_hasher(comps.members.len(), Default::default());
    let mut next: Vec<FuncId> = vec![FuncId::NONE; n];
    let mut settled = BitSet::new(n);
    let picks = that_pick_the_next(m, versions, &given);
    let mut taken: Vec<FuncId> = vec![FuncId::NONE; last.map_or(0, |l| l.home.len())];
    let mut keys = vec![];
    let mut merged = 0;
    let mut cycles: FxHashMap<u64, Vec<Vec<FuncId>>> = FxHashMap::default();
    for c in 0..comps.len() {
        let members = comps.members(c);
        if members.len() > 1 {
            if members.len() > LARGEST_CYCLE || members.iter().any(|f| is_merged_alone(m, *f, &picks)) {
                continue;
            }
            let Some((key, order)) = by_color(members, versions, &given, &hashes, &home) else { continue };
            let others = cycles.entry(key).or_default();
            let is_double = |other: &&Vec<FuncId>| {
                let pairs: Vec<(FuncId, FuncId)> = order.iter().copied().zip(other.iter().copied()).collect();
                let body = |f: FuncId| versions.get(given[f.0 as usize]);
                order.len() == other.len() && pairs.iter().all(|(f, g)| Same { a: body(*f), b: body(*g), home: &home, pairs: &pairs }.check())
            };
            match others.iter().find(is_double).cloned() {
                Some(other) => {
                    order.iter().zip(other).for_each(|(f, g)| home[f.0 as usize] = g);
                    merged += order.len();
                }
                None => others.push(order),
            }
            continue;
        }
        let [g] = *members else { continue };
        let i = g.0 as usize;
        if is_merged_alone(m, g, &picks) {
            continue;
        }
        let version = given[i];
        let functions = || versions.links(version).functions();
        let was = last.filter(|l| same(&given, i) && functions().all(|c| l.home(c) == Some(home[c.0 as usize]))).map(|l| l.home[i].0 as usize);
        if let Some(home_then) = was {
            settled.insert(i);
            if taken[home_then].is_some() {
                home[i] = taken[home_then];
                merged += 1;
                continue;
            }
        }
        let key = key(hashes[i], g, functions(), &home);
        if versions.keep && last.is_none() {
            keys.push(key);
        }
        let mut other = first.get(&key).copied().unwrap_or(FuncId::NONE);
        while other.is_some() {
            let known_to_differ = was.is_some() && settled.contains(other.0 as usize);
            if !known_to_differ && (Same { a: versions.get(version), b: versions.get(given[other.0 as usize]), home: &home, pairs: &[(g, other)] }).check() {
                break;
            }
            other = next[other.0 as usize];
        }
        if other.is_some() {
            home[i] = other;
            merged += 1;
        } else {
            next[i] = first.insert(key, g).unwrap_or(FuncId::NONE);
        }
        if let Some(home_then) = was {
            taken[home_then] = home[i];
        }
    }
    let mut all = Merged { kept: given.clone(), given, hashes, home, keys };
    if merged != 0 {
        let mut again = vec![];
        for f in 0..n {
            if all.home[f].0 as usize != f {
                all.kept[f] = Version::NONE;
                continue;
            }
            if !all.kept[f].is_some() || !versions.links(all.kept[f]).functions().any(|g| all.moved(g)) {
                continue;
            }
            let as_before = |l: &&Merged| same(&all.given, f) && l.kept[f].is_some() && versions.links(all.kept[f]).functions().all(|g| l.home.get(g.0 as usize) == Some(&all.home[g.0 as usize]));
            match last.filter(as_before) {
                Some(l) => all.kept[f] = l.kept[f],
                None => again.push(FuncId(f as u32)),
            }
        }
        lead_home(m, versions, &again, &mut all, undo);
    }
    all
}

fn lead_home(m: &mut Module, versions: &mut Versions, again: &[FuncId], all: &mut Merged, undo: &mut Vec<(GlobalId, u32, FuncId)>) {
    for (id, g) in m.globals.iter_mut().enumerate() {
        for (k, (_, s, _)) in g.relocs.iter_mut().enumerate() {
            if let Sym::Func(f) = s
                && all.moved(*f)
            {
                undo.push((GlobalId(id as u32), k as u32, *f));
                *f = all.home[f.0 as usize];
            }
        }
    }
    let again: Vec<(FuncId, Version)> = again.iter().map(|f| (*f, all.kept[f.0 as usize])).filter(|(_, v)| versions.links(*v).functions().any(|g| all.moved(g))).collect();
    let new = versions.change(&again, |_, _, mut f| {
        redirect(&mut f, &all.home);
        f
    });
    let new = versions.add_all(new.into_iter().map(Some).collect());
    again.iter().zip(new).for_each(|((f, _), v)| all.kept[f.0 as usize] = v);
}

fn redirect(f: &mut Function, home: &[FuncId]) {
    let fix = |g: &mut FuncId| *g = home[g.0 as usize];
    for node in f.insts.iter_mut() {
        if let Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) = &mut node.op {
            fix(g);
        }
    }
    for b in f.blocks.iter_mut() {
        if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = &mut b.term {
            fix(g);
        }
    }
}
