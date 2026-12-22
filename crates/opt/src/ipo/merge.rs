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

struct Same<'a> {
    a: &'a Function,
    b: &'a Function,
    home: &'a [FuncId],
}
impl Same<'_> {
    fn func(&self, g: FuncId, h: FuncId) -> bool {
        self.home[g.0 as usize] == self.home[h.0 as usize]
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
    home: Vec<FuncId>,
    pub kept: Vec<Version>,
}

impl Merged {
    pub fn home(&self, f: FuncId) -> Option<FuncId> {
        self.home.get(f.0 as usize).copied()
    }
    pub fn moved_since(&self, before: &Merged) -> bool {
        before.home.iter().zip(&self.home).any(|(a, b)| a != b)
    }
}

pub fn merge(m: &mut Module, versions: &mut Versions, given: Vec<Version>, comps: &Components, last: Option<&Merged>, undo: &mut Vec<(GlobalId, u32, FuncId)>) -> Merged {
    let n = given.len();
    let same = |f: usize| last.is_some_and(|l| l.given.get(f) == Some(&given[f]));
    let hashes = par::par_map(n, 16, |i| if same(i) { last.unwrap().hashes[i] } else if given[i].is_some() { hash_ops(versions.get(given[i])) } else { 0 });
    let mut home: Vec<FuncId> = (0..n as u32).map(FuncId).collect();
    let mut first: FxHashMap<u64, FuncId> = FxHashMap::with_capacity_and_hasher(comps.members.len(), Default::default());
    let mut next: Vec<FuncId> = vec![FuncId::NONE; n];
    let mut settled = BitSet::new(n);
    let mut taken: Vec<FuncId> = vec![FuncId::NONE; last.map_or(0, |l| l.home.len())];
    let mut merged = 0;
    for &g in &comps.members {
        let i = g.0 as usize;
        let d = &m.decls[g].attrs;
        if d.export || d.task_entry || m.entry == Some(g) {
            continue;
        }
        let version = given[i];
        let functions = || versions.links(version).functions();
        let was = last.filter(|l| same(i) && functions().all(|c| l.home(c) == Some(home[c.0 as usize]))).map(|l| l.home[i].0 as usize);
        if let Some(home_then) = was {
            settled.insert(i);
            if taken[home_then].is_some() {
                home[i] = taken[home_then];
                merged += 1;
                continue;
            }
        }
        let key = functions().fold(hashes[i], |h, c| (h.rotate_left(5) ^ home[c.0 as usize].0 as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut other = first.get(&key).copied().unwrap_or(FuncId::NONE);
        while other.is_some() {
            let known_to_differ = was.is_some() && settled.contains(other.0 as usize);
            if !known_to_differ && (Same { a: versions.get(version), b: versions.get(given[other.0 as usize]), home: &home }).check() {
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
    let mut kept = given.clone();
    if merged != 0 {
        let moved = |f: FuncId| home[f.0 as usize] != f;
        (0..n).filter(|f| moved(FuncId(*f as u32))).for_each(|f| kept[f] = Version::NONE);
        for (id, g) in m.globals.iter_mut().enumerate() {
            for (k, (_, s, _)) in g.relocs.iter_mut().enumerate() {
                if let Sym::Func(f) = s
                    && moved(*f)
                {
                    undo.push((GlobalId(id as u32), k as u32, *f));
                    *f = home[f.0 as usize];
                }
            }
        }
        let mut again = vec![];
        for f in 0..n {
            if !kept[f].is_some() || !versions.links(kept[f]).functions().any(moved) {
                continue;
            }
            let as_before = |l: &&Merged| same(f) && l.kept[f].is_some() && versions.links(kept[f]).functions().all(|g| l.home.get(g.0 as usize) == Some(&home[g.0 as usize]));
            match last.filter(as_before) {
                Some(l) => kept[f] = l.kept[f],
                None => again.push((FuncId(f as u32), kept[f])),
            }
        }
        let new = versions.change(&again, |_, _, mut f| {
            redirect(&mut f, &home);
            f
        });
        let new = versions.add_all(new.into_iter().map(Some).collect());
        again.iter().zip(new).for_each(|((f, _), v)| kept[f.0 as usize] = v);
    }
    Merged { given, hashes, home, kept }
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
