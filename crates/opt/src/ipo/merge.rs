use super::graph::Components;
use dream_base::hash::FxHasher;
use dream_base::{FxHashMap, List, par};
use dream_ir::*;
use std::hash::{Hash, Hasher};

fn hash_ops(f: &Function) -> (u64, Vec<FuncId>) {
    let mut h = FxHasher::default();
    let mut callees = vec![];
    f.sig.hash(&mut h);
    h.write_usize(f.insts.len());
    h.write_usize(f.blocks.len());
    for bd in f.blocks.iter() {
        h.write_usize(bd.insts.len());
        for &i in &bd.insts {
            match f.insts[i].op {
                Inst::Call(Callee::Func(g), l) => {
                    callees.push(g);
                    f.vals[l].hash(&mut h);
                }
                Inst::FuncAddr(g) => callees.push(g),
                op => op.hash(&mut h),
            }
            if f.insts[i].op.may_trap() {
                f.spans[i].hash(&mut h);
            }
        }
        std::mem::discriminant(&bd.term).hash(&mut h);
        if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = bd.term {
            callees.push(g);
        }
    }
    (h.finish(), callees)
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

pub fn merge(m: &mut Module, comps: &Components) -> usize {
    let n = m.bodies.len();
    let hashes = par::par_map(n, 16, |i| m.bodies.raw[i].as_ref().map(hash_ops));
    let mut home: Vec<FuncId> = (0..n as u32).map(FuncId).collect();
    let mut seen: FxHashMap<u64, Vec<FuncId>> = FxHashMap::default();
    let mut merged = 0;
    for &g in &comps.members {
        let d = &m.decls[g].attrs;
        let (Some((h, callees)), false) = (&hashes[g.0 as usize], d.export || d.task_entry || m.entry == Some(g)) else { continue };
        let key = callees.iter().fold(*h, |h, c| (h.rotate_left(5) ^ home[c.0 as usize].0 as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let bucket = seen.entry(key).or_default();
        let f = m.bodies[g].as_ref().unwrap();
        match bucket.iter().find(|o| Same { a: f, b: m.bodies[**o].as_ref().unwrap(), home: &home }.check()) {
            Some(o) => {
                home[g.0 as usize] = *o;
                merged += 1;
            }
            None => bucket.push(g),
        }
    }
    if merged == 0 {
        return 0;
    }
    for g in m.bodies.ids() {
        if home[g.0 as usize] != g {
            m.bodies[g] = None;
        }
    }
    for g in m.globals.iter_mut() {
        for (_, s, _) in &mut g.relocs {
            if let Sym::Func(f) = s {
                *f = home[f.0 as usize];
            }
        }
    }
    let bodies: Vec<std::sync::Mutex<&mut Function>> = m.bodies.iter_mut().flatten().map(std::sync::Mutex::new).collect();
    par::par_for(bodies.len(), 32, |i| redirect(&mut bodies[i].lock().unwrap(), &home));
    merged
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
