use super::term::*;
use dream_base::{BitSet, FxHashMap, IndexVec, List};
use dream_ir::cfg::reverse_postorder;
use dream_ir::*;

pub type N = u32;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Out {
    If(T, N, N),
    Do(T, T, N),
    Ret(Box<[T]>, T),
    Fail(Box<[T]>, T),
    Trap(TrapCode),
    Ub,
    Goto(Block, Box<[T]>, T),
}

#[derive(Default)]
pub struct Graph {
    pub nodes: Vec<Out>,
    index: FxHashMap<Out, N>,
    tokens: FxHashMap<T, T>,
}

pub struct Side<'a> {
    pub m: &'a Module,
    pub f: &'a Function,
    pub first: bool,
    pub slots: Vec<u32>,
    pub cuts: BitSet,
    pub live: IndexVec<Block, Vec<Value>>,
    pub leaves_slots: bool,
}

type Reaching = Option<(Vec<T>, T)>;

enum Step {
    Need(T),
    Check(T, TrapCode),
    Do(T, T),
}

pub fn liveness(f: &Function) -> IndexVec<Block, Vec<Value>> {
    let n = f.values.len();
    let rpo = reverse_postorder(f);
    let mut live: IndexVec<Block, BitSet> = IndexVec::from_elem(BitSet::new(n), f.blocks.len());
    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().rev() {
            let mut s = BitSet::new(n);
            f.successors(b, |t| {
                s.union_with(&live[t.block]);
            });
            f.term_operands(&f.blocks[b].term, |v| {
                s.insert(v.0 as usize);
            });
            if let Term::Invoke { ok, err, .. } = f.blocks[b].term {
                for t in [ok, err] {
                    f.vals[t.args].iter().for_each(|v| {
                        s.insert(v.0 as usize);
                    });
                }
            }
            for i in f.blocks[b].insts.iter().rev() {
                f.insts[*i].results().for_each(|v| {
                    s.remove(v.0 as usize);
                });
                f.operands(&f.insts[*i].op, |v| {
                    s.insert(v.0 as usize);
                });
            }
            for p in &f.blocks[b].params {
                s.remove(p.0 as usize);
            }
            if s != live[b] {
                live[b] = s;
                changed = true;
            }
        }
    }
    IndexVec::from_raw(live.raw.iter().map(|s| s.iter().map(|v| Value(v as u32)).collect()).collect())
}

pub fn headers(f: &Function) -> BitSet {
    let rpo = reverse_postorder(f);
    let mut order = vec![u32::MAX; f.blocks.len()];
    rpo.iter().enumerate().for_each(|(i, b)| order[b.0 as usize] = i as u32);
    let mut cuts = BitSet::new(f.blocks.len());
    for &b in &rpo {
        f.successors(b, |t| {
            if order[t.block.0 as usize] <= order[b.0 as usize] {
                cuts.insert(t.block.0 as usize);
            }
        });
    }
    cuts
}

pub fn redefines(f: &Function, cuts: &BitSet, live: &IndexVec<Block, Vec<Value>>) -> bool {
    cuts.iter().any(|c| {
        let start = Block(c as u32);
        let mut seen = BitSet::new(f.blocks.len());
        let mut stack = vec![start];
        while let Some(b) = stack.pop() {
            if seen.insert(b.0 as usize) {
                f.successors(b, |t| {
                    if !cuts.contains(t.block.0 as usize) {
                        stack.push(t.block);
                    }
                });
            }
        }
        live[start].iter().any(|v| {
            let home = match f.values[*v].def {
                Def::Param(b, _) => Some(b),
                Def::Inst(i, _) => f.blocks.ids().find(|b| f.blocks[*b].insts.contains(&i)),
            };
            home.is_some_and(|b| seen.contains(b.0 as usize))
        })
    })
}

impl Graph {
    pub fn add(&mut self, o: Out) -> N {
        if let Some(n) = self.index.get(&o) {
            return *n;
        }
        self.nodes.push(o.clone());
        self.index.insert(o, self.nodes.len() as N - 1);
        self.nodes.len() as N - 1
    }
    fn branch(&mut self, t: &Terms, c: T, then: N, els: N) -> N {
        match t.as_int(c) {
            Some(1) => then,
            Some(_) => els,
            None if then == els => then,
            None => match t.as_not(c) {
                Some(c) => self.add(Out::If(c, els, then)),
                None => self.add(Out::If(c, then, els)),
            },
        }
    }
}

impl Side<'_> {
    pub fn vars(&self, b: Block) -> Vec<Value> {
        self.f.blocks[b].params.iter().chain(&self.live[b]).copied().collect()
    }
}

struct Run<'a, 'b> {
    s: &'a mut Side<'b>,
    t: &'a mut Terms,
    g: &'a mut Graph,
    vals: Vec<T>,
    mem: T,
    steps: Vec<Step>,
    outs: FxHashMap<Block, Exit>,
}
struct Exit {
    mem: T,
    steps: Vec<Step>,
    cond: Vec<T>,
    lead: [Vec<T>; 2],
}

pub fn eval(s: &mut Side, t: &mut Terms, g: &mut Graph, start: Block, state: &[T], mem: T) -> N {
    let f = s.f;
    let mut region = vec![];
    let mut order: FxHashMap<Block, u32> = FxHashMap::default();
    let mut seen = BitSet::new(f.blocks.len());
    let mut stack = vec![(start, false)];
    while let Some((b, done)) = stack.pop() {
        if done {
            region.push(b);
            continue;
        }
        if !seen.insert(b.0 as usize) {
            continue;
        }
        stack.push((b, true));
        f.successors(b, |t| {
            if !s.cuts.contains(t.block.0 as usize) && !seen.contains(t.block.0 as usize) {
                stack.push((t.block, false));
            }
        });
    }
    region.reverse();
    region.iter().enumerate().for_each(|(i, b)| {
        order.insert(*b, i as u32);
    });
    let mut preds: FxHashMap<Block, Vec<Block>> = FxHashMap::default();
    for &b in &region {
        f.successors(b, |t| {
            if !s.cuts.contains(t.block.0 as usize) {
                preds.entry(t.block).or_default().push(b);
            }
        });
    }
    let mut vals = vec![T::MAX; f.values.len()];
    for (v, x) in s.vars(start).iter().zip(state) {
        vals[v.0 as usize] = *x;
    }
    let mut r = Run { s, t, g, vals, mem, steps: vec![], outs: FxHashMap::default() };
    let mut idom = vec![0u32; region.len()];
    for (k, &b) in region.iter().enumerate() {
        if k > 0 {
            let ps = &preds[&b];
            let mut d = order[&ps[0]];
            for p in &ps[1..] {
                let mut x = order[p];
                while x != d {
                    if x > d { x = idom[x as usize] } else { d = idom[d as usize] }
                }
            }
            idom[k] = d;
            let mut memo = FxHashMap::default();
            let (args, mem) = r.reaching(region[d as usize], b, &order, &mut memo).unwrap();
            for (p, a) in f.blocks[b].params.iter().zip(args) {
                r.set(*p, a);
            }
            r.mem = mem;
        }
        r.block(b);
    }
    let mut nodes: FxHashMap<Block, N> = FxHashMap::default();
    for &b in region.iter().rev() {
        let n = r.finish(b, &nodes);
        nodes.insert(b, n);
    }
    nodes[&start]
}

impl Run<'_, '_> {
    fn get(&self, v: Value) -> T {
        self.vals[v.0 as usize]
    }
    fn list(&self, l: List<Value>) -> Vec<T> {
        self.s.f.vals[l].iter().map(|v| self.get(*v)).collect()
    }
    fn set(&mut self, v: Value, t: T) {
        if self.s.f.ty(v).is_ptr() && !matches!(self.t.op(t), Op::Const(_) | Op::Lin(_)) {
            self.t.pointers.insert(t);
        }
        self.vals[v.0 as usize] = t;
    }

    fn reaching(&mut self, from: Block, to: Block, order: &FxHashMap<Block, u32>, memo: &mut FxHashMap<Block, Reaching>) -> Reaching {
        if let Some(r) = memo.get(&from) {
            return r.clone();
        }
        let f = self.s.f;
        let mut arms = vec![];
        f.successors(from, |t| arms.push(t));
        let mut found: Vec<Reaching> = vec![];
        for (k, a) in arms.iter().enumerate() {
            let r = if a.block == to && !self.s.cuts.contains(to.0 as usize) {
                let e = &self.outs[&from];
                let mut args = e.lead.get(k).cloned().unwrap_or_default();
                let mem = e.mem;
                args.extend(self.list(a.args));
                Some((args, mem))
            } else if self.s.cuts.contains(a.block.0 as usize) || order[&a.block] >= order[&to] {
                None
            } else {
                self.reaching(a.block, to, order, memo)
            };
            found.push(r);
        }
        let cond = self.outs[&from].cond.clone();
        let last = found.pop().flatten();
        let r = found.into_iter().zip(cond).rev().fold(last, |rest, (r, c)| match (r, rest) {
            (Some((a, m)), Some((b, n))) => {
                let args = a.iter().zip(&b).map(|(x, y)| if x == y { *x } else { self.t.gamma(c, *x, *y) }).collect();
                Some((args, if m == n { m } else { self.t.gamma(c, m, n) }))
            }
            (a, b) => a.or(b),
        });
        memo.insert(from, r.clone());
        r
    }

    fn effect(&mut self, e: Eff, args: &[T]) -> T {
        let token = self.t.token(self.mem, &mut self.g.tokens);
        let mut a = vec![token];
        a.extend_from_slice(args);
        let e = self.t.intern(Op::Effect(e), MEM, &a);
        self.steps.push(Step::Do(e, self.mem));
        self.mem = self.t.intern(Op::EffMem, MEM, &[e, self.mem]);
        e
    }
    fn results(&mut self, e: T, tys: &[Type], failed: bool) -> Vec<T> {
        tys.iter()
            .enumerate()
            .map(|(k, ty)| {
                let r = self.t.intern(if failed { Op::EffError(k as u32) } else { Op::EffResult(k as u32) }, plain(*ty), &[e]);
                if ty.is_ptr() {
                    self.t.pointers.insert(r);
                }
                r
            })
            .collect()
    }
    fn call(&mut self, c: Callee, args: List<Value>) -> T {
        let a = self.list(args);
        self.call_with(c, a)
    }
    fn call_with(&mut self, c: Callee, mut a: Vec<T>) -> T {
        let fallible = self.s.m.callee_sig(c).errs.is_some();
        let e = match c {
            Callee::Func(f) => Eff::Call(f, fallible),
            Callee::Indirect(v, s) => {
                let p = self.get(v);
                match self.t.op(p) {
                    Op::Func(f) => Eff::Call(f, fallible),
                    _ => {
                        a.insert(0, p);
                        Eff::CallPtr(s)
                    }
                }
            }
        };
        self.effect(e, &a)
    }
    fn failed(&mut self, e: T, c: Callee) -> T {
        if self.s.m.callee_sig(c).errs.is_some() { self.t.intern(Op::EffFailed, Type::B1, &[e]) } else { self.t.bool(false) }
    }

    fn need_defined(&mut self, t: T) {
        let d = self.t.defined(t);
        if self.t.as_int(d) != Some(1) {
            self.steps.push(Step::Need(d));
        }
    }
    fn check(&mut self, c: T, code: TrapCode) {
        self.need_defined(c);
        self.steps.push(Step::Check(c, code));
    }
    fn need(&mut self, c: T) {
        self.need_defined(c);
        if self.t.as_int(c) != Some(1) {
            self.steps.push(Step::Need(c));
        }
    }
    fn range(&mut self, p: T, len: T, access: Access) {
        let c = match self.t.as_int(len) {
            Some(n) => self.t.valid(p, n, access),
            None => self.t.intern(Op::ValidLen { access }, Type::B1, &[p, len]),
        };
        if self.s.first {
            self.t.accessed(p, vec![], false);
        }
        self.need_defined(p);
        self.need(c);
    }
    fn masked(&mut self, mut shape: Inst, p: T, args: &[T]) -> T {
        let mut a = [&[p], args].concat();
        if let Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) = &mut shape {
            if m.alias.is_some() {
                for c in self.s.f.alias_chain(m.alias) {
                    a.extend([c.domain, c.class, c.depth, c.owned as u32 | (c.mapped as u32) << 1].map(|x| self.t.int(Type::I64, x as u64)));
                }
            }
            m.alias = AliasId::NONE;
        }
        self.effect(Eff::Masked(shape), &a)
    }
    fn access(&mut self, p: T, bytes: u64, m: Mem, write: bool) {
        if m.reads_beyond_in_page() {
            self.need_defined(p);
            let c = self.t.valid(p, bytes, Access { in_page: true, ..Access::new(0, false, false) });
            return self.need(c);
        }
        let mut claims: Vec<Claim> = [Mem::INVARIANT, Mem::APART, Mem::HEADER, Mem::PLAIN].into_iter().filter(|f| m.has(*f)).map(Claim::Flag).collect();
        let mut classes = vec![];
        if m.alias.is_some() {
            for AliasClass { domain, class, depth, owned, mapped, .. } in self.s.f.alias_chain(m.alias) {
                claims.push(Claim::Class { domain, class, depth });
                claims.extend(owned.then_some(Claim::Owned { domain, class }));
                claims.extend(mapped.then_some(Claim::Mapped { domain, class, depth }));
                if depth == 0 {
                    classes.push((domain, class));
                }
            }
        }
        if self.s.first {
            self.t.accessed(p, classes, m.has(Mem::APART));
        }
        if m.has(Mem::DEREF) && self.s.first && !write {
            self.t.objects.speculable.insert(p, (bytes, m.align_log2));
        }
        let ahead = m.has(Mem::AHEAD);
        self.need_defined(p);
        if ahead && !write && self.t.objects.speculable.get(&p).is_some_and(|(n, a)| bytes <= *n && m.align_log2 <= *a) {
            return;
        }
        let claims = self.t.claiming(claims);
        let c = self.t.valid(p, bytes, Access { claims, ..Access::new(m.align_log2, write, !ahead) });
        self.need(c);
    }

    fn block(&mut self, b: Block) {
        let f = self.s.f;
        for i in &f.blocks[b].insts {
            self.inst(*i);
        }
        let mut e = Exit { mem: self.mem, steps: vec![], cond: vec![], lead: [vec![], vec![]] };
        match f.blocks[b].term {
            Term::Br { cond, .. } => {
                let c = self.get(cond);
                self.need_defined(c);
                e.cond.push(c);
            }
            Term::Switch { val, cases, .. } => {
                let v = self.get(val);
                self.need_defined(v);
                for (c, _) in &f.cases[cases] {
                    let c = self.t.int(f.ty(val), *c as u64);
                    let q = self.t.eq(v, c);
                    e.cond.push(q);
                }
            }
            Term::Invoke { callee, args, .. } => {
                let x = self.call(callee, args);
                let sig = self.s.m.callee_sig(callee);
                let ok = self.results(x, &sig.rets, false);
                let err = self.results(x, sig.errs.as_deref().unwrap_or(&[]), true);
                e.lead = [ok, err];
                let bad = self.failed(x, callee);
                e.cond.push(self.t.not(bad));
                e.mem = self.mem;
            }
            Term::TailCall(callee, args) => {
                let mut a = self.list(args);
                if self.s.leaves_slots {
                    a.push(self.t.int(Type::B1, 1));
                }
                let x = self.call_with(callee, a);
                let sig = self.s.m.callee_sig(callee);
                let ok = self.results(x, &sig.rets, false);
                let err = self.results(x, sig.errs.as_deref().unwrap_or(&[]), true);
                e.lead = [ok, err];
                e.cond.push(self.failed(x, callee));
                e.mem = self.mem;
            }
            _ => {}
        }
        e.steps = std::mem::take(&mut self.steps);
        self.outs.insert(b, e);
    }

    fn finish(&mut self, b: Block, nodes: &FxHashMap<Block, N>) -> N {
        let f = self.s.f;
        let e = self.outs.remove(&b).unwrap();
        let mut n = match f.blocks[b].term {
            Term::Ret(l) => {
                let l = self.list(l);
                self.g.add(Out::Ret(l.into(), e.mem))
            }
            Term::Fail(l) => {
                let l = self.list(l);
                self.g.add(Out::Fail(l.into(), e.mem))
            }
            Term::TailCall(..) => {
                let [ok, err] = e.lead;
                let ok = self.g.add(Out::Ret(ok.into(), e.mem));
                let err = self.g.add(Out::Fail(err.into(), e.mem));
                self.g.branch(self.t, e.cond[0], err, ok)
            }
            Term::Trap(c) => self.g.add(Out::Trap(c)),
            Term::Unreachable | Term::None => self.g.add(Out::Ub),
            _ => {
                let mut arms = vec![];
                f.successors(b, |t| arms.push(t));
                let mut outs: Vec<N> = vec![];
                for (k, a) in arms.iter().enumerate() {
                    let n = if self.s.cuts.contains(a.block.0 as usize) {
                        let mut args = e.lead.get(k).cloned().unwrap_or_default();
                        args.extend(self.list(a.args));
                        args.extend(self.s.live[a.block].iter().map(|v| self.get(*v)));
                        self.g.add(Out::Goto(a.block, args.into(), e.mem))
                    } else {
                        nodes[&a.block]
                    };
                    outs.push(n);
                }
                let last = outs.pop().unwrap();
                outs.into_iter().zip(&e.cond).rev().fold(last, |rest, (n, c)| self.g.branch(self.t, *c, n, rest))
            }
        };
        for s in e.steps.iter().rev() {
            n = match *s {
                Step::Do(x, m) => self.g.add(Out::Do(x, m, n)),
                Step::Need(c) => {
                    let ub = self.g.add(Out::Ub);
                    self.g.branch(self.t, c, n, ub)
                }
                Step::Check(c, code) => {
                    let trap = self.g.add(Out::Trap(code));
                    self.g.branch(self.t, c, n, trap)
                }
            };
        }
        n
    }

    fn inst(&mut self, i: InstId) {
        use Inst::*;
        let f = self.s.f;
        let n = &f.insts[i];
        let ty = if n.count > 0 { f.ty(n.first) } else { Type::B1 };
        let mut operands = vec![];
        f.operands(&n.op, |v| operands.push(self.vals[v.0 as usize]));
        let a = &operands[..];
        let v = match n.op {
            Nop | Prefetch(_) | Pause => return,
            GlobalAddr(g, o) => {
                let b = self.t.intern(Op::Global(g), Type::I64, &[]);
                self.t.pointers.insert(b);
                self.t.add(b, o as i64 as u64)
            }
            SlotAddr(s, o) => {
                let b = self.t.intern(Op::Slot(self.s.slots[s.0 as usize]), Type::I64, &[]);
                self.t.pointers.insert(b);
                self.t.add(b, o as i64 as u64)
            }
            ThreadPtr => self.t.intern(Op::Thread, Type::I64, &[]),
            Check(_, code) => {
                self.check(a[0], code);
                return;
            }
            Assume(_) => return self.need(a[0]),
            Valid(_, _, size) => {
                let most = self.t.int(Type::I64, i64::MAX as u64 / size as u64);
                let more = self.t.ult(most, a[1]);
                let fits = self.t.not(more);
                self.need(fits);
                let bytes = self.t.lin(Type::I64, 0, [(a[1], size as u64)]);
                let alone = matches!(self.t.root(a[0]).map(|r| self.t.op(r)), Some(Op::Param(k)) if self.t.objects.exclusive.contains(&k) && !self.t.objects.readonly.contains(&k));
                return self.range(a[0], bytes, Access::new(0, false, alone));
            }
            Ck(op, ..) => {
                self.need_defined(a[0]);
                self.need_defined(a[1]);
                let v = self.t.from_inst(f, &n.op, ty, 0, a);
                let o = self.t.from_inst(f, &Ovf(op, Value(0), Value(1)), Type::B1, 1, a);
                let fine = self.t.not(o);
                self.check(fine, TrapCode::Overflow);
                v
            }
            Load(ty, _, o, m) => {
                let p = self.t.add(a[0], o as i64 as u64);
                self.access(p, ty.bytes() as u64, m, false);
                if m.has(Mem::VOLATILE) {
                    let e = self.effect(Eff::VolatileLoad(ty), &[p]);
                    self.results(e, &[ty], false)[0]
                } else {
                    let mut mem = self.mem;
                    if m.has(Mem::INVARIANT) {
                        if self.t.root(p).is_some() && self.t.slot_of(p).is_none() {
                            mem = self.t.intern(Op::MemInit, MEM, &[]);
                        }
                    }
                    for k in (0..ty.lanes()).filter(|_| ty.scalar() == Type::B1) {
                        let byte = self.t.byte_of(mem, p, k);
                        let truth = self.t.is_truth(byte);
                        if self.t.as_int(truth) != Some(1) {
                            self.steps.push(Step::Need(truth));
                        }
                    }
                    if ty == Type::B1 {
                        let byte = self.t.byte_of(mem, p, 0);
                        let zero = self.t.int(Type::I8, 0);
                        let is_none = self.t.eq(byte, zero);
                        self.t.not(is_none)
                    } else {
                        self.t.load(mem, p, ty)
                    }
                }
            }
            Store(_, _, o, m) => {
                let p = self.t.add(a[1], o as i64 as u64);
                self.access(p, f.ty(match n.op { Store(v, ..) => v, _ => unreachable!() }).bytes() as u64, m, true);
                if m.has(Mem::VOLATILE) {
                    self.effect(Eff::VolatileStore, &[p, a[0]]);
                }
                self.mem = self.t.store(self.mem, p, a[0]);
                return;
            }
            MaskLoad(ty, _, _, o, m) => {
                let p = self.t.add(a[1], o as i64 as u64);
                let e = self.masked(MaskLoad(ty, Value(0), Value(0), 0, m), p, &[a[0]]);
                self.results(e, &[ty], false)[0]
            }
            MaskStore(_, _, _, o, m) => {
                let p = self.t.add(a[2], o as i64 as u64);
                self.masked(MaskStore(Value(0), Value(0), Value(0), 0, m), p, &[a[0], a[1]]);
                return;
            }
            MemCopy(_, _, _, al) | MemMove(_, _, _, al) => {
                self.range(a[0], a[2], Access::new(al, true, true));
                self.range(a[1], a[2], Access::new(al, false, true));
                let copies = matches!(n.op, MemCopy(..));
                if copies && !self.t.separate(a[0], a[1]) {
                    let apart = match self.t.as_int(a[2]) {
                        Some(k) if k == 0 || self.t.overlap(a[0], k, a[1], k) == super::mem::Overlap::Disjoint => self.t.bool(true),
                        _ => self.t.intern(Op::Pure(Nop), Type::B1, &[a[0], a[1], a[2]]),
                    };
                    self.need(apart);
                }
                self.copy(a[0], a[1], a[2]);
                return;
            }
            MemSet(_, _, _, al) => {
                self.range(a[0], a[2], Access::new(al, true, true));
                let small = self.t.as_int(a[2]).filter(|n| *n <= 64);
                match (small, self.t.as_int(a[1])) {
                    (Some(n), Some(b)) => {
                        for (off, ty) in chunks(n) {
                            let p = self.t.add(a[0], off);
                            let v = self.t.int(ty, u64::from_le_bytes([b as u8; 8]));
                            self.mem = self.t.store(self.mem, p, v);
                        }
                    }
                    (Some(n), None) => {
                        let from = self.t.intern(Op::Fill, MEM, &[self.mem, a[0], a[1], a[2]]);
                        for (off, ty) in chunks(n) {
                            let p = self.t.add(a[0], off);
                            let v = self.t.load(from, p, ty);
                            self.mem = self.t.store(self.mem, p, v);
                        }
                    }
                    _ => self.mem = self.t.intern(Op::Fill, MEM, &[self.mem, a[0], a[1], a[2]]),
                }
                return;
            }
            MemEq(..) | MemCmp(..) => {
                self.range(a[0], a[2], Access::new(0, false, true));
                self.range(a[1], a[2], Access::new(0, false, true));
                let equal = matches!(n.op, MemEq(..));
                match self.t.as_int(a[2]) {
                    Some(n) if n <= 32 && equal => {
                        let mut all = self.t.bool(true);
                        let mut unsure = false;
                        for (off, ty) in chunks(n) {
                            let (p, q) = (self.t.add(a[0], off), self.t.add(a[1], off));
                            let (x, y) = (self.t.load(self.mem, p, ty), self.t.load(self.mem, q, ty));
                            unsure |= self.t.doubtful(x) || self.t.doubtful(y);
                            let e = self.t.eq(x, y);
                            all = self.t.and(all, e);
                        }
                        if unsure { self.t.compare_memory(true, self.mem, a[0], a[1], a[2]) } else { all }
                    }
                    _ => self.t.compare_memory(equal, self.mem, a[0], a[1], a[2]),
                }
            }
            Call(c, args) => {
                let e = self.call(c, args);
                let tys: Vec<Type> = n.results().map(|v| f.ty(v)).collect();
                let r = self.results(e, &tys, false);
                n.results().zip(r).for_each(|(v, t)| self.set(v, t));
                return;
            }
            Syscall(_) | Privileged(..) | CycleCount | BlackBox(_) | SwitchStack { .. } | AtomicLoad(..) | AtomicStore(..) | AtomicRmw(..) | CmpXchg(..) | Fence(_) => {
                match n.op {
                    AtomicLoad(ty, ..) => self.range_of(a[0], ty, false),
                    AtomicStore(v, ..) => self.range_of(a[1], f.ty(v), true),
                    AtomicRmw(..) | CmpXchg(..) => self.range_of(a[0], ty, true),
                    _ => {}
                }
                let mut shape = n.op;
                let empty = List::EMPTY;
                if let Syscall(l) = &mut shape {
                    *l = empty;
                }
                visit_direct(&mut shape, |v| *v = Value(0));
                let kind = match n.op {
                    Syscall(_) => Eff::Syscall,
                    CycleCount | BlackBox(_) | Privileged(..) | SwitchStack { .. } => Eff::Opaque(shape),
                    _ => Eff::Atomic(shape),
                };
                let mut args = operands.clone();
                if n.count > 0 {
                    args.push(self.t.int(Type::I8, ty.0 as u64));
                }
                let e = self.effect(kind, &args);
                let tys: Vec<Type> = n.results().map(|v| f.ty(v)).collect();
                let r = self.results(e, &tys, false);
                n.results().zip(r).for_each(|(v, t)| self.set(v, t));
                return;
            }
            Ovf(..) | MulWide(..) => {
                for (k, v) in n.results().enumerate() {
                    let t = self.t.from_inst(f, &n.op, f.ty(v), k as u32, a);
                    self.set(v, t);
                }
                return;
            }
            Carry(subtracts, ..) => {
                let (v, out) = self.t.carry(subtracts, a[0], a[1], a[2]);
                self.set(n.first, v);
                self.set(Value(n.first.0 + 1), out);
                return;
            }
            Bin(op, x, _) if op.is_div() => {
                self.need_defined(a[1]);
                let ty = f.ty(x);
                let divides = self.t.divides(a[0], a[1], matches!(op, BinOp::SDiv | BinOp::SRem));
                self.need(divides);
                self.t.from_inst(f, &n.op, ty, 0, a)
            }
            Cast(CastOp::Exact, ..) => {
                let most = self.t.int(Type::I64, u32::MAX as u64);
                let more = self.t.ult(most, a[0]);
                let fits = self.t.not(more);
                self.need(fits);
                self.t.from_inst(f, &n.op, ty, 0, a)
            }
            Cast(CastOp::IntToPtr, ..) => {
                self.t.made_from_number(a[0]);
                a[0]
            }
            Select(c, ..) if f.ty(c).is_vector() => {
                let whole = self.t.whole_lanes(a[0]);
                self.need(whole);
                self.t.from_inst(f, &n.op, ty, 0, a)
            }
            _ => self.t.from_inst(f, &n.op, ty, 0, a),
        };
        self.set(n.first, v);
    }
    fn range_of(&mut self, p: T, ty: Type, write: bool) {
        if self.s.first {
            self.t.accessed(p, vec![], false);
        }
        self.need_defined(p);
        let c = self.t.valid(p, ty.bytes() as u64, Access::new(ty.bytes().trailing_zeros() as u8, write, true));
        self.need(c);
    }
    fn copy(&mut self, d: T, s: T, n: T) {
        match self.t.as_int(n) {
            Some(n) if n <= 128 => {
                let from = self.mem;
                let parts: Vec<(T, T)> = chunks(n)
                    .into_iter()
                    .map(|(off, ty)| {
                        let q = self.t.add(s, off);
                        (self.t.add(d, off), self.t.load(from, q, ty))
                    })
                    .collect();
                for (p, v) in parts {
                    self.mem = self.t.store(self.mem, p, v);
                }
            }
            _ => self.mem = self.t.intern(Op::Copy(true), MEM, &[self.mem, d, s, n]),
        }
    }
}

pub fn chunks(n: u64) -> Vec<(u64, Type)> {
    let mut v = vec![];
    let mut at = 0;
    while at < n {
        let k = (1 << (n - at).ilog2()).min(8);
        v.push((at, Type::int_of_bytes(k as u32)));
        at += k;
    }
    v
}


pub struct Escapes {
    pub slots: BitSet,
    pub params: BitSet,
    pub wandering: BitSet,
}
pub fn escaping(f: &Function) -> Escapes {
    let n = f.values.len();
    let (ns, np) = (f.slots.len(), f.sig.params.len());
    let mut from: Vec<BitSet> = vec![BitSet::new(ns + np); n];
    let mut lost = BitSet::new(ns + np);
    let mut wandering = BitSet::new(ns + np);
    let entry = &f.blocks[Function::ENTRY].params;
    for (k, p) in entry.iter().enumerate() {
        if f.ty(*p).is_ptr() {
            from[p.0 as usize].insert(ns + k);
        }
    }
    let rpo = reverse_postorder(f);
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &rpo {
            for &i in &f.blocks[b].insts {
                let node = &f.insts[i];
                let mut out = BitSet::new(ns + np);
                let mut leak = |v: Value, from: &[BitSet]| changed |= lost.union_with(&from[v.0 as usize]);
                match node.op {
                    Inst::Load(_, p, _, m) if m.has(Mem::VOLATILE) => leak(p, &from),
                    Inst::Store(v, p, _, m) if m.has(Mem::VOLATILE) => {
                        leak(v, &from);
                        leak(p, &from);
                    }
                    Inst::SlotAddr(s, _) => {
                        out.insert(s.0 as usize);
                    }
                    Inst::Load(..) | Inst::Cmp(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::MemEq(..) | Inst::MemCmp(..) | Inst::Valid(..) | Inst::Prefetch(_) => {}
                    Inst::Store(v, ..) => leak(v, &from),
                    Inst::Addr { base, index, .. } => {
                        out.union_with(&from[base.0 as usize]);
                        if index.is_some() {
                            leak(index, &from);
                        }
                    }
                    Inst::Select(_, x, y) => {
                        out.union_with(&from[x.0 as usize]);
                        out.union_with(&from[y.0 as usize]);
                        wandering.union_with(&out);
                    }
                    ref op => f.operands(op, |v| leak(v, &from)),
                }
                if node.count == 1 {
                    changed |= from[node.first.0 as usize].union_with(&out);
                }
            }
            let term = &f.blocks[b].term;
            let mut passed = vec![];
            f.successors(b, |t| {
                let ps = &f.blocks[t.block].params;
                let args = &f.vals[t.args];
                passed.extend(ps[ps.len() - args.len()..].iter().copied().zip(args.iter().copied()));
            });
            for (p, a) in passed {
                let s = from[a.0 as usize].clone();
                changed |= from[p.0 as usize].union_with(&s);
                wandering.union_with(&s);
            }
            let list = match term {
                Term::Ret(l) | Term::Fail(l) | Term::TailCall(_, l) | Term::Invoke { args: l, .. } => f.vals[*l].to_vec(),
                _ => vec![],
            };
            for v in list {
                changed |= lost.union_with(&from[v.0 as usize]);
            }
        }
    }
    let part = |of: &BitSet, lo: usize, len: usize| {
        let mut s = BitSet::new(len);
        (0..len).filter(|k| of.contains(lo + k)).for_each(|k| {
            s.insert(k);
        });
        s
    };
    Escapes { slots: part(&lost, 0, ns), params: part(&lost, ns, np), wandering: part(&wandering, 0, ns) }
}
