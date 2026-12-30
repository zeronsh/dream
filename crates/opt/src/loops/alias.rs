use super::known::Callees;
use super::poly::*;
use super::scev::*;
use crate::summary::{Summary, Touch};
use dream_base::{BitSet, IndexVec};
use dream_ir::*;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Root {
    Foreign,
    Param(u32),
    Slot(Slot),
    Global(GlobalId),
}

#[derive(Clone, Copy, Debug)]
pub struct Loc {
    pub addr: Poly,
    pub size: Option<u64>,
    pub root: Root,
    pub alias: AliasId,
    pub frozen: bool,
    pub apart: bool,
    pub kind: u16,
}

fn fixed_address(f: &Function, mut v: Value) -> Option<Poly> {
    let mut more = 0i64;
    while let Some(Inst::Addr { base, index: Value::NONE, disp, .. }) = f.def_inst(v) {
        (v, more) = (base, more + disp as i64);
    }
    let start = match f.def_inst(v) {
        Some(Inst::SlotAddr(s, d)) => Poly::atom(FacKind::Slot(s)).plus(d as i64),
        _ if f.blocks[Function::ENTRY].params.contains(&v) => Poly::atom(FacKind::Val(v)),
        _ => return None,
    };
    Some(start.plus(more))
}

#[derive(Clone, Copy, Debug)]
pub struct Access {
    pub ptr: Value,
    pub off: i32,
    pub size: Option<u64>,
    pub alias: AliasId,
    pub apart: bool,
    pub kind: u16,
    pub invariant: bool,
    pub write: bool,
}

pub struct Alias<'a> {
    pub m: &'a Module,
    pub root: IndexVec<Value, Root>,
    pub depth: u32,
    captured_params: BitSet,
    captured_slots: BitSet,
    callees: Rc<Callees>,
}

pub enum Effect {
    None,
    Access([Option<Access>; 2]),
    Opaque,
}

pub fn effect_of(f: &Function, op: &Inst) -> Effect {
    let len = |v: Value| f.as_iconst(v).map(|c| c as u64);
    let at = |ptr, size, write| Some(Access { ptr, off: 0, size, alias: AliasId::NONE, apart: false, kind: 0, invariant: false, write });
    match *op {
        Inst::Load(_, _, _, m) | Inst::Store(_, _, _, m) if m.has(Mem::VOLATILE) => Effect::Opaque,
        Inst::Load(ty, ptr, off, m) => Effect::Access([Some(Access { ptr, off, size: Some(ty.bytes() as u64), alias: m.alias, apart: m.has(Mem::APART), kind: m.flags & (Mem::HEADER | Mem::PLAIN), invariant: m.has(Mem::INVARIANT), write: false }), None]),
        Inst::Store(v, ptr, off, m) => Effect::Access([Some(Access { ptr, off, size: Some(f.ty(v).bytes() as u64), alias: m.alias, apart: m.has(Mem::APART), kind: m.flags & (Mem::HEADER | Mem::PLAIN), invariant: false, write: true }), None]),
        Inst::MaskLoad(ty, _, ptr, off, m) => Effect::Access([Some(Access { ptr, off, size: Some(ty.bytes() as u64), alias: m.alias, apart: m.has(Mem::APART), kind: m.flags & (Mem::HEADER | Mem::PLAIN), invariant: m.has(Mem::INVARIANT), write: false }), None]),
        Inst::MaskStore(v, _, ptr, off, m) => Effect::Access([Some(Access { ptr, off, size: Some(f.ty(v).bytes() as u64), alias: m.alias, apart: m.has(Mem::APART), kind: m.flags & (Mem::HEADER | Mem::PLAIN), invariant: false, write: true }), None]),
        Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => Effect::Access([at(d, len(n), true), at(s, len(n), false)]),
        Inst::MemSet(d, _, n, _) => Effect::Access([at(d, len(n), true), None]),
        Inst::MemEq(a, b, n) | Inst::MemCmp(a, b, n) => Effect::Access([at(a, len(n), false), at(b, len(n), false)]),
        Inst::Call(..) | Inst::AtomicLoad(..) | Inst::AtomicStore(..) | Inst::AtomicRmw(..) | Inst::CmpXchg(..) | Inst::Fence(_) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. } => Effect::Opaque,
        _ => Effect::None,
    }
}

impl<'a> Alias<'a> {
    pub fn new(f: &Function, n: &Nest, m: &'a Module) -> Alias<'a> {
        let mut a = Alias {
            m,
            root: IndexVec::from_elem(Root::Foreign, f.values.len()),
            depth: 0,
            captured_params: BitSet::new(f.sig.params.len()),
            captured_slots: BitSet::new(f.slots.len()),
            callees: n.callees.clone(),
        };
        a.find_roots(f, n);
        for &b in &n.cfg.rpo {
            for &i in &f.blocks[b].insts {
                match f.insts[i].op {
                    Inst::Select(_, x, y) if f.ty(x).is_ptr() && a.root[x] != a.root[y] => {
                        a.capture(x);
                        a.capture(y);
                    }
                    Inst::Cast(CastOp::PtrToInt | CastOp::Bitcast, _, x) | Inst::BlackBox(x) => a.capture(x),
                    Inst::Store(v, ..) | Inst::AtomicStore(v, ..) | Inst::AtomicRmw(_, _, v, _) => a.capture(v),
                    Inst::CmpXchg(_, e, v, _) => {
                        a.capture(e);
                        a.capture(v);
                    }
                    Inst::Splat(_, v) | Inst::Insert(_, v, _) => a.capture(v),
                    Inst::Call(c, l) => a.capture_args(f, c, l),
                    Inst::SwitchStack { save, to, arg, block } => [save, to, arg, block].into_iter().filter(|v| v.is_some()).for_each(|v| a.capture(v)),
                    Inst::Privileged(_, _, x, y) => {
                        a.capture(x);
                        a.capture(y);
                    }
                    Inst::Syscall(l) => f.vals[l].iter().for_each(|v| a.capture(*v)),
                    _ => {}
                }
            }
            match f.blocks[b].term {
                Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) => a.capture_args(f, callee, args),
                _ => {}
            }
            f.successors(b, |t| {
                let skip = f.blocks[t.block].params.len() - t.args.len();
                for (k, &v) in f.vals[t.args].iter().enumerate() {
                    if f.ty(v).is_ptr() && a.root[f.blocks[t.block].params[k + skip]] != a.root[v] {
                        a.capture(v);
                    }
                }
            });
        }
        a
    }
    fn find_roots(&mut self, f: &Function, n: &Nest) {
        let mut known = BitSet::new(f.values.len());
        for (k, &p) in f.blocks[Function::ENTRY].params.iter().enumerate() {
            known.insert(p.0 as usize);
            if f.ty(p).is_ptr() {
                self.root[p] = Root::Param(k as u32);
            }
        }
        let mut again = true;
        while again {
            again = false;
            for &b in &n.cfg.rpo {
                for &i in &f.blocks[b].insts {
                    let node = &f.insts[i];
                    let known_as = |v: Value| known.contains(v.0 as usize).then(|| self.root[v]);
                    let r = match node.op {
                        Inst::SlotAddr(s, _) => Some(Root::Slot(s)),
                        Inst::GlobalAddr(g, _) => Some(Root::Global(g)),
                        Inst::Addr { base, .. } => known_as(base),
                        Inst::Select(_, x, y) if f.ty(x).is_ptr() => match (known_as(x), known_as(y)) {
                            (Some(x), Some(y)) => Some(if x == y { x } else { Root::Foreign }),
                            (x, y) => x.or(y),
                        },
                        _ => Some(Root::Foreign),
                    };
                    if let Some(r) = r {
                        for v in node.results() {
                            known.insert(v.0 as usize);
                            self.root[v] = r;
                        }
                    }
                }
                f.successors(b, |t| {
                    let params = &f.blocks[t.block].params;
                    let skip = params.len() - t.args.len();
                    for &p in &params[..skip] {
                        known.insert(p.0 as usize);
                    }
                    for (&p, &v) in params[skip..].iter().zip(&f.vals[t.args]) {
                        if !f.ty(p).is_ptr() || !known.contains(v.0 as usize) {
                            continue;
                        }
                        let r = if known.insert(p.0 as usize) || self.root[p] == self.root[v] { self.root[v] } else { Root::Foreign };
                        if self.root[p] != r {
                            self.root[p] = r;
                            again |= n.cfg.order[t.block] <= n.cfg.order[b];
                        }
                    }
                });
            }
        }
    }
    fn capture(&mut self, v: Value) {
        match self.root[v] {
            Root::Param(k) => {
                self.captured_params.insert(k as usize);
            }
            Root::Slot(s) => {
                self.captured_slots.insert(s.0 as usize);
            }
            _ => {}
        }
    }
    fn callee(&self, c: Callee) -> Option<&Summary> {
        let Callee::Func(g) = c else { return None };
        self.callees.summaries.get(&g)
    }
    fn capture_args(&mut self, f: &Function, c: Callee, l: dream_base::List<Value>) {
        let kept = self.callee(c).map_or(u64::MAX, |s| s.captures);
        for (k, &v) in f.vals[l].iter().enumerate() {
            if k >= 64 || kept >> k & 1 != 0 {
                self.capture(v);
            }
        }
    }
    pub fn lets_others_run(&self, op: &Inst) -> bool {
        !matches!(*op, Inst::Call(c, _) if self.callee(c).is_some_and(|s| !s.io))
    }
    pub fn is_captured(&self, r: Root) -> bool {
        match r {
            Root::Param(k) => self.captured_params.contains(k as usize),
            Root::Slot(s) => self.captured_slots.contains(s.0 as usize),
            _ => true,
        }
    }
    pub fn loc(&self, s: &mut Scev, a: &Access) -> Loc {
        let root = self.root.get(a.ptr).copied().unwrap_or(Root::Foreign);
        let frozen = a.invariant
            || match root {
                Root::Param(k) => s.f.sig.params[k as usize].has(Param::READONLY),
                Root::Global(g) => !self.m.globals[g].writable,
                _ => false,
            };
        Loc { addr: s.poly(a.ptr).plus(a.off as i64).wrapped(s.f.pointer().scalar_bits()), size: a.size, root, alias: a.alias, frozen, apart: a.apart, kind: a.kind }
    }
    fn noalias(&self, f: &Function, r: Root) -> bool {
        matches!(r, Root::Param(k) if f.sig.params[k as usize].has(Param::NOALIAS))
    }
    pub fn exclusive(&self, f: &Function, r: Root) -> bool {
        matches!(r, Root::Param(k) if f.sig.params[k as usize].has(Param::NOALIAS) && !f.sig.params[k as usize].has(Param::READONLY))
    }
    pub fn unseen(&self, f: &Function, l: &Loc, mem: Mem, depth: u32) -> bool {
        self.lent(f, mem.alias, depth)
            || match l.root {
                Root::Param(k) if f.sig.params[k as usize].has(Param::UNSHARED) => true,
                Root::Slot(_) => !self.is_captured(l.root),
                Root::Param(_) => self.exclusive(f, l.root) && !self.is_captured(l.root),
                _ => false,
            }
    }
    pub fn owned(&self, f: &Function, l: &Loc, mem: Mem, depth: u32) -> bool {
        self.exclusive(f, l.root)
            || match l.root {
                Root::Slot(_) => true,
                Root::Global(g) => self.m.globals[g].writable,
                Root::Param(k) => f.sig.params[k as usize].has(Param::UNSHARED),
                Root::Foreign => false,
            }
            || self.lent(f, mem.alias, depth)
    }
    pub fn lent(&self, f: &Function, a: AliasId, depth: u32) -> bool {
        f.alias_chain(a).any(|c| c.owned && c.depth < depth)
    }
    pub fn may_be_written(&self, f: &Function, a: AliasId) -> bool {
        f.alias_chain(a).any(|c| c.owned && c.mapped && c.depth < self.depth)
    }
    pub fn roots_disjoint(&self, f: &Function, a: Root, b: Root) -> bool {
        if a == b {
            return false;
        }
        for (x, y) in [(a, b), (b, a)] {
            match (x, y) {
                (Root::Slot(_), Root::Slot(_) | Root::Global(_) | Root::Param(_)) | (Root::Global(_), Root::Global(_)) => return true,
                (Root::Slot(_), Root::Foreign) => return !self.is_captured(x),
                _ => {}
            }
            if self.noalias(f, x) {
                match y {
                    Root::Foreign => {
                        if !self.is_captured(x) {
                            return true;
                        }
                    }
                    _ => return true,
                }
            }
        }
        false
    }
    pub fn classes_disjoint(&self, f: &Function, a: AliasId, b: AliasId) -> bool {
        f.alias_disjoint(a, b, self.depth)
    }
    pub fn never_writes(&self, f: &Function, store: &Loc, load: &Loc) -> bool {
        store.kind & Mem::PLAIN != 0 && load.kind & Mem::HEADER != 0 || self.never_overlap(f, store, load)
    }
    pub fn never_overlap(&self, f: &Function, a: &Loc, b: &Loc) -> bool {
        self.classes_disjoint(f, a.alias, b.alias) || self.roots_disjoint(f, a.root, b.root) || a.apart && is_context(f, b.root) || b.apart && is_context(f, a.root)
    }
    pub fn disjoint_now(&self, f: &Function, a: &Loc, b: &Loc) -> bool {
        if self.never_overlap(f, a, b) {
            return true;
        }
        let Some(d) = b.addr.distance_from(&a.addr, f.pointer().scalar_bits()) else { return false };
        match (a.size, b.size) {
            (Some(x), Some(_)) if d >= 0 => d as u64 >= x,
            (Some(_), Some(y)) if d < 0 => d.unsigned_abs() >= y,
            (Some(x), None) => d >= 0 && d as u64 >= x,
            (None, Some(y)) => d < 0 && d.unsigned_abs() >= y,
            _ => false,
        }
    }
    pub fn opaque_touches(&self, f: &Function, op: &Inst, l: &Loc) -> (bool, bool) {
        match *op {
            Inst::Call(c, args) => self.call_touches(f, c, args, l),
            Inst::Syscall(args) => {
                let passed = f.vals[args].iter().any(|v| self.root[*v] == l.root || self.root[*v] == Root::Foreign);
                (passed || self.reachable(f, l), (passed || self.reachable(f, l)) && !l.frozen)
            }
            Inst::Fence(_) => {
                let touched = self.reachable(f, l);
                (touched || matches!(l.root, Root::Param(_)), touched && !l.frozen)
            }
            _ => {
                let mut touched = self.reachable(f, l);
                f.operands(op, |v| touched |= f.ty(v).is_ptr() && self.root[v] == l.root);
                (touched, touched && !l.frozen)
            }
        }
    }
    fn reachable(&self, f: &Function, l: &Loc) -> bool {
        match l.root {
            Root::Slot(_) => self.is_captured(l.root),
            Root::Param(_) if self.noalias(f, l.root) => self.is_captured(l.root),
            _ => true,
        }
    }
    pub fn call_touches(&self, f: &Function, c: Callee, args: dream_base::List<Value>, l: &Loc) -> (bool, bool) {
        let mut reads = self.reachable(f, l);
        let mut writes = reads;
        let sig = self.m.callee_sig(c);
        if !reads {
            for (k, &v) in f.vals[args].iter().enumerate() {
                if self.root[v] == l.root && !self.passes_by(f, c, k, v, l) {
                    reads = true;
                    writes |= !sig.params[k].has(Param::READONLY);
                }
            }
        }
        if let Callee::Func(id) = c
            && self.m.decls[id].attrs.pure_
        {
            writes = false;
        }
        if let Some(s) = self.callee(c) {
            reads = reads && self.touches(f, s.reads, c, args, l);
            writes = writes && self.touches(f, s.writes, c, args, l);
        }
        reads |= !matches!(l.root, Root::Slot(_)) && self.shows_memory(&Inst::Call(c, args));
        (reads, writes && !l.frozen)
    }
    pub fn shows_memory(&self, op: &Inst) -> bool {
        self.callees.shows_memory(op)
    }
    pub fn may_be_shown(&self, op: &Inst) -> bool {
        self.callees.traps_return
            && match *op {
                Inst::Store(_, p, ..) | Inst::MaskStore(_, _, p, ..) | Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) | Inst::MemSet(p, ..) => !matches!(self.root[p], Root::Slot(_)),
                op => op.writes_mem(),
            }
    }
    fn passes_by(&self, f: &Function, c: Callee, k: usize, given: Value, l: &Loc) -> bool {
        let Some(r) = self.callee(c).and_then(|s| s.within.of(k)) else { return false };
        let far = |start: Poly| l.addr.distance_from(&start.plus(r.from as i64), f.pointer().scalar_bits()).is_some_and(|d| if d < 0 { l.size.is_some_and(|n| d.unsigned_abs() >= n) } else { d as u64 >= r.size() });
        r.is_empty() || fixed_address(f, given).is_some_and(far)
    }
    fn touches(&self, f: &Function, t: Touch, c: Callee, args: dream_base::List<Value>, l: &Loc) -> bool {
        match t {
            Touch::Nothing => false,
            Touch::Params(_) => f.vals[args].iter().enumerate().any(|(k, v)| t.reaches(k) && f.ty(*v).is_ptr() && !self.roots_disjoint(f, self.root[*v], l.root) && !self.passes_by(f, c, k, *v, l)),
            Touch::Anything => true,
        }
    }
    pub fn dereferenceable(&self, f: &Function, l: &Loc) -> bool {
        let Some(size) = l.size else { return false };
        if f.alias_chain(l.alias).any(|c| c.mapped && c.depth < self.depth) {
            return true;
        }
        let limit = match l.root {
            Root::Param(k) => f.sig.params[k as usize].deref as u64,
            Root::Slot(s) => f.slots[s].size as u64,
            Root::Global(g) => self.m.globals[g].data.len() as u64 + self.m.globals[g].zeroed,
            Root::Foreign => return false,
        };
        let [m] = l.addr.terms() else { return false };
        let base = m.k == 1
            && m.b == Fac::ONE
            && match (m.a.kind(), l.root) {
                (FacKind::Slot(a), Root::Slot(b)) => a == b,
                (FacKind::Global(a), Root::Global(b)) => a == b,
                (FacKind::Val(v), Root::Param(k)) => f.blocks[Function::ENTRY].params[k as usize] == v,
                _ => false,
            };
        base && l.addr.c >= 0 && l.addr.c as u64 + size <= limit
    }
}

pub fn is_context(f: &Function, r: Root) -> bool {
    matches!(r, Root::Param(k) if f.sig.params[k as usize].has(Param::CTX))
}
