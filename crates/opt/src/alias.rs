use crate::pm::ModCx;
use crate::summary::Touch;
use dream_base::{BitSet, List};
use dream_ir::cfg::Cfg;
use dream_ir::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Root {
    Unknown,
    Param(u32),
    Slot(Slot),
    Global(GlobalId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Place {
    pub ptr: Value,
    pub off: i64,
    pub size: u64,
    pub alias: AliasId,
    pub frozen: bool,
}
pub const UNBOUNDED: u64 = u64::MAX;

#[derive(Clone, Copy)]
struct Info {
    root: Root,
    off: Option<i64>,
}

pub struct Pointers<'a> {
    pub cx: &'a ModCx<'a>,
    info: Vec<Info>,
    captured_slots: BitSet,
    captured_params: BitSet,
    noalias: u64,
    readonly: u64,
}

impl<'a> Pointers<'a> {
    pub fn compute(f: &Function, cfg: &Cfg, cx: &'a ModCx<'a>) -> Pointers<'a> {
        let flag = |bit: u8| f.sig.params.iter().take(64).enumerate().fold(0u64, |m, (k, p)| m | (p.has(bit) as u64) << k);
        let mut p = Pointers {
            cx,
            info: vec![Info { root: Root::Unknown, off: None }; f.values.len()],
            captured_slots: BitSet::new(f.slots.len()),
            captured_params: BitSet::new(f.sig.params.len()),
            noalias: flag(Param::NOALIAS),
            readonly: flag(Param::READONLY),
        };
        for (k, v) in f.blocks[Function::ENTRY].params.iter().enumerate() {
            if f.ty(*v).is_ptr() {
                p.info[v.0 as usize] = Info { root: Root::Param(k as u32), off: Some(0) };
            }
        }
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                let node = &f.insts[i];
                match node.op {
                    Inst::SlotAddr(s, o) => p.info[node.first.0 as usize] = Info { root: Root::Slot(s), off: Some(o as i64) },
                    Inst::GlobalAddr(g, o) => p.info[node.first.0 as usize] = Info { root: Root::Global(g), off: Some(o as i64) },
                    Inst::Addr { base, index, disp, .. } => {
                        let b = p.info[base.0 as usize];
                        p.info[node.first.0 as usize] = Info { root: b.root, off: b.off.filter(|_| index.is_none()).map(|o| o + disp as i64) };
                    }
                    Inst::Select(_, x, y) if f.ty(x).is_ptr() => {
                        let (a, b) = (p.info[x.0 as usize], p.info[y.0 as usize]);
                        if a.root == b.root {
                            p.info[node.first.0 as usize] = Info { root: a.root, off: a.off.filter(|_| a.off == b.off) };
                        } else {
                            p.capture(x);
                            p.capture(y);
                        }
                    }
                    Inst::Cast(CastOp::PtrToInt | CastOp::Bitcast, _, x) | Inst::BlackBox(x) | Inst::Splat(_, x) | Inst::Insert(_, x, _) => p.capture(x),
                    Inst::Store(v, ..) | Inst::AtomicStore(v, ..) | Inst::AtomicRmw(_, _, v, _) => p.capture(v),
                    Inst::CmpXchg(_, e, v, _) => {
                        p.capture(e);
                        p.capture(v);
                    }
                    Inst::SwitchStack { save, to, arg } => [save, to, arg].into_iter().for_each(|v| p.capture(v)),
                    Inst::Syscall(l) => f.vals[l].iter().for_each(|v| p.capture(*v)),
                    Inst::Call(c, l) => p.capture_args(f, c, l),
                    _ => {}
                }
            }
            match f.blocks[b].term {
                Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) => p.capture_args(f, callee, args),
                Term::Ret(l) | Term::Fail(l) => f.vals[l].iter().for_each(|v| p.capture(*v)),
                _ => {}
            }
            f.successors(b, |t| f.vals[t.args].iter().for_each(|v| p.capture(*v)));
        }
        p
    }
    fn capture(&mut self, v: Value) {
        match self.info[v.0 as usize].root {
            Root::Slot(s) => {
                self.captured_slots.insert(s.0 as usize);
            }
            Root::Param(k) => {
                self.captured_params.insert(k as usize);
            }
            _ => {}
        }
    }
    fn capture_args(&mut self, f: &Function, c: Callee, l: List<Value>) {
        let mask = match c {
            Callee::Func(g) => self.cx.summary(g).captures,
            Callee::Indirect(..) => u64::MAX,
        };
        for (k, v) in f.vals[l].iter().enumerate() {
            if k >= 64 || mask >> k & 1 != 0 {
                self.capture(*v);
            }
        }
    }

    pub fn root(&self, v: Value) -> Root {
        self.info.get(v.0 as usize).map_or(Root::Unknown, |i| i.root)
    }
    pub fn offset(&self, v: Value) -> Option<i64> {
        self.info.get(v.0 as usize).and_then(|i| i.off)
    }
    pub fn place(&self, ptr: Value, off: i32, size: u64, mem: Mem) -> Place {
        let frozen = mem.has(Mem::INVARIANT)
            || match self.root(ptr) {
                Root::Param(k) => k < 64 && self.readonly >> k & 1 != 0,
                Root::Global(g) => !self.cx.m.globals[g].writable,
                _ => false,
            };
        Place { ptr, off: off as i64, size, alias: mem.alias, frozen }
    }
    pub fn is_captured(&self, r: Root) -> bool {
        match r {
            Root::Slot(s) => self.captured_slots.contains(s.0 as usize),
            Root::Param(k) => self.captured_params.contains(k as usize),
            _ => true,
        }
    }
    fn is_noalias(&self, r: Root) -> bool {
        matches!(r, Root::Param(k) if k < 64 && self.noalias >> k & 1 != 0)
    }
    pub fn private(&self, r: Root) -> bool {
        (matches!(r, Root::Slot(_)) || self.is_noalias(r)) && !self.is_captured(r)
    }
    fn roots_disjoint(&self, a: Root, b: Root) -> bool {
        if a == b {
            return false;
        }
        for (x, y) in [(a, b), (b, a)] {
            match (x, y) {
                (Root::Slot(_), Root::Slot(_) | Root::Global(_) | Root::Param(_)) | (Root::Global(_), Root::Global(_)) => return true,
                _ => {}
            }
            if self.private(x) || self.is_noalias(x) && y != Root::Unknown {
                return true;
            }
        }
        false
    }

    pub fn may_overlap(&self, f: &Function, a: &Place, b: &Place) -> bool {
        if a.alias != b.alias && a.alias.is_some() && b.alias.is_some() && f.alias[a.alias] == f.alias[b.alias] {
            return false;
        }
        let apart = |ao: i64, bo: i64| ao as i128 + a.size as i128 <= bo as i128 || bo as i128 + b.size as i128 <= ao as i128;
        if a.ptr == b.ptr {
            return !apart(a.off, b.off);
        }
        let (ra, rb) = (self.root(a.ptr), self.root(b.ptr));
        if ra == rb && ra != Root::Unknown {
            return match (self.offset(a.ptr), self.offset(b.ptr)) {
                (Some(x), Some(y)) => !apart(x + a.off, y + b.off),
                _ => true,
            };
        }
        if let (Inst::Addr { base: x, index: i, scale: s, disp: p }, Inst::Addr { base: y, index: j, scale: t, disp: q }) = (def(f, a.ptr), def(f, b.ptr)) {
            if x == y && i == j && s == t {
                return !apart(p as i64 + a.off, q as i64 + b.off);
            }
        }
        for (p, q, po, qo) in [(a, b, a.off, b.off), (b, a, b.off, a.off)] {
            if let Inst::Addr { base, index: Value::NONE, disp, .. } = def(f, p.ptr) {
                if base == q.ptr {
                    let (x, y) = (disp as i64 + po, qo);
                    return !(x as i128 + p.size as i128 <= y as i128 || y as i128 + q.size as i128 <= x as i128);
                }
            }
        }
        !self.roots_disjoint(ra, rb)
    }

    fn touches(&self, f: &Function, t: Touch, args: List<Value>, p: &Place) -> bool {
        let root = self.root(p.ptr);
        let passed = |mask: u64| {
            f.vals[args].iter().enumerate().any(|(k, v)| {
                (k >= 64 || mask >> k & 1 != 0) && f.ty(*v).is_ptr() && {
                    let whole = Place { ptr: *v, off: i64::MIN / 4, size: UNBOUNDED / 2, alias: AliasId::NONE, frozen: false };
                    self.may_overlap(f, &whole, p)
                }
            })
        };
        match t {
            Touch::Nothing => false,
            Touch::Params(mask) => passed(mask),
            Touch::Anything => !self.private(root) || passed(u64::MAX),
        }
    }
    pub fn call_reads(&self, f: &Function, c: Callee, args: List<Value>, p: &Place) -> bool {
        self.touches(f, self.effects(c).0, args, p)
    }
    pub fn call_writes(&self, f: &Function, c: Callee, args: List<Value>, p: &Place) -> bool {
        !p.frozen && self.touches(f, self.effects(c).1, args, p)
    }
    fn effects(&self, c: Callee) -> (Touch, Touch) {
        match c {
            Callee::Func(g) => {
                let s = self.cx.summary(g);
                let writes = if self.cx.m.decls[g].attrs.pure_ { Touch::Nothing } else { s.writes };
                (s.reads, writes)
            }
            Callee::Indirect(..) => (Touch::Anything, Touch::Anything),
        }
    }

    pub fn dereferenceable(&self, f: &Function, ptr: Value, off: i64, size: u64) -> bool {
        let Some(o) = self.offset(ptr) else { return false };
        let limit = match self.root(ptr) {
            Root::Unknown => return false,
            Root::Param(k) => f.sig.params[k as usize].deref as u64,
            Root::Slot(s) => f.slots[s].size as u64,
            Root::Global(g) => self.cx.m.globals[g].data.len() as u64 + self.cx.m.globals[g].zeroed,
        };
        o + off >= 0 && (o + off) as u64 + size <= limit
    }
}

fn def(f: &Function, v: Value) -> Inst {
    f.def_inst(v).unwrap_or(Inst::Nop)
}
