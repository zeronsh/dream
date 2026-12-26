use crate::machine::*;
use crate::{Compiler, NONE};
use dream_ir::*;
use std::marker::PhantomData;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Kind {
    Normal,
    Iconst,
    Fconst,
    Vconst,
    SlotAddr,
    GlobalAddr,
    FuncAddr,
    Ctx,
    Addr,
    Cmp,
    Load,
}
impl Kind {
    #[inline]
    pub fn is_remat(self) -> bool {
        matches!(self, Kind::Iconst | Kind::Fconst | Kind::Vconst | Kind::SlotAddr | Kind::GlobalAddr | Kind::FuncAddr)
    }
}

pub const ESCAPES: u8 = 1;
pub const CONDITION: u8 = 2;
pub const CROSSES_CALL: u8 = 4;
pub const HOMED: u8 = 8;

#[derive(Clone, Copy)]
pub struct Info {
    pub aux: i64,
    pub uses: u32,
    pub last: u32,
    pub def: u32,
    pub slot: i32,
    pub next: u32,
    pub reg: u8,
    pub kind: Kind,
    pub ty: Type,
    pub flags: u8,
}
impl Info {
    pub const BLANK: Info =
        Info { aux: 0, uses: 0, last: 0, def: 0, slot: -1, next: NONE, reg: 0xff, kind: Kind::Normal, ty: Type::B1, flags: 0 };
}

#[derive(Clone, Copy, Default)]
pub struct BlockCx {
    pub preds: u32,
    pub expire: u32,
    pub loop_: u32,
    pub ready: bool,
}

pub const MAX_HINTS: usize = 16;
#[derive(Clone, Copy)]
pub struct LoopCx {
    pub start: u32,
    pub end: u32,
    pub parent: u32,
    pub has_call: bool,
    pub hint_count: u8,
    pub regs: u64,
    pub hints: [u32; MAX_HINTS],
}
impl LoopCx {
    fn hint(&mut self, v: u32) {
        let n = self.hint_count as usize;
        if n < MAX_HINTS && !self.hints[..n].contains(&v) {
            self.hints[n] = v;
            self.hint_count += 1;
        }
    }
}

const DONE: u32 = 1 << 31;
const UNSEEN: u32 = u32::MAX;
const OPEN: u32 = u32::MAX - 1;

impl<M: Machine> Compiler<'_, M> {
    pub fn order_blocks(&mut self) {
        let f = self.f;
        let n = f.blocks.len();
        self.pos.clear();
        self.pos.resize(n, UNSEEN);
        self.order.clear();
        self.blocks.clear();
        self.blocks.resize(n, BlockCx { preds: 0, expire: NONE, loop_: NONE, ready: false });
        self.loops.clear();
        let mut cyclic = false;
        let mut stack = std::mem::take(&mut self.work);
        stack.clear();
        stack.push(0);
        let mut done = 0;
        while let Some(top) = stack.pop() {
            if top & DONE != 0 {
                self.pos[(top & !DONE) as usize] = done;
                done += 1;
                self.order.push(Block(top & !DONE));
                continue;
            }
            if self.pos[top as usize] != UNSEEN {
                continue;
            }
            self.pos[top as usize] = OPEN;
            stack.push(top | DONE);
            let mut go = |t: Block| {
                self.blocks[t.0 as usize].preds += 1;
                match self.pos[t.0 as usize] {
                    UNSEEN => stack.push(t.0),
                    OPEN => cyclic = true,
                    _ => {}
                }
            };
            match f.blocks[Block(top)].term {
                Term::Jump(t) => go(t.block),
                Term::Br { then, els, hint, .. } => {
                    let later = hint == Hint::Unlikely || f.blocks[then.block].cold && !f.blocks[els.block].cold;
                    let (a, b) = if later { (els, then) } else { (then, els) };
                    go(a.block);
                    go(b.block);
                }
                Term::Switch { cases, default, .. } => {
                    f.cases[cases].iter().for_each(|(_, t)| go(t.block));
                    go(default.block);
                }
                Term::Invoke { ok, err, .. } => {
                    go(ok.block);
                    go(err.block);
                }
                _ => {}
            }
        }
        self.work = stack;
        self.order.reverse();
        let n = self.order.len() as u32;
        let preds = std::mem::take(&mut self.blocks);
        self.blocks_by_pos.clear();
        for (i, b) in self.order.iter().enumerate() {
            self.pos[b.0 as usize] = n - 1 - self.pos[b.0 as usize];
            debug_assert_eq!(self.pos[b.0 as usize], i as u32);
            self.blocks_by_pos.push(preds[b.0 as usize]);
        }
        self.blocks = std::mem::replace(&mut self.blocks_by_pos, preds);
        if cyclic {
            self.find_loops();
        }
    }

    fn find_loops(&mut self) {
        let f = self.f;
        let n = self.order.len();
        let mut ends = std::mem::take(&mut self.work);
        ends.clear();
        ends.resize(n, NONE);
        for (i, &b) in self.order.iter().enumerate() {
            f.successors(b, |t| {
                let p = self.pos[t.block.0 as usize] as usize;
                if p <= i {
                    ends[p] = i as u32;
                }
            });
        }
        for h in 0..n {
            if ends[h] != NONE {
                self.loops.push(LoopCx { start: h as u32, end: ends[h], parent: NONE, has_call: false, hint_count: 0, regs: 0, hints: [0; MAX_HINTS] });
            }
        }
        ends.clear();
        for i in (0..self.loops.len()).rev() {
            while let Some(&k) = ends.last() {
                let inner = self.loops[k as usize];
                if inner.start > self.loops[i].end {
                    break;
                }
                self.loops[i].end = self.loops[i].end.max(inner.end);
                self.loops[k as usize].parent = i as u32;
                ends.pop();
            }
            ends.push(i as u32);
        }
        self.work = ends;
        let (mut cur, mut next) = (NONE, 0);
        for i in 0..n as u32 {
            while cur != NONE && self.loops[cur as usize].end < i {
                cur = self.loops[cur as usize].parent;
            }
            if next < self.loops.len() && self.loops[next].start == i {
                cur = next as u32;
                next += 1;
            }
            self.blocks[i as usize].loop_ = cur;
        }
    }

    pub fn measure_values(&mut self) {
        let f = self.f;
        if self.info.len() < f.values.len() {
            self.info.resize(f.values.len(), Info::BLANK);
        }
        let mut s = Scan::<M> {
            info: &mut self.info,
            loops: &mut self.loops,
            f,
            m: self.m,
            before_avx: self.before_avx,
            cur: 0,
            loop_: NONE,
            calls: 0,
            out: 0,
            vals: f.vals.raw.as_slice(),
            machine: PhantomData,
        };
        for (i, &b) in self.order.iter().enumerate() {
            s.cur = i as u32;
            s.loop_ = self.blocks[i].loop_;
            s.block(b);
        }
        let (out, calls) = (s.out, s.calls);
        self.has_calls = calls != 0;
        self.out_area = out.next_multiple_of(M::OUT_ALIGN);
        for i in (0..self.loops.len()).rev() {
            let l = self.loops[i];
            if l.parent == NONE {
                continue;
            }
            let p = &mut self.loops[l.parent as usize];
            p.has_call |= l.has_call;
            for &v in &l.hints[..l.hint_count as usize] {
                if self.info[v as usize].def < p.start {
                    p.hint(v);
                }
            }
        }
    }
}

struct Scan<'a, M> {
    info: &'a mut Vec<Info>,
    loops: &'a mut Vec<LoopCx>,
    f: &'a Function,
    m: &'a Module,
    before_avx: bool,
    vals: &'a [Value],
    cur: u32,
    loop_: u32,
    calls: u32,
    out: u32,
    machine: PhantomData<M>,
}

impl<M: Machine> Scan<'_, M> {
    #[inline(always)]
    fn at(&mut self, v: Value) -> &mut Info {
        debug_assert!((v.0 as usize) < self.info.len());
        unsafe { self.info.get_unchecked_mut(v.0 as usize) }
    }
    #[inline(always)]
    fn define(&mut self, v: Value, kind: Kind, aux: i64) {
        let (ty, def) = (self.f.values[v].ty, self.cur);
        *self.at(v) = Info { aux, uses: 0, last: 0, def, slot: -1, next: NONE, reg: 0xff, kind, ty, flags: 0 };
    }
    #[inline(always)]
    fn touch(&mut self, v: Value, flags: u8) {
        let (cur, calls) = (self.cur, self.calls);
        let i = self.at(v);
        i.uses += 1;
        i.last = i.last.max(cur * 2);
        if i.kind == Kind::Normal && i.aux != calls as i64 {
            i.flags |= CROSSES_CALL;
        }
        if i.def == cur {
            i.flags |= flags;
            return;
        }
        i.flags |= ESCAPES;
        let def = i.def;
        if self.loop_ != NONE && self.loops[self.loop_ as usize].start > def {
            let mut l = self.loop_;
            self.loops[l as usize].hint(v.0);
            loop {
                let p = self.loops[l as usize].parent;
                if p == NONE || self.loops[p as usize].start <= def {
                    break;
                }
                l = p;
            }
            let end = self.loops[l as usize].end * 2 + 1;
            let i = self.at(v);
            i.last = i.last.max(end);
        }
    }
    #[inline(always)]
    fn any(&mut self, v: Value) {
        self.touch(v, ESCAPES);
    }
    #[inline(always)]
    fn addr(&mut self, v: Value) {
        self.touch(v, 0);
    }
    fn list(&mut self, l: dream_base::List<Value>) {
        for k in l.range() {
            self.any(self.vals[k]);
        }
    }
    fn target(&mut self, t: Target) {
        let params = &self.f.blocks[t.block].params;
        let lead = params.len() - t.args.len();
        for (k, i) in t.args.range().enumerate() {
            let v = self.vals[i];
            self.any(v);
            self.info[v.0 as usize].next = params[lead + k].0;
        }
    }
    fn clobbers_all(&mut self) {
        self.calls += 1;
        if self.loop_ != NONE {
            self.loops[self.loop_ as usize].has_call = true;
        }
    }
    fn call(&mut self, c: Callee, args: dream_base::List<Value>, cold: bool) {
        if let Callee::Indirect(v, _) = c {
            self.any(v);
        }
        self.list(args);
        if args.len() > 6 || self.m.callee_sig(c).conv != Conv::Dream {
            let sig = &*M::signature(self.m.callee_sig(c), self.before_avx);
            let mut a = M::Assigner::of(sig.conv);
            for p in &sig.params {
                (0..M::Assigner::parts(p.ty)).for_each(|_| _ = a.arg(p));
            }
            self.out = self.out.max(if sig.conv == Conv::Chain { M::chain_stack(self.before_avx) } else { a.stack_bytes() });
        }
        if cold {
            self.calls += 1;
        } else {
            self.clobbers_all();
        }
    }

    fn block(&mut self, b: Block) {
        use Inst::*;
        let f = self.f;
        let bd = &f.blocks[b];
        for &p in &bd.params {
            self.define(p, Kind::Normal, self.calls as i64);
        }
        for &id in &bd.insts {
            let n = &f.insts[id];
            let (mut kind, mut aux) = (Kind::Normal, self.calls as i64);
            match n.op {
                Nop | Fence(_) | Pause | CycleCount | ThreadPtr | MaskLoad(..) | MaskStore(..) => {}
                Assume(_) | Valid(..) => continue,
                Iconst(_, c) => (kind, aux) = (Kind::Iconst, c),
                Fconst(_, c) => (kind, aux) = (Kind::Fconst, c as i64),
                Vconst(_, c) => (kind, aux) = (Kind::Vconst, c.0 as i64),
                GlobalAddr(g, o) => (kind, aux) = (Kind::GlobalAddr, (g.0 as i64) << 32 | o as u32 as i64),
                FuncAddr(g) => (kind, aux) = (Kind::FuncAddr, g.0 as i64),
                SlotAddr(s, o) => (kind, aux) = (Kind::SlotAddr, (s.0 as i64) << 32 | o as u32 as i64),
                Bin(_, a, b) | Cmp(_, a, b) | Fcmp(_, a, b) | Ck(_, a, b) | Ovf(_, a, b) | MulWide(_, a, b) | Insert(a, b, _) | Shuffle(a, b, _)
                | ShuffleBytes(a, b) | Digest(_, a, b) => {
                    self.any(a);
                    self.any(b);
                }
                Un(_, a) | Cast(_, _, a) | Splat(_, a) | Extract(a, _) | Reduce(_, a) | BlackBox(a) => self.any(a),
                Check(c, _) => self.touch(c, CONDITION),
                Select(c, a, b) => {
                    self.touch(c, CONDITION);
                    self.any(a);
                    self.any(b);
                }
                Fma(a, b, c) | Carry(_, a, b, c) | Sha(_, a, b, c) => {
                    self.any(a);
                    self.any(b);
                    self.any(c);
                }
                Addr { base, index, .. } => {
                    self.addr(base);
                    if index.is_some() {
                        self.any(index);
                    }
                }
                Load(_, p, ..) | AtomicLoad(_, p, _) | Prefetch(p) => self.addr(p),
                Store(v, p, ..) | AtomicStore(v, p, _) | AtomicRmw(_, p, v, _) => {
                    self.any(v);
                    self.addr(p);
                }
                MemCopy(a, b, c, _) | MemMove(a, b, c, _) | MemEq(a, b, c) | MemCmp(a, b, c) => {
                    self.addr(a);
                    self.addr(b);
                    self.any(c);
                }
                MemSet(a, b, c, _) => {
                    self.addr(a);
                    self.any(b);
                    self.any(c);
                }
                CmpXchg(p, a, b, _) => {
                    self.addr(p);
                    self.any(a);
                    self.any(b);
                }
                Call(c, l) => {
                    self.call(c, l, bd.cold);
                    aux = self.calls as i64;
                }
                Syscall(l) => self.list(l),
                Privileged(_, _, a, b) => {
                    self.any(a);
                    self.any(b);
                }
                SwitchStack { save, to, arg, block } => {
                    self.any(save);
                    self.any(to);
                    self.any(arg);
                    if block.is_some() {
                        self.any(block);
                    }
                    self.clobbers_all();
                    aux = self.calls as i64;
                }
            }
            for r in n.first.0..n.first.0.wrapping_add(n.count) {
                self.define(Value(r), kind, aux);
            }
        }
        match bd.term {
            Term::Jump(t) => self.target(t),
            Term::Br { cond, then, els, .. } => {
                self.touch(cond, CONDITION);
                self.target(then);
                self.target(els);
            }
            Term::Switch { val, cases, default } => {
                self.any(val);
                for (_, t) in &f.cases[cases] {
                    self.target(*t);
                }
                self.target(default);
            }
            Term::Ret(l) | Term::Fail(l) => self.list(l),
            Term::Invoke { callee, args, ok, err } => {
                self.call(callee, args, bd.cold);
                self.target(ok);
                self.target(err);
            }
            Term::TailCall(c, l) => self.call(c, l, true),
            Term::None | Term::Trap(_) | Term::Unreachable => {}
        }
    }
}
