mod analyze;
mod calls;
mod edges;
mod float;
mod int;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod jit;
mod memory;
mod regs;
mod vector;

pub use memory::helpers;

use analyze::*;
use calls::Jump;
use dream_base::Span;
use dream_ir::*;
use dream_x64::abi::CALLER_SAVED;
use dream_x64::obj::Code;
use dream_x64::*;
use edges::{Cnd, Move};
use regs::*;
use std::cell::Cell;
use std::sync::LazyLock;

pub(crate) const NONE: u32 = u32::MAX;

pub fn compile(m: &Module, id: FuncId, f: &Function) -> Code {
    if f.frame_never_fits() {
        return compile(m, id, &f.overflowing());
    }
    static EMPTY: LazyLock<(Module, Function)> = LazyLock::new(Default::default);
    thread_local!(static IDLE: Cell<Option<Box<Compiler<'static>>>> = const { Cell::new(None) });
    let idle = IDLE.take().unwrap_or_else(|| Box::new(Compiler::new(&EMPTY.0, FuncId(0), &EMPTY.1)));
    let mut c = Compiler::rebind(idle, m, id, f);
    let code = c.run();
    IDLE.set(Some(Compiler::rebind(c, &EMPTY.0, FuncId(0), &EMPTY.1)));
    code
}

pub(crate) struct Compiler<'a> {
    m: &'a Module,
    f: &'a Function,
    id: FuncId,
    a: Asm,
    info: Vec<Info>,
    pos: Vec<u32>,
    order: Vec<Block>,
    blocks: Vec<BlockCx>,
    blocks_by_pos: Vec<BlockCx>,
    loops: Vec<LoopCx>,
    states: Vec<Regs>,
    work: Vec<u32>,
    keys: Vec<(i64, u32)>,
    case_labels: Vec<Label>,
    moves: Vec<Move>,
    slot_at: Vec<i32>,
    free_slots: [Vec<i32>; 3],
    limbo: Vec<(usize, i32)>,
    traps: Vec<(Label, TrapCode, Span)>,
    stubs: Vec<float::Stub>,
    incoming: Vec<u32>,
    returns: Vec<u32>,
    tails: Vec<(u32, Jump)>,
    callees: Vec<FuncId>,

    r: Regs,
    locked: u32,
    used: u32,
    gprs: u32,
    loop_regs: u32,
    clock: u32,
    cur: u32,
    first_label: u32,
    epilogue: Label,
    helpers: [Option<Label>; memory::HELPERS],
    flags_live: bool,
    tested: (u32, Reg, Sz),
    pending: Option<(Value, Cnd)>,
    span: Span,
    frame: i32,
    frame_bytes: i32,
    out_area: u32,
    incoming_bytes: u32,
    extra_stack: u32,
    realign: i32,
    lanes_slot: i32,
    has_calls: bool,
    makes_calls: bool,
    indirect: bool,
    keeps_flags: bool,
    shares_epilogue: bool,
    returns_at_end: bool,
}

impl<'a> Compiler<'a> {
    fn new(m: &'a Module, id: FuncId, f: &'a Function) -> Compiler<'a> {
        Compiler {
            m,
            f,
            id,
            a: Asm::new(),
            info: vec![],
            pos: vec![],
            order: vec![],
            blocks: vec![],
            blocks_by_pos: vec![],
            loops: vec![],
            states: vec![],
            work: vec![],
            keys: vec![],
            case_labels: vec![],
            moves: vec![],
            slot_at: vec![],
            free_slots: [vec![], vec![], vec![]],
            limbo: vec![],
            traps: vec![],
            stubs: vec![],
            incoming: vec![],
            returns: vec![],
            tails: vec![],
            callees: vec![],
            r: Regs::EMPTY,
            locked: 0,
            used: 0,
            gprs: GPRS,
            loop_regs: 0,
            clock: 0,
            cur: 0,
            first_label: 0,
            epilogue: Label(0),
            helpers: [None; memory::HELPERS],
            flags_live: false,
            tested: (0, Reg::RAX, Sz::B),
            pending: None,
            span: Span::NONE,
            frame: 0,
            frame_bytes: 0,
            out_area: 0,
            incoming_bytes: 0,
            extra_stack: 0,
            realign: 0,
            lanes_slot: -1,
            has_calls: false,
            makes_calls: false,
            indirect: false,
            keeps_flags: false,
            shares_epilogue: false,
            returns_at_end: false,
        }
    }
    fn rebind<'b>(c: Box<Compiler<'_>>, m: &'b Module, id: FuncId, f: &'b Function) -> Box<Compiler<'b>> {
        let mut c: Box<Compiler<'b>> = unsafe { std::mem::transmute(c) };
        (c.m, c.f, c.id) = (m, f, id);
        c
    }
    fn reset(&mut self) {
        self.a.clear();
        self.free_slots.iter_mut().for_each(|s| s.clear());
        self.limbo.clear();
        self.traps.clear();
        self.stubs.clear();
        self.incoming.clear();
        self.returns.clear();
        self.tails.clear();
        self.callees.clear();
        self.moves.clear();
        self.r = Regs::EMPTY;
        self.locked = 0;
        self.used = 0;
        self.gprs = GPRS;
        self.loop_regs = 0;
        self.clock = 0;
        self.cur = 0;
        self.helpers = [None; memory::HELPERS];
        self.flags_live = false;
        self.pending = None;
        self.extra_stack = 0;
        self.lanes_slot = -1;
        self.makes_calls = false;
        self.indirect = false;
        self.keeps_flags = self.f.sig.errs.is_some();
        self.shares_epilogue = false;
        self.returns_at_end = false;
    }

    fn run(&mut self) -> Code {
        self.reset();
        self.order_blocks();
        self.measure_values();
        self.lay_out_frame();
        if self.realign != 0 {
            self.gprs &= !bit(Reg::RBP);
        }
        let n = self.order.len();
        if self.states.len() < n {
            self.states.resize(n, Regs::EMPTY);
        }
        self.first_label = self.a.labels(n).0;
        self.epilogue = self.a.label();
        self.a.buf.resize(calls::PROLOGUE_ROOM, 0xcc);
        self.entry();
        for i in 0..n {
            let b = self.order[i];
            self.a.bind(Label(self.first_label + i as u32));
            self.enter_block(i as u32);
            self.block(b);
            self.leave_block();
        }
        let (skip, frame_size) = self.finish_frame();
        self.emit_stubs();
        self.emit_helpers();
        for k in 0..self.traps.len() {
            let (l, code, span) = self.traps[k];
            self.a.bind(l);
            self.a.trap(code, span);
        }
        if cfg!(debug_assertions) {
            for &b in &self.order {
                let vals = self.f.blocks[b].insts.iter().flat_map(|i| self.f.insts[*i].results()).chain(self.f.blocks[b].params.iter().copied());
                for v in vals {
                    assert_eq!(self.inf(v).uses, 0, "{v} of @{} was not released", self.m.decls[self.id].name);
                }
            }
        }
        let mut code = self.a.finish_from(skip as u32);
        code.frame_size = frame_size;
        code.callees = self.callees.as_slice().into();
        code.has_indirect_calls = self.indirect;
        code.clobbers = CALLER_SAVED.bits();
        let below = if self.realign != 0 { 0 } else { self.frame_bytes + 8 * self.pushes().count() as i32 };
        code.slots = self.slot_at.iter().map(|at| Some(at - below)).collect();
        code
    }

    fn block(&mut self, b: Block) {
        let f = self.f;
        let bd = &f.blocks[b];
        for (k, &id) in bd.insts.iter().enumerate() {
            let n = &f.insts[id];
            if n.count == 1 {
                let i = &self.info[n.first.0 as usize];
                if i.kind.is_remat() {
                    continue;
                }
                if i.uses == 0 && !n.op.has_effect() {
                    f.operands(&n.op, |v| self.release(v));
                    continue;
                }
            }
            let span = f.spans[id];
            if span != Span::NONE {
                self.a.line(span);
            }
            self.span = span;
            self.locked = 0;
            self.reuse_slots();
            self.inst(n, id, bd, k);
        }
        if bd.term_span != Span::NONE {
            self.a.line(bd.term_span);
        }
        self.span = bd.term_span;
        self.reuse_slots();
        self.terminator(b);
    }

    #[inline]
    fn reuse_slots(&mut self) {
        while let Some((class, slot)) = self.limbo.pop() {
            self.free_slots[class].push(slot);
        }
    }

    #[inline]
    fn inst(&mut self, n: &InstNode, id: InstId, bd: &BlockData, k: usize) {
        use Inst::*;
        let v = n.first;
        match n.op {
            Nop | Assume(_) | Valid(..) | Iconst(..) | Fconst(..) | Vconst(..) | GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) => {}
            ThreadPtr => {
                let r = self.result(v);
                self.a.mov_fs(r, 0);
            }
            Bin(op, a, b) => self.bin(v, op, a, b),
            Un(op, a) => self.un(v, op, a),
            Cast(op, to, a) => self.cast(v, op, to, a),
            Cmp(cc, a, b) => {
                if self.inf(a).ty.is_vector() {
                    self.vec_cmp(v, cc, a, b);
                } else if self.defers_condition(v) {
                    self.defer(v, Kind::Cmp, id);
                } else {
                    let c = self.compare(cc, a, b);
                    self.set_condition(v, c);
                }
            }
            Fcmp(cc, a, b) => {
                if self.inf(a).ty.is_vector() {
                    self.vec_fcmp(v, cc, a, b);
                } else if self.defers_condition(v) {
                    self.defer(v, Kind::Cmp, id);
                } else {
                    let c = self.fcompare(cc, a, b);
                    self.set_condition(v, c);
                }
            }
            Select(c, a, b) => self.select(v, c, a, b),
            Fma(a, b, c) => self.fma(v, a, b, c),
            Ck(op, a, b) => {
                let (r, c) = self.checked(v, op, a, b);
                self.trap_if(c, TrapCode::Overflow);
                self.define(v, r);
            }
            Ovf(op, a, b) => {
                let flag = Value(v.0 + 1);
                let (r, c) = self.checked(v, op, a, b);
                self.define(v, r);
                if self.inf(flag).uses == 1 && self.consumed_next(flag, bd, k) {
                    self.pending = Some((flag, c));
                } else if self.inf(flag).uses != 0 {
                    self.lock(r);
                    self.set_condition(flag, c);
                }
            }
            MulWide(signed, a, b) => self.mul_wide(v, signed, a, b),
            Check(c, code) => {
                let c = self.condition(c);
                self.trap_if(c.negate(), code);
            }
            Addr { base, index, scale, disp } => {
                let simple = index.is_none() || matches!(scale, 1 | 2 | 4 | 8) || self.inf(index).kind == Kind::Iconst;
                if simple && self.inf(v).flags & ESCAPES == 0 {
                    self.defer(v, Kind::Addr, id);
                } else {
                    self.address(v, base, index, scale, disp, id);
                }
            }
            Load(ty, p, off, _) => {
                if self.inf(v).uses == 1 && self.folds_next(v, ty, bd, k) {
                    self.defer(v, Kind::Load, id);
                    return;
                }
                let m = self.addr_of(p, off);
                self.release(p);
                let r = self.result(v);
                self.load_mem_to(r, ty, m);
            }
            Store(x, p, off, _) => self.store(x, p, off),
            MemCopy(d, s, n, _) => self.mem_copy(d, s, n, false),
            MemMove(d, s, n, _) => self.mem_copy(d, s, n, true),
            MemSet(d, b, n, _) => self.mem_set(d, b, n),
            MemEq(a, b, n) => self.mem_eq(v, a, b, n),
            MemCmp(a, b, n) => self.mem_cmp(v, a, b, n),
            Call(c, l) => self.call_inst(c, l, n),
            Splat(ty, a) => self.splat(v, ty, a),
            Extract(a, l) => self.extract(v, a, l),
            Insert(a, x, l) => self.insert(v, a, x, l),
            Shuffle(a, b, m) => self.shuffle(v, a, b, m),
            ShuffleBytes(a, b) => self.shuffle_bytes(v, a, b),
            Reduce(op, a) => self.reduce(v, op, a),
            AtomicLoad(ty, p, _) => {
                let m = self.addr_of(p, 0);
                self.release(p);
                let r = self.result(v);
                self.load_mem_to(r, ty, m);
            }
            AtomicStore(x, p, o) => self.atomic_store(x, p, o),
            AtomicRmw(op, p, x, _) => self.atomic_rmw(v, op, p, x),
            CmpXchg(p, e, x, _) => {
                let flag = Value(v.0 + 1);
                let fused = self.inf(flag).uses == 1 && self.consumed_next(flag, bd, k);
                self.cmpxchg(v, p, e, x, fused);
            }
            Fence(o) => {
                if o == Order::SeqCst {
                    self.a.mfence();
                }
            }
            Syscall(l) => self.syscall(l, v),
            Prefetch(p) => {
                let m = self.addr_of(p, 0);
                self.a.prefetch(dream_x64::Prefetch::T0, m);
                self.release(p);
            }
            CycleCount => {
                self.claim(Reg::RAX);
                self.claim(Reg::RDX);
                self.a.rdtsc();
                self.a.shift_imm(Shift::Shl, Sz::Q, Reg::RDX, 32);
                self.a.alu(Alu::Or, Sz::Q, Reg::RAX, Reg::RDX);
                self.define(v, Reg::RAX);
            }
            BlackBox(a) => {
                let r = self.take(a, v);
                self.define(v, r);
            }
            SwitchStack { save, to, arg } => self.switch_stack(save, to, arg, v),
        }
    }

    #[inline]
    fn defer(&mut self, v: Value, kind: Kind, id: InstId) {
        let i = self.inf_mut(v);
        i.kind = kind;
        i.aux = id.0 as i64;
    }
    #[inline]
    fn defers_condition(&self, v: Value) -> bool {
        let i = self.inf(v);
        i.uses == 1 && i.flags & (CONDITION | ESCAPES) == CONDITION
    }
    fn consumed_next(&self, flag: Value, bd: &BlockData, k: usize) -> bool {
        match bd.insts.get(k + 1) {
            Some(&i) => matches!(self.f.insts[i].op, Inst::Check(c, _) if c == flag),
            None => matches!(bd.term, Term::Br { cond, .. } if cond == flag),
        }
    }
    fn folds_next(&self, v: Value, ty: Type, bd: &BlockData, k: usize) -> bool {
        let Some(&next) = bd.insts.get(k + 1) else { return false };
        let node = &self.f.insts[next];
        let constant = |x: Value| self.inf(x).kind.is_remat();
        match node.op {
            Inst::Bin(op, a, b) => {
                use BinOp::*;
                let placed = if b == v { a != v } else { a == v && op.commutative() && !constant(b) };
                placed && self.inf(node.first).uses != 0 && match ty {
                    Type::I32 | Type::I64 => matches!(op, Add | Sub | And | Or | Xor | Mul),
                    Type::F32 | Type::F64 => matches!(op, FAdd | FSub | FMul | FDiv),
                    _ => false,
                }
            }
            Inst::Cmp(_, a, b) => {
                if !ty.is_gpr() || ty == Type::B1 || (a == v) == (b == v) {
                    return false;
                }
                let c = node.first;
                let i = self.inf(c);
                i.uses != 0 && (!self.defers_condition(c) || self.consumed_next(c, bd, k + 1))
            }
            Inst::Cast(CastOp::Zext | CastOp::Sext, _, a) => a == v && ty.is_gpr() && ty != Type::B1 && self.inf(node.first).uses != 0,
            _ => false,
        }
    }

    fn trap_if(&mut self, c: Cnd, code: TrapCode) {
        if c == Cnd::Const(false) {
            return;
        }
        let l = self.a.label();
        self.traps.push((l, code, self.span));
        self.jump_if(c, l);
    }
}
