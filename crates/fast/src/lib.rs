mod a64;
mod analyze;
mod calls;
mod edges;
#[cfg(any(all(target_arch = "x86_64", target_os = "freebsd"), all(any(target_arch = "x86_64", target_arch = "riscv64"), target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]
pub mod jit;
mod machine;
mod origins;
mod regs;
mod rv64;
mod x64;

pub use origins::{Cause, Held, Origin, Origins, Trap, compile_with_origins};
pub use x64::memory::helpers;

use analyze::*;
use dream_base::{BitSet, Span};
use dream_ir::*;
use dream_obj::{Arch, Code, Label, Target};
use edges::{Jump, Move};
use machine::*;
use regs::*;
use std::sync::LazyLock;

pub(crate) const NONE: u32 = u32::MAX;

pub fn expand(f: &Function, before_avx: bool) -> Option<Function> {
    x64::X64::expand(f, before_avx)
}

pub fn compile(m: &Module, id: FuncId, f: &Function) -> Code {
    compile_with::<x64::X64>(m, id, f, Target::X64_LINUX, false)
}

pub fn compile_for(target: Target, m: &Module, id: FuncId, f: &Function) -> Code {
    compile_on(target, false, m, id, f)
}

pub fn compile_on(target: Target, before_avx: bool, m: &Module, id: FuncId, f: &Function) -> Code {
    code_of(target, before_avx, m, id, f).at_a_multiple_of(f.attrs.align_log2, f.attrs.cold)
}

fn code_of(target: Target, before_avx: bool, m: &Module, id: FuncId, f: &Function) -> Code {
    if f.sig.conv == Conv::Interrupt {
        let answer = f.answers_interrupt().expect("the verifier has seen that it only calls");
        return match target.arch {
            Arch::A64 => dream_a64::interrupt::entry(answer, u64::MAX),
            Arch::X64 => dream_x64::interrupt::entry(answer, u64::MAX, if before_avx { dream_x64::L::X } else { dream_x64::L::Y }),
            _ => unreachable!("no program for {target} answers interrupts by itself"),
        };
    }
    match target.arch {
        Arch::X64 => compile_with::<x64::X64>(m, id, f, target, before_avx),
        Arch::A64 => compile_with::<a64::A64>(m, id, f, target, before_avx),
        Arch::Rv64 => compile_with::<rv64::Rv64>(m, id, f, target, before_avx),
        Arch::Wasm32 => unreachable!("a WebAssembly module is not written by this part of the compiler"),
    }
}

fn compile_with<M: Machine>(m: &Module, id: FuncId, f: &Function, target: Target, before_avx: bool) -> Code
where
    for<'a> Compiler<'a, M>: Backend<M>,
{
    if f.frame_never_fits() {
        return compile_with(m, id, &f.overflowing(), target, before_avx);
    }
    let expanded = M::expand(f, before_avx);
    let f = expanded.as_ref().unwrap_or(f);
    static EMPTY: LazyLock<(Module, Function)> = LazyLock::new(Default::default);
    let idle = M::idle().take().unwrap_or_else(|| Box::new(Compiler::new(&EMPTY.0, FuncId(0), &EMPTY.1)));
    let mut c = Compiler::rebind(idle, m, id, f);
    M::set_target(&mut c.own, &mut c.a, target, before_avx);
    c.before_avx = before_avx;
    c.tables = target.has_tables();
    let code = c.run();
    M::idle().set(Some(Compiler::rebind(c, &EMPTY.0, FuncId(0), &EMPTY.1)));
    code
}

pub(crate) struct Compiler<'a, M: Machine> {
    m: &'a Module,
    f: &'a Function,
    id: FuncId,
    a: M::Asm,
    own: M::State,
    info: Vec<Info>,
    pos: Vec<u32>,
    order: Vec<Block>,
    blocks: Vec<BlockCx>,
    blocks_by_pos: Vec<BlockCx>,
    loops: Vec<LoopCx>,
    states: Vec<Regs<M::Homes>>,
    work: Vec<u32>,
    keys: Vec<(i64, u32)>,
    case_labels: Vec<Label>,
    moves: Vec<Move>,
    slot_at: Vec<i32>,
    free_slots: [Vec<i32>; 3],
    limbo: Vec<(usize, i32)>,
    traps: Vec<(Label, TrapCode, Span)>,
    returns: Vec<u32>,
    tails: Vec<(u32, Jump)>,
    callees: Vec<FuncId>,

    r: Regs<M::Homes>,
    locked: u64,
    used: u64,
    gprs: u64,
    vectors: u64,
    wide_behind: BitSet,
    loop_regs: u64,
    clock: u32,
    cur: u32,
    first_label: u32,
    epilogue: Label,
    flags_live: bool,
    pending: Option<(Value, M::Cnd)>,
    span: Span,
    frame: i32,
    frame_bytes: i32,
    out_area: u32,
    incoming_bytes: u32,
    extra_stack: u32,
    realign: i32,
    has_calls: bool,
    makes_calls: bool,
    indirect: bool,
    asks_system: bool,
    looks_outside: bool,
    machine_stack: u32,
    keeps_flags: bool,
    packs_args: bool,
    tables: bool,
    before_avx: bool,
    shares_epilogue: bool,
    returns_at_end: bool,
    origins: Option<Box<Origins>>,
}

impl<'a, M: Machine> Compiler<'a, M>
where
    Self: Backend<M>,
{
    fn new(m: &'a Module, id: FuncId, f: &'a Function) -> Compiler<'a, M> {
        Compiler {
            m,
            f,
            id,
            a: M::Asm::default(),
            own: M::State::default(),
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
            returns: vec![],
            tails: vec![],
            callees: vec![],
            r: Regs::EMPTY,
            locked: 0,
            used: 0,
            gprs: M::GPRS,
            vectors: M::VECS,
            wide_behind: BitSet::new(0),
            loop_regs: 0,
            clock: 0,
            cur: 0,
            first_label: 0,
            epilogue: Label(0),
            flags_live: false,
            pending: None,
            span: Span::NONE,
            frame: 0,
            frame_bytes: 0,
            out_area: 0,
            incoming_bytes: 0,
            extra_stack: 0,
            realign: 0,
            has_calls: false,
            makes_calls: false,
            indirect: false,
            asks_system: false,
            looks_outside: false,
            machine_stack: 0,
            keeps_flags: false,
            packs_args: false,
            tables: true,
            before_avx: false,
            shares_epilogue: false,
            returns_at_end: false,
            origins: None,
        }
    }
    fn rebind<'b>(c: Box<Compiler<'_, M>>, m: &'b Module, id: FuncId, f: &'b Function) -> Box<Compiler<'b, M>> {
        let mut c: Box<Compiler<'b, M>> = unsafe { std::mem::transmute(c) };
        (c.m, c.f, c.id) = (m, f, id);
        c
    }
    fn reset(&mut self) {
        self.a.clear();
        self.free_slots.iter_mut().for_each(|s| s.clear());
        self.limbo.clear();
        self.traps.clear();
        self.returns.clear();
        self.tails.clear();
        self.callees.clear();
        self.moves.clear();
        self.r = Regs::EMPTY;
        self.locked = 0;
        self.used = 0;
        self.gprs = M::GPRS;
        self.vectors = M::vectors(self.before_avx);
        self.wide_behind = if self.f.sig.conv.is_own() { BitSet::new(0) } else { self.f.may_leave_wide(self.m, &[]) };
        self.loop_regs = 0;
        self.clock = 0;
        self.cur = 0;
        self.flags_live = false;
        self.pending = None;
        self.extra_stack = 0;
        self.reset_state();
        self.makes_calls = false;
        self.indirect = false;
        self.asks_system = false;
        self.looks_outside = false;
        self.machine_stack = 0;
        self.keeps_flags = self.f.sig.errs.is_some();
        self.shares_epilogue = false;
        self.returns_at_end = false;
    }

    fn run(&mut self) -> Code {
        self.reset();
        self.order_blocks();
        self.measure_values();
        self.lay_out_frame();
        let n = self.order.len();
        if self.states.len() < n {
            self.states.resize(n, Regs::EMPTY);
        }
        self.first_label = self.a.labels(n).0;
        self.epilogue = self.a.label();
        self.start();
        self.entry();
        for i in 0..n {
            let b = self.order[i];
            self.a.bind(Label(self.first_label + i as u32));
            self.enter_block(i as u32);
            self.block(b);
            self.leave_block();
        }
        let frame = self.finish_frame();
        self.finish_code();
        for k in 0..self.traps.len() {
            let (l, code, span) = self.traps[k];
            self.a.bind(l);
            self.note_trap(k);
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
        let mut code = self.a.finish_from(frame.skip);
        self.settle_origins(frame.skip);
        code.frame_size = frame.size + self.machine_stack;
        code.unwind = frame.unwind;
        code.callees = self.callees.as_slice().into();
        code.has_indirect_calls = self.indirect;
        code.asks_system = self.asks_system;
        code.looks_outside = self.looks_outside;
        code.clobbers = M::clobbers(self.f.sig.conv);
        code.knows_slots = true;
        code.slots = self.slot_at.iter().zip(self.f.slots.iter()).map(|(at, s)| Some((at - frame.below, s.size))).collect();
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
            self.note_origin(Origin::Inst(id));
            self.locked = 0;
            self.reuse_slots();
            self.inst(n, id, bd, k);
        }
        if bd.term_span != Span::NONE {
            self.a.line(bd.term_span);
        }
        self.span = bd.term_span;
        self.note_origin(Origin::Term(b));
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
            MaskLoad(..) | MaskStore(..) => unreachable!("masked accesses are split into lanes"),
            Nop | Assume(_) | Valid(..) | Iconst(..) | Fconst(..) | Vconst(..) | GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) => {}
            ThreadPtr => self.thread_ptr(v),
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
                let before = self.held_pair(a, b);
                let (r, c) = self.checked(v, op, a, b);
                self.note_cause(|| Cause::Overflow(op, before, Held::Reg(r.n())), v);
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
            Carry(subtracts, a, b, c) => {
                let (r, k) = self.carry(v, subtracts, a, b, c);
                self.define(v, r);
                if self.inf(Value(v.0 + 1)).uses != 0 {
                    self.lock(r);
                    self.set_condition(Value(v.0 + 1), k);
                }
            }
            MulWide(signed, a, b) => self.mul_wide(v, signed, a, b),
            Check(c, code) => {
                self.note_condition(c);
                let c = self.condition(c);
                self.trap_if(c.negate(), code);
            }
            Addr { base, index, scale, disp } => {
                if self.defers_address(v, index, scale) {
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
                self.load(v, ty, p, off);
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
            Digest(op, a, b) => self.digest(v, op, a, b),
            Sha(o, a, b, c) => self.sha(v, o, a, b, c),
            AtomicLoad(ty, p, o) => self.atomic_load(v, ty, p, o),
            AtomicStore(x, p, o) => self.atomic_store(x, p, o),
            AtomicRmw(op, p, x, o) => self.atomic_rmw(v, op, p, x, o),
            CmpXchg(p, e, x, o) => {
                let flag = Value(v.0 + 1);
                let fused = self.inf(flag).uses == 1 && self.consumed_next(flag, bd, k);
                self.cmpxchg(v, p, e, x, o, fused);
            }
            Fence(o) => self.fence(o),
            Syscall(l) => {
                self.looks_outside = true;
                self.syscall(l, v);
            }
            Privileged(op, n, a, b) => {
                self.looks_outside = true;
                self.privileged(op, n, [a, b], v);
            }
            Prefetch(p) => self.prefetch(p),
            Pause => self.pause(),
            CycleCount => {
                self.looks_outside = true;
                self.cycle_count(v);
            }
            BlackBox(a) => {
                let r = self.take(a, v);
                self.define(v, r);
            }
            SwitchStack { save, to, arg, block } => self.change_stack([save, to, arg, block], v),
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
    pub fn iconst_of(&self, v: Value) -> Option<i64> {
        let i = self.inf(v);
        if i.kind == Kind::Iconst { Some(i.aux) } else { None }
    }
    pub fn condition(&mut self, c: Value) -> M::Cnd {
        if let Some((v, k)) = self.pending
            && v == c
        {
            self.pending = None;
            self.release(c);
            return k;
        }
        let i = *self.inf(c);
        let k = match i.kind {
            Kind::Cmp => {
                self.inf_mut(c).kind = Kind::Normal;
                match self.f.insts[InstId(i.aux as u32)].op {
                    Inst::Cmp(cc, a, b) => self.compare(cc, a, b),
                    Inst::Fcmp(cc, a, b) => self.fcompare(cc, a, b),
                    _ => unreachable!(),
                }
            }
            Kind::Iconst => M::Cnd::known(i.aux & 1 != 0),
            _ => self.truth(c),
        };
        self.release(c);
        k
    }

    fn trap_if(&mut self, c: M::Cnd, code: TrapCode) {
        if c.constant() == Some(false) {
            return;
        }
        let l = self.a.label();
        self.traps.push((l, code, self.span));
        self.keep_cause();
        self.jump_if(c, l);
    }
}

#[cfg(test)]
mod tests {
    use crate::machine::Machine;

    #[test]
    fn all_that_a_function_gives_back_is_among_the_preserved_registers() {
        fn left<M: Machine>(listed: u64) -> u64 {
            assert!(M::CALLEE != 0);
            (M::CALLEE | (M::GPRS | M::VECS) & !M::CLOBBERS) & !listed
        }
        assert_eq!([left::<crate::x64::X64>(dream_x64::abi::PRESERVED.bits()), left::<crate::a64::A64>(dream_a64::abi::PRESERVED.0), left::<crate::rv64::Rv64>(dream_rv64::abi::PRESERVED.0)], [0; 3]);
    }
}
