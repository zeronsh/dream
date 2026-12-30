use super::address::{load_form, store_form};
use super::lanes::{STEPPING, shape, vector_scratch, whole_bytes};
use super::memory::{SWAPS, SWAPS_PART, exclusive};
use super::{ALWAYS, F31, FAR, FREE, MInst, Op, Rv64};
use crate::emit::{Assembler, Emit};
use crate::frame::Frame;
use crate::layout::{Layout, Node};
use crate::mir::{Class, Con, ConstLoad, MSym, Machine, Remat};
use crate::resolve::{Loc, Step};
use dream_base::Span;
use dream_cpu::Feature;
use dream_ir::{GlobalId, Order, Sym, TrapCode, Type};
use dream_obj::{Code, Label, RelocTarget, Tail, extra_stack};
use dream_rv64::abi::{self, Reg, SAVED_FLOATS, SAVED_INTS, SWITCH_IMAGE};
use dream_rv64::imm::{fits12, steps};
use dream_rv64::op::*;
use dream_rv64::{Asm, Encode};

const FUNCTION_ALIGN: u8 = 4;
const FURTHEST_SAVE: u32 = 2032;
const LONGEST_CONSTANT: usize = 3;
const LONGEST_SPLAT: usize = 2;

type Emitter<'a> = crate::emit::Emitter<'a, Rv64>;

pub fn kept_bytes(frame: &Frame) -> u32 {
    (8 * (frame.calls as u32 + frame.saved.len() as u32)).next_multiple_of(16)
}

impl Assembler for Asm {
    fn clear(&mut self) {
        self.clear();
    }
    fn labels(&mut self, n: usize) -> Label {
        self.labels(n)
    }
    fn label(&mut self) -> Label {
        self.label()
    }
    fn bind(&mut self, l: Label) {
        self.bind(l);
    }
    fn jump(&mut self, l: Label) {
        self.j(l);
    }
    fn line(&mut self, span: Span) {
        self.line(span);
    }
    fn trap(&mut self, code: TrapCode, span: Span) {
        self.trap(code, span);
    }
    fn align(&mut self, _: u8) {}
    fn align_loop(&mut self, _: u8, _: Label) {}
    fn piece(&self, from: u32) -> dream_obj::Code {
        dream_obj::Code {
            bytes: self.buf[from as usize / 4..].iter().flat_map(|w| w.to_le_bytes()).collect(),
            relocs: self.relocs.iter().rev().take_while(|r| r.offset >= from).map(|r| dream_obj::Reloc { offset: r.offset - from, ..*r }).collect(),
            ..Default::default()
        }
    }
    fn here(&self) -> u32 {
        self.pos()
    }
    fn join_tails(&mut self, _: &mut Vec<Tail>) {}
    fn wall(&mut self) {
        self.wall();
    }
    fn share_end(&mut self, own: Label, alone: bool, next: Label) -> bool {
        self.share_end(own, alone, next)
    }
    fn mark_prologue(&mut self) {
        self.prologue = self.pos();
    }
    fn mark_frame(&mut self, _: bool) {
        self.changes.push(self.pos());
    }
}

fn temp(c: Class, way: u8) -> Reg {
    match c {
        Class::Gpr => FAR,
        Class::Vec => F31,
        Class::Mask => vector_scratch(way),
    }
}
fn reg(l: Loc) -> Option<Reg> {
    match l {
        Loc::Reg(r) => Some(Reg(r.0)),
        _ => None,
    }
}

impl Emit<Rv64> for Emitter<'_> {
    fn begin(&mut self) {
        self.asm.more = self.cpu.features.has(Feature::Zcb);
    }
    fn take_stack(&mut self) {
        self.asm.take_stack(Reg::A1);
    }
    fn prologue(&mut self) {
        self.build_frame();
        if self.f.also_saved.has(abi::THREAD.into()) {
            self.asm.find_thread();
        }
    }
    fn stack_offset(&self, l: Loc) -> i64 {
        self.stack_place(l)
    }
    fn lanes_are(&self) -> Option<(u8, u16)> {
        self.notes.now.map(|n| (n.1 as u8, n.0 as u16))
    }
    fn steps(&mut self, steps: &[Step], _: bool) {
        for s in steps {
            if s.swap {
                let (Some(a), Some(b)) = (reg(s.dst), reg(s.src)) else { unreachable!() };
                let t = temp(s.class, self.f.way);
                self.mov(t, a, s.bytes);
                self.mov(a, b, s.bytes);
                self.mov(b, t, s.bytes);
                continue;
            }
            match (s.dst, s.src) {
                (Loc::Reg(d), from) => self.bring(Reg(d.0), from, s.bytes),
                (m, Loc::Reg(a)) => self.spill(m, Reg(a.0), s.bytes),
                (m, Loc::Remat(k)) => self.materialize_in_memory(m, k, s.class, s.bytes),
                (d, a) => {
                    let (t, bytes) = if s.class == Class::Mask { (vector_scratch(self.f.way), s.bytes) } else { (F31, 8) };
                    self.fill(t, a, bytes);
                    self.spill(d, t, bytes);
                }
            }
        }
    }
    fn inst(&mut self, i: &MInst) {
        if super::lanes::forgets(i) {
            self.forget_lanes();
        }
        match i.op {
            Op::Args => {}
            Op::Jmp | Op::Jcc | Op::Table => unreachable!(),
            Op::Carry => unreachable!("there are no flags"),
            Op::Copy | Op::BlackBox => {
                let of = if matches!(self.loc[1], Loc::Remat(_)) { 0 } else { 1 };
                let bytes = self.f.vregs[self.f.opnds(i)[of].v].bytes;
                self.bring(self.r(0), self.loc[1], bytes);
            }
            Op::Plain => {
                let w = crate::words::registers(i.vop.0, i.disp, (0..i.n()).map(|k| self.or_zero(k).enc()));
                self.asm.word(w);
            }
            Op::Vector => {
                self.lanes(i.sub, i.imm);
                if self.f.opnds(i)[0].con == Con::Tied {
                    self.tie_vectors(i);
                }
                let w = crate::words::registers(i.vop.0, i.disp, (0..i.n()).map(|k| self.or_zero(k).enc()));
                self.asm.word(w);
            }
            Op::VLoad | Op::VStore => self.access_vector(i),
            Op::Load | Op::Store => self.access(i),
            Op::Choose => self.choose(i),
            Op::Round => self.round(i),
            Op::Exclusive => self.exclusive(i),
            Op::TrapIf => {
                let t = self.trap_label(i.imm as u32);
                self.jump_when(i, true, t);
            }
            Op::Call => {
                let id = self.f.calls[i.imm as usize].target.unwrap();
                self.callees.push(id);
                self.asm.call_sym(Sym::Func(id));
            }
            Op::CallInd => {
                self.leave_program(i.imm);
                let skipped = self.load_tail(i);
                let to = self.loc[i.n() - 1 - skipped];
                let r = reg(to).unwrap_or(FAR);
                self.bring(r, to, 8);
                self.asm.call_reg(r);
            }
            Op::TailCall | Op::TailCallInd => {
                let through = (i.op == Op::TailCallInd).then(|| {
                    let skipped = self.load_tail(i);
                    let to = self.loc[i.n() - 1 - skipped];
                    let r = reg(to).filter(|r| !self.framed || self.kept().all(|k| k != *r)).unwrap_or(FREE);
                    self.bring(r, to, 8);
                    r
                });
                for at in (0..i.disp).step_by(8) {
                    self.reach_load(FLD, F31, Reg::SP, at as i64);
                    self.reach_store(FSD, F31, Reg::SP, self.incoming(at as u32) as i64);
                }
                self.epilogue();
                match self.f.calls[i.imm as usize].target {
                    Some(id) => {
                        self.callees.push(id);
                        self.asm.jump_sym(Sym::Func(id));
                    }
                    None => {
                        self.leave_program(i.imm);
                        self.asm.jr(through.unwrap());
                    }
                }
            }
            Op::Machine | Op::MachineOnStack => {
                if self.f.opnds(i).first().is_some_and(|o| o.con == Con::Tied) {
                    self.tie(i, |r| if r.0 >= 32 { F31 } else { FAR }.into(), |e, d, s| e.mov(Reg(d.0), Reg(s.0), 8));
                }
                let code = self.machine(i);
                self.asm.put(&code);
            }
            Op::Syscall => self.asm.plain(ECALL),
            Op::SwitchStack => {
                self.extra_stack = SWITCH_IMAGE as u32;
                self.asm.switch_stack(Reg::A1, Reg::A2, (i.sub == 1).then_some(Reg::A3));
            }
            Op::Ret => {
                self.epilogue();
                if self.f.own_stack {
                    self.asm.give_stack_back();
                }
                self.asm.ret();
            }
            Op::Trap => {
                let (code, span) = self.f.traps[i.imm as usize];
                self.asm.trap(code, span);
            }
            Op::Unreachable => self.asm.trap(TrapCode::Unreachable, Span::NONE),
        }
    }
    fn branch(&mut self, last: &MInst, t: u32, e: u32, next: Option<u32>) {
        if next == Some(t) {
            let to = self.label(e);
            return self.jump_when(last, false, to);
        }
        let to = self.label(t);
        self.jump_when(last, true, to);
        self.jump(e, next);
    }
    fn table(&mut self, x: crate::mir::Reg, targets: Vec<Label>) -> u32 {
        let table = self.asm.table(targets.into_iter());
        self.table_again(x, table);
        table
    }
    fn table_again(&mut self, x: crate::mir::Reg, table: u32) -> bool {
        self.asm.jump_through(table, Reg(x.0), self.cpu.features.has(Feature::Zba));
        true
    }
    fn jump_from(&mut self, _: crate::mir::Reg, _: crate::mir::Reg) {
        unreachable!("tables have no addresses of their own")
    }
    fn lay_table(&mut self, _: Label, _: Vec<Label>) {
        unreachable!("tables have no addresses of their own")
    }
    fn plan(&mut self, lay: &Layout) {
        self.plan_lanes(lay);
    }
    fn enter(&mut self, n: u32) {
        self.enter_lanes(n);
    }
    fn leave(&mut self, n: u32, node: &Node, lay: &Layout) {
        self.leave_lanes(n, node, lay);
    }
    fn finish(&mut self) -> Code {
        let mut c = self.asm.finish();
        let mut changes = std::mem::take(&mut self.asm.changes);
        if changes.len() % 2 != 0 {
            changes.push(c.bytes.len() as u32);
        }
        c.unframed = changes.as_chunks::<2>().0.iter().map(|r| (r[0], r[1])).filter(|r| r.0 != r.1).collect();
        c.align_log2 = c.align_log2.max(FUNCTION_ALIGN);
        let places = std::iter::once(Reg::RA).chain(SAVED_INTS).chain(SAVED_FLOATS);
        let kept: Vec<Reg> = self.kept().collect();
        let mask = places.enumerate().filter(|(_, r)| kept.contains(r)).fold(0, |m, (k, _)| m | 1 << k);
        let (extra, code) = extra_stack(self.extra_stack);
        self.extra_stack = extra;
        c.unwind = mask | code;
        c
    }
}

impl Emitter<'_> {
    fn kept(&self) -> impl Iterator<Item = Reg> + use<> {
        let mut saved: Vec<Reg> = self.frame.saved.iter().map(|r| Reg(r.0)).collect();
        saved.sort();
        self.frame.calls.then_some(Reg::RA).into_iter().chain(saved)
    }
    fn first_step(&self) -> (u32, u32) {
        let below = Rv64::frame_bytes(&self.frame);
        if below <= FURTHEST_SAVE { (below, 0) } else { (kept_bytes(&self.frame), self.frame.size) }
    }
    fn build_frame(&mut self) {
        let (first, rest) = self.first_step();
        self.asm.add_far(Reg::SP, Reg::SP, -(first as i64), FAR);
        for (k, r) in self.kept().enumerate() {
            let at = first as i32 - 8 * (k as i32 + 1);
            self.asm.store(store_form(r.is_float(), 8), r, Reg::SP, at);
        }
        if rest > 0 {
            self.asm.grow_stack(rest);
        }
    }
    fn epilogue(&mut self) {
        if !self.framed {
            return;
        }
        let (first, rest) = self.first_step();
        self.asm.add_far(Reg::SP, Reg::SP, rest as i64, FAR);
        for (k, r) in self.kept().enumerate() {
            let at = first as i32 - 8 * (k as i32 + 1);
            self.asm.load(load_form(r.is_float(), 8), r, Reg::SP, at);
        }
        self.asm.add_far(Reg::SP, Reg::SP, first as i64, FAR);
    }

    fn r(&self, k: usize) -> Reg {
        reg(self.loc[k]).unwrap_or_else(|| panic!("operand {k} is in {:?}, not in a register", self.loc[k]))
    }
    fn or_zero(&self, k: usize) -> Reg {
        match self.loc[k] {
            Loc::Remat(z) if self.f.remats[z as usize] == Remat::Int(0) => Reg::ZERO,
            _ => self.r(k),
        }
    }
    fn tie_vectors(&mut self, i: &MInst) {
        let scratch = vector_scratch(self.f.way);
        let bytes = 16 * self.f.way;
        self.tie(i, |_| scratch.into(), |e, d, s| e.mov(Reg(d.0), Reg(s.0), bytes));
    }
    fn mov(&mut self, d: Reg, s: Reg, bytes: u8) {
        if d == s {
            return;
        }
        if d.is_vector() {
            self.any_lanes();
            let form = match (bytes / 16).min(self.f.way) {
                0 | 1 => VMV1R_V,
                2 | 3 => VMV2R_V,
                _ => VMV4R_V,
            };
            return self.asm.word(form.0 | d.enc() << 7 | s.enc() << 20);
        }
        match (d.is_float(), s.is_float()) {
            (true, true) => self.asm.fmov(d, s),
            (false, false) => self.asm.mov(d, s),
            (true, false) => self.asm.rr(FMV_D_X, d, s),
            (false, true) => self.asm.rr(FMV_X_D, d, s),
        }
    }
    fn bring(&mut self, d: Reg, from: Loc, bytes: u8) {
        match from {
            Loc::Reg(s) => self.mov(d, Reg(s.0), bytes),
            Loc::Remat(k) => self.materialize(d, k, bytes),
            m => self.fill(d, m, bytes),
        }
    }
    fn jump_when(&mut self, i: &MInst, yes: bool, to: Label) {
        if i.sub == ALWAYS {
            if yes {
                self.asm.j(to);
            }
            return;
        }
        let o = Branch(i.vop.0);
        let (s, t) = (self.or_zero(0), self.or_zero(1));
        self.asm.branch(if yes { o } else { o.negate() }, s, t, to);
    }

    fn choose(&mut self, i: &MInst) {
        let o = Branch(i.vop.0);
        let d = self.r(0);
        let bytes = self.f.vregs[self.f.opnds(i)[0].v].bytes;
        let [s, t, x, y] = [1, 2, 3, 4].map(|k| self.or_zero(k));
        let done = self.asm.label();
        if d == y && d != x {
            self.asm.branch(o.negate(), s, t, done);
            self.mov(d, x, bytes);
        } else if d == x || d != s && d != t {
            self.mov(d, x, bytes);
            self.asm.branch(o, s, t, done);
            self.mov(d, y, bytes);
        } else {
            let first = self.asm.label();
            self.asm.branch(o, s, t, first);
            self.mov(d, y, bytes);
            self.asm.j(done);
            self.asm.bind(first);
            self.mov(d, x, bytes);
        }
        self.asm.bind(done);
    }
    fn round(&mut self, i: &MInst) {
        let double = i.size == 8;
        let (d, x) = (self.r(0), self.r(1));
        let (bits, exponent) = if double { (52, 11) } else { (23, 8) };
        let whole = self.asm.label();
        let of = |o: Rrr| Rrr(o.0 | (double as u32) << 25);
        self.asm.rr(if double { FMV_X_D } else { FMV_X_W }, FREE, x);
        self.asm.shift(SLLI, FREE, FREE, 64 - bits - exponent);
        self.asm.shift(SRLI, FREE, FREE, 64 - exponent);
        self.asm.rri(ADDI, FAR, Reg::ZERO, (1 << (exponent - 1)) - 1 + bits as i32);
        self.mov(d, x, 8);
        self.asm.branch(BGEU, FREE, FAR, whole);
        self.asm.rr(if double { FCVT_L_D } else { FCVT_W_S }.rounding(i.sub as u32), FREE, d);
        self.asm.rr(if double { FCVT_D_L } else { FCVT_S_W }, F31, FREE);
        self.asm.rrr(of(FSGNJ_S), d, F31, d);
        self.asm.bind(whole);
    }
    fn exclusive(&mut self, i: &MInst) {
        let order = [Order::Relaxed, Order::Acquire, Order::Release, Order::AcqRel, Order::SeqCst][i.imm as usize];
        let (take, put) = exclusive(i.size as u32, order);
        let d = self.r(0);
        let at = self.r(i.n() - 1);
        let (first, second) = (self.or_zero(1), self.or_zero(2));
        let (again, done) = (self.asm.label(), self.asm.label());
        self.asm.bind(again);
        self.asm.amo(take, d, Reg::ZERO, at);
        match i.sub {
            SWAPS => {
                self.asm.branch(BNE, d, first, done);
                self.asm.amo(put, FREE, second, at);
            }
            SWAPS_PART => {
                self.asm.rrr(AND, FREE, d, self.or_zero(3));
                self.asm.branch(BNE, FREE, first, done);
                self.asm.rrr(XOR, FREE, FREE, d);
                self.asm.rrr(OR, FREE, FREE, second);
                self.asm.amo(put, FREE, FREE, at);
            }
            _ => {
                match i.vop.0 {
                    0 => self.asm.mov(FREE, first),
                    o => self.asm.rrr(Rrr(o), FREE, d, first),
                }
                self.asm.rrr(XOR, FREE, FREE, d);
                self.asm.rrr(AND, FREE, FREE, second);
                self.asm.rrr(XOR, FREE, FREE, d);
                self.asm.amo(put, FREE, FREE, at);
            }
        }
        self.asm.branch(BNE, FREE, Reg::ZERO, again);
        self.asm.bind(done);
    }

    fn access(&mut self, i: &MInst) {
        let is_load = i.op == Op::Load;
        let t = self.or_zero(0);
        let Some((base, off)) = self.place_of(i) else {
            let to = RelocTarget::Sym(Sym::Global(GlobalId(i.mtarget)));
            return if is_load { self.asm.load_from(Load(i.vop.0), t, to, i.disp as i64, FAR) } else { self.asm.store_to(Store(i.vop.0), t, to, i.disp as i64, FAR) };
        };
        if is_load { self.reach_load(Load(i.vop.0), t, base, off) } else { self.reach_store(Store(i.vop.0), t, base, off) }
    }
    fn place_of(&self, i: &MInst) -> Option<(Reg, i64)> {
        Some(match i.msym {
            MSym::Slot => (Reg::SP, self.frame.slots[i.mtarget as usize].unwrap() as i64 + i.disp as i64),
            MSym::Out => (Reg::SP, i.disp as i64),
            MSym::Global => return None,
            MSym::None => (self.r(i.mbase as usize), i.disp as i64),
        })
    }
    fn access_vector(&mut self, i: &MInst) {
        self.lanes(i.sub, i.imm);
        if self.f.opnds(i)[0].con == Con::Tied {
            self.tie_vectors(i);
        }
        let t = self.r(0);
        let base = match self.place_of(i) {
            Some((base, off)) => self.at(base, off),
            None => {
                self.asm.address(FAR, RelocTarget::Sym(Sym::Global(GlobalId(i.mtarget))), i.disp as i64);
                FAR
            }
        };
        let form = whole_bytes(i.sub, i.imm).map_or(i.vop.0, |n| i.vop.0 & !0x7000 | self.whole(n));
        let step = if form & STEPPING != 0 { self.r(1).enc() << 20 } else { 0 };
        self.asm.word(form | t.enc() << 7 | base.enc() << 15 | step);
    }
    fn at(&mut self, base: Reg, off: i64) -> Reg {
        if off == 0 {
            return base;
        }
        self.asm.add_far(FAR, base, off, FAR);
        FAR
    }
    fn whole_access(&mut self, form: V, t: Reg, base: Reg, off: i64, bytes: u8) {
        let width = self.whole(bytes as u32);
        let base = self.at(base, off);
        self.asm.word(form.0 | width | t.enc() << 7 | base.enc() << 15);
    }
    fn near(&mut self, base: Reg, off: i64) -> (Reg, i32) {
        if fits12(off) {
            return (base, off as i32);
        }
        let low = off << 52 >> 52;
        self.asm.add_far(FAR, base, off - low, FAR);
        (FAR, low as i32)
    }
    fn reach_load(&mut self, form: Load, d: Reg, base: Reg, off: i64) {
        let (b, off) = self.near(base, off);
        self.asm.load(form, d, b, off);
    }
    fn reach_store(&mut self, form: Store, s: Reg, base: Reg, off: i64) {
        let (b, off) = self.near(base, off);
        self.asm.store(form, s, b, off);
    }
    fn stack_place(&self, l: Loc) -> i64 {
        match l {
            Loc::Spill(k) => self.frame.spills[k as usize] as i64,
            Loc::In(o) => self.incoming(o) as i64,
            l => panic!("{l:?} is not in memory"),
        }
    }
    fn fill(&mut self, d: Reg, m: Loc, bytes: u8) {
        let at = self.stack_place(m);
        if d.is_vector() {
            return self.whole_access(VLE8_V, d, Reg::SP, at, bytes);
        }
        self.reach_load(load_form(d.is_float(), if d.is_float() { bytes as u32 } else { 8 }), d, Reg::SP, at);
    }
    fn spill(&mut self, m: Loc, s: Reg, bytes: u8) {
        let at = self.stack_place(m);
        if s.is_vector() {
            return self.whole_access(VSE8_V, s, Reg::SP, at, bytes);
        }
        self.reach_store(store_form(s.is_float(), if s.is_float() { bytes as u32 } else { 8 }), s, Reg::SP, at);
    }
    fn incoming(&self, off: u32) -> u32 {
        off + if self.framed { Rv64::frame_bytes(&self.frame) } else { 0 }
    }

    fn materialize(&mut self, d: Reg, k: u32, bytes: u8) {
        match self.f.remats[k as usize] {
            Remat::Int(c) if steps(c).count() > LONGEST_CONSTANT => {
                let at = self.asm.constant(&c.to_le_bytes());
                self.asm.load_from(LD, d, RelocTarget::Rodata(at), 0, d);
            }
            Remat::Int(c) => self.asm.mov_imm(d, c),
            Remat::Zero => self.asm.rr(if bytes == 4 { FMV_W_X } else { FMV_D_X }, d, Reg::ZERO),
            Remat::Rodata { off, load: ConstLoad::Lanes(n) } => {
                let f = self.f;
                self.vector_constant(d, &f.rodata.bytes[off as usize..][..n as usize]);
            }
            Remat::Rodata { off, load } => {
                let n = match load {
                    ConstLoad::Full => bytes as usize,
                    ConstLoad::Scalar32 => 4,
                    ConstLoad::Scalar64 => 8,
                    ConstLoad::Mask | ConstLoad::Lanes(_) => unreachable!(),
                };
                let f = self.f;
                let bytes = &f.rodata.bytes[off as usize..][..n];
                if n == 4 {
                    let bits = i32::from_le_bytes(bytes.try_into().unwrap());
                    if steps(bits as i64).count() == 1 {
                        self.asm.mov_imm(FAR, bits as i64);
                        return self.asm.rr(FMV_W_X, d, FAR);
                    }
                }
                self.asm.load_constant(d, bytes, FAR);
            }
            Remat::Global(g, o) => self.asm.address(d, RelocTarget::Sym(Sym::Global(g)), o as i64),
            Remat::Func(g) => self.asm.address(d, RelocTarget::Sym(Sym::Func(g)), 0),
            Remat::Slot(s, o) => {
                let at = self.frame.slots[s as usize].unwrap() as i64 + o as i64;
                self.asm.add_far(d, Reg::SP, at, d);
            }
            Remat::Table(_) => unreachable!("tables have no addresses of their own"),
            Remat::Ones | Remat::Lanes(_) => unreachable!("vectors of constants are read or made of one number"),
            Remat::Import(_) => unreachable!("only programs for Windows call through slots"),
        }
    }
    fn vector_constant(&mut self, d: Reg, bytes: &[u8]) {
        let all = bytes.len() as u32;
        let lanes = |k: u32| shape(Type::int_of_bytes(1 << k).vec(all >> k));
        let words = |n: usize| -> Option<i64> {
            let first = &bytes[..n];
            let mut all = [0; 8];
            all[..n].copy_from_slice(first);
            bytes.chunks_exact(n).all(|c| c == first).then(|| i64::from_le_bytes(all) << (64 - 8 * n) >> (64 - 8 * n))
        };
        let own = self.notes.now.filter(|_| self.has_whole(all)).map(|s| s.0 as u32 >> 3 & 7);
        let sizes = own.into_iter().chain((0..4).map(|k| if all > 16 { 3 - k } else { k }));
        let splats: Vec<(u32, i64)> = sizes.filter_map(|k| words(1 << k).map(|c| (k, c))).collect();
        if let Some(&(k, c)) = splats.iter().find(|s| (-16..16).contains(&s.1)) {
            self.lanes(lanes(k).kind, lanes(k).lanes);
            return self.asm.word(VMV_V_I.0 | d.enc() << 7 | (c as u32 & 31) << 15);
        }
        if let Some(&(k, c)) = splats.iter().find(|s| steps(s.1).count() <= LONGEST_SPLAT) {
            self.lanes(lanes(k).kind, lanes(k).lanes);
            self.asm.mov_imm(FAR, c);
            return self.asm.word(VMV_V_X.0 | d.enc() << 7 | FAR.enc() << 15);
        }
        let at = self.asm.constant(bytes);
        let width = self.whole(all);
        self.asm.address(FAR, RelocTarget::Rodata(at), 0);
        self.asm.word(VLE8_V.0 | width | d.enc() << 7 | FAR.enc() << 15);
    }
    fn materialize_in_memory(&mut self, m: Loc, k: u32, class: Class, bytes: u8) {
        let at = self.stack_place(m);
        if class == Class::Mask {
            let t = vector_scratch(self.f.way);
            self.materialize(t, k, bytes);
            return self.whole_access(VSE8_V, t, Reg::SP, at, bytes);
        }
        if matches!(self.f.remats[k as usize], Remat::Int(0) | Remat::Zero) {
            return self.reach_store(SD, Reg::ZERO, Reg::SP, at);
        }
        if class == Class::Vec {
            self.materialize(F31, k, bytes);
            return self.reach_store(FSD, F31, Reg::SP, at);
        }
        self.materialize(FAR, k, 8);
        if fits12(at) {
            return self.asm.store(SD, FAR, Reg::SP, at as i32);
        }
        self.mov(F31, FAR, 8);
        self.reach_store(FSD, F31, Reg::SP, at);
    }
}
