use super::address::{load_form, store_form};
use super::memory::{COMPARES, EXCHANGES, MANY_LINES, LINE};
use super::compare::{BY_MASK, CLEAR, NOT_ZERO, ZERO};
use super::{A64, ALWAYS, FAR, MInst, Op, V31};
use crate::emit::{Assembler, Emit};
use crate::flow::NO_LOOP;
use crate::frame::Frame;
use crate::mir::{Class, ConstLoad, MSym, Machine, NO_OPND, Remat, VReg};
use crate::resolve::{Loc, Step};
use dream_a64::abi::{self, Reg, SAVED_PAIRS, SWITCH_IMAGE, UNWIND_FRAME, UNWIND_FRAMELESS, UNWIND_PAIRS};
use dream_a64::op::*;
use dream_a64::{Asm, Encode, imm};
use dream_base::Span;
use dream_ir::{Conv, GlobalId, PrivilegedOp, Sym, TrapCode};
use dream_obj::{Code, Height, Label, RelocTarget, Tail};

const LARGEST_FRAMELESS: u32 = 0xfff * 16;
const FURTHEST_PAIR: u32 = 504;
const FUNCTION_ALIGN: u8 = 4;
const PACKED_ALIGN: u8 = 2;
const CPU_FEATURES_WORD: i32 = 16;
const HAS_LSE: u32 = 8;
const MOST_PARTS: usize = 3;
const ROW: u32 = 4;

#[derive(Default)]
pub struct Notes {
    anywhere: u64,
    within: Vec<u64>,
    walked: [u32; 32],
}
fn field(at: i32) -> u64 {
    1 << (at >> 3 & 63)
}

type Emitter<'a> = crate::emit::Emitter<'a, A64>;

pub fn pairs(frame: &Frame) -> impl DoubleEndedIterator<Item = usize> + Clone + use<'_> {
    let saves = |r: Reg| frame.saved.iter().any(|s| s.0 == r.0);
    (0..SAVED_PAIRS.len()).filter(move |k| saves(SAVED_PAIRS[*k].0) || saves(SAVED_PAIRS[*k].1))
}
pub fn keeps_record(frame: &Frame) -> bool {
    frame.calls || !frame.saved.is_empty() || frame.size > LARGEST_FRAMELESS
}

fn saved_at(frame: &Frame, saved: &[usize]) -> Vec<(Reg, Reg, i32)> {
    let top = A64::frame_bytes(frame) as i32 - 16;
    let record = (Reg::LR, Reg::FP, top);
    let others = saved.iter().enumerate().map(|(n, &k)| (SAVED_PAIRS[k].0, SAVED_PAIRS[k].1, top - 16 * (n as i32 + 1)));
    std::iter::once(record).chain(others).collect()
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
        self.b(l);
    }
    fn line(&mut self, span: Span) {
        self.line(span);
    }
    fn trap(&mut self, code: TrapCode, span: Span) {
        self.trap(code, span);
    }
    fn align(&mut self, log2: u8) {
        self.align(log2);
    }
    fn align_loop(&mut self, log2: u8, _: Label) {
        self.align(log2);
    }
    fn here(&self) -> u32 {
        self.pos()
    }
    fn join_tails(&mut self, _: &mut Vec<Tail>) {}
    fn wall(&mut self) {
        self.wall();
    }
    fn ends_here(&mut self) {
        self.ends_here();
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

fn reg(l: Loc) -> Option<Reg> {
    match l {
        Loc::Reg(r) => Some(Reg(r.0)),
        _ => None,
    }
}

impl Emit<A64> for Emitter<'_> {
    fn begin(&mut self) {
        self.asm.goes_straight = true;
        let f = self.f;
        let mut moved: Vec<(VReg, u32)> = vec![];
        self.notes.within = vec![0; self.fl.loops.len()];
        for (n, b) in f.blocks.iter_enumerated() {
            let all = &f.insts[b.insts.start as usize..b.insts.end as usize];
            let stored_at = |i: &MInst| (i.op == Op::Store && i.msym == MSym::None && i.mindex == NO_OPND && i.mbase != NO_OPND).then(|| f.opnds(i)[i.mbase as usize].v);
            moved.clear();
            for i in all {
                if i.op == Op::Plain && b.freq > 1.0 && i.ndefs == 1 && f.class(f.opnds(i)[0].v) == Class::Gpr && moved.len() < 32 {
                    let carried = |v: VReg| f.regs[b.params].contains(&v) && !moved.iter().any(|m| m.0 == v);
                    let from = f.opnds(i).get(1).map(|o| o.v).filter(|v| i.n() == 2 && carried(*v));
                    moved.extend(from.into_iter().chain([f.opnds(i)[0].v]).map(|v| (v, 0)));
                }
            }
            let stores = all.iter().filter_map(stored_at);
            stores.for_each(|v| if let Some(m) = moved.iter_mut().find(|m| m.0 == v) { m.1 += 1 });
            let is_one = |k: usize| k < all.len() && k > 0 && <A64 as Machine>::may_be_one(f, &all[k - 1], &all[k]);
            for (k, i) in all.iter().enumerate().filter(|(_, i)| i.op == Op::Store && i.msym == MSym::None && i.mindex == NO_OPND) {
                let passes = is_one(k) || is_one(k + 1) || stored_at(i).and_then(|v| moved.iter().find(|m| m.0 == v)).is_some_and(|m| i.size == 16 || m.1 >= ROW);
                if !passes {
                    self.notes.anywhere |= field(i.disp);
                    let mut around = self.fl.loop_of[n];
                    while around != NO_LOOP {
                        self.notes.within[around as usize] |= field(i.disp);
                        around = self.fl.loops[around as usize].parent;
                    }
                }
            }
        }
    }
    fn take_stack(&mut self) {
        self.asm.take_stack(Reg::X1);
    }
    fn prologue(&mut self) {
        self.build_frame();
        if self.f.also_saved.has(abi::THREAD.into()) {
            self.asm.find_thread(self.f.conv);
        }
    }
    fn steps(&mut self, steps: &[Step], _: bool) {
        let mut rest = steps;
        while let Some(s) = rest.first() {
            let swaps = rest.iter().take_while(|s| s.swap).count();
            rest[..swaps.max(1)].iter().for_each(|s| self.forget([s.dst, s.src]));
            if swaps > 0 {
                self.turn(&rest[..swaps]);
                rest = &rest[swaps..];
                continue;
            }
            rest = &rest[1..];
            match (s.dst, s.src) {
                (Loc::Reg(d), Loc::Remat(k)) => self.materialize(Reg(d.0), k, s.bytes),
                (Loc::Reg(d), Loc::Reg(a)) => self.mov(Reg(d.0), Reg(a.0)),
                (Loc::Reg(d), m) => self.fill(Reg(d.0), m, s.bytes),
                (m, Loc::Reg(a)) => self.spill(m, Reg(a.0), s.bytes),
                (m, Loc::Remat(k)) => self.materialize_in_memory(m, k, s.class, s.bytes),
                (d, a) => {
                    let near = s.bytes <= 8 && STR_X.reaches(self.stack_place(d) as i64);
                    let t = if near { FAR } else { self.vector() };
                    self.fill(t, a, s.bytes.max(8));
                    self.spill(d, t, s.bytes.max(8));
                }
            }
        }
    }
    fn inst(&mut self, i: &MInst) {
        if i.op == Op::Plain && self.steps_with_the_last_access(i) {
            return;
        }
        match i.n() {
            n if n > self.loc.len() => self.notes.walked = Default::default(),
            n => (0..n).for_each(|k| self.forget([self.loc[k]])),
        }
        match i.op {
            Op::Args => {}
            Op::Jmp | Op::Jcc | Op::Table => unreachable!(),
            Op::Copy | Op::BlackBox => {
                let d = self.r(0);
                match self.loc[1] {
                    Loc::Reg(s) => self.mov(d, Reg(s.0)),
                    Loc::Remat(k) => self.materialize(d, k, self.f.vregs[self.f.opnds(i)[0].v].bytes),
                    m => self.fill(d, m, self.f.vregs[self.f.opnds(i)[1].v].bytes),
                }
            }
            Op::Plain | Op::Carry => self.plain(i),
            Op::Load | Op::Store => self.access(i),
            Op::TrapIf => {
                let t = self.trap_label(i.imm as u32);
                self.jump_when(i, true, t);
            }
            Op::Call => {
                let id = self.f.calls[i.imm as usize].target.unwrap();
                self.callees.push(id);
                self.asm.bl_sym(Sym::Func(id));
            }
            Op::CallInd => {
                self.leave_program(i.imm);
                let skipped = self.load_tail(i);
                let to = self.loc[i.n() - 1 - skipped];
                match to {
                    Loc::Reg(r) => self.asm.blr(Reg(r.0)),
                    Loc::Remat(k) => {
                        self.materialize(Reg::X16, k, 8);
                        self.asm.blr(Reg::X16);
                    }
                    m => {
                        self.fill(Reg::X16, m, 8);
                        self.asm.blr(Reg::X16);
                    }
                }
            }
            Op::TailCall | Op::TailCallInd => {
                let through = (i.op == Op::TailCallInd).then(|| self.target_past_the_frame(i));
                for at in (0..i.disp).step_by(16) {
                    let t = self.vector();
                    self.sp_access(LDR_Q, t, at as u32);
                    self.sp_access(STR_Q, t, self.incoming(at as u32));
                }
                self.epilogue();
                match self.f.calls[i.imm as usize].target {
                    Some(id) => {
                        self.callees.push(id);
                        self.asm.b_sym(Sym::Func(id));
                    }
                    None => {
                        self.leave_program(i.imm);
                        self.asm.br(through.unwrap());
                    }
                }
                self.asm.height(Height::BODY);
            }
            Op::Machine | Op::MachineOnStack => {
                if self.f.opnds(i).first().is_some_and(|o| o.con == crate::mir::Con::Tied) {
                    self.tied(i);
                }
                let code = self.machine(i);
                let moves_stack = self.f.machined[i.imm as usize].template.stack > 0 && !keeps_record(&self.frame);
                self.asm.height(if moves_stack { Height::UNKNOWN } else { Height::BODY });
                for w in code.chunks(4) {
                    self.asm.word(u32::from_le_bytes(w.try_into().unwrap()));
                }
                self.asm.height(Height::BODY);
            }
            Op::Syscall => {
                if i.imm == 2 {
                    self.asm.mov(Width::X, Reg::X16, Reg::X8);
                }
                self.asm.svc(if i.imm == 2 { 0x80 } else { 0 });
                if i.imm != 0 {
                    self.asm.sel(CSNEG, Width::X, Reg::X0, Reg::X0, Reg::X0, Cond::Lo);
                }
            }
            Op::Privileged => self.asm.privileged(PrivilegedOp::ALL[i.sub as usize], i.imm as u32),
            Op::Exclusive => self.exclusive(i),
            Op::FillLines => self.fill_lines(i),
            Op::CopyLines => self.copy_lines(),
            Op::LookUp => {
                let (d, at, first) = (self.r(0), self.r(1), self.r(2));
                self.asm.tbl(true, false, d, first, i.nuses as u32 - 1, at);
            }
            Op::LoadThirds => {
                let (first, at) = (self.r(0), self.r(3));
                self.asm.multi(LD3, Arr::new(i.imm as u32, true), first, at, None);
            }
            Op::StoreThirds => {
                let (first, at) = (self.r(0), self.r(3));
                self.asm.multi(ST3, Arr::new(i.imm as u32, true), first, at, None);
            }
            Op::SwitchStack => self.switch_stack(i.sub == 1),
            Op::Ret => {
                self.epilogue();
                if self.f.own_stack {
                    self.asm.give_stack_back();
                }
                if matches!(i.sub, 1 | 2) {
                    self.asm.alu(if i.sub == 2 { SUBS } else { ADDS }, Width::X, Reg::ZR, Reg::ZR, Reg::ZR);
                }
                self.asm.ret();
                self.asm.height(Height::BODY);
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
        let start = self.asm.label();
        self.asm.room(targets.len() + 8);
        self.jump_by(x, start);
        self.asm.bind(start);
        self.asm.jump_table(targets.len(), targets.into_iter());
        start.0
    }
    fn table_again(&mut self, x: crate::mir::Reg, table: u32) -> bool {
        self.asm.room(8);
        let near = self.asm.reaches(Label(table));
        if near {
            self.jump_by(x, Label(table));
        }
        near
    }
    fn jump_from(&mut self, x: crate::mir::Reg, table: crate::mir::Reg) {
        self.asm.load(LDRSW, FAR, Mem::Index(Reg(table.0), Reg(x.0), Extend::Uxtw, true));
        self.asm.alu(ADD, Width::X, Reg::X16, Reg(table.0), FAR);
        self.asm.br(Reg::X16);
    }
    fn lay_table(&mut self, at: Label, targets: Vec<Label>) {
        self.asm.room(targets.len() + 4);
        self.asm.bind(at);
        self.asm.jump_table(targets.len(), targets.into_iter());
    }
    fn finish(&mut self) -> Code {
        let prologue = self.asm.prologue;
        let mut changes = std::mem::take(&mut self.asm.changes);
        let mut c = self.asm.finish();
        if changes.len() % 2 != 0 {
            changes.push(c.bytes.len() as u32);
        }
        c.prologue = prologue;
        c.unframed = changes.as_chunks::<2>().0.iter().map(|r| (r[0], r[1])).filter(|r| r.0 != r.1).collect();
        c.align_log2 = c.align_log2.max(if self.small { PACKED_ALIGN } else { FUNCTION_ALIGN });
        c.unwind = if keeps_record(&self.frame) { pairs(&self.frame).fold(UNWIND_FRAME, |u, k| u | UNWIND_PAIRS[k]) } else { UNWIND_FRAMELESS | (self.frame.size / 16) << 12 };
        c
    }
}

impl Emitter<'_> {
    fn build_frame(&mut self) {
        let below = A64::frame_bytes(&self.frame);
        self.asm.height(Height::from_caller(0));
        if !keeps_record(&self.frame) {
            if below > 0 {
                self.move_sp(SUB, below);
            }
            self.asm.height(Height::BODY);
            self.asm.probe_stack(below);
            return;
        }
        let saved: Vec<usize> = pairs(&self.frame).collect();
        if below - 16 <= FURTHEST_PAIR {
            let top = below as i32 - 16;
            let mut places = saved_at(&self.frame, &saved);
            match places.pop_if(|lowest| lowest.2 == 0 && below <= FURTHEST_PAIR) {
                Some((x, y, _)) => self.asm.pair(if x.is_vec() { STP_D } else { STP_X }, y, x, Mem::Pre(Reg::SP, -(below as i32))),
                None => self.asm.alu_imm12(SUB, Width::X, Reg::SP, Reg::SP, below),
            }
            self.asm.height(Height::from_caller(below));
            for (x, y, at) in places {
                self.asm.pair(if x.is_vec() { STP_D } else { STP_X }, y, x, Mem::Off(Reg::SP, at));
            }
            self.asm.alu_imm12(ADD, Width::X, Reg::FP, Reg::SP, top as u32);
            self.asm.height(Height::BODY);
            return;
        }
        self.asm.pair(STP_X, Reg::FP, Reg::LR, Mem::Pre(Reg::SP, -16));
        self.asm.height(Height::from_caller(16));
        self.asm.mov_sp(Reg::FP, Reg::SP);
        for (k, n) in saved.into_iter().zip(2..) {
            let (x, y) = SAVED_PAIRS[k];
            self.asm.pair(if x.is_vec() { STP_D } else { STP_X }, y, x, Mem::Pre(Reg::SP, -16));
            self.asm.height(Height::from_caller(16 * n));
        }
        self.asm.height(Height::BODY);
        if self.frame.size > 0 {
            self.move_sp(SUB, self.frame.size);
            self.asm.probe_stack(self.frame.size);
        }
    }
    fn jump_by(&mut self, x: crate::mir::Reg, table: Label) {
        self.asm.adr(Reg::X16, table);
        self.asm.load(LDRSW, FAR, Mem::Index(Reg::X16, Reg(x.0), Extend::Uxtw, true));
        self.asm.alu(ADD, Width::X, Reg::X16, Reg::X16, FAR);
        self.asm.br(Reg::X16);
    }
    fn r(&self, k: usize) -> Reg {
        reg(self.loc[k]).unwrap_or_else(|| panic!("operand {k} is in {:?}, not in a register", self.loc[k]))
    }
    fn mov(&mut self, d: Reg, s: Reg) {
        if d == s {
            return;
        }
        match (d.is_vec(), s.is_vec()) {
            (true, true) => self.asm.vmov(d, s),
            _ => self.asm.fmov(Width::X, d, s),
        }
    }
    fn jump_when(&mut self, i: &MInst, yes: bool, to: Label) {
        if i.sub == ALWAYS {
            if yes {
                self.asm.b(to);
            }
            return;
        }
        if i.nuses == 0 {
            let c = unsafe { std::mem::transmute::<u8, Cond>(i.sub) };
            return self.asm.b_if(if yes { c } else { c.negate() }, to);
        }
        let x = self.r(0);
        let w = super::width_of(i.size);
        match i.sub {
            ZERO | NOT_ZERO => {
                if (i.sub == ZERO) == yes {
                    self.asm.cbz(w, x, to)
                } else {
                    self.asm.cbnz(w, x, to)
                }
            }
            _ => {
                if (i.sub == CLEAR) == yes {
                    self.asm.tbz(x, i.disp as u32, to)
                } else {
                    self.asm.tbnz(x, i.disp as u32, to)
                }
            }
        }
    }
    fn encoded(&self, k: usize) -> u32 {
        match self.loc[k] {
            Loc::Reg(r) => r.0 as u32 & 31,
            Loc::Remat(z) if self.f.remats[z as usize] == Remat::Int(0) => 31,
            l => panic!("operand {k} is in {l:?}, not in a register"),
        }
    }
    fn tied(&mut self, i: &MInst) -> usize {
        self.tie(i, |r| if r.0 >= 32 { V31 } else { FAR }.into(), |e, d, s| e.mov(Reg(d.0), Reg(s.0)))
    }
    fn plain(&mut self, i: &MInst) {
        let n = i.n();
        let ops = self.f.opnds(i);
        if i.ndefs > 0 && ops[0].con == crate::mir::Con::Tied {
            let k = self.tied(i);
            if i.imm == BY_MASK {
                let [m, x, y] = [self.r(1), self.r(2), self.r(3)];
                let d = self.r(0);
                return match k {
                    0 => self.asm.v3(BSL, Arr::B16, d, x, y),
                    1 => self.asm.v3(BIF, Arr::B16, d, y, m),
                    _ => self.asm.v3(BIT, Arr::B16, d, x, m),
                };
            }
            self.loc.swap(1, 1 + k);
        }
        let then = i.imm as u32;
        let w = crate::words::registers(i.vop.0, i.disp, (0..n).map(|k| self.encoded(k)));
        self.asm.word(w);
        if then != 0 {
            let d = self.encoded(0);
            self.asm.word(then | d << 5 | d);
        }
    }

    fn access(&mut self, i: &MInst) {
        let form = Access(i.vop.0);
        let t = match (i.ndefs + i.nuses) as usize {
            n if n > (i.mbase != NO_OPND) as usize + (i.mindex != NO_OPND) as usize => {
                if self.encoded(0) == 31 && !matches!(self.loc[0], Loc::Reg(_)) { Reg::ZR } else { self.r(0) }
            }
            _ => Reg::X0,
        };
        match i.msym {
            MSym::Slot => return self.sp_access(form, t, (self.frame.slots[i.mtarget as usize].unwrap() as i32 + i.disp) as u32),
            MSym::Out => return self.sp_access(form, t, i.disp as u32),
            MSym::Global => {
                let to = RelocTarget::Sym(Sym::Global(GlobalId(i.mtarget)));
                self.asm.adrp(FAR, to, i.disp as i64);
                return self.asm.access_low(form, t, FAR, to, i.disp as i64);
            }
            MSym::None => {}
        }
        let b = self.r(i.mbase as usize);
        if i.mindex != NO_OPND {
            let extend = [Extend::Uxtb, Extend::Uxth, Extend::Uxtw, Extend::Uxtx, Extend::Sxtb, Extend::Sxth, Extend::Sxtw, Extend::Sxtx][i.mscale as usize >> 1];
            let x = self.r(i.mindex as usize);
            return self.asm.load(form, t, Mem::Index(b, x, extend, i.mscale & 1 != 0));
        }
        self.reach(form, t, b, i.disp as i64);
    }
    fn reach(&mut self, form: Access, t: Reg, b: Reg, off: i64) {
        if form.reaches(off) {
            return self.near_access(form, t, b, off as i32);
        }
        let low = off & 0xfff;
        if form.scaled(low) && off.unsigned_abs() < 1 << 24 {
            self.add_far(FAR, b, off - low);
            return self.asm.load(form, t, Mem::Off(FAR, low as i32));
        }
        self.add_far(FAR, b, off);
        self.asm.load(form, t, Mem::base(FAR));
    }
    fn near_access(&mut self, form: Access, t: Reg, b: Reg, off: i32) {
        if let Some(pair) = pair_of(form)
            && let Some((first, first_off)) = self.previous(form, b)
        {
            let step = 1 << form.log2();
            let is_load = is_load(form);
            let waits = !self.small && (b == Reg::SP || self.stored_apart(first_off) || self.stored_apart(off));
            let clash = is_load && (first == t || first == b || waits);
            let low = off.min(first_off);
            if !clash && (off - first_off).abs() == step && low % step == 0 && (-64..64).contains(&(low / step)) {
                self.asm.buf.pop();
                let (x, y) = if first_off < off { (first, t) } else { (t, first) };
                self.asm.pair(pair, x, y, Mem::Off(b, low));
                return self.remember(b, low, [x, y]);
            }
        }
        self.asm.load(form, t, Mem::Off(b, off));
        if form != PRFM {
            self.remember(b, off, [t, t]);
        }
    }
    fn forget<const N: usize>(&mut self, places: [Loc; N]) {
        places.into_iter().filter_map(reg).filter(|r| !r.is_vec()).for_each(|r| self.notes.walked[r.enc() as usize] = 0);
    }
    fn remember(&mut self, b: Reg, off: i32, moved: [Reg; 2]) {
        let walks = off == 0 && b != Reg::SP && !moved.contains(&b);
        self.notes.walked[b.enc() as usize] = if walks { self.asm.pos() } else { 0 };
    }
    fn steps_with_the_last_access(&mut self, i: &MInst) -> bool {
        if i.vop.0 >> 22 != 0x244 || i.n() != 2 || self.loc[0] != self.loc[1] {
            return false;
        }
        let Some(b) = reg(self.loc[0]) else { return false };
        let (end, by) = (self.notes.walked[b.enc() as usize], i.vop.0 >> 10 & 0xfff);
        if end <= self.asm.bound || b.is_vec() {
            return false;
        }
        let word = &mut self.asm.buf[end as usize / 4 - 1];
        let steps = if *word & 0x3b00_0000 == 0x3900_0000 {
            (by < 256).then_some((*word & !0x0100_0000) | by << 12 | 0x400)
        } else {
            let log2 = if *word >> 26 & 1 != 0 { 2 + (*word >> 30) } else { 2 + (*word >> 31) };
            (by >> log2 << log2 == by && by >> log2 < 64).then_some((*word & !0x0100_0000) | 0x0080_0000 | by >> log2 << 15)
        };
        let Some(steps) = steps else { return false };
        *word = steps;
        self.notes.walked[b.enc() as usize] = 0;
        true
    }
    fn stored_apart(&self, off: i32) -> bool {
        let stored = match self.fl.loop_of[self.at] {
            NO_LOOP => self.notes.anywhere,
            l => self.notes.within[l as usize],
        };
        stored & field(off) != 0
    }
    fn previous(&self, form: Access, b: Reg) -> Option<(Reg, i32)> {
        let at = self.asm.pos();
        if at == 0 || self.asm.bound == at || self.asm.relocs.last().is_some_and(|r| r.offset + 4 == at) {
            return None;
        }
        let w = *self.asm.buf.last()?;
        if w >> 5 & 31 != b.enc() {
            return None;
        }
        let t = Reg((w & 31) as u8 | if form.0 >> 26 & 1 != 0 { 32 } else { 0 });
        let base = w & !(0xfff << 10 | 0x3ff);
        if base == 0x3900_0000 | form.0 {
            return Some((t, ((w >> 10 & 0xfff) << form.log2()) as i32));
        }
        if w & !(0x1ff << 12 | 0x3ff) == 0x3800_0000 | form.0 {
            return Some((t, (w as i32) << 11 >> 23));
        }
        None
    }
    fn vector(&mut self) -> Reg {
        self.also_changed.add(V31.into());
        V31
    }
    fn sp_access(&mut self, form: Access, t: Reg, at: u32) {
        self.reach(form, t, Reg::SP, at as i64);
    }
    fn stack_place(&self, l: Loc) -> u32 {
        match l {
            Loc::Spill(k) => self.frame.spills[k as usize],
            Loc::In(o) => self.incoming(o),
            l => panic!("{l:?} is not in memory"),
        }
    }
    fn fill(&mut self, d: Reg, m: Loc, bytes: u8) {
        let form = load_form(d.is_vec(), if d.is_vec() { bytes as u32 } else { 8 });
        let at = self.stack_place(m);
        self.sp_access(form, d, at);
    }
    fn spill(&mut self, m: Loc, s: Reg, bytes: u8) {
        let form = store_form(s.is_vec(), if s.is_vec() { bytes as u32 } else { 8 });
        let at = self.stack_place(m);
        self.sp_access(form, s, at);
    }
    fn incoming(&self, off: u32) -> u32 {
        off + if self.framed { A64::frame_bytes(&self.frame) } else { 0 }
    }

    fn turn(&mut self, swaps: &[Step]) {
        let mut holds: [u8; 64] = std::array::from_fn(|k| k as u8);
        for s in swaps {
            let (Loc::Reg(a), Loc::Reg(b)) = (s.dst, s.src) else { unreachable!("only registers are exchanged") };
            holds.swap(a.0 as usize, b.0 as usize);
        }
        for first in 0..holds.len() {
            if holds[first] as usize == first {
                continue;
            }
            let free = if Reg(first as u8).is_vec() { self.vector() } else { FAR };
            self.mov(free, Reg(first as u8));
            let mut to = first;
            loop {
                let from = std::mem::replace(&mut holds[to], to as u8) as usize;
                if from == first {
                    break;
                }
                self.mov(Reg(to as u8), Reg(from as u8));
                to = from;
            }
            self.mov(Reg(to as u8), free);
        }
    }

    fn materialize(&mut self, d: Reg, k: u32, bytes: u8) {
        match self.f.remats[k as usize] {
            Remat::Int(c) if super::parts(c) > MOST_PARTS => self.asm.load_literal(d, &c.to_le_bytes()),
            Remat::Int(c) => self.asm.mov_imm(d, c as u64),
            Remat::Zero => self.asm.movi(true, d, imm::modified(0).unwrap()),
            Remat::Ones => self.asm.movi(true, d, imm::modified(!0).unwrap()),
            Remat::Rodata { off, load } => {
                let n = match load {
                    ConstLoad::Full => bytes as usize,
                    ConstLoad::Scalar32 => 4,
                    ConstLoad::Scalar64 => 8,
                    ConstLoad::Mask | ConstLoad::Lanes(_) => unreachable!("no mask registers"),
                };
                let f = self.f;
                self.constant(d, &f.rodata.bytes[off as usize..][..n]);
            }
            Remat::Global(g, o) => {
                let close = if o.unsigned_abs() < 1 << 20 { o } else { 0 };
                self.asm.address(d, Sym::Global(g), close as i64);
                if close != o {
                    self.add_far(d, d, o as i64);
                }
            }
            Remat::Func(g) => self.asm.address(d, Sym::Func(g), 0),
            Remat::Import(_) => unreachable!("only programs for Windows call through slots"),
            Remat::Lanes(_) => unreachable!("no mask registers"),
            Remat::Table(_) => {
                let table = self.table_label(k);
                self.asm.adr(d, table);
            }
            Remat::Slot(s, o) => {
                let at = self.frame.slots[s as usize].unwrap() as i64 + o as i64;
                self.add_far(d, Reg::SP, at);
            }
        }
    }
    fn constant(&mut self, d: Reg, bytes: &[u8]) {
        let field = match bytes.len() {
            4 => imm::float32(u32::from_le_bytes(bytes.try_into().unwrap())),
            8 => imm::float64(u64::from_le_bytes(bytes.try_into().unwrap())),
            _ => None,
        };
        if let Some(field) = field {
            return self.asm.fmov_imm(bytes.len() == 8, d, field);
        }
        let lane: [u8; 8] = std::array::from_fn(|k| bytes[k % bytes.len()]);
        if bytes.chunks(8).all(|c| c == &lane[..c.len()]) {
            let lane = u64::from_le_bytes(lane);
            if let Some(m) = imm::modified(lane) {
                return self.asm.movi(true, d, m);
            }
            if bytes.len() == 16 {
                let float = if lane >> 32 == lane & 0xffff_ffff { imm::float32(lane as u32).map(|f| (Arr::S4, f)) } else { None };
                if let Some((arr, field)) = float.or_else(|| imm::float64(lane).map(|f| (Arr::D2, f))) {
                    return self.asm.v_fmov_imm(arr, d, field);
                }
            }
        }
        self.asm.load_literal(d, bytes);
    }
    fn materialize_in_memory(&mut self, m: Loc, k: u32, class: Class, bytes: u8) {
        if matches!(self.f.remats[k as usize], Remat::Int(0)) {
            let at = self.stack_place(m);
            return self.sp_access(STR_X, Reg::ZR, at);
        }
        if class == Class::Vec {
            let t = self.vector();
            self.materialize(t, k, bytes);
            return self.spill(m, t, bytes.max(8));
        }
        self.materialize(FAR, k, 8);
        if STR_X.reaches(self.stack_place(m) as i64) {
            return self.spill(m, FAR, 8);
        }
        let t = self.vector();
        self.mov(t, FAR);
        self.spill(m, t, 8);
    }
    fn add_far(&mut self, d: Reg, base: Reg, off: i64) {
        let (op, n) = if off < 0 { (SUB, off.unsigned_abs()) } else { (ADD, off as u64) };
        if let Some(field) = imm::arithmetic(n) {
            if off != 0 || base != d {
                self.asm.alu_imm12(op, Width::X, d, base, field);
            }
        } else if n < 1 << 24 {
            self.asm.alu_imm12(op, Width::X, d, base, 1 << 12 | (n >> 12) as u32);
            self.asm.alu_imm12(op, Width::X, d, d, n as u32 & 0xfff);
        } else {
            let t = if d == base { FAR } else { d };
            self.asm.mov_imm(t, off as u64);
            self.asm.alu_extend(ADD, Width::X, d, base, t, Extend::Uxtx, 0);
        }
    }
    fn move_sp(&mut self, op: Alu, by: u32) {
        if by < 1 << 24 {
            if by >> 12 != 0 {
                self.asm.alu_imm12(op, Width::X, Reg::SP, Reg::SP, 1 << 12 | by >> 12);
            }
            if by & 0xfff != 0 {
                self.asm.alu_imm12(op, Width::X, Reg::SP, Reg::SP, by & 0xfff);
            }
        } else {
            self.asm.mov_imm(FAR, by as u64);
            self.asm.alu_extend(op, Width::X, Reg::SP, Reg::SP, FAR, Extend::Uxtx, 0);
        }
    }
    fn target_past_the_frame(&mut self, i: &MInst) -> Reg {
        let skipped = self.load_tail(i);
        match self.loc[i.n() - 1 - skipped] {
            Loc::Reg(r) if !self.framed || !pairs(&self.frame).any(|k| [SAVED_PAIRS[k].0, SAVED_PAIRS[k].1].contains(&Reg(r.0))) => return Reg(r.0),
            Loc::Reg(r) => self.mov(Reg::X16, Reg(r.0)),
            Loc::Remat(k) => self.materialize(Reg::X16, k, 8),
            m => self.fill(Reg::X16, m, 8),
        }
        Reg::X16
    }
    fn epilogue(&mut self) {
        if !self.framed {
            return;
        }
        let below = A64::frame_bytes(&self.frame);
        if !keeps_record(&self.frame) {
            self.move_sp(ADD, below);
            return self.asm.height(Height::from_caller(0));
        }
        let saved: Vec<usize> = pairs(&self.frame).collect();
        if below - 16 <= FURTHEST_PAIR {
            let mut places = saved_at(&self.frame, &saved);
            let lowest = places.pop_if(|lowest| lowest.2 == 0 && below <= FURTHEST_PAIR);
            for (x, y, at) in places.into_iter().rev() {
                self.asm.pair(if x.is_vec() { LDP_D } else { LDP_X }, y, x, Mem::Off(Reg::SP, at));
            }
            self.asm.height(Height::from_caller(below));
            match lowest {
                Some((x, y, _)) => self.asm.pair(if x.is_vec() { LDP_D } else { LDP_X }, y, x, Mem::Post(Reg::SP, below as i32)),
                None => self.asm.alu_imm12(ADD, Width::X, Reg::SP, Reg::SP, below),
            }
            return self.asm.height(Height::from_caller(0));
        }
        if self.frame.size > 0 {
            self.move_sp(ADD, self.frame.size);
        }
        for k in saved.into_iter().rev() {
            let (x, y) = SAVED_PAIRS[k];
            self.asm.pair(if x.is_vec() { LDP_D } else { LDP_X }, y, x, Mem::Post(Reg::SP, 16));
        }
        self.asm.pair(LDP_X, Reg::FP, Reg::LR, Mem::Post(Reg::SP, 16));
        self.asm.height(Height::from_caller(0));
    }
    fn exclusive(&mut self, i: &MInst) {
        let (size, w) = (i.size.ilog2(), super::width_of(i.size));
        let d = self.r(0);
        let b = self.r(i.n() - 1);
        let mut x = reg(self.loc[i.n() - 2]).unwrap_or(Reg::ZR);
        let (again, done) = (self.asm.label(), self.asm.label());
        let (acquire, release) = (i.imm & 1 != 0, i.imm & 2 != 0);
        if self.f.conv == Conv::Dream || self.f.also_saved.has(abi::THREAD.into()) {
            self.asm.load(LDR_X, Reg::X16, Mem::Off(abi::THREAD, 8 * CPU_FEATURES_WORD));
            self.asm.tbz(Reg::X16, HAS_LSE, again);
            if i.sub == COMPARES {
                self.asm.mov(w, d, self.r(1));
                self.asm.cas(size, acquire, release, d, x, b);
            } else {
                self.asm.rmw(EXCHANGES[i.sub as usize].0, size, acquire, release, x, d, b);
            }
            self.asm.b(done);
        }
        self.asm.bind(again);
        self.asm.sync(if acquire { LDAXR } else { LDXR }, size, d, b);
        if i.sub == COMPARES {
            let expected = self.r(1);
            self.asm.alu(SUBS, w, Reg::ZR, d, expected);
            self.asm.b_if(Cond::Ne, done);
        } else if let Some(alu) = EXCHANGES[i.sub as usize].1 {
            self.asm.alu(alu, w, Reg::X16, d, x);
            x = Reg::X16;
        }
        self.asm.store_exclusive(if release { STLXR } else { STXR }, size, FAR, x, b);
        self.asm.cbnz(Width::W, FAR, again);
        self.asm.bind(done);
    }
    fn fill_lines(&mut self, i: &MInst) {
        let (v, d, n) = (self.r(0), self.r(1), self.r(2));
        let (few, last) = (self.asm.label(), self.asm.label());
        self.lines(STP_Q, [v; 4], d);
        if i.imm != 0 {
            self.asm.alu_imm12(SUBS, Width::X, Reg::ZR, n, 1 << 12 | MANY_LINES >> 12);
            self.asm.b_if(Cond::Lo, few);
            self.asm.mrs(Reg::X16, DCZID_EL0);
            self.asm.alu_imm12(SUBS, Width::X, Reg::ZR, Reg::X16, LINE.ilog2() - 2);
            self.asm.b_if(Cond::Ne, few);
            self.first_and_last_line(d, n);
            let again = self.asm.label();
            self.asm.bind(again);
            self.asm.zero_line(Reg::X16);
            self.asm.alu_imm12(ADD, Width::X, Reg::X16, Reg::X16, LINE);
            self.asm.alu(SUBS, Width::X, Reg::ZR, Reg::X16, FAR);
            self.asm.b_if(Cond::Lo, again);
            self.asm.b(last);
        }
        self.asm.bind(few);
        self.first_and_last_line(d, n);
        self.asm.alu(SUBS, Width::X, Reg::ZR, Reg::X16, FAR);
        self.asm.b_if(Cond::Hs, last);
        let again = self.asm.label();
        self.asm.bind(again);
        self.lines(STP_Q, [v; 4], Reg::X16);
        self.asm.alu_imm12(ADD, Width::X, Reg::X16, Reg::X16, LINE);
        self.asm.alu(SUBS, Width::X, Reg::ZR, Reg::X16, FAR);
        self.asm.b_if(Cond::Lo, again);
        self.asm.bind(last);
        self.lines(STP_Q, [v; 4], FAR);
    }
    fn copy_lines(&mut self) {
        let held = [self.r(0), self.r(1), self.r(2), self.vector()];
        let (from, d, s, n) = (self.r(3), self.r(4), self.r(5), self.r(6));
        let last = self.asm.label();
        self.lines(LDP_Q, held, s);
        self.lines(STP_Q, held, d);
        self.first_and_last_line(d, n);
        self.asm.alu(SUB, Width::X, from, Reg::X16, d);
        self.asm.alu(ADD, Width::X, from, from, s);
        self.asm.alu(SUBS, Width::X, Reg::ZR, Reg::X16, FAR);
        self.asm.b_if(Cond::Hs, last);
        let again = self.asm.label();
        self.asm.bind(again);
        self.lines(LDP_Q, held, from);
        self.asm.alu_imm12(ADD, Width::X, from, from, LINE);
        self.lines(STP_Q, held, Reg::X16);
        self.asm.alu_imm12(ADD, Width::X, Reg::X16, Reg::X16, LINE);
        self.asm.alu(SUBS, Width::X, Reg::ZR, Reg::X16, FAR);
        self.asm.b_if(Cond::Lo, again);
        self.asm.bind(last);
        self.asm.alu(SUB, Width::X, Reg::X16, Reg::X16, FAR);
        self.asm.alu(SUB, Width::X, from, from, Reg::X16);
        self.lines(LDP_Q, held, from);
        self.lines(STP_Q, held, FAR);
    }
    fn lines(&mut self, p: Pair, v: [Reg; 4], at: Reg) {
        self.asm.pair(p, v[0], v[1], Mem::base(at));
        self.asm.pair(p, v[2], v[3], Mem::Off(at, 32));
    }
    fn first_and_last_line(&mut self, d: Reg, n: Reg) {
        self.asm.alu(ADD, Width::X, FAR, d, n);
        self.asm.alu_imm12(SUB, Width::X, FAR, FAR, LINE);
        self.asm.alu_imm12(ADD, Width::X, Reg::X16, d, LINE);
        self.asm.logic_field(AND, Width::X, Reg::X16, Reg::X16, imm::logical(!(LINE as u64 - 1), 64).unwrap());
    }
    fn switch_stack(&mut self, moves: bool) {
        const IMAGE: [(Reg, Reg); 9] =
            [(Reg::X19, Reg::X20), (Reg::X21, Reg::X22), (Reg::X23, Reg::X24), (Reg::X25, Reg::X26), (abi::CTX, Reg::ZR), SAVED_PAIRS[5], SAVED_PAIRS[6], SAVED_PAIRS[7], SAVED_PAIRS[8]];
        self.extra_stack = self.extra_stack.max(SWITCH_IMAGE as u32);
        let a = &mut *self.asm;
        let resume = a.label();
        a.adr(Reg::X16, resume);
        a.pair(STP_X, Reg::FP, Reg::X16, Mem::Pre(Reg::SP, -SWITCH_IMAGE));
        for (k, (x, y)) in IMAGE.into_iter().enumerate() {
            a.pair(if x.is_vec() { STP_D } else { STP_X }, x, y, Mem::Off(Reg::SP, 16 + 16 * k as i32));
        }
        a.mov_sp(Reg::X16, Reg::SP);
        a.store(STR_X, Reg::X16, Mem::base(Reg::X1));
        if moves {
            a.set_thread_ptr(Reg::X3, Reg::X4);
        }
        a.mov_sp(Reg::SP, Reg::X2);
        a.height(Height::UNKNOWN);
        for (k, (x, y)) in IMAGE.into_iter().enumerate() {
            a.pair(if x.is_vec() { LDP_D } else { LDP_X }, x, y, Mem::Off(Reg::SP, 16 + 16 * k as i32));
        }
        a.pair(LDP_X, Reg::FP, Reg::X16, Mem::Post(Reg::SP, SWITCH_IMAGE));
        a.br(Reg::X16);
        a.bind(resume);
        a.height(Height::BODY);
    }
}

pub fn paired_after(i: &MInst) -> Option<u32> {
    let form = Access(i.vop.0);
    let step = 1 << form.log2();
    (matches!(i.op, Op::Load | Op::Store) && i.mindex == NO_OPND && matches!(i.msym, MSym::None | MSym::Slot) && i.disp % step == 0 && pair_of(form).is_some()).then_some(step as u32)
}
fn is_load(form: Access) -> bool {
    form.0 >> 22 & 3 != 0 && form != STR_Q
}
fn pair_of(form: Access) -> Option<Pair> {
    Some(match form {
        LDR_W => LDP_W,
        LDR_X => LDP_X,
        LDRSW => LDPSW,
        LDR_S => LDP_S,
        LDR_D => LDP_D,
        LDR_Q => LDP_Q,
        STR_W => STP_W,
        STR_X => STP_X,
        STR_S => STP_S,
        STR_D => STP_D,
        STR_Q => STP_Q,
        _ => return None,
    })
}
