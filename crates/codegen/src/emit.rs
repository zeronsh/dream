use crate::flow::Flow;
use crate::layout::{Layout, Node, Terminal, layout};
use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step};
use crate::timing::{USED, feature};
use dream_cpu::{Cpu, Feature};
use dream_ir::{FuncId, GlobalId, Sym};
use dream_x64::abi::{CALLEE_SAVED, CALLER_SAVED, Reg, RegSet};
use dream_x64::asm::{self, Alu, Asm, Bls, Cond, L, Label, Mem, Rm, Shift, Sz, Un1, Vop, vop};
use dream_x64::obj::{Code, RelocTarget};

const ALU: [Alu; 8] = [Alu::Add, Alu::Or, Alu::Adc, Alu::Sbb, Alu::And, Alu::Sub, Alu::Xor, Alu::Cmp];
const SHIFT: [Shift; 8] = [Shift::Rol, Shift::Ror, Shift::Rcl, Shift::Rcr, Shift::Shl, Shift::Shr, Shift::Shl, Shift::Sar];
const BLS: [Bls; 4] = [Bls::R, Bls::R, Bls::Msk, Bls::I];
const SAVE_ORDER: [Reg; 6] = [Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14, Reg::R15];
const COPY_TEMP: Reg = Reg::v(15);

fn un1(k: u8) -> Un1 {
    [Un1::Not, Un1::Neg, Un1::Mul, Un1::Imul, Un1::Div, Un1::Idiv][k as usize - 2]
}
fn vlen(bytes: u8) -> L {
    if bytes > 16 { L::Y } else { L::X }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tie {
    Same(usize),
    Move(usize),
    Exchange(usize),
}
pub fn tie(ins: &MInst, ops: &[Opnd], locs: &[Loc]) -> Tie {
    let nd = ins.ndefs as usize;
    let d = locs[0];
    let mut first = None;
    for k in 0..ins.nuses as usize {
        if ops[0].arg >> k & 1 != 0 && locs[nd + k].is_reg() {
            if locs[nd + k] == d {
                return Tie::Same(k);
            }
            first = first.or(Some(k));
        }
    }
    let k = first.expect("a tied operand must have a source in a register");
    if locs[nd..].contains(&d) { Tie::Exchange(k) } else { Tie::Move(k) }
}

struct Frame {
    spills: Vec<u32>,
    slots: Vec<u32>,
    size: u32,
    saved: Vec<Reg>,
}

struct Emitter<'a> {
    f: &'a MFunc,
    a: &'a Allocation,
    cpu: &'a Cpu,
    asm: &'a mut Asm,
    frame: Frame,
    blocks: Label,
    trap_labels: Vec<Label>,
    trap_of: Vec<u32>,
    trap_list: Vec<u32>,
    framed: bool,
    loc: [Loc; 24],
    callees: Vec<FuncId>,
    indirect: bool,
}

pub fn emit(f: &MFunc, fl: &Flow, a: &Allocation, cpu: &Cpu, asm: &mut Asm) -> Code {
    let lay = layout(f, fl, a);
    let written = written(f, a);
    let frame = plan_frame(f, a, written);
    asm.clear();
    asm.rodata.extend_from_slice(&f.rodata.bytes);
    asm.rodata_align = f.rodata.align;
    let blocks = asm.labels(lay.nodes.len());
    let mut e = Emitter {
        f,
        a,
        cpu,
        asm,
        frame,
        blocks,
        trap_labels: vec![],
        trap_of: vec![u32::MAX; f.traps.len()],
        trap_list: vec![],
        framed: false,
        loc: [Loc::None; 24],
        callees: vec![],
        indirect: false,
    };
    e.run(&lay);
    let saves = 8 * e.frame.saved.len() as u32;
    let (frame_size, mut callees, indirect) = (e.frame.size + saves, e.callees, e.indirect);
    callees.sort();
    callees.dedup();
    let mut c = asm.finish(true);
    c.align_log2 = c.align_log2.max(4);
    c.frame_size = frame_size;
    c.callees = callees;
    c.has_indirect_calls = indirect;
    c.clobbers = written.inter(CALLER_SAVED);
    c
}

fn written(f: &MFunc, a: &Allocation) -> RegSet {
    let mut w = RegSet::default();
    let mut add = |l: Loc| {
        if let Loc::Reg(r) = l {
            w.add(r);
        }
    };
    for s in &a.steps {
        add(s.dst);
        if s.swap {
            add(s.src);
        }
    }
    for ins in &f.insts {
        if ins.op == Op::Args {
            continue;
        }
        let r = ins.range();
        for &l in &a.loc[r.start..r.start + ins.ndefs as usize] {
            add(l);
        }
        let ops = f.opnds(ins);
        if ops.first().is_some_and(|o| o.con == Con::Tied)
            && let Tie::Exchange(k) = tie(ins, ops, &a.loc[r.clone()])
        {
            add(a.loc[r.start + ins.ndefs as usize + k]);
        }
        if matches!(ins.op, Op::TailCall | Op::TailCallInd) {
            if ins.disp > 0 {
                add(Loc::Reg(COPY_TEMP));
            }
            for r in f.calls[ins.imm as usize].clobbers.iter() {
                add(Loc::Reg(r));
            }
        }
        for r in f.clobbers(ins).iter() {
            add(Loc::Reg(r));
        }
    }
    w
}

fn plan_frame(f: &MFunc, a: &Allocation, written: RegSet) -> Frame {
    let mut used = vec![false; f.slots.len()];
    let mut calls = false;
    for i in &f.insts {
        if i.msym == MSym::Slot {
            used[i.mtarget as usize] = true;
        }
        calls |= matches!(i.op, Op::Call | Op::CallInd | Op::SwitchStack);
    }
    let mut remat = |l: Loc| {
        if let Loc::Remat(k) = l
            && let Remat::Slot(s, _) = f.remats[k as usize]
        {
            used[s as usize] = true;
        }
    };
    a.steps.iter().for_each(|s| remat(s.src));
    a.loc.iter().for_each(|l| remat(*l));
    let mut at = f.out_args;
    let mut align = if calls || f.out_args > 0 { 16 } else { 8 };
    let mut spills = vec![0; a.slots.len()];
    for size in [8u8, 16, 32] {
        for (k, &s) in a.slots.iter().enumerate() {
            if s == size {
                let al = size.min(16) as u32;
                align = align.max(al);
                at = at.next_multiple_of(al);
                spills[k] = at;
                at += size as u32;
            }
        }
    }
    let mut slots = vec![0; f.slots.len()];
    for (k, &(size, log2)) in f.slots.iter().enumerate() {
        if used[k] {
            let al = (1u32 << log2).clamp(1, 16);
            align = align.max(al);
            at = at.next_multiple_of(al);
            slots[k] = at;
            at += size + (1u32 << log2).max(16) - 16;
        }
    }
    let saved: Vec<Reg> = SAVE_ORDER.into_iter().filter(|r| written.inter(CALLEE_SAVED).has(*r)).collect();
    let mut size = at.next_multiple_of(8);
    if align == 16 && (size + 8 * saved.len() as u32) % 16 != 8 {
        size += 8;
    }
    Frame { spills, slots, size, saved }
}

impl Emitter<'_> {
    fn run(&mut self, lay: &Layout) {
        for k in 0..lay.order.len() {
            let n = lay.order[k];
            let node = &lay.nodes[n as usize];
            let next = lay.order.get(k + 1).copied();
            if node.align {
                self.asm.align(self.cpu.align_loop.trailing_zeros() as u8);
            }
            self.asm.bind(self.label(n));
            if n == 0 {
                self.prologue();
            }
            self.node(node, next, lay);
        }
        for k in 0..self.trap_list.len() {
            let (code, span) = self.f.traps[self.trap_list[k] as usize];
            self.asm.bind(self.trap_labels[k]);
            self.asm.trap(code, span);
        }
    }
    fn label(&self, n: u32) -> Label {
        Label(self.blocks.0 + n)
    }
    fn trap_label(&mut self, t: u32) -> Label {
        if self.trap_of[t as usize] == u32::MAX {
            let key = self.f.traps[t as usize];
            let k = self.trap_list.iter().position(|&x| self.f.traps[x as usize] == key).unwrap_or_else(|| {
                self.trap_list.push(t);
                let l = self.asm.label();
                self.trap_labels.push(l);
                self.trap_list.len() - 1
            });
            self.trap_of[t as usize] = k as u32;
        }
        self.trap_labels[self.trap_of[t as usize] as usize]
    }

    fn prologue(&mut self) {
        for k in 0..self.frame.saved.len() {
            self.asm.push(self.frame.saved[k]);
        }
        if self.frame.size > 0 {
            self.asm.alu_imm(Alu::Sub, Sz::Q, Reg::RSP, self.frame.size as i32);
        }
        self.framed = true;
    }
    fn epilogue(&mut self, keep_flags: bool) -> bool {
        let n = self.frame.size as i32;
        if n > 0 {
            if keep_flags {
                self.asm.lea(Sz::Q, Reg::RSP, Mem::base(Reg::RSP, n));
            } else {
                self.asm.alu_imm(Alu::Add, Sz::Q, Reg::RSP, n);
            }
        }
        for k in (0..self.frame.saved.len()).rev() {
            self.asm.pop(self.frame.saved[k]);
        }
        n > 0 && !keep_flags
    }
    fn incoming(&self, off: u32) -> i32 {
        let below = if self.framed { self.frame.size + 8 * self.frame.saved.len() as u32 } else { 0 };
        (below + 8 + off) as i32
    }

    fn slot_mem(&self, l: Loc) -> Mem {
        match l {
            Loc::Spill(k) => Mem::base(Reg::RSP, self.frame.spills[k as usize] as i32),
            Loc::In(o) => Mem::base(Reg::RSP, self.incoming(o)),
            Loc::Remat(k) => match self.f.remats[k as usize] {
                Remat::Rodata { off, .. } => Mem::rodata(off),
                r => panic!("{r:?} has no address"),
            },
            l => panic!("{l:?} is not in memory"),
        }
    }

    fn steps(&mut self, steps: &[Step], flags_live: bool) {
        for s in steps {
            if s.swap {
                let (Loc::Reg(a), Loc::Reg(b)) = (s.dst, s.src) else { unreachable!() };
                if s.class == Class::Gpr {
                    self.asm.xchg(Sz::Q, a, b);
                } else {
                    self.asm.v3(vop::VXORPS, L::Y, a, a, b);
                    self.asm.v3(vop::VXORPS, L::Y, b, b, a);
                    self.asm.v3(vop::VXORPS, L::Y, a, a, b);
                }
                continue;
            }
            match (s.dst, s.src) {
                (Loc::Reg(d), Loc::Remat(k)) => self.materialize(d, k, s.bytes, flags_live),
                (Loc::Reg(d), Loc::Reg(a)) => {
                    if s.class == Class::Gpr {
                        self.asm.mov(Sz::Q, d, a)
                    } else {
                        self.asm.vmov(vlen(s.bytes), d, a)
                    }
                }
                (Loc::Reg(d), m) => {
                    let m = self.slot_mem(m);
                    self.fill(d, m, s.bytes, s.class);
                }
                (m, Loc::Reg(a)) => {
                    let m = self.slot_mem(m);
                    if s.class == Class::Gpr {
                        self.asm.mov_store(Sz::Q, m, a);
                    } else {
                        let (o, l) = match s.bytes {
                            4 => (vop::VMOVSS_ST, L::X),
                            8 => (vop::VMOVSD_ST, L::X),
                            n => (vop::VMOVUPS_ST, vlen(n)),
                        };
                        self.asm.v_st(o, l, m, a);
                    }
                }
                (d, Loc::Remat(k)) => self.materialize_in_memory(d, k, s.bytes),
                (d, a) => {
                    let (d, a) = (self.slot_mem(d), self.slot_mem(a));
                    for o in (0..s.bytes.max(8) as i32).step_by(8) {
                        self.asm.push_rm(a.offset(o));
                        self.asm.pop_rm(d.offset(o));
                    }
                }
            }
        }
    }
    fn fill(&mut self, d: Reg, m: Mem, bytes: u8, class: Class) {
        if class == Class::Gpr {
            return self.asm.mov(Sz::Q, d, m);
        }
        let (o, l) = match bytes {
            4 => (vop::VMOVSS, L::X),
            8 => (vop::VMOVSD, L::X),
            n => (vop::VMOVUPS, vlen(n)),
        };
        self.asm.v2(o, l, d, m);
    }
    fn materialize(&mut self, d: Reg, k: u32, bytes: u8, flags_live: bool) {
        match self.f.remats[k as usize] {
            Remat::Int(0) if !flags_live => self.asm.zero(d),
            Remat::Int(c) => self.asm.mov_imm(d, c),
            Remat::Zero => self.asm.v3(vop::VXORPS, L::X, d, d, d),
            Remat::Ones => self.asm.v3(vop::VPCMPEQD, vlen(bytes), d, d, d),
            Remat::Rodata { off, load } => {
                let n = match load {
                    ConstLoad::Full => bytes,
                    ConstLoad::Scalar32 => 4,
                    ConstLoad::Scalar64 => 8,
                };
                self.fill(d, Mem::rodata(off), n, Class::Vec);
            }
            Remat::Global(g, o) => self.asm.mov_addr(d, RelocTarget::Sym(Sym::Global(g)), o as i64),
            Remat::Func(g) => self.asm.mov_addr(d, RelocTarget::Sym(Sym::Func(g)), 0),
            Remat::Slot(s, o) => {
                let o = self.frame.slots[s as usize] as i32 + o;
                if o == 0 {
                    self.asm.mov(Sz::Q, d, Reg::RSP);
                } else {
                    self.asm.lea(Sz::Q, d, Mem::base(Reg::RSP, o));
                }
            }
        }
    }
    fn materialize_in_memory(&mut self, d: Loc, k: u32, bytes: u8) {
        let m = self.slot_mem(d);
        match self.f.remats[k as usize] {
            Remat::Int(c) if c as i32 as i64 == c => self.asm.mov_store_imm(Sz::Q, m, c as i32),
            Remat::Int(c) => {
                self.asm.mov_store_imm(Sz::D, m, c as i32);
                self.asm.mov_store_imm(Sz::D, m.offset(4), (c >> 32) as i32);
            }
            Remat::Zero | Remat::Ones => {
                let c = if self.f.remats[k as usize] == Remat::Zero { 0 } else { -1 };
                for o in (0..bytes.max(8) as i32).step_by(8) {
                    self.asm.mov_store_imm(Sz::Q, m.offset(o), c);
                }
            }
            Remat::Rodata { off, .. } => {
                for o in (0..bytes as usize).step_by(4) {
                    let at = off as usize + o;
                    let c = i32::from_le_bytes(self.f.rodata.bytes[at..at + 4].try_into().unwrap());
                    self.asm.mov_store_imm(Sz::D, m.offset(o as i32), c);
                }
            }
            _ => {
                let t = Reg::RAX;
                self.asm.push(t);
                self.materialize_pushed(t, k);
                self.asm.mov_store(Sz::Q, m.offset(8), t);
                self.asm.pop(t);
            }
        }
    }
    fn materialize_pushed(&mut self, t: Reg, k: u32) {
        match self.f.remats[k as usize] {
            Remat::Slot(s, o) => {
                let o = self.frame.slots[s as usize] as i32 + o + 8;
                self.asm.lea(Sz::Q, t, Mem::base(Reg::RSP, o));
            }
            _ => self.materialize(t, k, 8, true),
        }
    }

    fn node(&mut self, node: &Node, next: Option<u32>, lay: &Layout) {
        let (f, a) = (self.f, self.a);
        if let Some(e) = node.enter {
            self.steps(a.edge(e), false);
        }
        if let Some(b) = node.block {
            let d = &f.blocks[b];
            let mut at = a.before.partition_point(|x| x.0 < d.insts.start);
            for i in d.insts.clone() {
                let ins = &f.insts[i as usize];
                while at < a.before.len() && a.before[at].0 == i {
                    let (_, from, to) = a.before[at];
                    self.steps(&a.steps[from as usize..to as usize], ins.reads_eflags());
                    at += 1;
                }
                if ins.at != u32::MAX {
                    self.asm.line(f.spans[ins.at as usize]);
                }
                if ins.is_term() && !matches!(ins.op, Op::Ret | Op::Trap | Op::Unreachable | Op::TailCall | Op::TailCallInd) {
                    break;
                }
                self.inst(ins);
            }
        }
        if let Some(e) = node.leave {
            self.steps(a.edge(e), false);
        }
        match node.term {
            Terminal::None => {}
            Terminal::Jump(t) => {
                if next != Some(t) {
                    self.asm.jmp(self.label(t));
                }
            }
            Terminal::Branch(c, t, e) => self.branch(c, t, e, next),
            Terminal::Table => {
                let d = &f.blocks[node.block.unwrap()];
                let ins = &f.insts[d.insts.end as usize - 1];
                let Loc::Reg(x) = a.loc[ins.ops as usize] else { unreachable!() };
                let targets: Vec<Label> = d.succs.range().map(|s| self.label(lay.target[s])).collect();
                let off = self.asm.jump_table(targets);
                self.asm.jmp_rm(Mem::index(x, 8, 0).linked_rodata(off));
            }
        }
    }
    fn branch(&mut self, c: u8, t: u32, e: u32, next: Option<u32>) {
        let (lt, le) = (self.label(t), self.label(e));
        if t == e {
            if next != Some(t) {
                self.asm.jmp(lt);
            }
            return;
        }
        if c == cc::NE_UNO || c == cc::EQ_ORD {
            let (t, lt, e, le) = if c == cc::NE_UNO { (t, lt, e, le) } else { (e, le, t, lt) };
            self.asm.jcc(Cond::Ne, lt);
            if next == Some(t) {
                self.asm.jcc(Cond::Np, le);
            } else {
                self.asm.jcc(Cond::P, lt);
                if next != Some(e) {
                    self.asm.jmp(le);
                }
            }
            return;
        }
        if next == Some(t) {
            self.asm.jcc(cond(c).negate(), le);
        } else {
            self.asm.jcc(cond(c), lt);
            if next != Some(e) {
                self.asm.jmp(le);
            }
        }
    }

    fn r(&self, k: usize) -> Reg {
        match self.loc[k] {
            Loc::Reg(r) => r,
            l => panic!("operand {k} is in {l:?}, not in a register"),
        }
    }
    fn operand(&self, k: usize) -> Rm {
        match self.loc[k] {
            Loc::Reg(r) => Rm::R(r),
            l => Rm::M(self.slot_mem(l)),
        }
    }
    fn mem(&self, i: &MInst) -> Mem {
        let base = if i.mbase == NO_OPND { None } else { Some(self.r(i.mbase as usize)) };
        let index = if i.mindex == NO_OPND { None } else { Some(self.r(i.mindex as usize)) };
        let build = |base: Option<Reg>, disp: i32| match (base, index) {
            (Some(b), Some(x)) => {
                let swap = i.mscale == 1 && disp == 0 && b.0 & 7 == 5 && x.0 & 7 != 5;
                if swap { Mem::base_index(x, b, 1, 0) } else { Mem::base_index(b, x, i.mscale, disp) }
            }
            (Some(b), None) => Mem::base(b, disp),
            (None, Some(x)) if i.mscale == 2 => Mem::base_index(x, x, 1, disp),
            (None, Some(x)) => Mem::index(x, i.mscale, disp),
            (None, None) => Mem::abs(disp),
        };
        let stack = |at: i32| {
            debug_assert!(base.is_none());
            build(Some(Reg::RSP), at + i.disp)
        };
        match i.msym {
            MSym::None => build(base, i.disp),
            MSym::Slot => stack(self.frame.slots[i.mtarget as usize] as i32),
            MSym::Out => stack(0),
            MSym::Global if base.is_none() && index.is_none() => Mem::sym(Sym::Global(GlobalId(i.mtarget)), i.disp),
            MSym::Global => build(base, i.disp).linked_sym(Sym::Global(GlobalId(i.mtarget))),
        }
    }
    fn rm(&self, i: &MInst, k: usize) -> Rm {
        if i.has(MInst::HAS_MEM) { Rm::M(self.mem(i)) } else { self.operand(k) }
    }

    fn tied(&mut self, i: &MInst) -> usize {
        let nd = i.ndefs as usize;
        let n = i.n();
        let ops = self.f.opnds(i);
        let t = tie(i, ops, &self.loc[..n]);
        match t {
            Tie::Same(k) => k,
            Tie::Move(k) => {
                let (d, a) = (self.r(0), self.r(nd + k));
                if d.is_vec() {
                    let l = vlen(self.f.vregs[ops[nd + k].v].bytes);
                    self.asm.vmov(l, d, a);
                } else if i.size == 4 && !i.has(MInst::HAS_MEM) && matches!(i.op, Op::Alu | Op::AddImm | Op::Add | Op::Imul | Op::ShiftImm | Op::ShiftCl | Op::Neg | Op::Not | Op::Bswap | Op::Cmov) {
                    self.asm.mov(Sz::D, d, a);
                } else {
                    self.asm.mov(Sz::Q, d, a);
                }
                self.loc[nd + k] = self.loc[0];
                k
            }
            Tie::Exchange(k) => {
                let (ld, la) = (self.loc[0], self.loc[nd + k]);
                self.asm.xchg(Sz::Q, self.r(0), self.r(nd + k));
                for l in &mut self.loc[nd..n] {
                    if *l == ld {
                        *l = la;
                    } else if *l == la {
                        *l = ld;
                    }
                }
                k
            }
        }
    }

    fn inst(&mut self, i: &MInst) {
        use Op::*;
        let nd = i.ndefs as usize;
        let n = i.n();
        let r = i.range();
        if n <= self.loc.len() {
            self.loc[..n].copy_from_slice(&self.a.loc[r]);
        }
        let sz = i.sz();
        let ops = self.f.opnds(i);
        let l = vlen(i.size);
        let evex = i.op == Op::VShift && asm::VShift::ALL.iter().any(|s| *s as u8 == i.sub && s.is_evex());
        if let Some(needed) = feature(i.vop).or(evex.then_some(Feature::Avx512vl)) {
            assert!(self.cpu.features.has(needed) && USED.has(needed), "{:?} needs {}, which {} does not have", i.vop, needed.name(), self.cpu.name);
        }
        match i.op {
            Args => {}
            Jmp | Jcc | Table => unreachable!(),
            Copy => {
                let (d, s) = (self.r(0), self.r(1));
                if d != s {
                    if d.is_vec() { self.asm.vmov(vlen(self.f.vregs[ops[0].v].bytes), d, s) } else { self.asm.mov(Sz::Q, d, s) }
                }
            }
            Load => self.asm.mov(sz, self.r(0), self.mem(i)),
            Movzx => self.asm.movzx(sz, self.r(0), self.rm(i, 1)),
            Movsx => self.asm.movsx(sz, Sz::of_bytes(i.sub as u32), self.r(0), self.rm(i, 1)),
            Store => self.asm.mov_store(sz, self.mem(i), self.r(0)),
            StoreImm => self.asm.mov_store_imm(sz, self.mem(i), i.imm),
            Lea => self.lea(i),
            Alu => {
                let o = ALU[i.sub as usize];
                let k = self.tied(i);
                let d = self.r(0);
                if i.has(MInst::HAS_IMM) {
                    self.alu_imm(o, sz, d, i);
                } else {
                    let s = if i.has(MInst::HAS_MEM) { Rm::M(self.mem(i)) } else { self.operand(nd + (k ^ 1)) };
                    self.asm.alu(o, sz, d, s);
                }
            }
            MAlu => self.asm.alu_mr(ALU[i.sub as usize], sz, self.mem(i), self.r(0)),
            MAluImm => self.asm.alu_imm(ALU[i.sub as usize], sz, self.mem(i), i.imm),
            AddImm => {
                let (d, s) = (self.r(0), self.r(1));
                if i.imm == 0 && !i.has(MInst::FLAGS_USED) {
                    if i.size == 4 {
                        self.asm.mov(Sz::D, d, s);
                    } else if d != s {
                        self.asm.mov(Sz::Q, d, s);
                    }
                } else if d == s || i.has(MInst::FLAGS_USED) {
                    if d != s {
                        self.asm.mov(sz, d, s);
                    }
                    self.alu_imm(ALU[0], sz, d, i);
                } else {
                    self.asm.lea(sz, d, Mem::base(s, i.imm));
                }
            }
            Add => {
                let (d, x, y) = (self.r(0), self.r(1), self.r(2));
                if d == x {
                    self.asm.alu(ALU[0], sz, d, y);
                } else if d == y {
                    self.asm.alu(ALU[0], sz, d, x);
                } else if i.has(MInst::FLAGS_USED) {
                    self.asm.mov(sz, d, x);
                    self.asm.alu(ALU[0], sz, d, y);
                } else {
                    self.asm.lea(sz, d, if x.0 & 7 == 5 { Mem::base_index(y, x, 1, 0) } else { Mem::base_index(x, y, 1, 0) });
                }
            }
            Cmp => self.asm.alu(ALU[7], sz, self.r(0), self.rm(i, 1)),
            CmpImm => match self.rm(i, 0) {
                Rm::R(x) if i.imm == 0 => self.asm.test(sz, x, x),
                x => self.asm.alu_imm(ALU[7], sz, x, i.imm),
            },
            MCmp => self.asm.alu_mr(ALU[7], sz, self.mem(i), self.r(0)),
            Test => {
                let x = self.r(0);
                self.asm.test(sz, self.rm(i, 1), x);
            }
            TestImm => {
                let small = (0..=0x7f).contains(&i.imm);
                self.asm.test_imm(if small { Sz::B } else { sz }, self.rm(i, 0), i.imm);
            }
            Imul => {
                let k = self.tied(i);
                let s = if i.has(MInst::HAS_MEM) { Rm::M(self.mem(i)) } else { self.operand(nd + (k ^ 1)) };
                self.asm.imul(sz, self.r(0), s);
            }
            ImulImm => self.asm.imul_imm(sz, self.r(0), self.rm(i, 1), i.imm),
            Mul1 => self.asm.unary(un1(i.sub), sz, self.rm(i, 3)),
            Div1 => {
                if i.sub == Un1::Idiv as u8 {
                    self.asm.sign_extend_acc(sz);
                } else {
                    self.asm.zero(Reg::RDX);
                }
                self.asm.unary(un1(i.sub), sz, self.operand(3));
            }
            ShiftImm => {
                self.tied(i);
                let d = self.r(0);
                if i.sub == Shift::Shl as u8 && i.imm == 1 && i.size >= 4 {
                    self.asm.alu(ALU[0], sz, d, d);
                } else {
                    self.asm.shift_imm(SHIFT[i.sub as usize], sz, d, i.imm as u8);
                }
            }
            ShiftCl => {
                self.tied(i);
                self.asm.shift_cl(SHIFT[i.sub as usize], sz, self.r(0));
            }
            Neg => {
                self.tied(i);
                self.asm.unary(Un1::Neg, sz, self.r(0));
            }
            Not => {
                self.tied(i);
                self.asm.unary(Un1::Not, sz, self.r(0));
            }
            Bswap => {
                self.tied(i);
                self.asm.bswap(sz, self.r(0));
            }
            Popcnt => {
                let (d, s) = (self.r(0), self.rm(i, 1));
                let reads = match s {
                    Rm::R(s) => s == d,
                    Rm::M(m) => m.uses(d),
                };
                if self.cpu.popcnt_reads_result && !reads {
                    self.asm.zero(d);
                }
                self.asm.popcnt(sz, d, s);
            }
            Lzcnt => self.asm.lzcnt(sz, self.r(0), self.rm(i, 1)),
            Tzcnt => self.asm.tzcnt(sz, self.r(0), self.rm(i, 1)),
            BtImm => self.asm.bt_imm(asm::Bt::Test, if i.imm < 32 { Sz::D } else { sz }, self.r(0), i.imm as u8),
            Op::Bt => self.asm.bt(asm::Bt::Test, sz, self.r(0), self.r(1)),
            Op::Bls => self.asm.bls(BLS[i.sub as usize], sz, self.r(0), self.operand(1)),
            Bmi3 => self.asm.bmi3(i.vop, sz, self.r(0), self.r(1), self.rm(i, 2)),
            BmiShift => self.asm.bmi_shift(i.vop, sz, self.r(0), self.operand(2), self.r(1)),
            Rorx => self.asm.rorx(sz, self.r(0), self.operand(1), i.imm as u8),
            Mulx => self.asm.bmi3(vop::MULX, sz, self.r(1), self.r(0), self.rm(i, 3)),
            Setcc => {
                if i.nuses > 0 {
                    self.tied(i);
                }
                self.asm.setcc(cond(i.sub), self.r(0));
            }
            Cmov => {
                let k = self.tied(i);
                let c = cond(i.sub);
                let (c, s) = if k == 0 { (c, self.operand(2)) } else { (c.negate(), self.operand(1)) };
                self.asm.cmov(c, sz, self.r(0), s);
            }
            V2 => {
                let s = self.rm(i, 1);
                if i.has(MInst::HAS_IMM) { self.asm.v2i(i.vop, l, self.r(0), s, i.imm as u8) } else { self.asm.v2(i.vop, l, self.r(0), s) }
            }
            V3 => {
                let (d, x, y) = (self.r(0), self.r(1), self.rm(i, 2));
                if i.has(MInst::HAS_IMM) { self.asm.v3i(i.vop, l, d, x, y, i.imm as u8) } else { self.asm.v3(i.vop, l, d, x, y) }
            }
            V4 => self.asm.v4(i.vop, l, self.r(0), self.r(1), self.operand(2), self.r(3)),
            VCmov => {
                self.tied(i);
                let (take, skip) = (self.asm.label(), self.asm.label());
                match i.sub {
                    cc::NE_UNO => {
                        self.asm.jcc(Cond::Ne, take);
                        self.asm.jcc(Cond::Np, skip);
                    }
                    c => self.asm.jcc(cond(c).negate(), skip),
                }
                self.asm.bind(take);
                self.asm.vmov(vlen(self.f.vregs[ops[0].v].bytes), self.r(0), self.r(2));
                self.asm.bind(skip);
            }
            Fma => self.fma(i, l),
            Op::VShift => {
                let s = asm::VShift::ALL.into_iter().find(|s| *s as u8 == i.sub).unwrap();
                self.asm.v_shift(s, l, self.r(0), self.r(1), i.imm as u8);
            }
            VTernary => {
                self.tied(i);
                self.asm.v3i(i.vop, l, self.r(0), self.r(2), self.operand(3), i.imm as u8);
            }
            VStore => {
                let (dst, src) = if nd == 1 { (Rm::R(self.r(0)), self.r(1)) } else { (Rm::M(self.mem(i)), self.r(0)) };
                if i.has(MInst::HAS_IMM) { self.asm.v_st_imm(i.vop, l, dst, src, i.imm as u8) } else { self.asm.v_st(i.vop, l, dst, src) }
            }
            VCmp => self.asm.v2(i.vop, l, self.r(0), self.rm(i, 1)),
            TrapIf => {
                let t = self.trap_label(i.imm as u32);
                match i.sub {
                    cc::TRUE => self.asm.jmp(t),
                    cc::NE_UNO => {
                        self.asm.jcc(Cond::Ne, t);
                        self.asm.jcc(Cond::P, t);
                    }
                    cc::EQ_ORD => {
                        let skip = self.asm.label();
                        self.asm.jcc(Cond::P, skip);
                        self.asm.jcc(Cond::E, t);
                        self.asm.bind(skip);
                    }
                    c => self.asm.jcc(cond(c), t),
                }
            }
            Call => {
                let id = self.f.calls[i.imm as usize].target.unwrap();
                self.callees.push(id);
                self.asm.call(Sym::Func(id));
            }
            CallInd => {
                self.indirect = true;
                self.load_tail(i);
                let t = self.rm_tail(i);
                self.asm.call_rm(t);
            }
            TailCall | TailCallInd => {
                let size = i.disp;
                for o in (0..size).step_by(16) {
                    self.asm.v2(vop::VMOVUPS, L::X, COPY_TEMP, Mem::base(Reg::RSP, o));
                    let to = self.incoming(o as u32);
                    self.asm.v_st(vop::VMOVUPS_ST, L::X, Mem::base(Reg::RSP, to), COPY_TEMP);
                }
                self.epilogue(false);
                match self.f.calls[i.imm as usize].target {
                    Some(id) => {
                        self.callees.push(id);
                        self.asm.jmp_sym(Sym::Func(id));
                    }
                    None => {
                        self.indirect = true;
                        self.asm.jmp_rm(Reg::RAX);
                    }
                }
            }
            Syscall => self.asm.syscall(),
            Xchg => {
                self.tied(i);
                self.asm.xchg(sz, self.mem(i), self.r(0));
            }
            Xadd => {
                self.tied(i);
                self.asm.lock();
                self.asm.xadd(sz, self.mem(i), self.r(0));
            }
            CmpXchg => {
                self.asm.lock();
                self.asm.cmpxchg(sz, self.mem(i), self.r(2));
            }
            LockAlu => {
                self.asm.lock();
                self.asm.alu_mr(ALU[i.sub as usize], sz, self.mem(i), self.r(0));
            }
            LockAluImm => {
                self.asm.lock();
                self.asm.alu_imm(ALU[i.sub as usize], sz, self.mem(i), i.imm);
            }
            RmwLoop => {
                let (t, x, m) = (self.r(1), self.r(2), self.mem(i));
                self.asm.movzx(sz, Reg::RAX, m);
                let again = self.asm.label();
                self.asm.bind(again);
                self.asm.mov(Sz::Q, t, Reg::RAX);
                self.asm.alu(ALU[i.sub as usize], sz.at_least_d(), t, x);
                self.asm.lock();
                self.asm.cmpxchg(sz, m, t);
                self.asm.jcc(Cond::Ne, again);
            }
            Mfence => {
                self.asm.lock();
                self.asm.alu_imm(ALU[1], Sz::D, Mem::base(Reg::RSP, -64), 0);
            }
            Op::Prefetch => self.asm.prefetch(asm::Prefetch::T0, self.mem(i)),
            Rdtsc => self.asm.rdtsc(),
            RepMovs => self.asm.rep_movs(sz),
            RepStos => self.asm.rep_stos(sz),
            SwitchStack => {
                let resume = self.asm.label();
                self.asm.lea(Sz::Q, Reg::RAX, Mem::label(resume));
                self.asm.push(Reg::RAX);
                for r in SAVE_ORDER {
                    self.asm.push(r);
                }
                self.asm.mov_store(Sz::Q, Mem::base(Reg::RSI, 0), Reg::RSP);
                self.asm.mov(Sz::Q, Reg::RSP, Reg::RDX);
                for r in SAVE_ORDER.into_iter().rev() {
                    self.asm.pop(r);
                }
                self.asm.pop(Reg::RCX);
                self.asm.mov(Sz::Q, Reg::RAX, Reg::RDI);
                self.asm.jmp_rm(Reg::RCX);
                self.asm.bind(resume);
            }
            ThreadPtr => self.asm.mov_fs(self.r(0), 0),
            BlackBox => {
                self.tied(i);
            }
            Ret => {
                let cleared = self.epilogue(i.sub == 3);
                match i.sub {
                    1 if !cleared => self.asm.clc(),
                    2 => self.asm.stc(),
                    _ => {}
                }
                self.asm.ret();
            }
            Trap => {
                let (code, span) = self.f.traps[i.imm as usize];
                self.asm.trap(code, span);
            }
            Unreachable => self.asm.ud2(),
        }
    }
    fn load_tail(&mut self, i: &MInst) {
        let r = i.range();
        if i.n() > self.loc.len() {
            let from = r.end - self.loc.len();
            self.loc.copy_from_slice(&self.a.loc[from..r.end]);
        }
    }
    fn rm_tail(&self, i: &MInst) -> Rm {
        let skip = i.n().saturating_sub(self.loc.len());
        if i.has(MInst::HAS_MEM) {
            let shift = |k: u8| if k == NO_OPND { NO_OPND } else { k - skip as u8 };
            let j = MInst { mbase: shift(i.mbase), mindex: shift(i.mindex), ..*i };
            return Rm::M(self.mem(&j));
        }
        self.operand(i.n() - 1 - skip)
    }
    fn alu_imm(&mut self, o: dream_x64::asm::Alu, sz: Sz, d: Reg, i: &MInst) {
        match (o, i.imm) {
            (Alu::Add, 128) if !i.has(MInst::FLAGS_USED) => self.asm.alu_imm(Alu::Sub, sz, d, -128),
            (Alu::Sub, 128) if !i.has(MInst::FLAGS_USED) => self.asm.alu_imm(Alu::Add, sz, d, -128),
            _ => self.asm.alu_imm(o, sz, d, i.imm),
        }
    }

    fn lea(&mut self, i: &MInst) {
        let d = self.r(0);
        let m = self.mem(i);
        let sz = i.sz();
        if i.msym == MSym::Global && i.mbase == NO_OPND && i.mindex == NO_OPND {
            return self.asm.mov_addr(d, RelocTarget::Sym(Sym::Global(GlobalId(i.mtarget))), i.disp as i64);
        }
        if i.msym == MSym::None && i.disp == 0 && i.mscale == 1 && i.mbase != NO_OPND && i.mindex != NO_OPND {
            let (b, x) = (self.r(i.mbase as usize), self.r(i.mindex as usize));
            if d == b {
                return self.asm.alu(Alu::Add, sz, d, x);
            }
            if d == x {
                return self.asm.alu(Alu::Add, sz, d, b);
            }
        }
        self.asm.lea(sz, d, m);
    }

    fn fma(&mut self, i: &MInst, l: L) {
        let d = self.r(0);
        let m = if i.has(MInst::HAS_MEM) { Some(Rm::M(self.mem(i))) } else { None };
        let mut k = 1;
        let mut args = [Rm::R(d); 3];
        for (j, a) in args.iter_mut().enumerate() {
            if i.imm == j as i32 {
                *a = m.unwrap();
            } else {
                *a = self.operand(k);
                k += 1;
            }
        }
        let [a, b, c] = args;
        let (f132, f213, f231) = (0u32, 0x10, 0x20);
        let op = |form: u32| Vop(vop::VFMADD132PS.0 + (i.sub as u32 & 3) * 2 + (i.sub as u32 >> 2 & 1) + form).wide_if(i.sub & 8 != 0);
        let reg = |x: Rm| if let Rm::R(r) = x { Some(r) } else { None };
        let me = Some(d);
        if reg(c) == me {
            let (x, y) = if let Some(x) = reg(a) { (x, b) } else { (reg(b).unwrap(), a) };
            return self.asm.v3(op(f231), l, d, x, y);
        }
        for (x, y) in [(a, b), (b, a)] {
            if reg(x) == me {
                return match (reg(c), reg(y)) {
                    (Some(c), None) => self.asm.v3(op(f132), l, d, c, y),
                    (_, Some(y)) => self.asm.v3(op(f213), l, d, y, c),
                    (None, None) => unreachable!("two memory operands"),
                };
            }
        }
        if let Some(r) = reg(c) {
            self.asm.vmov(l, d, r);
            let (x, y) = if let Some(x) = reg(a) { (x, b) } else { (reg(b).unwrap(), a) };
            self.asm.v3(op(f231), l, d, x, y);
        } else {
            self.asm.vmov(l, d, reg(a).unwrap());
            self.asm.v3(op(f213), l, d, reg(b).unwrap(), c);
        }
    }
}
