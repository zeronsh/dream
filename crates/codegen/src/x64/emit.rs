use super::{BEFORE_AVX, MASK_TEMP, MInst, Op, X64, constants};
use crate::emit::{Assembler, Emit};
use crate::layout::Apart;
use crate::mir::{Class, Con, ConstLoad, MSym, Machine, NO_OPND, Remat, UpperHalves, cc};
use crate::resolve::{Loc, Step, Tie, tie};
use crate::x64::timing::{USED, feature, load};
use crate::x64::wide::has_masks;
use dream_base::Span;
use dream_cpu::Feature;
use dream_ir::{FuncId, GlobalId, PrivilegedOp, Sym, TrapCode};
use dream_x64::abi::Reg;
use dream_x64::asm::{self, Alu, Asm, Bls, Cond, L, Label, Masking, Mem, Rm, Shift, Sz, Tail, Un1, Vop, vop};
use dream_x64::obj::{Code, Height, RelocTarget};

const ALU: [Alu; 8] = [Alu::Add, Alu::Or, Alu::Adc, Alu::Sbb, Alu::And, Alu::Sub, Alu::Xor, Alu::Cmp];
const SHIFT: [Shift; 8] = [Shift::Rol, Shift::Ror, Shift::Rcl, Shift::Rcr, Shift::Shl, Shift::Shr, Shift::Shl, Shift::Sar];
const BLS: [Bls; 4] = [Bls::R, Bls::R, Bls::Msk, Bls::I];

const RARELY: f32 = 0.1;
const COPY_TEMP: Reg = Reg(X64::COPY_TEMP.0);

fn cond(c: u8) -> Cond {
    Cond::ALL[c as usize]
}
fn un1(k: u8) -> Un1 {
    [Un1::Not, Un1::Neg, Un1::Mul, Un1::Imul, Un1::Div, Un1::Idiv][k as usize - 2]
}
fn size(i: &MInst) -> Sz {
    Sz::of_bytes(i.size as u32)
}
fn vlen(bytes: u8) -> L {
    if bytes > 32 {
        L::Z
    } else if bytes > 16 {
        L::Y
    } else {
        L::X
    }
}

type Emitter<'a> = crate::emit::Emitter<'a, X64>;

const SHORT: usize = 128;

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
        self.jmp(l);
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
    fn align_loop(&mut self, log2: u8, end: Label) {
        self.align_loop(log2, end);
    }
    fn align_ahead(&mut self) {
        self.align_ahead();
    }
    fn here(&self) -> u32 {
        self.pos()
    }
    fn hold(&mut self) {
        self.hold();
    }
    fn join_tails(&mut self, tails: &mut Vec<Tail>) {
        self.join_tails(tails);
    }
    fn go_straight(&mut self, far: bool) {
        self.go_straight(far);
    }
    fn wall(&mut self) {
        self.wall();
    }
    fn ends_here(&mut self) {
        self.ends_here();
    }
    fn gap(&mut self) {
        self.gap();
    }
    fn before_apart(&mut self) {
        self.before_apart();
    }
    fn set_apart(&mut self, apart: Apart) {
        self.set_apart(match apart {
            Apart::GoesElsewhere => 0b0001,
            Apart::GoesOn => 0b1110,
            Apart::Unknown | Apart::No => 0b1111,
        });
    }
    fn share_end(&mut self, own: Label, alone: bool, next: Label) -> bool {
        self.share_end(own, alone, next)
    }
    fn mark_prologue(&mut self) {
        let l = self.label();
        self.bind(l);
        self.prologue = Some(l);
    }
    fn mark_frame(&mut self, _: bool) {
        let l = self.label();
        self.bind(l);
        self.unframed.push(l);
    }
}

impl Emit<X64> for Emitter<'_> {
    const JUMPS_ARE_SHORTER_WHEN_NEAR: bool = true;
    fn begin(&mut self) {
        self.asm.knows_starts = true;
        self.asm.before_avx = (self.f.way == BEFORE_AVX).then_some(COPY_TEMP);
        self.asm.rodata.extend_from_slice(&self.f.rodata.bytes);
        self.asm.rodata_align = self.f.rodata.align;
        self.notes.begin(&self.f.rodata);
    }
    fn take_stack(&mut self) {
        self.asm.mov_store(Sz::Q, Mem::base(Reg::RSI, -8), Reg::RSP);
        self.asm.lea(Sz::Q, Reg::RSP, Mem::base(Reg::RSI, -8));
    }
    fn prologue(&mut self) {
        for k in 0..self.frame.saved.len() {
            self.asm.push(Reg(self.frame.saved[k].0));
        }
        self.asm.enter_frame(self.frame.size as i32, 0);
        self.save_vectors();
    }
    fn prologue_again(&mut self) {
        self.asm.height(Height::from_caller(8));
        for k in 0..self.frame.saved.len() {
            self.asm.push(Reg(self.frame.saved[k].0));
            self.asm.height(Height::from_caller(16 + 8 * k as u32));
        }
        self.asm.reserve_frame(self.frame.size as i32, 0);
        self.asm.height(Height::BODY);
        self.asm.probe_frame(self.frame.size as i32, 0);
        self.save_vectors();
    }
    fn leave_frame(&mut self) {
        self.epilogue(false);
        self.asm.height(Height::BODY);
    }
    fn steps(&mut self, steps: &[Step], flags_live: bool) {
        for s in steps {
            if s.swap {
                let (Loc::Reg(a), Loc::Reg(b)) = (s.dst, s.src) else { unreachable!() };
                let (a, b) = (Reg(a.0), Reg(b.0));
                match s.class {
                    Class::Gpr => self.asm.xchg(Sz::Q, a, b),
                    Class::Vec => {
                        let whole = if self.asm.before_avx.is_some() { L::X } else { vlen(s.bytes) };
                        for (x, y) in [(a, b), (b, a), (a, b)] {
                            self.asm.v3(vop::VXORPS, whole, x, x, y);
                        }
                    }
                    Class::Mask => {
                        for (d, s) in [(MASK_TEMP, a), (a, b), (b, MASK_TEMP)] {
                            self.asm.v2(vop::KMOVQ, L::X, d, s);
                        }
                    }
                }
                continue;
            }
            match (s.dst, s.src) {
                (Loc::Reg(d), Loc::Remat(k)) => self.materialize(Reg(d.0), k, s.bytes, flags_live),
                (Loc::Reg(d), Loc::Reg(a)) => {
                    self.copy(s.class, s.bytes, Reg(d.0), Reg(a.0));
                }
                (Loc::Reg(d), m) => {
                    let m = self.slot_mem(m);
                    self.fill(Reg(d.0), m, s.bytes, s.class);
                }
                (m, Loc::Reg(a)) => {
                    let a = Reg(a.0);
                    let m = self.slot_mem(m);
                    if s.class == Class::Gpr {
                        self.asm.mov_store(Sz::Q, m, a);
                    } else if s.class == Class::Mask {
                        self.asm.v_st(vop::KMOVQ_ST, L::X, m, a);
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
                    self.extra_stack = self.extra_stack.max(8);
                    for o in (0..s.bytes.max(8) as i32).step_by(8) {
                        self.asm.push_rm(a.offset(o));
                        self.asm.height(Height::below(8));
                        self.asm.pop_rm(d.offset(o));
                        self.asm.height(Height::BODY);
                    }
                }
            }
        }
    }
    fn inst(&mut self, i: &MInst) {
        use Op::*;
        let for_each = constants::read_for_each_lane(self.f, self.cpu, i, &self.loc[..i.n().min(self.loc.len())]);
        self.notes.each = for_each.map(|e| e.1);
        let i = &MInst { vop: for_each.map_or(i.vop, |e| e.0), ..*i };
        let nd = i.ndefs as usize;
        let sz = size(i);
        let ops = self.f.opnds(i);
        let l = vlen(i.size);
        let evex = i.op == Op::VShift && asm::VShift::ALL.iter().any(|s| *s as u8 == i.sub && s.needs_evex());
        if self.spreads && i.mindex != NO_OPND && self.f.blocks[self.at].freq > RARELY && load(i, self.cpu).is_some() && self.asm.starts_in_half(self.half) {
            self.half = !self.half;
        }
        let high = self.loc[..i.n().min(self.loc.len())].iter().any(|l| matches!(*l, Loc::Reg(r) if X64::HIGH_VECS.union(X64::MASK_REGS).has(r)));
        assert!(!(high || i.size == 64 || i.mmask != NO_OPND) || has_masks(self.cpu), "{:?} needs AVX-512, which {} does not have", i.op, self.cpu.name);
        if let Some(needed) = feature(i.vop).or(evex.then_some(Feature::Avx512vl)) {
            assert!(self.cpu.features.has(needed) && USED.has(needed), "{:?} needs {}, which {} does not have", i.vop, needed.name(), self.cpu.name);
        }
        match i.op {
            Args => {}
            Jmp | Jcc | Table => unreachable!(),
            Copy => {
                let (d, s) = (self.r(0), self.r(1));
                if d != s {
                    let v = &self.f.vregs[ops[0].v];
                    self.copy(v.class, v.bytes, d, s);
                }
            }
            Load => self.asm.mov(sz, self.r(0), self.mem(i)),
            Movzx => self.asm.movzx(sz, self.r(0), self.rm(i, 1)),
            SecondByte => {
                let (d, s) = (self.r(0), self.r(1));
                if Asm::has_second_byte(s) && d.0 < 8 {
                    self.asm.movzx_second_byte(d, s);
                } else {
                    self.asm.rorx(Sz::D, d, s, 8);
                    self.asm.movzx(Sz::B, d, d);
                }
            }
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
                } else if d == s && !self.flags_stay() || i.has(MInst::FLAGS_USED) {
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
                let adds = d == x || d == y;
                if adds && (i.has(MInst::FLAGS_USED) || !self.flags_stay()) {
                    self.asm.alu(ALU[0], sz, d, if d == x { y } else { x });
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
                let s = self.rm(i, 1);
                let d = self.fresh(self.cpu.reads_result.popcnt, s);
                self.asm.popcnt(sz, d, s);
            }
            Lzcnt => {
                let s = self.rm(i, 1);
                let d = self.fresh(self.cpu.reads_result.lzcnt, s);
                self.asm.lzcnt(sz, d, s);
            }
            Tzcnt => {
                let s = self.rm(i, 1);
                let d = self.fresh(self.cpu.reads_result.tzcnt, s);
                self.asm.tzcnt(sz, d, s);
            }
            BitSearch => {
                let s = self.rm(i, 1);
                let d = self.fresh(self.cpu.reads_result.tzcnt, s);
                self.asm.bit_search(i.sub != 0, sz, d, s);
            }
            BtImm => self.asm.bt_imm(asm::Bt::Test, if i.imm < 32 { Sz::D } else { sz }, self.r(0), i.imm as u8),
            Op::Bt => self.asm.bt(asm::Bt::Test, sz, self.r(0), self.r(1)),
            Op::Bls => {
                let s = self.operand(1);
                let d = self.fresh(self.cpu.reads_result.lowest_bit, s);
                self.asm.bls(BLS[i.sub as usize], sz, d, s);
            }
            Bmi3 => self.asm.bmi3(i.vop, sz, self.r(0), self.r(1), self.rm(i, 2)),
            BmiShift => self.asm.bmi_shift(i.vop, sz, self.r(0), self.operand(2), self.r(1)),
            Rorx => self.asm.rorx(sz, self.r(0), self.operand(1), i.imm as u8),
            Mulx => self.asm.bmi3(vop::MULX, sz, self.r(1), self.r(0), self.rm(i, 3)),
            Carry => {
                self.tied(i);
                self.asm.alu_imm(ALU[0], Sz::B, self.r(0), -1);
            }
            Clear if self.flags_stay() => self.asm.mov_imm(self.r(0), 0),
            Clear => self.asm.zero(self.r(0)),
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
            V2 | V3 | VTernary | VStore | Op::VShift if i.mmask != NO_OPND => self.masked(i, l),
            V2 => {
                let s = self.rm(i, 1);
                if i.has(MInst::HAS_IMM) { self.asm.v2i(i.vop, l, self.r(0), s, i.imm as u8) } else { self.asm.v2(i.vop, l, self.r(0), s) }
            }
            Crc32 => {
                let k = self.tied(i);
                let src = self.operand(nd + 1 - k);
                self.asm.crc32(Sz::Q, self.r(0), src);
            }
            Sha => {
                self.tied(i);
                let (d, s) = (self.r(0), self.r(nd + 1));
                match i.sub {
                    0 => self.asm.sha256rnds2(d, s),
                    1 => self.asm.sha256msg1(d, s),
                    _ => self.asm.sha256msg2(d, s),
                }
            }
            V3 if ops[0].con == Con::Tied => {
                let k = self.tied(i);
                let d = self.r(0);
                let y = if i.has(MInst::HAS_MEM) { Rm::M(self.mem(i)) } else { self.operand(nd + (k ^ 1)) };
                if i.has(MInst::HAS_IMM) { self.asm.v3i(i.vop, l, d, d, y, i.imm as u8) } else { self.asm.v3(i.vop, l, d, d, y) }
            }
            V3 => {
                let (d, mut x, mut y) = (self.r(0), self.r(1), self.rm(i, 2));
                if self.f.way == BEFORE_AVX && x != d && i.vop.commutes_for_numbers() {
                    match y {
                        Rm::R(r) if r == d => (x, y) = (d, Rm::R(x)),
                        Rm::M(m) if i.vop.wants_alignment() && !self.asm.is_aligned(m) => {
                            self.asm.v2(vop::VMOVUPS, l, d, m);
                            (x, y) = (d, Rm::R(x));
                        }
                        _ => {}
                    }
                }
                if i.has(MInst::HAS_IMM) { self.asm.v3i(i.vop, l, d, x, y, i.imm as u8) } else { self.asm.v3(i.vop, l, d, x, y) }
            }
            V4 if ops[0].con == Con::Tied => {
                self.tied(i);
                assert!(self.r(3) == Reg::v(0));
                self.asm.blend_by_first(i.vop, self.r(0), self.operand(2));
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
            TwiceTheHalf => {
                self.tied(i);
                let (d, half, odd, x) = (self.r(0), self.r(1), self.r(2), self.r(4));
                let done = self.asm.label();
                self.asm.test(Sz::Q, x, x);
                self.asm.jcc(Cond::Ns, done);
                self.asm.mov(Sz::Q, half, x);
                self.asm.shift_imm(Shift::Shr, Sz::Q, half, 1);
                self.asm.mov(Sz::D, odd, x);
                self.asm.alu_imm(asm::Alu::And, Sz::D, odd, 1);
                self.asm.alu(asm::Alu::Or, Sz::Q, half, odd);
                self.asm.v3(vop::VCVTSI2SS.wide(), L::X, d, d, half);
                self.asm.v3(vop::VADDSS, L::X, d, d, d);
                self.asm.bind(done);
            }
            Fma => self.fma(i, l),
            Op::VShift => {
                let s = asm::VShift::ALL.into_iter().find(|s| *s as u8 == i.sub).unwrap();
                if ops[0].con == Con::Tied {
                    self.tied(i);
                }
                self.asm.v_shift(s, l, self.r(0), self.r(1), i.imm as u8);
            }
            VTernary => {
                self.tied(i);
                let (d, x, y) = (self.r(0), self.r(2), self.operand(3));
                if i.has(MInst::HAS_IMM) { self.asm.v3i(i.vop, l, d, x, y, i.imm as u8) } else { self.asm.v3(i.vop, l, d, x, y) }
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
                self.leave_dream(i);
                let id = self.f.calls[i.imm as usize].target.unwrap();
                self.callees.push(id);
                if self.f.calls[i.imm as usize].through_slot { self.asm.call_import(id) } else { self.asm.call(Sym::Func(id)) }
            }
            CallInd => {
                self.leave_program(i.imm);
                let skipped = self.load_tail(i);
                let t = self.rm_tail(i, skipped);
                self.leave_dream(i);
                self.asm.call_rm(t);
            }
            TailCall | TailCallInd => {
                let size = if i.has(MInst::HAS_MEM) { 0 } else { i.disp };
                for o in (0..size).step_by(16) {
                    self.asm.v2(vop::VMOVUPS, L::X, COPY_TEMP, Mem::base(Reg::RSP, o));
                    let to = self.incoming(o as u32);
                    self.asm.v_st(vop::VMOVUPS_ST, L::X, Mem::base(Reg::RSP, to), COPY_TEMP);
                }
                let through = i.has(MInst::HAS_MEM).then(|| self.mem(i));
                self.epilogue(false);
                match self.f.calls[i.imm as usize].target {
                    Some(id) => {
                        self.callees.push(id);
                        if self.f.calls[i.imm as usize].through_slot { self.asm.jmp_rm(Mem::sym(Sym::Func(id), 0)) } else { self.asm.jmp_sym(Sym::Func(id)) }
                    }
                    None => {
                        self.leave_program(i.imm);
                        match through {
                            Some(m) => self.asm.jmp_rm(m),
                            None => self.asm.jmp_rm(Reg::RAX),
                        }
                    }
                }
                self.asm.height(Height::BODY);
            }
            Syscall if i.imm == 2 => self.asm.syscall_with_last_on_stack(Reg::RCX),
            Syscall => self.asm.syscall(),
            Machine | MachineOnStack => {
                if self.f.opnds(i).first().is_some_and(|o| o.con == Con::Tied) {
                    self.tied(i);
                }
                let code = self.machine(i);
                let moves_stack = self.f.machined[i.imm as usize].template.stack > 0;
                self.asm.height(if moves_stack { Height::UNKNOWN } else { Height::BODY });
                self.asm.bytes(&code);
                self.asm.height(Height::BODY);
            }
            Privileged => {
                self.extra_stack = self.extra_stack.max(8);
                self.asm.height(Height::UNKNOWN);
                self.asm.privileged(PrivilegedOp::ALL[i.sub as usize], i.imm as u32);
                self.asm.height(Height::BODY);
            }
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
            Pause => self.asm.pause(),
            RepMovs => self.asm.rep_movs(sz),
            RepStos => self.asm.rep_stos(sz),
            SwitchStack => {
                self.extra_stack = self.extra_stack.max(8 + 8 * X64::SAVE_ORDER.len() as u32 + self.asm.bytes_of_stack_limits());
                let resume = self.asm.label();
                self.asm.lea(Sz::Q, Reg::RAX, Mem::label(resume));
                self.asm.push(Reg::RAX);
                self.asm.height(Height::below(8));
                for (k, r) in X64::SAVE_ORDER.iter().enumerate() {
                    self.asm.push(Reg(r.0));
                    self.asm.height(Height::below(16 + 8 * k as u32));
                }
                self.asm.save_limits_of_stack();
                self.asm.mov_store(Sz::Q, Mem::base(Reg::RSI, 0), Reg::RSP);
                if i.sub == 1 {
                    self.asm.set_thread_ptr(Reg::RCX, Reg::RAX);
                }
                self.asm.mov(Sz::Q, Reg::RSP, Reg::RDX);
                self.asm.height(Height::UNKNOWN);
                self.asm.restore_limits_of_stack();
                for r in X64::SAVE_ORDER.iter().rev() {
                    self.asm.pop(Reg(r.0));
                }
                self.asm.pop(Reg::RCX);
                self.asm.mov(Sz::Q, Reg::RAX, Reg::RDI);
                self.asm.jmp_rm(Reg::RCX);
                self.asm.bind(resume);
                self.asm.height(Height::BODY);
            }
            ThreadPtr => {
                let r = self.r(0);
                self.asm.thread_ptr(r);
            }
            BlackBox => {
                self.tied(i);
            }
            Ret => {
                let clears = self.f.upper_halves == UpperHalves::Cleared || self.f.upper_halves == UpperHalves::ClearedAfterCalls && self.framed;
                if clears && i.imm == 0 {
                    self.clear_upper_halves();
                }
                let cleared = self.epilogue(i.sub == 3);
                if self.f.own_stack {
                    self.asm.pop(Reg::RSP);
                    self.asm.height(Height::CALLER);
                }
                match i.sub {
                    1 if !cleared => self.asm.clc(),
                    2 => self.asm.stc(),
                    _ => {}
                }
                self.asm.ret();
                self.asm.height(Height::BODY);
            }
            Trap => {
                let (code, span) = self.f.traps[i.imm as usize];
                self.asm.trap(code, span);
            }
            Unreachable => self.asm.ud2(),
        }
    }
    fn branch(&mut self, last: &MInst, t: u32, e: u32, next: Option<u32>) {
        let c = last.sub;
        if c == cc::NE_UNO || c == cc::EQ_ORD {
            let (t, e) = if c == cc::NE_UNO { (t, e) } else { (e, t) };
            self.branch_if(Cond::Ne, t);
            if next == Some(t) {
                self.branch_if(Cond::Np, e);
            } else {
                self.branch_if(Cond::P, t);
                self.jump(e, next);
            }
            return;
        }
        if next == Some(t) {
            self.branch_if(cond(c).negate(), e);
        } else {
            self.branch_if(cond(c), t);
            self.jump(e, next);
        }
    }
    fn jump_elsewhere(&mut self, id: FuncId) {
        self.callees.push(id);
        self.asm.jmp_sym(Sym::Func(id));
    }

    fn table(&mut self, x: crate::mir::Reg, targets: Vec<Label>) -> u32 {
        let table = self.asm.jump_table(targets);
        self.table_again(x, table);
        table
    }
    fn jump_from(&mut self, _: crate::mir::Reg, _: crate::mir::Reg) {
        unreachable!("tables have no addresses of their own")
    }
    fn lay_table(&mut self, _: Label, _: Vec<Label>) {
        unreachable!("tables have no addresses of their own")
    }
    fn table_again(&mut self, x: crate::mir::Reg, table: u32) -> bool {
        self.asm.jmp_rm(Mem::index(Reg(x.0), 8, 0).linked_rodata(table));
        true
    }
    fn finish(&mut self) -> Code {
        let mut c = self.asm.finish(true);
        constants::settle(&mut c, &self.f.rodata, &self.notes);
        let short = c.bytes.len() <= SHORT;
        c.align_log2 = c.align_log2.max(if self.small { 1 } else if short { 5 } else { 4 });
        c
    }
}

impl Emitter<'_> {
    fn branch_if(&mut self, c: Cond, n: u32) {
        match self.elsewhere[n as usize] {
            Some(id) => {
                self.callees.push(id);
                self.asm.jcc_sym(c, Sym::Func(id));
            }
            None => self.asm.jcc(c, self.label(n)),
        }
    }
    fn save_vectors(&mut self) {
        for &(r, at) in &self.frame.saved_vectors {
            self.asm.v_st(vop::VMOVAPS_ST, L::X, Mem::base(Reg::RSP, at as i32), Reg(r.0));
        }
    }
    fn epilogue(&mut self, keep_flags: bool) -> bool {
        if !self.framed {
            return false;
        }
        for &(r, at) in &self.frame.saved_vectors {
            self.asm.v2(vop::VMOVAPS, L::X, Reg(r.0), Mem::base(Reg::RSP, at as i32));
        }
        let n = self.frame.size as i32;
        if n > 0 {
            if keep_flags {
                self.asm.lea(Sz::Q, Reg::RSP, Mem::base(Reg::RSP, n));
            } else {
                self.asm.alu_imm(Alu::Add, Sz::Q, Reg::RSP, n);
            }
            self.asm.height(Height::from_caller(8 + 8 * self.frame.saved.len() as u32));
        }
        for k in (0..self.frame.saved.len()).rev() {
            self.asm.pop(Reg(self.frame.saved[k].0));
            self.asm.height(Height::from_caller(8 + 8 * k as u32));
        }
        n > 0 && !keep_flags
    }
    fn leave_dream(&mut self, i: &MInst) {
        if self.f.calls[i.imm as usize].enters_c && self.f.upper_halves != UpperHalves::NeverUsed {
            self.clear_upper_halves();
        }
    }
    fn clear_upper_halves(&mut self) {
        self.asm.vzeroupper();
        self.also_changed = self.also_changed.union(X64::LOST_ENTERING_C);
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
                Remat::Rodata { off, .. } => {
                    self.notes.needs_whole(&self.f.rodata, off);
                    Mem::rodata(off)
                }
                r => panic!("{r:?} has no address"),
            },
            l => panic!("{l:?} is not in memory"),
        }
    }

    fn copy(&mut self, class: Class, bytes: u8, d: Reg, s: Reg) {
        match class {
            Class::Gpr => self.asm.mov(Sz::Q, d, s),
            Class::Vec => self.asm.vmov(vlen(bytes), d, s),
            Class::Mask => self.asm.v2(vop::KMOVQ, L::X, d, s),
        }
    }
    fn fill(&mut self, d: Reg, m: Mem, bytes: u8, class: Class) {
        if class == Class::Gpr {
            return self.asm.mov(Sz::Q, d, m);
        }
        if class == Class::Mask {
            return self.asm.v2(vop::KMOVQ, L::X, d, m);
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
            Remat::Ones if d.is_high() || bytes > 32 => {
                if self.cpu.reads_result.ones {
                    self.asm.v3(vop::VXORPS, L::X, d, d, d);
                }
                self.asm.v3i(vop::VPTERNLOGD, vlen(bytes), d, d, d, 0xff)
            }
            Remat::Ones => self.asm.v3(vop::VPCMPEQD, vlen(bytes), d, d, d),
            Remat::Lanes(n) => {
                let o = match n {
                    0 => vop::KXORQ,
                    8 => vop::KXNORB,
                    16 => vop::KXNORW,
                    32 => vop::KXNORD,
                    _ => vop::KXNORQ,
                };
                self.asm.v3(o, L::Y, d, d, d);
            }
            Remat::Rodata { off, load } => {
                let n = match load {
                    ConstLoad::Full => bytes,
                    ConstLoad::Scalar32 => 4,
                    ConstLoad::Scalar64 => 8,
                    ConstLoad::Mask => return self.fill(d, Mem::rodata(off), 8, Class::Mask),
                    ConstLoad::Lanes(_) => unreachable!("vectors are no class of their own"),
                };
                let apart = load == ConstLoad::Full && self.asm.before_avx.is_none();
                match constants::load_for_all(&self.f.rodata, off, n).filter(|_| apart) {
                    Some(o) => self.asm.v2(o, vlen(n), d, Mem::rodata(off)),
                    None => {
                        self.notes.needs_whole(&self.f.rodata, off);
                        self.fill(d, Mem::rodata(off), n, Class::Vec);
                    }
                }
            }
            Remat::Global(g, o) => self.asm.mov_addr(d, RelocTarget::Sym(Sym::Global(g)), o as i64),
            Remat::Func(g) => self.asm.mov_addr(d, RelocTarget::Sym(Sym::Func(g)), 0),
            Remat::Import(g) => self.asm.mov(Sz::Q, d, Mem::sym(Sym::Func(g), 0)),
            Remat::Table(_) => unreachable!("tables have no addresses of their own"),
            Remat::Slot(s, o) => {
                let o = self.frame.slots[s as usize].unwrap() as i32 + o;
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
            Remat::Lanes(n) => {
                let ones = u64::MAX.checked_shr(64 - n as u32).unwrap_or(0);
                self.asm.mov_store_imm(Sz::D, m, ones as i32);
                self.asm.mov_store_imm(Sz::D, m.offset(4), (ones >> 32) as i32);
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
                self.extra_stack = self.extra_stack.max(8);
                self.asm.push(t);
                self.asm.height(Height::below(8));
                self.materialize_pushed(t, k);
                self.asm.mov_store(Sz::Q, m.offset(8), t);
                self.asm.pop(t);
                self.asm.height(Height::BODY);
            }
        }
    }
    fn materialize_pushed(&mut self, t: Reg, k: u32) {
        match self.f.remats[k as usize] {
            Remat::Table(_) => unreachable!("tables have no addresses of their own"),
            Remat::Slot(s, o) => {
                let o = self.frame.slots[s as usize].unwrap() as i32 + o + 8;
                self.asm.lea(Sz::Q, t, Mem::base(Reg::RSP, o));
            }
            _ => self.materialize(t, k, 8, true),
        }
    }

    fn r(&self, k: usize) -> Reg {
        match self.loc[k] {
            Loc::Reg(r) => Reg(r.0),
            l => panic!("operand {k} is in {l:?}, not in a register"),
        }
    }
    fn operand(&self, k: usize) -> Rm {
        match self.loc[k] {
            Loc::Reg(r) => Rm::R(Reg(r.0)),
            l => match (l, self.notes.each) {
                (Loc::Remat(k), Some(lane)) if let Remat::Rodata { off, .. } = self.f.remats[k as usize] => {
                    self.notes.needs(&self.f.rodata, off, lane);
                    Rm::M(Mem::rodata(off).to_each_lane())
                }
                _ => Rm::M(self.slot_mem(l)),
            },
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
            (None, Some(x)) if i.mscale == 1 => Mem::base(x, disp),
            (None, Some(x)) => Mem::index(x, i.mscale, disp),
            (None, None) => Mem::abs(disp),
        };
        let stack = |at: i32| {
            debug_assert!(base.is_none());
            build(Some(Reg::RSP), at + i.disp)
        };
        let m = match i.msym {
            MSym::None => build(base, i.disp),
            MSym::Slot => stack(self.frame.slots[i.mtarget as usize].unwrap() as i32),
            MSym::Out => stack(0),
            MSym::Global if base.is_none() && index.is_none() => Mem::sym(Sym::Global(GlobalId(i.mtarget)), i.disp),
            MSym::Global => build(base, i.disp).linked_sym(Sym::Global(GlobalId(i.mtarget))),
        };
        if i.has(MInst::EACH) { m.to_each_lane() } else { m }
    }
    fn rm(&self, i: &MInst, k: usize) -> Rm {
        if i.has(MInst::HAS_MEM) { Rm::M(self.mem(i)) } else { self.operand(k) }
    }

    fn fresh(&mut self, reads_result: bool, s: Rm) -> Reg {
        let d = self.r(0);
        let needed = match s {
            Rm::R(s) => s == d,
            Rm::M(m) => m.uses(d),
        };
        if reads_result && !needed {
            self.asm.zero(d);
        }
        d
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

    fn rm_tail(&self, i: &MInst, skip: usize) -> Rm {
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
        let sz = size(i);
        if i.msym == MSym::Global && i.mbase == NO_OPND && i.mindex == NO_OPND {
            return self.asm.mov_addr(d, RelocTarget::Sym(Sym::Global(GlobalId(i.mtarget))), i.disp as i64);
        }
        if i.msym == MSym::None && i.disp == 0 && i.mscale == 1 && i.mbase != NO_OPND && i.mindex != NO_OPND && !self.flags_stay() {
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

    fn masking(&self, i: &MInst) -> Masking {
        match i.mmask {
            NO_OPND => Masking::NONE,
            k => Masking { k: self.r(k as usize).enc(), zero: i.has(MInst::ZERO) },
        }
    }
    fn masked(&mut self, i: &MInst, l: L) {
        if i.ndefs == 1 && self.f.opnds(i)[0].con == Con::Tied {
            self.tied(i);
        }
        let how = self.masking(i);
        let imm = i.has(MInst::HAS_IMM).then_some(i.imm as u8);
        match i.op {
            Op::V2 => self.asm.v_masked(i.vop, l, Rm::R(self.r(0)), None, self.rm(i, 1), imm, how),
            Op::V3 => self.asm.v_masked(i.vop, l, Rm::R(self.r(0)), Some(self.r(1)), self.rm(i, 2), imm, how),
            Op::VTernary => self.asm.v_masked(i.vop, l, Rm::R(self.r(0)), Some(self.r(2)), self.operand(3), imm, how),
            Op::VShift => {
                let s = asm::VShift::ALL.into_iter().find(|s| *s as u8 == i.sub).unwrap();
                self.asm.v_shift_masked(s, l, self.r(0), self.r(1), i.imm as u8, how);
            }
            _ if i.ndefs == 1 => self.asm.v_masked(i.vop, l, Rm::R(self.r(0)), None, Rm::R(self.r(1)), imm, how),
            _ => self.asm.v_masked(i.vop, l, Rm::M(self.mem(i)), None, Rm::R(self.r(0)), imm, how),
        }
    }

    fn fma_op(&mut self, how: Masking, o: Vop, l: L, d: Reg, x: Reg, y: Rm) {
        if how == Masking::NONE { self.asm.v3(o, l, d, x, y) } else { self.asm.v_masked(o, l, Rm::R(d), Some(x), y, None, how) }
    }
    fn fma(&mut self, i: &MInst, l: L) {
        if i.mmask != NO_OPND && !i.has(MInst::ZERO) {
            self.tied(i);
        }
        let how = self.masking(i);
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
            return self.fma_op(how, op(f231), l, d, x, y);
        }
        for (x, y) in [(a, b), (b, a)] {
            if reg(x) == me {
                return match (reg(c), reg(y)) {
                    (Some(c), None) => self.fma_op(how, op(f132), l, d, c, y),
                    (_, Some(y)) => self.fma_op(how, op(f213), l, d, y, c),
                    (None, None) => unreachable!("two memory operands"),
                };
            }
        }
        if let Some(r) = reg(c) {
            self.asm.vmov(l, d, r);
            let (x, y) = if let Some(x) = reg(a) { (x, b) } else { (reg(b).unwrap(), a) };
            self.fma_op(how, op(f231), l, d, x, y);
        } else {
            self.asm.vmov(l, d, reg(a).unwrap());
            self.fma_op(how, op(f213), l, d, reg(b).unwrap(), c);
        }
    }
}
