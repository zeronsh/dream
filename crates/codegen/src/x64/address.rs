use super::wide::{mask_values, unclean_masks};
use super::{MInst, Op, X64};
use crate::isel::{Am, Isel, Jump, Select, Src, Sum, near};
use crate::mir::*;
use dream_base::BitSet;
use dream_cpu::{Kind, Width};
use dream_ir::*;
use dream_x64::Shift;
use dream_x64::asm::Cond;

fn reaches(offset: i32) -> bool {
    offset.unsigned_abs() < 1 << 30
}

impl Select<X64> for Isel<'_, X64> {
    const SPLITS: bool = true;
    fn mask_values(f: &Function) -> BitSet {
        mask_values(f)
    }
    fn unclean_masks(f: &Function, masks: &BitSet) -> BitSet {
        unclean_masks(f, masks)
    }
    fn mask_params(&mut self, b: Block) {
        self.convert_params(b)
    }
    fn mask_of(&mut self, v: Value) -> VReg {
        self.mask(v)
    }
    fn inst(&mut self, i: InstId) {
        self.instruction(i);
    }
    fn jump_on(&mut self, v: Value, pinned: bool) -> Jump {
        let selects = if pinned { vec![] } else { self.sink_selects(v) };
        let c = self.cond(v);
        for s in selects {
            self.select_by(c, s);
        }
        match c {
            cc::TRUE => Jump::Always(true),
            cc::FALSE => Jump::Always(false),
            cc::EQ_ORD => {
                self.jcc(cc::NE_UNO);
                Jump::Unless
            }
            _ => {
                self.jcc(c);
                Jump::If
            }
        }
    }
    fn jump_failed(&mut self, _: Option<VReg>) {
        self.jcc(Cond::B as u8);
    }
    fn jump_compared(&mut self, x: VReg, size: u8, k: Cc, c: i64) {
        self.cmp_imm(x, size, c);
        self.jcc(Cond::of(k) as u8);
    }
    fn jump_bit(&mut self, mask: u64, y: VReg) {
        let m = self.int(mask as i64);
        self.push(MInst::new(Op::Bt, 8), &[], &[Opnd::reg(m), Opnd::reg(y)]);
        self.jcc(Cond::B as u8);
    }
    fn switch_key(&mut self, v: Value, size: u8, x: VReg) {
        if self.ty(v) == Type::I8 {
            let s = self.rm(v);
            return self.movzx(1, x, s);
        }
        self.sext_to(v, size, x);
    }
    fn is_clean(&self, v: Value, size: u8) -> bool {
        size != 4 || self.ty(v).bytes() < 4 || self.upper_zero(v)
    }
    fn less(&mut self, size: u8, clean: bool, d: VReg, x: VReg, lo: i64) {
        match i32::try_from(lo.wrapping_neg()) {
            Ok(0) if !clean => self.mov32(d, x),
            Ok(0) => self.copy(d, x),
            Ok(c) => self.add_imm(size, d, x, c),
            Err(_) => {
                let k = self.int(lo.wrapping_neg());
                self.push(MInst::new(Op::Add, size), &[Opnd::reg(d)], &[Opnd::reg(x), Opnd::reg(k)]);
            }
        }
    }
    fn store_out(&mut self, v: VReg, at: u32, _: Option<Type>) {
        let am = Am { sym: MSym::Out, disp: at as i32, ..Am::NONE };
        let bytes = self.out.vregs[v].bytes;
        if self.out.class(v) == Class::Gpr {
            self.push_mem(MInst { flags: MInst::WRITES | MInst::EFFECT, ..MInst::new(Op::Store, 8) }, &[], &[Opnd::reg(v)], am);
        } else {
            self.vstore_bytes(v, bytes, am);
        }
    }
    fn callee(&mut self, v: Value, in_memory: bool) -> Src {
        if in_memory { self.rm(v) } else { Src::R(self.reg(v)) }
    }
    fn load_callee(&mut self, d: VReg, am: Am) {
        self.push_mem(MInst { flags: MInst::READS, ..MInst::new(Op::Load, 8) }, &[Opnd::reg(d)], &[], am);
    }
}

impl Isel<'_, X64> {
    fn jcc(&mut self, c: u8) {
        self.push(MInst { sub: c, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
    }
    pub fn rm(&mut self, v: Value) -> Src {
        match self.fold_load(v) {
            Some(am) => Src::M(am),
            None => Src::R(self.reg(v)),
        }
    }

    pub fn rm_sized(&mut self, v: Value, size: u8) -> Src {
        if self.ty(v).bytes() == size as u32 { self.rm(v) } else { Src::R(self.reg(v)) }
    }

    pub fn rmi_sized(&mut self, v: Value, size: u8) -> Src {
        match self.imm32(v) {
            Some(c) => Src::I(c),
            None => self.rm_sized(v, size),
        }
    }

    pub fn amode(&mut self, p: Value, off: i32) -> Am {
        if !reaches(off) {
            return self.plain(p, off);
        }
        let mut am = Am { disp: off, ..Am::NONE };
        let mut v = p;
        loop {
            if let Some(Sum { base, index, scale, disp }) = self.folded_sum(v) {
                let Some(d) = am.disp.checked_add(disp).filter(|d| reaches(*d)) else { break };
                if index.is_none() {
                    am.disp = d;
                    v = base;
                    continue;
                }
                if am.index.is_some() {
                    break;
                }
                am.disp = d;
                self.scaled_index(&mut am, index, scale);
                v = base;
                continue;
            }
            match self.def(v) {
                Some(Inst::SlotAddr(s, o)) if self.f.slots[s].align_log2 <= 4 => {
                    let Some(d) = am.disp.checked_add(o).filter(|d| near(*d)) else { break };
                    am.disp = d;
                    am.sym = MSym::Slot;
                    am.target = s.0;
                    return am;
                }
                Some(Inst::GlobalAddr(g, o)) if am.index.is_none() || !self.lies_anywhere() => {
                    let Some(d) = am.disp.checked_add(o).filter(|d| near(*d)) else { break };
                    am.disp = d;
                    am.sym = MSym::Global;
                    am.target = g.0;
                    return am;
                }
                Some(Inst::Cast(CastOp::IntToPtr, _, x)) if self.iconst(x).is_none() => v = x,
                Some(Inst::Cast(CastOp::PtrToInt, _, x)) if !self.needed(v) && self.ty(v) == Type::I64 => v = x,
                _ => break,
            }
        }
        am.base = Some(self.reg(v));
        am
    }

    fn lies_anywhere(&self) -> bool {
        self.cx.target.lies_anywhere()
    }
    fn plain(&mut self, p: Value, off: i32) -> Am {
        let b = self.reg(p);
        if reaches(off) {
            return Am::base(b, off);
        }
        let t = self.gpr();
        self.lea(8, t, Am::base(b, off));
        Am::base(t, 0)
    }

    pub fn amode_indexed(&mut self, base: Value, index: Value, scale: u32, disp: i32) -> Am {
        let mut am = self.amode(base, disp);
        if am.index.is_some() || am.sym == MSym::Global && self.lies_anywhere() {
            am = self.plain(base, disp);
        }
        self.scaled_index(&mut am, index, scale);
        am
    }

    fn scaled_index(&mut self, am: &mut Am, mut idx: Value, scale: u32) {
        let mut scale = scale as u64;
        let symbolic = am.sym != MSym::None;
        let displace = |c: i64, scale: u64, from: i32| {
            let d = c.checked_mul(scale as i64)?.checked_add(from as i64)?;
            i32::try_from(d).ok().filter(|d| if symbolic { near(*d) } else { reaches(*d) })
        };
        loop {
            match self.def(idx) {
                Some(Inst::Iconst(_, c)) => {
                    if let Some(d) = displace(c, scale, am.disp) {
                        am.disp = d;
                        return;
                    }
                }
                Some(Inst::Bin(BinOp::Add, a, b)) if self.single(idx) && !self.needed(idx) => {
                    if let Some(d) = self.iconst(b).and_then(|c| displace(c, scale, am.disp)) {
                        am.disp = d;
                        idx = a;
                        continue;
                    }
                }
                Some(Inst::Bin(BinOp::Shl, a, b)) if !self.needed(idx) => {
                    if let Some(k) = self.iconst(b).filter(|k| (0..=3).contains(k) && scale << k <= 8) {
                        scale <<= k;
                        idx = a;
                        continue;
                    }
                }
                _ => {}
            }
            break;
        }
        let r = self.index_reg(idx);
        if matches!(scale, 1 | 2 | 4 | 8) {
            am.index = Some(r);
            am.scale = scale as u8;
            return;
        }
        for m in [3u64, 5, 9] {
            if scale % m == 0 && matches!(scale / m, 1 | 2 | 4 | 8) {
                let t = self.gpr();
                self.lea(8, t, Am { base: Some(r), index: Some(r), scale: (m - 1) as u8, ..Am::NONE });
                am.index = Some(t);
                am.scale = (scale / m) as u8;
                return;
            }
        }
        let t = self.gpr();
        if scale.is_power_of_two() {
            self.shift_imm(Shift::Shl, 8, t, r, scale.trailing_zeros() as u8);
        } else if let Ok(c) = i32::try_from(scale) {
            self.imul_imm(8, t, Src::R(r), c);
        } else {
            let c = self.int(scale as i64);
            self.push(MInst::new(Op::Imul, 8), &[Opnd::tied(t, 3)], &[Opnd::reg(r), Opnd::reg(c)]);
        }
        am.index = Some(t);
    }

    fn index_reg(&mut self, idx: Value) -> VReg {
        if let Some(Inst::Cast(CastOp::Zext, _, x)) = self.def(idx)
            && !self.needed(idx)
            && self.upper_zero(x)
        {
            return self.reg(x);
        }
        self.reg(idx)
    }

    pub fn upper_zero(&self, v: Value) -> bool {
        let ty = self.ty(v);
        let Some(op) = self.def(v) else { return self.zeroed.contains(v.0 as usize) };
        if ty == Type::I32 {
            return match op {
                Inst::Bin(..) | Inst::Load(..) | Inst::Select(..) | Inst::Iconst(..) | Inst::Ck(..) | Inst::Ovf(..) | Inst::Un(..) => true,
                Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::FpToSi | CastOp::FpToUi, ..) => true,
                _ => false,
            };
        }
        match op {
            Inst::Load(..) => !ty.is_vector() && ty != Type::I64,
            Inst::Cmp(..) | Inst::Fcmp(..) => ty == Type::B1,
            Inst::Ovf(..) | Inst::Carry(..) => matches!(self.f.values[v].def, Def::Inst(_, 1)),
            Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor, x, y) if ty == Type::B1 => self.upper_zero(x) && self.upper_zero(y),
            Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::URem, ..) => matches!(ty, Type::I8 | Type::I16),
            Inst::Bin(BinOp::And, x, y) => matches!(ty, Type::I8 | Type::I16) && (self.upper_zero(y) || self.upper_zero(x)),
            Inst::Iconst(_, c) => c >= 0,
            _ => false,
        }
    }

    pub fn lea(&mut self, size: u8, d: VReg, am: Am) {
        let cpu = self.cx.cpu;
        let slow = cpu.latency(Kind::Lea, Width::B16) > 2 * cpu.latency(Kind::Lea2, Width::B16);
        if slow && am.sym == MSym::None && am.base.is_some() && am.index.is_some() && am.disp != 0 {
            let t = self.gpr();
            self.push_mem(MInst::new(Op::Lea, 8), &[Opnd::reg(t)], &[], Am { disp: 0, ..am });
            return self.push_mem(MInst::new(Op::Lea, size), &[Opnd::reg(d)], &[], Am::base(t, am.disp));
        }
        self.push_mem(MInst::new(Op::Lea, size), &[Opnd::reg(d)], &[], am);
    }

    pub fn shift_imm(&mut self, k: Shift, size: u8, d: VReg, s: VReg, n: u8) {
        let i = MInst { sub: k as u8, imm: n as i32, ..MInst::new(Op::ShiftImm, size) };
        self.push(i, &[Opnd::tied(d, 1)], &[Opnd::reg(s)]);
    }

    pub fn imul_imm(&mut self, size: u8, d: VReg, s: Src, c: i32) {
        self.push_rm(MInst { imm: c, ..MInst::new(Op::ImulImm, size) }, &[Opnd::reg(d)], &[], s);
    }

    pub fn add_imm(&mut self, size: u8, d: VReg, s: VReg, c: i32) {
        self.push(MInst { imm: c, flags: MInst::HAS_IMM, ..MInst::new(Op::AddImm, size) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
    }

    pub fn fold_load(&mut self, v: Value) -> Option<Am> {
        let (i, p, off) = self.load_source(v)?;
        self.done.insert(i.0 as usize);
        let m = self.memory_of(i);
        Some(self.amode(p, off).within(m))
    }
    pub fn fold_part_of_load(&mut self, v: Value, from: i64, bytes: u8) -> Option<Am> {
        if from % 8 != 0 || from / 8 + bytes as i64 > self.ty(v).bytes() as i64 {
            return None;
        }
        let (i, p, off) = self.load_source(v)?;
        let off = off.checked_add(from as i32 / 8)?;
        self.done.insert(i.0 as usize);
        let m = self.memory_of(i);
        Some(self.amode(p, off).within(m))
    }
    pub fn moved_down(&self, v: Value) -> Option<(Value, i64)> {
        match self.def(v)? {
            Inst::Bin(BinOp::LShr, x, n) if self.single(v) && !self.needed(v) && self.ty(x).bytes() >= 4 => {
                let n = self.iconst(n).filter(|n| (1..self.ty(x).scalar_bits() as i64).contains(n))?;
                Some((x, n))
            }
            _ => None,
        }
    }

    pub fn cmp_imm(&mut self, x: VReg, size: u8, c: i64) {
        if c == 0 {
            self.push(MInst::new(Op::Test, size), &[], &[Opnd::reg(x), Opnd::reg(x)]);
        } else if let Ok(c) = i32::try_from(c) {
            self.push(MInst { imm: c, flags: MInst::HAS_IMM, ..MInst::new(Op::CmpImm, size) }, &[], &[Opnd::reg(x)]);
        } else {
            let k = self.int(c);
            self.push(MInst::new(Op::Cmp, size), &[], &[Opnd::reg(x), Opnd::reg(k)]);
        }
    }
}
