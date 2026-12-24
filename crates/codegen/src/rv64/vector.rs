use super::lanes::*;
use super::{*, MInst};
use crate::expand::b1_op;
use crate::isel::Am;
use crate::mir::*;
use dream_ir::*;
use dream_rv64::op::*;

const NOT_A_FRACTION: [u64; 2] = [0x4b00_0000, 0x4330_0000_0000_0000];
const ONE: [u64; 2] = [0x3f80_0000, 0x3ff0_0000_0000_0000];

#[derive(Clone, Copy)]
enum By {
    Lanes(VReg),
    Same(VReg),
    Number(i64),
}

struct Forms {
    lanes: V,
    same: Option<V>,
    number: Option<V>,
    unsigned: bool,
}
const fn forms(lanes: V, same: V) -> Forms {
    Forms { lanes, same: Some(same), number: None, unsigned: false }
}
const fn signed(lanes: V, same: V, number: V) -> Forms {
    Forms { lanes, same: Some(same), number: Some(number), unsigned: false }
}
const fn unsigned(lanes: V, same: V, number: V) -> Forms {
    Forms { lanes, same: Some(same), number: Some(number), unsigned: true }
}
const fn only(lanes: V) -> Forms {
    Forms { lanes, same: None, number: None, unsigned: false }
}

fn forms_of(o: BinOp) -> Option<Forms> {
    use BinOp::*;
    Some(match o {
        Add => signed(VADD_VV, VADD_VX, VADD_VI),
        Sub => forms(VSUB_VV, VSUB_VX),
        Mul => forms(VMUL_VV, VMUL_VX),
        And => signed(VAND_VV, VAND_VX, VAND_VI),
        Or => signed(VOR_VV, VOR_VX, VOR_VI),
        Xor => signed(VXOR_VV, VXOR_VX, VXOR_VI),
        AndNot => forms(VANDN_VV, VANDN_VX),
        Shl => unsigned(VSLL_VV, VSLL_VX, VSLL_VI),
        LShr => unsigned(VSRL_VV, VSRL_VX, VSRL_VI),
        AShr => unsigned(VSRA_VV, VSRA_VX, VSRA_VI),
        Rotl => forms(VROL_VV, VROL_VX),
        Rotr => forms(VROR_VV, VROR_VX),
        SMin => forms(VMIN_VV, VMIN_VX),
        SMax => forms(VMAX_VV, VMAX_VX),
        UMin => forms(VMINU_VV, VMINU_VX),
        UMax => forms(VMAXU_VV, VMAXU_VX),
        SAddSat => signed(VSADD_VV, VSADD_VX, VSADD_VI),
        UAddSat => signed(VSADDU_VV, VSADDU_VX, VSADDU_VI),
        SSubSat => forms(VSSUB_VV, VSSUB_VX),
        USubSat => forms(VSSUBU_VV, VSSUBU_VX),
        SMulHi => only(VMULH_VV),
        UMulHi => only(VMULHU_VV),
        UDiv => only(VDIVU_VV),
        SDiv => only(VDIV_VV),
        URem => only(VREMU_VV),
        SRem => only(VREM_VV),
        FAdd => forms(VFADD_VV, VFADD_VF),
        FSub => forms(VFSUB_VV, VFSUB_VF),
        FMul => forms(VFMUL_VV, VFMUL_VF),
        FDiv => forms(VFDIV_VV, VFDIV_VF),
        FCopysign => forms(VFSGNJ_VV, VFSGNJ_VF),
        FMin | FMax => return None,
    })
}
fn compared_by(k: Cc) -> Forms {
    match k {
        Cc::Eq => signed(VMSEQ_VV, VMSEQ_VX, VMSEQ_VI),
        Cc::Ne => signed(VMSNE_VV, VMSNE_VX, VMSNE_VI),
        Cc::Slt => forms(VMSLT_VV, VMSLT_VX),
        Cc::Ult => forms(VMSLTU_VV, VMSLTU_VX),
        Cc::Sle => signed(VMSLE_VV, VMSLE_VX, VMSLE_VI),
        Cc::Ule => signed(VMSLEU_VV, VMSLEU_VX, VMSLEU_VI),
        Cc::Sgt => signed(VMSLT_VV, VMSGT_VX, VMSGT_VI),
        Cc::Ugt => signed(VMSLTU_VV, VMSGTU_VX, VMSGTU_VI),
        Cc::Sge => only(VMSLE_VV),
        Cc::Uge => only(VMSLEU_VV),
    }
}

fn next_to(k: Cc, c: i64, bits: u32) -> Option<(Cc, i64)> {
    let least = -1i64 << (bits - 1);
    Some(match k {
        Cc::Slt if c != least => (Cc::Sle, c.wrapping_sub(1)),
        Cc::Sge if c != least => (Cc::Sgt, c.wrapping_sub(1)),
        Cc::Ult if c != 0 => (Cc::Ule, c.wrapping_sub(1)),
        Cc::Uge if c != 0 => (Cc::Ugt, c.wrapping_sub(1)),
        _ => return None,
    })
}

fn turned(k: Fcc) -> Fcc {
    match k {
        Fcc::Lt => Fcc::Gt,
        Fcc::Gt => Fcc::Lt,
        Fcc::Le => Fcc::Ge,
        Fcc::Ge => Fcc::Le,
        k => k,
    }
}

pub fn mask_values(f: &Function) -> dream_base::BitSet {
    let mut set = dream_base::BitSet::new(f.values.len());
    for b in f.blocks.iter() {
        for i in &b.insts {
            let node = &f.insts[*i];
            if !f.insts[*i].results().next().is_some_and(|r| f.ty(r).is_vector()) {
                continue;
            }
            let is = |v: Value| set.contains(v.0 as usize);
            let holds = match node.op {
                Inst::Cmp(..) | Inst::Fcmp(..) => true,
                Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor | BinOp::AndNot, a, b) => is(a) && is(b),
                Inst::Un(UnOp::Not, a) => is(a),
                Inst::Cast(CastOp::Sext | CastOp::Trunc, _, a) => is(a),
                _ => false,
            };
            if holds {
                set.insert(node.first.0 as usize);
            }
        }
    }
    set
}

impl Isel<'_, Rv64> {
    pub fn vector(&mut self) -> VReg {
        self.out.vreg(Class::Mask, self.chunk as u8)
    }
    fn small(&mut self) -> VReg {
        self.out.vreg(Class::Mask, 16)
    }
    fn is_mask(&self, v: Value) -> bool {
        self.masks.contains(v.0 as usize)
    }
    pub fn mask(&mut self, v: Value) -> VReg {
        let known = self.kmap[v.0 as usize];
        if known.is_some() {
            return known;
        }
        let r = self.small();
        self.kmap[v.0 as usize] = r;
        r
    }
    fn lanes_const(&mut self, data: &[u8]) -> VReg {
        self.vector_rodata(data)
    }
    fn mask_const(&mut self, bits: u64, lanes: u32) -> VReg {
        let whole = (0..64 / lanes.next_power_of_two()).fold(0, |m, k| m | bits << (k * lanes.next_power_of_two()));
        self.lanes_const(&(whole as u128 | (whole as u128) << 64).to_le_bytes())
    }
    fn zeros(&mut self) -> VReg {
        self.lanes_const(&[0; 64][..self.chunk as usize])
    }

    fn vector_op(&mut self, o: V, s: Shape, layout: i32, d: Opnd, uses: &[Opnd]) {
        self.push(MInst { vop: Code(o.0), disp: layout, sub: s.kind, imm: s.lanes, ..MInst::new(Op::Vector, 16) }, &[d], uses);
    }
    fn vvv(&mut self, o: V, s: Shape, d: VReg, x: VReg, y: VReg) {
        let y = if self.out.class(y) == Class::Mask { Opnd::reg(y) } else { self.or_zero(y) };
        self.vector_op(o, s, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(x), y]);
    }
    fn vv(&mut self, o: V, s: Shape, d: VReg, x: VReg) {
        self.vector_op(o, s, FIRST, Opnd::reg(d), &[Opnd::reg(x)]);
    }
    fn vvi(&mut self, o: V, s: Shape, d: VReg, x: VReg, c: i64) {
        self.vv(numbered_by(o, c), s, d, x);
    }
    fn apart(&mut self, o: V, s: Shape, d: VReg, x: VReg) {
        self.vector_op(o, s, FIRST, Opnd::reg(d), &[Opnd::reg(x).late()]);
    }
    fn over(&mut self, o: V, s: Shape, d: VReg, under: VReg, x: VReg, y: Opnd) {
        self.vector_op(o, s, ONTO, Opnd::tied(d, 1), &[Opnd::reg(under), Opnd::reg(x).late(), y]);
    }
    fn merge(&mut self, s: Shape, d: VReg, k: VReg, yes: VReg, no: VReg) {
        let k = Opnd::fixed(k, V0).late();
        self.vector_op(VMERGE_VVM, s, FIRST_SECOND_MASK, Opnd::reg(d), &[Opnd::reg(no), Opnd::reg(yes), k]);
    }
    fn merge_number(&mut self, s: Shape, d: VReg, k: VReg, yes: i64, no: VReg) {
        let k = Opnd::fixed(k, V0).late();
        self.vector_op(numbered_by(VMERGE_VIM, yes), s, FIRST_MASK, Opnd::reg(d), &[Opnd::reg(no), k]);
    }
    fn where_set(&mut self, o: V, s: Shape, layout: i32, d: VReg, under: VReg, k: VReg, uses: &[Opnd]) {
        let mut all = vec![Opnd::reg(under), Opnd::fixed(k, V0).late()];
        all.extend(uses.iter().map(|u| if u.v == under { *u } else { u.late() }));
        self.vector_op(o.masked(), s.keeping_others(), layout, Opnd::tied(d, 1), &all);
    }
    pub fn slid_down(&mut self, s: Shape, x: VReg, by: u32) -> VReg {
        if by == 0 {
            return x;
        }
        let t = self.vector();
        self.slide_down(s, t, x, by);
        t
    }
    fn slide_down(&mut self, s: Shape, d: VReg, x: VReg, by: u32) {
        if by < 32 {
            return self.vvi(VSLIDEDOWN_VI, s, d, x, by as i64);
        }
        let by = self.int(by as i64);
        self.vvv(VSLIDEDOWN_VX, s, d, x, by);
    }
    fn slide_up(&mut self, s: Shape, d: VReg, under: VReg, x: VReg, by: u32) {
        if by < 32 {
            return self.vector_op(numbered_by(VSLIDEUP_VI, by as i64), s, UNDER_FIRST, Opnd::tied(d, 1), &[Opnd::reg(under), Opnd::reg(x).late()]);
        }
        let by = self.int(by as i64);
        self.vector_op(VSLIDEUP_VX, s, UNDER_FIRST_SECOND, Opnd::tied(d, 1), &[Opnd::reg(under), Opnd::reg(x).late(), Opnd::reg(by)]);
    }

    fn splat_of(&self, v: Value) -> Option<Value> {
        match self.def(v) {
            Some(Inst::Splat(_, x)) if self.iconst(x).is_none() && !matches!(self.def(x), Some(Inst::Fconst(..))) => Some(x),
            _ => None,
        }
    }
    fn splat_const_float(&self, v: Value) -> Option<u64> {
        match self.def(v)? {
            Inst::Splat(_, x) => self.constant_bytes(x).map(u64::from_le_bytes),
            _ => self.splat_const(v).map(|c| c as u64),
        }
    }
    fn given(&mut self, v: Value, least: i64, most: i64) -> By {
        let ty = self.ty(v);
        if let Some(c) = self.splat_const(v).filter(|_| ty.is_int()) {
            let unused = 64 - ty.scalar_bits().max(8);
            let c = c << unused >> unused;
            return if (least..=most).contains(&c) { By::Number(c) } else { By::Same(self.int(c)) };
        }
        if ty.is_float()
            && let Some(c) = self.splat_const_float(v)
        {
            return By::Same(self.float_const(ty.scalar() == Type::F64, c));
        }
        if ty.scalar() != Type::B1
            && let Some(x) = self.splat_of(v)
        {
            return By::Same(self.reg(x));
        }
        By::Lanes(self.reg(v))
    }
    fn with(&mut self, f: &Forms, s: Shape, d: VReg, x: VReg, b: Value) {
        let (least, most) = match (f.number.is_some(), f.unsigned) {
            (true, false) => (-16, 15),
            (true, true) => (0, 31),
            _ => (1, 0),
        };
        let by = if f.same.is_some() { self.given(b, least, most) } else { By::Lanes(self.reg(b)) };
        match (by, f.same, f.number) {
            (By::Number(c), _, Some(o)) => self.vvi(o, s, d, x, c),
            (By::Same(y), Some(o), _) => self.vvv(o, s, d, x, y),
            (By::Lanes(y), ..) => self.vvv(f.lanes, s, d, x, y),
            _ => unreachable!(),
        }
    }

    pub fn wide_inst(&mut self, i: InstId) {
        let node = &self.f.insts[i];
        let r = node.first;
        let results: Vec<Value> = node.results().collect();
        if results.len() == 1 && self.is_mask(r) {
            let k = self.mask(r);
            self.mask_inst(k, node.op);
            if self.in_vector(r) {
                let d = self.reg(r);
                self.lanes_of_mask(self.ty(r), d, k);
            }
            return;
        }
        for v in &results {
            if self.in_mask(*v) {
                self.reg(*v);
            }
        }
        if !self.vector_inst(r, node.op) {
            self.instruction(i);
        }
        for v in results {
            self.mask_of_lanes(v);
        }
    }
    pub fn masks_of_params(&mut self, b: Block) {
        for k in 0..self.f.blocks[b].params.len() {
            let p = self.f.blocks[b].params[k];
            if self.in_mask(p) {
                self.reg(p);
            }
            self.mask_of_lanes(p);
        }
    }
    fn mask_of_lanes(&mut self, v: Value) {
        if !self.in_mask(v) || !self.in_vector(v) {
            return;
        }
        let (ty, x, k) = (self.ty(v), self.reg(v), self.mask(v));
        let s = shape(ty);
        if ty.scalar() == Type::B1 {
            return self.vvi(VMSNE_VI, s, k, x, 0);
        }
        let zero = self.int(0);
        self.vvv(VMSLT_VX, s, k, x, zero);
    }
    fn lanes_of_mask(&mut self, ty: Type, d: VReg, k: VReg) {
        let zeros = self.zeros();
        self.merge_number(shape(ty), d, k, if ty.scalar() == Type::B1 { 1 } else { -1 }, zeros);
    }

    fn mask_inst(&mut self, d: VReg, op: Inst) {
        match op {
            Inst::Cmp(k, a, b) => self.compare_lanes(d, k, a, b),
            Inst::Fcmp(k, a, b) => self.compare_floats(d, k, a, b),
            Inst::Bin(o, a, b) => {
                let s = shape(self.ty(a)).any_size();
                let (x, y) = (self.mask(a), self.mask(b));
                let o = match o {
                    BinOp::And => VMAND_MM,
                    BinOp::Or => VMOR_MM,
                    BinOp::Xor => VMXOR_MM,
                    _ => VMANDN_MM,
                };
                self.vvv(o, s, d, x, y);
            }
            Inst::Un(_, a) => {
                let (s, x) = (shape(self.ty(a)).any_size(), self.mask(a));
                self.vvv(VMNAND_MM, s, d, x, x);
            }
            Inst::Cast(_, _, a) => {
                let x = self.mask(a);
                self.copy(d, x);
            }
            _ => unreachable!(),
        }
    }
    fn compare_lanes(&mut self, d: VReg, k: Cc, a: Value, b: Value) {
        let ty = self.ty(a);
        let s = shape(ty);
        let bits = ty.scalar_bits().max(8);
        let k = if ty.scalar() == Type::B1 && matches!(k, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge) { k.swap().unsigned() } else { k };
        let (k, a, b) = if self.splat_const(a).is_some() || self.splat_of(a).is_some() && self.splat_const(b).is_none() { (k.swap(), b, a) } else { (k, a, b) };
        let signed = |c: i64| c << (64 - bits) >> (64 - bits);
        if let Some(c) = self.splat_const(b).map(signed)
            && let Some((k, c)) = next_to(k, c, bits)
        {
            let c = signed(c);
            let x = self.reg(a);
            let f = compared_by(k);
            if (-16..16).contains(&c) {
                return self.vvi(f.number.unwrap(), s, d, x, c);
            }
            let c = self.int(c);
            return self.vvv(f.same.unwrap(), s, d, x, c);
        }
        let x = self.reg(a);
        let same = self.splat_const(b).is_some() || ty.scalar() != Type::B1 && self.splat_of(b).is_some();
        if matches!(k, Cc::Sgt | Cc::Ugt) && !same || matches!(k, Cc::Sge | Cc::Uge) {
            let y = self.reg(b);
            return self.vvv(compared_by(k).lanes, s, d, y, x);
        }
        self.with(&compared_by(k), s, d, x, b);
    }
    fn compare_floats(&mut self, d: VReg, k: Fcc, a: Value, b: Value) {
        let s = shape(self.ty(a));
        if matches!(k, Fcc::Ord | Fcc::Uno) {
            let (x, y) = (self.reg(a), self.reg(b));
            let (each, both) = if k == Fcc::Ord { (VMFEQ_VV, VMAND_MM) } else { (VMFNE_VV, VMOR_MM) };
            if a == b {
                return self.vvv(each, s, d, x, x);
            }
            let (p, q) = (self.small(), self.small());
            self.vvv(each, s, p, x, x);
            self.vvv(each, s, q, y, y);
            return self.vvv(both, s.any_size(), d, p, q);
        }
        let same = if let Some(y) = self.splat_of(b) { Some((a, k, y)) } else { self.splat_of(a).map(|x| (b, turned(k), x)) };
        if let Some((a, k, y)) = same {
            let (x, y) = (self.reg(a), self.reg(y));
            let o = match k {
                Fcc::Eq => VMFEQ_VF,
                Fcc::Ne => VMFNE_VF,
                Fcc::Lt => VMFLT_VF,
                Fcc::Le => VMFLE_VF,
                Fcc::Gt => VMFGT_VF,
                _ => VMFGE_VF,
            };
            return self.vvv(o, s, d, x, y);
        }
        let (x, y) = (self.reg(a), self.reg(b));
        let (o, x, y) = match k {
            Fcc::Eq => (VMFEQ_VV, x, y),
            Fcc::Ne => (VMFNE_VV, x, y),
            Fcc::Lt => (VMFLT_VV, x, y),
            Fcc::Le => (VMFLE_VV, x, y),
            Fcc::Gt => (VMFLT_VV, y, x),
            _ => (VMFLE_VV, y, x),
        };
        self.vvv(o, s, d, x, y);
    }

    fn vector_inst(&mut self, r: Value, op: Inst) -> bool {
        let is_vector = |v: Value| self.ty(v).is_vector();
        match op {
            Inst::Vconst(..) => {}
            Inst::Splat(ty, a) => self.splat(r, ty, a),
            Inst::Extract(a, k) => self.extract(r, a, k as u32),
            Inst::Insert(a, b, k) => self.insert(r, a, b, k as u32),
            Inst::Shuffle(a, b, m) => self.shuffle(r, a, b, m),
            Inst::ShuffleBytes(a, b) => self.shuffle_bytes(r, a, b),
            Inst::Reduce(o, a) => self.reduce(r, o, a),
            Inst::Bin(o, a, b) if is_vector(a) => self.vector_bin(r, o, a, b),
            Inst::Bin(BinOp::FAdd | BinOp::FSub, ..) => return self.lanes_in_order(r, op),
            Inst::Un(UnOp::MoveMask, a) => self.move_mask(r, a),
            Inst::Un(o, a) if is_vector(a) => self.vector_un(r, o, a),
            Inst::Cast(o, to, a) if is_vector(a) || to.is_vector() => self.vector_cast(r, o, to, a),
            Inst::Select(k, a, b) if is_vector(k) => {
                let d = self.reg(r);
                self.choose_lanes(d, self.ty(r), k, a, b);
            }
            Inst::Fma(a, b, c) if is_vector(a) => self.vector_fma(r, a, b, c),
            Inst::Load(ty, p, off, m) if ty.is_vector() => {
                let am = self.amode(p, off, 1).within(m);
                let d = if self.needed(r) || self.uses[r.0 as usize] > 0 { self.reg(r) } else { self.vector() };
                self.load_vector(d, shape(ty), am);
            }
            Inst::Store(v, p, off, m) if is_vector(v) => {
                let ty = self.ty(v);
                let x = self.reg(v);
                let am = self.amode(p, off, 1).within(m);
                self.store_vector(x, shape(ty), am);
            }
            Inst::MaskLoad(ty, k, p, off, m) => {
                let s = shape(ty);
                let (d, k, zeros) = (self.reg(r), self.mask(k), self.zeros());
                let am = self.amode(p, off, 1).within(m);
                let i = MInst { vop: Code(load_lanes(s).masked().0), flags: MInst::READS, sub: s.keeping_others().kind, imm: s.exactly().lanes, ..MInst::new(Op::VLoad, 16) };
                self.push_mem(i, &[Opnd::tied(d, 1)], &[Opnd::reg(zeros), Opnd::fixed(k, V0).late()], am);
            }
            Inst::MaskStore(v, k, p, off, m) => {
                let s = shape(self.ty(v));
                let (x, k) = (self.reg(v), self.mask(k));
                let am = self.amode(p, off, 1).within(m);
                let i = MInst { vop: Code(store_lanes(s).masked().0), flags: MInst::WRITES, sub: s.kind, imm: s.exactly().lanes, ..MInst::new(Op::VStore, 16) };
                self.push_mem(i, &[], &[Opnd::reg(x), Opnd::fixed(k, V0)], am);
            }
            Inst::BlackBox(a) if is_vector(a) => {
                let (d, s) = (self.reg(r), self.reg(a));
                self.push(MInst { flags: MInst::EFFECT, ..MInst::new(Op::BlackBox, 16) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
            }
            Inst::Digest(o, ..) => unreachable!("{o:?} is no vector instruction of this processor"),
            Inst::Sha(o, ..) => unreachable!("{o:?} is no vector instruction of this processor"),
            _ => return false,
        }
        true
    }
    pub fn load_vector(&mut self, d: VReg, s: Shape, am: Am) {
        let i = MInst { vop: Code(load_lanes(s).0), flags: MInst::READS, sub: s.kind, imm: s.whole_or_exact().lanes, ..MInst::new(Op::VLoad, 16) };
        self.push_mem(i, &[Opnd::reg(d)], &[], am);
    }
    pub fn store_vector(&mut self, x: VReg, s: Shape, am: Am) {
        let i = MInst { vop: Code(store_lanes(s).0), flags: MInst::WRITES, sub: s.kind, imm: s.whole_or_exact().lanes, ..MInst::new(Op::VStore, 16) };
        self.push_mem(i, &[], &[Opnd::reg(x)], am);
    }

    fn choose_lanes(&mut self, d: VReg, ty: Type, k: Value, a: Value, b: Value) {
        let s = shape(ty);
        let k = self.mask(k);
        let no = self.reg(b);
        match self.given(a, -16, 15) {
            By::Number(c) => self.merge_number(s, d, k, c, no),
            By::Same(x) => {
                let o = if ty.is_float() { VFMERGE_VFM } else { VMERGE_VXM };
                let (x, k) = (self.or_zero(x), Opnd::fixed(k, V0).late());
                self.vector_op(o, s, FIRST_SECOND_MASK, Opnd::reg(d), &[Opnd::reg(no), x, k]);
            }
            By::Lanes(x) => self.merge(s, d, k, x, no),
        }
    }

    fn splat(&mut self, r: Value, ty: Type, a: Value) {
        let d = self.reg(r);
        if self.out.vregs[d].is_remat() {
            return;
        }
        let s = shape(ty);
        let x = self.reg(a);
        if self.ty(a).is_gpr() {
            let x = self.or_zero(x);
            self.vector_op(VMV_V_X, s, SECOND, Opnd::reg(d), &[x]);
        } else {
            self.vector_op(VFMV_V_F, s, SECOND, Opnd::reg(d), &[Opnd::reg(x)]);
        }
    }
    fn first_lane(&mut self, ty: Type, d: VReg, x: VReg) {
        let s = shape(ty).any_count();
        self.vv(if ty.scalar().is_gpr() { VMV_X_S } else { VFMV_F_S }, s, d, x);
    }
    fn extract(&mut self, r: Value, a: Value, lane: u32) {
        let ty = self.ty(a);
        let (d, x) = (self.reg(r), self.reg(a));
        let t = self.slid_down(shape(ty).of(1), x, lane);
        self.first_lane(ty, d, t);
    }
    fn put_first(&mut self, s: Shape, d: Opnd, under: Option<VReg>, x: VReg) {
        let o = if self.out.class(x) == Class::Gpr { VMV_S_X } else { VFMV_S_F };
        let x = self.or_zero(x);
        match under {
            Some(u) => self.vector_op(o, s, UNDER_SECOND, d, &[Opnd::reg(u), x]),
            None => self.vector_op(o, s, SECOND, d, &[x]),
        }
    }
    fn insert(&mut self, r: Value, a: Value, b: Value, lane: u32) {
        let ty = self.ty(r);
        let n = ty.lanes();
        let s = shape(ty);
        if lane == n - 1 && (self.loaded_in_steps(r, a, b) || self.built_of_scalars(r, a, b)) {
            return;
        }
        let (d, under, x) = (self.reg(r), self.reg(a), self.reg(b));
        if lane == 0 {
            return self.put_first(s.any_count().keeping_tail(), Opnd::tied(d, 1), Some(under), x);
        }
        let t = self.vector();
        self.put_first(s.any_count(), Opnd::reg(t), None, x);
        let to = s.of(lane + 1).exactly();
        self.slide_up(if lane + 1 == n { to } else { to.keeping_tail() }, d, under, t, lane);
    }
    fn loaded_in_steps(&mut self, r: Value, a: Value, b: Value) -> bool {
        let ty = self.ty(r);
        let source = |s: &Self, x: Value| {
            let (i, p, off) = s.load_source(x)?;
            if s.memory_of(i).has(Mem::VOLATILE) || !matches!(s.f.insts[i].op, Inst::Load(..)) {
                return None;
            }
            Some(match s.def(p) {
                Some(Inst::Addr { base, index, disp, .. }) if index.is_none() => (i, base, disp as i64 + off as i64),
                _ => (i, p, off as i64),
            })
        };
        let Some(last) = source(self, b) else { return false };
        let mut each = vec![last];
        let mut from = a;
        for lane in (0..ty.lanes() - 1).rev() {
            let x = match self.takes(from) {
                Some(Inst::Insert(under, x, k)) if k as u32 == lane => {
                    from = under;
                    x
                }
                Some(Inst::Splat(_, x)) if lane == 0 => x,
                _ => return false,
            };
            let Some(x) = source(self, x) else { return false };
            let step = each[each.len() - 1].2 - x.2;
            if x.1 != last.1 || step == 0 || each.len() > 1 && step != each[0].2 - each[1].2 {
                return false;
            }
            each.push(x);
        }
        let (first, step) = (each[each.len() - 1], each[0].2 - each[1].2);
        let Ok(off) = i32::try_from(first.2) else { return false };
        for x in &each {
            self.mark_done(x.0);
        }
        let s = shape(ty);
        let d = self.reg(r);
        let am = self.amode(first.1, off, 1);
        let step = self.int(step);
        let i = MInst { vop: Code(load_lanes(s).0 | STEPPING), flags: MInst::READS, sub: s.kind, imm: s.exactly().lanes, ..MInst::new(Op::VLoad, 16) };
        self.push_mem(i, &[Opnd::reg(d)], &[Opnd::reg(step)], am);
        true
    }
    fn built_of_scalars(&mut self, r: Value, a: Value, b: Value) -> bool {
        let ty = self.ty(r);
        let mut parts = vec![b];
        let mut from = a;
        for lane in (0..ty.lanes() - 1).rev() {
            let Some(Inst::Insert(under, x, k)) = self.takes(from) else { return false };
            if k as u32 != lane {
                return false;
            }
            parts.push(x);
            from = under;
        }
        let s = shape(ty);
        let mut held = VReg::NONE;
        let last = parts.len() - 1;
        for (k, x) in parts.into_iter().rev().enumerate() {
            let x = self.reg(x);
            let is_int = self.out.class(x) == Class::Gpr;
            let to = if k == last { self.reg(r) } else { self.vector() };
            if k == 0 {
                let x = self.or_zero(x);
                self.vector_op(if is_int { VMV_V_X } else { VFMV_V_F }, s, SECOND, Opnd::reg(to), &[x]);
            } else {
                self.vvv(if is_int { VSLIDE1DOWN_VX } else { VFSLIDE1DOWN_VF }, s.exactly(), to, held, x);
            }
            held = to;
        }
        true
    }

    fn shuffle(&mut self, r: Value, a: Value, b: Value, m: ConstId) {
        let (from, ty) = (self.ty(a), self.ty(r));
        let f = self.f;
        let d = self.reg(r);
        let lanes = from.lanes();
        let n = ty.lanes();
        if from.bytes() > ty.bytes()
            && !self.needed(a)
            && let Some((p, off)) = self.loaded_part(&Inst::Shuffle(a, b, m))
        {
            let m = self.memory_behind(a);
            let am = self.amode(p, off, 1).within(m);
            return self.load_vector(d, shape(ty), am);
        }
        let picks: Vec<(bool, u32)> = f.consts[m].iter().map(|k| if *k as u32 >= lanes && a != b { (true, *k as u32 - lanes) } else { (false, *k as u32 % lanes) }).collect();
        let side = |second: bool| if second { b } else { a };
        let s = shape(ty);
        let across = if from.bytes() > ty.bytes() { shape(from).of(n) } else { s };
        let size = ty.scalar_bytes();
        let run = |picks: &[(bool, u32)]| picks.iter().enumerate().all(|(k, p)| *p == (picks[0].0, picks[0].1 + k as u32));
        let (first, at) = picks[0];
        if run(&picks) {
            let x = self.reg(side(first));
            if at == 0 {
                return self.copy(d, x);
            }
            return self.slide_down(across, d, x, at);
        }
        if picks.iter().all(|p| p.0 == first) {
            let x = self.reg(side(first));
            if at < 32 && picks.iter().all(|p| p.1 == at) {
                return self.apart(numbered_by(VRGATHER_VI, at as i64), across, d, x);
            }
            for group in [2u32, 4, 8].into_iter().filter(|g| g * size <= 8 && n.is_multiple_of(*g)) {
                let whole = shape(Type::int_of_bytes(group * size).vec(n / group));
                let within = |to: &dyn Fn(u32) -> u32| picks.iter().enumerate().all(|(k, p)| p.1 == k as u32 / group * group + to(k as u32 % group));
                if let Some(by) = (1..group).find(|by| within(&|k| (k + by) % group)) {
                    return self.turn(whole, d, x, by * size * 8);
                }
                if size == 1 && within(&|k| group - 1 - k) {
                    return self.vv(VREV8_V, whole, d, x);
                }
            }
            if from.bytes() == 4 * ty.bytes() && size < 4 && at < 4 && picks.iter().enumerate().all(|(k, p)| p.1 == 4 * k as u32 + at) {
                let t = self.vector();
                let wide = |bytes: u32| shape(Type::int_of_bytes(bytes).vec(n)).narrowed();
                self.narrowed(wide(4 * size), t, x, at / 2 * size * 16);
                return self.narrowed(wide(2 * size), d, t, at % 2 * size * 8);
            }
            if from.bytes() > ty.bytes() && size < 8 && at < 2 && picks.iter().enumerate().all(|(k, p)| p.1 == 2 * k as u32 + at) {
                return self.narrowed(across.half(), d, x, at * size * 8);
            }
            let table = self.table(ty, picks.iter().map(|p| p.1));
            return self.vector_op(VRGATHER_VV, across, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(x).late(), Opnd::reg(table).late()]);
        }
        let turned = picks.iter().position(|p| p.0 != first).unwrap();
        if run(&picks[..turned]) && run(&picks[turned..]) {
            let (x, y) = (self.reg(side(first)), self.reg(side(!first)));
            let x = self.slid_down(across, x, at);
            let y = self.slid_down(across, y, picks[turned].1);
            return self.slide_up(s.exactly(), d, x, y, turned as u32);
        }
        if size < 8 && n.is_multiple_of(2) && picks.iter().enumerate().all(|(k, p)| *p == (first ^ (k % 2 == 1), k as u32 / 2)) {
            let (x, y) = (self.reg(side(first)), self.reg(side(!first)));
            let half = s.of(n / 2).half();
            let t = self.vector();
            self.above(half, t, y, size * 8);
            return self.vector_op(VWADDU_WV, half, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(t), Opnd::reg(x).late()]);
        }
        if size < 8 && lanes == n && at < 2 && picks.iter().enumerate().all(|(k, p)| *p == (first ^ (k as u32 >= n / 2), 2 * k as u32 % n + at)) {
            let half = s.of(n / 2).half();
            let one = |s: &mut Self, v: Value| {
                let (t, x) = (s.vector(), s.reg(v));
                s.narrowed(half, t, x, at * size * 8);
                t
            };
            let (x, y) = (one(self, side(first)), one(self, side(!first)));
            return self.slide_up(s.exactly(), d, x, y, n / 2);
        }
        let (x, y) = (self.reg(a), self.reg(b));
        let chosen = |keep: &dyn Fn(usize) -> bool| (0..n as usize).filter(|k| keep(*k)).fold(0, |m, k| m | 1u64 << k);
        let mut taken = [None; 64];
        let apart = picks.iter().all(|p| *taken[p.1 as usize].get_or_insert(p.0) == p.0);
        if apart && lanes == n {
            let k = self.mask_const((0..lanes).filter(|k| taken[*k as usize] == Some(true)).fold(0, |m, k| m | 1 << k), lanes);
            let in_place = picks.iter().enumerate().all(|(k, p)| p.1 == k as u32);
            let t = if in_place { d } else { self.vector() };
            self.merge(s, t, k, y, x);
            if in_place {
                return;
            }
            let table = self.table(ty, picks.iter().map(|p| p.1));
            return self.vector_op(VRGATHER_VV, s, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(t).late(), Opnd::reg(table).late()]);
        }
        let table = self.table(ty, picks.iter().map(|p| if p.0 { 0 } else { p.1 }));
        let t = self.vector();
        self.vector_op(VRGATHER_VV, across, FIRST_SECOND, Opnd::reg(t), &[Opnd::reg(x).late(), Opnd::reg(table).late()]);
        let k = self.mask_const(chosen(&|k| picks[k].0), n);
        let table = self.table(ty, picks.iter().map(|p| if p.0 { p.1 } else { 0 }));
        self.where_set(VRGATHER_VV, across, ONTO_MASKED, d, t, k, &[Opnd::reg(y), Opnd::reg(table)]);
    }
    fn table(&mut self, ty: Type, picks: impl Iterator<Item = u32>) -> VReg {
        let size = ty.scalar_bytes() as usize;
        let data: Vec<u8> = picks.flat_map(|p| (p as u64).to_le_bytes().into_iter().take(size)).collect();
        self.lanes_const(&data)
    }
    fn turn(&mut self, s: Shape, d: VReg, x: VReg, by: u32) {
        self.vv(V(VROR_VI.0 | (by & 31) << 15 | (by >> 5) << 26), s, d, x);
    }
    fn narrowed(&mut self, half: Shape, d: VReg, x: VReg, by: u32) {
        if by < 32 {
            return self.vvi(VNSRL_WI, half, d, x, by as i64);
        }
        let by = self.int(by as i64);
        self.vector_op(VNSRL_WX, half, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(x), Opnd::reg(by)]);
    }
    fn above(&mut self, half: Shape, d: VReg, x: VReg, by: u32) {
        if by < 32 {
            return self.apart(numbered_by(VWSLL_VI, by as i64), half, d, x);
        }
        let by = self.int(by as i64);
        self.vector_op(VWSLL_VX, half, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(x).late(), Opnd::reg(by)]);
    }

    fn shuffle_bytes(&mut self, r: Value, a: Value, b: Value) {
        let ty = self.ty(r);
        let s = shape(ty);
        assert!(ty.bytes() <= 16, "bytes are chosen within one register");
        let (d, x) = (self.reg(r), self.reg(a));
        if let Some(Inst::Vconst(_, c)) = self.def(b) {
            let n = ty.lanes();
            let data = &self.f.consts[c];
            let table = self.table(ty, data.iter().map(|k| *k as u32 & 15));
            let zeroed = (0..n as usize).filter(|k| data[*k] >> 7 != 0).fold(0, |m, k| m | 1u64 << k);
            let t = if zeroed == 0 { d } else { self.vector() };
            self.vector_op(VRGATHER_VV, s, FIRST_SECOND, Opnd::reg(t), &[Opnd::reg(x).late(), Opnd::reg(table).late()]);
            if zeroed != 0 {
                let k = self.mask_const(zeroed, n);
                self.merge_number(s, d, k, 0, t);
            }
            return;
        }
        let y = self.reg(b);
        let is_near = matches!(self.def(b), Some(Inst::Bin(BinOp::And, _, k)) if self.splat_const(k).is_some_and(|k| (0..16).contains(&(k & 255))));
        if is_near {
            return self.vector_op(VRGATHER_VV, s, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(x).late(), Opnd::reg(y).late()]);
        }
        let (near, t, k) = (self.vector(), self.vector(), self.small());
        self.vvi(VAND_VI, s, near, y, 15);
        self.vector_op(VRGATHER_VV, s, FIRST_SECOND, Opnd::reg(t), &[Opnd::reg(x).late(), Opnd::reg(near).late()]);
        let zero = self.int(0);
        self.vvv(VMSLT_VX, s, k, y, zero);
        self.merge_number(s, d, k, 0, t);
    }

    fn reduce(&mut self, r: Value, o: RedOp, a: Value) {
        let ty = self.ty(a);
        let n = ty.lanes();
        let s = shape(ty);
        let d = self.reg(r);
        let boolean = ty.scalar() == Type::B1;
        let o = if boolean { b1_op(o.bin()).unwrap() } else { o.bin() };
        if self.is_mask(a) && !self.in_vector(a) && matches!(o, BinOp::Add | BinOp::And | BinOp::Or) {
            let (k, c) = (self.mask(a), self.gpr());
            self.vv(VCPOP_M, s.exactly().any_size(), c, k);
            let holds = match o {
                BinOp::Add => return self.from_zero(SUB, d, c),
                BinOp::Or => {
                    let t = if boolean { d } else { self.gpr() };
                    self.from_zero(SLTU, t, c);
                    t
                }
                _ => {
                    let (t, left) = (if boolean { d } else { self.gpr() }, self.gpr());
                    self.rri(ADDI, left, c, -(n as i64));
                    self.rri(SLTIU, t, left, 1);
                    t
                }
            };
            if !boolean {
                self.from_zero(SUB, d, holds);
            }
            return;
        }
        let x = self.reg(a);
        let (form, onto_itself) = match o {
            BinOp::Add => (VREDSUM_VS, false),
            BinOp::Xor => (VREDXOR_VS, false),
            BinOp::And => (VREDAND_VS, true),
            BinOp::Or => (VREDOR_VS, true),
            BinOp::SMin => (VREDMIN_VS, true),
            BinOp::SMax => (VREDMAX_VS, true),
            BinOp::UMin => (VREDMINU_VS, true),
            BinOp::UMax => (VREDMAXU_VS, true),
            _ => return self.reduce_in_halves(d, o, ty, x),
        };
        let from = if onto_itself { x } else { self.zeros() };
        let t = self.vector();
        self.vvv(form, s.exactly(), t, x, from);
        self.first_lane(ty, d, t);
    }
    fn all_lanes_added(&self, last: Inst) -> Option<(Value, bool, Value)> {
        let link = |op: Inst| match op {
            Inst::Bin(o @ (BinOp::FAdd | BinOp::FSub), sum, x) => Some((sum, o == BinOp::FSub, x)),
            _ => None,
        };
        let (mut sum, less, x) = link(last)?;
        let Some(Inst::Extract(lanes, k)) = self.def(x) else { return None };
        if k as u32 + 1 != self.ty(lanes).lanes() || k == 0 {
            return None;
        }
        for lane in (0..k).rev() {
            let (before, also_less, x) = link(self.takes(sum)?)?;
            if also_less != less || self.def(x) != Some(Inst::Extract(lanes, lane)) {
                return None;
            }
            sum = before;
        }
        Some((sum, less, lanes))
    }
    fn lanes_in_order(&mut self, r: Value, op: Inst) -> bool {
        let mut parts = vec![];
        let mut first = r;
        let mut next = Some(op);
        while let Some((sum, less, lanes)) = next.and_then(|op| self.all_lanes_added(op)) {
            parts.push((lanes, less));
            first = sum;
            next = self.takes(sum);
        }
        let Some((lanes, _)) = parts.first() else { return false };
        let (ty, d) = (self.ty(*lanes), self.reg(r));
        let s = shape(ty);
        let start = self.reg(first);
        let mut sum = self.vector();
        self.put_first(s.any_count(), Opnd::reg(sum), None, start);
        for (lanes, less) in parts.into_iter().rev() {
            let (mut x, t) = (self.reg(lanes), self.vector());
            if less {
                let turned = self.vector();
                self.vvv(VFSGNJN_VV, s, turned, x, x);
                x = turned;
            }
            self.vvv(VFREDOSUM_VS, s.exactly(), t, x, sum);
            sum = t;
        }
        self.first_lane(ty, d, sum);
        true
    }
    fn reduce_in_halves(&mut self, d: VReg, o: BinOp, ty: Type, x: VReg) {
        let s = shape(ty);
        let (mut n, mut x) = (ty.lanes(), x);
        while n > 1 {
            n /= 2;
            let high = self.slid_down(s, x, n);
            let t = self.vector();
            match o {
                BinOp::FMin | BinOp::FMax => self.least_or_most(s, t, o, x, high),
                _ => self.vvv(forms_of(o).unwrap().lanes, s, t, x, high),
            }
            x = t;
        }
        self.first_lane(ty, d, x);
    }
    fn least_or_most(&mut self, s: Shape, d: VReg, o: BinOp, x: VReg, y: VReg) {
        let k = self.small();
        let (p, q) = if o == BinOp::FMin { (x, y) } else { (y, x) };
        self.vvv(VMFLT_VV, s, k, p, q);
        self.merge(s, d, k, x, y);
    }

    fn move_mask(&mut self, r: Value, a: Value) {
        let n = self.ty(a).lanes();
        let (d, k) = (self.reg(r), self.mask(a));
        let t = self.gpr();
        if n <= 8 {
            self.vv(VMV_X_S, shape(self.ty(a)).any_count().any_size(), t, k);
            return self.rri(ANDI, d, t, (1 << n) - 1);
        }
        if n > 16 {
            return self.vv(VMV_X_S, shape(Type::int_of_bytes(n / 8).vec(128 / n)).any_count(), d, k);
        }
        self.vv(VMV_X_S, shape(Type::I16.vec(8)).any_count(), t, k);
        self.widen(d, t, 16, false);
    }

    fn widened(&self, v: Value, to: Type) -> Option<(bool, Value)> {
        match self.takes(v)? {
            Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), _, x) if 2 * self.ty(x).scalar_bytes() == to.scalar_bytes() && self.ty(x).scalar() != Type::B1 => Some((o == CastOp::Sext, x)),
            _ => None,
        }
    }
    fn long(&mut self, d: VReg, o: BinOp, ty: Type, a: Value, b: Value) -> bool {
        if !matches!(o, BinOp::Add | BinOp::Sub | BinOp::Mul) || ty.scalar_bytes() < 2 || a == b {
            return false;
        }
        let half = shape(ty).narrowed();
        let sides = (self.widened(a, ty), self.widened(b, ty));
        if let (Some((sx, x)), Some((sy, y))) = sides
            && sx == sy
        {
            let form = match (o, sx) {
                (BinOp::Add, false) => VWADDU_VV,
                (BinOp::Add, true) => VWADD_VV,
                (BinOp::Sub, false) => VWSUBU_VV,
                (BinOp::Sub, true) => VWSUB_VV,
                (_, false) => VWMULU_VV,
                (_, true) => VWMUL_VV,
            };
            let (x, y) = (self.reg(x), self.reg(y));
            self.vector_op(form, half, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(x).late(), Opnd::reg(y).late()]);
            return true;
        }
        let (wide, (s, y)) = match (o, sides) {
            (BinOp::Add, (_, Some(y))) => (a, y),
            (BinOp::Add, (Some(x), _)) => (b, x),
            _ => return false,
        };
        let (x, y) = (self.reg(wide), self.reg(y));
        self.vector_op(if s { VWADD_WV } else { VWADDU_WV }, half, FIRST_SECOND, Opnd::reg(d), &[Opnd::reg(x), Opnd::reg(y).late()]);
        true
    }
    fn onto(&mut self, d: VReg, o: BinOp, ty: Type, a: Value, b: Value) -> bool {
        let s = shape(ty);
        let is_new = |s: &Self, v: Value| s.is_mask(v) && !s.in_vector(v);
        if matches!(o, BinOp::Add | BinOp::Sub) {
            let sides = if o == BinOp::Add { vec![(a, b), (b, a)] } else { vec![(a, b)] };
            for (base, m) in sides.iter().copied() {
                if is_new(self, m) && !is_new(self, base) {
                    let (x, k) = (self.reg(base), self.mask(m));
                    self.where_set(numbered_by(VADD_VI, if o == BinOp::Add { -1 } else { 1 }), s, UNDER_MASK_FIRST, d, x, k, &[Opnd::reg(x)]);
                    return true;
                }
            }
            for (base, m) in sides {
                let Some(Inst::Bin(BinOp::Mul, p, q)) = self.takes(m) else { continue };
                let (under, sides) = (self.reg(base), (self.widened(p, ty), self.widened(q, ty)));
                if o == BinOp::Add
                    && let (Some((sx, x)), Some((sy, y))) = sides
                    && sx == sy
                    && ty.scalar_bytes() >= 2
                {
                    let (x, y) = (self.reg(x), self.reg(y));
                    self.over(if sx { VWMACC_VV } else { VWMACCU_VV }, s.narrowed(), d, under, x, Opnd::reg(y).late());
                    return true;
                }
                let (x, y) = (self.reg(p), self.reg(q));
                self.over(if o == BinOp::Add { VMACC_VV } else { VNMSAC_VV }, s, d, under, x, Opnd::reg(y).late());
                return true;
            }
        }
        if o == BinOp::And {
            for (m, x) in [(a, b), (b, a)] {
                if is_new(self, m) && !self.is_mask(x) {
                    let (k, x, zeros) = (self.mask(m), self.reg(x), self.zeros());
                    self.merge(s, d, k, x, zeros);
                    return true;
                }
            }
        }
        if o == BinOp::AndNot && is_new(self, b) && !self.is_mask(a) {
            let (k, x) = (self.mask(b), self.reg(a));
            self.merge_number(s, d, k, 0, x);
            return true;
        }
        false
    }
    fn vector_bin(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let ty = self.ty(r);
        let s = shape(ty);
        let d = self.reg(r);
        if ty.scalar() == Type::B1 {
            let o = b1_op(o).expect("arithmetic with bits must be expanded");
            let (x, y) = (self.reg(a), self.reg(b));
            return self.vvv(forms_of(o).unwrap().lanes, s, d, x, y);
        }
        if matches!(o, FMin | FMax) {
            let (x, y) = (self.reg(a), self.reg(b));
            return self.least_or_most(s, d, o, x, y);
        }
        if self.long(d, o, ty, a, b) || self.onto(d, o, ty, a, b) {
            return;
        }
        let same = |s: &Self, v: Value| s.splat_const(v).is_some() || s.splat_of(v).is_some();
        let (a, b) = if o.commutative() && same(self, a) && !same(self, b) { (b, a) } else { (a, b) };
        if matches!(o, Sub | FSub | FDiv) && same(self, a) && ty.scalar() != Type::B1 {
            let y = self.reg(b);
            let form = match o {
                Sub => VRSUB_VX,
                FSub => VFRSUB_VF,
                _ => VFRDIV_VF,
            };
            match self.given(a, -16, 15) {
                By::Number(c) if o == Sub => return self.vvi(VRSUB_VI, s, d, y, c),
                By::Same(x) => return self.vvv(form, s, d, y, x),
                _ => {}
            }
        }
        let x = self.reg(a);
        let bits = ty.scalar_bits();
        if let Some(c) = self.splat_const(b).filter(|_| ty.is_int()) {
            match o {
                Sub => {
                    let c = c << (64 - bits) >> (64 - bits);
                    if (-15..=16).contains(&c) {
                        return self.vvi(VADD_VI, s, d, x, -c);
                    }
                }
                Rotl | Rotr => {
                    let by = c as u32 & (bits - 1);
                    return self.turn(s, d, x, if o == Rotl { by.wrapping_neg() & (bits - 1) } else { by });
                }
                Shl | LShr | AShr => {
                    let by = c & (bits as i64 - 1);
                    let f = forms_of(o).unwrap();
                    if by < 32 {
                        return self.vvi(f.number.unwrap(), s, d, x, by);
                    }
                    let by = self.int(by);
                    return self.vvv(f.same.unwrap(), s, d, x, by);
                }
                _ => {}
            }
        }
        self.with(&forms_of(o).unwrap(), s, d, x, b);
    }
    fn vector_fma(&mut self, r: Value, a: Value, b: Value, c: Value) {
        let s = shape(self.ty(r));
        let d = self.reg(r);
        let negated = |s: &Self, v: Value| match s.takes(v) {
            Some(Inst::Un(UnOp::FNeg, x)) => Some(x),
            _ => None,
        };
        let (p, q, sum) = (negated(self, a), negated(self, b), negated(self, c));
        let (lanes, same) = match (p.is_some() != q.is_some(), sum.is_some()) {
            (false, false) => (VFMACC_VV, VFMACC_VF),
            (false, true) => (VFMSAC_VV, VFMSAC_VF),
            (true, false) => (VFNMSAC_VV, VFNMSAC_VF),
            (true, true) => (VFNMACC_VV, VFNMACC_VF),
        };
        let (a, b) = (p.unwrap_or(a), q.unwrap_or(b));
        let under = self.reg(sum.unwrap_or(c));
        let one = if let Some(x) = self.splat_of(a) { Some((x, b)) } else { self.splat_of(b).map(|x| (x, a)) };
        if let Some((x, other)) = one {
            let (x, y) = (self.reg(x), self.reg(other));
            return self.over(same, s, d, under, x, Opnd::reg(y).late());
        }
        let (x, y) = (self.reg(a), self.reg(b));
        self.over(lanes, s, d, under, x, Opnd::reg(y).late());
    }
    fn float_const(&mut self, double: bool, bits: u64) -> VReg {
        if double { self.rodata(&bits.to_le_bytes()) } else { self.rodata(&(bits as u32).to_le_bytes()) }
    }
    fn vector_un(&mut self, r: Value, o: UnOp, a: Value) {
        use UnOp::*;
        let ty = self.ty(a);
        let s = shape(ty);
        let (d, x) = (self.reg(r), self.reg(a));
        if ty.scalar() == Type::B1 {
            return match o {
                Not | Clz | Ctz => self.vvi(VXOR_VI, s, d, x, 1),
                _ => self.copy(d, x),
            };
        }
        match o {
            Neg => self.vvi(VRSUB_VI, s, d, x, 0),
            Not => self.vvi(VXOR_VI, s, d, x, -1),
            Abs => {
                let t = self.vector();
                self.vvi(VRSUB_VI, s, t, x, 0);
                self.vvv(VMAX_VV, s, d, x, t);
            }
            Clz => self.vv(VCLZ_V, s, d, x),
            Ctz => self.vv(VCTZ_V, s, d, x),
            Popcnt => self.vv(VCPOP_V, s, d, x),
            Bswap => self.vv(VREV8_V, s, d, x),
            Bitrev => self.vv(VBREV_V, s, d, x),
            FNeg => self.vvv(VFSGNJN_VV, s, d, x, x),
            FAbs => self.vvv(VFSGNJX_VV, s, d, x, x),
            FSqrt => self.vv(VFSQRT_V, s, d, x),
            FFloor | FCeil | FTrunc | FRound => self.round_lanes(d, o, ty, x),
            MoveMask => unreachable!(),
        }
    }
    fn round_lanes(&mut self, d: VReg, o: UnOp, ty: Type, x: VReg) {
        let s = shape(ty);
        let double = ty.scalar() == Type::F64;
        let (size, whole) = (self.vector(), self.vector());
        self.vvv(VFSGNJX_VV, s, size, x, x);
        self.vv(if o == UnOp::FRound { VFCVT_X_F_V } else { VFCVT_RTZ_X_F_V }, s, whole, x);
        let mut near = self.vector();
        self.vv(VFCVT_F_X_V, s, near, whole);
        if matches!(o, UnOp::FFloor | UnOp::FCeil) {
            let (k, t) = (self.small(), self.vector());
            let (p, q) = if o == UnOp::FFloor { (x, near) } else { (near, x) };
            self.vvv(VMFLT_VV, s, k, p, q);
            let one = self.float_const(double, ONE[double as usize]);
            self.where_set(if o == UnOp::FFloor { VFSUB_VF } else { VFADD_VF }, s, UNDER_MASK_FIRST_SECOND, t, near, k, &[Opnd::reg(near), Opnd::reg(one)]);
            near = t;
        }
        let (signed, k) = (self.vector(), self.small());
        self.vvv(VFSGNJ_VV, s, signed, near, x);
        let limit = self.float_const(double, NOT_A_FRACTION[double as usize]);
        self.vvv(VMFLT_VF, s, k, size, limit);
        self.merge(s, d, k, signed, x);
    }

    fn vector_cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.ty(a);
        let d = self.reg(r);
        let (fb, tb) = (from.scalar_bytes(), to.scalar_bytes());
        let (s, own) = (shape(if to.is_vector() { to } else { from }), shape(from));
        match o {
            Bitcast => match (from.is_vector(), to.is_vector()) {
                (true, true) => {
                    let x = self.reg(a);
                    self.copy(d, x);
                }
                (true, false) => {
                    let x = self.reg(a);
                    self.vv(if to.is_gpr() { VMV_X_S } else { VFMV_F_S }, shape(Type::int_of_bytes(to.bytes()).vec(16 / to.bytes())).any_count(), d, x);
                }
                _ => {
                    let x = self.reg(a);
                    self.put_first(shape(Type::int_of_bytes(from.bytes()).vec(16 / from.bytes())).any_count(), Opnd::reg(d), None, x);
                }
            },
            Zext if self.is_mask(a) && !self.in_vector(a) && from.scalar() == Type::B1 => {
                let (k, zeros) = (self.mask(a), self.zeros());
                self.merge_number(s, d, k, 1, zeros);
            }
            Zext | Sext => {
                let boolean = o == Sext && from.scalar() == Type::B1;
                let t = if boolean { self.vector() } else { d };
                let x = self.reg(a);
                self.extend(t, o == Sext && !boolean, s, tb / fb, x);
                if boolean {
                    self.vvi(VRSUB_VI, s, d, t, 0);
                }
            }
            Trunc | Exact => {
                let x = self.reg(a);
                if to.scalar() == Type::B1 {
                    let t = if fb == 1 { d } else { self.vector() };
                    self.vvi(VAND_VI, own, t, x, 1);
                    return if fb > 1 { self.narrow(d, t, fb, tb, to.lanes()) } else { () };
                }
                self.narrow(d, x, fb, tb, to.lanes());
            }
            FpExt => {
                let x = self.reg(a);
                self.apart(VFWCVT_F_F_V, s.narrowed(), d, x);
            }
            FpTrunc => {
                let x = self.reg(a);
                self.vv(VFNCVT_F_F_W, own.narrowed(), d, x);
            }
            SiToFp | UiToFp => {
                let signed = o == SiToFp;
                let x = self.reg(a);
                if tb < fb {
                    return self.vv(if signed { VFNCVT_F_X_W } else { VFNCVT_F_XU_W }, own.narrowed(), d, x);
                }
                if tb == 2 * fb && fb >= 2 {
                    return self.apart(if signed { VFWCVT_F_X_V } else { VFWCVT_F_XU_V }, s.narrowed(), d, x);
                }
                let t = if tb == fb { x } else { self.vector() };
                if tb != fb {
                    self.extend(t, signed, s, tb / fb, x);
                }
                self.vv(if signed { VFCVT_F_X_V } else { VFCVT_F_XU_V }, s, d, t);
            }
            FpToSi | FpToUi => self.lanes_to_ints(d, o == FpToSi, from, to, a),
            PtrToInt | IntToPtr => {
                let x = self.reg(a);
                self.copy(d, x);
            }
        }
    }
    fn extend(&mut self, d: VReg, signed: bool, s: Shape, times: u32, x: VReg) {
        let o = match (times, signed) {
            (1, _) => return self.copy(d, x),
            (2, false) => VZEXT_VF2,
            (2, true) => VSEXT_VF2,
            (4, false) => VZEXT_VF4,
            (4, true) => VSEXT_VF4,
            (_, false) => VZEXT_VF8,
            _ => VSEXT_VF8,
        };
        self.apart(o, s, d, x);
    }
    fn narrow(&mut self, d: VReg, x: VReg, mut from: u32, to: u32, lanes: u32) {
        let mut x = x;
        if from == to {
            return self.copy(d, x);
        }
        while from > to {
            from /= 2;
            let t = if from == to { d } else { self.vector() };
            self.vvi(VNSRL_WI, shape(Type::int_of_bytes(2 * from).vec(lanes)).narrowed(), t, x, 0);
            x = t;
        }
    }
    fn lanes_to_ints(&mut self, d: VReg, signed: bool, from: Type, to: Type, a: Value) {
        let (fb, tb, n) = (from.scalar_bytes(), to.scalar_bytes(), to.lanes());
        let x = self.reg(a);
        let int = |bytes: u32| shape(Type::int_of_bytes(bytes).vec(n));
        let number = self.small();
        self.vvv(VMFEQ_VV, shape(from), number, x, x);
        let mut held = self.vector();
        let mut size = tb;
        if tb == fb {
            self.vv(if signed { VFCVT_RTZ_X_F_V } else { VFCVT_RTZ_XU_F_V }, int(tb), held, x);
        } else if tb > fb {
            self.apart(if signed { VFWCVT_RTZ_X_F_V } else { VFWCVT_RTZ_XU_F_V }, int(tb).narrowed(), held, x);
        } else {
            size = fb / 2;
            self.vv(if signed { VFNCVT_RTZ_X_F_W } else { VFNCVT_RTZ_XU_F_W }, int(fb).narrowed(), held, x);
        }
        while size > tb {
            size /= 2;
            let t = self.vector();
            self.vvi(if signed { VNCLIP_WI } else { VNCLIPU_WI }, int(2 * size).narrowed(), t, held, 0);
            held = t;
        }
        let zeros = self.zeros();
        self.merge(int(tb), d, number, held, zeros);
    }
}

pub fn needed(f: &Function, op: &Inst) -> bool {
    let is_bits = |ty: Type| ty.is_vector() && ty.scalar() == Type::B1;
    match *op {
        Inst::Bin(o, a, _) => is_bits(f.ty(a)) && b1_op(o).is_none(),
        Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, to, _) => is_bits(to),
        Inst::Cast(CastOp::SiToFp | CastOp::UiToFp, _, a) => is_bits(f.ty(a)),
        _ => false,
    }
}
