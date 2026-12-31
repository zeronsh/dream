use crate::sem;
use crate::val::{MAX_VALUE_BYTES, WORDS};
use dream_base::{List, Span};
use dream_ir::cfg::Cfg;
use dream_ir::*;

macro_rules! opcodes {
    ($($n:ident)*) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        #[repr(u16)]
        pub enum Opc { $($n),* }
    };
}
opcodes! {
    Ext Const Const4 Mov Mov4 Generic
    Add64 Add32 AddM AddI64 AddI32 AddIM Sub64 Sub32 SubM Mul64 Mul32 MulM MulI64 MulI32
    And Or Xor AndNot AndI OrI XorI
    Shl64 Shl32 LShr64 LShr32 AShr64 AShr32 ShlI64 ShlI32 LShrI AShrI64 AShrI32
    UMin UMax SMin64 SMax64 UDiv URem SDiv64 SRem64 SDiv32 SRem32
    Scalar Unary Sext Trunc32 Cast
    FAdd64 FSub64 FMul64 FDiv64 FAdd32 FSub32 FMul32 FDiv32 Fcmp
    SetEq SetNe SetUlt SetUle SetSlt SetSle SetEqI SetNeI SetUltI SetUgtI SetSltI SetSgtI
    Sel Sel4
    CkSAdd64 CkUAdd64 CkSSub64 CkUSub64 CkSAddI64 CkUAddI64 CkSMul64 CkUMul64 CkSAdd32 CkSSub32 CkGeneric
    Ovf MulWide Carry
    SlotAddr ThreadPtr AddrX
    Ld8 Ld16 Ld32 Ld64 LdN Ldx8 Ldx32 Ldx64
    St8 St16 St32 St64 StN Stx8 Stx32 Stx64 MaskLd MaskSt
    MemCopy MemMove MemSet MemEq MemCmp
    Rmw CmpXchg Syscall Privileged CycleCount SwitchStack
    VAdd VSub VAnd VOr VXor VAndNot VEq VSgt VUgt VUMin VUMax VShuf VMask VSplat VFAdd VFSub VFMul
    Jmp Back Jnz Jz JEq JNe JUlt JUle JEqI JNeI JUltI JUgtI JSlt JSle JSltI JSgtI
    Switch Table
    Call CallI TailCall TailCallI ErrEdge Ret Fail Trap Unreachable
}

#[derive(Clone, Copy, Debug)]
#[repr(C, align(16))]
pub struct Op {
    pub op: Opc,
    pub x: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

#[derive(Debug)]
pub struct GenericOp {
    pub inst: Inst,
    pub ty: Type,
    pub count: u32,
    pub dst: u32,
    pub operands: Vec<(Value, Type, u32)>,
}

#[derive(Debug)]
pub struct Code {
    pub id: FuncId,
    pub ops: Vec<Op>,
    pub pool: Vec<u32>,
    pub words: Vec<[u64; 4]>,
    pub generic: Vec<GenericOp>,
    pub regs: u32,
    pub frame: u64,
    pub frame_align: u64,
    pub spans: Vec<(u32, Span)>,
}
impl Code {
    pub fn span(&self, pc: u32) -> Span {
        let k = self.spans.partition_point(|s| s.0 <= pc);
        if k == 0 { Span::NONE } else { self.spans[k - 1].1 }
    }
}

pub fn words(ty: Type) -> u32 {
    match ty.bytes() {
        33.. => 8,
        _ if ty.is_vector() => 4,
        _ => 1,
    }
}
fn class(words: u32) -> usize {
    words as usize / 4
}
const TEMPS: u32 = 2 * WORDS as u32;

const NO_REG: u32 = u32::MAX;
const END: u32 = u32::MAX - 1;

struct Dec<'a> {
    m: &'a Module,
    narrow: bool,
    skipped: u32,
    f: &'a Function,
    cfg: Cfg,
    code: Code,
    reg: Vec<u32>,
    uses: Vec<u32>,
    folded: Vec<bool>,
    in_reg: Vec<bool>,
    last: Vec<u32>,
    local: Vec<bool>,
    slots: Vec<u64>,
    starts: Vec<u32>,
    ends: Vec<u32>,
    fixups: Vec<(usize, Fix)>,
    stubs: Vec<Stub>,
    free: [Vec<u32>; 3],
    top: u32,
    tmp: u32,
    most: u32,
    pos: Vec<u32>,
    dead: Vec<bool>,
    at: Block,
}
#[derive(Clone, Copy)]
enum Fix {
    Jump(Block, Block),
    Stub(usize),
    PoolBlock(usize, Block),
    PoolStub(usize, usize),
}
enum Stub {
    Edge(Block, Block, Vec<Move>, Vec<(u32, Value)>),
    Trap(TrapCode, Span),
}
#[derive(Clone, Copy, Debug)]
struct Move {
    dst: u32,
    src: u32,
    words: u32,
}

pub fn decode(m: &Module, skipped: u32, id: FuncId, f: &Function, global: &mut dyn FnMut(GlobalId) -> u64) -> Result<Code, String> {
    if f.values.iter().any(|v| v.ty.bytes() > MAX_VALUE_BYTES) {
        return Err(format!("vectors wider than {MAX_VALUE_BYTES} bytes"));
    }
    let n = f.values.len();
    let mut d = Dec {
        m,
        narrow: m.narrow,
        skipped,
        f,
        cfg: Cfg::compute(f),
        code: Code { id, ops: vec![], pool: vec![], words: vec![], generic: vec![], regs: 0, frame: 0, frame_align: 16, spans: vec![] },
        reg: vec![NO_REG; n],
        uses: vec![0; n],
        folded: vec![false; n],
        in_reg: vec![true; n],
        last: vec![0; n],
        local: vec![true; n],
        slots: vec![],
        starts: vec![0; f.blocks.len()],
        ends: vec![0; f.blocks.len()],
        fixups: vec![],
        stubs: vec![],
        free: [const { vec![] }; 3],
        top: 0,
        tmp: 0,
        most: 0,
        pos: vec![],
        dead: vec![false; f.insts.len()],
        at: Function::ENTRY,
    };
    let mut at = 0u64;
    for s in f.slots.iter() {
        let al = 1u64 << s.align_log2;
        d.code.frame_align = d.code.frame_align.max(al);
        at = at.next_multiple_of(al);
        d.slots.push(at);
        at += s.size as u64;
    }
    d.code.frame = at.next_multiple_of(d.code.frame_align);
    d.analyze();
    d.assign();
    d.emit(global);
    Ok(d.code)
}

fn imm32(v: i64) -> Option<u32> {
    i32::try_from(v).ok().map(|v| v as u32)
}

impl Dec<'_> {
    fn zext_const(&self, v: Value) -> Option<u64> {
        let c = self.f.as_iconst(v)?;
        Some(c as u64 & sem::mask(self.f.ty(v).scalar_bits()))
    }
    fn is_const(&self, v: Value) -> bool {
        self.f.def_inst(v).is_some_and(|i| i.is_const())
    }

    fn imm_operand(&self, op: &Inst) -> Option<(Opc, Value, u32, u16)> {
        let f = self.f;
        match *op {
            Inst::Bin(o, a, b) => {
                let ty = f.ty(a);
                if ty.is_vector() || ty.is_float() || self.is_const(a) && !self.is_const(b) && !o.commutative() {
                    return None;
                }
                let (a, b) = if self.is_const(a) && o.commutative() && !self.is_const(b) { (b, a) } else { (a, b) };
                if self.is_const(a) {
                    return None;
                }
                let bits = ty.scalar_bits();
                let c = self.f.as_iconst(b)?;
                let z = self.zext_const(b)?;
                let sh = (z & (bits as u64 - 1)) as u32;
                Some(match (o, bits) {
                    (BinOp::Add, 64) => (Opc::AddI64, a, imm32(c)?, 0),
                    (BinOp::Sub, 64) => (Opc::AddI64, a, imm32(c.checked_neg()?)?, 0),
                    (BinOp::Add, 32) => (Opc::AddI32, a, c as u32, 0),
                    (BinOp::Sub, 32) => (Opc::AddI32, a, (c as u32).wrapping_neg(), 0),
                    (BinOp::Add, _) => (Opc::AddIM, a, c as u32, 64 - bits as u16),
                    (BinOp::Sub, _) => (Opc::AddIM, a, (c as u32).wrapping_neg(), 64 - bits as u16),
                    (BinOp::Mul, 64) => (Opc::MulI64, a, imm32(c)?, 0),
                    (BinOp::Mul, 32) => (Opc::MulI32, a, c as u32, 0),
                    (BinOp::And, _) => (Opc::AndI, a, imm32(z as i64)?, 0),
                    (BinOp::Or, _) => (Opc::OrI, a, imm32(z as i64)?, 0),
                    (BinOp::Xor, _) => (Opc::XorI, a, imm32(z as i64)?, 0),
                    (BinOp::Shl, 64) => (Opc::ShlI64, a, sh, 0),
                    (BinOp::Shl, 32) => (Opc::ShlI32, a, sh, 0),
                    (BinOp::LShr, _) => (Opc::LShrI, a, sh, 0),
                    (BinOp::AShr, 64) => (Opc::AShrI64, a, sh, 0),
                    (BinOp::AShr, 32) => (Opc::AShrI32, a, sh, 0),
                    _ => return None,
                })
            }
            Inst::Ck(o, a, b) if f.ty(a) == Type::I64 => {
                let swap = self.is_const(a) && matches!(o, CkOp::SAdd | CkOp::UAdd);
                let (a, b) = if swap { (b, a) } else { (a, b) };
                if self.is_const(a) {
                    return None;
                }
                let c = f.as_iconst(b)?;
                match o {
                    CkOp::SAdd => Some((Opc::CkSAddI64, a, imm32(c)?, 0)),
                    CkOp::SSub => Some((Opc::CkSAddI64, a, imm32(c.checked_neg()?)?, 0)),
                    CkOp::UAdd if c >= 0 => Some((Opc::CkUAddI64, a, imm32(c)?, 0)),
                    _ => None,
                }
            }
            Inst::Cmp(cc, a, b) => {
                let (cc, a, b) = if self.is_const(a) { (cc.swap(), b, a) } else { (cc, a, b) };
                if self.is_const(a) || f.ty(a).is_vector() {
                    return None;
                }
                let bits = f.ty(a).scalar_bits();
                let z = self.zext_const(b)?;
                let s = sem::sx(z, bits);
                let u = |v: Option<u64>| imm32(v? as i64).filter(|v| *v as i32 >= 0);
                let x = 64 - bits as u16;
                Some(match cc {
                    Cc::Eq => (Opc::SetEqI, a, imm32(z as i64)?, 0),
                    Cc::Ne => (Opc::SetNeI, a, imm32(z as i64)?, 0),
                    Cc::Ult => (Opc::SetUltI, a, u(Some(z))?, 0),
                    Cc::Ule => (Opc::SetUltI, a, u(z.checked_add(1))?, 0),
                    Cc::Ugt => (Opc::SetUgtI, a, u(Some(z))?, 0),
                    Cc::Uge => (Opc::SetUgtI, a, u(z.checked_sub(1))?, 0),
                    Cc::Slt => (Opc::SetSltI, a, imm32(s)?, x),
                    Cc::Sle => (Opc::SetSltI, a, imm32(s.checked_add(1)?)?, x),
                    Cc::Sgt => (Opc::SetSgtI, a, imm32(s)?, x),
                    Cc::Sge => (Opc::SetSgtI, a, imm32(s.checked_sub(1)?)?, x),
                })
            }
            _ => None,
        }
    }

    fn analyze(&mut self) {
        let f = self.f;
        for v in f.values.ids() {
            self.in_reg[v.0 as usize] = !self.is_const(v);
        }
        for &b in &self.cfg.rpo {
            for &i in &f.blocks[b].insts {
                if !matches!(f.insts[i].op, Inst::Assume(_) | Inst::Valid(..) | Inst::Pause | Inst::Prefetch(_)) {
                    f.operands(&f.insts[i].op, |v| self.uses[v.0 as usize] += 1);
                }
            }
            f.term_operands(&f.blocks[b].term, |v| self.uses[v.0 as usize] += 1);
        }
        let rpo = self.cfg.rpo.clone();
        self.find_dead(&rpo);
        let mut home: Vec<Block> = vec![Block::NONE; f.values.len()];
        for &b in &rpo {
            let bd = &f.blocks[b];
            bd.params.iter().for_each(|p| home[p.0 as usize] = b);
            for &i in &bd.insts {
                f.insts[i].results().for_each(|r| home[r.0 as usize] = b);
            }
        }
        for &b in &rpo {
            let bd = &f.blocks[b];
            for &i in &bd.insts {
                if self.dead[i.0 as usize] {
                    continue;
                }
                match f.insts[i].op {
                    Inst::Load(_, p, o, _) | Inst::Store(_, p, o, _) | Inst::MaskLoad(_, _, p, o, _) | Inst::MaskStore(_, _, p, o, _) => self.fold_addr(p, o, b, &home),
                    Inst::Check(c, _) => self.fold_cmp(c, b, &home),
                    _ => {}
                }
            }
            if let Term::Br { cond, .. } = bd.term {
                self.fold_cmp(cond, b, &home);
            }
        }
        for &b in &rpo {
            let bd = &f.blocks[b];
            for (k, &i) in bd.insts.iter().enumerate() {
                let n = &f.insts[i];
                if self.dead[i.0 as usize] || n.count > 0 && self.folded[n.first.0 as usize] {
                    continue;
                }
                self.visit_uses(&n.op, b, k as u32 + 1, &home);
            }
            let plain = |d: &mut Self, v: Value| d.touch(v, b, END, &home, false);
            match bd.term {
                Term::Br { cond, then, els, .. } => {
                    self.touch_folded(cond, b, END, &home);
                    for t in [then, els] {
                        f.vals[t.args].iter().for_each(|v| self.touch(*v, b, END, &home, true));
                    }
                }
                Term::Jump(t) => f.vals[t.args].iter().for_each(|v| self.touch(*v, b, END, &home, true)),
                Term::Switch { val, cases, default } => {
                    plain(self, val);
                    for t in f.cases[cases].iter().map(|c| c.1).chain([default]) {
                        f.vals[t.args].iter().for_each(|v| self.touch(*v, b, END, &home, true));
                    }
                }
                Term::Invoke { callee, args, ok, err } => {
                    if let Callee::Indirect(v, _) = callee {
                        plain(self, v);
                    }
                    f.vals[args].iter().for_each(|v| plain(self, *v));
                    for t in [ok, err] {
                        f.vals[t.args].iter().for_each(|v| self.touch(*v, b, END, &home, true));
                    }
                }
                _ => f.term_operands(&bd.term, |v| plain(self, v)),
            }
        }
    }
    fn find_dead(&mut self, rpo: &[Block]) {
        let f = self.f;
        let mut work: Vec<InstId> = vec![];
        let removable = |i: InstId| {
            let op = &f.insts[i].op;
            matches!(op, Inst::Assume(_) | Inst::Valid(..) | Inst::Pause | Inst::Prefetch(_) | Inst::Nop) || !op.has_effect()
        };
        for &b in rpo {
            work.extend(f.blocks[b].insts.iter().copied().filter(|&i| removable(i)));
        }
        while let Some(i) = work.pop() {
            if self.dead[i.0 as usize] || f.insts[i].results().any(|r| self.uses[r.0 as usize] > 0) {
                continue;
            }
            self.dead[i.0 as usize] = true;
            if matches!(f.insts[i].op, Inst::Assume(_) | Inst::Valid(..) | Inst::Pause | Inst::Prefetch(_)) {
                continue;
            }
            f.operands(&f.insts[i].op, |v| {
                self.uses[v.0 as usize] -= 1;
                if let (0, Def::Inst(d, _)) = (self.uses[v.0 as usize], f.values[v].def) {
                    if removable(d) {
                        work.push(d);
                    }
                }
            });
        }
    }
    fn fold_addr(&mut self, p: Value, off: i32, b: Block, home: &[Block]) {
        if self.uses[p.0 as usize] != 1 || home[p.0 as usize] != b {
            return;
        }
        if let Some(Inst::Addr { index, disp, scale, .. }) = self.f.def_inst(p) {
            if disp.checked_add(off).is_some() && (index.is_none() || scale <= u16::MAX as u32) {
                self.folded[p.0 as usize] = true;
            }
        }
    }
    fn fold_cmp(&mut self, c: Value, b: Block, home: &[Block]) {
        if self.uses[c.0 as usize] == 1 && home[c.0 as usize] == b {
            if let Some(Inst::Cmp(_, a, _)) = self.f.def_inst(c) {
                self.folded[c.0 as usize] = !self.f.ty(a).is_vector();
            }
        }
    }
    fn touch(&mut self, v: Value, b: Block, at: u32, home: &[Block], edge: bool) {
        let k = v.0 as usize;
        if self.is_const(v) && !self.in_reg[k] {
            if edge {
                return;
            }
            self.in_reg[k] = true;
        }
        if home[k] == b {
            self.last[k] = self.last[k].max(at);
        } else {
            self.local[k] = false;
        }
    }
    fn touch_folded(&mut self, v: Value, b: Block, at: u32, home: &[Block]) {
        if self.folded[v.0 as usize] {
            let op = self.f.def_inst(v).unwrap();
            self.visit_uses(&op, b, at, home);
        } else {
            self.touch(v, b, at, home, false);
        }
    }
    fn visit_uses(&mut self, op: &Inst, b: Block, at: u32, home: &[Block]) {
        if let Some((_, a, _, _)) = self.imm_operand(op) {
            return self.touch(a, b, at, home, false);
        }
        self.f.operands(op, |v| self.touch_folded(v, b, at, home));
    }

    fn unused_after(&self, p: Value, def: Value, b: Block) -> bool {
        let f = self.f;
        let bd = &f.blocks[b];
        let Def::Inst(di, _) = f.values[def].def else { return false };
        let mut found = false;
        let mut used = false;
        for &i in bd.insts.iter().rev().take(64) {
            if i == di {
                found = true;
                break;
            }
            f.operands(&f.insts[i].op, |v| used |= v == p);
        }
        let folded_before = |v: Value| self.folded[v.0 as usize] && {
            let mut hit = false;
            f.operands(&f.def_inst(v).unwrap(), |o| hit |= o == p);
            hit
        };
        for &i in bd.insts.iter().rev().take(64) {
            if i == di {
                break;
            }
            f.operands(&f.insts[i].op, |v| used |= folded_before(v));
        }
        f.term_operands(&bd.term, |v| used |= v == p || folded_before(v));
        found && !used
    }

    fn assign(&mut self) {
        let f = self.f;
        for &p in &f.blocks[Function::ENTRY].params {
            self.reg[p.0 as usize] = self.top;
            self.top += words(f.ty(p));
        }
        let rpo = self.cfg.rpo.clone();
        let mut share: Vec<(Value, Value)> = vec![];
        for &b in &rpo {
            let Term::Jump(t) = f.blocks[b].term else { continue };
            for (k, &v) in f.vals[t.args].iter().enumerate() {
                let p = f.blocks[t.block].params[k];
                let Def::Inst(di, _) = f.values[v].def else { continue };
                let simple = f.insts[di].count == 1 && !matches!(f.insts[di].op, Inst::Call(..)) && !self.is_const(v);
                if simple && self.uses[v.0 as usize] == 1 && self.last[v.0 as usize] == END && self.unused_after(p, v, b) {
                    share.push((v, p));
                    self.local[p.0 as usize] = false;
                }
            }
        }
        let mut shared = vec![false; f.values.len()];
        share.iter().for_each(|(v, _)| shared[v.0 as usize] = true);
        for &b in &rpo {
            let bd = &f.blocks[b];
            let defs = bd.params.iter().copied().chain(bd.insts.iter().flat_map(|i| f.insts[*i].results()));
            for v in defs {
                let k = v.0 as usize;
                if self.reg[k] == NO_REG && !self.local[k] && !self.folded[k] && self.in_reg[k] && !shared[k] {
                    self.reg[k] = self.top;
                    self.top += words(f.ty(v));
                }
            }
        }
        for (v, p) in share {
            self.reg[v.0 as usize] = self.reg[p.0 as usize];
        }
        self.tmp = self.top;
        self.top += TEMPS + 8;
        self.most = self.top;
        for &b in &rpo {
            let mut at = self.top;
            for &p in &f.blocks[b].params {
                if self.reg[p.0 as usize] == NO_REG {
                    self.reg[p.0 as usize] = at;
                    at += words(f.ty(p));
                }
            }
            self.most = self.most.max(at);
        }
    }
    fn alloc(&mut self, v: Value) -> u32 {
        let k = v.0 as usize;
        if self.reg[k] == NO_REG {
            let w = words(self.f.ty(v));
            self.reg[k] = self.free[class(w)].pop().unwrap_or_else(|| {
                let r = self.top;
                self.top += w;
                r
            });
            self.pos.push(v.0);
        }
        self.reg[k]
    }
    fn expire(&mut self, at: u32) {
        let mut k = 0;
        while k < self.pos.len() {
            let v = self.pos[k] as usize;
            if self.last[v] <= at {
                let class = class(words(self.f.ty(Value(self.pos[k]))));
                self.free[class].push(self.reg[v]);
                self.pos.swap_remove(k);
            } else {
                k += 1;
            }
        }
    }

    fn r(&self, v: Value) -> u32 {
        debug_assert!(self.reg[v.0 as usize] != NO_REG, "{v} has no register");
        self.reg[v.0 as usize]
    }
    fn op(&mut self, op: Opc, x: u16, a: u32, b: u32, c: u32) -> usize {
        self.code.ops.push(Op { op, x, a, b, c });
        self.code.ops.len() - 1
    }
    fn span(&mut self, s: Span) {
        if self.code.spans.last().is_none_or(|l| l.1 != s) {
            self.code.spans.push((self.code.ops.len() as u32, s));
        }
    }
    fn constant(&mut self, dst: u32, v: Value) {
        match self.f.def_inst(v).unwrap() {
            Inst::Iconst(ty, c) => self.word(dst, c as u64 & sem::mask(ty.scalar_bits())),
            Inst::Fconst(ty, c) => self.word(dst, c & sem::mask(ty.scalar_bits())),
            Inst::Vconst(ty, c) => {
                let w = crate::val::Val::from_bytes(ty, &self.f.consts[c]).w;
                for (k, half) in w[..words(ty) as usize].chunks_exact(4).enumerate() {
                    self.code.words.push(half.try_into().unwrap());
                    self.op(Opc::Const4, 0, dst + 4 * k as u32, self.code.words.len() as u32 - 1, 0);
                }
            }
            _ => unreachable!(),
        }
    }
    fn word(&mut self, dst: u32, c: u64) {
        self.op(Opc::Const, 0, dst, c as u32, (c >> 32) as u32);
    }

    fn emit(&mut self, global: &mut dyn FnMut(GlobalId) -> u64) {
        let f = self.f;
        let rpo = self.cfg.rpo.clone();
        let base = self.top;
        for (n, &b) in rpo.iter().enumerate() {
            self.starts[b.0 as usize] = self.code.ops.len() as u32;
            self.top = base;
            self.free = [const { vec![] }; 3];
            self.pos.clear();
            let bd = &f.blocks[b];
            self.at = b;
            for &p in &bd.params {
                if self.reg[p.0 as usize] >= base {
                    self.pos.push(p.0);
                    self.top += words(f.ty(p));
                }
            }
            for (k, &i) in bd.insts.iter().enumerate() {
                if self.dead[i.0 as usize] {
                    continue;
                }
                self.span(f.spans[i]);
                self.inst(i, global);
                self.expire(k as u32 + 1);
            }
            self.span(bd.term_span);
            self.term(b, rpo.get(n + 1).copied());
            self.most = self.most.max(self.top);
            self.ends[b.0 as usize] = self.code.ops.len() as u32;
        }
        let mut k = 0;
        let mut at = vec![];
        while k < self.stubs.len() {
            at.push(self.code.ops.len() as u32);
            match std::mem::replace(&mut self.stubs[k], Stub::Trap(TrapCode::Panic, Span::NONE)) {
                Stub::Edge(from, b, moves, consts) => {
                    self.at = from;
                    self.moves(moves);
                    for (r, v) in consts {
                        self.constant(r, v);
                    }
                    self.jump(b);
                }
                Stub::Trap(c, s) => {
                    self.span(s);
                    self.op(Opc::Trap, c as u16, 0, 0, 0);
                }
            }
            k += 1;
        }
        for &(i, fix) in &self.fixups {
            match fix {
                Fix::Jump(from, b) => {
                    let to = self.starts[b.0 as usize];
                    let o = &mut self.code.ops[i];
                    o.c = to;
                    if o.op == Opc::Jmp && to <= self.starts[from.0 as usize] {
                        o.op = Opc::Back;
                        o.a = self.ends[from.0 as usize] - to + 1;
                    }
                }
                Fix::Stub(s) => self.code.ops[i].c = at[s],
                Fix::PoolBlock(p, b) => self.code.pool[p] = self.starts[b.0 as usize],
                Fix::PoolStub(p, s) => self.code.pool[p] = at[s],
            }
        }
        self.code.regs = self.most;
        self.op(Opc::Unreachable, 0, 0, 0, 0);
    }

    fn edge(&mut self, t: Target, lead: &[(u32, u32)]) -> (Vec<Move>, Vec<(u32, Value)>) {
        let f = self.f;
        let params = &f.blocks[t.block].params;
        let mut moves = vec![];
        let mut consts = vec![];
        for (p, &(src, words)) in params.iter().zip(lead) {
            moves.push(Move { dst: self.r(*p), src, words });
        }
        for (p, &v) in params[lead.len()..].iter().zip(&f.vals[t.args]) {
            let dst = self.r(*p);
            if self.is_const(v) {
                consts.push((dst, v));
            } else if self.r(v) != dst {
                moves.push(Move { dst, src: self.r(v), words: words(f.ty(v)) });
            }
        }
        (moves, consts)
    }
    fn copy(&mut self, words: u32, dst: u32, src: u32) {
        if words == 1 {
            self.op(Opc::Mov, 0, dst, src, 0);
        }
        let parts = words / 4;
        for k in 0..parts {
            let k = if dst > src { parts - 1 - k } else { k };
            self.op(Opc::Mov4, 0, dst + 4 * k, src + 4 * k, 0);
        }
    }
    fn vector(&mut self, op: Opc, ty: Type, dst: u32, a: u32, b: u32) {
        for k in 0..words(ty) / 4 {
            self.op(op, ty.0 as u16, dst + 4 * k, a + 4 * k, b + 4 * k);
        }
    }
    fn moves(&mut self, mut m: Vec<Move>) {
        m.retain(|x| x.dst != x.src);
        let mut temps: Vec<u32> = vec![];
        while !m.is_empty() {
            let clear = |k: usize| m.iter().enumerate().all(|(j, o)| j == k || o.src + o.words <= m[k].dst || m[k].dst + m[k].words <= o.src);
            if let Some(k) = (0..m.len()).find(|&k| clear(k)) {
                let x = m.swap_remove(k);
                self.copy(x.words, x.dst, x.src);
                continue;
            }
            let k = m.iter().position(|x| !temps.contains(&x.src)).unwrap();
            let x = m[k];
            let tmp = if temps.len() < 2 {
                self.tmp + temps.len() as u32 * WORDS as u32
            } else {
                self.most = self.most.max(self.top) + WORDS as u32;
                self.most - WORDS as u32
            };
            temps.push(tmp);
            self.copy(x.words, tmp, x.src);
            m.iter_mut().filter(|o| o.src == x.src && o.words == x.words).for_each(|o| o.src = tmp);
        }
    }
    fn jump(&mut self, b: Block) {
        let i = self.op(Opc::Jmp, 0, 0, 0, 0);
        self.fixups.push((i, Fix::Jump(self.at, b)));
    }
    fn goto(&mut self, t: Target, lead: &[(u32, u32)], next: Option<Block>) {
        let (m, c) = self.edge(t, lead);
        self.moves(m);
        for (r, v) in c {
            self.constant(r, v);
        }
        if next != Some(t.block) {
            self.jump(t.block);
        }
    }
    fn side(&mut self, t: Target, lead: &[(u32, u32)]) -> Fix {
        let (m, c) = self.edge(t, lead);
        if m.is_empty() && c.is_empty() && self.starts[t.block.0 as usize] == 0 {
            return Fix::Jump(self.at, t.block);
        }
        self.stubs.push(Stub::Edge(self.at, t.block, m, c));
        Fix::Stub(self.stubs.len() - 1)
    }

    fn branch_if(&mut self, c: Value, want: bool, to: Fix) {
        let i = if self.folded[c.0 as usize] {
            let op = self.f.def_inst(c).unwrap();
            let Inst::Cmp(cc, a, b) = op else { unreachable!() };
            let bits = self.f.ty(a).scalar_bits();
            let x = 64 - bits as u16;
            if let Some((o, a, imm, x)) = self.imm_operand(&op) {
                let (o, imm) = match (o, want) {
                    (Opc::SetEqI, true) | (Opc::SetNeI, false) => (Opc::JEqI, imm),
                    (Opc::SetEqI, _) | (Opc::SetNeI, _) => (Opc::JNeI, imm),
                    (Opc::SetUltI, true) => (Opc::JUltI, imm),
                    (Opc::SetUgtI, true) => (Opc::JUgtI, imm),
                    (Opc::SetSltI, true) => (Opc::JSltI, imm),
                    (Opc::SetSgtI, true) => (Opc::JSgtI, imm),
                    (Opc::SetUltI, false) if imm > 0 => (Opc::JUgtI, imm - 1),
                    (Opc::SetUgtI, false) if imm < i32::MAX as u32 => (Opc::JUltI, imm + 1),
                    (Opc::SetSltI, false) if imm as i32 > i32::MIN => (Opc::JSgtI, imm.wrapping_sub(1)),
                    (Opc::SetSgtI, false) if (imm as i32) < i32::MAX => (Opc::JSltI, imm.wrapping_add(1)),
                    _ => {
                        let t = self.tmp + TEMPS;
                        let a = self.r(a);
                        self.op(o, x, t, a, imm);
                        let i = self.op(Opc::Jz, 0, t, 0, 0);
                        self.fixups.push((i, to));
                        return;
                    }
                };
                let a = self.r(a);
                self.op(o, x, a, imm, 0)
            } else {
                let cc = if want { cc } else { cc.negate() };
                let (cc, a, b) = if matches!(cc, Cc::Ugt | Cc::Uge | Cc::Sgt | Cc::Sge) { (cc.swap(), b, a) } else { (cc, a, b) };
                let o = match cc {
                    Cc::Eq => Opc::JEq,
                    Cc::Ne => Opc::JNe,
                    Cc::Ult => Opc::JUlt,
                    Cc::Ule => Opc::JUle,
                    Cc::Slt => Opc::JSlt,
                    _ => Opc::JSle,
                };
                let (a, b) = (self.r(a), self.r(b));
                self.op(o, x, a, b, 0)
            }
        } else {
            let r = self.r(c);
            self.op(if want { Opc::Jnz } else { Opc::Jz }, 0, r, 0, 0)
        };
        self.fixups.push((i, to));
    }

    fn arg_words(&mut self, args: &[Value]) -> u32 {
        let at = self.code.pool.len() as u32;
        self.code.pool.push(args.iter().map(|a| words(self.f.ty(*a))).sum());
        for a in args {
            let r = self.r(*a);
            self.code.pool.extend((0..words(self.f.ty(*a))).map(|k| r + k));
        }
        at
    }
    fn dst_words(&mut self, regs: impl Iterator<Item = (u32, u32)>) -> u32 {
        let at = self.code.pool.len() as u32;
        self.code.pool.push(0);
        for (r, n) in regs {
            self.code.pool.extend((0..n).map(|k| r + k));
        }
        self.code.pool[at as usize] = self.code.pool.len() as u32 - at - 1;
        at
    }
    fn call(&mut self, callee: Callee, args: List<Value>, dst: u32, tail: bool, invoke: bool) {
        let args = self.arg_words(&self.f.vals[args]);
        match callee {
            Callee::Func(f) => self.op(if tail { Opc::TailCall } else { Opc::Call }, invoke as u16, f.0, args, dst),
            Callee::Indirect(v, s) => {
                let r = self.r(v);
                self.op(if tail { Opc::TailCallI } else { Opc::CallI }, invoke as u16, r, args, dst);
                self.op(Opc::Ext, 0, s.0, 0, 0)
            }
        };
    }

    fn term(&mut self, b: Block, next: Option<Block>) {
        let f = self.f;
        match f.blocks[b].term {
            Term::None | Term::Unreachable => {
                self.op(Opc::Unreachable, 0, 0, 0, 0);
            }
            Term::Jump(t) => self.goto(t, &[], next),
            Term::Br { cond, then, els, .. } => {
                if Some(els.block) == next || self.starts[then.block.0 as usize] == 0 && Some(then.block) != next {
                    let to = self.side(then, &[]);
                    self.branch_if(cond, true, to);
                    self.goto(els, &[], next);
                } else {
                    let to = self.side(els, &[]);
                    self.branch_if(cond, false, to);
                    self.goto(then, &[], next);
                }
            }
            Term::Switch { val, cases, default } => self.switch(val, cases, default),
            Term::Ret(l) | Term::Fail(l) => {
                let w = self.arg_words(&f.vals[l]);
                let op = if matches!(f.blocks[b].term, Term::Ret(_)) { Opc::Ret } else { Opc::Fail };
                self.op(op, 0, 0, w, 0);
            }
            Term::Invoke { callee, args, ok, err } => {
                let sig = self.m.callee_sig(callee);
                let lead = |d: &Self, tys: &[Type]| {
                    let mut at = d.top;
                    tys.iter()
                        .map(|t| {
                            let r = at;
                            at += words(*t);
                            (r, words(*t))
                        })
                        .collect::<Vec<_>>()
                };
                let (rets, errs) = (lead(self, &sig.rets), lead(self, sig.errs.as_ref().unwrap()));
                let need = |l: &[(u32, u32)]| l.last().map_or(0, |(r, n)| r + n);
                let top = self.top.max(need(&rets)).max(need(&errs));
                let dst = self.dst_words(rets.iter().copied());
                let edst = self.dst_words(errs.iter().copied());
                self.call(callee, args, dst, false, true);
                self.top = top;
                let to = self.side(err, &errs);
                let i = self.op(Opc::ErrEdge, 0, edst, 0, 0);
                self.fixups.push((i, to));
                self.goto(ok, &rets, next);
            }
            Term::TailCall(c, l) => self.call(c, l, 0, true, false),
            Term::Trap(c) => {
                self.op(Opc::Trap, c as u16, 0, 0, 0);
            }
        }
    }
    fn switch(&mut self, val: Value, cases: List<(i64, Target)>, default: Target) {
        let bits = self.f.ty(val).scalar_bits();
        let mut list: Vec<(u64, Fix)> = vec![];
        for (c, t) in &self.f.cases[cases] {
            let c = *c as u64 & sem::mask(bits);
            if list.iter().all(|l| l.0 != c) {
                let to = self.side(*t, &[]);
                list.push((c, to));
            }
        }
        let other = self.side(default, &[]);
        list.sort_by_key(|l| l.0);
        let v = self.r(val);
        let at = self.code.pool.len();
        let pooled = |p: usize, x: Fix| match x {
            Fix::Jump(_, b) => Fix::PoolBlock(p, b),
            Fix::Stub(s) => Fix::PoolStub(p, s),
            x => x,
        };
        let (lo, hi) = (list.first().map_or(0, |l| l.0), list.last().map_or(0, |l| l.0));
        let span = hi.wrapping_sub(lo).saturating_add(1);
        if !list.is_empty() && lo <= u32::MAX as u64 && span <= 4 * list.len() as u64 + 8 {
            self.code.pool.extend([lo as u32, span as u32]);
            for j in 0..span {
                let x = list.binary_search_by_key(&(lo + j), |l| l.0).map_or(other, |k| list[k].1);
                self.fixups.push((0, pooled(self.code.pool.len(), x)));
                self.code.pool.push(0);
            }
            let i = self.op(Opc::Table, 0, v, at as u32, 0);
            self.fixups.push((i, other));
        } else {
            self.code.pool.push(list.len() as u32);
            for (c, x) in list {
                self.code.pool.extend([c as u32, (c >> 32) as u32]);
                self.fixups.push((0, pooled(self.code.pool.len(), x)));
                self.code.pool.push(0);
            }
            let i = self.op(Opc::Switch, 0, v, at as u32, 0);
            self.fixups.push((i, other));
        }
    }

    fn generic(&mut self, i: InstId, dst: u32) {
        let n = &self.f.insts[i];
        let mut operands = vec![];
        self.f.operands(&n.op, |v| operands.push((v, self.f.ty(v), self.reg[v.0 as usize])));
        self.code.generic.push(GenericOp { inst: n.op, ty: self.f.ty(n.first), count: n.count, dst, operands });
        self.op(Opc::Generic, 0, self.code.generic.len() as u32 - 1, 0, 0);
    }
    fn address(&mut self, p: Value, off: i32, w: u32, load: bool) -> (Option<Opc>, u16, u32, u32) {
        if !self.folded[p.0 as usize] {
            return (None, 0, self.r(p), off as u32);
        }
        let Some(Inst::Addr { base, index, scale, disp }) = self.f.def_inst(p) else { unreachable!() };
        let disp = disp + off;
        let b = self.r(base);
        if index.is_none() {
            return (None, 0, b, disp as u32);
        }
        let ix = self.r(index);
        let fused = match (w, load) {
            (1, true) => Some(Opc::Ldx8),
            (4, true) => Some(Opc::Ldx32),
            (8, true) => Some(Opc::Ldx64),
            (1, false) => Some(Opc::Stx8),
            (4, false) => Some(Opc::Stx32),
            (8, false) => Some(Opc::Stx64),
            _ => None,
        };
        if disp == 0 && fused.is_some() {
            return (fused, scale as u16, b, ix);
        }
        let t = self.tmp + TEMPS;
        self.op(Opc::AddrX, scale as u16, t, b, ix);
        (None, 0, t, disp as u32)
    }

    fn cut(&mut self, d: u32) {
        if self.narrow {
            self.op(Opc::Trunc32, 0, d, d, 0);
        }
    }

    fn inst(&mut self, i: InstId, global: &mut dyn FnMut(GlobalId) -> u64) {
        use Inst::*;
        let f = self.f;
        let n = f.insts[i];
        if n.count > 0 && self.folded[n.first.0 as usize] {
            return;
        }
        if n.op.is_const() {
            if self.in_reg[n.first.0 as usize] {
                let d = self.alloc(n.first);
                self.constant(d, n.first);
            }
            return;
        }
        let d = if n.count > 0 { self.alloc(n.first) } else { 0 };
        let d2 = if n.count == 2 { self.alloc(Value(n.first.0 + 1)) } else { 0 };
        if let Some((o, a, imm, x)) = self.imm_operand(&n.op) {
            let a = self.r(a);
            self.op(o, x, d, a, imm);
            return;
        }
        let ty = if n.count > 0 { f.ty(n.first) } else { Type::B1 };
        let bits = ty.scalar_bits();
        let mx = 64 - bits as u16;
        match n.op {
            Nop | Prefetch(_) | Pause | Fence(_) | Assume(_) | Valid(..) => {}
            Iconst(..) | Fconst(..) | Vconst(..) => unreachable!(),
            GlobalAddr(g, o) => {
                let a = global(g).wrapping_add(o as i64 as u64) & sem::mask(bits);
                self.word(d, a);
            }
            FuncAddr(g) => self.word(d, crate::memory::func_addr(self.narrow, FuncId(g.0 + self.skipped))),
            SlotAddr(s, o) => {
                self.op(Opc::SlotAddr, 0, d, (self.slots[s.0 as usize] as i64 + o as i64) as u32, 0);
                self.cut(d);
            }
            ThreadPtr => {
                self.op(Opc::ThreadPtr, 0, d, 0, 0);
            }
            Bin(o, a, b) => {
                if o.is_div() && ty.is_vector() {
                    return self.generic(i, d);
                }
                let (a, b) = (self.r(a), self.r(b));
                let native = if ty.is_vector() { vector_bin(o, ty) } else { scalar_bin(o, ty) };
                match native {
                    Some((k, _)) if ty.is_vector() => return self.vector(k, ty, d, a, b),
                    Some((k, x)) => self.op(k, x, d, a, b),
                    None if ty.is_vector() => return self.generic(i, d),
                    None => self.op(Opc::Scalar, o as u16 | (ty.0 as u16) << 8, d, a, b),
                };
            }
            Un(o, a) => {
                let from = f.ty(a);
                let a = self.r(a);
                match o {
                    UnOp::MoveMask if from.scalar() == Type::I8 && from.lanes() <= 32 => self.op(Opc::VMask, from.lanes() as u16, d, a, 0),
                    _ if from.is_vector() => return self.generic(i, d),
                    _ => self.op(Opc::Unary, o as u16 | (ty.0 as u16) << 8, d, a, 0),
                };
            }
            Cast(o, to, a) => {
                let from = f.ty(a);
                let r = self.r(a);
                if o == CastOp::Bitcast && (from.is_vector() || to.is_vector()) {
                    if from.is_vector() && to.is_vector() {
                        self.copy(words(to), d, r);
                    } else {
                        return self.generic(i, d);
                    }
                } else if to.is_vector() {
                    return self.generic(i, d);
                } else {
                    match o {
                        CastOp::Zext | CastOp::Bitcast | CastOp::PtrToInt | CastOp::IntToPtr if bits >= from.scalar_bits() => self.op(Opc::Mov, 0, d, r, 0),
                        CastOp::Trunc | CastOp::Exact | CastOp::IntToPtr if bits == 32 => self.op(Opc::Trunc32, 0, d, r, 0),
                        CastOp::Trunc => self.op(Opc::AndI, 0, d, r, sem::mask(bits) as u32),
                        CastOp::Sext => self.op(Opc::Sext, 64 - from.scalar_bits() as u16, d, r, 64 - bits),
                        _ => self.op(Opc::Cast, o as u16, d, r, from.0 as u32 | (to.0 as u32) << 8),
                    };
                }
            }
            Cmp(cc, a, b) => {
                let t = f.ty(a);
                if t.is_vector() {
                    let (a, b) = (self.r(a), self.r(b));
                    let (a, b) = if t.scalar() == Type::B1 { (b, a) } else { (a, b) };
                    return match cc {
                        Cc::Eq => self.vector(Opc::VEq, t, d, a, b),
                        Cc::Sgt => self.vector(Opc::VSgt, t, d, a, b),
                        Cc::Slt => self.vector(Opc::VSgt, t, d, b, a),
                        Cc::Ugt if t.scalar() != Type::B1 => self.vector(Opc::VUgt, t, d, a, b),
                        Cc::Ult if t.scalar() != Type::B1 => self.vector(Opc::VUgt, t, d, b, a),
                        _ => self.generic(i, d),
                    };
                }
                let (cc, a, b) = if matches!(cc, Cc::Ugt | Cc::Uge | Cc::Sgt | Cc::Sge) { (cc.swap(), b, a) } else { (cc, a, b) };
                let (a, b) = (self.r(a), self.r(b));
                let k = match cc {
                    Cc::Eq => Opc::SetEq,
                    Cc::Ne => Opc::SetNe,
                    Cc::Ult => Opc::SetUlt,
                    Cc::Ule => Opc::SetUle,
                    Cc::Slt => Opc::SetSlt,
                    _ => Opc::SetSle,
                };
                self.op(k, 64 - t.scalar_bits() as u16, d, a, b);
            }
            Fcmp(cc, a, b) => {
                let t = f.ty(a);
                if t.is_vector() {
                    return self.generic(i, d);
                }
                let (a, b) = (self.r(a), self.r(b));
                self.op(Opc::Fcmp, cc as u16 | (t.0 as u16) << 8, d, a, b);
            }
            Select(c, a, b) => {
                if f.ty(c).is_vector() {
                    return self.generic(i, d);
                }
                let (c, a, b) = (self.r(c), self.r(a), self.r(b));
                for k in (0..words(ty)).step_by(4) {
                    self.op(if ty.is_vector() { Opc::Sel4 } else { Opc::Sel }, 0, d + k, c, a + k);
                    self.op(Opc::Ext, 0, b + k, 0, 0);
                }
            }
            Ck(o, a, b) => {
                let (a, b) = (self.r(a), self.r(b));
                let k = match (o, bits) {
                    (CkOp::SAdd, 64) => Opc::CkSAdd64,
                    (CkOp::UAdd, 64) => Opc::CkUAdd64,
                    (CkOp::SSub, 64) => Opc::CkSSub64,
                    (CkOp::USub, _) => Opc::CkUSub64,
                    (CkOp::SMul, 64) => Opc::CkSMul64,
                    (CkOp::UMul, 64) => Opc::CkUMul64,
                    (CkOp::SAdd, 32) => Opc::CkSAdd32,
                    (CkOp::SSub, 32) => Opc::CkSSub32,
                    _ => {
                        self.op(Opc::CkGeneric, o as u16 | (ty.0 as u16) << 8, d, a, b);
                        return;
                    }
                };
                self.op(k, mx, d, a, b);
            }
            Check(c, code) => {
                self.stubs.push(Stub::Trap(code, f.spans[i]));
                let to = Fix::Stub(self.stubs.len() - 1);
                self.branch_if(c, false, to);
            }
            Addr { base, index, scale, disp } => {
                let b = self.r(base);
                if index.is_none() {
                    self.op(Opc::AddI64, 0, d, b, disp as u32);
                    self.cut(d);
                    return;
                }
                let ix = self.r(index);
                if scale <= u16::MAX as u32 {
                    self.op(Opc::AddrX, scale as u16, d, b, ix);
                } else {
                    let t = self.tmp + TEMPS;
                    let s = self.tmp + TEMPS + 1;
                    self.word(s, scale as u64);
                    self.op(Opc::Mul64, 0, t, ix, s);
                    self.op(Opc::Add64, 0, d, b, t);
                }
                if disp != 0 {
                    self.op(Opc::AddI64, 0, d, d, disp as u32);
                }
                self.cut(d);
            }
            Load(ty, p, o, _) => self.load(ty, d, p, o),
            Store(v, p, o, _) => self.store(v, p, o),
            MaskLoad(ty, k, p, o, _) => {
                let k = self.r(k);
                let (_, _, b, disp) = self.address(p, o, 0, true);
                self.op(Opc::MaskLd, ty.0 as u16, d, b, disp);
                self.op(Opc::Ext, 0, k, 0, 0);
            }
            MaskStore(v, k, p, o, _) => {
                let (ty, v, k) = (f.ty(v), self.r(v), self.r(k));
                let (_, _, b, disp) = self.address(p, o, 0, false);
                self.op(Opc::MaskSt, ty.0 as u16, v, b, disp);
                self.op(Opc::Ext, 0, k, 0, 0);
            }
            AtomicLoad(ty, p, _) => self.load(ty, d, p, 0),
            AtomicStore(v, p, _) => self.store(v, p, 0),
            MemCopy(a, b, l, _) | MemMove(a, b, l, _) | MemSet(a, b, l, _) => {
                let (a, b, l) = (self.r(a), self.r(b), self.r(l));
                let k = match n.op {
                    MemCopy(..) => Opc::MemCopy,
                    MemMove(..) => Opc::MemMove,
                    _ => Opc::MemSet,
                };
                self.op(k, 0, a, b, l);
            }
            MemEq(a, b, l) | MemCmp(a, b, l) => {
                let (a, b, l) = (self.r(a), self.r(b), self.r(l));
                self.op(if matches!(n.op, MemEq(..)) { Opc::MemEq } else { Opc::MemCmp }, 0, d, a, b);
                self.op(Opc::Ext, 0, l, 0, 0);
            }
            Call(c, args) => {
                let regs: Vec<_> = n
                    .results()
                    .map(|r| (self.alloc(r), words(f.ty(r))))
                    .collect();
                let dst = self.dst_words(regs.into_iter());
                self.call(c, args, dst, false, false);
            }
            Splat(t, a) => {
                let r = self.r(a);
                for k in (0..words(t)).step_by(4) {
                    self.op(Opc::VSplat, t.0 as u16, d + k, r, 0);
                }
            }
            ShuffleBytes(a, b) => {
                let (a, b) = (self.r(a), self.r(b));
                self.vector(Opc::VShuf, ty, d, a, b);
            }
            AtomicRmw(o, p, v, _) => {
                let (p, v) = (self.r(p), self.r(v));
                self.op(Opc::Rmw, o as u16 | (ty.0 as u16) << 8, d, p, v);
            }
            CmpXchg(p, e, v, _) => {
                let (p, e, v) = (self.r(p), self.r(e), self.r(v));
                self.op(Opc::CmpXchg, ty.0 as u16, d, d2, p);
                self.op(Opc::Ext, 0, e, v, 0);
            }
            Syscall(l) => {
                let w = self.arg_words(&f.vals[l]);
                self.op(Opc::Syscall, 0, d, w, 0);
            }
            Privileged(..) => {
                self.op(Opc::Privileged, 0, d, 0, 0);
            }
            CycleCount => {
                self.op(Opc::CycleCount, 0, d, 0, 0);
            }
            BlackBox(a) => {
                let r = self.r(a);
                self.copy(words(ty), d, r);
            }
            SwitchStack { save, to, arg, block } => {
                let (s, t, a) = (self.r(save), self.r(to), self.r(arg));
                self.op(Opc::SwitchStack, 0, d, s, t);
                let b = if block.is_some() { self.r(block) } else { 0 };
                self.op(Opc::Ext, block.is_some() as u16, a, b, 0);
            }
            Ovf(o, a, b) => {
                let (a, b) = (self.r(a), self.r(b));
                self.op(Opc::Ovf, o as u16 | (ty.0 as u16) << 8, d, a, b);
                self.op(Opc::Ext, 0, d2, 0, 0);
            }
            MulWide(signed, a, b) => {
                let (a, b) = (self.r(a), self.r(b));
                self.op(Opc::MulWide, signed as u16, d, a, b);
                self.op(Opc::Ext, 0, d2, 0, 0);
            }
            Carry(subtracts, a, b, c) => {
                let (a, b, c) = (self.r(a), self.r(b), self.r(c));
                self.op(Opc::Carry, subtracts as u16, d, a, b);
                self.op(Opc::Ext, 0, d2, c, 0);
            }
            Fma(..) | Extract(..) | Insert(..) | Shuffle(..) | Reduce(..) | Digest(..) | Sha(..) => {
                self.generic(i, d);
                self.code.ops.last_mut().unwrap().b = d2;
            }
        }
    }
    fn load(&mut self, ty: Type, d: u32, p: Value, off: i32) {
        let (fused, x, b, c) = self.address(p, off, if ty.is_vector() { 0 } else { ty.bytes() }, true);
        let k = fused.unwrap_or(match ty.bytes() {
            _ if ty.is_vector() => Opc::LdN,
            1 => Opc::Ld8,
            2 => Opc::Ld16,
            4 => Opc::Ld32,
            _ => Opc::Ld64,
        });
        self.op(k, if k == Opc::LdN { ty.bytes() as u16 } else { x }, d, b, c);
    }
    fn store(&mut self, v: Value, p: Value, off: i32) {
        let ty = self.f.ty(v);
        let v = self.r(v);
        let (fused, x, b, c) = self.address(p, off, if ty.is_vector() { 0 } else { ty.bytes() }, false);
        let k = fused.unwrap_or(match ty.bytes() {
            _ if ty.is_vector() => Opc::StN,
            1 => Opc::St8,
            2 => Opc::St16,
            4 => Opc::St32,
            _ => Opc::St64,
        });
        self.op(k, if k == Opc::StN { ty.bytes() as u16 } else { x }, v, b, c);
    }
}

fn scalar_bin(o: BinOp, ty: Type) -> Option<(Opc, u16)> {
    use BinOp::*;
    let bits = ty.scalar_bits();
    let m = 64 - bits as u16;
    let by = |w64, w32| match bits {
        64 => Some((w64, 0)),
        32 => Some((w32, 0)),
        _ => None,
    };
    let modular = |w64, w32, any| by(w64, w32).or(Some((any, m)));
    match o {
        Add => modular(Opc::Add64, Opc::Add32, Opc::AddM),
        Sub => modular(Opc::Sub64, Opc::Sub32, Opc::SubM),
        Mul => modular(Opc::Mul64, Opc::Mul32, Opc::MulM),
        And => Some((Opc::And, 0)),
        Or => Some((Opc::Or, 0)),
        Xor => Some((Opc::Xor, 0)),
        AndNot => Some((Opc::AndNot, 0)),
        Shl => by(Opc::Shl64, Opc::Shl32),
        LShr => by(Opc::LShr64, Opc::LShr32),
        AShr => by(Opc::AShr64, Opc::AShr32),
        UMin => Some((Opc::UMin, 0)),
        UMax => Some((Opc::UMax, 0)),
        SMin if bits == 64 => Some((Opc::SMin64, 0)),
        SMax if bits == 64 => Some((Opc::SMax64, 0)),
        UDiv => Some((Opc::UDiv, 0)),
        URem => Some((Opc::URem, 0)),
        SDiv => by(Opc::SDiv64, Opc::SDiv32),
        SRem => by(Opc::SRem64, Opc::SRem32),
        FAdd => by(Opc::FAdd64, Opc::FAdd32),
        FSub => by(Opc::FSub64, Opc::FSub32),
        FMul => by(Opc::FMul64, Opc::FMul32),
        FDiv => by(Opc::FDiv64, Opc::FDiv32),
        _ => None,
    }
}
fn vector_bin(o: BinOp, ty: Type) -> Option<(Opc, u16)> {
    use BinOp::*;
    let k = match o {
        Add | Sub if ty.scalar() == Type::B1 => Opc::VXor,
        Add => Opc::VAdd,
        Sub => Opc::VSub,
        And => Opc::VAnd,
        Or => Opc::VOr,
        Xor => Opc::VXor,
        AndNot => Opc::VAndNot,
        UMin => Opc::VUMin,
        UMax => Opc::VUMax,
        FAdd => Opc::VFAdd,
        FSub => Opc::VFSub,
        FMul => Opc::VFMul,
        _ => return None,
    };
    Some((k, ty.0 as u16))
}

