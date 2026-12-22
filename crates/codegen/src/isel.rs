use crate::Ctx;
use crate::mir::*;
use crate::x64::{MFunc, MInst, Op};
use dream_base::{BitSet, FxHashMap, IndexVec, List, Span};
use dream_cpu::{Kind, Width};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;
use dream_x64::abi::{self, Place};

#[derive(Clone, Copy, Debug)]
pub struct Am {
    pub base: Option<VReg>,
    pub index: Option<VReg>,
    pub scale: u8,
    pub sym: MSym,
    pub target: u32,
    pub disp: i32,
}
impl Am {
    pub const NONE: Am = Am { base: None, index: None, scale: 1, sym: MSym::None, target: 0, disp: 0 };
    pub fn base(v: VReg, disp: i32) -> Am {
        Am { base: Some(v), disp, ..Am::NONE }
    }
    pub fn offset(mut self, by: i32) -> Am {
        self.disp += by;
        self
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Src {
    R(VReg),
    I(i32),
    M(Am),
}

struct Built {
    id: MBlock,
    rev: std::ops::Range<u32>,
    params: List<VReg>,
    succs: List<Succ>,
}

pub struct Isel<'a> {
    pub m: &'a Module,
    pub f: &'a Function,
    pub cx: &'a Ctx<'a>,
    pub out: MFunc,
    vmap: Vec<VReg>,
    pub uses: Vec<u32>,
    local_use: Vec<u32>,
    foldable: BitSet,
    inst_block: Vec<Block>,
    epoch: Vec<u32>,
    pos: Vec<u32>,
    done: BitSet,
    pub group: Vec<MInst>,
    rev: Vec<MInst>,
    consts: FxHashMap<(Remat, u8), VReg>,
    pub cur: Block,
    cur_epoch: u32,
    pub root_pos: u32,
    folding: Vec<InstId>,
    pinned: bool,
    pub at: u32,
    mblock: IndexVec<Block, MBlock>,
    next_block: u32,
    built: Vec<Built>,
    loops: Loops,
    cfg: Cfg,
}

pub fn select(m: &Module, f: &Function, cx: &Ctx) -> MFunc {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let order = contiguous_order(&cfg, &loops, f.blocks.len());
    let nv = f.values.len();
    let ni = f.insts.len();
    let mut s = Isel {
        m,
        f,
        cx,
        out: MFunc { fallible: f.sig.errs.is_some(), ..Default::default() },
        vmap: vec![VReg::NONE; nv],
        uses: vec![0; nv],
        local_use: vec![0; nv],
        foldable: BitSet::new(nv),
        inst_block: vec![Block::NONE; ni],
        epoch: vec![0; ni],
        pos: vec![0; ni],
        done: BitSet::new(ni),
        group: vec![],
        rev: Vec::with_capacity(ni * 2),
        consts: FxHashMap::default(),
        cur: Block(0),
        cur_epoch: 0,
        root_pos: 0,
        folding: vec![],
        pinned: false,
        at: u32::MAX,
        mblock: IndexVec::from_elem(MBlock::NONE, f.blocks.len()),
        next_block: order.len() as u32,
        built: Vec::with_capacity(order.len()),
        loops,
        cfg,
    };
    s.out.slots = f.slots.iter().map(|s| (s.size, s.align_log2)).collect();
    s.out.regs.raw.push(VReg::NONE);
    s.scan(&order);
    for (i, &b) in order.iter().enumerate() {
        s.mblock[b] = MBlock(i as u32);
    }
    for &b in order.iter().rev() {
        s.block(b);
    }
    s.finish()
}

fn contiguous_order(cfg: &Cfg, loops: &Loops, n: usize) -> Vec<Block> {
    if loops.loops.is_empty() {
        return cfg.rpo.clone();
    }
    fn emit(b: Block, inside: cfg::LoopId, loops: &Loops, seen: &mut BitSet, out: &mut Vec<Block>) {
        if seen.contains(b.0 as usize) {
            return;
        }
        let l = loops.of[b];
        if l.is_some() && l != inside && loops.loops[l].header == b {
            for i in 0..loops.loops[l].blocks.len() {
                emit(loops.loops[l].blocks[i], l, loops, seen, out);
            }
        } else {
            seen.insert(b.0 as usize);
            out.push(b);
        }
    }
    let mut out = Vec::with_capacity(cfg.rpo.len());
    let mut seen = BitSet::new(n);
    for &b in &cfg.rpo {
        emit(b, cfg::LoopId::NONE, loops, &mut seen, &mut out);
    }
    out
}

pub fn class_of(ty: Type) -> Class {
    if ty.is_gpr() { Class::Gpr } else { Class::Vec }
}
pub fn parts_of(ty: Type) -> u32 {
    if ty.is_gpr() { 1 } else { ty.bytes().div_ceil(32).max(1) }
}
pub fn part_bytes(ty: Type) -> u8 {
    if ty.is_gpr() { 8 } else { ty.bytes().clamp(4, 32) as u8 }
}
fn reaches(offset: i32) -> bool {
    offset.unsigned_abs() < 1 << 30
}
pub fn near(offset: i32) -> bool {
    (-(1 << 20)..1 << 24).contains(&offset)
}
pub fn alu_size(ty: Type) -> u8 {
    if ty.scalar_bytes() == 8 { 8 } else { 4 }
}

impl<'a> Isel<'a> {
    fn scan(&mut self, order: &[Block]) {
        let f = self.f;
        let mut addrs = vec![];
        let mut addr_uses = vec![0u32; f.values.len()];
        for &b in order {
            let bd = &f.blocks[b];
            let mut epoch = 0;
            for (k, &i) in bd.insts.iter().enumerate() {
                let op = &f.insts[i].op;
                let ix = i.0 as usize;
                self.inst_block[ix] = b;
                self.epoch[ix] = epoch;
                self.pos[ix] = k as u32 + 1;
                f.operands(op, |v| {
                    self.uses[v.0 as usize] += 1;
                    if self.def_block(v) == b {
                        self.local_use[v.0 as usize] = k as u32 + 1;
                    }
                });
                match *op {
                    Inst::Load(_, p, ..) | Inst::Store(_, p, ..) | Inst::AtomicLoad(_, p, _) | Inst::AtomicStore(_, p, _) | Inst::AtomicRmw(_, p, ..) | Inst::Prefetch(p) => addr_uses[p.0 as usize] += 1,
                    Inst::Addr { .. } => addrs.push(i),
                    _ => {}
                }
                epoch += op.writes_mem() as u32;
            }
            f.term_operands(&bd.term, |v| self.uses[v.0 as usize] += 1);
        }
        for &i in addrs.iter().rev() {
            let v = f.insts[i].first;
            let Inst::Addr { base, index, scale, .. } = f.insts[i].op else { unreachable!() };
            let n = self.uses[v.0 as usize];
            let cheap = index.is_none() || matches!(scale, 1 | 2 | 4 | 8);
            if addr_uses[v.0 as usize] == n && (cheap || n == 1) {
                self.foldable.insert(v.0 as usize);
                addr_uses[base.0 as usize] += 1;
            }
        }
    }
    pub fn def_block(&self, v: Value) -> Block {
        match self.f.values[v].def {
            Def::Inst(i, _) => self.inst_block[i.0 as usize],
            Def::Param(b, _) => b,
        }
    }

    fn finish(mut self) -> MFunc {
        self.built.reverse();
        self.prune();
        let n = self.built.len();
        let mut new_id: IndexVec<MBlock, MBlock> = IndexVec::from_elem(MBlock::NONE, self.next_block as usize);
        for (i, b) in self.built.iter().enumerate() {
            new_id[b.id] = MBlock(i as u32);
        }
        self.out.insts.reserve(self.rev.len());
        let succs = std::mem::take(&mut self.out.succs);
        for b in &mut self.built {
            b.succs = self.out.succs.extend(succs[b.succs].iter().map(|s| Succ { block: new_id[s.block], ..*s }));
            let start = self.out.insts.len() as u32;
            self.out.insts.extend(self.rev[b.rev.start as usize..b.rev.end as usize].iter().rev());
            let end = self.out.insts.len() as u32;
            self.out.blocks.push(MBlockData { insts: start..end, params: b.params, succs: b.succs, preds: 0, freq: 0.0, depth: 0 });
        }
        for i in 0..n {
            let l = self.out.blocks.raw[i].succs;
            for k in l.range() {
                let t = self.out.succs.raw[k].block;
                self.out.blocks[t].preds += 1;
            }
        }
        self.out
    }

    fn prune(&mut self) {
        let mut index: IndexVec<MBlock, u32> = IndexVec::from_elem(u32::MAX, self.next_block as usize);
        for (i, b) in self.built.iter().enumerate() {
            index[b.id] = i as u32;
        }
        let mut seen = vec![false; self.built.len()];
        let mut work = vec![0];
        seen[0] = true;
        while let Some(i) = work.pop() {
            for s in &self.out.succs[self.built[i].succs] {
                let k = index[s.block] as usize;
                if !seen[k] {
                    seen[k] = true;
                    work.push(k);
                }
            }
        }
        let mut seen = seen.into_iter();
        self.built.retain(|_| seen.next().unwrap());
    }

    pub fn ty(&self, v: Value) -> Type {
        self.f.ty(v)
    }
    pub fn def(&self, v: Value) -> Option<Inst> {
        self.f.def_inst(v)
    }
    pub fn iconst(&self, v: Value) -> Option<i64> {
        self.f.as_iconst(v)
    }
    pub fn imm32(&self, v: Value) -> Option<i32> {
        let c = self.iconst(v)?;
        i32::try_from(c).ok()
    }
    pub fn single(&self, v: Value) -> bool {
        self.uses[v.0 as usize] == 1
    }

    pub fn gpr(&mut self) -> VReg {
        self.out.vreg(Class::Gpr, 8)
    }
    pub fn vec(&mut self, bytes: u8) -> VReg {
        self.out.vreg(Class::Vec, bytes)
    }
    pub fn constant(&mut self, r: Remat, bytes: u8) -> VReg {
        if let Some(&v) = self.consts.get(&(r, bytes)) {
            return v;
        }
        let class = match r {
            Remat::Rodata { .. } | Remat::Zero | Remat::Ones => Class::Vec,
            _ => Class::Gpr,
        };
        let remat = self.out.remats.len() as u32;
        self.out.remats.push(r);
        let v = self.out.vregs.push(VData { class, bytes, remat });
        self.consts.insert((r, bytes), v);
        v
    }
    pub fn int(&mut self, c: i64) -> VReg {
        self.constant(Remat::Int(c), 8)
    }
    pub fn rodata(&mut self, data: &[u8]) -> VReg {
        let n = data.len();
        if data.iter().all(|b| *b == 0) {
            return self.constant(Remat::Zero, n.max(4) as u8);
        }
        if n >= 16 && data.iter().all(|b| *b == 0xff) {
            return self.constant(Remat::Ones, n as u8);
        }
        let mut full = [0u8; 32];
        full[..n].copy_from_slice(data);
        let n = n.max(4);
        let off = self.out.rodata.add(&full[..n]);
        let load = match n {
            4 => ConstLoad::Scalar32,
            8 => ConstLoad::Scalar64,
            _ => ConstLoad::Full,
        };
        self.constant(Remat::Rodata { off, load }, n as u8)
    }

    pub fn constant_bytes(&self, v: Value) -> Option<[u8; 8]> {
        match self.def(v)? {
            Inst::Iconst(Type::B1, c) => Some((c & 1).to_le_bytes()),
            Inst::Iconst(_, c) => Some(c.to_le_bytes()),
            Inst::Fconst(_, c) => Some(c.to_le_bytes()),
            _ => None,
        }
    }
    fn const_parts(&mut self, v: Value) -> Option<VReg> {
        let op = self.def(v)?;
        Some(match op {
            Inst::Iconst(Type::I32, c) => self.int(c as u32 as i64),
            Inst::Iconst(ty, c) => self.int(if ty.scalar_bits() < 32 { c as i32 as u32 as i64 } else { c }),
            Inst::Fconst(Type::F32, b) => self.rodata(&(b as u32).to_le_bytes()),
            Inst::Fconst(_, b) => self.rodata(&b.to_le_bytes()),
            Inst::Vconst(ty, c) => {
                let data = &self.f.consts[c];
                let step = part_bytes(ty) as usize;
                if parts_of(ty) == 1 {
                    self.rodata(data)
                } else {
                    let vs: Vec<VReg> = data.chunks(step).map(|d| self.rodata(d)).collect();
                    let first = self.out.vregs.next_id();
                    for v in vs {
                        let d = self.out.vregs[v];
                        self.out.vregs.push(d);
                    }
                    first
                }
            }
            Inst::Splat(ty, x) => {
                let lane = self.constant_bytes(x)?;
                let bytes = part_bytes(ty) as usize;
                let lane = &lane[..ty.scalar_bytes() as usize];
                let data: Vec<u8> = lane.iter().copied().cycle().take(bytes.min(ty.bytes() as usize)).collect();
                let r = self.rodata(&data);
                if parts_of(ty) == 1 {
                    return Some(r);
                }
                let first = self.out.vregs.next_id();
                for _ in 0..parts_of(ty) {
                    let d = self.out.vregs[r];
                    self.out.vregs.push(d);
                }
                first
            }
            Inst::GlobalAddr(g, o) if near(o) => self.constant(Remat::Global(g, o), 8),
            Inst::FuncAddr(g) => self.constant(Remat::Func(g), 8),
            Inst::SlotAddr(s, o) if self.f.slots[s].align_log2 <= 4 && near(o) => self.constant(Remat::Slot(s.0, o), 8),
            _ => return None,
        })
    }
    pub fn part(&mut self, v: Value, k: u32) -> VReg {
        let first = self.vmap[v.0 as usize];
        if first.is_some() {
            return VReg(first.0 + k);
        }
        let first = match self.const_parts(v) {
            Some(r) => r,
            None => {
                let ty = self.ty(v);
                let first = self.out.vregs.next_id();
                for _ in 0..parts_of(ty) {
                    self.out.vreg(class_of(ty), part_bytes(ty));
                }
                first
            }
        };
        self.vmap[v.0 as usize] = first;
        VReg(first.0 + k)
    }
    pub fn reg(&mut self, v: Value) -> VReg {
        self.part(v, 0)
    }
    pub fn needed(&self, v: Value) -> bool {
        self.vmap[v.0 as usize].is_some()
    }

    pub fn push(&mut self, mut i: MInst, defs: &[Opnd], uses: &[Opnd]) {
        i.ops = self.out.ops.len() as u32;
        i.ndefs = defs.len() as u8;
        i.nuses = uses.len() as u8;
        i.at = self.at;
        self.out.ops.extend_from_slice(defs);
        self.out.ops.extend_from_slice(uses);
        self.group.push(i);
    }
    pub fn push_mem(&mut self, mut i: MInst, defs: &[Opnd], uses: &[Opnd], am: Am) {
        let mut u: [Opnd; 8] = [Opnd::reg(VReg::NONE); 8];
        let mut n = uses.len();
        u[..n].copy_from_slice(uses);
        let d = defs.len();
        if let Some(b) = am.base {
            i.mbase = (d + n) as u8;
            u[n] = Opnd::reg(b);
            n += 1;
        }
        if let Some(x) = am.index {
            i.mindex = (d + n) as u8;
            u[n] = Opnd::reg(x);
            n += 1;
        }
        i.mscale = am.scale;
        i.msym = am.sym;
        i.mtarget = am.target;
        i.disp = am.disp;
        i.flags |= MInst::HAS_MEM;
        self.push(i, defs, &u[..n]);
    }
    pub fn push_rm(&mut self, i: MInst, defs: &[Opnd], uses: &[Opnd], rm: Src) {
        match rm {
            Src::R(r) => {
                let mut u = [Opnd::reg(VReg::NONE); 8];
                u[..uses.len()].copy_from_slice(uses);
                u[uses.len()] = Opnd::reg(r);
                self.push(i, defs, &u[..uses.len() + 1]);
            }
            Src::M(am) => self.push_mem(i, defs, uses, am),
            Src::I(_) => unreachable!(),
        }
    }

    fn readable(&self, i: InstId) -> Option<(Value, i32)> {
        let ix = i.0 as usize;
        match self.f.insts[i].op {
            Inst::Load(_, p, off, m) if self.inst_block[ix] == self.cur && self.epoch[ix] == self.cur_epoch && !m.has(Mem::VOLATILE) => Some((p, off)),
            _ => None,
        }
    }
    pub fn loaded_part(&self, op: &Inst) -> Option<(Value, i32)> {
        let Inst::Shuffle(a, _, m) = *op else { return None };
        let lanes = &self.f.consts[m];
        let first = lanes[0];
        let whole = self.ty(a);
        if lanes.len() < 2 || first as usize + lanes.len() > whole.lanes() as usize || lanes.iter().enumerate().any(|(k, l)| *l as usize != first as usize + k) {
            return None;
        }
        let Def::Inst(i, _) = self.f.values[a].def else { return None };
        let (p, off) = self.readable(i)?;
        Some((p, off.checked_add((first as u32 * whole.scalar_bytes()) as i32)?))
    }
    pub fn load_source(&self, v: Value) -> Option<(InstId, Value, i32)> {
        let Def::Inst(i, _) = self.f.values[v].def else { return None };
        if !self.single(v) || self.needed(v) || self.inst_block[i.0 as usize] != self.cur || self.done.contains(i.0 as usize) {
            return None;
        }
        let (p, off) = self.readable(i).or_else(|| self.loaded_part(&self.f.insts[i].op))?;
        Some((i, p, off))
    }
    pub fn load_foldable(&self, v: Value) -> bool {
        self.load_source(v).is_some()
    }
    pub fn fold_load(&mut self, v: Value) -> Option<Am> {
        let (i, p, off) = self.load_source(v)?;
        self.done.insert(i.0 as usize);
        Some(self.amode(p, off))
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
            match self.def(v) {
                Some(Inst::Addr { base, index, scale, disp }) if self.foldable.contains(v.0 as usize) && !self.needed(v) => {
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
                }
                Some(Inst::SlotAddr(s, o)) if self.f.slots[s].align_log2 <= 4 => {
                    let Some(d) = am.disp.checked_add(o).filter(|d| near(*d)) else { break };
                    am.disp = d;
                    am.sym = MSym::Slot;
                    am.target = s.0;
                    return am;
                }
                Some(Inst::GlobalAddr(g, o)) => {
                    let Some(d) = am.disp.checked_add(o).filter(|d| near(*d)) else { break };
                    am.disp = d;
                    am.sym = MSym::Global;
                    am.target = g.0;
                    return am;
                }
                Some(Inst::Cast(CastOp::IntToPtr, _, x)) if self.iconst(x).is_none() => v = x,
                _ => break,
            }
        }
        am.base = Some(self.reg(v));
        am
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
        if am.index.is_some() {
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
            self.shift_imm(dream_x64::Shift::Shl, 8, t, r, scale.trailing_zeros() as u8);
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
        let Some(op) = self.def(v) else { return false };
        if ty == Type::I32 {
            return match op {
                Inst::Bin(..) | Inst::Load(..) | Inst::Select(..) | Inst::Iconst(..) | Inst::Ck(..) | Inst::Un(..) => true,
                Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::FpToSi | CastOp::FpToUi, ..) => true,
                _ => false,
            };
        }
        match op {
            Inst::Load(..) => !ty.is_vector() && ty != Type::I64,
            Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::URem, ..) => matches!(ty, Type::I8 | Type::I16),
            Inst::Iconst(_, c) => c >= 0,
            _ => false,
        }
    }

    pub fn copy(&mut self, d: VReg, s: VReg) {
        self.push(MInst::new(Op::Copy, 8), &[Opnd::reg(d)], &[Opnd::reg(s)]);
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
    pub fn shift_imm(&mut self, k: dream_x64::Shift, size: u8, d: VReg, s: VReg, n: u8) {
        let i = MInst { sub: k as u8, imm: n as i32, ..MInst::new(Op::ShiftImm, size) };
        self.push(i, &[Opnd::tied(d, 1)], &[Opnd::reg(s)]);
    }
    pub fn imul_imm(&mut self, size: u8, d: VReg, s: Src, c: i32) {
        self.push_rm(MInst { imm: c, ..MInst::new(Op::ImulImm, size) }, &[Opnd::reg(d)], &[], s);
    }
    pub fn trap_if(&mut self, c: u8, code: TrapCode) {
        if c == cc::FALSE {
            return;
        }
        let span = if self.at == u32::MAX { Span::NONE } else { self.out.spans[self.at as usize] };
        self.out.traps.push((code, span));
        let t = self.out.traps.len() as i32 - 1;
        self.push(MInst { sub: c, imm: t, flags: MInst::EFFECT, ..MInst::new(Op::TrapIf, 8) }, &[], &[]);
    }

    fn flush(&mut self) {
        self.folding.clear();
        while let Some(i) = self.group.pop() {
            self.rev.push(i);
        }
    }
    fn span(&mut self, s: Span) {
        if self.at != u32::MAX && self.out.spans.get(self.at as usize) == Some(&s) {
            return;
        }
        self.at = self.out.spans.len() as u32;
        self.out.spans.push(s);
    }

    fn unused_between(&self, i: InstId, pure_only: bool) -> bool {
        const LIMIT: u32 = 24;
        let ix = i.0 as usize;
        if self.pinned || self.inst_block[ix] != self.cur || self.done.contains(ix) {
            return false;
        }
        let node = &self.f.insts[i];
        let from = self.pos[ix];
        if !pure_only && node.results().all(|v| self.local_use[v.0 as usize] <= from) {
            return true;
        }
        let insts = &self.f.blocks[self.cur].insts;
        let to = self.root_pos.min(insts.len() as u32 + 1);
        if to - from > LIMIT {
            return false;
        }
        insts[from as usize..to as usize - 1].iter().all(|&j| {
            let op = &self.f.insts[j].op;
            if *op == Inst::Nop || self.done.contains(j.0 as usize) || self.folding.contains(&j) {
                return true;
            }
            let mut clear = !pure_only || op.is_pure() || matches!(op, Inst::Assume(_));
            self.f.operands(op, |v| clear &= !matches!(self.f.values[v].def, Def::Inst(x, _) if x == i));
            clear
        })
    }
    pub fn can_sink(&self, i: InstId) -> bool {
        self.unused_between(i, false)
    }
    pub fn can_sink_effect(&self, i: InstId) -> bool {
        self.unused_between(i, true)
    }
    pub fn can_sink_value(&self, v: Value) -> bool {
        match self.f.values[v].def {
            Def::Inst(i, 0) => self.f.insts[i].op.is_pure() && self.can_sink(i),
            _ => false,
        }
    }
    pub fn mark_done(&mut self, i: InstId) {
        self.done.insert(i.0 as usize);
    }
    pub fn mark_folding(&mut self, v: Value) {
        if self.single(v)
            && !self.needed(v)
            && let Def::Inst(i, _) = self.f.values[v].def
        {
            self.folding.push(i);
        }
    }
    pub fn try_sink(&mut self, v: Value) -> bool {
        if !self.can_sink_value(v) {
            return false;
        }
        let Def::Inst(i, _) = self.f.values[v].def else { unreachable!() };
        self.mark_done(i);
        self.inst(i);
        true
    }

    fn block(&mut self, b: Block) {
        self.cur = b;
        let bd = &self.f.blocks[b];
        let id = self.mblock[b];
        self.cur_epoch = u32::MAX;
        let mut epoch = 0;
        for &i in bd.insts.iter().rev() {
            if self.f.insts[i].op != Inst::Nop {
                epoch = self.epoch[i.0 as usize] + self.f.insts[i].op.writes_mem() as u32;
                break;
            }
        }
        self.cur_epoch = epoch;
        self.root_pos = bd.insts.len() as u32 + 1;
        self.span(bd.term_span);
        let succs = self.terminator(b);
        let start = self.rev.len() as u32;
        self.flush();
        for &i in bd.insts.iter().rev() {
            let ix = i.0 as usize;
            let node = &self.f.insts[i];
            if self.done.contains(ix) || node.op == Inst::Nop {
                continue;
            }
            if !node.op.has_effect() && !node.results().any(|v| self.needed(v)) {
                continue;
            }
            self.cur_epoch = self.epoch[ix];
            self.root_pos = self.pos[ix];
            self.span(self.f.spans[i]);
            self.done.insert(ix);
            self.inst(i);
            self.flush();
        }
        if b == Function::ENTRY {
            self.entry();
            self.flush();
        }
        let end = self.rev.len() as u32;
        let mut params = vec![];
        if b != Function::ENTRY {
            for &p in &bd.params {
                if self.needed(p) {
                    let r = self.reg(p);
                    params.extend((0..parts_of(self.ty(p))).map(|k| VReg(r.0 + k)));
                }
            }
        }
        let params = self.out.regs.extend(params);
        self.built.push(Built { id, rev: start..end, params, succs });
    }

    fn entry(&mut self) {
        let f = self.f;
        let asg = abi::args(&f.sig.params);
        self.out.in_args = asg.stack;
        let mut defs = vec![];
        for ((&p, pl), sp) in f.blocks[Function::ENTRY].params.iter().zip(&asg.places).zip(&f.sig.params) {
            if !self.needed(p) {
                continue;
            }
            assert!(parts_of(self.ty(p)) == 1, "vector parameters wider than 32 bytes are not supported by the calling convention");
            let v = self.reg(p);
            if sp.has(Param::CTX) {
                self.out.ctx = Some(v);
            }
            match *pl {
                Place::Reg(r) => defs.push(Opnd::fixed(v, r)),
                Place::Stack(o) => self.out.in_homes.push((v, o)),
            }
        }
        self.push(MInst { flags: MInst::EFFECT, ..MInst::new(Op::Args, 8) }, &defs, &[]);
    }

    fn succ_args(&mut self, from: Block, t: Target, lead: &[VReg], out: &mut Vec<VReg>) {
        let back = self.cfg.order[t.block] <= self.cfg.order[from];
        let params = &self.f.blocks[t.block].params;
        for (k, &p) in params.iter().enumerate() {
            if back {
                self.reg(p);
            }
            if !self.needed(p) {
                continue;
            }
            let n = parts_of(self.ty(p));
            if k < lead.len() {
                assert!(n == 1);
                out.push(lead[k]);
            } else {
                let a = self.f.vals[t.args][k - lead.len()];
                for j in 0..n {
                    let r = self.part(a, j);
                    out.push(r);
                }
            }
        }
    }
    fn succ(&mut self, from: Block, t: Target, lead: &[VReg], prob: f32) -> Succ {
        let mut a = vec![];
        self.succ_args(from, t, lead, &mut a);
        let args = self.out.regs.extend(a);
        Succ { block: self.mblock[t.block], args, prob }
    }

    fn sink_increments(&mut self, t: Target) {
        if !self.cfg.dominates(t.block, self.cur) {
            return;
        }
        let params = &self.f.blocks[t.block].params;
        for k in 0..t.args.len() {
            let a = self.f.vals[t.args][k];
            let Some(Inst::Bin(BinOp::Add | BinOp::Sub, x, y)) = self.def(a) else { continue };
            if self.ty(a).is_gpr() && x == params[k] && self.imm32(y).is_some() && self.uses[a.0 as usize] > 0 {
                self.reg(a);
                self.try_sink(a);
            }
        }
    }

    fn extra_block(&mut self, succs: &[Succ]) -> MBlock {
        let start = self.rev.len() as u32;
        self.flush();
        let id = MBlock(self.next_block);
        self.next_block += 1;
        let succs = self.out.succs.extend(succs.iter().copied());
        self.built.push(Built { id, rev: start..self.rev.len() as u32, params: List::EMPTY, succs });
        id
    }

    fn probabilities(&self, b: Block, then: Block, els: Block, hint: Hint) -> f32 {
        let f = self.f;
        match hint {
            Hint::Likely => return 0.99,
            Hint::Unlikely => return 0.01,
            Hint::None => {}
        }
        let dead = |x: Block| f.blocks[x].cold || matches!(f.blocks[x].term, Term::Trap(_) | Term::Unreachable | Term::Fail(_));
        match (dead(then), dead(els)) {
            (true, false) => return 0.005,
            (false, true) => return 0.995,
            _ => {}
        }
        let l = self.loops.of[b];
        if l.is_some() {
            let (ti, ei) = (self.loops.contains(l, then), self.loops.contains(l, els));
            if ti != ei {
                return if ti { 0.9 } else { 0.1 };
            }
        }
        0.5
    }

    fn terminator(&mut self, b: Block) -> List<Succ> {
        let f = self.f;
        match f.blocks[b].term {
            Term::None => panic!("unterminated block {b}"),
            Term::Jump(t) => {
                let s = self.succ(b, t, &[], 1.0);
                self.sink_increments(t);
                self.push(MInst::new(Op::Jmp, 8), &[], &[]);
                self.out.succs.extend([s])
            }
            Term::Br { cond, then, els, hint } => {
                let p = self.probabilities(b, then.block, els.block, hint);
                let st = self.succ(b, then, &[], p);
                let se = self.succ(b, els, &[], 1.0 - p);
                if self.splits(cond).is_none() {
                    self.sink_increments(then);
                    self.sink_increments(els);
                }
                self.branch(cond, st, se)
            }
            Term::Switch { val, cases, default } => self.switch(b, val, cases, default),
            Term::Ret(l) => {
                self.ret(l, if self.out.fallible { 1 } else { 0 });
                List::EMPTY
            }
            Term::Fail(l) => {
                self.ret(l, 2);
                List::EMPTY
            }
            Term::Invoke { callee, args, ok, err } => {
                let sig = self.m.callee_sig(callee);
                let ok_p = abi::rets(&sig.rets);
                let err_p = abi::rets(sig.errs.as_ref().unwrap());
                let mut defs: Vec<Opnd> = vec![];
                let mut lead = |s: &mut Self, tys: &[Type], places: &[Place], t: Target| -> Vec<VReg> {
                    let mut out = vec![];
                    for (k, (&ty, pl)) in tys.iter().zip(places).enumerate() {
                        let Place::Reg(r) = *pl else { unreachable!() };
                        if !s.needed(f.blocks[t.block].params[k]) && s.cfg.order[t.block] > s.cfg.order[b] {
                            out.push(VReg::NONE);
                            continue;
                        }
                        let v = match defs.iter().find(|d| d.arg == r.0) {
                            Some(d) => {
                                let v = d.v;
                                s.out.vregs[v].bytes = s.out.vregs[v].bytes.max(part_bytes(ty));
                                v
                            }
                            None => {
                                let v = s.out.vreg(class_of(ty), part_bytes(ty));
                                defs.push(Opnd::fixed(v, r));
                                v
                            }
                        };
                        out.push(v);
                    }
                    out
                };
                let lo = lead(self, &sig.rets, &ok_p.places, ok);
                let le = lead(self, sig.errs.as_ref().unwrap(), &err_p.places, err);
                let se = self.succ(b, err, &le, 0.005);
                let so = self.succ(b, ok, &lo, 0.995);
                self.call(callee, args, &defs);
                self.push(MInst { sub: dream_x64::Cond::B as u8, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
                self.out.succs.extend([se, so])
            }
            Term::TailCall(c, args) => {
                self.tail_call(c, args);
                List::EMPTY
            }
            Term::Trap(code) => {
                let span = f.blocks[b].term_span;
                self.out.traps.push((code, span));
                let t = self.out.traps.len() as i32 - 1;
                self.push(MInst { imm: t, flags: MInst::EFFECT, ..MInst::new(Op::Trap, 8) }, &[], &[]);
                List::EMPTY
            }
            Term::Unreachable => {
                self.push(MInst::new(Op::Unreachable, 8), &[], &[]);
                List::EMPTY
            }
        }
    }

    fn splits(&self, v: Value) -> Option<(bool, Value, Value)> {
        let compares = |x: Value| matches!(self.def(x), Some(Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _)) if !self.ty(a).is_vector());
        let (and, x, y) = match self.def(v)? {
            Inst::Bin(BinOp::And, x, y) => (true, x, y),
            Inst::Bin(BinOp::Or, x, y) => (false, x, y),
            _ => return None,
        };
        let part = |x: Value| compares(x) || self.single(x) && !self.needed(x) && self.splits(x).is_some();
        (self.ty(v) == Type::B1 && self.single(v) && !self.needed(v) && part(x) && part(y)).then_some((and, x, y))
    }
    fn branch(&mut self, v: Value, mut st: Succ, mut se: Succ) -> List<Succ> {
        if let Some((and, x, y)) = self.splits(v) {
            let early = if and { se.prob } else { st.prob } * 0.5;
            let late = early / (1.0 - early).max(1e-6);
            let edges = |out: f32| if and { (Succ { prob: 1.0 - out, ..st }, Succ { prob: out, ..se }) } else { (Succ { prob: out, ..st }, Succ { prob: 1.0 - out, ..se }) };
            let (t, e) = edges(late);
            let outer = std::mem::replace(&mut self.pinned, true);
            let succs = self.branch(y, t, e);
            self.pinned = outer;
            let succs = self.out.succs[succs].to_vec();
            let rest = Succ { block: self.extra_block(&succs), args: List::EMPTY, prob: 0.0 };
            let (t, e) = edges(early);
            let (t, e) = if and { (Succ { prob: t.prob, ..rest }, e) } else { (t, Succ { prob: e.prob, ..rest }) };
            return self.branch(x, t, e);
        }
        let selects = if self.pinned { vec![] } else { self.sink_selects(v) };
        let mut c = self.cond(v);
        for s in selects {
            self.select_by(c, s);
        }
        if c == cc::TRUE || c == cc::FALSE {
            self.push(MInst::new(Op::Jmp, 8), &[], &[]);
            let s = if c == cc::TRUE { st } else { se };
            return self.out.succs.extend([Succ { prob: 1.0, ..s }]);
        }
        if c == cc::EQ_ORD {
            c = cc::NE_UNO;
            std::mem::swap(&mut st, &mut se);
        }
        self.push(MInst { sub: c, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
        self.out.succs.extend([st, se])
    }

    fn ret(&mut self, l: List<Value>, mode: u8) {
        let f = self.f;
        let vals = &f.vals[l];
        let tys: Vec<Type> = vals.iter().map(|v| self.ty(*v)).collect();
        let pl = abi::rets(&tys);
        let mut uses = vec![];
        for (&v, p) in vals.iter().zip(&pl.places) {
            let Place::Reg(r) = *p else { unreachable!() };
            assert!(parts_of(self.ty(v)) == 1, "vector results wider than 32 bytes are not supported by the calling convention");
            let x = self.reg(v);
            uses.push(Opnd::fixed(x, r));
        }
        self.push(MInst { sub: mode, ..MInst::new(Op::Ret, 8) }, &[], &uses);
    }

    fn call_uses(&mut self, callee: Callee, args: List<Value>) -> (Vec<Opnd>, MInst, Option<Src>, Vec<(VReg, u32)>, u32) {
        let f = self.f;
        let sig = self.m.callee_sig(callee);
        let asg = abi::args(&sig.params);
        let mut uses = vec![];
        let mut stack = vec![];
        for (&v, p) in f.vals[args].iter().zip(&asg.places) {
            assert!(parts_of(self.ty(v)) == 1, "vector arguments wider than 32 bytes are not supported by the calling convention");
            let x = self.reg(v);
            match *p {
                Place::Reg(r) => uses.push(Opnd::fixed(x, r)),
                Place::Stack(o) => stack.push((x, o)),
            }
        }
        let clobbers = match callee {
            Callee::Func(id) => RegSet((self.cx.clobbers)(id).bits()),
            Callee::Indirect(..) => RegSet(abi::CALLER_SAVED.bits()),
        };
        self.out.calls.push(CallInfo { target: if let Callee::Func(id) = callee { Some(id) } else { None }, clobbers, });
        let imm = self.out.calls.len() as i32 - 1;
        let i = MInst { imm, flags: MInst::EFFECT | MInst::READS | MInst::WRITES, ..MInst::new(Op::Call, 8) };
        let ind = match callee {
            Callee::Func(_) => None,
            Callee::Indirect(v, _) => Some(if stack.is_empty() { self.rm(v) } else { Src::R(self.reg(v)) }),
        };
        (uses, i, ind, stack, asg.stack)
    }
    fn store_args(&mut self, stack: &[(VReg, u32)]) {
        for &(v, o) in stack {
            let am = Am { sym: MSym::Out, disp: o as i32, ..Am::NONE };
            let bytes = self.out.vregs[v].bytes;
            if self.out.class(v) == Class::Gpr {
                self.push_mem(MInst { flags: MInst::WRITES | MInst::EFFECT, ..MInst::new(Op::Store, 8) }, &[], &[Opnd::reg(v)], am);
            } else {
                self.vstore_bytes(v, bytes, am);
            }
        }
    }
    pub fn call(&mut self, callee: Callee, args: List<Value>, defs: &[Opnd]) {
        let (uses, mut i, ind, stack, size) = self.call_uses(callee, args);
        self.out.out_args = self.out.out_args.max(size);
        self.store_args(&stack);
        match ind {
            None => self.push(i, defs, &uses),
            Some(Src::M(am)) => {
                i.op = Op::CallInd;
                self.push_call_mem(i, defs, uses, am);
            }
            Some(Src::R(r)) => {
                i.op = Op::CallInd;
                let mut uses = uses;
                uses.push(Opnd::mem_ok(r));
                self.push(i, defs, &uses);
            }
            Some(Src::I(_)) => unreachable!(),
        }
    }
    fn push_call_mem(&mut self, mut i: MInst, defs: &[Opnd], mut uses: Vec<Opnd>, am: Am) {
        let d = defs.len();
        if let Some(b) = am.base {
            i.mbase = (d + uses.len()) as u8;
            uses.push(Opnd::reg(b));
        }
        if let Some(x) = am.index {
            i.mindex = (d + uses.len()) as u8;
            uses.push(Opnd::reg(x));
        }
        i.mscale = am.scale;
        i.msym = am.sym;
        i.mtarget = am.target;
        i.disp = am.disp;
        i.flags |= MInst::HAS_MEM;
        self.push(i, defs, &uses);
    }
    fn tail_call(&mut self, callee: Callee, args: List<Value>) {
        let sig = self.m.callee_sig(callee);
        let need = abi::args(&sig.params).stack;
        let f = self.f;
        let own = f.sig.params.iter().position(|p| p.has(Param::CTX)).map(|k| f.blocks[Function::ENTRY].params[k]);
        let other_context = sig.params.iter().zip(&f.vals[args]).any(|(p, v)| p.has(Param::CTX) && Some(*v) != own);
        if other_context || need > abi::args(&f.sig.params).stack {
            let rets = abi::rets(&sig.rets);
            let errs = sig.errs.as_ref().map(|e| abi::rets(e));
            let mut defs: Vec<Opnd> = vec![];
            let all = sig.rets.iter().zip(&rets.places).chain(sig.errs.iter().flatten().zip(errs.iter().flat_map(|e| &e.places)));
            for (&ty, p) in all {
                let Place::Reg(r) = *p else { unreachable!() };
                match defs.iter().position(|d| d.arg == r.0) {
                    Some(k) => {
                        let v = defs[k].v;
                        self.out.vregs[v].bytes = self.out.vregs[v].bytes.max(part_bytes(ty));
                    }
                    None => {
                        let v = self.out.vreg(class_of(ty), part_bytes(ty));
                        defs.push(Opnd::fixed(v, r));
                    }
                }
            }
            self.call(callee, args, &defs);
            let mode = if self.out.fallible { 3 } else { 0 };
            self.push(MInst { sub: mode, ..MInst::new(Op::Ret, 8) }, &[], &defs);
            return;
        }
        let (mut uses, mut i, ind, stack, size) = self.call_uses(callee, args);
        if size > 0 {
            self.out.out_args = self.out.out_args.max(size);
            self.store_args(&stack);
        }
        i.disp = size as i32;
        i.op = Op::TailCall;
        if let Some(s) = ind {
            i.op = Op::TailCallInd;
            let r = match s {
                Src::R(r) => r,
                Src::M(am) => {
                    let t = self.gpr();
                    self.push_mem(MInst { flags: MInst::READS, ..MInst::new(Op::Load, 8) }, &[Opnd::reg(t)], &[], am);
                    t
                }
                Src::I(_) => unreachable!(),
            };
            uses.push(Opnd::fixed(r, abi::Reg::RAX));
        }
        self.push(i, &[], &uses);
    }

    pub fn call_inst(&mut self, i: InstId, callee: Callee, args: List<Value>) {
        let sig = self.m.callee_sig(callee);
        let pl = abi::rets(&sig.rets);
        let mut defs = vec![];
        for (v, p) in self.f.insts[i].results().zip(&pl.places) {
            let Place::Reg(r) = *p else { unreachable!() };
            if self.needed(v) {
                let x = self.reg(v);
                defs.push(Opnd::fixed(x, r));
            }
        }
        self.call(callee, args, &defs);
    }

    fn jcc_block(&mut self, c: u8, a: Succ, b: Succ) -> MBlock {
        self.push(MInst { sub: c, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
        self.extra_block(&[a, b])
    }

    fn switch(&mut self, b: Block, val: Value, cases: List<(i64, Target)>, default: Target) -> List<Succ> {
        let f = self.f;
        let ty = self.ty(val);
        let d = self.succ(b, default, &[], 1.0);
        let mut cs: Vec<(i64, Succ)> = vec![];
        let beyond = 64 - ty.scalar_bits();
        for &(k, t) in &f.cases[cases] {
            let k = k << beyond >> beyond;
            if cs.iter().any(|c| c.0 == k) && cases.len() <= 64 {
                continue;
            }
            let s = self.succ(b, t, &[], 1.0);
            cs.push((k, s));
        }
        cs.sort_by_key(|c| c.0);
        cs.dedup_by_key(|c| c.0);
        if cs.is_empty() {
            self.push(MInst::new(Op::Jmp, 8), &[], &[]);
            return self.out.succs.extend([d]);
        }
        let x = self.gpr();
        let size = alu_size(ty);
        let clean = size != 4 || ty.bytes() < 4 || self.upper_zero(val);
        let root = self.switch_tree(x, clean, size, &cs, d);
        let mut pre = std::mem::take(&mut self.group);
        self.sext_to(val, size, x);
        self.group.append(&mut pre);
        root
    }

    fn cmp_imm(&mut self, x: VReg, size: u8, c: i64) {
        if c == 0 {
            self.push(MInst::new(Op::Test, size), &[], &[Opnd::reg(x), Opnd::reg(x)]);
        } else if let Ok(c) = i32::try_from(c) {
            self.push(MInst { imm: c, flags: MInst::HAS_IMM, ..MInst::new(Op::CmpImm, size) }, &[], &[Opnd::reg(x)]);
        } else {
            let k = self.int(c);
            self.push(MInst::new(Op::Cmp, size), &[], &[Opnd::reg(x), Opnd::reg(k)]);
        }
    }
    fn switch_tree(&mut self, x: VReg, clean: bool, size: u8, cs: &[(i64, Succ)], d: Succ) -> List<Succ> {
        let n = cs.len();
        let lo = cs[0].0;
        let span = (cs[n - 1].0 as i128 - lo as i128) as u128;
        let p = |k: usize| (k as f32 / (n as f32 + 1.0)).clamp(0.0, 1.0);
        if n <= 3 {
            let mut els = d;
            els.prob = 0.5;
            for k in (1..n).rev() {
                let s = Succ { prob: 0.5, ..cs[k].1 };
                self.cmp_imm(x, size, cs[k].0);
                let e = self.jcc_block(dream_x64::Cond::E as u8, s, Succ { prob: 0.5, ..els });
                els = Succ { block: e, args: List::EMPTY, prob: 0.5 };
            }
            self.cmp_imm(x, size, cs[0].0);
            self.push(MInst { sub: dream_x64::Cond::E as u8, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
            return self.out.succs.extend([Succ { prob: 0.5, ..cs[0].1 }, Succ { prob: 0.5, ..els }]);
        }
        let distinct = {
            let mut t: Vec<(MBlock, u32, u32)> = cs.iter().map(|c| (c.1.block, c.1.args.start, c.1.args.len)).collect();
            t.sort();
            t.dedup();
            t
        };
        if span < 64 && distinct.len() == 1 {
            let y = self.gpr();
            let mask = cs.iter().fold(0u64, |m, c| m | 1 << (c.0 - lo));
            let m = self.int(mask as i64);
            self.push(MInst::new(Op::Bt, 8), &[], &[Opnd::reg(m), Opnd::reg(y)]);
            let inner = self.jcc_block(dream_x64::Cond::B as u8, Succ { prob: 0.7, ..cs[0].1 }, Succ { prob: 0.3, ..d });
            self.sub_const(size, clean, y, x, lo);
            self.cmp_imm(y, size, span as i64);
            self.push(MInst { sub: dream_x64::Cond::A as u8, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
            return self.out.succs.extend([Succ { prob: p(1), ..d }, Succ { block: inner, args: List::EMPTY, prob: 1.0 - p(1) }]);
        }
        if span < 2 * n as u128 + 8 {
            let y = self.gpr();
            let mut ts: Vec<Succ> = vec![];
            let mut k = 0;
            for v in 0..=span as i64 {
                if cs[k].0 == lo + v {
                    ts.push(cs[k].1);
                    k += 1;
                } else {
                    ts.push(d);
                }
            }
            let each = 1.0 / ts.len() as f32;
            ts.iter_mut().for_each(|s| s.prob = each);
            self.push(MInst::new(Op::Table, 8), &[], &[Opnd::reg(y)]);
            let table = self.extra_block(&ts);
            self.sub_const(size, clean, y, x, lo);
            self.cmp_imm(y, size, span as i64);
            self.push(MInst { sub: dream_x64::Cond::A as u8, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
            return self.out.succs.extend([Succ { prob: p(1), ..d }, Succ { block: table, args: List::EMPTY, prob: 1.0 - p(1) }]);
        }
        let mid = n / 2;
        let left = self.switch_tree(x, clean, size, &cs[..mid], d);
        let ls: Vec<Succ> = self.out.succs[left].to_vec();
        let l = self.extra_block(&ls);
        let right = self.switch_tree(x, clean, size, &cs[mid..], d);
        let rs: Vec<Succ> = self.out.succs[right].to_vec();
        let r = self.extra_block(&rs);
        self.cmp_imm(x, size, cs[mid].0);
        self.push(MInst { sub: dream_x64::Cond::L as u8, ..MInst::new(Op::Jcc, 8) }, &[], &[]);
        self.out.succs.extend([Succ { block: l, args: List::EMPTY, prob: 0.5 }, Succ { block: r, args: List::EMPTY, prob: 0.5 }])
    }
    fn sub_const(&mut self, size: u8, clean: bool, d: VReg, x: VReg, lo: i64) {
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
    pub fn add_imm(&mut self, size: u8, d: VReg, s: VReg, c: i32) {
        self.push(MInst { imm: c, flags: MInst::HAS_IMM, ..MInst::new(Op::AddImm, size) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
    }
}
