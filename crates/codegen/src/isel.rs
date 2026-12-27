use crate::Ctx;
use crate::mir::*;
use crate::unseen::{Unseen, slot_of};
use dream_asm::{Template, Touches};
use dream_base::{BitSet, FxHashMap, IndexVec, List, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;
use std::borrow::Cow;
use std::cell::OnceCell;

#[derive(Clone, Copy, Debug)]
pub struct Am {
    pub base: Option<VReg>,
    pub index: Option<VReg>,
    pub scale: u8,
    pub sym: MSym,
    pub target: u32,
    pub disp: i32,
    pub alias: AliasId,
    pub each: bool,
}
impl Am {
    pub const NONE: Am = Am { base: None, index: None, scale: 1, sym: MSym::None, target: 0, disp: 0, alias: AliasId::NONE, each: false };
    pub fn base(v: VReg, disp: i32) -> Am {
        Am { base: Some(v), disp, ..Am::NONE }
    }
    pub fn within(self, m: Mem) -> Am {
        Am { alias: if m.has(Mem::VOLATILE) { AliasId::NONE } else { m.alias }, ..self }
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

pub enum Jump {
    Always(bool),
    If,
    Unless,
}

pub trait Select<M: Machine> {
    const SPLITS: bool;
    fn mask_values(_: &Function) -> BitSet {
        BitSet::new(0)
    }
    fn unclean_masks(_: &Function, _: &BitSet) -> BitSet {
        BitSet::new(0)
    }
    fn mask_params(&mut self, _: Block) {}
    fn mask_of(&mut self, _: Value) -> VReg {
        unreachable!("no mask registers")
    }
    fn inst(&mut self, i: InstId);
    fn jump_on(&mut self, v: Value, pinned: bool) -> Jump;
    fn jump_failed(&mut self, flag: Option<VReg>);
    fn jump_compared(&mut self, x: VReg, size: u8, k: Cc, c: i64);
    fn jump_bit(&mut self, mask: u64, y: VReg);
    fn switch_key(&mut self, v: Value, size: u8, x: VReg);
    fn is_clean(&self, v: Value, size: u8) -> bool;
    fn less(&mut self, size: u8, clean: bool, d: VReg, x: VReg, lo: i64);
    fn store_out(&mut self, v: VReg, at: u32, packed: Option<Type>);
    fn callee(&mut self, v: Value, in_memory: bool) -> Src;
    fn load_callee(&mut self, d: VReg, am: Am);
}

const FULL_TABLE: usize = 8;
const MOST_BESIDE_A_TABLE: usize = 4_000;
const COLD_ARM: f32 = 0.005;
const CALLS_ON: f32 = 0.35;
const LAST_SIGN: i64 = 47;
const ABOVE_SIGNS: f32 = 0.6;
const TESTED_IN_TURN: usize = 3;

const LONGEST_CHAIN: usize = 64;

#[derive(Clone, Copy)]
pub struct Sum {
    pub base: Value,
    pub index: Value,
    pub scale: u32,
    pub disp: i32,
}

pub struct Isel<'a, M: Machine> {
    pub m: &'a Module,
    pub f: &'a Function,
    pub cx: &'a Ctx<'a>,
    given: &'a [u8],
    pub out: MFunc<M>,
    vmap: Vec<VReg>,
    pub kmap: Vec<VReg>,
    pub masks: BitSet,
    pub unclean: BitSet,
    pub wide: bool,
    wide_behind: BitSet,
    pub chunk: u32,
    pub uses: Vec<u32>,
    local_use: Vec<u32>,
    foldable: BitSet,
    inst_block: Vec<Block>,
    epoch: Vec<u32>,
    pub pos: Vec<u32>,
    pub done: BitSet,
    pub zeroed: BitSet,
    pub signed: BitSet,
    pub group: Vec<MInst<M>>,
    rev: Vec<MInst<M>>,
    block_start: usize,
    consts: FxHashMap<(Remat, u8), VReg>,
    same: Vec<(VReg, VReg)>,
    pub cur: Block,
    cur_epoch: u32,
    pub root_pos: u32,
    pub folding: Vec<InstId>,
    pinned: bool,
    pub at: u32,
    mblock: IndexVec<Block, MBlock>,
    next_block: u32,
    built: Vec<Built>,
    loops: Loops,
    pub cfg: Cfg,
    whole: &'a Function,
    unseen: OnceCell<Unseen>,
}

fn needs_thread(m: &Module, f: &Function) -> bool {
    let is_own = |c: Callee| m.callee_sig(c).conv.is_own() && !matches!(c, Callee::Func(g) if Template::is_name(&m.decls[g].name));
    f.blocks.iter().any(|b| {
        let ends = matches!(b.term, Term::Invoke { callee, .. } | Term::TailCall(callee, _) if is_own(callee));
        ends || b.insts.iter().any(|i| match f.insts[*i].op {
            Inst::ThreadPtr | Inst::SwitchStack { .. } => true,
            Inst::Call(c, _) => is_own(c),
            _ => false,
        })
    })
}

fn upper_halves(f: &Function) -> UpperHalves {
    let has = |what: fn(&Inst) -> bool| f.blocks.iter().any(|b| b.insts.iter().any(|i| what(&f.insts[*i].op)));
    if f.attrs.scalar {
        UpperHalves::NeverUsed
    } else if f.sig.conv.is_own() || f.sig.rets.iter().any(|t| t.bytes() > 16) {
        UpperHalves::Kept
    } else if f.values.iter().any(|v| v.ty.bytes() > 16) || has(|op| matches!(op, Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::MemEq(..) | Inst::MemCmp(..) | Inst::SwitchStack { .. })) {
        UpperHalves::Cleared
    } else {
        UpperHalves::ClearedAfterCalls
    }
}

fn wide_behind(m: &Module, f: &Function, cfg: &Cfg, loops: &Loops) -> BitSet {
    if f.sig.conv.is_own() {
        return BitSet::new(0);
    }
    let mut before = vec![];
    for b in f.blocks.ids().filter(|b| loops.of[*b].is_some() && f.makes_wide(*b)) {
        let mut l = loops.of[b];
        while l.is_some() {
            before.extend(cfg.preds[loops.loops[l].header].iter().filter(|p| !loops.contains(l, **p)));
            l = loops.loops[l].parent;
        }
    }
    f.may_leave_wide(m, &before)
}

pub fn select<M: Machine>(m: &Module, whole: &Function, f: &Function, given: &[u8], way: u8, cx: &Ctx) -> MFunc<M>
where
    for<'a> Isel<'a, M>: Select<M>,
{
    let wide = M::is_wide(way);
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let order = contiguous_order(&cfg, &loops, f.blocks.len());
    let nv = f.values.len();
    let ni = f.insts.len();
    let masks = if wide { Isel::<M>::mask_values(f) } else { BitSet::new(0) };
    let mut s: Isel<M> = Isel {
        m,
        f,
        cx,
        given,
        out: MFunc { conv: f.sig.conv, fallible: f.sig.errs.is_some(), own_stack: f.attrs.own_stack, also_saved: if f.sig.conv.is_own() || needs_thread(m, f) { M::also_saved(f.sig.conv) } else { M::also_saved(f.sig.conv).minus(M::SET_ON_ENTRY) }, upper_halves: upper_halves(f), wide, high: wide, way, alias: f.alias.clone(), ..Default::default() },
        vmap: vec![VReg::NONE; nv],
        kmap: if wide { vec![VReg::NONE; nv] } else { vec![] },
        unclean: if wide { Isel::<M>::unclean_masks(f, &masks) } else { BitSet::new(0) },
        masks,
        wide,
        wide_behind: wide_behind(m, f, &cfg, &loops),
        chunk: M::part_of(way),
        uses: vec![0; nv],
        local_use: vec![0; nv],
        foldable: BitSet::new(nv),
        inst_block: vec![Block::NONE; ni],
        epoch: vec![0; ni],
        pos: vec![0; ni],
        done: BitSet::new(ni),
        zeroed: BitSet::new(nv),
        signed: BitSet::new(if M::LOADS_SIGNED { nv } else { 0 }),
        group: vec![],
        rev: Vec::with_capacity(ni * 2),
        block_start: 0,
        consts: FxHashMap::default(),
        same: vec![],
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
        whole,
        unseen: OnceCell::new(),
    };
    s.out.slots = f.slots.iter().map(|s| (s.size, s.align_log2)).collect();
    s.out.regs.raw.push(VReg::NONE);
    s.scan(&order);
    for (i, &b) in order.iter().enumerate() {
        s.mblock[b] = MBlock(i as u32);
    }
    s.find_zeroed();
    if M::LOADS_SIGNED {
        s.find_signed();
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

pub fn near(offset: i32) -> bool {
    (-(1 << 20)..1 << 24).contains(&offset)
}
pub fn alu_size(ty: Type) -> u8 {
    if ty.scalar_bytes() == 8 { 8 } else { 4 }
}

impl<'a, M: Machine> Isel<'a, M>
where
    Self: Select<M>,
{
    fn find_signed(&mut self) {
        let f = self.f;
        let is_short = |v: Value| matches!(f.ty(v), Type::I8 | Type::I16) && matches!(f.def_inst(v), Some(Inst::Load(..)));
        let mut unsigned = vec![];
        for node in f.blocks.iter().flat_map(|b| &b.insts).map(|i| &f.insts[*i]) {
            let (signed, x, y) = match node.op {
                Inst::Cmp(k, x, y) if !matches!(k, Cc::Eq | Cc::Ne) => (matches!(k, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge), x, y),
                Inst::Cast(o @ (CastOp::Sext | CastOp::Zext | CastOp::SiToFp | CastOp::UiToFp), _, x) => (matches!(o, CastOp::Sext | CastOp::SiToFp), x, x),
                Inst::Bin(BinOp::SDiv | BinOp::SRem | BinOp::SMin | BinOp::SMax, x, y) => (true, x, y),
                Inst::Bin(BinOp::UDiv | BinOp::URem | BinOp::UMin | BinOp::UMax, x, y) => (false, x, y),
                Inst::Bin(o @ (BinOp::AShr | BinOp::LShr), x, _) => (o == BinOp::AShr, x, x),
                Inst::Ck(o, x, y) | Inst::Ovf(o, x, y) => (matches!(o, CkOp::SAdd | CkOp::SSub | CkOp::SMul), x, y),
                _ => continue,
            };
            for v in [x, y].into_iter().filter(|v| is_short(*v)) {
                if signed { _ = self.signed.insert(v.0 as usize) } else { unsigned.push(v) }
            }
        }
        unsigned.into_iter().for_each(|v| _ = self.signed.remove(v.0 as usize));
    }
    fn find_zeroed(&mut self) {
        let f = self.f;
        if !f.insts.raw.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::Zext, _, x) if f.ty(x) == Type::I32 && f.def_inst(x).is_none())) {
            return;
        }
        let mut incoming: Vec<(Value, Value)> = vec![];
        let mut fixed: Vec<Value> = f.blocks[Function::ENTRY].params.to_vec();
        for b in f.blocks.ids() {
            f.blocks[b].params.iter().filter(|p| f.ty(**p) == Type::I32).for_each(|p| _ = self.zeroed.insert(p.0 as usize));
            f.successors(b, |t| {
                let params = &f.blocks[t.block].params;
                let (lead, rest) = params.split_at(params.len() - t.args.len());
                fixed.extend(lead);
                incoming.extend(rest.iter().copied().zip(f.vals[t.args].iter().copied()).filter(|x| f.ty(x.0) == Type::I32));
            });
        }
        fixed.iter().for_each(|p| _ = self.zeroed.remove(p.0 as usize));
        loop {
            let before = incoming.len();
            incoming.retain(|&(p, a)| {
                let clean = self.iconst(a).map_or_else(|| self.is_clean(a, 4), |c| c >= 0);
                if !clean {
                    self.zeroed.remove(p.0 as usize);
                }
                clean
            });
            if incoming.len() == before {
                return;
            }
        }
    }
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
                    Inst::Load(_, p, ..) | Inst::Store(_, p, ..) | Inst::MaskLoad(_, _, p, ..) | Inst::MaskStore(_, _, p, ..) | Inst::AtomicLoad(_, p, _) | Inst::AtomicStore(_, p, _) | Inst::AtomicRmw(_, p, ..) | Inst::Prefetch(p) => addr_uses[p.0 as usize] += 1,
                    Inst::MemCopy(p, q, n, _) | Inst::MemMove(p, q, n, _) if self.iconst(n).is_some_and(|n| matches!(n, 1 | 2 | 4 | 8 | 16)) => {
                        addr_uses[p.0 as usize] += 1;
                        addr_uses[q.0 as usize] += 1;
                    }
                    Inst::MemMove(p, q, n, _) if self.iconst(n) == Some(64) => {
                        addr_uses[p.0 as usize] += 1;
                        addr_uses[q.0 as usize] += 1;
                    }
                    Inst::Addr { .. } | Inst::Cast(CastOp::IntToPtr | CastOp::PtrToInt, ..) => addrs.push(i),
                    Inst::Bin(BinOp::Add, ..) if f.ty(f.insts[i].first) == Type::I64 => addrs.push(i),
                    _ => {}
                }
                epoch += op.writes_mem() as u32;
            }
            f.term_operands(&bd.term, |v| self.uses[v.0 as usize] += 1);
        }
        for &i in addrs.iter().rev() {
            let v = f.insts[i].first;
            let n = self.uses[v.0 as usize];
            if addr_uses[v.0 as usize] != n {
                continue;
            }
            if let Inst::Cast(_, _, x) = f.insts[i].op {
                addr_uses[x.0 as usize] += matches!(self.ty(x), Type::I64 | Type::PTR) as u32;
                continue;
            }
            let Some(sum) = self.sum_of(v) else { continue };
            if sum.index.is_none() || matches!(sum.scale, 1 | 2 | 4 | 8) || n == 1 {
                self.foldable.insert(v.0 as usize);
                addr_uses[sum.base.0 as usize] += 1;
            }
        }
        for v in crate::held::better_whole(f, &self.cfg, |v| self.folded_sum(v)) {
            self.foldable.remove(v.0 as usize);
        }
    }
    fn sum_of(&self, v: Value) -> Option<Sum> {
        match self.def(v)? {
            Inst::Addr { base, index, scale, disp } => Some(Sum { base, index, scale, disp }),
            Inst::Bin(BinOp::Add, a, b) => {
                if self.iconst(a).is_some() {
                    return None;
                }
                if let Some(c) = self.iconst(b) {
                    return Some(Sum { base: a, index: Value::NONE, scale: 1, disp: i32::try_from(c).ok()? });
                }
                let is_scaled = |x: Value| matches!(self.def(x), Some(Inst::Bin(BinOp::Shl, _, k)) if self.iconst(k).is_some_and(|k| (1..=3).contains(&k)));
                let (base, index) = if is_scaled(a) && !is_scaled(b) { (b, a) } else { (a, b) };
                Some(Sum { base, index, scale: 1, disp: 0 })
            }
            _ => None,
        }
    }
    pub fn folded_sum(&self, v: Value) -> Option<Sum> {
        if self.foldable.contains(v.0 as usize) && !self.needed(v) { self.sum_of(v) } else { None }
    }
    pub fn def_block(&self, v: Value) -> Block {
        match self.f.values[v].def {
            Def::Inst(i, _) => self.inst_block[i.0 as usize],
            Def::Param(b, _) => b,
        }
    }

    fn finish(mut self) -> MFunc<M> {
        self.built.reverse();
        self.prune();
        self.unite();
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
    pub fn feeds_next_round(&self, r: Value, a: Value) -> bool {
        let l = self.loops.of[self.cur];
        if l.is_none() {
            return false;
        }
        let header = self.loops.loops[l].header;
        let params = &self.f.blocks[header].params;
        let from = self.reached_back(a);
        self.cfg.preds[header].iter().filter(|p| self.loops.contains(l, **p)).any(|&latch| {
            let mut found = false;
            self.f.successors(latch, |t| {
                if t.block == header {
                    found |= params.iter().zip(&self.f.vals[t.args]).any(|(p, next)| from.contains(p) && self.reached_back(*next).contains(&r));
                }
            });
            found
        })
    }
    fn reached_back(&self, v: Value) -> Vec<Value> {
        let mut seen = vec![v];
        let mut at = 0;
        while at < seen.len() && seen.len() < LONGEST_CHAIN {
            match self.f.values[seen[at]].def {
                Def::Param(b, k) if !self.loops.loops.iter().any(|l| l.header == b) => {
                    for &p in &self.cfg.preds[b] {
                        self.f.successors(p, |t| {
                            let given = &self.f.vals[t.args];
                            let lead = self.f.blocks[b].params.len() - if t.block == b { given.len() } else { 0 };
                            if let Some(x) = (k as usize).checked_sub(lead).filter(|_| t.block == b).map(|k| given[k])
                                && !seen.contains(&x)
                            {
                                seen.push(x);
                            }
                        });
                    }
                }
                _ => {
                    if let Some(i @ (Inst::Bin(..) | Inst::Cast(..) | Inst::Select(..))) = self.def(seen[at]) {
                        self.f.operands(&i, |x| {
                            if !seen.contains(&x) {
                                seen.push(x);
                            }
                        });
                    }
                }
            }
            at += 1;
        }
        seen
    }
    pub fn repeats(&self) -> bool {
        self.loops.of[self.cur].is_some()
    }
    pub fn is_from_outside_the_loop(&self, v: Value) -> bool {
        self.loops.depth(self.def_block(v)) < self.loops.depth(self.cur)
    }
    pub fn splat_const(&self, v: Value) -> Option<i64> {
        match self.def(v)? {
            Inst::Splat(_, x) => self.iconst(x),
            Inst::Vconst(ty, c) => {
                let n = ty.scalar_bytes() as usize;
                let data = &self.f.consts[c];
                let first = &data[..n];
                if !data.chunks(n).all(|l| l == first) {
                    return None;
                }
                let mut b = [0u8; 8];
                b[..n].copy_from_slice(first);
                Some(i64::from_le_bytes(b))
            }
            _ => None,
        }
    }
    pub fn lane_mean(&self, o: BinOp, a: Value, b: Value) -> Option<(Value, Value)> {
        let (BinOp::Sub, Some(Inst::Bin(BinOp::Or, x, y)), Some(Inst::Bin(BinOp::LShr, odd, by))) = (o, self.def(a), self.def(b)) else { return None };
        let Some(Inst::Bin(BinOp::Xor, p, q)) = self.def(odd) else { return None };
        (self.splat_const(by) == Some(1) && ((p, q) == (x, y) || (q, p) == (x, y))).then_some((x, y))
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
    pub fn takes(&self, v: Value) -> Option<Inst> {
        if self.single(v) && !self.needed(v) && self.def_block(v) == self.cur { self.def(v) } else { None }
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
            Remat::Rodata { load: ConstLoad::Mask | ConstLoad::Lanes(_), .. } | Remat::Lanes(_) => Class::Mask,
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
        let mut full = [0u8; 64];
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

    pub fn vector_rodata(&mut self, data: &[u8]) -> VReg {
        if !M::VECTORS_APART {
            return self.rodata(data);
        }
        let n = data.len().next_power_of_two().max(16);
        let mut full = [0u8; 64];
        full[..data.len()].copy_from_slice(data);
        let off = self.out.rodata.add(&full[..n]);
        self.constant(Remat::Rodata { off, load: ConstLoad::Lanes(n as u8) }, n as u8)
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
            Inst::Iconst(ty, c) if M::SIGNED_WORDS => self.int(match ty.scalar_bits() {
                1 => c & 1,
                ..=32 => c as i32 as i64,
                _ => c,
            }),
            Inst::Iconst(Type::I32, c) => self.int(c as u32 as i64),
            Inst::Iconst(ty, c) => self.int(if ty.scalar_bits() < 32 { c as i32 as u32 as i64 } else { c }),
            Inst::Fconst(Type::F32, b) => self.rodata(&(b as u32).to_le_bytes()),
            Inst::Fconst(_, b) => self.rodata(&b.to_le_bytes()),
            Inst::Vconst(ty, c) => {
                let data = &self.f.consts[c];
                let step = self.part_bytes(ty) as usize;
                if self.parts_of(ty) == 1 {
                    self.vector_rodata(data)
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
                let bytes = self.part_bytes(ty) as usize;
                let lane = &lane[..ty.scalar_bytes() as usize];
                let data: Vec<u8> = lane.iter().copied().cycle().take(bytes.min(ty.bytes() as usize)).collect();
                let r = self.vector_rodata(&data);
                if self.parts_of(ty) == 1 {
                    return Some(r);
                }
                let first = self.out.vregs.next_id();
                for _ in 0..self.parts_of(ty) {
                    let d = self.out.vregs[r];
                    self.out.vregs.push(d);
                }
                first
            }
            Inst::GlobalAddr(g, o) if near(o) => self.constant(Remat::Global(g, o), 8),
            Inst::FuncAddr(g) => self.constant(if self.is_import(g) { Remat::Import(g) } else { Remat::Func(g) }, 8),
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
                for _ in 0..self.parts_of(ty) {
                    self.out.vreg(M::class_of(ty), self.part_bytes(ty));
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
        self.in_vector(v) || self.in_mask(v)
    }
    pub fn in_vector(&self, v: Value) -> bool {
        self.vmap[v.0 as usize].is_some()
    }
    pub fn in_mask(&self, v: Value) -> bool {
        self.wide && self.kmap[v.0 as usize].is_some()
    }
    pub fn parts_of(&self, ty: Type) -> u32 {
        if ty.is_gpr() { 1 } else { ty.bytes().div_ceil(self.chunk).max(1) }
    }
    pub fn part_bytes(&self, ty: Type) -> u8 {
        match M::class_of(ty) {
            Class::Gpr => 8,
            Class::Vec => ty.bytes().clamp(4, self.chunk) as u8,
            Class::Mask => ty.bytes().clamp(16, self.chunk) as u8,
        }
    }
    pub fn part_bytes_exact(&self, ty: Type) -> u32 {
        ty.bytes().min(self.chunk)
    }
    pub fn width(&self, ty: Type) -> u8 {
        debug_assert!(self.chunk > 16 || ty.bytes() <= 16 || !ty.is_vector(), "{ty} in one register");
        match ty.bytes() {
            0..=16 => 16,
            17..=32 => 32,
            _ => self.chunk as u8,
        }
    }

    pub fn push(&mut self, mut i: MInst<M>, defs: &[Opnd], uses: &[Opnd]) {
        i.ops = self.out.ops.len() as u32;
        i.ndefs = defs.len() as u8;
        i.nuses = uses.len() as u8;
        i.at = self.at;
        self.out.ops.extend_from_slice(defs);
        self.out.ops.extend_from_slice(uses);
        self.group.push(i);
    }
    pub fn push_mem(&mut self, mut i: MInst<M>, defs: &[Opnd], uses: &[Opnd], am: Am) {
        let mut u: [Opnd; 24] = [Opnd::reg(VReg::NONE); 24];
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
        i.alias = am.alias;
        i.flags |= MInst::<M>::HAS_MEM | if am.each { MInst::<M>::EACH } else { 0 };
        self.push(i, defs, &u[..n]);
    }
    pub fn push_rm(&mut self, i: MInst<M>, defs: &[Opnd], uses: &[Opnd], rm: Src) {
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

    pub fn joins_carry(&mut self, v: Value) -> bool {
        let held = self.vmap[v.0 as usize];
        if held.is_none() {
            return false;
        }
        for k in (self.block_start..self.rev.len()).rev() {
            let i = self.rev[k];
            if i.op == M::Op::CARRY && self.out.opnds(&i).last().is_some_and(|o| o.v == held) {
                self.rev.remove(k);
                return true;
            }
            if i.writes_flags() || i.op.is_call() {
                return false;
            }
        }
        false
    }

    pub fn readable(&self, i: InstId) -> Option<(Value, i32)> {
        let ix = i.0 as usize;
        match self.f.insts[i].op {
            Inst::Load(_, p, off, m) if self.inst_block[ix] == self.cur && self.epoch[ix] == self.cur_epoch && !m.has(Mem::VOLATILE) => (!m.has(Mem::ONCE) || self.single(self.f.insts[i].first)).then_some((p, off)),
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
    pub fn memory_behind(&self, v: Value) -> Mem {
        match self.def(v) {
            Some(Inst::Load(.., m)) => m,
            _ => Mem::align(1),
        }
    }
    pub fn memory_of(&self, i: InstId) -> Mem {
        match self.f.insts[i].op {
            Inst::Load(.., m) => m,
            Inst::Shuffle(a, ..) => self.memory_behind(a),
            _ => Mem::align(1),
        }
    }
    pub fn load_foldable(&self, v: Value) -> bool {
        self.load_source(v).is_some()
    }

    pub fn copy(&mut self, d: VReg, s: VReg) {
        self.push(MInst::new(M::Op::COPY, 8), &[Opnd::reg(d)], &[Opnd::reg(s)]);
    }
    pub fn as_one(&mut self, d: VReg, s: VReg) {
        self.same.push((d, s));
    }
    fn unite(&mut self) {
        if self.same.is_empty() {
            return;
        }
        let mut to: IndexVec<VReg, VReg> = IndexVec::from_raw(self.out.vregs.ids().collect());
        while let Some((d, s)) = self.same.pop() {
            to[d] = to[s];
        }
        let ops = self.out.ops.iter_mut().map(|o| &mut o.v);
        for v in ops.chain(&mut self.out.regs.raw).filter(|v| v.is_some()) {
            *v = to[*v];
        }
    }
    pub fn trap(&mut self, code: TrapCode) -> i32 {
        let span = if self.at == u32::MAX { Span::NONE } else { self.out.spans[self.at as usize] };
        self.out.traps.push((code, span));
        self.out.traps.len() as i32 - 1
    }
    pub fn trap_if(&mut self, c: u8, code: TrapCode) {
        if c == cc::FALSE {
            return;
        }
        let t = self.trap(code);
        self.push(MInst { sub: c, imm: t, flags: MInst::<M>::EFFECT, ..MInst::new(M::Op::TRAP_IF, 8) }, &[], &[]);
    }

    fn flush(&mut self) {
        self.folding.clear();
        while let Some(i) = self.group.pop() {
            self.rev.push(i);
        }
    }
    pub fn is_unseen(&self, p: Value) -> bool {
        slot_of(self.f, p).is_some_and(|s| self.unseen.get_or_init(|| Unseen::of(self.m, self.whole)).holds(s))
    }
    pub fn span(&mut self, s: Span) {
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
        self.block_start = start as usize;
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
        }
        if self.wide {
            self.mask_params(b);
        }
        self.flush();
        let end = self.rev.len() as u32;
        let mut params = vec![];
        if b != Function::ENTRY {
            for &p in &bd.params {
                if self.masks.contains(p.0 as usize) {
                    if self.needed(p) {
                        params.push(self.mask_of(p));
                    }
                } else if self.needed(p) {
                    let r = self.reg(p);
                    params.extend((0..self.parts_of(self.ty(p))).map(|k| VReg(r.0 + k)));
                }
            }
        }
        let params = self.out.regs.extend(params);
        self.built.push(Built { id, rev: start..end, params, succs });
    }

    fn entry(&mut self) {
        let f = self.f;
        let asg = M::args(f.sig.conv, &f.sig.params, self.given);
        let mut defs = vec![];
        for ((&p, pl), sp) in f.blocks[Function::ENTRY].params.iter().zip(&asg.places).zip(&f.sig.params) {
            if !self.needed(p) {
                continue;
            }
            assert!(self.parts_of(self.ty(p)) == 1, "vector parameters wider than 32 bytes are not supported by the calling convention");
            let v = self.reg(p);
            if sp.has(Param::CTX) {
                self.out.ctx = Some(v);
            }
            match *pl {
                Place::Reg(r) => {
                    if self.out.kept().has(r) && self.out.ctx != Some(v) {
                        self.out.arrivals.push((v, r));
                        self.out.given.add(r);
                    }
                    defs.push(Opnd::fixed(v, r));
                }
                Place::Stack(o) => self.out.in_homes.push((v, o)),
            }
        }
        self.push(MInst { flags: MInst::<M>::EFFECT, ..MInst::new(M::Op::ARGS, 8) }, &defs, &[]);
    }

    fn succ_args(&mut self, from: Block, t: Target, lead: &[VReg], out: &mut Vec<VReg>) {
        let back = self.cfg.order[t.block] <= self.cfg.order[from];
        let params = &self.f.blocks[t.block].params;
        for (k, &p) in params.iter().enumerate() {
            let masked = self.masks.contains(p.0 as usize);
            if back {
                if masked { self.mask_of(p) } else { self.reg(p) };
            }
            if !self.needed(p) {
                continue;
            }
            if masked {
                let a = self.mask_of(self.f.vals[t.args][k - lead.len()]);
                out.push(a);
                continue;
            }
            let n = self.parts_of(self.ty(p));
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

    fn is_rare(&self, cond: Value) -> bool {
        let Def::Inst(i, 1) = self.f.values[cond].def else { return false };
        matches!(self.f.insts[i].op, Inst::Ovf(CkOp::SAdd | CkOp::SSub | CkOp::SMul | CkOp::UMul, ..))
    }

    fn skips(&self, cond: Value, while_true: bool) -> bool {
        let loaded = |v: Value| match self.def(v) {
            Some(Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, x)) => matches!(self.def(x), Some(Inst::Load(..))),
            Some(Inst::Load(..)) => true,
            _ => false,
        };
        matches!(self.def(cond), Some(Inst::Cmp(k, x, y)) if k == if while_true { Cc::Eq } else { Cc::Ne } && self.iconst(y).is_some() && loaded(x))
    }

    fn probabilities(&self, b: Block, cond: Value, then: Block, els: Block, hint: Hint) -> f32 {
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
        if self.is_rare(cond) {
            return 0.02;
        }
        if f.sig.conv == Conv::Chain {
            let goes_on = |x: Block| matches!(f.blocks[x].term, Term::TailCall(Callee::Indirect(..), _));
            let ends = |x: Block| matches!(f.blocks[x].term, Term::Ret(_));
            if goes_on(then) && ends(els) || ends(then) && goes_on(els) {
                return if goes_on(then) { 0.9 } else { 0.1 };
            }
        }
        let l = self.loops.of[b];
        if l.is_some() {
            let (ti, ei) = (self.loops.contains(l, then), self.loops.contains(l, els));
            if ti != ei {
                let stays = if self.skips(cond, ti) { 0.5 } else { 0.9 };
                return if ti { stays } else { 1.0 - stays };
            }
        }
        let leaves = |x: Block| matches!(f.blocks[x].term, Term::TailCall(..));
        match (leaves(then), leaves(els)) {
            (true, false) => CALLS_ON,
            (false, true) => 1.0 - CALLS_ON,
            _ => 0.5,
        }
    }

    fn terminator(&mut self, b: Block) -> List<Succ> {
        let f = self.f;
        match f.blocks[b].term {
            Term::None => panic!("unterminated block {b}"),
            Term::Jump(t) => {
                let s = self.succ(b, t, &[], 1.0);
                self.sink_increments(t);
                self.push(MInst::new(M::Op::JMP, 8), &[], &[]);
                self.out.succs.extend([s])
            }
            Term::Br { cond, then, els, hint } => {
                let p = self.probabilities(b, cond, then.block, els.block, hint);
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
                let sig = self.callee_sig(callee);
                let ok_p = M::rets(sig.conv, &sig.rets);
                let err_p = M::rets(sig.conv, sig.errs.as_ref().unwrap());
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
                                s.out.vregs[v].bytes = s.out.vregs[v].bytes.max(s.part_bytes(ty));
                                v
                            }
                            None => {
                                let v = s.out.vreg(M::class_of(ty), s.part_bytes(ty));
                                defs.push(Opnd::fixed(v, r));
                                v
                            }
                        };
                        out.push(v);
                    }
                    out
                };
                let lo = lead(self, &M::parts(&sig.rets), &ok_p.places, ok);
                let le = lead(self, &M::parts(sig.errs.as_ref().unwrap()), &err_p.places, err);
                let se = self.succ(b, err, &le, 0.005);
                let so = self.succ(b, ok, &lo, 0.995);
                let flag = M::FAILED.map(|r| {
                    let v = self.gpr();
                    defs.push(Opnd::fixed(v, r));
                    v
                });
                self.call(callee, args, &defs);
                self.jump_failed(flag);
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
                self.push(MInst { imm: t, flags: MInst::<M>::EFFECT, ..MInst::new(M::Op::TRAP, 8) }, &[], &[]);
                List::EMPTY
            }
            Term::Unreachable => {
                self.push(MInst::new(M::Op::UNREACHABLE, 8), &[], &[]);
                List::EMPTY
            }
        }
    }

    fn splits(&self, v: Value) -> Option<(bool, Value, Value)> {
        if !Self::SPLITS {
            return None;
        }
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
        match self.jump_on(v, self.pinned) {
            Jump::Always(yes) => {
                self.push(MInst::new(M::Op::JMP, 8), &[], &[]);
                let s = if yes { st } else { se };
                return self.out.succs.extend([Succ { prob: 1.0, ..s }]);
            }
            Jump::If => {}
            Jump::Unless => std::mem::swap(&mut st, &mut se),
        }
        self.out.succs.extend([st, se])
    }

    fn returns_narrow(&self) -> bool {
        !self.wide_behind.contains(self.cur.0 as usize)
    }
    fn ret(&mut self, l: List<Value>, mode: u8) {
        let f = self.f;
        let vals = &f.vals[l];
        let tys: Vec<Type> = vals.iter().map(|v| self.ty(*v)).collect();
        let pl = M::rets(f.sig.conv, &tys);
        let mut uses = vec![];
        for (&v, p) in vals.iter().zip(&pl.places) {
            let Place::Reg(r) = *p else { unreachable!() };
            assert!(self.parts_of(self.ty(v)) == 1, "vector results wider than 32 bytes are not supported by the calling convention");
            let x = self.reg(v);
            uses.push(Opnd::fixed(x, r));
        }
        if let (Some(r), 1 | 2) = (M::FAILED, mode) {
            let flag = self.int((mode == 2) as i64);
            uses.push(Opnd::fixed(flag, r));
        }
        self.push(MInst { sub: mode, imm: self.returns_narrow() as i32, ..MInst::new(M::Op::RET, 8) }, &[], &uses);
    }

    fn callee_sig(&self, callee: Callee) -> Cow<'a, Sig> {
        let m = self.m;
        let sig = m.callee_sig(callee);
        if self.cx.scalar_calls && sig.has_vectors() {
            Cow::Owned(sig.without_vectors())
        } else if M::halves_arguments(self.out.way) && sig.has_wider(self.chunk) {
            Cow::Owned(sig.halved_to(self.chunk))
        } else {
            Cow::Borrowed(sig)
        }
    }
    fn given_to(&self, callee: Callee) -> &'a [u8] {
        if let Callee::Func(id) = callee { &self.m.decls[id].given } else { &[] }
    }
    fn stays_in_place(&self, callee: Callee, args: List<Value>) -> bool {
        let entry = &self.f.blocks[Function::ENTRY].params;
        let mut kept = self.given_to(callee).iter().enumerate().filter(|(_, r)| **r != FuncDecl::BY_ORDER && self.out.kept().has(Reg(**r)));
        kept.all(|(k, r)| self.given.iter().position(|own| own == r).is_some_and(|own| entry[own] == self.f.vals[args][k]))
    }
    fn call_uses(&mut self, callee: Callee, args: List<Value>) -> (Vec<Opnd>, MInst<M>, Option<Src>, Vec<(VReg, u32, Option<Type>)>, u32) {
        let f = self.f;
        let sig = self.callee_sig(callee);
        let asg = M::args(sig.conv, &sig.params, self.given_to(callee));
        let mut uses = vec![];
        let mut stack = vec![];
        for (&v, p) in f.vals[args].iter().zip(&asg.places) {
            assert!(self.parts_of(self.ty(v)) == 1, "vector arguments wider than 32 bytes are not supported by the calling convention");
            let x = self.reg(v);
            match *p {
                Place::Reg(r) => {
                    if self.out.kept().has(r) && r != M::CTX {
                        self.out.given.add(r);
                    }
                    uses.push(Opnd::fixed(x, r));
                }
                Place::Stack(o) => stack.push((x, o, (sig.conv == Conv::Apple).then(|| self.ty(v)))),
            }
        }
        let enters_c = !(sig.conv.is_own() || sig.conv == Conv::System) && sig.params.iter().all(|p| p.ty.bytes() <= 16);
        let clobbers = match callee {
            Callee::Func(id) => (self.cx.clobbers)(id).map_or(M::clobbered_by(sig.conv), M::heard),
            Callee::Indirect(..) => M::clobbered_by(sig.conv),
        };
        self.out.calls.push(CallInfo { target: if let Callee::Func(id) = callee { Some(id) } else { None }, clobbers: if enters_c && self.out.upper_halves != UpperHalves::NeverUsed { clobbers.union(M::LOST_ENTERING_C) } else { clobbers }, asks_system: sig.conv == Conv::System, enters_c, through_slot: matches!(callee, Callee::Func(id) if self.is_import(id)) });
        let imm = self.out.calls.len() as i32 - 1;
        let i = MInst { imm, flags: MInst::<M>::EFFECT | MInst::<M>::READS | MInst::<M>::WRITES, ..MInst::new(M::Op::CALL, 8) };
        let ind = match callee {
            Callee::Func(_) => None,
            Callee::Indirect(v, _) => Some(self.callee(v, stack.is_empty())),
        };
        (uses, i, ind, stack, asg.stack)
    }
    fn is_import(&self, f: FuncId) -> bool {
        self.cx.target.calls_through_slots() && self.m.decls[f].name.starts_with(dream_obj::EXTERN_PREFIX)
    }
    fn store_args(&mut self, stack: &[(VReg, u32, Option<Type>)]) {
        for &(v, o, packed) in stack {
            self.store_out(v, o, packed);
        }
    }
    pub fn call(&mut self, callee: Callee, args: List<Value>, defs: &[Opnd]) {
        let (uses, mut i, ind, stack, size) = self.call_uses(callee, args);
        self.out.out_args = self.out.out_args.max(if self.m.callee_sig(callee).conv == Conv::Chain { M::chain_stack(self.out.way) } else { size });
        self.store_args(&stack);
        match ind {
            None => self.push(i, defs, &uses),
            Some(Src::M(am)) => {
                i.op = M::Op::CALL_IND;
                self.push_mem(i, defs, &uses, am);
            }
            Some(Src::R(r)) => {
                i.op = M::Op::CALL_IND;
                let mut uses = uses;
                uses.push(Opnd::mem_ok(r));
                self.push(i, defs, &uses);
            }
            Some(Src::I(_)) => unreachable!(),
        }
    }
    fn from_an_argument(&mut self, am: Am, args: List<Value>) -> Am {
        let f = self.f;
        for &v in &f.vals[args] {
            let moved = match self.def(v) {
                Some(Inst::Addr { base, index, disp, .. }) if index.is_none() => Some((base, disp)),
                Some(Inst::Bin(BinOp::Add, x, c)) if self.ty(v) == Type::I64 => self.imm32(c).map(|c| (x, c)),
                _ => None,
            };
            if let Some((base, disp)) = moved
                && am.index.is_none()
                && am.sym == MSym::None
                && self.needed(base)
                && am.base == Some(self.reg(base))
                && let Some(disp) = am.disp.checked_sub(disp)
            {
                return Am { base: Some(self.reg(v)), disp, ..am };
            }
        }
        am
    }
    fn tail_call(&mut self, callee: Callee, args: List<Value>) {
        let sig = self.callee_sig(callee);
        let need = M::args(sig.conv, &sig.params, self.given_to(callee)).stack;
        let f = self.f;
        let own = f.sig.params.iter().position(|p| p.has(Param::CTX)).map(|k| f.blocks[Function::ENTRY].params[k]);
        let other_context = sig.params.iter().zip(&f.vals[args]).any(|(p, v)| p.has(Param::CTX) && Some(*v) != own);
        let room = if f.sig.conv == Conv::Chain { M::chain_stack(self.out.way) } else { M::args(f.sig.conv, &f.sig.params, self.given).stack };
        if other_context || need > room || !self.stays_in_place(callee, args) {
            let rets = M::rets(sig.conv, &sig.rets);
            let errs = sig.errs.as_ref().map(|e| M::rets(sig.conv, e));
            let mut defs: Vec<Opnd> = vec![];
            let (ret_types, err_types) = (M::parts(&sig.rets), sig.errs.as_deref().map(M::parts));
            let all = ret_types.iter().zip(&rets.places).chain(err_types.iter().flat_map(|t| t.iter()).zip(errs.iter().flat_map(|e| &e.places)));
            for (&ty, p) in all {
                let Place::Reg(r) = *p else { unreachable!() };
                match defs.iter().position(|d| d.arg == r.0) {
                    Some(k) => {
                        let v = defs[k].v;
                        self.out.vregs[v].bytes = self.out.vregs[v].bytes.max(self.part_bytes(ty));
                    }
                    None => {
                        let v = self.out.vreg(M::class_of(ty), self.part_bytes(ty));
                        defs.push(Opnd::fixed(v, r));
                    }
                }
            }
            if let Some(r) = M::FAILED.filter(|_| self.out.fallible) {
                let flag = self.gpr();
                defs.push(Opnd::fixed(flag, r));
            }
            self.call(callee, args, &defs);
            let mode = if self.out.fallible { 3 } else { 0 };
            self.push(MInst { sub: mode, imm: self.returns_narrow() as i32, ..MInst::new(M::Op::RET, 8) }, &[], &defs);
            return;
        }
        let (mut uses, mut i, ind, stack, size) = self.call_uses(callee, args);
        if size > 0 {
            self.out.out_args = self.out.out_args.max(size);
            self.store_args(&stack);
        }
        i.disp = size as i32;
        i.op = M::Op::TAIL_CALL;
        if let Some(s) = ind {
            i.op = M::Op::TAIL_CALL_IND;
            let r = match s {
                Src::R(r) => r,
                Src::M(am) if M::JUMPS_THROUGH_MEMORY && self.out.chained() && f.slots.is_empty() && size == 0 && !matches!(am.sym, MSym::Slot | MSym::Out) => {
                    let am = self.from_an_argument(am, args);
                    return self.push_mem(i, &[], &uses, am);
                }
                Src::M(am) => {
                    let t = self.gpr();
                    self.load_callee(t, am);
                    t
                }
                Src::I(_) => unreachable!(),
            };
            uses.push(M::TAIL_TARGET.map_or(Opnd::mem_ok(r), |t| Opnd::fixed(r, t)));
        }
        self.push(i, &[], &uses);
    }

    fn machine(&mut self, i: InstId, mut template: Template, args: List<Value>) {
        let f = self.f;
        let is_tied = |o: &dream_asm::Operand| o.input && o.output.is_some() && o.reg.is_none();
        let ties = template.operands.iter().filter(|o| is_tied(o)).count();
        if ties > 1 {
            let some = template.some_registers();
            template.operands.iter_mut().zip(some).filter(|(o, _)| is_tied(o)).for_each(|(o, r)| o.reg = Some(r));
        }
        let outputs: Vec<usize> = template.outputs().collect();
        let inputs: Vec<usize> = template.inputs().collect();
        let shares = template.check().unwrap_or(false);
        let own = |r: Option<dream_asm::Reg>| r.map(M::of_machine);
        let mut kept = RegSet::default();
        let mut clobbers = RegSet::default();
        for r in &template.changes {
            let r = M::of_machine(*r);
            if !template.operands.iter().any(|o| o.output.is_some() && own(o.reg) == Some(r)) {
                if M::CALLEE_SAVED.has(r) { kept.add(r) } else { clobbers.add(r) }
            }
        }
        let taken = |r: Reg| kept.has(r) || clobbers.has(r) || template.operands.iter().any(|o| o.output.is_some() && own(o.reg) == Some(r));
        let mut places = vec![0; template.operands.len()];
        let (mut defs, mut uses) = (vec![], vec![]);
        let results: Vec<Value> = f.insts[i].results().collect();
        let first_use = outputs.len() + kept.count() as usize;
        for (k, v) in inputs.iter().zip(&f.vals[args]) {
            let mut x = self.reg(*v);
            if uses.iter().any(|u: &Opnd| u.v == x) {
                let again = self.out.vreg(M::class_of(self.ty(*v)), self.part_bytes(self.ty(*v)));
                self.copy(again, x);
                x = again;
            }
            let o = &template.operands[*k];
            places[*k] = (first_use + uses.len()) as u8;
            uses.push(match own(o.reg) {
                Some(r) if taken(r) => Opnd::fixed(x, r),
                Some(r) => Opnd::fixed(x, r).late(),
                None if o.output.is_some() || shares && ties == 0 => Opnd::reg(x),
                None => Opnd::reg(x).late(),
            });
        }
        for (n, k) in outputs.iter().enumerate() {
            let (o, v) = (&template.operands[*k], results[n]);
            let x = if self.needed(v) { self.reg(v) } else { self.out.vreg(M::class_of(self.ty(v)), self.part_bytes(self.ty(v))) };
            let from = inputs.iter().position(|i| i == k);
            places[*k] = n as u8;
            defs.push(match (own(o.reg), from) {
                (Some(r), _) => Opnd::fixed(x, r),
                (None, Some(from)) => Opnd::tied(x, 1 << from),
                (None, None) if shares => Opnd::reg(x),
                (None, None) => Opnd::reg(x).early(),
            });
        }
        if let Some(first) = defs.iter().position(|d: &Opnd| d.con == Con::Tied) {
            defs.swap(0, first);
            for p in places.iter_mut().filter(|p| (**p as usize) < outputs.len()) {
                *p = if *p as usize == first { 0 } else if *p == 0 { first as u8 } else { *p };
            }
        }
        for r in kept.iter() {
            let whole = if M::HALF_SAVED.has(r) { Type::I8.vec(16) } else if M::GPRS.has(r) { Type::I64 } else { Type::F64 };
            let x = self.out.vreg(M::class_of(whole), self.part_bytes(whole));
            defs.push(Opnd::fixed(x, r));
        }
        let effects = match template.touches {
            Touches::Nothing => 0,
            Touches::Reads => MInst::<M>::READS,
            Touches::Everything => MInst::<M>::EFFECT | MInst::<M>::READS | MInst::<M>::WRITES,
        };
        let op = if template.stack > 0 || template.loses_the_way_back() { M::Op::MACHINE_ON_STACK } else { M::Op::MACHINE };
        self.out.machined.push(Machined { template, clobbers, places });
        let imm = self.out.machined.len() as i32 - 1;
        self.push(MInst { imm, flags: effects, ..MInst::new(op, 8) }, &defs, &uses);
    }
    pub fn call_inst(&mut self, i: InstId, callee: Callee, args: List<Value>) {
        if let Callee::Func(id) = callee
            && let Some(t) = Template::read(&self.m.decls[id].name)
        {
            return self.machine(i, t, args);
        }
        let sig = self.callee_sig(callee);
        let pl = M::rets(sig.conv, &sig.rets);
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

    fn switch(&mut self, b: Block, val: Value, cases: List<(i64, Target)>, default: Target) -> List<Succ> {
        let f = self.f;
        let ty = self.ty(val);
        let weight = |t: Target| if f.blocks[t.block].cold { COLD_ARM } else { 1.0 };
        let d = self.succ(b, default, &[], weight(default));
        let mut cs: Vec<(i64, Succ)> = vec![];
        let beyond = 64 - ty.scalar_bits();
        for &(k, t) in &f.cases[cases] {
            let k = if ty == Type::I8 { k & 0xff } else { k << beyond >> beyond };
            if cs.iter().any(|c| c.0 == k) && cases.len() <= 64 {
                continue;
            }
            let s = self.succ(b, t, &[], weight(t));
            cs.push((k, s));
        }
        if cs.len() <= TESTED_IN_TURN {
            cs.sort_by_key(|c| c.1.prob < 1.0);
        } else {
            cs.sort_by_key(|c| c.0);
            cs.dedup_by_key(|c| c.0);
        }
        let impossible = matches!(f.blocks[default.block].term, Term::Unreachable) && f.blocks[default.block].insts.is_empty();
        if cs.is_empty() {
            self.push(MInst::new(M::Op::JMP, 8), &[], &[]);
            return self.out.succs.extend([d]);
        }
        let x = self.gpr();
        let size = alu_size(ty);
        let clean = self.is_clean(val, size);
        let exact = impossible && cs.len() > 3 && (cs[cs.len() - 1].0 as i128 - cs[0].0 as i128) < 2 * cs.len() as i128 + 8;
        let last = cs.iter().map(|c| c.0).max().unwrap();
        let mostly_above = cs.len() > 2 && cs.len() <= TESTED_IN_TURN && !impossible && d.prob >= 1.0 && self.loops.depth(b) > 0 && last <= LAST_SIGN && self.most(val) == Some(255) && cs.iter().all(|c| c.0 >= 0);
        let root = match self.most(val) {
            _ if mostly_above => {
                let rest = self.switch_tree(x, clean, size, &cs, d, false);
                let rest: Vec<Succ> = self.out.succs[rest].to_vec();
                let rest = self.extra_block(&rest);
                self.jump_compared(x, size, Cc::Ugt, last);
                self.out.succs.extend([Succ { prob: ABOVE_SIGNS, ..d }, Succ { block: rest, args: List::EMPTY, prob: 1.0 - ABOVE_SIGNS }])
            }
            Some(most) if self.cx.target.has_tables() && !exact && cs.len() >= FULL_TABLE && self.loops.depth(b) > 0 && cs[0].0 >= 0 && cs[cs.len() - 1].0 <= most => self.full_table(x, clean, size, &cs, d, most),
            _ => self.switch_tree(x, clean, size, &cs, d, impossible),
        };
        let mut pre = std::mem::take(&mut self.group);
        self.switch_key(val, size, x);
        self.group.append(&mut pre);
        root
    }

    fn most(&self, v: Value) -> Option<i64> {
        let most = match self.def(v) {
            _ if self.ty(v) == Type::I8 => 255,
            Some(Inst::Bin(BinOp::And, _, k)) => self.f.as_iconst(k)?,
            Some(Inst::Cast(CastOp::Zext, _, a)) if self.ty(a) == Type::I8 => 255,
            _ => return None,
        };
        (0..=255).contains(&most).then_some(most)
    }

    fn jump_through_table(&mut self, y: VReg) {
        if !M::TABLES_HAVE_ADDRESSES || self.loops.depth(self.cur) == 0 || self.f.insts.len() > MOST_BESIDE_A_TABLE {
            return self.push(MInst::new(M::Op::TABLE, 8), &[], &[Opnd::reg(y)]);
        }
        let table = self.constant(Remat::Table(self.out.remats.len() as u32), 8);
        self.push(MInst::new(M::Op::TABLE, 8), &[], &[Opnd::reg(y), Opnd::reg(table)]);
    }

    fn full_table(&mut self, x: VReg, clean: bool, size: u8, cs: &[(i64, Succ)], d: Succ, most: i64) -> List<Succ> {
        let y = self.gpr();
        let mut left = cs.iter().peekable();
        let mut ts: Vec<Succ> = (0..=most).map(|v| left.next_if(|c| c.0 == v).map_or(d, |c| c.1)).collect();
        shares(&mut ts);
        self.less(size, clean, y, x, 0);
        self.jump_through_table(y);
        self.out.succs.extend(ts)
    }

    fn switch_tree(&mut self, x: VReg, clean: bool, size: u8, cs: &[(i64, Succ)], d: Succ, impossible: bool) -> List<Succ> {
        let (cs, d) = if impossible && (2..=TESTED_IN_TURN).contains(&cs.len()) { (&cs[..cs.len() - 1], cs[cs.len() - 1].1) } else { (cs, d) };
        let n = cs.len();
        let lo = cs[0].0;
        let span = (cs[n - 1].0 as i128 - lo as i128) as u128;
        let heaviest = |cs: &[(i64, Succ)]| cs.iter().map(|c| c.1.prob).fold(0.0, f32::max);
        let most = heaviest(cs);
        let beyond = if d.prob == most { 1.0 / (n as f32 + 1.0) } else { shared(d.prob, most) };
        if n <= TESTED_IN_TURN {
            let mut els = d;
            for k in (1..n).rev() {
                self.jump_compared(x, size, Cc::Eq, cs[k].0);
                let e = self.extra_block(&either(cs[k].1, els));
                els = Succ { block: e, args: List::EMPTY, prob: cs[k].1.prob.max(els.prob) };
            }
            self.jump_compared(x, size, Cc::Eq, cs[0].0);
            return self.out.succs.extend(either(cs[0].1, els));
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
            self.jump_bit(mask, y);
            let inside = if d.prob == most { 0.7 } else { shared(most, d.prob) };
            let inner = self.extra_block(&[Succ { prob: inside, ..cs[0].1 }, Succ { prob: 1.0 - inside, ..d }]);
            self.less(size, clean, y, x, lo);
            self.jump_compared(y, size, Cc::Ugt, span as i64);
            return self.out.succs.extend([Succ { prob: beyond, ..d }, Succ { block: inner, args: List::EMPTY, prob: 1.0 - beyond }]);
        }
        if self.cx.target.has_tables() && n >= M::CASES_OF_A_TABLE && span < 2 * n as u128 + 8 {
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
            shares(&mut ts);
            if impossible {
                self.less(size, clean, y, x, lo);
                self.jump_through_table(y);
                return self.out.succs.extend(ts);
            }
            self.jump_through_table(y);
            let table = self.extra_block(&ts);
            self.less(size, clean, y, x, lo);
            self.jump_compared(y, size, Cc::Ugt, span as i64);
            return self.out.succs.extend([Succ { prob: beyond, ..d }, Succ { block: table, args: List::EMPTY, prob: 1.0 - beyond }]);
        }
        let mid = n / 2;
        let left = self.switch_tree(x, clean, size, &cs[..mid], d, impossible);
        let ls: Vec<Succ> = self.out.succs[left].to_vec();
        let l = self.extra_block(&ls);
        let right = self.switch_tree(x, clean, size, &cs[mid..], d, impossible);
        let rs: Vec<Succ> = self.out.succs[right].to_vec();
        let r = self.extra_block(&rs);
        self.jump_compared(x, size, Cc::Slt, cs[mid].0);
        let below = shared(heaviest(&cs[..mid]), heaviest(&cs[mid..]));
        self.out.succs.extend([Succ { block: l, args: List::EMPTY, prob: below }, Succ { block: r, args: List::EMPTY, prob: 1.0 - below }])
    }
}

fn shared(a: f32, b: f32) -> f32 {
    a / (a + b)
}
fn either(a: Succ, b: Succ) -> [Succ; 2] {
    let p = shared(a.prob, b.prob);
    [Succ { prob: p, ..a }, Succ { prob: 1.0 - p, ..b }]
}
fn shares(arms: &mut [Succ]) {
    let all: f32 = arms.iter().map(|s| s.prob).sum();
    arms.iter_mut().for_each(|s| s.prob /= all);
}
