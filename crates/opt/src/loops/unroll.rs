use super::edit::*;
use super::known::Known;
use super::scev::*;
use super::turns;
use crate::clone::Cloner;
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::{Arch, Cpu, Kind, Width};
use dream_ir::cfg::LoopId;
use dream_ir::claims::Claims;
use dream_ir::*;

const FULL_SIZE: usize = 128;
const FULL_VECTOR_SIZE: usize = 256;
const FULL_CALL_SIZE: usize = 48;
const FULL_NEST_SIZE: usize = 480;
const FULL_TABLE_SIZE: usize = 480;
const FEW_ON_A_CARD: u64 = 4;
const FEW_SIZE: usize = 640;
const MAX_COPIES: u64 = 64;
const MOST_LEFT_EARLY: usize = 4;
const MOST_WAYS_OUT: usize = 16;
const MOST_TURNS: u64 = 16;
const MOST_TURNS_SIZE: usize = 112;
const LOOP_WEIGHT: usize = 2;
const SMALL_TURN: usize = 16;
const SMALL_SERIAL_TURN: usize = 40;
const BRANCHING_TURN: usize = 16;
const PARTIAL_FACTOR: usize = 4;
const TURNED_FACTOR: usize = 8;
const TURNED_SIZE: usize = 400;
const WORTH_HANDED: usize = 25;
const FRESH_CLASSES: usize = 256;

pub fn weight(f: &Function, claims: &Claims, i: InstId) -> usize {
    match f.insts[i].op {
        _ if claims.has(i) => 0,
        Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..) | Inst::Addr { .. } | Inst::SlotAddr(..) | Inst::GlobalAddr(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Nop | Inst::Cast(CastOp::PtrToInt | CastOp::IntToPtr, ..) => 0,
        Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) => 8,
        Inst::Ck(..) => 2,
        _ => 1,
    }
}

fn mem_of(op: &mut Inst) -> Option<&mut Mem> {
    match op {
        Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) => Some(m),
        _ => None,
    }
}

struct Copies<'a> {
    depth: u32,
    used: &'a [AliasId],
}
impl Copies<'_> {
    fn local(&self, f: &Function, a: AliasId) -> bool {
        f.alias_chain(a).any(|c| c.depth >= self.depth)
    }
    fn outer(&self, f: &Function, mut a: AliasId) -> AliasId {
        while a.is_some() && self.local(f, a) {
            a = f.alias[a].parent;
        }
        a
    }
    fn fresh(&self, f: &mut Function, a: AliasId, map: &mut FxHashMap<AliasId, AliasId>, domains: &mut FxHashMap<u32, u32>) -> AliasId {
        if a.is_none() || !self.local(f, a) {
            return a;
        }
        if let Some(b) = map.get(&a) {
            return *b;
        }
        let c = f.alias[a];
        let parent = self.fresh(f, c.parent, map, domains);
        let domain = if c.depth >= self.depth {
            let next = f.alias.iter().map(|c| c.domain + 1).max().unwrap_or(0);
            *domains.entry(c.domain).or_insert(next)
        } else {
            c.domain
        };
        let b = f.alias.push(AliasClass { domain, parent, ..c });
        map.insert(a, b);
        b
    }
    fn renew(&self, f: &mut Function, blocks: &[Block], copies: usize) {
        let renew = self.used.iter().any(|a| self.local(f, *a));
        if !renew {
            return;
        }
        let few = copies * self.used.len() <= FRESH_CLASSES;
        let (mut map, mut domains) = (FxHashMap::default(), FxHashMap::default());
        for b in blocks {
            for k in 0..f.blocks[*b].insts.len() {
                let i = f.blocks[*b].insts[k];
                let mut op = f.insts[i].op;
                if let Some(m) = mem_of(&mut op) {
                    m.alias = if few { self.fresh(f, m.alias, &mut map, &mut domains) } else { self.outer(f, m.alias) };
                }
                f.insts[i].op = op;
            }
        }
    }
}

pub fn forget_local(f: &mut Function, blocks: &[Block], depth: u32) {
    for b in blocks {
        for k in 0..f.blocks[*b].insts.len() {
            let i = f.blocks[*b].insts[k];
            let mut op = f.insts[i].op;
            if let Some(m) = mem_of(&mut op) {
                m.alias = Copies { depth, used: &[] }.outer(f, m.alias);
                f.insts[i].op = op;
            }
        }
    }
}

fn forget_turn(f: &mut Function, of: Block, copy: Block) {
    let read = |f: &Function, i: InstId| match f.insts[i].op {
        Inst::Load(_, p, _, m) | Inst::MaskLoad(_, _, p, _, m) if m.has(Mem::DEREF) => Some(p),
        _ => None,
    };
    for k in 0..f.blocks[of].insts.len() {
        let (old, new) = (f.blocks[of].insts[k], f.blocks[copy].insts[k]);
        if read(f, old) != read(f, new)
            && let Some(m) = mem_of(&mut f.insts[new].op)
        {
            m.flags &= !Mem::DEREF;
        }
    }
}

pub fn replicate(f: &mut Function, blocks: &[Block], header: Block, latch: Block, copies: usize, depth: u32) -> Vec<Cloner> {
    let mut used: Vec<AliasId> = vec![];
    for b in blocks {
        for i in &f.blocks[*b].insts {
            let mut op = f.insts[*i].op;
            used.extend(mem_of(&mut op).map(|m| m.alias).filter(|a| a.is_some()));
        }
    }
    used.sort_unstable();
    used.dedup();
    let renewal = Copies { depth, used: &used };
    let mut out = vec![];
    for _ in 1..copies {
        let mut c = Cloner::default();
        c.region(f, blocks);
        let cloned: Vec<Block> = blocks.iter().map(|b| c.block(*b)).collect();
        renewal.renew(f, &cloned, copies);
        blocks.iter().zip(&cloned).for_each(|(of, copy)| forget_turn(f, *of, *copy));
        out.push(c);
    }
    let ends: Vec<(Block, Block)> = std::iter::once((header, latch)).chain(out.iter().map(|c| (c.block(header), c.block(latch)))).collect();
    for k in 0..ends.len() {
        retarget(f, ends[k].1, ends[k].0, ends[(k + 1) % ends.len()].0);
    }
    out
}

pub fn follow(f: &mut Function, b: Block, taken: impl Fn(Block) -> bool) {
    if let Term::Br { then, els, .. } = f.blocks[b].term {
        f.blocks[b].term = Term::Jump(if taken(then.block) { then } else { els });
    }
}

pub fn full(f: &mut Function, k: &mut Known, m: &Module, done: &FxHashSet<Block>) -> bool {
    full_within(f, k, Some(m), |_| true, |h| !done.contains(&h), |_| FULL_SIZE, FULL_CALL_SIZE, usize::MAX, |_, _, _, _| true)
}

pub fn full_on_a_card(f: &mut Function, k: &mut Known, m: &Module) -> bool {
    full_within(f, k, Some(m), |_| true, |_| true, |turns| if turns <= FEW_ON_A_CARD { FEW_SIZE } else { FULL_SIZE }, FULL_CALL_SIZE, MOST_LEFT_EARLY, may_leave_so_often())
}

pub fn size(f: &Function) -> usize {
    let is_gone = |b: &&BlockData| b.insts.is_empty() && matches!(b.term, Term::Unreachable);
    let claims = Claims::of(f);
    f.blocks.iter().filter(|b| !is_gone(b)).map(|b| 1 + b.insts.iter().map(|i| weight(f, &claims, *i)).sum::<usize>()).sum()
}

pub fn has_known_turns(f: &Function, known: &mut Known) -> bool {
    let n = known.nest(f);
    let mut s = Scev::new(f, &n);
    n.loops.loops.ids().any(|l| {
        let Some(shape) = n.shape[l].as_ref().filter(|x| x.innermost) else { return false };
        s.focus(l);
        shape.exits.iter().any(|e| s.exit_trip(l, e.0).and_then(|t| t.known).is_some_and(|k| (1..=MAX_COPIES).contains(&k)))
    })
}

pub fn full_where(f: &mut Function, known: &mut Known, wanted: impl Fn(Block) -> bool) -> bool {
    full_within(f, known, None, wanted, |_| false, |_| FULL_SIZE, FULL_CALL_SIZE, usize::MAX, |_, _, _, _| true)
}

pub fn slanted_nests(f: &mut Function, known: &mut Known) -> bool {
    super::canon::simplify(f, known);
    let n = known.nest(f);
    if n.shape.iter().flatten().all(|x| x.innermost) {
        return false;
    }
    let mut work: Vec<(LoopId, Block, usize)> = vec![];
    {
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            work.extend(slanted(f, &n, &mut s, l).map(|(at, k)| (l, at, k)));
        }
    }
    let mut inside: FxHashSet<Block> = FxHashSet::default();
    for &(l, at, k) in &work {
        inside.extend(unfold(f, &n, l, at, k, true));
    }
    if work.is_empty() {
        return false;
    }
    known.blocks();
    super::canon::run(f, known);
    full_within(f, known, None, |h| inside.contains(&h), |_| false, |_| FULL_NEST_SIZE, FULL_CALL_SIZE, usize::MAX, |_, _, _, _| true);
    super::canon::run(f, known);
    true
}

fn slanted(f: &Function, n: &Nest, s: &mut Scev, l: LoopId) -> Option<(Block, usize)> {
    let shape = n.shape[l].as_ref().filter(|x| !x.innermost && !n.cold.contains(x.header.0 as usize))?;
    let blocks = &n.loops.loops[l].blocks;
    let plain = |b: &Block| matches!(f.blocks[*b].term, Term::Jump(_) | Term::Br { .. }) && !f.blocks[*b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. }));
    if !blocks.iter().all(plain) {
        return None;
    }
    let size = |of: LoopId| -> usize { blocks.iter().filter(|b| n.loops.of[**b] == of).flat_map(|b| &f.blocks[*b].insts).map(|i| weight(f, n.claims(f), *i)).sum() };
    let (at, turns) = shape.exits.iter().filter_map(|e| Some((e.0, s.exit_trip(l, e.0)?.known?))).min_by_key(|t| t.1)?;
    if !(2..=MAX_COPIES).contains(&turns) {
        return None;
    }
    let mut total = size(l) * turns as usize;
    let mut slants = false;
    for c in n.loops.children(l) {
        let child = n.shape[c].as_ref().filter(|x| x.innermost)?;
        let trips: Vec<Trip> = child.exits.iter().filter_map(|e| s.exit_trip(c, e.0)).collect();
        let (first, step) = trips.iter().find_map(|t| {
            let (first, step) = t.num.split_iter(l).filter(|_| t.den == 1)?;
            Some((first.as_const()?, step.as_const()?))
        })?;
        slants |= step != 0;
        let each = size(c);
        for k in 0..turns as i64 {
            let inner = first.checked_add(step.checked_mul(k)?)?.max(0) as usize;
            total = total.checked_add(each.checked_mul(inner)?)?;
        }
    }
    (slants && total <= FULL_NEST_SIZE).then_some((at, turns as usize))
}

fn unfold(f: &mut Function, n: &Nest, l: LoopId, at: Block, k: usize, is_known: bool) -> FxHashSet<Block> {
    let shape = n.shape[l].as_ref().unwrap();
    let lp = &n.loops.loops[l];
    let copies = replicate(f, &lp.blocks, shape.header, shape.latch, k, lp.depth);
    let inside: FxHashSet<Block> = lp.blocks.iter().copied().chain(copies.iter().flat_map(|c| c.blocks.values().copied())).collect();
    for j in if is_known { 0 } else { k - 1 }..k {
        let b = if j == 0 { at } else { copies[j - 1].block(at) };
        follow(f, b, |t| inside.contains(&t) == (j + 1 < k));
    }
    if at != shape.latch {
        let last = copies.last().map_or(shape.latch, |c| c.block(shape.latch));
        f.blocks[last].term = Term::Unreachable;
    }
    inside
}

fn is_plain(f: &Function, blocks: &[Block]) -> bool {
    let suits = |i: &InstId| {
        let node = &f.insts[*i];
        !matches!(node.op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. }) && (node.first.is_none() || !f.ty(node.first).is_vector())
    };
    blocks.iter().all(|b| matches!(f.blocks[*b].term, Term::Jump(_) | Term::Br { .. }) && f.blocks[*b].insts.iter().all(suits))
}

pub fn is_asked(op: &Inst) -> bool {
    matches!(op, Inst::Check(..) | Inst::Ck(..))
}

fn is_even(op: &Inst) -> bool {
    match op {
        Inst::Bin(o, ..) => matches!(o, BinOp::Add | BinOp::Sub | BinOp::Mul),
        Inst::Cast(..) | Inst::Addr { .. } | Inst::Ck(..) | Inst::Ovf(..) | Inst::Cmp(..) => true,
        _ => false,
    }
}

fn asks_of_data(f: &Function, n: &Nest, l: LoopId) -> usize {
    let blocks = &n.loops.loops[l].blocks;
    let Some(shape) = &n.shape[l] else { return 0 };
    let insts = || blocks.iter().flat_map(|b| &f.blocks[*b].insts).copied();
    let mut own: FxHashSet<Value> = blocks.iter().flat_map(|b| f.blocks[*b].params.iter()).copied().collect();
    own.extend(insts().flat_map(|i| f.insts[i].results()));
    let (mut data, mut turns, mut unknown): (FxHashSet<Value>, FxHashSet<Value>, FxHashSet<Value>) = Default::default();
    turns.extend(f.blocks[shape.header].params.iter().copied());
    let is_unknown = |v: Value, unknown: &FxHashSet<Value>| if own.contains(&v) { unknown.contains(&v) } else { !f.def_inst(v).is_some_and(|op| op.is_const()) };
    let has = |i: InstId, test: &dyn Fn(Value) -> bool| {
        let mut found = false;
        f.operands(&f.insts[i].op, |v| found |= test(v));
        found
    };
    loop {
        let before = data.len() + turns.len() + unknown.len();
        for i in insts() {
            let op = &f.insts[i].op;
            let (is_turned, asks_outside) = (has(i, &|v| turns.contains(&v)), has(i, &|v| is_unknown(v, &unknown)));
            if matches!(op, Inst::Load(..) | Inst::Call(..)) || has(i, &|v| data.contains(&v)) || is_turned && asks_outside && !is_even(op) {
                data.extend(f.insts[i].results());
            }
            if is_turned {
                turns.extend(f.insts[i].results());
            }
            if asks_outside {
                unknown.extend(f.insts[i].results());
            }
        }
        for b in blocks {
            f.successors(*b, |t| {
                for (p, x) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                    if data.contains(x) || t.block == shape.header && own.contains(x) && unknown.contains(x) {
                        data.insert(*p);
                    }
                    if t.block != shape.header && own.contains(p) {
                        turns.extend(turns.contains(x).then_some(*p));
                        unknown.extend(is_unknown(*x, &unknown).then_some(*p));
                    }
                }
            });
        }
        if data.len() + turns.len() + unknown.len() == before {
            break;
        }
    }
    let chooses = |b: Block| matches!(f.blocks[b].term, Term::Br { cond: by, .. } | Term::Switch { val: by, .. } if data.contains(&by));
    let in_all = |b: Block| {
        let is_chosen = !n.cfg.dominates(b, shape.latch) && blocks.iter().any(|d| *d != b && chooses(*d) && n.cfg.dominates(*d, b));
        let stays = |i: &&InstId| is_asked(&f.insts[**i].op) && (has(**i, &|v| data.contains(&v)) || is_chosen && has(**i, &|v| is_unknown(v, &unknown)));
        f.blocks[b].insts.iter().filter(stays).count()
    };
    blocks.iter().map(|b| in_all(*b)).sum()
}

fn may_leave_so_often() -> impl FnMut(&Function, &Nest, LoopId, usize) -> bool {
    let mut all: FxHashMap<LoopId, usize> = FxHashMap::default();
    move |f, n, l, turns| {
        let around = n.loops.loops[l].parent;
        let exits = |l: LoopId| n.shape[l].as_ref().map_or(0, |s| s.exits.len());
        let so_far = all.entry(around).or_insert_with(|| if around.is_some() { exits(around) } else { 0 });
        let ways = (exits(l) - 1 + asks_of_data(f, n, l)).saturating_mul(turns);
        let fits = ways == 0 || *so_far + ways <= MOST_WAYS_OUT;
        if fits {
            *so_far += ways;
        }
        fits
    }
}

pub fn full_up_to(f: &mut Function, known: &mut Known, wanted: impl Fn(Block) -> bool, size: usize) -> bool {
    full_within(f, known, None, wanted, |_| false, |_| size, FULL_CALL_SIZE, MOST_WAYS_OUT, may_leave_so_often())
}

pub fn full_with_calls(f: &mut Function, known: &mut Known, wanted: impl Fn(Block) -> bool, size: usize) -> bool {
    full_within(f, known, None, wanted, |_| false, |_| size, size, usize::MAX, |_, _, _, _| true)
}

pub fn few_turns(f: &Function, n: &Nest, s: &mut Scev, l: LoopId) -> Option<(Block, usize)> {
    let shape = n.shape[l].as_ref()?;
    let blocks = &n.loops.loops[l].blocks;
    if !is_plain(f, blocks) {
        return None;
    }
    let size: usize = blocks.iter().flat_map(|b| &f.blocks[*b].insts).map(|i| weight(f, n.claims(f), *i)).sum();
    if size * 2 > MOST_TURNS_SIZE {
        return None;
    }
    let turns: Vec<(Block, usize)> = shape.exits.iter().filter_map(|e| Some((e.0, s.most_turns(l, e.0, MOST_TURNS)? as usize))).collect();
    let in_a_slot = s.turns_that_end_with_a_slot(l).filter(|k| *k <= MOST_TURNS && shape.exits.iter().any(|e| e.0 == shape.latch)).map(|k| (shape.latch, k as usize));
    turns.into_iter().chain(in_a_slot).min_by_key(|t| t.1).filter(|(_, k)| (2..=MOST_TURNS as usize).contains(k) && size * *k <= MOST_TURNS_SIZE)
}

fn full_within(f: &mut Function, known: &mut Known, tables: Option<&Module>, wanted: impl Fn(Block) -> bool, may_be_short: impl Fn(Block) -> bool, plain: impl Fn(u64) -> usize, with_calls: usize, most_left: usize, mut fits: impl FnMut(&Function, &Nest, LoopId, usize) -> bool) -> bool {
    super::canon::simplify(f, known);
    let n = known.nest(f);
    let mut work: Vec<(LoopId, Block, usize, bool)> = vec![];
    {
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            let Some(shape) = n.shape[l].clone() else { continue };
            if !shape.innermost || !wanted(shape.header) {
                continue;
            }
            let is_rare = f.attrs.cold || n.cold.contains(shape.header.0 as usize);
            let insts = || n.loops.loops[l].blocks.iter().flat_map(|b| &f.blocks[*b].insts);
            let size = || insts().map(|i| weight(f, n.claims(f), *i)).sum::<usize>();
            if !matches!(f.blocks[shape.latch].term, Term::Br { .. }) && size() > FULL_VECTOR_SIZE {
                continue;
            }
            s.focus(l);
            let trips = shape.exits.iter().filter_map(|e| Some((e.0, s.exit_trip(l, e.0)?.known?)));
            let Some((at, k)) = trips.min_by_key(|t| t.1) else {
                if may_be_short(shape.header) && !is_rare {
                    work.extend(few_turns(f, &n, &mut s, l).filter(|(_, k)| *k <= most_left).map(|(at, k)| (l, at, k, false)));
                }
                continue;
            };
            let vector = insts().any(|i| f.insts[*i].first.is_some() && f.ty(f.insts[*i].first).is_vector());
            let calls = most_left == usize::MAX && (insts().any(|i| matches!(f.insts[*i].op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..))) || n.loops.loops[l].blocks.iter().any(|b| matches!(f.blocks[*b].term, Term::Invoke { .. })));
            let limit = if is_rare {
                0
            } else if calls {
                with_calls
            } else if vector {
                FULL_VECTOR_SIZE
            } else if insts().any(|i| matches!(f.insts[*i].op, Inst::Carry(..))) {
                FULL_NEST_SIZE
            } else {
                plain(k)
            };
            let is_left_too_often = (shape.exits.len() - 1).saturating_mul(k as usize) > most_left;
            let is_short = || size().saturating_sub(2) * k as usize <= limit;
            let on_a_card = most_left != usize::MAX;
            let is_short_by_a_table = || {
                let Some(m) = tables.filter(|m| k <= MOST_TURNS && !is_rare && !vector && turns::reads_a_table(f, &n, m, l, on_a_card)) else { return false };
                turns::size_written_out(f, &n, m, l, k as usize, on_a_card).is_some_and(|s| s <= FULL_TABLE_SIZE)
            };
            if k == 1 || k > 0 && k <= MAX_COPIES && !is_left_too_often && (is_short() || is_short_by_a_table()) && fits(f, &n, l, k as usize) {
                work.push((l, at, k as usize, true));
            }
        }
    }
    for &(l, at, k, is_known) in &work {
        unfold(f, &n, l, at, k, is_known);
    }
    if !work.is_empty() {
        known.blocks();
    }
    !work.is_empty()
}

fn latency(f: &Function, i: InstId, cpu: &Cpu) -> usize {
    let k = match f.insts[i].op {
        Inst::Load(ty, ..) | Inst::MaskLoad(ty, ..) => return if ty.is_gpr() { cpu.load_gpr } else { cpu.load_vector[Width::of_bytes(ty.bytes()) as usize] } as usize,
        Inst::Bin(BinOp::Mul, ..) => Kind::Mul,
        Inst::Bin(BinOp::UDiv | BinOp::URem, a, _) => if f.ty(a).bytes() == 8 { Kind::Div64 } else { Kind::Div32 },
        Inst::Bin(BinOp::SDiv | BinOp::SRem, a, _) => if f.ty(a).bytes() == 8 { Kind::IDiv64 } else { Kind::IDiv32 },
        Inst::Bin(BinOp::FDiv, a, _) => if f.ty(a).bytes() == 8 { Kind::FDivS64 } else { Kind::FDivS32 },
        Inst::Bin(BinOp::FMul, ..) => Kind::FMul,
        Inst::Bin(BinOp::FMin | BinOp::FMax, ..) => Kind::FMinMax,
        Inst::Bin(o, ..) if o.is_float() => Kind::FAdd,
        Inst::Bin(BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax | BinOp::SAddSat | BinOp::SSubSat | BinOp::UAddSat | BinOp::USubSat, a, _) if f.ty(a).is_gpr() => return 2,
        Inst::Fma(..) => crate::vec::cost::fused_sum(cpu),
        Inst::Un(UnOp::FSqrt, a) => if f.ty(a).bytes() == 8 { Kind::FSqrtS64 } else { Kind::FSqrt32 },
        Inst::Un(UnOp::Popcnt, _) => Kind::Popcnt,
        Inst::Digest(DigestOp::ExtractBits | DigestOp::DepositBits, ..) => Kind::Pdep,
        _ => return weight(f, &Claims::default(), i),
    };
    cpu.latency(k, Width::B16) as usize
}

fn counts(f: &Function, p: Value, next: Value) -> bool {
    match f.def_inst(next) {
        Some(Inst::Bin(BinOp::Add | BinOp::Sub, a, k) | Inst::Ck(CkOp::SAdd | CkOp::UAdd | CkOp::SSub | CkOp::USub, a, k)) => a == p && f.as_iconst(k).is_some(),
        Some(Inst::Addr { base, index: Value::NONE, .. }) => base == p,
        _ => false,
    }
}

fn growth_per_turn(f: &Function, n: &Nest, l: LoopId, cpu: &Cpu, least: usize, join: fn(usize, usize) -> usize) -> usize {
    let shape = n.shape[l].as_ref().unwrap();
    let next = edge_args(f, shape.latch, shape.header);
    let turn = |first: &[usize]| -> Vec<usize> {
        let mut depth: FxHashMap<Value, usize> = f.blocks[shape.header].params.iter().copied().zip(first.iter().copied()).collect();
        for b in &n.loops.loops[l].blocks {
            for i in &f.blocks[*b].insts {
                let mut d: Option<usize> = None;
                f.operands(&f.insts[*i].op, |v| d = d.max(depth.get(&v).copied()));
                if let Some(d) = d {
                    let latency = latency(f, *i, cpu);
                    f.insts[*i].results().for_each(|r| _ = depth.insert(r, d + latency));
                }
            }
            f.successors(*b, |t| {
                for (k, v) in f.vals[t.args].iter().enumerate() {
                    if t.block != shape.header && n.loops.contains(l, t.block) {
                        let d = depth.get(v).copied().unwrap_or(0);
                        depth.entry(f.blocks[t.block].params[k]).and_modify(|p| *p = join(*p, d)).or_insert(d);
                    }
                }
            });
        }
        next.iter().zip(&f.blocks[shape.header].params).map(|(v, p)| if counts(f, *p, *v) { 0 } else { depth.get(v).copied().unwrap_or(0) }).collect()
    };
    let one = turn(&vec![0; next.len()]);
    if one.iter().all(|d| *d < least) {
        return 0;
    }
    turn(&one).iter().zip(&one).map(|(two, one)| two.saturating_sub(*one)).max().unwrap_or(0)
}

pub fn is_bound_by_latency(f: &Function, n: &Nest, l: LoopId, cpu: &Cpu) -> bool {
    let insts = || n.loops.loops[l].blocks.iter().flat_map(|b| f.blocks[*b].insts.iter().copied());
    let size: usize = insts().map(|i| weight(f, n.claims(f), i)).sum();
    let critical = growth_per_turn(f, n, l, cpu, 2, usize::max);
    critical * 2 >= size.div_ceil(cpu.dispatch as usize).max(1) * 3 && critical > 1 && !insts().any(|i| matches!(f.insts[i].op, Inst::Call(..)))
}

fn turns_until_new(f: &Function, shape: &LoopShape, size: usize) -> usize {
    let params = &f.blocks[shape.header].params;
    let next = edge_args(f, shape.latch, shape.header);
    let source: Vec<Option<usize>> = next.iter().map(|v| params.iter().position(|p| p == v)).collect();
    let handed = source.iter().enumerate().filter(|(k, s)| s.is_some_and(|s| s != *k)).count();
    if handed == 0 || handed * WORTH_HANDED < size {
        return 1;
    }
    let settled = |turns: usize| {
        (0..params.len()).all(|k| {
            let mut at = k;
            (0..turns).any(|_| match source[at] {
                Some(s) => {
                    at = s;
                    false
                }
                None => true,
            }) || at == k
        })
    };
    [2, 4, TURNED_FACTOR].into_iter().take_while(|u| u * size <= TURNED_SIZE).find(|u| settled(*u)).unwrap_or(1)
}

fn skips(f: &Function, n: &Nest, l: LoopId) -> bool {
    let from_memory = |v: Value| match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, x)) => matches!(f.def_inst(x), Some(Inst::Load(..))),
        Some(Inst::Load(..)) => true,
        _ => false,
    };
    let exits = &n.shape[l].as_ref().unwrap().exits;
    exits.len() > 1
        && exits.iter().any(|(b, _)| {
            let Term::Br { cond, then, .. } = f.blocks[*b].term else { return false };
            let stays = n.loops.contains(l, then.block);
            matches!(f.def_inst(cond), Some(Inst::Cmp(cc, x, k)) if cc == if stays { Cc::Eq } else { Cc::Ne } && f.as_iconst(k).is_some() && from_memory(x))
        })
}

pub fn factor(f: &Function, n: &Nest, l: LoopId, removed: &[InstId], cpu: &Cpu) -> usize {
    let lp = &n.loops.loops[l];
    let shape = n.shape[l].as_ref().unwrap();
    let forwards = |b: &&Block| f.blocks[**b].insts.is_empty() && matches!(f.blocks[**b].term, Term::Jump(_));
    let parts = lp.blocks.len() - lp.blocks.iter().filter(forwards).count();
    if parts > 4 || skips(f, n, l) {
        return 1;
    }
    let insts: Vec<InstId> = lp.blocks.iter().flat_map(|b| f.blocks[*b].insts.iter().copied()).filter(|i| !matches!(f.insts[*i].op, Inst::Check(..)) || !removed.contains(i)).collect();
    if insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::Check(..)) || matches!(f.insts[*i].op, Inst::Ck(..)) && !removed.contains(i)) {
        return 1;
    }
    let size: usize = insts.iter().map(|i| weight(f, n.claims(f), *i)).sum();
    if parts == 4 && size > BRANCHING_TURN {
        return 1;
    }
    let issue = cpu.dispatch as usize;
    let cycles = (size + issue).div_ceil(issue).max(2);
    let growth = growth_per_turn(f, n, l, cpu, cycles, if parts == 4 { usize::min } else { usize::max });
    if growth > 0 && (size > SMALL_TURN || growth * issue * 5 > (size + LOOP_WEIGHT) * 4) {
        let turns = turns_until_new(f, shape, size);
        let counts_dearly = cpu.arch == Arch::Wasm32 && size <= SMALL_SERIAL_TURN;
        return if turns == 1 && counts_dearly { 2 } else { turns };
    }
    if size * PARTIAL_FACTOR * 2 <= cpu.loop_ops as usize {
        return PARTIAL_FACTOR * 2;
    }
    let mut u = PARTIAL_FACTOR;
    while u > 1 && u * size > cpu.loop_ops as usize * 3 / 4 {
        u /= 2;
    }
    u
}
