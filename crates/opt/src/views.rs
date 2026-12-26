use crate::alias::{Pointers, Root, meet};
use crate::limits::Limits;
use crate::pm::{Body, Change, Pass};
use crate::summary::Touch;
use dream_base::{FxHashMap, List};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const READ_IN_PLACE: Pass = Pass { name: "read-in-place", run };

const MOST_SCANNED: usize = 2000;
const ROUNDS: usize = 3;
const REACH_OF_SHORT_POINTERS: u64 = 1 << 30;

#[derive(Clone, Copy)]
struct Range {
    lo: u64,
    hi: u64,
}
impl Range {
    const ALL: Range = Range { lo: 0, hi: u64::MAX };
    fn meets(self, other: Range) -> bool {
        self.lo < other.hi && other.lo < self.hi
    }
    fn is_inside(self, other: Range) -> bool {
        self.lo >= other.lo && self.hi <= other.hi
    }
}

#[derive(Clone, Copy)]
struct Spot {
    slot: Slot,
    at: Option<i64>,
    index: Value,
    scale: u32,
}

#[derive(Clone, Copy)]
struct Copied {
    at: InstId,
    block: Block,
    pos: usize,
    from: Value,
    to: Range,
    align_log2: u8,
}

#[derive(Clone, Copy)]
enum Reader {
    Inst(InstId),
    Term,
}

#[derive(Clone, Copy)]
struct Use {
    block: Block,
    pos: usize,
    by: Reader,
    through: Value,
    range: Range,
}

#[derive(Clone, Copy)]
struct Given {
    to: FuncId,
    args: List<Value>,
    as_param: usize,
}

#[derive(Default)]
struct Held {
    copies: Vec<Copied>,
    uses: Vec<Use>,
    writes: Vec<(Block, usize, Range)>,
    align_log2: u8,
    calls: Vec<Given>,
    is_lost: bool,
}

fn run(body: &mut Body) -> Change {
    let mut changed = copy_what_is_apart(body);
    for _ in 0..ROUNDS {
        if !fills_a_slot(&body.f) || !once(body) {
            break;
        }
        changed = true;
    }
    Change::insts(changed)
}

fn copy_what_is_apart(body: &mut Body) -> bool {
    let f = &body.f;
    let moves: Vec<InstId> = f.blocks.iter().flat_map(|b| &b.insts).copied().filter(|i| matches!(f.insts[*i].op, Inst::MemMove(to, from, _, _) if slot_of(f, to).is_some() && slot_of(f, from).is_some())).collect();
    if moves.is_empty() {
        return false;
    }
    let cfg = body.cfg();
    let f = &body.f;
    let pointers = Pointers::compute(f, &cfg, body.cx);
    let apart: Vec<InstId> = moves
        .into_iter()
        .filter(|i| {
            let Inst::MemMove(to, from, n, _) = f.insts[*i].op else { unreachable!() };
            let [to, from] = [to, from].map(|p| f.as_iconst(n).and_then(|n| u64::try_from(n).ok()).map_or(pointers.anywhere(f, p), |n| pointers.place(f, p, 0, n, Mem::align(1))));
            !meet(f, &to, &from)
        })
        .collect();
    for i in &apart {
        let Inst::MemMove(to, from, n, align_log2) = body.f.insts[*i].op else { unreachable!() };
        body.f.insts[*i].op = Inst::MemCopy(to, from, n, align_log2);
    }
    !apart.is_empty()
}

pub fn fills_a_slot(f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(f.insts[*i].op, Inst::MemCopy(d, ..) if matches!(f.def_inst(d), Some(Inst::SlotAddr(..)))))
}

fn once(body: &mut Body) -> bool {
    let cfg = body.cfg();
    let f = &body.f;
    let pointers = Pointers::compute(f, &cfg, body.cx);
    let slots = readers(f, &cfg, &pointers);
    let mut chosen: Vec<(Slot, Copied)> = vec![];
    for (s, held) in slots.iter().enumerate().filter(|s| !s.1.is_lost) {
        for (n, copied) in held.copies.iter().enumerate() {
            let is_alone = held.copies.iter().enumerate().all(|(k, c)| k == n || !c.to.meets(copied.to));
            let whole = copied.to.lo == 0 && copied.to.hi == f.slots[Slot(s as u32)].size as u64;
            let uses: Vec<Use> = held.uses.iter().filter(|u| u.range.meets(copied.to)).copied().collect();
            let fits = is_alone && !uses.is_empty() && (whole || uses.iter().all(|u| u.range.is_inside(copied.to))) && held.align_log2 <= copied.align_log2;
            if fits
                && keeps_promises(f, &pointers, copied, &held.calls, &chosen)
                && (lasts(f, &cfg, &pointers, copied, &uses) || held.copies.len() == 1 && held.writes.is_empty() && whole && lasts_where_it_is_filled(f, &cfg, &pointers, copied, &uses))
                && held.writes.iter().filter(|w| w.2.meets(copied.to)).all(|w| is_never_read(f, (w.0, w.1), copied, &uses))
            {
                chosen.push((Slot(s as u32), *copied));
            }
        }
    }
    let roots: Vec<Slot> = chosen.iter().filter_map(|c| slot_of(f, c.1.from)).collect();
    chosen.retain(|c| !roots.contains(&c.0));
    if chosen.is_empty() {
        return false;
    }
    let f = &mut body.f;
    let mut before: FxHashMap<(Block, usize), Vec<InstId>> = FxHashMap::default();
    for (s, copied) in &chosen {
        for u in slots[s.0 as usize].uses.iter().filter(|u| u.range.meets(copied.to)) {
            let new = before.entry((u.block, u.pos)).or_default();
            redirect(f, copied, u, new);
        }
    }
    for b in cfg.rpo.iter().copied() {
        let old = std::mem::take(&mut f.blocks[b].insts);
        let mut insts = Vec::with_capacity(old.len());
        for (n, i) in old.iter().enumerate() {
            insts.extend(before.remove(&(b, n)).into_iter().flatten());
            if !chosen.iter().any(|c| c.1.at == *i) {
                insts.push(*i);
            }
        }
        insts.extend(before.remove(&(b, old.len())).into_iter().flatten());
        f.blocks[b].insts = insts;
    }
    true
}

pub fn slot_of(f: &Function, mut v: Value) -> Option<Slot> {
    loop {
        match f.def_inst(v)? {
            Inst::SlotAddr(s, _) => return Some(s),
            Inst::Addr { base, .. } => v = base,
            _ => return None,
        }
    }
}

fn readers(f: &Function, cfg: &Cfg, pointers: &Pointers) -> Vec<Held> {
    let mut slots: Vec<Held> = f.slots.iter().map(|_| Held::default()).collect();
    let mut owner: Vec<Option<Spot>> = vec![None; f.values.len()];
    let mut limits = Limits::default();
    for &b in &cfg.rpo {
        let insts = &f.blocks[b].insts;
        for (pos, &i) in insts.iter().enumerate() {
            let node = &f.insts[i];
            let whose = |v: Value| owner[v.0 as usize];
            let range = |s: Spot, off: i64, size: Option<u64>| {
                let lo = u64::try_from(f.wrapped(s.at?.checked_add(off)?)).ok()?;
                let last = if s.index.is_some() { limits.at_most(f, cfg, s.index, b).checked_mul(s.scale as u64)? } else { 0 };
                let hi = lo.checked_add(last)?.checked_add(size?)?;
                (!f.counts_in_words() || hi < REACH_OF_SHORT_POINTERS).then_some(Range { lo, hi })
            };
            let reads = |through: Value, off: i64, size: Option<u64>, slots: &mut [Held]| {
                let Some(s) = whose(through) else { return };
                slots[s.slot.0 as usize].uses.push(Use { block: b, pos, by: Reader::Inst(i), through, range: range(s, off, size).unwrap_or(Range::ALL) });
            };
            match node.op {
                Inst::SlotAddr(slot, o) => owner[node.first.0 as usize] = Some(Spot { slot, at: Some(o as i64), index: Value::NONE, scale: 1 }),
                Inst::Addr { base, index, disp, scale } => {
                    owner[node.first.0 as usize] = whose(base).map(|s| {
                        let at = s.at.and_then(|o| o.checked_add(disp as i64)).map(|o| f.wrapped(o));
                        match (s.index.is_some(), index.is_some()) {
                            (_, false) => Spot { at, ..s },
                            (false, true) => Spot { at, index, scale, ..s },
                            (true, true) => Spot { at: None, ..s },
                        }
                    });
                }
                Inst::Load(ty, p, off, m) if whose(p).is_some() => {
                    let s = whose(p).unwrap();
                    let stays = range(s, off as i64, Some(ty.bytes() as u64)).is_some_and(|r| r.hi <= f.slots[s.slot].size as u64);
                    slots[s.slot.0 as usize].is_lost |= m.has(Mem::VOLATILE | Mem::NONTEMPORAL) || m.has(Mem::AHEAD) && !stays;
                    reads(p, off as i64, Some(ty.bytes() as u64), &mut slots);
                }
                Inst::Store(v, p, off, m) if whose(v).is_none() && whose(p).is_some() => {
                    let s = whose(p).unwrap();
                    let held = &mut slots[s.slot.0 as usize];
                    held.is_lost |= crate::moves::special(&m);
                    held.writes.push((b, pos, range(s, off as i64, Some(f.ty(v).bytes() as u64)).unwrap_or(Range::ALL)));
                }
                Inst::MemCopy(to, from, n, align_log2) => {
                    let size = f.as_iconst(n).and_then(|n| u64::try_from(n).ok());
                    reads(from, 0, size, &mut slots);
                    if let Some(s) = whose(to) {
                        let place = range(s, 0, size).filter(|_| s.index.is_none());
                        let held = &mut slots[s.slot.0 as usize];
                        held.is_lost |= place.is_none() || whose(from).is_some_and(|x| x.slot == s.slot) || crate::held::copies_what_others_change(f, insts.get(pos + 1));
                        held.copies.push(Copied { at: i, block: b, pos, from, to: place.unwrap_or(Range::ALL), align_log2 });
                    }
                }
                Inst::MemEq(x, y, n) | Inst::MemCmp(x, y, n) => {
                    let size = f.as_iconst(n).and_then(|n| u64::try_from(n).ok());
                    reads(x, 0, size, &mut slots);
                    if x != y {
                        reads(y, 0, size, &mut slots);
                    }
                }
                Inst::Call(c, args) => given(f, pointers, c, args, &owner, (b, pos, Reader::Inst(i)), &mut slots),
                Inst::Valid(..) => {}
                Inst::Check(cond, _) | Inst::Assume(cond) => limits.learn(f, cfg, cond, true, b),
                ref op => f.operands(op, |v| lose(&owner, v, &mut slots)),
            }
        }
        limits.learn_from_the_end(f, cfg, b);
        let term = &f.blocks[b].term;
        if let Term::Invoke { callee, args, ok, err } = term {
            given(f, pointers, *callee, *args, &owner, (b, insts.len(), Reader::Term), &mut slots);
            f.vals[ok.args].iter().chain(&f.vals[err.args]).for_each(|v| lose(&owner, *v, &mut slots));
        } else {
            f.term_operands(term, |v| lose(&owner, v, &mut slots));
        }
    }
    slots
}

fn lose(owner: &[Option<Spot>], v: Value, slots: &mut [Held]) {
    if let Some(s) = owner[v.0 as usize] {
        slots[s.slot.0 as usize].is_lost = true;
    }
}

fn given(f: &Function, pointers: &Pointers, c: Callee, args: List<Value>, owner: &[Option<Spot>], (block, pos, by): (Block, usize, Reader), slots: &mut [Held]) {
    if let Callee::Indirect(p, _) = c {
        lose(owner, p, slots);
    }
    for (k, v) in f.vals[args].iter().enumerate() {
        let Some(Spot { slot, .. }) = owner[v.0 as usize] else { continue };
        let only_read = |g: FuncId| {
            let known = pointers.cx.summary(g);
            let writes = match known.writes {
                Touch::Nothing => 0,
                Touch::Params(mask) => mask,
                Touch::Anything => u64::MAX,
            };
            k < 64 && (known.captures | writes) >> k & 1 == 0
        };
        let held = &mut slots[slot.0 as usize];
        match c {
            Callee::Func(g) if only_read(g) => {
                let p = pointers.cx.m.decls[g].sig.params[k];
                held.align_log2 = held.align_log2.max(p.align_log2);
                held.calls.push(Given { to: g, args, as_param: k });
                held.uses.push(Use { block, pos, by, through: *v, range: Range::ALL });
            }
            _ => held.is_lost = true,
        }
    }
}

fn is_alone(flags: u8) -> bool {
    flags & Param::NOALIAS != 0 && flags & Param::READONLY == 0
}

fn keeps_promises(f: &Function, pointers: &Pointers, copied: &Copied, calls: &[Given], chosen: &[(Slot, Copied)]) -> bool {
    let root = pointers.root(copied.from);
    let source = pointers.anywhere(f, copied.from);
    let given_with = |flag: u8| matches!(root, Root::Param(k) if f.sig.params[k as usize].has(flag));
    let is_ours = match root {
        Root::Slot(_) => pointers.private(root),
        Root::Param(k) => is_alone(f.sig.params[k as usize].flags) && pointers.private(root),
        _ => false,
    };
    let is_constant = matches!(root, Root::Global(g) if !pointers.cx.global(g).writable);
    calls.iter().all(|c| {
        let params = &pointers.cx.m.decls[c.to].sig.params;
        let own = params[c.as_param];
        let wants_all = |p: &Param| is_alone(p.flags) || p.has(Param::CTX);
        let unmet = is_alone(own.flags) && !is_ours || own.has(Param::UNSHARED) && !own.has(Param::READONLY) && !is_ours && !given_with(Param::UNSHARED);
        !unmet
            && f.vals[c.args].iter().zip(params).enumerate().all(|(k, (v, p))| {
                if k == c.as_param || !f.ty(*v).is_ptr() || !wants_all(&own) && !wants_all(p) {
                    return true;
                }
                if is_constant && !wants_all(&own) && is_alone(p.flags) && pointers.root(*v) != root {
                    return true;
                }
                let slot = slot_of(f, *v);
                let read_from = chosen.iter().filter(|c| Some(c.0) == slot).map(|c| c.1.from);
                read_from.chain([*v]).all(|v| !meet(f, &source, &pointers.anywhere(f, v)))
            })
    })
}

fn lasts(f: &Function, cfg: &Cfg, pointers: &Pointers, copied: &Copied, uses: &[Use]) -> bool {
    let place = pointers.place(f, copied.from, 0, copied.to.hi - copied.to.lo, Mem::align(1));
    let read = pointers.read_at(place);
    let mut left = MOST_SCANNED;
    let mut stays = |ops: &[InstId]| {
        left = left.saturating_sub(ops.len());
        left > 0 && ops.iter().all(|i| *i == copied.at || !pointers.written_by(f, &f.insts[*i].op).changes(f, &read))
    };
    let goes_on = |b: Block| match f.blocks[b].term {
        Term::Invoke { callee, args, .. } => !pointers.written_by(f, &Inst::Call(callee, args)).changes(f, &read),
        _ => true,
    };
    let mut seen = vec![false; f.blocks.len()];
    let mut work: Vec<Block> = vec![];
    for u in uses {
        let insts = &f.blocks[u.block].insts;
        let end = (u.pos + 1).min(insts.len());
        if matches!(u.by, Reader::Term) && !goes_on(u.block) {
            return false;
        }
        if u.block == copied.block {
            if u.pos <= copied.pos || !stays(&insts[copied.pos + 1..end]) {
                return false;
            }
            continue;
        }
        if !cfg.dominates(copied.block, u.block) || !stays(&insts[..end]) {
            return false;
        }
        work.extend(cfg.preds[u.block].iter().copied());
        while let Some(b) = work.pop() {
            if std::mem::replace(&mut seen[b.0 as usize], true) {
                continue;
            }
            let from = if b == copied.block { copied.pos + 1 } else { 0 };
            if !stays(&f.blocks[b].insts[from..]) || !goes_on(b) {
                return false;
            }
            if b != copied.block {
                work.extend(cfg.preds[b].iter().copied());
            }
        }
    }
    true
}

fn lasts_where_it_is_filled(f: &Function, cfg: &Cfg, pointers: &Pointers, copied: &Copied, uses: &[Use]) -> bool {
    let bytes = copied.to.hi - copied.to.lo;
    let Some(Inst::SlotAddr(slot, o)) = f.def_inst(copied.from) else { return false };
    let is_inside = u64::try_from(o).is_ok_and(|o| o + bytes <= f.slots[slot].size as u64);
    let Def::Inst(def, _) = f.values[copied.from].def else { return false };
    let Some(home) = f.blocks[Function::ENTRY].insts.iter().position(|i| *i == def) else { return false };
    let is_known = uses.iter().all(|u| u.block != Function::ENTRY || home < u.pos);
    let is_term = uses.iter().any(|u| matches!(u.by, Reader::Term));
    if !is_inside || !is_known || is_term || f.blocks.iter().any(|b| matches!(b.term, Term::Invoke { .. })) || f.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > MOST_SCANNED {
        return false;
    }
    let read = pointers.read_at(pointers.place(f, copied.from, 0, bytes, Mem::align(1)));
    let is_at = |b: Block, n: usize| b == copied.block && n == copied.pos;
    let mut after: Vec<Option<usize>> = vec![None; f.blocks.len()];
    let mut work = vec![(copied.block, copied.pos + 1)];
    while let Some((b, from)) = work.pop() {
        if after[b.0 as usize].is_some_and(|old| old <= from) {
            continue;
        }
        after[b.0 as usize] = Some(from);
        if from > copied.pos || b != copied.block {
            f.successors(b, |t| work.push((t.block, 0)));
        }
    }
    let changes = |b: Block, from: usize, to: usize| {
        let Some(first) = after[b.0 as usize] else { return false };
        (from.max(first)..to).any(|n| !is_at(b, n) && pointers.written_by(f, &f.insts[f.blocks[b].insts[n]].op).changes(f, &read))
    };
    let mut seen = vec![false; f.blocks.len()];
    let mut work: Vec<(Block, usize)> = uses.iter().map(|u| (u.block, u.pos + 1)).collect();
    let mut is_whole = false;
    while let Some((b, to)) = work.pop() {
        let is_all = to >= f.blocks[b].insts.len();
        if is_all && std::mem::replace(&mut seen[b.0 as usize], true) {
            continue;
        }
        let from = if b == copied.block && copied.pos < to { copied.pos + 1 } else { 0 };
        is_whole |= from > 0;
        if changes(b, from, to) {
            return false;
        }
        if from == 0 {
            work.extend(cfg.preds[b].iter().map(|p| (*p, f.blocks[*p].insts.len())));
        }
    }
    is_whole
}

fn is_never_read(f: &Function, written: (Block, usize), copied: &Copied, uses: &[Use]) -> bool {
    let mut seen = vec![false; f.blocks.len()];
    let mut work = vec![(written.0, written.1 + 1)];
    while let Some((b, from)) = work.pop() {
        let read = uses.iter().filter(|u| u.block == b && u.pos >= from).map(|u| u.pos).min();
        let copy = (copied.block == b && copied.pos >= from).then_some(copied.pos);
        if read.is_some_and(|r| copy.is_none_or(|c| r < c)) {
            return false;
        }
        if copy.is_none() {
            f.successors(b, |t| {
                if !std::mem::replace(&mut seen[t.block.0 as usize], true) {
                    work.push((t.block, 0));
                }
            });
        }
    }
    true
}

fn redirect(f: &mut Function, copied: &Copied, u: &Use, new: &mut Vec<InstId>) {
    let to = moved(f, u.through, copied, new);
    match u.by {
        Reader::Term => {
            let Term::Invoke { args, .. } = f.blocks[u.block].term else { unreachable!() };
            for k in 0..f.vals[args].len() {
                if f.vals[args][k] == u.through {
                    f.vals[args][k] = to;
                }
            }
        }
        Reader::Inst(i) => {
            f.map_operands(i, |v| if v == u.through { to } else { v });
            match &mut f.insts[i].op {
                Inst::Load(.., m) => *m = Mem { align_log2: m.align_log2.min(copied.align_log2), flags: m.flags & Mem::AHEAD, alias: AliasId::NONE },
                Inst::MemCopy(.., align_log2) => *align_log2 = (*align_log2).min(copied.align_log2),
                _ => {}
            }
        }
    }
}

fn moved(f: &mut Function, v: Value, copied: &Copied, new: &mut Vec<InstId>) -> Value {
    let Def::Inst(i, _) = f.values[v].def else { unreachable!() };
    let op = match f.insts[i].op {
        Inst::SlotAddr(_, o) if o as i64 == copied.to.lo as i64 => return copied.from,
        Inst::SlotAddr(_, o) => Inst::Addr { base: copied.from, index: Value::NONE, scale: 1, disp: o - copied.to.lo as i32 },
        Inst::Addr { base, index, scale, disp } => Inst::Addr { base: moved(f, base, copied, new), index, scale, disp },
        _ => unreachable!(),
    };
    let ty = f.pointer();
    let i = f.make_inst(op, &[ty], f.spans[i]);
    new.push(i);
    f.insts[i].first
}
