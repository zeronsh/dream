use crate::alias::{Pointers, Root, meet};
use crate::pm::{Body, Change, Pass};
use crate::summary::Touch;
use dream_base::{FxHashMap, List};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const READ_IN_PLACE: Pass = Pass { name: "read-in-place", run };

const MOST_SCANNED: usize = 2000;
const ROUNDS: usize = 3;

#[derive(Clone, Copy)]
struct Copied {
    at: InstId,
    block: Block,
    pos: usize,
    from: Value,
    size: u64,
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
}

#[derive(Clone, Copy)]
struct Given {
    to: FuncId,
    args: List<Value>,
    as_param: usize,
}

#[derive(Default)]
struct Held {
    copied: Option<Copied>,
    uses: Vec<Use>,
    reach: u64,
    align_log2: u8,
    calls: Vec<Given>,
    is_lost: bool,
}
impl Held {
    fn reads(&mut self, block: Block, pos: usize, by: Reader, off: Option<i64>, size: Option<u64>) {
        let end = off.and_then(|o| u64::try_from(o).ok()).zip(size).and_then(|(o, n)| o.checked_add(n));
        self.reach = self.reach.max(end.unwrap_or(u64::MAX));
        self.uses.push(Use { block, pos, by });
    }
}

fn run(body: &mut Body) -> Change {
    let mut changed = false;
    for _ in 0..ROUNDS {
        if !fills_a_slot(&body.f) || !once(body) {
            break;
        }
        changed = true;
    }
    Change::insts(changed)
}

pub fn fills_a_slot(f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(f.insts[*i].op, Inst::MemCopy(d, ..) if matches!(f.def_inst(d), Some(Inst::SlotAddr(_, 0)))))
}

fn once(body: &mut Body) -> bool {
    let cfg = body.cfg();
    let f = &body.f;
    let pointers = Pointers::compute(f, &cfg, body.cx);
    let mut slots = readers(f, &cfg, &pointers);
    let mut chosen: FxHashMap<Slot, Copied> = FxHashMap::default();
    for (s, held) in slots.iter_mut().enumerate() {
        let Some(copied) = held.copied.filter(|_| !held.is_lost && !held.uses.is_empty()) else { continue };
        let whole = copied.size >= f.slots[Slot(s as u32)].size as u64;
        if (whole || held.reach <= copied.size) && held.align_log2 <= copied.align_log2 && keeps_promises(f, &pointers, &copied, &held.calls, &chosen) && lasts(f, &cfg, &pointers, &copied, &held.uses) {
            chosen.insert(Slot(s as u32), copied);
        }
    }
    let roots: Vec<Slot> = chosen.values().filter_map(|c| slot_of(f, c.from)).collect();
    chosen.retain(|s, _| !roots.contains(s));
    if chosen.is_empty() {
        return false;
    }
    let f = &mut body.f;
    let mut before: FxHashMap<(Block, usize), Vec<InstId>> = FxHashMap::default();
    let mut chosen: Vec<(Slot, Copied)> = chosen.into_iter().collect();
    chosen.sort_unstable_by_key(|c| c.0.0);
    for (s, copied) in &chosen {
        for u in &slots[s.0 as usize].uses {
            let new = before.entry((u.block, u.pos)).or_default();
            redirect(f, *s, copied, u, new);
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

fn slot_of(f: &Function, mut v: Value) -> Option<Slot> {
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
    let mut owner: Vec<Option<(Slot, Option<i64>)>> = vec![None; f.values.len()];
    for &b in &cfg.rpo {
        let insts = &f.blocks[b].insts;
        for (pos, &i) in insts.iter().enumerate() {
            let node = &f.insts[i];
            let whose = |v: Value| owner[v.0 as usize];
            let by = Reader::Inst(i);
            match node.op {
                Inst::SlotAddr(s, o) => owner[node.first.0 as usize] = Some((s, Some(o as i64))),
                Inst::Addr { base, index, disp, .. } => {
                    owner[node.first.0 as usize] = whose(base).map(|(s, o)| (s, o.filter(|_| index.is_none()).map(|o| f.wrapped(o + disp as i64))));
                }
                Inst::Load(ty, p, off, m) if whose(p).is_some() => {
                    let (s, o) = whose(p).unwrap();
                    let held = &mut slots[s.0 as usize];
                    held.is_lost |= crate::moves::special(&m);
                    held.reads(b, pos, by, o.map(|o| f.wrapped(o + off as i64)), Some(ty.bytes() as u64));
                }
                Inst::MemCopy(to, from, n, align_log2) => {
                    let size = f.as_iconst(n).and_then(|n| u64::try_from(n).ok());
                    if let Some((s, o)) = whose(from) {
                        slots[s.0 as usize].reads(b, pos, by, o, size);
                        slots[s.0 as usize].is_lost |= whose(to).is_some_and(|t| t.0 == s);
                    }
                    if let Some((s, o)) = whose(to) {
                        let held = &mut slots[s.0 as usize];
                        held.is_lost |= held.copied.is_some() || o != Some(0) || size.is_none();
                        held.copied = Some(Copied { at: i, block: b, pos, from, size: size.unwrap_or(0), align_log2 });
                    }
                }
                Inst::MemEq(x, y, n) | Inst::MemCmp(x, y, n) => {
                    let size = f.as_iconst(n).and_then(|n| u64::try_from(n).ok());
                    for v in [x, y] {
                        if let Some((s, o)) = whose(v) {
                            slots[s.0 as usize].reads(b, pos, by, o, size);
                        }
                    }
                }
                Inst::Call(c, args) => given(f, pointers, c, args, &owner, |s| (b, pos, by, s), &mut slots),
                Inst::Valid(..) => {}
                ref op => f.operands(op, |v| {
                    if let Some((s, _)) = whose(v) {
                        slots[s.0 as usize].is_lost = true;
                    }
                }),
            }
        }
        let term = &f.blocks[b].term;
        if let Term::Invoke { callee, args, ok, err } = term {
            given(f, pointers, *callee, *args, &owner, |s| (b, insts.len(), Reader::Term, s), &mut slots);
            for v in f.vals[ok.args].iter().chain(&f.vals[err.args]) {
                if let Some((s, _)) = owner[v.0 as usize] {
                    slots[s.0 as usize].is_lost = true;
                }
            }
        } else {
            f.term_operands(term, |v| {
                if let Some((s, _)) = owner[v.0 as usize] {
                    slots[s.0 as usize].is_lost = true;
                }
            });
        }
    }
    slots
}

fn given(f: &Function, pointers: &Pointers, c: Callee, args: List<Value>, owner: &[Option<(Slot, Option<i64>)>], at: impl Fn(Slot) -> (Block, usize, Reader, Slot), slots: &mut [Held]) {
    if let Callee::Indirect(p, _) = c
        && let Some((s, _)) = owner[p.0 as usize]
    {
        slots[s.0 as usize].is_lost = true;
    }
    for (k, v) in f.vals[args].iter().enumerate() {
        let Some((s, _)) = owner[v.0 as usize] else { continue };
        let only_read = |g: FuncId| {
            let known = pointers.cx.summary(g);
            let writes = match known.writes {
                Touch::Nothing => 0,
                Touch::Params(mask) => mask,
                Touch::Anything => u64::MAX,
            };
            k < 64 && (known.captures | writes) >> k & 1 == 0
        };
        let held = &mut slots[s.0 as usize];
        match c {
            Callee::Func(g) if only_read(g) => {
                let p = pointers.cx.m.decls[g].sig.params[k];
                held.align_log2 = held.align_log2.max(p.align_log2);
                held.calls.push(Given { to: g, args, as_param: k });
                let (block, pos, by, _) = at(s);
                held.reads(block, pos, by, None, None);
            }
            _ => held.is_lost = true,
        }
    }
}

fn is_alone(flags: u8) -> bool {
    flags & Param::NOALIAS != 0 && flags & Param::READONLY == 0
}

fn keeps_promises(f: &Function, pointers: &Pointers, copied: &Copied, calls: &[Given], chosen: &FxHashMap<Slot, Copied>) -> bool {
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
                let read_from = slot_of(f, *v).and_then(|s| chosen.get(&s)).map(|c| c.from);
                [Some(*v), read_from].into_iter().flatten().all(|v| !meet(f, &source, &pointers.anywhere(f, v)))
            })
    })
}

fn lasts(f: &Function, cfg: &Cfg, pointers: &Pointers, copied: &Copied, uses: &[Use]) -> bool {
    let place = pointers.place(f, copied.from, 0, copied.size, Mem::align(1));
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

fn redirect(f: &mut Function, s: Slot, copied: &Copied, u: &Use, new: &mut Vec<InstId>) {
    let of = |f: &Function, v: Value| f.ty(v).is_ptr() && slot_of(f, v) == Some(s);
    match u.by {
        Reader::Term => {
            let Term::Invoke { args, .. } = f.blocks[u.block].term else { unreachable!() };
            for k in 0..f.vals[args].len() {
                let v = f.vals[args][k];
                if of(f, v) {
                    f.vals[args][k] = moved(f, v, copied.from, new);
                }
            }
        }
        Reader::Inst(i) => {
            let mut turned: Vec<(Value, Value)> = vec![];
            let mut found = vec![];
            f.operands(&f.insts[i].op, |v| found.push(v));
            for v in found {
                if of(f, v) && !turned.iter().any(|t| t.0 == v) {
                    let to = moved(f, v, copied.from, new);
                    turned.push((v, to));
                }
            }
            f.map_operands(i, |v| turned.iter().find(|t| t.0 == v).map_or(v, |t| t.1));
            match &mut f.insts[i].op {
                Inst::Load(.., m) => *m = Mem { align_log2: m.align_log2.min(copied.align_log2), flags: 0, alias: AliasId::NONE },
                Inst::MemCopy(.., align_log2) => *align_log2 = (*align_log2).min(copied.align_log2),
                _ => {}
            }
        }
    }
}

fn moved(f: &mut Function, v: Value, from: Value, new: &mut Vec<InstId>) -> Value {
    let Def::Inst(i, _) = f.values[v].def else { unreachable!() };
    let op = match f.insts[i].op {
        Inst::SlotAddr(_, 0) => return from,
        Inst::SlotAddr(_, o) => Inst::Addr { base: from, index: Value::NONE, scale: 1, disp: o },
        Inst::Addr { base, index, scale, disp } => Inst::Addr { base: moved(f, base, from, new), index, scale, disp },
        _ => unreachable!(),
    };
    let ty = f.pointer();
    let i = f.make_inst(op, &[ty], f.spans[i]);
    new.push(i);
    f.insts[i].first
}
