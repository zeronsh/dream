use super::alias::*;
use super::edit::*;
use super::known::Known;
use super::poly::Poly;
use super::scev::*;
use dream_base::{BitSet, FxHashMap, Span};
use dream_ir::cfg::LoopId;
use dream_ir::*;
use std::collections::hash_map::Entry;

const MAX_WRITES: usize = 256;

pub fn run(f: &mut Function, k: &mut Known, m: &Module) -> bool {
    let mut n = k.take(f);
    if n.loops.loops.is_empty() {
        k.give(n);
        return false;
    }
    let mut alias = Alias::new(f, &n, m);
    let mut changed = false;
    for l in n.loops.loops.ids().rev() {
        if n.shape[l].is_none() {
            continue;
        }
        alias.depth = n.loops.loops[l].depth;
        changed |= hoist(f, &mut n, &alias, l);
        if promote(f, &mut n, &mut alias, l) {
            changed = true;
            hoist(f, &mut n, &alias, l);
        }
    }
    if changed {
        k.insts();
    } else {
        k.give(n);
    }
    changed
}

pub fn tells_alike(a: (TrapCode, Span), b: (TrapCode, Span)) -> bool {
    a.0 == b.0 && (a.1 == b.1 || !a.0.tells_its_place())
}

pub fn finite(f: &Function, n: &Nest, l: LoopId) -> bool {
    let Some(shape) = &n.shape[l] else { return false };
    let mut s = Scev::new(f, n);
    s.focus(l);
    shape.exits.iter().any(|(b, _)| s.exit_trip(l, *b).is_some())
}

struct Writes {
    locs: Vec<Loc>,
    opaque: Vec<Inst>,
    invokes: Vec<(Callee, dream_base::List<Value>)>,
}

fn collect_writes(s: &mut Scev, alias: &Alias, l: LoopId) -> Option<Writes> {
    let mut w = Writes { locs: vec![], opaque: vec![], invokes: vec![] };
    let n = s.n;
    for &b in &n.loops.loops[l].blocks {
        for &i in &s.f.blocks[b].insts {
            let op = s.f.insts[i].op;
            match effect_of(s.f, &op) {
                Effect::None => {}
                Effect::Access(a) => {
                    for a in a.iter().flatten().filter(|a| a.write) {
                        let x = alias.loc(s, a);
                        w.locs.push(x);
                    }
                }
                Effect::Opaque => w.opaque.push(op),
            }
        }
        if let Term::Invoke { callee, args, .. } = s.f.blocks[b].term {
            w.invokes.push((callee, args));
        }
        if w.locs.len() + w.opaque.len() + w.invokes.len() > MAX_WRITES {
            return None;
        }
    }
    Some(w)
}

pub fn speculative(mem: Mem) -> Mem {
    unclaimed(mem).with(Mem::AHEAD)
}
pub fn unclaimed(mem: Mem) -> Mem {
    Mem { align_log2: 0, flags: mem.flags & !(Mem::INVARIANT | Mem::APART | Mem::AHEAD | Mem::PLAIN), alias: AliasId::NONE }
}

fn hoist(f: &mut Function, n: &mut Nest, alias: &Alias, l: LoopId) -> bool {
    let shape = n.shape[l].clone().unwrap();
    let blocks = n.loops.loops[l].blocks.clone();
    let mut moved: Vec<(Block, InstId)> = vec![];
    let mut speculated: Vec<InstId> = vec![];
    let mut out: BitSet = BitSet::new(f.values.len());
    {
        let mut s = Scev::new(f, n);
        let mut writes: Option<Option<Writes>> = None;
        let mut ub_ok = true;
        let mut trap_ok = true;
        let mut told: Option<(TrapCode, Span)> = None;
        let mut inner_seen: Vec<LoopId> = vec![];
        for &b in &blocks {
            let must = n.cfg.dominates(b, shape.latch) && shape.exits.iter().all(|(x, _)| n.cfg.dominates(b, *x));
            let own = n.loops.of[b];
            if own != l && !inner_seen.contains(&own) {
                inner_seen.push(own);
                if !finite(f, n, own) {
                    ub_ok = false;
                    trap_ok = false;
                }
            }
            for &i in &f.blocks[b].insts {
                let op = f.insts[i].op;
                if op == Inst::Nop {
                    continue;
                }
                let mut inv = true;
                f.operands(&op, |v| inv &= !n.defined_in(l, v) || out.contains(v.0 as usize));
                let must = must && own == l;
                let ok = inv
                    && match op {
                        Inst::Check(_, c) => must && trap_ok && told.is_none_or(|x| tells_alike(x, (c, f.spans[i]))),
                        Inst::Ck(..) => must && trap_ok && told.is_none_or(|x| x.0 == TrapCode::Overflow),
                        Inst::Assume(_) | Inst::Valid(..) => must && ub_ok,
                        Inst::Load(ty, _, _, mem) if !mem.has(Mem::VOLATILE | Mem::ONCE) => {
                            let Effect::Access([Some(a), _]) = effect_of(f, &op) else { unreachable!() };
                            let loc = alias.loc(&mut s, &a);
                            (must && ub_ok || ty.scalar() != Type::B1 && (mem.has(Mem::DEREF) || alias.dereferenceable(f, &loc) || s.mapped(l, &loc.addr, &loc.addr, None, ty.bytes()).is_some())) && (loc.frozen || {
                                let w = writes.get_or_insert_with(|| collect_writes(&mut s, alias, l));
                                w.as_ref().is_some_and(|w| unwritten(f, n, l, alias, w, &loc))
                            })
                        }
                        Inst::Bin(o, _, d) if o.is_div() => must && ub_ok || f.as_iconst(d).is_some_and(|c| c != 0 && c != -1),
                        Inst::MemEq(..) | Inst::MemCmp(..) => {
                            let Effect::Access(a) = effect_of(f, &op) else { unreachable!() };
                            must && ub_ok && {
                                let locs: Vec<Loc> = a.iter().flatten().map(|a| alias.loc(&mut s, a)).collect();
                                let w = writes.get_or_insert_with(|| collect_writes(&mut s, alias, l));
                                w.as_ref().is_some_and(|w| locs.iter().all(|x| x.frozen || unwritten(f, n, l, alias, w, x)))
                            }
                        }
                        Inst::CycleCount => false,
                        Inst::Digest(..) | Inst::Sha(..) => must && ub_ok,
                        _ => op.is_pure() && (must && ub_ok || !op.may_ub()),
                    };
                if ok {
                    for r in f.insts[i].results() {
                        out.insert(r.0 as usize);
                    }
                    moved.push((b, i));
                    if matches!(op, Inst::Load(..)) && !(must && ub_ok) {
                        speculated.push(i);
                    }
                    continue;
                }
                trap_ok &= !alias.may_be_shown(&op);
                match op {
                    Inst::Check(_, c) => {
                        ub_ok = false;
                        trap_ok &= told.is_none_or(|x| tells_alike(x, (c, f.spans[i])));
                        told = Some((c, f.spans[i]));
                    }
                    Inst::Ck(..) => {
                        ub_ok = false;
                        trap_ok &= told.is_none_or(|x| x.0 == TrapCode::Overflow);
                        told = Some((TrapCode::Overflow, f.spans[i]));
                    }
                    _ if op.has_effect() && !matches!(op, Inst::Store(_, _, _, mem) if !mem.has(Mem::VOLATILE)) && !matches!(op, Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_) | Inst::MaskStore(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..)) => {
                        ub_ok = false;
                        trap_ok = false;
                    }
                    _ => {}
                }
            }
            if matches!(f.blocks[b].term, Term::Invoke { .. }) {
                ub_ok = false;
                trap_ok = false;
            }
        }
    }
    if moved.is_empty() {
        return false;
    }
    for i in speculated {
        if let Inst::Load(.., mem) = &mut f.insts[i].op {
            *mem = speculative(*mem);
        }
    }
    let mut gone = BitSet::new(f.insts.len());
    let mut from: Vec<Block> = moved.iter().map(|x| x.0).collect();
    from.dedup();
    for &(b, i) in &moved {
        gone.insert(i.0 as usize);
        for r in f.insts[i].results() {
            n.home[r] = shape.pre;
        }
        if let Inst::Assume(c) | Inst::Check(c, _) = f.insts[i].op {
            for x in n.facts.iter_mut().filter(|x| **x == (b, c)) {
                x.0 = shape.pre;
            }
        }
    }
    n.facts_moved();
    for b in from {
        f.blocks[b].insts.retain(|i| !gone.contains(i.0 as usize));
    }
    let known = f.blocks[shape.pre].insts.len();
    f.blocks[shape.pre].insts.extend(moved.iter().map(|x| x.1));
    if moved.iter().any(|x| matches!(f.insts[x.1].op, Inst::Load(..))) {
        same_loads(f, n, shape.pre, known);
    }
    true
}

fn same_loads(f: &mut Function, n: &Nest, pre: Block, known: usize) {
    let insts = f.blocks[pre].insts.clone();
    let writes = |i: &InstId| f.insts[*i].op.has_effect() && !matches!(f.insts[*i].op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_));
    let from = insts[..known].iter().rposition(writes).map_or(0, |at| at + 1);
    let mut first: FxHashMap<(Type, Value, i32), Value> = FxHashMap::default();
    let mut same: FxHashMap<Value, Value> = FxHashMap::default();
    for (at, i) in insts.iter().enumerate().skip(from) {
        let Inst::Load(ty, p, off, mem) = f.insts[*i].op else { continue };
        if mem.has(Mem::VOLATILE | Mem::ONCE) {
            continue;
        }
        let v = f.insts[*i].first;
        match first.entry((ty, same.get(&p).copied().unwrap_or(p), off)) {
            Entry::Occupied(x) if at >= known => {
                same.insert(v, *x.get());
            }
            Entry::Occupied(_) => {}
            Entry::Vacant(x) => {
                x.insert(v);
            }
        }
    }
    if !same.is_empty() {
        replace_uses(f, n.cfg.rpo.iter().copied(), &same);
    }
}

fn unwritten(f: &Function, n: &Nest, at: LoopId, alias: &Alias, w: &Writes, l: &Loc) -> bool {
    w.locs.iter().all(|x| alias.never_writes(f, x, l) || n.invariant(at, &x.addr) && n.invariant(at, &l.addr) && alias.disjoint_now(f, x, l))
        && w.opaque.iter().all(|op| !alias.opaque_touches(f, op, l).1)
        && w.invokes.iter().all(|(c, a)| !alias.call_touches(f, *c, *a, l).1)
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Event {
    Load(Value),
    Store(Value),
    Clobber { reads: bool, writes: bool, others: bool },
}

struct Cell {
    addr: Poly,
    ty: Type,
    ptr: Value,
    off: i32,
    mem: Mem,
    root: Root,
    same_claims: bool,
    events: Vec<(Block, u32, Event)>,
}

fn promote(f: &mut Function, n: &mut Nest, alias: &mut Alias, l: LoopId) -> bool {
    let shape = n.shape[l].clone().unwrap();
    let blocks = n.loops.loops[l].blocks.clone();
    let cells = find_cells(f, n, alias, l);
    let mut changed = false;
    let mut removed = BitSet::new(f.insts.len());
    let mut inserts: FxHashMap<Block, Vec<(u32, u32, InstId)>> = FxHashMap::default();
    let mut repl = Subst::default();
    for mut c in cells {
        c.events.sort_by_key(|e| (n.cfg.order[e.0], e.1));
        let moved = |e: &(Block, u32, Event)| f.blocks[e.0].insts.get(e.1 as usize).is_some_and(|i| removed.contains(i.0 as usize));
        if c.events.iter().any(moved) {
            continue;
        }
        let Some(flow) = Flow::solve(f, n, alias, l, &shape, &c) else { continue };
        changed = true;
        apply(f, n, alias, l, &shape, &blocks, &c, &flow, &mut removed, &mut inserts, &mut repl);
    }
    if !changed {
        return false;
    }
    for (b, mut ins) in inserts {
        ins.sort_by_key(|x| (x.0, x.1));
        let old = std::mem::take(&mut f.blocks[b].insts);
        let mut new = Vec::with_capacity(old.len() + ins.len());
        let mut k = 0;
        for (at, i) in old.into_iter().enumerate() {
            while k < ins.len() && ins[k].0 <= at as u32 {
                new.push(ins[k].2);
                k += 1;
            }
            new.push(i);
        }
        new.extend(ins[k..].iter().map(|x| x.2));
        f.blocks[b].insts = new;
    }
    for &b in &blocks {
        f.blocks[b].insts.retain(|i| !removed.contains(i.0 as usize));
    }
    resolve_map(&mut repl);
    let all = n.cfg.rpo.clone();
    replace_uses(f, all, &repl);
    true
}

fn find_cells(f: &Function, n: &Nest, alias: &Alias, l: LoopId) -> Vec<Cell> {
    let mut s = Scev::new(f, n);
    let blocks = &n.loops.loops[l].blocks;
    let mut cells: Vec<Cell> = vec![];
    let mut others: Vec<(Block, u32, Effect, Inst, Option<(Value, Mem)>)> = vec![];
    let mut calls: Vec<(Block, u32, Callee, dream_base::List<Value>)> = vec![];
    for &b in blocks {
        for (k, &i) in f.blocks[b].insts.iter().enumerate() {
            let op = f.insts[i].op;
            let e = effect_of(f, &op);
            if matches!(e, Effect::None) && !alias.shows_memory(&op) {
                continue;
            }
            others.push((b, k as u32, e, op, None));
            let (ty, ptr, off, mem) = match op {
                Inst::Load(ty, p, off, mem) => (ty, p, off, mem),
                Inst::Store(v, p, off, mem) => (f.ty(v), p, off, mem),
                _ => continue,
            };
            if mem.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::ONCE) || n.defined_in(l, ptr) {
                continue;
            }
            let addr = s.poly(ptr).plus(off as i64).wrapped(f.pointer().scalar_bits());
            if let Some(c) = cells.iter_mut().find(|c| c.addr == addr && c.ty == ty) {
                c.mem.alias = f.shared_alias(c.mem.alias, mem.alias);
                if !mem.has(Mem::APART) {
                    c.mem.flags &= !Mem::APART;
                }
            } else if cells.len() < 16 {
                let root = alias.root.get(ptr).copied().unwrap_or(Root::Foreign);
                cells.push(Cell { addr, ty, ptr, off, mem, root, same_claims: true, events: vec![] });
            }
        }
        if let Term::Invoke { callee, args, .. } = f.blocks[b].term {
            calls.push((b, f.blocks[b].insts.len() as u32, callee, args));
        }
    }
    if cells.is_empty() || (others.len() + calls.len()) * cells.len() > 4096 {
        return vec![];
    }
    let locs: Vec<Vec<Loc>> = others
        .iter()
        .map(|o| match &o.2 {
            Effect::Access(a) => a.iter().flatten().map(|a| alias.loc(&mut s, a)).collect(),
            _ => vec![],
        })
        .collect();
    let mut keep = vec![];
    for mut c in cells {
        let me = Loc { addr: c.addr, size: Some(c.ty.bytes() as u64), root: c.root, alias: c.mem.alias, frozen: false, apart: c.mem.has(Mem::APART), kind: 0 };
        let mut hits = 0;
        for (o, ls) in others.iter().zip(&locs) {
            let (b, k) = (o.0, o.1);
            let first = f.insts[f.blocks[b].insts[k as usize]].first;
            match o.3 {
                Inst::Load(ty, _, _, mem) if ty == c.ty && ls.first().is_some_and(|x| x.addr == c.addr) => {
                    c.same_claims &= mem == c.mem && !mem.has(Mem::AHEAD);
                    hits += 1;
                    c.events.push((b, k, Event::Load(first)));
                    continue;
                }
                Inst::Store(v, _, _, mem) if f.ty(v) == c.ty && ls.first().is_some_and(|x| x.addr == c.addr) => {
                    c.same_claims &= mem == c.mem;
                    hits += 1;
                    c.events.push((b, k, Event::Store(v)));
                    continue;
                }
                _ => {}
            }
            let (mut reads, mut writes) = (false, false);
            if matches!(o.2, Effect::None) {
                reads = !matches!(me.root, Root::Slot(_)) && !matches!(c.events.last(), Some((at, _, Event::Clobber { reads: true, .. })) if *at == b);
            } else if let Effect::Access(acc) = &o.2 {
                for (a, x) in acc.iter().flatten().zip(ls) {
                    if alias.never_overlap(f, x, &me) || n.invariant(l, &x.addr) && n.invariant(l, &me.addr) && alias.disjoint_now(f, x, &me) {
                        continue;
                    }
                    if n.invariant(l, &me.addr) && x.size.is_some_and(|size| s.never_meet((&me.addr, c.ty.bytes() as u64), (&x.addr, size), 0)) {
                        continue;
                    }
                    reads = true;
                    writes |= a.write;
                }
            } else {
                (reads, writes) = alias.opaque_touches(f, &o.3, &me);
            }
            if reads || writes {
                let others = matches!(o.2, Effect::Opaque) && alias.lets_others_run(&o.3);
                c.events.push((b, k, Event::Clobber { reads, writes, others }));
            }
        }
        for &(b, k, callee, args) in &calls {
            let (reads, writes) = alias.call_touches(f, callee, args, &me);
            if reads || writes {
                let others = alias.lets_others_run(&Inst::Call(callee, args));
                c.events.push((b, k, Event::Clobber { reads, writes, others }));
            }
        }
        if hits > 0 {
            keep.push(c);
        }
    }
    keep
}

struct Flow {
    may: FxHashMap<Block, (bool, bool)>,
    has_store: bool,
    guaranteed: bool,
}

impl Flow {
    fn solve(f: &Function, n: &Nest, alias: &Alias, l: LoopId, shape: &LoopShape, c: &Cell) -> Option<Flow> {
        let blocks = &n.loops.loops[l].blocks;
        let base_depth = n.loops.loops[l].depth;
        let weight = |b: Block| {
            let cold = if n.cold.contains(b.0 as usize) && !n.cold.contains(shape.header.0 as usize) { 1.0 / 64.0 } else { 1.0 };
            cold * 8f64.powi((n.loops.depth(b) - base_depth).min(4) as i32)
        };
        let has_store = c.events.iter().any(|e| matches!(e.2, Event::Store(_)));
        let me = Loc { addr: c.addr, size: Some(c.ty.bytes() as u64), root: c.root, alias: c.mem.alias, frozen: false, apart: c.mem.has(Mem::APART), kind: 0 };
        let readable = alias.dereferenceable(f, &me);
        let lasting = matches!(c.root, Root::Slot(_) | Root::Global(_)) || c.mem.has(Mem::DEREF) || readable;
        let mut gen_kill: FxHashMap<Block, (Option<bool>, bool)> = FxHashMap::default();
        let mut gain = 0.0;
        let mut guaranteed = false;
        let narrow = c.ty.scalar() == Type::B1;
        let first = c.events.iter().filter(|e| e.0 == shape.header).min_by_key(|e| e.1);
        if narrow && !(matches!(first, Some((_, _, Event::Load(_)))) && !c.events.iter().any(|e| matches!(e.2, Event::Clobber { writes: true, .. }))) {
            return None;
        }
        'body: for &b in blocks {
            let must = n.cfg.dominates(b, shape.latch) && shape.exits.iter().all(|(x, _)| n.cfg.dominates(b, *x));
            for &i in &f.blocks[b].insts {
                if must && c.events.iter().any(|e| e.0 == b && f.blocks[b].insts[e.1.min(f.blocks[b].insts.len() as u32 - 1) as usize] == i && matches!(e.2, Event::Load(_) | Event::Store(_))) && !matches!(f.insts[i].op, Inst::Load(.., m) if m.has(Mem::AHEAD)) {
                    guaranteed = true;
                    break 'body;
                }
                if f.insts[i].op.may_trap() || matches!(f.insts[i].op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. }) {
                    break 'body;
                }
            }
            if matches!(f.blocks[b].term, Term::Invoke { .. }) || n.loops.of[b] != l {
                break;
            }
        }
        if !guaranteed && narrow {
            return None;
        }
        for &(b, k, e) in &c.events {
            let g = gen_kill.entry(b).or_insert((None, false));
            match e {
                Event::Load(_) => gain += weight(b),
                Event::Store(_) => {
                    gain += weight(b);
                    g.0 = Some(true);
                }
                Event::Clobber { writes, .. } => {
                    if has_store {
                        gain -= weight(b);
                        g.0 = Some(false);
                    }
                    if writes {
                        gain -= weight(b);
                        if !lasting && (k as usize >= f.blocks[b].insts.len() || !matches!(effect_of(f, &f.insts[f.blocks[b].insts[k as usize]].op), Effect::Access(_))) {
                            return None;
                        }
                    }
                    if k as usize == f.blocks[b].insts.len() {
                        let Term::Invoke { ok, err, .. } = f.blocks[b].term else { unreachable!() };
                        if ok.block == err.block || [ok, err].iter().any(|t| n.loops.contains(l, t.block) && n.cfg.preds[t.block].len() != 1) {
                            return None;
                        }
                        g.1 = true;
                    }
                }
            }
        }
        if gain <= 0.0 {
            return None;
        }
        let inside_loads = c.events.iter().any(|e| matches!(e.2, Event::Load(_)));
        if !has_store && !inside_loads {
            return None;
        }
        let mapped = if guaranteed || readable || n.valid.is_empty() { None } else { Scev::new(f, n).mapped(l, &c.addr, &c.addr, None, c.ty.bytes()) };
        let others = c.events.iter().any(|e| matches!(e.2, Event::Clobber { others: true, .. }));
        let runs_beside_others = f.attrs.near && !matches!(c.root, Root::Slot(_));
        let owned = match c.root {
            _ if runs_beside_others => false,
            Root::Param(k) if f.sig.params[k as usize].has(Param::UNSHARED) => true,
            _ if alias.is_captured(c.root) && (others || !guaranteed) => false,
            Root::Slot(_) => true,
            Root::Param(_) if alias.exclusive(f, c.root) => guaranteed || readable || mapped.is_some_and(|p| alias.root[p] == c.root),
            _ => false,
        } || !runs_beside_others && (guaranteed && alias.lent(f, c.mem.alias, alias.depth) || readable && alias.may_be_written(f, c.mem.alias));
        if !guaranteed && mapped.is_none() && !readable && !c.mem.has(Mem::DEREF) {
            return None;
        }
        let dead_edge = |e: Block| shape.exits.iter().any(|x| x.1 == e && gen_kill.get(&x.0).is_some_and(|g| g.1));
        if has_store && shape.exits.iter().any(|x| dead_edge(x.1) && shape.exits.iter().filter(|y| y.1 == x.1).count() > 1) {
            return None;
        }
        let mut may: FxHashMap<Block, (bool, bool)> = blocks.iter().map(|b| (*b, (false, true))).collect();
        let mut out: FxHashMap<Block, (bool, bool)> = blocks.iter().map(|b| (*b, (false, true))).collect();
        let mut dirty = true;
        while dirty {
            dirty = false;
            for &b in blocks {
                let (mut x, mut y) = (false, true);
                for p in &n.cfg.preds[b] {
                    let (px, py) = if *p == shape.pre && b == shape.header { (false, false) } else { out[p] };
                    x |= px;
                    y &= py;
                }
                may.insert(b, (x, y));
                let o = match gen_kill.get(&b).and_then(|g| g.0) {
                    Some(v) => (v, v),
                    None => (x, y),
                };
                if out[&b] != o {
                    out.insert(b, o);
                    dirty = true;
                }
            }
        }
        if has_store && !owned {
            let mut bad = false;
            for &(b, _) in &shape.exits {
                let o = out[&b];
                bad |= o.0 && !o.1;
            }
            for &b in blocks {
                let mut d = may[&b];
                for e in c.events.iter().filter(|e| e.0 == b) {
                    match e.2 {
                        Event::Store(_) => d = (true, true),
                        Event::Clobber { .. } => {
                            bad |= d.0 && !d.1;
                            d = (false, false);
                        }
                        _ => {}
                    }
                }
            }
            for e in shape.exits.iter().map(|x| x.1) {
                let ds: Vec<bool> = shape.exits.iter().filter(|x| x.1 == e).map(|x| out[&x.0].0).collect();
                bad |= ds.iter().any(|d| *d) && !ds.iter().all(|d| *d);
            }
            if bad {
                return None;
            }
        }
        Some(Flow { may, has_store, guaranteed })
    }
}

#[allow(clippy::too_many_arguments)]
fn apply(
    f: &mut Function,
    n: &mut Nest,
    alias: &mut Alias,
    l: LoopId,
    shape: &LoopShape,
    blocks: &[Block],
    c: &Cell,
    flow: &Flow,
    removed: &mut BitSet,
    inserts: &mut FxHashMap<Block, Vec<(u32, u32, InstId)>>,
    repl: &mut Subst,
) {
    let mem = Mem { flags: c.mem.flags & (Mem::DEREF | Mem::INVARIANT | Mem::APART), ..c.mem };
    let mem = if flow.guaranteed && c.same_claims { mem } else { speculative(mem) };
    let stored = Mem { flags: mem.flags & !Mem::AHEAD, ..mem };
    let mut seq = inserts.values().map(|v| v.len() as u32).sum::<u32>();
    let mut place = |b: Block, at: u32, i: InstId| {
        seq += 1;
        inserts.entry(b).or_default().push((at, seq, i));
    };
    let new_load = |f: &mut Function, n: &mut Nest, alias: &mut Alias, b: Block| {
        let i = f.make_inst(Inst::Load(c.ty, c.ptr, c.off, mem), &[c.ty], Span::NONE);
        let v = f.insts[i].first;
        note_new(f, n, alias, v, b);
        (i, v)
    };
    let (i0, init) = new_load(f, n, alias, shape.pre);
    let end = f.blocks[shape.pre].insts.len() as u32;
    place(shape.pre, end, i0);
    let cfg = n.cfg.clone();
    let mut fix = SsaFix::new(&cfg.preds, c.ty);
    fix.define(shape.pre, init);
    enum Want {
        Load(Value),
        Store(InstId),
        Edge(Block, Block),
    }
    let mut pending: Vec<Want> = vec![];
    let mut tail_cur: FxHashMap<Block, Option<Value>> = FxHashMap::default();
    for &b in blocks {
        let mut cur: Option<Value> = None;
        let mut fresh = false;
        let mut dirty = flow.may[&b].0;
        let len = f.blocks[b].insts.len() as u32;
        for &(_, k, e) in c.events.iter().filter(|e| e.0 == b) {
            match e {
                Event::Load(v) => {
                    removed.insert(f.blocks[b].insts[k as usize].0 as usize);
                    match cur {
                        Some(x) => {
                            repl.insert(v, x);
                        }
                        None => {
                            fix.read_start(b, Site::Extra(pending.len() as u32));
                            pending.push(Want::Load(v));
                            cur = Some(v);
                        }
                    }
                }
                Event::Store(v) => {
                    removed.insert(f.blocks[b].insts[k as usize].0 as usize);
                    cur = Some(v);
                    fresh = true;
                    dirty = true;
                }
                Event::Clobber { writes, .. } => {
                    if dirty {
                        let v = cur.unwrap_or(Value::NONE);
                        let i = f.make_inst(Inst::Store(v, c.ptr, c.off, stored), &[], Span::NONE);
                        if v.is_none() {
                            fix.read_start(b, Site::Extra(pending.len() as u32));
                            pending.push(Want::Store(i));
                        }
                        place(b, k, i);
                        dirty = false;
                    }
                    if writes {
                        if k == len {
                            let Term::Invoke { ok, err, .. } = f.blocks[b].term else { unreachable!() };
                            for t in [ok, err] {
                                if n.loops.contains(l, t.block) {
                                    let (i, v) = new_load(f, n, alias, t.block);
                                    place(t.block, 0, i);
                                    fix.define_start(t.block, v);
                                }
                            }
                            cur = None;
                            tail_cur.insert(b, Some(init));
                            continue;
                        }
                        let (i, v) = new_load(f, n, alias, b);
                        place(b, k + 1, i);
                        cur = Some(v);
                        fresh = true;
                    }
                }
            }
        }
        if let Some(Some(v)) = tail_cur.get(&b) {
            fix.define(b, *v);
        } else if let (true, Some(v)) = (fresh, cur) {
            fix.define(b, v);
        }
    }
    if flow.has_store {
        let mut seen: Vec<Block> = vec![];
        for &(_, e) in &shape.exits {
            if seen.contains(&e) {
                continue;
            }
            seen.push(e);
            if shape.exits.iter().filter(|x| x.1 == e).any(|x| out_dirty(flow, c, x.0)) {
                let p = f.add_param(e, c.ty);
                note_new(f, n, alias, p, e);
                let i = f.make_inst(Inst::Store(p, c.ptr, c.off, stored), &[], Span::NONE);
                place(e, 0, i);
                let mut froms: Vec<Block> = cfg.preds[e].to_vec();
                froms.sort();
                froms.dedup();
                for from in froms {
                    fix.read_end(from, Site::Extra(pending.len() as u32));
                    pending.push(Want::Edge(from, e));
                }
            }
        }
    }
    let first_new = f.values.len();
    let fixed = fix.finish(f);
    for v in first_new..f.values.len() {
        let v = Value(v as u32);
        if let Def::Param(b, _) = f.values[v].def {
            note_new(f, n, alias, v, b);
        }
    }
    for (s, v) in fixed {
        let Site::Extra(k) = s else { continue };
        match pending[k as usize] {
            Want::Load(x) => {
                repl.insert(x, v);
            }
            Want::Store(i) => {
                if let Inst::Store(x, ..) = &mut f.insts[i].op {
                    *x = v;
                }
            }
            Want::Edge(from, e) => push_args(f, from, e, &[v]),
        }
    }
}

fn out_dirty(flow: &Flow, c: &Cell, b: Block) -> bool {
    let mut d = flow.may[&b].0;
    for e in c.events.iter().filter(|e| e.0 == b) {
        match e.2 {
            Event::Store(_) => d = true,
            Event::Clobber { .. } => d = false,
            _ => {}
        }
    }
    d
}

fn note_new(f: &Function, n: &mut Nest, alias: &mut Alias, v: Value, b: Block) {
    n.home.resize(f.values.len(), Block::NONE);
    alias.root.resize(f.values.len(), Root::Foreign);
    n.home[v] = b;
}
