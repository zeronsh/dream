use super::edit::*;
use super::known::Known;
use super::poly::Poly;
use super::scev::*;
use super::unswitch::{MAX_BLOCKS, MAX_SIZE};
use crate::clone::Cloner;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const DEPTH: u32 = 8;
const FEW_TURNS: u64 = 8;
const MOST_BYTES_ON_TRUST: u64 = 1 << 28;

struct Push {
    at: Block,
    growing: Block,
    stays: Target,
    grows: InstId,
    size: u32,
}

struct Growth {
    turns: Trip,
    len: Poly,
    ptr: Value,
    cap: Value,
    ptrs: Vec<usize>,
    caps: Vec<usize>,
    most: Option<u64>,
}

pub fn run(f: &mut Function, k: &mut Known, m: &Module) -> bool {
    let mut changed = false;
    if !f.insts.iter().any(|i| matches!(i.op, Inst::Call(Callee::Func(g), _) if m.decls[g].attrs.grows != 0)) {
        return false;
    }
    loop {
        let n = k.nest(f);
        let found = {
            let mut s = Scev::new(f, &n);
            n.loops.loops.ids().find_map(|l| {
                s.focus(l);
                let p = push(&s, l, m)?;
                if fits(&mut s, l, &p) == Some(true) { Some((l, p, None)) } else { growth(&mut s, l, &p).map(|g| (l, p, Some(g))) }
            })
        };
        let Some((l, p, g)) = found else { return changed };
        match g {
            None => never_grows(f, p.at, p.growing, p.stays),
            Some(g) => reserve(f, &n, l, &p, &g),
        }
        changed = true;
        k.blocks();
        super::canon::run(f, k);
    }
}

fn push(s: &Scev, l: LoopId, m: &Module) -> Option<Push> {
    let shape = s.n.shape[l].as_ref().filter(|x| x.innermost && x.exits.len() == 1 && x.exits[0].0 == x.latch)?;
    let (f, blocks) = (s.f, &s.n.loops.loops[l].blocks);
    if s.n.cold.contains(shape.header.0 as usize) || blocks.len() > MAX_BLOCKS || blocks.iter().map(|b| f.blocks[*b].insts.len()).sum::<usize>() > MAX_SIZE {
        return None;
    }
    let grown = |b: Block| match f.blocks[b].insts[..] {
        [i] => match f.insts[i].op {
            Inst::Call(Callee::Func(g), args) if m.decls[g].attrs.grows != 0 => Some((i, args, m.decls[g].attrs.grows)),
            _ => None,
        },
        _ => None,
    };
    let (at, cc, cond, grows, stays) = blocks.iter().find_map(|&at| match f.blocks[at].term {
        Term::Br { cond, then, els, .. } if grown(then.block).is_some() => Some((at, Cc::Eq, cond, then, els)),
        Term::Br { cond, then, els, .. } if grown(els.block).is_some() => Some((at, Cc::Ne, cond, els, then)),
        _ => None,
    })?;
    let (call, args, size) = grown(grows.block).unwrap();
    let [context, _, len, cap, _] = f.vals[args][..] else { return None };
    let on_full = matches!(f.def_inst(cond), Some(Inst::Cmp(c, x, y)) if c == cc && ((x, y) == (len, cap) || (x, y) == (cap, len)));
    let joins = matches!(f.blocks[grows.block].term, Term::Jump(t) if t.block == stays.block) && s.n.cfg.preds[stays.block].len() == 2;
    (on_full && joins && !s.n.defined_in(l, context)).then_some(Push { at, growing: grows.block, stays, grows: call, size })
}

fn given(f: &Function, p: &Push) -> [Value; 3] {
    let Inst::Call(_, args) = f.insts[p.grows].op else { unreachable!() };
    [f.vals[args][1], f.vals[args][2], f.vals[args][3]]
}

fn most_added(f: &Function, n: &Nest, l: LoopId, from: Value, or: Option<Value>, v: Value, depth: u32) -> Option<u64> {
    if v == from || or == Some(v) {
        return Some(0);
    }
    let home = n.home[v];
    if depth == 0 || home.is_none() || !n.loops.contains(l, home) {
        return None;
    }
    if let Some(Inst::Bin(BinOp::Add, x, k)) = f.def_inst(v) {
        return most_added(f, n, l, from, or, x, depth - 1)?.checked_add(f.as_iconst(k).filter(|k| *k == 1)? as u64);
    }
    let k = f.blocks[home].params.iter().position(|p| *p == v)?;
    if n.loops.loops[l].header == home {
        return None;
    }
    let mut most = 0;
    for &b in &n.cfg.preds[home] {
        if !matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. }) {
            return None;
        }
        let mut each = Some(0);
        f.successors(b, |t| {
            if t.block == home {
                each = each.zip(most_added(f, n, l, from, or, f.vals[t.args][k], depth - 1)).map(|(a, b): (u64, u64)| a.max(b));
            }
        });
        most = most.max(each?);
    }
    Some(most)
}

fn fits(s: &mut Scev, l: LoopId, p: &Push) -> Option<bool> {
    let (f, shape) = (s.f, s.n.shape[l].clone()?);
    let (start, back) = (edge_args(f, shape.pre, shape.header), edge_args(f, shape.latch, shape.header));
    let place = |v: Value| f.blocks[shape.header].params.iter().position(|p| *p == v);
    let [_, len, cap] = given(f, p);
    let (at_len, at_cap) = (place(len)?, place(cap)?);
    let made = f.insts[p.grows].results().nth(2)?;
    if most_added(f, s.n, l, cap, Some(made), back[at_cap], DEPTH)? != 0 || most_added(f, s.n, l, len, None, back[at_len], DEPTH)? > 1 {
        return Some(false);
    }
    let turns = s.exit_trip(l, shape.latch).filter(|t| t.den == 1 && t.clamp.is_none())?;
    let room = s.poly(start[at_cap]).sub(&s.poly(start[at_len]))?;
    Some(s.prove(l, Cc::Ule, &turns.num, &room))
}

fn growth(s: &mut Scev, l: LoopId, p: &Push) -> Option<Growth> {
    let (f, shape) = (s.f, s.n.shape[l].clone()?);
    if !s.n.cfg.dominates(p.at, shape.latch) {
        return None;
    }
    let header = &f.blocks[shape.header].params;
    let (start, back) = (edge_args(f, shape.pre, shape.header), edge_args(f, shape.latch, shape.header));
    let results: Vec<Value> = f.insts[p.grows].results().collect();
    let place = |v: Value| header.iter().position(|p| *p == v);
    let [old_ptr, len, old_cap] = given(f, p);
    let (at_ptr, at_cap) = (place(old_ptr)?, place(old_cap)?);
    let (ptr, cap) = (start[at_ptr], start[at_cap]);
    let (mut ptrs, mut caps) = (vec![], vec![]);
    let Term::Jump(joined) = f.blocks[p.growing].term else { return None };
    for (k, new) in f.vals[joined.args].iter().enumerate() {
        let Some(r) = results.iter().position(|r| r == new) else { continue };
        let copy = place(f.vals[p.stays.args][k]).filter(|h| back[*h] == f.blocks[p.stays.block].params[k])?;
        let (first, copies) = match r {
            0 => (ptr, &mut ptrs),
            2 => (cap, &mut caps),
            _ => return None,
        };
        if start[copy] != first {
            return None;
        }
        copies.push(copy);
    }
    if !ptrs.contains(&at_ptr) || !caps.contains(&at_cap) {
        return None;
    }
    let turns = s.exit_trip(l, shape.latch).filter(|t| t.known.is_none_or(|n| n > FEW_TURNS))?;
    let (len, step) = s.poly(len).split_iter(l)?;
    if step.as_const() != Some(1) || !s.n.invariant(l, &len) {
        return None;
    }
    let may_leave = |i: &InstId| *i != p.grows && matches!(f.insts[*i].op, Inst::Check(..) | Inst::Ck(..) | Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. });
    let ends_early = s.n.loops.loops[l].blocks.iter().any(|b| matches!(f.blocks[*b].term, Term::Invoke { .. }) || f.blocks[*b].insts.iter().any(may_leave));
    let addressed = Some(u32::MAX as u64).filter(|_| f.attrs.narrow);
    let most = ends_early.then_some(MOST_BYTES_ON_TRUST / p.size as u64).or(addressed).filter(|most| turns.known.is_none_or(|n| n > *most));
    Some(Growth { turns, len, ptr, cap, ptrs, caps, most })
}

fn never_grows(f: &mut Function, at: Block, growing: Block, stays: Target) {
    f.blocks[at].term = Term::Jump(stays);
    f.blocks[growing].insts.clear();
    f.blocks[growing].term = Term::Unreachable;
}

fn reserve(f: &mut Function, n: &Nest, l: LoopId, p: &Push, g: &Growth) {
    let shape = n.shape[l].clone().unwrap();
    let span = f.spans[p.grows];
    let Inst::Call(callee, given) = f.insts[p.grows].op else { unreachable!() };
    let context = f.vals[given][0];
    let entry = edge_args(f, shape.pre, shape.header).to_vec();
    let mut twin = Cloner::default();
    twin.region(f, &n.loops.loops[l].blocks);
    let stays = twin.target(f, p.stays);
    never_grows(f, twin.block(p.at), twin.block(p.growing), stays);
    let word = f.ty(g.cap);
    let (grow, ready) = (f.add_block(), f.add_block());
    let (ptr, cap) = (f.add_param(ready, f.pointer()), f.add_param(ready, word));

    let mut e = Emit::new(f, span);
    let turns = emit_trip(&mut e, &g.turns);
    let len = emit_int(&mut e, &g.len);
    let len = e.cast(CastOp::Trunc, word, len);
    let room = e.bin(BinOp::Sub, g.cap, len);
    let room = e.cast(CastOp::Zext, Type::I64, room);
    let short = e.cmp(Cc::Ult, room, turns);
    let mut to_grow = e.target(grow, &[]);
    let to_ready = e.target(ready, &[g.ptr, g.cap]);
    if let Some(most) = g.most {
        let mut ask = Emit::new(e.f, span);
        let most = ask.iconst(Type::I64, most as i64);
        let sane = ask.cmp(Cc::Ule, turns, most);
        let slow = ask.target(shape.header, &entry);
        let at = ask.f.add_block();
        ask.append_to(at);
        e.f.blocks[at].term = Term::Br { cond: sane, then: to_grow, els: slow, hint: Hint::Likely };
        e.f.blocks[at].term_span = span;
        to_grow = e.target(at, &[]);
    }
    e.append_to(shape.pre);
    f.blocks[shape.pre].term = Term::Br { cond: short, then: to_grow, els: to_ready, hint: Hint::None };

    let mut e = Emit::new(f, span);
    let turns = e.cast(CastOp::Trunc, word, turns);
    e.append_to(grow);
    let args = f.vals.extend([context, g.ptr, len, g.cap, turns]);
    let call = f.make_inst(Inst::Call(callee, args), &[f.pointer(), word, word], span);
    let made: Vec<Value> = f.insts[call].results().collect();
    f.blocks[grow].insts.push(call);
    let grown = f.vals.extend([made[0], made[2]]);
    f.blocks[grow].term = Term::Jump(Target { block: ready, args: grown });

    let mut first = entry;
    g.ptrs.iter().for_each(|k| first[*k] = ptr);
    g.caps.iter().for_each(|k| first[*k] = cap);
    let first = f.vals.extend(first);
    f.blocks[ready].term = Term::Jump(Target { block: twin.block(shape.header), args: first });
    for b in [grow, ready] {
        f.blocks[b].term_span = span;
    }
    for b in &n.loops.loops[l].blocks {
        f.blocks[*b].cold = true;
    }
}
