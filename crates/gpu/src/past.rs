use crate::top::holds_at_first;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Builder, Cc, Function, Inst, Module, Term, Type, Value};

const MOST_ROUNDS: u32 = 1 << 16;

fn plus(f: &Function, v: Value) -> (Value, u32) {
    if let Some(Inst::Bin(BinOp::Add, a, b)) = f.def_inst(v) {
        if let Some(k) = f.as_iconst(b) {
            return (a, k as u32);
        }
        if let Some(k) = f.as_iconst(a) {
            return (b, k as u32);
        }
    }
    (v, 0)
}

fn one<T: PartialEq>(mut all: impl Iterator<Item = Option<T>>) -> Option<T> {
    let first = all.next()??;
    all.all(|x| x.as_ref() == Some(&first)).then_some(first)
}

fn last_asked(f: &Function, cfg: &Cfg, head: Block, inside: &[Block], b: Block) -> Option<(Value, u32, bool)> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    let stays = inside.contains(&then.block);
    if stays == inside.contains(&els.block) {
        return None;
    }
    let Some(Inst::Cmp(cc @ (Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge), x, y)) = f.def_inst(cond) else { return None };
    if f.ty(x) != Type::I32 {
        return None;
    }
    let (asked, limit, cc) = match (f.as_iconst(x), f.as_iconst(y)) {
        (None, Some(k)) => (x, k as u32, cc),
        (Some(k), None) => (y, k as u32, cc.swap()),
        _ => return None,
    };
    let (count, off) = plus(f, asked);
    let k = f.blocks[head].params.iter().position(|p| *p == count)?;
    let given = |p: Block| {
        let mut all = vec![];
        f.successors(p, |t| {
            if t.block == head {
                all.push(f.vals[t.args][k]);
            }
        });
        all
    };
    let (back, first): (Vec<Block>, Vec<Block>) = cfg.preds[head].iter().partition(|p| inside.contains(p));
    let start = one(first.into_iter().flat_map(given).map(|v| f.as_iconst(v).map(|k| k as u32)))?;
    let step = one(back.into_iter().flat_map(given).map(|v| Some(plus(f, v)).filter(|p| p.0 == count).map(|p| p.1)))?;
    if step == 0 || step >> 31 != 0 {
        return None;
    }
    let goes_on = |x: u32| {
        stays
            == match cc {
                Cc::Ult => x < limit,
                Cc::Ule => x <= limit,
                Cc::Ugt => x > limit,
                _ => x >= limit,
            }
    };
    let mut now = start.wrapping_add(off);
    let mut is_past = false;
    for _ in 0..MOST_ROUNDS.min(u32::MAX >> step.trailing_zeros()) {
        if !goes_on(now) {
            return is_past.then_some((asked, now, stays));
        }
        let next = now.wrapping_add(step);
        is_past |= next < now;
        now = next;
    }
    None
}

fn asks_away(f: &Function, cfg: &Cfg, head: Block, inside: &[Block], b: Block) -> Option<(Value, Value, bool, bool)> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    let stays = inside.contains(&then.block);
    if stays == inside.contains(&els.block) {
        return None;
    }
    let Some(Inst::Cmp(cc, x, y)) = f.def_inst(cond) else { return None };
    if f.ty(x) != Type::I32 {
        return None;
    }
    let step = |asked: Value| {
        let count = plus(f, asked).0;
        let k = f.blocks[head].params.iter().position(|p| *p == count)?;
        let mut all = vec![];
        for p in cfg.preds[head].iter().filter(|p| inside.contains(p)) {
            f.successors(*p, |t| {
                if t.block == head {
                    all.push(f.vals[t.args][k]);
                }
            });
        }
        one(all.into_iter().map(|v| Some(plus(f, v)).filter(|p| p.0 == count).map(|p| p.1 as i32))).filter(|k| *k != 0)
    };
    let (asked, limit, cc, step) = match (step(x), step(y)) {
        (Some(k), None) => (x, y, cc, k),
        (None, Some(k)) => (y, x, cc.swap(), k),
        _ => return None,
    };
    let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
    let is_below = matches!(cc, Cc::Ult | Cc::Slt | Cc::Ule | Cc::Sle);
    let falls = (step < 0) == stays;
    let off = plus(f, asked).1 as i32;
    let least = f.as_iconst(limit).map(|k| k as i32 as i64 + matches!(cc, Cc::Sgt | Cc::Sle) as i64);
    let asks_for_the_sign = signed && step < 0 && off < 0 && least == Some(off as i64);
    let may_begin_past = || {
        let k = f.blocks[head].params.iter().position(|p| *p == plus(f, asked).0).unwrap();
        cfg.preds[head].iter().filter(|p| !inside.contains(p)).any(|p| {
            let mut first = vec![];
            f.successors(*p, |t| {
                if t.block == head {
                    first.push(f.vals[t.args][k]);
                }
            });
            let goes_on = if stays { cc } else { cc.negate() };
            first.into_iter().any(|v| f.as_iconst(v).is_none() && !holds_at_first(f, cfg, *p, goes_on, v, limit))
        })
    };
    let begins_past = off != 0 && (off < 0) == (step < 0) && !matches!(cc, Cc::Eq | Cc::Ne) && may_begin_past();
    (is_below == falls || asks_for_the_sign || begins_past).then_some(match cc {
        Cc::Ult | Cc::Slt => (asked, limit, true, signed),
        Cc::Uge | Cc::Sge => (asked, limit, false, signed),
        Cc::Ugt | Cc::Sgt => (limit, asked, true, signed),
        Cc::Ule | Cc::Sle => (limit, asked, false, signed),
        _ => return None,
    })
}

fn is_less(at: &mut Builder, x: Value, y: Value, holds: bool, signed: bool) -> Value {
    let on = at.iconst(Type::I32, -1);
    let (x_only, either) = if signed {
        let no = at.bin(BinOp::Xor, y, on);
        (at.bin(BinOp::And, x, no), at.bin(BinOp::Or, x, no))
    } else {
        let no = at.bin(BinOp::Xor, x, on);
        (at.bin(BinOp::And, no, y), at.bin(BinOp::Or, no, y))
    };
    let far = at.bin(BinOp::Sub, x, y);
    let near = at.bin(BinOp::And, either, far);
    let all = at.bin(BinOp::Or, x_only, near);
    let zero = at.iconst(Type::I32, 0);
    at.cmp(if holds { Cc::Slt } else { Cc::Sge }, all, zero)
}

fn may_begin_at_the_last_numbers(f: &Function, cfg: &Cfg, head: Block, inside: &[Block], b: Block) -> bool {
    let Term::Br { cond, .. } = f.blocks[b].term else { return false };
    let Some(Inst::Cmp(Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge, x, y)) = f.def_inst(cond) else { return false };
    [x, y].into_iter().any(|asked| {
        let (count, off) = plus(f, asked);
        off != 0
            && f.blocks[head].params.iter().position(|p| *p == count).is_some_and(|k| {
                let mut is_known = true;
                for p in cfg.preds[head].iter().filter(|p| !inside.contains(p)) {
                    f.successors(*p, |t| is_known &= t.block != head || f.as_iconst(f.vals[t.args][k]).is_some());
                }
                !is_known
            })
    })
}

pub fn heads_that_may_begin_at_the_last_numbers(f: &Function) -> Vec<Block> {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    loops.loops.iter().filter(|l| l.blocks.iter().any(|b| may_begin_at_the_last_numbers(f, &cfg, l.header, &l.blocks, *b))).map(|l| l.header).collect()
}

pub fn ask_what_ends_past_the_words(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    for l in loops.loops.iter() {
        for &b in &l.blocks {
            if let Some((x, y, holds, signed)) = asks_away(f, &cfg, l.header, &l.blocks, b) {
                let mut term = std::mem::replace(&mut f.blocks[b].term, Term::None);
                let own = is_less(&mut Builder::at(f, b), x, y, holds, signed);
                if let Term::Br { cond, .. } = &mut term {
                    *cond = own;
                }
                f.blocks[b].term = term;
            }
        }
    }
}

pub fn ask_for_the_last_past_the_end(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    for l in loops.loops.iter() {
        for &b in &l.blocks {
            if let Some((asked, last, stays)) = last_asked(f, &cfg, l.header, &l.blocks, b) {
                let mut term = std::mem::replace(&mut f.blocks[b].term, Term::None);
                let mut at = Builder::at(f, b);
                let last = at.iconst(Type::I32, last as i32 as i64);
                let own = at.cmp(if stays { Cc::Ne } else { Cc::Eq }, asked, last);
                if let Term::Br { cond, .. } = &mut term {
                    *cond = own;
                }
                f.blocks[b].term = term;
            }
        }
    }
}

pub fn nothing_lies_outside(m: &Module, f: &mut Function) {
    let room = |f: &Function, mut p: Value| {
        let mut at = 0;
        loop {
            let (size, off) = match f.def_inst(p)? {
                Inst::Addr { base, index, disp, .. } if index.is_none() => {
                    at += disp as i64;
                    p = base;
                    continue;
                }
                Inst::SlotAddr(s, o) => (f.slots[s].size as i64, o),
                Inst::GlobalAddr(g, o) => (m.globals[g].data.len() as i64 + m.globals[g].zeroed as i64, o),
                _ => return None,
            };
            return Some((at + off as i64, size));
        }
    };
    for i in f.insts.ids() {
        let (p, off, ty) = match f.insts[i].op {
            Inst::Load(ty, p, off, _) => (p, off, ty),
            Inst::Store(v, p, off, _) => (p, off, f.ty(v)),
            _ => continue,
        };
        let Some((at, size)) = room(f, p) else { continue };
        let at = at + off as i64;
        if at >= 0 && at + ty.bytes() as i64 <= (size + 3) & !3 {
            continue;
        }
        f.insts[i].op = match f.insts[i].op {
            Inst::Store(..) => Inst::Nop,
            _ if ty == Type::F32 => Inst::Fconst(ty, 0),
            _ => Inst::Iconst(ty, 0),
        };
    }
}
