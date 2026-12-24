use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Builder, Cc, Function, Inst, Term, Type, Value};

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
