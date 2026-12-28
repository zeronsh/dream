use crate::within::{home_of, leaves};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Builder, Cc, Function, Inst, Term, Type, Value};

struct Pair {
    at: Block,
    cc: Cc,
    all: Vec<Value>,
    gone: Value,
    kept: Value,
    index: Value,
    lens: [Value; 2],
    home: Block,
    holds: bool,
}

fn limit(f: &Function, c: Value, holds: bool) -> Option<(Cc, Value, Value)> {
    match f.def_inst(c)? {
        Inst::Cmp(cc @ (Cc::Ult | Cc::Ule), i, n) if holds && f.ty(i) == Type::I32 => Some((cc, i, n)),
        Inst::Cmp(cc @ (Cc::Ult | Cc::Ule), n, i) if !holds && f.ty(i) == Type::I32 => Some((cc, i, n)),
        _ => None,
    }
}

fn pair(f: &Function, cfg: &Cfg, loops: &Loops) -> Option<Pair> {
    for &at in cfg.rpo.iter().filter(|b| loops.of[**b].is_some()) {
        let Term::Br { cond, .. } = f.blocks[at].term else { continue };
        for holds in [true, false] {
            let mut all = vec![];
            leaves(f, if holds { BinOp::And } else { BinOp::Or }, cond, &mut all);
            for (k, &a) in all.iter().enumerate() {
                let Some((cc, index, n)) = limit(f, a, holds) else { continue };
                for &b in &all[k + 1..] {
                    let Some((_, _, o)) = limit(f, b, holds).filter(|l| l.0 == cc && l.1 == index && l.2 != n) else { continue };
                    if f.as_iconst(n).is_some() && f.as_iconst(o).is_some() {
                        continue;
                    }
                    let (Some(x), Some(y)) = (home_of(f, cfg, n), home_of(f, cfg, o)) else { continue };
                    let home = if cfg.dominates(x, y) { y } else { x };
                    if cfg.dominates(x, home) && cfg.dominates(y, home) && cfg.dominates(home, at) && loops.of[home].is_none() {
                        return Some(Pair { at, cc, gone: b, kept: a, index, lens: [n, o], home, holds, all });
                    }
                }
            }
        }
    }
    None
}

pub fn ask_for_the_least(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    while let Some(p) = pair(f, &cfg, &loops) {
        let term = std::mem::replace(&mut f.blocks[p.home].term, Term::None);
        let least = Builder::at(f, p.home).bin(BinOp::UMin, p.lens[0], p.lens[1]);
        f.blocks[p.home].term = term;
        let term = std::mem::replace(&mut f.blocks[p.at].term, Term::None);
        let mut b = Builder::at(f, p.at);
        let one = if p.holds { b.cmp(p.cc, p.index, least) } else { b.cmp(p.cc, least, p.index) };
        let op = if p.holds { BinOp::And } else { BinOp::Or };
        let rest: Vec<Value> = p.all.iter().filter(|v| **v != p.gone).map(|v| if *v == p.kept { one } else { *v }).collect();
        let whole = rest[1..].iter().fold(rest[0], |a, c| b.bin(op, a, *c));
        let Term::Br { then, els, hint, .. } = term else { unreachable!() };
        f.blocks[p.at].term = Term::Br { cond: whole, then, els, hint };
    }
}
