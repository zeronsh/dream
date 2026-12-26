use dream_base::Span;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, CastOp, Def, Function, Hint, Inst, Mem, Target, Term, Type, UnOp, Value};
use dream_opt::loops::edit::Emit;

const MOST_WORK: u32 = 8;
const MOST_CHOSEN: usize = 4;

fn is_given(f: &Function, op: &Inst) -> bool {
    let Inst::Load(ty, mut p, off, m) = *op else { return false };
    let mut end = off as i64 + ty.bytes() as i64;
    while let Some(Inst::Addr { base, index, disp, .. }) = f.def_inst(p) {
        if index.is_some() || disp < 0 {
            return false;
        }
        end += disp as i64;
        p = base;
    }
    let is_alone = f.sig.params.iter().filter(|p| p.deref > 0).count() == 1;
    is_alone && !m.has(Mem::VOLATILE) && off >= 0 && matches!(f.values[p].def, Def::Param(Function::ENTRY, k) if f.sig.params[k as usize].deref as i64 >= end)
}

fn work(f: &Function, b: Block) -> Option<u32> {
    let mut all = 0;
    for &i in &f.blocks[b].insts {
        let op = &f.insts[i].op;
        if is_given(f, op) {
            continue;
        }
        if !op.is_pure() || op.may_ub() || f.insts[i].count != 1 {
            return None;
        }
        all += match op {
            _ if op.is_const() => 0,
            Inst::Cast(CastOp::Bitcast, ..) | Inst::Addr { .. } => 0,
            Inst::Bin(BinOp::FDiv, ..) => 4,
            Inst::Un(UnOp::FSqrt, _) | Inst::Fma(..) => 4,
            _ => 1,
        };
    }
    Some(all)
}

fn arm(f: &Function, cfg: &Cfg, b: Block, t: Target) -> Option<(Target, u32)> {
    let is_alone = matches!(cfg.preds[t.block], [_]) && t.args.is_empty() && f.blocks[t.block].params.is_empty() && t.block != b;
    match f.blocks[t.block].term {
        Term::Jump(on) if is_alone => Some((on, work(f, t.block)?)),
        _ => None,
    }
}

pub fn choose_without_branches(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let mut gone = vec![false; f.blocks.len()];
    for &b in cfg.rpo.iter().rev() {
        while !gone[b.0 as usize]
            && let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[b].term
        {
            let free = |t: Target| arm(f, &cfg, b, t).filter(|_| !gone[t.block.0 as usize]);
            let (yes, no) = (free(then), free(els));
            let (a, c, all, arms) = match (yes, no) {
                (Some((a, x)), Some((c, y))) if a.block == c.block && then.block != els.block => (a, c, x + y, vec![then.block, els.block]),
                (Some((a, x)), _) if a.block == els.block => (a, els, x, vec![then.block]),
                (_, Some((c, y))) if c.block == then.block => (then, c, y, vec![els.block]),
                _ => break,
            };
            let differs: Vec<usize> = (0..a.args.len()).filter(|k| f.vals[a.args][*k] != f.vals[c.args][*k]).collect();
            let fits = |k: &usize| matches!(f.ty(f.vals[a.args][*k]), Type::F32 | Type::I32 | Type::B1);
            if a.block == b || cfg.order[a.block] <= cfg.order[b] || all > MOST_WORK || differs.len() > MOST_CHOSEN || !differs.iter().all(fits) {
                break;
            }
            for t in arms {
                let own = std::mem::take(&mut f.blocks[t].insts);
                f.blocks[b].insts.extend(own);
                f.blocks[t].term = Term::Unreachable;
                gone[t.0 as usize] = true;
            }
            let mut args = f.vals[a.args].to_vec();
            for k in differs {
                let (p, q) = (f.vals[a.args][k], f.vals[c.args][k]);
                let i = f.make_inst(Inst::Select(cond, p, q), &[f.ty(p)], f.blocks[b].term_span);
                f.blocks[b].insts.push(i);
                args[k] = f.insts[i].first;
            }
            let args = f.vals.extend(args);
            f.blocks[b].term = Term::Jump(Target { block: a.block, args });
        }
    }
}

pub fn go_where_it_leads(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let on = |f: &Function, t: Target| -> Option<Target> {
        let b = &f.blocks[t.block];
        let Term::Jump(next) = b.term else { return None };
        let is_passed = b.insts.is_empty() && b.params.is_empty() && !b.cold && cfg.preds[t.block].len() > 1;
        (is_passed && !next.args.is_empty() && !cfg.dominates(next.block, t.block) && loops.of[t.block] == loops.of[next.block]).then_some(next)
    };
    for &b in &cfg.rpo {
        let Term::Br { cond, then, els, hint } = f.blocks[b].term else { continue };
        let is_here = |t: Target| loops.of[t.block] == loops.of[b];
        let (x, y) = (on(f, then).filter(|_| is_here(then)), on(f, els).filter(|_| is_here(els)));
        if x.is_none() && y.is_none() {
            continue;
        }
        let (then, els) = (x.unwrap_or(then), y.unwrap_or(els));
        f.blocks[b].term = Term::Br { cond, then, els, hint };
        if then.block != els.block {
            continue;
        }
        let pairs: Vec<(Value, Value)> = f.vals[then.args].iter().copied().zip(f.vals[els.args].iter().copied()).collect();
        if !pairs.iter().all(|(x, _)| matches!(f.ty(*x), Type::F32 | Type::I32 | Type::B1)) {
            continue;
        }
        let mut e = Emit::new(f, Span::NONE);
        let args: Vec<Value> = pairs.into_iter().map(|(x, y)| {
            let ty = e.f.ty(x);
            match (e.f.as_iconst(x), e.f.as_iconst(y)) {
                _ if x == y => x,
                (Some(1), Some(0)) if ty == Type::I32 => e.cast(CastOp::Zext, ty, cond),
                _ => e.select(cond, x, y),
            }
        }).collect();
        let to = e.target(then.block, &args);
        e.append_to(b);
        f.blocks[b].term = Term::Jump(to);
    }
}
