use dream_base::FxHashMap;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Function, Inst, Term, Value};

const MOST_INSTS: usize = 12;
const MOST_WAYS: usize = 4;

fn repeated(f: &mut Function, end: Block, by: Block, args: &[Value]) {
    let mut now: FxHashMap<Value, Value> = f.blocks[end].params.iter().copied().zip(args.iter().copied()).collect();
    for i in f.blocks[end].insts.clone() {
        let results: Vec<_> = f.insts[i].results().map(|v| f.ty(v)).collect();
        let op = f.insts[i].op;
        let made = f.make_inst(op, &results, f.spans[i]);
        f.map_operands(made, |v| now.get(&v).copied().unwrap_or(v));
        now.extend(f.insts[i].results().zip(f.insts[made].results()));
        f.blocks[by].insts.push(made);
    }
    let Term::Ret(all) = f.blocks[end].term else { unreachable!() };
    let all: Vec<Value> = f.vals[all].iter().map(|v| now.get(v).copied().unwrap_or(*v)).collect();
    f.blocks[by].term = Term::Ret(f.vals.extend(all));
    f.blocks[by].term_span = f.blocks[end].term_span;
}

fn may_stand_twice(op: &Inst) -> bool {
    op.is_pure() || matches!(op, Inst::Load(..) | Inst::Store(..))
}

fn nothing_follows(f: &Function, end: Block) -> bool {
    let Term::Ret(all) = f.blocks[end].term else { return false };
    let is_const = |v: &Value| f.def_inst(*v).is_some_and(|op| op.is_const());
    end != Function::ENTRY && f.blocks[end].params.is_empty() && f.blocks[end].insts.iter().all(|i| f.insts[*i].op.is_const()) && f.vals[all].iter().all(is_const)
}

pub fn end_where_nothing_follows(f: &mut Function) {
    let all: Vec<Block> = f.blocks.ids().filter(|b| nothing_follows(f, *b)).collect();
    if all.is_empty() {
        return;
    }
    for by in f.blocks.ids().collect::<Vec<_>>() {
        let mut term = f.blocks[by].term;
        match &mut term {
            Term::Jump(t) if all.contains(&t.block) => {
                repeated(f, t.block, by, &[]);
                continue;
            }
            Term::Br { then, els, .. } if then.block != els.block => {
                for t in [then, els].into_iter().filter(|t| all.contains(&t.block)) {
                    let own = f.blocks.push(Default::default());
                    f.blocks[own].cold = f.blocks[t.block].cold;
                    repeated(f, t.block, own, &[]);
                    t.block = own;
                }
            }
            _ => continue,
        }
        f.blocks[by].term = term;
    }
}

pub fn end_where_it_is_left(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    for &end in &cfg.rpo {
        let ways = &cfg.preds[end];
        if !matches!(f.blocks[end].term, Term::Ret(_)) || end == Function::ENTRY || !(2..=MOST_WAYS).contains(&ways.len()) || f.blocks[end].insts.len() > MOST_INSTS || !f.blocks[end].insts.iter().all(|i| may_stand_twice(&f.insts[*i].op)) {
            continue;
        }
        if loops.of[cfg.idom[end]].is_none() && !differs_in_what_is_known(f, end, ways) {
            continue;
        }
        for &by in ways {
            if let Term::Jump(t) = f.blocks[by].term {
                let args = f.vals[t.args].to_vec();
                repeated(f, end, by, &args);
            }
        }
    }
}

fn differs_in_what_is_known(f: &Function, end: Block, ways: &[Block]) -> bool {
    let Term::Ret(all) = f.blocks[end].term else { return false };
    let Some(keeps) = f.vals[all].first() else { return false };
    let Some(k) = f.blocks[end].params.iter().position(|p| p == keeps) else { return false };
    ways.iter().any(|by| matches!(f.blocks[*by].term, Term::Jump(t) if f.as_iconst(f.vals[t.args][k]).is_some()))
}
