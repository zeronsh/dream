use dream_base::{FxHashMap, List};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Function, Inst, Target, Term, Value};

const MOST_INSTS: usize = 12;
const MOST_WAYS: usize = 4;

fn repeated(f: &mut Function, end: Block, by: Block, args: &[Value]) {
    let mut now: FxHashMap<Value, Value> = f.blocks[end].params.iter().copied().zip(args.iter().copied()).collect();
    for i in f.blocks[end].insts.clone() {
        let results: Vec<_> = f.insts[i].results().map(|v| f.ty(v)).collect();
        let mut op = f.insts[i].op;
        if let Inst::Call(_, args) = &mut op {
            *args = f.vals.extend(f.vals[*args].to_vec());
        }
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

fn may_be_repeated(f: &Function, end: Block) -> bool {
    let all = &f.blocks[end].insts;
    matches!(f.blocks[end].term, Term::Ret(_)) && end != Function::ENTRY && all.len() <= MOST_INSTS && all.iter().all(|i| may_stand_twice(&f.insts[*i].op))
}

fn gives_the_same(f: &Function, a: Value, b: Value) -> bool {
    a == b || matches!((f.def_inst(a), f.def_inst(b)), (Some(x), Some(y)) if x.is_const() && x == y && f.ty(a) == f.ty(b))
}

pub fn return_from_loops(f: &mut Function) {
    end_where_nothing_follows(f);
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    for &end in &cfg.rpo {
        if !may_be_repeated(f, end) {
            continue;
        }
        if !cfg.preds[end].iter().any(|by| loops.of[*by].is_some()) {
            continue;
        }
        let mut froms = cfg.preds[end].to_vec();
        froms.sort_unstable();
        froms.dedup();
        let mut ways: Vec<(Vec<Value>, Vec<(Block, usize)>)> = vec![];
        for by in froms {
            let mut sides = vec![];
            f.successors(by, |t| sides.push((t.block, f.vals[t.args].to_vec())));
            for (side, (_, args)) in sides.into_iter().enumerate().filter(|(_, t)| t.0 == end) {
                let same = |own: &Vec<Value>| own.iter().zip(&args).all(|(a, b)| gives_the_same(f, *a, *b));
                match ways.iter_mut().find(|w| same(&w.0)) {
                    Some(w) => w.1.push((by, side)),
                    None => ways.push((args, vec![(by, side)])),
                }
            }
        }
        if !(2..=MOST_WAYS).contains(&ways.len()) {
            continue;
        }
        for (args, froms) in ways {
            let params: Vec<_> = f.blocks[end].params.iter().map(|p| f.ty(*p)).collect();
            let own = f.blocks.push(Default::default());
            f.blocks[own].cold = f.blocks[end].cold;
            let given: Vec<Value> = if let [_] = froms[..] { args } else { params.into_iter().map(|ty| f.add_param(own, ty)).collect() };
            let is_one = froms.len() == 1;
            repeated(f, end, own, &given);
            for (by, side) in froms {
                let mut term = f.blocks[by].term;
                let t = match &mut term {
                    Term::Jump(t) => t,
                    Term::Br { then, els, .. } => if side == 0 { then } else { els },
                    _ => unreachable!("only a jump and a condition give a way to an end"),
                };
                t.block = own;
                if is_one {
                    t.args = List::EMPTY;
                }
                f.blocks[by].term = term;
            }
        }
    }
}

pub fn end_for_each_way(f: &mut Function, ends: &[Block]) {
    let cfg = Cfg::compute(f);
    for &end in ends {
        let is_small = matches!(f.blocks[end].term, Term::Ret(_)) && f.blocks[end].insts.len() <= MOST_INSTS && f.blocks[end].params.is_empty() && f.blocks[end].insts.iter().all(|i| may_stand_twice(&f.insts[*i].op) || matches!(f.insts[*i].op, Inst::Call(..)));
        if !is_small || cfg.preds[end].len() < 2 {
            continue;
        }
        for &by in &cfg.preds[end][1..] {
            let own = f.blocks.push(Default::default());
            f.blocks[own].cold = f.blocks[end].cold;
            repeated(f, end, own, &[]);
            f.map_targets(by, |t| if t.block == end { Target { block: own, ..t } } else { t });
        }
    }
}

pub fn end_where_it_is_left(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    for &end in &cfg.rpo {
        let ways = &cfg.preds[end];
        if !may_be_repeated(f, end) || !(2..=MOST_WAYS).contains(&ways.len()) {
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
