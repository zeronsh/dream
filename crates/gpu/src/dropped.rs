use dream_base::FxHashMap;
use dream_ir::{BinOp, Block, Function, Inst, Target, Term, Type, Value};

type Facts = FxHashMap<Value, bool>;

fn learn(f: &Function, v: Value, is: bool, facts: &mut Facts, asked: &mut Vec<(Value, bool)>) {
    let constant = |v: Value| f.as_iconst(v).map(|k| k & 1 != 0);
    match f.def_inst(v) {
        Some(Inst::Select(c, a, b)) if constant(a) == Some(!is) => {
            learn(f, c, false, facts, asked);
            learn(f, b, is, facts, asked);
        }
        Some(Inst::Select(c, a, b)) if constant(b) == Some(!is) => {
            learn(f, c, true, facts, asked);
            learn(f, a, is, facts, asked);
        }
        Some(Inst::Bin(BinOp::And, a, b)) if is => [a, b].into_iter().for_each(|x| learn(f, x, is, facts, asked)),
        Some(Inst::Bin(BinOp::Or, a, b)) if !is => [a, b].into_iter().for_each(|x| learn(f, x, is, facts, asked)),
        Some(Inst::Bin(BinOp::Xor, x, k)) if constant(k) == Some(true) => learn(f, x, !is, facts, asked),
        Some(Inst::Iconst(..)) => {}
        _ => {
            if facts.insert(v, is).is_none() {
                asked.push((v, is));
            }
        }
    }
}

fn under(f: &Function, facts: &Facts, mut v: Value) -> Value {
    while let Some(Inst::Select(c, a, b)) = f.def_inst(v)
        && let Some(is) = facts.get(&c)
    {
        v = if *is { a } else { b };
    }
    v
}

fn made(f: &mut Function, b: Block, op: Inst) -> Value {
    let i = f.make_inst(op, &[Type::B1], f.blocks[b].term_span);
    f.blocks[b].insts.push(i);
    f.insts[i].first
}

fn colors(f: &mut Function, b: Block, all: &mut [Value], keeps: Value, kept: Option<usize>) {
    let (mut facts, mut asked) = (Facts::default(), vec![]);
    learn(f, keeps, true, &mut facts, &mut asked);
    for (k, v) in all.iter_mut().enumerate() {
        if kept != Some(k) {
            *v = under(f, &facts, *v);
        }
    }
    let Some(kept) = kept.filter(|_| matches!(f.def_inst(keeps), Some(Inst::Select(..))) && !asked.is_empty()) else { return };
    let one = made(f, b, Inst::Iconst(Type::B1, 1));
    let mut drops = None;
    for (v, is) in asked {
        let no = if is { made(f, b, Inst::Bin(BinOp::Xor, v, one)) } else { v };
        drops = Some(drops.map_or(no, |x| made(f, b, Inst::Bin(BinOp::Or, x, no))));
    }
    all[kept] = made(f, b, Inst::Bin(BinOp::Xor, drops.unwrap(), one));
}

pub fn colors_only_where_kept(f: &mut Function, kept: usize) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        match f.blocks[b].term {
            Term::Ret(all) => {
                let mut all = f.vals[all].to_vec();
                let keeps = all[kept];
                colors(f, b, &mut all, keeps, Some(kept));
                f.blocks[b].term = Term::Ret(f.vals.extend(all));
            }
            Term::Jump(t) if f.blocks[t.block].insts.is_empty() => {
                let Term::Ret(all) = f.blocks[t.block].term else { continue };
                let keeps = f.vals[all][kept];
                let at = f.blocks[t.block].params.iter().position(|p| *p == keeps);
                let mut args = f.vals[t.args].to_vec();
                let keeps = at.map_or(keeps, |k| args[k]);
                colors(f, b, &mut args, keeps, at);
                f.blocks[b].term = Term::Jump(Target { args: f.vals.extend(args), ..t });
            }
            _ => {}
        }
    }
}
