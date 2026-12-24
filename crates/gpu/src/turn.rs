use dream_base::FxHashMap;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Builder, Function, Hint, Inst, InstId, Target, Term, Value};

const MOST_REPEATED: usize = 8;

struct Turn {
    head: Block,
    from: Vec<Block>,
    cond: Value,
    stays: bool,
    into: Target,
    out: Target,
    again: Vec<InstId>,
}

fn plan(f: &Function, cfg: &Cfg, head: Block, inside: &[Block]) -> Option<Turn> {
    let Term::Br { cond, then, els, .. } = f.blocks[head].term else { return None };
    let (is_in, is_out) = (|t: Target| t.block != head && inside.contains(&t.block), |t: Target| !inside.contains(&t.block));
    let (into, out, stays) = if is_in(then) && is_out(els) {
        (then, els, true)
    } else if is_in(els) && is_out(then) {
        (els, then, false)
    } else {
        return None;
    };
    if f.blocks[head].insts.iter().any(|i| f.insts[*i].op.has_effect()) {
        return None;
    }
    let from = cfg.preds[head].to_vec();
    if from.len() != 2 || from[0] == from[1] || from.contains(&head) {
        return None;
    }
    if from.iter().any(|b| !matches!(f.blocks[*b].term, Term::Jump(_) | Term::Br { .. })) {
        return None;
    }
    let mut own = f.blocks[head].params.clone();
    own.extend(f.blocks[head].insts.iter().flat_map(|i| f.insts[*i].results()));
    let mut is_read_later = false;
    for &b in cfg.rpo.iter().filter(|b| !inside.contains(b)) {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| is_read_later |= own.contains(&v));
        }
        f.term_operands(&f.blocks[b].term, |v| is_read_later |= own.contains(&v));
    }
    if is_read_later {
        return None;
    }
    let mut needed = vec![cond];
    needed.extend(&f.vals[out.args]);
    let mut again = vec![];
    for i in f.blocks[head].insts.iter().rev() {
        let node = &f.insts[*i];
        if node.results().any(|v| needed.contains(&v)) {
            if !node.op.is_pure() || node.op.may_ub() || matches!(node.op, Inst::Call(..)) {
                return None;
            }
            again.push(*i);
            f.operands(&node.op, |v| needed.push(v));
        }
    }
    again.reverse();
    (again.iter().filter(|i| !f.insts[**i].op.is_const()).count() <= MOST_REPEATED).then_some(Turn { head, from, cond, stays, into, out, again })
}

fn asks_first(f: &mut Function, t: &Turn, b: Block) {
    let mut term = f.blocks[b].term;
    let mut asking: Vec<(Block, Target)> = vec![];
    let mut ask = |f: &mut Function, to: Target| {
        if to.block != t.head {
            return to;
        }
        let own = f.add_block();
        asking.push((own, to));
        Target { block: own, args: Default::default() }
    };
    match &mut term {
        Term::Jump(to) => *to = ask(f, *to),
        Term::Br { then, els, .. } => (*then, *els) = (ask(f, *then), ask(f, *els)),
        _ => unreachable!(),
    }
    f.blocks[b].term = term;
    for (own, to) in asking {
        let mut now: FxHashMap<Value, Value> = f.blocks[t.head].params.iter().copied().zip(f.vals[to.args].iter().copied()).collect();
        for i in &t.again {
            let node = f.insts[*i];
            let tys: Vec<_> = node.results().map(|v| f.ty(v)).collect();
            let new = f.make_inst(node.op, &tys, f.spans[*i]);
            f.map_operands(new, |v| now.get(&v).copied().unwrap_or(v));
            f.blocks[own].insts.push(new);
            now.extend(node.results().zip(f.insts[new].results()));
        }
        let at = |v: Value| now.get(&v).copied().unwrap_or(v);
        let gone: Vec<Value> = f.vals[t.out.args].iter().map(|v| at(*v)).collect();
        let cond = at(t.cond);
        let gone = Builder::at(f, own).target(t.out.block, &gone);
        let (then, els) = if t.stays { (to, gone) } else { (gone, to) };
        f.blocks[own].term = Term::Br { cond, then, els, hint: Hint::None };
    }
}

pub fn ask_at_the_end(f: &mut Function) {
    let mut done: Vec<Block> = vec![];
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(l) = loops.loops.iter().find(|l| !done.contains(&l.header)) else { return };
        done.push(l.header);
        if let Some(t) = plan(f, &cfg, l.header, &l.blocks) {
            t.from.iter().for_each(|b| asks_first(f, &t, *b));
            f.blocks[t.head].term = Term::Jump(t.into);
        }
    }
}
