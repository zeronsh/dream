use dream_base::{FxHashMap, FxHashSet, List};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::entries::zero;
use dream_ir::{Block, Builder, CastOp, Cc, Def, Function, Hint, Inst, InstId, Target, Term, Type, Value};

const NESTS: u32 = 3;

struct Left {
    own: LoopId,
    ends: Vec<Block>,
    others: Vec<Block>,
}

fn left_by_an_end(f: &Function, cfg: &Cfg, loops: &Loops, seen: &FxHashSet<Block>) -> Option<Left> {
    let top = |l: LoopId| std::iter::successors(Some(l), |l| Some(loops.loops[*l].parent).filter(|l| l.is_some())).last().unwrap();
    let deep: FxHashSet<LoopId> = loops.loops.ids().filter(|l| loops.loops[*l].depth >= NESTS).map(top).collect();
    let is_nested = |l: &LoopId| loops.loops[*l].parent.is_some() && deep.contains(&top(*l)) && !seen.contains(&loops.loops[*l].header);
    let mut all: Vec<LoopId> = loops.loops.ids().filter(is_nested).collect();
    all.sort_by_key(|l| std::cmp::Reverse(loops.loops[*l].depth));
    all.into_iter().find_map(|own| {
        let (mut ends, mut others): (Vec<Block>, Vec<Block>) = (vec![], vec![]);
        for &b in cfg.rpo.iter().filter(|b| loops.contains(own, **b)) {
            f.successors(b, |t| {
                let is_end = matches!(f.blocks[t.block].term, Term::Ret(_)) && cfg.preds[t.block].iter().all(|p| loops.contains(own, *p));
                let to = if is_end { &mut ends } else { &mut others };
                if !loops.contains(own, t.block) && !to.contains(&t.block) {
                    to.push(t.block);
                }
            });
        }
        (!ends.is_empty()).then_some(Left { own, ends, others })
    })
}

fn homes(f: &Function) -> Vec<Block> {
    let mut of = vec![Block::NONE; f.insts.len()];
    for b in f.blocks.ids() {
        f.blocks[b].insts.iter().for_each(|i| of[i.0 as usize] = b);
    }
    f.values
        .ids()
        .map(|v| match f.values[v].def {
            Def::Inst(i, _) => of[i.0 as usize],
            Def::Param(b, _) => b,
        })
        .collect()
}

fn made_again(f: &mut Function, v: Value, by: Block, before: Option<InstId>) -> Value {
    let Def::Inst(i, _) = f.values[v].def else { unreachable!() };
    let (op, ty) = (f.insts[i].op, f.ty(v));
    let own = f.make_inst(op, &[ty], f.spans[i]);
    let at = before.map_or(f.blocks[by].insts.len(), |i| f.blocks[by].insts.iter().position(|j| *j == i).unwrap());
    f.blocks[by].insts.insert(at, own);
    f.insts[own].first
}

fn is_no_word(ty: Type) -> bool {
    ty.is_ptr() || ty == Type::I64
}

fn may_be_made_again(f: &Function, v: Value) -> bool {
    f.def_inst(v).is_some_and(|op| op.is_const() || matches!(op, Inst::Addr { .. } | Inst::Cast(CastOp::Zext, Type::I64, _)))
}

fn places_where_they_are_used(f: &mut Function, outside: &[Block], is_inside: &impl Fn(Block) -> bool) -> bool {
    loop {
        let homes = homes(f);
        let made_inside = |f: &Function, v: Value| homes.get(v.0 as usize).is_some_and(|h| is_inside(*h)) && (is_no_word(f.ty(v)) || f.def_inst(v).is_some_and(|op| op.is_const()));
        let mut found = None;
        'all: for &b in outside {
            for i in &f.blocks[b].insts {
                let mut uses = vec![];
                f.operands(&f.insts[*i].op, |v| uses.push(v));
                if let Some(v) = uses.into_iter().find(|v| made_inside(f, *v)) {
                    found = Some((b, Some(*i), v));
                    break 'all;
                }
            }
            let mut uses = vec![];
            f.term_operands(&f.blocks[b].term, |v| uses.push(v));
            if let Some(v) = uses.into_iter().find(|v| made_inside(f, *v)) {
                found = Some((b, None, v));
                break 'all;
            }
        }
        let Some((b, at, v)) = found else { return true };
        if !may_be_made_again(f, v) {
            return false;
        }
        let own = made_again(f, v, b, at);
        let turned = |x: Value| if x == v { own } else { x };
        match at {
            Some(i) => f.map_operands(i, turned),
            None => f.map_term_operands(b, turned),
        }
    }
}

fn joined(f: &mut Function, l: &Left, cfg: &Cfg, loops: &Loops) {
    let is_inside = |b: Block| b.0 < loops.of.len() as u32 && (loops.contains(l.own, b) || l.ends.contains(&b));
    let inside: Vec<Block> = cfg.rpo.iter().copied().filter(|b| is_inside(*b)).collect();
    let outside: Vec<Block> = cfg.rpo.iter().copied().filter(|b| !is_inside(*b)).collect();
    if !places_where_they_are_used(f, &outside, &is_inside) {
        return;
    }
    let homes = homes(f);
    let mut lent: Vec<Value> = vec![];
    for &b in &outside {
        let mut uses = vec![];
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| uses.push(v)));
        f.term_operands(&f.blocks[b].term, |v| uses.push(v));
        for v in uses {
            if is_inside(homes[v.0 as usize]) && !lent.contains(&v) {
                lent.push(v);
            }
        }
    }
    let mut kinds = vec![Type::I32];
    let mut firsts = vec![];
    for &t in &l.others {
        firsts.push(kinds.len());
        kinds.extend(f.blocks[t].params.iter().map(|p| f.ty(*p)));
    }
    let own = kinds.len();
    kinds.extend(lent.iter().map(|v| f.ty(*v)));
    if kinds.iter().any(|ty| is_no_word(*ty)) {
        return;
    }
    let mut zeros: FxHashMap<Type, Value> = FxHashMap::default();
    let ways: Vec<Value> = {
        let first = std::mem::take(&mut f.blocks[Function::ENTRY].insts);
        let term = std::mem::replace(&mut f.blocks[Function::ENTRY].term, Term::None);
        let mut b = Builder::at(f, Function::ENTRY);
        for ty in &kinds {
            zeros.entry(*ty).or_insert_with(|| zero(&mut b, *ty));
        }
        let ways = (0..=l.others.len()).map(|k| b.iconst(Type::I32, k as i64)).collect();
        f.blocks[Function::ENTRY].insts.extend(first);
        f.blocks[Function::ENTRY].term = term;
        ways
    };
    let after = f.add_block();
    let params: Vec<Value> = kinds.iter().map(|ty| f.add_param(after, *ty)).collect();
    let nothing: Vec<Value> = kinds.iter().map(|ty| zeros[ty]).collect();
    let end_way = l.others.len();
    for &by in &inside {
        let turned = |f: &mut Function, t: Target| {
            let Some(k) = l.others.iter().position(|o| *o == t.block) else { return t };
            let mut args = nothing.clone();
            args[0] = ways[k];
            f.vals[t.args].iter().enumerate().for_each(|(n, v)| args[firsts[k] + n] = *v);
            for (n, v) in lent.iter().enumerate() {
                if cfg.dominates(homes[v.0 as usize], by) {
                    args[own + n] = *v;
                }
            }
            Target { block: after, args: f.vals.extend(args) }
        };
        f.blocks[by].term = match f.blocks[by].term {
            Term::Jump(t) => Term::Jump(turned(f, t)),
            Term::Br { cond, then, els, hint } => {
                let (then, els) = (turned(f, then), turned(f, els));
                Term::Br { cond, then, els, hint }
            }
            Term::Ret(_) => {
                let mut args = nothing.clone();
                args[0] = ways[end_way];
                Term::Jump(Target { block: after, args: f.vals.extend(args) })
            }
            other => other,
        };
    }
    let now: FxHashMap<Value, Value> = lent.iter().copied().zip(params[own..].iter().copied()).collect();
    for &b in &outside {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| now.get(&v).copied().unwrap_or(v));
        }
        f.map_term_operands(b, |v| now.get(&v).copied().unwrap_or(v));
    }
    let end = f.add_block();
    f.blocks[end].term = Term::Ret(List::EMPTY);
    f.blocks[end].cold = l.ends.iter().all(|b| f.blocks[*b].cold);
    let mut b = Builder::at(f, after);
    if l.others.is_empty() {
        b.jump(end, &[]);
        return;
    }
    for (k, &t) in l.others.iter().enumerate() {
        let given = &params[firsts[k]..firsts.get(k + 1).copied().unwrap_or(own)];
        let is_here = b.cmp(Cc::Eq, params[0], ways[k]);
        let next = if k + 1 < l.others.len() { b.block() } else { end };
        let (then, els) = (b.target(t, given), b.target(next, &[]));
        b.term(Term::Br { cond: is_here, then, els, hint: Hint::None });
        if next != end {
            b.switch_to(next);
        }
    }
}

pub fn leave_inner_loops_one_way(f: &mut Function) {
    if !f.sig.rets.is_empty() {
        return;
    }
    let mut seen: FxHashSet<Block> = FxHashSet::default();
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(l) = left_by_an_end(f, &cfg, &loops, &seen) else { return };
        seen.insert(loops.loops[l.own].header);
        joined(f, &l, &cfg, &loops);
    }
}
