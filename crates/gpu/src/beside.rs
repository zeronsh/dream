use dream_base::Span;
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::{BinOp, Block, Builder, Function, Hint, Inst, Target, Term, Type, Value};

const MOST_ASKED_EARLY: usize = 12;
const MOST_ASKED_AGAIN: u32 = 4;

#[derive(Clone, Copy)]
struct Way {
    cond: Value,
    is_turned: bool,
    out: Target,
    on: Target,
    is_check: bool,
}

pub fn tells(f: &Function, t: Target) -> bool {
    let b = &f.blocks[t.block];
    let calls = b.insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Call(..))).count();
    let is_rest_free = b.insts.iter().map(|i| f.insts[*i].op).all(|op| matches!(op, Inst::Call(..)) || op.is_pure() && !op.may_ub());
    b.cold && t.args.is_empty() && b.params.is_empty() && matches!(b.term, Term::Ret(_)) && calls == 1 && is_rest_free
}

fn way(f: &Function, loops: &Loops, l: LoopId, b: Block) -> Option<Way> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    let stays = |t: Target| loops.loops[l].blocks.contains(&t.block);
    let (is_turned, out, on) = match (stays(then), stays(els)) {
        (false, true) => (false, then, els),
        (true, false) => (true, els, then),
        _ => return None,
    };
    Some(Way { cond, is_turned, out, on, is_check: tells(f, out) })
}

fn is_asked_early(f: &Function, b: Block) -> bool {
    let insts = &f.blocks[b].insts;
    let is_free = |op: Inst| op.is_pure() && !op.may_ub();
    f.blocks[b].params.is_empty() && insts.iter().all(|i| is_free(f.insts[*i].op)) && insts.iter().filter(|i| !f.insts[**i].op.is_const()).count() <= MOST_ASKED_EARLY
}

fn pair(f: &Function, cfg: &Cfg, loops: &Loops) -> Option<(Block, Way, Way)> {
    cfg.rpo.iter().find_map(|&b| {
        let l = Some(loops.of[b]).filter(|l| l.is_some())?;
        let first = way(f, loops, l, b)?;
        let next = first.on.block;
        if next == b || !first.on.args.is_empty() || cfg.preds[next].len() != 1 || loops.of[next] != l || !is_asked_early(f, next) {
            return None;
        }
        let second = way(f, loops, l, next)?;
        (first.is_check != second.is_check).then_some((b, first, second))
    })
}

fn leaves(b: &mut Builder, w: &Way) -> Value {
    if !w.is_turned {
        return w.cond;
    }
    if let Some(Inst::Cmp(cc, x, y)) = b.f.def_inst(w.cond)
        && b.f.ty(x).is_int()
    {
        return b.cmp(cc.negate(), x, y);
    }
    let one = b.iconst(Type::B1, 1);
    b.bin(BinOp::Xor, w.cond, one)
}

fn times_used(f: &Function, cfg: &Cfg) -> Vec<u32> {
    let mut all = vec![0; f.values.len()];
    let mut seen = vec![false; f.values.len()];
    let mut work = vec![];
    let mut note = |v: Value, work: &mut Vec<Value>| {
        all[v.0 as usize] += 1;
        if !std::mem::replace(&mut seen[v.0 as usize], true) {
            work.push(v);
        }
    };
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            let op = f.insts[*i].op;
            if !op.is_pure() {
                f.operands(&op, |v| note(v, &mut work));
            }
        }
        f.term_operands(&f.blocks[b].term, |v| note(v, &mut work));
    }
    while let Some(v) = work.pop() {
        if let Some(op) = f.def_inst(v).filter(|op| op.is_pure()) {
            f.operands(&op, |x| note(x, &mut work));
        }
    }
    all
}

fn asked_again(f: &mut Function, to: Block, v: Value, used: &[u32], depth: u32) -> Value {
    let Some(op) = f.def_inst(v) else { return v };
    let is_whole = matches!(op, Inst::Bin(o, ..) if !o.is_div()) && f.ty(v) == Type::I32;
    if depth > 0 && !(op.is_const() || is_whole && depth < MOST_ASKED_AGAIN && used[v.0 as usize] == 1) || !op.is_pure() || op.may_ub() {
        return v;
    }
    let mut parts = vec![];
    f.operands(&op, |x| parts.push(x));
    let parts: Vec<(Value, Value)> = parts.into_iter().map(|x| (x, asked_again(f, to, x, used, depth + 1))).collect();
    let made = f.make_inst(op, &[f.ty(v)], Span::NONE);
    f.map_operands(made, |x| parts.iter().find(|p| p.0 == x).map_or(x, |p| p.1));
    f.blocks[to].insts.push(made);
    f.insts[made].first
}

pub fn ask_beside_a_way_out(f: &mut Function, asks_again: bool) {
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some((at, first, second)) = pair(f, &cfg, &loops) else { return };
        let used = times_used(f, &cfg);
        let next = first.on.block;
        let insts = std::mem::take(&mut f.blocks[next].insts);
        f.blocks[next].term = Term::Unreachable;
        f.blocks[at].insts.extend(insts);
        f.blocks[at].term = Term::None;
        let which = f.add_block();
        let mut b = Builder::at(f, at);
        let sides = [leaves(&mut b, &first), leaves(&mut b, &second)];
        let cond = b.bin(BinOp::Or, sides[0], sides[1]);
        f.blocks[at].term = Term::Br { cond, then: Target { block: which, args: Default::default() }, els: second.on, hint: Hint::None };
        let term = if asks_again {
            let again = asked_again(f, which, first.cond, &used, 0);
            let mut b = Builder::at(f, which);
            let stays = leaves(&mut b, &Way { cond: again, is_turned: !first.is_turned, ..first });
            Term::Br { cond: stays, then: second.out, els: first.out, hint: Hint::None }
        } else {
            let (then, els) = if first.is_turned { (second.out, first.out) } else { (first.out, second.out) };
            Term::Br { cond: first.cond, then, els, hint: Hint::None }
        };
        f.blocks[which].term = term;
    }
}
