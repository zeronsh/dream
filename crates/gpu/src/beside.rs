use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::{BinOp, Block, Builder, Function, Hint, Inst, Target, Term, Type, Value};

const MOST_ASKED_EARLY: usize = 12;

#[derive(Clone, Copy)]
struct Way {
    cond: Value,
    is_turned: bool,
    out: Target,
    on: Target,
    is_check: bool,
}

fn tells(f: &Function, t: Target) -> bool {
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

pub fn ask_beside_a_way_out(f: &mut Function) {
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some((at, first, second)) = pair(f, &cfg, &loops) else { return };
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
        let (then, els) = if first.is_turned { (second.out, first.out) } else { (first.out, second.out) };
        f.blocks[which].term = Term::Br { cond: first.cond, then, els, hint: Hint::None };
    }
}
