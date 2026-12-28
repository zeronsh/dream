use crate::beside::tells;
use crate::doubts::is_quiet;
use crate::Ready;
use dream_ir::cfg::{Cfg, Loop, LoopId, Loops};
use dream_ir::{BinOp, Block, Builder, Function, Hint, Target, Term, Type, Value};

struct Plan {
    at: Block,
    bad: Value,
    is_turned: bool,
    fail: Target,
    next: Block,
    is_then: bool,
    last: Block,
    leaves_by_then: bool,
}

struct Way<'a> {
    names: &'a [String],
    own: &'a [(u32, Ready)],
    f: &'a Function,
    loops: &'a Loops,
    l: LoopId,
    last: Block,
}

impl Way<'_> {
    fn is_quiet(&self, from: Block) -> bool {
        let (mut open, mut done) = (vec![from], vec![]);
        while let Some(b) = open.pop() {
            if done.contains(&b) {
                continue;
            }
            done.push(b);
            if self.loops.of[b] != self.l || b == self.loops.loops[self.l].header || !self.f.blocks[b].insts.iter().all(|i| is_quiet(self.names, self.own, &self.f.insts[*i].op)) {
                return false;
            }
            if b != self.last {
                self.f.successors(b, |t| open.push(t.block));
            }
        }
        done.contains(&self.last)
    }
}

fn plan(names: &[String], own: &[(u32, Ready)], f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Plan> {
    let Loop { header, blocks, .. } = &loops.loops[l];
    let has = |b: Block| blocks.contains(&b);
    if !loops.loops.iter().any(|o| o.header != *header && has(o.header)) {
        return None;
    }
    let goes_on = |b: Block| b == *header || has(b) && f.blocks[b].insts.is_empty() && cfg.preds[b].len() == 1 && matches!(f.blocks[b].term, Term::Jump(t) if t.block == *header);
    let (mut found, mut last) = (None, None);
    for &b in blocks {
        let mut leaves = 0;
        f.successors(b, |t| leaves += !has(t.block) as u32);
        if leaves == 0 {
            continue;
        }
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
        if leaves != 1 || loops.of[b] != l {
            return None;
        }
        let is_turned = has(then.block);
        let (out, next) = if is_turned { (els, then) } else { (then, els) };
        if tells(f, out) && cfg.preds[out.block].len() == 1 && next.args.is_empty() && cfg.preds[next.block].len() == 1 {
            if found.replace((b, cond, is_turned, out, next.block)).is_some() {
                return None;
            }
        } else if !goes_on(next.block) || last.replace((b, !is_turned)).is_some() {
            return None;
        }
    }
    let ((at, bad, is_turned, fail, next), (last, leaves_by_then)) = (found?, last?);
    if !cfg.dominates(at, last) || cfg.preds[*header].iter().any(|b| has(*b) && *b != last && cfg.preds[*b][..] != [last]) {
        return None;
    }
    let way = Way { names, own, f, loops, l, last };
    if !f.blocks[next].insts.iter().all(|i| is_quiet(names, own, &f.insts[*i].op)) {
        return None;
    }
    let Term::Br { then, els, .. } = f.blocks[next].term else { return None };
    let is_then = match (way.is_quiet(then.block), way.is_quiet(els.block)) {
        (true, false) => true,
        (false, true) => false,
        _ => return None,
    };
    (next != last).then_some(Plan { at, bad, is_turned, fail, next, is_then, last, leaves_by_then })
}

fn turned(b: &mut Builder, v: Value) -> Value {
    let one = b.iconst(Type::B1, 1);
    b.bin(BinOp::Xor, v, one)
}

fn carry(f: &mut Function, p: Plan) {
    let to = |block| Target { block, args: Default::default() };
    f.blocks[p.at].term = Term::None;
    let mut b = Builder::at(f, p.at);
    let (bad, good) = if p.is_turned { (turned(&mut b, p.bad), p.bad) } else { (p.bad, turned(&mut b, p.bad)) };
    f.blocks[p.at].term = Term::Jump(to(p.next));
    let Term::Br { cond, then, els, hint } = std::mem::replace(&mut f.blocks[p.next].term, Term::None) else { unreachable!() };
    let mut b = Builder::at(f, p.next);
    let cond = if p.is_then { b.bin(BinOp::Or, cond, bad) } else { b.bin(BinOp::And, cond, good) };
    f.blocks[p.next].term = Term::Br { cond, then, els, hint };
    let Term::Br { cond, then, els, hint } = std::mem::replace(&mut f.blocks[p.last].term, Term::None) else { unreachable!() };
    let mut b = Builder::at(f, p.last);
    let cond = if p.leaves_by_then { b.bin(BinOp::Or, cond, bad) } else { b.bin(BinOp::And, cond, good) };
    let left = f.add_block();
    let (out, then, els) = if p.leaves_by_then { (then, to(left), els) } else { (els, then, to(left)) };
    f.blocks[p.last].term = Term::Br { cond, then, els, hint };
    f.blocks[left].term = Term::Br { cond: bad, then: p.fail, els: out, hint: Hint::None };
}

pub fn tell_behind_a_quiet_turn(names: &[String], own: &[(u32, Ready)], f: &mut Function) {
    let mut done: Vec<Block> = vec![];
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(l) = loops.loops.ids().find(|l| !done.contains(&loops.loops[*l].header)) else { return };
        done.push(loops.loops[l].header);
        if let Some(p) = plan(names, own, f, &cfg, &loops, l) {
            carry(f, p);
        }
    }
}
