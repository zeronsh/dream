use crate::beside::tells;
use crate::top::holds_at_first;
use dream_ir::cfg::{Cfg, Loop, Loops};
use dream_ir::{BinOp, Block, Builder, Callee, CastOp, Cc, FuncId, Function, Hint, Inst, Mem, Module, Target, Term, Type, Value};

struct Plan {
    pre: Block,
    head: Block,
    body: Block,
    out: Target,
    limit: (Cc, Value, Value),
    at: Block,
    bad: Value,
    is_turned: bool,
    fail: Block,
    next: Target,
    index: Value,
    len: Value,
    inside: Vec<Block>,
    after: Vec<Block>,
}

const MATH: [&str; 26] = ["atan2", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "exp", "exp2", "log", "log2", "pow", "min", "max", "held", "root_under_one", "first_share", "second_share", "third_share", "fourth_share"];

fn index_and_length(f: &Function, cond: Value, is_turned: bool) -> Option<(Value, Value)> {
    match f.def_inst(cond)? {
        Inst::Cmp(Cc::Ule, n, i) if !is_turned && f.ty(i) == Type::I32 => Some((i, n)),
        Inst::Cmp(Cc::Ult, i, n) if is_turned && f.ty(i) == Type::I32 => Some((i, n)),
        _ => None,
    }
}

fn plan(m: &Module, f: &Function, cfg: &Cfg, loops: &Loops, l: &Loop) -> Option<Plan> {
    let inside = l.blocks.clone();
    let has = |b: Block| inside.contains(&b);
    if loops.loops.iter().any(|o| o.header != l.header && has(o.header)) {
        return None;
    }
    let made = |v: Value| inside.iter().any(|b| f.blocks[*b].params.contains(&v) || f.blocks[*b].insts.iter().any(|i| f.insts[*i].results().any(|r| r == v)));
    let head = l.header;
    let Term::Br { cond, then: body, els: out, .. } = f.blocks[head].term else { return None };
    let ([question], Some(Inst::Cmp(cc, x, y))) = (&f.blocks[head].insts[..], f.def_inst(cond)) else { return None };
    if f.insts[*question].first != cond || !has(body.block) || has(out.block) || !f.blocks[body.block].params.is_empty() || cfg.preds[body.block].len() != 1 {
        return None;
    }
    let outside: Vec<Block> = cfg.preds[head].iter().copied().filter(|b| !has(*b)).collect();
    let ([pre], Some(which)) = (&outside[..], f.blocks[head].params.iter().position(|p| *p == x)) else { return None };
    let Term::Jump(first) = f.blocks[*pre].term else { return None };
    if made(y) || !holds_at_first(f, cfg, *pre, cc, f.vals[first.args][which], y) {
        return None;
    }
    let mut found = None;
    for &b in inside.iter().filter(|b| **b != head) {
        let mut leaves = 0;
        f.successors(b, |t| leaves += !has(t.block) as u32);
        if leaves == 0 {
            continue;
        }
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
        let is_turned = has(then.block);
        let (fail, next) = if is_turned { (els, then) } else { (then, els) };
        if found.is_some() || leaves != 1 || !tells(f, fail) || cfg.preds[fail.block].len() != 1 {
            return None;
        }
        found = Some((b, cond, is_turned, fail.block, next));
    }
    let (at, bad, is_turned, fail, next) = found?;
    let (index, len) = index_and_length(f, bad, is_turned)?;
    let is_told_alike = matches!(&f.blocks[fail].insts[..], [i] if f.insts[*i].count == 0 && matches!(f.insts[*i].op, Inst::Call(_, args) if f.vals[args].iter().all(|v| f.as_iconst(*v).is_some() && !made(*v))));
    if made(len) || !made(index) || !is_told_alike || !l.latches.iter().all(|b| cfg.dominates(at, *b)) || cfg.preds[next.block].len() != 1 || !next.args.is_empty() {
        return None;
    }
    let after: Vec<Block> = inside.iter().copied().filter(|b| *b != at && cfg.dominates(at, *b)).collect();
    let is_math = |g: FuncId| m.decls[g].name.strip_prefix("gpu.").is_some_and(|n| MATH.contains(&n));
    for b in &inside {
        for i in &f.blocks[*b].insts {
            let is_taken = match f.insts[*i].op {
                Inst::Load(ty, p, disp, mem) => !mem.has(Mem::VOLATILE) && (!after.contains(b) || mem.has(Mem::DEREF) || is_within_its_element(f, p, disp, ty, index, &made)),
                Inst::Call(Callee::Func(g), _) => is_math(g),
                op => op.is_pure() && !op.may_ub(),
            };
            if !is_taken {
                return None;
            }
        }
    }
    Some(Plan { pre: *pre, head, body: body.block, out, limit: (cc, x, y), at, bad, is_turned, fail, next, index, len, inside, after })
}

fn is_within_its_element(f: &Function, p: Value, disp: i32, ty: Type, index: Value, made: &dyn Fn(Value) -> bool) -> bool {
    let Some(Inst::Addr { base, index: i, scale, disp: more }) = f.def_inst(p) else { return false };
    let is_it = i == index || matches!(f.def_inst(i), Some(Inst::Cast(CastOp::Zext, _, x)) if x == index);
    is_it && !made(base) && disp >= 0 && more >= 0 && disp as i64 + more as i64 + ty.bytes() as i64 <= scale as i64
}

fn carry(f: &mut Function, p: Plan) {
    let to = |block| Target { block, args: Default::default() };
    let tell = p.fail;
    let tell_at_once = f.add_block();
    f.blocks[tell_at_once].cold = true;
    f.blocks[tell_at_once].term = f.blocks[tell].term;
    for i in f.blocks[tell].insts.clone() {
        let node = f.insts[i];
        let own = f.make_inst(node.op, &[], f.spans[i]);
        f.blocks[tell_at_once].insts.push(own);
    }
    let enters = f.add_block();
    let Term::Jump(first) = std::mem::replace(&mut f.blocks[p.pre].term, Term::None) else { unreachable!() };
    let mut b = Builder::at(f, p.pre);
    let none = b.iconst(Type::I32, 0);
    let is_empty = b.cmp(Cc::Eq, p.len, none);
    f.blocks[p.pre].term = Term::Br { cond: is_empty, then: to(tell_at_once), els: to(enters), hint: Hint::None };
    let mut b = Builder::at(f, enters);
    let down = b.iconst(Type::I32, -1);
    let last = b.bin(BinOp::Add, p.len, down);
    let good = b.iconst(Type::B1, 0);
    let given: Vec<Value> = f.vals[first.args].iter().copied().chain([good]).collect();
    let args = f.vals.extend(given);
    f.blocks[enters].term = Term::Jump(Target { block: p.head, args });
    let was_bad = f.add_param(p.head, Type::B1);
    f.blocks[p.at].term = Term::None;
    let mut b = Builder::at(f, p.at);
    let bad = if p.is_turned { b.cmp(Cc::Ule, p.len, p.index) } else { p.bad };
    let within = b.bin(BinOp::UMin, p.index, last);
    f.blocks[p.at].term = Term::Jump(p.next);
    for &b in &p.after {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| if v == p.index { within } else { v });
        }
        f.map_term_operands(b, |v| if v == p.index { within } else { v });
    }
    for &b in &p.inside {
        let mut term = f.blocks[b].term;
        let mut turn = |t: &mut Target| {
            if t.block == p.head {
                let given: Vec<Value> = f.vals[t.args].iter().copied().chain([bad]).collect();
                t.args = f.vals.extend(given);
            }
        };
        match &mut term {
            Term::Jump(t) => turn(t),
            Term::Br { then, els, .. } => [then, els].into_iter().for_each(turn),
            _ => {}
        }
        f.blocks[b].term = term;
    }
    let left = f.add_block();
    f.blocks[left].term = Term::Br { cond: was_bad, then: to(tell), els: p.out, hint: Hint::None };
    f.blocks[p.head].insts.clear();
    f.blocks[p.head].term = Term::None;
    let (cc, x, y) = p.limit;
    let mut b = Builder::at(f, p.head);
    let ends = b.cmp(cc.negate(), x, y);
    let ends = b.bin(BinOp::Or, ends, was_bad);
    f.blocks[p.head].term = Term::Br { cond: ends, then: to(left), els: to(p.body), hint: Hint::None };
}

pub fn tell_behind_loops(m: &Module, f: &mut Function) {
    let mut done: Vec<Block> = vec![];
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(l) = loops.loops.iter().find(|l| !done.contains(&l.header)) else { break };
        done.push(l.header);
        if let Some(p) = plan(m, f, &cfg, &loops, l) {
            carry(f, p);
        }
    }
}
