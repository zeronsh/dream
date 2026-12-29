use super::canon;
use super::edit::*;
use super::known::Known;
use super::scev::*;
use dream_base::Span;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const LISTS_IN_A_ROW: usize = 4;

struct Ends {
    shape: LoopShape,
    first: Vec<Value>,
    into: Target,
    left: Block,
    given: Vec<Value>,
    back: Target,
    out: Target,
    cc: Cc,
    x: Value,
    next: Value,
    ends: [Value; 2],
    span: Span,
}

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let mut changed = false;
    for _ in 0..LISTS_IN_A_ROW {
        let n = k.nest(f);
        let found: Vec<Ends> = n.loops.loops.ids().filter_map(|l| two(f, &n, l)).collect();
        if found.is_empty() {
            break;
        }
        for x in &found {
            join(f, x);
        }
        changed = true;
        k.blocks();
        canon::run(f, k);
    }
    changed
}

fn asked(f: &Function, n: &Nest, l: LoopId, b: Block) -> Option<(Cc, Value, Value, Target, Target)> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    let Some(Inst::Cmp(cc, a, b)) = f.def_inst(cond) else { return None };
    let (cc, stays, leaves) = match [then, els].map(|t| n.loops.contains(l, t.block)) {
        [true, false] => (cc, then, els),
        [false, true] => (cc.negate(), els, then),
        _ => return None,
    };
    let (cc, x, end) = if n.defined_in(l, a) { (cc, a, b) } else { (cc.swap(), b, a) };
    (matches!(cc, Cc::Ult | Cc::Slt) && f.ty(x) == Type::I64 && n.defined_in(l, x) && !n.defined_in(l, end)).then_some((cc, x, end, stays, leaves))
}

fn two(f: &Function, n: &Nest, l: LoopId) -> Option<Ends> {
    let shape = n.shape[l].as_ref().filter(|s| s.innermost && s.header != s.latch && !n.cold.contains(s.header.0 as usize))?;
    let (cc, x, first_end, into, left) = asked(f, n, l, shape.header)?;
    let (same, next, end, back, out) = asked(f, n, l, shape.latch)?;
    if same != cc || back.block != shape.header || left.block != out.block || into.block == shape.header || !matches!(f.blocks[shape.pre].term, Term::Jump(_)) {
        return None;
    }
    let params = &f.blocks[shape.header].params;
    let k = params.iter().position(|p| *p == x)?;
    let (first, again) = (edge_args(f, shape.pre, shape.header), &f.vals[back.args]);
    if again[k] != next {
        return None;
    }
    let of = |v: Value, args: &[Value]| match params.iter().position(|p| *p == v) {
        Some(k) => Some(args[k]),
        None => (!n.defined_in(l, v)).then_some(v),
    };
    let given = &f.vals[left.args];
    if given.iter().zip(&f.vals[out.args]).any(|(a, b)| of(*a, again) != Some(*b)) {
        return None;
    }
    let is_only_read = |i: &InstId| {
        let op = &f.insts[*i].op;
        !op.may_trap() && (op.is_pure() || matches!(op, Inst::Load(..) | Inst::MaskLoad(..) | Inst::Nop))
    };
    if !f.blocks[shape.header].insts.iter().all(is_only_read) || is_known_outside(f, n, l) {
        return None;
    }
    let given = given.iter().map(|v| of(*v, first)).collect::<Option<Vec<Value>>>()?;
    let span = f.blocks[shape.latch].term_span;
    Some(Ends { first: first.to_vec(), into, left: left.block, given, back, out, cc, x: first[k], next, ends: [first_end, end], span, shape: shape.clone() })
}

fn is_known_outside(f: &Function, n: &Nest, l: LoopId) -> bool {
    let mut found = false;
    for b in n.cfg.rpo.iter().filter(|b| !n.loops.contains(l, **b)) {
        let mut see = |v: Value| found |= n.defined_in(l, v);
        f.blocks[*b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut see));
        f.term_operands(&f.blocks[*b].term, &mut see);
        if found {
            break;
        }
    }
    found
}

fn join(f: &mut Function, x: &Ends) {
    let mut e = Emit::new(f, x.span);
    let least = e.bin(if x.cc == Cc::Ult { BinOp::UMin } else { BinOp::SMin }, x.ends[0], x.ends[1]);
    let begins = e.cmp(x.cc, x.x, x.ends[0]);
    let (then, els) = (e.target(x.shape.header, &x.first), e.target(x.left, &x.given));
    e.append_to(x.shape.pre);
    f.blocks[x.shape.pre].term = Term::Br { cond: begins, then, els, hint: Hint::Likely };
    f.blocks[x.shape.header].term = Term::Jump(x.into);
    let mut e = Emit::new(f, x.span);
    let more = e.cmp(x.cc, x.next, least);
    e.append_to(x.shape.latch);
    f.blocks[x.shape.latch].term = Term::Br { cond: more, then: x.back, els: x.out, hint: Hint::Likely };
}
