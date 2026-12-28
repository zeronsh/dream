use crate::top::holds_at_first;
use dream_base::{FxHashSet, Span};
use dream_ir::cfg::{Cfg, Loop, Loops};
use dream_ir::{BinOp, Block, Cc, Function, Inst, InstId, Target, Term, Type, Value};

struct Count {
    pre: Block,
    head: Block,
    which: usize,
    i: Value,
    asks: InstId,
    is_equal: bool,
    limit: Value,
    base: Value,
    places: Vec<InstId>,
}

fn to_head(f: &Function, b: Block, head: Block) -> Option<Target> {
    let mut found = None;
    let mut ways = 0;
    f.successors(b, |t| {
        if t.block == head {
            found = Some(t);
            ways += 1;
        }
    });
    found.filter(|_| ways == 1)
}

fn count(f: &Function, cfg: &Cfg, l: &Loop, which: usize) -> Option<Count> {
    let head = l.header;
    let i = f.blocks[head].params[which];
    let [a, b] = cfg.preds[head][..] else { return None };
    let (pre, latch) = if l.blocks.contains(&a) { (b, a) } else { (a, b) };
    if f.ty(i) != Type::I32 || l.blocks.contains(&pre) || !l.blocks.contains(&latch) || !matches!(f.blocks[pre].term, Term::Jump(_)) {
        return None;
    }
    let first = f.vals[to_head(f, pre, head)?.args][which];
    let last = f.vals[to_head(f, latch, head)?.args][which];
    if f.as_iconst(first) != Some(0) {
        return None;
    }
    let inside: FxHashSet<Value> = l.blocks.iter().flat_map(|b| f.blocks[*b].params.iter().copied().chain(f.blocks[*b].insts.iter().flat_map(|i| f.insts[*i].results()))).collect();
    let (mut next, mut asks, mut base, mut places, mut is_plain) = (None::<InstId>, None, None::<Value>, vec![], true);
    let is_of = |v: Value| v == i || v == last;
    for b in f.blocks.ids() {
        for &at in &f.blocks[b].insts {
            let mut reads = 0;
            f.operands(&f.insts[at].op, |v| reads += is_of(v) as u32);
            if f.insts[at].first == last && f.insts[at].count == 1 {
                next = matches!(f.insts[at].op, Inst::Bin(BinOp::Add, x, by) if x == i && f.as_iconst(by) == Some(1)).then_some(at);
                continue;
            }
            if reads == 0 {
                continue;
            }
            match f.insts[at].op {
                Inst::Bin(BinOp::Add, x, y) if reads == 1 && (x == i || y == i) => {
                    let other = if x == i { y } else { x };
                    is_plain &= !inside.contains(&other) && f.as_iconst(other).is_none() && base.is_none_or(|b| b == other);
                    base = Some(other);
                    places.push(at);
                }
                Inst::Cmp(cc, x, y) if reads == 1 && asks.is_none() => asks = Some((at, if is_of(x) { cc } else { cc.swap() }, if is_of(x) { (x, y) } else { (y, x) })),
                _ => is_plain = false,
            }
        }
        f.term_operands(&f.blocks[b].term, |v| is_plain &= !is_of(v) || v == last && b == latch);
    }
    let mut given = 0;
    f.successors(latch, |t| given += f.vals[t.args].iter().filter(|v| is_of(**v)).count());
    let (asks, cc, (asked, limit)) = asks?;
    if !is_plain || given != 1 || inside.contains(&limit) || f.as_iconst(limit).is_some() || places.is_empty() {
        return None;
    }
    let is_equal = match cc {
        Cc::Eq | Cc::Uge => true,
        Cc::Ne | Cc::Ult => false,
        _ => return None,
    };
    next?;
    let answer = f.insts[asks].first;
    let leaves = |b: Block| match f.blocks[b].term {
        Term::Br { cond, then, els, .. } if cond == answer => l.blocks.contains(&b) && cfg.dominates(b, latch) && !l.blocks.contains(&if is_equal { then } else { els }.block),
        _ => false,
    };
    let counts_every_turn = f.blocks.ids().any(leaves) && (asked == i || holds_at_first(f, cfg, pre, Cc::Ult, first, limit));
    let is_exact = matches!(cc, Cc::Eq | Cc::Ne) || counts_every_turn;
    is_exact.then_some(Count { pre, head, which, i, asks, is_equal, limit, base: base?, places })
}

fn walk_the_places(f: &mut Function, cfg: &Cfg, c: Count) {
    let is_end = |i: InstId| matches!(f.insts[i].op, Inst::Bin(BinOp::Add, x, y) if (x, y) == (c.base, c.limit) || (y, x) == (c.base, c.limit));
    let known = f.blocks.ids().filter(|b| cfg.dominates(*b, c.pre)).find_map(|b| f.blocks[b].insts.iter().copied().find(|i| is_end(*i)));
    let end = known.unwrap_or_else(|| {
        let i = f.make_inst(Inst::Bin(BinOp::Add, c.base, c.limit), &[Type::I32], Span::NONE);
        f.blocks[c.pre].insts.push(i);
        i
    });
    let end = f.insts[end].first;
    let from = f.vals[to_head(f, c.pre, c.head).unwrap().args].iter().enumerate().map(|(k, v)| if k == c.which { c.base } else { *v }).collect::<Vec<_>>();
    let args = f.vals.extend(from);
    f.blocks[c.pre].term = Term::Jump(Target { block: c.head, args });
    let Inst::Cmp(_, x, y) = f.insts[c.asks].op else { unreachable!() };
    let asked = if y == c.limit { x } else { y };
    f.insts[c.asks].op = Inst::Cmp(if c.is_equal { Cc::Eq } else { Cc::Ne }, asked, end);
    let places: Vec<Value> = c.places.iter().map(|i| f.insts[*i].first).collect();
    for b in f.blocks.ids().collect::<Vec<_>>() {
        f.blocks[b].insts.retain(|i| !c.places.contains(i));
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| if places.contains(&v) { c.i } else { v });
        }
        f.map_term_operands(b, |v| if places.contains(&v) { c.i } else { v });
    }
}

pub fn count_from_the_first_place(f: &mut Function) {
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(found) = loops.loops.iter().find_map(|l| (0..f.blocks[l.header].params.len()).find_map(|k| count(f, &cfg, l, k))) else { return };
        walk_the_places(f, &cfg, found);
    }
}
