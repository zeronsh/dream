use super::summarize::{term_weight, weight};
use dream_ir::claims::{Asked, Claims};
use dream_ir::*;

const MAX_HEAD: u32 = 16;
const MAX_TESTS: usize = 3;

struct Head {
    last: Block,
    slow_is_then: bool,
    size: u32,
}

fn targets(f: &Function, b: Block) -> Option<[Option<Block>; 2]> {
    match f.blocks[b].term {
        Term::Jump(t) => Some([Some(t.block), None]),
        Term::Br { then, els, .. } => Some([Some(then.block), Some(els.block)]),
        Term::Ret(_) | Term::Fail(_) => Some([None, None]),
        _ => None,
    }
}

fn block_size(f: &Function, claims: &Claims, b: Block) -> u32 {
    claims.work(f, b).map(|i| weight(&f.insts[i].op)).sum::<u32>() + term_weight(&f.blocks[b].term)
}

fn way_out(f: &Function, claims: &Claims, from: Block) -> Option<u32> {
    let (mut seen, mut size) = (vec![from], 0);
    let mut at = 0;
    while let Some(&b) = seen.get(at) {
        at += 1;
        size += block_size(f, claims, b);
        if size > MAX_HEAD {
            return None;
        }
        for t in targets(f, b)?.into_iter().flatten() {
            if t <= b {
                return None;
            }
            if !seen.contains(&t) {
                seen.push(t);
            }
        }
    }
    Some(size)
}

fn may_be_repeated(f: &Function, b: Block) -> bool {
    f.blocks[b].insts.iter().all(|i| match f.insts[*i].op {
        Inst::Load(.., m) => !m.has(Mem::VOLATILE),
        Inst::Check(..) | Inst::Assume(_) => true,
        op => op.is_pure(),
    })
}

fn find(f: &Function, claims: &Asked) -> Option<Head> {
    let mut found: Option<Head> = None;
    let (mut b, mut size) = (Function::ENTRY, 0);
    for _ in 0..MAX_TESTS {
        let Term::Br { then, els, .. } = f.blocks[b].term else { break };
        if !may_be_repeated(f, b) || then.block <= b || els.block <= b {
            break;
        }
        let claims = claims.about(f);
        let (slow_is_then, out) = match (way_out(f, claims, then.block), way_out(f, claims, els.block)) {
            (Some(n), None) => (false, n),
            (None, Some(n)) => (true, n),
            _ => break,
        };
        size += block_size(f, claims, b) + out;
        if size > MAX_HEAD {
            break;
        }
        found = Some(Head { last: b, slow_is_then, size });
        b = if slow_is_then { then.block } else { els.block };
    }
    found
}

pub fn size(f: &Function, claims: &Asked) -> Option<u32> {
    find(f, claims).map(|h| h.size)
}

pub fn cut(f: &Function, id: FuncId) -> Function {
    let mut f = f.clone();
    let head = find(&f, &Asked::default()).expect("only a function with a head is cut");
    let params = f.blocks[Function::ENTRY].params.clone();
    let args = f.vals.extend(params);
    let slow = f.add_block();
    f.blocks[slow].term = Term::TailCall(Callee::Func(id), args);
    let Term::Br { then, els, .. } = &mut f.blocks[head.last].term else { unreachable!() };
    let way = if head.slow_is_then { then } else { els };
    let was = way.block;
    *way = Target { block: slow, args: dream_base::List::EMPTY };
    (f.blocks[slow].cold, f.blocks[slow].term_span) = (f.blocks[was].cold, f.blocks[was].term_span);
    f.compact();
    f
}
