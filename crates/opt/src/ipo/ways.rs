use super::summarize::term_weight;
use crate::fold;
use dream_ir::*;

const MOST_WAYS: usize = 40;

#[derive(Clone, PartialEq, Hash, Debug)]
pub struct Ways {
    pub param: u32,
    pub field: Option<i32>,
    pub bits: u32,
    pub sizes: Vec<(u64, u32)>,
}

fn low(k: i64, bits: u32) -> u64 { k as u64 & u64::MAX >> (64 - bits) }

impl Ways {
    pub fn size(&self, known: i64) -> u32 {
        let known = low(known, self.bits);
        self.sizes[self.sizes.partition_point(|s| s.0 <= known) - 1].1
    }
}

fn test(f: &Function, b: Block) -> Option<(Cc, Value, i64)> {
    let Term::Br { cond, .. } = f.blocks[b].term else { return None };
    let Some(Inst::Cmp(cc, x, y)) = f.def_inst(cond) else { return None };
    Some((cc, x, f.as_iconst(y)?)).filter(|_| f.ty(x).is_int())
}

fn asked(f: &Function) -> Option<Value> {
    match f.blocks[Function::ENTRY].term {
        Term::Switch { val, .. } => Some(val),
        _ => test(f, Function::ENTRY).map(|t| t.1),
    }
}

pub fn ways(f: &Function, weights: &[u32]) -> Option<Ways> {
    let x = asked(f)?;
    let param = |v: Value| f.blocks[Function::ENTRY].params.iter().position(|p| *p == v).map(|k| k as u32);
    let (param, field) = match f.def_inst(x) {
        Some(Inst::Load(_, p, at, _)) => (param(p)?, Some(at)),
        _ => (param(x)?, None),
    };
    let ty = f.ty(x);
    let bits = ty.scalar_bits();
    let mut starts = vec![0, 1 << (bits - 1)];
    let mut bound = |k: i64| starts.extend([low(k, bits), low(k.wrapping_add(1), bits)]);
    for b in f.blocks.ids() {
        match f.blocks[b].term {
            Term::Switch { val, cases, .. } if val == x => f.cases[cases].iter().for_each(|c| bound(c.0)),
            _ => {
                if let Some((_, y, k)) = test(f, b)
                    && y == x
                {
                    bound(k);
                }
            }
        }
    }
    starts.sort_unstable();
    starts.dedup();
    if starts.len() > 2 * MOST_WAYS {
        return None;
    }
    let mut sizes: Vec<(u64, u32)> = vec![];
    let mut seen = vec![usize::MAX; f.blocks.len()];
    for (n, &known) in starts.iter().enumerate() {
        let (mut open, mut size) = (vec![Function::ENTRY], 0);
        seen[0] = n;
        while let Some(b) = open.pop() {
            let term = &f.blocks[b].term;
            let only = match (*term, test(f, b)) {
                (Term::Switch { val, cases, default }, _) if val == x => Some(f.cases[cases].iter().find(|c| low(c.0, bits) == known).map_or(default, |c| c.1)),
                (Term::Br { then, els, .. }, Some((cc, y, k))) if y == x => Some(if fold::cmp(cc, ty, known, low(k, bits)) { then } else { els }),
                _ => None,
            };
            size += weights[b.0 as usize];
            let mut go = |t: Target| {
                if seen[t.block.0 as usize] != n {
                    seen[t.block.0 as usize] = n;
                    open.push(t.block);
                }
            };
            match only {
                Some(t) => {
                    size -= if f.blocks[b].cold { 0 } else { term_weight(term) };
                    go(t);
                }
                None => f.successors(b, go),
            }
        }
        if sizes.last().is_none_or(|s| s.1 != size) {
            sizes.push((known, size));
        }
    }
    Some(Ways { param, field, bits, sizes })
}
