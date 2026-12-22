use crate::pm::{Body, Change, Pass};
use crate::simplify::is_leaf;
use dream_base::FxHashMap;
use dream_ir::*;

pub const SINK: Pass = Pass { name: "sink", run };

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Nowhere,
    In(Block),
    Many,
}
impl Place {
    fn and(self, b: Block) -> Place {
        match self {
            Place::Nowhere => Place::In(b),
            Place::In(c) if c == b => self,
            _ => Place::Many,
        }
    }
}

fn run(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let loops = body.loops();
    let f = &mut body.f;
    let mut away = vec![Place::Nowhere; f.values.len()];
    let mut home = vec![Block::NONE; f.values.len()];
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            f.insts[i].results().for_each(|v| home[v.0 as usize] = b);
        }
    }
    for &b in &cfg.rpo {
        let mut note = |v: Value| {
            let k = v.0 as usize;
            if home[k] != b {
                away[k] = away[k].and(b);
            }
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut note));
        f.term_operands(&f.blocks[b].term, &mut note);
    }
    let mut changed = false;
    let mut near: FxHashMap<Value, Place> = FxHashMap::default();
    for &b in cfg.rpo.iter().rev() {
        let Term::Br { then, els, .. } = f.blocks[b].term else { continue };
        let open = |s: Block| cfg.preds[s] == [b] && loops.depth(s) <= loops.depth(b);
        let sides = [then.block, els.block].map(|s| (then.block != els.block && open(s)).then_some(s));
        if sides == [None, None] {
            continue;
        }
        near.clear();
        f.term_operands(&f.blocks[b].term, |v| {
            near.insert(v, Place::In(b));
        });
        let mut settled = false;
        let mut moved: Vec<(InstId, Block)> = vec![];
        for &i in f.blocks[b].insts.iter().rev() {
            let node = f.insts[i];
            let movable = node.count == 1
                && match node.op {
                    Inst::Load(_, _, _, m) => !m.has(Mem::VOLATILE) && !settled,
                    op => op.is_pure() && !is_leaf(&op),
                };
            settled |= node.op.has_effect();
            let uses = if movable { merge(away[node.first.0 as usize], near.get(&node.first).copied().unwrap_or(Place::Nowhere)) } else { Place::Many };
            let to = match uses {
                Place::In(s) if sides.contains(&Some(s)) => s,
                _ => b,
            };
            if to != b {
                moved.push((i, to));
            }
            f.operands(&node.op, |v| {
                let place = near.entry(v).or_insert(Place::Nowhere);
                *place = place.and(to);
            });
        }
        if moved.is_empty() {
            continue;
        }
        f.blocks[b].insts.retain(|i| !moved.iter().any(|m| m.0 == *i));
        for (i, to) in moved {
            f.blocks[to].insts.insert(0, i);
            f.insts[i].results().for_each(|v| home[v.0 as usize] = to);
        }
        changed = true;
    }
    if changed { Change::Insts } else { Change::None }
}

fn merge(a: Place, b: Place) -> Place {
    match (a, b) {
        (Place::Nowhere, x) | (x, Place::Nowhere) => x,
        (Place::In(x), y) => y.and(x),
        _ => Place::Many,
    }
}
