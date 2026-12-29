use dream_ir::cfg::Cfg;
use dream_ir::{Block, Function, InstId, Term};
use dream_opt::simplify::is_leaf;

fn above(cfg: &Cfg, mut a: Block, mut b: Block) -> Block {
    while a != b {
        if cfg.place(a) > cfg.place(b) {
            a = cfg.idom[a];
        } else {
            b = cfg.idom[b];
        }
    }
    a
}

pub fn work_out_where_it_is_told(f: &mut Function) {
    if !f.blocks.iter().any(|b| b.cold) {
        return;
    }
    let cfg = Cfg::compute(f);
    let mut used: Vec<Option<Block>> = vec![None; f.values.len()];
    let note = |used: &mut Vec<Option<Block>>, v: dream_ir::Value, b: Block| {
        let at = &mut used[v.0 as usize];
        *at = Some(at.map_or(b, |a| above(&cfg, a, b)));
    };
    for &b in cfg.rpo.iter().rev() {
        f.term_operands(&f.blocks[b].term, |v| note(&mut used, v, b));
        let rare = match f.blocks[b].term {
            Term::Br { then, els, .. } if then.block != els.block => [then.block, els.block].into_iter().find(|s| f.blocks[*s].cold && cfg.preds[*s] == [b]),
            _ => None,
        };
        let mut moved: Vec<InstId> = vec![];
        for &i in f.blocks[b].insts.iter().rev() {
            let node = &f.insts[i];
            let goes = rare.filter(|s| node.count == 1 && node.op.is_pure() && !is_leaf(&node.op) && used[node.first.0 as usize].is_some_and(|u| cfg.dominates(*s, u)));
            f.operands(&node.op, |v| note(&mut used, v, goes.unwrap_or(b)));
            if goes.is_some() {
                moved.push(i);
            }
        }
        if let Some(rare) = rare.filter(|_| !moved.is_empty()) {
            f.blocks[b].insts.retain(|i| !moved.contains(i));
            f.blocks[rare].insts.splice(0..0, moved.into_iter().rev());
        }
    }
}
