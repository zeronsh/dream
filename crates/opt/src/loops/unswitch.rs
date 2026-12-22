use super::edit::*;
use super::known::Known;
use super::scev::*;
use crate::clone::Cloner;
use dream_ir::cfg::LoopId;
use dream_ir::*;

pub const MAX_SIZE: usize = 80;
pub const MAX_BLOCKS: usize = 16;
const ROUNDS: usize = 2;

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let mut changed = false;
    for _ in 0..ROUNDS {
        let n = k.nest(f);
        let work: Vec<(LoopId, Block)> = n.loops.loops.ids().filter_map(|l| Some((l, candidate(f, &n, l)?))).collect();
        if work.is_empty() {
            break;
        }
        for (l, at) in work {
            split(f, &n, l, at);
        }
        k.blocks();
        super::canon::run(f, k);
        changed = true;
    }
    changed
}

fn candidate(f: &Function, n: &Nest, l: LoopId) -> Option<Block> {
    let shape = n.shape[l].as_ref().filter(|s| s.innermost && !n.cold.contains(s.header.0 as usize))?;
    let blocks = &n.loops.loops[l].blocks;
    let size: usize = blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
    if size > MAX_SIZE || blocks.len() > MAX_BLOCKS {
        return None;
    }
    blocks.iter().copied().find(|b| match f.blocks[*b].term {
        Term::Br { cond, then, els, .. } => {
            let kept = [then, els].iter().all(|t| n.loops.contains(l, t.block) && !n.cold.contains(t.block.0 as usize));
            kept && *b != shape.latch && then.block != els.block && !n.defined_in(l, cond) && const_cond(f, cond).is_none()
        }
        _ => false,
    })
}

fn split(f: &mut Function, n: &Nest, l: LoopId, at: Block) {
    let shape = n.shape[l].clone().unwrap();
    let Term::Br { cond, then, els, hint } = f.blocks[at].term else { unreachable!() };
    let mut twin = Cloner::default();
    twin.region(f, &n.loops.loops[l].blocks);
    let Term::Br { els: other, .. } = f.blocks[twin.block(at)].term else { unreachable!() };
    debug_assert!(other.block == twin.block(els.block));
    f.blocks[at].term = Term::Jump(then);
    f.blocks[twin.block(at)].term = Term::Jump(other);
    let entry = edge_args(f, shape.pre, shape.header).to_vec();
    let mut into = |block: Block| Target { block, args: f.vals.extend(entry.iter().copied()) };
    let (kept, cloned) = (into(shape.header), into(twin.block(shape.header)));
    f.blocks[shape.pre].term = Term::Br { cond, then: kept, els: cloned, hint };
}
