use crate::pm::{Body, Change, Pass};
use dream_ir::*;

pub const SHARE_BLOCKS: Pass = Pass { name: "share-blocks", run };

const LAID_OUT: i64 = 256;
const LAID_OUT_IF_SMALL: i64 = 64;
const HOT_DEPTH: u32 = 3;
const HOT_DEPTH_OF_ORDER: u32 = 2;
const HOT_DEPTH_OF_SHORT: u32 = 1;
const SHORT: u32 = 32;

#[derive(Clone, Copy)]
pub struct Shared([FuncId; BlockOp::ALL.len()]);
impl Shared {
    pub fn find(m: &Module, among: impl Iterator<Item = FuncId>) -> Shared {
        let mut all = Shared([FuncId::NONE; BlockOp::ALL.len()]);
        for f in among {
            if let Some(op) = m.decls[f].attrs.block {
                all.0[op as usize] = f;
            }
        }
        all
    }
    pub fn functions(&self) -> impl Iterator<Item = FuncId> + '_ {
        self.0.iter().copied().filter(|f| f.is_some())
    }
}

fn is_short(f: &Function, mut p: Value) -> bool {
    loop {
        match f.def_inst(p) {
            Some(Inst::SlotAddr(s, _)) => return f.slots[s].size <= SHORT,
            Some(Inst::Addr { base, .. }) => p = base,
            _ => return false,
        }
    }
}

fn run(body: &mut Body) -> Change {
    if body.f.attrs.block.is_some() || body.cx.shared.functions().next().is_none() {
        return Change::None;
    }
    let loops = body.loops();
    let small = body.cx.opts.small;
    let most = if small { LAID_OUT_IF_SMALL } else { LAID_OUT };
    let mut changed = false;
    for b in body.f.blocks.ids() {
        let cold = body.f.blocks[b].cold;
        for k in 0..body.f.blocks[b].insts.len() {
            let i = body.f.blocks[b].insts[k];
            let Some((op, args)) = BlockOp::of(&body.f.insts[i].op) else { continue };
            let laid_out = body.f.as_iconst(args[2]).is_some_and(|n| (0..=most).contains(&n));
            let repeated = cold && matches!(op, BlockOp::Copy | BlockOp::Fill);
            let id = body.cx.shared.0[op as usize];
            let hot = if args[..2].iter().any(|p| is_short(&body.f, *p)) {
                HOT_DEPTH_OF_SHORT
            } else if op == BlockOp::Order {
                HOT_DEPTH_OF_ORDER
            } else {
                HOT_DEPTH
            };
            if laid_out || repeated || id.is_none() || !small && loops.depth(b) >= hot {
                continue;
            }
            let args = body.f.vals.extend(args);
            body.f.insts[i].op = Inst::Call(Callee::Func(id), args);
            changed = true;
        }
    }
    if changed { Change::Insts } else { Change::None }
}
