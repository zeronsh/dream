use crate::fold;
use crate::pm::{Body, Change, Pass};
use dream_base::Span;
use dream_ir::*;

pub const REUSE_STEPS: Pass = Pass { name: "reuse-steps", run };

fn run(body: &mut Body) -> Change {
    let f = &mut body.f;
    let entry = f.blocks[Function::ENTRY].insts.iter().take_while(|i| !matches!(f.insts[**i].op, Inst::Cmp(..))).filter(|i| matches!(f.insts[**i].op, Inst::Iconst(_, 0)));
    let mut zeros: Vec<(Type, Value)> = entry.map(|i| (f.ty(f.insts[*i].first), f.insts[*i].first)).collect();
    let present = zeros.len();
    let mut changed = false;
    for b in f.blocks.ids() {
        let mut steps: Vec<(Value, i64, Value)> = vec![];
        for at in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[at];
            match f.insts[i].op {
                Inst::Bin(BinOp::Add, x, k) if !f.ty(x).is_vector() => {
                    if let Some(k) = f.as_iconst(k) {
                        steps.push((x, k, f.insts[i].first));
                    }
                }
                Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, c) if !f.ty(x).is_vector() => {
                    let Some(c) = f.as_iconst(c) else { continue };
                    let ty = f.ty(x);
                    let gone = |k: i64| c.wrapping_add(k) as u64 & fold::mask(ty.scalar_bits()) == 0;
                    let Some(step) = steps.iter().find(|s| s.0 == x && c != 0 && gone(s.1)).map(|s| s.2) else { continue };
                    let zero = match zeros.iter().find(|z| z.0 == ty) {
                        Some(z) => z.1,
                        None => {
                            let z = f.make_inst(Inst::Iconst(ty, 0), &[ty], Span::NONE);
                            zeros.push((ty, f.insts[z].first));
                            f.insts[z].first
                        }
                    };
                    f.insts[i].op = Inst::Cmp(cc, step, zero);
                    changed = true;
                }
                _ => {}
            }
        }
    }
    let leaves = zeros[present..].iter().map(|z| match f.values[z.1].def {
        Def::Inst(i, _) => i,
        Def::Param(..) => unreachable!(),
    });
    let leaves: Vec<InstId> = leaves.collect();
    f.blocks[Function::ENTRY].insts.splice(0..0, leaves);
    if changed { Change::Marks } else { Change::None }
}
