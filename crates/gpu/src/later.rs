use dream_ir::{Def, Function, Inst, InstId, Mem, Value};

fn root(f: &Function, mut p: Value) -> Option<Inst> {
    loop {
        match f.values[p].def {
            Def::Param(Function::ENTRY, k) => return Some(Inst::Iconst(dream_ir::Type::I32, k as i64)),
            Def::Inst(i, 0) => match f.insts[i].op {
                Inst::Addr { base, .. } => p = base,
                Inst::SlotAddr(s, _) => return Some(Inst::SlotAddr(s, 0)),
                _ => return None,
            },
            _ => return None,
        }
    }
}

fn after_the_checks(f: &Function, insts: &[InstId], shared: bool) -> Vec<InstId> {
    let mut out: Vec<InstId> = Vec::with_capacity(insts.len());
    let mut held: Vec<(InstId, Inst)> = vec![];
    for &i in insts {
        match f.insts[i].op {
            Inst::Check(..) | Inst::Ck(..) => {
                out.retain(|x| !held.iter().any(|h| h.0 == *x));
                out.push(i);
                out.extend(held.iter().map(|h| h.0));
                continue;
            }
            Inst::Store(_, p, _, m) if !m.has(Mem::VOLATILE) => match root(f, p) {
                Some(r @ Inst::Iconst(_, k)) if shared || f.sig.params[k as usize].deref == 0 => held.push((i, r)),
                Some(_) => {}
                None => held.clear(),
            },
            Inst::Load(_, p, _, m) => match root(f, p) {
                Some(r) if !m.has(Mem::VOLATILE) => {
                    if held.iter().any(|h| h.1 == r) {
                        held.clear();
                    }
                }
                _ => held.clear(),
            },
            Inst::Assume(_) | Inst::Valid(..) => {}
            op if op.has_effect() || op.reads_mem() => held.clear(),
            _ => {}
        }
        out.push(i);
    }
    out
}

pub fn store_after_checks(f: &mut Function, shared: bool) {
    for b in f.blocks.ids() {
        f.blocks[b].insts = after_the_checks(f, &f.blocks[b].insts, shared);
    }
}
