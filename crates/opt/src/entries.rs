use crate::pm::{Body, Change, Pass};
use dream_ir::*;

pub const FREE_ENTRIES: Pass = Pass { name: "free-entries", run };

fn finds_thread(f: &Function, mut v: Value) -> bool {
    while let Some(Inst::Cast(CastOp::PtrToInt, _, x)) = f.def_inst(v) {
        v = x;
    }
    matches!(f.def_inst(v), Some(Inst::ThreadPtr))
}

fn run(body: &mut Body) -> Change {
    if body.f.sig.conv == Conv::Dream {
        return Change::None;
    }
    let cfg = body.cfg();
    let may_trap = body.cx.opts.traps_have_handler;
    let f = &mut body.f;
    let Term::Br { cond, then, els, .. } = f.blocks[Function::ENTRY].term else { return Change::None };
    let (known, unknown) = match f.def_inst(cond) {
        Some(Inst::Cmp(Cc::Eq, x, zero)) if finds_thread(f, x) && f.as_iconst(zero) == Some(0) => (els, then),
        Some(Inst::Cmp(Cc::Ne, x, zero)) if finds_thread(f, x) && f.as_iconst(zero) == Some(0) => (then, els),
        _ => return Change::None,
    };
    if known.block == unknown.block || cfg.preds[unknown.block] != [Function::ENTRY] {
        return Change::None;
    }
    let mut threads = 0;
    for &b in cfg.rpo.iter().filter(|b| **b != unknown.block) {
        for &i in &f.blocks[b].insts {
            match &f.insts[i].op {
                Inst::ThreadPtr => threads += 1,
                Inst::Call(..) | Inst::Syscall(_) | Inst::SwitchStack { .. } => return Change::None,
                op if op.may_trap() && !may_trap => return Change::None,
                _ => {}
            }
        }
        match f.blocks[b].term {
            Term::Jump(_) | Term::Br { .. } | Term::Switch { .. } | Term::Ret(_) => {}
            Term::Trap(_) if may_trap => {}
            _ => return Change::None,
        }
    }
    if threads != 1 {
        return Change::None;
    }
    f.blocks[Function::ENTRY].term = Term::Jump(known);
    Change::Cfg
}
