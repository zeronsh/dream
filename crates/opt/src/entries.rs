use crate::pm::{Body, Change, Pass};
use dream_asm::Template;
use dream_ir::*;

pub const FREE_ENTRIES: Pass = Pass { name: "free-entries", run };

fn thread_as(f: &Function, mut v: Value) -> Option<Vec<Value>> {
    let mut names = vec![v];
    while let Some(Inst::Cast(CastOp::PtrToInt, _, x)) = f.def_inst(v) {
        v = x;
        names.push(v);
    }
    matches!(f.def_inst(v), Some(Inst::ThreadPtr)).then_some(names)
}

fn run(body: &mut Body) -> Change {
    if body.f.sig.conv.is_own() {
        return Change::None;
    }
    let cfg = body.cfg();
    let (may_trap, decls) = (!body.cx.opts.traps_return, &body.cx.m.decls);
    let f = &mut body.f;
    let Term::Br { cond, then, els, .. } = f.blocks[Function::ENTRY].term else { return Change::None };
    let (known, unknown, thread) = match f.def_inst(cond) {
        Some(Inst::Cmp(Cc::Eq, x, zero)) if f.as_iconst(zero) == Some(0) => (els, then, thread_as(f, x)),
        Some(Inst::Cmp(Cc::Ne, x, zero)) if f.as_iconst(zero) == Some(0) => (then, els, thread_as(f, x)),
        _ => return Change::None,
    };
    let Some(thread) = thread else { return Change::None };
    if known.block == unknown.block || cfg.preds[unknown.block] != [Function::ENTRY] {
        return Change::None;
    }
    let begins_again = |i: &InstId| matches!(&f.insts[*i].op, Inst::Call(Callee::Func(g), _) if decls[*g].name.starts_with(FIRST_CALL));
    if !f.blocks[unknown.block].insts.iter().any(begins_again) {
        return Change::None;
    }
    let (mut threads, mut uses) = (0, 0);
    let mut count = |v: Value| uses += thread.contains(&v) as usize;
    for &b in cfg.rpo.iter().filter(|b| **b != unknown.block) {
        for &i in &f.blocks[b].insts {
            f.operands(&f.insts[i].op, &mut count);
            match &f.insts[i].op {
                Inst::ThreadPtr => threads += 1,
                Inst::Call(Callee::Func(g), _) if Template::is_name(&decls[*g].name) => {}
                Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. } => return Change::None,
                op if op.may_trap() && !may_trap => return Change::None,
                _ => {}
            }
        }
        f.term_operands(&f.blocks[b].term, &mut count);
        match f.blocks[b].term {
            Term::Jump(_) | Term::Br { .. } | Term::Switch { .. } | Term::Ret(_) => {}
            Term::Trap(_) if may_trap => {}
            _ => return Change::None,
        }
    }
    if threads != 1 || uses != thread.len() {
        return Change::None;
    }
    f.blocks[Function::ENTRY].term = Term::Jump(known);
    Change::Cfg
}
