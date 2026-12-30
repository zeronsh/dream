use crate::audit::code_exprs;
use crate::law::Asked;
use crate::ops::Ops;
use crate::shared::{Shared, steady};
use crate::Prover;
use crate::visit::children;
use dream_base::{FxHashSet, Span};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Doubt {
    MayGoOn(Span),
    MayStop(Span),
}

pub fn has_a_word(sh: &Shared, def: DefId) -> bool {
    let info = sh.info(def);
    let (Some(sig), Some(b)) = (sh.p.fns.get(&def), sh.p.body(def)) else { return false };
    sig.flavor == FnFlavor::Normal && !sh.is_std(def) && info.deterministic && !info.varies && !info.inline && !info.recursive && sig.generics.params.is_empty() && sig.fails.is_empty() && !b.ensures.is_empty() && b.value.0.is_some()
}

fn speaks_as_a_whole(sh: &Shared, def: DefId) -> bool {
    sh.p.fns.get(&def).is_none_or(|s| s.flavor == FnFlavor::Ghost || sh.info(def).inline)
}
fn called_in(sh: &Shared, b: &Body, all: impl Iterator<Item = ExprId>) -> Vec<DefId> {
    all.flat_map(|e| sh.called_at(b, e)).collect()
}
pub fn named_in_contracts(sh: &Shared, def: DefId) -> Vec<DefId> {
    let Some(b) = sh.p.contract(def) else { return vec![] };
    let mut open: Vec<ExprId> = b.requires.iter().chain(&b.ensures).copied().collect();
    let mut seen = FxHashSet::default();
    while let Some(e) = open.pop() {
        if e.is_some() && seen.insert(e) {
            children(b, e, &mut |c| open.push(c));
        }
    }
    called_in(sh, b, seen.into_iter())
}
pub fn named_in_claims(sh: &Shared, def: DefId) -> Vec<DefId> {
    let Some(b) = sh.p.body(def) else { return vec![] };
    let mut runs: FxHashSet<ExprId> = code_exprs(b).into_iter().collect();
    for s in &b.stmts.raw {
        if let StmtKind::Assert { cond, .. } = s.kind {
            runs.remove(&cond);
        }
    }
    called_in(sh, b, b.exprs.ids().filter(|e| !runs.contains(e)))
}
pub fn leads_to_a_word(sh: &Shared, def: DefId) -> bool {
    let mut seen = FxHashSet::default();
    let mut open = sh.called(def).to_vec();
    while let Some(d) = open.pop() {
        if has_a_word(sh, d) {
            return true;
        }
        if seen.insert(d) && !sh.is_std(d) && speaks_as_a_whole(sh, d) {
            open.extend(sh.called(d));
        }
    }
    false
}
pub fn asked_by(sh: &Shared, def: DefId) -> FxHashSet<DefId> {
    let is_ghost = sh.p.fns.get(&def).is_none_or(|s| s.flavor == FnFlavor::Ghost);
    let mut open = if is_ghost { sh.called(def).to_vec() } else { named_in_claims(sh, def) };
    open.extend(sh.called(def).iter().flat_map(|d| named_in_contracts(sh, *d)));
    let mut seen = FxHashSet::default();
    while let Some(d) = open.pop() {
        if seen.insert(d) {
            open.extend(named_in_contracts(sh, d));
            if speaks_as_a_whole(sh, d) {
                open.extend(sh.called(d));
            }
        }
    }
    seen
}

pub fn keeps_its_word<'p>(sh: &'p Shared<'p>, def: DefId) -> bool {
    has_a_word(sh, def) && gives_a_value(sh, def, false)
}
pub fn doubt<'p>(sh: &'p Shared<'p>, def: DefId) -> Option<Doubt> {
    if !has_a_word(sh, def) || gives_a_value(sh, def, false) {
        return None;
    }
    let b = sh.p.body(def)?;
    Some(b.exprs.ids().find(|e| may_go_on(b, *e)).map_or(Doubt::MayStop(sh.p.defs[def].span), |e| Doubt::MayGoOn(b.exprs[e].span)))
}

fn gives_a_value<'p>(sh: &'p Shared<'p>, def: DefId, in_any_order: bool) -> bool {
    let sh = sh.as_wide_as_possible(def);
    let in_any_order = in_any_order && crate::law::relies_on_laws(sh, def);
    let (known, asked) = if in_any_order { (&sh.total_in_any_order, Asked::GivesAValueInAnyOrder) } else { (&sh.total, Asked::GivesAValue) };
    crate::law::once(known, asked, def, || {
        let (Some(sig), Some(b)) = (sh.p.fns.get(&def), sh.p.body(def)) else { return false };
        let is_plain = sig.fails.is_empty() && b.value.0.is_some() && sh.info(def).deterministic && !sh.info(def).recursive && b.exprs.ids().all(|e| !may_go_on(b, e));
        is_plain && called_with(sh, def, b, in_any_order).into_iter().all(|(c, in_any_order)| of_the_machine(sh, c) || gives_a_value(sh, c, in_any_order)) && stops_nowhere(sh, def, b, in_any_order)
    })
}
fn called_with<'p>(sh: &'p Shared<'p>, def: DefId, b: &Body, in_any_order: bool) -> FxHashSet<(DefId, bool)> {
    let mut o = Ops::new(sh);
    o.bounds = sh.p.fns.get(&def).map_or(vec![], |s| s.generics.bounds.to_vec());
    if in_any_order {
        o.lawless = crate::promising_params(sh.p, &o.bounds);
    }
    let mut all = FxHashSet::default();
    for e in b.exprs.ids() {
        let run = match b.exprs[e].kind {
            ExprKind::Call { callee: Callee::Fn { def, args }, .. } => Some((def, args)),
            ExprKind::Call { callee: Callee::Trait { method, args, .. }, .. } if args.iter().all(|t| !t.has(flags::PARAM)) => dream_sema::resolve::resolve_method(sh.p, method, args),
            _ => None,
        };
        let kept = run.filter(|(def, args)| o.keeps_orders_of(*def, args)).map(|r| r.0);
        if let ExprKind::Call { callee, .. } = b.exprs[e].kind {
            all.extend(sh.run_by(callee).iter().map(|d| (*d, kept != Some(*d))));
        }
        dream_thir::implied(sh.p, b, e, &mut |callee| all.extend(sh.run_by(callee).iter().map(|d| (*d, true))));
    }
    all
}
fn of_the_machine(sh: &Shared, def: DefId) -> bool {
    sh.p.fns.get(&def).and_then(|s| s.intrinsic).is_some_and(is_harmless)
}
fn is_harmless(op: Intrinsic) -> bool {
    steady(op) && !matches!(op, Intrinsic::Trap | Intrinsic::TrapElsewhere | Intrinsic::Unreachable)
}
fn stops_nowhere<'p>(sh: &'p Shared<'p>, def: DefId, b: &Body, in_any_order: bool) -> bool {
    let facts = if in_any_order {
        sh.p.body(def).and_then(|b| Prover::aside(sh).facts_in_any_order(def, b))
    } else {
        let proof = Prover::aside(sh).prove(def);
        (proof.diags.is_empty() && proof.assumptions.is_empty()).then_some(proof.facts)
    };
    let Some(facts) = facts else { return false };
    let b = Body { facts, ..b.clone() };
    let is_known = |s: &StmtKind| matches!(s, StmtKind::Let { .. } | StmtKind::Expr(_) | StmtKind::Assert { .. } | StmtKind::Ghost(_));
    b.stmts.raw.iter().all(|s| is_known(&s.kind)) && code_exprs(&b).into_iter().all(|e| runs_on(&b, e))
}
fn runs_on(b: &Body, e: ExprId) -> bool {
    use ExprKind::*;
    let is_plain = match b.exprs[e].kind {
        Intrinsic { op, .. } => is_harmless(op),
        Call { callee, .. } => matches!(callee, Callee::Fn { .. } | Callee::Trait { .. }),
        Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Local(_) | Const(..) | ConstParam(_) | Unary(..) | Binary(..) | Logic(..) | Cast(_) | Coerce(..) | Is(..) | Field(..) | Len(_) | Index(..) | Slice { .. } | Adt { .. } | Tuple(_) | Array(_) | Repeat(..) | Range { .. } | Block { .. } | If { .. } | Match { .. } => true,
        Loop { .. } | While { .. } | For { .. } | Break { .. } | Continue { .. } | Return(_) | PropagateOption(_) | ElseOption { .. } | Assign { .. } | AssignOp { .. } | Comptime(_) | Quant { .. } | Old(_) => true,
        _ => false,
    };
    is_plain && checks(b, &b.exprs[e]) & !b.facts.get(e.0 as usize).copied().unwrap_or(0) == 0 && !is_open_assert(b, e)
}
fn is_open_assert(b: &Body, e: ExprId) -> bool {
    !b.has_fact(e, fact::HOLDS) && b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { cond, .. } if cond == e))
}
fn may_go_on(b: &Body, e: ExprId) -> bool {
    match b.exprs[e].kind {
        ExprKind::Loop { id, decreases, body, .. } | ExprKind::While { id, decreases, body, .. } => b.expr_lists[decreases].is_empty() && !(leaves(b, body) && !b.exprs.raw.iter().any(|x| matches!(x.kind, ExprKind::Continue { id: to } if to == id))),
        ExprKind::For { iter, source, .. } => match source {
            IterSource::Range => !matches!(b.exprs[iter].kind, ExprKind::Range { hi, .. } if hi.is_some()),
            IterSource::Slice | IterSource::Array => false,
            _ => true,
        },
        _ => false,
    }
}
fn leaves(b: &Body, e: ExprId) -> bool {
    e.is_some()
        && match b.exprs[e].kind {
            ExprKind::Return(_) | ExprKind::Break { .. } => true,
            ExprKind::Block { stmts, tail } => b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Expr(x) if leaves(b, x))) || leaves(b, tail),
            ExprKind::If { cond, then, els } => leaves(b, cond) || leaves(b, then) && leaves(b, els),
            ExprKind::Match { scrut, arms, .. } => leaves(b, scrut) || b.arms[arms].iter().all(|a| leaves(b, a.body)),
            _ => false,
        }
}
