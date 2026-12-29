use crate::Opts;
use crate::begun::{calls_of_a_name, closures_that_may_not_run, with_a_closure_around, with_marks};
use crate::scan::{children, only_states, root_local, runs, strip};
use dream_base::{BitSet, Hash128, List, Slots};
use dream_thir::reads::{Reads, of_others, replay, separately};
use dream_thir::*;
use std::sync::OnceLock;

pub struct Lean<'a> {
    p: &'a Program,
    whole: &'a dyn Bodies,
    relies: bool,
    keeps_all: bool,
    made: Slots<(Option<Box<Body>>, Reads)>,
    borrow: OnceLock<dream_borrow::Borrow<'a>>,
}

impl<'a> Lean<'a> {
    pub fn new(p: &'a Program, whole: &'a dyn Bodies, opts: &Opts) -> Lean<'a> {
        Lean { p, whole, relies: opts.contracts && !opts.tests, keeps_all: opts.check_facts, made: Slots::new(p.defs.len()), borrow: OnceLock::new() }
    }
    fn made_of(&self, d: DefId, whole: &Body) -> (Option<Box<Body>>, Reads) {
        let (lean, of_contracts) = of_others(d, || self.lean(d, whole));
        if whole.closures.is_empty() || self.p.fns.get(&d).is_some_and(|s| s.flavor == FnFlavor::Ghost) {
            return (lean, of_contracts);
        }
        let is_owned = |t: Ty| !dream_sema::resolve::is_copy(self.p, t);
        let may_leave_unrun = |callee, i| self.borrow.get_or_init(|| dream_borrow::Borrow::with(self.p, self.whole)).may_leave_unrun(callee, i);
        let ((around, found), reads) = separately(|| {
            let b = lean.as_deref().unwrap_or(whole);
            let named = calls_of_a_name(self.p, b, d, &may_leave_unrun);
            let around = (!named.is_empty()).then(|| {
                let mut b = Box::new(b.clone());
                named.into_iter().for_each(|x| with_a_closure_around(self.p, &mut b, d, x));
                b
            });
            let found = closures_that_may_not_run(around.as_deref().unwrap_or(b), &is_owned, &may_leave_unrun);
            replay(&of_contracts);
            (around, found)
        });
        let lean = around.or(lean);
        if found.is_empty() {
            return (lean, reads);
        }
        let mut b = lean.unwrap_or_else(|| Box::new(whole.clone()));
        with_marks(&mut b, &found);
        (Some(b), reads)
    }
    fn lean(&self, d: DefId, b: &Body) -> Option<Box<Body>> {
        let still = closures_that_stay(b);
        let named = |mut b: Body| {
            still.iter().for_each(|l| b.locals[*l].mutable = false);
            Box::new(b)
        };
        if self.keeps_all || self.p.fns.get(&d).is_some_and(|s| s.flavor == FnFlavor::Ghost) {
            return (!still.is_empty()).then(|| named(b.clone()));
        }
        let holds = needs_no_laws(self.p, d);
        let is_left_out = |s: &Stmt| match s.kind {
            StmtKind::Ghost(_) => true,
            StmtKind::Assert { cond, .. } => only_states(self.p, b, cond) || holds && dream_thir::holds(self.whole.facts(d), cond, fact::HOLDS),
            StmtKind::Assume(cond) => self.relies || !runs(self.p, self.whole, b, cond, &mut vec![]),
            _ => names_a_ghost(b, s).is_some(),
        };
        let left_out = all_of(b.stmts.raw.iter().enumerate().filter(|(_, s)| is_left_out(s)).map(|(i, _)| i));
        let states = left_out.count() > 0 || !b.requires.is_empty() || !b.ensures.is_empty() || b.exprs.iter().any(|x| contracts_of(b, x.kind).next().is_some());
        if states { Some(named(without(b, left_out))) } else { (!still.is_empty()).then(|| named(b.clone())) }
    }
}

impl Bodies for Lean<'_> {
    fn body(&self, d: DefId) -> Option<&Body> {
        let whole = self.whole.body(d)?;
        let (lean, reads) = self.made.get_or_init(d.0 as usize, || self.made_of(d, whole));
        if !reads.is_empty() {
            replay(reads);
        }
        Some(lean.as_deref().unwrap_or(whole))
    }
    fn contract(&self, d: DefId) -> Option<&Body> {
        self.whole.contract(d)
    }
    fn is_there(&self, d: DefId) -> bool {
        self.whole.is_there(d)
    }
    fn hidden(&self, d: DefId) -> Option<Ty> {
        self.whole.hidden(d)
    }
    fn facts(&self, d: DefId) -> &[u8] {
        self.whole.facts(d)
    }
    fn finished_shader(&self, key: Hash128) -> Option<&[u8]> {
        self.whole.finished_shader(key)
    }
    fn keep_shader(&self, key: Hash128, finished: &[u8]) {
        self.whole.keep_shader(key, finished);
    }
}

pub fn needs_no_laws(p: &Program, d: DefId) -> bool {
    p.fns.get(&d).is_none_or(|s| !s.generics.bounds.iter().any(|b| p.promises_something(b.trait_.def)) && !s.needs.iter().any(|n| p.service_promises(*n)))
}

fn closures_that_stay(b: &Body) -> Vec<LocalId> {
    if b.closures.is_empty() {
        return vec![];
    }
    let mut still: Vec<LocalId> = b.stmts.raw.iter().filter_map(|s| match s.kind {
        StmtKind::Let { pat, init, els: ExprId::NONE, .. } if init.is_some() && matches!(strip(b, init), ExprKind::Closure(_)) => match b.pats[pat].kind {
            PatKind::Bind { local, sub: PatId::NONE } if b.locals[local].mutable && matches!(b.locals[local].ty.kind(), TyKind::Closure(..)) => Some(local),
            _ => None,
        },
        _ => None,
    }).collect();
    if still.is_empty() {
        return still;
    }
    let mut changed = vec![];
    let mut changes = |e: ExprId| changed.extend(root_local(b, e));
    for x in b.exprs.iter() {
        match x.kind {
            ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => changes(place),
            ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode == Mode::Mut).for_each(|a| changes(a.value)),
            ExprKind::Adt { fields, .. } => b.field_inits[fields].iter().filter(|f| f.mode == Mode::Mut).for_each(|f| changes(f.value)),
            _ => {}
        }
    }
    still.retain(|l| !changed.contains(l) && !b.closures.iter().any(|c| c.captures.iter().any(|x| x.local == *l && x.mode == Mode::Mut)));
    still
}

fn names_a_ghost(b: &Body, s: &Stmt) -> Option<LocalId> {
    match s.kind {
        StmtKind::Let { pat, init, els: ExprId::NONE, .. } if init.is_some() && matches!(b.exprs[init].kind, ExprKind::Coerce(Coercion::ToGhost, _)) => match b.pats[pat].kind {
            PatKind::Bind { local, sub: PatId::NONE } => Some(local),
            _ => None,
        },
        _ => None,
    }
}

fn contracts_of(b: &Body, k: ExprKind) -> impl Iterator<Item = ExprId> + '_ {
    let (invariants, decreases) = match k {
        ExprKind::Loop { invariants, decreases, .. } | ExprKind::While { invariants, decreases, .. } => (invariants, decreases),
        ExprKind::For { invariants, .. } => (invariants, List::EMPTY),
        _ => (List::EMPTY, List::EMPTY),
    };
    b.expr_lists[invariants].iter().chain(&b.expr_lists[decreases]).copied()
}

#[derive(Default)]
struct Live {
    exprs: BitSet,
    locals: BitSet,
    closures: BitSet,
}
impl Live {
    fn expr(&mut self, b: &Body, e: ExprId) {
        if !self.exprs.insert(e.0 as usize) {
            return;
        }
        match b.exprs[e].kind {
            ExprKind::Local(l) => _ = self.locals.insert(l.0 as usize),
            ExprKind::Closure(c) => _ = self.closures.insert(c.0 as usize),
            _ => {}
        }
        children(b, e, &mut |x| self.expr(b, x));
    }
    fn all_said(&mut self, b: &Body, e: ExprId) {
        let mut open = vec![e];
        let mut seen = BitSet::default();
        while let Some(e) = open.pop() {
            self.expr(b, e);
            for x in self.exprs.clone().iter().filter(|x| seen.insert(*x)) {
                open.extend(contracts_of(b, b.exprs[ExprId(x as u32)].kind));
                if let ExprKind::Block { stmts, .. } = b.exprs[ExprId(x as u32)].kind {
                    open.extend(b.stmts[stmts].iter().filter_map(|s| if let StmtKind::Ghost(e) = s.kind { Some(e) } else { None }));
                }
            }
        }
    }
    fn what_a_contract_makes(&mut self, b: &Body, e: ExprId) {
        match b.exprs[e].kind {
            ExprKind::Closure(_) | ExprKind::Comptime(_) => self.expr(b, e),
            _ => children(b, e, &mut |x| self.what_a_contract_makes(b, x)),
        }
    }
    fn pattern(&mut self, b: &Body, p: PatId) {
        pat_nodes(b, p, &mut |p| {
            if let PatKind::Bind { local, .. } = b.pats[p].kind {
                self.locals.insert(local.0 as usize);
            }
        });
    }
    fn names(&mut self, b: &Body) {
        for l in b.params.iter().copied().chain(b.result_local.0.some()) {
            self.locals.insert(l.0 as usize);
        }
        for e in self.exprs.clone().iter() {
            match b.exprs[ExprId(e as u32)].kind {
                ExprKind::Is(_, _, pat) | ExprKind::For { pat, .. } => self.pattern(b, pat),
                ExprKind::Match { arms, .. } | ExprKind::Catch { arms, .. } | ExprKind::CatchResult { arms, .. } => b.arms[arms].iter().for_each(|a| self.pattern(b, a.pat)),
                ExprKind::Quant { var, .. } => _ = self.locals.insert(var.0 as usize),
                ExprKind::Block { stmts, .. } => {
                    for s in &b.stmts[stmts] {
                        match s.kind {
                            StmtKind::Let { pat, .. } => self.pattern(b, pat),
                            StmtKind::Provide { handler, .. } => _ = self.locals.insert(handler.0 as usize),
                            _ => {}
                        }
                    }
                }
                ExprKind::Closure(c) => {
                    let c = &b.closures[c];
                    c.captures.iter().map(|x| x.local).chain(c.params.iter().map(|x| x.local)).chain(c.given.iter().map(|x| x.1)).for_each(|l| _ = self.locals.insert(l.0 as usize));
                    c.params.iter().map(|x| x.pat).chain(c.copies.iter().map(|x| x.0)).for_each(|p| self.pattern(b, p));
                }
                _ => {}
            }
        }
    }
}

fn without(whole: &Body, left_out: BitSet) -> Body {
    let mut b = whole.clone();
    let blocks: Vec<ExprId> = b.exprs.iter_enumerated().filter(|(_, x)| matches!(x.kind, ExprKind::Block { stmts, .. } if stmts.range().any(|i| left_out.contains(i)))).map(|x| x.0).collect();
    leave_out(&mut b, &blocks, &left_out, &BitSet::default());
    let mut live = live_in(&b);
    let named = all_of(left_out.iter().filter(|i| names_a_ghost(whole, &whole.stmts.raw[*i]).is_some_and(|l| live.locals.contains(l.0 as usize))));
    if named.count() > 0 {
        b = whole.clone();
        leave_out(&mut b, &blocks, &left_out, &named);
        live = live_in(&b);
    }
    let made_for_contracts = {
        let mut found = Live::default();
        all_contracts(whole).into_iter().for_each(|e| found.what_a_contract_makes(whole, e));
        found
    };
    for (id, c) in b.closures.iter_mut().enumerate() {
        if made_for_contracts.closures.contains(id) {
            continue;
        }
        if live.closures.contains(id) {
            let (mut before, mut now) = (Live::default(), Live::default());
            before.all_said(whole, c.body);
            for e in before.exprs.iter().filter(|e| live.exprs.contains(*e)) {
                if let ExprKind::Local(l) = whole.exprs[ExprId(e as u32)].kind {
                    now.locals.insert(l.0 as usize);
                }
            }
            c.captures.retain(|x| now.locals.contains(x.local.0 as usize) || !x.ghost && !before.locals.contains(x.local.0 as usize));
        } else {
            c.captures.clear();
            c.copies.clear();
        }
    }
    live.names(&b);
    for (e, x) in b.exprs.iter_mut().enumerate() {
        if !live.exprs.contains(e) {
            (x.kind, x.ty) = (ExprKind::Error, Ty::UNIT);
        }
    }
    for (l, x) in b.locals.iter_mut().enumerate() {
        if !live.locals.contains(l) && !matches!(x.kind, LocalKind::Param(_) | LocalKind::Result) {
            (x.kind, x.ty, x.mutable) = (LocalKind::Quant, Ty::UNIT, false);
        }
    }
    b
}

fn all_of(items: impl Iterator<Item = usize>) -> BitSet {
    let mut all = BitSet::default();
    items.for_each(|i| _ = all.insert(i));
    all
}

fn all_contracts(b: &Body) -> Vec<ExprId> {
    let of_loops = b.exprs.iter().flat_map(|x| contracts_of(b, x.kind));
    b.requires.iter().chain(&b.ensures).copied().chain(of_loops).collect()
}

fn live_in(b: &Body) -> Live {
    let mut live = Live::default();
    if b.value.0.is_some() {
        live.expr(b, b.value.0);
    }
    for p in b.pats.iter() {
        match p.kind {
            PatKind::Lit(e) => live.expr(b, e),
            PatKind::Range { lo, hi, .. } => [lo, hi].into_iter().filter(|e| e.is_some()).for_each(|e| live.expr(b, e)),
            _ => {}
        }
    }
    all_contracts(b).into_iter().for_each(|e| live.what_a_contract_makes(b, e));
    live
}

fn leave_out(b: &mut Body, blocks: &[ExprId], left_out: &BitSet, but: &BitSet) {
    for e in blocks {
        let ExprKind::Block { stmts, tail } = b.exprs[*e].kind else { continue };
        let stays = |i: &usize| !left_out.contains(*i) || but.contains(*i);
        let kept: Vec<Stmt> = stmts.range().filter(stays).map(|i| b.stmts.raw[i]).collect();
        let n = kept.len();
        for (i, at) in stmts.range().enumerate() {
            b.stmts.raw[at] = kept.get(i).copied().unwrap_or(Stmt { kind: StmtKind::Ghost(ExprId::NONE), ..b.stmts.raw[at] });
        }
        let first = stmts.range().start as u32;
        b.exprs[*e].kind = ExprKind::Block { stmts: if n == 0 { List::EMPTY } else { List::new(first, n as u32) }, tail };
    }
}
