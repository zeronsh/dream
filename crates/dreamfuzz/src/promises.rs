use crate::dice::Dice;
use crate::probes::{Build, Leaf, Probe, Root, Said, Seen, Walk, is_code, stated};
use dream_base::{Diag, FxHashSet, Span, Symbol};
use dream_thir::*;

const ROUNDS: usize = 12;

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Requires,
    Ensures,
    Loop(ExprId),
}
struct Clause {
    place: Place,
    said: Said,
    span: Span,
    gone: bool,
}
struct Plan {
    def: DefId,
    before: Box<Body>,
    had_contracts: bool,
    clauses: Vec<Clause>,
}

impl Plan {
    fn new(p: &Program, def: DefId, d: &mut Dice) -> Plan {
        let sig = p.sig(def);
        let mut before = Box::new(p.body(def).expect("this function has a body").clone());
        let whole = before.exprs[before.value.0].span;
        if before.result_local.0.is_none() && ![Ty::UNIT, Ty::NEVER].contains(&sig.ret) {
            before.result_local.0 = before.locals.push(Local { name: Symbol::intern("result"), ty: sig.ret, mutable: false, kind: LocalKind::Result, span: whole });
        }
        let mut asked: Vec<(Place, Vec<Seen>, usize)> = vec![];
        let counts = [d.below(3), d.below(7), d.below(5)];
        let mut w = Walk::over(p, &before, d, 0);
        let mut scope = vec![];
        let mut after = vec![];
        for (l, q) in before.params.iter().zip(&sig.params) {
            w.enter(*l, &mut scope);
            if q.mode != Mode::Move {
                w.enter(*l, &mut after);
            }
            if q.mode == Mode::Mut {
                after.extend(w.leaves(Root::Before(*l), before.locals[*l].ty).into_iter().filter(|s| s.leaf == Leaf::Value));
            }
        }
        if let Some(r) = before.result_local.0.some() {
            w.enter(r, &mut after);
        }
        if !p.is_main(def) && p.promised(def, &[]).is_none() && counts[0] == 2 {
            asked.push((Place::Requires, scope.clone(), 1));
        }
        if sig.generator.is_none() {
            asked.push((Place::Ensures, after, counts[1]));
        }
        w.walk(before.value.0, &scope);
        asked.extend(std::mem::take(&mut w.loops).into_iter().map(|(e, scope)| (Place::Loop(e), scope, counts[2])));
        let mut clauses = vec![];
        for (place, scope, count) in asked {
            for _ in 0..if scope.is_empty() { 0 } else { count } {
                let x = w.recent(&scope);
                let at = whole.lo + clauses.len() as u32 % whole.hi.saturating_sub(whole.lo).max(1);
                clauses.push(Clause { place, said: w.said(x, &scope), span: Span::new(at, at + 2), gone: false });
            }
        }
        Plan { def, before, had_contracts: sig.has_contracts, clauses }
    }
    fn put(&self, p: &mut Program) {
        let mut b = self.before.clone();
        let mut made = vec![];
        for c in self.clauses.iter().filter(|c| !c.gone) {
            let e = Build { b: &mut b, kept: vec![], span: c.span }.said(&c.said);
            made.extend(e.map(|e| (c.place, e)));
        }
        let of = |wanted: Place| made.iter().filter(|m| m.0 == wanted).map(|m| m.1).collect::<Vec<_>>();
        b.requires.extend(of(Place::Requires));
        b.ensures.extend(of(Place::Ensures));
        let loops: FxHashSet<ExprId> = made.iter().filter_map(|m| if let Place::Loop(e) = m.0 { Some(e) } else { None }).collect();
        for e in loops {
            let new = of(Place::Loop(e));
            let mut kind = b.exprs[e].kind;
            if let ExprKind::Loop { invariants, .. } | ExprKind::While { invariants, .. } | ExprKind::For { invariants, .. } = &mut kind {
                *invariants = b.expr_lists.extend([&b.expr_lists[*invariants], &new[..]].concat());
            }
            b.exprs[e].kind = kind;
        }
        let has_contracts = self.had_contracts || !b.requires.is_empty() || !b.ensures.is_empty();
        p.fns.get_mut(&self.def).expect("this function has a signature").has_contracts = has_contracts;
        p.bodies[self.def] = Some(b.into());
    }
    fn drops(&mut self, diags: &[Diag]) -> bool {
        let mut found = false;
        for c in self.clauses.iter_mut().filter(|c| !c.gone) {
            if diags.iter().any(|d| d.span == c.span || d.labels.iter().any(|l| l.0 == c.span)) {
                (c.gone, found) = (true, true);
            }
        }
        found
    }
    fn is_whole(&self) -> bool {
        self.clauses.iter().all(|c| c.gone)
    }
    fn probes(&self, p: &Program) -> impl Iterator<Item = Probe> {
        self.clauses.iter().filter(|c| !c.gone).map(|c| {
            let word = match c.place {
                Place::Requires => "requires",
                Place::Ensures => "ensures",
                Place::Loop(_) => "invariant",
            };
            Probe { span: c.span, near: c.span.lo, what: format!("{}: {word} {}", p.path(self.def), c.said.show(p, &self.before)), is_promise: true }
        })
    }
}

pub fn put_into(p: &mut Program, own: &[DefId], d: &mut Dice) -> Vec<Probe> {
    let stated = stated(p, own);
    let defs: Vec<DefId> = own.iter().copied().filter(|d| is_code(p, *d) && !stated.contains(d)).collect();
    let mut plans: Vec<Plan> = defs.iter().map(|def| Plan::new(p, *def, d)).collect();
    let first = own.first().map_or(0, |d| d.0 as usize);
    let options = dream_prove::Options { optimize: true, first, ..Default::default() };
    for round in 0..=ROUNDS {
        if round == ROUNDS {
            plans.iter_mut().flat_map(|x| &mut x.clauses).for_each(|c| c.gone = true);
        }
        plans.iter().for_each(|x| x.put(p));
        if plans.iter().all(Plan::is_whole) {
            break;
        }
        let mut diags: Vec<Diag> = dream_borrow::check_tracked(p, &defs).diags.into_iter().map(|d| d.1).filter(Diag::is_error).collect();
        if diags.is_empty() {
            diags = dream_prove::prove_all(p, options, None).0;
        }
        let mut found = false;
        plans.iter_mut().for_each(|x| found |= x.drops(&diags));
        if !found && diags.iter().any(Diag::is_error) {
            plans.iter_mut().flat_map(|x| &mut x.clauses).for_each(|c| c.gone = true);
        } else if !found {
            break;
        }
    }
    plans.iter().flat_map(|x| x.probes(p)).collect()
}
