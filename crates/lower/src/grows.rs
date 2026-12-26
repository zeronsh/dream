use crate::cx::{Cx, OwnHeap, Returning};
use crate::fx::Fx;
use crate::notes::Question;
use crate::turns::{Owns, bound_in, never_ends, turn_of, within};
use dream_base::{Diag, Span};
use dream_borrow::{Homes, Leaving};
use dream_thir::*;

const GROWS: &str = "GROWS";
const STAYS: &str = "what the turns of this loop drop stays until the program ends";

#[derive(Default, PartialEq)]
pub(crate) struct Drops {
    values: Vec<Ty>,
    calls: Vec<(DefId, Tys)>,
}

pub fn is_growth(d: &Diag) -> bool {
    d.code == GROWS
}

pub fn told(all: Vec<Diag>) -> Vec<Diag> {
    let more = all.iter().filter(|d| d.msg == STAYS).count().saturating_sub(1);
    let mut is_first = true;
    let shown = all.into_iter().filter(|d| !is_growth(d) && (d.msg != STAYS || std::mem::take(&mut is_first)));
    let counted = |d: Diag| match more {
        1.. if d.msg == STAYS => d.note(format!("{more} more loop{} of this program {} the same", if more == 1 { "" } else { "s" }, if more == 1 { "does" } else { "do" })),
        _ => d,
    };
    shown.map(counted).collect()
}

impl Cx<'_> {
    fn may_own(&self, t: Ty) -> bool {
        t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE) || self.owns(t) != Owns::Nothing
    }
    pub(crate) fn goes_back_alone(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        if self.owns(t) == Owns::Nothing || open.contains(&t) {
            return false;
        }
        match t.kind() {
            TyKind::Any(_) | TyKind::Fn(_) => true,
            TyKind::Array(x, _) => self.goes_back_alone(x, open),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.goes_back_alone(*t, open)),
            TyKind::Adt(d, args) => {
                let lang = &self.lang;
                if [lang.string, lang.vec, lang.map, lang.deque, lang.boxed].contains(&d) || self.p.gives_back.contains_key(&d) {
                    return true;
                }
                let Some(a) = self.p.adts.get(&d).filter(|a| !a.linear && !self.is_a_handle_of_its_own(d, t)) else { return false };
                open.push(t);
                a.variants.iter().flat_map(|v| &v.fields).any(|f| self.goes_back_alone(self.mono(f.ty, args), open))
            }
            _ => false,
        }
    }
    fn drops_in(&self, d: DefId, b: &Body, part: Option<ExprId>) -> Drops {
        let mut found = Drops::default();
        let mut nodes = vec![];
        match part {
            Some(e) => within(b, e, &mut |x| nodes.push(x)),
            None => nodes.extend(b.exprs.ids()),
        }
        let bound = part.map(|e| bound_in(b, e));
        let is_let_go = |l: &LocalId| matches!(b.locals[*l].kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && self.may_own(b.locals[*l].ty);
        let locals: Vec<LocalId> = b.locals.ids().filter(|l| bound.as_ref().is_none_or(|all| all.contains(l.0 as usize)) && is_let_go(l)).collect();
        let runs = |e: &ExprId| matches!(b.exprs[*e].kind, ExprKind::Call { callee: Callee::Fn { .. } | Callee::Trait { .. }, .. } | ExprKind::Assign { .. });
        if locals.is_empty() && !nodes.iter().any(runs) {
            return found;
        }
        let homes = self.homes(d);
        let Some(homes) = homes.as_ref() else { return found };
        let info = self.info(d);
        found.values.extend(locals.into_iter().filter(|l| homes.dies(*l)).map(|l| b.locals[l].ty));
        let is_ours = |x: ExprId, homes: &Homes| x.is_some() && self.may_own(b.exprs[x].ty) && homes.is_ours(x);
        for e in nodes {
            let mut ended = vec![];
            match b.exprs[e].kind {
                ExprKind::Assign { place, .. } if self.may_own(b.exprs[place].ty) && homes.is_ours(e) => found.values.push(b.exprs[place].ty),
                ExprKind::Match { scrut, .. } | ExprKind::Is(scrut, ..) => ended.push(scrut),
                ExprKind::For { iter, .. } => ended.push(iter),
                ExprKind::Call { callee: Callee::Fn { def, args, .. } | Callee::Trait { method: def, args, .. }, args: given, .. } => {
                    if self.roles.freeing.contains_key(&def) {
                        found.values.extend(args.iter().copied().filter(|t| self.may_own(*t) && is_ours(b.args[given][0].value, homes)));
                    } else if !found.calls.contains(&(def, args)) {
                        found.calls.push((def, args));
                    }
                }
                ExprKind::Block { stmts, .. } => {
                    for s in &b.stmts[stmts] {
                        match s.kind {
                            StmtKind::Expr(x) => ended.push(x),
                            StmtKind::Let { init, pat, .. } if !matches!(b.pats[pat].kind, PatKind::Bind { .. }) => ended.push(init),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
            if info.loose.contains_key(&e) || info.loose_whole.contains_key(&e) {
                ended.push(e);
            }
            ended.extend(info.held.get(&e).into_iter().flatten().map(|h| h.value));
            found.values.extend(ended.into_iter().filter(|x| is_ours(*x, homes)).map(|x| b.exprs[x].ty));
        }
        found.values.sort_unstable();
        found.values.dedup();
        found
    }
    pub(crate) fn find_what_it_drops(&self, d: DefId) -> Drops {
        self.p.changeable.note(d);
        let allocates = |s: &FnSig| s.needs.iter().any(|n| self.is_alloc(*n));
        match self.bodies.body(d).filter(|b| b.value.0.is_some() && self.p.fns.get(&d).is_some_and(allocates) && !crate::scan::is_by_hand(b)) {
            Some(b) if !self.p.frees_by_hand(d) && !self.roles.manages.contains(&d) => self.drops_in(d, b, None),
            _ => Drops::default(),
        }
    }
    pub(crate) fn finds_it_drops(&self, d: DefId, args: Tys) -> bool {
        let mut seen = vec![(d, args)];
        let mut at = 0;
        while let Some((d, args)) = seen.get(at).copied() {
            at += 1;
            let found = self.what_it_drops(d);
            if found.values.is_empty() && found.calls.is_empty() || self.is_so(Question::CleansUp(d)) {
                continue;
            }
            if found.values.iter().any(|t| self.goes_back_alone(self.mono(*t, args), &mut vec![])) {
                return true;
            }
            for (callee, given) in &found.calls {
                let given = intern_tys(&given.iter().map(|t| self.mono(*t, args)).collect::<Vec<_>>());
                let Some(next) = self.runs_in_place_of(*callee, given) else { continue };
                if !seen.contains(&next) {
                    seen.push(next);
                }
            }
        }
        false
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn runs_again_and_again(&self, e: ExprId) -> bool {
        self.is_turn_of_a_loop(e) || self.body().closures.iter().any(|c| c.body == e && c.kind != FnKind::Once)
    }
    pub fn note_growth(&mut self, e: ExprId) {
        let (cx, def, b) = (self.cx, self.frames[self.fr].def, self.body());
        if cx.opts.returning == Returning::Never || cx.is_child || cx.opts.tests || cx.lang.heap.is_none() || cx.p.is_std(def) || cx.p.defs[def].span.is_made() || !self.runs_again_and_again(e) {
            return;
        }
        let Some(record) = self.env_type(cx.alloc_service()) else { return };
        if !cx.is_own_arena(record) && !(cx.opts.heap == OwnHeap::Always && cx.is_heap(record)) || crate::scan::is_by_hand(b) || cx.p.frees_by_hand(def) || !self.drops_something(def, e) {
            return;
        }
        let goes_back = cx.ends_with(def, e, Leaving::Anyhow) && (self.turn_in(e, true).is_some() || !self.leaves_garbage(e, true));
        if goes_back {
            return;
        }
        let by = cx.who_keeps();
        if by.is_none() && cx.opts.heap != OwnHeap::Never {
            crate::told::tell(Diag::warning(GROWS, Span::NONE, ""));
        }
        if cx.is_own_arena(record) && self.is_turn_of_a_loop(e) && (by.is_some() || never_ends(b, e)) {
            self.warn_of_growth(def, e, by);
        }
    }
    fn warn_of_growth(&mut self, def: DefId, e: ExprId, by: Option<DefId>) {
        let (cx, b) = (self.cx, self.body());
        let (at, is_endless) = (b.exprs.iter_enumerated().find(|(_, x)| turn_of(x.kind) == Some(e)).map_or(b.exprs[e].span, |(_, x)| x.span), never_ends(b, e));
        let head = Span::new(at.lo, b.exprs[e].span.lo.max(at.lo + 1));
        let what = if is_endless { "this loop never ends and what its turns allocate stays: `provide Alloc = Heap {}` before it gives back what is dropped or replaced" } else { STAYS };
        let why = cx.keeps_a_part(def, e, b).map_or("something from outside may keep a part of it".to_string(), |n| format!("`{n}` keeps a part of it"));
        let mut d = Diag::warning("W0524", head, what).note(format!("an `Arena` gives the memory of a turn back when nothing outlives it, but {why}"));
        if let Some(by) = by {
            d = d.note(format!("`main` has an `Arena` and not a `Heap` because `{}` hands on an address that may be kept: if nobody keeps it, `provide Alloc = Heap {{}}` gives back what is dropped", cx.p.path(by)));
        }
        crate::told::tell(d.note("`provide Alloc = Arena {}` around a part of the turn that keeps nothing is the cheaper remedy"));
    }
    fn drops_something(&mut self, def: DefId, e: ExprId) -> bool {
        let found = self.cx.drops_in(def, self.body(), Some(e));
        for t in found.values {
            let t = self.mono(t);
            if self.cx.goes_back_alone(t, &mut vec![]) {
                return true;
            }
        }
        found.calls.into_iter().any(|(d, args)| {
            let args = self.mono_list(args);
            self.cx.runs_in_place_of(d, args).is_some_and(|(d, args)| self.cx.is_so(Question::Drops(d, args)))
        })
    }
}
