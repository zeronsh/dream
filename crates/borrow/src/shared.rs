use crate::check::{Checker, NOT_A_PARAM, Operand};
use crate::flow::{Builder, DEEP, OWNED, PLACE, TOP};
use crate::props::{self, Props};
use crate::refs::Region;
use crate::sets::Set;
use crate::state::Val;
use crate::token::Token;
use dream_base::{Span, sym};
use dream_thir::*;

#[derive(Default)]
pub struct Reached {
    pub locals: Vec<u32>,
    pub params: Vec<LocalId>,
    pub passed: Vec<u32>,
}

impl<'a> Checker<'a> {
    pub fn is_shared(&mut self, t: Ty) -> bool {
        self.props(t) & props::SHARED != 0
    }

    pub fn known_when_shared(&mut self, t: Ty) -> Val {
        self.known_to_cells(t, true)
    }
    pub fn known_to_cells(&mut self, t: Ty, only_what_may_leave: bool) -> Val {
        let mut v = Val::NONE;
        let mut params = vec![];
        for (r, run) in self.runs.iter().enumerate() {
            let c = &self.b.closures[run.closure];
            params.extend(c.params.iter().map(|q| (q.local, c.ret, Some(r))));
        }
        let ret = self.sig.map_or(Ty::UNIT, |s| s.ret);
        params.extend(self.b.params.iter().filter(|l| self.params[l.0 as usize] != NOT_A_PARAM).map(|l| (*l, ret, None)));
        for (l, ret, run) in params {
            let leaves = self.is_shared(ret);
            if leaves && run.is_some() {
                continue;
            }
            let k = self.props(self.b.locals[l].ty);
            let is_callback = run.is_none() && self.is_callback(self.b.locals[l].ty);
            for (slot, bit) in [(OWNED, props::O), (TOP, props::V0), (DEEP, props::V1), (PLACE, props::SLOTS)] {
                if k & bit == 0 || is_callback && matches!(slot, TOP | PLACE) {
                    continue;
                }
                let t = self.token(Token::Param { local: l, slot: slot as u8 });
                let mask = self.flow.map_or(0, |f| f.result[if slot == OWNED { OWNED } else { DEEP }]);
                if leaves && only_what_may_leave && self.first_forbidden(t, mask, false).is_some() {
                    continue;
                }
                match slot {
                    OWNED => v.owned = self.union(v.owned, t),
                    _ if is_callback => {
                        v.owned = self.union(v.owned, t);
                        v.deep = self.union(v.deep, t);
                    }
                    _ => v.deep = self.union(v.deep, t),
                }
            }
        }
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let mut memory = vec![Token::Caller { alloc: true }];
        let needs = self.sig.map_or(&[][..], |s| &s.needs);
        if needs.iter().any(|s| self.lends_own_memory(*s)) {
            memory.push(Token::Caller { alloc: false });
        }
        memory.extend(self.provides.iter().filter(|(s, _)| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc)).map(|(_, h)| Token::Region { handler: *h }));
        let leaves = self.is_shared(ret);
        let other = self.token(Token::Caller { alloc: false });
        for t in memory {
            let t = self.token(t);
            let allowed = |c: &mut Self, slot: usize| !leaves || !only_what_may_leave || c.first_forbidden(t, c.flow.map_or(0, |f| f.result[slot]), false).is_none();
            let is_owner = t != other || needs.iter().any(|s| Builder { p: self.p, props: &mut self.s.props }.lends_owners(*s));
            if is_owner && allowed(self, OWNED) {
                v.owned = self.union(v.owned, t);
            }
            if allowed(self, DEEP) {
                v.deep = self.union(v.deep, t);
            }
        }
        if self.props(t) & props::CHANNELS == 0 {
            v.owned = Set::EMPTY;
        }
        self.mask(v, t)
    }

    fn lends_own_memory(&mut self, service: Ty) -> bool {
        let mut builder = Builder { p: self.p, props: &mut self.s.props };
        !builder.hands_back(service) && builder.lends_views(service)
    }
    fn only_refers(&mut self, l: LocalId) -> bool {
        matches!(self.b.locals[l].kind, LocalKind::Borrow | LocalKind::MutBorrow) || self.props(self.b.locals[l].ty) & props::O == 0
    }
    fn reach_shared(&mut self, from: Set, out: &mut Reached) {
        let mut work = self.s.sets.get(from).to_vec();
        while let Some(t) = work.pop() {
            let (root, is_param) = match self.s.tokens.all[t as usize] {
                Token::Loan { root, .. } => (root, self.is_body_local(root) && matches!(self.b.locals[LocalId(root)].kind, LocalKind::Param(Mode::Read | Mode::Mut))),
                Token::Param { local, .. } => (local.0, true),
                _ => continue,
            };
            self.reach_root(root, is_param, out, &mut work);
        }
    }
    fn reach_root(&mut self, root: u32, is_param: bool, out: &mut Reached, work: &mut Vec<u32>) {
        if !self.is_body_local(root) {
            if !out.locals.contains(&root) {
                out.locals.push(root);
            }
            return;
        }
        let l = LocalId(root);
        if !self.is_shared(self.b.locals[l].ty) {
            return;
        }
        if is_param {
            if !out.params.contains(&l) {
                out.params.push(l);
            }
        } else if !out.locals.contains(&root) && !out.passed.contains(&root) {
            if self.only_refers(l) {
                out.passed.push(root);
            } else {
                out.locals.push(root);
            }
            let c = self.s.state.cells[root as usize];
            let behind = c.val.all(&mut self.s.sets);
            let behind = self.union(behind, c.place);
            work.extend_from_slice(self.s.sets.get(behind));
        }
    }

    pub fn reached_by(&mut self, op: &Operand) -> Reached {
        let mut found = Reached::default();
        let held = op.val.all(&mut self.s.sets);
        self.reach_shared(held, &mut found);
        if let (Some(pl), Mode::Read | Mode::Mut) = (op.place, op.mode) {
            self.reach_shared(pl.lent, &mut found);
            let is_param = self.is_body_local(pl.root) && matches!(self.b.locals[LocalId(pl.root)].kind, LocalKind::Param(Mode::Read | Mode::Mut));
            let mut work = vec![];
            if pl.root != crate::token::NOWHERE {
                self.reach_root(pl.root, is_param, &mut found, &mut work);
            }
            let more = work.iter().fold(Set::EMPTY, |s, t| {
                let t = self.s.sets.one(*t);
                self.union(s, t)
            });
            self.reach_shared(more, &mut found);
        }
        found
    }
    pub fn hands_owners(&mut self, t: Ty) -> bool {
        let k = self.props(t);
        let content = storable(self.p, self.props_for(t), t);
        k & props::CHANNELS != 0 && (content == t || self.props(content) & props::O != 0)
    }
    pub fn known_through(&mut self, from: Val, v: Val) -> Val {
        let kept = from.all(&mut self.s.sets);
        let kept = self.regions(kept);
        Val { owned: self.union(v.owned, kept), home: self.union(v.home, from.home), ..v }
    }
    pub fn known_to_asker(&mut self, given: &[ClosureId], t: Ty) -> Val {
        let mut v = Val::NONE;
        for c in given {
            let closure = &self.b.closures[*c];
            for cap in &closure.captures {
                let l = cap.local;
                if self.is_callback(self.b.locals[l].ty) {
                    let c = self.s.state.cells[l.0 as usize];
                    v = self.known_through(c.val, v);
                    continue;
                }
                if !self.is_shared(self.b.locals[l].ty) {
                    continue;
                }
                let mut found = Reached::default();
                let c = self.s.state.cells[l.0 as usize];
                let behind = c.val.all(&mut self.s.sets);
                let behind = self.union(behind, c.place);
                self.reach_shared(behind, &mut found);
                let roots = found.locals.into_iter().chain(found.params.into_iter().map(|l| l.0)).chain((!self.only_refers(l)).then_some(l.0));
                for r in roots.collect::<Vec<_>>() {
                    if !self.is_body_local(r) || !self.hands_owners(self.b.locals[LocalId(r)].ty) {
                        continue;
                    }
                    let c = self.s.state.cells[r as usize];
                    v = self.known_through(c.val, v);
                }
            }
            let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
            for s in &closure.needs {
                if matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc) {
                    let own = self.alloc_region();
                    v.owned = self.union(v.owned, own);
                } else if !(Builder { p: self.p, props: &mut self.s.props }).hands_back(*s) {
                    let known = self.known_when_shared(t);
                    let views = self.service_views(*s);
                    v = self.join(v, known);
                    v.owned = self.union(v.owned, views);
                    v.home = self.union(v.home, views);
                }
            }
        }
        if v.home.is_empty() {
            v.home = self.alloc_region();
        }
        v.deep = v.owned;
        v
    }
    pub fn sharing(&mut self, op: &Operand) -> Vec<u32> {
        let found = self.reached_by(op);
        found.locals.into_iter().chain(found.passed).chain(found.params.into_iter().map(|l| l.0)).filter(|r| self.is_body_local(*r)).collect()
    }

    pub fn check_provided_sharing(&mut self, service: Ty, value: ExprId, val: Val) {
        if !self.reach || self.props(self.ty(value)) & props::CHANNELS == 0 {
            return;
        }
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let mut stored = Set::EMPTY;
        for used in self.captured_services(service, self.ty(value)) {
            let lent = if matches!(used.kind(), TyKind::Service(d, _) if Some(d) == alloc) {
                self.alloc_region()
            } else if self.lends_own_memory(used) {
                self.service_views(used)
            } else {
                continue;
            };
            stored = self.union(stored, lent);
        }
        self.hold(val, value);
        let v = Val { owned: stored, top: stored, deep: stored, home: Set::EMPTY };
        self.share(self.pending.len() - 1, v, self.span(value));
        self.pending.pop();
    }

    pub fn share(&mut self, operand: usize, v: Val, span: Span) {
        let op = self.pending[operand];
        if !self.reach || v.is_none() || op.poison != 0 {
            return;
        }
        self.shown.fills_cells = true;
        if self.props(op.ty) & props::REFS != 0 && !self.link(&op, v, span) || self.props(op.ty) & props::CHANNELS == 0 {
            return;
        }
        let found = self.reached_by(&op);
        if found.locals.is_empty() && found.params.is_empty() {
            let given = self.accepted(v, op.ty);
            let given = self.views_of_the_caller(given);
            let held = op.val.all(&mut self.s.sets);
            if let Some(token) = self.never_expected(op.ty, given, held, held) {
                return self.report_never_expected(token, op.ty, span);
            }
        }
        self.share_with(found, op.ty, v, span);
    }
    pub fn puts_in(&mut self, op: &Operand, v: Val, span: Span) -> bool {
        let known = self.diags.len();
        self.shown.fills_cells = true;
        if self.props(op.ty) & (props::REFS | props::GENERIC) != 0 && !self.link(op, v, span) {
            return false;
        }
        if self.props(op.ty) & props::CHANNELS != 0 {
            let found = self.reached_by(op);
            self.share_with(found, op.ty, v, span);
        }
        self.diags.len() == known
    }
    pub fn share_behind(&mut self, operand: usize, v: Val, span: Span) {
        let op = self.pending[operand];
        if !self.reach || v.is_none() || op.poison != 0 || self.diags.iter().any(|d| d.span == span) {
            return;
        }
        self.shown.fills_cells = true;
        let mut found = Reached::default();
        let held = op.val.all(&mut self.s.sets);
        self.reach_shared(held, &mut found);
        self.share_with(found, op.ty, v, span);
    }
    fn share_with(&mut self, found: Reached, t: Ty, v: Val, span: Span) {
        for l in found.params {
            let of = self.b.locals[l].ty;
            let given = self.accepted(v, of);
            let known = self.diags.len();
            if !self.is_seen_as_a_cell(l, given, true, span) {
                return;
            }
            self.check_param_store(l, given, span);
            if self.diags.len() > known {
                return;
            }
        }
        if !found.locals.is_empty() {
            self.check_outlives_sharing(&found.locals, t, v, span);
        }
    }
    fn props_in_cells(&mut self, t: Ty) -> u32 {
        if !self.is_shared(t) {
            return self.props(t);
        }
        let kept = storable(self.p, self.props_for(t), t);
        if kept == content(t) {
            return self.props(t);
        }
        let k = self.props(kept);
        k | if k & (props::V0 | props::V1) != 0 { props::V1 } else { 0 }
    }
    pub fn accepted(&mut self, v: Val, t: Ty) -> Val {
        let k = self.props_in_cells(t);
        let views = v.views(&mut self.s.sets);
        let keep = |s: Set, bits: u32| if k & bits != 0 { s } else { Set::EMPTY };
        let deep = keep(views, props::V1);
        Val { owned: keep(v.owned, props::O | props::VIEWS_OWNED), top: deep, deep, home: Set::EMPTY }
    }
    fn views_of_the_caller(&mut self, v: Val) -> Set {
        let views = v.views(&mut self.s.sets);
        let tokens = &self.s.tokens;
        self.s.sets.filter(views, |t| match tokens.all[t as usize] {
            Token::Param { slot, .. } => slot as usize != OWNED,
            Token::Caller { alloc } => alloc,
            _ => false,
        })
    }
    pub fn only_of_params(&mut self, views: Set) -> Set {
        let tokens = &self.s.tokens;
        self.s.sets.filter(views, |t| matches!(tokens.all[t as usize], Token::Param { .. }))
    }
    pub fn are_of_params(&self, homes: Set) -> bool {
        self.s.sets.get(homes).iter().all(|h| matches!(self.s.tokens.all[*h as usize], Token::Param { .. }))
    }
    pub fn never_expected(&mut self, t: Ty, given: Set, held: Set, homes: Set) -> Option<u32> {
        let homes = if homes.is_empty() { held } else { homes };
        let of_params = (!homes.is_empty() || self.p.is_trusted(self.def)) && self.are_of_params(homes);
        if !self.diags.is_empty() || of_params {
            return None;
        }
        let all = self.known_to_cells(t, false).all(&mut self.s.sets);
        let all = self.that_cells_may_keep(homes, all);
        let sets = &self.s.sets;
        sets.get(given).iter().copied().find(|t| sets.get(all).contains(t) && !sets.get(held).contains(t))
    }
    pub fn report_never_expected(&mut self, token: u32, t: Ty, span: Span) {
        let known = self.known_when_shared(t).all(&mut self.s.sets);
        if !self.s.sets.get(known).contains(&token) {
            self.report_unlisted(Origin::RESULT, token, span);
        }
        if self.diags.is_empty() {
            match self.props(t) & props::CHANNELS {
                0 => self.report_link(token, t, span),
                _ => self.report_shared_store(token, t, span),
            }
        }
    }
    fn check_outlives_sharing(&mut self, roots: &[u32], t: Ty, v: Val, span: Span) {
        let mut holders = vec![];
        for r in roots {
            if self.is_body_local(*r) {
                let c = self.s.state.cells[*r as usize];
                holders.push((c.val.all(&mut self.s.sets), self.b.locals[LocalId(*r)].ty));
            }
        }
        let locals = holders.len();
        for i in 0..self.holders.len() {
            let h = self.holders[i];
            if self.is_body_local(h) {
                let c = self.s.state.cells[h as usize];
                let all = c.val.all(&mut self.s.sets);
                holders.push((self.union(all, c.place), self.b.locals[LocalId(h)].ty));
            }
        }
        for op in self.pending.clone() {
            holders.push((op.val.all(&mut self.s.sets), op.ty));
        }
        for (i, (known, holder)) in holders.into_iter().enumerate() {
            let first = i < locals;
            if first && known.is_empty() {
                continue;
            }
            let aliases = |c: &Self| c.s.sets.get(known).iter().any(|t| matches!(c.s.tokens.all[*t as usize], Token::Loan { root, .. } if roots.contains(&root)));
            if !first && (!aliases(self) || self.props(holder) & (props::SHARED | props::CONFINED) == 0 && !matches!(holder.kind(), TyKind::Closure(..))) {
                continue;
            }
            let accepted = self.accepted(v, if first { holder } else { t });
            let given = accepted.all(&mut self.s.sets);
            let tokens = &self.s.tokens;
            let kept = self.s.sets.get(known);
            let of_caller = |t: &u32| self.region_of(*t) == Region::Caller;
            let is_kept = |t: &u32| kept.contains(t) || of_caller(t) && kept.iter().any(of_caller);
            let late = self.s.sets.get(given).iter().copied().find(|t| matches!(tokens.all[*t as usize], Token::Loan { .. }) || !is_kept(t));
            if let Some(token) = late {
                return self.report_shared_store(token, t, span);
            }
            let given = self.views_of_the_caller(accepted);
            if first && let Some(token) = self.never_expected(t, given, known, known) {
                return self.report_never_expected(token, t, span);
            }
        }
    }
}

pub fn reaches_io(p: &Program, sig: &FnSig) -> bool {
    let io = p.lang.items.get(&sym::IO).copied();
    let plain_self = sig.has_self && sig.params.first().is_some_and(|q| q.mode == Mode::Read);
    plain_self && sig.needs.iter().any(|s| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == io))
}
pub fn may_reach_channels(p: &Program, trait_: DefId) -> bool {
    let mut seen = vec![trait_];
    let mut next = 0;
    while next < seen.len() {
        let Some(t) = p.traits.get(&seen[next]) else { return false };
        if t.methods.iter().filter_map(|m| p.fns.get(&m.1)).any(|sig| reaches_io(p, sig)) {
            return true;
        }
        let supers = t.supers.iter().map(|s| s.def).filter(|s| !seen.contains(s)).collect::<Vec<_>>();
        seen.extend(supers);
        next += 1;
    }
    false
}
pub fn may_hold_channels(p: &Program, env: &[Bound], t: Ty) -> bool {
    if let TyKind::Any(any) = t.kind() {
        return dream_sema::any::parts(any).any(|(d, _)| may_reach_channels(p, d));
    }
    matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. }) && (env.iter().any(|b| b.ty == t && may_reach_channels(p, b.trait_.def)) || dream_sema::resolve::promised(p, t).any(|b| may_reach_channels(p, b.def)))
}

pub fn content(t: Ty) -> Ty {
    match t.kind() {
        TyKind::View(x) | TyKind::Slice(x) | TyKind::MutRef(x) => content(x),
        _ => t,
    }
}
pub fn storable(p: &Program, props: &mut Props, t: Ty) -> Ty {
    let mut parts = vec![];
    if !gather_content(p, props, t, 0, &mut parts) {
        return content(t);
    }
    Ty::tuple(&parts)
}
fn gather_content(p: &Program, props: &mut Props, t: Ty, depth: u32, parts: &mut Vec<Ty>) -> bool {
    if props.of(p, t) & props::SHARED == 0 {
        return true;
    }
    match t.kind() {
        TyKind::View(x) | TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::Array(x, _) => gather_content(p, props, x, depth, parts),
        TyKind::Tuple(ts) => ts.iter().all(|x| gather_content(p, props, *x, depth, parts)),
        TyKind::Adt(d, args) if p.defs[d].sealed && !args.is_empty() && props.of(p, Ty::adt(d, &vec![Ty::UNIT; args.len()])) & (props::V1 | props::VIEWS_OWNED) == 0 => {
            parts.extend_from_slice(args);
            args.iter().all(|x| gather_content(p, props, *x, depth, parts))
        }
        TyKind::Adt(d, args) if depth < 8 && !p.defs[d].sealed => p.adts[&d].variants.iter().flat_map(|v| &v.fields).all(|f| gather_content(p, props, f.ty.subst(args), depth + 1, parts)),
        _ => false,
    }
}
