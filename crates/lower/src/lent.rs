use crate::cx::Cx;
use crate::scan::{EnvSource, GivenAlloc};
use crate::fx::{EnvNode, Fx, NO_ENV};
use crate::notes::Question;
use dream_borrow::Homes;
use dream_sema::{any, resolve};
use dream_thir::reads::{Read, note};
use dream_thir::*;

pub const MADE_WITH_THIS_ALLOC: Ty = Ty::NEVER;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lends {
    Nothing,
    Near,
    Made,
    Here,
    Of(u32),
    Behind(Option<u32>),
}

#[derive(Default, PartialEq)]
pub(crate) struct LetGo {
    values: Vec<Ty>,
    iterators: Vec<Ty>,
    calls: Vec<(DefId, Tys)>,
}

pub(crate) fn called(generics: Option<&Generics>, t: Ty) -> Option<Ty> {
    let TyKind::Param(k, _) = t.erase_views().kind() else { return None };
    if let GenericKind::Implicit(b) = generics?.params.get(k as usize)?.kind { Some(b) } else { None }
}

impl Cx<'_> {
    pub fn alloc_service(&self) -> Ty {
        Ty::new(TyKind::Service(self.lang.alloc, &[]))
    }
    pub fn is_lent_an_alloc(&self, d: DefId, args: Tys) -> bool {
        let Some(sig) = self.p.fns.get(&d) else { return false };
        let declared = self.generic_count(d) + sig.needs.len();
        if args.len() <= declared {
            return false;
        }
        if self.has_its_own_alloc(d) { self.is_marked(d, args) } else { self.has_one_record_more(d, args, || self.declared_needs(d, args).len()) }
    }
    pub fn has_its_own_alloc(&self, d: DefId) -> bool {
        self.p.fns.get(&d).is_some_and(|s| s.needs.iter().any(|n| self.is_alloc(*n)))
    }
    fn is_marked(&self, d: DefId, args: Tys) -> bool {
        args.contains(&MADE_WITH_THIS_ALLOC) && args.get(self.generic_count(d) + self.declared_needs(d, args).len()) == Some(&MADE_WITH_THIS_ALLOC)
    }
    pub fn count_of_handlers(&self, d: DefId, args: Tys) -> usize {
        self.needs(d, args).len() + self.is_marked(d, args) as usize
    }
    fn has_one_record_more(&self, d: DefId, args: Tys, declared: impl FnOnce() -> usize) -> bool {
        args.len() == self.generic_count(d) + declared() + 1 && self.takes_single_values_back(args[args.len() - 1])
    }
    pub fn needs(&self, d: DefId, args: Tys) -> Vec<Ty> {
        let mut out = self.declared_needs(d, args);
        if args.len() > out.len() && self.p.fns.contains_key(&d) && !self.has_its_own_alloc(d) && self.has_one_record_more(d, args, || out.len()) {
            out.push(self.alloc_service());
        }
        out
    }
    pub fn asks_whose_it_ends(&self, d: DefId) -> bool {
        self.p.is_std(d) && !self.info(d).ends_by_hand.is_empty() && self.p.sig(d).params.iter().any(|q| q.mode != Mode::Read && q.ty.has(flags::PARAM)) && self.has_its_own_alloc(d) && !self.roles.manages.contains(&d)
    }
    fn can_be_lent_an_alloc(&self, d: DefId, args: Tys) -> bool {
        let p = self.p;
        p.changeable.note(d);
        let Some(sig) = p.fns.get(&d) else { return false };
        let is_plain = sig.flavor == FnFlavor::Normal && sig.intrinsic.is_none() && sig.c.is_none() && !self.returns_a_closure_with_a_lent_alloc(d);
        if !is_plain || p.is_main(d) || args.len() != self.generic_count(d) {
            return false;
        }
        let has_none = !self.has_its_own_alloc(d);
        let takes_over = |q: &Param| {
            let t = self.mono(q.ty, args);
            if matches!(t.kind(), TyKind::Opaque(..)) { self.may_have_to_end(t) } else { self.owns_in_place(t) }
        };
        let is_given_memory = self.is_given_memory_by_callbacks(sig, args, has_none) || sig.params.iter().any(|q| q.mode != Mode::Read && (has_none || q.ty.has(flags::PARAM)) && takes_over(q)) || has_none && sig.params.iter().any(|q| q.mode == Mode::Read && self.hands_memory_out(self.mono(q.ty, args)));
        if !is_given_memory {
            return false;
        }
        if p.services.contains_key(&p.defs[d].parent) || self.roles.manages.contains(&d) || p.frees_by_hand(d) || self.shared.laws.lawful(d) {
            return false;
        }
        self.bodies.body(d).is_some_and(|b| b.value.0.is_some()) && (self.info(d).plain || self.roles.empties_by_and_by.contains(&d) || self.asks_whose_it_ends(d)) && !self.face(d).jumps
    }
    pub(crate) fn hands_memory_out(&self, t: Ty) -> bool {
        let t = t.erase_views();
        matches!(t.kind(), TyKind::Adt(..) | TyKind::Tuple(..) | TyKind::Array(..) | TyKind::Slice(..)) && self.turns.hands_out(t)
    }
    fn is_given_memory_by_callbacks(&self, sig: &FnSig, args: Tys, whatever: bool) -> bool {
        let gives_what_is_open = |t: Ty| matches!(t.erase_views().kind(), TyKind::Fn(f) if f.ret.has(flags::PARAM) || f.fails.iter().any(|t| t.has(flags::PARAM)));
        sig.params.iter().map(|q| called(Some(&sig.generics), q.ty).unwrap_or(q.ty)).any(|t| (whatever || gives_what_is_open(t)) && self.gives_memory(self.mono(t, args)))
    }
    pub fn takes_memory_over(&self, params: &[(Mode, Ty)], needs: &[Ty]) -> bool {
        params.iter().any(|(m, t)| *m == Mode::Move && self.owns_in_place(*t)) && !needs.iter().any(|n| self.is_alloc(*n))
    }
    pub fn is_taken_behind(&self, d: DefId, args: Tys) -> bool {
        any::dispatches(self.p, d, args) && args.len() == self.generic_count(d) + self.declared_needs(d, args).len() && {
            let sig = self.p.sig(d);
            let params: Vec<(Mode, Ty)> = sig.params.iter().filter(|q| q.mode == Mode::Move).map(|q| (q.mode, self.mono(q.ty, args))).collect();
            self.takes_memory_over(&params, &sig.needs)
        }
    }
    pub fn lets_go(&self, d: DefId, args: Tys) -> bool {
        self.is_so(Question::LetsGo(d, args))
    }
    pub(crate) fn finds_it_lets_go(&self, d: DefId, args: Tys) -> bool {
        if !self.can_be_lent_an_alloc(d, args) {
            return false;
        }
        if self.roles.empties_by_and_by.contains(&d) || self.may_never_start_with_what_it_got(d, args) {
            return true;
        }
        let mut seen = vec![(d, args)];
        let mut at = 0;
        while let Some((d, args)) = seen.get(at).copied() {
            at += 1;
            let found = self.what_it_lets_go(d);
            if found.values.iter().map(|t| self.mono(*t, args)).any(|t| self.owns_in_place(t) && !matches!(t.kind(), TyKind::Opaque(..)) && !self.holds_only_iterators_without_memory(t)) {
                return true;
            }
            if found.iterators.iter().map(|t| self.mono(*t, args)).any(|t| self.passes_over_what_owns(t) && self.may_have_to_end(t)) {
                return true;
            }
            for (callee, given) in &found.calls {
                let given = intern_tys(&given.iter().map(|t| self.mono(*t, args)).collect::<Vec<_>>());
                if self.is_taken_behind(*callee, given) {
                    return true;
                }
                let Some(next) = self.runs_in_place_of(*callee, given) else { continue };
                if !seen.contains(&next) && self.can_be_lent_an_alloc(next.0, next.1) {
                    seen.push(next);
                }
            }
        }
        false
    }
    fn returns_a_closure_with_a_lent_alloc(&self, d: DefId) -> bool {
        let is_one = |t: Ty| matches!(t.kind(), TyKind::Closure(of, id, _) if of == d && matches!(self.alloc_of_closure(d, id), Some(GivenAlloc { from: EnvSource::Lent, .. })));
        self.bodies.hidden(d).is_some_and(|t| t.any(&mut |t| is_one(t)))
    }
    fn may_never_start_with_what_it_got(&self, d: DefId, args: Tys) -> bool {
        self.is_generator(d) && self.p.sig(d).params.iter().any(|q| {
            let t = self.mono(q.ty, args);
            q.mode == Mode::Move && self.owns_in_place(t) && !matches!(t.kind(), TyKind::Opaque(..))
        })
    }
    fn passes_over_what_owns(&self, t: Ty) -> bool {
        let TyKind::Opaque(_, args) = t.kind() else { return false };
        args.iter().any(|t| match t.kind() {
            TyKind::Opaque(..) => self.passes_over_what_owns(*t),
            TyKind::Closure(..) => false,
            _ => self.owns_in_place(*t),
        })
    }
    pub(crate) fn runs_in_place_of(&self, callee: DefId, args: Tys) -> Option<(DefId, Tys)> {
        if !self.p.traits.contains_key(&self.p.defs[callee].parent) {
            return Some((callee, args));
        }
        note(Read::around(self.p.defs[callee].parent));
        if any::dispatches(self.p, callee, args) {
            return None;
        }
        let args = match args.first() {
            Some(t) if let TyKind::View(x) = t.kind() => intern_tys(&[&[x], &args[1..]].concat()),
            _ => args,
        };
        resolve::resolve_method(self.p, callee, args).or(Some((callee, args)))
    }
    fn may_let_go(&self, d: DefId, b: &Body) -> bool {
        let may_own = |t: Ty| self.may_own_memory(t);
        let owns = |e: ExprId| e.is_some() && may_own(b.exprs[e].ty);
        let gives = |e: ExprId| {
            let t = b.exprs[e].ty;
            self.gives_memory(called(self.p.fns.get(&d).map(|sig| &sig.generics), t).unwrap_or(t))
        };
        let is_let_go = |x: &Expr| match x.kind {
            ExprKind::Assign { place, .. } => owns(place),
            ExprKind::Catch { value, .. } | ExprKind::ElseFail { value, .. } => matches!(b.exprs[value].kind, ExprKind::Call { fails, .. } if may_own(fails)),
            ExprKind::Match { scrut, .. } | ExprKind::Is(scrut, ..) => owns(scrut),
            ExprKind::For { iter, .. } => owns(iter),
            ExprKind::Call { args, .. } => may_own(x.ty) || b.args[args].iter().any(|a| a.mode != Mode::Read && owns(a.value) || a.value.is_some() && gives(a.value)),
            _ => false,
        };
        b.locals.iter().any(|x| matches!(x.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && may_own(x.ty)) || b.exprs.iter().any(is_let_go) || b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Expr(x) if owns(x)))
    }
    pub(crate) fn find_what_it_lets_go(&self, d: DefId) -> LetGo {
        let mut found = LetGo::default();
        if self.asks_whose_it_ends(d) {
            found.values.extend(self.info(d).ends_by_hand.iter());
            return found;
        }
        if self.bodies.body(d).is_none_or(|b| !self.may_let_go(d, b)) {
            return found;
        }
        let homes = self.homes_with_a_lent_alloc(d);
        let known = if self.has_its_own_alloc(d) { self.homes(d) } else { Default::default() };
        let known = known.as_ref().as_ref();
        let (Some(b), Some(homes)) = (self.bodies.body(d), homes.as_ref()) else { return found };
        let info = self.info(d);
        let is_new = |is: &dyn Fn(&Homes) -> bool| is(homes) && !known.is_some_and(is);
        found.values.extend(b.locals.iter_enumerated().filter(|(l, x)| matches!(x.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && is_new(&|h| h.dies(*l))).map(|(_, x)| x.ty));
        let mut replaced = vec![];
        let mut ours = |x: ExprId| {
            if x.is_some() && is_new(&|h| h.is_ours(x)) {
                found.values.push(b.exprs[x].ty);
            }
        };
        for (e, x) in b.exprs.iter_enumerated() {
            match x.kind {
                ExprKind::Assign { place, .. } if is_new(&|h| h.is_ours(e)) => replaced.push(b.exprs[place].ty),
                ExprKind::Match { scrut, .. } => ours(scrut),
                ExprKind::Is(scrut, ..) => ours(scrut),
                ExprKind::For { iter, pat, source: IterSource::Generator | IterSource::Next { .. }, .. } => {
                    if is_new(&|h| h.is_ours(iter)) {
                        found.iterators.push(b.exprs[iter].ty);
                        replaced.push(b.pats[pat].ty);
                    }
                }
                ExprKind::For { iter, .. } => ours(iter),
                ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if self.roles.freeing.contains_key(&def) => ours(b.args[args][0].value),
                _ => {}
            }
        }
        for s in &b.stmts.raw {
            match s.kind {
                StmtKind::Expr(x) => ours(x),
                StmtKind::Let { init, pat, .. } if !matches!(b.pats[pat].kind, PatKind::Bind { .. }) => ours(init),
                _ => {}
            }
        }
        info.loose.keys().chain(info.loose_whole.keys()).for_each(|x| ours(*x));
        for (e, x) in b.exprs.iter_enumerated() {
            if let ExprKind::Call { callee: Callee::Fn { def, args, .. } | Callee::Trait { method: def, args, .. }, .. } = x.kind
                && is_new(&|h| h.may_lend_the_alloc(e))
                && !found.calls.contains(&(def, args))
            {
                found.calls.push((def, args));
            }
            if let ExprKind::Call { callee: Callee::Value(_) | Callee::Service { .. }, args, .. } = x.kind
                && is_new(&|h| h.may_lend_the_alloc(e))
            {
                found.values.extend(b.args[args].iter().filter(|a| a.mode == Mode::Move && a.value.is_some()).map(|a| b.exprs[a.value].ty));
            }
        }
        found.values.append(&mut replaced);
        found.values.extend(homes.caught().filter(|x| !known.is_some_and(|h| h.fails_with_ours(x.0))).map(|x| x.1));
        found.values.sort_unstable();
        found.values.dedup();
        found
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn lends_to_a_kept_closure(&mut self, call: ExprId) -> Option<EnvNode> {
        if !self.frees_by_itself() {
            return None;
        }
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref()?;
        let node = if homes.may_lend_the_alloc(call) { self.current_alloc().map(|_| self.env_find(self.cx.alloc_service()))? } else { self.envs[self.env_with(homes.lends_the_alloc_of(call)?)? as usize] };
        self.cx.takes_single_values_back(node.ty).then_some(node)
    }
    pub fn lends_its_alloc(&mut self, call: ExprId, def: DefId, args: Tys) -> Lends {
        let lends = self.lends_what_takes_back(call, def, args);
        if lends == Lends::Nothing && def == self.cx.lang.vec_into_iter && self.is_made_by_this_arena(call) { Lends::Made } else { lends }
    }
    fn is_made_by_this_arena(&self, call: ExprId) -> bool {
        let ExprKind::Call { args: given, .. } = self.kind(call) else { return false };
        self.current_alloc().is_some_and(|record| self.cx.is_arena(record))
            && !self.body().args[given].iter().any(|a| self.is_seen_by_a_pointer(a.value))
            && self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_lend_the_alloc(call))
    }
    fn lends_what_takes_back(&mut self, call: ExprId, def: DefId, args: Tys) -> Lends {
        let ExprKind::Call { args: given, .. } = self.kind(call) else { return Lends::Nothing };
        if self.cx.is_taken_behind(def, args) {
            let node = self.lends_to_a_kept_closure(call);
            if node.is_none() {
                self.tell_not_lent(call, def, false);
            }
            return Lends::Behind(node.map(|n| self.env_push(NO_ENV, n.service, n.ty, n.addr)));
        }
        let is_seen = |a: &Arg| a.mode != Mode::Read && self.is_seen_by_a_pointer(a.value);
        let is_seen = self.body().args[given].iter().any(is_seen);
        let keeps_it = is_seen || !self.frees_here();
        if keeps_it && self.frees_all() && self.cx.asks_whose_it_ends(def) && self.cx.lets_go(def, args) {
            return if self.homes_here().as_ref().as_ref().is_none_or(|h| h.may_lend_the_alloc(call)) { Lends::Here } else { Lends::Nothing };
        }
        if keeps_it {
            if (self.tells_leaks() || self.an_outer_alloc_takes_back()) && self.cx.lets_go(def, args) {
                return self.lends_an_outer_alloc(call, def, args, is_seen);
            }
            return Lends::Nothing;
        }
        if !self.cx.lets_go(def, args) {
            let is_near = self.cx.is_generator(def) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_lend_the_alloc(call));
            return if is_near { Lends::Near } else { Lends::Nothing };
        }
        if self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_lend_the_alloc(call)) { Lends::Here } else { self.lends_an_outer_alloc(call, def, args, is_seen) }
    }
    fn lends_an_outer_alloc(&mut self, call: ExprId, def: DefId, args: Tys, is_seen: bool) -> Lends {
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref();
        let env = homes.filter(|_| !is_seen).and_then(|h| h.lends_the_alloc_of(call)).and_then(|w| self.env_with(w));
        if env.is_some_and(|env| !self.cx.takes_single_values_back(self.envs[env as usize].ty)) {
            return Lends::Nothing;
        }
        if !self.an_outer_alloc_takes_back() {
            self.tell_not_lent(call, def, false);
            return Lends::Nothing;
        }
        if let Some(env) = env
            && self.frees_by_itself()
            && !self.cx.needs(def, args).iter().any(|n| self.cx.is_alloc(*n))
        {
            return Lends::Of(env);
        }
        self.tell_not_lent(call, def, homes.is_some_and(|h| h.may_lend_the_alloc(call)));
        Lends::Nothing
    }
}
