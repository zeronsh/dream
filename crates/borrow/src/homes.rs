use crate::check::{Checker, Operand};
use crate::flow::{self, Builder, Flow, Flows};
use crate::props;
use crate::sets::Set;
use crate::state::{Cell, Val};
use crate::token::{NOWHERE, Token};
use dream_base::{Span, sym};
use dream_thir::*;

impl<'a> Checker<'a> {
    pub fn grows(&mut self, t: Ty, mode: Mode) -> bool {
        let t = match (mode, t.kind()) {
            (Mode::Mut, TyKind::Slice(x)) => x,
            _ => t,
        };
        self.props(t) & props::GROWS != 0
    }
    fn shares_grown(&mut self, t: Ty) -> bool {
        if self.props(t) & (props::SHARED | props::GROWS) != props::SHARED | props::GROWS {
            return false;
        }
        let stored = crate::shared::storable(self.p, self.props_for(t), t);
        self.props(stored) & props::GROWS != 0
    }
    fn hands_grown(&mut self, t: Ty) -> bool {
        self.props(t) & props::HANDS != 0 || self.shares_grown(t)
    }
    fn home_of(&mut self, op: &Operand) -> Set {
        if op.mode != Mode::Read || !self.shares_grown(op.ty) {
            return op.val.home;
        }
        self.sharing(op).into_iter().fold(op.val.home, |all, r| {
            let home = self.s.state.cells[r as usize].val.home;
            self.union(all, home)
        })
    }
    pub fn rehome_shared(&mut self, op: &Operand, homes: Set, is_new: bool) {
        if homes.is_empty() || op.mode != Mode::Read && !self.passes_on(op.ty) || !self.shares_grown(op.ty) {
            return;
        }
        if op.mode == Mode::Move {
            if let Some(foreign) = self.unannounced(crate::token::NOWHERE, homes, op.val.home)
                && self.reach
                && is_new
            {
                self.report_foreign_letter(op, foreign);
            }
            return;
        }
        for r in self.sharing(op) {
            let known = self.s.state.cells[r as usize].val.home;
            if let Some(foreign) = self.unannounced(r, homes, known)
                && self.reach
                && is_new
                && op.poison == 0
            {
                return self.report_foreign_letter(op, foreign);
            }
            self.rehome(r, Set::EMPTY, homes, &mut vec![]);
        }
    }
    fn unannounced(&self, shared: u32, homes: Set, known: Set) -> Option<u32> {
        if known.is_empty() {
            return None;
        }
        let of_caller = |t: Token| matches!(t, Token::Param { .. } | Token::Caller { alloc: true });
        let is_param = self.b.params.contains(&LocalId(shared));
        let known = self.s.sets.get(known);
        let from_param = |t: &u32| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if self.b.params.contains(&local));
        let is_param = is_param || known.iter().all(from_param);
        self.s.sets.get(homes).iter().copied().find(|t| !known.contains(t) && !(is_param && of_caller(self.s.tokens.all[*t as usize])))
    }
    fn needs_alloc(&mut self, sig: Option<&FnSig>) -> bool {
        sig.is_some_and(|s| Builder { p: self.p, props: &mut self.s.props }.needs_alloc(s))
    }

    fn is_handed_over(&self, needs: &[Ty]) -> bool {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        needs.iter().any(|s| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc))
    }
    pub fn hands_alloc(&mut self, callee: Callee, sig: Option<&FnSig>) -> bool {
        self.needs_alloc(sig) || matches!(callee, Callee::Value(_)) && self.is_handed_over(self.handed_over(callee, sig))
    }
    fn handed_region(&mut self) -> Option<Set> {
        let run = self.runs.last()?;
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let handler = self.b.closures[run.closure].given.iter().find(|g| matches!(g.0.kind(), TyKind::Service(d, _) if Some(d) == alloc))?.1;
        Some(self.token(Token::Region { handler }))
    }
    pub fn check_made_with_handed(&mut self, home: Set, span: Span) {
        let Some(here) = self.handed_region() else { return };
        if let Some(foreign) = self.outside(home, here) {
            self.report_made_with_own(foreign, span);
        }
    }

    pub fn param_home(&mut self, l: LocalId, mode: Mode) -> Set {
        if !self.runs.is_empty() {
            return self.alloc_region();
        }
        let is_callback = self.is_callback(self.b.locals[l].ty);
        if mode == Mode::Read && !is_callback && !self.hands_grown(self.b.locals[l].ty) {
            return Set::EMPTY;
        }
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        let declared = self.needs_alloc(self.p.fns.get(&contract));
        let in_current = match is_handler {
            true if self.takes_over() => declared || self.needs_alloc(self.sig),
            true => declared != self.is_handler_self(l),
            false => declared && (mode != Mode::Read || self.callers_know(contract, l, props::SHARED | props::HANDS)) || is_callback,
        };
        let in_current = in_current && !(self.homes.is_some() && !is_callback && self.is_taken_unasked(if is_handler { contract } else { self.def }, l));
        self.token(if in_current { Token::Caller { alloc: true } } else { Token::Param { local: l, slot: flow::OWNED as u8 } })
    }

    fn callers_know(&mut self, contract: DefId, l: LocalId, bits: u32) -> bool {
        let (Some(sig), Some(at)) = (self.p.fns.get(&contract), self.param_index(l)) else { return true };
        if contract == self.def {
            return true;
        }
        let Some(declared) = sig.params.get(at) else { return true };
        let mut told = self.s.props.within(sig.generics.bounds.clone());
        told.of(self.p, declared.ty) & bits != 0
    }

    fn is_taken_unasked(&mut self, asked: DefId, l: LocalId) -> bool {
        let (Some(sig), Some(at)) = (self.p.fns.get(&asked), self.param_index(l)) else { return false };
        sig.params.get(at).is_some_and(|q| !self.may_grow(q.ty, &sig.generics))
    }

    fn takes_over(&mut self) -> bool {
        let contract = Flows::contract(self.p, self.def).0;
        self.p.fns.get(&contract).is_some_and(|s| crate::given::gives(self.p, &mut self.s.props, self.p.defs[contract].parent, s))
    }

    fn callback_reaches(&mut self, t: Ty) -> bool {
        let none = Generics::default();
        if let TyKind::Closure(_, i, _) = t.kind() {
            let Some(c) = self.b.closures.raw.get(i as usize) else { return true };
            return self.grows(c.ret, Mode::Read) || c.fails.iter().any(|t| self.grows(*t, Mode::Read)) || self.changes_grown(t);
        }
        match flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)) {
            Some(ft) if ft.kind == FnKind::Owned && self.is_handed_over(ft.needs) => false,
            Some(ft) => self.grows(ft.ret, Mode::Read) || ft.fails.iter().any(|t| self.grows(*t, Mode::Read)) || self.changes_grown(t),
            None => false,
        }
    }
    fn fills(&mut self, t: Ty) -> bool {
        !matches!(t.kind(), TyKind::Closure(..)) && self.props(t) & props::FILLS != 0
    }
    fn changes_grown(&mut self, t: Ty) -> bool {
        let none = Generics::default();
        if let TyKind::Closure(_, i, _) = t.kind() {
            let Some(c) = self.b.closures.raw.get(i as usize) else { return true };
            return c.params.iter().any(|q| self.hands_on(self.b.locals[q.local].ty, q.mode));
        }
        flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|ft| ft.params.iter().any(|q| self.hands_on(q.1, q.0)))
    }

    fn handed_by_service(&mut self, service: Ty) -> Set {
        if !(Builder { p: self.p, props: &mut self.s.props }).hands_out(service) {
            return Set::EMPTY;
        }
        match self.provides.iter().rev().find(|x| x.0 == service).map(|x| x.1) {
            Some(handler) => self.token(Token::Region { handler }),
            None => self.token(Token::Caller { alloc: false }),
        }
    }
    fn homes_of_services(&mut self, callee: Callee, contract: &Flow, sig: Option<&FnSig>, targs: Tys) -> Set {
        let mut homes = Set::EMPTY;
        if let Callee::Service { service, .. } = callee {
            homes = self.handed_by_service(service);
        }
        if contract.hands_out {
            for s in self.handed_over(callee, sig) {
                let more = self.handed_by_service(s.subst(targs));
                homes = self.union(homes, more);
            }
        }
        homes
    }
    fn homes_of_operands(&mut self, list: &[Arg], first: usize) -> Set {
        let mut homes = Set::EMPTY;
        for (i, a) in list.iter().enumerate() {
            let Some(op) = self.pending.get(first + i).copied() else { continue };
            let home = self.home_of(&op);
            if !home.is_empty() && !self.is_callback_operand(&op) && self.hands_on(op.ty, a.mode) {
                homes = self.union(homes, home);
            }
        }
        homes
    }
    fn hands_on(&mut self, t: Ty, mode: Mode) -> bool {
        if mode == Mode::Read { self.hands_grown(t) } else { self.grows(t, mode) }
    }
    pub fn is_callback_operand(&self, op: &Operand) -> bool {
        let t = if let TyKind::View(x) = op.ty.kind() { x } else { op.ty };
        !t.is_address() && matches!(t.kind(), TyKind::Closure(..) | TyKind::Fn(_)) || self.is_callback(t)
    }

    pub fn homes_given(&mut self, callee: Callee, contract: &Flow, sig: Option<&FnSig>, targs: Tys, list: &[Arg], first: usize) -> Set {
        let mut homes = self.homes_of_operands(list, first);
        let services = self.homes_of_services(callee, contract, sig, targs);
        homes = self.union(homes, services);
        if self.hands_alloc(callee, sig) {
            let here = self.alloc_region();
            homes = self.union(homes, here);
        }
        let handed_over = matches!(callee, Callee::Value(_)) && self.hands_alloc(callee, sig);
        let from = first - (matches!(callee, Callee::Value(_)) && !handed_over) as usize;
        for i in from..self.pending.len() {
            let op = self.pending[i];
            if !op.val.home.is_empty() && (i < first || self.is_callback_operand(&op)) && self.callback_reaches(op.ty) {
                homes = self.union(homes, op.val.home);
            }
        }
        homes
    }

    pub fn callbacks_that_make_the_result(&self, callee: Callee, sig: Option<&FnSig>, first: usize) -> Option<Vec<Operand>> {
        let sig = sig.filter(|_| matches!(callee, Callee::Fn { .. }))?;
        let TyKind::Param(i, _) = sig.ret.kind() else { return None };
        let mentions = |t: Ty| t.any(&mut |t| t == sig.ret);
        let is_free = matches!(sig.generics.params.get(i as usize)?.kind, GenericKind::Type) && !sig.generics.bounds.iter().any(|b| mentions(b.ty));
        let is_callback = |q: &Param| flow::callback_type(q.ty, &sig.generics).is_some();
        if !is_free || sig.params.iter().any(|q| !is_callback(q) && mentions(q.ty)) {
            return None;
        }
        Some(sig.params.iter().zip(&self.pending[first..]).filter(|(q, _)| is_callback(q)).map(|(_, op)| *op).collect())
    }

    pub fn check_homes(&mut self, callee: Callee, sig: Option<&FnSig>, list: &[Arg], first: usize) {
        if !self.reach {
            return;
        }
        if self.hands_alloc(callee, sig) {
            let none = Generics::default();
            let own = self.sig.map_or(&none, |s| &s.generics);
            let called = if let Callee::Value(f) = callee { flow::callback_type(self.called_type(f), own) } else { None };
            let generics = sig.map_or(own, |s| &s.generics);
            let here = self.alloc_region();
            for (i, a) in list.iter().enumerate() {
                let Some(op) = self.pending.get(first + i).copied() else { continue };
                let is_callback = self.is_callback_operand(&op);
                let concerned = if is_callback { self.callback_reaches(op.ty) } else { self.hands_on(op.ty, a.mode) };
                if !concerned || op.poison != 0 {
                    continue;
                }
                let home = self.home_of(&op);
                let Some(foreign) = self.outside(home, here) else { continue };
                let declared = match called {
                    Some(ft) => ft.params.get(i).map(|q| q.1),
                    None => sig.and_then(|s| s.params.get(i)).map(|q| q.ty),
                };
                if matches!(callee, Callee::Trait { .. }) || self.may_grow(declared.unwrap_or(Ty::ERROR), generics) {
                    return self.report_foreign_memory(&op, foreign, is_callback);
                }
            }
        }
        let handed = self.homes_of_operands(list, first);
        let handed_over = matches!(callee, Callee::Value(_)) && self.hands_alloc(callee, sig);
        let from = first - matches!(callee, Callee::Value(_)) as usize;
        for i in from..self.pending.len() {
            let op = self.pending[i];
            if op.ty.is_address() || i < first && handed_over || i >= first && (self.closure_in(op.expr).is_some() || !self.is_callback_operand(&op) && !self.fills(op.ty)) || !self.changes_grown(op.ty) && !self.fills(op.ty) {
                continue;
            }
            let from_caller = self.is_callback(op.ty) || self.fills(op.ty);
            let (own, made_here) = if from_caller { self.kept_by_handler() } else { (None, false) };
            let is_value = !self.is_callback_operand(&op);
            let is_told = !from_caller || self.is_told_of_filling(op.val.home);
            let (sets, tokens) = (&self.s.sets, &self.s.tokens);
            let known = sets.get(op.val.home);
            if known.is_empty() && (is_value || self.p.is_trusted(self.def)) {
                continue;
            }
            let foreign = sets.get(handed).iter().copied().find(|t| {
                let is_announced = match tokens.all[*t as usize] {
                    Token::Param { local, .. } => from_caller && is_told && own != Some(local),
                    Token::Caller { alloc: true } => made_here,
                    _ => false,
                };
                !known.contains(t) && !is_announced
            });
            if let Some(t) = foreign {
                return self.report_foreign_memory(&op, t, true);
            }
        }
    }
    fn is_told_of_filling(&mut self, home: Set) -> bool {
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        if is_handler || contract == self.def {
            return true;
        }
        let from: Vec<LocalId> = self.s.sets.get(home).iter().filter_map(|t| if let Token::Param { local, .. } = self.s.tokens.all[*t as usize] { Some(local) } else { None }).collect();
        from.into_iter().all(|l| self.is_callback(self.b.locals[l].ty) || self.callers_know(contract, l, props::FILLS))
    }
    fn kept_by_handler(&mut self) -> (Option<LocalId>, bool) {
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        if !is_handler {
            return (None, false);
        }
        if !self.needs_alloc(self.p.fns.get(&contract)) {
            return (None, true);
        }
        (self.b.params.first().copied().filter(|l| self.is_handler_self(*l)), false)
    }
    pub fn check_handed_by_handler(&mut self, v: Val, e: ExprId) {
        let (Some(own), _) = self.kept_by_handler() else { return };
        let mut out = vec![(v.home, None)];
        for l in self.b.params.iter().filter(|l| **l != own && self.b.locals[**l].kind == LocalKind::Param(Mode::Mut)) {
            out.push((self.s.state.cells[l.0 as usize].val.home, Some(*l)));
        }
        let foreign = |home: Set| self.s.sets.get(home).iter().any(|t| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if local == own));
        if let Some((_, into)) = out.into_iter().find(|x| foreign(x.0)) {
            self.report_handler_memory(into, e);
        }
    }
    fn outside(&self, homes: Set, here: Set) -> Option<u32> {
        if homes == here {
            return None;
        }
        let here = self.s.sets.get(here);
        self.s.sets.get(homes).iter().copied().find(|t| !here.contains(t))
    }

    fn may_grow(&mut self, declared: Ty, g: &Generics) -> bool {
        match declared.kind() {
            TyKind::Param(i, _) => match g.params.get(i as usize).map(|q| q.kind) {
                Some(GenericKind::Implicit(b)) => match b.kind() {
                    TyKind::Adt(_, args) => args.iter().any(|a| self.may_grow(*a, g)),
                    _ => self.may_grow(b, g),
                },
                _ => g.bounds.iter().filter(|b| b.ty == declared).any(|b| self.grows_through(b.trait_, g, 0)),
            },
            TyKind::Fn(ft) if ft.kind != FnKind::Address => self.may_grow(ft.ret, g) || ft.fails.iter().any(|t| self.may_grow(*t, g)) || ft.params.iter().any(|q| q.0 != Mode::Read && self.may_grow(q.1, g)),
            TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::Array(x, _) => self.may_grow(x, g),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| self.may_grow(*t, g)),
            TyKind::Adt(d, args) => {
                let blank = vec![Ty::UNIT; args.len()];
                self.props(Ty::adt(d, &blank)) & props::GROWS != 0 || args.iter().any(|a| self.may_grow(*a, g))
            }
            _ => self.props(declared) & props::GROWS != 0,
        }
    }
    fn grows_through(&mut self, t: TraitRef, g: &Generics, depth: u32) -> bool {
        if self.p.lang.items.get(&sym::ITER) == Some(&t.def) {
            return t.args.iter().any(|a| self.may_grow(*a, g));
        }
        let Some(tr) = self.p.traits.get(&t.def) else { return true };
        depth > 8 || tr.methods.iter().filter_map(|m| self.p.fns.get(&m.1)).any(|sig| self.needs_alloc(Some(sig)) && (sig.params.iter().any(|q| q.mode != Mode::Read) || crate::shared::reaches_io(self.p, sig))) || self.s.props.trait_hands_its_own(self.p, t.def, depth) != 0 || tr.supers.iter().any(|s| self.grows_through(*s, g, depth + 1))
    }

    pub fn rehome(&mut self, root: u32, lent: Set, homes: Set, seen: &mut Vec<u32>) {
        if homes.is_empty() {
            return;
        }
        if root != NOWHERE && self.is_body_local(root) {
            let c = self.s.state.cells[root as usize];
            let mut val = c.val;
            val.home = self.union(val.home, homes);
            self.s.state.set(root as usize, Cell { val, ..c });
        }
        if lent.is_empty() {
            return;
        }
        let roots: Vec<u32> = self.s.sets.get(lent).iter().map(|t| self.s.tokens.root(*t)).filter(|r| *r != NOWHERE && *r != root).collect();
        for r in roots {
            if seen.contains(&r) {
                continue;
            }
            seen.push(r);
            let further = if self.is_body_local(r) { self.s.state.cells[r as usize].place } else { Set::EMPTY };
            self.rehome(r, further, homes, seen);
        }
    }

    pub fn check_provided_memory(&mut self, service: Ty, value: ExprId, val: Val) {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        if !self.captured_services(service, self.ty(value)).iter().any(|s| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc)) {
            return;
        }
        if self.reach && !val.home.is_empty() {
            self.check_home_of_handler(service, value, val.home);
        }
        if self.grows(self.ty(value), Mode::Mut) {
            let all = val.all(&mut self.s.sets);
            let tokens = &self.s.tokens;
            let places = self.s.sets.filter(all, |t| matches!(tokens.all[t as usize], Token::Loan { exclusive: true, .. }));
            let here = self.alloc_region();
            self.rehome(NOWHERE, places, here, &mut vec![]);
            self.store_through(places, Val { owned: here, ..Val::NONE }, self.span(value), &mut vec![]);
        }
    }
    pub fn check_home_of_handler(&mut self, service: Ty, value: ExprId, home: Set) {
        let here = self.alloc_region();
        if let Some(foreign) = self.outside(home, here) {
            self.report_foreign_handler(service, value, foreign);
        }
    }
}
