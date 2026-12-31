use crate::check::{Checker, Operand};
use crate::flow::{self, Builder, DEEP, Flow, Flows, OWNED, PLACE, Sources, TOP, source};
use crate::props;
use crate::sets::Set;
use crate::state::{Cell, Val};
use crate::token::{NOWHERE, Token};
use dream_base::{Span, sym};
use dream_sema::resolve;
use dream_thir::*;

const MOST_BOUNDS: usize = 64;

#[derive(Clone, Copy, PartialEq)]
pub enum Meets {
    Grown,
    Running,
    Dropped,
}

impl<'a> Checker<'a> {
    pub fn grows(&mut self, t: Ty, mode: Mode) -> bool {
        let t = match (mode, t.kind()) {
            (Mode::Mut, TyKind::Slice(x)) => x,
            _ => t,
        };
        self.props(t) & props::GROWS != 0
    }
    pub fn shares_grown(&mut self, t: Ty) -> bool {
        if self.props(t) & (props::SHARED | props::GROWS) != props::SHARED | props::GROWS {
            return false;
        }
        let stored = crate::shared::storable(self.p, self.props_for(t), t);
        self.props(stored) & props::GROWS != 0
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
    fn home_when_lent(&mut self, op: &Operand) -> Set {
        if self.goes_with_what_it_holds(op, op.mode) && matches!(op.ty.kind(), TyKind::Closure(..)) && !self.callback_reaches(op.ty) {
            return self.with_what_closures_brought(Set::EMPTY, op.ty);
        }
        if self.closure_in(op.expr).is_some() && !self.changes_grown(op.ty) { self.home_of_what_it_gives(op) } else { self.home_of(op) }
    }
    pub fn rehome_shared(&mut self, op: &Operand, homes: Set, is_new: bool) {
        if homes.is_empty() || op.mode != Mode::Read && !self.passes_on(op.ty) || !self.shares_grown(op.ty) {
            return;
        }
        self.shown.fills_cells = true;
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
                self.report_foreign_letter(op, foreign);
                if self.homes.is_none() {
                    return;
                }
            }
            self.rehome(r, Set::EMPTY, homes, &mut vec![]);
        }
    }
    fn unannounced(&mut self, shared: u32, homes: Set, known: Set) -> Option<u32> {
        if known.is_empty() {
            return None;
        }
        let of_caller = |t: Token| matches!(t, Token::Param { .. } | Token::Caller { alloc: true });
        let is_param = self.b.params.contains(&LocalId(shared));
        if let Some(t) = self.s.sets.get(homes).to_vec().into_iter().find(|t| self.is_from_hidden_runs(*t)) {
            return Some(t);
        }
        let known = self.s.sets.get(known);
        let from_param = |t: &u32| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if self.b.params.contains(&local));
        let is_param = is_param || known.iter().all(from_param);
        self.s.sets.get(homes).iter().copied().find(|t| !known.contains(t) && !(is_param && of_caller(self.s.tokens.all[*t as usize])))
    }
    fn needs_alloc(&mut self, sig: Option<&FnSig>) -> bool {
        sig.is_some_and(|s| Builder { p: self.p, props: &mut self.s.props }.needs_alloc(s))
    }

    pub fn has_alloc(&mut self) -> bool {
        self.lent_alloc || self.needs_alloc(self.sig) || self.provides.iter().any(|x| self.is_alloc(x.0))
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
        let shares = mode == Mode::Read && !is_callback && self.shares_grown(self.b.locals[l].ty);
        let holds_runs = mode == Mode::Read && !is_callback && !shares && self.runs_of(self.b.locals[l].ty) != 0;
        if mode == Mode::Read && !is_callback && !shares && !holds_runs {
            return Set::EMPTY;
        }
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        if holds_runs && !self.is_handler_self(l) {
            let is_checked = (self.lent_alloc || self.needs_alloc(self.p.fns.get(&contract))) && self.hidden_runs(l) == 0;
            return self.token(if is_checked { Token::Caller { alloc: true } } else { Token::Param { local: l, slot: flow::OWNED as u8 } });
        }
        let declared = self.lent_alloc || self.needs_alloc(self.p.fns.get(&contract));
        let in_current = match is_handler {
            true if self.takes_over() => declared || self.needs_alloc(self.sig),
            true => declared != self.is_handler_self(l),
            false => declared && (mode != Mode::Read || self.callers_know(contract, l)) || is_callback,
        };
        let in_current = in_current && !(self.homes.is_some() && !self.lent_alloc && (declared || !is_callback) && self.is_taken_unasked(if is_handler { contract } else { self.def }, l));
        self.token(if in_current { Token::Caller { alloc: true } } else { Token::Param { local: l, slot: flow::OWNED as u8 } })
    }

    fn runs_of(&mut self, t: Ty) -> u32 {
        self.props(t) & props::HOLDS_RUNS
    }
    fn runs_declared(&mut self, sig: Option<&FnSig>, at: usize) -> u32 {
        let Some(q) = sig.and_then(|s| s.params.get(at)) else { return 0 };
        self.s.props.of_among(self.p, q.ty, &sig.unwrap().generics.bounds) & props::HOLDS_RUNS
    }
    fn hidden_runs(&mut self, l: LocalId) -> u32 {
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        let Some(at) = self.param_index(l).filter(|_| contract != self.def) else { return 0 };
        let runs = self.runs_of(self.b.locals[l].ty);
        if runs == 0 || is_handler && at == 0 {
            return runs;
        }
        let at = at - is_handler as usize;
        runs & !self.runs_declared(self.p.fns.get(&contract), at)
    }
    pub fn is_from_hidden_runs(&mut self, t: u32) -> bool {
        match self.s.tokens.all[t as usize] {
            Token::Param { local, .. } if self.b.locals[local].kind == LocalKind::Param(Mode::Read) => self.hidden_runs(local) & props::GIVES_GROWN != 0,
            _ => false,
        }
    }

    fn callers_know(&mut self, contract: DefId, l: LocalId) -> bool {
        let (Some(sig), Some(at)) = (self.p.fns.get(&contract), self.param_index(l)) else { return true };
        if contract == self.def {
            return true;
        }
        let Some(declared) = sig.params.get(at) else { return true };
        self.s.props.of_among(self.p, declared.ty, &sig.generics.bounds) & props::SHARED != 0
    }

    fn is_taken_unasked(&mut self, asked: DefId, l: LocalId) -> bool {
        let (Some(sig), Some(at)) = (self.p.fns.get(&asked), self.param_index(l)) else { return false };
        sig.params.get(at).is_some_and(|q| !self.may_grow(q.ty, &sig.generics) && (flow::callback_type(q.ty, &sig.generics).is_none() || gives_what_is_open(sig, q.ty)))
    }

    fn takes_over(&mut self) -> bool {
        let contract = Flows::contract(self.p, self.def).0;
        self.p.fns.get(&contract).is_some_and(|s| crate::given::gives(self.p, &mut self.s.props, self.p.defs[contract].parent, s))
    }

    fn callback_reaches(&mut self, t: Ty) -> bool {
        !self.is_handed_as_kept(t) && (self.callback_gives(t) || self.changes_grown(t))
    }
    fn is_handed_as_kept(&self, t: Ty) -> bool {
        let none = Generics::default();
        flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|ft| ft.kind == FnKind::Owned && self.is_handed_over(ft.needs))
    }
    fn callback_gives(&mut self, t: Ty) -> bool {
        if let TyKind::Closure(_, i, _) = t.kind() {
            let Some(c) = self.b.closures.raw.get(i as usize) else { return true };
            return self.grows(c.ret, Mode::Read) || c.fails.iter().any(|t| self.grows(*t, Mode::Read));
        }
        let none = Generics::default();
        flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|ft| self.grows(ft.ret, Mode::Read) || ft.fails.iter().any(|t| self.grows(*t, Mode::Read)))
    }
    fn changes_grown(&mut self, t: Ty) -> bool {
        self.changes_what_it_gets(t) || self.takes_kept_closures(t)
    }
    fn takes_kept_closures(&self, t: Ty) -> bool {
        let none = Generics::default();
        if let TyKind::Closure(_, i, _) = t.kind() {
            return self.b.closures.raw.get(i as usize).is_none_or(|c| c.params.iter().any(|q| is_given_away(self.b.locals[q.local].ty, q.mode)));
        }
        flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|ft| ft.params.iter().any(|q| is_given_away(q.1, q.0)))
    }
    fn changes_what_it_gets(&mut self, t: Ty) -> bool {
        let none = Generics::default();
        if let TyKind::Closure(_, i, _) = t.kind() {
            let Some(c) = self.b.closures.raw.get(i as usize) else { return true };
            return c.params.iter().any(|q| self.is_changed(self.b.locals[q.local].ty, q.mode));
        }
        flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|ft| ft.params.iter().any(|q| self.is_changed(q.1, q.0)))
    }
    pub fn all_it_brought(&mut self, c: ClosureId) -> Option<Set> {
        let brought = self.homes.as_ref()?.brought(c).filter(|b| !b.is_empty())?;
        let closure = &self.b.closures[c];
        let gives = self.grows(closure.ret, Mode::Read) || closure.fails.iter().any(|t| self.grows(*t, Mode::Read));
        let changes = closure.params.iter().any(|q| self.is_changed(self.b.locals[q.local].ty, q.mode));
        (!gives && !changes).then_some(brought)
    }
    fn is_changed(&mut self, t: Ty, mode: Mode) -> bool {
        self.hands_on(t, mode) || self.runs_of(t) != 0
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
    fn homes_of_operands(&mut self, sig: Option<&FnSig>, list: &[Arg], first: usize, runs: u32) -> Set {
        let mut homes = Set::EMPTY;
        for (i, a) in list.iter().enumerate() {
            let Some(op) = self.pending.get(first + i).copied() else { continue };
            let home = self.home_of(&op);
            if !home.is_empty() && !self.is_callback_operand(&op) && (self.hands_on(op.ty, a.mode) || self.runs_of(op.ty) & runs != 0) && !self.gives_nothing_by_its_bounds(sig, i) {
                homes = self.union(homes, home);
            }
        }
        homes
    }
    fn gives_nothing_by_its_bounds(&mut self, sig: Option<&FnSig>, at: usize) -> bool {
        sig.zip(stands_alone(sig, at)).is_some_and(|(sig, open)| self.hands_out_nothing_by_its_bounds(&sig.generics.bounds, open))
    }
    pub fn keeps_nothing_by_its_bounds(&mut self, sig: Option<&FnSig>, at: usize) -> bool {
        let Some((sig, open)) = sig.zip(stands_alone(sig, at)) else { return false };
        self.hands_out_nothing_by_its_bounds(&sig.generics.bounds, open) && {
            let methods = methods_of_its_bounds(self.p, &sig.generics.bounds, open).unwrap_or_default();
            methods.into_iter().all(|(m, args)| {
                let s = self.p.sig(m);
                let says = self.flows.of(self.p, &mut self.s.props, m);
                let holds_it = |t: Ty| t.subst(&args).any(&mut |t| t == open);
                let lends_a_place = [s.ret].into_iter().chain(s.fails.iter().copied()).any(|t| self.props(t.subst(&args)) & props::EXCLUSIVE != 0);
                !lends_a_place && s.params.iter().enumerate().all(|(i, q)| !holds_it(q.ty) || crate::calm::is_declared_to_put_nothing_in(says, i))
            })
        }
    }
    pub fn filled_only_by_callbacks(&mut self, callee: Callee, sig: Option<&FnSig>, contract: &Flow, at: usize) -> Option<u32> {
        let sig = sig.filter(|s| s.generator.is_none() && matches!(callee, Callee::Fn { .. }) && s.params.len() <= flow::MAX_PARAMS)?;
        let q = sig.params.get(at).filter(|q| q.mode == Mode::Mut)?;
        let TyKind::Param(own, _) = q.ty.kind() else { return None };
        let is_type = own >= sig.generics.parent_count && matches!(sig.generics.params.get(own as usize)?.kind, GenericKind::Type);
        let names_it = |t: Ty| t.any(&mut |t| t == q.ty);
        let is_bound = sig.generics.bounds.iter().any(|b| names_it(b.ty) || b.trait_.args.iter().any(|t| names_it(*t)));
        if !is_type || is_bound || contract.sources(at as u32).is_some() || names_it(sig.ret) || sig.fails.iter().chain(&sig.needs).any(|t| names_it(*t)) {
            return None;
        }
        let mut callbacks = 0;
        for (i, of) in sig.params.iter().enumerate().filter(|(i, _)| *i != at) {
            match flow::callback_type(of.ty, &sig.generics) {
                Some(ft) if ft.params.iter().any(|q| names_it(q.1)) || names_it(ft.ret) || ft.fails.iter().any(|t| names_it(*t)) => {
                    let mut brings = |t: Ty| self.props(t) & props::SLOTS != 0;
                    if !ft.kind.is_borrowed() || !ft.needs.is_empty() || !ft.from.is_empty() || ft.params.iter().any(|x| x.1 != q.ty && brings(x.1)) || brings(ft.ret) || ft.fails.iter().any(|t| brings(*t)) {
                        return None;
                    }
                    callbacks |= 1 << i;
                }
                None if names_it(of.ty) => return None,
                _ => {}
            }
        }
        (callbacks != 0).then_some(callbacks)
    }
    pub fn homes_of_callbacks(&mut self, first: usize, callbacks: u32) -> Set {
        let given = (0..flow::MAX_PARAMS).filter(|i| callbacks >> i & 1 != 0).filter_map(|i| self.pending.get(first + i).map(|op| op.val.home)).collect::<Vec<_>>();
        given.into_iter().fold(Set::EMPTY, |a, home| self.union(a, home))
    }
    pub fn hands_out_nothing_by_its_bounds(&mut self, bounds: &[Bound], open: Ty) -> bool {
        methods_of_its_bounds(self.p, bounds, open).is_some_and(|all| all.into_iter().all(|(m, args)| self.hands_out_nothing_that_grows(self.p.sig(m), &args)))
    }
    fn hands_out_nothing_that_grows(&mut self, m: &FnSig, args: &[Ty]) -> bool {
        const OPEN: u32 = props::GROWS | props::GENERIC | props::SHARED | props::REFS | props::CHANNELS | props::HOLDS_RUNS | props::RAW;
        let given = m.params.iter().skip(m.has_self as usize).filter(|q| q.mode == Mode::Mut || flow::callback_type(q.ty, &m.generics).is_some()).map(|q| q.ty);
        m.generator.is_none() && given.chain([m.ret]).chain(m.fails.iter().copied()).all(|t| self.props(t.subst(args)) & OPEN == 0 && !flow::holds_a_callback(self.p, t))
    }
    fn hands_on(&mut self, t: Ty, mode: Mode) -> bool {
        if mode == Mode::Read { self.shares_grown(t) } else { self.grows(t, mode) }
    }
    fn goes_with_what_it_holds(&self, op: &Operand, mode: Mode) -> bool {
        self.homes.is_some() && mode != Mode::Read && match op.ty.kind() {
            TyKind::Fn(f) => f.kind == FnKind::Owned,
            TyKind::Closure(d, ..) => d.is_some(),
            _ => false,
        }
    }
    pub fn is_callback_operand(&self, op: &Operand) -> bool {
        let t = if let TyKind::View(x) = op.ty.kind() { x } else { op.ty };
        !t.is_address() && matches!(t.kind(), TyKind::Closure(..) | TyKind::Fn(_)) || self.is_callback(t)
    }

    pub fn homes_given(&mut self, callee: Callee, contract: &Flow, sig: Option<&FnSig>, targs: Tys, list: &[Arg], first: usize, wide: bool) -> Set {
        let given = self.homes_of_arguments(callee, sig, list, first, wide);
        let services = self.homes_of_services(callee, contract, sig, targs);
        self.union(given, services)
    }
    pub fn homes_of_arguments(&mut self, callee: Callee, sig: Option<&FnSig>, list: &[Arg], first: usize, wide: bool) -> Set {
        let mut homes = self.homes_of_operands(sig, list, first, if wide { props::HOLDS_RUNS } else { props::GIVES_GROWN });
        if self.hands_alloc(callee, sig) {
            let here = self.alloc_region();
            homes = self.union(homes, here);
        }
        let handed_over = matches!(callee, Callee::Value(_)) && self.hands_alloc(callee, sig);
        let from = first - (matches!(callee, Callee::Value(_)) && !handed_over) as usize;
        for i in from..self.pending.len() {
            let op = self.pending[i];
            if !op.val.home.is_empty() && (i < first || self.is_callback_operand(&op)) && (self.callback_reaches(op.ty) || i >= first && self.goes_with_what_it_holds(&op, list[i - first].mode)) {
                homes = self.union(homes, op.val.home);
            }
        }
        homes
    }

    pub fn callbacks_that_make_the_result(&self, callee: Callee, sig: Option<&FnSig>, first: usize) -> Option<Vec<Operand>> {
        let sig = sig.filter(|_| matches!(callee, Callee::Fn { .. }))?;
        let TyKind::Param(i, _) = sig.ret.kind() else { return None };
        let mentions = |t: Ty| t.any(&mut |t| t == sig.ret);
        let is_free = matches!(sig.generics.params.get(i as usize)?.kind, GenericKind::Type) && !sig.generics.bounds.iter().any(|b| mentions(b.ty) || b.trait_.args.iter().any(|t| mentions(*t)));
        let is_callback = |q: &Param| flow::callback_type(q.ty, &sig.generics).is_some();
        if !is_free || sig.params.iter().any(|q| !is_callback(q) && mentions(flow::with_callbacks_in_place(q.ty, &sig.generics))) || sig.needs.iter().chain(&sig.fails).any(|t| mentions(*t)) {
            return None;
        }
        let makers: Vec<Operand> = sig.params.iter().zip(&self.pending[first..]).filter(|(q, _)| is_callback(q)).map(|(_, op)| *op).collect();
        Some(makers).filter(|all| !all.is_empty())
    }

    pub fn all_that_can_be_in_it(&mut self, (callee, sig, contract): (Callee, Option<&FnSig>, &Flow), asked: Ty, actual: Ty, first: usize) -> Option<Sources> {
        const UNSURE: u32 = props::GENERIC | props::REFS | props::CHANNELS | props::SHARED | props::RAW | props::COPIED_OWNERS;
        let sig = sig.filter(|s| matches!(callee, Callee::Fn { .. } | Callee::Trait { .. }) && s.params.len() <= flow::MAX_PARAMS)?;
        let named = flow::named_in(asked).filter(|n| *n != 0)?;
        if self.props(actual) & UNSURE != 0 || !self.is_plain_around_generics(asked, sig) {
            return None;
        }
        let is_type = |i: usize| sig.generics.params.get(i).is_some_and(|q| matches!(q.kind, GenericKind::Type));
        let iter = self.p.lang.items.get(&sym::ITER).copied();
        let gives = |b: &Bound| match b.ty.kind() {
            TyKind::Param(i, _) if i < 64 && Some(b.trait_.def) == iter => Some(1u64 << i),
            _ => None,
        };
        let one_of = |named: u64, t: Ty| flow::named_in(t).is_none_or(|n| n & named != 0);
        let mut found = named;
        while let Some(more) = sig.generics.bounds.iter().filter(|b| b.trait_.args.iter().any(|t| one_of(found, *t))).filter_map(gives).find(|i| i & found == 0) {
            found |= more;
        }
        let named = found;
        let says = |t: Ty| one_of(named, t);
        let is_bound = sig.generics.bounds.iter().any(|b| gives(b).is_none() && (says(b.ty) || b.trait_.args.iter().any(|t| says(*t))));
        if is_bound || !flow::bits(named).all(is_type) || sig.needs.iter().any(|t| says(*t)) {
            return None;
        }
        let mut leading = named;
        while let Some(more) = sig.generics.params.iter().take(64).enumerate().filter(|(_, q)| matches!(q.kind, GenericKind::Implicit(b) if one_of(leading, b))).map(|(i, _)| 1u64 << i).find(|i| i & leading == 0) {
            leading |= more;
        }
        let through = |t: Ty| one_of(leading, t) || t.any(&mut |x| matches!(x.kind(), TyKind::Param(64.., _) | TyKind::Assoc { .. } | TyKind::Any(_) | TyKind::Opaque(..)));
        let mut all = !flow::sources_of(!0);
        for (i, q) in sig.params.iter().enumerate() {
            let Some(ft) = flow::callback_type(q.ty, &sig.generics) else {
                if through(q.ty) && flow::holds_a_callback(self.p, flow::with_callbacks_in_place(q.ty, &sig.generics)) {
                    return None;
                }
                all |= if through(q.ty) { flow::sources_of(1 << i) } else { 0 };
                continue;
            };
            if ft.params.iter().any(|q| q.0 == Mode::Mut && through(q.1)) || ft.params.iter().map(|q| q.1).chain([ft.ret]).chain(ft.fails.iter().copied()).any(|t| flow::holds_a_callback(self.p, t)) {
                return None;
            }
            if !through(ft.ret) && !ft.fails.iter().any(|t| through(*t)) {
                continue;
            }
            let op = *self.pending.get(first + i)?;
            let cb = contract.callbacks.get(i)?.as_ref()?;
            let shown = [cb.body.result, cb.body.error].iter().fold(0, |a, s| a | s[TOP] | s[DEEP]);
            let is_lent = |(i, a): (usize, &flow::Argument)| (OWNED..=PLACE).any(|slot| (slot == PLACE || a.explicit >> slot & 1 != 0) && shown & source(i, slot) != 0);
            if cb.params.iter().enumerate().any(is_lent) || !self.is_known_value(op.expr) || flow::places_shown(ft) != 0 || !ft.params.iter().all(|q| self.is_plain_around_generics(q.1, sig)) {
                return None;
            }
            all |= flow::sources_of(1 << i);
        }
        Some(all)
    }
    fn is_known_value(&self, given: ExprId) -> bool {
        let t = self.called_type(given);
        self.closure_in(given).is_some() || matches!(t.kind(), TyKind::Fn(_)) || matches!(t.kind(), TyKind::Closure(d, ..) if d == self.def)
    }
    fn is_plain_around_generics(&mut self, t: Ty, sig: &FnSig) -> bool {
        let is_closed = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Assoc { .. } | TyKind::Any(_) | TyKind::Opaque(..) | TyKind::Fn(_) | TyKind::Closure(..) | TyKind::MutRef(_)));
        !is_closed(t) && self.props(t.subst(&vec![Ty::UNIT; sig.generics.params.len()])) & (props::V0 | props::V1) == 0
    }

    pub fn knows_nothing_of_it(&self, callee: Callee, sig: Option<&FnSig>, at: usize, mode: Mode) -> bool {
        let Some(sig) = sig.filter(|s| matches!(callee, Callee::Fn { .. }) && s.generator.is_none()) else { return false };
        let Some(q) = sig.params.get(at).filter(|_| mode != Mode::Mut) else { return false };
        let TyKind::Param(own, _) = q.ty.kind() else { return false };
        let names_it = |t: Ty| t.any(&mut |t| matches!(t.kind(), TyKind::Param(i, _) if i == own));
        let has_methods = |b: &Bound| self.p.traits.get(&b.trait_.def).is_none_or(|t| !t.methods.is_empty() || !t.supers.is_empty());
        let is_a_name = sig.generics.params.get(own as usize).is_some_and(|q| matches!(q.kind, GenericKind::Type));
        is_a_name && !sig.needs.iter().any(|t| names_it(*t)) && !sig.generics.bounds.iter().any(|b| (names_it(b.ty) || b.trait_.args.iter().any(|t| names_it(*t))) && has_methods(b)) && sig.params.iter().enumerate().all(|(i, q)| i == at || flow::callback_type(q.ty, &sig.generics).is_none() && !names_it(q.ty))
    }
    pub fn only_shows_it(&mut self, callee: Callee, sig: Option<&FnSig>, at: usize, first: usize) -> bool {
        let Some(sig) = sig.filter(|s| matches!(callee, Callee::Fn { .. }) && s.needs.is_empty() && s.generator.is_none()) else { return false };
        if sig.params.get(at).is_none_or(|q| q.mode != Mode::Read) || self.needs_alloc(Some(sig)) || self.callbacks_that_make_the_result(callee, Some(sig), first).is_none() {
            return false;
        }
        sig.params.iter().enumerate().filter(|(i, _)| *i != at).all(|(_, q)| match flow::callback_type(q.ty, &sig.generics) {
            Some(ft) => (ft.ret == sig.ret || ft.ret == Ty::UNIT) && ft.params.iter().all(|q| q.0 == Mode::Read) && ft.kind != FnKind::Owned,
            None => self.props(q.ty) & (props::GROWS | props::GENERIC) == 0,
        })
    }
    fn of_another_alloc(&mut self, callee: Callee, sig: Option<&FnSig>, list: &[Arg], first: usize, is_lent: bool) -> Option<(Operand, u32, Meets)> {
        let none = Generics::default();
        let own = self.sig.map_or(&none, |s| &s.generics);
        let called = if let Callee::Value(f) = callee { flow::callback_type(self.called_type(f), own) } else { None };
        let generics = sig.map_or(own, |s| &s.generics);
        let here = self.alloc_region();
        for (i, a) in list.iter().enumerate() {
            let Some(op) = self.pending.get(first + i).copied() else { continue };
            let is_callback = self.is_callback_operand(&op);
            let holds_runs = !is_callback && self.runs_of(op.ty) != 0 && self.runs_given(callee, sig, i) != 0;
            let concerned = holds_runs || if is_callback { self.callback_reaches(op.ty) || is_lent && self.goes_with_what_it_holds(&op, a.mode) || is_given_away(op.ty, a.mode) } else { self.hands_on(op.ty, a.mode) };
            if !concerned || op.poison != 0 {
                continue;
            }
            let home = if is_lent { self.home_when_lent(&op) } else { self.home_of(&op) };
            let Some(foreign) = self.outside(home, here) else { continue };
            let declared = match called {
                Some(ft) => ft.params.get(i).map(|q| q.1),
                None => sig.and_then(|s| s.params.get(i)).map(|q| q.ty),
            };
            let is_asked = holds_runs || is_lent || is_callback && is_given_away(op.ty, a.mode) || matches!(callee, Callee::Trait { .. }) || self.may_grow(declared.unwrap_or(Ty::ERROR), generics) || self.may_grow_unseen(callee, sig, declared);
            if !is_asked || self.is_left_as_it_was(callee, &op, i) {
                continue;
            }
            let is_only_looked_at = !is_lent && a.mode == Mode::Read && !is_callback && !holds_runs && (self.only_shows_it(callee, sig, i, first) || !self.may_fill_cells(callee));
            if !is_only_looked_at {
                let is_dropped_there = is_callback && !is_lent && !self.callback_reaches(op.ty);
                return Some((op, foreign, if is_dropped_there { Meets::Dropped } else if is_callback || holds_runs { Meets::Running } else { Meets::Grown }));
            }
        }
        None
    }
    pub fn note_whether_lent(&mut self, e: ExprId, callee: Callee, sig: Option<&FnSig>, list: &[Arg], first: usize) {
        let is_kept = |t: Ty| matches!(t.kind(), TyKind::Fn(f) if f.kind == FnKind::Owned);
        let is_told = match callee {
            Callee::Value(f) => is_kept(self.called_type(f).erase_views()),
            _ => true,
        };
        if self.homes.is_none() || !self.reach || !is_told || self.hands_alloc(callee, sig) && !takes_what_it_does_not_know(sig) {
            return;
        }
        let is_lent = self.of_another_alloc(callee, sig, list, first, true).is_none();
        self.note_lending(e, is_lent);
        let homes = if is_lent { None } else { self.homes_of_what_goes(callee, sig, list, first) };
        self.note_lent_from(e, homes);
    }
    fn homes_of_what_goes(&mut self, callee: Callee, sig: Option<&FnSig>, list: &[Arg], first: usize) -> Option<Set> {
        let mut homes = Set::EMPTY;
        for (i, a) in list.iter().enumerate() {
            let op = self.pending.get(first + i).copied()?;
            let is_callback = self.is_callback_operand(&op);
            if op.poison != 0 || !is_callback && self.runs_of(op.ty) != 0 && self.runs_given(callee, sig, i) != 0 {
                return None;
            }
            if if is_callback { self.callback_reaches(op.ty) || self.goes_with_what_it_holds(&op, a.mode) } else { self.hands_on(op.ty, a.mode) } {
                let home = self.home_when_lent(&op);
                homes = self.union(homes, home);
            }
        }
        Some(homes)
    }

    pub fn check_homes(&mut self, callee: Callee, sig: Option<&FnSig>, list: &[Arg], first: usize) {
        if !self.reach {
            return;
        }
        if self.hands_alloc(callee, sig)
            && let Some((op, foreign, how)) = self.of_another_alloc(callee, sig, list, first, false)
        {
            return self.report_foreign_memory(&op, foreign, how);
        }
        let handed_over = matches!(callee, Callee::Value(_)) && self.hands_alloc(callee, sig);
        let from = first - matches!(callee, Callee::Value(_)) as usize;
        for i in from..self.pending.len() {
            let op = self.pending[i];
            let is_callback = i < first || self.is_callback_operand(&op);
            let is_passed_over = if is_callback {
                op.ty.is_address() || i < first && handed_over || i >= first && self.closure_in(op.expr).is_some() || self.is_handed_as_kept(op.ty) || !self.changes_grown(op.ty)
            } else {
                self.runs_of(op.ty) & self.runs_given(callee, sig, i - first) & props::CHANGES_GROWN == 0
            };
            if is_passed_over {
                continue;
            }
            let known = self.home_of(&op);
            if known.is_empty() && (!is_callback || self.p.is_trusted(self.def)) {
                continue;
            }
            let handed = self.homes_beside(list, first, i, !known.is_empty());
            if let Some(t) = self.mixed_with(&op, known, handed) {
                return self.report_foreign_memory(&op, t, Meets::Running);
            }
        }
    }
    fn runs_given(&mut self, callee: Callee, sig: Option<&FnSig>, at: usize) -> u32 {
        let Callee::Value(f) = callee else { return self.runs_declared(sig, at) };
        let none = Generics::default();
        let own = self.sig.map_or(&none, |s| &s.generics);
        let t = flow::callback_type(self.called_type(f), own).and_then(|ft| ft.params.get(at)).map(|q| q.1);
        t.map_or(props::HOLDS_RUNS, |t| self.runs_of(t))
    }
    fn homes_beside(&mut self, list: &[Arg], first: usize, own: usize, may_give_back: bool) -> Set {
        let mut homes = Set::EMPTY;
        for (i, a) in list.iter().enumerate().filter(|(i, _)| first + i != own) {
            let Some(op) = self.pending.get(first + i).copied() else { continue };
            let home = self.home_of(&op);
            let gives = match self.is_callback_operand(&op) {
                true => may_give_back && is_given_away(op.ty, a.mode) || !self.is_handed_as_kept(op.ty) && self.callback_gives(op.ty),
                false => self.hands_on(op.ty, a.mode) || self.runs_of(op.ty) & props::GIVES_GROWN != 0,
            };
            if gives {
                homes = self.union(homes, home);
            }
        }
        homes
    }
    fn mixed_with(&mut self, op: &Operand, known: Set, handed: Set) -> Option<u32> {
        let (own, made_here) = if self.is_callback(op.ty) { self.kept_by_handler() } else { (None, false) };
        let is_handler = Flows::contract(self.p, self.def).1;
        let of_a_callback = op.place.is_some_and(|pl| self.is_body_local(pl.root) && self.param_index(LocalId(pl.root)).is_some() && self.is_callback(self.b.locals[LocalId(pl.root)].ty));
        let of_known = self.s.sets.get(known).to_vec();
        let is_seen = !of_known.is_empty()
            && of_known.iter().all(|t| match self.s.tokens.all[*t as usize] {
                Token::Param { local, .. } => self.param_index(local).is_none() || self.hidden_runs(local) & props::CHANGES_GROWN == 0,
                Token::Caller { alloc: true } => !is_handler || of_a_callback,
                _ => false,
            });
        let is_plain = !is_handler && !self.needs_alloc(self.sig);
        let is_announced = |c: &mut Self, t: u32| {
            is_seen
                && match c.s.tokens.all[t as usize] {
                    Token::Param { local, .. } => own != Some(local) && !c.is_from_hidden_runs(t),
                    Token::Caller { alloc: true } => made_here || is_plain,
                    _ => false,
                }
        };
        let of_handed = self.s.sets.get(handed).to_vec();
        if let Some(t) = of_handed.into_iter().find(|t| !of_known.contains(t) && !is_announced(self, *t)) {
            return Some(t);
        }
        if of_known.len() > 1 && !is_seen { of_known.into_iter().find(|t| !matches!(self.s.tokens.all[*t as usize], Token::Caller { alloc: true })) } else { None }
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
        let own = self.kept_by_handler().0;
        let is_impl = self.checks_contract && !Flows::contract(self.p, self.def).1;
        if own.is_none() && !is_impl {
            return;
        }
        let mut out = vec![(v.home, None)];
        for l in self.b.params.iter().filter(|l| Some(**l) != own && self.b.locals[**l].kind == LocalKind::Param(Mode::Mut)) {
            out.push((self.s.state.cells[l.0 as usize].val.home, Some(*l)));
        }
        for (home, into) in out {
            let from = self.s.sets.get(home).to_vec();
            let is_own = |c: &mut Self, t: u32| matches!(c.s.tokens.all[t as usize], Token::Param { local, .. } if Some(local) == own) || c.is_from_hidden_runs(t);
            if from.into_iter().any(|t| is_own(self, t)) {
                return self.report_handler_memory(into, e);
            }
        }
    }
    fn outside(&self, homes: Set, here: Set) -> Option<u32> {
        if homes == here {
            return None;
        }
        let here = self.s.sets.get(here);
        self.s.sets.get(homes).iter().copied().find(|t| !here.contains(t))
    }

    fn may_grow_unseen(&self, callee: Callee, sig: Option<&FnSig>, declared: Option<Ty>) -> bool {
        let (Some(sig), Some(declared)) = (sig, declared) else { return false };
        let named = |t: Ty| {
            let mut named = vec![];
            t.any(&mut |x| {
                if let TyKind::Param(i, _) = x.kind() {
                    named.push(i);
                }
                false
            });
            named
        };
        let open = named(declared);
        let is_told = |t: Ty| named(t).iter().any(|i| open.contains(i));
        if open.is_empty() {
            return false;
        }
        if matches!(callee, Callee::Service { .. }) || sig.needs.iter().any(|s| is_told(*s)) {
            return true;
        }
        let seen = &mut vec![];
        sig.params.iter().any(|q| self.gives_who_grows(q.ty, &sig.generics, &is_told, seen)) || sig.generics.bounds.iter().any(|b| self.hands_out_who_grows(b.ty, b.trait_, &is_told, seen))
    }
    fn gives_who_grows(&self, t: Ty, g: &Generics, is_told: &dyn Fn(Ty) -> bool, seen: &mut Vec<Ty>) -> bool {
        if seen.contains(&t) {
            return false;
        }
        if seen.len() >= MOST_BOUNDS {
            return true;
        }
        seen.push(t);
        if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            return self.gives_who_grows(x, g, is_told, seen);
        }
        if let Some(ft) = flow::callback_type(t, g) {
            return std::iter::once(ft.ret).chain(ft.fails.iter().copied()).chain(ft.params.iter().map(|q| q.1)).any(|x| self.gives_who_grows(x, g, is_told, seen));
        }
        let within = std::cell::RefCell::new(vec![]);
        flow::leads_to_one(self.p, t, &|x| {
            within.borrow_mut().push(x);
            false
        });
        within.into_inner().into_iter().any(|x| match x.kind() {
            TyKind::Any(_) => is_told(x),
            TyKind::Assoc { .. } => resolve::promised(self.p, x).collect::<Vec<_>>().into_iter().any(|b| b.args.iter().any(|a| is_told(*a)) || self.hands_out_who_grows(x, b, is_told, seen)),
            TyKind::Opaque(f, args) => self.p.opaque.get(&f).is_none_or(|o| self.gives_who_grows(o.item.subst(args), g, is_told, seen)),
            TyKind::Fn(_) | TyKind::MutRef(_) => self.gives_who_grows(x, g, is_told, seen),
            _ => false,
        })
    }
    fn hands_out_who_grows(&self, of: Ty, b: TraitRef, is_told: &dyn Fn(Ty) -> bool, seen: &mut Vec<Ty>) -> bool {
        resolve::with_supers(self.p, of, b).into_iter().any(|t| {
            let full: Vec<Ty> = std::iter::once(of).chain(t.args.iter().copied()).collect();
            let Some(tr) = self.p.traits.get(&t.def) else { return true };
            tr.methods.iter().filter_map(|m| self.p.fns.get(&m.1)).any(|sig| {
                let given = std::iter::once(sig.ret).chain(sig.fails.iter().copied());
                let handed = sig.params.iter().filter_map(|q| flow::callback_type(q.ty, &sig.generics)).flat_map(|ft| ft.params.iter().map(|q| q.1));
                let mut args = full.clone();
                args.resize(sig.generics.params.len().max(full.len()), Ty::UNIT);
                given.chain(handed).any(|x| self.gives_who_grows(x.subst(&args), &sig.generics, is_told, seen))
            })
        })
    }
    fn may_grow(&mut self, declared: Ty, g: &Generics) -> bool {
        self.grows_in(declared, g, &mut vec![])
    }
    fn grows_in(&mut self, t: Ty, g: &Generics, seen: &mut Vec<(Ty, Option<TraitRef>)>) -> bool {
        let is_given = !seen.is_empty();
        match t.kind() {
            TyKind::Param(i, _) => match g.params.get(i as usize).map(|q| q.kind) {
                Some(GenericKind::Implicit(b)) => match b.kind() {
                    TyKind::Adt(_, args) => args.iter().any(|a| self.grows_in(*a, g, seen)),
                    _ => self.grows_in(b, g, seen),
                },
                _ => self.grows_through_bounds(t, g, seen),
            },
            TyKind::Assoc { .. } if is_given => self.grows_through_bounds(t, g, seen),
            TyKind::Opaque(f, args) if is_given => match self.p.opaque.get(&f) {
                Some(o) => self.grows_in(resolve::normalize_in(self.p, &g.bounds, o.item.subst(args)), g, seen),
                None => true,
            },
            TyKind::View(_) | TyKind::Slice(_) if is_given => self.props_among(t, &g.bounds) & props::GROWS != 0,
            TyKind::MutRef(x) if let TyKind::Slice(x) = x.kind() => self.grows_in(x, g, seen),
            TyKind::Fn(ft) if ft.kind != FnKind::Address => self.grows_in(ft.ret, g, seen) || ft.fails.iter().any(|t| self.grows_in(*t, g, seen)) || ft.params.iter().any(|q| q.0 != Mode::Read && self.grows_in(q.1, g, seen)),
            TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::Array(x, _) => self.grows_in(x, g, seen),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| self.grows_in(*t, g, seen)),
            TyKind::Adt(d, args) => {
                let blank = vec![Ty::UNIT; args.len()];
                self.props(Ty::adt(d, &blank)) & props::GROWS != 0 || args.iter().any(|a| self.grows_in(*a, g, seen))
            }
            _ => self.props(t) & props::GROWS != 0,
        }
    }
    fn props_among(&mut self, t: Ty, bounds: &[Bound]) -> u32 {
        self.s.props.of_among(self.p, t, bounds)
    }
    fn grows_through_bounds(&mut self, t: Ty, g: &Generics, seen: &mut Vec<(Ty, Option<TraitRef>)>) -> bool {
        if seen.contains(&(t, None)) {
            return false;
        }
        seen.push((t, None));
        let own: Vec<TraitRef> = g.bounds.iter().filter(|b| b.ty == t).map(|b| b.trait_).chain(resolve::promised(self.p, t)).collect();
        if own.into_iter().any(|b| self.grows_through(t, b, g, seen)) {
            return true;
        }
        let names = |x: Ty| x.any(&mut |x| x == t);
        let keepers: Vec<Ty> = g.bounds.iter().filter(|b| b.ty != t && (names(b.ty) || self.takes(b, &mut |_, x| names(x)))).map(|b| b.ty).collect();
        keepers.into_iter().any(|x| self.grows_through_bounds(x, g, seen))
    }
    fn takes(&mut self, b: &Bound, wanted: &mut dyn FnMut(&mut Self, Ty) -> bool) -> bool {
        resolve::with_supers(self.p, b.ty, b.trait_).into_iter().any(|t| {
            let full: Vec<Ty> = std::iter::once(b.ty).chain(t.args.iter().copied()).collect();
            let Some(tr) = self.p.traits.get(&t.def) else { return true };
            tr.methods.iter().filter_map(|m| self.p.fns.get(&m.1)).any(|sig| {
                sig.params.iter().skip(sig.has_self as usize).any(|q| {
                    let declared = match q.ty.kind() {
                        TyKind::Param(i, _) => match sig.generics.params.get(i as usize).map(|q| q.kind) {
                            Some(GenericKind::Implicit(b)) => b,
                            _ => q.ty,
                        },
                        _ => q.ty,
                    };
                    let is_taken = q.mode != Mode::Read || flow::callback_type(q.ty, &sig.generics).is_some() || self.props_among(q.ty, &sig.generics.bounds) & props::SHARED != 0;
                    is_taken && wanted(self, declared.subst(&full))
                })
            })
        })
    }
    fn grows_through(&mut self, of: Ty, t: TraitRef, g: &Generics, seen: &mut Vec<(Ty, Option<TraitRef>)>) -> bool {
        if seen.contains(&(of, Some(t))) {
            return false;
        }
        if seen.len() >= MOST_BOUNDS {
            return true;
        }
        seen.push((of, Some(t)));
        if self.p.lang.items.get(&sym::ITER) == Some(&t.def) {
            return t.args.iter().any(|a| self.grows_in(*a, g, seen));
        }
        let Some(tr) = self.p.traits.get(&t.def) else { return true };
        let full: Vec<Ty> = std::iter::once(of).chain(t.args.iter().copied()).collect();
        tr.methods.iter().filter_map(|m| self.p.fns.get(&m.1)).any(|sig| match self.needs_alloc(Some(sig)) {
            true => sig.params.iter().any(|q| q.mode != Mode::Read) || crate::shared::reaches_io(self.p, sig),
            false => self.gives_grown(sig, &full, g, seen),
        }) || tr.supers.iter().any(|s| self.grows_through(of, TraitRef { def: s.def, args: subst_tys(s.args, &full) }, g, seen))
    }
    fn gives_grown(&mut self, sig: &FnSig, full: &[Ty], g: &Generics, seen: &mut Vec<(Ty, Option<TraitRef>)>) -> bool {
        let mut args = full.to_vec();
        args.resize(sig.generics.params.len().max(full.len()), Ty::UNIT);
        let mut given: Vec<Ty> = std::iter::once(sig.ret).chain(sig.fails.iter().copied()).collect();
        for q in sig.params.iter().skip(sig.has_self as usize) {
            let handed = match flow::callback_type(q.ty, &sig.generics) {
                Some(ft) => ft.params.to_vec(),
                None if q.mode == Mode::Move => vec![],
                None => vec![(q.mode, q.ty)],
            };
            for (mode, t) in handed {
                match (mode, t.kind()) {
                    (Mode::Mut, TyKind::Slice(x)) => given.push(x),
                    (Mode::Read, _) if self.props_among(t, &sig.generics.bounds) & props::SHARED == 0 && self.props_among(t.subst(&args), &g.bounds) & props::SHARED == 0 => {}
                    _ => given.push(t),
                }
            }
        }
        let mut filled: Vec<Ty> = vec![];
        for b in &sig.generics.bounds {
            let mut own: Vec<Ty> = vec![];
            for t in std::iter::once(b.ty).chain(b.trait_.args.iter().copied()) {
                t.any(&mut |x| {
                    if matches!(x.kind(), TyKind::Param(i, _) if i as usize >= full.len()) {
                        own.push(x);
                    }
                    false
                });
            }
            if !own.is_empty() && self.takes(b, &mut |c, x| x.any(&mut |x| c.props_among(x, &sig.generics.bounds) & props::GROWS != 0)) {
                filled.extend(own);
            }
        }
        given.into_iter().any(|t| filled.iter().any(|x| t.any(&mut |t| t == *x)) || self.grows_in(resolve::normalize_in(self.p, &g.bounds, t.subst(&args)), g, seen))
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
        } else if root != NOWHERE {
            self.note_filled(root, homes);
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

fn takes_what_it_does_not_know(sig: Option<&FnSig>) -> bool {
    sig.is_some_and(|s| s.params.iter().any(|q| q.mode != Mode::Read && q.ty.has(flags::PARAM) || gives_what_is_open(s, q.ty)))
}

fn gives_what_is_open(sig: &FnSig, t: Ty) -> bool {
    flow::callback_type(t, &sig.generics).is_some_and(|f| f.ret.has(flags::PARAM) || f.fails.iter().any(|t| t.has(flags::PARAM)))
}

fn is_given_away(t: Ty, mode: Mode) -> bool {
    mode == Mode::Move && matches!(t.kind(), TyKind::Fn(f) if f.kind == FnKind::Owned)
}

fn stands_alone(sig: Option<&FnSig>, at: usize) -> Option<Ty> {
    let sig = sig.filter(|s| s.generator.is_none())?;
    let q = sig.params.get(at)?;
    let TyKind::Param(own, _) = q.ty.kind() else { return None };
    let names_it = |t: Ty| t.any(&mut |t| matches!(t.kind(), TyKind::Param(i, _) if i == own));
    let callbacks = sig.generics.params.iter().filter_map(|q| if let GenericKind::Implicit(t) = q.kind { Some(t) } else { None });
    let mut around = std::iter::once(sig.ret).chain(sig.fails.iter().chain(&sig.needs).copied()).chain(sig.params.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, q)| q.ty)).chain(callbacks);
    let is_type = own >= sig.generics.parent_count && matches!(sig.generics.params.get(own as usize).map(|q| q.kind), Some(GenericKind::Type));
    (q.mode == Mode::Mut && is_type && !around.any(names_it)).then_some(q.ty)
}
fn methods_of_its_bounds(p: &Program, bounds: &[Bound], open: Ty) -> Option<Vec<(DefId, Vec<Ty>)>> {
    let names_it = |t: Ty| t.any(&mut |t| t == open);
    let mut methods = vec![];
    for b in bounds.iter().filter(|b| names_it(b.ty) || b.trait_.args.iter().any(|t| names_it(*t))) {
        if b.ty != open {
            return None;
        }
        for t in dream_sema::resolve::with_supers(p, b.ty, b.trait_) {
            let of = p.traits.get(&t.def).filter(|of| of.assoc.is_empty())?;
            let args: Vec<Ty> = std::iter::once(b.ty).chain(t.args.iter().copied()).collect();
            for (_, m) in &of.methods {
                p.fns.get(m)?;
                methods.push((*m, args.clone()));
            }
        }
    }
    Some(methods)
}
