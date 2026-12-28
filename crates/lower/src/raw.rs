use crate::scan::{children, root_local};
use crate::hands::{Callbacks, Hands, is_a_loan};
use dream_base::BitSet;
use dream_thir::*;

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Raw {
    locals: BitSet,
    values: BitSet,
    is_freed_by_hand: bool,
}
impl Raw {
    pub fn is_freed_by_hand(&self) -> bool {
        self.is_freed_by_hand
    }
    pub fn has_local(&self, l: LocalId) -> bool {
        self.locals.contains(l.0 as usize)
    }
    pub fn has(&self, e: ExprId) -> bool {
        self.values.contains(e.0 as usize)
    }
}

struct Search<'a> {
    hands: &'a Hands,
    b: &'a Body,
    named: Callbacks,
    shows_nothing: &'a dyn Fn(Ty) -> bool,
    found: Raw,
    changed: bool,
}

pub fn values_seen_by_pointers(hands: &Hands, b: &Body, generics: Option<&Generics>, shows_nothing: &dyn Fn(Ty) -> bool) -> Raw {
    let mut s = search(hands, b, generics, shows_nothing);
    for (e, _) in b.exprs.iter_enumerated() {
        let written = if let ExprKind::Assign { place, .. } = b.exprs[e].kind { place } else { e };
        if s.is_from_a_pointer(written) || s.found.has(written) {
            s.found.values.insert(e.0 as usize);
        }
    }
    s.found.is_freed_by_hand = hands.free_in(&s.named, b);
    s.found
}

fn search<'a>(hands: &'a Hands, b: &'a Body, generics: Option<&Generics>, shows_nothing: &'a dyn Fn(Ty) -> bool) -> Search<'a> {
    let mut s = Search { hands, b, named: Callbacks::named_in(b, generics), shows_nothing, found: Raw::default(), changed: false };
    let roots: Vec<ExprId> = std::iter::once(b.value.0).filter(|e| e.is_some()).collect();
    roots.iter().for_each(|e| s.look(*e, false));
    loop {
        s.changed = false;
        roots.iter().for_each(|e| s.flow(*e));
        if !s.changed {
            return s;
        }
    }
}

pub fn is_number(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never)
}

impl Search<'_> {
    fn is_pointer(&self, e: ExprId) -> bool {
        matches!(self.b.exprs[e].ty.kind(), TyKind::Ptr(_))
    }
    fn uses_a_pointer(&self, e: ExprId) -> bool {
        use ExprKind::*;
        let is_an_act = matches!(self.b.exprs[e].kind, Call { .. } | Intrinsic { .. } | Adt { .. } | Tuple(_) | Array(_) | VecLit(_) | VecRepeat(..) | Repeat(..) | Binary(..) | Assign { .. } | AssignOp { .. } | Slice { .. } | Cast(_) | Interp { .. } | Coerce(..) | Is(..) | Field(..) | Index(..));
        if self.is_pointer(e) || !is_an_act {
            return self.is_pointer(e);
        }
        if matches!(self.b.exprs[e].kind, Intrinsic { op: dream_thir::Intrinsic::Dispose, .. }) {
            return true;
        }
        let mut found = false;
        children(self.b, e, &mut |x| found |= self.is_pointer(x));
        found
    }
    fn mark(&mut self, l: LocalId) {
        self.changed |= self.found.locals.insert(l.0 as usize);
    }
    fn look(&mut self, e: ExprId, inside: bool) {
        let b = self.b;
        let x = &b.exprs[e];
        let reads_a_pointer = self.is_pointer(e) && matches!(x.kind, ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Local(_));
        let inside = !reads_a_pointer && (inside || self.uses_a_pointer(e));
        if inside {
            self.found.values.insert(e.0 as usize);
            if let ExprKind::Local(l) = x.kind {
                self.mark(l);
            }
        }
        let gives_a_pointer_to = if let TyKind::Ptr(t) = x.ty.kind() { Some(t) } else { None };
        let of_a_closure = matches!(x.kind, ExprKind::Closure(_));
        if let ExprKind::Call { callee, args, .. } = x.kind
            && let Some(hand) = self.hands.at(callee)
        {
            b.args[args].iter().enumerate().filter(|(i, a)| hand.touches(*i) && !is_number(b.exprs[a.value].ty)).for_each(|(_, a)| self.look(a.value, true));
        }
        children(b, e, &mut |c| {
            let t = b.exprs[c].ty;
            let is_only_a_number = is_number(t) && gives_a_pointer_to != Some(t);
            self.look(c, inside && !of_a_closure && !is_only_a_number);
        });
    }
    fn is_from_a_pointer(&self, e: ExprId) -> bool {
        use ExprKind::*;
        let b = self.b;
        let from = |x: ExprId| x.is_some() && self.is_from_a_pointer(x);
        match b.exprs[e].kind {
            Local(l) => self.found.has_local(l),
            _ if b.exprs[e].ty == Ty::NEVER => false,
            Call { callee, args, .. } => {
                if self.uses_a_pointer(e) || matches!(callee, Callee::Value(f) if self.is_pointer(f)) || self.hands.at(callee).is_some_and(|h| h.gives_a_copy()) && !is_a_loan(b.exprs[e].ty) {
                    return true;
                }
                b.args[args].iter().any(|a| match b.exprs[a.value].kind {
                    Closure(_) | Coerce(Coercion::Closure, _) => from(a.value) || self.gives_what_a_pointer_gave(a.value),
                    Local(_) if self.named.closure(b, a.value).is_some() => self.gives_what_a_pointer_gave(a.value),
                    _ => a.mode != Mode::Read && from(a.value),
                })
            }
            Closure(c) => b.closures[c].captures.iter().any(|x| x.mode == Mode::Move && self.found.has_local(x.local)),
            Field(x, _) | Index(x, _) | Slice { base: x, .. } => self.uses_a_pointer(e) || from(x),
            Block { tail, .. } => from(tail),
            If { then, els, .. } => from(then) || from(els),
            Match { arms, .. } => b.arms[arms].iter().any(|a| from(a.body)),
            Catch { value, arms } | CatchResult { value, arms } => from(value) || b.arms[arms].iter().any(|a| from(a.body)),
            Loop { .. } => self.uses_a_pointer_below(e),
            Intrinsic { .. } | Adt { .. } | Tuple(_) | Array(_) | VecLit(_) | VecRepeat(..) | Repeat(..) | Coerce(..) | Cast(_) | Propagate { .. } | PropagateOption(_) | PropagateResult { .. } | ToResult(_) | ElseFail { .. } | ElseOption { .. } | ElseResult { .. } => {
                let mut found = self.uses_a_pointer(e);
                children(b, e, &mut |x| found = found || from(x));
                found
            }
            _ => false,
        }
    }
    fn uses_a_pointer_below(&self, e: ExprId) -> bool {
        let mut found = self.uses_a_pointer(e);
        children(self.b, e, &mut |x| found = found || self.uses_a_pointer_below(x));
        found
    }
    fn gives_what_a_pointer_gave(&self, e: ExprId) -> bool {
        let Some(c) = self.named.closure(self.b, e) else { return false };
        self.is_from_a_pointer(self.b.closures[c].body)
    }
    fn mark_pattern(&mut self, pat: PatId) {
        let mut found = vec![];
        if pat.is_some() {
            crate::pat::locals_of(self.b, pat, &mut found);
        }
        found.into_iter().for_each(|l| self.mark(l));
    }
    fn shown_in(&self, e: ExprId, found: &mut Vec<LocalId>) {
        if let ExprKind::Local(l) = self.b.exprs[e].kind
            && !is_number(self.b.locals[l].ty)
        {
            found.push(l);
        }
        children(self.b, e, &mut |x| {
            if !is_number(self.b.exprs[x].ty) {
                self.shown_in(x, found);
            }
        });
    }
    fn mark_values(&mut self, e: ExprId) {
        self.found.values.insert(e.0 as usize);
        let b = self.b;
        children(b, e, &mut |x| self.mark_values(x));
    }
    fn mark_shown_in(&mut self, from: ExprId) {
        self.mark_values(from);
        let mut shown = vec![];
        self.shown_in(from, &mut shown);
        shown.into_iter().for_each(|l| self.mark(l));
    }
    fn goes_back(&mut self, into: &[LocalId], from: ExprId) {
        if into.iter().any(|l| self.found.has_local(*l) && !(self.shows_nothing)(self.b.locals[*l].ty)) {
            self.mark_shown_in(from);
        }
    }
    fn binds(&mut self, pat: PatId, from: ExprId) {
        if self.is_from_a_pointer(from) {
            self.mark_pattern(pat);
        }
        let mut bound = vec![];
        if pat.is_some() {
            crate::pat::locals_of(self.b, pat, &mut bound);
        }
        self.goes_back(&bound, from);
        self.goes_back_from_loans(&bound, from);
    }
    fn goes_back_from_loans(&mut self, bound: &[LocalId], from: ExprId) {
        let is_lent = |l: &LocalId| self.found.has_local(*l) && matches!(self.b.locals[*l].kind, LocalKind::Borrow | LocalKind::MutBorrow | LocalKind::Param(Mode::Read | Mode::Mut)) || self.found.has_local(*l) && is_a_loan(self.b.locals[*l].ty);
        if bound.iter().any(is_lent) {
            self.mark_shown_in(from);
        }
    }
    fn flow(&mut self, e: ExprId) {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Block { stmts, .. } => {
                for s in &b.stmts[stmts] {
                    match s.kind {
                        StmtKind::Let { pat, init, .. } if init.is_some() => self.binds(pat, init),
                        StmtKind::Provide { handler, value, .. } => {
                            if self.is_from_a_pointer(value) {
                                self.mark(handler);
                            }
                            self.goes_back(&[handler], value);
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Assign { place, value } => {
                if let Some(root) = root_local(b, place) {
                    if self.is_from_a_pointer(value) {
                        self.mark(root);
                    }
                    self.goes_back(&[root], value);
                }
            }
            ExprKind::Match { scrut, arms, .. } | ExprKind::Catch { value: scrut, arms } | ExprKind::CatchResult { value: scrut, arms } => b.arms[arms].iter().for_each(|a| self.binds(a.pat, scrut)),
            ExprKind::Is(x, _, pat) => self.binds(pat, x),
            ExprKind::For { pat, iter, .. } => self.binds(pat, iter),
            ExprKind::Closure(c) => {
                for (pat, x) in b.closures[c].copies.iter() {
                    self.binds(*pat, *x);
                }
            }
            ExprKind::Call { args, .. } => self.flow_of_a_call(e, &b.args[args]),
            _ => {}
        }
        children(b, e, &mut |x| self.flow(x));
    }
    fn flow_of_a_call(&mut self, e: ExprId, args: &[Arg]) {
        let b = self.b;
        let gives = args.iter().any(|a| a.mode != Mode::Read && self.is_from_a_pointer(a.value));
        let changed: Vec<LocalId> = args.iter().filter(|a| a.mode == Mode::Mut).filter_map(|a| root_local(b, a.value)).collect();
        if gives {
            changed.iter().for_each(|l| self.mark(*l));
        }
        if !changed.is_empty() {
            self.goes_back(&changed, e);
        }
        let of_a_pointer = self.uses_a_pointer(e);
        let called = if let ExprKind::Call { callee: Callee::Value(f), .. } = b.exprs[e].kind { Some(f) } else { None };
        for f in called.into_iter().chain(args.iter().map(|a| a.value)) {
            let others = || args.iter().map(|a| a.value).filter(move |x| *x != f && !is_number(b.exprs[*x].ty));
            let is_freeing = self.hands.of_callback(&self.named, b, f).is_some_and(|h| (0..args.len()).any(|i| h.touches(i)));
            if is_freeing || (called == Some(f) || self.named.is_one(b.exprs[f].ty)) && self.hands.may_be_freed_by(&self.named, b, f) {
                others().for_each(|x| self.look(x, true));
            }
            let Some(c) = self.named.closure(b, f) else { continue };
            for p in &b.closures[c].params {
                let mut bound = vec![p.local];
                if p.pat.is_some() {
                    crate::pat::locals_of(b, p.pat, &mut bound);
                }
                others().for_each(|x| self.goes_back_from_loans(&bound, x));
                if !gives && !of_a_pointer {
                    continue;
                }
                if gives || b.locals[p.local].kind == LocalKind::Param(Mode::Move) {
                    self.mark(p.local);
                    self.mark_pattern(p.pat);
                }
            }
        }
    }
}
