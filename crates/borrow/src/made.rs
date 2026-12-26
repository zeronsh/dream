use crate::check::Checker;
use crate::flow::{Flows, callback_type};
use crate::linear::is_by_hand;
use crate::props::{self, Props};
use crate::sets::Set;
use crate::token::Token;
use dream_base::{FxHashSet, sym};
use dream_thir::order::{children, stmt_children};
use dream_thir::reads::tracked;
use dream_thir::*;

#[derive(Default)]
struct Asked {
    makes: bool,
    fns: Vec<DefId>,
}

impl Asked {
    fn see(&mut self, p: &Program, props: &mut Props, sig: Option<&FnSig>, b: &Body, e: ExprId) {
        let x = &b.exprs[e];
        let mut open = |t: Ty| props.of(p, t) & (props::REFS | props::GENERIC) != 0 || matches!(t.kind(), TyKind::Fn(_) | TyKind::Closure(..));
        match x.kind {
            ExprKind::Call { callee, args, fails, .. } => {
                let args = &b.args[args];
                if !open(x.ty) && !open(fails) && !args.iter().any(|a| open(b.exprs[a.value].ty)) {
                    return;
                }
                args.iter().map(|a| b.exprs[a.value].ty).chain([x.ty]).for_each(|t| self.see_iterators(t));
                match callee {
                    Callee::Fn { def, .. } => self.fns.push(def),
                    Callee::Trait { method, .. } => self.makes |= !p.sig(method).needs.is_empty(),
                    Callee::Service { .. } => self.makes = true,
                    Callee::Value(f) => {
                        let none = Generics::default();
                        let known = callback_type(b.exprs[f].ty, sig.map_or(&none, |s| &s.generics));
                        self.makes |= !matches!(b.exprs[f].ty.kind(), TyKind::Closure(..)) && known.is_none_or(|f| !f.needs.is_empty());
                    }
                }
            }
            ExprKind::FnItem(def, _) => {
                if p.fns.get(&def).is_none_or(|sig| !sig.needs.is_empty()) {
                    self.fns.push(def);
                }
            }
            ExprKind::For { iter, source, .. } if open(b.exprs[iter].ty) => {
                self.see_iterators(b.exprs[iter].ty);
                if let IterSource::Next { method, .. } = source {
                    self.fns.push(method);
                }
            }
            ExprKind::PropagateResult { map: ErrorMap::From { def, .. }, .. } | ExprKind::Propagate { map: ErrorMap::From { def, .. }, .. } => self.fns.push(def),
            ExprKind::Const(..) | ExprKind::Comptime(_) | ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::AssignOp { .. } => self.makes |= open(x.ty),
            _ => {}
        }
    }
    fn see_iterators(&mut self, t: Ty) {
        t.any(&mut |t| {
            if let TyKind::Opaque(f, _) = t.kind() {
                self.fns.push(f);
            }
            false
        });
    }
}

impl Flows<'_> {
    pub fn makes_cells(&self, p: &Program, props: &mut Props, def: DefId) -> bool {
        if let Some(known) = self.known_to_make(def) {
            return known;
        }
        let mut seen: FxHashSet<DefId> = [def].into_iter().collect();
        let mut work = vec![def];
        let (makes, reads) = tracked(|| {
            while let Some(d) = work.pop() {
                match self.known_to_make(d) {
                    Some(true) => return true,
                    Some(false) => continue,
                    None => {}
                }
                let mut asked = Asked::default();
                if self.makes_on_its_own(p, props, d, &mut asked) || asked.makes {
                    return true;
                }
                work.extend(asked.fns.into_iter().filter(|f| seen.insert(*f)));
            }
            false
        });
        if makes {
            self.set_makes(def, true, reads);
        } else {
            seen.into_iter().for_each(|d| self.set_makes(d, false, reads.clone()));
        }
        makes
    }
    fn makes_on_its_own(&self, p: &Program, props: &mut Props, def: DefId, asked: &mut Asked) -> bool {
        let Some(sig) = p.fns.get(&def) else { return true };
        let is_declared = |d: DefId| p.traits.contains_key(&d) || p.services.contains_key(&d);
        let needs_any = !sig.needs.is_empty() || matches!(sig.flavor, FnFlavor::Comptime | FnFlavor::Macro);
        let Some(body) = self.bodies.body(def).filter(|_| !is_declared(p.defs[def].parent)) else { return needs_any || !p.fns.contains_key(&def) };
        if needs_any && is_by_hand(p, def, body) {
            let mut shown = sig.params.iter().map(|q| q.ty).chain([sig.ret]).chain(sig.generator).chain(sig.fails.iter().copied());
            if !p.is_std(def) || shown.any(|t| t.any(&mut |t| props.of(p, t) & props::REFS != 0 && !matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. }))) {
                return true;
            }
        }
        for (e, _) in body.exprs.iter_enumerated() {
            asked.see(p, props, Some(sig), body, e);
        }
        false
    }
}

impl Checker<'_> {
    fn is_made_of_cells(&mut self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        let p = self.p;
        if self.props(t) & props::O == 0 || seen.contains(&t) {
            return true;
        }
        seen.push(t);
        match t.kind() {
            TyKind::Tuple(ts) => ts.iter().all(|x| self.is_made_of_cells(*x, seen)),
            TyKind::Array(x, _) => self.is_made_of_cells(x, seen),
            TyKind::Adt(d, args) if p.lang.items.get(&sym::REF) == Some(&d) => self.is_made_of_cells(args[0], seen),
            TyKind::Adt(d, args) if seen.len() < 64 && p.adts.contains_key(&d) => {
                let fields: Vec<Ty> = p.adts[&d].variants.iter().flat_map(|v| &v.fields).map(|f| f.ty.subst(args)).collect();
                fields.into_iter().all(|x| self.is_made_of_cells(x, seen))
            }
            _ => false,
        }
    }
    pub fn only_homes_of_cells(&mut self, v: Set, t: Ty) -> Set {
        if self.props(t) & (props::REFS | props::GENERIC) != props::REFS || !self.is_made_of_cells(t, &mut vec![]) {
            return v;
        }
        self.where_cells_are_made(v)
    }
    pub fn where_cells_are_made(&mut self, v: Set) -> Set {
        for t in self.s.sets.get(v).to_vec() {
            if let Token::Region { handler } = self.s.tokens.all[t as usize]
                && self.is_alloc_handler(handler)
                && !self.may_make_cells(handler)
            {
                return self.where_cells_are_made_but(v, t);
            }
        }
        v
    }
    fn where_cells_are_made_but(&mut self, v: Set, but: u32) -> Set {
        let left = self.s.sets.filter(v, |t| t != but);
        self.where_cells_are_made(left)
    }
    pub fn where_cells_are_linked(&mut self, v: Set) -> Set {
        let v = self.where_cells_are_made(v);
        let caller = self.token(Token::Caller { alloc: true });
        let [caller] = *self.s.sets.get(caller) else { return v };
        if self.s.sets.get(v).len() < 2 || !self.s.sets.get(v).contains(&caller) || self.may_make_cells(LocalId::NONE) {
            return v;
        }
        self.s.sets.filter(v, |t| t != caller)
    }
    fn may_make_cells(&mut self, handler: LocalId) -> bool {
        if let Some(known) = self.makers.iter().find(|m| m.0 == handler) {
            return known.1;
        }
        let makes = self.scope_makes_cells(handler);
        self.makers.push((handler, makes));
        makes
    }
    fn scope_makes_cells(&mut self, handler: LocalId) -> bool {
        let (p, b) = (self.p, self.b);
        if handler == LocalId::NONE {
            let mut asked = Asked::default();
            b.exprs.iter_enumerated().for_each(|(e, _)| asked.see(p, &mut self.s.props, self.sig, b, e));
            return self.any_makes_cells(asked);
        }
        let starts = |s: &Stmt| matches!(s.kind, StmtKind::Provide { handler: h, .. } if h == handler);
        let found = b.exprs.iter_enumerated().find_map(|(_, x)| match x.kind {
            ExprKind::Block { stmts, tail } => b.stmts[stmts].iter().position(starts).map(|at| (stmts, at, tail)),
            _ => None,
        });
        let Some((stmts, at, tail)) = found else { return true };
        let mut work = vec![];
        b.stmts[stmts][at + 1..].iter().for_each(|s| stmt_children(s, &mut |e| work.push(e)));
        if tail.is_some() {
            work.push(tail);
        }
        let mut asked = Asked::default();
        while let Some(e) = work.pop() {
            asked.see(p, &mut self.s.props, self.sig, b, e);
            children(b, e, &mut |x| work.push(x));
        }
        self.any_makes_cells(asked)
    }
    fn any_makes_cells(&mut self, mut asked: Asked) -> bool {
        asked.fns.sort_unstable();
        asked.fns.dedup();
        asked.makes || asked.fns.into_iter().any(|f| self.flows.makes_cells(self.p, &mut self.s.props, f))
    }
}
