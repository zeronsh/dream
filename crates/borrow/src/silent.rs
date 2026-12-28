use crate::check::{Checker, Shared};
use crate::flow;
use crate::props;
use crate::sets::Set;
use crate::state::Val;
use crate::token::Token;
use dream_base::{Diag, Span};
use dream_thir::*;

pub const TAKES_NOTHING: &str = " from ()";
const MOST_INSIDE: usize = 8;

#[derive(Clone)]
pub struct Silent {
    name: String,
    at: Span,
    ty: Ty,
    into: u32,
}

pub struct Lent {
    views: Set,
    callbacks: Set,
    by: Vec<Silent>,
}

fn silent_type(t: Ty, into: u32) -> Option<Ty> {
    let mut found = None;
    t.any(&mut |x| {
        if let TyKind::Fn(ft) = x.kind()
            && found.is_none()
            && !ft.params.is_empty()
        {
            found = Some((x, Origin::of(ft.from, into).is_none() && if into == Origin::ERROR { !ft.fails.is_empty() } else { !ft.ret.is_unit() }));
        }
        found.is_some()
    });
    found.filter(|x| x.1).map(|x| x.0)
}

impl Checker<'_> {
    fn module_of(&self, mut d: DefId) -> DefId {
        while self.p.defs[d].parent.is_some() {
            d = self.p.defs[d].parent;
        }
        d
    }
    fn parameter(&self, def: DefId, sig: &FnSig, i: usize, into: u32) -> Option<Silent> {
        let q = sig.params.get(i)?;
        let ty = match (q.ty.kind(), flow::callback_type(q.ty, &sig.generics)) {
            (TyKind::Param(..), Some(ft)) => Ty::func_like(ft.kind, ft.params, ft.ret, ft.needs, ft.fails, ft.from, ft.like),
            _ => q.ty,
        };
        self.declared_here(def, q.name.to_string(), (sig.silent_ends(i), into), ty)
    }
    fn declared_here(&self, def: DefId, name: String, (ends, into): ([Span; 2], u32), ty: Ty) -> Option<Silent> {
        let at = ends[(into == Origin::ERROR) as usize];
        let package = |d: DefId| self.p.defs[self.module_of(d)].name.as_str().split('.').next().map(str::to_owned);
        (!at.is_none() && !self.p.is_std(def) && package(def) == package(self.def)).then(|| silent_type(ty, into)).flatten().map(|ty| Silent { name, at, ty, into })
    }
    fn silent_at(&self, e: ExprId, into: u32) -> Option<Silent> {
        match self.b.exprs[e].kind {
            ExprKind::Coerce(_, x) | ExprKind::Index(x, _) => self.silent_at(x, into),
            ExprKind::Local(l) => self.parameter(self.def, self.sig?, self.param_index(l)?, into),
            ExprKind::Field(b, i) => {
                let mut t = self.ty(b);
                while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
                    t = x;
                }
                let TyKind::Adt(d, _) = t.kind() else { return self.silent_at(b, into) };
                let f = self.p.adts.get(&d)?.variants.first()?.fields.get(i as usize)?;
                self.declared_here(d, format!("{}.{}", self.p.defs[d].name, f.name), (f.silent, into), f.ty)
            }
            _ => None,
        }
    }
    fn silent_within(&self, t: Ty, into: u32, out: &mut Vec<Silent>, seen: &mut Vec<Ty>) {
        if seen.len() >= MOST_INSIDE || seen.contains(&t) {
            return;
        }
        seen.push(t);
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => self.silent_within(x, into, out, seen),
            TyKind::Fn(ft) => self.silent_within(ft.ret, into, out, seen),
            TyKind::Tuple(ts) => ts.iter().for_each(|t| self.silent_within(*t, into, out, seen)),
            TyKind::Adt(d, args) => {
                args.iter().for_each(|t| self.silent_within(*t, into, out, seen));
                let Some(a) = self.p.adts.get(&d).filter(|_| !self.p.is_std(d)) else { return };
                for f in a.variants.iter().flat_map(|v| &v.fields) {
                    match self.declared_here(d, format!("{}.{}", self.p.defs[d].name, f.name), (f.silent, into), f.ty) {
                        Some(s) => out.push(s),
                        None => self.silent_within(f.ty.subst(args), into, out, seen),
                    }
                }
            }
            _ => {}
        }
    }
    pub fn note_silent(&mut self, callee: Callee, sig: Option<&FnSig>, first: usize, (v, t): (Val, Ty), into: u32) {
        if self.props(t) & (props::V0 | props::V1) == 0 {
            return;
        }
        let (mut found, mut callbacks) = (vec![], Set::EMPTY);
        if let Callee::Value(f) = callee
            && self.closure_given_by(f).is_none()
        {
            found.extend(self.silent_at(f, into));
        }
        for i in first..self.pending.len() {
            let op = self.pending[i];
            if op.expr.is_none() {
                continue;
            }
            let declared = if let (Callee::Fn { def, .. }, Some(sig)) = (callee, sig) { self.parameter(def, sig, i - first, into) } else { None };
            if self.closure_given_by(op.expr).is_some() || self.closure_in(op.expr).is_some() {
                if let Some(q) = declared {
                    let shown = op.val.all(&mut self.s.sets);
                    let views = v.views(&mut self.s.sets);
                    let views = self.s.sets.without(views, shown);
                    self.silent.push(Lent { views, callbacks: shown, by: vec![q] });
                }
                continue;
            }
            if !flow::holds_a_callback(self.p, op.ty) {
                continue;
            }
            let known = found.len();
            found.extend(self.silent_at(op.expr, into));
            if found.len() == known {
                self.silent_within(op.ty, into, &mut found, &mut vec![]);
            }
            if found.len() == known {
                found.extend(declared);
            }
            if found.len() > known {
                let shown = op.val.all(&mut self.s.sets);
                callbacks = self.s.sets.union(callbacks, shown);
            }
        }
        if !found.is_empty() {
            let views = v.views(&mut self.s.sets);
            let given: Vec<Span> = self.pending[first..].iter().filter(|op| op.expr.is_some() && flow::holds_a_callback(self.p, op.ty)).map(|op| self.span(op.expr)).collect();
            let of_callback = |t: u32| matches!(self.s.tokens.all[t as usize], Token::Loan { site, .. } if given.iter().any(|g| g.lo <= site.lo && site.hi <= g.hi));
            let places = self.s.sets.filter(views, of_callback);
            callbacks = self.s.sets.union(callbacks, places);
            self.silent.push(Lent { views, callbacks, by: found });
        }
    }
    pub fn lead_to_a_silent_type(&self, d: Diag, t: u32, ends: bool) -> Diag {
        let root = |t: u32| match self.s.tokens.all.get(t as usize) {
            Some(Token::Loan { root, .. }) => Some(*root),
            _ => None,
        };
        let holds = |s: Set| self.s.sets.get(s).iter().any(|x| *x == t || root(*x).is_some() && root(*x) == root(t));
        let begins = |t: u32| match self.s.tokens.all.get(t as usize) {
            Some(Token::Loan { root, site, .. }) => match self.b.locals.raw.get(*root as usize) {
                Some(l) if matches!(l.kind, LocalKind::Param(_)) => None,
                Some(l) => Some(l.span.lo),
                None => Some(site.lo),
            },
            _ => None,
        };
        let block = begins(t).and_then(|at| self.b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Block { .. }) && e.span.lo <= at && at < e.span.hi).map(|e| e.span).min_by_key(|s| s.hi - s.lo));
        let ends_too = |c: u32| ends && begins(c).is_some_and(|at| block.is_none_or(|b| b.lo <= at && at < b.hi));
        match self.silent.iter().rev().find(|x| holds(x.views)) {
            Some(x) if !self.s.sets.get(x.callbacks).iter().any(|c| *c == t || self.s.sets.get(x.views).contains(c) && ends_too(*c)) => x.by.iter().fold(d, |d, s| self.say_it_takes_nothing(d, s)),
            _ => d,
        }
    }
    pub fn lead_to_the_type_of(&self, d: Diag, given: ExprId, into: u32) -> Diag {
        match self.silent_at(given, into) {
            Some(s) => self.say_it_takes_nothing(d, &s),
            None => d,
        }
    }
    fn say_it_takes_nothing(&self, d: Diag, s: &Silent) -> Diag {
        let TyKind::Fn(ft) = s.ty.kind() else { return d };
        if self.s.asks_what_closures_show || self.s.tells_nobody || d.fix.iter().any(|f| f.0 == s.at) || self.s.without.is_none() && !self.all_take_nothing(s.at, s.into) {
            return d;
        }
        let from: Vec<Origin> = ft.from.iter().copied().chain([Origin { into: s.into, from: 0 }]).collect();
        let whole = Ty::func_like(ft.kind, ft.params, ft.ret, ft.needs, ft.fails, &from, ft.like);
        let what = if s.into == Origin::ERROR { "error" } else { "result" };
        let d = d.note(format!("the type of `{}` does not say where its {what} comes from, so it counts as a view of what `{0}` is handed; if it never is one, the type can say so: `{}`", s.name, self.p.ty_str(whole)));
        d.replace(s.at, TAKES_NOTHING)
    }
    fn all_take_nothing(&self, at: Span, into: u32) -> bool {
        let known = self.takes_nothing.borrow_mut().insert(at, true);
        if let Some(known) = known {
            self.takes_nothing.borrow_mut().insert(at, known);
            return known;
        }
        let all = self.p.defs.ids().filter(|d| !self.p.is_std(*d)).all(|d| self.flows.bodies.body(d).is_none_or(|b| self.given_in_take_nothing(d, b, at, into)));
        self.takes_nothing.borrow_mut().insert(at, all);
        all
    }
    fn given_in_take_nothing(&self, def: DefId, b: &Body, at: Span, into: u32) -> bool {
        let which = (into == Origin::ERROR) as usize;
        let mut closures = vec![];
        let mut look = |silent: [Span; 2], value: ExprId| silent[which] != at || self.may_take_nothing(def, b, into, value, &mut closures);
        let field = |t: Ty, variant: u32, i: u32| match t.kind() {
            TyKind::Adt(d, _) => self.p.adts.get(&d)?.variants.get(variant as usize)?.fields.get(i as usize).map(|f| f.silent),
            _ => None,
        };
        let is_fine = b.exprs.iter().all(|e| match e.kind {
            ExprKind::Adt { variant, fields, .. } => b.field_inits[fields].iter().all(|f| field(e.ty, variant, f.field).is_none_or(|silent| look(silent, f.value))),
            ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, args, .. } => {
                let sig = self.p.sig(def);
                (0..sig.params.len()).zip(&b.args[args]).all(|(i, a)| look(sig.silent_ends(i), a.value))
            }
            ExprKind::Assign { place, value } => match b.exprs[place].kind {
                ExprKind::Field(of, i) => field(b.exprs[of].ty, 0, i).is_none_or(|silent| look(silent, value)),
                _ => true,
            },
            _ => true,
        });
        if !is_fine || closures.is_empty() {
            return is_fine;
        }
        let mut shared = Shared { asks_what_closures_show: true, ..Shared::default() };
        let shown = crate::check_body(self.p, self.flows, &mut shared, def, b).shown_by_closures;
        closures.iter().all(|c| shown.get(c.0 as usize).is_none_or(|x| x[which] == 0))
    }
    fn may_take_nothing(&self, def: DefId, b: &Body, into: u32, e: ExprId, closures: &mut Vec<ClosureId>) -> bool {
        let t = b.exprs[e].ty;
        if let TyKind::Closure(d, i, _) = t.kind() {
            closures.extend(Some(ClosureId(i)).filter(|_| d == def));
            return d == def;
        }
        let mut all = |list: &[ExprId]| list.iter().all(|x| self.may_take_nothing(def, b, into, *x, closures));
        match b.exprs[e].kind {
            ExprKind::Coerce(_, x) | ExprKind::Repeat(x, _) | ExprKind::VecRepeat(x, _) => all(&[x]),
            ExprKind::Array(list) | ExprKind::Tuple(list) | ExprKind::VecLit(list) => all(&b.expr_lists[list]),
            ExprKind::Adt { fields, base, .. } if base.is_none() => all(&b.field_inits[fields].iter().map(|f| f.value).collect::<Vec<_>>()),
            ExprKind::FnItem(d, _) => Origin::of(&self.p.sig(d).from, into).is_none_or(|from| from == 0),
            _ if silent_type(t, into).is_none() => true,
            ExprKind::Local(l) => match b.params.iter().position(|q| *q == l) {
                Some(i) => {
                    let ends = self.p.fns.get(&def).map(|f| f.silent_ends(i)[(into == Origin::ERROR) as usize]);
                    ends.is_some_and(|at| !at.is_none() && self.all_take_nothing(at, into))
                }
                None => {
                    let written = b.stmts.raw.iter().find_map(|s| match s.kind {
                        StmtKind::Let { pat, init, .. } if init.is_some() && matches!(b.pats[pat].kind, PatKind::Bind { local, sub } if local == l && sub.is_none()) => Some(init),
                        _ => None,
                    });
                    written.is_some_and(|init| all(&[init]))
                }
            },
            _ => false,
        }
    }
}
