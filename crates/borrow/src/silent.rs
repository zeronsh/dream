use crate::check::Checker;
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
}

fn silent_type(t: Ty) -> Option<Ty> {
    let mut found = None;
    t.any(&mut |x| {
        if let TyKind::Fn(ft) = x.kind()
            && found.is_none()
            && !ft.params.is_empty()
        {
            found = Some((x, Origin::of(ft.from, Origin::RESULT).is_none() && !ft.ret.is_unit()));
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
    fn parameter(&self, def: DefId, sig: &FnSig, i: usize) -> Option<Silent> {
        let q = sig.params.get(i)?;
        let ty = match (q.ty.kind(), flow::callback_type(q.ty, &sig.generics)) {
            (TyKind::Param(..), Some(ft)) => Ty::func_like(ft.kind, ft.params, ft.ret, ft.needs, ft.fails, ft.from, ft.like),
            _ => q.ty,
        };
        self.declared_here(def, q.name.to_string(), q.silent, ty)
    }
    fn declared_here(&self, def: DefId, name: String, at: Span, ty: Ty) -> Option<Silent> {
        let package = |d: DefId| self.p.defs[self.module_of(d)].name.as_str().split('.').next().map(str::to_owned);
        (!at.is_none() && !self.p.is_std(def) && package(def) == package(self.def)).then(|| silent_type(ty)).flatten().map(|ty| Silent { name, at, ty })
    }
    fn silent_at(&self, e: ExprId) -> Option<Silent> {
        match self.b.exprs[e].kind {
            ExprKind::Coerce(_, x) | ExprKind::Index(x, _) => self.silent_at(x),
            ExprKind::Local(l) => self.parameter(self.def, self.sig?, self.param_index(l)?),
            ExprKind::Field(b, i) => {
                let mut t = self.ty(b);
                while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
                    t = x;
                }
                let TyKind::Adt(d, _) = t.kind() else { return self.silent_at(b) };
                let f = self.p.adts.get(&d)?.variants.first()?.fields.get(i as usize)?;
                self.declared_here(d, format!("{}.{}", self.p.defs[d].name, f.name), f.silent, f.ty)
            }
            _ => None,
        }
    }
    fn silent_within(&self, t: Ty, out: &mut Vec<Silent>, seen: &mut Vec<Ty>) {
        if seen.len() >= MOST_INSIDE || seen.contains(&t) {
            return;
        }
        seen.push(t);
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => self.silent_within(x, out, seen),
            TyKind::Fn(ft) => self.silent_within(ft.ret, out, seen),
            TyKind::Tuple(ts) => ts.iter().for_each(|t| self.silent_within(*t, out, seen)),
            TyKind::Adt(d, args) => {
                args.iter().for_each(|t| self.silent_within(*t, out, seen));
                let Some(a) = self.p.adts.get(&d).filter(|_| !self.p.is_std(d)) else { return };
                for f in a.variants.iter().flat_map(|v| &v.fields) {
                    match self.declared_here(d, format!("{}.{}", self.p.defs[d].name, f.name), f.silent, f.ty) {
                        Some(s) => out.push(s),
                        None => self.silent_within(f.ty.subst(args), out, seen),
                    }
                }
            }
            _ => {}
        }
    }
    pub fn note_silent(&mut self, callee: Callee, sig: Option<&FnSig>, first: usize, v: Val, t: Ty) {
        if self.props(t) & (props::V0 | props::V1) == 0 {
            return;
        }
        let mut found = vec![];
        if let Callee::Value(f) = callee
            && self.closure_given_by(f).is_none()
        {
            found.extend(self.silent_at(f));
        }
        for i in first..self.pending.len() {
            let op = self.pending[i];
            if op.expr.is_none() {
                continue;
            }
            let declared = if let (Callee::Fn { def, .. }, Some(sig)) = (callee, sig) { self.parameter(def, sig, i - first) } else { None };
            if self.closure_given_by(op.expr).is_some() || self.closure_in(op.expr).is_some() {
                if let Some(q) = declared {
                    let shown = op.val.all(&mut self.s.sets);
                    let views = v.views(&mut self.s.sets);
                    let views = self.s.sets.without(views, shown);
                    self.silent.push((views, vec![q]));
                }
                continue;
            }
            if !flow::holds_a_callback(self.p, op.ty) {
                continue;
            }
            let known = found.len();
            found.extend(self.silent_at(op.expr));
            if found.len() == known {
                self.silent_within(op.ty, &mut found, &mut vec![]);
            }
            if found.len() == known {
                found.extend(declared);
            }
        }
        if !found.is_empty() {
            let views = v.views(&mut self.s.sets);
            self.silent.push((views, found));
        }
    }
    pub fn lead_to_a_silent_type(&self, d: Diag, t: u32) -> Diag {
        let root = |t: u32| match self.s.tokens.all.get(t as usize) {
            Some(Token::Loan { root, .. }) => Some(*root),
            _ => None,
        };
        let holds = |s: Set| self.s.sets.get(s).iter().any(|x| *x == t || root(*x).is_some() && root(*x) == root(t));
        match self.silent.iter().rev().find(|x| holds(x.0)) {
            Some((_, found)) => found.iter().fold(d, |d, s| self.say_it_takes_nothing(d, s)),
            None => d,
        }
    }
    pub fn lead_to_the_type_of(&self, d: Diag, given: ExprId) -> Diag {
        match self.silent_at(given) {
            Some(s) => self.say_it_takes_nothing(d, &s),
            None => d,
        }
    }
    fn say_it_takes_nothing(&self, d: Diag, s: &Silent) -> Diag {
        let TyKind::Fn(ft) = s.ty.kind() else { return d };
        if d.fix.iter().any(|f| f.0 == s.at) {
            return d;
        }
        let from: Vec<Origin> = ft.from.iter().copied().chain([Origin { into: Origin::RESULT, from: 0 }]).collect();
        let whole = Ty::func_like(ft.kind, ft.params, ft.ret, ft.needs, ft.fails, &from, ft.like);
        let d = d.note(format!("the type of `{}` does not say where its result comes from, so it counts as a view of what `{0}` is handed; if it never is one, the type can say so: `{}`", s.name, self.p.ty_str(whole)));
        d.replace(s.at, TAKES_NOTHING)
    }
}
