use crate::resolve::LARGEST;
use dream_base::Span;
use dream_thir::{Bound, Program, Ty, TyKind, Tys, flags};
use std::cell::Cell;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Any,
    Int,
    Float,
}
#[derive(Clone, Copy)]
struct Var {
    value: Ty,
    kind: Kind,
    rank: u8,
    span: Span,
    raises: Ty,
}
const OPEN: Ty = Ty(u32::MAX);

fn errors(set: Ty) -> Tys {
    if let TyKind::ErrorSet(ts) = set.kind() { ts } else { &[] }
}

#[derive(Default)]
pub struct Infer<'a> {
    known: Option<(&'a Program, &'a [Bound])>,
    vars: Vec<Var>,
    trail: Vec<(u32, Var)>,
    tys: Vec<Ty>,
    probing: u32,
    overlaps: bool,
    outgrown: Cell<bool>,
}
pub trait Fresh {
    fn fresh(&mut self, kind: Kind, span: Span) -> Ty;
}
impl Fresh for Infer<'_> {
    fn fresh(&mut self, kind: Kind, span: Span) -> Ty {
        self.fresh(kind, span)
    }
}
#[derive(Clone, Copy)]
pub struct Snapshot(usize);

impl<'a> Infer<'a> {
    pub fn reset(&mut self, p: &'a Program, env: &'a [Bound]) {
        self.known = Some((p, env));
        self.vars.clear();
        self.trail.clear();
        self.outgrown.set(false);
    }
    pub fn is_outgrown(&self) -> bool {
        self.outgrown.get()
    }
    pub fn outgrown(&self) -> bool {
        self.outgrown.take()
    }
    pub fn overlapping(p: &'a Program) -> Self {
        Infer { known: Some((p, &[])), overlaps: true, ..Infer::default() }
    }
    fn reads_as_itself(&self, t: Ty) -> bool {
        if self.overlaps { self.settles_copy(t) != Some(false) } else { self.is_copy(t) }
    }
    pub fn fresh(&mut self, kind: Kind, span: Span) -> Ty {
        let i = self.vars.len();
        self.vars.push(Var { value: OPEN, kind, rank: 0, span, raises: OPEN });
        if i == self.tys.len() {
            self.tys.push(Ty::new(TyKind::Infer(i as u32)));
        }
        self.tys[i]
    }
    pub fn span(&self, i: u32) -> Span {
        self.vars[i as usize].span
    }
    pub fn kind(&self, t: Ty) -> Option<Kind> {
        match t.kind() {
            TyKind::Infer(i) => Some(self.vars[i as usize].kind),
            _ => None,
        }
    }
    pub fn is_open(&self, t: Ty) -> bool {
        self.kind(self.shallow(t)) == Some(Kind::Any)
    }
    #[inline]
    pub fn shallow(&self, t: Ty) -> Ty {
        if t.has(flags::INFER | flags::VIEW) { self.follow(t) } else { t }
    }
    fn follow(&self, mut t: Ty) -> Ty {
        loop {
            match t.kind() {
                TyKind::Infer(i) => {
                    let v = self.vars[i as usize].value;
                    if v == OPEN {
                        return t;
                    }
                    t = v;
                }
                TyKind::View(x) => return self.view(self.shallow(x)),
                _ => return t,
            }
        }
    }
    pub fn as_given(&self, t: Ty) -> Ty {
        match t.kind() {
            TyKind::Infer(i) if self.vars[i as usize].value != OPEN => self.as_given(self.vars[i as usize].value),
            _ if t.has(flags::INFER) => t.map(&mut |x| self.as_given(x)),
            _ => t,
        }
    }
    pub fn view(&self, t: Ty) -> Ty {
        if self.is_copy(t) { t } else { Ty::view(t) }
    }
    pub fn is_copy(&self, t: Ty) -> bool {
        self.is_copy_when_known(self.zonk(t))
    }
    fn is_copy_when_known(&self, zonked: Ty) -> bool {
        let t = self.defaults_in(zonked);
        self.known.is_some_and(|(p, env)| crate::resolve::is_copy_in(p, env, t))
    }
    pub fn settles_copy(&self, t: Ty) -> Option<bool> {
        self.settles(t, crate::resolve::is_copy_in)
    }
    pub fn settles(&self, t: Ty, holds: impl Fn(&Program, &[Bound], Ty) -> bool) -> Option<bool> {
        let t = self.with_defaults(t);
        let holds = |t: Ty| self.known.is_some_and(|(p, env)| holds(p, env, t));
        if holds(t) {
            return Some(true);
        }
        fn at_best(t: Ty) -> Ty {
            if matches!(t.kind(), TyKind::Infer(_)) { Ty::UNIT } else { t.map(&mut at_best) }
        }
        if holds(at_best(t)) { None } else { Some(false) }
    }
    fn with_defaults(&self, t: Ty) -> Ty {
        self.defaults_in(self.zonk(t))
    }
    fn defaults_in(&self, t: Ty) -> Ty {
        if !t.has(flags::INFER) {
            return t;
        }
        match self.kind(t) {
            Some(Kind::Int) => Ty::I64,
            Some(Kind::Float) => Ty::F64,
            Some(Kind::Any) => t,
            None => t.map(&mut |x| self.defaults_in(x)),
        }
    }
    pub fn zonk(&self, t: Ty) -> Ty {
        if !t.has(flags::INFER | flags::VIEW) {
            return t;
        }
        match t.kind() {
            TyKind::Infer(i) => {
                let v = self.vars[i as usize].value;
                if v == OPEN { t } else { self.zonk(v) }
            }
            TyKind::View(x) => {
                let x = self.zonk(x);
                if self.is_copy_when_known(x) { x } else { Ty::view(x) }
            }
            _ if self.outgrown.get() => Ty::ERROR,
            _ => {
                let t = t.map(&mut |x| self.zonk(x));
                if t.size() <= 10 * LARGEST {
                    return t;
                }
                self.outgrown.set(true);
                Ty::ERROR
            }
        }
    }
    fn set(&mut self, i: u32, v: Var) {
        if self.probing > 0 {
            self.trail.push((i, self.vars[i as usize]));
        }
        self.vars[i as usize] = v;
    }
    pub fn open_var(&self, t: Ty) -> Option<u32> {
        match self.shallow(t).kind() {
            TyKind::Infer(i) if self.vars[i as usize].kind == Kind::Any => Some(i),
            _ => None,
        }
    }
    pub fn bound_to(&self, i: u32) -> bool {
        let v = self.vars[i as usize].value;
        v != OPEN && !matches!(v.kind(), TyKind::Infer(_))
    }
    pub fn leads_through(&self, t: Ty, i: u32) -> bool {
        t.any(&mut |x| match x.kind() {
            TyKind::Infer(j) => j == i || self.vars[j as usize].value != OPEN && self.leads_through(self.vars[j as usize].value, i),
            _ => false,
        })
    }
    pub fn rebind(&mut self, i: u32, value: Ty) -> Ty {
        let was = self.vars[i as usize];
        self.set(i, Var { value, ..was });
        was.value
    }
    pub fn snapshot(&mut self) -> Snapshot {
        self.probing += 1;
        Snapshot(self.trail.len())
    }
    pub fn commit(&mut self, _: Snapshot) {
        self.probing -= 1;
        if self.probing == 0 {
            self.trail.clear();
        }
    }
    pub fn rollback(&mut self, s: Snapshot) {
        while self.trail.len() > s.0 {
            let (i, v) = self.trail.pop().unwrap();
            self.vars[i as usize] = v;
        }
        self.probing -= 1;
    }
    fn occurs(&self, i: u32, t: Ty) -> bool {
        if !t.has(flags::INFER) {
            return false;
        }
        match t.kind() {
            TyKind::Infer(j) => {
                let v = self.vars[j as usize].value;
                if v == OPEN { i == j } else { self.occurs(i, v) }
            }
            _ => {
                let mut found = false;
                t.map(&mut |x| {
                    found = found || self.occurs(i, x);
                    x
                });
                found
            }
        }
    }
    fn bind(&mut self, i: u32, t: Ty) -> bool {
        let v = self.vars[i as usize];
        if let TyKind::Infer(j) = t.kind() {
            let w = self.vars[j as usize];
            let kind = match (v.kind, w.kind) {
                (Kind::Any, k) | (k, Kind::Any) => k,
                (Kind::Float, _) | (_, Kind::Float) => Kind::Float,
                _ => Kind::Int,
            };
            let (child, root, held, kept, to) = if v.rank > w.rank { (j, i, w, v, self.tys[i as usize]) } else { (i, j, v, w, t) };
            let rank = kept.rank + (v.rank == w.rank) as u8;
            let raises = match (held.raises, kept.raises) {
                (OPEN, x) | (x, OPEN) => x,
                (x, y) => Ty::error_set(&[errors(x), errors(y)].concat()),
            };
            if kind != kept.kind || rank != kept.rank || raises != kept.raises {
                self.set(root, Var { kind, rank, raises, ..kept });
            }
            self.set(child, Var { value: to, ..held });
            return true;
        }
        let holds_all = v.raises == OPEN || t == Ty::ERROR || t.has(flags::INFER) || errors(v.raises).iter().all(|x| *x == t || errors(t).contains(x));
        let ok = match v.kind {
            Kind::Any => holds_all && !self.occurs(i, t),
            Kind::Int => t.is_numeric() || t == Ty::ERROR,
            Kind::Float => t.is_float() || t == Ty::ERROR,
        };
        if ok {
            self.set(i, Var { value: t, ..v });
        }
        ok
    }
    fn behind(&self, t: Ty) -> Ty {
        match self.shallow(t).kind() {
            TyKind::View(x) | TyKind::MutRef(x) => self.behind(x),
            _ => self.shallow(t),
        }
    }
    pub fn raises(&self, t: Ty) -> Option<Tys> {
        match self.shallow(t).kind() {
            TyKind::Infer(i) => Some(self.vars[i as usize].raises).filter(|r| *r != OPEN).map(errors),
            _ => None,
        }
    }
    pub fn raise(&mut self, t: Ty, more: &[Ty]) {
        let known = self.raises(t).unwrap_or(&[]);
        if let TyKind::Infer(i) = self.shallow(t).kind() {
            self.set(i, Var { raises: Ty::error_set(&[known, more].concat()), ..self.vars[i as usize] });
        }
    }
    pub fn raises_no_more(&mut self, t: Ty) -> Ty {
        let set = self.behind(t);
        if let Some(all) = self.raises(set) {
            self.unify(set, if let [one] = all { *one } else { Ty::error_set(all) });
        }
        self.shallow(t)
    }
    pub fn unify(&mut self, a: Ty, b: Ty) -> bool {
        let (a, b) = (self.shallow(a), self.shallow(b));
        if a == b {
            return true;
        }
        let (ka, kb) = (a.kind(), b.kind());
        match (ka, kb) {
            (TyKind::Infer(i), k) => {
                return match k {
                    TyKind::View(x) if self.vars[i as usize].kind != Kind::Any || self.overlaps && self.shallow(x) == a => self.unify(a, x),
                    _ => self.bind(i, b),
                };
            }
            (_, TyKind::Infer(_)) => return self.unify(b, a),
            (TyKind::Error, _) | (_, TyKind::Error) => {
                self.give_up(if a == Ty::ERROR { b } else { a });
                return true;
            }
            (TyKind::View(x), TyKind::View(y)) => return self.unify(x, y),
            (TyKind::View(x), _) => return self.reads_as_itself(b) && self.unify(x, b),
            (_, TyKind::View(y)) => return self.reads_as_itself(a) && self.unify(a, y),
            (TyKind::Assoc { .. }, _) | (_, TyKind::Assoc { .. }) if self.overlaps => return true,
            _ => {}
        }
        const OPEN_TYPE: u16 = flags::INFER | flags::ERROR | flags::VIEW;
        if !(a.has(OPEN_TYPE) || b.has(OPEN_TYPE)) {
            return false;
        }
        match (ka, kb) {
            (TyKind::MutRef(x), TyKind::MutRef(y)) if self.shallow(x).is_lent_behind() != self.shallow(y).is_lent_behind() => false,
            (TyKind::Slice(x), TyKind::Slice(y)) | (TyKind::MutRef(x), TyKind::MutRef(y)) | (TyKind::Ptr(x), TyKind::Ptr(y)) => self.unify(x, y),
            (TyKind::Array(x, n), TyKind::Array(y, m)) | (TyKind::Simd(x, n), TyKind::Simd(y, m)) => self.unify(x, y) && self.unify(n, m),
            (TyKind::Tuple(x), TyKind::Tuple(y)) | (TyKind::Any(x), TyKind::Any(y)) => self.unify_all(x, y),
            (TyKind::Adt(d, x), TyKind::Adt(e, y)) | (TyKind::Service(d, x), TyKind::Service(e, y)) | (TyKind::Opaque(d, x), TyKind::Opaque(e, y)) => d == e && self.unify_all(x, y),
            (TyKind::Closure(d, i, x), TyKind::Closure(e, j, y)) => d == e && i == j && self.unify_all(x, y),
            (TyKind::Assoc { of, trait_, args, name }, TyKind::Assoc { of: o2, trait_: t2, args: a2, name: n2 }) => trait_ == t2 && name == n2 && self.unify(of, o2) && self.unify_all(args, a2),
            (TyKind::ErrorSet(x), TyKind::ErrorSet(y)) => self.unify_all(x, y),
            (TyKind::Fn(f), TyKind::Fn(g)) => {
                f.kind == g.kind
                    && f.like == g.like
                    && f.from == g.from
                    && f.params.len() == g.params.len()
                    && f.params.iter().zip(g.params).all(|(x, y)| x.0 == y.0 && self.unify(x.1, y.1))
                    && self.unify(f.ret, g.ret)
                    && self.unify_all(f.needs, g.needs)
                    && self.unify_errors(f.fails, g.fails)
            }
            _ => false,
        }
    }
    pub fn give_up(&mut self, t: Ty) {
        let mut open = vec![];
        self.zonk(t).any(&mut |x| {
            open.extend(if let TyKind::Infer(i) = x.kind() { Some(i) } else { None });
            false
        });
        for i in open {
            let v = self.vars[i as usize];
            if v.kind == Kind::Any {
                self.set(i, Var { value: Ty::ERROR, ..v });
            }
        }
    }
    fn unify_errors(&mut self, a: &[Ty], b: &[Ty]) -> bool {
        let known = |s: &Self, ts: &[Ty]| -> Vec<Ty> {
            let each = |t: &Ty| match s.shallow(*t).kind() {
                TyKind::ErrorSet(all) => all.to_vec(),
                _ => vec![s.shallow(*t)],
            };
            ts.iter().flat_map(each).collect()
        };
        let (a, b) = (known(self, a), known(self, b));
        let (open, all) = if a.iter().any(|t| matches!(t.kind(), TyKind::Infer(_))) { (&a, &b) } else { (&b, &a) };
        let listed: Vec<Ty> = open.iter().copied().filter(|t| !matches!(t.kind(), TyKind::Infer(_))).collect();
        if open.len() != listed.len() + 1 || all.iter().any(|t| t.has(flags::INFER)) {
            return self.unify_all(&a, &b);
        }
        let rest: Vec<Ty> = all.iter().copied().filter(|t| !listed.contains(t)).collect();
        let var = open.iter().copied().find(|t| matches!(t.kind(), TyKind::Infer(_))).unwrap();
        listed.iter().all(|t| all.contains(t)) && self.unify(var, if let [one] = rest[..] { one } else { Ty::error_set(&rest) })
    }
    fn unify_all(&mut self, a: &[Ty], b: &[Ty]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.unify(*x, *y))
    }
    pub fn default_literals(&mut self) {
        for i in 0..self.vars.len() {
            let v = self.vars[i];
            if v.value == OPEN {
                match v.kind {
                    Kind::Int => self.vars[i].value = Ty::I64,
                    Kind::Float => self.vars[i].value = Ty::F64,
                    Kind::Any => drop(self.raises_no_more(self.tys[i])),
                }
            }
        }
    }
    pub fn open_vars(&self) -> impl Iterator<Item = u32> + '_ {
        self.vars.iter().enumerate().filter(|(_, v)| v.value == OPEN && v.kind == Kind::Any).map(|(i, _)| i as u32)
    }
    pub fn fail(&mut self, i: u32) {
        self.vars[i as usize].value = Ty::ERROR;
    }
}
