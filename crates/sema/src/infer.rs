use dream_base::Span;
use dream_thir::{Ty, TyKind, flags};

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
    span: Span,
}
const OPEN: Ty = Ty(u32::MAX);

#[derive(Default)]
pub struct Infer {
    vars: Vec<Var>,
    trail: Vec<(u32, Var)>,
    tys: Vec<Ty>,
    probing: u32,
}
#[derive(Clone, Copy)]
pub struct Snapshot(usize);

impl Infer {
    pub fn reset(&mut self) {
        self.vars.clear();
        self.trail.clear();
    }
    pub fn fresh(&mut self, kind: Kind, span: Span) -> Ty {
        let i = self.vars.len();
        self.vars.push(Var { value: OPEN, kind, span });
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
    #[inline]
    pub fn shallow(&self, mut t: Ty) -> Ty {
        while t.has(flags::INFER) {
            let TyKind::Infer(i) = t.kind() else { return t };
            let v = self.vars[i as usize].value;
            if v == OPEN {
                return t;
            }
            t = v;
        }
        t
    }
    pub fn zonk(&self, t: Ty) -> Ty {
        if !t.has(flags::INFER) {
            return t;
        }
        match t.kind() {
            TyKind::Infer(i) => {
                let v = self.vars[i as usize].value;
                if v == OPEN { t } else { self.zonk(v) }
            }
            _ => t.map(&mut |x| self.zonk(x)),
        }
    }
    fn set(&mut self, i: u32, v: Var) {
        if self.probing > 0 {
            self.trail.push((i, self.vars[i as usize]));
        }
        self.vars[i as usize] = v;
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
            if kind != w.kind {
                self.set(j, Var { kind, ..w });
            }
            self.set(i, Var { value: t, ..v });
            return true;
        }
        let ok = match v.kind {
            Kind::Any => !self.occurs(i, t),
            Kind::Int => t.is_numeric() || t == Ty::ERROR,
            Kind::Float => t.is_float() || t == Ty::ERROR,
        };
        if ok {
            self.set(i, Var { value: t, ..v });
        }
        ok
    }
    pub fn unify(&mut self, a: Ty, b: Ty) -> bool {
        let (a, b) = (self.shallow(a), self.shallow(b));
        if a == b {
            return true;
        }
        let (ka, kb) = (a.kind(), b.kind());
        match (ka, kb) {
            (TyKind::Infer(i), _) => return self.bind(i, b),
            (_, TyKind::Infer(j)) => return self.bind(j, a),
            (TyKind::Error, _) | (_, TyKind::Error) => return true,
            _ => {}
        }
        if !(a.has(flags::INFER | flags::ERROR) || b.has(flags::INFER | flags::ERROR)) {
            return false;
        }
        match (ka, kb) {
            (TyKind::Slice(x), TyKind::Slice(y)) | (TyKind::MutRef(x), TyKind::MutRef(y)) | (TyKind::Ptr(x), TyKind::Ptr(y)) => self.unify(x, y),
            (TyKind::Array(x, n), TyKind::Array(y, m)) | (TyKind::Simd(x, n), TyKind::Simd(y, m)) => self.unify(x, y) && self.unify(n, m),
            (TyKind::Tuple(x), TyKind::Tuple(y)) => self.unify_all(x, y),
            (TyKind::Adt(d, x), TyKind::Adt(e, y)) | (TyKind::Service(d, x), TyKind::Service(e, y)) | (TyKind::Opaque(d, x), TyKind::Opaque(e, y)) => d == e && self.unify_all(x, y),
            (TyKind::Closure(d, i, x), TyKind::Closure(e, j, y)) => d == e && i == j && self.unify_all(x, y),
            (TyKind::Assoc { of, trait_, args, name }, TyKind::Assoc { of: o2, trait_: t2, args: a2, name: n2 }) => trait_ == t2 && name == n2 && self.unify(of, o2) && self.unify_all(args, a2),
            (TyKind::ErrorSet(x), TyKind::ErrorSet(y)) => self.unify_all(x, y),
            (TyKind::Fn(f), TyKind::Fn(g)) => {
                f.kind == g.kind
                    && f.params.len() == g.params.len()
                    && f.params.iter().zip(g.params).all(|(x, y)| x.0 == y.0 && self.unify(x.1, y.1))
                    && self.unify(f.ret, g.ret)
                    && self.unify_all(f.needs, g.needs)
                    && self.unify_all(f.fails, g.fails)
            }
            _ => false,
        }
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
                    Kind::Any => {}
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
