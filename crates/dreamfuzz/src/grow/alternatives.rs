use super::{Binding, Grow};
use super::scope::{Bind, HANDLER_STATE};
use crate::model::tree::{Body, Pat, Ty};

const HOLE: usize = usize::MAX;

fn fill(p: &mut Pat, with: &Pat) {
    match p {
        Pat::Bind(HOLE) => *p = with.clone(),
        Pat::Tuple(ps) | Pat::Variant(_, _, ps) => ps.iter_mut().for_each(|p| fill(p, with)),
        Pat::Struct(_, ps) => ps.iter_mut().for_each(|p| fill(&mut p.1, with)),
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) => fill(p, with),
        _ => {}
    }
}

impl Grow {
    pub fn bound(&mut self, ty: &Ty, origins: &[usize]) -> Pat {
        match self.binding {
            Binding::Views => return Pat::Bind(self.declare(ty, Bind::View, origins.to_vec())),
            Binding::Takes => return Pat::Bind(self.declare(ty, Bind::Let, vec![])),
            Binding::Changes => {}
        }
        if self.p.copies(ty) && self.d.chance(25) {
            return Pat::Bind(self.declare(ty, Bind::View, vec![]));
        }
        let l = self.declare(ty, Bind::Var, vec![]);
        self.f.locals[l].owned = self.p.copies(ty);
        Pat::Mut(l)
    }

    fn cases(&self, ty: &Ty) -> Vec<(Pat, Vec<Ty>)> {
        match ty {
            Ty::Option(t) => vec![(Pat::None, vec![]), (Pat::Some(Box::new(Pat::Wild)), vec![(**t).clone()])],
            Ty::Result(t, e) => vec![(Pat::Ok(Box::new(Pat::Wild)), vec![(**t).clone()]), (Pat::Err(Box::new(Pat::Wild)), vec![(**e).clone()])],
            Ty::Bool => vec![(Pat::Bool(false), vec![]), (Pat::Bool(true), vec![])],
            Ty::Tuple(ts) => vec![(Pat::Tuple(vec![]), ts.clone())],
            Ty::Named(id, args) if *id < HANDLER_STATE => match &self.p.types[*id].body {
                Body::Struct(fields) => vec![(Pat::Struct(*id, vec![]), fields.iter().map(|f| f.ty.substitute(args)).collect())],
                Body::Enum(variants) => variants.iter().enumerate().map(|(n, v)| (Pat::Variant(*id, n, vec![]), v.fields.iter().map(|t| t.substitute(args)).collect())).collect(),
            },
            _ => vec![],
        }
    }
    fn holding(case: &Pat, parts: Vec<Pat>) -> Pat {
        let first = || Box::new(parts[0].clone());
        match case {
            Pat::Some(_) => Pat::Some(first()),
            Pat::Ok(_) => Pat::Ok(first()),
            Pat::Err(_) => Pat::Err(first()),
            Pat::Tuple(_) => Pat::Tuple(parts),
            Pat::Struct(id, _) => Pat::Struct(*id, parts.into_iter().enumerate().filter(|p| !matches!(p.1, Pat::Wild)).collect()),
            Pat::Variant(id, n, _) => Pat::Variant(*id, *n, parts),
            _ => case.clone(),
        }
    }

    pub fn variants_together(&mut self, ty: &Ty, ns: &[usize], origins: &[usize]) -> Pat {
        let all = self.cases(ty);
        let cases: Vec<_> = ns.iter().map(|n| all[*n].clone()).collect();
        let mut parts: Vec<Vec<Pat>> = cases.iter().map(|c| vec![Pat::Wild; c.1.len()]).collect();
        for t in &cases[0].1 {
            let at = |k: usize| (0..cases[k].1.len()).filter(|i| cases[k].1[*i] == *t && matches!(parts[k][*i], Pat::Wild)).collect::<Vec<_>>();
            let places: Vec<Vec<usize>> = (0..cases.len()).map(at).collect();
            if places.iter().any(Vec::is_empty) || !self.d.chance(80) {
                continue;
            }
            let bound = self.bound(t, origins);
            for (k, places) in places.iter().enumerate() {
                parts[k][self.d.pick(places)] = bound.clone();
            }
        }
        Pat::Or(cases.iter().zip(parts).map(|(c, p)| Self::holding(&c.0, p)).collect())
    }

    fn slots(&self, ty: &Ty, d: usize) -> Vec<(Pat, Ty)> {
        let mut out = vec![(Pat::Bind(HOLE), ty.clone())];
        if d > 0 {
            for (case, tys) in self.cases(ty) {
                for (i, t) in tys.iter().enumerate() {
                    out.extend(self.slots(t, d - 1).into_iter().map(|(p, t)| {
                        let mut parts = vec![Pat::Wild; tys.len()];
                        parts[i] = p;
                        (Self::holding(&case, parts), t)
                    }));
                }
            }
        }
        out
    }
    pub fn alternatives(&mut self, ty: &Ty, origins: &[usize]) -> Option<Pat> {
        let mut slots = self.slots(ty, 2);
        slots.remove(0);
        let shared: Vec<Ty> = slots.iter().filter(|s| slots.iter().filter(|t| t.1 == s.1).count() > 1).map(|s| s.1.clone()).collect();
        let t = self.d.maybe(&shared)?;
        slots.retain(|s| s.1 == t);
        let n = self.d.between(2, 3).min(slots.len());
        let bound = self.bound(&t, origins);
        let ps = (0..n).map(|_| {
            let mut p = slots.swap_remove(self.d.below(slots.len())).0;
            fill(&mut p, &bound);
            p
        });
        Some(Pat::Or(ps.collect()))
    }
}
