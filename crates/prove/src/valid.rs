use crate::ctx::{Clause, Named};
use crate::ops::{Key, Ops, Proj};
use crate::shared::{Shared, Source};
use crate::term::{Arena, K, T};
use dream_base::{FxHashSet, Span, Symbol, sym};
use dream_thir::*;
use std::rc::Rc;

pub struct Part<'p> {
    pub goal: T,
    pub from: Option<Clause<'p>>,
    pub clause: Span,
    pub of: DefId,
    pub path: Symbol,
}

impl Shared<'_> {
    pub fn promises(&self, d: DefId) -> Option<DefId> {
        if !self.any_invariant {
            return None;
        }
        self.p.adts.get(&d)?.invariant.filter(|i| self.p.contract(*i).is_none_or(|b| !b.requires.is_empty()))
    }
    pub fn may_carry(&self, types: impl Iterator<Item = Ty>) -> bool {
        self.any_invariant && {
            let mut parts = |t: Ty, out: &mut Vec<Ty>| self.parts(t, out);
            leads(types.collect(), &mut parts, |t| matches!(t.kind(), TyKind::Assoc { .. }) || matches!(t.kind(), TyKind::Adt(d, _) if self.promises(d).is_some()))
        }
    }
    pub fn ghost(&self, t: Ty) -> Option<Ty> {
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) => self.ghost(x),
            TyKind::Adt(d, args) if d == self.ids.ghost => Some(args[0]),
            _ => None,
        }
    }
    pub fn holds_ghosts(&self, t: Ty) -> bool {
        self.any_ghost() && leads(vec![t], &mut |t, out| self.parts(t, out), |t| self.ghost(t).is_some())
    }
    fn hides_its_parts(&self, d: DefId) -> bool {
        let points = |f: &Field| f.ty.any(&mut |t| matches!(t.kind(), TyKind::Ptr(_)));
        self.p.lang.items.get(&sym::BLANK) == Some(&d) || (self.is_std(d) || self.p.is_trusted(d)) && d != self.ids.vec && self.p.adts.get(&d).is_some_and(|a| a.variants.iter().any(|v| v.fields.iter().any(points)))
    }
    fn parts(&self, t: Ty, out: &mut Vec<Ty>) {
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => out.push(x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => out.extend(ts),
            TyKind::Adt(d, args) if [self.ids.vec, self.ids.ghost].contains(&d) => out.extend(args),
            TyKind::Adt(d, args) if self.hides_its_parts(d) => {
                let fields = self.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields);
                out.extend(args.iter().copied().chain(fields.map(|f| f.ty.subst(args)).filter(|t| !matches!(t.kind(), TyKind::Ptr(_)))));
            }
            TyKind::Adt(d, args) => out.extend(self.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).map(|f| f.ty.subst(args))),
            _ => {}
        }
    }
}

const MANY: usize = 4096;

fn leads(mut open: Vec<Ty>, parts: &mut dyn FnMut(Ty, &mut Vec<Ty>), to: impl Fn(Ty) -> bool) -> bool {
    let (many, mut seen) = (MANY + open.len(), FxHashSet::default());
    while let Some(t) = open.pop() {
        if to(t) || seen.len() > many {
            return true;
        }
        if seen.insert(t) {
            parts(t, &mut open);
        }
    }
    false
}

impl<'p> Ops<'p> {
    pub fn carries(&mut self, t: Ty) -> bool {
        if !self.sh.any_invariant {
            return false;
        }
        if let Some(c) = self.carrying.get(&t) {
            return *c;
        }
        let sh = self.sh;
        let c = leads(vec![t], &mut |t, out| sh.parts(self.bare(t), out), |t| matches!(self.bare(t).kind(), TyKind::Adt(d, _) if sh.promises(d).is_some()));
        self.carrying.insert(t, c);
        c
    }
    fn is_opaque(&self, d: DefId) -> bool {
        self.sh.hides_its_parts(d) && !((self.memory.on || self.sh.p.is_trusted(d)) && self.home == Some(self.sh.p.module_of(d)))
    }
    fn contains_itself(&mut self, t: Ty) -> bool {
        if let Some(c) = self.recursive.get(&t) {
            return *c;
        }
        let (sh, mut below) = (self.sh, vec![]);
        sh.parts(t, &mut below);
        let same = t.erase_views();
        let c = below.into_iter().any(|x| leads(vec![x], &mut |t, out| sh.parts(self.bare(t), out), |x| self.bare(x).erase_views() == same));
        self.recursive.insert(t, c);
        c
    }

    pub fn valid(&mut self, v: T, t: Ty) -> T {
        if !self.carries(t) {
            return Arena::TRUE;
        }
        let mut out = vec![];
        self.valid_parts(v, t, sym::EMPTY, &mut out);
        let all: Vec<T> = out.into_iter().map(|p| p.goal).collect();
        self.ar.and(&all)
    }
    pub fn valid_parts(&mut self, v: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        if !self.carries(t) {
            return;
        }
        let t = self.bare(t);
        let ids = &self.sh.ids;
        if let TyKind::Adt(d, _) = t.kind()
            && ![ids.vec, ids.option, ids.result].contains(&d)
            && (self.is_opaque(d) || self.contains_itself(t))
        {
            self.layered = true;
            let goal = self.app(Key::Prim("valid", t.erase_views()), &[v], K::BOOL);
            out.push(Part { goal, from: None, clause: self.sh.p.defs[d].span, of: d, path });
            return;
        }
        self.valid_inside(v, t, path, out);
    }
    pub fn owed(&mut self, v: T, t: Ty, path: Symbol) -> Vec<Part<'p>> {
        let mut out = vec![];
        if self.carries(t) {
            let t = self.bare(t);
            match t.kind() {
                TyKind::Adt(d, _) if self.is_opaque(d) => self.valid_parts(v, t, path, &mut out),
                _ => self.valid_inside(v, t, path, &mut out),
            }
        }
        out
    }
    pub fn valid_unfolded(&mut self, v: T, t: Ty) -> Option<T> {
        match t.kind() {
            TyKind::Adt(d, _) if !self.is_opaque(d) => {
                let mut out = vec![];
                self.valid_inside(v, t, sym::EMPTY, &mut out);
                let all: Vec<T> = out.into_iter().map(|p| p.goal).collect();
                Some(self.ar.and(&all))
            }
            _ => None,
        }
    }
    fn valid_inside(&mut self, v: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        match t.kind() {
            TyKind::Slice(x) | TyKind::Array(x, _) => {
                let n = self.length(v, t, false);
                self.valid_elements(v, n, x, path, out);
            }
            TyKind::Tuple(ts) => {
                for (i, x) in ts.iter().enumerate() {
                    let k = self.kind(*x);
                    let f = self.get(v, Proj::Field { variant: 0, i: i as u32, k });
                    self.valid_parts(f, *x, inner(path, &i.to_string()), out);
                }
            }
            TyKind::ErrorSet(ts) => {
                for x in ts {
                    let (k, from) = (self.kind(*x), out.len());
                    let e = self.app(Key::Prim("error", *x), &[v], k);
                    self.valid_parts(e, *x, path, out);
                    if ts.len() > 1 {
                        let here = self.app(Key::Prim("is error", *x), &[v], K::BOOL);
                        self.only_if(here, &mut out[from..]);
                    }
                }
            }
            TyKind::Adt(d, args) if d == self.sh.ids.vec => {
                let s = self.seq_of(v, t);
                let n = self.ar.seq_len(s);
                self.valid_elements(s, n, args[0], path, out);
            }
            TyKind::Adt(d, args) if d == self.sh.ids.ghost => self.valid_parts(v, args[0], path, out),
            TyKind::Adt(d, _) => {
                self.own_parts(v, t, path, out);
                let Some(adt) = self.sh.p.adts.get(&d) else { return };
                let n = adt.variants.len() as u32;
                for (at, variant) in adt.variants.iter().enumerate() {
                    let from = out.len();
                    for (i, field) in variant.fields.iter().enumerate() {
                        let ft = self.field_ty(t, at as u32, i as u32);
                        if self.carries(ft) {
                            let p = self.field_proj(t, at as u32, i as u32);
                            let x = self.get(v, p);
                            self.valid_parts(x, ft, inner(path, field.name.as_str()), out);
                        }
                    }
                    if n > 1 && out.len() > from {
                        let (tag, k) = (self.ar.tag(v, n), self.ar.int(at as i128));
                        let here = self.ar.eq(tag, k);
                        self.only_if(here, &mut out[from..]);
                    }
                }
            }
            _ => {}
        }
    }
    fn only_if(&mut self, given: T, parts: &mut [Part<'p>]) {
        for p in parts {
            p.goal = self.ar.implies(given, p.goal);
            p.from.iter_mut().for_each(|c| c.given.push(given));
        }
    }
    fn valid_elements(&mut self, s: T, n: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        let i = self.ar.sym(K::MATH, Symbol::intern("i"));
        self.bound.push(i);
        let (x, from) = (self.ar.sel(s, i), out.len());
        self.valid_parts(x, t, Symbol::intern(&format!("{}[i]", path.as_str())), out);
        self.bound.pop();
        let zero = self.ar.int(0);
        let within = [self.ar.le(zero, i), self.ar.lt(i, n)];
        let within = self.ar.and(&within);
        for p in &mut out[from..] {
            let q = self.ar.implies(within, p.goal);
            p.goal = self.quantify(&[i], q);
            if let Some(c) = &mut p.from {
                c.given.push(within);
                c.each.push(i);
            }
        }
    }
    pub fn own_parts(&mut self, v: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        let TyKind::Adt(d, args) = t.kind() else { return };
        let Some(def) = self.sh.promises(d) else { return };
        let Some(body) = self.sh.p.body(def) else { return };
        if !self.orders_are_kept(&self.sh.p.adts[&d].generics.bounds, args) {
            let names = |i: &u32| args.iter().any(|t| t.any(&mut |x| matches!(x.kind(), TyKind::Param(j, _) if j == *i)));
            self.partly_lawless |= !self.lawless.iter().all(names);
            return;
        }
        let mut vals = vec![v];
        for i in 0..self.field_count(t, 0) {
            let p = self.field_proj(t, 0, i);
            vals.push(self.get(v, p));
        }
        let mut fr = self.frame(&Source { def, body, targs: args, requires: false, skip: 0, own_words: false }, &vals);
        let whole = Rc::new(fr.clone());
        for c in &body.requires {
            let goal = self.unasked(|o| o.eval(&mut fr, *c));
            out.push(Part { goal, from: Some(Clause::of(&whole, *c, Named::Value(path))), clause: body.exprs[*c].span, of: d, path });
        }
    }
}

fn inner(path: Symbol, step: &str) -> Symbol {
    Symbol::intern(&format!("{}.{step}", path.as_str()))
}
