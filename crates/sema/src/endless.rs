use crate::collect::Owned;
use crate::cx::{Cx, def_span};
use crate::recursion::{in_circles, leads_to};
use crate::resolve::{DEPTH, LARGEST, assoc_type, find_impl_in, normalize_in};
use dream_base::{Diag, FxHashMap, FxHashSet, Symbol};
use dream_thir::*;

type FieldAt = (DefId, u32, u32);

const MOST_ASKED: usize = 64;

pub enum Endless {
    Circle(Vec<Ty>),
    Grows(Vec<Ty>),
}

struct Known<'a> {
    p: &'a Program,
    env: &'a [Bound],
}

impl Cx<'_> {
    pub fn check_projected_circles(&mut self, found: &mut Vec<Owned>) {
        let p = &self.p;
        let own = p.impls.entries_from(p.library.impls);
        if own.iter().all(|(_, i)| i.assoc.is_empty()) {
            return;
        }
        let mut inside: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        for (_, i) in p.impls.iter() {
            if let ImplOf::Trait(t) = i.of {
                i.assoc.iter().for_each(|a| mentioned(a.1, inside.entry(t.def).or_default()));
            }
        }
        if !inside.values().flatten().any(|d| p.traits.contains_key(d)) && !p.adts.values().any(|a| fields(a).any(|f| f.1.has(flags::ASSOC))) {
            return;
        }
        for (d, a) in p.adts.iter() {
            let mut out = vec![];
            fields(a).for_each(|f| mentioned(f.1, &mut out));
            inside.insert(*d, out);
        }
        let round = in_circles(&inside);
        let asked: Vec<DefId> = round.iter().copied().filter(|d| p.traits.contains_key(d) && inside[d].iter().any(|x| leads_to(*x, *d, &inside))).collect();
        if asked.is_empty() {
            return;
        }
        let of_asked: Vec<DefId> = own.iter().filter(|(_, i)| matches!(i.of, ImplOf::Trait(t) if asked.contains(&t.def))).map(|x| x.0).collect();
        self.check_values_of_impls(&of_asked, &asked, found);
        self.check_what_types_hold(&of_asked, |d| round.contains(&d), found);
    }
    fn check_values_of_impls(&mut self, impls: &[DefId], asked: &[DefId], found: &mut Vec<Owned>) {
        for d in impls {
            for k in 0..self.p.impls[d].assoc.len() {
                let i = &self.p.impls[d];
                let known = Known { p: &self.p, env: &i.generics.bounds };
                let Err(endless) = Values { known: &known, fine: FxHashSet::default(), path: vec![] }.check_what_it_leads_to(i.assoc[k].1, asked) else { continue };
                let (way, grows) = match endless {
                    Endless::Circle(way) => (way, false),
                    Endless::Grows(way) => (way, true),
                };
                let name = |t: &Ty| format!("`{}`", self.p.ty_str(*t));
                let at = way.iter().find_map(|t| known.impl_of(*t)).unwrap_or(*d);
                let diag = if grows {
                    let first = way[0];
                    Diag::error("E0234", def_span(self, at), format!("{} leads back to itself with ever larger type arguments", name(&first))).note(format!("it stands for {}", known.stands_for(first).map_or_else(String::new, |t| name(&t))))
                } else {
                    let names: Vec<String> = way.iter().chain(way.first()).map(name).collect();
                    Diag::error("E0234", def_span(self, at), format!("{} stands for itself: {}, so there is no end to it", names[0], names.join(" → ")))
                };
                let broken: Vec<(DefId, Symbol)> = way.iter().filter_map(|t| Some((known.impl_of(*t)?, if let TyKind::Assoc { name, .. } = t.kind() { name } else { return None }))).collect();
                found.push((at, diag));
                for (d, s) in broken.into_iter().chain([(*d, i.assoc[k].0)]) {
                    self.p.impls.get_mut(&d).into_iter().flat_map(|i| &mut i.assoc).filter(|a| a.0 == s).for_each(|a| a.1 = Ty::ERROR);
                }
            }
        }
    }
    fn check_what_types_hold(&mut self, impls: &[DefId], is_in_circle: impl Fn(DefId) -> bool, found: &mut Vec<Owned>) {
        let p = &self.p;
        let of_types = p.adts.iter_from(p.library.adts).filter(|(d, _)| is_in_circle(**d)).map(|(d, a)| (*d, &a.generics.bounds, Ty::adt(*d, &a.generics.params.iter().enumerate().map(|(i, q)| Ty::param(i as u32, q.name)).collect::<Vec<_>>())));
        let of_impls = impls.iter().flat_map(|d| p.impls[d].assoc.iter().map(move |a| (*d, &p.impls[d].generics.bounds, a.1)));
        let mut told: FxHashSet<Vec<Ty>> = FxHashSet::default();
        let mut open: Vec<FieldAt> = vec![];
        for (d, env, start) in of_impls.chain(of_types) {
            let known = Known { p, env };
            for behind in [true, false] {
                let mut walk = Walk { known: &known, behind, fine: FxHashSet::default(), path: vec![], found: vec![] };
                walk.go(start);
                let grown = walk.found.iter().any(|x| matches!(x.0, Endless::Grows(_)));
                for (endless, through) in walk.found {
                    let (way, grows) = match endless {
                        Endless::Circle(way) => (way, false),
                        Endless::Grows(way) => (way, true),
                    };
                    let Some(at) = way.iter().filter_map(|t| t.as_adt()).map(|x| x.0).filter(|x| !self.in_library(*x)).min_by_key(|x| (self.in_std(*x), *x)).or(Some(d)) else { continue };
                    let k = way.iter().position(|t| t.as_adt().is_some_and(|x| x.0 == at)).unwrap_or(0);
                    let way: Vec<Ty> = way[k..].iter().chain(&way[..k]).copied().collect();
                    open.push(through);
                    if !told.insert(if grows { vec![Ty::adt(at, &[])] } else { way.clone() }) {
                        continue;
                    }
                    let name = |t: &Ty| format!("`{}`", p.ty_str(*t));
                    let diag = if grows {
                        let short: Vec<String> = way.iter().take(3).map(name).collect();
                        Diag::error("E0234", def_span(self, at), format!("{} leads back to itself with ever larger type arguments", if at == d && p.impls.contains_key(&d) { name(&way[0]) } else { format!("`{}`", self.name(at)) })).note(format!("{} → …", short.join(" → "))).note("use the same type arguments again, or wrap the values instead of the type")
                    } else {
                        let names: Vec<String> = way.iter().chain(way.first()).map(name).collect();
                        let (of, v, i) = through;
                        let f = &p.adts[&of].variants[v as usize].fields[i as usize];
                        let holder = way.iter().find(|t| t.as_adt().is_some_and(|x| x.0 == of));
                        let diag = Diag::error("E0234", def_span(self, at), format!("{} contains itself: {}, so its size would be infinite", names[0], names.join(" → ")));
                        let diag = match holder.and_then(|t| Some((t, t.as_adt()?.1))) {
                            Some((t, args)) => diag.label(f.span, format!("in {} this is {}", name(t), name(&normalize_in(p, env, f.ty.subst(args))))),
                            None => diag,
                        };
                        diag.note("put a `Box` around the inner one, or keep an index of it")
                    };
                    found.push((at, diag));
                }
                if grown {
                    break;
                }
            }
        }
        for (d, v, i) in open {
            self.p.adts.get_mut(&d).unwrap().variants[v as usize].fields[i as usize].ty = Ty::ERROR;
        }
    }
}

fn fields(a: &Adt) -> impl Iterator<Item = ((u32, u32), Ty)> + '_ {
    a.variants.iter().enumerate().flat_map(|(v, x)| x.fields.iter().enumerate().map(move |(i, f)| ((v as u32, i as u32), f.ty)))
}
fn mentioned(t: Ty, out: &mut Vec<DefId>) {
    t.any(&mut |x| {
        match x.kind() {
            TyKind::Adt(d, _) => out.push(d),
            TyKind::Assoc { trait_, .. } => out.push(trait_),
            _ => {}
        }
        false
    });
}

impl Known<'_> {
    fn impl_of(&self, t: Ty) -> Option<DefId> {
        let TyKind::Assoc { of, trait_, args, .. } = t.kind() else { return None };
        find_impl_in(self.p, self.env, trait_, of, args, 0).map(|x| x.0)
    }
    fn stands_for(&self, t: Ty) -> Option<Ty> {
        let TyKind::Assoc { of, trait_, args, name } = t.kind() else { return None };
        assoc_type(self.p, self.env, of, trait_, args, name)
    }
}

struct Values<'a> {
    known: &'a Known<'a>,
    fine: FxHashSet<Ty>,
    path: Vec<Ty>,
}
impl Values<'_> {
    fn check_what_it_leads_to(&mut self, t: Ty, asked: &[DefId]) -> Result<(), Endless> {
        self.check(t)?;
        let Known { p, env } = *self.known;
        let mut seen: FxHashSet<Ty> = FxHashSet::default();
        let mut work = vec![normalize_in(p, env, t)];
        let mut next = 0;
        while next < work.len() && next < MOST_ASKED {
            let mut named = vec![];
            work[next].any(&mut |x| {
                named.extend(x.as_adt().filter(|_| seen.insert(x)).map(|_| x));
                false
            });
            for (of, trait_) in named.iter().flat_map(|x| asked.iter().filter(|t| p.traits[t].generics.params.len() == 1).map(move |t| (*x, *t))) {
                let Some((im, _)) = find_impl_in(p, env, trait_, of, &[], 0) else { continue };
                for (name, _) in &p.impls[&im].assoc {
                    let t = Ty::new(TyKind::Assoc { of, trait_, args: &[], name: *name });
                    self.check(t)?;
                    work.extend(Some(normalize_in(p, env, t)).filter(|t| t.size() <= LARGEST));
                }
            }
            next += 1;
        }
        Ok(())
    }
    fn check(&mut self, t: Ty) -> Result<(), Endless> {
        if !t.has(flags::ASSOC) {
            return Ok(());
        }
        if t.size() > LARGEST && !self.path.is_empty() {
            return Err(Endless::Grows(self.path.clone()));
        }
        let mut inner = vec![];
        t.any_part(&mut |x| {
            inner.push(x);
            false
        });
        for x in inner {
            self.check(x)?;
        }
        let TyKind::Assoc { .. } = t.kind() else { return Ok(()) };
        let t = t.map(&mut |x| normalize_in(self.known.p, self.known.env, x));
        if self.fine.contains(&t) {
            return Ok(());
        }
        if let Some(k) = self.path.iter().position(|x| *x == t) {
            return Err(Endless::Circle(self.path[k..].to_vec()));
        }
        if self.path.len() as u32 >= DEPTH {
            return Err(Endless::Grows(self.path.clone()));
        }
        self.path.push(t);
        if let Some(r) = self.known.stands_for(t) {
            self.check(r)?;
        }
        self.path.pop();
        self.fine.insert(t);
        Ok(())
    }
}

struct Step {
    ty: Ty,
    through: Option<FieldAt>,
    projections: u32,
    highs: u32,
    largest: u32,
    inside: Vec<(Ty, Option<FieldAt>)>,
}
struct Walk<'a> {
    known: &'a Known<'a>,
    behind: bool,
    fine: FxHashSet<Ty>,
    path: Vec<Step>,
    found: Vec<(Endless, FieldAt)>,
}
impl Walk<'_> {
    fn go(&mut self, start: Ty) {
        let mut first = vec![];
        self.held(start, None, &mut first);
        for (t, _) in first {
            self.enter(t, None);
            while let Some(step) = self.path.last_mut() {
                match step.inside.pop() {
                    Some((t, through)) => {
                        if !self.enter(t, through) {
                            return self.path.clear();
                        }
                    }
                    None => {
                        self.fine.insert(step.ty);
                        self.path.pop();
                    }
                }
            }
        }
    }
    fn enter(&mut self, t: Ty, through: Option<FieldAt>) -> bool {
        if self.fine.contains(&t) {
            return true;
        }
        let Some((d, args)) = t.as_adt() else { return true };
        if let Some(k) = self.path.iter().position(|s| s.ty == t) {
            let by = through.or_else(|| self.path[k + 1..].iter().find_map(|s| s.through));
            if let Some(by) = by.filter(|_| !self.behind) {
                self.found.push((Endless::Circle(self.path[k..].iter().map(|s| s.ty).collect()), by));
            }
            return true;
        }
        let before = self.path.iter().rfind(|s| s.ty.as_adt().is_some_and(|x| x.0 == d));
        let size = t.size();
        let (highs, largest) = before.map_or((0, size), |s| (s.highs + (size > s.largest) as u32, size.max(s.largest)));
        if highs >= DEPTH || highs > 0 && size > LARGEST {
            let same: Vec<&Step> = self.path.iter().filter(|s| s.ty.as_adt().is_some_and(|x| x.0 == d)).collect();
            let projections = self.path.last().map_or(0, |s| s.projections);
            if let Some(by) = through.or_else(|| self.path.iter().rev().find_map(|s| s.through)).filter(|_| projections > same[0].projections) {
                self.found.push((Endless::Grows(same.iter().map(|s| s.ty).collect()), by));
            }
            return false;
        }
        if args.iter().any(|a| a.any(&mut |x| matches!(x.kind(), TyKind::Assoc { of, .. } if of.has(flags::ASSOC)))) {
            return true;
        }
        let Known { p, env } = *self.known;
        let mut inside = vec![];
        if let Some(a) = p.adts.get(&d) {
            for ((v, i), f) in fields(a) {
                let asks = f.has(flags::ASSOC);
                let f = f.subst(args);
                self.held(if asks { normalize_in(p, env, f) } else { f }, asks.then_some((d, v, i)), &mut inside);
            }
        }
        inside.reverse();
        let projections = self.path.last().map_or(0, |s| s.projections) + through.is_some() as u32;
        self.path.push(Step { ty: t, through, projections, highs, largest, inside });
        true
    }
    fn held(&self, t: Ty, through: Option<FieldAt>, out: &mut Vec<(Ty, Option<FieldAt>)>) {
        match t.kind() {
            TyKind::Array(e, _) | TyKind::View(e) => self.held(e, through, out),
            TyKind::Slice(e) | TyKind::Ptr(e) | TyKind::MutRef(e) if self.behind => self.held(e, through, out),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().for_each(|t| self.held(*t, through, out)),
            TyKind::Adt(..) => out.push((t, through)),
            _ => {}
        }
    }
}
