use crate::collect::Owned;
use crate::cx::{Cx, def_span};
use dream_base::{Diag, FxHashMap, FxHashSet};
use dream_thir::*;

type Node = (DefId, u32);

impl Cx<'_> {
    pub fn check_recursion(&mut self, found: &mut Vec<Owned>, again: bool) {
        if !again && self.p.adts.len() == self.old.adts {
            return;
        }
        let first = self.p.library.adts;
        let held = held_params(&self.p, first, self.held.as_ref());
        let mut inside: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        for (d, _) in self.p.adts.iter_from(first) {
            let mut out = vec![];
            field_types(&self.p, *d).for_each(|t| held_types(t, &held, &mut out));
            out.retain(|x| !self.in_library(*x));
            if !out.is_empty() {
                inside.insert(*d, out);
            }
        }
        let round = in_circles(&inside);
        let mut endless: Vec<(DefId, Vec<Ty>)> = vec![];
        for d in self.p.adts.iter_from(first).map(|x| x.0).filter(|d| round.contains(d)) {
            if let Some(through) = way_back(*d, &inside) {
                let through = if through == *d { String::new() } else { format!(" through `{}`", self.name(through)) };
                found.push((*d, Diag::error("E0234", def_span(self, *d), format!("`{}` contains itself{through}, so its size would be infinite", self.name(*d))).note("put a `Box` around the inner one, or keep an index of it")));
                let leads_back = |t: &Ty| {
                    let mut out = vec![];
                    held_types(*t, &held, &mut out);
                    out.into_iter().any(|x| leads_to(x, *d, &inside))
                };
                endless.push((*d, field_types(&self.p, *d).filter(leads_back).collect()));
            }
        }
        self.check_growth(found);
        for (d, types) in endless {
            let Some(a) = self.p.adts.get_mut(&d) else { continue };
            a.variants.iter_mut().flat_map(|v| &mut v.fields).filter(|f| types.contains(&f.ty)).for_each(|f| f.ty = Ty::ERROR);
        }
    }
    pub fn check_super_cycles(&self, diags: &mut Vec<Diag>, again: bool) {
        if !again && self.p.traits.len() == self.old.traits {
            return;
        }
        let above: FxHashMap<DefId, Vec<DefId>> = self.p.traits.iter().map(|(d, t)| (*d, t.supers.iter().map(|s| s.def).collect())).collect();
        let round = in_circles(&above);
        for d in self.p.traits.iter().map(|x| x.0).filter(|d| round.contains(d)) {
            if let Some(through) = way_back(*d, &above) {
                let through = if through == *d { String::new() } else { format!(" through `{}`", self.name(through)) };
                diags.push(Diag::error("E0219", def_span(self, *d), format!("trait `{}` requires itself{through}", self.name(*d))));
            }
        }
    }
    fn check_growth(&self, found: &mut Vec<Owned>) {
        let mut edges: FxHashMap<Node, Vec<Node>> = FxHashMap::default();
        let mut growing: Vec<(Node, Node, Ty)> = vec![];
        for (d, a) in self.p.adts.iter_from(self.p.library.adts).filter(|(_, a)| !a.generics.params.is_empty()) {
            for t in a.variants.iter().flat_map(|v| v.fields.iter().map(|f| f.ty)) {
                t.any(&mut |x| {
                    if let TyKind::Adt(to, args) = x.kind() {
                        for (k, arg) in args.iter().enumerate().filter(|(_, x)| x.has(flags::PARAM)) {
                            arg.any(&mut |y| {
                                if let TyKind::Param(i, _) = y.kind() {
                                    edges.entry((*d, i)).or_default().push((to, k as u32));
                                    if y != *arg {
                                        growing.push(((*d, i), (to, k as u32), x));
                                    }
                                }
                                false
                            });
                        }
                    }
                    false
                });
            }
        }
        let mut told = FxHashSet::default();
        for (from, to, larger) in growing {
            if !told.contains(&from.0) && reaches(to, from, |n| edges.get(&n).map_or(&[][..], |v| &v[..])) {
                told.insert(from.0);
                let diag = Diag::error("E0234", def_span(self, from.0), format!("`{}` leads back to itself with ever larger type arguments", self.name(from.0)));
                let mut asked = None;
                larger.any(&mut |x| {
                    asked = asked.or(if let TyKind::Assoc { of, trait_, name, .. } = x.kind() { Some((x, of, trait_, name)) } else { None });
                    asked.is_some()
                });
                let diag = match asked {
                    Some((x, of, trait_, name)) => diag
                        .note(format!("`{0}` asks for `{0}.{name}`, that for `{0}.{name}.{name}`, and so on", self.p.ty_str(x)))
                        .note(format!("let each `impl` of `{}` name the whole type, as in `type Inside = {}<..>`, and write `{}.Inside` here instead of `{}`", self.name(trait_), self.name(to.0), self.p.ty_str(of), self.p.ty_str(larger))),
                    None => diag.note("use the same type arguments again, or wrap the values instead of the type"),
                };
                found.push((from.0, diag));
            }
        }
    }
}

fn field_types(p: &Program, d: DefId) -> impl Iterator<Item = Ty> + '_ {
    p.adts[&d].variants.iter().flat_map(|v| v.fields.iter().map(|f| f.ty))
}

pub struct Held<'a> {
    known: Option<&'a FxHashMap<DefId, Vec<bool>>>,
    pub new: FxHashMap<DefId, Vec<bool>>,
}
impl Held<'_> {
    fn get(&self, d: &DefId) -> Option<&Vec<bool>> {
        self.new.get(d).or_else(|| self.known?.get(d))
    }
}

pub fn held_params<'a>(p: &Program, first: usize, known: Option<&'a FxHashMap<DefId, Vec<bool>>>) -> Held<'a> {
    let mut held = Held { known, new: p.adts.iter_from(first).filter(|(_, a)| !a.generics.params.is_empty()).map(|(d, a)| (*d, vec![false; a.generics.params.len()])).collect() };
    let generic: Vec<DefId> = p.adts.iter_from(first).filter(|(_, a)| !a.generics.params.is_empty()).map(|(d, _)| *d).collect();
    loop {
        let mut changed = false;
        for d in &generic {
            for i in 0..held.new[d].len() {
                if !held.new[d][i] && field_types(p, *d).any(|t| holds_param(t, i as u32, &held)) {
                    held.new.get_mut(d).unwrap()[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            return held;
        }
    }
}

pub fn iterators_in_circles(p: &Program) -> Vec<(DefId, DefId)> {
    let mut inside: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
    for (d, o) in p.opaque.iter() {
        if let Some(h) = o.hidden.filter(|h| h.has(flags::OPAQUE)) {
            let mut out = vec![];
            h.any(&mut |x| {
                if let TyKind::Opaque(f, _) = x.kind() {
                    out.push(f);
                }
                false
            });
            inside.insert(*d, out);
        }
    }
    let round = in_circles(&inside);
    let mut found: Vec<(DefId, DefId)> = inside.keys().filter(|d| round.contains(d)).filter_map(|d| Some((*d, way_back(*d, &inside)?))).collect();
    found.sort_unstable();
    found
}

fn holds_param(t: Ty, i: u32, held: &Held) -> bool {
    match t.kind() {
        TyKind::Param(k, _) => k == i,
        TyKind::Array(e, _) | TyKind::View(e) => holds_param(e, i, held),
        TyKind::Tuple(ts) => ts.iter().any(|t| holds_param(*t, i, held)),
        TyKind::Adt(d, args) => held.get(&d).is_some_and(|h| args.iter().zip(h).any(|(a, h)| *h && holds_param(*a, i, held))),
        _ => false,
    }
}
fn held_types(t: Ty, held: &Held, out: &mut Vec<DefId>) {
    match t.kind() {
        TyKind::Array(e, _) | TyKind::View(e) => held_types(e, held, out),
        TyKind::Tuple(ts) => ts.iter().for_each(|t| held_types(*t, held, out)),
        TyKind::Adt(d, args) => {
            out.push(d);
            if let Some(h) = held.get(&d) {
                args.iter().zip(h).filter(|x| *x.1).for_each(|(a, _)| held_types(*a, held, out));
            }
        }
        _ => {}
    }
}
pub fn in_circles(next: &FxHashMap<DefId, Vec<DefId>>) -> FxHashSet<DefId> {
    let mut incoming: FxHashMap<DefId, u32> = FxHashMap::default();
    next.values().flatten().for_each(|n| *incoming.entry(*n).or_default() += 1);
    let mut round: FxHashSet<DefId> = next.keys().copied().collect();
    let mut work: Vec<DefId> = next.keys().copied().filter(|d| !incoming.contains_key(d)).collect();
    while let Some(d) = work.pop() {
        round.remove(&d);
        for n in next.get(&d).into_iter().flatten() {
            let left = incoming.get_mut(n).unwrap();
            *left -= 1;
            if *left == 0 {
                work.push(*n);
            }
        }
    }
    round
}
fn way_back(d: DefId, inside: &FxHashMap<DefId, Vec<DefId>>) -> Option<DefId> {
    inside[&d].iter().copied().find(|x| leads_to(*x, d, inside))
}
pub fn leads_to(from: DefId, to: DefId, inside: &FxHashMap<DefId, Vec<DefId>>) -> bool {
    reaches(from, to, |n| inside.get(&n).map_or(&[][..], |v| &v[..]))
}
fn reaches<'a, N: Copy + Eq + std::hash::Hash + 'a>(from: N, to: N, next: impl Fn(N) -> &'a [N]) -> bool {
    let mut seen = FxHashSet::default();
    let mut work = vec![from];
    while let Some(n) = work.pop() {
        if n == to {
            return true;
        }
        if seen.insert(n) {
            work.extend_from_slice(next(n));
        }
    }
    false
}
