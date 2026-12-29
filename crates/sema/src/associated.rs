use crate::collect::Owned;
use crate::cx::*;
use crate::headers::EMPTY;
use crate::resolve::{assoc_type, candidates, match_ty, normalize_in, UNBOUND};
use crate::types::TyEnv;
use dream_ast::{Ident, ItemKind};
use dream_base::{Diag, FxHashMap, FxHashSet, Span, Symbol};
use dream_thir::*;
use std::sync::atomic::Ordering;

const LATER: &str = "LATER";
const MOST_NAMED: usize = 4;

pub struct Giver {
    from: TraitRef,
    is_whole: bool,
    pub ty: Ty,
}
impl Giver {
    fn written(&self, of: Ty, name: Symbol) -> Ty {
        if self.is_whole { Ty::new(TyKind::Assoc { of, trait_: self.from.def, args: self.from.args, name }) } else { self.ty }
    }
}
pub enum Choice {
    Of(Giver),
    None,
    Several(Diag),
    Open,
}

pub fn is_open(t: Ty) -> bool {
    t.has(flags::ASSOC) && t.any(&mut |x| matches!(x.kind(), TyKind::Assoc { trait_, .. } if trait_.is_none()))
}
pub fn count_of_errors(diags: &[Diag]) -> usize {
    diags.iter().filter(|d| d.code != LATER).count()
}
pub fn without_later(diags: &mut Vec<Diag>, from: usize) {
    let mut i = 0;
    diags.retain(|d| {
        i += 1;
        i <= from || d.code != LATER
    });
}
fn value_of(p: &Program, bounds: &[Bound], of: Ty, trait_: DefId, args: Tys, name: Symbol) -> Option<Giver> {
    let ty = normalize_in(p, bounds, assoc_type(p, bounds, of, trait_, args, name)?);
    Some(Giver { from: TraitRef { def: trait_, args }, is_whole: true, ty })
}

fn start_of_a_type(text: &str) -> Option<usize> {
    let mut at = text.len();
    loop {
        if text[..at].ends_with('>') {
            let mut depth = 0;
            at = text[..at].char_indices().rev().find(|&(i, c)| {
                depth += (c == '>' && !text[..i].ends_with('-')) as i32 - (c == '<') as i32;
                depth == 0
            })?.0;
        }
        let named = text[..at].trim_end_matches(|c: char| c.is_alphanumeric() || c == '_');
        if named.len() == at {
            return None;
        }
        at = named.len();
        match named.strip_suffix('.') {
            Some(rest) => at = rest.len(),
            None => return Some(at),
        }
    }
}

impl Cx<'_> {
    pub fn index_associated(&mut self) {
        let mut found = vec![];
        for d in self.new_defs().filter(|d| self.p.defs[*d].kind == DefKind::Trait) {
            let ItemKind::Trait { items, .. } = self.item(d).kind else { continue };
            let a = self.ast(d);
            found.extend(a.item_lists[items].iter().map(|i| &a.items[*i]).filter(|i| matches!(i.kind, ItemKind::TypeAlias { .. })).map(|i| (i.name.sym, d)));
        }
        for (name, d) in found {
            self.traits_with_type.entry(name).or_default().push(d);
        }
    }
    fn traits_in_sight(&self, scope: ScopeId, name: Symbol) -> impl Iterator<Item = DefId> + '_ {
        let home = self.scopes.get(scope).map(|s| s.module);
        let all = self.traits_with_type.get(&name).map_or(&[][..], |l| &l[..]);
        all.iter().copied().filter(move |d| home.is_none_or(|home| self.is_in_sight(home, *d)))
    }
    fn is_named_in(&self, mut s: ScopeId, d: DefId) -> bool {
        while s.is_some() {
            if self.scopes[s].names.values().any(|n| n.ty == d) {
                return true;
            }
            s = self.scopes[s].parent;
        }
        false
    }
    fn takes_nothing(&self, trait_: DefId) -> bool {
        self.count_of_params(trait_) == 0
    }

    pub fn named_giver(&self, scope: ScopeId, name: Symbol) -> Option<DefId> {
        let mut all = self.traits_in_sight(scope, name);
        let one = all.next()?;
        (all.next().is_none() && self.takes_nothing(one) && self.is_named_in(scope, one)).then_some(one)
    }
    pub fn module_that_wrote(&self, at: Span) -> DefId {
        let file = self.sm.writer(at.lo).map(|f| self.sm.file(f));
        file.and_then(|f| self.modules.get(&Symbol::intern(&f.module))).copied().unwrap_or(DefId::NONE)
    }
    pub fn left_open(&self, scope: ScopeId, of: Ty, name: Ident, diags: &mut Vec<Diag>) -> Option<Ty> {
        self.traits_in_sight(scope, name.sym).next()?;
        let marks = [scope.0, self.module_that_wrote(name.span).0].map(|n| Ty::const_int(n as i128));
        let open = Ty::new(TyKind::Assoc { of, trait_: DefId::NONE, args: intern_tys(&marks), name: name.sym });
        self.numbers.open.store(true, Ordering::Relaxed);
        diags.push(Diag::error(LATER, name.span, open.0.to_string()));
        Some(open)
    }

    fn givers(&self, scope: ScopeId, bounds: &[Bound], of: Ty, name: Symbol) -> Vec<Giver> {
        let p = &self.p;
        let seen = if let TyKind::View(x) = of.kind() { x } else { of };
        let mut out = vec![];
        for trait_ in self.traits_in_sight(scope, name) {
            if self.takes_nothing(trait_) {
                out.extend(value_of(p, bounds, of, trait_, &[], name));
                continue;
            }
            if let Some(args) = crate::any::of(seen).and_then(|any| crate::any::args_of(p, any, trait_)) {
                out.extend(value_of(p, bounds, of, trait_, args, name));
            }
            for d in candidates(p, trait_, seen) {
                let im = &p.impls[&d];
                let ImplOf::Trait(t) = im.of else { continue };
                let mut binds = vec![UNBOUND; im.generics.params.len()];
                if !match_ty(im.ty, seen, &mut binds) {
                    continue;
                }
                let is_known = |t: Ty| !t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if binds[i as usize] == UNBOUND));
                if t.args.iter().all(|a| is_known(*a)) {
                    let args = intern_tys(&t.args.iter().map(|a| normalize_in(p, bounds, a.subst(&binds))).collect::<Vec<_>>());
                    out.extend(value_of(p, bounds, of, trait_, args, name));
                } else if let Some(ty) = im.assoc.iter().find(|a| a.0 == name).map(|a| a.1).filter(|t| is_known(*t)) {
                    out.push(Giver { from: t, is_whole: false, ty: normalize_in(p, bounds, ty.subst(&binds)) });
                }
            }
        }
        out
    }
    pub fn given(&self, scope: ScopeId, writer: impl FnOnce() -> DefId, bounds: &[Bound], of: Ty, name: Ident) -> Choice {
        let of = normalize_in(&self.p, bounds, of);
        let mut all = self.givers(scope, bounds, of, name.sym);
        let is_one = |all: &[Giver]| all.windows(2).all(|w| w[0].ty == w[1].ty);
        if all.len() > 1 {
            all.sort_by_cached_key(|g| (self.p.path(g.from.def), crate::print::trait_ref(&self.p, g.from)));
            if is_one(&all) {
                all.truncate(1);
            }
        }
        if all.len() < 2 {
            return all.pop().map_or(Choice::None, Choice::Of);
        }
        let writer = writer();
        let of_writer = self.module_scope.get(&writer).copied().filter(|_| self.scopes.get(scope).is_none_or(|s| s.module != writer));
        let named = of_writer.into_iter().chain([scope]).map(|s| all.iter().map(|g| self.is_named_in(s, g.from.def)).collect::<Vec<_>>()).find(|n| n.contains(&true));
        if all.iter().any(|g| is_open(g.ty)) {
            return Choice::Open;
        }
        let is_named = named.is_some();
        if let Some(named) = named {
            let mut named = named.into_iter();
            all.retain(|_| named.next().unwrap());
            if is_one(&all) {
                return Choice::Of(all.swap_remove(0));
            }
        }
        Choice::Several(self.several(scope, of, name, &all, is_named))
    }
    fn several(&self, scope: ScopeId, of: Ty, name: Ident, all: &[Giver], is_named: bool) -> Diag {
        let mut shown: Vec<String> = all.iter().map(|g| format!("`{}`", crate::print::trait_ref(&self.p, g.from))).collect();
        shown.dedup();
        let d = Diag::error("E0241", name.span, format!("`{}` is ambiguous: `{}` has one from each of {}", name.sym, self.show(of), shown.join(" and ")));
        let mut traits: Vec<DefId> = all.iter().map(|g| g.from.def).collect();
        traits.dedup();
        let from = self.scopes.get(scope).map_or(DefId::NONE, |s| s.module);
        let path = |t: &DefId| {
            let paths = self.anywhere(scope, self.name(*t), TY);
            let own = format!("{}.{}", self.sm.packages.called_from(self.module_name_of(from), &self.p.path(self.module_of(*t))), self.name(*t));
            if let [one] = &paths[..] { Some(one.clone()) } else { paths.into_iter().find(|p| *p == own) }
        };
        let paths: Vec<String> = if is_named || traits.len() < 2 { vec![] } else { traits.iter().filter_map(path).collect() };
        let own = self.own_giver(scope, of, name.sym, all);
        let first = crate::print::trait_ref(&self.p, own.unwrap_or(&all[0]).from);
        let apart = format!("give the one you mean a name of its own: with `type {0}Of<T: {first}> = T.{0}`, `{0}Of<{1}>` is that of `{first}`", name.sym, self.show(of));
        match &paths[..] {
            [] => {
                let d = d.note(apart);
                if own.is_some() { self.with_a_name_of_its_own(d, scope, &first, name) } else { d }
            }
            [one] => self.with_use(d.note(format!("name the trait that is meant: `use {one}`")), one),
            _ => d.note(format!("name the trait that is meant: {}", paths.iter().take(MOST_NAMED).map(|p| format!("`use {p}`")).collect::<Vec<_>>().join(" or "))),
        }
    }

    fn own_giver<'g>(&self, scope: ScopeId, of: Ty, name: Symbol, all: &'g [Giver]) -> Option<&'g Giver> {
        let gives = |g: &Giver| self.p.impls.values().any(|i| i.ty == of && matches!(i.of, ImplOf::Trait(t) if t == g.from) && i.assoc.iter().any(|a| a.0 == name));
        let mut own = all.iter().filter(|g| gives(g));
        let (Some(one), None) = (own.next(), own.next()) else { return None };
        let names = &self.scopes[*self.module_scope.get(&self.scopes.get(scope)?.module)?].names;
        (one.from.args.is_empty() && !of.has(flags::PARAM) && names.get(&self.p.defs[one.from.def].name).is_some_and(|n| n.ty == one.from.def)).then_some(one)
    }
    fn with_a_name_of_its_own(&self, d: Diag, scope: ScopeId, giver: &str, name: Ident) -> Diag {
        let Some(file) = self.sm.file_of(name.span.lo).filter(|_| !name.span.is_made()).map(|f| self.sm.file(f)) else { return d };
        let at = |place: u32| (self.sm.settled(place) - file.base) as usize;
        let Some(before) = file.text[..at(name.span.lo)].strip_suffix('.') else { return d };
        let Some(from) = start_of_a_type(before) else { return d };
        let names = self.scopes.get(scope).and_then(|s| self.module_scope.get(&s.module)).map(|s| &self.scopes[*s].names);
        let alias = |called: &str| format!("type {called}<T: {giver}> = T.{}", name.sym);
        for called in [format!("{}Of", name.sym), format!("{}Of{giver}", name.sym)] {
            let is_there = file.text.lines().any(|l| l == alias(&called));
            if !is_there && names.is_some_and(|n| n.contains_key(&Symbol::intern(&called))) {
                continue;
            }
            let place = |at: usize| self.sm.unsettled(file.base + at as u32);
            let d = d.replace(Span::new(place(from), name.span.hi), format!("{called}<{}>", &before[from..]));
            let end = Span::new(place(file.text.len()), place(file.text.len()));
            return if is_there { d } else { d.replace(end, format!("{}\n{}\n", if file.text.ends_with('\n') { "" } else { "\n" }, alias(&called))) };
        }
        d
    }

    pub fn settle_open(&mut self, found: &mut Vec<Owned>) {
        self.knows_impls = true;
        if !self.numbers.open.swap(false, Ordering::Relaxed) {
            return;
        }
        self.numbers.aliases.lock().unwrap().retain(|_, t| !is_open(*t));
        let mut told: FxHashMap<DefId, Vec<(Ty, Span)>> = FxHashMap::default();
        for (d, x) in found.extract_if(.., |x| x.1.code == LATER) {
            told.entry(d).or_default().push((Ty(x.msg.parse().unwrap()), x.span));
        }
        let mut left: Vec<DefId> = self.new_defs().filter(|d| self.any_type_of(*d, &mut is_open)).chain(told.keys().copied()).collect();
        left.sort_unstable();
        left.dedup();
        let mut wrong: Vec<Owned> = vec![];
        let mut is_last = false;
        while !left.is_empty() {
            self.known.p.impl_cache.forget_failures();
            let mut has_moved = false;
            let mut next = vec![];
            for d in std::mem::take(&mut left) {
                let mut written = Round { is_last, ..Round::default() };
                for (t, span) in told.get(&d).into_iter().flatten() {
                    self.settled(d, *t, *span, &mut written);
                }
                let mut held = Round { is_last, ..Round::default() };
                let head = self.with_types(d, &mut |t, span| self.settled(d, t, span, &mut held));
                has_moved |= held.has_moved || !held.wrong.is_empty();
                wrong.extend(if written.wrong.is_empty() { held.wrong } else { written.wrong }.into_iter().map(|x| (d, x)));
                if written.stays || held.stays {
                    left.push(d);
                }
                next.push((d, head));
            }
            next.into_iter().for_each(|(d, head)| self.put_types(d, head));
            is_last = !has_moved;
        }
        self.known.p.impl_cache.forget_failures();
        let mut seen = FxHashSet::default();
        found.extend(wrong.into_iter().filter(|(d, x)| seen.insert((*d, x.span, x.msg.clone()))));
    }
    fn settled(&self, d: DefId, t: Ty, span: Span, round: &mut Round) -> Ty {
        if !is_open(t) {
            return t;
        }
        let inner = t.map(&mut |x| self.settled(d, x, span, round));
        let TyKind::Assoc { of, trait_, args, name } = inner.kind() else { return inner };
        if trait_.is_some() {
            return inner;
        }
        if is_open(of) {
            round.stays = true;
            return inner;
        }
        if of.has(flags::ERROR) {
            return Ty::ERROR;
        }
        let [scope, writer] = [args[0], args[1]].map(|n| n.as_const().unwrap() as u32);
        let (scope, writer) = (ScopeId(scope), DefId(writer));
        let p = &self.p;
        let (generics, self_ty) = match p.defs[d].kind {
            DefKind::Impl => p.impls.get(&d).map(|i| (&i.generics, Some(i.ty))),
            DefKind::Trait => p.traits.get(&d).map(|t| (&t.generics, Some(Ty::param(0, dream_base::sym::SELF_TYPE)))),
            DefKind::Service => p.services.get(&d).map(|s| (&s.generics, None)),
            _ => p.adts.get(&d).map(|a| (&a.generics, None)),
        }
        .unwrap_or((&EMPTY, None));
        let env = TyEnv { scope, generics, self_ty, assoc: &[] };
        let name = Ident { sym: name, span };
        let wrong = match self.asked_in(env, of, name) {
            Some(Ok(t)) => {
                round.has_moved = true;
                return t;
            }
            Some(Err(x)) => x,
            None if is_open(normalize_in(p, &generics.bounds, of)) => {
                if !round.is_last {
                    round.stays = true;
                    return inner;
                }
                self.no_projection(of, name)
            }
            None => match self.given(scope, || writer, &generics.bounds, of, name) {
                Choice::Of(g) => {
                    round.has_moved = true;
                    return g.written(normalize_in(p, &generics.bounds, of), name.sym);
                }
                Choice::Open if !round.is_last => {
                    round.stays = true;
                    return inner;
                }
                Choice::Open => self.no_projection(of, name),
                Choice::Several(x) => x,
                Choice::None => {
                    let mut named = self.traits_in_sight(scope, name.sym).filter(|t| self.takes_nothing(*t) && self.is_named_in(scope, *t));
                    if let (true, Some(one), None) = (of.has(flags::PARAM) && !matches!(of.kind(), TyKind::Param(..) | TyKind::Assoc { .. }), named.next(), named.next()) {
                        round.has_moved = true;
                        return Ty::new(TyKind::Assoc { of, trait_: one, args: &[], name: name.sym });
                    }
                    self.no_projection(of, name)
                }
            },
        };
        round.wrong.push(wrong);
        Ty::ERROR
    }

    pub fn settle_impls(&mut self, found: &mut Vec<Owned>) {
        let has = |t: Ty| t.has(flags::ASSOC);
        let of = |i: &Impl| match i.of {
            ImplOf::Trait(t) => Some((t.def, t.args)),
            ImplOf::Service(s, args) => Some((s, args)),
            ImplOf::Inherent => None,
        };
        let known: Vec<DefId> = self.p.impls.iter_from(self.old.impls).filter(|(_, i)| has(i.ty) || of(i).is_some_and(|x| x.1.iter().any(|t| has(*t)))).map(|(d, _)| *d).collect();
        if known.is_empty() {
            return;
        }
        for d in known {
            let i = &self.p.impls[&d];
            let (before, bounds) = (i.ty, &i.generics.bounds);
            let settled = |t: Ty| normalize_in(&self.p, bounds, t);
            let (ty, args) = (settled(before), of(i).map(|x| intern_tys(&x.1.iter().map(|t| settled(*t)).collect::<Vec<_>>())));
            let missing = [ty].iter().chain(args.unwrap_or(&[])).find_map(|t| self.missing_projection(*t, self.impl_span(d)));
            if let Some(x) = missing {
                found.push((d, x));
            }
            let target = of(i).map(|x| x.0);
            let i = self.known.p.impls.get_mut(&d).unwrap();
            i.ty = ty;
            match (&mut i.of, args) {
                (ImplOf::Trait(t), Some(args)) => t.args = args,
                (ImplOf::Service(_, a), Some(args)) => *a = args,
                _ => {}
            }
            let [had, has] = [before, ty].map(|t| head_key(t).unwrap_or(0));
            let Some(target) = target.filter(|_| had != has) else { continue };
            let index = &mut self.known.p.impl_index;
            if let Some(list) = index.get_mut(&(target, had)) {
                list.retain(|x| *x != d);
                if list.is_empty() {
                    index.remove(&(target, had));
                }
            }
            index.entry((target, has)).or_default().push(d);
        }
        self.known.p.impl_cache.forget_failures();
    }

    fn any_type_of(&self, d: DefId, is: &mut dyn FnMut(Ty) -> bool) -> bool {
        let mut found = false;
        self.with_types(d, &mut |t, _| {
            found |= is(t);
            t
        });
        found
    }
    fn with_types(&self, d: DefId, f: &mut dyn FnMut(Ty, Span) -> Ty) -> Option<Settled> {
        let p = &self.p;
        let at = p.defs[d].span;
        fn args(ts: Tys, at: Span, f: &mut dyn FnMut(Ty, Span) -> Ty) -> Tys {
            if ts.is_empty() { ts } else { intern_tys(&ts.iter().map(|t| f(*t, at)).collect::<Vec<_>>()) }
        }
        fn of_trait(t: TraitRef, at: Span, f: &mut dyn FnMut(Ty, Span) -> Ty) -> TraitRef {
            TraitRef { def: t.def, args: args(t.args, at, f) }
        }
        fn bounds(g: &mut Generics, at: Span, f: &mut dyn FnMut(Ty, Span) -> Ty) {
            if !g.bounds.is_empty() {
                g.bounds = g.bounds.iter().map(|b| Bound { ty: f(b.ty, at), trait_: of_trait(b.trait_, at, f) }).collect::<Vec<_>>().into();
            }
        }
        match p.defs[d].kind {
            DefKind::Impl => {
                let mut i = p.impls.get(&d)?.clone();
                bounds(&mut i.generics, at, f);
                i.ty = f(i.ty, at);
                i.of = match i.of {
                    ImplOf::Trait(t) => ImplOf::Trait(of_trait(t, at, f)),
                    ImplOf::Service(s, a) => ImplOf::Service(s, args(a, at, f)),
                    ImplOf::Inherent => ImplOf::Inherent,
                };
                i.assoc.iter_mut().for_each(|a| a.1 = f(a.1, at));
                Some(Settled::Impl(i))
            }
            DefKind::Trait => {
                let mut t = p.traits.get(&d)?.clone();
                bounds(&mut t.generics, at, f);
                t.supers.iter_mut().for_each(|s| *s = of_trait(*s, at, f));
                t.promises.iter_mut().for_each(|s| s.1 = of_trait(s.1, at, f));
                t.equal.iter_mut().for_each(|b| *b = Bound { ty: f(b.ty, at), trait_: of_trait(b.trait_, at, f) });
                Some(Settled::Trait(t))
            }
            DefKind::Service => {
                let mut s = p.services.get(&d)?.clone();
                bounds(&mut s.generics, at, f);
                Some(Settled::Service(s))
            }
            DefKind::Struct | DefKind::Enum => {
                let mut a = p.adts.get(&d)?.clone();
                bounds(&mut a.generics, at, f);
                a.variants.iter_mut().flat_map(|v| &mut v.fields).for_each(|x| x.ty = f(x.ty, x.span));
                Some(Settled::Adt(a))
            }
            _ => None,
        }
    }
    fn put_types(&mut self, d: DefId, head: Option<Settled>) {
        let p = &mut self.known.p;
        match head {
            Some(Settled::Impl(i)) => *p.impls.get_mut(&d).unwrap() = i,
            Some(Settled::Trait(t)) => *p.traits.get_mut(&d).unwrap() = t,
            Some(Settled::Service(s)) => *p.services.get_mut(&d).unwrap() = s,
            Some(Settled::Adt(a)) => *p.adts.get_mut(&d).unwrap() = a,
            None => {}
        }
    }
}

#[derive(Default)]
struct Round {
    is_last: bool,
    has_moved: bool,
    stays: bool,
    wrong: Vec<Diag>,
}
enum Settled {
    Adt(Adt),
    Trait(Trait),
    Service(Service),
    Impl(Impl),
}
