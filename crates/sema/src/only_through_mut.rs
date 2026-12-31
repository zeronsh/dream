use crate::resolve::{is_copy, is_copy_in, normalize};
use dream_base::{FxHashMap, FxHashSet, List, Span, sym};
use dream_thir::order::children;
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Why {
    Changes,
    TakesOut,
    HandsOn,
    LeadsTwo,
    SaysMany,
    Beside,
    Blind,
    Bits,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Breach {
    pub by: DefId,
    pub at: Span,
    pub why: Why,
}

pub const PROMISE: &str = "it changes only through mut";
const PARAMS: usize = 40;
const LARGEST: u32 = 1000;
const MOST_STEPS: usize = 1000;
const OF_PARAMS: u64 = (1 << PARAMS) - 1;
const FRESH: u64 = 1 << 40;
const LOOSE: u64 = 1 << 41;
const APART: u64 = 1 << 42;
const LENT: u64 = 1 << 43;
const RECAST: u64 = 1 << 44;
const BITS: u64 = 1 << 45;
const SHAPE: u64 = 1 << 46;

pub fn said(p: &Program, d: DefId, b: &Breach) -> String {
    let (by, name) = (p.defs[b.by].name, p.defs[d].name);
    match b.why {
        Why::Changes => format!("`{by}` changes what the `ptr` leads to without `mut`"),
        Why::TakesOut => format!("`{by}` takes a value out without `mut`, and it stays there as well"),
        Why::HandsOn => format!("`{by}` hands the `ptr` on, and what is done with it there is not followed"),
        Why::LeadsTwo => format!("`{by}` makes a `{name}` of a `ptr` that something else may know"),
        Why::Beside => format!("`{by}` changes what the `ptr` leads to beside the `{name}` that holds it"),
        Why::Blind => format!("`{by}` writes through a `ptr` that nobody can follow, and it may be the one of a `{name}`"),
        Why::Bits => format!("`{by}` looks at the memory of a value as if it had another type, and a `{name}` in it would give its `ptr` away"),
        Why::SaysMany => format!("a `{name}` can be copied, is `@shared`, or holds a type with a `ptr` of its own"),
    }
}
pub fn changed_by_a_reader<'a>(p: &'a Program, f: DefId, b: &'a Body) -> Vec<(DefId, Span)> {
    if p.is_std(f) || !p.is_trusted(f) {
        return vec![];
    }
    let mut types: Vec<DefId> = b.exprs.iter().filter_map(|e| if let ExprKind::Field(x, _) = e.kind { without_views(b.ty(x)).as_adt().map(|x| x.0) } else { None }).filter(|d| p.defs[*d].exclusive && !p.is_std(*d)).collect();
    types.sort();
    types.dedup();
    let mut out = vec![];
    for d in types {
        let mut search = Search { p, of: d, known: FxHashMap::default(), found: vec![], keeps_copies: true, looks_at: Some((f, b)), shaped: vec![], shapes: FxHashMap::default() };
        search.told(f);
        out.extend(search.found.iter().filter(|x| x.why == Why::Changes).map(|x| (d, x.at)).next());
    }
    out
}
fn without_views(mut t: Ty) -> Ty {
    while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
        t = x;
    }
    t
}

pub fn breaches(p: &Program, d: DefId) -> Vec<Breach> {
    let mut search = Search { p, of: d, known: FxHashMap::default(), found: vec![], keeps_copies: true, looks_at: None, shaped: vec![], shapes: FxHashMap::default() };
    let Some(a) = p.adts.get(&d) else { return vec![] };
    let mut own = a.variants.iter().flat_map(|v| &v.fields).map(|f| f.ty).filter(|t| p.holds_memory(*t));
    let says_many = a.lasts || p.defs[d].shared || own.any(|t| !matches!(t.kind(), TyKind::Ptr(_)));
    if says_many || is_copied(p, d, a) {
        search.breach(d, p.defs[d].span, Why::SaysMany);
        return search.found;
    }
    let pointees = a.variants.iter().flat_map(|v| &v.fields).filter_map(|f| if let TyKind::Ptr(x) = f.ty.kind() { Some(x) } else { None });
    search.keeps_copies = pointees.into_iter().all(|x| is_copy_in(p, &a.generics.bounds, x));
    let home = p.module_of(d);
    let all: Vec<DefId> = p.with_bodies().filter(|f| matches!(p.defs[*f].kind, DefKind::Fn | DefKind::Test | DefKind::Const)).filter(|f| p.module_of(*f) == home || p.is_trusted(*f) && !p.is_std(*f)).collect();
    for f in all {
        let Some(b) = p.contract(f).filter(|b| search.touches(b) || search.is_open(b)) else { continue };
        if b.params.len() > PARAMS {
            search.breach(f, p.defs[f].span, Why::HandsOn);
        }
        search.told(f);
    }
    search.reached();
    search.found.sort_by_key(|b| (b.at.lo, b.at.hi, b.by.0, b.why));
    let (mut said, mut places) = (FxHashSet::default(), FxHashSet::default());
    search.found.retain(|b| said.insert((b.by, b.why)) && places.insert(b.at));
    search.found
}
fn is_copied(p: &Program, d: DefId, a: &Adt) -> bool {
    let copy = p.lang.items.get(&sym::COPY);
    a.generics.params.is_empty() && is_copy(p, Ty::adt(d, &[])) || p.impls.iter().any(|(_, i)| matches!(&i.of, ImplOf::Trait(t) if Some(&t.def) == copy) && i.ty.as_adt().is_some_and(|x| x.0 == d))
}

#[derive(Clone, Copy, Default)]
struct Told {
    changes: u64,
    hands_on: u64,
    gives: u64,
    blind: bool,
}
struct Search<'a> {
    p: &'a Program,
    of: DefId,
    known: FxHashMap<DefId, Option<Told>>,
    found: Vec<Breach>,
    keeps_copies: bool,
    looks_at: Option<(DefId, &'a Body)>,
    shaped: Vec<Breach>,
    shapes: FxHashMap<DefId, Vec<Ty>>,
}
impl<'a> Search<'a> {
    fn breach(&mut self, by: DefId, at: Span, why: Why) {
        self.found.push(Breach { by, at, why });
    }
    fn is_one(&self, t: Ty) -> bool {
        matches!(without_views(t).kind(), TyKind::Adt(d, _) if d == self.of)
    }
    fn any_type(b: &Body, f: &mut dyn FnMut(Ty) -> bool) -> bool {
        b.exprs.iter().map(|e| e.ty).chain(b.locals.iter().map(|l| l.ty)).chain(b.pats.iter().map(|q| q.ty)).any(f)
    }
    fn touches(&self, b: &Body) -> bool {
        let mut seen = FxHashSet::default();
        Self::any_type(b, &mut |t| self.leads(t, &mut seen))
    }
    fn is_open(&self, b: &Body) -> bool {
        let casts = |e: &Expr| matches!(e.kind, ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut | Intrinsic::PtrCast | Intrinsic::LooseCast, .. });
        b.exprs.iter().any(casts) && Self::any_type(b, &mut is_open)
    }
    fn is_raw(&self, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
        if !seen.insert(t) {
            return false;
        }
        match t.kind() {
            TyKind::Ptr(_) => true,
            TyKind::Adt(d, _) if d == self.of => false,
            TyKind::Adt(d, _) if self.p.lang.items.get(&sym::KEEPS_TYPE) == Some(&d) => true,
            TyKind::Adt(d, args) => {
                let own = !self.p.is_std(d) && self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.is_raw(f.ty.subst(args), seen)));
                own || args.iter().any(|x| self.is_raw(*x, seen))
            }
            TyKind::Fn(_) => false,
            _ => t.any_part(&mut |x| self.is_raw(x, seen)),
        }
    }
    fn raw(&self, t: Ty) -> bool {
        self.is_raw(t, &mut FxHashSet::default())
    }
    fn leads(&self, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
        match t.kind() {
            TyKind::Adt(d, _) if d == self.of => true,
            _ if !seen.insert(t) => false,
            TyKind::Adt(d, args) => args.iter().any(|x| self.leads(*x, seen)) || self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.leads(f.ty.subst(args), seen))),
            _ => t.any_part(&mut |x| self.leads(x, seen)),
        }
    }
    fn holds_one(&self, t: Ty) -> bool {
        self.leads(t, &mut FxHashSet::default())
    }
    fn bits_of(&self, t: Ty) -> u64 {
        if self.may_hide_one(t, &mut FxHashSet::default()) {
            BITS
        } else if is_shape(t) {
            SHAPE
        } else {
            0
        }
    }
    fn may_hide_one(&self, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
        let t = normalize(self.p, t);
        match t.kind() {
            TyKind::Any(_) | TyKind::Fn(_) | TyKind::Opaque(..) | TyKind::Closure(..) | TyKind::Infer(_) | TyKind::Error => true,
            TyKind::Assoc { .. } => !is_shape(t),
            TyKind::Adt(d, _) if d == self.of => true,
            _ if !seen.insert(t) => false,
            TyKind::Adt(d, args) => args.iter().any(|x| self.may_hide_one(*x, seen)) || self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.may_hide_one(f.ty.subst(args), seen))),
            _ => t.any_part(&mut |x| self.may_hide_one(x, seen)),
        }
    }
    fn reached(&mut self) {
        let p = self.p;
        let of_a_trait = |f: DefId| p.gives_back.iter().any(|(_, x)| *x == f) || p.traits.contains_key(&p.defs[f].parent) || p.impls.get(&p.defs[f].parent).is_some_and(|i| !matches!(i.of, ImplOf::Inherent));
        let mut open: FxHashMap<DefId, Vec<Breach>> = FxHashMap::default();
        for b in std::mem::take(&mut self.shaped) {
            if of_a_trait(b.by) {
                self.found.push(b);
            } else {
                open.entry(b.by).or_default().push(b);
            }
        }
        if open.is_empty() {
            return;
        }
        let mut calls: FxHashMap<DefId, Vec<(DefId, Tys)>> = FxHashMap::default();
        for f in p.with_bodies() {
            let Some(b) = p.contract(f) else { continue };
            for e in b.exprs.iter() {
                if let ExprKind::Call { callee: Callee::Fn { def, args }, .. } | ExprKind::FnItem(def, args) = e.kind {
                    if !args.is_empty() && !p.is_std(def) {
                        calls.entry(def).or_default().push((f, args));
                    }
                }
            }
        }
        for (f, all) in open {
            let mut left: Vec<(DefId, Ty)> = self.shapes.get(&f).into_iter().flatten().map(|t| (f, *t)).collect();
            let mut seen: FxHashSet<(DefId, Ty)> = left.iter().copied().collect();
            let (mut is_given, mut grows) = (false, false);
            while let Some((d, t)) = left.pop().filter(|_| !is_given) {
                for (by, args) in calls.get(&d).into_iter().flatten() {
                    let t = t.subst(args);
                    if t.size() > LARGEST || seen.len() > MOST_STEPS {
                        grows = true;
                        continue;
                    }
                    let t = normalize(p, t);
                    let bits = self.bits_of(t);
                    is_given |= bits == BITS || bits == SHAPE && of_a_trait(*by);
                    if bits == SHAPE && seen.insert((*by, t)) {
                        left.push((*by, t));
                    }
                }
            }
            let is_begun = |d: &DefId| calls.get(d).into_iter().flatten().any(|(_, args)| !args.iter().any(|t| is_shape(*t)));
            if is_given || grows && seen.iter().any(|x| is_begun(&x.0)) {
                self.found.extend(all);
            }
        }
    }
    fn told(&mut self, f: DefId) -> Told {
        let all = Told { changes: OF_PARAMS, hands_on: OF_PARAMS, gives: OF_PARAMS | LOOSE, blind: true };
        if let Some(known) = self.known.get(&f) {
            return known.unwrap_or(all);
        }
        if self.looks_at.is_some_and(|only| only.0 != f) {
            return Told::default();
        }
        let p = self.p;
        let Some(b) = self.looks_at.map_or_else(|| p.body(f), |only| Some(only.1)).filter(|b| b.value.0.is_some() && b.params.len() <= PARAMS) else { return all };
        self.known.insert(f, None);
        let touches = self.touches(b);
        let mut look = Look { s: self, f, b, touches, held: vec![0; b.locals.len()], quiet: FxHashSet::default(), told: Told::default(), found: vec![], within: vec![], later: 0, in_closure: 0, made_in: FxHashMap::default(), counts: false };
        b.params.iter().enumerate().for_each(|(i, l)| look.held[l.0 as usize] = 1 << i);
        loop {
            let before = look.held.clone();
            look.value(b.value.0);
            if look.held == before {
                break;
            }
        }
        look.counts = true;
        let given = look.value(b.value.0);
        look.gives(b.value.0, given);
        let (told, found) = (look.told, look.found);
        self.known.insert(f, Some(told));
        self.found.extend(found);
        told
    }
}
fn is_a_number(t: Ty) -> bool {
    match t.kind() {
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Ptr(_) => true,
        TyKind::Tuple(all) => all.iter().all(|x| is_a_number(*x)),
        _ => false,
    }
}
fn is_open(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Any(_) | TyKind::Fn(_) | TyKind::Opaque(..) | TyKind::Closure(..)) || t.any_part(&mut is_open)
}
fn is_shape(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Param(..)) || t.any_part(&mut is_shape)
}

struct Look<'s, 'a> {
    s: &'s mut Search<'a>,
    f: DefId,
    b: &'a Body,
    touches: bool,
    held: Vec<u64>,
    quiet: FxHashSet<ExprId>,
    told: Told,
    found: Vec<Breach>,
    within: Vec<ExprId>,
    later: u32,
    in_closure: u32,
    made_in: FxHashMap<LocalId, (ExprId, Vec<ExprId>)>,
    counts: bool,
}
impl Look<'_, '_> {
    fn breach(&mut self, at: Span, why: Why) {
        if self.counts {
            self.found.push(Breach { by: self.f, at, why });
        }
    }
    fn span(&self, e: ExprId) -> Span {
        self.b.exprs[e].span
    }
    fn params_of(&self, from: u64) -> impl Iterator<Item = usize> + use<> {
        let n = self.b.params.len();
        (0..n).filter(move |i| from >> i & 1 != 0)
    }
    fn param(&self, i: usize) -> (Ty, LocalKind) {
        let l = &self.b.locals[self.b.params[i]];
        (l.ty, l.kind)
    }
    fn write(&mut self, from: u64, at: Span, why: Why) {
        if !self.counts {
            return;
        }
        for i in self.params_of(from) {
            let (ty, kind) = self.param(i);
            if !self.s.holds_one(ty) {
                self.told.changes |= 1 << i;
            } else if kind == LocalKind::Param(Mode::Read) {
                self.breach(at, why);
            }
        }
        if from & APART != 0 {
            self.breach(at, if why == Why::Changes { Why::Beside } else { why });
        }
        self.look_into(from, at);
        if from & LOOSE != 0 && from & BITS == 0 {
            self.told.blind = true;
            if self.touches {
                self.breach(at, Why::Blind);
            }
        }
    }
    fn leak(&mut self, from: u64, at: Span) {
        if !self.counts {
            return;
        }
        for i in self.params_of(from) {
            self.told.hands_on |= 1 << i;
            if self.s.holds_one(self.param(i).0) {
                self.breach(at, Why::HandsOn);
            }
        }
        if from & (APART | LENT) != 0 || from & BITS != 0 && self.touches {
            self.breach(at, Why::HandsOn);
        } else if from & SHAPE != 0 {
            self.s.shaped.push(Breach { by: self.f, at, why: Why::HandsOn });
        }
    }
    fn look_into(&mut self, from: u64, at: Span) {
        if from & BITS != 0 {
            self.breach(at, Why::Bits);
        } else if from & SHAPE != 0 && self.counts {
            self.s.shaped.push(Breach { by: self.f, at, why: Why::Bits });
        }
    }
    fn bits_of(&mut self, t: Ty) -> u64 {
        let bits = self.s.bits_of(t);
        let known = self.s.shapes.entry(self.f).or_default();
        if bits == SHAPE && !known.contains(&t) {
            known.push(t);
        }
        bits
    }
    fn hold(&mut self, l: LocalId, from: u64) {
        if self.s.raw(self.b.locals[l].ty) {
            self.held[l.0 as usize] |= from;
        }
    }
    fn bind(&mut self, pat: PatId, from: u64) {
        if pat.is_none() {
            return;
        }
        let each = |l: List<PatId>| self.b.pat_lists[l].to_vec();
        let parts = match self.b.pats[pat].kind {
            PatKind::Bind { local, sub } => {
                self.hold(local, from);
                vec![sub]
            }
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => {
                if self.s.is_one(self.b.pats[pat].ty) {
                    self.breach(self.b.pats[pat].span, Why::HandsOn);
                }
                self.b.field_pats[fields].iter().map(|f| f.1).collect()
            }
            PatKind::Tuple(l) | PatKind::Or(l) | PatKind::IterSeq { items: l, .. } => each(l),
            PatKind::ErrorCase { pat, .. } => vec![pat],
            PatKind::Seq { before, rest, after, .. } => each(before).into_iter().chain([rest]).chain(each(after)).collect(),
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => vec![],
        };
        parts.into_iter().for_each(|x| self.bind(x, from));
    }
    fn bound_by(&mut self, mode: Mode, value: ExprId) -> u64 {
        if mode != Mode::Mut {
            return self.value(value);
        }
        self.place(value);
        if self.s.raw(self.b.ty(value)) { self.value(value) } else { 0 }
    }
    fn sink(&mut self, e: ExprId) {
        if e.is_some() {
            let from = self.value(e);
            self.leak(from, self.span(e));
        }
    }
    fn some(&mut self, e: ExprId) -> u64 {
        if e.is_some() { self.value(e) } else { 0 }
    }
    fn gives(&mut self, e: ExprId, from: u64) {
        if e.is_none() {
            return;
        }
        if matches!(self.s.p.fns.get(&self.f).map(|s| s.ret.kind()), Some(TyKind::MutRef(_))) {
            self.place(e);
        }
        if !self.counts || !self.s.raw(self.b.ty(e)) {
            return;
        }
        let def = &self.s.p.defs[self.f];
        if def.is_pub || self.s.p.impls.get(&def.parent).is_some_and(|i| !matches!(i.of, ImplOf::Inherent)) {
            self.leak(from, self.span(e));
        }
        self.told.gives |= self.if_alone(e, from);
    }
    fn stripped(&self, mut e: ExprId) -> ExprId {
        loop {
            e = match self.b.exprs[e].kind {
                ExprKind::Intrinsic { op: Intrinsic::PtrCast | Intrinsic::LooseCast, args, .. } => self.b.expr_lists[args][0],
                ExprKind::Block { stmts, tail } if tail.is_some() && stmts.is_empty() => tail,
                _ => return e,
            };
        }
    }
    fn bottom(&self, mut e: ExprId) -> ExprId {
        loop {
            e = self.stripped(e);
            e = match self.b.exprs[e].kind {
                ExprKind::Intrinsic { op: Intrinsic::PtrAdd, args, .. } => self.b.expr_lists[args][0],
                _ => return e,
            };
        }
    }
    fn if_alone(&self, e: ExprId, from: u64) -> u64 {
        if from & FRESH != 0 && !self.is_alone(e) { from | LOOSE } else { from }
    }
    fn is_alone(&self, e: ExprId) -> bool {
        let e = self.bottom(e);
        let ExprKind::Local(l) = self.b.exprs[e].kind else { return matches!(self.b.exprs[e].kind, ExprKind::Call { .. }) };
        let Some((init, within)) = self.made_in.get(&l) else { return false };
        let is_call = matches!(self.b.exprs[self.bottom(*init)].kind, ExprKind::Call { .. });
        let mut names = self.b.exprs.ids().filter(|x| matches!(self.b.exprs[*x].kind, ExprKind::Local(y) if y == l));
        is_call && self.later == 0 && !self.b.locals[l].mutable && *within == self.within && names.all(|x| x == e || self.quiet.contains(&x))
    }
    fn calm(&mut self, e: ExprId) {
        let e = self.bottom(e);
        if self.counts && self.later == 0 && matches!(self.b.exprs[e].kind, ExprKind::Local(_)) {
            self.quiet.insert(e);
        }
    }
    fn unsaid(&mut self, e: ExprId) {
        if e.is_some() {
            if let ExprKind::Local(_) = self.b.exprs[e].kind {
                self.quiet.insert(e);
            }
            let b = self.b;
            children(b, e, &mut |x| self.unsaid(x));
        }
    }
    fn put(&mut self, value: ExprId, from: u64, own: Option<u64>) {
        if !self.counts || !self.s.raw(self.b.ty(value)) {
            return;
        }
        let is_known = from == 0 && self.stands_nowhere(value);
        if !is_known && own != Some(from & !RECAST) && (from & !RECAST != FRESH || !self.is_alone(value)) {
            self.breach(self.span(value), Why::LeadsTwo);
        }
    }
    fn stands_nowhere(&self, e: ExprId) -> bool {
        match self.b.exprs[self.stripped(e)].kind {
            ExprKind::Intrinsic { op: Intrinsic::IntToPtr, args, .. } => self.is_of_no_place(self.b.expr_lists[args][0]),
            _ => false,
        }
    }
    fn secret(&self, e: ExprId) -> u64 {
        if self.in_closure > 0 {
            return APART;
        }
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => match self.b.params.iter().position(|x| *x == l) {
                Some(i) => 1 << i,
                None if self.b.locals[l].kind == LocalKind::MutBorrow => LENT,
                None => APART,
            },
            ExprKind::Field(x, _) => match without_views(self.b.ty(x)).kind() {
                TyKind::Tuple(_) => self.secret(x),
                TyKind::Adt(d, _) if d != self.s.of && !self.s.p.is_std(d) && !self.s.p.is_handle(d) => self.secret(x),
                _ => APART,
            },
            ExprKind::Coerce(Coercion::ToView | Coercion::ToMut | Coercion::Through, x) if without_views(self.b.ty(x)) == without_views(self.b.ty(e)) => self.secret(x),
            _ => APART,
        }
    }
    fn place(&mut self, e: ExprId) {
        let x = self.b.exprs[e];
        match x.kind {
            ExprKind::Local(l) => {
                if self.s.raw(self.b.locals[l].ty) {
                    self.leak(self.held[l.0 as usize], x.span);
                }
            }
            ExprKind::Field(a, _) => {
                if self.s.is_one(self.b.ty(a)) && self.s.raw(x.ty) {
                    self.breach(x.span, Why::LeadsTwo);
                }
                self.place(a);
            }
            ExprKind::Index(a, b) => {
                self.sink(b);
                self.place(a);
            }
            ExprKind::Coerce(_, a) => self.place(a),
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad | Intrinsic::PtrPeek | Intrinsic::RefPlace | Intrinsic::RefLoad, args, .. } => {
                let of = self.b.expr_lists[args][0];
                let from = self.value(of);
                self.write(from, x.span, Why::Changes);
                if from & OF_PARAMS == 0 && matches!(self.b.ty(of).kind(), TyKind::Ptr(t) if self.s.holds_one(t)) {
                    self.breach(x.span, Why::Beside);
                }
                self.calm(of);
            }
            _ => {
                let from = self.value(e);
                self.write(from, x.span, Why::Changes);
                self.leak(from, x.span);
            }
        }
    }
    fn assign(&mut self, place: ExprId, value: ExprId) {
        let from = self.value(value);
        let raw = self.s.raw(self.b.ty(value));
        match self.b.exprs[place].kind {
            ExprKind::Local(l) if raw && self.b.locals[l].kind == LocalKind::Var && self.later == 0 => self.hold(l, from),
            ExprKind::Field(x, _) if raw && self.s.is_one(self.b.ty(x)) => {
                let own = match self.b.exprs[x].kind {
                    ExprKind::Local(l) if self.later == 0 && !self.points_at_its_own() => self.b.params.iter().position(|q| *q == l).map(|i| 1 << i),
                    _ => None,
                };
                self.put(value, from, own);
                self.place(x);
            }
            ExprKind::Local(_) if !raw => {}
            _ => {
                self.leak(from, self.span(value));
                self.place(place);
            }
        }
    }
    fn points_at_its_own(&self) -> bool {
        self.s.p.adts[&self.s.of].variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(x) if self.s.holds_one(x)))
    }
    fn call(&mut self, e: ExprId, callee: Callee, args: List<Arg>) -> u64 {
        let p = self.s.p;
        let x = self.b.exprs[e];
        let args: Vec<Arg> = self.b.args[args].to_vec();
        if let Callee::Fn { def, .. } = callee {
            if p.states_of_memory(def) {
                args.iter().for_each(|a| self.unsaid(a.value));
                return 0;
            }
            if p.defs[def].name.as_str() == "eq" && p.path(p.module_of(def)) == "std.ptr" {
                for a in args {
                    self.read(a.value);
                }
                return 0;
            }
        }
        let given: Vec<u64> = args
            .iter()
            .map(|a| {
                if a.mode == Mode::Mut {
                    self.place(a.value);
                }
                if a.mode != Mode::Mut || self.s.raw(self.b.ty(a.value)) { self.value(a.value) } else { 0 }
            })
            .collect();
        match callee {
            Callee::Fn { def, args: types } if !p.is_std(def) && p.is_trusted(def) && p.has_body(def) => {
                let told = self.s.told(def);
                let mut out = told.gives & !(OF_PARAMS | SHAPE);
                if told.gives & SHAPE != 0 {
                    let shapes = self.s.shapes.get(&def).cloned().unwrap_or_default();
                    out |= shapes.into_iter().fold(0, |all, t| all | self.bits_of(normalize(p, t.subst(types))));
                }
                for (i, (a, from)) in args.iter().zip(&given).enumerate() {
                    let (at, is_raw, bit) = (self.span(a.value), self.s.raw(self.b.ty(a.value)), |all: u64| i >= PARAMS || all >> i & 1 != 0);
                    if bit(told.changes) {
                        self.write(*from, at, Why::Changes);
                    }
                    if bit(told.hands_on) {
                        self.leak(*from, at);
                    }
                    self.look_into(*from, at);
                    if bit(told.gives) {
                        out |= if is_raw { self.if_alone(a.value, *from) } else if self.s.is_one(self.b.ty(a.value)) { self.secret(a.value) } else if self.s.holds_one(self.b.ty(a.value)) { APART } else { LOOSE };
                    }
                    if is_raw && !bit(told.hands_on) && !bit(told.gives) {
                        self.calm(a.value);
                    }
                }
                if told.blind && args.iter().any(|a| !is_a_number(self.b.ty(a.value))) {
                    self.told.blind = true;
                    if self.touches {
                        self.breach(x.span, Why::Blind);
                    }
                }
                return out;
            }
            Callee::Service { service, method, .. } if matches!(service.kind(), TyKind::Service(d, _) if p.lang.get("Alloc") == Some(d)) => {
                let name = p.defs[method].name;
                if let ("grow" | "free", Some(from)) = (name.as_str(), given.first()) {
                    self.write(from & !(BITS | SHAPE | LOOSE), x.span, Why::Changes);
                    return if name.as_str() == "grow" { FRESH | self.if_alone(args[0].value, *from) & LOOSE } else { 0 };
                }
                if let "alloc" | "alloc_zeroed" = name.as_str() {
                    return FRESH;
                }
            }
            Callee::Value(f) => self.sink(f),
            _ => {}
        }
        for (a, from) in args.iter().zip(&given) {
            self.leak(*from, self.span(a.value));
        }
        LOOSE
    }
    fn read(&mut self, e: ExprId) -> u64 {
        let from = self.value(e);
        self.calm(e);
        from
    }
    fn takes(&mut self, from: u64, t: Ty, at: Span) {
        self.look_into(from, at);
        if self.s.holds_one(t) {
            self.breach(at, Why::LeadsTwo);
        }
        if !self.s.keeps_copies && (from & RECAST != 0 || !is_copy_in(self.s.p, self.s.p.bounds_of(self.f), t)) {
            self.write(from & !(BITS | SHAPE | LOOSE), at, Why::TakesOut);
        }
    }
    fn intrinsic(&mut self, e: ExprId, op: Intrinsic, args: List<ExprId>) -> u64 {
        use Intrinsic::*;
        let x = self.b.exprs[e];
        let args = self.b.expr_lists[args].to_vec();
        let points_at = |c: &Self, e: ExprId| if let TyKind::Ptr(t) = c.b.ty(e).kind() { t } else { x.ty };
        match op {
            PtrAdd => {
                self.sink(args[1]);
                self.value(args[0])
            }
            PtrCast | LooseCast => {
                let from = self.value(args[0]);
                let t = points_at(self, args[0]);
                let hides = !matches!(x.ty.kind(), TyKind::Ptr(y) if y == t);
                from | RECAST | if hides { self.bits_of(t) } else { 0 }
            }
            PtrPeek | SliceFromRaw | StrFromBytes | StrBytes => {
                args[1..].iter().for_each(|a| self.sink(*a));
                let from = self.read(args[0]);
                self.look_into(from, x.span);
                from
            }
            PtrLoad | HeldLoad | VolatileLoad | AtomicLoad | AtomicPeek | AtomicObserve | SimdLoad => {
                args[1..].iter().for_each(|a| self.sink(*a));
                let from = self.read(args[0]);
                if matches!(x.ty.kind(), TyKind::MutRef(_)) {
                    self.write(from, x.span, Why::Changes);
                } else {
                    self.takes(from, x.ty, x.span);
                }
                from
            }
            PtrEqBytes | PtrCmpBytes | IsWritten | Prefetch => {
                for a in args {
                    let from = self.read(a);
                    self.look_into(from, x.span);
                }
                0
            }
            IntToPtr => {
                self.sink(args[0]);
                if self.is_of_no_place(args[0]) { 0 } else { LOOSE }
            }
            AddrOf => {
                self.sink(args[0]);
                let t = self.b.ty(args[0]);
                LOOSE | self.bits_of(t)
            }
            AddrOfMut => {
                self.place(args[0]);
                let t = self.b.ty(args[0]);
                if self.s.holds_one(t) { LOOSE | BITS } else { self.bits_of(t) & SHAPE }
            }
            MutSliceFromRaw => {
                args[1..].iter().for_each(|a| self.sink(*a));
                let from = self.read(args[0]);
                self.write(from, x.span, Why::Changes);
                from
            }
            PtrCopy | PtrMove => {
                let (to, from) = (self.read(args[0]), self.read(args[1]));
                args[2..].iter().for_each(|a| self.sink(*a));
                let (a, b) = (self.origin_type(args[0]), self.origin_type(args[1]));
                let both = if to & from & (BITS | SHAPE) != 0 && a == b && !self.s.holds_one(a) { !(BITS | SHAPE | LOOSE) } else { !0 };
                self.write(to & both, x.span, Why::Changes);
                let t = points_at(self, args[1]);
                self.takes(from & both, t, x.span);
                0
            }
            PtrStore | PtrSet | SimdStore | VolatileStore | AtomicStore | AtomicPut | AtomicPublish | AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicCas | AtomicChange | AtomicReplace => {
                args[1..].iter().for_each(|a| self.sink(*a));
                let to = self.read(args[0]);
                self.write(to, x.span, Why::Changes);
                to
            }
            _ => {
                args.iter().for_each(|a| self.sink(*a));
                LOOSE
            }
        }
    }
    fn origin_type(&self, mut e: ExprId) -> Ty {
        loop {
            e = match self.b.exprs[e].kind {
                ExprKind::Intrinsic { op: Intrinsic::PtrCast | Intrinsic::LooseCast | Intrinsic::PtrAdd, args, .. } => self.b.expr_lists[args][0],
                _ => return self.b.ty(e),
            };
        }
    }
    fn is_of_no_place(&self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Int(at) => (0..=64).contains(&at),
            ExprKind::Intrinsic { op, .. } => matches!(op, Intrinsic::AlignOf | Intrinsic::SizeOf),
            ExprKind::Cast(x) => self.is_of_no_place(x),
            _ => false,
        }
    }
    fn run(&mut self, e: ExprId, bodies: &[ExprId]) {
        self.within.push(e);
        bodies.iter().for_each(|x| self.sink(*x));
        self.within.pop();
    }
    fn arms(&mut self, arms: List<Arm>, from: u64) -> u64 {
        self.b.arms[arms].to_vec().into_iter().fold(0, |all, a| {
            self.bind(a.pat, from);
            self.sink(a.guard);
            all | self.value(a.body)
        })
    }
    fn stmt(&mut self, s: Stmt) {
        match s.kind {
            StmtKind::Let { pat, init, els, mode } => {
                if init.is_some() {
                    let from = self.bound_by(mode, init);
                    self.bind(pat, from);
                    if let PatKind::Bind { local, .. } = self.b.pats[pat].kind {
                        let within = self.within.clone();
                        self.made_in.insert(local, (init, within));
                    }
                }
                self.sink(els);
            }
            StmtKind::Ghost(_) => {}
            StmtKind::Assume(e) | StmtKind::Assert { cond: e, .. } => self.unsaid(e),
            StmtKind::Expr(e) | StmtKind::Expect(e) => {
                self.value(e);
            }
            StmtKind::Defer(e) => {
                self.later += 1;
                self.value(e);
                self.later -= 1;
            }
            StmtKind::Provide { value, handler, .. } => {
                self.sink(value);
                self.hold(handler, LOOSE);
            }
        }
    }
    fn value(&mut self, e: ExprId) -> u64 {
        let from = self.flow(e);
        if self.s.raw(self.b.ty(e)) { from } else { 0 }
    }
    fn is_an_address(&self, e: ExprId) -> Option<ExprId> {
        match self.b.exprs[e].kind {
            ExprKind::Intrinsic { op: Intrinsic::PtrToInt, args, .. } => Some(self.b.expr_lists[args][0]),
            _ => None,
        }
    }
    fn flow(&mut self, e: ExprId) -> u64 {
        use ExprKind::*;
        let b = self.b;
        let x = b.exprs[e];
        let at = x.span;
        match x.kind {
            Quant { .. } | Old(_) | Coerce(Coercion::ToGhost, _) => 0,
            FnItem(d, _) => {
                let p = self.s.p;
                if self.counts && !p.is_std(d) && p.is_trusted(d) && self.s.told(d).gives & OF_PARAMS != 0 && self.s.raw(p.sig(d).ret) && p.sig(d).params.iter().any(|q| self.s.holds_one(q.ty)) {
                    self.breach(at, Why::HandsOn);
                }
                0
            }
            Local(l) => self.held[l.0 as usize],
            Binary(op, _, p, q) if matches!(op, BinOp::Eq | BinOp::Ne) || x.ty == Ty::BOOL && [p, q].iter().all(|side| self.is_an_address(*side).is_some() || matches!(b.exprs[*side].kind, Int(_))) => {
                for side in [p, q] {
                    match self.is_an_address(side) {
                        Some(of) => drop(self.read(of)),
                        None if matches!(b.ty(side).kind(), TyKind::Ptr(_)) => drop(self.read(side)),
                        None => self.sink(side),
                    }
                }
                0
            }
            Coerce(Coercion::ToMut, a) => {
                self.place(a);
                if self.s.raw(b.ty(a)) { self.value(a) } else { 0 }
            }
            Coerce(Coercion::ToView | Coercion::Through | Coercion::NeverToAny, a) => self.value(a),
            Is(a, mode, pat) => {
                let from = self.bound_by(mode, a);
                self.bind(pat, from);
                0
            }
            Field(a, _) => {
                if self.s.is_one(b.ty(a)) {
                    self.value(a);
                    self.secret(a)
                } else if self.s.raw(b.ty(a)) {
                    self.value(a)
                } else {
                    self.sink(a);
                    LOOSE
                }
            }
            Index(a, i) => {
                self.sink(i);
                self.value(a)
            }
            Slice { base, lo, hi, .. } => {
                self.sink(lo);
                self.sink(hi);
                self.value(base)
            }
            Adt { fields, base, .. } => {
                let one = self.s.is_one(x.ty);
                let of_std = x.ty.as_adt().is_some_and(|(d, _)| self.s.p.is_std(d));
                let mut all = 0;
                for i in b.field_inits[fields].to_vec() {
                    if i.mode == Mode::Mut {
                        self.place(i.value);
                    }
                    let from = self.value(i.value);
                    if one {
                        self.put(i.value, from, None);
                    } else if !of_std || i.mode == Mode::Mut {
                        self.leak(from, self.span(i.value));
                    }
                    all |= from;
                }
                self.sink(base);
                if one && (base.is_some() || self.leaves_a_pointer_out(x.ty, fields)) {
                    self.breach(at, Why::LeadsTwo);
                }
                if of_std { all } else { 0 }
            }
            Tuple(l) | Array(l) | VecLit(l) => b.expr_lists[l].iter().fold(0, |all, a| all | self.value(*a)),
            Call { callee, args, .. } => self.call(e, callee, args),
            Intrinsic { op, args, .. } => self.intrinsic(e, op, args),
            Block { stmts, tail } => {
                b.stmts[stmts].iter().for_each(|s| self.stmt(*s));
                self.some(tail)
            }
            If { cond, then, els } => {
                self.sink(cond);
                self.value(then) | self.some(els)
            }
            Match { scrut, mode, arms } => {
                let from = self.bound_by(mode, scrut);
                self.arms(arms, from)
            }
            Catch { value, arms } | CatchResult { value, arms } => {
                self.value(value) | self.arms(arms, LOOSE)
            }
            Loop { body, .. } => {
                self.run(e, &[body]);
                LOOSE
            }
            While { cond, body, .. } => {
                self.run(e, &[cond, body]);
                0
            }
            For { pat, iter, mode, body, .. } => {
                let from = self.bound_by(mode, iter);
                self.bind(pat, from);
                self.run(e, &[body]);
                0
            }
            Return(value) => {
                let from = self.some(value);
                self.gives(value, from);
                0
            }
            PropagateOption(a) => self.value(a),
            ElseOption { value, block } => self.value(value) | self.value(block),
            Closure(c) => {
                let made = &b.closures[c];
                self.later += 1;
                self.in_closure += 1;
                for q in &made.captures {
                    self.leak(self.held[q.local.0 as usize], at);
                }
                made.params.iter().for_each(|q| self.hold(q.local, LOOSE));
                made.given.iter().for_each(|q| self.hold(q.1, LOOSE));
                for (pat, from) in made.copies.clone() {
                    let held = self.value(from);
                    self.leak(held, at);
                    self.bind(pat, held);
                }
                if made.body.is_some() && (matches!(made.ret.kind(), TyKind::MutRef(_)) || matches!(b.ty(made.body).kind(), TyKind::MutRef(_))) {
                    self.place(made.body);
                }
                self.run(e, &[made.body]);
                self.in_closure -= 1;
                self.later -= 1;
                0
            }
            Assign { place, value } => {
                self.assign(place, value);
                0
            }
            AssignOp { place, value, .. } => {
                self.sink(value);
                if !matches!(b.exprs[place].kind, Local(_)) {
                    self.place(place);
                }
                0
            }
            _ => {
                children(b, e, &mut |a| self.sink(a));
                LOOSE
            }
        }
    }
    fn leaves_a_pointer_out(&self, t: Ty, fields: List<FieldInit>) -> bool {
        let Some((d, _)) = t.as_adt() else { return false };
        let a = &self.s.p.adts[&d];
        let named: Vec<u32> = self.b.field_inits[fields].iter().map(|f| f.field).collect();
        a.variants.len() == 1 && a.variants[0].fields.iter().enumerate().any(|(i, f)| self.s.raw(f.ty) && !named.contains(&(i as u32)))
    }
}
