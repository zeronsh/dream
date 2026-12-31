use crate::folded::{Grown, may_be};
use crate::beside::{Beside, Hands};
use crate::check::Shared;
use crate::handlers::Handlers;
use crate::pin::Generator;
use crate::place::content_of;
use crate::props::{self, LENDS, Props, is_scalar};
use crate::shown::{QUESTIONS, Question, Shown};
use crate::later::{Later, Reach, Runs, Steps};
use crate::reach::Found;
use dream_base::{BitSet, FxHashMap, FxHashSet, Slots, Symbol, sym};
use dream_sema::resolve::{self, is_wordwise};
use dream_base::walk::{Met, Walk};
use dream_thir::reads::{Reads, replay, tracked};
use dream_thir::*;
use std::cell::RefCell;
use std::sync::{Arc, Mutex, OnceLock};

pub type Sources = u128;
pub type Sink = [Sources; 3];

pub const OWNED: usize = 0;
pub const TOP: usize = 1;
pub const DEEP: usize = 2;
pub const PLACE: usize = 3;

pub const MAX_PARAMS: usize = 28;
pub const CALLEE: usize = 29;
const BEYOND: usize = 30;
pub const ANYWHERE: Sources = source(BEYOND, OWNED);
const MOST_TYPES: usize = 64;
const MOST_PARTS: usize = 1000;
pub const PARAMETRIC: Sources = 1 << 125;
pub const ALLOC: Sources = 1 << 126;
pub const SERVICES: Sources = 1 << 127;
pub const PRODUCED: Sources = source(CALLEE, OWNED) | source(CALLEE, DEEP);
const ALL_OWNED: Sources = {
    let (mut m, mut i) = (ALLOC, 0);
    while i <= CALLEE {
        m |= source(i, OWNED);
        i += 1;
    }
    m
};

pub const PLACES: Sources = {
    let (mut m, mut i) = (0, 0);
    while i <= CALLEE {
        m |= source(i, PLACE);
        i += 1;
    }
    m
};
const REGIONS: Sources = ALL_OWNED | SERVICES | {
    let (mut m, mut i) = (0, 0);
    while i <= CALLEE {
        m |= source(i, DEEP);
        i += 1;
    }
    m
};

#[inline]
pub const fn source(param: usize, slot: usize) -> Sources {
    1 << (if param < BEYOND { param } else { BEYOND } * 4 + slot)
}

const VIEWS: u8 = 1 << TOP | 1 << DEEP;

#[derive(Clone, Copy, Debug, Default)]
struct Shape {
    explicit: u8,
    top: u64,
    deep: u64,
    owned: u64,
    held: u64,
    viewed: bool,
    lends: bool,
    wraps: bool,
}
impl Shape {
    fn add(&mut self, o: Shape) {
        self.explicit |= o.explicit;
        self.top |= o.top;
        self.deep |= o.deep;
        self.owned |= o.owned;
        self.held |= o.held;
        self.viewed |= o.viewed;
        self.lends |= o.lends;
        self.wraps |= o.wraps;
    }
    fn behind(self) -> Shape {
        let views = if self.explicit & VIEWS != 0 { 0b100 } else { 0 };
        Shape { explicit: views | self.explicit & 1, top: 0, deep: self.top | self.deep, ..self }
    }
    fn generics(&self) -> u64 {
        self.top | self.deep | self.owned
    }
}

#[derive(Clone, Debug)]
pub struct Flow {
    pub result: Sink,
    pub error: Sink,
    pub item: Sink,
    pub params: Vec<Sink>,
    pub callbacks: Vec<Option<Callback>>,
    pub wraps: u32,
    pub are_views: u32,
    pub fresh: u64,
    pub built: u64,
    pub shown: u64,
    pub hands_out: bool,
    pub places_as_views: bool,
    pub held: Sources,
    pub refs: u32,
    pub reads: u32,
    pub unnamed: u32,
    pub from: Vec<Origin>,
    pub filled: u32,
    pub sealed: Vec<Sources>,
    pub tells: Tells,
}
#[derive(Clone, Copy, Debug)]
pub struct Tells {
    params: u64,
    pub result: bool,
    pub handles: bool,
}
impl Tells {
    pub const ALL: Tells = Tells { params: !0, result: true, handles: true };
    pub fn param(self, i: usize) -> bool {
        i < 64 && self.params >> i & 1 != 0
    }
    pub fn of_contract(self, is_handler: bool) -> Tells {
        Tells { params: self.params >> is_handler as u32, ..self }
    }
    fn of_handler(self) -> Tells {
        Tells { params: self.params << 1, ..self }
    }
}
impl Flow {
    pub fn says_nothing_of_what_it_fills(&self) -> bool {
        self.from.iter().all(|o| !o.is_filled())
    }
    pub fn sources(&self, into: u32) -> Option<u32> {
        Origin::of(&self.from, into)
    }
    pub fn with_what_goes_in(&self, sink: Sink) -> Sink {
        through_what_is_filled(sink, &self.from, self.filled)
    }
    pub fn told_to_callers(&self) -> Option<Flow> {
        if self.from.is_empty() && self.sealed.is_empty() {
            return None;
        }
        let [mut result, mut error, item] = [self.result, self.error, self.item].map(|s| self.with_what_goes_in(s));
        let mut params: Vec<Sink> = self.params.iter().enumerate().map(|(i, s)| if self.sources(i as u32).is_some() { through_what_is_filled(*s, &self.from, self.filled & !1u32.checked_shl(i as u32).unwrap_or(0)) } else { *s }).collect();
        for (sink, sealed) in [&mut result, &mut error].into_iter().chain(&mut params).zip(&self.sealed) {
            *sink = sink.map(|s| s & !sealed);
        }
        let is_more = result != self.result || error != self.error || item != self.item || params != self.params;
        is_more.then(|| Flow { result, error, item, params, ..self.clone() })
    }
    pub fn gives_itself(&self, param: u32) -> bool {
        self.sources(param).is_some_and(|s| s >> param & 1 != 0)
    }
    pub fn shows_captured(&self, into: u32) -> bool {
        self.params.get(into as usize).is_some_and(|s| (s[TOP] | s[DEEP]) & PRODUCED != 0)
    }
    pub fn views_from(&self, into: u32) -> u32 {
        let sink = match self.params.get(into as usize) {
            Some(p) => *p,
            None if self.item != [0; 3] => self.item,
            None => self.result,
        };
        (0..self.params.len().min(MAX_PARAMS)).filter(|i| (sink[TOP] | sink[DEEP]) & sources_of(1 << i) != 0).fold(0, |a, i| a | 1 << i)
    }
}
#[derive(Clone, Debug)]
pub struct Callback {
    pub params: Vec<Argument>,
    pub body: Box<Flow>,
}
impl Callback {
    pub fn open(&self) -> u32 {
        self.params.iter().enumerate().take(MAX_PARAMS).filter(|(_, q)| q.explicit & VIEWS == 0).fold(0, |a, (i, _)| a | 1 << i)
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Argument {
    pub explicit: u8,
    pub from: Sink,
    pub held: Sources,
}

#[derive(Clone, Copy, Default)]
struct Need {
    explicit: bool,
    asked: bool,
    shown: bool,
    opened: bool,
    callbacks: bool,
    ambient: bool,
    generics: u64,
    callee: Sources,
}
struct Producer {
    makes: u64,
    from: Need,
}
fn params_in(t: Ty, known: &mut FxHashMap<Ty, u64>) -> u64 {
    if let TyKind::Param(i, _) = t.kind() {
        return 1 << i.min(63);
    }
    if !t.has(flags::PARAM) {
        return 0;
    }
    let is_long = matches!(t.kind(), TyKind::Assoc { of, .. } if matches!(of.kind(), TyKind::Assoc { .. }));
    if is_long && let Some(found) = known.get(&t) {
        return *found;
    }
    let mut found = 0;
    t.any_part(&mut |x| {
        found |= params_in(x, known);
        false
    });
    if is_long {
        known.insert(t, found);
    }
    found
}
#[derive(Default)]
struct Context {
    contains: Vec<u64>,
    known: RefCell<FxHashMap<Ty, Shape>>,
    whole: u64,
    producers: Vec<Producer>,
}

struct Signature<'a> {
    params: &'a [(Mode, Ty)],
    ret: Ty,
    item: Option<Ty>,
    fails: &'a [Ty],
    ambient: Sources,
    in_callback: bool,
    is_kept: bool,
    places: u32,
    handler: Option<Sources>,
    is_of_a_service: bool,
    allocates: bool,
    keeps: bool,
    services: &'a [Ty],
    from: Vec<Origin>,
}

pub struct Builder<'a> {
    pub p: &'a Program,
    pub props: &'a mut Props,
}

impl Builder<'_> {
    fn shape(&mut self, cx: &Context, t: Ty) -> Shape {
        let mut s = Shape::default();
        match t.kind() {
            TyKind::Str => s.explicit = 1 << TOP,
            TyKind::MutRef(x) if matches!(x.kind(), TyKind::Slice(_)) => s = self.shape(cx, x),
            TyKind::View(x) if props::is_copied_with_its_cells(self.props, self.p, x) => s = self.shape(cx, x),
            TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) => {
                let inner = self.shape(cx, x);
                let kept = if inner.explicit != 0 { 1 << DEEP } else { 0 };
                s = Shape { explicit: kept | 1 << TOP, top: 0, deep: inner.generics(), owned: 0, held: inner.owned | inner.held, viewed: true, lends: false, wraps: inner.wraps };
            }
            TyKind::Ptr(x) if self.p.is_only_known_to_c(x) => s.lends = true,
            TyKind::Ptr(x) => {
                s = self.shape(cx, x).behind();
                s.lends |= props::is_of_c(self.p, x);
                s.explicit |= 1 << TOP | 1 << OWNED;
            }
            TyKind::Array(x, _) => {
                s = self.shape(cx, x);
                s.lends = true;
            }
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => s = self.shape_of_all(cx, ts),
            TyKind::Adt(_, []) => {
                let own = self.props.of(self.p, t);
                s.explicit = (own & props::SLOTS) as u8;
                s.lends = own & LENDS != 0;
            }
            TyKind::Adt(d, args) => {
                let blank = vec![Ty::UNIT; args.len()];
                let own = self.props.of(self.p, Ty::adt(d, &blank));
                s.explicit = (own & props::SLOTS) as u8;
                s.lends = own & LENDS != 0;
                for (i, a) in args.iter().enumerate() {
                    let inner = self.shape(cx, *a);
                    let mut probe = blank.clone();
                    probe[i] = Ty::STR;
                    let found = self.props.of(self.p, Ty::adt(d, &probe));
                    if found & props::V0 != 0 {
                        s.add(inner);
                    }
                    if found & props::V1 != 0 {
                        s.add(Shape { lends: false, ..inner.behind() });
                    }
                    let seen = Ty::view(*a);
                    if matches!(seen.kind(), TyKind::View(_))
                        && let Some(owner) = self.p.lang.items.get(&sym::STRING)
                    {
                        probe[i] = Ty::adt(*owner, &[]);
                        let shown = self.props.of(self.p, Ty::adt(d, &probe)) & !own;
                        if shown & props::V0 != 0 {
                            s.add(self.shape(cx, seen));
                        }
                        if shown & props::V1 != 0 {
                            s.add(Shape { lends: false, ..self.shape(cx, seen).behind() });
                        }
                    }
                }
            }
            TyKind::Param(i, _) if i < 64 => {
                s.top = 1 << i;
                s.deep = cx.contains.get(i as usize).copied().unwrap_or(0);
                s.owned = 1 << i | s.deep;
                s.wraps = s.deep != 0;
                s.lends = true;
            }
            TyKind::Assoc { of, args, .. } => {
                let is_long = matches!(of.kind(), TyKind::Assoc { .. });
                if is_long && let Some(known) = cx.known.borrow().get(&t) {
                    return *known;
                }
                s = self.shape(cx, of);
                s.add(self.shape_of_all(cx, args));
                let any = s.generics();
                (s.top, s.deep, s.owned, s.viewed, s.lends) = (any, any, any, true, true);
                if is_long {
                    cx.known.borrow_mut().insert(t, s);
                }
            }
            TyKind::Fn(f) if f.kind == FnKind::Address => {}
            TyKind::Any(of) => {
                for (b, is) in dream_sema::any::meets(self.p, of) {
                    s.deep |= is.iter().map(|x| x.1).chain(b.args.iter().copied()).fold(0, |a, x| a | self.shape(cx, x).generics());
                }
                (s.explicit, s.owned, s.wraps, s.viewed, s.lends) = (0b111, s.deep, s.deep != 0, true, true);
            }
            TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Param(..) => {
                if let TyKind::Opaque(f, args) = t.kind()
                    && t.has(flags::PARAM | flags::ASSOC)
                    && let Some(o) = self.p.opaque.get(&f)
                {
                    let item = resolve::normalize(self.p, o.item.subst(args));
                    s.deep = self.shape(cx, item).generics();
                    (s.owned, s.wraps) = (s.deep, s.deep != 0);
                }
                s.explicit = 0b111;
                s.viewed = true;
                s.lends = true;
            }
            _ => {}
        }
        s
    }
    fn gives_only_places(&mut self, cx: &Context, t: Ty) -> bool {
        fn without(t: Ty, found: &mut bool) -> Ty {
            if let TyKind::MutRef(x) = t.kind() {
                *found |= !matches!(x.kind(), TyKind::Slice(_));
                return Ty::UNIT;
            }
            t.map(&mut |x| without(x, found))
        }
        let mut found = false;
        let rest = without(t, &mut found);
        let rest = self.shape(cx, rest);
        found && rest.explicit == 0 && rest.generics() == 0
    }
    fn shape_of_all(&mut self, cx: &Context, ts: &[Ty]) -> Shape {
        ts.iter().fold(Shape::default(), |mut s, t| {
            s.add(self.shape(cx, *t));
            s
        })
    }

    fn context(&mut self, g: &Generics) -> Context {
        let mut cx = Context { contains: vec![0; g.params.len().min(64)], ..Context::default() };
        for (i, gp) in g.params.iter().take(64).enumerate() {
            if let GenericKind::Implicit(b) = gp.kind
                && let TyKind::Adt(_, args) = b.kind()
            {
                cx.contains[i] |= self.shape_of_all(&cx, args).generics();
                cx.known.get_mut().clear();
            }
        }
        let bounds = self.with_promises(&g.bounds);
        loop {
            let before = cx.contains.clone();
            for b in &bounds {
                let inside = self.shape_of_all(&cx, b.trait_.args).generics();
                let owner = self.shape(&cx, b.ty).top;
                let stores_items = resolve::with_supers(self.p, b.ty, b.trait_).iter().any(|t| self.p.traits.get(&t.def).is_some_and(|t| !t.assoc.is_empty()));
                for i in bits(owner) {
                    let all = cx.contains[i] | inside & !(1 << i) | (stores_items as u64) << i;
                    if std::mem::replace(&mut cx.contains[i], all) != all {
                        cx.known.get_mut().clear();
                    }
                }
            }
            if cx.contains == before {
                break;
            }
        }
        let iter = self.p.lang.items.get(&sym::ITER).copied();
        for b in &bounds {
            if Some(b.trait_.def) != iter {
                for t in resolve::with_supers(self.p, b.ty, b.trait_) {
                    self.producers_of_bound(&mut cx, &Bound { ty: b.ty, trait_: t }, &g.bounds);
                }
            }
        }
        cx.whole = self.never_changed_inside(&cx, g);
        cx
    }
    fn never_changed_inside(&mut self, cx: &Context, g: &Generics) -> u64 {
        g.bounds.iter().fold(self.never_taken_apart(cx, g), |a, b| {
            let of = self.shape(cx, b.ty).generics();
            let changes = resolve::with_supers(self.p, b.ty, b.trait_).iter().any(|t| {
                let args: Vec<Ty> = std::iter::once(b.ty).chain(t.args.iter().copied()).collect();
                self.p.traits.get(&t.def).is_none_or(|t| {
                    t.methods.iter().any(|(_, m)| {
                        self.p.fns.get(m).is_none_or(|sig| {
                            let mut gives = |t: Ty| self.shape(cx, t.subst(&args)).generics() & of != 0;
                            gives(sig.ret) || sig.fails.iter().any(|t| gives(*t)) || sig.params.iter().any(|q| q.mode == Mode::Mut && gives(q.ty))
                        })
                    })
                })
            });
            if changes { a & !of } else { a }
        })
    }
    pub fn with_promises(&self, bounds: &[Bound]) -> Vec<Bound> {
        let mut known: FxHashMap<Ty, u64> = FxHashMap::default();
        let mut out = bounds.to_vec();
        let mut seen: Met<(DefId, Vec<u64>)> = Met::none();
        let mut left = bounds.to_vec();
        while let Some(b) = left.pop() {
            let key = (b.trait_.def, std::iter::once(b.ty).chain(b.trait_.args.iter().copied()).map(|t| params_in(t, &mut known)).collect());
            if !seen.is_new(key) {
                continue;
            }
            let Some(t) = self.p.traits.get(&b.trait_.def) else { continue };
            let full: Vec<Ty> = std::iter::once(b.ty).chain(b.trait_.args.iter().copied()).collect();
            left.extend(t.supers.iter().map(|s| Bound { ty: b.ty, trait_: TraitRef { def: s.def, args: subst_tys(s.args, &full) } }));
            for (name, s) in &t.promises {
                let ty = Ty::new(TyKind::Assoc { of: b.ty, trait_: b.trait_.def, args: b.trait_.args, name: *name });
                let more = Bound { ty, trait_: TraitRef { def: s.def, args: subst_tys(s.args, &full) } };
                out.push(more);
                left.push(more);
            }
        }
        out
    }
    fn never_becomes(&mut self, given: Ty, into: Ty, (sealed, taking): (u64, u64), hidden: &[Ty]) -> bool {
        let mut unused = vec![];
        let [from, to] = [given, into].map(|t| self.named_in_its_parts(t, &mut unused));
        let (Some(from), Some(to)) = (from, to) else { return false };
        let all = |of: &[u64]| of.iter().fold(0, |a, x| a | x);
        let (made_of, wanted) = (all(&from), all(&to));
        (made_of | wanted) & !sealed == 0 && wanted & taking == 0 && from.iter().all(|x| x & !wanted != 0 || *x == 0 && to.iter().all(|t| *t != 0)) && hidden.iter().all(|h| self.leaves_alone(*h, wanted))
    }
    fn takes_in_by_bounds(&mut self, g: &Generics) -> u64 {
        let own = g.params.iter().take(64).position(|q| q.name == sym::SELF_TYPE).map_or(0, |i| 1 << i);
        let mut all = own;
        for b in &g.bounds {
            let traits = resolve::with_supers(self.p, b.ty, b.trait_);
            let takes = traits.iter().any(|t| {
                let Some(x) = self.p.traits.get(&t.def) else { return true };
                x.methods.iter().any(|(_, m)| self.p.fns.get(m).is_none_or(|sig| sig.params.iter().skip(sig.has_self as usize).any(|q| self.props.of(self.p, q.ty) & props::SLOTS != 0)))
            });
            all |= if takes { named_in(b.ty).unwrap_or(u64::MAX) } else { 0 };
        }
        all
    }
    fn leaves_alone(&mut self, hidden: Ty, wanted: u64) -> bool {
        if named_in(hidden).is_some_and(|of| of & wanted == 0) {
            return true;
        }
        let TyKind::Fn(ft) = hidden.kind() else { return false };
        ft.params.iter().map(|q| q.1).chain([ft.ret]).chain(ft.fails.iter().copied()).all(|t| {
            let mut unused = vec![];
            let named = self.named_in_its_parts(t, &mut unused);
            unused.is_empty() && named.is_some_and(|named| named.iter().all(|x| *x != 0 && x & !wanted == 0))
        })
    }
    fn named_in_its_parts(&mut self, t: Ty, hidden: &mut Vec<Ty>) -> Option<Vec<u64>> {
        let (mut all, mut named, mut next) = (vec![t], vec![], 0);
        while let Some(t) = all.get(next).copied() {
            next += 1;
            if matches!(t.kind(), TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Assoc { .. }) || next > MOST_PARTS {
                return None;
            }
            if self.props.of(self.p, t) & props::SLOTS == 0 {
                continue;
            }
            named.push(named_in(t)?);
            let mut add = |x: Ty| {
                if !all.contains(&x) {
                    all.push(x);
                }
            };
            match t.kind() {
                TyKind::Any(_) | TyKind::Fn(_) => hidden.push(t),
                TyKind::Ptr(x) if props::is_of_c(self.p, x) => return None,
                TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Ptr(x) => add(x),
                _ => parts(self.p, t, &mut add),
            }
        }
        Some(named)
    }
    fn never_taken_apart(&mut self, cx: &Context, g: &Generics) -> u64 {
        let plain = (0..g.params.len().min(64)).filter(|i| matches!(g.params[*i].kind, GenericKind::Type)).fold(0, |a, i| a | 1 << i);
        g.bounds.iter().fold(plain, |a, b| if resolve::with_supers(self.p, b.ty, b.trait_).iter().any(|t| self.gives_memory(cx, &Bound { ty: b.ty, trait_: *t })) { a & !self.shape(cx, b.ty).generics() } else { a })
    }
    pub fn is_never_taken_apart(&mut self, t: Ty, g: &Generics) -> bool {
        if !matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. }) {
            return false;
        }
        let cx = self.context(g);
        let bounds = self.with_promises(&g.bounds);
        bounds.iter().filter(|b| b.ty == t).all(|b| resolve::with_supers(self.p, b.ty, b.trait_).iter().all(|s| !self.gives_memory(&cx, &Bound { ty: b.ty, trait_: *s })))
    }
    fn gives_memory(&mut self, cx: &Context, b: &Bound) -> bool {
        let Some(t) = self.p.traits.get(&b.trait_.def) else { return true };
        let mut args = vec![b.ty];
        args.extend_from_slice(b.trait_.args);
        !t.assoc.is_empty()
            || t.methods.iter().any(|(_, m)| {
                self.p.fns.get(m).is_none_or(|sig| {
                    let mut holds = |t: Ty| self.shape(cx, t.subst(&args)).explicit != 0;
                    holds(sig.ret) || sig.fails.iter().any(|t| holds(*t)) || sig.generator.is_some() || sig.params.iter().skip(sig.has_self as usize).any(|q| q.mode == Mode::Mut && holds(q.ty))
                })
            })
    }
    fn producers_of_service(&mut self, cx: &mut Context, service: Ty) {
        let TyKind::Service(d, args) = service.kind() else { return };
        let Some(sv) = self.p.services.get(&d).filter(|_| !args.is_empty()) else { return };
        let mut makes = 0;
        for sig in sv.methods.iter().filter_map(|(_, m)| self.p.fns.get(m)) {
            let handed = sig.params.iter().filter(|q| q.mode == Mode::Mut || callback_type(q.ty, &sig.generics).is_some()).map(|q| q.ty);
            let given = sig.params.iter().filter_map(|q| callback_type(q.ty, &sig.generics)).flat_map(|ft| ft.params.iter().map(|q| q.1));
            for t in handed.chain(given).chain([sig.ret]).chain(sig.fails.iter().copied()) {
                makes |= self.shape(cx, t.subst(args)).generics();
            }
        }
        cx.producers.push(Producer { makes, from: Need { ambient: true, ..Need::default() } });
        for sig in sv.methods.iter().filter_map(|(_, m)| self.p.fns.get(m)) {
            self.producers_of_shown(cx, sig, args);
            self.producers_of_filled(cx, sig, args);
        }
    }
    fn shape_as_given(&mut self, cx: &Context, t: Ty, args: &[Ty]) -> Shape {
        let t = t.subst(args);
        let Some(any) = args.first().copied().filter(|x| matches!(x.kind(), TyKind::Any(_))) else { return self.shape(cx, t) };
        let s = self.shape(cx, resolve::normalize(self.p, t));
        if t == any { Shape { explicit: 0, ..s } } else { s }
    }
    fn producers_of_bound(&mut self, cx: &mut Context, b: &Bound, stated: &[Bound]) {
        let Some(t) = self.p.traits.get(&b.trait_.def) else { return };
        let mut args = vec![b.ty];
        args.extend_from_slice(b.trait_.args);
        for (_, m) in &t.methods {
            let Some(sig) = self.p.fns.get(m) else { continue };
            let handed = sig.params.iter().filter_map(|q| callback_type(q.ty, &sig.generics)).flat_map(|ft| ft.params.iter().map(|q| q.1));
            let handed = handed.fold(0, |a, t| a | self.shape_as_given(cx, t, &args).generics());
            let makes = [sig.ret].iter().chain(&sig.fails).fold(0, |a, t| a | self.shape_as_given(cx, *t, &args).generics());
            let ambient = !sig.needs.is_empty() || self.needs_alloc(sig);
            for (makes, by_callbacks) in [(makes, true), (handed, false)] {
                let mut from = Need { ambient, ..Need::default() };
                for q in &sig.params {
                    if !by_callbacks && callback_type(q.ty, &sig.generics).is_some_and(|ft| self.only_takes(cx, ft, &args)) {
                        continue;
                    }
                    let s = self.shape_as_given(cx, q.ty, &args);
                    from.explicit |= s.explicit != 0;
                    from.asked |= s.explicit != 0;
                    from.callbacks |= takes_callbacks(self.p, q.ty, args.len());
                    from.generics |= s.generics();
                }
                if makes & !from.generics != 0 || makes != 0 && (from.explicit || from.ambient || from.generics & !makes != 0) {
                    cx.producers.push(Producer { makes, from });
                }
            }
            self.producers_of_shown(cx, sig, &args);
            self.producers_of_filled(cx, sig, &args);
            self.producers_of_what_is_put_in(cx, sig, &args, stated);
        }
    }
    fn only_takes(&mut self, cx: &Context, ft: &FnTy, args: &[Ty]) -> bool {
        [ft.ret].iter().chain(ft.fails).map(|t| self.shape_as_given(cx, *t, args)).all(|s| s.explicit == 0 && s.generics() == 0)
    }
    fn producers_of_what_is_put_in(&mut self, cx: &mut Context, sig: &FnSig, args: &[Ty], stated: &[Bound]) {
        let names = |t: Ty, i: usize| t.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if k as usize == i));
        if !sig.params.iter().enumerate().any(|(i, q)| q.mode == Mode::Mut && names(q.ty, 0) && Origin::of(&sig.from, i as u32).is_none()) {
            return;
        }
        let mut given: Vec<Ty> = vec![];
        let brought = sig.params.iter().flat_map(|q| self.brought_by(q.ty, &sig.generics, args.len()));
        for t in brought.collect::<Vec<_>>() {
            given.extend(args.iter().enumerate().skip(1).filter(|(i, _)| names(t, *i)).map(|(_, x)| *x));
            t.any(&mut |x| {
                if matches!(x.kind(), TyKind::Assoc { .. }) {
                    given.extend(resolve::stated(self.p, stated, x.subst(args)));
                }
                false
            });
        }
        let given = self.shape_of_all(cx, &given);
        let from = Need { explicit: given.explicit & VIEWS != 0, generics: given.generics(), ..Need::default() };
        let makes = self.shape(cx, args[0]).top;
        if makes != 0 && (from.explicit || from.generics & !makes != 0) {
            cx.producers.push(Producer { makes, from });
        }
    }

    fn brought_by(&self, t: Ty, generics: &Generics, known: usize) -> Vec<Ty> {
        let (mut all, mut next) = (vec![t], 0);
        while let Some(&t) = all.get(next) {
            next += 1;
            let mut more = match callback_type(t, generics) {
                Some(ft) => ft.params.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1).chain([ft.ret]).chain(ft.fails.iter().copied()).collect(),
                None => vec![],
            };
            t.any(&mut |x| {
                if let TyKind::Param(k, _) = x.kind()
                    && let Some(GenericKind::Implicit(b)) = generics.params.get(k as usize).map(|q| q.kind)
                    && !matches!(b.kind(), TyKind::Fn(_))
                {
                    more.push(b);
                }
                false
            });
            let names = |of: Ty| of.any(&mut |of| matches!(of.kind(), TyKind::Param(i, _) if i as usize >= known) && t.any(&mut |x| x == of));
            for b in self.with_promises(&generics.bounds).iter().filter(|b| names(b.ty)) {
                more.extend_from_slice(b.trait_.args);
            }
            more.retain(|t| !all.contains(t));
            all.append(&mut more);
        }
        all
    }
    fn producers_of_shown(&mut self, cx: &mut Context, sig: &FnSig, args: &[Ty]) {
        for (into, out) in [(Origin::RESULT, std::slice::from_ref(&sig.ret)), (Origin::ERROR, &sig.fails[..])] {
            let Some(set) = Origin::of(&sig.from, into) else { continue };
            let makes = out.iter().fold(0, |a, t| a | self.shape_as_given(cx, *t, args).generics());
            let mut from = Need::default();
            for q in bits((set & !Origin::ALLOC) as u64).filter_map(|j| sig.params.get(j)).filter(|q| q.mode != Mode::Move && !is_scalar(q.ty)) {
                let s = self.shape_as_given(cx, q.ty, args);
                from.generics |= s.generics();
                from.shown |= s.generics() != 0;
                from.opened |= s.generics() == 0 && s.explicit & VIEWS == 0;
            }
            if makes != 0 && (from.shown || from.opened) {
                cx.producers.push(Producer { makes, from });
            }
        }
    }
    fn producers_of_filled(&mut self, cx: &mut Context, sig: &FnSig, args: &[Ty]) {
        for (i, q) in sig.params.iter().enumerate().filter(|(_, q)| q.mode == Mode::Mut) {
            let Some(set) = Origin::of(&sig.from, i as u32) else { continue };
            let makes = self.shape_as_given(cx, q.ty, args).generics();
            let mut from = Need { ambient: set & Origin::ALLOC != 0, ..Need::default() };
            for j in bits((set & !Origin::ALLOC) as u64) {
                let s = self.shape_as_given(cx, sig.params[j].ty, args);
                from.callbacks |= takes_callbacks(self.p, sig.params[j].ty, args.len());
                from.explicit |= s.explicit != 0 || sig.params[j].mode != Mode::Move && !is_scalar(sig.params[j].ty);
                from.generics |= s.generics();
            }
            if makes != 0 {
                cx.producers.push(Producer { makes, from });
            }
        }
    }

    pub fn lends_views(&mut self, service: Ty) -> bool {
        let TyKind::Service(d, args) = service.kind() else { return true };
        let Some(sv) = self.p.services.get(&d) else { return true };
        self.p.lang.items.get(&sym::ALLOC) != Some(&d) && sv.methods.iter().any(|(_, m)| self.p.fns.get(m).is_none_or(|sig| self.method_lends(sig, args)))
    }
    pub fn method_lends(&mut self, sig: &FnSig, args: Tys) -> bool {
        self.lends_in(sig, args, sig.ret)
    }
    fn lends_only_iterators(&mut self, service: Ty) -> bool {
        let TyKind::Service(d, args) = service.kind() else { return false };
        let Some(sv) = self.p.services.get(&d) else { return false };
        sv.methods.iter().all(|(_, m)| {
            let Some(sig) = self.p.fns.get(m) else { return false };
            let gives = match sig.ret.kind() {
                TyKind::Opaque(f, of) => sig.generator.or_else(|| self.p.opaque.get(&f).map(|o| o.item.subst(of))).unwrap_or(sig.ret),
                _ => sig.ret,
            };
            !self.lends_in(sig, args, gives)
        })
    }
    fn lends_in(&mut self, sig: &FnSig, args: Tys, ret: Ty) -> bool {
        let kept = if self.needs_alloc(sig) { props::V0 | props::V1 } else { props::SLOTS };
        let mut lent = |t: Ty| self.props.of(self.p, t) & kept != 0;
        let shown = sig.params.iter().skip(sig.has_self as usize).filter_map(|q| callback_type(q.ty, &sig.generics)).any(|ft| ft.params.iter().any(|q| lent(q.1.subst(args))));
        let mut known = args.to_vec();
        for (i, q) in sig.generics.params.iter().enumerate().skip(args.len()) {
            let t = Ty::param(i as u32, q.name);
            let only_from_caller = !shown && matches!(q.kind, GenericKind::Type | GenericKind::Errors) && !sig.generics.bounds.iter().any(|b| b.ty == t);
            known.push(if only_from_caller { Ty::UNIT } else { t });
        }
        lent(ret.subst(&known)) || sig.fails.iter().any(|t| lent(t.subst(&known)))
    }
    pub fn lends_owners(&mut self, service: Ty) -> bool {
        if let Some(known) = self.props.lends_owners.get(&service) {
            return *known;
        }
        let found = self.find_whether_it_lends_owners(service, false);
        self.props.lends_owners.insert(service, found);
        found
    }
    fn lends_owners_beside_iterators(&mut self, service: Ty) -> bool {
        if let Some(known) = self.props.lends_owners_beside_iterators.get(&service) {
            return *known;
        }
        let found = self.lends_owners(service) && self.find_whether_it_lends_owners(service, true);
        self.props.lends_owners_beside_iterators.insert(service, found);
        found
    }
    fn holds_only_plain_memory(&mut self, t: Ty) -> bool {
        const MAY_GIVE_MORE: u32 = props::EXCLUSIVE | props::ITERATOR | props::CONFINED | props::HOLDS_RUNS | props::TASKS | props::TASKS_BEHIND | props::MAY_BE_TASKS | props::SHARED | props::REFS | props::GENERIC | props::RAW | props::LINEAR;
        self.props.of(self.p, t) & MAY_GIVE_MORE == 0 && !leads_to_one(self.p, t, &|x| matches!(x.kind(), TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Opaque(..) | TyKind::Any(_) | TyKind::Fn(_) | TyKind::Closure(..)))
    }
    fn find_whether_it_lends_owners(&mut self, service: Ty, beside_iterators: bool) -> bool {
        let TyKind::Service(d, args) = service.kind() else { return true };
        let Some(sv) = self.p.services.get(&d) else { return true };
        if self.p.lang.items.get(&sym::ALLOC) == Some(&d) || self.hands_back(service) || !self.lends_views(service) {
            return false;
        }
        sv.methods.iter().any(|(_, m)| {
            self.p.fns.get(m).is_none_or(|sig| {
                let from_caller = self.needs_alloc(sig);
                let item = match sig.ret.kind() {
                    TyKind::Opaque(f, of) if beside_iterators => sig.generator.or_else(|| self.p.opaque.get(&f).map(|o| o.item.subst(of))),
                    _ => None,
                };
                let is_plain = item.map(|t| t.subst(args)).is_some_and(|t| self.props.of(self.p, t) & props::O == 0 && self.holds_only_plain_memory(t));
                let mut owns = |t: Ty| self.props.of(self.p, t.subst(args)) & props::O != 0;
                let shown = |t: Ty| callback_type(t, &sig.generics).map_or(&[][..], |f| f.params);
                !from_caller && (!is_plain && (owns(sig.ret) || sig.generator.is_some_and(&mut owns)) || sig.fails.iter().any(|t| owns(*t)) || sig.params.iter().any(|q| q.mode == Mode::Mut && owns(q.ty) || shown(q.ty).iter().any(|a| owns(a.1))))
            })
        })
    }
    pub fn calls_handlers(&mut self, ret: Ty, needs: &[Ty]) -> bool {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        needs.iter().any(|s| !matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc)) && self.props.of(self.p, ret) & props::ITERATOR != 0
    }
    pub fn hands_out(&mut self, service: Ty) -> bool {
        if let Some(known) = self.props.hands_out.get(&service) {
            return *known;
        }
        let found = self.find_whether_it_hands_out(service);
        self.props.hands_out.insert(service, found);
        found
    }
    fn find_whether_it_hands_out(&mut self, service: Ty) -> bool {
        let TyKind::Service(d, args) = service.kind() else { return true };
        let Some(sv) = self.p.services.get(&d) else { return true };
        let sealed = self.p.defs[d].sealed;
        self.p.lang.items.get(&sym::ALLOC) != Some(&d)
            && sv.methods.iter().any(|(_, m)| {
                self.p.fns.get(m).is_none_or(|sig| {
                    if self.needs_alloc(sig) {
                        return false;
                    }
                    let mut grows = |t: Ty| self.props.of(self.p, t.subst(args)) & props::GROWS != 0 && !(self.is_given_or_handle(t, &sig.generics, args.len()) && (sealed || self.callbacks_take_nothing_of_the_handler(sig, args)));
                    grows(sig.ret) || sig.fails.iter().any(|t| grows(*t)) || sig.params.iter().skip(sig.has_self as usize).any(|q| q.mode == Mode::Mut && grows(q.ty) || callback_type(q.ty, &sig.generics).is_some_and(|ft| ft.params.iter().any(|q| q.0 != Mode::Read && grows(q.1))))
                })
            })
    }
    fn put_in_by_methods(&mut self, t: Ty) -> Option<Sink> {
        let TyKind::Any(ts) = t.kind() else { return None };
        self.put_in_through(dream_sema::any::parts(ts).map(|x| x.0).collect())
    }
    pub fn put_in_cells(&mut self, t: Ty) -> Sink {
        let mut into = Some([0; 3]);
        self.gather_put_in(t, &mut into, &mut vec![]);
        into.unwrap_or([!0; 3]).map(|s| if s & !(ALLOC | SERVICES | PARAMETRIC) != 0 { !0 } else { s })
    }
    pub fn may_mix_cells(&mut self, t: Ty) -> bool {
        let mut into = Some([0; 3]);
        self.gather_put_in(t, &mut into, &mut vec![]);
        into.is_none() && self.refs_side_by_side(t, 0) > 1
    }
    pub fn has_views_for_cells(&mut self, t: Ty) -> bool {
        let p = self.p;
        let Some(found) = self.beside_refs(t) else { return true };
        let Some(cells) = self.behind_refs(found.cells) else { return true };
        let (mut views, mut wanted) = (found.views, vec![]);
        views.extend(found.shows_cells);
        for (_, own) in &cells {
            if !own.cells.is_empty() {
                views.extend(own.views.iter().chain(&own.shows_cells));
            }
            wanted.extend(own.views.iter().chain(&own.shows_cells).copied());
        }
        if views.is_empty() || wanted.is_empty() {
            return false;
        }
        let memory = |all: &[Ty]| {
            let mut out: Vec<Ty> = vec![];
            for v in all.iter().map(|t| Viewed::beside_cells(p, *t)) {
                if v.top.is_empty() && v.deep.is_empty() {
                    return vec![Ty::ERROR];
                }
                out.extend(v.top.into_iter().chain(v.deep));
            }
            out.sort_unstable();
            out.dedup();
            out
        };
        let (views, wanted) = (memory(&views), memory(&wanted));
        views.iter().any(|m| wanted.iter().any(|w| contains_beside_cells(p, *m, *w)))
    }
    pub fn contents_of_cells(&mut self, t: Ty) -> Option<Vec<Ty>> {
        let cells = self.beside_refs(t)?.cells;
        Some(self.behind_refs(cells)?.into_iter().map(|c| c.0).collect())
    }
    fn behind_refs(&mut self, cells: Vec<Ty>) -> Option<Vec<(Ty, BesideRefs)>> {
        let (mut work, mut out) = (cells, vec![]);
        work.sort_unstable();
        work.dedup();
        let mut next = 0;
        while let Some(cell) = work.get(next).copied() {
            if next == MOST_TYPES {
                return None;
            }
            next += 1;
            let own = self.beside_refs(cell)?;
            for c in &own.cells {
                if !work.contains(c) {
                    work.push(*c);
                }
            }
            out.push((cell, own));
        }
        Some(out)
    }
    pub fn has_cells_with_views(&mut self, t: Ty) -> bool {
        let p = self.p;
        let Some(found) = self.beside_refs(t) else { return true };
        found.views.into_iter().any(|x| self.props.of(p, x) & props::REFS != 0) || found.cells.into_iter().any(|x| self.props.of(p, x) & (props::V0 | props::V1) != 0)
    }
    fn beside_refs(&mut self, t: Ty) -> Option<BesideRefs> {
        let p = self.p;
        let (mut out, mut seen, mut work) = (BesideRefs::default(), FxHashSet::default(), vec![t]);
        while let Some(t) = work.pop() {
            let k = self.props.of(p, t);
            if k & (props::REFS | props::V0 | props::V1) == 0 || !seen.insert(t) {
                continue;
            }
            if seen.len() > MOST_PARTS || t.size() > resolve::LARGEST {
                return None;
            }
            match t.kind() {
                TyKind::View(x) | TyKind::Slice(x) if k & props::REFS != 0 => {
                    out.shows_cells.push(t);
                    work.push(x);
                }
                TyKind::Slice(_) => out.views.push(t),
                TyKind::MutRef(x) | TyKind::Array(x, _) | TyKind::Ptr(x) => work.push(x),
                TyKind::Tuple(ts) => work.extend(ts),
                TyKind::Adt(d, args) if p.lang.items.get(&sym::REF) == Some(&d) => out.cells.push(args[0]),
                TyKind::Adt(d, args) if p.adts.contains_key(&d) => {
                    work.extend(args);
                    work.extend(p.adts[&d].variants.iter().flat_map(|v| &v.fields).map(|f| f.held().subst(args)));
                }
                _ => out.views.push(t),
            }
        }
        Some(out)
    }
    fn refs_side_by_side(&mut self, t: Ty, depth: usize) -> usize {
        let p = self.p;
        if self.props.of(p, t) & (props::REFS | props::GENERIC) == 0 {
            return 0;
        }
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) => self.refs_side_by_side(x, depth),
            TyKind::Tuple(ts) => ts.iter().map(|x| self.refs_side_by_side(*x, depth)).sum(),
            TyKind::Adt(d, args) if p.lang.items.get(&sym::REF) == Some(&d) => 1 + (self.props.of(p, args[0]) & props::REFS != 0) as usize,
            TyKind::Adt(d, args) if depth < 16 && p.adts.contains_key(&d) => {
                let of_variant = |v: &[Ty]| v.iter().map(|x| self.refs_side_by_side(*x, depth + 1)).sum::<usize>();
                let variants: Vec<Vec<Ty>> = p.adts[&d].variants.iter().map(|v| v.fields.iter().map(|f| f.held().subst(args)).collect()).collect();
                let known = variants.iter().map(|v| v.as_slice()).map(of_variant).max().unwrap_or(0);
                if known > 0 { known } else if p.is_handle(d) { 1 } else { 2 }
            }
            _ => 2,
        }
    }
    fn gather_put_in(&mut self, t: Ty, into: &mut Option<Sink>, seen: &mut Vec<Ty>) {
        let p = self.p;
        if into.is_none() || seen.contains(&t) || self.props.of(p, t) & (props::REFS | props::GENERIC) == 0 {
            return;
        }
        seen.push(t);
        match t.kind() {
            TyKind::Any(_) => {
                let put = self.put_in_by_methods(t);
                *into = into.zip(put).map(|(a, b)| [0, 1, 2].map(|k| a[k] | b[k]));
            }
            TyKind::View(x) | TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::Array(x, _) | TyKind::Ptr(x) => self.gather_put_in(x, into, seen),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().for_each(|x| self.gather_put_in(*x, into, seen)),
            TyKind::Adt(d, args) if p.lang.items.get(&sym::REF) != Some(&d) && !(p.is_handle(d) && !p.defs[d].exclusive) && seen.len() < 64 && p.adts.contains_key(&d) => {
                let fields: Vec<Ty> = p.adts[&d].variants.iter().flat_map(|v| &v.fields).map(|f| f.held().subst(args)).collect();
                args.iter().copied().chain(fields).for_each(|x| self.gather_put_in(x, into, seen));
            }
            _ => *into = None,
        }
    }
    pub fn put_in_by_bounds(&mut self, t: Ty, g: &Generics) -> Option<Sink> {
        let traits = self.traits_named(t, g);
        self.put_in_through(traits)
    }
    fn traits_named(&mut self, t: Ty, g: &Generics) -> Vec<DefId> {
        self.bounds_named(t, g).into_iter().map(|b| b.trait_.def).collect()
    }
    pub fn bounds_named(&mut self, t: Ty, g: &Generics) -> Vec<Bound> {
        let of = |t: Ty| {
            let mut found = vec![];
            t.any(&mut |x| {
                if let TyKind::Param(i, _) = x.kind() {
                    found.push(i);
                }
                false
            });
            found
        };
        let mut named = of(t);
        let mut next = 0;
        while let Some(i) = named.get(next).copied() {
            next += 1;
            if let Some(GenericKind::Implicit(b)) = g.params.get(i as usize).map(|q| q.kind) {
                named.extend(of(b).into_iter().filter(|j| !named.contains(j)).collect::<Vec<_>>());
            }
        }
        self.with_promises(&g.bounds).into_iter().filter(|b| of(b.ty).iter().any(|i| named.contains(i))).collect()
    }
    pub fn hands_itself_out(&mut self, t: Ty, g: &Generics) -> bool {
        let p = self.p;
        let copy = p.lang.items.get(&sym::COPY).copied();
        let open = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(..) | TyKind::Assoc { .. }));
        self.traits_named(t, g).into_iter().any(|d| {
            Some(d) == copy
                || p.traits.get(&d).is_none_or(|t| {
                    t.methods.iter().map(|(_, m)| p.sig(*m)).any(|sig| {
                        let shown = sig.params.iter().filter_map(|q| callback_type(q.ty, &sig.generics)).flat_map(|ft| ft.params).map(|q| q.1);
                        std::iter::once(sig.ret).chain(sig.generator).chain(sig.fails.iter().copied()).chain(shown).any(open)
                    })
                })
        })
    }
    fn put_in_through(&mut self, traits: Vec<DefId>) -> Option<Sink> {
        let p = self.p;
        let mut walk = Walk::from(traits);
        while let Some(d) = walk.next() {
            let t = p.traits.get(&d)?;
            walk.extend(t.supers.iter().map(|s| s.def).chain(t.promises.iter().map(|q| q.1.def)));
        }
        Some(walk.into_all().into_iter().map(|d| self.put_in_through_one(d)).fold([0; 3], |into, own| [0, 1, 2].map(|k| into[k] | own[k])))
    }
    fn put_in_through_one(&mut self, d: DefId) -> Sink {
        if let Some(known) = self.props.put_in.known(d) {
            return known;
        }
        self.props.put_in.start(d);
        while let Some(next) = self.props.put_in.next() {
            let into = self.put_in_by_the_methods_of(next);
            self.props.put_in.learn(next, into);
        }
        self.props.put_in.known(d).unwrap()
    }
    fn put_in_by_the_methods_of(&mut self, d: DefId) -> Sink {
        let p = self.p;
        let mut into = [0; 3];
        for (_, m) in &p.traits[&d].methods {
            let sig = p.sig(*m);
            if !sig.has_self {
                continue;
            }
            let tells = self.tells(*m);
            let given = self.of_fn(sig, &sig.from, None, (false, false), tells).params[0];
            into = [0, 1, 2].map(|k| into[k] | given[k] & !sources_of(1) & !PARAMETRIC);
            let given: Vec<Ty> = std::iter::once(sig.ret).chain(sig.generator).chain(sig.fails.iter().copied()).collect();
            if given.into_iter().any(|t| self.props.of(p, t) & (props::REFS | props::CHANNELS) != 0) {
                into = into.map(|s| s | !sources_of(1) & !PARAMETRIC);
            }
            for t in self.places_handed_out(sig) {
                let holds = self.props.of(p, t);
                if holds & props::O != 0 {
                    into[OWNED] |= !sources_of(1) & !PARAMETRIC & !SERVICES;
                }
                if holds & (props::V0 | props::V1 | props::GENERIC) != 0 {
                    into[TOP] |= !sources_of(1) & !PARAMETRIC;
                    into[DEEP] |= !sources_of(1) & !PARAMETRIC;
                }
            }
        }
        into
    }
    fn places_handed_out(&self, sig: &FnSig) -> Vec<Ty> {
        let shown: Vec<_> = sig.params.iter().filter_map(|q| callback_type(q.ty, &sig.generics)).flat_map(|ft| ft.params).collect();
        let mut places: Vec<Ty> = shown.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1).collect();
        for t in std::iter::once(sig.ret).chain(sig.generator).chain(sig.fails.iter().copied()).chain(shown.iter().map(|q| q.1)) {
            t.any(&mut |x| {
                if let TyKind::MutRef(x) = x.kind() {
                    places.push(x);
                }
                false
            });
        }
        places
    }
    fn is_handle(&mut self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Adt(d, args) if self.p.defs[d].sealed && self.props.of(self.p, Ty::adt(d, &vec![Ty::UNIT; args.len()])) & props::CONFINED != 0)
    }
    fn callbacks_take_nothing_of_the_handler(&mut self, sig: &FnSig, args: Tys) -> bool {
        const OPEN: u32 = props::GROWS | props::GENERIC | props::SHARED | props::REFS | props::CHANNELS | props::HOLDS_RUNS | props::RAW;
        sig.params.iter().all(|q| {
            let Some(ft) = callback_type(q.ty, &sig.generics) else { return !holds_a_callback(self.p, q.ty) && !holds_hidden(self.p, q.ty) };
            ft.needs.iter().all(|s| self.hands_back(*s))
                && ft.params.iter().all(|(_, t)| {
                    let is_plain = self.props.of(self.p, t.subst(args)) & OPEN == 0 && !holds_a_callback(self.p, *t) && !holds_hidden(self.p, *t);
                    is_plain || matches!(t.kind(), TyKind::Param(..)) && self.is_given_or_handle(*t, &sig.generics, args.len())
                })
        })
    }
    fn is_given_or_handle(&mut self, t: Ty, g: &Generics, of_service: usize) -> bool {
        match t.kind() {
            TyKind::Param(i, _) => i as usize >= of_service && g.params.get(i as usize).is_some_and(|q| matches!(q.kind, GenericKind::Type | GenericKind::Errors)) && !g.bounds.iter().any(|b| b.ty == t),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().all(|t| self.is_given_or_handle(*t, g, of_service)),
            TyKind::Adt(d, args) => {
                let own = self.props.of(self.p, Ty::adt(d, &vec![Ty::UNIT; args.len()]));
                let is_handle = self.p.defs[d].sealed && own & props::CONFINED != 0;
                (own & props::GROWS == 0 || is_handle) && args.iter().all(|t| self.is_given_or_handle(*t, g, of_service))
            }
            _ => self.props.of(self.p, t) & props::GROWS == 0,
        }
    }
    pub fn needs_alloc(&self, sig: &FnSig) -> bool {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        matches!(sig.flavor, FnFlavor::Comptime | FnFlavor::Macro) || sig.needs.iter().any(|t| matches!(t.kind(), TyKind::Service(d, _) if Some(d) == alloc))
    }
    pub fn hands_back(&self, service: Ty) -> bool {
        matches!(service.kind(), TyKind::Service(d, _) if self.p.defs[d].sealed && self.p.lang.items.get(&sym::ALLOC) != Some(&d))
    }
    pub fn holds_task(&mut self, t: Ty) -> bool {
        self.props.of(self.p, t) & (props::CONFINED | props::SHARED | props::GENERIC) != 0
    }
    fn is_handed(&mut self, t: Ty) -> bool {
        self.props.of(self.p, t) & (props::CONFINED | props::SHARED) != 0
    }
    fn gives_task(&mut self, sig: &FnSig) -> bool {
        self.holds_task(sig.ret) || sig.generator.is_some_and(|t| self.holds_task(t)) || sig.fails.iter().any(|t| self.holds_task(*t)) || sig.params.iter().any(|q| q.mode == Mode::Mut && self.holds_task(q.ty))
    }
    pub fn holds_run(&mut self, t: Ty) -> bool {
        let k = self.props.of(self.p, t);
        k & (props::V0 | props::V1) != 0 && k & (props::TASKS | props::MAY_BE_TASKS) != 0
    }
    pub fn starts_tasks(&mut self, t: Ty) -> bool {
        self.props.of(self.p, t) & props::TASKS != 0
    }
    pub fn holds_run_behind(&mut self, t: Ty) -> bool {
        self.props.of(self.p, t) & (props::TASKS_BEHIND | props::MAY_BE_TASKS) != 0
    }
    fn any_holds_run(&mut self, mut given: impl Iterator<Item = Ty> + Clone, generics: &Generics) -> bool {
        if !given.clone().any(|t| self.holds_run(t)) {
            return false;
        }
        if !generics.bounds.iter().any(|b| dream_sema::owned::asks(self.p, b.trait_.def)) {
            return true;
        }
        let mut told = self.props.within(generics.bounds.to_vec());
        given.any(|t| Builder { p: self.p, props: &mut told }.holds_run(t))
    }
    fn gives_run(&mut self, sig: &FnSig, tells: Tells) -> bool {
        let changed = sig.params.iter().enumerate().filter(|(i, q)| q.mode == Mode::Mut && tells.param(*i)).map(|(_, q)| q.ty);
        let given = [sig.ret].into_iter().chain(sig.generator).chain(sig.fails.iter().copied()).filter(|_| tells.result);
        self.any_holds_run(given.chain(changed), &sig.generics)
    }
    pub fn tells(&mut self, contract: DefId) -> Tells {
        let sig = self.p.sig(contract);
        let changed = || sig.params.iter().enumerate().take(64).filter(|(_, q)| q.mode == Mode::Mut);
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let given = || [sig.ret].into_iter().chain(sig.generator).chain(sig.fails.iter().copied());
        let parent = self.p.defs[contract].parent;
        let is_of_service = self.p.services.contains_key(&parent) && Some(parent) != alloc;
        let asks = is_of_service || sig.needs.iter().any(|t| !matches!(t.kind(), TyKind::Service(d, _) if Some(d) == alloc));
        let result = !asks || given().any(|t| self.holds_run(t));
        if !changed().any(|(_, q)| self.holds_run(q.ty)) && (!asks || !result) {
            return Tells { params: 0, result, handles: result || given().any(|t| self.is_handed(t)) };
        }
        let is_method = self.p.traits.contains_key(&parent) || is_of_service && !self.p.is_std(parent);
        let mut known = self.props.within(sig.generics.bounds.to_vec());
        let mut b = Builder { p: self.p, props: &mut known };
        let mut opens = None;
        let mut told = |t: Ty, of_method: bool| {
            let is_named = b.starts_tasks(t) || b.props.of(b.p, t) & props::TASKS_BEHIND != 0;
            b.holds_run(t) && (is_named || if is_method { of_method } else { *opens.get_or_insert_with(|| b.gives_open(sig)) })
        };
        let params = changed().fold(0, |all, (i, q)| all | (told(q.ty, false) as u64) << i);
        let result = !asks || given().any(|t| told(t, true));
        Tells { params, result, handles: result || given().any(|t| self.is_handed(t)) }
    }
    pub fn is_closed(&mut self, def: DefId, sig: &FnSig) -> bool {
        let parent = self.p.defs[def].parent;
        let mut known = self.props.within(sig.generics.bounds.to_vec());
        !self.p.traits.contains_key(&parent) && !self.p.services.contains_key(&parent) && !Builder { p: self.p, props: &mut known }.gives_open(sig)
    }
    pub fn holds_only_what_is_given(&mut self, t: Ty) -> bool {
        self.props.of(self.p, t) & (props::TASKS | props::TASKS_BEHIND) == 0 && !leads_to_one(self.p, t, &|t| !matches!(t.kind(), TyKind::Param(..)))
    }
    fn gives_open(&mut self, sig: &FnSig) -> bool {
        let p = self.p;
        let alloc = p.lang.items.get(&sym::ALLOC).copied();
        let asks = |needs: &[Ty]| needs.iter().any(|t| !matches!(t.kind(), TyKind::Service(d, _) if Some(d) == alloc));
        let gives = |b: &mut Self, f: &FnTy| asks(f.needs) && ([f.ret].iter().chain(f.fails).any(|t| b.holds_run(*t)) || f.params.iter().any(|q| q.0 == Mode::Mut && b.holds_run(q.1)));
        let mut called: Vec<Ty> = vec![];
        let mut traits: Vec<DefId> = sig.generics.bounds.iter().map(|b| b.trait_.def).collect();
        for q in &sig.params {
            if callback_type(q.ty, &sig.generics).is_some_and(|f| gives(self, f)) {
                return true;
            }
            let found = std::cell::RefCell::new((&mut called, &mut traits));
            leads_to_one(p, q.ty, &|t| {
                match t.kind() {
                    TyKind::Fn(_) => found.borrow_mut().0.push(t),
                    TyKind::Any(ts) => found.borrow_mut().1.extend(dream_sema::any::parts(ts).map(|x| x.0)),
                    _ => {}
                }
                false
            });
        }
        if called.iter().any(|t| matches!(t.kind(), TyKind::Fn(f) if gives(self, f))) {
            return true;
        }
        let mut walk = Walk::from(traits);
        while let Some(d) = walk.next() {
            let Some(t) = p.traits.get(&d) else { continue };
            walk.extend(t.supers.iter().map(|s| s.def).chain(t.promises.iter().map(|q| q.1.def)));
        }
        let traits = walk.into_all();
        let own = sig.needs.iter().filter_map(|s| if let TyKind::Service(d, _) = s.kind() { Some(d) } else { None }).filter(|d| !p.is_std(*d));
        let of_services = own.filter_map(|d| p.services.get(&d)).flat_map(|s| &s.methods).map(|m| (m.1, true));
        let of_traits = traits.iter().filter_map(|d| p.traits.get(d)).flat_map(|t| &t.methods).map(|m| (m.1, false));
        of_services.chain(of_traits).any(|(m, is_service)| {
            let Some(m) = p.fns.get(&m) else { return false };
            let mut known = self.props.within(m.generics.bounds.to_vec());
            let mut b = Builder { p, props: &mut known };
            let mut lends = |t: Ty| t.any(&mut |t| matches!(t.kind(), TyKind::MutRef(x) if b.holds_run(x) || b.holds_run_behind(x)));
            let items = match m.ret.kind() {
                TyKind::Opaque(of, args) => p.opaque.get(&of).map(|o| o.item.subst(args)),
                _ => m.generator,
            };
            let lends = lends(m.ret) || items.is_some_and(lends);
            let gives = [m.ret].into_iter().chain(m.generator).chain(m.fails.iter().copied()).any(|t| b.holds_run(t));
            let takes = m.params.iter().skip(m.has_self as usize).any(|q| q.mode != Mode::Read && b.holds_run(q.ty));
            let is_kept = |i: usize| i < 32 && m.from.iter().any(|o| o.from >> i & 1 != 0);
            let asked = m.params.iter().enumerate().filter(|(i, _)| is_kept(*i)).filter_map(|(_, q)| callback_type(q.ty, &m.generics)).any(|f| {
                let shown = f.params.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1);
                [f.ret].into_iter().chain(f.fails.iter().copied()).chain(shown).any(|t| b.holds_run(t))
            });
            let keeps = takes && !is_service && (gives || m.params.iter().any(|q| q.mode == Mode::Mut));
            lends || keeps || asked && !is_service || (is_service || asks(&m.needs)) && gives
        })
    }
    fn ambient(&mut self, needs: &[Ty], gives_task: bool, gives_run: bool) -> Sources {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        needs.iter().fold(0, |a, t| {
            let is_alloc = matches!(t.kind(), TyKind::Service(d, _) if Some(d) == alloc);
            a | if is_alloc {
                ALLOC
            } else if gives_run || (gives_task || !self.hands_back(*t)) && self.lends_views(*t) {
                SERVICES
            } else {
                0
            }
        })
    }

    pub fn of_fn(&mut self, sig: &FnSig, from: &[Origin], handler: Option<&FnSig>, (is_of_a_service, allocates): (bool, bool), tells: Tells) -> Flow {
        let mut params: Vec<(Mode, Ty)> = sig.params.iter().map(|q| (q.mode, q.ty)).collect();
        let gives_task = self.gives_task(sig);
        let gives_run = self.gives_run(sig, tells);
        let ambient = self.ambient(&sig.needs, gives_task, gives_run) | if self.needs_alloc(sig) { ALLOC } else { 0 };
        let mut kept = None;
        if let Some(h) = handler {
            params.insert(0, (h.params.first().map_or(Mode::Read, |q| q.mode), Ty::UNIT));
            kept = Some(self.ambient(&h.needs, true, gives_run) & !ambient);
        }
        let hands_out = sig.needs.iter().any(|s| self.hands_out(*s));
        let mut flow = Flow { hands_out, tells, ..self.of_signature(&Signature { params: &params, ret: sig.ret, item: sig.generator, fails: &sig.fails, ambient, in_callback: false, is_kept: false, places: 0, handler: kept, is_of_a_service, allocates, keeps: sig.keeps, services: &sig.needs, from: from.iter().filter(|o| !o.is_asked()).map(|o| if handler.is_some() && o.is_given_back() { Origin { from: o.from | 1, ..*o } } else { *o }).collect() }, &sig.generics) };
        if let Some(kept) = kept {
            let mut owns = |t: Ty| self.props.of(self.p, t) & props::O != 0;
            let into = |s: &mut Sink| s[OWNED] |= kept & REGIONS;
            if owns(sig.ret) {
                into(&mut flow.result);
            }
            if sig.generator.is_some_and(&mut owns) {
                into(&mut flow.item);
            }
            if sig.fails.iter().any(|t| owns(*t)) {
                into(&mut flow.error);
            }
            for (_, s) in params.iter().zip(&mut flow.params).skip(1).filter(|((mode, t), _)| *mode == Mode::Mut && owns(*t)) {
                into(s);
            }
        }
        if kept.is_none() && !gives_run && ambient & SERVICES != 0 && !(gives_task && sig.needs.iter().any(|s| self.hands_back(*s))) && self.keeps_no_iterator(sig) {
            flow.params.iter_mut().for_each(|s| *s = s.map(|x| x & !SERVICES));
        }
        if kept.is_none() && sig.params.len() <= MAX_PARAMS && ambient & SERVICES != 0 && !sig.needs.iter().any(|s| self.lends_owners(*s)) {
            let given = flow.callbacks.iter_mut().flatten().flat_map(|c| &mut c.params).map(|a| &mut a.from);
            let sinks = [&mut flow.result, &mut flow.error, &mut flow.item].into_iter().chain(&mut flow.params).chain(given);
            sinks.for_each(|s| s[OWNED] &= !SERVICES);
        }
        flow
    }
    pub fn told_to_callers(&mut self, sig: &FnSig, flow: &Flow) -> Option<Flow> {
        let told = flow.told_to_callers();
        let known = told.as_ref().unwrap_or(flow);
        let is_from_a_service = |s: &Sink| s[OWNED] & SERVICES != 0;
        let is_any = [&known.result, &known.error].into_iter().chain(&known.params).any(is_from_a_service);
        if !is_any || sig.params.len() > MAX_PARAMS || sig.needs.iter().any(|s| self.lends_owners_beside_iterators(*s)) {
            return told;
        }
        let of_params = |i: usize| sig.params.get(i).filter(|q| q.mode == Mode::Mut).map(|q| q.ty);
        let result = is_from_a_service(&known.result) && self.holds_only_plain_memory(sig.ret);
        let error = is_from_a_service(&known.error) && sig.fails.iter().all(|t| self.holds_only_plain_memory(*t));
        let params: Vec<usize> = (0..known.params.len()).filter(|i| is_from_a_service(&known.params[*i]) && of_params(*i).is_some_and(|t| self.holds_only_plain_memory(t))).collect();
        if !result && !error && params.is_empty() {
            return told;
        }
        let mut known = told.unwrap_or_else(|| flow.clone());
        if result {
            known.result[OWNED] &= !SERVICES;
        }
        if error {
            known.error[OWNED] &= !SERVICES;
        }
        params.into_iter().for_each(|i| known.params[i][OWNED] &= !SERVICES);
        Some(known)
    }
    fn keeps_no_iterator(&mut self, sig: &FnSig) -> bool {
        let is_open = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Opaque(..) | TyKind::Any(_) | TyKind::Fn(_)));
        let is_plain = |t: Ty| callback_type(t, &sig.generics).is_none_or(|ft| !ft.params.iter().any(|q| is_open(q.1)));
        sig.params.iter().all(|q| is_plain(q.ty)) && {
            let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
            sig.needs.iter().all(|s| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc) || self.lends_only_iterators(*s))
        }
    }
    pub fn of_callback(&mut self, ft: &FnTy, generics: &Generics) -> Flow {
        self.of_kept_callback(ft, generics, false)
    }
    pub fn callback_inside(&mut self, ft: &FnTy, sig: &FnSig) -> Callback {
        let cx = self.context(&sig.generics);
        let given: Vec<Option<u64>> = sig.params.iter().map(|q| given_out_by(q.ty, &sig.generics).into_iter().try_fold(0, |a, t| Some(a | named_in(t)?))).collect();
        let params = ft.params.iter().map(|q| {
            let asked = named_in(q.1).filter(|n| *n != 0 && sig.generics.bounds.is_empty() && given.len() <= MAX_PARAMS);
            let may_hold = |n: &Option<u64>| asked.is_none_or(|asked| n.is_none_or(|n| n & asked != 0));
            let from = given.iter().enumerate().take(MAX_PARAMS).filter(|x| may_hold(x.1)).fold(0, |a, (i, _)| a | sources_of(1 << i));
            let from = if asked.is_some() { from | ALLOC | SERVICES } else { !0 };
            Argument { explicit: self.shape(&cx, q.1).explicit, from: [from; 3], held: 0 }
        });
        let params = params.collect();
        Callback { params, body: Box::new(self.of_callback(ft, &sig.generics)) }
    }
    pub fn of_kept_callback(&mut self, ft: &FnTy, generics: &Generics, is_kept: bool) -> Flow {
        let changed = ft.params.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1);
        let gives_run = self.any_holds_run([ft.ret].into_iter().chain(ft.fails.iter().copied()).chain(changed), generics);
        let ambient = self.ambient(ft.needs, true, gives_run);
        let hands_out = ft.needs.iter().any(|s| self.hands_out(*s));
        let flow = self.of_signature(&Signature { params: ft.params, ret: ft.ret, item: None, fails: ft.fails, ambient, in_callback: true, is_kept, places: places_shown(ft), handler: None, is_of_a_service: false, allocates: false, keeps: false, services: ft.needs, from: ft.from.iter().copied().filter(|o| !o.is_asked()).collect() }, generics);
        let mut params = flow.params;
        for (i, sink) in params.iter_mut().enumerate() {
            let shows_captured = match Origin::of(ft.from, i as u32) {
                None => ft.kind != FnKind::Owned,
                Some(from) => from != 1 << i,
            };
            if !shows_captured {
                sink[TOP] &= !PRODUCED;
                sink[DEEP] &= !PRODUCED;
                if self.props.of(self.p, ft.params[i].1) & props::SHARED_OWNERS != 0 {
                    sink[OWNED] &= !PRODUCED;
                }
            }
        }
        Flow { hands_out, params, ..flow }
    }

    fn taken_by_who_gets_it(&mut self, sig: &Signature, generics: &Generics, fn_types: &[Option<&FnTy>]) -> u64 {
        if generics.params.is_empty() || !fn_types.iter().zip(sig.params).any(|(ft, q)| ft.is_some_and(|ft| (ft.kind == FnKind::Owned || is_given_away(q)) && ft.params.iter().any(|q| q.1.has(flags::PARAM | flags::ASSOC)))) {
            return 0;
        }
        let cx = self.context(generics);
        let mut next: Vec<Ty> = std::iter::once(sig.ret).chain(sig.fails.iter().copied()).collect();
        for (q, ft) in sig.params.iter().zip(fn_types) {
            match ft {
                Some(ft) => next.extend(types_of_callback(ft)),
                None if q.0 == Mode::Mut || self.props.of(self.p, q.1) & (props::REFS | props::SHARED) != 0 => next.push(q.1),
                None => {}
            }
            if matches!(q.1.erase_views().kind(), TyKind::Any(_)) {
                next.push(q.1.erase_views());
            }
        }
        next.extend_from_slice(sig.services);
        for b in &generics.bounds {
            add_trait(self.p, &mut next, b.ty, b.trait_);
        }
        next.iter_mut().for_each(|t| *t = with_callbacks_in_place(*t, generics));
        let (found, ..) = givers_behind(self.p, next);
        found.into_iter().fold(0, |a, t| match t.kind() {
            TyKind::Fn(ft) => ft.params.iter().fold(a, |a, q| a | self.shape(&cx, q.1).generics()),
            _ => a | self.shape(&cx, t).generics(),
        })
    }
    fn unable(&mut self, sig: &Signature, generics: &Generics, out: Ty, into: u32) -> [Sources; 3] {
        let named = Origin::of(&sig.from, into).unwrap_or(0);
        let wanted = Viewed::of(self.p, out);
        let mut r = [0; 3];
        let k = self.props.of(self.p, out);
        let hides_addresses = k & props::COPIED_OWNERS != 0;
        let is_seen_by_a_task = k & (props::TASKS | props::TASKS_BEHIND) != 0;
        for (i, q) in sig.params.iter().enumerate() {
            let offered = Viewed::of(self.p, q.1);
            let is_named = i < 32 && named >> i & 1 != 0;
            if !is_named && is_an_address(self.p, out) && props::is_of_c(self.p, content_of(q.1)) {
                r[TOP] |= sources_of(1 << i);
                r[DEEP] |= sources_of(1 << i);
                continue;
            }
            if !hides_addresses && wanted.never_looks_into(self.p, q.1) {
                r[TOP] |= source(i, OWNED);
                r[DEEP] |= source(i, OWNED);
            }
            for (slot, wanted) in [(TOP, &wanted.top), (DEEP, &wanted.deep)] {
                let supplied = |m: Ty| wanted.iter().any(|w| contains(self.p, m, *w, is_named || *w != Ty::STR));
                if callback_type(q.1, generics).is_some() && !wanted.contains(&Ty::ERROR) {
                    r[slot] |= source(i, PLACE) | source(i, TOP);
                    continue;
                }
                if !supplied(q.1) {
                    r[slot] |= source(i, PLACE);
                }
                let is_the_handler = i == 0 && sig.handler.is_some();
                if !is_the_handler && !wanted.is_empty() && ![q.1].iter().chain(&offered.top).chain(&offered.deep).any(|m| supplied(*m)) {
                    r[slot] |= source(i, DEEP);
                }
                if !(is_named && slot == DEEP && is_seen_by_a_task) && !offered.top.iter().any(|m| supplied(*m)) {
                    r[slot] |= source(i, TOP);
                }
            }
        }
        r
    }
    fn owns_nothing_it_could_give(&mut self, t: Ty) -> bool {
        const GIVES: u32 = props::O | props::EXCLUSIVE | props::ITERATOR | props::GENERIC | props::RAW | props::HOLDS_RUNS;
        self.props.of(self.p, t) & GIVES == 0 && self.no_cell_owns_memory(t)
    }
    pub fn holds_what_gives_memory(&mut self, t: Ty) -> bool {
        let t = content_of(t);
        if self.props.of(self.p, t) & props::CONFINED == 0 {
            return false;
        }
        if let Some(known) = self.props.gives_memory.get(&t) {
            return *known;
        }
        let gives = self.given_by_functions_in(t).into_iter().any(|t| self.props.of(self.p, t) & props::O != 0);
        self.props.gives_memory.insert(t, gives);
        gives
    }
    pub fn gives_only_what_grows(&mut self, t: Ty) -> bool {
        self.given_by_functions_in(content_of(t)).into_iter().all(|t| {
            let k = self.props.of(self.p, t);
            k & props::O == 0 || k & props::GROWS != 0 && k & props::CONFINED == 0
        })
    }
    fn given_by_functions_in(&self, t: Ty) -> Vec<Ty> {
        let given = std::cell::RefCell::new(vec![]);
        leads_to_one(self.p, t, &|t| {
            if let TyKind::Fn(ft) = t.kind()
                && ft.kind == FnKind::Owned
            {
                given.borrow_mut().extend([ft.ret].iter().chain(ft.fails));
            }
            false
        });
        given.into_inner()
    }
    pub fn with_functions_inside(&mut self, flow: &Flow, declared: &FnSig, given: &[(Mode, Ty)]) -> Option<Flow> {
        let hidden = |(q, (mode, t)): (&Param, &(Mode, Ty))| *mode == Mode::Read && q.ty != *t && callback_type(q.ty, &declared.generics).is_none() && self.holds_what_gives_memory(*t);
        let is_hidden: Vec<bool> = declared.params.iter().zip(given).take(MAX_PARAMS).map(hidden).collect();
        let more = (0..is_hidden.len()).filter(|i| is_hidden[*i]).fold(0, |a, i| a | source(i, OWNED));
        if more == 0 {
            return None;
        }
        let with = |s: Sink| [s[OWNED] | more, s[TOP], s[DEEP]];
        let params = declared.params.iter().zip(&flow.params).map(|(q, s)| if q.mode == Mode::Mut { with(*s) } else { *s }).collect();
        Some(Flow { result: with(flow.result), error: with(flow.error), item: with(flow.item), params, ..flow.clone() })
    }
    fn no_cell_owns_memory(&mut self, t: Ty) -> bool {
        let p = self.p;
        let (mut all, mut next) = (vec![t], 0);
        while let Some(t) = all.get(next).copied() {
            next += 1;
            let mut fields = vec![];
            match t.kind() {
                TyKind::View(x) | TyKind::Slice(x) => fields.push(x),
                TyKind::Str => {}
                _ if is_open(t) || next > MOST_TYPES => return false,
                _ => parts(p, t, &mut |x| fields.push(x)),
            }
            if let TyKind::Adt(d, args) = t.kind()
                && !p.defs[d].exclusive
                && (is_cell(p, t) || p.is_handle(d))
            {
                let is_empty = |x: &Ty| matches!(x.kind(), TyKind::Array(_, n) if n.as_const() == Some(0));
                if args.iter().any(|x| self.props.of(p, *x) & props::SLOTS != 0) || fields.iter().any(|x| !is_empty(x) && self.props.of(p, *x) & props::SLOTS != 0) {
                    return false;
                }
                continue;
            }
            for x in fields {
                if !all.contains(&x) {
                    all.push(x);
                }
            }
        }
        true
    }
    fn carries_nothing(&mut self, sig: &Signature) -> bool {
        let mut plain = |t: Ty| self.props.of(self.p, t) & props::SLOTS == 0;
        sig.from.is_empty() && sig.item.is_none() && plain(sig.ret) && sig.fails.iter().all(|t| plain(*t)) && sig.params.iter().all(|q| q.0 != Mode::Mut && callback_type(q.1, &Generics::default()).is_none() || plain(q.1)) && !sig.params.iter().any(|q| self.props.of(self.p, q.1) & (props::SHARED | props::REFS) != 0)
    }
    fn of_signature(&mut self, sig: &Signature, generics: &Generics) -> Flow {
        let n = sig.params.len();
        if n > MAX_PARAMS {
            let open = [!0; 3];
            let callbacks = sig.params.iter().map(|q| {
                let ft = callback_type(q.1, generics)?;
                Some(Callback { params: vec![Argument { explicit: 0b111, from: open, held: 0 }; ft.params.len()], body: Box::new(self.of_callback(ft, generics)) })
            });
            let callbacks = callbacks.collect();
            return Flow { result: open, error: open, item: open, params: vec![open; n], callbacks, wraps: 0, are_views: 0, fresh: !0, built: !0, shown: 0, hands_out: false, places_as_views: true, held: 0, refs: !0, reads: 0, unnamed: 0, from: vec![], filled: 0, sealed: vec![], tells: Tells::ALL };
        }
        let reads = sig.params.iter().enumerate().fold(0, |a, (i, q)| a | ((q.0 == Mode::Read) as u32) << i);
        if generics.params.is_empty() && sig.handler.is_none() && self.carries_nothing(sig) {
            return Flow { result: [0; 3], error: [0; 3], item: [0; 3], params: vec![[0; 3]; n], callbacks: vec![None; n], wraps: 0, are_views: 0, fresh: 0, built: 0, shown: 0, hands_out: false, places_as_views: false, held: 0, refs: 0, reads, unnamed: 0, from: vec![], filled: 0, sealed: vec![], tells: Tells::ALL };
        }
        let gives_memory: Vec<bool> = sig.params.iter().map(|q| q.0 == Mode::Read && self.holds_what_gives_memory(q.1)).collect();
        let mut cx = self.context(generics);
        let mut told = generics.bounds.iter().any(|b| crate::shared::may_reach_channels(self.p, b.trait_.def)).then(|| self.props.within(generics.bounds.to_vec()));
        let shapes: Vec<Shape> = sig.params.iter().map(|q| self.shape(&cx, q.1)).collect();
        let fn_types: Vec<Option<&FnTy>> = sig.params.iter().map(|q| callback_type(q.1, generics)).collect();
        let (within, is_exact) = if sig.in_callback || generics.params.is_empty() { (vec![], true) } else { givers_within(self.p, self.props, sig.params, sig.services, generics) };
        for (any, of) in within.iter().filter_map(|t| Some((*t, dream_sema::any::of(*t)?))) {
            for b in dream_sema::any::meets(self.p, of).flat_map(|x| resolve::with_supers(self.p, any, x.0)) {
                self.producers_of_bound(&mut cx, &Bound { ty: any, trait_: b }, &generics.bounds);
            }
        }
        let mut behind = Behind { p: self.p, generics, params: sig.params, callbacks: &fn_types, known: None };
        for (i, ft) in fn_types.iter().enumerate().filter_map(|(i, ft)| Some((Ok(i), (*ft)?))).chain(within.iter().filter_map(|t| if let TyKind::Fn(ft) = t.kind() { Some((Err(*t), ft)) } else { None })) {
            let mut makes = self.shape(&cx, ft.ret).generics() | self.shape_of_all(&cx, ft.fails).generics();
            let callee = i.map_or_else(|t| held_in(&mut behind, t, is_exact), |i| source(i, OWNED) | source(i, DEEP));
            let mut from = Need { callee, ..Need::default() };
            let named = Origin::of(ft.from, Origin::RESULT);
            let places = places_shown(ft);
            for (j, (m, t)) in ft.params.iter().enumerate() {
                let is_shown = places.checked_shr(j as u32).is_some_and(|p| p & 1 != 0);
                let s = self.shape(&cx, if is_shown { Ty::view(*t) } else { *t });
                let is_named = named.is_some_and(|set| set >> j & 1 != 0);
                from.explicit |= s.explicit & VIEWS != 0 || is_named && s.explicit != 0;
                from.asked |= is_named && s.explicit & VIEWS != 0;
                from.generics |= s.generics();
                let filled = *m == Mode::Mut || told.as_mut().unwrap_or(self.props).of(self.p, *t) & props::SHARED != 0;
                makes |= if filled { s.generics() } else { 0 };
            }
            cx.producers.push(Producer { makes, from });
        }

        for s in sig.services {
            self.producers_of_service(&mut cx, *s);
        }
        if sig.is_of_a_service && sig.ambient & ALLOC != 0 {
            let handed: Vec<Ty> = fn_types.iter().flatten().flat_map(|ft| ft.params.iter().map(|q| q.1)).collect();
            let makes = self.shape_of_all(&cx, &handed).generics();
            cx.producers.push(Producer { makes, from: Need { ambient: true, ..Need::default() } });
        }

        let mut all = sig.ambient;
        let gives_places = sig.item.is_some() || sig.ret.any(&mut |t| matches!(t.kind(), TyKind::MutRef(_)));
        for i in 0..n {
            all |= source(i, OWNED) | source(i, TOP) | source(i, DEEP);
            if sig.params[i].0 != Mode::Move && (!is_scalar(sig.params[i].1) || gives_places && sig.params[i].0 == Mode::Mut) && (!sig.in_callback || sig.places.checked_shr(i as u32).is_some_and(|p| p & 1 != 0)) {
                if !(sig.item.is_some() && lives_in_the_iterator(self.p, generics, sig.params[i].0, sig.params[i].1)) {
                    all |= source(i, PLACE);
                }
            }
        }
        if sig.in_callback {
            all |= PRODUCED;
        }
        let mut handed_in = sig.ambient | if sig.in_callback { PRODUCED } else { 0 };
        let mut handed_over = handed_in;
        for (i, (mode, _)) in sig.params.iter().enumerate() {
            if *mode != Mode::Read {
                handed_over |= source(i, OWNED) | source(i, DEEP);
            }
            if gives_memory[i] {
                handed_over |= source(i, OWNED);
            }
            if *mode == Mode::Move && self.owns_nothing_it_could_give(sig.params[i].1) {
                handed_over &= !(source(i, OWNED) | source(i, DEEP));
            }
            if *mode == Mode::Mut && (shapes[i].explicit & VIEWS == VIEWS || shapes[i].generics() != 0) {
                handed_over |= source(i, TOP);
            }
            if fn_types[i].is_some_and(|ft| ft.params.iter().any(|q| q.0 == Mode::Mut || told.as_mut().unwrap_or(self.props).of(self.p, q.1) & props::SHARED != 0)) {
                handed_in |= source(i, OWNED) | source(i, DEEP);
            }
        }
        handed_over |= handed_in;
        let lent = (0..n).filter(|i| sig.params[*i].0 == Mode::Mut).fold(0, |a, i| a | source(i, OWNED) | source(i, TOP) | source(i, DEEP));
        let refs = sig.params.iter().enumerate().fold(0, |a, (i, q)| a | ((self.props.of(self.p, q.1) & props::REFS != 0) as u32) << i);
        let linked = |slot: usize| bits(refs as u64).fold(0, |a, i| a | source(i, slot));
        let linked = [linked(OWNED) | linked(DEEP), 0, linked(DEEP)];
        let ret = self.shape(&cx, sig.ret);
        if sig.handler.is_some() {
            all |= source(0, TOP) | source(0, DEEP);
            if sig.allocates {
                all |= source(0, PLACE);
            } else if ret.explicit >> OWNED & 1 == 0 || sig.ambient & ALLOC != 0 {
                all &= !source(0, OWNED);
            }
        }

        let mut shares = |t: Ty| self.props.of(self.p, t) & props::COPIED_OWNERS != 0;
        let (error_shares, result_shares) = (sig.fails.iter().any(|t| shares(*t)), shares(sig.ret));
        let may_give_cells = error_shares || result_shares || sig.item.is_some() || matches!(sig.ret.kind(), TyKind::Opaque(..)) || sig.from.iter().any(|o| (o.into as usize) < n);
        let gives_cells_only = may_give_cells && std::iter::once(sig.ret).chain(sig.fails.iter().copied()).all(|t| copies_only_cells(self.p, t, &mut vec![]));
        let mut kept_by_owner = 0;
        let mut never_copied = 0;
        let named = Origin::of(&sig.from, Origin::RESULT).unwrap_or(0);
        for (i, (_, t)) in sig.params.iter().enumerate().filter(|(_, q)| q.0 == Mode::Read) {
            let is_open = fn_types[i].is_some() || i < 32 && named >> i & 1 != 0 || t.any(&mut |t| matches!(t.kind(), TyKind::Assoc { .. })) || told.as_mut().unwrap_or(self.props).of(self.p, *t) & props::SHARED != 0;
            let given = if is_open { *t } else { t.subst(&vec![Ty::UNIT; generics.params.len()]) };
            if !gives_memory[i] && told.as_mut().unwrap_or(self.props).of(self.p, given) & (props::COPIED_OWNERS | props::SHARED) == 0 {
                kept_by_owner |= (OWNED..=PLACE).fold(0, |a, slot| a | source(i, slot));
            }
            if !gives_cells_only {
                continue;
            }
            let lent = match t.kind() {
                TyKind::View(x) | TyKind::Slice(x) => x,
                _ => *t,
            };
            let hides_none = (i > 0 || sig.handler.is_none()) && fn_types[i].is_none() && !holds_callback(self.p, *t, true) && !holds_hidden(self.p, *t);
            if hides_none && told.as_mut().unwrap_or(self.props).of(self.p, lent) & (props::COPIED_OWNERS | props::SHARED | props::VIEWS_OWNED) == 0 {
                never_copied |= (OWNED..=PLACE).fold(0, |a, slot| a | source(i, slot));
            }
        }

        let is_known = sig.handler.is_none() && !sig.services.iter().any(|s| matches!(s.kind(), TyKind::Service(_, args) if !args.is_empty()));
        let hides = |ft: &&FnTy| ft.params.iter().map(|q| q.1).chain([ft.ret]).chain(ft.fails.iter().copied()).any(|t| holds_hidden(self.p, t));
        let handled = cx.producers.iter().fold(0, |a, pr| a | pr.makes | pr.from.generics);
        let sealed_in = if is_known && !fn_types.iter().flatten().any(hides) { self.never_taken_apart(&cx, generics) & !handled } else { 0 };
        let hidden = std::iter::once(sig.ret).chain(sig.fails.iter().copied()).chain(sig.params.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1)).any(|t| holds_hidden(self.p, t));
        let sealed_in = if hidden { 0 } else { sealed_in };
        let opaque = |s: &Shape| s.explicit == 0 && !s.wraps && s.generics() != 0 && s.generics() & !sealed_in == 0;
        let unnamed = shapes.iter().enumerate().take(MAX_PARAMS).filter(|(_, s)| opaque(s)).fold(0u32, |a, (i, _)| a | 1 << i);
        let opaque = bits(unnamed as u64).fold(0, |a, i| a | source(i, OWNED) | source(i, DEEP));
        let said_by_type = |s: &Shape| {
            let is_said = |i: &usize| sig.params.get(*i).is_some_and(|q| q.0 == Mode::Read) || shapes[*i].generics() & !s.generics() == 0;
            bits(unnamed as u64).filter(is_said).fold(0, |a, i| a | source(i, OWNED) | source(i, DEEP))
        };
        let mut out_of_sight = vec![];
        let is_seen = sealed_in != 0 && sig.params.iter().all(|q| self.named_in_its_parts(q.1, &mut out_of_sight).is_some());
        let taking = if is_seen { self.takes_in_by_bounds(generics) } else { 0 };
        let of_others: Vec<Sources> = (0..n).map(|i| match sig.params[i].0 {
            Mode::Mut if is_seen => (0..n).filter(|j| *j != i && self.never_becomes(sig.params[*j].1, sig.params[i].1, (sealed_in, taking), &out_of_sight)).fold(0, |a, j| a | source(j, OWNED) | source(j, TOP) | source(j, DEEP)),
            _ => 0,
        }).collect();
        let mut made = Made::default();
        let is_only_called = |i: &usize| sig.params[*i].0 != Mode::Move && fn_types[*i].is_some_and(|ft| ft.kind != FnKind::Owned);
        let captured = (0..n).filter(is_only_called).fold(0, |a, i| a | source(i, TOP));
        let mut silent = 0;
        for (i, ft) in fn_types.iter().enumerate().filter(|_| !sig.in_callback) {
            let Some(ft) = ft.filter(|ft| matches!(ft.kind, FnKind::Many | FnKind::Once)) else { continue };
            let given = ft.params.iter().filter(|q| q.0 == Mode::Mut || holds_hidden(self.p, q.1) || told.as_mut().unwrap_or(self.props).of(self.p, q.1) & (props::SHARED | props::REFS) != 0).map(|q| q.1);
            let out: Vec<Ty> = given.chain([ft.ret]).chain(ft.fails.iter().copied()).collect();
            let shown = self.shape_of_all(&cx, &out);
            if shown.explicit == 0 && shown.generics() == 0 {
                silent |= source(i, PLACE) | source(i, OWNED) | source(i, TOP) | source(i, DEEP);
            }
        }
        let is_declared = generics.params.iter().any(|q| q.name == sym::SELF_TYPE);
        let mut inside = Made::default();
        if is_declared {
            for g in 0..generics.params.len() {
                generic_sink(g, &cx, &shapes, all, (0, 0), sig.ambient, &mut inside);
            }
            cx.producers.retain(|pr| !pr.from.shown && !pr.from.opened);
        }
        let looked_through = if is_declared { 0 } else { (0..n).filter(|i| sig.params[*i].0 == Mode::Read && matches!(sig.params[*i].1.kind(), TyKind::View(_))).fold(0, |a, i| a | source(i, PLACE)) };
        let generic: Vec<Sink> = (0..generics.params.len()).map(|g| generic_sink(g, &cx, &shapes, all & !captured, (silent, looked_through), sig.ambient, &mut made)).collect();
        let unsaid = if sig.in_callback || sig.keeps || sig.from.is_empty() { 0 } else { ALLOC };
        let sink = |s: &Shape, own: Option<usize>, unable: [Sources; 3], shares: bool| -> Sink {
            let explicit = |slot: usize| match own {
                Some(i) if slot == OWNED && s.top != 0 => source(i, OWNED) | handed_over & !said_by_type(s) & !of_others[i],
                _ if s.explicit >> slot & 1 == 0 => 0,
                None if slot == OWNED => all & REGIONS & !opaque & !if shares { never_copied } else { kept_by_owner },
                None => all & !unable[slot],
                Some(i) if slot == OWNED => source(i, OWNED) | handed_over & !said_by_type(s) & !of_others[i],
                Some(i) => handed_in & !unsaid | (TOP..=DEEP).filter(|o| s.explicit >> o & 1 != 0).fold(0, |a, o| a | source(i, o)),
            };
            let gather = |set: u64, slots: &[usize]| bits(set).filter_map(|g| generic.get(g)).fold(0, |a, k| slots.iter().fold(a, |a, s| a | k[*s]));
            let kept = own.map_or(0, |i| if s.generics() != 0 { source(i, OWNED) | source(i, TOP) | source(i, DEEP) } else { 0 });
            let produced = if sig.in_callback && s.generics() != 0 { PRODUCED } else { 0 };
            let kept = kept | produced;
            let is_filled = own.is_some() && (s.top | s.deep) & made.built != 0;
            let parametric = |slot: usize| if s.explicit >> slot & 1 == 0 && !is_filled { PARAMETRIC } else { 0 };
            [
                explicit(OWNED) | gather(s.owned, &[OWNED]) | kept & ALL_OWNED | parametric(OWNED),
                explicit(TOP) | gather(s.top, &[TOP]) | if s.top != 0 { kept & !ALL_OWNED } else { 0 } | parametric(TOP),
                explicit(DEEP) | gather(s.top, &[DEEP]) | gather(s.deep, &[TOP, DEEP]) | kept & !ALL_OWNED | parametric(DEEP),
            ]
        };
        let failed = self.shape_of_all(&cx, sig.fails);
        let grown = (0..n).filter(|i| sig.params[*i].0 == Mode::Mut).fold(0, |a, i| a | source(i, OWNED));
        let mut error = sink(&failed, None, if failed.explicit & VIEWS != 0 { self.unable(sig, generics, Ty::error_set(sig.fails), Origin::ERROR) } else { [0; 3] }, error_shares);
        let is_kept = |t: Ty| holds_callback(self.p, t, false) || callback_type(t, generics).is_some_and(|ft| ft.kind == FnKind::Owned);
        let callbacks_given = (0..n).filter(|i| sig.params[*i].0 == Mode::Move && is_kept(sig.params[*i].1)).fold(0, |a, i| a | source(i, OWNED) | source(i, TOP) | source(i, DEEP));
        let lends_owners = |i: &usize| fn_types[*i].is_some() || sig.params[*i].0 != Mode::Read && told.as_mut().unwrap_or(self.props).of(self.p, sig.params[*i].1) & props::EXCLUSIVE != 0;
        let lent_out = (0..n).filter(lends_owners).fold(0, |a, i| a | source(i, OWNED) | source(i, DEEP));
        let mut params: Vec<Sink> = Vec::with_capacity(n);
        let mut closed = 0u32;
        for (i, (mode, t)) in sig.params.iter().enumerate() {
            params.push(match (mode, t.kind()) {
                (Mode::Mut, TyKind::Slice(x)) => {
                    let s = sink(&self.shape(&cx, x), Some(i), [0; 3], true);
                    let own = source(i, DEEP);
                    [s[OWNED] | own, 0, (s[TOP] | s[DEEP] | own) & !(source(i, TOP) | source(i, PLACE))]
                }
                (Mode::Mut, _) => {
                    let mut s = sink(&shapes[i], Some(i), [0; 3], true);
                    if !shapes[i].viewed {
                        s[OWNED] &= !source(i, DEEP);
                        s[TOP] &= !(source(i, OWNED) | source(i, PLACE));
                        s[DEEP] &= !(source(i, OWNED) | source(i, PLACE));
                    } else {
                        let own = source(i, PLACE) | if shapes[i].generics() & made.shown != 0 { source(i, OWNED) } else { 0 };
                        s[TOP] &= !own;
                        s[DEEP] &= !own;
                    }
                    if self.is_handle(*t) {
                        s[OWNED] &= !source(i, TOP);
                    }
                    if shapes[i].generics() != 0 && holds_hidden(self.p, *t) {
                        s[TOP] |= s[DEEP];
                        s[OWNED] |= s[DEEP];
                    }
                    let k = told.as_mut().unwrap_or(self.props).of(self.p, *t);
                    if k & (props::CHANNELS | props::O | props::REFS) == props::CHANNELS {
                        let content = crate::shared::storable(self.p, told.as_mut().unwrap_or(self.props), *t);
                        if self.shape(&cx, content).explicit >> OWNED & 1 != 0 {
                            s[OWNED] = s[OWNED] & !PARAMETRIC | handed_over & ALL_OWNED | lent_out;
                        }
                    }
                    if let Some(put) = self.put_in_by_methods(*t) {
                        let own = sources_of(1 << i);
                        let lends_owners = sig.services.iter().any(|s| self.lends_owners(*s));
                        for slot in OWNED..=DEEP {
                            let may_be_of_a_service = put[slot] & SERVICES != 0 || put[slot] & !ALLOC != 0 && (slot != OWNED || lends_owners);
                            let is_given = put[slot] & !(ALLOC | SERVICES) != 0;
                            let given = if is_given { s[slot] } else { s[slot] & put[slot] };
                            s[slot] = s[slot] & own | given & if may_be_of_a_service { !0 } else { !SERVICES };
                        }
                        closed |= (put == [0; 3]) as u32 * (1 << i);
                    }
                    s
                }
                _ if fn_types[i].is_none() && told.as_mut().unwrap_or(self.props).of(self.p, *t) & props::SHARED != 0 => {
                    let content = crate::shared::storable(self.p, told.as_mut().unwrap_or(self.props), *t);
                    let shape = self.shape(&cx, content);
                    let s = sink(&shape, Some(i), [0; 3], true);
                    let own = source(i, OWNED) | source(i, TOP) | source(i, DEEP) | source(i, PLACE);
                    let open = if shape.generics() == 0 { 0 } else { PARAMETRIC };
                    let views = (s[TOP] | s[DEEP]) & !PARAMETRIC | s[TOP] & s[DEEP] & open;
                    let mut kept = [s[OWNED] & (!PARAMETRIC | open), views, views];
                    if t.any(&mut |x| crate::shared::may_hold_channels(self.p, &generics.bounds, x)) {
                        kept[OWNED] |= handed_over & ALL_OWNED;
                    }
                    let by_type = bits(shape.owned).filter_map(|g| generic.get(g)).fold(0, |a, k| a | k[OWNED]);
                    kept[OWNED] &= !lent | by_type;
                    kept.map(|x| (x | own) & !SERVICES)
                }
                _ => [0; 3],
            });
        }
        if callbacks_given != 0 {
            for (i, (_, t)) in sig.params.iter().enumerate().filter(|(i, q)| q.0 == Mode::Mut && (*i >= 32 || closed >> i & 1 == 0)) {
                if holds_callback(self.p, *t, true) {
                    let from = callbacks_given & !(source(i, OWNED) | source(i, TOP) | source(i, DEEP)) | sig.ambient;
                    params[i] = [params[i][OWNED] | from & ALL_OWNED, params[i][TOP] | from, params[i][DEEP] | from];
                }
            }
        }
        for i in bits(refs as u64) {
            if params[i] == [0; 3] || closed >> i & 1 != 0 {
                continue;
            }
            for slot in [OWNED, DEEP] {
                params[i][slot] |= linked[slot];
            }
        }
        for i in bits(refs as u64).filter(|i| sig.ambient & ALLOC != 0 && sig.params[*i].0 != Mode::Mut) {
            let t = sig.params[i].1;
            if self.props.of(self.p, t) & props::SHARED == 0 {
                let put = self.put_in_cells(t);
                params[i] = [0, 1, 2].map(|slot| params[i][slot] | put[slot] & ALLOC);
            }
        }
        if let Some(kept) = sig.handler {
            let given = (1..n).filter(|i| sig.params[*i].0 == Mode::Move && self.props.of(self.p, sig.params[*i].1) & props::SLOTS != 0).fold(0, |a, i| a | source(i, OWNED) | source(i, TOP) | source(i, DEEP));
            let kept = kept | given | if given != 0 { sig.ambient & ALLOC } else { 0 };
            params[0] = [kept | source(0, OWNED), kept | source(0, TOP) | source(0, DEEP), kept | source(0, TOP) | source(0, DEEP)];
        }
        if sig.keeps && sig.params.first().is_some_and(|q| q.0 == Mode::Mut) {
            let given = all & !(OWNED..=PLACE).fold(0, |a, slot| a | source(0, slot));
            let shown = (1..n).filter(|i| fn_types[*i].is_some()).fold(0, |a, i| a | source(i, DEEP));
            params[0] = [given & REGIONS & !shown | source(0, OWNED), given | source(0, TOP), given | source(0, DEEP)];
        }
        let item_ty = match sig.ret.kind() {
            TyKind::Opaque(f, args) => sig.item.or_else(|| Some(dream_sema::resolve::normalize(self.p, self.p.opaque.get(&f)?.item.subst(args)))),
            _ => sig.item,
        };
        for o in sig.from.iter().filter(|o| (o.into as usize) < n) {
            let i = o.into as usize;
            let (content, is_slice) = match sig.params[i].1.kind() {
                TyKind::Slice(x) => (x, true),
                _ => (sig.params[i].1, false),
            };
            let s = self.shape(&cx, content);
            let unable = if s.generics() == 0 { self.unable(sig, generics, content, i as u32) } else { [0; 3] };
            let given = sources_of(o.from & !(1 << i)) & all | listed(o.from) & sig.ambient;
            let owned = sink(&s, None, unable, true)[OWNED] & given;
            let taken = |slot: usize| if s.generics() != 0 || s.explicit >> slot & 1 != 0 { given & !unable[slot] } else { 0 };
            let own = sources_of(1 << i);
            let kept = narrowed(params[i], o.from | 1 << i, sig.in_callback, grown);
            let views = if is_slice { [0, taken(TOP) | taken(DEEP)] } else { [taken(TOP), taken(DEEP)] };
            let views = views.map(|v| if v & grown & !own != 0 { v | ALLOC & sig.ambient } else { v });
            let its = if sig.params[i].0 == Mode::Move { own } else { 0 };
            let in_its_cells = if fn_types[i].is_some_and(|ft| ft.ret.has(flags::PARAM | flags::OPAQUE | flags::ASSOC) || self.props.of(self.p, ft.ret) & (props::REFS | props::SHARED) != 0) { given & ALLOC } else { 0 };
            params[i] = [kept[OWNED] | in_its_cells | owned & !own | its & ALL_OWNED, kept[TOP] | views[0] | its, kept[DEEP] | views[1] | its];
        }
        let mut result = sink(&ret, None, if ret.explicit & VIEWS != 0 { self.unable(sig, generics, sig.ret, Origin::RESULT) } else { [0; 3] }, result_shares);
        if sig.handler.is_some() && ret.generics() != 0 {
            let held = source(0, TOP) | source(0, DEEP);
            let owned = if sig.ambient & ALLOC == 0 { source(0, OWNED) | held } else { 0 };
            result = [result[OWNED] | owned, result[TOP] | held, result[DEEP] | held];
        }
        if sig.in_callback && ret.generics() != 0 {
            let shown = bits(sig.places as u64).fold(0, |a, i| a | source(i, PLACE)) & all;
            result = [result[OWNED], result[TOP] | shown, result[DEEP] | shown];
        }
        if sig.is_kept {
            let is_handed = |(i, s): &(usize, &Shape)| *i < MAX_PARAMS && (s.explicit & VIEWS != 0 || s.generics() != 0);
            let handed = |slot: usize| shapes.iter().enumerate().filter(is_handed).fold(0, |a, (i, _)| a | source(i, slot));
            let moved = (0..n.min(MAX_PARAMS)).filter(|i| sig.params[*i].0 == Mode::Move && shapes[*i].generics() != 0).fold(0, |a, i| a | source(i, OWNED));
            let views = handed(TOP) | handed(DEEP);
            for (sink, _) in [(&mut result, ret.generics()), (&mut error, failed.generics())].into_iter().filter(|x| x.1 != 0) {
                *sink = [sink[OWNED] | moved, sink[TOP] | views, sink[DEEP] | views];
            }
        }
        let mut item = [0; 3];
        if let Some(t) = item_ty {
            let each = self.shape(&cx, t);
            item = sink(&each, None, if each.explicit & VIEWS != 0 { self.unable(sig, generics, t, Origin::RESULT) } else { [0; 3] }, true);
            result = [all & REGIONS, all, item[0] | item[1] | item[2]];
        }
        let owners_of = |s: &Shape| bits(s.held).filter_map(|g| generic.get(g)).fold(0, |a, k| a | k[OWNED]);
        let owners = owners_of(&self.shape(&cx, item_ty.unwrap_or(sig.ret)));
        let into = if item_ty.is_some() { &mut item } else { &mut result };
        let held = owners & !into[DEEP];
        into[DEEP] |= held;
        if item_ty.is_some() {
            result[DEEP] |= held;
        }
        let widened = |s: Sink, of: &Shape, set: u32| {
            let given = (sources_of(set) & all | listed(set) & sig.ambient) & if sig.in_callback { !PLACES | bits(sig.places as u64).fold(0, |a, i| a | source(i, PLACE)) } else { !0 };
            let s = narrowed(s, set, sig.in_callback, grown);
            if of.generics() == 0 { s } else { [s[OWNED] | given & REGIONS, s[TOP] | given, s[DEEP] | given] }
        };
        if let Some(set) = Origin::of(&sig.from, Origin::ERROR) {
            error = widened(error, &failed, set);
        }
        if let Some(set) = Origin::of(&sig.from, Origin::RESULT) {
            if let Some(t) = item_ty {
                item = widened(item, &self.shape(&cx, t), set);
                result[DEEP] = item[0] | item[1] | item[2];
            } else {
                result = widened(result, &ret, set);
            }
        }
        let given = item_ty.unwrap_or(sig.ret);
        let held = held & if item_ty.is_some() { item[DEEP] } else { result[DEEP] };
        if !sig.in_callback && self.gives_only_places(&cx, given) {
            let filled = params.iter().zip(sig.params).filter(|(_, q)| q.0 == Mode::Mut).fold(0, |a, (s, _)| a | s[TOP] | s[DEEP]);
            let sink = if item_ty.is_some() { &mut item } else { &mut result };
            sink[DEEP] &= !PLACES | filled;
            if item_ty.is_some() {
                result[DEEP] = item[0] | item[1] | item[2];
            }
        }
        if self.calls_handlers(sig.ret, sig.services) {
            result = result.map(|s| s | SERVICES);
        }
        let mut gives_cells = |t: Ty| {
            let k = self.props.of(self.p, t);
            k & (props::SHARED | props::REFS) != 0 || holds_hidden(self.p, t) || k & props::GENERIC != 0 && self.put_in_by_bounds(t, generics) != Some([0; 3])
        };
        let filled = (0..n.min(MAX_PARAMS)).filter(|i| sig.params[*i].0 != Mode::Mut || fn_types[*i].is_some() || gives_cells(sig.params[*i].1)).fold(0, |a, i| a | 1u32 << i);
        let mut callbacks = Vec::with_capacity(n);
        let erases = sig.params.iter().any(|q| leads_to_one(self.p, q.1, &|t| t.as_adt().is_some_and(|(d, _)| self.p.defs[d].exclusive)));
        let kept_away = self.taken_by_who_gets_it(sig, generics, &fn_types);
        for (at, ft) in fn_types.iter().enumerate() {
            let taken = if sig.in_callback || at >= MAX_PARAMS || !ft.is_some_and(|ft| ft.kind == FnKind::Owned || is_given_away(&sig.params[at])) { 0 } else { kept_away };
            callbacks.push(ft.map(|ft| {
                let params = ft.params.iter().map(|q| (q.0, self.shape(&cx, q.1)));
                let params = params.map(|(mode, s)| {
                    let mut from = sink(&Shape { explicit: 0, ..s }, None, [0; 3], true);
                    if sig.handler.is_some() && s.generics() != 0 {
                        let held = source(0, TOP) | source(0, DEEP);
                        from = [from[OWNED] | held | source(0, OWNED), from[TOP] | held, from[DEEP] | held];
                    }
                    let unknown = mode == Mode::Read && erases && s.generics() != 0;
                    let held = owners_of(&s) & !from[DEEP];
                    from[DEEP] |= held;
                    let leaves = s.generics() & taken != 0;
                    Argument { explicit: s.explicit | (unknown as u8) << OWNED | if leaves { 0b111 } else { 0 }, from, held }
                }).collect();
                Callback { params, body: Box::new(self.of_callback(ft, generics)) }
            }));
        }
        let mut sealed = vec![];
        if !generics.params.is_empty() && !sig.in_callback && !sig.keeps && !sig.is_kept && sig.handler.is_none() && item_ty.is_none() {
            let held = [&result, &error].into_iter().chain(&params).flatten().fold(0, |a, s| a | s);
            sealed = self.sealed_into(sig.params, sig.services, generics, [sig.ret, Ty::error_set(sig.fails)], held);
        }
        let wraps = shapes.iter().enumerate().fold(0, |a, (i, s)| a | (s.wraps as u32) << i);
        let are_views = shapes.iter().enumerate().skip(sig.handler.is_some() as usize).fold(0, |a, (i, s)| a | ((s.explicit >> TOP & 1) as u32) << i);
        Flow { result, error, item, params, callbacks, wraps, are_views, fresh: made.fresh | inside.fresh, built: made.built | inside.built, shown: made.shown | inside.shown, hands_out: false, places_as_views: has_view(sig.ret) || item_ty.is_some_and(has_view), held, refs, reads, unnamed, from: sig.from.clone(), filled, sealed, tells: Tells::ALL }
    }
}

fn through_what_is_filled(mut sink: Sink, from: &[Origin], filled: u32) -> Sink {
    loop {
        let given = sink[OWNED] | sink[TOP] | sink[DEEP];
        let fills = |o: &&Origin| o.into < MAX_PARAMS as u32 && filled >> o.into & 1 != 0 && given & sources_of(1 << o.into) != 0;
        let more = from.iter().filter(fills).fold(0, |a, o| a | sources_of(o.from & !(1 << o.into)));
        if more & !(sink[TOP] & sink[DEEP]) == 0 {
            return sink;
        }
        sink = [sink[OWNED], sink[TOP] | more, sink[DEEP] | more];
    }
}
pub fn sources_of(params: u32) -> Sources {
    bits(params as u64).filter(|i| *i < MAX_PARAMS).fold(0, |a, i| a | source(i, OWNED) | source(i, TOP) | source(i, DEEP) | source(i, PLACE))
}
fn listed(set: u32) -> Sources {
    SERVICES | if set & Origin::ALLOC != 0 { ALLOC } else { 0 }
}
pub fn narrowed(sink: Sink, set: u32, in_callback: bool, grown: Sources) -> Sink {
    let views = |from: Sources| {
        let from = from & !sources_of(!set);
        if in_callback || set & Origin::ALLOC != 0 || from & grown != 0 { from } else { from & !ALLOC }
    };
    [sink[OWNED], views(sink[TOP]), views(sink[DEEP])]
}

pub fn places_shown(ft: &FnTy) -> u32 {
    let is_address = ft.kind == FnKind::Address;
    let is_filled = |into: u32| into >= Origin::ERROR || ft.params.get(into as usize).is_some_and(|q| q.0 == Mode::Mut);
    let named = ft.from.iter().filter(|o| is_filled(o.into)).fold(0, |a, o| a | o.from);
    let is_open = is_address && [Origin::RESULT, Origin::ERROR].iter().any(|into| Origin::of(ft.from, *into).is_none());
    let of = |i: usize| is_open || named >> i & 1 != 0;
    ft.params.iter().enumerate().take(MAX_PARAMS).filter(|(i, q)| (q.0 == Mode::Read || is_address && q.0 == Mode::Mut) && of(*i)).fold(0, |a, (i, _)| a | 1 << i)
}

pub fn callback_type(t: Ty, generics: &Generics) -> Option<&'static FnTy> {
    match t.kind() {
        TyKind::Fn(ft) => Some(ft),
        TyKind::View(x) => bound_callback(x.kind(), generics),
        k => bound_callback(k, generics),
    }
}
fn bound_callback(of: TyKind, generics: &Generics) -> Option<&'static FnTy> {
    let bound = match of {
        TyKind::Fn(ft) => return Some(ft),
        TyKind::Param(k, _) => generics.params.get(k as usize)?.kind,
        _ => return None,
    };
    match bound {
        GenericKind::Implicit(b) => if let TyKind::Fn(ft) = b.kind() { Some(ft) } else { None },
        _ => None,
    }
}

#[derive(Default)]
struct BesideRefs {
    views: Vec<Ty>,
    shows_cells: Vec<Ty>,
    cells: Vec<Ty>,
}

#[derive(Default)]
struct Made {
    fresh: u64,
    built: u64,
    shown: u64,
}

fn generic_sink(g: usize, cx: &Context, shapes: &[Shape], all: Sources, (silent, looked_through): (Sources, Sources), ambient: Sources, made: &mut Made) -> Sink {
    let everything = [all & REGIONS, all & !PLACES, all & !PLACES];
    if g >= 64 {
        return everything;
    }
    let mut need = Need { generics: 1 << g, ..Need::default() };
    loop {
        let before = (need.explicit, need.callbacks, need.generics, need.callee, need.ambient, need.shown, need.opened, need.asked);
        for pr in cx.producers.iter().filter(|pr| pr.makes & before.2 != 0) {
            need.explicit |= pr.from.explicit;
            need.shown |= pr.from.shown;
            need.opened |= pr.from.opened;
            need.asked |= pr.from.asked;
            need.callbacks |= pr.from.callbacks;
            need.generics |= pr.from.generics;
            need.callee |= pr.from.callee;
            need.ambient |= pr.from.ambient;
        }
        if before == (need.explicit, need.callbacks, need.generics, need.callee, need.ambient, need.shown, need.opened, need.asked) {
            break;
        }
    }
    if need.explicit || need.shown || need.opened || need.callee != 0 {
        made.fresh |= 1 << g;
    }
    if need.shown || need.opened {
        made.built |= 1 << g;
        made.shown |= (!need.explicit as u64) << g;
    }
    if need.explicit {
        made.built |= 1 << g;
        let through = if need.asked && !need.callbacks { all & looked_through } else { 0 };
        let everything = [everything[OWNED], everything[TOP] | through, everything[DEEP] | through];
        return if need.callbacks { everything } else { everything.map(|s| s & !silent) };
    }
    if need.opened {
        return if need.callbacks { [all & REGIONS, all, all] } else { [all & REGIONS, all, all].map(|s| s & !silent) };
    }
    let mut r = [need.callee & ALL_OWNED, need.callee & !ALL_OWNED, need.callee & !ALL_OWNED];
    for (i, s) in shapes.iter().enumerate() {
        if s.owned & need.generics != 0 {
            r[OWNED] |= source(i, OWNED);
        }
        if s.top & need.generics != 0 {
            if s.top & need.generics & !cx.whole != 0 {
                r[OWNED] |= source(i, DEEP);
            }
            r[TOP] |= source(i, TOP);
            r[DEEP] |= source(i, DEEP);
        }
        if s.top & s.deep & need.generics != 0 {
            r[DEEP] |= source(i, TOP);
        }
        if s.deep & need.generics != 0 {
            r[OWNED] |= source(i, DEEP);
            r[TOP] |= source(i, DEEP);
            r[DEEP] |= source(i, DEEP);
        }
    }
    if need.shown {
        let open = shapes.iter().enumerate().take(MAX_PARAMS).filter(|(_, s)| s.generics() & need.generics != 0).fold(0, |a, (i, _)| a | sources_of(1 << i));
        let open = open & all & !silent;
        r = [r[OWNED] | open & REGIONS, r[TOP] | open, r[DEEP] | open];
    }
    if need.generics != 1 << g {
        r[TOP] |= r[DEEP];
        r[DEEP] = r[TOP];
        r[OWNED] |= r[TOP];
    }
    if need.ambient { r.map(|s| s | ambient) } else { r }
}

pub fn holds_callback(p: &Program, t: Ty, open: bool) -> bool {
    leads_to_one(p, t, &|t| match t.kind() {
        TyKind::Fn(ft) => ft.kind == FnKind::Owned,
        TyKind::Any(_) => true,
        TyKind::Param(..) | TyKind::Assoc { .. } => open,
        _ => false,
    })
}
fn is_given_away((mode, t): &(Mode, Ty)) -> bool {
    *mode == Mode::Move && matches!(t.kind(), TyKind::Param(..))
}
pub fn holds_callable(p: &Program, g: &Generics, t: Ty) -> bool {
    leads_to_one(p, t, &|t| match t.kind() {
        TyKind::Param(i, _) => g.params.get(i as usize).is_none_or(|q| matches!(q.kind, GenericKind::Implicit(_))),
        TyKind::Fn(_) | TyKind::Any(_) | TyKind::Closure(..) | TyKind::Opaque(..) => true,
        _ => false,
    })
}
fn takes_callbacks(p: &Program, t: Ty, known: usize) -> bool {
    leads_to_one(p, t, &|t| match t.kind() {
        TyKind::Fn(ft) => ft.kind != FnKind::Address,
        TyKind::Param(i, _) => i as usize >= known,
        TyKind::Any(_) | TyKind::Closure(..) | TyKind::Opaque(..) => true,
        _ => false,
    })
}
pub fn lent_by(ft: &FnTy) -> u64 {
    ft.params.iter().enumerate().take(64).filter(|(_, q)| q.0 == Mode::Read).fold(0, |a, (j, _)| a | 1 << j)
}
fn types_of_callback(ft: &FnTy) -> impl Iterator<Item = Ty> {
    ft.params.iter().map(|q| q.1).chain([ft.ret]).chain(ft.fails.iter().copied())
}
fn add_parameter(next: &mut Vec<Ty>, t: Ty, generics: &Generics) {
    match callback_type(t, generics) {
        Some(ft) => next.extend(types_of_callback(ft).map(|t| with_callbacks_in_place(t, generics))),
        None => next.push(with_callbacks_in_place(t, generics)),
    }
}
fn given_out_by(t: Ty, generics: &Generics) -> Vec<Ty> {
    let mut all = vec![t];
    let mut seen = 0;
    while let Some(t) = all.get(seen).copied() {
        seen += 1;
        t.any(&mut |t| {
            let Some(ft) = callback_type(t, generics) else { return false };
            let filled = ft.params.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1);
            for t in filled.chain([ft.ret]).chain(ft.fails.iter().copied()) {
                if !all.contains(&t) {
                    all.push(t);
                }
            }
            false
        });
    }
    all
}
pub fn leads_to_callback(t: Ty, callback: Ty, generics: &Generics) -> bool {
    given_out_by(t, generics).into_iter().any(|t| t.any(&mut |t| t == callback))
}
pub fn with_callbacks_in_place(t: Ty, generics: &Generics) -> Ty {
    let is_callback = |q: &GenericParam| matches!(q.kind, GenericKind::Implicit(b) if matches!(b.kind(), TyKind::Fn(_)));
    if !t.has(flags::PARAM) || !generics.params.iter().any(is_callback) {
        return t;
    }
    let known: Vec<Ty> = generics.params.iter().enumerate().map(|(i, q)| match q.kind {
        GenericKind::Implicit(b) if is_callback(q) => b,
        _ => Ty::param(i as u32, q.name),
    }).collect();
    let mut t = t;
    for _ in 0..known.len() {
        let next = t.subst(&known);
        if next == t {
            break;
        }
        t = next;
    }
    t
}
fn add_methods(p: &Program, next: &mut Vec<Ty>, methods: &[(Symbol, DefId)], args: &[Ty]) {
    let args = [args, &[Ty::UNIT; 64]].concat();
    for s in methods.iter().filter_map(|(_, m)| p.fns.get(m)) {
        let first = next.len();
        s.params.iter().for_each(|q| add_parameter(next, q.ty, &s.generics));
        next.extend([s.ret].iter().chain(&s.fails));
        next[first..].iter_mut().for_each(|t| *t = t.subst(&args));
    }
}
fn add_trait(p: &Program, next: &mut Vec<Ty>, t: Ty, b: TraitRef) {
    for b in resolve::with_supers(p, t, b) {
        if let Some(tr) = p.traits.get(&b.def) {
            let args: Vec<Ty> = std::iter::once(t).chain(b.args.iter().copied()).collect();
            add_methods(p, next, &tr.methods, &args);
        }
    }
}
fn led_to_by(p: &Program, trait_: DefId, args: usize) -> (Vec<Ty>, bool) {
    let own: Vec<Ty> = (0..args).map(|i| Ty::param(i as u32, sym::SELF_TYPE)).collect();
    let mut next = vec![];
    add_trait(p, &mut next, own[0], TraitRef { def: trait_, args: intern_tys(&own[1..]) });
    let (found, seen, is_exact) = givers_behind(p, next);
    (found.into_iter().chain(own.into_iter().filter(|t| seen.contains(t))).collect(), is_exact)
}
fn givers_within(p: &Program, props: &mut Props, params: &[(Mode, Ty)], services: &[Ty], generics: &Generics) -> (Vec<Ty>, bool) {
    let mut next = vec![];
    params.iter().for_each(|q| add_parameter(&mut next, q.1, generics));
    next.extend_from_slice(services);
    let mut is_known = true;
    for b in &generics.bounds {
        let args: Vec<Ty> = std::iter::once(b.ty).chain(b.trait_.args.iter().copied()).collect();
        let (led_to, is_exact) = props.led_to.entry(b.trait_.def).or_insert_with(|| led_to_by(p, b.trait_.def, args.len()));
        is_known &= *is_exact;
        next.extend(led_to.iter().map(|t| t.subst(&args)));
    }
    let (found, _, is_exact) = givers_behind(p, next);
    (found, is_exact && is_known)
}
struct Behind<'a> {
    p: &'a Program,
    generics: &'a Generics,
    params: &'a [(Mode, Ty)],
    callbacks: &'a [Option<&'a FnTy>],
    known: Option<Vec<(Vec<Ty>, bool)>>,
}
fn held_in(behind: &mut Behind<'_>, held: Ty, is_exact: bool) -> Sources {
    let Behind { p, generics, params, callbacks, known } = behind;
    let of_each = known.get_or_insert_with(|| {
        let from = |i: usize| match callbacks[i] {
            Some(ft) => std::iter::once(ft.ret).chain(ft.fails.iter().copied()).map(|t| with_callbacks_in_place(t, generics)).collect(),
            None => vec![with_callbacks_in_place(params[i].1, generics)],
        };
        let callbacks_behind = |i: usize| {
            let (mut found, _, is_exact) = givers_behind(p, from(i));
            found.retain(|t| matches!(t.kind(), TyKind::Fn(_)));
            (found, is_exact)
        };
        (0..params.len()).map(callbacks_behind).collect()
    });
    let holds = |(found, is_known): &(Vec<Ty>, bool)| {
        if is_exact && *is_known { found.contains(&held) } else { found.iter().any(|t| may_be(*t, held) || may_be(held, *t)) }
    };
    let is_view_of_known_callbacks = |i: usize| matches!(params[i].1.kind(), TyKind::Slice(_) | TyKind::View(_)) && with_callbacks_in_place(params[i].1, generics) != params[i].1;
    let shown = |i: usize| source(i, OWNED) | source(i, DEEP) | if callbacks[i].is_some() || is_view_of_known_callbacks(i) { 0 } else { source(i, TOP) };
    of_each.iter().enumerate().filter(|x| holds(x.1)).fold(0, |a, (i, _)| a | shown(i))
}
fn givers_behind(p: &Program, mut next: Vec<Ty>) -> (Vec<Ty>, FxHashSet<Ty>, bool) {
    let mut seen: FxHashSet<Ty> = FxHashSet::default();
    let mut found: Vec<Ty> = vec![];
    let mut grown = Grown::new();
    let mut at = 0;
    while let Some(t) = next.get(at).copied() {
        at += 1;
        if !t.has(flags::PARAM | flags::OPAQUE | flags::ASSOC) {
            continue;
        }
        let t = if matches!(t.kind(), TyKind::Any(_) | TyKind::Service(..)) { grown.fit(t) } else { t };
        if !seen.insert(t) {
            continue;
        }
        match t.kind() {
            TyKind::Fn(ft) => {
                found.push(t);
                next.extend(types_of_callback(ft));
            }
            TyKind::Service(d, args) => {
                if let Some(s) = p.services.get(&d) {
                    add_methods(p, &mut next, &s.methods, args);
                }
            }
            TyKind::Any(ts) => {
                found.push(t);
                for (x, is) in dream_sema::any::meets(p, ts) {
                    next.extend(is.iter().map(|x| x.1));
                    add_trait(p, &mut next, t, x);
                }
            }
            TyKind::View(x) | TyKind::Slice(x) | TyKind::MutRef(x) => next.push(x),
            _ => parts(p, t, &mut |x| next.push(x)),
        }
    }
    (found, seen, grown.is_exact)
}
pub fn holds_a_callback(p: &Program, t: Ty) -> bool {
    leads_to_one(p, t, &|t| matches!(t.kind(), TyKind::Fn(_)))
}
pub fn holds_hidden(p: &Program, t: Ty) -> bool {
    leads_to_one(p, t, &|t| matches!(t.kind(), TyKind::Any(_)))
}
fn is_telling(p: &Program, t: Ty) -> bool {
    match t.kind() {
        TyKind::Adt(d, _) => p.defs[d].exclusive,
        TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::MutRef(_) | TyKind::Any(_) | TyKind::Param(..) | TyKind::Assoc { .. } => true,
        _ => false,
    }
}
pub fn leads_to_one(p: &Program, t: Ty, is_one: &dyn Fn(Ty) -> bool) -> bool {
    if !matches!(t.kind(), TyKind::Array(..) | TyKind::Tuple(_) | TyKind::ErrorSet(_) | TyKind::Slice(_) | TyKind::Ptr(_) | TyKind::Adt(..)) {
        return is_telling(p, t) && is_one(t);
    }
    let all = p.impl_cache.leads_to(t).unwrap_or_else(|| telling_types(p, t));
    all.iter().any(|t| is_one(*t))
}
fn telling_types(p: &Program, t: Ty) -> Tys {
    let root = t;
    let (mut all, mut seen, mut next) = (vec![t], FxHashSet::default(), 0);
    seen.insert(t);
    while let Some(t) = all.get(next).copied() {
        next += 1;
        let mut add = |x: Ty| {
            if seen.insert(x) {
                all.push(x);
            }
        };
        match t.kind() {
            TyKind::Slice(x) => add(x),
            _ => parts(p, t, &mut add),
        }
    }
    all.retain(|t| is_telling(p, *t));
    let all = intern_tys(&all);
    p.impl_cache.set_leads_to(root, all);
    all
}

pub fn shows_owned_any(p: &Program, shown: Vec<Ty>) -> Option<Ty> {
    let mut seen = shown;
    let mut next = 0;
    while let Some(t) = seen.get(next).copied() {
        next += 1;
        let mut add = |x: Ty| {
            if !seen.contains(&x) {
                seen.push(x);
            }
        };
        match t.kind() {
            TyKind::Any(_) if dream_sema::owned::is_owned_in(p, &[], t) => return Some(t),
            TyKind::Slice(x) => add(x),
            TyKind::Fn(f) => f.params.iter().map(|q| q.1).chain([f.ret]).chain(f.fails.iter().copied()).chain(f.needs.iter().copied()).for_each(add),
            TyKind::Opaque(f, args) => p.opaque.get(&f).map(|o| o.item.subst(args)).into_iter().chain(args.iter().copied().filter(|t| !matches!(t.kind(), TyKind::Service(..)))).for_each(add),
            TyKind::Service(d, args) => {
                let methods = p.services.get(&d).into_iter().flat_map(|s| &s.methods).filter_map(|m| p.fns.get(&m.1));
                methods.flat_map(|sig| sig.params.iter().map(|q| q.ty).chain([sig.ret]).chain(sig.fails.iter().copied())).for_each(|x| add(x.subst(args)));
            }
            _ => parts(p, t, &mut add),
        }
    }
    None
}

pub fn has_view(t: Ty) -> bool {
    t.any(&mut |x| matches!(x.kind(), TyKind::View(_)))
}

pub fn bits(mut m: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if m == 0 {
            return None;
        }
        let i = m.trailing_zeros() as usize;
        m &= m - 1;
        Some(i)
    })
}

pub struct Once<K, V>(Mutex<FxHashMap<K, (V, Arc<Reads>)>>);
impl<K, V> Default for Once<K, V> {
    fn default() -> Once<K, V> {
        Once(Mutex::default())
    }
}
impl<K: Copy + Eq + std::hash::Hash, V: Clone> Once<K, V> {
    pub fn ask(&self, key: K, find: impl FnOnce() -> V) -> V {
        let known = self.0.lock().unwrap().get(&key).cloned();
        if let Some((found, reads)) = known {
            replay(&reads);
            return found;
        }
        let (found, reads) = tracked(find);
        self.0.lock().unwrap().insert(key, (found.clone(), Arc::new(reads)));
        found
    }
}

pub struct Flows<'p> {
    pub bodies: &'p dyn Bodies,
    of_def: Slots<Box<(Flow, Option<Box<Flow>>)>>,
    generators: Slots<(Generator, Reads)>,
    skipped: Slots<(u64, Reads)>,
    pub(crate) shown: Slots<(Shown, Reads)>,
    by_each: [Slots<(Shown, Reads)>; QUESTIONS],
    pub(crate) given_out: Once<DefId, Sources>,
    pub(crate) that_hide: Once<DefId, Arc<[DefId]>>,
    pub(crate) written_through: Once<DefId, Arc<crate::through::Through>>,
    looks: Slots<Mutex<Option<(crate::Outcome, Reads)>>>,
    keeps_looks_at: BitSet,
    pub(crate) makers: Slots<Found<bool>>,
    pub(crate) fillers: Slots<Found<bool>>,
    hides: Slots<(Arc<crate::hides::Hides>, Reads)>,
    beside: Slots<(Option<Beside>, Reads)>,
    hands: Slots<(Arc<Hands>, Reads)>,
    steps: [Slots<(Arc<Steps>, Reads)>; 2],
    reached: [Slots<Found<Reach>>; 2],
    starters: [Slots<Found<bool>>; 2],
    functions_in: Mutex<FxHashMap<Ty, Found<Tys>>>,
    pub(crate) later: Once<(Runs, u32), Later>,
    pub(crate) ends_in_a_place: Once<(Runs, u32), bool>,
    handlers: OnceLock<Handlers>,
    losses: Mutex<FxHashMap<crate::linear::Given, Found<bool>>>,
    loses: Mutex<FxHashMap<(DefId, u32), (Option<crate::linear::Lost>, Arc<Reads>)>>,
    instances: Mutex<FxHashMap<crate::starts::Key, (crate::starts::Found, Arc<Reads>)>>,
    spare: Mutex<Vec<Props>>,
    changes: Slots<(Vec<crate::calm::Changes>, Reads)>,
    telling: Slots<(bool, Reads)>,
}
impl<'p> Flows<'p> {
    pub fn new(p: &Program, bodies: &'p dyn Bodies) -> Flows<'p> {
        let n = p.defs.len();
        Flows { telling: Slots::new(n), bodies, of_def: Slots::new(n), generators: Slots::new(n), skipped: Slots::new(n), shown: Slots::new(n), by_each: std::array::from_fn(|_| Slots::new(n)), given_out: Once::default(), that_hide: Once::default(), written_through: Once::default(), looks: Slots::new(n), keeps_looks_at: BitSet::default(), makers: Slots::new(n), fillers: Slots::new(n), hides: Slots::new(n), beside: Slots::new(n), hands: Slots::new(n), steps: [Slots::new(n), Slots::new(n)], reached: [Slots::new(n), Slots::new(n)], starters: [Slots::new(n), Slots::new(n)], functions_in: Mutex::default(), later: Once::default(), ends_in_a_place: Once::default(), handlers: OnceLock::new(), losses: Mutex::default(), loses: Mutex::default(), instances: Mutex::default(), changes: Slots::new(n), spare: Mutex::default() }
    }
    pub(crate) fn keep_looks_at(&mut self, defs: &[DefId]) {
        self.keeps_looks_at = BitSet::new(self.shown.len());
        defs.iter().for_each(|d| _ = self.keeps_looks_at.insert(d.0 as usize));
    }
    pub(crate) fn keep_look(&self, d: DefId, look: crate::Outcome, reads: Reads) {
        if self.keeps_looks_at.contains(d.0 as usize) {
            self.looks.set(d.0 as usize, Mutex::new(Some((look, reads))));
        }
    }
    pub(crate) fn kept_look(&self, d: DefId) -> Option<crate::Outcome> {
        let (look, reads) = self.looks.get(d.0 as usize)?.lock().unwrap().take()?;
        replay(&reads);
        Some(look)
    }
    pub fn tell_more(&self, p: &Program, bounds: &[Bound]) -> bool {
        let tells = |t: DefId| dream_sema::owned::asks(p, t) || props::fills_what_it_is_lent(p, t) || crate::shared::may_reach_channels(p, t) || Props::for_a_few().of_traits(p, vec![t]) != 0;
        let is_telling = |t: DefId| {
            let (found, reads) = self.telling.get(t.0 as usize).cloned().unwrap_or_else(|| {
                self.telling.set(t.0 as usize, tracked(|| tells(t)));
                self.telling.get(t.0 as usize).cloned().unwrap_or_default()
            });
            replay(&reads);
            found
        };
        bounds.iter().any(|b| p.traits.contains_key(&b.trait_.def) && is_telling(b.trait_.def))
    }
    pub fn handlers(&self, p: &Program) -> &Handlers {
        self.handlers.get_or_init(|| Handlers::new(p))
    }
    pub fn generator(&self, d: DefId) -> Option<Generator> {
        self.generators.get(d.0 as usize).map(|(found, reads)| {
            replay(reads);
            *found
        })
    }
    pub fn set_generator(&self, d: DefId, found: Generator, reads: Reads) {
        self.generators.set(d.0 as usize, (found, reads));
    }
    pub fn changes(&self, d: DefId) -> Option<&[crate::calm::Changes]> {
        self.changes.get(d.0 as usize).map(|(found, reads)| {
            replay(reads);
            &found[..]
        })
    }
    pub fn set_changes(&self, d: DefId, found: Vec<crate::calm::Changes>, reads: Reads) {
        self.changes.set(d.0 as usize, (found, reads));
    }
    pub fn skipped(&self, d: DefId) -> Option<u64> {
        self.skipped.get(d.0 as usize).map(|(skipped, reads)| {
            replay(reads);
            *skipped
        })
    }
    pub fn apart<R>(&self, f: impl FnOnce(&mut Shared) -> R) -> R {
        let props = self.spare.lock().unwrap().pop().unwrap_or_default();
        let mut shared = Shared { props, ..Shared::default() };
        let found = f(&mut shared);
        self.spare.lock().unwrap().push(shared.props);
        found
    }
    pub fn shown(&self, d: DefId) -> Option<Shown> {
        self.shown.get(d.0 as usize).map(|(shown, reads)| {
            replay(reads);
            *shown
        })
    }
    pub fn set_shown(&self, d: DefId, shown: Shown, reads: Reads) {
        self.shown.set(d.0 as usize, (shown, reads));
    }
    pub fn known_by_each(&self, method: DefId, asked: Question) -> Option<Shown> {
        self.by_each[asked as usize].get(method.0 as usize).map(|(shown, reads)| {
            replay(reads);
            *shown
        })
    }
    pub fn set_shown_by_each(&self, method: DefId, asked: Question, shown: Shown, reads: Reads) {
        self.by_each[asked as usize].set(method.0 as usize, (shown, reads));
    }
    pub fn has_body(&self, d: DefId) -> bool {
        self.bodies.body(d).is_some()
    }
    pub fn known_to_hide(&self, d: DefId) -> Option<Arc<crate::hides::Hides>> {
        self.hides.get(d.0 as usize).map(|(found, reads)| {
            replay(reads);
            found.clone()
        })
    }
    pub fn set_hides(&self, d: DefId, found: Arc<crate::hides::Hides>, reads: Reads) {
        self.hides.set(d.0 as usize, (found, reads));
    }
    pub fn known_beside(&self, d: DefId) -> Option<Option<Beside>> {
        self.beside.get(d.0 as usize).map(|(found, reads)| {
            replay(reads);
            found.clone()
        })
    }
    pub fn set_beside(&self, d: DefId, found: Option<Beside>, reads: Reads) {
        self.beside.set(d.0 as usize, (found, reads));
    }
    pub fn known_hands(&self, d: DefId) -> Option<Arc<Hands>> {
        self.hands.get(d.0 as usize).map(|(found, reads)| {
            replay(reads);
            found.clone()
        })
    }
    pub fn set_hands(&self, d: DefId, found: Arc<Hands>, reads: Reads) {
        self.hands.set(d.0 as usize, (found, reads));
    }
    pub fn known_steps(&self, of: Runs) -> Option<Arc<Steps>> {
        let (which, d) = of.place();
        self.steps[which].get(d).map(|(found, reads)| {
            replay(reads);
            found.clone()
        })
    }
    pub fn set_steps(&self, of: Runs, found: Arc<Steps>, reads: Reads) {
        let (which, d) = of.place();
        self.steps[which].set(d, (found, reads));
    }
    pub fn known_reach(&self, of: Runs) -> Option<Found<Reach>> {
        let (which, d) = of.place();
        self.reached[which].get(d).cloned()
    }
    pub fn set_reach(&self, of: Runs, found: Found<Reach>) {
        let (which, d) = of.place();
        self.reached[which].set(d, found);
    }
    pub fn known_to_start(&self, of: Runs) -> Option<Found<bool>> {
        let (which, d) = of.place();
        self.starters[which].get(d).cloned()
    }
    pub fn set_to_start(&self, of: Runs, found: Found<bool>) {
        let (which, d) = of.place();
        self.starters[which].set(d, found);
    }
    pub fn known_functions_in(&self, t: Ty) -> Option<Found<Tys>> {
        self.functions_in.lock().unwrap().get(&t).cloned()
    }
    pub fn set_functions_in(&self, t: Ty, found: Found<Tys>) {
        self.functions_in.lock().unwrap().insert(t, found);
    }
    pub fn set_skipped(&self, d: DefId, skipped: u64, reads: Reads) {
        self.skipped.set(d.0 as usize, (skipped, reads));
    }
    pub fn instance(&self, key: &crate::starts::Key) -> Option<crate::starts::Found> {
        let (found, reads) = self.instances.lock().unwrap().get(key).cloned()?;
        replay(&reads);
        Some(found)
    }
    pub fn set_instance(&self, key: crate::starts::Key, found: crate::starts::Found, reads: Reads) {
        self.instances.lock().unwrap().insert(key, (found, Arc::new(reads)));
    }
    pub fn known_loss(&self, of: crate::linear::Given) -> Option<Found<bool>> {
        self.losses.lock().unwrap().get(&of).cloned()
    }
    pub fn keep_loss(&self, of: crate::linear::Given, found: Found<bool>) {
        self.losses.lock().unwrap().insert(of, found);
    }
    pub fn loses(&self, key: (DefId, u32)) -> Option<Option<crate::linear::Lost>> {
        let (loses, reads) = self.loses.lock().unwrap().get(&key).cloned()?;
        replay(&reads);
        Some(loses)
    }
    pub fn set_loses(&self, key: (DefId, u32), loses: Option<crate::linear::Lost>, reads: Reads) {
        self.loses.lock().unwrap().insert(key, (loses, Arc::new(reads)));
    }
    pub fn contract(p: &Program, d: DefId) -> (DefId, bool) {
        let Some(i) = p.impls.get(&p.defs[d].parent) else { return (d, false) };
        if dream_sema::resolve::asks_more(p, p.defs[d].parent).is_some() {
            return (d, false);
        }
        let find = |methods: &[(Symbol, DefId)]| methods.iter().find(|m| m.0 == p.defs[d].name).map(|m| m.1);
        let declared = match i.of {
            ImplOf::Trait(t) => p.traits.get(&t.def).and_then(|t| find(&t.methods)),
            ImplOf::Service(s, _) => p.services.get(&s).and_then(|s| find(&s.methods)),
            ImplOf::Inherent => None,
        };
        (declared.unwrap_or(d), declared.is_some() && matches!(i.of, ImplOf::Service(..)))
    }
    pub fn of(&self, p: &Program, props: &mut Props, d: DefId) -> &Flow {
        &self.own_and_told(p, props, d).0
    }
    pub fn told_to_callers(&self, p: &Program, props: &mut Props, d: DefId) -> &Flow {
        let (own, told) = self.own_and_told(p, props, d);
        told.as_deref().unwrap_or(own)
    }
    fn own_and_told(&self, p: &Program, props: &mut Props, d: DefId) -> &(Flow, Option<Box<Flow>>) {
        self.of_def.get_or_init(d.0 as usize, || {
            let (contract, is_handler) = Flows::contract(p, d);
            let handler = is_handler.then(|| p.sig(d));
            let allocates = p.lang.items.get(&sym::ALLOC) == Some(&p.defs[contract].parent);
            let mut builder = Builder { p, props };
            let tells = builder.tells(contract);
            let mut flow = builder.of_fn(p.sig(contract), &p.sig(d).from, handler, (p.services.contains_key(&p.defs[contract].parent), allocates), tells);
            if contract != d {
                let own = builder.of_fn(p.sig(d), &p.sig(d).from, None, (false, false), tells);
                (flow.fresh, flow.built, flow.shown) = (own.fresh, own.built, own.shown);
                let given: Vec<(Mode, Ty)> = p.sig(d).params.iter().map(|q| (q.mode, q.ty)).collect();
                if handler.is_none()
                    && let Some(more) = builder.with_functions_inside(&flow, p.sig(contract), &given)
                {
                    flow = more;
                }
            }
            flow.tells = if is_handler { tells.of_handler() } else { tells };
            let told = if is_handler { flow.told_to_callers() } else { builder.told_to_callers(p.sig(contract), &flow) }.map(Box::new);
            Box::new((flow, told))
        })
    }
}

pub fn lives_in_the_iterator(p: &Program, generics: &Generics, mode: Mode, t: Ty) -> bool {
    mode == Mode::Read && dream_sema::resolve::is_copy_in(p, &generics.bounds, t)
}

fn is_open(t: Ty) -> bool {
    !t.is_address() && matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Fn(_) | TyKind::Any(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Service(..) | TyKind::Ptr(_) | TyKind::Error)
}
pub fn keeps_own_address(p: &Program, t: Ty) -> bool {
    let is_address = |t: Ty| matches!(t.kind(), TyKind::Ptr(_));
    let mut work = vec![t];
    let mut next = 0;
    while let Some(&t) = work.get(next) {
        let of_std = match t.kind() {
            TyKind::Adt(d, args) => p.is_std(d) && !args.iter().any(|a| is_address(*a)),
            _ => false,
        };
        let mut hidden = is_address(t) || work.len() > MOST_TYPES;
        parts(p, t, &mut |x| match x.kind() {
            TyKind::Ptr(behind) if of_std => _ = (!work.contains(&behind)).then(|| work.push(behind)),
            _ => hidden |= is_address(x),
        });
        parts(p, t, &mut |x| {
            if !is_address(x) && !work.contains(&x) {
                work.push(x);
            }
        });
        if hidden {
            return true;
        }
        next += 1;
    }
    false
}
fn leads_nowhere(p: &Program, t: Ty) -> bool {
    t.as_adt().is_some_and(|(d, _)| p.is_address_of_c(d)) || is_wordwise(p, t) && !keeps_an_address(p, t)
}
pub fn is_an_address(p: &Program, t: Ty) -> bool {
    match t.kind() {
        TyKind::Ptr(_) => true,
        TyKind::Adt(d, args) => p.lang.items.get(&sym::OPTION) == Some(&d) && is_an_address(p, args[0]),
        _ => false,
    }
}
pub fn may_know_a_place(p: &Program, t: Ty) -> bool {
    if props::is_of_c(p, t) {
        return true;
    }
    let Some((d, _)) = t.as_adt() else { return false };
    let Some(a) = p.adts.get(&d) else { return false };
    let is_an_owner = if a.linear { p.is_trusted(d) || p.is_std(d) } else { p.is_trusted(d) && (p.defs[d].sealed || p.own_clone.contains(&d)) };
    if !is_an_owner || p.is_address_of_c(d) || dream_sema::resolve::is_copy(p, t) {
        return false;
    }
    if a.linear && a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Int(_))) {
        return true;
    }
    let (mut work, mut next, mut knows_a_number) = (vec![t], 0, false);
    while let Some(&t) = work.get(next) {
        if work.len() > MOST_TYPES {
            return true;
        }
        knows_a_number |= matches!(t.kind(), TyKind::Int(_));
        if knows_a_number && a.linear {
            return true;
        }
        if !a.linear && matches!(t.kind(), TyKind::Str | TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_)) {
            return false;
        }
        if behind_address(p, t).is_none() {
            parts(p, t, &mut |x| if !work.contains(&x) {
                work.push(x);
            });
        }
        next += 1;
    }
    knows_a_number
}
pub fn keeps_a_linear_of_a_trusted_module(p: &Program, t: Ty) -> bool {
    let (mut work, mut next) = (vec![t], 0);
    while let Some(&t) = work.get(next) {
        let is_one = |d: DefId| p.adts.get(&d).is_none_or(|a| a.linear) && (p.is_trusted(d) || p.is_std(d));
        if work.len() > MOST_TYPES || t.as_adt().is_some_and(|(d, _)| is_one(d)) {
            return true;
        }
        parts(p, t, &mut |x| if !work.contains(&x) {
            work.push(x);
        });
        next += 1;
    }
    false
}
pub fn owns_an_open_type(p: &Program, t: Ty) -> bool {
    let (mut work, mut next) = (vec![t], 0);
    while let Some(&t) = work.get(next) {
        next += 1;
        match t.kind() {
            TyKind::Ptr(x) => work.push(x),
            TyKind::View(_) | TyKind::Slice(_) | TyKind::Str => {}
            TyKind::Array(..) | TyKind::Tuple(_) | TyKind::ErrorSet(_) | TyKind::Adt(..) => parts(p, t, &mut |x| if !work.contains(&x) {
                work.push(x);
            }),
            _ if is_scalar(t) => {}
            _ => return true,
        }
        if work.len() > MOST_TYPES {
            return true;
        }
    }
    false
}
pub fn known_places(p: &Program, t: Ty) -> Vec<usize> {
    let (mut work, mut next, mut found) = (vec![(t, PLACE)], 0, vec![]);
    while let Some(&(t, slot)) = work.get(next) {
        if work.len() > MOST_TYPES {
            return vec![PLACE, TOP, DEEP];
        }
        if may_know_a_place(p, t) && !found.contains(&slot) {
            found.push(slot);
        }
        let mut add = |x: Ty, slot: usize| {
            if !work.contains(&(x, slot)) {
                work.push((x, slot));
            }
        };
        match t.kind() {
            TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) => add(x, if slot == PLACE { TOP } else { DEEP }),
            _ if behind_address(p, t).is_none() => parts(p, t, &mut |x| add(x, slot)),
            _ => {}
        }
        next += 1;
    }
    found
}
fn keeps_an_address(p: &Program, t: Ty) -> bool {
    let mut keeps = behind_address(p, t).is_some();
    if !keeps {
        parts(p, t, &mut |x| keeps |= keeps_an_address(p, x));
    }
    keeps
}
fn behind_address(p: &Program, t: Ty) -> Option<Ty> {
    match t.kind() {
        TyKind::Ptr(x) => Some(x),
        TyKind::Adt(d, args) if p.lang.items.get(&sym::KEEPS_TYPE) == Some(&d) => Some(args[0]),
        _ => None,
    }
}
pub fn named_in(t: Ty) -> Option<u64> {
    let mut of = 0u64;
    let is_far = t.any(&mut |x| match x.kind() {
        TyKind::Param(i, _) if i < 64 => {
            of |= 1 << i;
            false
        }
        TyKind::Param(..) => true,
        _ => false,
    });
    (!is_far).then_some(of)
}
pub fn parts(p: &Program, t: Ty, f: &mut dyn FnMut(Ty)) {
    if let Some(x) = behind_address(p, t) {
        return f(x);
    }
    match t.kind() {
        TyKind::Array(x, _) => f(x),
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().for_each(|x| f(*x)),
        TyKind::Adt(d, _) if p.is_address_of_c(d) => {}
        TyKind::Adt(d, args) => p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).for_each(|q| f(q.held().subst(args))),
        _ => {}
    }
}
#[derive(Default)]
pub struct Viewed {
    pub top: Vec<Ty>,
    pub deep: Vec<Ty>,
    pub open: [Vec<Ty>; 2],
    seen: Vec<(Ty, bool)>,
    within_nothing: bool,
    ends_at_cells: bool,
}
impl Viewed {
    pub fn of(p: &Program, t: Ty) -> Viewed {
        let mut v = Viewed::default();
        v.walk(p, t, false, false);
        v
    }
    fn beside_cells(p: &Program, t: Ty) -> Viewed {
        let mut v = Viewed { ends_at_cells: true, ..Viewed::default() };
        v.walk(p, t, false, false);
        v
    }
    pub fn knows_no_callback(&self) -> bool {
        let is_known = |t: &Ty| !t.any(&mut |t| matches!(t.kind(), TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Any(_) | TyKind::Opaque(..) | TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Error));
        self.top.iter().chain(&self.deep).all(is_known) && self.open.iter().all(Vec::is_empty)
    }
    pub fn never_looks_into(&self, p: &Program, owner: Ty) -> bool {
        let mut wanted = self.top.iter().chain(&self.deep).peekable();
        wanted.peek().is_some() && !wanted.any(|w| contains(p, owner, *w, true))
    }
    pub fn may_look_at_the_place_of(&self, p: &Program, owner: Ty) -> bool {
        self.top.iter().chain(&self.deep).any(|w| *w != Ty::ERROR && holds_in_place(p, owner, *w))
    }
    pub fn may_look_beside_cells(&self, p: &Program, owner: Ty) -> bool {
        let mut wanted = self.top.iter().chain(&self.deep).peekable();
        wanted.peek().is_none() || wanted.any(|w| contains_beside_cells(p, owner, *w))
    }
    fn walk(&mut self, p: &Program, t: Ty, behind: bool, inside: bool) {
        if self.seen.contains(&(t, behind)) || leads_nowhere(p, t) || self.ends_at_cells && is_cell(p, t) {
            return;
        }
        self.seen.push((t, behind));
        if is_open(t) && !(inside && matches!(t.kind(), TyKind::Ptr(_))) {
            self.open[behind as usize].push(t);
        }
        if self.seen.len() > MOST_TYPES {
            self.open = [vec![Ty::ERROR], vec![Ty::ERROR]];
        }
        if inside && let Some(x) = behind_address(p, t) {
            return self.walk(p, x, true, true);
        }
        if matches!(t.kind(), TyKind::Any(_) | TyKind::Fn(_)) && !self.within_nothing && !self.deep.contains(&Ty::ERROR) {
            self.deep.push(Ty::ERROR);
        }
        let content = match t.kind() {
            TyKind::Str | TyKind::Slice(_) => t,
            TyKind::MutRef(x) if x == Ty::STR => t,
            TyKind::View(x) | TyKind::MutRef(x) => x,
            _ if is_open(t) || self.seen.len() > MOST_TYPES => Ty::ERROR,
            TyKind::Array(x, n) if n.as_const() == Some(0) => {
                let was = std::mem::replace(&mut self.within_nothing, true);
                self.walk(p, x, behind, true);
                self.within_nothing = was;
                return;
            }
            _ => return parts(p, t, &mut |x| self.walk(p, x, behind, true)),
        };
        let out = if behind { &mut self.deep } else { &mut self.top };
        let headed = if matches!(t.kind(), TyKind::View(_)) { sequence_of(p, content) } else { None };
        for memory in [content].into_iter().chain(headed) {
            if !out.contains(&memory) {
                out.push(memory);
            }
        }
        if content != Ty::ERROR {
            self.walk(p, element(content), true, true);
        }
    }
}
fn sequence_of(p: &Program, owner: Ty) -> Option<Ty> {
    let (d, args) = owner.as_adt()?;
    if p.lang.items.get(&sym::VEC) == Some(&d) {
        return Some(Ty::slice(args[0]));
    }
    (p.lang.items.get(&sym::STRING) == Some(&d)).then(|| Ty::slice(Ty::U8))
}
fn element(memory: Ty) -> Ty {
    match memory.kind() {
        TyKind::Slice(x) | TyKind::MutRef(x) => x,
        TyKind::Str => Ty::U8,
        _ => memory,
    }
}
pub fn contains(p: &Program, memory: Ty, wanted: Ty, recasts: bool) -> bool {
    contains_in(p, memory, wanted, recasts, &|_| false)
}
fn holds_in_place(p: &Program, owner: Ty, wanted: Ty) -> bool {
    let several = matches!(wanted.kind(), TyKind::Slice(_) | TyKind::Str);
    let item = element(wanted);
    let mut work = vec![owner];
    let mut next = 0;
    while let Some(t) = work.get(next).copied() {
        next += 1;
        if behind_address(p, t).is_some() {
            continue;
        }
        let found = if several { matches!(t.kind(), TyKind::Array(x, _) | TyKind::Simd(x, _) if x == item) } else { t == item };
        if found || is_open(item) || is_open(t) || work.len() > MOST_TYPES {
            return true;
        }
        parts(p, t, &mut |x| if !work.contains(&x) {
            work.push(x);
        });
    }
    false
}
fn is_cell(p: &Program, t: Ty) -> bool {
    t.as_adt().is_some_and(|(d, _)| p.lang.items.get(&sym::REF) == Some(&d))
}
fn copies_only_cells(p: &Program, t: Ty, seen: &mut Vec<Ty>) -> bool {
    if seen.contains(&t) {
        return true;
    }
    seen.push(t);
    match t.kind() {
        TyKind::View(x) | TyKind::Slice(x) | TyKind::Array(x, _) => copies_only_cells(p, x, seen),
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().all(|t| copies_only_cells(p, *t, seen)),
        TyKind::Adt(d, args) => {
            let is_whole = is_cell(p, t) || p.gives_back.contains_key(&d) || sequence_of(p, t).is_some();
            let mut all = args.iter().all(|t| matches!(t.kind(), TyKind::ConstInt(_)) || copies_only_cells(p, *t, seen));
            if !is_whole {
                parts(p, t, &mut |x| all = all && copies_only_cells(p, x, seen));
            }
            all
        }
        TyKind::Str | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::Never => true,
        _ => false,
    }
}
fn contains_beside_cells(p: &Program, memory: Ty, wanted: Ty) -> bool {
    contains_in(p, memory, wanted, true, &|t| is_cell(p, t))
}
fn contains_in(p: &Program, memory: Ty, wanted: Ty, recasts: bool, ends_at: &dyn Fn(Ty) -> bool) -> bool {
    let bytes = |t: Ty| if t == Ty::STR { Ty::slice(Ty::U8) } else { t };
    let (memory, wanted) = (bytes(memory), bytes(wanted));
    let several = matches!(wanted.kind(), TyKind::Slice(_));
    let (start, item) = (element(memory), element(wanted));
    if is_open(item) || several && memory == wanted {
        return true;
    }
    let of_numbers = is_wordwise(p, item);
    let any_plain = recasts && of_numbers;
    let mut work = vec![start];
    let mut next = 0;
    while next < work.len() {
        let t = work[next];
        let inner = matches!(t.kind(), TyKind::Ptr(_)) && next > 0;
        let found = if several { behind_address(p, t) == Some(item) || matches!(t.kind(), TyKind::Array(x, _) | TyKind::Simd(x, _) if x == item) } else { t == item };
        let recast = |x: Ty| any_plain && is_wordwise(p, x);
        let recast = match t.kind() {
            TyKind::Array(x, _) | TyKind::Ptr(x) | TyKind::Simd(x, _) => recast(x),
            _ => next == 0 && matches!(memory.kind(), TyKind::Slice(_)) && recast(t),
        };
        if found || recast || !inner && is_open(t) || may_know_a_place(p, t) || behind_address(p, t) == Some(Ty::UNIT) || work.len() > MOST_TYPES {
            return true;
        }
        let mut add = |x: Ty| {
            if !work.contains(&x) && (of_numbers || x == item || !leads_nowhere(p, x) || may_know_a_place(p, x)) {
                work.push(x);
            }
        };
        match t.kind() {
            TyKind::MutRef(x) | TyKind::Simd(x, _) => add(x),
            _ if ends_at(t) => {}
            _ => parts(p, t, &mut add),
        }
        next += 1;
    }
    false
}
