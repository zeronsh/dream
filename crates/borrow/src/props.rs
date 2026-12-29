use crate::folded::{Grown, may_be};
use dream_base::{FxHashMap, FxHashSet, sym};
use dream_thir::*;
use std::collections::VecDeque;

pub const O: u32 = 1;
pub const V0: u32 = 2;
pub const V1: u32 = 4;
pub const SLOTS: u32 = O | V0 | V1;
pub const LINEAR: u32 = 8;
pub const EXCLUSIVE: u32 = 16;
pub const ITERATOR: u32 = 32;
pub const LENDS: u32 = 64;
pub const STORES_LINEAR: u32 = 128;
pub const VIEWS_OWNED: u32 = 256;
pub const CONFINED: u32 = 512;
pub const GENERIC: u32 = 1024;
pub const GROWS: u32 = 2048;
pub const SHARED: u32 = 4096;
pub const RAW: u32 = 8192;
pub const CHANNELS: u32 = 1 << 14;
pub const REFS: u32 = 1 << 15;
pub const LINKS: u32 = 1 << 16;
pub const VIEWS_BEHIND: u32 = 1 << 17;
pub const PASSES: u32 = 1 << 18;
pub const GIVES_GROWN: u32 = 1 << 19;
pub const CHANGES_GROWN: u32 = 1 << 20;
pub const TASKS: u32 = 1 << 21;
pub const TASKS_BEHIND: u32 = 1 << 22;
pub const MAY_BE_TASKS: u32 = 1 << 23;
pub const PARTS: u32 = 1 << 24;
pub const FILLED_BY_RUNS: u32 = 1 << 25;
pub const HOLDS_RUNS: u32 = GIVES_GROWN | CHANGES_GROWN;
pub const MAY_HOLD_TASKS: u32 = TASKS | TASKS_BEHIND | MAY_BE_TASKS | GENERIC | CONFINED | SHARED | HOLDS_RUNS;
pub const MAY_HOLD_CELLS: u32 = REFS | CHANNELS | LINKS | GENERIC;
pub const COPIED_OWNERS: u32 = RAW | REFS | GENERIC;
pub const SHARED_OWNERS: u32 = RAW | REFS;
const KNOWN: u32 = 1 << 31;
const MOST_SIGNATURES: u32 = 64;
const MOST_STATED: usize = 4096;
const UNKNOWN_CONTENT: u32 = SLOTS | LENDS | VIEWS_OWNED | VIEWS_BEHIND | GROWS | RAW;

#[derive(Clone, Copy)]
struct Found {
    bits: u32,
    round: u32,
    trusted: bool,
}
#[derive(Default)]
pub struct PutIn {
    known: FxHashMap<DefId, [u128; 3]>,
    found: FxHashMap<DefId, [u128; 3]>,
    asked_by: FxHashMap<DefId, Vec<DefId>>,
    left: VecDeque<DefId>,
    now: Option<DefId>,
}
#[derive(Default)]
pub struct Props {
    few: Option<FxHashMap<Ty, u32>>,
    known: Vec<u32>,
    found: FxHashMap<Ty, Found>,
    round: u32,
    guessed: bool,
    signatures: u32,
    pub linear_param: Option<u32>,
    pub linear_runs_to_its_end: bool,
    pub put_in: PutIn,
    bounds: Vec<Bound>,
    is_hollow: bool,
    among: FxHashMap<Ty, Vec<(Box<[Bound]>, u32)>>,
    pub stored: FxHashMap<Ty, Ty>,
    pub led_to: FxHashMap<DefId, (Vec<Ty>, bool)>,
    pub gives_memory: FxHashMap<Ty, bool>,
    pub lends_owners: FxHashMap<Ty, bool>,
    pub hands_out: FxHashMap<Ty, bool>,
}

fn marks_a_run(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Array(x, n) if matches!((x.kind(), n.kind()), (TyKind::Fn(_), TyKind::ConstInt(0))))
}
fn marks_an_owner(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Array(x, n) if matches!(n.kind(), TyKind::ConstInt(0)) && match x.kind() {
        TyKind::Ptr(_) => true,
        TyKind::Tuple(ts) => ts.iter().all(|t| matches!(t.kind(), TyKind::Ptr(_))),
        _ => false,
    })
}
fn tasks_behind(content: u32) -> u32 {
    if content & (TASKS | TASKS_BEHIND) != 0 { TASKS | TASKS_BEHIND } else { 0 }
}
fn behind_view(content: u32) -> u32 {
    let kept = if content & SLOTS != 0 { V1 } else { 0 } | if content & (V0 | V1) != 0 { VIEWS_BEHIND } else { 0 };
    let owned = if content & O != 0 { VIEWS_OWNED } else { 0 };
    kept | owned | tasks_behind(content) | content & (EXCLUSIVE | STORES_LINEAR | VIEWS_OWNED | CONFINED | GENERIC | MAY_BE_TASKS | SHARED | CHANNELS | REFS | LINKS | FILLED_BY_RUNS | HOLDS_RUNS)
}
fn behind_ptr(content: u32) -> u32 {
    let views = if content & (V0 | V1) != 0 { V1 | VIEWS_BEHIND } else { 0 };
    let linear = if content & LINEAR != 0 { STORES_LINEAR } else { 0 };
    views | linear | tasks_behind(content) | content & (EXCLUSIVE | STORES_LINEAR | VIEWS_OWNED | CONFINED | GENERIC | MAY_BE_TASKS | SHARED | CHANNELS | REFS | LINKS | FILLED_BY_RUNS | HOLDS_RUNS)
}

impl PutIn {
    pub fn known(&mut self, of: DefId) -> Option<[u128; 3]> {
        if let Some(known) = self.known.get(&of) {
            return Some(*known);
        }
        let now = self.now?;
        let asked_by = self.asked_by.entry(of).or_default();
        if !asked_by.contains(&now) {
            asked_by.push(now);
        }
        Some(*self.found.entry(of).or_insert_with(|| {
            self.left.push_back(of);
            [0; 3]
        }))
    }
    pub fn start(&mut self, of: DefId) {
        self.found.insert(of, [0; 3]);
        self.left.push_back(of);
    }
    pub fn next(&mut self) -> Option<DefId> {
        self.now = self.left.pop_front();
        if self.now.is_none() {
            self.asked_by.clear();
            self.known.extend(self.found.drain());
        }
        self.now
    }
    pub fn learn(&mut self, of: DefId, more: [u128; 3]) {
        let known = self.found.get_mut(&of).unwrap();
        let all = [0, 1, 2].map(|k| known[k] | more[k]);
        if all == *known {
            return;
        }
        *known = all;
        for d in self.asked_by.get(&of).into_iter().flatten() {
            if !self.left.contains(d) {
                self.left.push_back(*d);
            }
        }
    }
}

impl Props {
    pub fn within(&self, bounds: Vec<Bound>) -> Props {
        Props { linear_param: self.linear_param, linear_runs_to_its_end: self.linear_runs_to_its_end, bounds, ..Props::for_a_few() }
    }
    pub fn hollow(bounds: Vec<Bound>) -> Props {
        Props { bounds, is_hollow: true, ..Props::for_a_few() }
    }
    pub fn for_a_few() -> Props {
        Props { few: Some(FxHashMap::default()), ..Props::default() }
    }
    pub fn of_among(&mut self, p: &Program, t: Ty, bounds: &[Bound]) -> u32 {
        if !t.has(flags::PARAM) || bounds.is_empty() && self.bounds.is_empty() {
            return self.of(p, t);
        }
        if let Some(known) = self.among.get(&t).and_then(|all| all.iter().find(|x| *x.0 == *bounds)) {
            return known.1;
        }
        let bits = self.within(bounds.to_vec()).of(p, t);
        self.among.entry(t).or_default().push((bounds.into(), bits));
        bits
    }
    #[inline]
    pub fn of(&mut self, p: &Program, t: Ty) -> u32 {
        match self.known.get(t.0 as usize) {
            Some(k) if k & KNOWN != 0 => k & !KNOWN,
            _ => self.compute(p, t),
        }
    }
    fn compute(&mut self, p: &Program, t: Ty) -> u32 {
        if let Some(bits) = self.few.as_ref().and_then(|few| few.get(&t)) {
            return *bits;
        }
        if !self.found.is_empty() {
            return self.visit(p, t);
        }
        loop {
            self.round += 1;
            self.guessed = false;
            let bits = self.visit(p, t);
            if self.guessed {
                continue;
            }
            if let Some(few) = &mut self.few {
                few.extend(self.found.drain().map(|(t, f)| (t, f.bits)));
                return bits;
            }
            for (t, f) in self.found.drain() {
                if self.known.len() <= t.0 as usize {
                    self.known.resize(t.0 as usize + 256, 0);
                }
                self.known[t.0 as usize] = f.bits | KNOWN;
            }
            return bits;
        }
    }
    fn visit(&mut self, p: &Program, t: Ty) -> u32 {
        let mut assumed = 0;
        if let Some(f) = self.found.get_mut(&t) {
            if f.round == self.round {
                f.trusted = true;
                return f.bits;
            }
            assumed = f.bits;
        }
        self.found.insert(t, Found { bits: assumed, round: self.round, trusted: false });
        let bits = self.shallow(p, t);
        self.guessed |= bits != assumed && self.found[&t].trusted;
        self.found.insert(t, Found { bits, round: self.round, trusted: false });
        bits
    }
    pub fn takes_over(&mut self, p: &Program, generator: DefId, args: Tys) -> u32 {
        let Some(sig) = p.fns.get(&generator) else {
            return 0;
        };
        sig.params.iter().filter(|q| q.mode == Mode::Move).fold(0, |all, q| all | self.of(p, dream_sema::resolve::normalize(p, q.ty.subst(args))))
    }
    fn shallow(&mut self, p: &Program, t: Ty) -> u32 {
        match t.kind() {
            TyKind::Str => V0,
            TyKind::View(x) if is_copied_with_its_cells(self, p, x) => self.of(p, x),
            TyKind::Slice(x) | TyKind::View(x) => {
                let content = self.of(p, x);
                V0 | behind_view(content) | if content & SHARED != 0 { content & GROWS } else { 0 }
            }
            TyKind::MutRef(x) => {
                let content = self.of(p, if let TyKind::Slice(item) = x.kind() { item } else { x });
                V0 | EXCLUSIVE | behind_view(content) | content & GROWS
            }
            TyKind::Ptr(x) if is_of_c(p, x) => LENDS,
            TyKind::Ptr(x) => O | V0 | RAW | behind_ptr(self.of(p, x)),
            TyKind::Array(x, _) => LENDS | self.of(p, x),
            TyKind::Adt(d, _) if p.is_address_of_c(d) => 0,
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().fold(0, |a, x| a | self.of(p, *x)),
            TyKind::Adt(d, args) => {
                let Some(a) = p.adts.get(&d) else { return UNKNOWN_CONTENT };
                let confined = [sym::CONFINED, sym::OF_TASKS].iter().any(|n| p.lang.items.get(n) == Some(&d));
                let handle = p.is_handle(d);
                let exclusive = p.defs[d].exclusive;
                let shared = p.defs[d].shared;
                let many = handle && !exclusive && says_many(p, a, t);
                let bound = if confined || handle && !shared { CONFINED } else { 0 };
                let mut r = if a.linear { LINEAR } else { 0 } | bound | if confined || handle && !exclusive { SHARED | CHANNELS } else { 0 };
                for f in a.variants.iter().flat_map(|v| &v.fields) {
                    r |= self.field(p, f.held(), args, handle) | if marks_a_run(f.ty) { TASKS } else { 0 };
                }
                if p.gives_back.contains_key(&d) && a.variants.iter().flat_map(|v| &v.fields).any(|f| marks_an_owner(f.ty)) {
                    r = r & !(LENDS | RAW) | GROWS | PARTS;
                }
                if r & STORES_LINEAR != 0 && self.returns_letters(p, d, a, args) {
                    r &= !STORES_LINEAR;
                }
                if r & STORES_LINEAR != 0 && !dream_sema::resolve::is_copy(p, t) {
                    r = r & !STORES_LINEAR | LINEAR;
                }
                if p.lang.items.get(&sym::REF) == Some(&d) {
                    let content = self.of(p, args[0]);
                    r = r & !(GROWS | CHANNELS) | REFS | FILLED_BY_RUNS | if content & CHANNELS != 0 { content & (GROWS | CHANNELS) } else { 0 };
                    r |= if content & (REFS | GENERIC) != 0 || content & CHANNELS != 0 && self.is_filled_through_many(p, args[0]) { LINKS } else { 0 };
                } else if handle && !exclusive && let Some(content) = self.keeps_only_cells(p, a, &[]) {
                    r = r & !(GROWS | CHANNELS) | REFS | FILLED_BY_RUNS | if many && content & O == 0 { 0 } else { LINKS };
                } else if many && self.keeps_only_cells(p, a, args).is_some_and(|c| c & O == 0) {
                    r = r & !(GROWS | CHANNELS) | REFS;
                } else if many && !shared && r & (O | GROWS | V0 | V1 | REFS | GENERIC) == O | GROWS {
                    r |= REFS | LINKS;
                }
                if r & LENDS == 0 && crate::flow::may_know_a_place(p, t) {
                    r |= LENDS;
                }
                if r & O != 0 && (many || dream_sema::resolve::is_copy(p, t)) {
                    r |= RAW;
                }
                r
            }
            TyKind::Fn(f) if f.kind == FnKind::Address => 0,
            TyKind::Fn(f) => UNKNOWN_CONTENT | CONFINED | self.of_runs(p, f),
            TyKind::Any(_) => {
                let hidden = if dream_sema::owned::is_owned_in(p, &self.bounds, t) { V0 | V1 | VIEWS_OWNED | VIEWS_BEHIND | RAW } else { 0 };
                let links = if hidden == 0 { REFS | LINKS | FILLED_BY_RUNS | MAY_BE_TASKS } else { 0 };
                let shared = if crate::shared::may_hold_channels(p, &self.bounds, t) { SHARED | CHANNELS } else { 0 };
                UNKNOWN_CONTENT & !hidden | links | shared | CONFINED | self.behind_bounds(p, t) | self.filled_by_bounds(p, t)
            }
            TyKind::Closure(..) => UNKNOWN_CONTENT | EXCLUSIVE | HOLDS_RUNS,
            TyKind::Opaque(f, args) => {
                let item = p.opaque.get(&f).map_or(UNKNOWN_CONTENT, |o| self.of(p, dream_sema::resolve::normalize(p, o.item.subst(args))));
                let unviewed = if item & (V0 | V1) == 0 { V1 } else { 0 } | if item & VIEWS_OWNED == 0 { VIEWS_OWNED } else { 0 };
                (UNKNOWN_CONTENT | EXCLUSIVE | ITERATOR | CONFINED) & !unviewed & !(!item & GROWS) | item & (LINEAR | HOLDS_RUNS | REFS | LINKS | FILLED_BY_RUNS | CHANNELS) | if item & (REFS | CHANNELS) != 0 { SHARED } else { 0 } | self.takes_over(p, f, args) & LINEAR
            }
            TyKind::Assoc { .. } if let known = dream_sema::resolve::normalize_in(p, &self.bounds, t) && known != t => self.of(p, known),
            TyKind::Param(..) | TyKind::Assoc { .. } if self.is_hollow => if t.has(flags::PARAM) { 0 } else { UNKNOWN_CONTENT | REFS | FILLED_BY_RUNS },
            TyKind::Param(..) | TyKind::Assoc { .. } => {
                let is_owned = dream_sema::owned::is_owned_in(p, &self.bounds, t);
                let memory = if is_owned && dream_sema::resolve::is_copy_in(p, &self.bounds, t) { O | GROWS } else { 0 };
                let views = if is_owned { V0 | V1 | VIEWS_OWNED | VIEWS_BEHIND | memory } else { 0 };
                let linear = self.linear_param.is_some_and(|i| t.any(&mut |x| matches!(x.kind(), TyKind::Param(j, _) if j == i)));
                let shared = if crate::shared::may_hold_channels(p, &self.bounds, t) { SHARED | CHANNELS } else { 0 };
                UNKNOWN_CONTENT & !views | GENERIC | if is_owned { 0 } else { MAY_BE_TASKS } | shared | self.behind_bounds(p, t) | self.filled_by_bounds(p, t) | if linear { LINEAR } else { 0 }
            }
            TyKind::Error | TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) | TyKind::Service(..) | TyKind::Infer(_) => 0,
        }
    }
    fn of_runs(&mut self, p: &Program, f: &FnTy) -> u32 {
        if f.needs.iter().any(|s| is_alloc(p, *s)) {
            return 0;
        }
        if self.signatures == MOST_SIGNATURES {
            return HOLDS_RUNS;
        }
        self.signatures += 1;
        let gives = std::iter::once(&f.ret).chain(f.fails).any(|t| self.of(p, *t) & GROWS != 0);
        let changes = f.params.iter().any(|(mode, t)| {
            let t = if let (Mode::Mut, TyKind::Slice(x)) = (mode, t.kind()) { x } else { *t };
            let k = self.of(p, t);
            k & HOLDS_RUNS != 0 || *mode != Mode::Read && k & GROWS != 0
        });
        self.signatures -= 1;
        let gives = if gives { GIVES_GROWN } else { 0 };
        gives | if changes { CHANGES_GROWN } else { 0 }
    }
    fn behind_bounds(&mut self, p: &Program, t: Ty) -> u32 {
        let traits = match t.kind() {
            TyKind::Any(any) => dream_sema::any::parts(any).map(|x| x.0).collect(),
            _ => self.bounds.iter().filter(|b| b.ty == t).map(|b| b.trait_.def).chain(dream_sema::resolve::promised(p, t).map(|b| b.def)).collect(),
        };
        self.of_traits(p, traits)
    }
    fn filled_by_bounds(&self, p: &Program, t: Ty) -> u32 {
        let own = match t.kind() {
            TyKind::Any(any) => dream_sema::any::parts(any).map(|(def, args)| Bound { ty: t, trait_: TraitRef { def, args } }).collect(),
            _ => vec![],
        };
        let mut all: Vec<Bound> = own;
        all.extend(self.bounds.iter().copied());
        let mut next = 0;
        let mut seen: FxHashSet<Bound> = all.iter().copied().collect();
        let near = Near::of(p, t, &all);
        let mut grown = Grown::new();
        while let Some(b) = all.get(next).copied() {
            next += 1;
            if near.is_stated && next > MOST_STATED {
                return REFS | LINKS | FILLED_BY_RUNS;
            }
            let Some(tr) = p.traits.get(&b.trait_.def) else { continue };
            let given: Vec<Ty> = std::iter::once(b.ty).chain(b.trait_.args.iter().copied()).collect();
            let known = |x: Ty| dream_sema::resolve::normalize_in(p, &self.bounds, x.subst(&given));
            if tr.methods.iter().filter_map(|m| p.fns.get(&m.1)).flat_map(lent_and_filled).any(|q| holds(known(q), &|x| near.may_be(x, t))) {
                return REFS | LINKS | FILLED_BY_RUNS;
            }
            let supers = tr.supers.iter().map(|s| Bound { ty: b.ty, trait_: TraitRef { def: s.def, args: subst_tys(s.args, &given) } });
            let promised = tr.promises.iter().map(|(name, s)| {
                let ty = known(Ty::new(TyKind::Assoc { of: Ty::param(0, sym::SELF_TYPE), trait_: b.trait_.def, args: intern_tys(&(1..given.len()).map(|i| Ty::param(i as u32, sym::SELF_TYPE)).collect::<Vec<_>>()), name: *name }));
                Bound { ty, trait_: TraitRef { def: s.def, args: subst_tys(s.args, &given) } }
            });
            let more: Vec<Bound> = supers.chain(promised).collect();
            for b in more {
                let fit = if near.is_stated { b } else { near.fit(b, &mut grown) };
                if seen.insert(fit) {
                    all.push(fit);
                }
                if fit != b && near.named.contains(&b.ty) {
                    all.extend(near.named_behind(p, &self.bounds, b).into_iter().filter(|b| seen.insert(*b)));
                }
            }
        }
        0
    }
    pub fn of_traits(&mut self, p: &Program, mut traits: Vec<DefId>) -> u32 {
        let (mut next, mut bits) = (0, 0);
        while let Some(d) = traits.get(next).copied() {
            next += 1;
            let Some(tr) = p.traits.get(&d) else { continue };
            for s in &tr.supers {
                if !traits.contains(&s.def) {
                    traits.push(s.def);
                }
            }
            for sig in tr.methods.iter().filter_map(|m| p.fns.get(&m.1)).filter(|s| s.has_self) {
                bits |= self.of_method(p, sig);
            }
        }
        bits
    }
    fn of_method(&mut self, p: &Program, sig: &FnSig) -> u32 {
        if sig.needs.iter().any(|s| is_alloc(p, *s)) {
            return 0;
        }
        let mut bits = if std::iter::once(&sig.ret).chain(&sig.fails).any(|t| self.surely_grows(p, *t)) { GIVES_GROWN } else { 0 };
        for q in sig.params.iter().skip(1) {
            if let Some(ft) = crate::flow::callback_type(q.ty, &sig.generics) {
                let handed = ft.params.iter().any(|q| q.0 != Mode::Read && self.surely_grows(p, q.1));
                bits |= if handed { GIVES_GROWN } else { 0 };
            }
        }
        bits
    }
    fn surely_grows(&mut self, p: &Program, t: Ty) -> bool {
        match t.kind() {
            TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::View(_) => false,
            TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::Array(x, _) => self.surely_grows(p, x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| self.surely_grows(p, *t)),
            TyKind::Opaque(f, _) => p.opaque.get(&f).is_none_or(|o| self.surely_grows(p, o.item)),
            TyKind::Adt(d, args) => self.of(p, Ty::adt(d, &vec![Ty::UNIT; args.len()])) & GROWS != 0 || args.iter().any(|t| self.surely_grows(p, *t)),
            _ => self.of(p, t) & GROWS != 0,
        }
    }
    fn field(&mut self, p: &Program, written: Ty, args: Tys, handle: bool) -> u32 {
        match written.kind() {
            TyKind::Ptr(x) if is_of_c(p, x) => LENDS,
            TyKind::Ptr(x) => O | LENDS | GROWS | behind_ptr(self.of(p, x.subst(args))),
            TyKind::Adt(d, own) if p.lang.items.get(&sym::KEEPS_TYPE) == Some(&d) => O | LENDS | GROWS | behind_ptr(self.of(p, own[0].subst(args))),
            TyKind::Adt(d, own) if handle && p.lang.items.get(&sym::OPTION) == Some(&d) => self.field(p, own[0], args, handle),
            TyKind::Adt(d, own) if p.lang.items.get(&sym::PASSES_TYPE) == Some(&d) => {
                let content = self.of(p, own[0].subst(args));
                if content & (SLOTS | CONFINED | GENERIC) == 0 { content } else { content | SHARED | CHANNELS | PASSES }
            }
            TyKind::Array(x, _) if handle => LENDS | self.field(p, x, args, handle),
            TyKind::Tuple(ts) if handle => ts.iter().fold(0, |r, x| r | self.field(p, *x, args, handle)),
            _ => self.of(p, written.subst(args)),
        }
    }
    fn returns_letters(&mut self, p: &Program, d: DefId, a: &Adt, args: Tys) -> bool {
        let Some(letter) = p.lang.items.get(&sym::LETTER).copied() else { return false };
        let is_letter = |i: usize| a.generics.bounds.iter().any(|b| b.trait_.def == letter && matches!(b.ty.kind(), TyKind::Param(j, _) if j as usize == i));
        p.defs[d].sealed && p.is_handle(d) && args.iter().enumerate().all(|(i, t)| {
            let k = self.of(p, *t);
            k & STORES_LINEAR == 0 && (k & LINEAR == 0 || is_letter(i))
        })
    }
    pub fn is_filled_through_many(&mut self, p: &Program, t: Ty) -> bool {
        put_into_one_of_many(p, t).into_iter().any(|x| self.of(p, x) & (O | V0 | V1 | GENERIC) != 0)
    }
    fn keeps_only_cells(&mut self, p: &Program, a: &Adt, args: Tys) -> Option<u32> {
        let content = a.variants.iter().flat_map(|v| &v.fields).fold(0, |all, f| all | self.behind(p, f.held().subst(args)));
        (content & (V0 | V1 | GROWS | LINEAR | STORES_LINEAR | GENERIC) == 0).then_some(content)
    }
    fn behind(&mut self, p: &Program, t: Ty) -> u32 {
        match t.kind() {
            TyKind::Ptr(x) => self.of(p, x),
            TyKind::Array(x, _) => self.behind(p, x),
            TyKind::Tuple(ts) => ts.iter().fold(0, |r, x| r | self.behind(p, *x)),
            TyKind::Adt(d, args) if p.lang.items.get(&sym::OPTION) == Some(&d) => self.behind(p, args[0]),
            TyKind::Adt(d, args) if p.lang.items.get(&sym::KEEPS_TYPE) == Some(&d) => self.of(p, args[0]),
            _ => self.of(p, t),
        }
    }
}

struct Near {
    named: FxHashSet<Ty>,
    asked_of: FxHashSet<Bound>,
    is_stated: bool,
}
impl Near {
    fn of(p: &Program, t: Ty, bounds: &[Bound]) -> Near {
        let mut named = FxHashSet::default();
        for x in bounds.iter().flat_map(|b| std::iter::once(b.ty).chain(b.trait_.args.iter().copied())).chain([t]) {
            x.any(&mut |x| {
                named.insert(x);
                false
            });
        }
        let mut traits: Vec<DefId> = bounds.iter().map(|b| b.trait_.def).collect();
        let mut seen: FxHashSet<DefId> = traits.iter().copied().collect();
        let mut is_stated = false;
        while let Some(tr) = traits.pop() {
            let Some(tr) = p.traits.get(&tr) else { continue };
            is_stated |= !tr.equal.is_empty();
            traits.extend(tr.supers.iter().map(|s| s.def).chain(tr.promises.iter().map(|x| x.1.def)).filter(|d| seen.insert(*d)));
        }
        let asked_of = named.iter().filter_map(|t| if let TyKind::Assoc { of, trait_, args, .. } = t.kind() { Some(Bound { ty: of, trait_: TraitRef { def: trait_, args } }) } else { None }).collect();
        Near { named, asked_of, is_stated }
    }
    fn named_behind(&self, p: &Program, bounds: &[Bound], b: Bound) -> Vec<Bound> {
        let mut all = vec![b.trait_];
        let mut next = 0;
        while let Some(t) = all.get(next).copied() {
            next += 1;
            let given: Vec<Ty> = std::iter::once(b.ty).chain(t.args.iter().copied()).collect();
            let supers = p.traits.get(&t.def).into_iter().flat_map(|x| &x.supers);
            for s in supers.map(|s| TraitRef { def: s.def, args: subst_tys(s.args, &given) }) {
                if !all.contains(&s) {
                    all.push(s);
                }
            }
        }
        let exact = |t: TraitRef| Bound { ty: b.ty, trait_: TraitRef { def: t.def, args: intern_tys(&t.args.iter().map(|x| dream_sema::resolve::normalize_in(p, bounds, *x)).collect::<Vec<_>>()) } };
        all.into_iter().map(exact).filter(|b| self.asked_of.contains(b)).collect()
    }
    fn may_be(&self, found: Ty, t: Ty) -> bool {
        if self.is_stated { found == t } else { may_be(found, t) }
    }
    fn fit(&self, b: Bound, grown: &mut Grown) -> Bound {
        let args: Vec<Ty> = b.trait_.args.iter().map(|x| self.without_far(*x)).collect();
        let whole = grown.fit(Ty::new(TyKind::Service(b.trait_.def, intern_tys(&args))));
        let args = if let TyKind::Service(_, args) = whole.kind() { args } else { b.trait_.args };
        Bound { ty: self.without_far(b.ty), trait_: TraitRef { def: b.trait_.def, args } }
    }
    fn without_far(&self, t: Ty) -> Ty {
        match t.kind() {
            TyKind::Assoc { .. } if !self.named.contains(&t) => Ty::param(u32::MAX, sym::SELF_TYPE),
            _ if !t.has(flags::ASSOC) => t,
            _ => t.map(&mut |x| self.without_far(x)),
        }
    }
}
pub fn lent_and_filled(sig: &FnSig) -> impl Iterator<Item = Ty> + '_ {
    let filled = |i: usize| sig.from.iter().any(|o| o.is_filled() && o.into as usize == i);
    sig.params.iter().enumerate().filter(move |(i, q)| q.mode != Mode::Mut && q.ty.has(flags::PARAM) && filled(*i)).map(|(_, q)| q.ty)
}
fn holds(t: Ty, is: &dyn Fn(Ty) -> bool) -> bool {
    is(t) || match t.kind() {
        TyKind::Param(..) | TyKind::Assoc { .. } => false,
        TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Ptr(x) | TyKind::Array(x, _) => holds(x, is),
        TyKind::Tuple(all) | TyKind::ErrorSet(all) | TyKind::Adt(_, all) => all.iter().any(|x| holds(*x, is)),
        _ => t.any(&mut |x| matches!(x.kind(), TyKind::Param(..) | TyKind::Assoc { .. }) && is(x)),
    }
}
pub fn fills_what_it_is_lent(p: &Program, trait_: DefId) -> bool {
    let (mut all, mut next) = (vec![trait_], 0);
    while let Some(t) = all.get(next).and_then(|d| p.traits.get(d)) {
        next += 1;
        if t.methods.iter().filter_map(|m| p.fns.get(&m.1)).any(|sig| lent_and_filled(sig).next().is_some()) {
            return true;
        }
        for d in t.supers.iter().map(|s| s.def).chain(t.promises.iter().map(|b| b.1.def)) {
            if !all.contains(&d) && p.traits.contains_key(&d) {
                all.push(d);
            }
        }
    }
    false
}

fn is_alloc(p: &Program, service: Ty) -> bool {
    matches!(service.kind(), TyKind::Service(d, _) if p.lang.items.get(&sym::ALLOC) == Some(&d))
}
fn says_many(p: &Program, a: &Adt, t: Ty) -> bool {
    a.lasts || dream_sema::resolve::is_copy(p, t)
}
fn handles_in(p: &Program, t: Ty, seen: &mut Vec<Ty>, see: &mut dyn FnMut(DefId, &Adt, Ty)) {
    if seen.contains(&t) {
        return;
    }
    seen.push(t);
    match t.kind() {
        TyKind::Adt(d, args) if let Some(a) = p.adts.get(&d) => {
            args.iter().for_each(|x| handles_in(p, *x, seen, see));
            if !p.is_handle(d) {
                a.variants.iter().flat_map(|v| &v.fields).for_each(|f| handles_in(p, f.held().subst(args), seen, see));
            } else if !p.defs[d].exclusive {
                see(d, a, t);
            }
        }
        TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::View(x) | TyKind::Array(x, _) => handles_in(p, x, seen, see),
        TyKind::Tuple(ts) => ts.iter().for_each(|x| handles_in(p, *x, seen, see)),
        _ => {}
    }
}
pub fn silent_handles(p: &Program, t: Ty) -> Vec<DefId> {
    let mut out = vec![];
    handles_in(p, t, &mut vec![], &mut |d, a, t| {
        if !p.is_std(d) && !a.owns && !says_many(p, a, t) {
            out.push(d);
        }
    });
    out
}
fn put_into_one_of_many(p: &Program, t: Ty) -> Vec<Ty> {
    let mut out = vec![];
    handles_in(p, t, &mut vec![], &mut |d, a, t| {
        if p.lang.items.get(&sym::REF) != Some(&d) && (!p.is_std(d) || dream_sema::resolve::is_copy(p, t)) {
            let args = t.as_adt().map_or(Tys::default(), |x| x.1);
            out.extend(a.variants.iter().flat_map(|v| &v.fields).filter(|f| p.holds_memory(f.ty)).map(|f| match f.held().subst(args).kind() {
                TyKind::Ptr(x) => x,
                _ => f.held().subst(args),
            }));
        }
    });
    out
}
pub fn holds_a_ref(p: &Program, t: Ty, seen: &mut Vec<Ty>) -> bool {
    if seen.contains(&t) {
        return false;
    }
    seen.push(t);
    match t.kind() {
        TyKind::Ptr(x) | TyKind::Array(x, _) => holds_a_ref(p, x, seen),
        TyKind::Tuple(ts) => ts.iter().any(|x| holds_a_ref(p, *x, seen)),
        TyKind::Adt(d, args) => {
            let is_shared = p.is_handle(d) && p.defs[d].shared || p.is_address_of_c(d);
            p.lang.items.get(&sym::REF) == Some(&d) || args.iter().any(|x| holds_a_ref(p, *x, seen)) || !is_shared && p.adts.get(&d).is_none_or(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| holds_a_ref(p, f.held().subst(args), seen)))
        }
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::Never => false,
        _ => true,
    }
}
pub fn of_one_thread(p: &Program, t: Ty, seen: &mut Vec<Ty>) -> Option<Ty> {
    if seen.contains(&t) {
        return None;
    }
    seen.push(t);
    match t.kind() {
        TyKind::Fn(f) if f.kind != FnKind::Address => Some(t),
        TyKind::Ptr(x) | TyKind::Array(x, _) => of_one_thread(p, x, seen),
        TyKind::Tuple(ts) => ts.iter().find_map(|x| of_one_thread(p, *x, seen)),
        TyKind::Adt(d, _) if p.is_address_of_c(d) => None,
        TyKind::Adt(d, args) if p.lang.items.get(&sym::REF) == Some(&d) => of_one_thread(p, args[0], seen),
        TyKind::Adt(d, args) => {
            let a = p.adts.get(&d)?;
            let is_mark = |t: Ty| t.as_adt().is_some_and(|(d, _)| [sym::CONFINED, sym::OF_TASKS].iter().any(|n| p.lang.items.get(n) == Some(&d)));
            let mut fields = a.variants.iter().flat_map(|v| &v.fields).map(|f| f.ty);
            if p.is_handle(d) && !p.defs[d].shared || fields.clone().any(is_mark) {
                return Some(t);
            }
            args.iter().find_map(|x| of_one_thread(p, *x, seen)).or_else(|| fields.find_map(|f| of_one_thread(p, f.subst(args), seen)))
        }
        _ => None,
    }
}
pub fn is_of_c(p: &Program, t: Ty) -> bool {
    t.as_adt().is_some_and(|(d, _)| p.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Opaque)))
}
pub fn is_copied_with_its_cells(props: &mut Props, p: &Program, t: Ty) -> bool {
    props.of(p, t) & REFS != 0 && dream_sema::resolve::is_copy(p, t)
}
pub fn is_scalar(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Ptr(_) | TyKind::Never | TyKind::Tuple(&[]) | TyKind::Simd(..))
}
