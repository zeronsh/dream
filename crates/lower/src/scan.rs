use crate::cx::LangIds;
use crate::fx::Provider;
use dream_base::{BitSet, Bits, FxHashMap, FxHashSet, Seldom};
use dream_borrow::{EndsWith, Noticed};
use dream_obj::Target;
pub use dream_thir::order::{children, stmt_children};
use dream_thir::reads::{Reads, of_others};
use dream_thir::*;
use std::cell::Cell;
use std::sync::Arc;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EnvSource {
    Local(Vec<(Ty, Ty)>),
    Need(u32),
    Lent,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GivenAlloc {
    pub from: EnvSource,
    pub io: Option<EnvSource>,
    pub across: Vec<ClosureId>,
    pub gets_memory: bool,
    pub may_change_io: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OuterAlloc {
    pub given: GivenAlloc,
    pub by: Provider,
    pub through: Option<ClosureId>,
    pub takes: Vec<LocalId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Until {
    After(ExprId),
    EndOf(LocalId),
    Used,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Held {
    pub value: ExprId,
    pub is_last: bool,
    pub changes: bool,
    pub is_an_asked_text: bool,
    pub is_an_asked_box: bool,
}

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Info {
    pub closure_env: Seldom<Vec<Vec<(Ty, EnvSource)>>>,
    pub closure_alloc: Seldom<Vec<Option<GivenAlloc>>>,
    pub provides_for: Seldom<Vec<Provider>>,
    pub outer_allocs: Seldom<Vec<Vec<OuterAlloc>>>,
    pub given_within: Seldom<Vec<u32>>,
    pub pinned: Seldom<BitSet>,
    pub kept: Bits,
    pub size: u32,
    pub yields: u32,
    pub calls: u32,
    pub loops: u32,
    pub returns: u32,
    pub jumps: u32,
    pub scratch: Seldom<BitSet>,
    pub replaced: Bits,
    pub released: Seldom<BitSet>,
    pub loose: Seldom<FxHashMap<ExprId, Until>>,
    pub loose_whole: Seldom<FxHashMap<ExprId, Until>>,
    pub loose_in_branches: Seldom<FxHashMap<ExprId, (Until, Vec<ExprId>)>>,
    pub held: Seldom<FxHashMap<ExprId, Vec<Held>>>,
    pub copied_for_closures: Seldom<FxHashMap<ExprId, Vec<(ExprId, LocalId)>>>,
    pub lent: Bits,
    pub viewing: Seldom<BitSet>,
    pub made_here: Seldom<BitSet>,
    pub fresh: Seldom<BitSet>,
    pub steady: Bits,
    pub thins: bool,
    pub gives_each: bool,
    pub machine: Option<dream_asm::Arch>,
    pub refilled: Seldom<BitSet>,
    pub emptied_closures: Seldom<BitSet>,
    pub turns: Bits,
    pub freed: Seldom<BitSet>,
    pub plain: bool,
    pub by_hand: bool,
    pub ends_by_hand: Seldom<Vec<Ty>>,
    pub names_iterators: bool,
    pub raw: Option<Box<crate::raw::Raw>>,
    pub lasting: Seldom<BitSet>,
    pub rests: Seldom<BitSet>,
    pub asked: Seldom<Vec<DefId>>,
    pub only_lent: Option<Box<BitSet>>,
    pub asks_for_the_target: bool,
    pub face: Face,
}

pub struct Scanned {
    info: Info,
    pub reads: Reads,
}
impl Scanned {
    pub fn of(d: DefId, scan: impl FnOnce() -> Info) -> Scanned {
        let (info, reads) = of_others(d, scan);
        Scanned { info, reads }
    }
}
impl std::ops::Deref for Scanned {
    type Target = Info;
    #[inline]
    fn deref(&self) -> &Info {
        &self.info
    }
}

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Face {
    pub params: Vec<ParamFace>,
    pub size: Size,
    pub jumps: bool,
    pub loops: bool,
    pub thins: bool,
    pub gives_each: bool,
    pub yields: u32,
    pub machine: Option<dream_asm::Arch>,
    pub passed_on: Option<Vec<DefId>>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ParamFace {
    pub pinned: bool,
    pub kept: bool,
    pub steady: bool,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Size {
    #[default]
    Tiny,
    ForcedFromMemory,
    NotWorthSharing,
    WorthPlacingInLoops,
    WithClosure,
    Forced,
    Large,
}

impl Size {
    const MOST: [(u32, Size); 6] = [(14, Size::Tiny), (30, Size::ForcedFromMemory), (40, Size::NotWorthSharing), (60, Size::WorthPlacingInLoops), (220, Size::WithClosure), (400, Size::Forced)];
    fn of(nodes: u32) -> Size {
        Size::MOST.iter().find(|m| nodes <= m.0).map_or(Size::Large, |m| m.1)
    }
}

impl Info {
    pub fn has_closures_like(&self, other: &Info) -> bool {
        self.closure_env == other.closure_env && self.closure_alloc == other.closure_alloc && self.given_within == other.given_within && self.provides_alike(other)
    }
    fn provides_alike(&self, other: &Info) -> bool {
        let (mut there, mut here) = (FxHashMap::default(), FxHashMap::default());
        let mut are_alike = |a: Provider, b: Provider| match (a, b) {
            (Provider::Handler(a), Provider::Handler(b)) => *there.entry(a).or_insert(b) == b && *here.entry(b).or_insert(a) == a,
            _ => a == b,
        };
        let outer = |x: &OuterAlloc, y: &OuterAlloc, are_alike: &mut dyn FnMut(Provider, Provider) -> bool| x.given == y.given && x.through == y.through && are_alike(x.by, y.by);
        self.provides_for.len() == other.provides_for.len()
            && self.provides_for.iter().zip(&other.provides_for).all(|(a, b)| are_alike(*a, *b))
            && self.outer_allocs.iter().zip(&other.outer_allocs).all(|(a, b)| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| outer(a, b, &mut are_alike)))
    }
    fn seen_from_outside(&self, b: &Body) -> Face {
        let param = |l: &LocalId| {
            let l = l.0 as usize;
            ParamFace { pinned: self.pinned.contains(l), kept: self.kept.contains(l), steady: self.steady.contains(l) }
        };
        Face { params: b.params.iter().map(param).collect(), size: Size::of(self.size), jumps: self.jumps > 0, loops: self.loops > 0, thins: self.thins, gives_each: self.gives_each, yields: self.yields, machine: self.machine, passed_on: None }
    }
}

pub fn asks_a_local(b: &Body, e: ExprId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Local(_));
    children(b, e, &mut |x| found = found || asks_a_local(b, x));
    found
}
pub fn leaves_with_value(b: &Body, e: ExprId) -> bool {
    let mut found = match b.exprs[e].kind {
        ExprKind::Return(value) | ExprKind::Break { value, .. } => value.is_some(),
        ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } => true,
        _ => false,
    };
    children(b, e, &mut |x| found = found || leaves_with_value(b, x));
    found
}

fn multiplies_without_end(def: DefId, b: &Body) -> bool {
    let again = b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Call { callee: Callee::Fn { def: d, .. }, .. } if d == def));
    again && b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Binary(BinOp::Mul, ..)))
}

pub fn runs(p: &Program, bodies: &dyn crate::Bodies, b: &Body, e: ExprId, called: &mut Vec<DefId>) -> bool {
    let mut all = match b.exprs[e].kind {
        ExprKind::Old(_) | ExprKind::Coerce(Coercion::ToGhost | Coercion::FromGhost, _) => false,
        ExprKind::Quant { lo, .. } => lo.is_some(),
        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost) => match bodies.contract(def).filter(|b| b.value.0.is_some()) {
            Some(_) if called.contains(&def) => true,
            Some(of) if multiplies_without_end(def, of) => false,
            Some(of) => {
                called.push(def);
                runs(p, bodies, of, of.value.0, called)
            }
            None => false,
        },
        _ => true,
    };
    children(b, e, &mut |x| all = all && runs(p, bodies, b, x, called));
    all
}

pub fn can_be_asked(p: &Program, bodies: &dyn crate::Bodies, b: &Body, e: ExprId, of: DefId) -> bool {
    runs(p, bodies, b, e, &mut vec![]) && !acts(b, e) && !leads_to(p, bodies, b, e, of)
}
fn acts(b: &Body, e: ExprId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Call { callee: Callee::Value(_) | Callee::Service { .. }, .. } | ExprKind::Return(_) | ExprKind::Propagate { .. } | ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } | ExprKind::Assign { .. } | ExprKind::AssignOp { .. });
    children(b, e, &mut |x| found = found || acts(b, x));
    found
}
fn leads_to(p: &Program, bodies: &dyn crate::Bodies, b: &Body, e: ExprId, of: DefId) -> bool {
    let (mut to, mut seen, mut next) = (vec![], FxHashSet::default(), 0);
    let mut add = |b: &Body, e: ExprId, to: &mut Vec<DefId>| calls_in(p, b, e, &mut |d| if seen.insert(d) { to.push(d) });
    add(b, e, &mut to);
    while let Some(d) = to.get(next).copied() {
        next += 1;
        if d == of {
            return true;
        }
        if let Some(b) = bodies.contract(d) {
            b.requires.iter().chain(&b.ensures).copied().chain(Some(b.value.0).filter(|v| v.is_some())).for_each(|e| add(b, e, &mut to));
        }
    }
    false
}
fn calls_in(p: &Program, b: &Body, e: ExprId, add: &mut dyn FnMut(DefId)) {
    match b.exprs[e].kind {
        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => add(def),
        ExprKind::Call { callee: Callee::Trait { method, .. }, .. } => {
            let name = p.defs[method].name;
            p.impls.values().filter(|i| matches!(i.of, ImplOf::Trait(t) if t.def == p.defs[method].parent)).filter_map(|i| i.methods.get(&name)).for_each(|d| add(*d));
        }
        _ => {}
    }
    children(b, e, &mut |x| calls_in(p, b, x, add));
}
pub fn mentions(b: &Body, e: ExprId, l: LocalId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Local(x) if x == l);
    children(b, e, &mut |x| found = found || mentions(b, x, l));
    found
}

pub fn reads_ghosts(b: &Body, e: ExprId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Coerce(Coercion::FromGhost, _));
    children(b, e, &mut |x| found = found || reads_ghosts(b, x));
    found
}

pub fn only_states(p: &Program, b: &Body, e: ExprId) -> bool {
    let mut found = match b.exprs[e].kind {
        ExprKind::Old(_) | ExprKind::Coerce(Coercion::ToGhost | Coercion::FromGhost, _) => true,
        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost),
        _ => false,
    };
    children(b, e, &mut |x| found = found || only_states(p, b, x));
    found
}

pub fn root_local(b: &Body, mut e: ExprId) -> Option<LocalId> {
    loop {
        match b.exprs[e].kind {
            ExprKind::Local(l) => return Some(l),
            ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) => e = x,
            ExprKind::Slice { base, .. } => e = base,
            _ => return None,
        }
    }
}

fn root_of_fields(b: &Body, mut e: ExprId) -> ExprId {
    while let ExprKind::Field(x, _) = b.exprs[e].kind {
        e = x;
    }
    e
}

pub fn may_be_nobodys(b: &Body, mut e: ExprId) -> bool {
    loop {
        match b.exprs[e].kind {
            ExprKind::Local(l) => return b.locals[l].kind == LocalKind::MutBorrow && b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Call { .. }) && matches!(x.ty.kind(), TyKind::MutRef(_))),
            ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) => e = x,
            ExprKind::Const(..) | ExprKind::Array(_) => return false,
            _ => return true,
        }
    }
}
pub fn never_calls(p: &Program, callee: Callee, i: usize) -> bool {
    let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return false };
    let sig = p.sig(def);
    let Some(TyKind::Param(k, _)) = sig.params.get(i).map(|q| q.ty.erase_views().kind()) else { return false };
    sig.generics.params.get(k as usize).is_some_and(|g| matches!(g.kind, GenericKind::Type))
}
pub fn may_change(b: &Body, e: ExprId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Call { .. } | ExprKind::Assign { .. } | ExprKind::AssignOp { .. } | ExprKind::Interp { .. });
    children(b, e, &mut |x| found = found || may_change(b, x));
    found
}

pub fn assigns_to(b: &Body, e: ExprId, l: LocalId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Assign { place, .. } if root_local(b, place) == Some(l));
    children(b, e, &mut |x| found = found || assigns_to(b, x, l));
    found
}

const MOST_NESTED: u32 = 3;
const MOST_SEEN: usize = 64;

struct Scan<'a> {
    b: &'a Body,
    facts: &'a [u8],
    needs: &'a [Ty],
    generics: Option<&'a Generics>,
    provides: Vec<(Ty, Ty)>,
    provided: Vec<(usize, LocalId)>,
    given: u32,
    program: &'a Program,
    lang: &'a LangIds,
    lent: BitSet,
    named: Vec<(LocalId, ClosureId)>,
    owned: Vec<LocalId>,
    looked: BitSet,
    read: BitSet,
    left: BitSet,
    handed: Vec<(LocalId, LocalId)>,
    viewed: Vec<(LocalId, LocalId)>,
    texts: Vec<(LocalId, ExprId)>,
    stays: BitSet,
    last: ExprId,
    target: Target,
    card: bool,
    unused: BitSet,
    root: ExprId,
    is_of_a_statement: bool,
    is_last: bool,
    held: Vec<(ExprId, Held)>,
    loose_texts: Vec<(ExprId, Held)>,
    become_strings: BitSet,
    within: Vec<(ClosureId, usize, EnvSource)>,
    noticed: &'a dyn Fn() -> Arc<Noticed>,
    asks_for_the_target: Cell<bool>,
    has_alloc: bool,
    info: Info,
}

pub fn asks_for_cores(p: &Program, b: &Body, e: ExprId) -> bool {
    match b.exprs[e].kind {
        ExprKind::Intrinsic { op: Intrinsic::OnCores | Intrinsic::ByCores, .. } => true,
        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => p.fns.get(&def).is_some_and(|s| matches!(s.intrinsic, Some(Intrinsic::OnCores | Intrinsic::ByCores))) || p.lang.get("moves") == Some(def),
        ExprKind::Logic(LogicOp::And, first, _) => asks_for_cores(p, b, first),
        _ => false,
    }
}

fn is_pointer(t: Ty) -> bool {
    t.has(flags::PTR) && matches!(t.kind(), TyKind::Ptr(_))
}
pub fn is_by_hand(b: &Body) -> bool {
    b.exprs.iter().any(|x| is_pointer(x.ty) || matches!(x.kind, ExprKind::Intrinsic { op: Intrinsic::Dispose, .. }))
}

#[derive(Default)]
struct Glance {
    has_pointers: bool,
    disposes: bool,
    names_iterators: bool,
    ends_by_hand: Vec<Ty>,
}
impl Glance {
    fn at(b: &Body) -> Glance {
        let mut all = Glance::default();
        for x in b.exprs.iter() {
            all.has_pointers |= is_pointer(x.ty);
            all.names_iterators |= x.ty.has(flags::OPAQUE | flags::ASSOC);
            if let ExprKind::Intrinsic { op: Intrinsic::Dispose, args, .. } = x.kind {
                all.disposes = true;
                all.ends_by_hand.extend(b.expr_lists[args].first().map(|a| b.exprs[*a].ty).filter(|t| t.has(flags::PARAM)));
            }
        }
        all
    }
}

fn of_closures<T: Clone + 'static>(b: &Body, first: T) -> Seldom<Vec<T>> {
    vec![first; b.closures.len()].into()
}

pub fn scan<'h>(p: &Program, bodies: &dyn Bodies, hands: &dyn Fn() -> &'h crate::hands::Hands, noticed: &dyn Fn() -> Arc<Noticed>, texts: &dyn Fn(&[(EndsWith, Vec<ExprId>)]) -> Vec<EndsWith>, lang: &LangIds, target: Target, card: bool, d: DefId) -> Info {
    let Some(b) = bodies.body(d) else { return Info::default() };
    let needs = p.fns.get(&d).map_or(&[][..], |s| &s.needs);
    let provides = if p.fns.contains_key(&d) { vec![] } else { while_compiling(p) };
    let facts = if b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. })) { bodies.facts(d) } else { &[] };
    let mut s = Scan { b, facts, needs, generics: p.fns.get(&d).map(|s| &s.generics), program: p, lang, provides, provided: vec![], lent: BitSet::default(), named: vec![], owned: vec![], looked: BitSet::default(), read: BitSet::default(), left: BitSet::default(), handed: vec![], viewed: vec![], texts: vec![], stays: BitSet::default(), last: if p.is_main(d) { b.value.0 } else { ExprId::NONE }, target, card, unused: BitSet::default(), root: ExprId::NONE, is_of_a_statement: false, is_last: false, held: vec![], loose_texts: vec![], become_strings: BitSet::default(), within: vec![], noticed, asks_for_the_target: Cell::new(false), has_alloc: false, info: Info { closure_env: of_closures(b, vec![]), closure_alloc: of_closures(b, None), given_within: of_closures(b, 0), provides_for: of_closures(b, Provider::Other), outer_allocs: of_closures(b, vec![]), ..Info::default() }, given: 0 };
    s.has_alloc = needs.iter().chain(b.closures.raw.iter().flat_map(|c| &c.needs)).any(|n| s.is_alloc(*n)) || b.stmts.raw.iter().any(|x| matches!(x.kind, StmtKind::Provide { .. })) || !s.provides.is_empty();
    s.settle(b);
    s.info.emptied_closures = crate::refill::emptied_closures(p, b).into();
    if b.value.0.is_some() {
        s.from_here(b.value.0, false);
    }
    s.pin_what_holds_pinned_parts();
    let glance = Glance::at(b);
    s.info.by_hand = glance.has_pointers || glance.disposes;
    s.info.ends_by_hand = glance.ends_by_hand.into();
    s.info.plain = !s.info.by_hand;
    let is_io = |x: Ty| matches!(x.kind(), TyKind::Service(d, _) if p.lang.items.get(&dream_base::Symbol::intern("Io")) == Some(&d));
    if s.info.closure_alloc.iter().any(Option::is_some) && b.stmts.raw.iter().any(|x| matches!(x.kind, StmtKind::Provide { service, .. } if is_io(service))) {
        s.info.closure_alloc.iter_mut().flatten().for_each(|g| g.may_change_io = true);
    }
    note_rests_of_lists(b, s.lang.vec, &mut s.info.rests);
    s.info.names_iterators = glance.names_iterators;
    let asks = crate::hands::is_ours(p, d) && !p.frees_by_hand(d) && !glance.disposes;
    if asks {
        s.info.asked = crate::hands::called(b).collect::<Vec<_>>().into();
        s.info.plain = s.info.plain && (s.info.asked.is_empty() || !hands().touch(b));
    }
    if asks && !s.info.plain {
        let raw = crate::raw::values_seen_by_pointers(hands(), b, s.generics, &|t| s.holds_no_view(t, &mut vec![]));
        s.info.plain = true;
        for (l, _) in b.locals.iter_enumerated().filter(|x| raw.has_local(x.0)) {
            s.info.released.remove(l.0 as usize);
            s.info.viewing.remove(l.0 as usize);
        }
        s.info.loose.retain(|e, _| !raw.has(*e));
        s.info.loose_whole.retain(|e, _| !raw.has(*e));
        s.info.loose_in_branches.values_mut().for_each(|x| x.1.retain(|e| !raw.has(*e)));
        s.info.steady = Bits::default();
        s.info.raw = Some(Box::new(raw));
    }
    if !s.info.plain {
        s.info.released = Seldom::default();
        s.info.loose.clear();
        s.info.loose_whole.clear();
        s.info.loose_in_branches.clear();
        s.info.viewing = Seldom::default();
        s.info.steady = Bits::default();
    }
    s.info.thins = s.info.yields == 1 && b.params.first().is_some_and(|l| b.locals[*l].kind == LocalKind::Param(Mode::Move) && takes_in_turn(b, *l));
    s.info.gives_each = s.info.thins && gives_one_a_turn(b);
    for (from, to) in std::mem::take(&mut s.handed).into_iter().rev() {
        if !s.info.steady.contains(to.0 as usize) || s.info.released.contains(to.0 as usize) && !s.info.lasting.contains(to.0 as usize) {
            s.info.steady.remove(from.0 as usize);
        }
    }
    for (from, to) in std::mem::take(&mut s.viewed).into_iter().rev() {
        if !s.info.viewing.contains(to.0 as usize) {
            s.info.viewing.remove(from.0 as usize);
            s.info.released.remove(from.0 as usize);
        }
    }
    s.info.asks_for_the_target = s.asks_for_the_target.get();
    s.ask_for_texts(texts);
    let viewing = &s.info.viewing;
    for loose in [&mut s.info.loose, &mut s.info.loose_whole] {
        loose.retain(|_, until| !matches!(until, Until::EndOf(l) if !viewing.contains(l.0 as usize)));
    }
    s.info.loose_in_branches.retain(|_, (until, _)| !matches!(until, Until::EndOf(l) if !viewing.contains(l.0 as usize)));
    s.hold_until_the_end();
    s.ask_for_boxes(texts);
    s.info.refilled = crate::refill::refilled(p, b).into();
    s.info.face = Face { passed_on: crate::parts::passed_on(p, b, d), ..s.info.seen_from_outside(b) };
    s.info
}

fn note_rests_of_lists(b: &Body, vec: DefId, rests: &mut Seldom<BitSet>) {
    let is_list = |p: PatId| matches!(b.pats[p].ty.erase_views().kind(), TyKind::Adt(d, _) if d == vec);
    let rest_of = |p: PatId| match b.pats[p].kind {
        PatKind::Seq { rest, .. } if rest.is_some() && is_list(p) => match b.pats[rest].kind {
            PatKind::Bind { local, sub: PatId::NONE } => Some(local),
            _ => None,
        },
        _ => None,
    };
    if !b.pats.iter_enumerated().any(|(p, _)| rest_of(p).is_some()) {
        return;
    }
    let mut note = |x: ExprId, mode: Mode, pat: PatId| {
        if x.is_some() && mode != Mode::Mut && (mode == Mode::Move || root_local(b, x).is_none()) {
            pat_nodes(b, pat, &mut |p| rest_of(p).into_iter().for_each(|l| _ = rests.insert(l.0 as usize)));
        }
    };
    for x in &b.exprs.raw {
        match x.kind {
            ExprKind::Is(x, mode, pat) => note(x, mode, pat),
            ExprKind::Match { scrut, mode, arms } => b.arms[arms].iter().for_each(|a| note(scrut, mode, a.pat)),
            _ => {}
        }
    }
    for s in &b.stmts.raw {
        if let StmtKind::Let { pat, init, mode, .. } = s.kind {
            note(init, mode, pat);
        }
    }
}

fn while_compiling(p: &Program) -> Vec<(Ty, Ty)> {
    let alloc = p.lang.get("Alloc").unwrap_or(DefId::NONE);
    let handler = p.services.get(&alloc).and_then(|s| s.root_handler);
    handler.map(|h| (Ty::new(TyKind::Service(alloc, &[])), p.impls[&h].ty)).into_iter().collect()
}

fn never_ends(b: &Body, e: ExprId) -> bool {
    b.exprs[e].ty == Ty::NEVER
        || match b.exprs[e].kind {
            ExprKind::Block { tail, .. } if tail.is_some() => never_ends(b, tail),
            ExprKind::Block { stmts, .. } => matches!(b.stmts[stmts].last().map(|s| s.kind), Some(StmtKind::Expr(x)) if never_ends(b, x)),
            ExprKind::Coerce(_, x) => never_ends(b, x),
            _ => false,
        }
}

fn below_coercions(b: &Body, mut x: ExprId) -> ExprId {
    while let ExprKind::Coerce(c, y) = b.exprs[x].kind
        && !matches!(c, Coercion::Closure | Coercion::Boxed)
    {
        x = y;
    }
    x
}
fn only_shows(b: &Body, a: &Arg) -> bool {
    a.mode == Mode::Read || a.mode == Mode::Move && matches!(b.exprs[a.value].ty.kind(), TyKind::Str | TyKind::Slice(_) | TyKind::View(_))
}
impl Scan<'_> {
    fn pin(&mut self, e: ExprId) {
        if let Some(l) = root_local(self.b, e) {
            self.info.pinned.insert(l.0 as usize);
        }
    }
    fn pin_what_holds_pinned_parts(&mut self) {
        let b = self.b;
        if !b.locals.raw.iter().zip(0..).any(|(l, i)| l.kind == LocalKind::MutBorrow && self.info.pinned.contains(i)) {
            return;
        }
        let mut parts: Vec<(LocalId, LocalId)> = vec![];
        let mut hold = |whole: Option<LocalId>, pat: PatId| {
            let Some(whole) = whole else { return };
            pat_nodes(b, pat, &mut |p| {
                if let PatKind::Bind { local, .. } = b.pats[p].kind
                    && b.locals[local].kind == LocalKind::MutBorrow
                {
                    parts.push((whole, local));
                }
            });
        };
        for x in &b.exprs.raw {
            match x.kind {
                ExprKind::Match { scrut, arms, .. } => b.arms[arms].iter().for_each(|a| hold(root_local(b, scrut), a.pat)),
                ExprKind::Is(x, _, pat) | ExprKind::For { iter: x, pat, .. } => hold(root_local(b, x), pat),
                ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().for_each(|s| {
                    if let StmtKind::Let { pat, init, .. } = s.kind
                        && init.is_some()
                    {
                        hold(root_local(b, init), pat);
                    }
                }),
                _ => {}
            }
        }
        b.closures.iter().flat_map(|c| &c.params).for_each(|p| hold(Some(p.local), p.pat));
        while let Some(i) = parts.iter().position(|(whole, part)| self.info.pinned.contains(part.0 as usize) && !self.info.pinned.contains(whole.0 as usize)) {
            self.info.pinned.insert(parts.swap_remove(i).0.0 as usize);
        }
    }
    fn replace(&mut self, e: ExprId) {
        if let ExprKind::Local(l) = self.b.exprs[e].kind {
            self.info.replaced.insert(l.0 as usize);
        }
    }
    fn settle(&mut self, b: &Body) {
        for (k, l) in b.locals.iter_enumerated() {
            if l.kind == LocalKind::Param(Mode::Read) || self.is_buffer(l.ty) {
                self.info.steady.insert(k.0 as usize);
            }
        }
        if b.value.0.is_some() {
            self.leave(b.value.0);
        }
        b.closures.iter().for_each(|c| self.leave(c.body));
    }
    fn is_left_out(&self, cond: ExprId) -> bool {
        let asks = asks_for_cores(self.program, self.b, cond);
        self.asks_for_the_target.set(self.asks_for_the_target.get() || asks);
        asks && !self.target.moves_tasks
    }
    fn leave(&mut self, e: ExprId) {
        match self.b.exprs[e].kind {
            ExprKind::Local(_) => _ = self.left.insert(e.0 as usize),
            ExprKind::Block { tail, .. } if tail.is_some() => self.leave(tail),
            ExprKind::If { cond, els, .. } if self.is_left_out(cond) => {
                if els.is_some() {
                    self.leave(els);
                }
            }
            ExprKind::If { then, els, .. } if els.is_some() => {
                self.leave(then);
                self.leave(els);
            }
            _ => {}
        }
    }
    fn stir(&mut self, e: ExprId) {
        if let ExprKind::Local(l) = self.b.exprs[e].kind {
            self.info.steady.remove(l.0 as usize);
        }
    }
    fn keeps_in_buffers(&self, d: DefId) -> bool {
        [self.lang.map, self.lang.deque, self.lang.boxed].contains(&d)
    }
    fn is_buffer(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Adt(d, _) if [self.lang.vec, self.lang.string].contains(&d))
    }
    fn holds_buffers(&self, t: Ty, depth: u32) -> bool {
        let TyKind::Adt(d, args) = t.kind() else { return false };
        if self.is_buffer(t) || self.keeps_in_buffers(d) {
            return true;
        }
        let Some(a) = self.program.adts.get(&d) else { return false };
        depth > 0 && !a.is_enum && !a.linear && a.variants.iter().flat_map(|v| &v.fields).any(|f| self.holds_buffers(f.ty.subst(args), depth - 1))
    }
    fn lends_nothing(&self, t: Ty, owns: bool) -> bool {
        match t.kind() {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never => true,
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().all(|t| self.lends_nothing(*t, owns)),
            TyKind::Adt(d, args) if d == self.lang.option || owns && self.is_buffer(t) => args.iter().all(|t| self.lends_nothing(*t, owns)),
            _ => false,
        }
    }
    fn stores_nothing(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Str => true,
            TyKind::Slice(x) | TyKind::View(x) | TyKind::Array(x, _) => self.stores_nothing(x),
            TyKind::Adt(d, args) if d == self.lang.option || self.is_buffer(t) => args.iter().all(|t| self.stores_nothing(*t)),
            _ => self.lends_nothing(t, true),
        }
    }
    fn only_reads(&self, callee: Callee, args: &[Arg], fails: Ty, result: Ty) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return false };
        let ty = |a: &Arg| self.b.exprs[a.value].ty;
        let alone = self.program.fns.get(&def).is_some_and(|s| s.needs.iter().all(|n| self.is_alloc(*n)));
        alone && (self.lends_nothing(result, false) || self.is_buffer(result) && self.lends_nothing(result, true)) && self.lends_nothing(fails, false) && args.iter().all(|a| if a.mode == Mode::Mut { self.lends_nothing(ty(a), true) } else { self.stores_nothing(ty(a)) })
    }
    fn gives_nothing_back(&self, callee: Callee, args: &[Arg], fails: Ty, result: Ty) -> bool {
        self.holds_no_view(result, &mut vec![]) && self.keeps_no_argument(callee, args, fails)
    }
    fn keeps_no_argument(&self, callee: Callee, args: &[Arg], fails: Ty) -> bool {
        self.keeps_nothing_but(callee, args, fails, &[])
    }
    fn keeps_nothing_but(&self, callee: Callee, args: &[Arg], fails: Ty, ours: &[LocalId]) -> bool {
        if let Callee::Value(f) = callee {
            return self.is_only_lent_to(f, args) && self.holds_no_view(fails, &mut vec![]);
        }
        let (Callee::Fn { def, args: given } | Callee::Trait { method: def, args: given, .. } | Callee::Service { method: def, args: given, .. }) = callee else { return false };
        let Some(sig) = self.program.fns.get(&def) else { return false };
        let says = !sig.from.iter().any(|o| o.is_filled());
        let alone = says || sig.needs.iter().all(|n| self.is_alloc(*n));
        let of: Tys = match callee {
            Callee::Trait { self_ty, .. } => intern_tys(&[self_ty]),
            Callee::Service { service, .. } if let TyKind::Service(_, of) = service.kind() => of,
            _ => &[],
        };
        let gives_no_view = || given.iter().chain(of).all(|t| matches!(t.kind(), TyKind::Closure(..)) || self.holds_no_view(*t, &mut vec![]));
        let is_trait = matches!(callee, Callee::Trait { .. });
        let is_strict = |i: usize, a: &Arg| sig.params.get(i).is_some_and(|p| !p.ty.has(flags::PARAM) || is_trait && i == 0 && matches!(p.ty.kind(), TyKind::Param(0, _))) || !self.b.exprs[a.value].ty.has(flags::CLOSURE) && gives_no_view();
        let may_be_kept = |i: usize, a: &Arg| sig.keeps || a.mode == Mode::Move && sig.params.get(i).is_none_or(|p| self.may_run_later(p.ty));
        if args.iter().enumerate().any(|(i, a)| may_be_kept(i, a) && !self.brings_no_view(a.value) && !(a.mode == Mode::Mut && i == 0 && sig.has_self)) {
            return false;
        }
        alone && self.holds_no_view(fails, &mut vec![]) && args.iter().enumerate().all(|(i, a)| says && is_strict(i, a) || self.keeps_no_view(a, says) || a.mode == Mode::Mut && self.is_ours(a.value, ours))
    }
    fn may_run_later(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Fn(ft) if ft.kind == FnKind::Owned) || !matches!(t.kind(), TyKind::Fn(_)) && dream_borrow::holds_callback(self.program, t, false)
    }
    fn brings_no_view(&self, mut x: ExprId) -> bool {
        let b = self.b;
        while let ExprKind::Coerce(_, y) = b.exprs[x].kind {
            x = y;
        }
        match b.exprs[x].kind {
            ExprKind::Closure(c) => b.closures[c].captures.iter().all(|q| q.ghost || self.holds_no_view(q.ty, &mut vec![])),
            ExprKind::FnItem(..) => true,
            _ => self.holds_no_view(b.exprs[x].ty, &mut vec![]),
        }
    }
    fn is_only_lent_to(&self, callback: ExprId, args: &[Arg]) -> bool {
        let t = self.b.exprs[callback].ty.erase_views();
        let t = match t.kind() {
            TyKind::Param(k, _) => match self.generics.and_then(|g| g.params.get(k as usize)).map(|g| g.kind) {
                Some(GenericKind::Implicit(bound)) => bound,
                _ => return false,
            },
            _ => t,
        };
        let TyKind::Fn(ft) = t.kind() else { return false };
        let is_told = |t: Ty| !t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE | flags::CLOSURE);
        ft.params.len() == args.len() && args.iter().zip(ft.params).all(|(a, q)| {
            let t = self.b.exprs[a.value].ty;
            if a.mode == Mode::Read { is_told(q.1) && (args.len() == 1 || self.is_plain(t, &mut vec![])) } else { self.holds_no_view(t, &mut vec![]) }
        })
    }
    fn keeps_no_view(&self, a: &Arg, says: bool) -> bool {
        let ty = self.b.exprs[a.value].ty;
        match a.mode {
            Mode::Read => self.is_plain(ty, &mut vec![]) || says && self.hides_nothing(a.value),
            Mode::Move if says => self.is_plain(ty, &mut vec![]) || self.hides_nothing(a.value),
            _ => self.holds_no_view(ty, &mut vec![]),
        }
    }
    fn is_ours(&self, x: ExprId, ours: &[LocalId]) -> bool {
        root_local(self.b, x).is_some_and(|l| ours.contains(&l) && self.b.locals[l].kind == LocalKind::Var && self.is_plain(self.b.locals[l].ty, &mut vec![]))
    }
    fn lets_nothing_out(&self, body: ExprId) -> bool {
        let mut ours = vec![];
        self.declared(body, &mut ours);
        self.shows_nothing(body, &ours)
    }
    fn declared(&self, e: ExprId, found: &mut Vec<LocalId>) {
        let b = self.b;
        if let ExprKind::Block { stmts, .. } = b.exprs[e].kind {
            for s in &b.stmts[stmts] {
                if let StmtKind::Let { pat, .. } = s.kind
                    && let PatKind::Bind { local, .. } = b.pats[pat].kind
                {
                    found.push(local);
                }
            }
        }
        children(b, e, &mut |x| self.declared(x, found));
    }
    fn shows_nothing(&self, e: ExprId, ours: &[LocalId]) -> bool {
        let b = self.b;
        let holds_none = |x: ExprId| x.is_none() || self.holds_no_view(b.exprs[x].ty, &mut vec![]);
        let mut fine = match b.exprs[e].kind {
            ExprKind::Return(x) | ExprKind::Break { value: x, .. } | ExprKind::Fail { value: x, .. } | ExprKind::Yield(x) => holds_none(x),
            ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => holds_none(place) || self.is_ours(place, ours),
            ExprKind::Call { callee: Callee::Value(_), args, .. } => b.args[args].iter().all(|a| holds_none(a.value)),
            ExprKind::Call { callee, args, fails, .. } => self.keeps_nothing_but(callee, &b.args[args], fails, ours),
            ExprKind::Intrinsic { args, .. } => b.expr_lists[args].iter().all(|x| holds_none(*x)),
            _ => true,
        };
        children(b, e, &mut |x| fine = fine && self.shows_nothing(x, ours));
        fine
    }
    fn hides_nothing(&self, mut x: ExprId) -> bool {
        let b = self.b;
        while let ExprKind::Coerce(_, y) = b.exprs[x].kind {
            x = y;
        }
        match b.exprs[x].kind {
            ExprKind::Closure(c) => {
                let c = &b.closures[c];
                let is_given = |x: &ClosureParam| !self.lends_nothing(b.locals[x.local].ty, false);
                !c.params.iter().any(is_given) || c.captures.iter().all(|x| x.ghost || if x.mode == Mode::Mut { self.holds_no_view(x.ty, &mut vec![]) } else { self.is_plain(x.ty, &mut vec![]) })
            }
            ExprKind::FnItem(..) => true,
            ExprKind::Call { callee, args, fails, .. } => self.keeps_no_argument(callee, &b.args[args], fails) && self.gives_only_what_it_makes(callee, &b.args[args]),
            _ => false,
        }
    }
    fn gives_only_what_it_makes(&self, callee: Callee, args: &[Arg]) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return false };
        let ty = |a: &Arg| self.b.exprs[a.value].ty;
        self.program.fns.get(&def).is_some_and(|s| s.needs.iter().all(|n| self.is_alloc(*n))) && args.iter().all(|a| if a.mode == Mode::Mut { self.holds_no_view(ty(a), &mut vec![]) } else { self.is_plain(ty(a), &mut vec![]) || self.brings_nothing_along(a.value) })
    }
    fn brings_nothing_along(&self, mut x: ExprId) -> bool {
        while let ExprKind::Coerce(_, y) = self.b.exprs[x].kind {
            x = y;
        }
        match self.b.exprs[x].kind {
            ExprKind::Closure(c) => self.b.closures[c].captures.iter().all(|q| q.ghost || self.is_plain(q.ty, &mut vec![])),
            _ => self.hides_nothing(x),
        }
    }
    fn is_made(&self, x: ExprId) -> bool {
        root_local(self.b, x).is_none() && !matches!(self.b.exprs[made_by(self.b, x)].kind, ExprKind::Range { .. })
    }
    fn loosen_below(&mut self, mut x: ExprId, until: Until) {
        let b = self.b;
        while let ExprKind::Coerce(c, y) = b.exprs[x].kind
            && !matches!(c, Coercion::Closure | Coercion::Boxed)
        {
            x = y;
        }
        if matches!(b.exprs[x].kind, ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Tuple(_) | ExprKind::Adt { .. }) {
            return self.texts_within(x).into_iter().for_each(|x| self.loosen(x, until));
        }
        let ExprKind::Call { callee, args, fails, .. } = b.exprs[x].kind else { return };
        let args = &b.args[args];
        if !self.keeps_no_argument(callee, args, fails) {
            return;
        }
        for a in args {
            match a.mode {
                Mode::Mut => {}
                _ if self.is_used_up_by(callee, args, a) => {}
                _ if only_shows(b, a) => self.loosen(a.value, until),
                _ => self.loosen_below(a.value, until),
            }
        }
    }
    fn is_only_lent(&mut self, callee: Callee, a: &Arg) -> bool {
        if a.mode != Mode::Read || !self.has_alloc || !matches!(callee, Callee::Fn { .. } | Callee::Trait { .. }) || !self.is_made_here(a.value) {
            return false;
        }
        self.is_noted_as_lent(a)
    }
    fn is_a_name_only_lent(&mut self, callee: Callee, a: &Arg) -> bool {
        let mut x = a.value;
        while let ExprKind::Coerce(c, y) = self.b.exprs[x].kind
            && !matches!(c, Coercion::Closure | Coercion::Boxed)
        {
            x = y;
        }
        let ExprKind::Local(l) = self.b.exprs[x].kind else { return false };
        let is_given_back = (self.info.released.contains(l.0 as usize) && self.b.locals[l].ty == Ty::STR) || self.info.viewing.contains(l.0 as usize);
        is_given_back && a.mode == Mode::Read && self.has_alloc && matches!(callee, Callee::Fn { .. } | Callee::Trait { .. }) && self.is_noted_as_lent(a)
    }
    fn ask_for_texts(&mut self, texts: &dyn Fn(&[(EndsWith, Vec<ExprId>)]) -> Vec<EndsWith>) {
        let b = self.b;
        let named = std::mem::take(&mut self.texts);
        if !self.info.plain || !self.has_alloc {
            return;
        }
        let is_text = |x: &ExprId| matches!(b.exprs[*x].kind, ExprKind::Interp { scratch: false, .. });
        let (mut asked, mut whole_ones, mut inits) = (vec![], BitSet::default(), BitSet::default());
        for (l, init) in named {
            if init.is_some() {
                inits.insert(init.0 as usize);
            }
            let at = l.0 as usize;
            if self.info.released.contains(at) || self.info.viewing.contains(at) || self.info.raw.as_ref().is_some_and(|r| r.has_local(l)) {
                continue;
            }
            let made: Vec<ExprId> = if init.is_some() {
                whole_ones.insert(at);
                vec![init]
            } else {
                let is_its_own = |until: &Until| matches!(until, Until::EndOf(x) if *x == l);
                let info = &self.info;
                let whole = info.loose.iter().chain(&info.loose_whole).filter(|x| is_its_own(x.1)).map(|x| *x.0);
                whole.chain(info.loose_in_branches.values().filter(|x| is_its_own(&x.0)).flat_map(|x| x.1.iter().copied())).collect()
            };
            if !made.is_empty() && made.iter().all(is_text) {
                asked.push((l, made));
            }
        }
        asked.sort_unstable_by_key(|x| x.0);
        let mut asked: Vec<(EndsWith, Vec<ExprId>)> = asked.into_iter().map(|(l, made)| (EndsWith::Name(l), made)).collect();
        let info = &self.info;
        let is_loose = |x: &ExprId| info.loose.contains_key(x) || info.loose_whole.contains_key(x) || info.loose_in_branches.values().any(|l| l.1.contains(x));
        let left = self.loose_texts.iter().filter(|(_, x)| !inits.contains(x.value.0 as usize) && !is_loose(&x.value) && !info.raw.as_ref().is_some_and(|r| r.has(x.value)));
        asked.extend(left.map(|(root, x)| (EndsWith::BlockOf { root: *root, text: x.value }, vec![x.value])));
        if asked.is_empty() {
            return;
        }
        for with in texts(&asked) {
            let l = match with {
                EndsWith::Name(l) => l,
                EndsWith::BlockOf { root, text } => {
                    let held = self.loose_texts.iter().find(|x| x.1.value == text).map(|x| x.1);
                    self.info.held.entry(root).or_default().extend(held);
                    continue;
                }
            };
            if whole_ones.contains(l.0 as usize) {
                self.info.released.insert(l.0 as usize);
                self.info.made_here.insert(l.0 as usize);
            } else {
                self.info.viewing.insert(l.0 as usize);
            }
        }
    }
    fn ask_for_boxes(&mut self, asks: &dyn Fn(&[(EndsWith, Vec<ExprId>)]) -> Vec<EndsWith>) {
        let b = self.b;
        let takes = |c: &Closure| c.kind != FnKind::Once && c.captures.iter().any(|q| !q.ghost && (c.moves || q.mode == Mode::Move));
        let may_show = |c: &Closure| [c.ret].iter().chain(&c.fails).any(|t| !self.lends_nothing(*t, false));
        if !self.info.plain || !self.has_alloc || !b.closures.raw.iter().any(|c| takes(c) && may_show(c)) {
            return;
        }
        let noticed = (self.noticed)();
        if noticed.closures_that_stay.is_empty() {
            return;
        }
        let mut left = {
            let types = crate::until::Types { is_alloc: &|t| self.is_alloc(t), shows_nothing: &|t| self.holds_no_view(t, &mut vec![]) };
            let is_whole = |c: ClosureId| b.closures[c].kind != FnKind::Once && !self.info.emptied_closures.contains(c.0 as usize);
            let stays = |c| is_whole(c) && noticed.closures_that_stay.iter().any(|x| x.0 == c);
            let mut left = crate::until::boxes_that_stay(self.program, b, &types, &stays);
            left.extend(crate::until::names_that_stay(self.program, b, &types, &stays));
            left
        };
        let is_raw = |e: ExprId| self.info.raw.as_ref().is_some_and(|r| r.has(e));
        let raw_names: Vec<ClosureId> = left.iter().filter(|x| is_raw(x.made)).filter_map(|x| crate::until::closure_of_a_name(b, x.made)).collect();
        left.retain(|x| !is_raw(x.made) && !crate::until::closure_of_a_name(b, x.made).is_some_and(|c| raw_names.contains(&c)));
        let mut out = 0;
        while !left.is_empty() {
            let asked: Vec<(EndsWith, Vec<ExprId>)> = left.iter().map(|x| (EndsWith::BlockOf { root: x.statements[out], text: x.made }, vec![x.made])).collect();
            for with in asks(&asked) {
                let EndsWith::BlockOf { root, text } = with else { continue };
                self.info.held.values_mut().for_each(|h| h.retain(|h| h.value != text));
                self.info.held.entry(root).or_default().push(Held { value: text, is_last: false, changes: false, is_an_asked_text: false, is_an_asked_box: true });
                left.retain(|x| x.made != text);
            }
            for stays in &left {
                let Some(id) = crate::until::closure_of_a_name(b, stays.made) else { continue };
                if let Some(held) = self.info.held.get_mut(&stays.statements[out]) {
                    held.retain(|h| !h.is_an_asked_box || crate::until::closure_of_a_name(b, h.value) != Some(id));
                }
            }
            out += 1;
            left.retain(|x| x.statements.len() > out);
        }
    }
    fn is_noted_as_lent(&mut self, a: &Arg) -> bool {
        let noticed = self.noticed;
        self.info.only_lent.get_or_insert_with(|| Box::new(noticed().only_lent.clone())).contains(a.value.0 as usize)
    }
    fn is_made_here(&self, mut x: ExprId) -> bool {
        while let ExprKind::Coerce(c, y) = self.b.exprs[x].kind
            && !matches!(c, Coercion::Closure | Coercion::Boxed)
        {
            x = y;
        }
        let e = &self.b.exprs[x];
        let has_memory = || matches!(e.ty.kind(), TyKind::View(_)) || self.is_buffer(e.ty) || !self.gives_text(e.ty) && !self.lends_nothing(e.ty, false);
        match e.kind {
            ExprKind::Slice { base, .. } | ExprKind::Field(base, _) | ExprKind::Index(base, _) => self.is_made_here(base),
            ExprKind::Interp { scratch, .. } => !scratch,
            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. } => self.ends_of(x).iter().any(|x| self.is_made_here(*x)),
            ExprKind::Call { callee, args, fails, .. } if self.gives_text(e.ty) => self.passes_on(callee, &self.b.args[args], fails) && self.b.args[args].iter().any(|a| self.is_made_here(a.value)),
            ExprKind::Call { .. } | ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Adt { .. } | ExprKind::Tuple(_) | ExprKind::Array(_) => has_memory(),
            _ => (matches!(e.kind, ExprKind::Coerce(Coercion::Boxed, _)) || self.makes_an_owned_closure(x) || self.is_what_a_call_gave(x)) && has_memory(),
        }
    }
    fn lends_others(&self, callee: Callee, args: &[Arg], fails: Ty) -> u32 {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return 0 };
        let Some(sig) = self.program.fns.get(&def) else { return 0 };
        match Origin::of(&sig.from, Origin::RESULT) {
            Some(from) if sig.generator.is_none() && from != 0 && self.keeps_no_argument(callee, args, fails) => !from,
            _ => 0,
        }
    }
    fn enters(t: Ty, seen: &mut Vec<Ty>) -> bool {
        seen.push(t);
        seen.len() <= MOST_SEEN
    }
    fn shows_all_it_holds(&self, d: DefId) -> bool {
        let p = self.program;
        !p.is_trusted(d) || !p.is_std(d) && !p.defs[d].sealed && p.adts.get(&d).is_some_and(|a| a.invariant.is_none() && a.c.is_none())
    }
    fn holds_no_view(&self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        match t.kind() {
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().all(|t| self.holds_no_view(*t, seen)),
            TyKind::Array(x, _) => self.holds_no_view(x, seen),
            TyKind::Adt(d, args) if self.is_buffer(t) || d == self.lang.option || self.keeps_in_buffers(d) => args.iter().all(|t| self.holds_no_view(*t, seen)),
            TyKind::Adt(d, args) if self.shows_all_it_holds(d) => seen.contains(&t) || Self::enters(t, seen) && self.program.adts.get(&d).is_some_and(|a| !a.linear && a.variants.iter().flat_map(|v| &v.fields).all(|f| self.holds_no_view(f.ty.subst(args), seen))),
            _ => self.lends_nothing(t, false),
        }
    }
    fn is_plain(&self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        match t.kind() {
            TyKind::Str => true,
            TyKind::Slice(x) | TyKind::View(x) | TyKind::Array(x, _) => self.is_plain(x, seen),
            TyKind::Tuple(ts) => ts.iter().all(|t| self.is_plain(*t, seen)),
            TyKind::Adt(d, args) if self.is_buffer(t) || d == self.lang.option || self.keeps_in_buffers(d) => args.iter().all(|t| self.is_plain(*t, seen)),
            TyKind::Adt(d, args) if self.shows_all_it_holds(d) => seen.contains(&t) || Self::enters(t, seen) && self.program.adts.get(&d).is_some_and(|a| !a.linear && a.variants.iter().flat_map(|v| &v.fields).all(|f| self.is_plain(f.ty.subst(args), seen))),
            _ => self.lends_nothing(t, false),
        }
    }
    fn provider_of_the_alloc(&self) -> Provider {
        match self.provides.iter().rposition(|p| self.is_alloc(p.0)) {
            Some(at) => self.provided.iter().rfind(|p| p.0 == at).map_or(Provider::Other, |p| Provider::Handler(p.1)),
            None if self.needs.iter().any(|n| self.is_alloc(*n)) => Provider::Caller,
            None => Provider::Other,
        }
    }
    fn alloc_from_here(&self) -> EnvSource {
        match self.needs.iter().position(|n| self.is_alloc(*n)) {
            _ if self.provides.iter().any(|p| self.is_alloc(p.0)) => EnvSource::Local(self.provides.clone()),
            Some(k) => EnvSource::Need(k as u32),
            None => EnvSource::Lent,
        }
    }
    fn io_from_here(&self) -> Option<EnvSource> {
        let is_io = |s: Ty| matches!(s.kind(), TyKind::Service(d, _) if self.program.lang.items.get(&dream_base::Symbol::intern("Io")) == Some(&d));
        match self.provides.iter().rfind(|p| is_io(p.0)) {
            Some(p) if matches!(p.1.kind(), TyKind::ConstInt(_)) => None,
            Some(_) => Some(EnvSource::Local(self.provides.clone())),
            None => self.needs.iter().position(|n| is_io(*n)).map(|k| EnvSource::Need(k as u32)),
        }
    }
    fn hand_the_alloc_to(&mut self, c: ClosureId) {
        let gets_memory = self.gets_memory(c);
        if !gets_memory && !self.may_take_memory_out(c) {
            return;
        }
        self.hand_it_across(vec![(c, self.alloc_from_here())], (self.within.len(), self.provides.len()), gets_memory);
    }
    fn stays_out_of_reach(&self, c: ClosureId) -> bool {
        self.b.closures[c].kind == FnKind::Owned && !self.info.closure_alloc[c.0 as usize].as_ref().is_some_and(|g| g.gets_memory) && !self.is_only_called(c)
    }
    fn hand_it_across(&mut self, mut across: Vec<(ClosureId, EnvSource)>, (within, provided_here): (usize, usize), gets_memory: bool) {
        for (e, provided, src) in self.within[..within].iter().rev() {
            let outer = &self.b.closures[*e];
            if self.provides[*provided..provided_here].iter().any(|p| self.is_alloc(p.0)) || outer.needs.iter().any(|n| self.is_alloc(*n)) {
                break;
            }
            if self.stays_out_of_reach(*e) {
                return;
            }
            across.push((*e, src.clone()));
        }
        let io = self.io_from_here();
        for i in 0..across.len() {
            let (at, from) = (across[i].0.0 as usize, across[i].1.clone());
            match &mut self.info.closure_alloc[at] {
                Some(g) => g.gets_memory |= gets_memory,
                none => *none = Some(GivenAlloc { from, io: io.clone(), across: across[i..].iter().map(|x| x.0).collect(), gets_memory, may_change_io: false }),
            }
        }
    }
    fn hand_on(&mut self, by: Provider) {
        let Some(at) = self.within.iter().rposition(|w| self.info.provides_for[w.0.0 as usize] == by) else { return };
        let (e, provided, from) = self.within[at].clone();
        if !self.b.closures[e].needs.iter().any(|n| self.is_alloc(*n)) && !self.stays_out_of_reach(e) {
            self.hand_it_across(vec![(e, from)], (at, provided), true);
        }
    }
    fn hand_outer_allocs_to(&mut self, c: ClosureId) {
        let b = self.b;
        let mut allocs: Vec<(usize, Option<LocalId>)> = vec![];
        if self.needs.iter().any(|n| self.is_alloc(*n)) {
            allocs.push((0, None));
        }
        for (i, p) in self.provides.iter().enumerate().filter(|(_, p)| self.is_alloc(p.0)) {
            let handler = self.provided.iter().rfind(|q| q.0 == i).map(|q| q.1);
            if handler.is_none() || matches!(p.1.kind(), TyKind::ConstInt(_)) {
                allocs.clear();
            }
            allocs.push((i + 1, handler));
        }
        if allocs.len() < 2 {
            return;
        }
        let takes_parts = b.closures[c].kind == FnKind::Once;
        let mut taken: Vec<LocalId> = b.closures[c].captures.iter().filter(|q| (q.mode == Mode::Move || q.mode == Mode::Mut && takes_parts) && !q.ghost).map(|q| q.local).collect();
        taken.extend(self.started_of_what_it_captured(c));
        for pair in allocs.windows(2) {
            let ((count, handler), (_, Some(next))) = (pair[0], pair[1]) else { continue };
            let takes: Vec<LocalId> = taken.iter().copied().filter(|l| handler.is_none_or(|h| h < *l) && *l < next).collect();
            if takes.is_empty() {
                continue;
            }
            let from = match handler {
                Some(_) => EnvSource::Local(self.provides[..count].to_vec()),
                None => EnvSource::Need(self.needs.iter().position(|n| self.is_alloc(*n)).unwrap() as u32),
            };
            let around = self.within.iter().rev().take_while(|w| count <= w.1).map(|w| w.0);
            let across: Vec<ClosureId> = [c].into_iter().chain(around).collect();
            let given = GivenAlloc { from, io: None, across, gets_memory: false, may_change_io: true };
            let through = given.across.get(1).copied();
            let by = handler.map_or(Provider::Caller, Provider::Handler);
            self.info.outer_allocs[c.0 as usize].push(OuterAlloc { given, by, through, takes });
            if through.is_some() {
                self.hand_on(by);
            }
        }
    }
    fn is_only_called(&self, c: ClosureId) -> bool {
        let b = self.b;
        let is_made = |e: ExprId| e.is_some() && matches!(b.exprs[e].kind, ExprKind::Closure(x) if x == c);
        let bound = b.stmts.raw.iter().find_map(|s| if let StmtKind::Let { pat, init, .. } = s.kind && is_made(init) { Some(pat) } else { None });
        let Some(PatKind::Bind { local, sub }) = bound.map(|p| b.pats[p].kind) else { return false };
        let is_it = |e: ExprId| matches!(b.exprs[e].kind, ExprKind::Local(l) if l == local);
        let called = b.exprs.raw.iter().filter(|x| matches!(x.kind, ExprKind::Call { callee: Callee::Value(f), .. } if is_it(f))).count();
        let named = b.exprs.raw.iter().filter(|x| matches!(x.kind, ExprKind::Local(l) if l == local)).count();
        sub.is_none() && called == named && !b.closures.iter().any(|x| x.captures.iter().any(|q| q.local == local))
    }
    fn gives_back_by_itself(&self, callee: Ty) -> bool {
        match callee.erase_views().kind() {
            TyKind::Fn(f) => f.kind == FnKind::Once,
            TyKind::Closure(_, id, _) => self.info.emptied_closures.contains(id as usize),
            _ => false,
        }
    }
    fn is_used_up_by(&self, callee: Callee, args: &[Arg], a: &Arg) -> bool {
        if self.info.emptied_closures.words.is_empty() {
            return false;
        }
        let x = below_coercions(self.b, a.value);
        let is_named = !matches!(self.b.exprs[x].kind, ExprKind::Closure(_)) && matches!(self.b.exprs[x].ty.kind(), TyKind::Closure(..)) && self.gives_back_by_itself(self.b.exprs[x].ty);
        is_named && !args.iter().position(|x| x.value == a.value).is_some_and(|i| never_calls(self.program, callee, i))
    }
    fn may_go_away(&self, c: ClosureId) -> bool {
        let b = self.b;
        let is_it = |t: Ty| matches!(t.kind(), TyKind::Closure(_, id, _) if id == c.0);
        b.closures[c].kind == FnKind::Owned && (!self.info.emptied_closures.contains(c.0 as usize) || b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Coerce(Coercion::Closure | Coercion::Boxed, y) if is_it(b.exprs[y].ty))))
    }
    fn may_take_memory_out(&self, c: ClosureId) -> bool {
        let goes_away = self.may_go_away(c);
        let c = &self.b.closures[c];
        let is_known = c.needs.iter().copied().chain(c.given.iter().map(|g| g.0)).any(|s| self.is_alloc(s));
        !is_known && !goes_away && c.captures.iter().any(|q| !q.ghost && matches!(self.b.locals[q.local].ty.erase_views().kind(), TyKind::Adt(..) | TyKind::Tuple(..) | TyKind::Array(..) | TyKind::Slice(..)))
    }
    fn started_of_what_it_captured(&self, c: ClosureId) -> Vec<LocalId> {
        let b = self.b;
        let runs = |t: Ty| matches!(t.kind(), TyKind::Closure(..)) || dream_borrow::runs_in_a_box(t);
        let captures = || b.closures[c].captures.iter().filter(|q| !q.ghost);
        if captures().next().is_none() {
            return vec![];
        }
        let captured: Vec<LocalId> = captures().filter(|q| q.mode == Mode::Read && runs(b.locals[q.local].ty)).map(|q| q.local).collect();
        let may_hold_jobs: Vec<LocalId> = captures().filter(|q| q.mode != Mode::Move && matches!(b.locals[q.local].ty.erase_views().kind(), TyKind::Adt(..) | TyKind::Tuple(..) | TyKind::Array(..) | TyKind::Slice(..))).map(|q| q.local).collect();
        let starts = |callee: Callee| match callee {
            Callee::Fn { def, .. } => def == self.lang.tasks_spawn || def == self.lang.threads_start,
            Callee::Service { method, .. } => method == self.lang.io_spawn,
            _ => false,
        };
        if captured.is_empty() && (may_hold_jobs.is_empty() || !b.locals.iter().any(|l| dream_borrow::runs_in_a_box(l.ty))) {
            return captured;
        }
        let (mut given, mut open) = (vec![], vec![b.closures[c].body]);
        while let Some(e) = open.pop() {
            if let ExprKind::Call { callee, args, .. } = b.exprs[e].kind
                && starts(callee)
            {
                given.extend(b.args[args].iter().filter_map(|a| if let ExprKind::Local(l) = b.exprs[a.value].kind { Some(l) } else { None }));
            }
            children(b, e, &mut |x| open.push(x));
        }
        let takes_one_out = given.iter().any(|l| dream_borrow::runs_in_a_box(b.locals[*l].ty) && !captures().any(|q| q.local == *l));
        let mut started: Vec<LocalId> = captured.into_iter().filter(|l| given.contains(l)).collect();
        if takes_one_out {
            started.extend(may_hold_jobs);
        }
        started
    }
    fn gets_memory(&self, c: ClosureId) -> bool {
        let b = self.b;
        let goes_away = self.may_go_away(c);
        let id = c;
        let c = &b.closures[c];
        let may_own = |t: Ty| !dream_sema::resolve::is_copy(self.program, t);
        let gives = |t: Ty| match t.erase_views().kind() {
            TyKind::Closure(_, id, _) => b.closures.raw.get(id as usize).is_none_or(|c| [c.ret].iter().chain(&c.fails).any(|t| may_own(*t))),
            TyKind::Fn(f) => [f.ret].iter().chain(f.fails).any(|t| may_own(*t)),
            TyKind::Param(..) => crate::lent::called(self.generics, t).is_some_and(|t| matches!(t.kind(), TyKind::Fn(f) if [f.ret].iter().chain(f.fails).any(|t| may_own(*t)))),
            _ => false,
        };
        let is_known = c.needs.iter().copied().chain(c.given.iter().map(|g| g.0)).any(|s| self.is_alloc(s));
        let takes_over = c.params.iter().map(|q| (q.mode, q.local)).chain(c.captures.iter().filter(|q| !q.ghost).map(|q| (q.mode, q.local))).any(|(mode, l)| mode == Mode::Move && may_own(b.locals[l].ty));
        !is_known && (!goes_away && takes_over || c.captures.iter().any(|q| gives(b.locals[q.local].ty)) || !goes_away && !self.started_of_what_it_captured(id).is_empty())
    }
    fn is_alloc(&self, service: Ty) -> bool {
        matches!(service.kind(), TyKind::Service(d, _) if d == self.lang.alloc)
    }
    fn makes_no_buffers(&self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        match t.kind() {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never | TyKind::Str => true,
            TyKind::Slice(x) | TyKind::View(x) | TyKind::Array(x, _) | TyKind::MutRef(x) => self.makes_no_buffers(x, seen),
            TyKind::Tuple(ts) => ts.iter().all(|t| self.makes_no_buffers(*t, seen)),
            TyKind::Adt(d, args) if self.is_buffer(t) || d == self.lang.option || self.keeps_in_buffers(d) => args.iter().all(|t| self.makes_no_buffers(*t, seen)),
            TyKind::Adt(d, args) => seen.contains(&t) || Self::enters(t, seen) && self.program.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| self.makes_no_buffers(f.ty.subst(args), seen))),
            TyKind::Opaque(d, args) => self.program.fns.get(&d).and_then(|s| s.generator).is_some_and(|item| self.lends_nothing(item.subst(args), false)),
            _ => false,
        }
    }
    fn uses_only_our_memory(&self, callee: Callee, args: &[Arg]) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return false };
        let Some(sig) = self.program.fns.get(&def) else { return false };
        let ty = |a: &Arg| self.b.exprs[a.value].ty;
        sig.needs.iter().all(|n| self.is_alloc(*n)) && args.iter().all(|a| if sig.needs.is_empty() { self.lends_nothing(ty(a), false) } else { self.makes_no_buffers(ty(a), &mut vec![]) })
    }
    fn is_fresh(&self, mut e: ExprId) -> bool {
        loop {
            match self.b.exprs[e].kind {
                ExprKind::Coerce(Coercion::StrToString | Coercion::SliceToVec | Coercion::Subset, x) | ExprKind::Propagate { call: x, .. } => e = x,
                ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Interp { scratch: false, .. } => return true,
                ExprKind::Call { callee, args, .. } => return self.uses_only_our_memory(callee, &self.b.args[args]),
                _ => return false,
            }
        }
    }
    fn keep_buffers(&mut self, e: ExprId) {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Index(x, _) | ExprKind::Len(x) | ExprKind::Field(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::AssignOp { place: x, .. } | ExprKind::Coerce(Coercion::VecToSlice | Coercion::StringToStr, x) | ExprKind::For { iter: x, .. } => _ = self.stays.insert(x.0 as usize),
            ExprKind::Assign { place, value } if self.is_fresh(value) => _ = self.stays.insert(place.0 as usize),
            ExprKind::Interp { parts, .. } => {
                for p in &b.interp[parts] {
                    if let InterpPart::Expr { value, .. } = p {
                        self.stays.insert(value.0 as usize);
                    }
                }
            }
            ExprKind::Call { callee, args, .. } => {
                let args = &b.args[args];
                let alone = args.iter().filter(|a| !self.lends_nothing(b.exprs[a.value].ty, false)).count() < 2;
                let ours = alone && matches!(callee, Callee::Fn { .. }) || self.uses_only_our_memory(callee, args);
                for a in args.iter().filter(|a| a.mode == Mode::Read || a.mode == Mode::Mut && ours) {
                    self.stays.insert(a.value.0 as usize);
                }
            }
            _ => {}
        }
    }
    fn gives_text(&self, t: Ty) -> bool {
        t == Ty::STR || matches!(t.kind(), TyKind::Slice(x) if self.lends_nothing(x, false))
    }
    fn views(&mut self, mut x: ExprId, by: LocalId) {
        let b = self.b;
        loop {
            match b.exprs[x].kind {
                ExprKind::Coerce(c, y) if c != Coercion::Closure => {
                    self.read.insert(x.0 as usize);
                    x = y;
                }
                ExprKind::Slice { base, .. } => {
                    self.loosen(base, Until::EndOf(by));
                    x = base;
                }
                ExprKind::Call { callee, args, fails, .. } if self.passes_on(callee, &b.args[args], fails) => {
                    for a in &b.args[args] {
                        if a.mode == Mode::Move || !self.is_used_up_by(callee, &b.args[args], a) {
                            self.loosen(a.value, Until::EndOf(by));
                        }
                        self.views(a.value, by);
                    }
                    return;
                }
                ExprKind::Local(l) if b.locals[l].ty == Ty::STR || self.info.viewing.contains(l.0 as usize) => {
                    self.read.insert(x.0 as usize);
                    self.viewed.push((l, by));
                    return;
                }
                _ => return,
            }
        }
    }
    fn view_of(&self, s: &Stmt) -> Option<(LocalId, ExprId)> {
        let StmtKind::Let { pat, init, els, mode: Mode::Move } = s.kind else { return None };
        let PatKind::Bind { local, sub } = self.b.pats[pat].kind else { return None };
        if init.is_none() {
            return None;
        }
        let l = &self.b.locals[local];
        let made = matches!(self.b.exprs[init].kind, ExprKind::Interp { .. } | ExprKind::Local(_));
        (sub.is_none() && els.is_none() && !l.mutable && l.kind == LocalKind::Var && self.gives_text(l.ty) && !made).then_some((local, init))
    }
    fn passes_on(&self, callee: Callee, args: &[Arg], fails: Ty) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return false };
        let alone = self.program.fns.get(&def).is_some_and(|s| s.generator.is_none() && s.needs.iter().all(|n| self.is_alloc(*n)));
        alone && self.lends_nothing(fails, false) && args.iter().all(|a| only_shows(self.b, a) && self.stores_nothing(self.b.exprs[a.value].ty))
    }
    fn is_what_a_call_gave(&self, x: ExprId) -> bool {
        let b = self.b;
        match b.exprs[x].kind {
            ExprKind::Call { .. } => true,
            ExprKind::Propagate { call: x, .. } | ExprKind::PropagateOption(x) | ExprKind::PropagateResult { value: x, .. } => self.is_what_a_call_gave(x),
            ExprKind::ElseFail { value: x, block } | ExprKind::ElseOption { value: x, block } | ExprKind::ElseResult { value: x, block } => never_ends(b, block) && self.is_what_a_call_gave(x),
            _ => false,
        }
    }
    fn loosen(&mut self, mut x: ExprId, until: Until) {
        let b = self.b;
        while let ExprKind::Coerce(c, y) = b.exprs[x].kind
            && !matches!(c, Coercion::Closure | Coercion::Boxed)
        {
            x = y;
        }
        if matches!(b.exprs[x].kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. }) {
            self.loosen_branches(x, until);
            return;
        }
        let made = matches!(b.exprs[x].kind, ExprKind::Call { .. } | ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Interp { scratch: false, .. }) || self.is_what_a_call_gave(x);
        let is_text = b.exprs[x].ty == Ty::STR && matches!(b.exprs[x].kind, ExprKind::Interp { .. });
        if made && (is_text || self.is_buffer(b.exprs[x].ty)) {
            match until {
                Until::EndOf(_) => _ = self.info.loose.entry(x).or_insert(until),
                _ => _ = self.info.loose.insert(x, until),
            }
            if self.is_fresh(x) {
                self.info.fresh.insert(x.0 as usize);
            }
        } else if (made || matches!(b.exprs[x].kind, ExprKind::Adt { .. } | ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::Coerce(Coercion::Boxed, _)) || self.makes_an_owned_closure(x)) && !self.lends_nothing(b.exprs[x].ty, false) {
            match until {
                Until::EndOf(_) => _ = self.info.loose_whole.entry(x).or_insert(until),
                _ => _ = self.info.loose_whole.insert(x, until),
            }
        }
        if let Until::EndOf(_) = until {
            return;
        }
        match b.exprs[x].kind {
            ExprKind::Slice { base, .. } | ExprKind::Field(base, _) | ExprKind::Index(base, _) => self.loosen(base, until),
            ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Tuple(_) | ExprKind::Adt { .. } => self.shown_within(x).into_iter().for_each(|x| self.loosen(x, until)),
            ExprKind::Call { callee, args, fails, .. } if self.passes_on(callee, &b.args[args], fails) => {
                for a in &b.args[args] {
                    if a.mode == Mode::Move || !self.is_used_up_by(callee, &b.args[args], a) {
                        self.loosen(a.value, until);
                    }
                }
            }
            _ => {}
        }
    }
    fn shown_within(&self, whole: ExprId) -> Vec<ExprId> {
        let b = self.b;
        let (mut found, mut open) = (vec![], vec![whole]);
        while let Some(x) = open.pop() {
            let mut note = |x: ExprId| match b.exprs[x].ty.kind() {
                TyKind::Str | TyKind::Slice(_) | TyKind::View(_) => found.push(x),
                _ if !self.lends_nothing(b.exprs[x].ty, false) => open.push(below_coercions(b, x)),
                _ => {}
            };
            match b.exprs[x].kind {
                ExprKind::Array(items) | ExprKind::VecLit(items) | ExprKind::Tuple(items) => b.expr_lists[items].iter().for_each(|x| note(*x)),
                ExprKind::Adt { fields, .. } => b.field_inits[fields].iter().filter(|i| i.mode != Mode::Mut).for_each(|i| note(i.value)),
                _ => {}
            }
        }
        found
    }
    fn makes_an_owned_closure(&self, x: ExprId) -> bool {
        matches!(self.b.exprs[x].kind, ExprKind::Coerce(Coercion::Closure, _)) && matches!(self.b.exprs[x].ty.kind(), TyKind::Fn(f) if f.kind == FnKind::Owned)
    }
    fn branches(&self, e: ExprId, found: &mut Vec<ExprId>) {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::If { then, els, .. } if els.is_some() => [then, els].into_iter().for_each(|x| self.branches(x, found)),
            ExprKind::Match { arms, .. } => b.arms[arms].iter().for_each(|a| self.branches(a.body, found)),
            ExprKind::Block { tail, .. } if tail.is_some() => self.branches(tail, found),
            ExprKind::Coerce(c, x) if !matches!(c, Coercion::Closure | Coercion::Boxed) => self.branches(x, found),
            _ if b.exprs[e].ty == Ty::NEVER => {}
            _ => found.push(e),
        }
    }
    fn ends_of(&self, e: ExprId) -> Vec<ExprId> {
        let mut found = vec![];
        self.branches(e, &mut found);
        found
    }
    fn is_made_there(&self, x: ExprId) -> bool {
        matches!(self.b.exprs[x].kind, ExprKind::Call { .. } | ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Interp { scratch: false, .. } | ExprKind::Adt { .. } | ExprKind::Tuple(_)) || self.makes_an_owned_closure(x) || self.is_what_a_call_gave(x)
    }
    fn loosen_branches(&mut self, e: ExprId, until: Until) {
        let b = self.b;
        let mut found = vec![];
        self.branches(e, &mut found);
        if !matches!(b.exprs[e].ty.kind(), TyKind::Str | TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_)) {
            if matches!(until, Until::After(_)) && !self.lends_nothing(b.exprs[e].ty, false) && found.iter().all(|x| self.is_made_there(*x)) {
                self.info.loose_whole.insert(e, until);
            }
            return;
        }
        found.retain(|x| {
            let is_text = b.exprs[*x].ty == Ty::STR && matches!(b.exprs[*x].kind, ExprKind::Interp { scratch: false, .. });
            is_text && self.is_fresh(*x) || self.is_made_there(*x) && self.is_buffer(b.exprs[*x].ty)
        });
        if !found.is_empty() {
            self.info.loose_in_branches.insert(e, (until, found));
        }
    }
    fn own(&mut self, s: &Stmt, dies: &mut bool) {
        match s.kind {
            StmtKind::Let { pat, .. } if *dies && !self.may_own(s) => self.outlasts(pat),
            StmtKind::Let { pat, init, els, mode: Mode::Move } if init.is_some() && els.is_none() => {
                if *dies {
                    self.outlasts(pat);
                }
                if let PatKind::Bind { local, sub } = self.b.pats[pat].kind
                    && sub.is_none()
                    && self.b.locals[local].kind == LocalKind::Var
                    && (self.holds_buffers(self.b.locals[local].ty, MOST_NESTED) || !self.b.locals[local].mutable && self.b.locals[local].ty == Ty::STR && matches!(self.b.exprs[init].kind, ExprKind::Interp { scratch: false, .. }))
                {
                    self.info.released.insert(local.0 as usize);
                    self.owned.push(local);
                    let ty = self.b.locals[local].ty;
                    if ty == Ty::STR {
                        self.texts.push((local, init));
                    }
                    let whole = self.is_buffer(ty) || matches!(ty.kind(), TyKind::Adt(d, _) if self.keeps_in_buffers(d));
                    if (whole || ty == Ty::STR) && self.is_fresh(init) {
                        self.info.made_here.insert(local.0 as usize);
                    }
                }
            }
            StmtKind::Provide { service, .. } if self.is_alloc(service) => {
                *dies = true;
                for l in std::mem::take(&mut self.owned) {
                    self.texts.retain(|x| x.0 != l);
                    self.info.released.remove(l.0 as usize);
                    self.info.viewing.remove(l.0 as usize);
                }
            }
            _ => {}
        }
    }
    fn texts_within(&self, whole: ExprId) -> Vec<ExprId> {
        let (mut texts, mut open) = (vec![], self.shown_within(whole));
        while let Some(x) = open.pop() {
            let below = below_coercions(self.b, x);
            if self.is_a_made_text(x) {
                texts.push(x);
            } else if below != x {
                open.extend(self.shown_within(below));
            }
        }
        texts
    }
    fn is_a_made_text(&self, x: ExprId) -> bool {
        let is_made = |x: &ExprId| matches!(self.b.exprs[below_coercions(self.b, *x)].kind, ExprKind::Interp { scratch: false, .. });
        let ends = self.ends_of(x);
        self.b.exprs[x].ty == Ty::STR && ends.iter().any(is_made) && ends.iter().all(|x| is_made(x) || matches!(self.b.exprs[*x].kind, ExprKind::Str(_) | ExprKind::Local(_)))
    }
    fn takes(&self, pat: PatId) -> bool {
        crate::pat::binds(self.b, pat, &mut |l| {
            let local = &self.b.locals[l];
            local.kind == LocalKind::Var && !dream_sema::resolve::is_copy(self.program, local.ty)
        })
    }
    fn may_own(&self, s: &Stmt) -> bool {
        matches!(s.kind, StmtKind::Let { init, els, mode: Mode::Move, .. } if init.is_some() && els.is_none())
    }
    fn outlasts(&mut self, pat: PatId) {
        crate::pat::binds(self.b, pat, &mut |l| {
            self.info.lasting.insert(l.0 as usize);
            false
        });
    }
    fn look(&mut self, mut e: ExprId, reads: bool) {
        loop {
            self.looked.insert(e.0 as usize);
            if reads {
                self.read.insert(e.0 as usize);
            }
            let ExprKind::Coerce(_, x) = self.b.exprs[e].kind else { return };
            e = x;
        }
    }
    fn note_lent(&mut self, mut x: ExprId) {
        while let ExprKind::Coerce(c, y) = self.b.exprs[x].kind
            && c != Coercion::Closure
        {
            x = y;
        }
        let holds = match self.b.exprs[x].kind {
            ExprKind::VecLit(items) => !self.b.expr_lists[items].is_empty(),
            ExprKind::Adt { fields, .. } => !self.b.field_inits[fields].is_empty(),
            ExprKind::VecRepeat(..) | ExprKind::Intrinsic { op: Intrinsic::PtrLoad, .. } => true,
            _ => false,
        };
        if holds || self.makes_an_owned_closure(x) || self.is_what_a_call_gave(x) {
            self.info.lent.insert(x.0 as usize);
        }
    }
    fn below(&self, x: ExprId) -> Option<ExprId> {
        match self.b.exprs[x].kind {
            ExprKind::Coerce(c, y) if !matches!(c, Coercion::Closure | Coercion::Boxed) => Some(y),
            ExprKind::Field(y, _) | ExprKind::Index(y, _) | ExprKind::Slice { base: y, .. } => Some(y),
            _ => None,
        }
    }
    fn change(&mut self, mut x: ExprId) {
        let mut lies_behind = false;
        while let Some(y) = self.below(x) {
            lies_behind |= self.shows_what_lies_behind(x);
            x = y;
        }
        self.hold_what_is_made(x, !lies_behind);
    }
    fn shows_what_lies_behind(&self, x: ExprId) -> bool {
        matches!(self.b.exprs[x].kind, ExprKind::Coerce(Coercion::VecToSlice | Coercion::Through, _))
    }
    fn lend_to_change(&mut self, e: ExprId) {
        let mut x = e;
        while let ExprKind::Field(y, _) = self.b.exprs[x].kind {
            x = y;
        }
        if self.below(x).is_some() { self.change(x) } else { self.hold_what_is_made(x, true) }
    }
    fn hold(&mut self, x: ExprId) {
        let mut at = x;
        while let Some(y) = self.below(at) {
            at = y;
        }
        self.hold_what_is_made(at, false);
    }
    fn hold_below(&mut self, x: ExprId) {
        if let Some(y) = self.below(x) {
            self.hold(y);
        }
    }
    fn comes_off_what_is_made(&self, x: ExprId) -> bool {
        let b = self.b;
        let mut at = x;
        while let ExprKind::Field(y, _) = b.exprs[at].kind {
            let opens = match b.exprs[y].ty.kind() {
                TyKind::Tuple(_) => true,
                TyKind::Adt(d, _) => !self.program.gives_back.contains_key(&d),
                _ => false,
            };
            if !opens {
                return false;
            }
            at = y;
        }
        at != x && self.is_made_in_every_way(at) && !dream_sema::resolve::is_copy(self.program, b.exprs[x].ty)
    }
    fn hold_what_is_made(&mut self, x: ExprId, changes: bool) {
        let b = self.b;
        let t = b.exprs[x].ty;
        if self.root.is_none() || matches!(t.kind(), TyKind::Int(_) | TyKind::Bool | TyKind::Char | TyKind::Float(_)) {
            return;
        }
        let is_made = matches!(b.exprs[x].kind, ExprKind::Array(_) | ExprKind::Coerce(Coercion::Boxed, _)) || self.is_made_in_every_way(x);
        if is_made && !self.stores_no_memory(t) {
            self.held.push((self.root, Held { value: x, is_last: self.is_last, changes, is_an_asked_text: false, is_an_asked_box: false }));
        }
    }
    fn is_made_in_every_way(&self, x: ExprId) -> bool {
        let b = self.b;
        let of_arms = |arms: dream_base::List<Arm>| b.arms[arms].iter().all(|a| self.is_handed_out(a.body));
        match b.exprs[x].kind {
            _ if b.exprs[x].ty == Ty::NEVER => true,
            ExprKind::Coerce(Coercion::NeverToAny, _) => true,
            ExprKind::If { then, els, .. } => els.is_some() && [then, els].into_iter().all(|x| self.is_handed_out(x)),
            ExprKind::Match { arms, .. } => of_arms(arms),
            ExprKind::Loop { id, body, .. } => {
                let mut every = true;
                crate::turns::within(b, body, &mut |y| every &= !matches!(b.exprs[y].kind, ExprKind::Break { id: of, value } if of == id && !self.is_handed_out(value)));
                every
            }
            ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } => true,
            ExprKind::Block { tail, .. } => tail.is_none() && never_ends(b, x) || tail.is_some() && self.is_handed_out(tail),
            ExprKind::ElseFail { block, .. } | ExprKind::ElseOption { block, .. } | ExprKind::ElseResult { block, .. } => never_ends(b, block) || self.is_handed_out(block),
            ExprKind::Catch { arms, .. } | ExprKind::CatchResult { arms, .. } => of_arms(arms),
            _ => self.is_made_there(x),
        }
    }
    fn is_handed_out(&self, x: ExprId) -> bool {
        let b = self.b;
        match b.exprs[x].kind {
            ExprKind::Local(_) => true,
            ExprKind::Field(..) => !dream_sema::resolve::is_copy(self.program, b.exprs[x].ty) && (root_local(b, x).is_some() || self.is_made_in_every_way(root_of_fields(b, x))),
            _ => self.is_made_in_every_way(x),
        }
    }
    fn stores_no_memory(&self, t: Ty) -> bool {
        self.lends_nothing(t, false) || t.has(flags::OPAQUE | flags::CLOSURE) || matches!(t.kind(), TyKind::Str | TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_) | TyKind::Ptr(_))
    }
    fn hold_until_the_end(&mut self) {
        if !self.info.plain {
            return;
        }
        let mut seen = BitSet::default();
        let all = std::mem::take(&mut self.held);
        let mut changed = BitSet::default();
        all.iter().filter(|h| h.1.changes).for_each(|h| _ = changed.insert(h.1.value.0 as usize));
        let mut loose = BitSet::default();
        if !all.is_empty() {
            let info = &self.info;
            for x in info.loose.keys().chain(info.loose_whole.keys()).chain(info.loose_in_branches.values().flat_map(|l| &l.1)) {
                self.ends_of(*x).into_iter().for_each(|x| _ = loose.insert(x.0 as usize));
            }
        }
        for (root, held) in all {
            let x = held.value;
            let held = Held { changes: changed.contains(x.0 as usize), ..held };
            let is_seen = self.info.raw.as_ref().is_some_and(|r| r.has(x));
            let mut ends = self.ends_of(x);
            ends.push(x);
            if !is_seen && !ends.iter().any(|x| loose.contains(x.0 as usize) || seen.contains(x.0 as usize)) {
                ends.iter().for_each(|x| _ = seen.insert(x.0 as usize));
                self.info.held.entry(root).or_default().push(held);
            }
        }
    }
    fn from_here(&mut self, root: ExprId, is_last: bool) -> bool {
        let outside = (std::mem::replace(&mut self.root, root), std::mem::take(&mut self.is_of_a_statement), std::mem::replace(&mut self.is_last, is_last));
        let text = self.expr(root);
        (self.root, self.is_of_a_statement, self.is_last) = outside;
        text
    }
    fn ends_after_the_block(&self, block: ExprId, stmts: dream_base::List<Stmt>, tail: ExprId) -> bool {
        let b = self.b;
        self.root.is_some() && (self.root != block || self.is_of_a_statement) && !b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Provide { service, .. } if matches!(service.kind(), TyKind::Service(d, _) if self.program.lang.get("Alloc") == Some(d)))) && !self.holds_no_view(b.exprs[tail].ty, &mut vec![])
    }
    fn hold_operands(&mut self, e: ExprId) {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Coerce(Coercion::StringToStr | Coercion::VecToSlice | Coercion::ArrayToSlice, x) | ExprKind::Slice { base: x, .. } | ExprKind::Len(x) => self.hold(x),
            ExprKind::Field(x, _) | ExprKind::Index(x, _) if dream_sema::resolve::is_copy(self.program, b.exprs[e].ty) => self.hold(x),
            ExprKind::Binary(_, _, x, y) => [x, y].into_iter().for_each(|x| self.hold(x)),
            ExprKind::Interp { parts, .. } => {
                for p in &b.interp[parts] {
                    if let InterpPart::Expr { value, .. } = p {
                        self.hold(*value);
                    }
                }
            }
            ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode == Mode::Read).for_each(|a| self.hold(a.value)),
            ExprKind::Is(x, Mode::Read, pat) if self.takes(pat) && self.comes_off_what_is_made(x) => {}
            ExprKind::Match { scrut: x, mode: Mode::Read, arms } if b.arms[arms].iter().any(|a| self.takes(a.pat)) && self.comes_off_what_is_made(x) => {}
            ExprKind::Is(x, Mode::Read, _) | ExprKind::Match { scrut: x, mode: Mode::Read, .. } | ExprKind::For { iter: x, mode: Mode::Read, .. } => self.hold_below(x),
            ExprKind::Is(x, Mode::Mut, _) | ExprKind::Match { scrut: x, mode: Mode::Mut, .. } | ExprKind::For { iter: x, mode: Mode::Mut, .. } => self.change(x),
            ExprKind::Assign { place: x, .. } | ExprKind::AssignOp { place: x, .. } => self.change(x),
            _ => {}
        }
        if let ExprKind::Call { args, .. } = b.exprs[e].kind {
            b.args[args].iter().filter(|a| a.mode == Mode::Mut).for_each(|a| self.lend_to_change(a.value));
        }
    }
    fn look_at_operands(&mut self, e: ExprId) {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Index(x, _) | ExprKind::Len(x) | ExprKind::Field(x, _) | ExprKind::Slice { base: x, .. } => self.note_lent(x),
            ExprKind::Binary(_, _, x, y) => [x, y].into_iter().for_each(|x| self.note_lent(x)),
            ExprKind::Interp { parts, .. } => {
                for p in &b.interp[parts] {
                    if let InterpPart::Expr { value, .. } = p {
                        self.note_lent(*value);
                    }
                }
            }
            ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode != Mode::Move).for_each(|a| self.note_lent(a.value)),
            ExprKind::For { iter: x, mode: Mode::Read, pat, .. } if !self.takes(pat) => self.note_lent(x),
            _ => {}
        }
        match b.exprs[e].kind {
            ExprKind::Assign { place: x, .. } | ExprKind::AssignOp { place: x, .. } | ExprKind::Match { scrut: x, mode: Mode::Mut, .. } | ExprKind::Is(x, Mode::Mut, _) => self.stir(x),
            ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode == Mode::Mut).for_each(|a| self.stir(a.value)),
            ExprKind::Return(x) if x.is_some() => self.leave(x),
            _ => {}
        }
        match b.exprs[e].kind {
            ExprKind::Index(x, _) | ExprKind::Len(x) => {
                self.look(x, true);
                if self.lends_nothing(b.exprs[e].ty, false) {
                    self.loosen(x, Until::After(e));
                }
            }
            ExprKind::Field(x, _) if self.is_buffer(b.exprs[x].ty) && matches!(b.exprs[e].ty.kind(), TyKind::Int(_)) => {
                self.look(x, true);
                self.loosen(x, Until::After(e));
            }
            ExprKind::Field(x, _) if self.looked.contains(e.0 as usize) || self.lends_nothing(b.exprs[e].ty, false) => {
                self.look(x, false);
                if self.lends_nothing(b.exprs[e].ty, false) {
                    self.loosen(x, Until::After(e));
                }
            }
            ExprKind::Slice { base: x, .. } => self.look(x, self.read.contains(e.0 as usize)),
            ExprKind::Is(_, _, pat) | ExprKind::For { pat, .. } if self.takes(pat) => {}
            ExprKind::Match { arms, .. } if b.arms[arms].iter().any(|a| self.takes(a.pat)) => {}
            ExprKind::Is(x, ..) | ExprKind::Assign { place: x, .. } | ExprKind::AssignOp { place: x, .. } => self.look(x, false),
            ExprKind::For { iter, pat, body, source: IterSource::Generator | IterSource::Next { .. }, mode, .. } if mode != Mode::Mut && self.is_made(iter) && (self.lends_nothing(b.pats[pat].ty, false) || self.lets_nothing_out(body)) => self.loosen_below(iter, Until::After(e)),
            ExprKind::Match { scrut: x, mode, .. } | ExprKind::For { iter: x, mode, .. } if mode != Mode::Move => {
                let copies = matches!((b.exprs[e].kind, b.exprs[x].ty.kind()), (ExprKind::For { .. }, TyKind::Slice(t) | TyKind::Adt(_, &[t])) if self.lends_nothing(t, false));
                self.look(x, copies && mode == Mode::Read);
                if copies || matches!(b.exprs[e].kind, ExprKind::For { body, source: IterSource::Slice | IterSource::Array, .. } if self.is_made(x) && self.lets_nothing_out(body)) {
                    self.loosen(x, Until::After(e));
                }
            }
            ExprKind::Binary(_, _, x, y) => {
                for x in [x, y] {
                    if self.stores_nothing(b.exprs[x].ty) && (self.gives_text(b.exprs[x].ty) || self.is_buffer(b.exprs[x].ty)) {
                        self.look(x, true);
                        self.loosen(x, Until::After(e));
                    }
                }
            }
            ExprKind::Interp { parts, .. } => {
                for p in &b.interp[parts] {
                    if let InterpPart::Expr { value, .. } = p {
                        self.look(*value, true);
                        self.loosen(*value, Until::After(e));
                    }
                }
            }
            ExprKind::Call { callee, args, fails, .. } => {
                let args = &b.args[args];
                let reads = self.only_reads(callee, args, fails, b.exprs[e].ty);
                let only_lent = reads || self.gives_nothing_back(callee, args, fails, b.exprs[e].ty);
                if only_lent {
                    for a in args.iter().filter(|a| a.mode != Mode::Mut) {
                        if self.is_used_up_by(callee, args, a) {
                            continue;
                        }
                        if only_shows(self.b, a) { self.loosen(a.value, Until::After(e)) } else { self.loosen_below(a.value, Until::After(e)) }
                    }
                } else {
                    let apart = self.lends_others(callee, args, fails);
                    for (i, a) in args.iter().enumerate().filter(|(_, a)| only_shows(self.b, a)) {
                        if !self.is_used_up_by(callee, args, a) && (i < 32 && apart >> i & 1 != 0 || self.is_only_lent(callee, a)) {
                            self.loosen(a.value, Until::After(e));
                        }
                    }
                }
                if let Callee::Value(f) = callee
                    && !self.gives_back_by_itself(b.exprs[f].ty)
                {
                    if self.lends_nothing(b.exprs[e].ty, false) && self.lends_nothing(fails, false) {
                        self.loosen(f, Until::After(e));
                    }
                    if matches!(b.exprs[f].kind, ExprKind::If { .. } | ExprKind::Match { .. }) { _ = self.info.lent.insert(f.0 as usize) } else { self.note_lent(f) }
                }
                let reads = reads || self.read.contains(e.0 as usize) && self.passes_on(callee, args, fails);
                for a in args.iter().filter(|a| a.mode != Mode::Move) {
                    let reads = reads || only_lent && a.mode == Mode::Read || self.is_a_name_only_lent(callee, a);
                    self.look(a.value, reads);
                }
            }
            ExprKind::Closure(c) => {
                for x in b.closures[c].captures.iter() {
                    if x.mode != Mode::Move && !self.gives_text(b.locals[x.local].ty) {
                        continue;
                    }
                    self.info.released.remove(x.local.0 as usize);
                    self.info.viewing.remove(x.local.0 as usize);
                }
                for x in b.closures[c].captures.iter().filter(|x| x.mode == Mode::Move) {
                    self.info.steady.remove(x.local.0 as usize);
                }
            }
            _ => {}
        }
    }
    fn keep_captures(&mut self, c: ClosureId) {
        for x in self.b.closures[c].captures.iter().filter(|x| x.mode == Mode::Mut) {
            self.info.pinned.insert(x.local.0 as usize);
        }
    }
    fn keep_arguments(&mut self, args: dream_base::List<Arg>) {
        for a in &self.b.args[args] {
            if a.mode == Mode::Mut {
                self.pin(a.value);
            }
            match strip(self.b, a.value) {
                ExprKind::Closure(c) => self.keep_captures(c),
                ExprKind::Local(l) => self.keep_named(l),
                ExprKind::Call { args, .. } => self.keep_arguments(args),
                _ => {}
            }
        }
    }
    fn keep_named(&mut self, l: LocalId) {
        if let Some(c) = self.named.iter().find(|n| n.0 == l) {
            self.keep_captures(c.1);
        }
    }
    fn lend(&mut self, mut e: ExprId) {
        loop {
            self.lent.insert(e.0 as usize);
            match self.b.exprs[e].kind {
                ExprKind::Coerce(Coercion::Closure, x) => e = x,
                _ => return,
            }
        }
    }
    fn name_closure(&mut self, pat: PatId, init: ExprId) {
        if let PatKind::Bind { local, sub } = self.b.pats[pat].kind
            && sub.is_none()
            && !self.b.locals[local].mutable
            && let ExprKind::Closure(c) = strip(self.b, init)
        {
            self.named.push((local, c));
            self.lend(init);
        }
    }
    fn expr(&mut self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => self.name(e, l),
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Const(..) | ExprKind::FnItem(..) => {}
            _ => return self.with_parts(e),
        }
        self.info.size += !self.unused.contains(e.0 as usize) as u32;
        false
    }
    #[inline(never)]
    fn with_parts(&mut self, e: ExprId) -> bool {
        if let ExprKind::If { cond, els, .. } = self.b.exprs[e].kind
            && self.is_left_out(cond)
        {
            return els.is_some() && self.expr(els);
        }
        let size = self.info.size;
        let text = self.visit(e);
        if self.unused.contains(e.0 as usize) {
            self.info.size = size;
        }
        if text {
            self.info.scratch.insert(e.0 as usize);
        }
        text
    }
    fn on_target(&self, e: ExprId) -> Option<bool> {
        let op = match self.b.exprs[e].kind {
            ExprKind::Unary(UnOp::Not, _, a) => return Some(!self.on_target(a)?),
            ExprKind::Intrinsic { op, .. } => op,
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => self.program.fns.get(&def)?.intrinsic?,
            _ => return None,
        };
        let is = crate::expr::on_target(op, self.target, self.card)?;
        self.asks_for_the_target.set(true);
        Some(is)
    }
    fn all_apart(&mut self, e: ExprId) {
        let outside = std::mem::replace(&mut self.root, ExprId::NONE);
        self.all(e);
        self.root = outside;
    }
    fn all(&mut self, e: ExprId) -> bool {
        let mut text = false;
        children(self.b, e, &mut |c| text |= self.expr(c));
        text
    }
    fn name(&mut self, e: ExprId, l: LocalId) {
        let (e, at) = (e.0 as usize, l.0 as usize);
        let local = &self.b.locals[l];
        let (read, looked) = (self.read.contains(e), self.looked.contains(e));
        if !self.stays.contains(e) {
            self.info.made_here.remove(at);
        }
        if !(if local.ty == Ty::STR { read } else { looked }) {
            self.info.released.remove(at);
        }
        if !read {
            self.info.viewing.remove(at);
        }
        if !looked && !self.left.contains(e) && local.kind != LocalKind::Param(Mode::Read) {
            self.info.steady.remove(at);
        }
        if !self.lent.contains(e) {
            self.info.kept.insert(at);
            self.keep_named(l);
        }
    }
    fn visit(&mut self, e: ExprId) -> bool {
        let b = self.b;
        self.info.size += 1;
        if let ExprKind::Call { jumps: true, .. } = b.exprs[e].kind {
            self.root = ExprId::NONE;
        }
        match b.exprs[e].kind {
            ExprKind::Coerce(Coercion::StrToString, x) => self.ends_of(x).into_iter().for_each(|x| _ = self.become_strings.insert(x.0 as usize)),
            ExprKind::Interp { scratch: false, .. } if self.root.is_some() && self.root != e && b.exprs[e].ty == Ty::STR && !self.become_strings.contains(e.0 as usize) => {
                self.loose_texts.push((self.root, Held { value: e, is_last: self.is_last, changes: false, is_an_asked_text: true, is_an_asked_box: false }));
            }
            _ => {}
        }
        self.hold_operands(e);
        self.look_at_operands(e);
        self.keep_buffers(e);
        if let ExprKind::If { cond, then, els } = b.exprs[e].kind
            && let Some(holds) = self.on_target(cond)
        {
            let unused = if holds { els } else { then };
            if unused.is_some() {
                self.unused.insert(unused.0 as usize);
            }
        }
        match b.exprs[e].kind {
            ExprKind::Block { stmts, tail } => {
                let (depth, owned, mut dies) = (self.provides.len(), self.owned.len(), e == self.last);
                for s in &b.stmts[stmts] {
                    if let StmtKind::Let { pat, init, .. } = s.kind
                        && init.is_some()
                    {
                        self.name_closure(pat, init);
                        self.replace(init);
                    }
                    if let StmtKind::Let { pat, init, els, mode: Mode::Move } = s.kind
                        && els.is_none()
                        && init.is_some()
                        && let (PatKind::Bind { local, sub: PatId::NONE }, ExprKind::Local(from)) = (b.pats[pat].kind, b.exprs[init].kind)
                    {
                        self.left.insert(init.0 as usize);
                        self.handed.push((from, local));
                    }
                    if let StmtKind::Let { pat, init, mode, .. } = s.kind
                        && init.is_some()
                        && mode != Mode::Move
                    {
                        if mode == Mode::Mut {
                            self.stir(init);
                            self.change(init);
                        }
                        if !self.takes(pat) {
                            self.look(init, false);
                            if mode == Mode::Read {
                                self.stays.insert(init.0 as usize);
                            }
                        }
                    }
                    let view = self.view_of(s);
                    if let Some((local, init)) = view {
                        if matches!(self.b.exprs[init].kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. }) {
                            self.loosen_branches(init, Until::EndOf(local));
                            let (mut found, mut within) = (vec![], vec![]);
                            self.branches(init, &mut found);
                            self.declared(init, &mut within);
                            for x in found {
                                if root_local(b, x).is_some_and(|l| !within.contains(&l)) {
                                    self.views(x, local);
                                }
                            }
                        }
                        self.views(init, local);
                    }
                    let (size, loops) = (self.info.size, self.info.loops);
                    stmt_children(s, &mut |e| {
                        let root = if matches!(s.kind, StmtKind::Defer(_)) { ExprId::NONE } else { e };
                        let outside = (std::mem::replace(&mut self.root, root), std::mem::replace(&mut self.is_of_a_statement, true), std::mem::replace(&mut self.is_last, dies));
                        self.expr(e);
                        (self.root, self.is_of_a_statement, self.is_last) = outside;
                    });
                    if let StmtKind::Assert { cond, .. } = s.kind
                        && holds(self.facts, cond, fact::HOLDS)
                    {
                        (self.info.size, self.info.loops) = (size, loops);
                    }
                    if let Some((local, _)) = view {
                        self.info.viewing.insert(local.0 as usize);
                        self.owned.push(local);
                        self.texts.push((local, ExprId::NONE));
                    }
                    self.own(s, &mut dies);
                    if let StmtKind::Provide { service, handler, .. } = s.kind {
                        self.info.pinned.insert(handler.0 as usize);
                        self.provided.push((self.provides.len(), handler));
                        self.provides.push((service, b.locals[handler].ty));
                    }
                }
                let text = tail.is_some() && (if self.ends_after_the_block(e, stmts, tail) { self.expr(tail) } else { self.from_here(tail, dies) }) && !holds_no_text(b.exprs[tail].ty);
                self.provides.truncate(depth);
                self.owned.truncate(owned);
                return text;
            }
            ExprKind::Comptime(x) => {
                let outside = std::mem::replace(&mut self.provides, while_compiling(self.program));
                let provided = std::mem::take(&mut self.provided);
                let root = std::mem::replace(&mut self.root, ExprId::NONE);
                let text = self.expr(x);
                (self.provides, self.provided, self.root) = (outside, provided, root);
                return text;
            }
            ExprKind::Closure(c) => {
                if !self.lent.contains(e.0 as usize) {
                    self.keep_captures(c);
                }
                let env = b.closures[c]
                    .needs
                    .iter()
                    .map(|n| {
                        let need = self.needs.iter().position(|x| x == n);
                        let src = match need {
                            Some(k) if !self.provides.iter().any(|p| p.0 == *n) => EnvSource::Need(k as u32),
                            _ => EnvSource::Local(self.provides.clone()),
                        };
                        (*n, src)
                    })
                    .collect();
                self.info.closure_env[c.0 as usize] = env;
                self.info.provides_for[c.0 as usize] = self.provider_of_the_alloc();
                self.hand_the_alloc_to(c);
                self.hand_outer_allocs_to(c);
                self.within.push((c, self.provides.len(), self.alloc_from_here()));
                self.info.given_within[c.0 as usize] = self.given;
                let given = &b.closures[c].given;
                let (depth, within) = (self.provides.len(), self.given);
                self.provided.extend(given.iter().enumerate().map(|(k, g)| (depth + k, g.1)));
                self.provides.extend(given.iter().zip(0..).map(|(g, k)| (g.0, Ty::new(TyKind::ConstInt(k)))));
                self.given = if given.is_empty() { within } else { given.len() as u32 };
                let outside = std::mem::replace(&mut self.root, ExprId::NONE);
                b.closures[c].copies.iter().for_each(|x| _ = self.expr(x.1));
                for &(pat, init) in b.closures[c].copies.iter().filter(|_| outside.is_some()) {
                    if let PatKind::Bind { local, .. } = b.pats[pat].kind
                        && !dream_sema::resolve::is_copy(self.program, b.exprs[init].ty)
                    {
                        self.info.copied_for_closures.entry(outside).or_default().push((init, local));
                    }
                }
                self.from_here(b.closures[c].body, false);
                self.root = outside;
                self.provides.truncate(depth);
                self.within.pop();
                self.given = within;
                return false;
            }
            ExprKind::Adt { fields, .. } => {
                for i in b.field_inits[fields].iter().filter(|i| i.mode == Mode::Mut) {
                    self.pin(i.value);
                    self.change(i.value);
                    self.replace(i.value);
                }
            }
            ExprKind::Coerce(Coercion::Behind, x) if !matches!(b.exprs[e].ty.kind(), TyKind::View(_)) => {
                self.pin(x);
                self.change(x);
            }
            ExprKind::Coerce(Coercion::ToMut, x) => {
                self.pin(x);
                self.change(x);
                self.replace(x);
            }
            ExprKind::Assign { place, .. } => self.replace(place),
            ExprKind::Match { scrut, mode: Mode::Mut, .. } | ExprKind::Is(scrut, Mode::Mut, _) => self.replace(scrut),
            ExprKind::Yield(_) => self.info.yields += 1,
            ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, args, .. } => b.expr_lists[args].iter().for_each(|a| {
                self.pin(*a);
                self.change(*a);
            }),
            ExprKind::Intrinsic { op: Intrinsic::Machine | Intrinsic::MachinePure, args, .. } => {
                if let ExprKind::Str(text) = b.exprs[b.expr_lists[args][0]].kind {
                    self.info.machine = dream_asm::Template::read(text.as_str()).map(|t| t.arch);
                }
            }
            ExprKind::Call { callee, args, jumps, .. } => {
                self.info.calls += 1;
                self.info.jumps += jumps as u32;
                if let Callee::Value(v) = callee {
                    self.lend(v);
                }
                b.args[args].iter().for_each(|a| self.lend(a.value));
                if b.exprs[e].ty.any(&mut |t| matches!(t.kind(), TyKind::MutRef(_))) {
                    b.args[args].iter().filter(|a| a.mode == Mode::Mut).for_each(|a| self.pin(a.value));
                }
                if let Callee::Fn { def, .. } = callee {
                    let sig = self.program.fns.get(&def);
                    if sig.is_some_and(|s| s.intrinsic.is_some_and(Intrinsic::is_address)) {
                        b.args[args].iter().for_each(|a| {
                            self.pin(a.value);
                            self.change(a.value);
                        });
                    }
                    if let Some(&Arg { value, mode: Mode::Move }) = b.args[args].first()
                        && let ExprKind::Local(l) = b.exprs[value].kind
                        && [self.lang.vec_free, self.lang.string_free].contains(&def)
                    {
                        self.info.freed.insert(l.0 as usize);
                    }
                    if def == self.lang.fmt_write
                        && let ExprKind::Interp { .. } = b.exprs[b.args[args][1].value].kind
                    {
                        self.info.size += 1;
                        let first = self.expr(b.args[args][0].value);
                        return self.all(b.args[args][1].value) || first;
                    }
                }
                let method = match callee {
                    Callee::Fn { def, .. } => def,
                    Callee::Trait { method, .. } | Callee::Service { method, .. } => method,
                    Callee::Value(_) => DefId::NONE,
                };
                if let Some(sig) = self.program.fns.get(&method) {
                    for (p, a) in sig.params.iter().zip(&b.args[args]) {
                        if a.mode == Mode::Mut && !matches!(p.ty.kind(), TyKind::Slice(_)) {
                            self.replace(a.value);
                        }
                    }
                }
                let keeps = self.program.fns.get(&method).is_some_and(|s| s.keeps);
                if keeps || matches!(b.exprs[e].ty.kind(), TyKind::Opaque(..)) && !self.lent.contains(e.0 as usize) {
                    self.keep_arguments(args);
                }
            }
            ExprKind::Loop { body, .. } => {
                self.info.turns.insert(body.0 as usize);
                self.info.loops += 1;
                self.all_apart(e);
                return false;
            }
            ExprKind::Quant { .. } => {
                self.info.loops += 1;
                self.all_apart(e);
                return false;
            }
            ExprKind::While { cond, body, .. } => {
                self.info.turns.insert(body.0 as usize);
                self.info.loops += 1;
                self.from_here(cond, false);
                self.from_here(body, false);
                return false;
            }
            ExprKind::For { iter, body, .. } => {
                self.lend(iter);
                self.info.turns.insert(body.0 as usize);
                self.info.loops += 1;
                self.from_here(body, false);
                return self.expr(iter);
            }
            ExprKind::Return(_) => self.info.returns += 1,
            ExprKind::Interp { scratch: true, .. } => {
                self.all(e);
                return true;
            }
            _ => {}
        }
        self.all(e)
    }
}
fn takes_in_turn(b: &Body, from: LocalId) -> bool {
    let is_from = |e: ExprId| matches!(b.exprs[e].kind, ExprKind::Local(l) if l == from);
    let mut walks = b.exprs.iter().filter_map(|x| match x.kind {
        ExprKind::For { iter, mode: Mode::Move, body, .. } if is_from(iter) => Some(body),
        _ => None,
    });
    let (Some(body), None) = (walks.next(), walks.next()) else { return false };
    fn yields_here(b: &Body, e: ExprId) -> bool {
        match b.exprs[e].kind {
            ExprKind::Yield(_) => true,
            ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. } | ExprKind::Closure(_) => false,
            _ => {
                let mut found = false;
                children(b, e, &mut |c| found |= yields_here(b, c));
                found
            }
        }
    }
    b.exprs.ids().filter(|e| is_from(*e)).count() == 1 && yields_here(b, body)
}
fn gives_one_a_turn(b: &Body) -> bool {
    let is_yield = |e: ExprId| matches!(b.exprs[e].kind, ExprKind::Yield(_));
    let at_its_end = |e: ExprId| match b.exprs[e].kind {
        ExprKind::Block { stmts, tail } => tail.is_some() && is_yield(tail) || b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Expr(x) if is_yield(x))),
        _ => is_yield(e),
    };
    let leaves = |k: &ExprKind| matches!(k, ExprKind::Break { .. } | ExprKind::Continue { .. } | ExprKind::Return(_));
    b.exprs.iter().all(|x| !leaves(&x.kind) && !matches!(x.kind, ExprKind::For { body, .. } if !at_its_end(body)))
}
pub fn holds_no_text(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never | TyKind::Tuple([]))
}
pub fn made_by(b: &Body, mut e: ExprId) -> ExprId {
    while let ExprKind::Coerce(c, x) = b.exprs[e].kind
        && c != Coercion::Closure
    {
        e = x;
    }
    e
}

pub fn strip(b: &Body, e: ExprId) -> ExprKind {
    match b.exprs[e].kind {
        ExprKind::Coerce(Coercion::Closure, x) => strip(b, x),
        k => k,
    }
}
