use crate::calls_any;
use crate::circles::{Circle, Known, Member, all_of, goes_up};
use crate::keys::Settled;
use crate::visit::children;
use dream_base::lock::Lock;
use dream_base::{BitSet, FxHashMap, FxHashSet, Hash128, Slots, StableHasher, Symbol, sym};
use dream_thir::reads::{Instead, Read, Reads, note, replay, separately, unrecorded};
use dream_thir::*;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

#[derive(Clone)]
pub struct Ids {
    pub vec: DefId,
    pub ghost: DefId,
    pub string: DefId,
    pub option: DefId,
    pub result: DefId,
    pub ordering: DefId,
    pub range: DefId,
    pub range_inclusive: DefId,
    pub eq: DefId,
    pub ord: DefId,
    pub iter: DefId,
    pub clone: DefId,
    pub alloc: DefId,
    pub confined: DefId,
    pub of_tasks: DefId,
    pub sorted: DefId,
    pub is_boundary: DefId,
    pub boxed: [DefId; 3],
    pub permutation: DefId,
    text: DefId,
    pub identical: DefId,
    pub system_memory: [DefId; 2],
    asked_cpu: DefId,
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct FnInfo {
    pub deterministic: bool,
    pub inline: bool,
    pub steps: bool,
    pub recursive: bool,
    pub heavy: bool,
    pub folded: bool,
    pub cost: u32,
    pub acts: bool,
    pub varies: bool,
    pub still: bool,
    pub steady_in_all: bool,
}

#[derive(Clone, Copy, Default)]
pub struct Effect {
    pub acts: Option<ExprId>,
    pub varies: bool,
}
impl Effect {
    fn note(&mut self, e: ExprId, acts: bool, varies: bool) {
        if acts && self.acts.is_none() {
            self.acts = Some(e);
        }
        self.varies |= acts || varies;
    }
}

#[derive(Default)]
pub struct Carrying {
    pub something: BitSet,
    pub nothing: BitSet,
}

pub struct Shared<'p> {
    before: Option<Before<'p>>,
    pub p: &'p Program,
    within: Option<Within<'p>>,
    pub ids: Ids,
    infos: Slots<Info>,
    pub(crate) circles: Slots<Arc<Circle>>,
    called: Slots<(Box<[DefId]>, Reads)>,
    families: Slots<Family>,
    pub given_up: Mutex<FxHashSet<DefId>>,
    demands: Arc<Slots<bool>>,
    own: Arc<Slots<(Own, Reads)>>,
    pub conditions: Arc<OnceLock<FxHashMap<(Intrinsic, i128), DefId>>>,
    shared: Arc<Mutex<FxHashMap<Ty, bool>>>,
    pub lawful: Mutex<FxHashMap<DefId, crate::law::Answer>>,
    pub terminates: Mutex<FxHashMap<DefId, crate::law::Answer>>,
    pub terminates_in_any_order: Mutex<FxHashMap<DefId, crate::law::Answer>>,
    pub certifies: bool,
    pub total: Mutex<FxHashMap<DefId, crate::law::Answer>>,
    pub total_in_any_order: Mutex<FxHashMap<DefId, crate::law::Answer>>,
    pub in_any_order: Mutex<FxHashMap<DefId, crate::law::Answer>>,
    pub any_invariant: bool,
    pub carrying: Arc<Lock<Carrying>>,
    pub any_ghost: bool,
    pub lending: Arc<Mutex<FxHashMap<DefId, bool>>>,
    pub handing_out: Arc<Mutex<FxHashMap<DefId, FxHashSet<DefId>>>>,
    pub of_modules: Arc<OnceLock<FxHashMap<DefId, Vec<DefId>>>>,
    pub staying: Mutex<FxHashMap<DefId, bool>>,
    pub std_modules: Arc<OnceLock<Vec<DefId>>>,
    pub values: Arc<OnceLock<dream_lower::Values>>,
    pub tables: Arc<Slots<(Option<Arc<crate::tables::Table>>, Reads)>>,
    runs: RwLock<FxHashMap<(DefId, bool), Arc<[DefId]>>>,
}

#[derive(Clone, Copy)]
pub struct Source<'p> {
    pub def: DefId,
    pub body: &'p Body,
    pub targs: Tys,
    pub requires: bool,
    pub skip: usize,
    pub own_words: bool,
}

const INLINE_LIMIT: usize = 160;
const HEAVY: usize = 40;
const DEEP: u32 = 200;
const MOST_TYPES: usize = 200;

type Family = (Arc<[DefId]>, Arc<[Read]>);

struct Info {
    known: FnInfo,
    reads: Reads,
    around: Arc<[Read]>,
    rests: bool,
    is_split: bool,
}

pub struct Summary {
    pub world: u32,
    pub def: DefId,
    pub info: FnInfo,
    pub reads: Reads,
    pub around: Arc<[Read]>,
}

pub const WIDE: u32 = 0;

#[derive(Clone)]
pub struct Before<'p> {
    pub summaries: &'p [Summary],
    pub touched: Arc<FxHashSet<u32>>,
    pub circles: &'p [Known],
    pub untied: Arc<FxHashSet<u32>>,
    pub settled: Option<&'p Settled>,
}
impl<'p> Before<'p> {
    fn info(&self, world: u32, d: DefId) -> Option<&'p Summary> {
        let i = self.summaries.binary_search_by_key(&(world, d), |s| (s.world, s.def)).ok()?;
        (!self.touched.contains(&(i as u32))).then(|| &self.summaries[i])
    }
    fn circle(&self, world: u32, d: DefId) -> Option<&'p Arc<Circle>> {
        let i = self.circles.binary_search_by_key(&(world, d), |k| (k.world, k.def)).ok()?;
        (!self.untied.contains(&(i as u32))).then(|| &self.circles[i].circle)
    }
}

struct Within<'p> {
    wide: &'p Shared<'p>,
    number: u32,
    met: BitSet,
    split: FxHashSet<Read>,
}

pub struct Several<'p> {
    pub wide: &'p Shared<'p>,
    pub narrow: Vec<Shared<'p>>,
    of_home: Vec<u32>,
}
impl<'p> Several<'p> {
    pub fn around(wide: &'p Shared<'p>) -> Several<'p> {
        let p = wide.p;
        if p.homes.is_empty() {
            return Several { wide, narrow: vec![], of_home: vec![] };
        }
        let members = p.worlds.members();
        let mut giving = BitSet::new(members);
        let invariants: FxHashSet<_> = p.with_invariant().map(|d| p.home_of(d)).collect();
        let ghosts: FxHashSet<_> = p.with_ghosts().map(|d| p.home_of(d)).collect();
        invariants.iter().chain(&ghosts).flatten().for_each(|m| _ = giving.insert(*m as usize));
        let first = if p.std_is_built_in { p.library.impls } else { 0 };
        let homes: Vec<(DefId, u32)> = p.impls.iter_from(first).filter(|i| i.1.of != ImplOf::Inherent).filter_map(|(d, _)| Some((*d, p.home_of(*d)?))).collect();
        homes.iter().for_each(|i| _ = giving.insert(i.1 as usize));
        let homes: FxHashMap<DefId, u32> = homes.into_iter().collect();
        let of_traits: Vec<(DefId, BitSet)> = p.impls_of_trait.iter().map(|(t, all)| {
            let mut from = BitSet::new(members);
            all.iter().filter_map(|i| homes.get(i)).for_each(|m| _ = from.insert(*m as usize));
            (*t, from)
        }).collect();
        p.worlds.of_std.values().for_each(|m| _ = giving.remove(*m as usize));
        let mut found: FxHashMap<Vec<u64>, u32> = FxHashMap::default();
        found.insert(giving.words.clone(), WIDE);
        let mut narrow = vec![];
        let of_home = (0..members).map(|m| {
            if p.worlds.is_of_std(m as u32) {
                return WIDE;
            }
            let mut met = p.worlds.met_by(m).clone();
            met.words.iter_mut().zip(&giving.words).for_each(|(a, b)| *a &= b);
            let next = found.len() as u32;
            *found.entry(met.words.clone()).or_insert_with(|| {
                p.worlds.of_std.values().for_each(|m| _ = met.insert(*m as usize));
                let has = |rare: &FxHashSet<Option<u32>>| rare.iter().any(|m| m.is_none_or(|m| met.contains(m as usize)));
                let rare = (has(&invariants), has(&ghosts));
                let split = of_traits.iter().filter(|(_, from)| from.iter().any(|m| !met.contains(m))).map(|(t, _)| Read::around(*t)).collect();
                narrow.push(Shared::within(wide, Within { wide, number: next, met, split }, rare));
                next
            })
        }).collect();
        Several { wide, narrow, of_home }
    }
    pub fn number_of(&self, d: DefId) -> u32 {
        if self.narrow.is_empty() { WIDE } else { self.wide.p.home_of(d).map_or(WIDE, |m| self.of_home[m as usize]) }
    }
    pub fn numbered(&self, world: u32) -> &Shared<'p> {
        if world == WIDE { self.wide } else { &self.narrow[world as usize - 1] }
    }
    pub fn of(&self, d: DefId) -> &Shared<'p> {
        self.numbered(self.number_of(d))
    }
    pub fn all(&self) -> impl Iterator<Item = &Shared<'p>> {
        std::iter::once(self.wide).chain(&self.narrow)
    }
    pub fn shape(&self) -> Vec<(Vec<u64>, bool, bool)> {
        self.all().map(|sh| (sh.within.as_ref().map_or_else(Vec::new, |w| w.met.words.to_vec()), sh.any_invariant, sh.any_ghost)).collect()
    }
    pub fn summaries(&self) -> Vec<Summary> {
        let of = |(world, sh): (u32, &Shared<'p>)| sh.infos.iter().filter(|(_, i)| i.rests).map(|(d, i)| Summary { world, def: DefId(d as u32), info: i.known, reads: i.reads.clone(), around: i.around.clone() }).collect::<Vec<_>>();
        (0..).zip(self.all()).flat_map(of).collect()
    }
    pub fn circles(&self) -> Vec<Known> {
        let of = |(world, sh): (u32, &Shared<'p>)| sh.circles.iter().filter(|(_, c)| !c.rests_on_nothing()).map(|(d, c)| Known { world, def: DefId(d as u32), circle: c.clone() }).collect::<Vec<_>>();
        (0..).zip(self.all()).flat_map(of).collect()
    }
}

impl<'p> Shared<'p> {
    pub fn after(p: &'p Program, before: Before<'p>, any: Option<(bool, bool)>) -> Shared<'p> {
        Shared { before: Some(before), ..Shared::with(p, any.unwrap_or_else(|| Shared::any(p))) }
    }
    fn any(p: &Program) -> (bool, bool) {
        (p.with_invariant().next().is_some(), p.with_ghosts().next().is_some())
    }
    fn within(wide: &'p Shared<'p>, within: Within<'p>, (any_invariant, any_ghost): (bool, bool)) -> Shared<'p> {
        let empty = Shared::empty(wide.p, wide.ids.clone());
        Shared { within: Some(within), any_invariant, any_ghost, certifies: wide.certifies, demands: wide.demands.clone(), own: wide.own.clone(), shared: wide.shared.clone(), conditions: wide.conditions.clone(), std_modules: wide.std_modules.clone(), carrying: wide.carrying.clone(), lending: wide.lending.clone(), handing_out: wide.handing_out.clone(), of_modules: wide.of_modules.clone(), values: wide.values.clone(), tables: wide.tables.clone(), before: wide.before.clone(), ..empty }
    }
    pub fn new(p: &'p Program) -> Shared<'p> {
        Shared::with(p, Shared::any(p))
    }
    pub fn that_certifies(p: &'p Program, certifies: bool) -> Shared<'p> {
        Shared { certifies, ..Shared::new(p) }
    }
    fn with(p: &'p Program, (any_invariant, any_ghost): (bool, bool)) -> Shared<'p> {
        let id = |s: Symbol| p.lang.items.get(&s).copied().unwrap_or(DefId::NONE);
        let ids = Ids {
            vec: id(sym::VEC),
            ghost: id(sym::GHOST),
            string: id(sym::STRING),
            option: id(sym::OPTION),
            result: id(sym::RESULT_TYPE),
            ordering: id(sym::ORDERING),
            range: id(Symbol::intern("Range")),
            range_inclusive: id(Symbol::intern("RangeInclusive")),
            eq: id(sym::EQ),
            ord: id(sym::ORD),
            iter: id(sym::ITER),
            clone: id(Symbol::intern("Clone")),
            alloc: id(sym::ALLOC),
            confined: id(Symbol::intern("Confined")),
            of_tasks: id(Symbol::intern("OfTasks")),
            sorted: id(sym::SORTED),
            is_boundary: id(Symbol::intern("str.is_boundary")),
            boxed: ["Box.contents", "Box.unbox", "Box.new"].map(|n| id(Symbol::intern(n))),
            permutation: id(sym::PERMUTATION),
            text: id(Symbol::intern("Fmt")),
            identical: id(Symbol::intern("identical")),
            asked_cpu: id(Symbol::intern("asked_cpu")),
            system_memory: ["rt.map_memory", "rt.unmap_memory"].map(|n| id(Symbol::intern(n))),
        };
        Shared { any_invariant, any_ghost, ..Shared::empty(p, ids) }
    }
    fn empty(p: &'p Program, ids: Ids) -> Shared<'p> {
        Shared { p, within: None, any_invariant: false, any_ghost: false, carrying: Arc::new(Lock::new(Carrying::default())), lending: Arc::default(), handing_out: Arc::default(), of_modules: Arc::default(), staying: Mutex::default(), std_modules: Arc::default(), values: Arc::default(), tables: Arc::new(Slots::new(p.defs.len())), runs: RwLock::default(), ids, infos: Slots::new(p.defs.len()), circles: Slots::new(p.defs.len()), called: Slots::new(p.defs.len()), families: Slots::new(p.defs.len()), given_up: Mutex::default(), demands: Arc::new(Slots::new(p.defs.len())), own: Arc::new(Slots::new(p.defs.len())), shared: Arc::default(), lawful: Mutex::default(), terminates: Mutex::default(), terminates_in_any_order: Mutex::default(), certifies: false, total: Mutex::default(), total_in_any_order: Mutex::default(), in_any_order: Mutex::default(), conditions: Arc::default(), before: None }
    }
    pub fn settled(&self) -> Option<&'p Settled> {
        self.before.as_ref().and_then(|b| b.settled)
    }
    pub fn is_std(&self, d: DefId) -> bool {
        self.p.is_std(d)
    }

    pub fn info(&self, d: DefId) -> FnInfo {
        self.p.changeable.note_summary(d);
        let (known, around) = self.known(d);
        if around.binary_search(&Read::unread()).is_ok() {
            note(Read::unread());
        }
        if self.p.std_is_built_in && self.is_std(d) && self.rests(d) {
            note(Read::summary(d));
        }
        known
    }
    fn known(&self, d: DefId) -> (FnInfo, &Arc<[Read]>) {
        if let Some(i) = self.known_already(d) {
            return i;
        }
        if self.circle(d).height > DEEP {
            self.ask_from_below(d);
        }
        self.work_out(d)
    }
    fn known_already(&self, d: DefId) -> Option<(FnInfo, &Arc<[Read]>)> {
        if let Some(i) = self.infos.get(d.0 as usize) {
            return Some((i.known, &i.around));
        }
        let before = self.before.as_ref().and_then(|b| b.info(self.number(), d))?;
        Some((before.info, &before.around))
    }
    fn work_out(&self, d: DefId) -> (FnInfo, &Arc<[Read]>) {
        let as_in_wide = self.within.as_ref().and_then(|w| {
            let (known, around) = w.wide.known(d);
            (!self.is_split(around)).then_some((known, around))
        });
        let new = match as_in_wide {
            Some((known, around)) => Info { known, reads: Reads::default(), around: around.clone(), rests: false, is_split: false },
            None => {
                let mut around = vec![];
                let (known, reads) = separately(|| self.compute(d, &mut around));
                let own = reads.iter().copied().filter(goes_up).collect();
                let rests = !reads.is_empty() || !self.circle(d).rests_on_nothing();
                Info { known, reads, around: all_of(own, around.into_iter()), rests, is_split: self.within.is_some() }
            }
        };
        let i = self.infos.get_or_init(d.0 as usize, || new);
        (i.known, &i.around)
    }
    fn rests(&self, d: DefId) -> bool {
        match (self.infos.get(d.0 as usize), &self.within) {
            (Some(i), Some(w)) if !i.is_split => w.wide.rests(d),
            (Some(i), _) => i.rests,
            (None, _) => true,
        }
    }
    fn ask_from_below(&self, d: DefId) {
        let mut seen = FxHashSet::default();
        let mut open = vec![(d, false)];
        while let Some((d, is_ready)) = open.pop() {
            if is_ready {
                self.work_out(d);
                continue;
            }
            if self.known_already(d).is_some() || !seen.insert(d) {
                continue;
            }
            open.push((d, true));
            let m = self.circle(d).member(d);
            if !m.doing.unsteady && !m.comes_back {
                open.extend(unrecorded(Instead::AskedAnewEachTime, || self.own_doing(d).1).iter().filter_map(|n| if let Next::Goes(to) | Next::Ends(to) = n { Some((*to, false)) } else { None }));
            }
        }
    }
    fn number(&self) -> u32 {
        self.within.as_ref().map_or(WIDE, |w| w.number)
    }
    pub(crate) fn is_split(&self, around: &[Read]) -> bool {
        self.within.as_ref().is_some_and(|w| !w.split.is_empty() && around.iter().any(|r| w.split.contains(r)))
    }
    pub(crate) fn circle_before(&self, d: DefId) -> Option<&Arc<Circle>> {
        self.before.as_ref()?.circle(self.number(), d)
    }
    pub(crate) fn circle_in_the_wide(&self, d: DefId) -> Option<&Arc<Circle>> {
        Some(self.within.as_ref()?.wide.circle(d))
    }
    pub fn as_wide_as_possible(&'p self, d: DefId) -> &'p Shared<'p> {
        let Some(w) = &self.within else { return self };
        self.known(d);
        let is_split = self.infos.get(d.0 as usize).is_none_or(|i| i.is_split);
        if is_split { self } else { w.wide }
    }
    pub fn meets(&self, i: DefId) -> bool {
        self.within.as_ref().is_none_or(|w| self.p.home_of(i).is_none_or(|m| w.met.contains(m as usize)))
    }
    fn compute<'a>(&'a self, d: DefId, around: &mut Vec<&'a Arc<[Read]>>) -> FnInfo {
        let Some(sig) = self.p.fns.get(&d) else { return FnInfo::default() };
        if let Some(op) = sig.intrinsic {
            let touch = touch(op);
            return FnInfo { deterministic: steady(op), acts: touch == Touch::Acts, varies: matches!(touch, Touch::Acts | Touch::Varies), still: !changes_contents(op), ..FnInfo::default() };
        }
        let others_are_steady = self.others_are_steady(d);
        let Some(b) = self.p.body(d) else { return FnInfo { steady_in_all: others_are_steady, ..FnInfo::default() } };
        let circle = self.circle(d);
        around.push(&circle.around);
        let Member { doing, comes_back, .. } = *circle.member(d);
        let shape = sig.needs.is_empty()
            && sig.generator.is_none()
            && !sig.ret.has(flags::OPAQUE)
            && sig.params.iter().all(|p| p.mode != Mode::Mut && !p.ty.any(&mut |t| matches!(t.kind(), TyKind::Fn(_) | TyKind::MutRef(_) | TyKind::Closure(..) | TyKind::Opaque(..))))
            && !sig.generics.params.iter().any(|g| matches!(g.kind, GenericKind::Implicit(_)));
        let deterministic = shape && !doing.unsteady;
        let inline = deterministic && sig.ret != Ty::NEVER && self.shows_what_is_made_early(b, around) && d != self.ids.boxed[0] && !self.p.laws.contains_key(&d) && b.value.0.is_some() && (sig.flavor == FnFlavor::Ghost || b.exprs.len() <= INLINE_LIMIT) && sig.fails.is_empty() && simple(b, b.value.0) && !(!self.is_std(d) && self.compares(d) && self.compares_without_end(d));
        let cost = if inline && !comes_back { self.cost(b, around) } else { 0 };
        let folded = sig.folded && sig.flavor == FnFlavor::Ghost;
        let heavy = !folded && cost > HEAVY && self.comparison_impl(d).is_none();
        let acts = doing.acts || doing.shared && doing.writes;
        let steps = inline && sig.flavor != FnFlavor::Ghost && b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. } | StmtKind::Expr(_)));
        FnInfo { deterministic, inline, steps, recursive: comes_back, heavy, folded, cost: if steps { 0 } else if heavy || folded { 1 } else { cost as u32 }, acts, varies: acts || doing.varies || doing.shared && doing.reads, still: !doing.stirs, steady_in_all: others_are_steady && deterministic }
    }
    fn others_are_steady(&self, method: DefId) -> bool {
        let trait_ = self.p.defs[method].parent;
        self.p.traits.contains_key(&trait_) && ![self.ids.eq, self.ids.ord].contains(&trait_) && self.in_all_impls(method, true).iter().all(|d| *d == method || self.info(*d).deterministic)
    }
    fn shows_what_is_made_early<'a>(&'a self, b: &Body, around: &mut Vec<&'a Arc<[Read]>>) -> bool {
        done_while_compiling(b).into_iter().all(|e| match b.exprs[e].kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } | ExprKind::FnItem(def, _) => {
                let circle = self.circle(def);
                around.push(&circle.around);
                if !circle.rests_on_nothing() {
                    note(Read::summary(def));
                }
                !circle.member(def).doing.unsteady
            }
            ExprKind::Call { .. } => false,
            ExprKind::Intrinsic { op, .. } => steady(op),
            _ => true,
        })
    }
    fn cost<'a>(&'a self, b: &Body, around: &mut Vec<&'a Arc<[Read]>>) -> usize {
        let mut cost = b.exprs.len();
        for e in &b.exprs.raw {
            if let ExprKind::Call { callee: Callee::Fn { def, .. }, .. } = e.kind {
                around.push(self.known(def).1);
                cost += self.info(def).cost as usize;
            }
        }
        cost
    }

    fn writes_text(&self, d: DefId) -> bool {
        let of_text = self.p.impls.get(&self.p.defs[d].parent).is_some_and(|i| matches!(i.of, ImplOf::Inherent) && i.ty.as_adt().is_some_and(|(t, _)| t == self.ids.text));
        of_text && self.p.fns.get(&d).is_some_and(|s| s.generics.params.is_empty())
    }
    pub fn is_alloc(&self, service: Ty) -> bool {
        matches!(service.kind(), TyKind::Service(d, _) if d == self.ids.alloc)
    }
    fn is_shared(&self, t: Ty) -> bool {
        fn holds(sh: &Shared, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
            t.any(&mut |x| match x.kind() {
                TyKind::Adt(d, _) if d == sh.ids.confined || d == sh.ids.of_tasks || sh.p.is_handle(d) => true,
                TyKind::Adt(d, args) if seen.insert(x) => {
                    seen.len() > MOST_TYPES + 4 * sh.p.adts.len() || sh.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| holds(sh, f.ty.subst(args), seen)))
                }
                _ => false,
            })
        }
        if let Some(known) = self.shared.lock().unwrap().get(&t) {
            return *known;
        }
        let found = holds(self, t, &mut FxHashSet::default());
        self.shared.lock().unwrap().insert(t, found);
        found
    }
    pub fn effect(&self, b: &Body, e: ExprId) -> Effect {
        let mut found = Effect::default();
        self.effects(b, e, &mut found);
        found
    }
    pub fn asserts_within(b: &Body, e: ExprId) -> bool {
        let mut found = match b.exprs[e].kind {
            ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::Expect(_))),
            ExprKind::Closure(c) => Self::asserts_within(b, b.closures[c].body),
            _ => false,
        };
        children(b, e, &mut |c| found = found || Self::asserts_within(b, c));
        found
    }
    fn effects(&self, b: &Body, e: ExprId, out: &mut Effect) {
        match b.exprs[e].kind {
            ExprKind::Comptime(_) => return,
            ExprKind::Call { callee, args, .. } => {
                match callee {
                    Callee::Fn { def, .. } => out.note(e, self.info(def).acts, self.info(def).varies),
                    Callee::Trait { method, args, .. } => {
                        let all: Vec<FnInfo> = self.may_run(method, args).iter().map(|d| self.info(*d)).collect();
                        out.note(e, all.len() == 1 && all[0].acts, all.iter().any(|i| i.varies));
                    }
                    Callee::Service { service, .. } => out.note(e, false, !self.is_alloc(service)),
                    Callee::Value(f) => self.effects_of_running(b, f, out),
                }
                for a in &b.args[args] {
                    if matches!(b.exprs[a.value].ty.kind(), TyKind::Fn(_) | TyKind::Closure(..)) {
                        self.effects_of_running(b, a.value, out);
                    }
                }
            }
            ExprKind::Intrinsic { op, .. } => out.note(e, touch(op) == Touch::Acts, touch(op) == Touch::Varies),
            _ => {}
        }
        implied(self.p, b, e, &mut |callee| {
            out.note(e, false, self.run_by(callee).iter().any(|d| self.info(*d).varies));
        });
        children(b, e, &mut |c| self.effects(b, c, out));
    }
    fn effects_of_running(&self, b: &Body, f: ExprId, out: &mut Effect) {
        match (b.exprs[f].kind, b.exprs[f].ty.kind()) {
            (ExprKind::Closure(_), _) => {}
            (ExprKind::FnItem(def, _), _) => {
                let info = self.info(def);
                out.note(f, info.acts, info.varies)
            }
            (ExprKind::Local(_), TyKind::Closure(_, c, _)) if (c as usize) < b.closures.len() => {
                let inside = self.effect(b, b.closures[ClosureId(c)].body);
                out.note(f, inside.acts.is_some(), inside.varies)
            }
            _ => out.note(f, false, true),
        }
    }

    pub fn demands(&self, d: DefId) -> bool {
        *self.demands.get_or_init(d.0 as usize, || self.contracts(d, &[]).iter().any(|s| !s.body.requires.is_empty()))
    }
    pub fn speaks_of_parts(&self, b: &Body) -> bool {
        b.exprs.raw.iter().any(|e| match e.kind {
            ExprKind::Index(..) | ExprKind::Slice { .. } | ExprKind::Call { .. } => true,
            ExprKind::Binary(op, ..) => matches!(op, BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr),
            _ => false,
        })
    }
    fn is_mere_data(&self, d: DefId, b: &Body) -> bool {
        self.p.defs[d].kind == DefKind::Const && b.is_written_out() && !self.touches_invariants(b)
    }
    pub fn may_owe_proof(&self, d: DefId) -> bool {
        self.p.body(d).is_some_and(|b| !self.is_mere_data(d, b))
    }
    pub fn owes_proof(&self, d: DefId) -> bool {
        let Some(b) = self.p.body(d) else { return false };
        if self.p.fns.get(&d).is_none_or(|s| s.flavor != FnFlavor::Normal) {
            return !self.is_mere_data(d, b);
        }
        let promises = || !self.contracts(d, &[]).is_empty();
        let states = |s: &Stmt| match s.kind {
            StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::Ghost(_) => true,
            StmtKind::Provide { service, .. } => self.p.service_promises(service),
            _ => false,
        };
        b.stmts.raw.iter().any(states)
            || b.exprs.raw.iter().any(|e| match e.kind {
                ExprKind::Call { callee: Callee::Fn { def: d, .. } | Callee::Trait { method: d, .. } | Callee::Service { method: d, .. }, .. } => self.demands(d) && !self.p.sig(d).checked,
                ExprKind::FnItem(d, _) => self.demands(d) || model_of(e.ty).is_some_and(|m| !self.contracts(m, &[]).is_empty()),
                ExprKind::Call { callee: Callee::Value(f), .. } => model_of(b.exprs[f].ty).is_some_and(|m| self.demands(m)),
                ExprKind::Loop { invariants, decreases, .. } | ExprKind::While { invariants, decreases, .. } => !b.expr_lists[invariants].is_empty() || !b.expr_lists[decreases].is_empty(),
                ExprKind::For { invariants, .. } => !b.expr_lists[invariants].is_empty(),
                _ => false,
            })
            || promises()
            || !self.speaks_for_memory(d) && (self.promises_about_memory(d).is_some() || calls_any(b, |d| self.relies_on_memory(d)))
            || self.touches_invariants(b)
    }
    pub fn touches_invariants(&self, b: &Body) -> bool {
        self.may_carry(b.exprs.raw.iter().map(|e| e.ty).chain(b.locals.iter().map(|l| l.ty)))
    }

    pub fn contracts(&self, def: DefId, targs: Tys) -> Vec<Source<'p>> {
        let mut out = vec![];
        let states = |d: DefId| if self.p.fns.get(&d).is_none_or(|s| s.has_contracts) { self.p.contract(d) } else { None };
        let own = states(def).filter(|b| !b.requires.is_empty() || !b.ensures.is_empty());
        if let Some(body) = own {
            out.push(Source { def, body, targs, requires: true, skip: 0, own_words: false });
        }
        if let Some((t, args)) = self.p.promised(def, targs)
            && let Some(body) = states(t).filter(|b| !b.requires.is_empty() || !b.ensures.is_empty())
        {
            let receivers = |d: DefId| self.p.fns[&d].has_self as usize;
            out.push(Source { def: t, body, targs: args, requires: own.is_none_or(|b| b.requires.is_empty()), skip: receivers(def) - receivers(t), own_words: false });
        }
        out
    }
    pub fn compares_steadily(&self, t: Ty) -> bool {
        let mut steady = true;
        compared(self.p, t, &[BY_EQ, BY_ORD], &mut |callee| {
            if let Callee::Trait { method, args, .. } = callee {
                steady = steady && self.may_run(method, args).iter().all(|d| self.info(*d).deterministic);
            }
        });
        steady
    }
    pub fn comparison_impl(&self, def: DefId) -> Option<(DefId, &'p Impl)> {
        let im = self.p.impls.get(&self.p.defs[def].parent)?;
        let named = self.is_std(def) || matches!(self.p.defs[def].name.as_str(), "eq" | "cmp");
        if let (ImplOf::Trait(t), true) = (im.of, named) { Some((t.def, im)) } else { None }
    }
    pub fn may_vary(&self, method: DefId, args: Tys) -> bool {
        self.may_run(method, args).iter().any(|d| self.info(*d).varies)
    }
    pub fn may_run(&self, method: DefId, args: Tys) -> Arc<[DefId]> {
        let trait_ = self.p.defs[method].parent;
        if !args[0].has(flags::PARAM)
            && let Some((def, _)) = dream_sema::resolve::resolve_method(self.p, method, args)
        {
            return Arc::new([def]);
        }
        if [self.ids.eq, self.ids.ord].contains(&trait_) {
            return Arc::new([]);
        }
        let any = !matches!(args[0].kind(), TyKind::Param(..) | TyKind::Assoc { .. }) || !dream_sema::resolve::is_operator(self.p, trait_);
        self.in_all_impls(method, any)
    }
    fn in_all_impls(&self, method: DefId, any: bool) -> Arc<[DefId]> {
        let trait_ = self.p.defs[method].parent;
        note(Read::around(trait_));
        if let Some(known) = self.runs.read().unwrap().get(&(method, any)) {
            return known.clone();
        }
        let name = self.p.defs[method].name;
        let runs = |i: &&DefId| self.meets(**i) && (any || dream_sema::resolve::asks_more(self.p, **i).is_none());
        let mut all: Vec<DefId> = self.p.impls_of_trait.get(&trait_).into_iter().flatten().filter(runs).filter_map(|i| self.p.impls[i].methods.get(&name).copied()).collect();
        all.extend(self.p.fns.get(&method).filter(|s| s.has_body).map(|_| method));
        self.runs.write().unwrap().entry((method, any)).or_insert_with(|| all.into()).clone()
    }
    pub(crate) fn run_by(&self, callee: Callee) -> Arc<[DefId]> {
        match callee {
            Callee::Fn { def, .. } => Arc::new([def]),
            Callee::Trait { method, args, .. } => self.may_run(method, args),
            _ => Arc::new([]),
        }
    }
    pub fn called_at(&self, b: &Body, e: ExprId) -> Vec<DefId> {
        let mut out = if let ExprKind::Call { callee, .. } = b.exprs[e].kind { self.run_by(callee).to_vec() } else { vec![] };
        implied(self.p, b, e, &mut |callee| out.extend_from_slice(&self.run_by(callee)));
        out
    }
    pub fn is_ghost(&self, d: DefId) -> bool {
        self.p.fns.get(&d).is_some_and(|s| s.flavor == FnFlavor::Ghost)
    }
    pub fn called(&self, d: DefId) -> &[DefId] {
        let (all, reads) = self.called.get_or_init(d.0 as usize, || {
            separately(|| {
                let mut met = FxHashSet::default();
                let mut all: Vec<DefId> = self.p.body(d).map_or(vec![], |b| b.exprs.ids().flat_map(|e| self.called_at(b, e)).collect());
                all.retain(|x| met.insert(*x));
                all.into()
            })
        });
        replay(reads);
        all
    }
    fn compares_without_end(&self, d: DefId) -> bool {
        let mut calls: FxHashMap<DefId, Vec<(ExprId, Vec<DefId>)>> = FxHashMap::default();
        let mut todo = vec![d];
        while let Some(x) = todo.pop() {
            if self.is_std(x) || calls.contains_key(&x) {
                continue;
            }
            let Some(b) = self.p.body(x) else { continue };
            let made: Vec<(ExprId, Vec<DefId>)> = b.exprs.ids().map(|e| (e, self.called_at(b, e))).filter(|c| !c.1.is_empty()).collect();
            todo.extend(made.iter().flat_map(|c| &c.1));
            calls.insert(x, made);
        }
        let mut around = FxHashSet::default();
        around.insert(d);
        loop {
            let before = around.len();
            let more: Vec<DefId> = calls.iter().filter(|(_, made)| made.iter().any(|c| c.1.iter().any(|x| around.contains(x)))).map(|c| *c.0).collect();
            around.extend(more);
            if around.len() == before {
                break;
            }
        }
        calls.iter().filter(|(x, _)| around.contains(x)).any(|(x, made)| {
            let b = self.p.body(*x).expect("it calls something");
            let of_parts = |e: ExprId| match b.exprs[e].kind {
                ExprKind::Binary(_, _, l, r) => is_part(b, l) && is_part(b, r),
                ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, args, .. } => self.compares(def) && b.args[args].iter().all(|a| is_part(b, a.value)),
                _ => false,
            };
            made.iter().any(|(e, to)| to.iter().any(|x| around.contains(x)) && !of_parts(*e))
        })
    }
    fn compares(&self, def: DefId) -> bool {
        let parent = self.p.defs[def].parent;
        self.ids.eq == parent || self.ids.ord == parent || self.comparison_impl(def).is_some_and(|(t, _)| [self.ids.eq, self.ids.ord].contains(&t))
    }
    pub fn family(&self, d: DefId) -> &Arc<[DefId]> {
        let slot = d.0 as usize;
        if self.families.get(slot).is_none() {
            let (found, reads) = separately(|| self.find_family(d));
            let (found, reads): (Arc<[DefId]>, Arc<[Read]>) = (found.into(), reads.into());
            found.iter().for_each(|x| _ = self.families.set(x.0 as usize, (found.clone(), reads.clone())));
            _ = self.families.set(slot, (found, reads));
        }
        let (found, reads) = self.families.get(slot).expect("it was set");
        replay(reads);
        found
    }
    fn find_family(&self, d: DefId) -> Vec<DefId> {
        let mut callers: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        let mut met = FxHashSet::default();
        let mut stack = vec![d];
        while let Some(x) = stack.pop() {
            if met.insert(x) {
                self.called(x).iter().for_each(|y| callers.entry(*y).or_default().push(x));
                stack.extend(self.called(x));
            }
        }
        let mut found = FxHashSet::default();
        let mut stack = vec![d];
        while let Some(x) = stack.pop() {
            stack.extend(callers.get(&x).into_iter().flatten().filter(|y| found.insert(**y)));
        }
        let mut found: Vec<DefId> = found.into_iter().collect();
        found.sort();
        found
    }
    pub fn reaches(&self, from: DefId, to: DefId) -> bool {
        let mut seen = FxHashSet::default();
        let mut stack = vec![from];
        while let Some(d) = stack.pop() {
            if d == to {
                return true;
            }
            if seen.insert(d) {
                stack.extend(self.called(d));
            }
        }
        false
    }
}

fn is_part(b: &Body, e: ExprId) -> bool {
    let whole = |mut e: ExprId| {
        while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
            e = x;
        }
        matches!(b.exprs[e].kind, ExprKind::Local(l) if b.params.contains(&l))
    };
    let given = |e: ExprId| whole(e) || is_part(b, e);
    match b.exprs[e].kind {
        ExprKind::Coerce(_, x) => is_part(b, x),
        ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } => given(x),
        ExprKind::Local(l) => b.exprs.iter().any(|m| {
            let ExprKind::Match { scrut, arms, .. } = m.kind else { return false };
            let from = if let ExprKind::Tuple(l) = b.exprs[scrut].kind { b.expr_lists[l].to_vec() } else { vec![] };
            b.arms[arms].iter().any(|a| match b.pats[a.pat].kind {
                PatKind::Tuple(ps) if ps.len() == from.len() => b.pat_lists[ps].iter().zip(&from).any(|(q, e)| binds_part(b, *q, l) && given(*e)),
                _ => binds_part(b, a.pat, l) && given(scrut),
            })
        }),
        _ => false,
    }
}
fn binds_part(b: &Body, q: PatId, l: LocalId) -> bool {
    let binds = |q: PatId| {
        let mut found = false;
        pat_nodes(b, q, &mut |q| found |= matches!(b.pats[q].kind, PatKind::Bind { local, .. } if local == l));
        found
    };
    match b.pats[q].kind {
        PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().any(|f| binds(f.1)),
        PatKind::Tuple(all) => b.pat_lists[all].iter().any(|q| binds(*q)),
        PatKind::Or(all) => b.pat_lists[all].iter().all(|q| binds_part(b, *q, l)),
        _ => false,
    }
}
pub fn steady(op: Intrinsic) -> bool {
    use Intrinsic::*;
    !matches!(
        op,
        AtomicLoad | AtomicPeek | AtomicObserve | AtomicStore | AtomicPut | AtomicPublish | AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicCas | AtomicChange | AtomicReplace | VolatileLoad | HeldLoad | VolatileStore | Fence | FenceOf | Syscall | Privileged | CCall | WindowsCall | WindowsCallAt | HostCall | Foreign | ForeignWaits | ForeignVariadic | ForeignPointer | Machine | ThreadPtr | OwnPlaceOfThread | WatchTable | CoverTable | PowersTable | OrderTable | SwitchStack | SwitchTask | CallAddr | CallCode | CallSystem | StackNeed | EntryStack | CycleCount | MemoryGrow | MemorySize | Pause | BlackBox | ServiceData | SpentBuffer | Dispose | IsAssociative | CpuFeatures | PtrLoad | PtrPeek | PtrStore | PtrCopy | PtrMove | PtrSet | RefPlace
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Touch {
    Nothing,
    Reads,
    Writes,
    Varies,
    Acts,
}
pub fn changes_contents(op: Intrinsic) -> bool {
    use Intrinsic::*;
    !matches!(op, ThreadPtr | WatchTable | CoverTable | PowersTable | StackNeed | EntryStack | CycleCount | Pause | BlackBox | IsAssociative | RefPlace) && (matches!(op, Dispose | SpentBuffer) || matches!(touch(op), Touch::Writes | Touch::Varies | Touch::Acts))
}

fn touch(op: Intrinsic) -> Touch {
    use Intrinsic::*;
    match op {
        AtomicStore | AtomicPut | AtomicPublish | AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicCas | AtomicChange | AtomicReplace | VolatileStore | Syscall | Privileged | CCall | WindowsCall | WindowsCallAt | HostCall | Foreign | ForeignWaits | ForeignVariadic | ForeignPointer | Machine | PreservedRegisters | SwitchStack | SwitchTask | CallAddr | CallCode | CallSystem => Touch::Acts,
        AtomicLoad | AtomicPeek | AtomicObserve | VolatileLoad | HeldLoad | RefPlace | ThreadPtr | OwnPlaceOfThread | WatchTable | StackNeed | EntryStack | CycleCount | MemoryGrow | MemorySize | ServiceData => Touch::Varies,
        PtrStore | PtrCopy | PtrMove | PtrSet | SimdStore => Touch::Writes,
        PtrLoad | PtrPeek | PtrEqBytes | PtrCmpBytes | SimdLoad => Touch::Reads,
        _ => Touch::Nothing,
    }
}

pub fn asks_others(op: Intrinsic) -> bool {
    matches!(touch(op), Touch::Acts | Touch::Varies)
}
pub fn reads_contents(op: Intrinsic) -> bool {
    matches!(touch(op), Touch::Reads | Touch::Varies)
}

pub fn shows_contents(p: &Program, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
    seen.insert(t)
        && match t.kind() {
            TyKind::Never | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::Bool | TyKind::Char => false,
            TyKind::Array(x, _) => shows_contents(p, x, seen),
            TyKind::Tuple(ts) => ts.iter().any(|x| shows_contents(p, *x, seen)),
            TyKind::Adt(d, args) if p.adts.contains_key(&d) => p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| shows_contents(p, f.ty.subst(args), seen)),
            _ => true,
        }
}
pub fn holds_elements(p: &Program, t: Ty) -> bool {
    fn within(p: &Program, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
        seen.insert(t)
            && match t.kind() {
                TyKind::Slice(_) | TyKind::Str | TyKind::Array(..) => true,
                TyKind::View(x) | TyKind::MutRef(x) => within(p, x, seen),
                TyKind::Tuple(ts) => ts.iter().any(|x| within(p, *x, seen)),
                TyKind::Adt(d, args) => p.lang.items.get(&sym::VEC) == Some(&d) || p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| within(p, f.ty.subst(args), seen))),
                _ => false,
            }
    }
    within(p, t, &mut FxHashSet::default())
}
pub fn frees_unseen(p: &Program, t: Ty) -> bool {
    !dream_sema::resolve::is_copy_in(p, &[], t) && owns(p, t, &mut FxHashSet::default())
}
fn owns(p: &Program, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
    if !seen.insert(t) {
        return false;
    }
    match t.kind() {
        TyKind::Never | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::Bool | TyKind::Char | TyKind::Str | TyKind::Ptr(_) | TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) => false,
        TyKind::Array(x, _) => owns(p, x, seen),
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|x| owns(p, *x, seen)),
        TyKind::Adt(d, args) if p.adts.contains_key(&d) => p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_)) || owns(p, f.ty.subst(args), seen)),
        _ => true,
    }
}
pub fn owner(p: &Program, b: &Body, e: ExprId) -> bool {
    let t = match b.exprs[e].kind {
        ExprKind::Call { .. } | ExprKind::Interp { .. } | ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Closure(_) | ExprKind::Adt { .. } => b.exprs[e].ty,
        ExprKind::Assign { place, .. } => b.exprs[place].ty,
        _ => return false,
    };
    frees_unseen(p, t)
}
pub fn makes_room(b: &Body, e: ExprId) -> bool {
    matches!(b.exprs[e].kind, ExprKind::Interp { .. } | ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Yield(_))
}
pub fn stirs_alone(p: &Program, b: &Body, e: ExprId) -> bool {
    match b.exprs[e].kind {
        ExprKind::For { source: IterSource::Next { .. } | IterSource::Generator, .. } => true,
        ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Provide { .. })),
        ExprKind::Assign { mut place, .. } | ExprKind::AssignOp { mut place, .. } => {
            let whole = place;
            while let ExprKind::Field(x, _) | ExprKind::Index(x, _) = b.exprs[place].kind {
                if matches!(b.exprs[x].ty.kind(), TyKind::Ptr(_) | TyKind::MutRef(_)) || matches!(b.exprs[place].kind, ExprKind::Index(..)) && !matches!(b.exprs[x].ty.kind(), TyKind::Array(..)) {
                    return true;
                }
                place = x;
            }
            frees_unseen(p, b.exprs[whole].ty) || !matches!(b.exprs[place].kind, ExprKind::Local(l) if !matches!(b.locals[l].kind, LocalKind::MutBorrow | LocalKind::Param(Mode::Mut)) && !matches!(b.locals[l].ty.kind(), TyKind::MutRef(_)))
        }
        _ => makes_room(b, e) || owner(p, b, e),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct Doing {
    pub unsteady: bool,
    acts: bool,
    varies: bool,
    reads: bool,
    writes: bool,
    shared: bool,
    pub stirs: bool,
}
impl Doing {
    pub fn bits(self) -> u32 {
        let Doing { unsteady, acts, varies, reads, writes, shared, stirs } = self;
        [unsteady, acts, varies, reads, writes, shared, stirs].iter().rev().fold(0, |all, b| all << 1 | *b as u32)
    }
    pub fn from_bits(bits: u32) -> Doing {
        let [unsteady, acts, varies, reads, writes, shared, stirs] = std::array::from_fn(|i| bits >> i & 1 != 0);
        Doing { unsteady, acts, varies, reads, writes, shared, stirs }
    }
    fn touch(&mut self, op: Intrinsic) {
        self.stirs |= changes_contents(op);
        self.unsteady |= !steady(op);
        match touch(op) {
            Touch::Nothing => {}
            Touch::Reads => self.reads = true,
            Touch::Writes => self.writes = true,
            Touch::Varies => self.varies = true,
            Touch::Acts => self.acts = true,
        }
    }
    pub fn seen_as(self, one_of_many: bool) -> Doing {
        if one_of_many && self.acts { Doing { acts: false, varies: true, ..self } } else { self }
    }
    pub fn also(&mut self, o: Doing) -> bool {
        let before = *self;
        self.unsteady |= o.unsteady;
        self.acts |= o.acts;
        self.varies |= o.varies;
        self.reads |= o.reads;
        self.writes |= o.writes;
        self.shared |= o.shared;
        self.stirs |= o.stirs;
        *self != before
    }
}

pub enum Next {
    Goes(DefId),
    Ends(DefId),
    OneOf(DefId, Tys),
    Implied(Callee),
}
pub struct Own {
    doing: Doing,
    next: Vec<Next>,
}
impl Own {
    fn of(sh: &Shared, sig: Option<&FnSig>, b: &Body) -> Own {
        let mut doing = Doing { shared: sig.is_some_and(|s| s.params.iter().any(|p| sh.is_shared(p.ty))), ..Doing::default() };
        let (mut next, mut seen, mut asked) = (vec![], FxHashSet::default(), FxHashSet::default());
        let mut implicit = FxHashSet::default();
        let formed = only_formed(b);
        let early = done_while_compiling(b);
        for (i, e) in b.exprs.raw.iter().enumerate() {
            if early.contains(&ExprId(i as u32)) {
                continue;
            }
            doing.stirs = doing.stirs || stirs_alone(sh.p, b, ExprId(i as u32));
            match e.kind {
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if sh.p.states_of_memory(def) => doing.unsteady = true,
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } | ExprKind::FnItem(def, _) => {
                    let ends = matches!(e.kind, ExprKind::Call { .. }) && sh.p.fns.get(&def).is_some_and(|s| s.ends() && s.flavor != FnFlavor::Ghost);
                    if seen.insert((def, ends)) {
                        next.push(if ends { Next::Ends(def) } else { Next::Goes(def) });
                    }
                }
                ExprKind::Call { callee: Callee::Trait { method, args, .. }, .. } => {
                    if asked.insert((method, args)) {
                        next.push(Next::OneOf(method, args));
                    }
                }
                ExprKind::Call { callee: Callee::Service { service, .. }, .. } => _ = doing.also(Doing { unsteady: true, stirs: true, varies: !sh.is_alloc(service), ..Doing::default() }),
                ExprKind::Call { callee: Callee::Value(f), .. } => _ = doing.also(Doing { unsteady: true, stirs: true, varies: !given(b, f), ..Doing::default() }),
                ExprKind::Intrinsic { op, .. } if !formed.contains(&ExprId(i as u32)) => doing.touch(op),
                _ => {}
            }
            implied(sh.p, b, ExprId(i as u32), &mut |callee| match callee {
                Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } if implicit.insert((def, args)) => next.push(Next::Implied(callee)),
                _ => {}
            });
        }
        Own { doing, next }
    }
}

impl<'p> Shared<'p> {
    pub(crate) fn own_doing(&self, d: DefId) -> (Doing, &[Next]) {
        let alone = |doing: Doing| (doing, &[][..]);
        if [self.ids.permutation, self.ids.identical, self.ids.asked_cpu].contains(&d) {
            return alone(Doing::default());
        }
        if d == self.ids.boxed[0] {
            return alone(Doing { reads: true, ..Doing::default() });
        }
        if self.ids.system_memory.contains(&d) {
            return alone(Doing { unsteady: true, ..Doing::default() });
        }
        if self.writes_text(d) {
            return alone(Doing { unsteady: true, stirs: true, writes: true, ..Doing::default() });
        }
        let sig = self.p.fns.get(&d);
        if let Some(op) = sig.and_then(|s| s.intrinsic) {
            let mut doing = Doing::default();
            doing.touch(op);
            return alone(doing);
        }
        let Some(b) = self.p.body(d) else { return alone(Doing { unsteady: true, stirs: true, ..Doing::default() }) };
        let (own, reads) = self.own.get_or_init(d.0 as usize, || separately(|| Own::of(self, sig, b)));
        replay(reads);
        (own.doing, &own.next)
    }
}

fn done_while_compiling(b: &Body) -> FxHashSet<ExprId> {
    fn add(b: &Body, e: ExprId, all: &mut FxHashSet<ExprId>) {
        if e.is_some() && all.insert(e) {
            children(b, e, &mut |c| add(b, c, all));
        }
    }
    let mut all = FxHashSet::default();
    for e in &b.exprs.raw {
        if let ExprKind::Comptime(inside) = e.kind {
            add(b, inside, &mut all);
        }
    }
    all
}

fn only_formed(b: &Body) -> FxHashSet<ExprId> {
    let whole = |mut e: ExprId| {
        while let ExprKind::Field(x, _) = b.exprs[e].kind {
            e = x;
        }
        matches!(b.exprs[e].kind, ExprKind::Intrinsic { op: Intrinsic::PtrLoad | Intrinsic::PtrPeek, .. }).then_some(e)
    };
    let of = |e: &Expr| if let ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, args, .. } = e.kind { whole(b.expr_lists[args][0]) } else { None };
    b.exprs.raw.iter().filter_map(of).collect()
}

pub fn deeds(p: &Program, b: &Body) -> Hash128 {
    let mut h = StableHasher::default();
    let early = done_while_compiling(b);
    let stirs = (0..b.exprs.len()).any(|i| stirs_alone(p, b, ExprId(i as u32)));
    h.u32(stirs as u32);
    let formed = only_formed(b);
    for (i, e) in b.exprs.iter_enumerated() {
        if early.contains(&i) {
            h.u32(9).u32(i.0);
        }
        match e.kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => _ = h.u32(1).u32(def.0),
            ExprKind::Call { callee: Callee::Trait { method, args, .. }, .. } => {
                h.u32(2).u32(method.0).u32(args.len() as u32);
                args.iter().for_each(|t| _ = h.u32(t.0));
            }
            ExprKind::Call { callee: Callee::Service { service, .. }, .. } => _ = h.u32(3).u32(service.0),
            ExprKind::Call { callee: Callee::Value(f), .. } => _ = h.u32(4 + given(b, f) as u32),
            ExprKind::FnItem(def, _) => _ = h.u32(6).u32(def.0),
            ExprKind::Intrinsic { op, .. } => _ = h.u32(7).u32((steady(op) || formed.contains(&i)) as u32).u32(touch(op) as u32),
            _ => {}
        }
    }
    for i in 0..b.exprs.len() {
        implied(p, b, ExprId(i as u32), &mut |callee| {
            if let Callee::Fn { def: d, args } | Callee::Trait { method: d, args, .. } = callee {
                h.u32(8).u32(d.0).u32(args.len() as u32);
                args.iter().for_each(|t| _ = h.u32(t.0));
            }
        });
    }
    h.finish()
}

fn given(b: &Body, f: ExprId) -> bool {
    let of_the_caller = matches!(b.exprs[f].kind, ExprKind::Local(l) if b.params.contains(&l));
    of_the_caller || matches!(b.exprs[f].ty.kind(), TyKind::Closure(..))
}

pub fn simple(b: &Body, e: ExprId) -> bool {
    let ok = match b.exprs[e].kind {
        ExprKind::Loop { .. }
        | ExprKind::While { .. }
        | ExprKind::For { .. }
        | ExprKind::Break { .. }
        | ExprKind::Continue { .. }
        | ExprKind::Return(_)
        | ExprKind::Fail { .. }
        | ExprKind::Yield(_)
        | ExprKind::Propagate { .. }
        | ExprKind::PropagateOption(_)
        | ExprKind::PropagateResult { .. }
        | ExprKind::Catch { .. }
        | ExprKind::CatchResult { .. }
        | ExprKind::ElseFail { .. }
        | ExprKind::ElseOption { .. }
        | ExprKind::ElseResult { .. }
        | ExprKind::ToResult(_)
        | ExprKind::Closure(_)
        | ExprKind::Assign { .. }
        | ExprKind::AssignOp { .. }
        | ExprKind::Interp { .. }
        | ExprKind::Error => false,
        ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().all(|s| match s.kind {
            StmtKind::Let { els, .. } => els.is_none(),
            StmtKind::Assert { .. } | StmtKind::Expr(_) => true,
            _ => false,
        }),
        ExprKind::Call { args, callee, .. } => b.args[args].iter().all(|a| a.mode != Mode::Mut) && !matches!(callee, Callee::Value(_)),
        _ => true,
    };
    let mut all = ok;
    if ok {
        children(b, e, &mut |c| all = all && simple(b, c));
    }
    all
}

pub fn model_of(t: Ty) -> Option<DefId> {
    if let TyKind::Fn(f) = t.kind() { Some(f.like).filter(|d| d.is_some()) } else { None }
}
