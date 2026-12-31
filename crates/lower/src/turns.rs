use crate::call::Operand;
use crate::cx::{Cx, Returning};
use crate::fx::*;
use crate::notes::Question;
use crate::names::{self, Undisturbed};
use crate::scan;
use crate::ssa::*;
use dream_base::{BitSet, FxHashMap, FxHashSet, Symbol, par::par_map};
use dream_sema::resolve;
use dream_borrow::{EndsWith, Homes, Leaving, Noticed, Outlives, RunsBeside, Whose};
use dream_ir::{Cc, Hint, Type, Value};
use dream_thir::reads::{Instead, Read, Told, What, note, replay, unrecorded};
use dream_thir::*;
use std::collections::BTreeSet;
use std::sync::{Arc, Mutex, OnceLock};

const MOST_TYPES: usize = 60;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Looks {
    IntoIterators,
    OutsideOfIterators,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Owns {
    Nothing,
    Buffers,
    Nested,
}

#[derive(Clone, Copy, Default)]
struct Holds {
    arena: bool,
    code: bool,
    service: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum When {
    Always,
    Alone,
    Apart,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stand {
    at: Value,
    chunks: Value,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Turn {
    when: When,
    fails: bool,
}

type Kept<T, K = DefId> = Cached<K, Arc<T>>;
pub(crate) type Cached<K, V> = Mutex<FxHashMap<K, Told<V>>>;

pub trait Regions: Send + Sync {
    fn ends_with(&self, def: DefId, block: ExprId, when: Leaving) -> bool;
    fn homes(&self, def: DefId) -> Option<Homes>;
    fn hands_out_memory(&self, def: DefId) -> bool;
    fn closures_that_run_beside(&self, def: DefId) -> Vec<RunsBeside>;
    fn homes_with_a_lent_alloc(&self, def: DefId) -> Option<Homes>;
    fn noticed(&self, def: DefId) -> Noticed;
    fn texts_that_end_with(&self, def: DefId, asked: &[(EndsWith, Vec<ExprId>)]) -> Vec<EndsWith>;
    fn homes_within(&self, def: DefId, block: ExprId) -> Option<Homes>;
    fn outlives(&self, def: DefId, block: ExprId) -> Option<LocalId>;
    fn may_go_to_no_task(&self, callee: Callee, param: usize) -> bool;
    fn stays(&self, t: Ty) -> bool;
    fn shares_grown(&self, t: Ty) -> bool;
    fn may_show(&self, t: Ty) -> bool;
    fn may_hold_cells(&self, t: Ty) -> bool;
}
struct Lazily<'a> {
    p: &'a Program,
    bodies: &'a dyn Bodies,
    borrow: OnceLock<dream_borrow::Borrow<'a>>,
}
impl<'a> Lazily<'a> {
    fn checker(&self) -> &dream_borrow::Borrow<'a> {
        self.borrow.get_or_init(|| dream_borrow::Borrow::with(self.p, self.bodies))
    }
}
impl Regions for Lazily<'_> {
    fn ends_with(&self, def: DefId, block: ExprId, when: Leaving) -> bool {
        self.checker().ends_with(def, block, when).is_ok()
    }
    fn homes(&self, def: DefId) -> Option<Homes> {
        self.checker().homes(def)
    }
    fn closures_that_run_beside(&self, def: DefId) -> Vec<RunsBeside> {
        self.checker().closures_that_run_beside(def)
    }
    fn hands_out_memory(&self, def: DefId) -> bool {
        self.checker().hands_out_memory(def)
    }
    fn homes_with_a_lent_alloc(&self, def: DefId) -> Option<Homes> {
        self.checker().homes_with_a_lent_alloc(def)
    }
    fn noticed(&self, def: DefId) -> Noticed {
        self.checker().noticed(def)
    }
    fn texts_that_end_with(&self, def: DefId, asked: &[(EndsWith, Vec<ExprId>)]) -> Vec<EndsWith> {
        self.checker().texts_that_end_with(def, asked)
    }
    fn homes_within(&self, def: DefId, block: ExprId) -> Option<Homes> {
        self.checker().homes_within(def, block)
    }
    fn outlives(&self, def: DefId, block: ExprId) -> Option<LocalId> {
        match self.checker().ends_with(def, block, Leaving::Anyhow) {
            Err(Outlives::Local(l)) if l != LocalId::NONE => Some(l),
            _ => None,
        }
    }
    fn may_go_to_no_task(&self, callee: Callee, param: usize) -> bool {
        self.checker().may_go_to_no_task(callee, param)
    }
    fn stays(&self, t: Ty) -> bool {
        self.checker().stays(t)
    }
    fn shares_grown(&self, t: Ty) -> bool {
        self.checker().shares_grown(t)
    }
    fn may_show(&self, t: Ty) -> bool {
        self.checker().may_show(t)
    }
    fn may_hold_cells(&self, t: Ty) -> bool {
        self.checker().may_hold_cells(t)
    }
}

pub struct Turns<'a> {
    regions: Box<dyn Regions + 'a>,
    ends: Cached<(DefId, ExprId, Leaving), bool>,
    inside: Kept<Option<Homes>, (DefId, ExprId)>,
    homes: Kept<Option<Homes>>,
    homes_when_lent: Kept<Option<Homes>>,
    names: Kept<Undisturbed>,
    noticed: Kept<Noticed>,
    keeps_by_hand: Cached<DefId, bool>,
    owns: Cached<Ty, Owns>,
    gives: Cached<Ty, bool>,
    hands_out: Cached<Ty, bool>,
    freed_by_hand: Kept<BitSet>,
    rounds: Kept<Rounds>,
}

pub(crate) type Code = (DefId, Option<u32>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub(crate) enum Asked {
    #[default]
    Waits,
    Lends,
    Keeps,
    Leaves,
}

#[derive(Default)]
pub(crate) struct Paths {
    asked: Asked,
    does: bool,
    calls: Vec<Code>,
    known: FxHashSet<Code>,
}
impl PartialEq for Paths {
    fn eq(&self, other: &Paths) -> bool {
        self.asked == other.asked && self.does == other.does && self.known == other.known
    }
}
impl Paths {
    fn to(&mut self, code: Code) {
        if self.known.insert(code) {
            self.calls.push(code);
        }
    }
}

#[derive(Default, PartialEq)]
pub(crate) struct Habits {
    leaves: bool,
    strays: bool,
    calls: Vec<DefId>,
}
impl<'a> Turns<'a> {
    pub fn may_go_to_no_task(&self, callee: Callee, param: usize) -> bool {
        self.regions.may_go_to_no_task(callee, param)
    }
    pub fn stays(&self, t: Ty) -> bool {
        self.regions.stays(t)
    }
    pub fn may_show(&self, t: Ty) -> bool {
        self.regions.may_show(t)
    }
    pub fn may_hold_cells(&self, t: Ty) -> bool {
        self.regions.may_hold_cells(t)
    }
    pub fn hands_out(&self, t: Ty) -> bool {
        cached(&self.hands_out, t, || self.regions.shares_grown(t))
    }
    pub fn new(p: &'a Program, bodies: &'a dyn Bodies) -> Turns<'a> {
        Turns { regions: Box::new(Lazily { p, bodies, borrow: OnceLock::new() }), ends: Mutex::default(), inside: Mutex::default(), homes: Mutex::default(), homes_when_lent: Mutex::default(), names: Mutex::default(), noticed: Mutex::default(), keeps_by_hand: Mutex::default(), owns: Mutex::default(), gives: Mutex::default(), hands_out: Mutex::default(), freed_by_hand: Mutex::default(), rounds: Mutex::default() }
    }
}

trait Instance {
    fn ty(&mut self, t: Ty) -> Ty;
    fn tys(&mut self, ts: Tys) -> Tys {
        intern_tys(&ts.iter().map(|t| self.ty(*t)).collect::<Vec<_>>())
    }
    fn callee(&mut self, c: Callee) -> Option<DefId>;
}
struct AsWritten;
impl Instance for AsWritten {
    fn ty(&mut self, t: Ty) -> Ty {
        t
    }
    fn callee(&mut self, c: Callee) -> Option<DefId> {
        match c {
            Callee::Fn { def, .. } | Callee::Trait { method: def, .. } => Some(def),
            _ => None,
        }
    }
}

pub(crate) fn cached<K: Copy + Eq + std::hash::Hash, V: Clone>(of: &Cached<K, V>, k: K, make: impl FnOnce() -> V) -> V {
    if let Some(known) = of.lock().unwrap().get(&k) {
        return known.tell().clone();
    }
    let new = Told::by(make);
    let answer = new.tell().clone();
    of.lock().unwrap().insert(k, new);
    answer
}

fn once_for<T, K: Copy + Eq + std::hash::Hash>(of: &Kept<T, K>, d: K, make: impl FnOnce() -> T) -> Arc<T> {
    cached(of, d, || Arc::new(make()))
}

pub(crate) fn within(b: &Body, e: ExprId, each: &mut dyn FnMut(ExprId)) {
    each(e);
    scan::children(b, e, &mut |x| within(b, x, each));
}

pub(crate) fn bound_in(b: &Body, block: ExprId) -> BitSet {
    let mut found = BitSet::default();
    let stmts = |b: &Body, e: ExprId, found: &mut BitSet| {
        let mut pats = vec![];
        match b.exprs[e].kind {
            ExprKind::Block { stmts, .. } => {
                for s in &b.stmts[stmts] {
                    match s.kind {
                        StmtKind::Let { pat, .. } => pats.push(pat),
                        StmtKind::Provide { handler, .. } => _ = found.insert(handler.0 as usize),
                        _ => {}
                    }
                }
            }
            ExprKind::Match { arms, .. } | ExprKind::Catch { arms, .. } | ExprKind::CatchResult { arms, .. } => pats.extend(b.arms[arms].iter().map(|a| a.pat)),
            ExprKind::For { pat, .. } | ExprKind::Is(_, _, pat) => pats.push(pat),
            ExprKind::Closure(c) => {
                pats.extend(b.closures[c].copies.iter().map(|x| x.0));
                for p in &b.closures[c].params {
                    found.insert(p.local.0 as usize);
                    pats.push(p.pat);
                }
            }
            _ => {}
        }
        let mut locals = vec![];
        pats.into_iter().filter(|p| p.is_some()).for_each(|p| crate::pat::locals_of(b, p, &mut locals));
        locals.into_iter().for_each(|l| _ = found.insert(l.0 as usize));
    };
    within(b, block, &mut |e| stmts(b, e, &mut found));
    found
}

pub(crate) fn turn_of(x: ExprKind) -> Option<ExprId> {
    match x {
        ExprKind::Loop { body, .. } | ExprKind::While { body, .. } | ExprKind::For { body, .. } => Some(body),
        _ => None,
    }
}

pub(crate) struct Round {
    pub at: ExprId,
    pub around: Vec<ExprId>,
}
pub(crate) type Rounds = FxHashMap<ExprId, Round>;

fn rounds_of(b: &Body) -> Rounds {
    let turns = || b.exprs.iter_enumerated().filter_map(|(e, x)| Some((e, turn_of(x.kind)?)));
    let mut all: Rounds = turns().map(|(at, turn)| (turn, Round { at, around: vec![] })).collect();
    for (at, turn) in turns() {
        within(b, turn, &mut |x| all.get_mut(&x).into_iter().for_each(|r| r.around.push(at)));
    }
    all
}

pub(crate) fn never_ends(b: &Body, rounds: &Rounds, turn: ExprId) -> bool {
    let id = match rounds.get(&turn).map(|r| b.exprs[r.at].kind) {
        Some(ExprKind::Loop { id, .. }) => id,
        Some(ExprKind::While { id, cond, .. }) if matches!(b.exprs[cond].kind, ExprKind::Bool(true)) => id,
        _ => return false,
    };
    let mut ends = false;
    within(b, turn, &mut |x| ends |= matches!(b.exprs[x].kind, ExprKind::Return(_)) || matches!(b.exprs[x].kind, ExprKind::Break { id: of, .. } if of == id));
    !ends
}

fn jumps_in(b: &Body, e: ExprId) -> bool {
    let mut found = false;
    within(b, e, &mut |x| found |= matches!(b.exprs[x].kind, ExprKind::Call { jumps: true, .. }));
    found
}

impl<'a> Cx<'a> {
    pub(crate) fn ends_with(&self, def: DefId, e: ExprId, when: Leaving) -> bool {
        cached(&self.turns.ends, (def, e, when), || self.turns.regions.ends_with(def, e, when))
    }

    pub(crate) fn rounds(&self, d: DefId, b: &Body) -> Arc<Rounds> {
        once_for(&self.turns.rounds, d, || rounds_of(b))
    }

    pub fn freed_by_hand(&self, d: DefId, b: &Body) -> Arc<BitSet> {
        once_for(&self.turns.freed_by_hand, d, || {
            let mut found = BitSet::default();
            let mut note = |e: ExprId| _ = crate::scan::root_local(b, e).map(|l| found.insert(l.0 as usize));
            for x in &b.exprs.raw {
                match x.kind {
                    ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if self.p.defs[def].name.as_str() == "free" || self.roles.manages.contains(&def) => {
                        b.args[args].first().into_iter().for_each(|a| note(a.value));
                    }
                    ExprKind::Intrinsic { op: Intrinsic::Dispose, args, .. } => b.expr_lists[args].iter().for_each(|a| note(*a)),
                    _ => {}
                }
            }
            found
        })
    }
    fn homes_within(&self, def: DefId, e: ExprId) -> Arc<Option<Homes>> {
        once_for(&self.turns.inside, (def, e), || self.turns.regions.homes_within(def, e))
    }

    pub fn owns(&self, t: Ty) -> Owns {
        cached(&self.turns.owns, t, || self.owned_by(t, Looks::OutsideOfIterators, &mut vec![]))
    }
    pub fn holds_only_iterators_without_memory(&self, t: Ty) -> bool {
        t.has(flags::OPAQUE) && self.owned_by(t, Looks::IntoIterators, &mut vec![]) == Owns::Nothing
    }
    pub fn owned_captures(&self, d: DefId, id: u32, args: Tys) -> Vec<(u32, Ty)> {
        let shape = self.shape(d, id);
        shape.captures.iter().zip(0..).filter(|(c, _)| !shape.stays && c.mode == Mode::Move && !c.ghost).map(|(c, k)| (k, self.capture_type(d, id, c, args))).collect()
    }
    pub fn closure_stays(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Closure(d, id, _) if d.is_some() && self.shape(d, id).stays)
    }
    pub fn owns_in_place(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Closure(d, id, args) if d.is_some() => self.owned_captures(d, id, args).into_iter().any(|(_, t)| self.owns_in_place(t)),
            _ => self.owns(t) != Owns::Nothing,
        }
    }
    pub fn gives_memory(&self, t: Ty) -> bool {
        cached(&self.turns.gives, t, || self.finds_what_gives(t, &mut vec![]))
    }
    pub fn may_own_memory(&self, t: Ty) -> bool {
        t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE) || self.owns_in_place(t)
    }
    fn finds_what_gives(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        match t.kind() {
            TyKind::Fn(f) => [f.ret].iter().chain(f.fails).any(|t| self.may_own_memory(*t)),
            TyKind::Closure(d, id, _) if d.is_some() => {
                let c = self.shape(d, id);
                [c.ret].iter().chain(&c.fails).any(|t| self.may_own_memory(*t))
            }
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => self.finds_what_gives(x, open),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.finds_what_gives(*t, open)),
            TyKind::Adt(d, args) if !open.contains(&t) && open.len() <= MOST_TYPES => {
                open.push(t);
                args.iter().any(|t| self.finds_what_gives(*t, open)) || self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.finds_what_gives(self.mono(f.ty, args), open)))
            }
            _ => false,
        }
    }
    pub fn keeps_a_closure_that_owns(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        if !t.has(flags::CLOSURE) || open.contains(&t) || open.len() > MOST_TYPES {
            return false;
        }
        open.push(t);
        match t.kind() {
            TyKind::Closure(..) => self.owns_in_place(t),
            TyKind::Array(x, _) => self.keeps_a_closure_that_owns(x, open),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.keeps_a_closure_that_owns(*t, open)),
            TyKind::Adt(d, args) => self.p.adts.get(&d).is_some_and(|a| {
                let of_fields = a.variants.iter().flat_map(|v| &v.fields).any(|f| self.keeps_a_closure_that_owns(self.mono(f.ty, args), open));
                of_fields || args.iter().any(|t| self.keeps_a_closure_that_owns(*t, open))
            }),
            _ => false,
        }
    }
    fn owned_by(&self, t: Ty, looks: Looks, open: &mut Vec<(Ty, Owns)>) -> Owns {
        let nested = |o: Owns| if o == Owns::Nothing { o } else { Owns::Nested };
        match t.kind() {
            TyKind::Array(_, n) if n.as_const() == Some(0) => Owns::Nothing,
            TyKind::Array(x, _) => nested(self.owned_by(x, looks, open)),
            TyKind::Tuple(ts) => nested(self.most(ts, looks, open)),
            TyKind::ErrorSet(ts) => nested(self.most(ts, looks, open)),
            TyKind::Fn(f) if f.kind == FnKind::Owned => Owns::Nested,
            TyKind::Opaque(..) if looks == Looks::IntoIterators && !self.may_have_to_end(t) => Owns::Nothing,
            TyKind::Opaque(..) | TyKind::Any(_) => Owns::Nested,
            TyKind::Closure(d, id, args) if d.is_some() => nested(self.owned_captures(d, id, args).into_iter().map(|(_, t)| self.owned_by(t, looks, open)).max().unwrap_or(Owns::Nothing)),
            TyKind::Adt(d, args) => {
                let l = &self.lang;
                if d == l.string {
                    return Owns::Buffers;
                }
                if d == l.vec || d == l.map || d == l.deque || d == l.boxed {
                    return if self.most(args, looks, open) == Owns::Nothing { Owns::Buffers } else { Owns::Nested };
                }
                if let Some(known) = open.iter().find(|x| x.0 == t) {
                    return known.1;
                }
                if open.len() > MOST_TYPES {
                    return Owns::Nested;
                }
                let Some(a) = self.p.adts.get(&d) else { return Owns::Nested };
                if self.p.is_trusted(d) && dream_sema::resolve::is_copy(self.p, t) {
                    return Owns::Nothing;
                }
                let at = open.len();
                open.push((t, Owns::Nested));
                let keeps_its_items_in_place = || a.variants.iter().flat_map(|v| &v.fields).any(|f| f.ty.has(flags::PARAM));
                let mut most = if self.p.gives_back.contains_key(&d) && !keeps_its_items_in_place() { Owns::Nested } else { Owns::Nothing };
                for f in a.variants.iter().flat_map(|v| &v.fields) {
                    most = most.max(match f.ty.kind() {
                        TyKind::Ptr(x) if self.p.is_only_known_to_c(x) => Owns::Nothing,
                        TyKind::Ptr(_) => Owns::Nested,
                        _ => self.owned_by(self.mono(f.ty, args), looks, open),
                    });
                }
                open[at].1 = if a.is_enum || a.linear { nested(most) } else { most };
                open[at].1
            }
            _ => Owns::Nothing,
        }
    }
    fn most(&self, ts: Tys, looks: Looks, open: &mut Vec<(Ty, Owns)>) -> Owns {
        ts.iter().map(|t| self.owned_by(*t, looks, open)).max().unwrap_or(Owns::Nothing)
    }

    fn held_by(&self, t: Ty, open: &mut Vec<Ty>, h: &mut Holds) {
        if h.arena || h.code {
            return;
        }
        match t.kind() {
            TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) | TyKind::Str => {}
            TyKind::Slice(x) | TyKind::Array(x, _) | TyKind::MutRef(x) | TyKind::View(x) | TyKind::Ptr(x) => self.held_by(x, open, h),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().for_each(|t| self.held_by(*t, open, h)),
            TyKind::Fn(f) if f.kind == FnKind::Address => {}
            _ if open.contains(&t) => {}
            _ if open.len() > MOST_TYPES => h.code = true,
            TyKind::Adt(d, args) => {
                if d == self.lang.arena {
                    h.arena = true;
                    return;
                }
                let Some(a) = self.p.adts.get(&d) else { return h.code = true };
                open.push(t);
                args.iter().for_each(|t| self.held_by(*t, open, h));
                a.variants.iter().flat_map(|v| &v.fields).for_each(|f| self.held_by(self.mono(f.ty, args), open, h));
            }
            TyKind::Closure(d, _, parts) if d.is_none() => {
                h.service |= !parts.first().is_some_and(|t| matches!(t.kind(), TyKind::Adt(d, _) if d == self.lang.arena || d == self.lang.shared_arena || d == self.lang.heap || d == self.lang.heap_elsewhere || d == self.lang.shared_heap));
                open.push(t);
                parts.iter().for_each(|t| self.held_by(*t, open, h));
            }
            TyKind::Closure(d, id, args) => {
                open.push(t);
                self.closure_fields(d, id, args).into_iter().for_each(|t| self.held_by(t, open, h));
                self.closure_services(d, id, args).into_iter().for_each(|t| self.held_by(t.1, open, h));
            }
            TyKind::Opaque(_, args) => {
                open.push(t);
                args.iter().for_each(|t| self.held_by(*t, open, h));
            }
            _ => h.code = true,
        }
    }

    fn runs_code(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        match t.kind() {
            TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) | TyKind::Str => false,
            TyKind::Slice(x) | TyKind::Array(x, _) | TyKind::MutRef(x) | TyKind::View(x) | TyKind::Ptr(x) => self.runs_code(x, open),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| self.runs_code(*t, open)),
            TyKind::Fn(f) if f.kind == FnKind::Address => false,
            _ if open.contains(&t) => false,
            TyKind::Adt(d, args) if open.len() <= MOST_TYPES => {
                open.push(t);
                let fields = |a: &Adt| a.variants.iter().flat_map(|v| &v.fields).map(|f| self.mono(f.ty, args)).collect::<Vec<_>>();
                args.iter().any(|t| self.runs_code(*t, open)) || self.p.adts.get(&d).is_none_or(|a| fields(a).into_iter().any(|t| self.runs_code(t, open)))
            }
            _ => true,
        }
    }
    pub fn is_alloc(&self, service: Ty) -> bool {
        matches!(service.kind(), TyKind::Service(d, _) if d == self.lang.alloc)
    }

    pub fn undisturbed(&self, d: DefId) -> Arc<Undisturbed> {
        once_for(&self.turns.names, d, || match self.bodies.body(d).filter(|b| names::holds_names(b)) {
            Some(b) => Undisturbed::of(b, self.noticed(d).undisturbed.clone()),
            None => Undisturbed::default(),
        })
    }
    pub fn noticed(&self, d: DefId) -> Arc<Noticed> {
        let is_whole = || matches!((self.bodies.body(d), self.p.body(d)), (Some(a), Some(b)) if std::ptr::eq(a, b));
        match self.shared.noticed.of(d).filter(|_| is_whole()) {
            Some((known, reads)) => {
                replay(reads);
                known.clone()
            }
            None => once_for(&self.turns.noticed, d, || self.turns.regions.noticed(d)),
        }
    }
    pub fn texts_that_end_with(&self, d: DefId, asked: &[(EndsWith, Vec<ExprId>)]) -> Vec<EndsWith> {
        self.turns.regions.texts_that_end_with(d, asked)
    }
    pub fn homes(&self, d: DefId) -> Arc<Option<Homes>> {
        once_for(&self.turns.homes, d, || self.turns.regions.homes(d))
    }
    pub(crate) fn find_what_runs_beside(&self, d: DefId) -> Vec<RunsBeside> {
        self.turns.regions.closures_that_run_beside(d)
    }
    pub fn homes_with_a_lent_alloc(&self, d: DefId) -> Arc<Option<Homes>> {
        once_for(&self.turns.homes_when_lent, d, || self.turns.regions.homes_with_a_lent_alloc(d))
    }

    pub(crate) fn find_habits(&self, d: DefId) -> Habits {
        self.p.changeable.note(d);
        let needs_alloc = self.p.fns.get(&d).is_some_and(|sig| sig.needs.iter().any(|n| self.is_alloc(*n)));
        match self.bodies.body(d).filter(|b| needs_alloc && b.value.0.is_some() && !scan::is_by_hand(b)) {
            Some(b) => self.leaves(b, self.info(d), b.value.0, true, &mut AsWritten),
            None => Habits::default(),
        }
    }
    pub(crate) fn finds_it_cleans_up(&self, d: DefId) -> bool {
        let Some(b) = self.bodies.body(d) else { return true };
        self.owns(self.p.sig(d).ret) == Owns::Nothing && self.info(d).yields == 0 && self.ends_with(d, b.value.0, Leaving::Anyhow)
    }
    pub(crate) fn finds_it_tidy(&self, d: DefId, marks: bool) -> bool {
        let (mut seen, mut work) = (vec![d], vec![d]);
        while let Some(d) = work.pop() {
            let h = self.habits(d);
            let leaves = h.leaves || marks && h.strays;
            if (leaves || !h.calls.is_empty()) && !(marks && self.is_so(Question::CleansUp(d))) {
                if leaves {
                    return false;
                }
                for c in &h.calls {
                    if !seen.contains(c) {
                        seen.push(*c);
                        work.push(*c);
                    }
                }
            }
        }
        true
    }

    fn method_paths(&self, method: DefId, args: Tys, out: &mut Paths) {
        let p = self.p;
        const OPEN: u8 = flags::PARAM | flags::ASSOC | flags::OPAQUE;
        let args = match args.first() {
            Some(t) if t.erase_views() != *t => intern_tys(&[&[t.erase_views()], &args[1..]].concat()),
            _ => args,
        };
        note(Read::around(p.defs[method].parent));
        if let Some((d, _)) = resolve::resolve_method(p, method, args) {
            p.changeable.note(d);
            return out.to((d, None));
        }
        out.to((method, None));
        if args.iter().any(|t| t.has(OPEN) || matches!(t.kind(), TyKind::Any(_))) {
            self.all_that_do(&p.impls_of_trait, method, out);
        }
    }
    fn all_that_do(&self, impls: &DefMap<Vec<DefId>>, method: DefId, out: &mut Paths) {
        let p = self.p;
        note(Read::around(p.defs[method].parent));
        let name = p.defs[method].name;
        for i in impls.get(&p.defs[method].parent).into_iter().flatten() {
            if let Some(d) = p.impls[i].methods.get(&name) {
                out.to((*d, None));
            }
        }
    }
    fn type_paths(&self, t: Ty, out: &mut Paths) {
        if t.has(flags::OPAQUE | flags::CLOSURE) {
            t.any(&mut |x| {
                match x.kind() {
                    TyKind::Closure(d, id, _) if d.is_some() => out.to((d, Some(id))),
                    TyKind::Opaque(d, _) => out.to((d, None)),
                    _ => {}
                }
                false
            });
        }
    }
    fn paths_at(&self, b: &Body, e: ExprId, is_std: bool, at: &mut dyn Instance, out: &mut Paths) {
        if out.does {
            return;
        }
        let x = &b.exprs[e];
        let of_texts = out.asked == Asked::Lends;
        let asks_all = out.asked != Asked::Waits;
        self.type_paths(at.ty(x.ty), out);
        if of_texts && !matches!(x.kind, ExprKind::Coerce(Coercion::Closure, _)) {
            out.does = matches!(at.ty(x.ty).erase_views().kind(), TyKind::Fn(f) if f.needs.iter().any(|n| !self.is_alloc(*n)));
        }
        if x.kind.has_no_parts() && !matches!(x.kind, ExprKind::FnItem(..)) {
            return;
        }
        let call = |c: Callee, at: &mut dyn Instance, out: &mut Paths| match c {
            Callee::Fn { def, .. } => {
                out.does |= out.asked == Asked::Leaves && def == self.lang.vec_leak;
                out.to((def, None));
            }
            Callee::Trait { method, args, .. } => self.method_paths(method, at.tys(args), out),
            Callee::Service { method, .. } if asks_all => {
                out.to((method, None));
                self.all_that_do(&self.p.impls_of_service, method, out);
            }
            Callee::Value(_) if of_texts => {}
            Callee::Service { service, .. } => out.does |= !self.is_alloc(service),
            Callee::Value(f) => out.does |= matches!(at.ty(b.exprs[f].ty).erase_views().kind(), TyKind::Fn(_)),
        };
        implied(self.p, b, e, &mut |c| call(c, at, out));
        match x.kind {
            ExprKind::Call { callee, .. } => call(callee, at, out),
            ExprKind::Binary(BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, _, l, _) => {
                let t = at.ty(b.exprs[l].ty);
                compared(self.p, t, &[BY_EQ, BY_ORD], &mut |c| call(c, &mut AsWritten, out));
                if t.has(flags::PARAM | flags::ASSOC) {
                    for (of, name) in [(self.lang.eq, "eq"), (self.lang.ord, "cmp")] {
                        self.p.trait_method(of, Symbol::intern(name)).into_iter().for_each(|m| self.method_paths(m, intern_tys(&[t]), out));
                    }
                }
            }
            ExprKind::FnItem(def, args) if self.p.traits.contains_key(&self.p.defs[def].parent) => self.method_paths(def, at.tys(args), out),
            ExprKind::FnItem(def, _) => out.to((def, None)),
            ExprKind::Intrinsic { op, .. } if !asks_all => {
                use Intrinsic::*;
                out.does |= matches!(op, SwitchStack | SwitchTask | ForeignWaits) || !is_std && matches!(op, CallAddr | CallCode | Foreign | ForeignVariadic | ForeignPointer);
            }
            ExprKind::Block { stmts, .. } if !asks_all => {
                for s in &b.stmts[stmts] {
                    if let StmtKind::Provide { service, value, .. } = s.kind {
                        let l = &self.lang;
                        out.does |= !self.is_alloc(service) || !matches!(b.exprs[value].ty.kind(), TyKind::Adt(d, _) if d == l.arena || d == l.shared_arena || d == l.heap || d == l.shared_heap);
                    }
                }
            }
            _ => {}
        }
        scan::children(b, e, &mut |x| self.paths_at(b, x, is_std, at, out));
    }
    pub(crate) fn find_paths(&self, code: Code, asked: Asked) -> Paths {
        let mut out = Paths { asked, ..Paths::default() };
        let (d, closure) = code;
        self.p.changeable.note(d);
        if asked == Asked::Waits && self.p.fns.get(&d).is_some_and(|sig| matches!(sig.ret.kind(), TyKind::Never)) {
            return out;
        }
        if asked == Asked::Keeps && self.keeps_by_hand(d) {
            return Paths { does: true, ..out };
        }
        if let Some(b) = self.bodies.body(d) {
            let root = closure.map_or(b.value.0, |id| b.closures.get(ClosureId(id)).map_or(ExprId::NONE, |c| c.body));
            if root.is_some() {
                self.paths_at(b, root, self.p.is_std(d), &mut AsWritten, &mut out);
            }
        }
        out
    }
    pub(crate) fn finds_a_way(&self, asked: Asked, from: Code, seen: &mut FxHashSet<Code>, known: &dyn Fn(Code) -> Option<bool>) -> bool {
        let mut work = vec![from];
        while let Some(code) = work.pop() {
            if asked == Asked::Lends && self.is_start(code.0) {
                return true;
            }
            if !matches!(asked, Asked::Waits | Asked::Leaves) && code.1.is_none() && self.p.is_std(code.0) || !seen.insert(code) {
                continue;
            }
            match if code == from { None } else { known(code) } {
                Some(true) => return true,
                Some(false) => continue,
                None => {}
            }
            let next = self.paths(code, asked);
            if next.does {
                return true;
            }
            work.extend_from_slice(&next.calls);
        }
        false
    }
    fn may_keep(&self) -> impl Iterator<Item = DefId> {
        let p = self.p;
        p.trusting.iter().for_each(|m| note(Read::around(*m)));
        p.fns.iter_from(p.library.fns).map(|f| *f.0).chain(p.tests.iter().copied()).filter(|d| p.may_keep_by_hand(*d))
    }
    pub(crate) fn finds_some_that_keep(&self) -> bool {
        self.may_keep().any(|d| self.keeps_by_hand(d))
    }
    pub(crate) fn find_modules_of(&self, main: DefId) -> BTreeSet<DefId> {
        let p = self.p;
        let mut functions: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        p.fns.iter_from(p.library.fns).for_each(|(d, _)| functions.entry(p.module_of(*d)).or_default().push(*d));
        let (mut found, mut work) = (BTreeSet::new(), vec![p.module_of(main)]);
        while let Some(module) = work.pop() {
            if !found.insert(module) {
                continue;
            }
            note(Read::around(module));
            for b in functions.get(&module).into_iter().flatten().filter_map(|d| self.bodies.body(*d)) {
                for x in b.exprs.iter() {
                    let named = match x.kind {
                        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } | ExprKind::FnItem(def, _) => Some(def),
                        _ => None,
                    };
                    work.extend(named.into_iter().chain(x.ty.as_adt().map(|a| a.0)).filter(|d| !p.is_std(*d)).map(|d| p.module_of(d)).filter(|m| !found.contains(m)));
                }
            }
        }
        found
    }
    pub(crate) fn is_kept_in_a_program_with(&self, def: DefId) -> bool {
        let p = self.p;
        p.mains.is_empty() || p.mains.iter().map(|m| self.modules_of(*m)).any(|of| of.contains(&p.module_of(def)) && self.may_keep().any(|d| of.contains(&p.module_of(d)) && self.keeps_by_hand(d)))
    }
    pub(crate) fn finds_some_that_make_by_hand(&self) -> bool {
        let is_declared = |d: DefId| self.p.fns.get(&d).is_some_and(|s| s.c.is_some());
        self.may_keep().any(|d| !is_declared(d) && self.bodies.body(d).is_some_and(scan::is_by_hand))
    }
    pub(crate) fn finds_who_keeps(&self) -> Option<DefId> {
        if !self.is_so(Question::SomeKeep) {
            return None;
        }
        let p = self.p;
        let mut work: Vec<Code> = p.main.iter().chain(&p.mains).copied().chain(self.find_called_by_others()).map(|d| (d, None)).collect();
        let (mut seen, mut found) = (FxHashSet::default(), vec![]);
        while let Some(code) = work.pop() {
            if code.1.is_none() && p.is_std(code.0) || !seen.insert(code) {
                continue;
            }
            let next = self.paths(code, Asked::Keeps);
            if next.does {
                found.push(code.0);
            }
            work.extend_from_slice(&next.calls);
        }
        found.into_iter().min_by_key(|d| p.path(*d))
    }
    pub(crate) fn keeps_a_part(&self, def: DefId, e: ExprId, b: &Body) -> Option<Symbol> {
        self.turns.regions.outlives(def, e).map(|l| b.locals[l].name).filter(|n| !n.as_str().is_empty())
    }
    fn keeps_by_hand(&self, d: DefId) -> bool {
        self.p.may_keep_by_hand(d) && cached(&self.turns.keeps_by_hand, d, || self.bodies.body(d).is_some_and(|b| {
            let given_back = self.given_back_by_hand(b);
            b.exprs.iter_enumerated().any(|(e, _)| self.hides_memory(b, e) || !given_back.contains(e.0 as usize) && self.shows_an_address(b, e))
        }))
    }
    fn given_back_by_hand(&self, b: &Body) -> BitSet {
        let mut all = BitSet::default();
        for x in b.exprs.iter() {
            if let ExprKind::Call { callee: Callee::Service { service, .. }, args, .. } = x.kind
                && self.is_alloc(service)
            {
                b.args[args].iter().for_each(|a| {
                    all.insert(a.value.0 as usize);
                });
            }
        }
        all
    }
    fn shows_an_address(&self, b: &Body, e: ExprId) -> bool {
        let p = self.p;
        let ty = |x: ExprId| b.exprs[x].ty;
        let hides = |from: Ty, to: Ty| from != to && self.leads_on(from, &mut vec![]) && (to.has(flags::PARAM | flags::ASSOC) || !self.leads_on(to, &mut vec![]));
        let is_cast = |x: ExprId| matches!((ty(x).kind(), ty(e).kind()), (TyKind::Ptr(from), TyKind::Ptr(to)) if hides(from, to));
        let is_union = |x: ExprId| matches!(ty(x).kind(), TyKind::Adt(d, _) if p.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Union))) && hides(ty(x), ty(e));
        match b.exprs[e].kind {
            ExprKind::Cast(x) => is_cast(x),
            ExprKind::Field(x, _) => is_union(x),
            ExprKind::Intrinsic { args, .. } => b.expr_lists[args].iter().any(|x| is_cast(*x) || is_union(*x)),
            ExprKind::Call { callee, args, .. } => {
                let is_ours = matches!(callee, Callee::Fn { def, .. } if !p.is_std(def));
                b.args[args].iter().any(|a| is_union(a.value) || !is_ours && is_cast(a.value))
            }
            ExprKind::FnItem(def, _) => p.is_std(def) && p.fns.get(&def).is_some_and(|s| matches!(s.ret.kind(), TyKind::Int(_) | TyKind::Ptr(_)) && s.params.iter().any(|x| matches!(x.ty.kind(), TyKind::Ptr(_)))),
            _ => false,
        }
    }
    fn hides_memory(&self, b: &Body, e: ExprId) -> bool {
        let ty = |x: ExprId| b.exprs[x].ty;
        let is_pointer = |x: ExprId| matches!(ty(x).kind(), TyKind::Ptr(_));
        let carries = |x: ExprId| match ty(x).kind() {
            TyKind::Ptr(t) => self.leads_on(t, &mut vec![]),
            _ => self.leads_on(ty(x), &mut vec![]),
        };
        let beside_a_pointer = |all: &[ExprId]| all.iter().position(|x| is_pointer(*x)).is_some_and(|i| all.iter().enumerate().any(|(k, x)| k != i && carries(*x)));
        let is_behind = |x: ExprId| scan::root_local(b, x).is_none_or(|l| matches!(b.locals[l].ty.kind(), TyKind::MutRef(_)));
        match b.exprs[e].kind {
            ExprKind::Intrinsic { op, args, .. } => {
                let all = &b.expr_lists[args];
                op == Intrinsic::PtrToInt || beside_a_pointer(all) || matches!(op, Intrinsic::Foreign | Intrinsic::ForeignWaits | Intrinsic::ForeignVariadic) && all[1..].iter().any(|x| self.leaves_an_address(b, *x)) || matches!(op, Intrinsic::ForeignPointer | Intrinsic::CallAddr | Intrinsic::CallCode) && all.iter().any(|x| self.leads_on(ty(*x), &mut vec![]))
            }
            ExprKind::Call { callee, args, .. } => {
                let all: Vec<ExprId> = b.args[args].iter().map(|a| a.value).collect();
                let sig = match callee {
                    Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } => {
                        self.p.changeable.note(def);
                        self.p.fns.get(&def)
                    }
                    Callee::Value(_) => None,
                };
                let gives_an_address = || all.iter().any(|x| is_pointer(*x)) && sig.is_some_and(|s| matches!(s.ret.kind(), TyKind::Int(_)));
                let is_foreign = || sig.is_some_and(|s| s.c.is_some()) && !matches!(callee, Callee::Fn { def, .. } if self.p.may_keep_by_hand(def));
                let allocates = || sig.is_none_or(|s| s.needs.iter().any(|n| self.is_alloc(*n)));
                let changes_what_is_behind = || b.args[args].iter().any(|a| a.mode == Mode::Mut && is_behind(a.value) && (allocates() || all.iter().any(|x| *x != a.value && carries(*x))));
                gives_an_address() || beside_a_pointer(&all) || is_foreign() && all.iter().any(|x| !self.is_lent_to_c(ty(*x))) || changes_what_is_behind()
            }
            ExprKind::Assign { place, value } => is_behind(place) && carries(value),
            _ => false,
        }
    }
    fn leaves_an_address(&self, b: &Body, e: ExprId) -> bool {
        match b.exprs[e].kind {
            ExprKind::Tuple(all) => b.expr_lists[all].iter().any(|x| self.leaves_an_address(b, *x)),
            ExprKind::Intrinsic { op: Intrinsic::ForeignClosure, .. } => self.is_so(Question::SomeMakeByHand),
            ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut | Intrinsic::SlicePtr, .. } if !self.is_so(Question::SomeMakeByHand) => match b.exprs[e].ty.kind() {
                TyKind::Ptr(of) => !matches!(of.erase_views().kind(), TyKind::Fn(_) | TyKind::Closure(..)) && self.leads_on(of, &mut vec![]),
                _ => true,
            },
            _ => !self.is_lent_to_c(b.exprs[e].ty),
        }
    }
    fn is_lent_to_c(&self, t: Ty) -> bool {
        if !self.leads_on(t, &mut vec![]) {
            return true;
        }
        if self.is_so(Question::SomeMakeByHand) {
            return false;
        }
        match t.kind() {
            TyKind::Str => true,
            TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) => !self.leads_on(x, &mut vec![]),
            TyKind::Adt(d, _) if ["CStr", "WStr"].iter().any(|name| self.p.is_named_in_std(d, name)) => true,
            _ => false,
        }
    }
    fn leads_on(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        match t.kind() {
            TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) => false,
            TyKind::Array(x, _) => self.leads_on(x, open),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| self.leads_on(*t, open)),
            TyKind::Adt(..) if open.contains(&t) => false,
            TyKind::Adt(d, args) if open.len() <= MOST_TYPES => {
                open.push(t);
                self.p.adts.get(&d).is_none_or(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.leads_on(self.mono(f.ty, args), open)))
            }
            _ => true,
        }
    }

    fn is_start(&self, d: DefId) -> bool {
        d.is_some() && (d == self.lang.outside || d == self.lang.threads_start)
    }
    fn mentions_a_start(&self, d: DefId) -> bool {
        let starts = |e: &Expr| match e.kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } | ExprKind::FnItem(def, _) => self.is_start(def),
            _ => false,
        };
        !self.p.is_std(d) && unrecorded(Instead::ComparedAfterEachEdit, || self.bodies.body(d).is_some_and(|b| b.exprs.iter().any(starts)))
    }
    fn starts_threads(&self) -> bool {
        *self.t.starts_threads.get_or_init(|| self.finds_a_start())
    }
    fn finds_a_start(&self) -> bool {
        self.p.fns.iter_from(self.p.library.fns).map(|f| *f.0).chain(self.p.tests.iter().copied()).any(|d| self.mentions_a_start(d))
    }
    pub fn lends_texts_anew(&self, changed: &[Read]) -> bool {
        let starts_now = |d: DefId| self.mentions_a_start(d);
        let is_other = match self.t.starts_threads.get() {
            Some(false) => par_map(changed.len(), 32, |i| matches!(changed[i].what(), What::Body(d) if starts_now(d))).contains(&true),
            Some(true) => !self.finds_a_start(),
            None => false,
        };
        is_other || self.t.called_by_others.get().is_some_and(|all| *all != self.find_called_by_others())
    }
    fn called_by_others(&self) -> &[DefId] {
        self.t.called_by_others.get_or_init(|| self.find_called_by_others())
    }
    fn find_called_by_others(&self) -> Vec<DefId> {
        let p = self.p;
        let of_a_type = |i: &Impl| !matches!(i.of, ImplOf::Inherent);
        let methods = p.impls.iter_from(p.library.impls).filter(|(d, i)| of_a_type(i) && !p.is_std(**d)).flat_map(|(_, i)| i.methods.values().copied());
        let for_c = p.fns.iter_from(p.library.fns).filter(|(d, f)| matches!(f.c, Some(CFn::Called { .. })) && !p.is_std(**d)).map(|(d, _)| *d);
        let mut all: Vec<DefId> = methods.chain(for_c).collect();
        all.sort_unstable();
        all
    }
    pub fn makes_what_nobody_owns(&self, d: DefId) -> bool {
        d == self.lang.vec_leak || self.is_so(Question::Does(Asked::Leaves, (d, None))) && self.turns.regions.hands_out_memory(d)
    }
    fn leaves(&self, b: &Body, info: &scan::Info, block: ExprId, returns: bool, at: &mut dyn Instance) -> Habits {
        let mut kept = BitSet::default();
        if returns {
            handed_out(b, block, &mut kept);
        }
        let mut found = Habits::default();
        self.leaves_at(b, info, block, &mut kept, at, &mut found);
        found
    }
    fn leaves_at(&self, b: &Body, info: &scan::Info, e: ExprId, kept: &mut BitSet, at: &mut dyn Instance, found: &mut Habits) {
        if found.leaves {
            return;
        }
        let x = &b.exprs[e];
        let makes = match x.kind {
            ExprKind::Call { callee: c, args, .. } => {
                let to = at.callee(c);
                to.into_iter().for_each(|d| self.p.changeable.note(d));
                let sig = to.and_then(|d| self.p.fns.get(&d));
                if let Some(d) = to
                    && !found.calls.contains(&d)
                    && sig.is_some_and(|sig| sig.needs.iter().any(|n| self.is_alloc(*n)))
                {
                    found.calls.push(d);
                }
                sig.is_none_or(|sig| !sig.needs.is_empty()) || b.args[args].iter().any(|a| self.runs_code(at.ty(b.exprs[a.value].ty), &mut vec![]))
            }
            ExprKind::VecLit(l) => !b.expr_lists[l].is_empty(),
            ExprKind::VecRepeat(..) | ExprKind::Interp { scratch: false, .. } | ExprKind::Coerce(Coercion::StrToString | Coercion::SliceToVec, _) => true,
            ExprKind::Coerce(Coercion::Closure, _) => matches!(x.ty.kind(), TyKind::Fn(f) if f.kind == FnKind::Owned),
            _ => false,
        };
        if let Some((_, t)) = caught(b, e)
            && !kept.contains(e.0 as usize)
            && self.owns(at.ty(t)) != Owns::Nothing
        {
            return found.leaves = true;
        }
        if makes && !kept.contains(e.0 as usize) {
            found.leaves = match self.owns(at.ty(x.ty)) {
                Owns::Nothing => false,
                Owns::Buffers => !info.loose.contains_key(&e),
                Owns::Nested => true,
            };
        }
        match x.kind {
            ExprKind::Closure(_) => {}
            ExprKind::Block { stmts, tail } => {
                for s in &b.stmts[stmts] {
                    if let StmtKind::Let { pat, init, .. } = s.kind
                        && init.is_some()
                        && let PatKind::Bind { local, .. } = b.pats[pat].kind
                        && (info.released.contains(local.0 as usize) && !info.lasting.contains(local.0 as usize) || info.freed.contains(local.0 as usize))
                        && self.owns(at.ty(b.exprs[init].ty)) <= Owns::Buffers
                    {
                        found.strays |= self.may_leave_a_part(b, init, at);
                        whole(b, init, kept);
                    }
                    if let StmtKind::Let { pat, init, .. } = s.kind
                        && init.is_some()
                        && let PatKind::Bind { local, .. } = b.pats[pat].kind
                        && b.locals[local].kind == LocalKind::Var
                        && !kept.contains(init.0 as usize)
                        && let t = at.ty(b.locals[local].ty)
                        && self.owns(t) == Owns::Nested
                        && self.goes_back_alone(t, &mut vec![])
                    {
                        return found.leaves = true;
                    }
                    scan::stmt_children(s, &mut |x| self.leaves_at(b, info, x, kept, at, found));
                    if matches!(s.kind, StmtKind::Provide { service, .. } if self.is_alloc(service)) {
                        return;
                    }
                }
                if tail.is_some() {
                    self.leaves_at(b, info, tail, kept, at, found);
                }
            }
            ExprKind::Assign { place, value } => {
                if matches!(b.exprs[place].kind, ExprKind::Local(l) if info.released.contains(l.0 as usize) && !info.lasting.contains(l.0 as usize) || info.freed.contains(l.0 as usize)) && let owned = self.owns(at.ty(b.exprs[value].ty))
                    && owned <= Owns::Buffers
                {
                    found.strays |= owned == Owns::Buffers;
                    whole(b, value, kept);
                }
                self.leaves_at(b, info, place, kept, at, found);
                self.leaves_at(b, info, value, kept, at, found);
            }
            _ => scan::children(b, e, &mut |x| self.leaves_at(b, info, x, kept, at, found)),
        }
    }
}

#[derive(Default)]
struct Course {
    made: bool,
    fails: bool,
    late: bool,
    strays: bool,
}
impl Course {
    fn may_fail(&mut self) {
        self.fails = true;
        self.late |= self.made;
        self.may_leave();
    }
    fn may_leave(&mut self) {
        self.strays |= self.made;
    }
}
impl<'a> Cx<'a> {
    fn may_leave_a_part(&self, b: &Body, e: ExprId, at: &mut dyn Instance) -> bool {
        let mut course = Course::default();
        self.follow(b, e, at, &mut course);
        course.strays
    }
    fn follow(&self, b: &Body, e: ExprId, at: &mut dyn Instance, c: &mut Course) {
        let mut inside = |of: ExprId, c: &mut Course| scan::children(b, of, &mut |x| self.follow(b, x, at, c));
        match b.exprs[e].kind {
            ExprKind::Closure(_) => return,
            ExprKind::Propagate { call, .. } => {
                inside(call, c);
                c.may_fail();
            }
            ExprKind::PropagateResult { .. } | ExprKind::Fail { .. } => {
                inside(e, c);
                c.may_fail();
            }
            ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. } => {
                let failed = std::mem::take(&mut c.fails);
                inside(e, c);
                c.late |= c.fails && c.made;
                c.fails |= failed;
            }
            ExprKind::PropagateOption(_) | ExprKind::Return(_) | ExprKind::Break { .. } | ExprKind::Continue { .. } => {
                inside(e, c);
                c.may_leave();
            }
            ExprKind::VecLit(l) if !b.expr_lists[l].is_empty() => {
                c.made = true;
                inside(e, c);
            }
            _ => inside(e, c),
        }
        c.made |= caught(b, e).is_some_and(|(_, t)| self.owns(at.ty(t)) != Owns::Nothing);
        c.made |= self.owns(at.ty(b.exprs[e].ty)) != Owns::Nothing && !matches!(b.exprs[e].kind, ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..));
    }
}

fn whole(b: &Body, e: ExprId, kept: &mut BitSet) {
    kept.insert(e.0 as usize);
    match b.exprs[e].kind {
        ExprKind::Coerce(_, x) | ExprKind::Propagate { call: x, .. } | ExprKind::PropagateOption(x) => whole(b, x, kept),
        ExprKind::Adt { fields, .. } => b.field_inits[fields].iter().for_each(|i| whole(b, i.value, kept)),
        ExprKind::Tuple(l) | ExprKind::Array(l) | ExprKind::VecLit(l) => b.expr_lists[l].iter().for_each(|x| whole(b, *x, kept)),
        ExprKind::Block { tail, .. } if tail.is_some() => whole(b, tail, kept),
        ExprKind::If { then, els, .. } => {
            whole(b, then, kept);
            if els.is_some() {
                whole(b, els, kept);
            }
        }
        ExprKind::Match { arms, .. } => b.arms[arms].iter().for_each(|a| whole(b, a.body, kept)),
        _ => {}
    }
}

pub(crate) fn caught(b: &Body, e: ExprId) -> Option<(ExprId, Ty)> {
    let (ExprKind::Catch { value, .. } | ExprKind::ElseFail { value, .. } | ExprKind::ToResult(value)) = b.exprs[e].kind else { return None };
    match b.exprs[value].kind {
        ExprKind::Call { fails, .. } => Some((value, fails)),
        _ => None,
    }
}

fn handed_out(b: &Body, block: ExprId, kept: &mut BitSet) {
    let mut out = vec![block];
    within(b, block, &mut |e| if let ExprKind::Return(v) | ExprKind::Fail { value: v, .. } = b.exprs[e].kind && v.is_some() { out.push(v) });
    let mut given = BitSet::default();
    for e in out {
        whole(b, e, kept);
        gives(b, e, &mut given);
    }
    let mut changed = true;
    while changed {
        changed = false;
        within(b, block, &mut |e| {
            let mut hand = |x: ExprId, l: LocalId, changed: &mut bool| {
                if given.contains(l.0 as usize) && !kept.contains(x.0 as usize) {
                    whole(b, x, kept);
                    gives(b, x, &mut given);
                    *changed = true;
                }
            };
            match b.exprs[e].kind {
                ExprKind::Block { stmts, .. } => {
                    for s in &b.stmts[stmts] {
                        if let StmtKind::Let { pat, init, .. } = s.kind
                            && init.is_some()
                            && let PatKind::Bind { local, .. } = b.pats[pat].kind
                        {
                            hand(init, local, &mut changed);
                        }
                    }
                }
                ExprKind::Assign { place, value } => {
                    if let Some(l) = scan::root_local(b, place) {
                        hand(value, l, &mut changed);
                    }
                }
                ExprKind::Call { args, .. } if b.args[args].first().is_some_and(|a| a.mode == Mode::Mut) => {
                    let args = &b.args[args];
                    if let Some(l) = scan::root_local(b, args[0].value) {
                        args[1..].iter().filter(|a| a.mode == Mode::Move).for_each(|a| hand(a.value, l, &mut changed));
                    }
                }
                _ => {}
            }
        });
    }
}
fn gives(b: &Body, e: ExprId, out: &mut BitSet) {
    match b.exprs[e].kind {
        ExprKind::Local(l) => _ = out.insert(l.0 as usize),
        ExprKind::Coerce(_, x) => gives(b, x, out),
        ExprKind::Adt { fields, .. } => b.field_inits[fields].iter().for_each(|i| gives(b, i.value, out)),
        ExprKind::Tuple(l) | ExprKind::Array(l) | ExprKind::VecLit(l) => b.expr_lists[l].iter().for_each(|x| gives(b, *x, out)),
        ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode == Mode::Move).for_each(|a| gives(b, a.value, out)),
        ExprKind::Block { tail, .. } if tail.is_some() => gives(b, tail, out),
        ExprKind::If { then, els, .. } => {
            gives(b, then, out);
            if els.is_some() {
                gives(b, els, out);
            }
        }
        ExprKind::Match { arms, .. } => b.arms[arms].iter().for_each(|a| gives(b, a.body, out)),
        _ => {}
    }
}

impl<'a, 'c: 'a> Instance for Fx<'a, 'c> {
    fn ty(&mut self, t: Ty) -> Ty {
        self.mono(t)
    }
    fn callee(&mut self, c: Callee) -> Option<DefId> {
        match c {
            Callee::Fn { def, .. } => Some(def),
            Callee::Trait { method, args, .. } => {
                let args = self.mono_list(args);
                Some(self.resolve_trait(method, args).map_or(method, |r| r.0))
            }
            _ => None,
        }
    }
}

fn replaced(b: &Body, e: ExprId) -> ExprId {
    if let ExprKind::Assign { place, .. } = b.exprs[e].kind { place } else { e }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn eval_turn(&mut self, e: ExprId, dst: Option<Addr>) -> Place {
        if self.b.dead() {
            return self.eval(e, dst);
        }
        let Some(turn) = self.takes_back(e) else { return self.eval(e, dst) };
        let l = self.lay_of(e);
        let (depth, env) = (self.scopes.len(), self.frames[self.fr].env);
        if turn.fails {
            if self.cx.opts.closes_what_ended && turn.when != When::Always {
                return self.eval(e, dst);
            }
            let from = self.mark_arena(turn.when, self.cx.opts.closes_what_ended);
            self.defer(Action::TakeBack { from, when: turn.when, fails: true });
            let r = self.eval(e, dst);
            self.close_scopes(depth);
            return r;
        }
        let d = self.error_dst(l, dst);
        self.begin_turn(turn.when, self.is_turn_of_a_loop(e));
        let mut r = self.eval(e, d);
        self.frames[self.fr].env = env;
        if !self.b.dead() {
            r = self.settle(r, l);
            if l.ssa && !matches!(r, Place::Mem(_)) {
                r = Place::Val(self.read(r, l));
            }
        }
        self.close_scopes(depth);
        if self.b.dead() { self.dead_place(l) } else { r }
    }

    fn begin_turn(&mut self, when: When, is_loop: bool) {
        let service = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        let node = self.env_find(service);
        if when == When::Apart {
            let addr = self.make_record(service, node.ty, |s, at| s.default_handler(node.ty, at));
            if let Some(at) = addr.filter(|_| self.cx.is_heap(node.ty)) {
                self.give_a_first_piece(node.ty, at);
            }
            self.frames[self.fr].env = self.env_push_by(Provider::Turn, self.frames[self.fr].env, service, node.ty, addr);
            return;
        }
        let from = self.mark_arena(when, false);
        let at = from.at;
        self.defer(Action::TakeBack { from, when, fails: false });
        let (When::Alone, true, Some(outer)) = (when, is_loop, node.addr) else { return };
        let lay = self.lay(node.ty);
        let own = self.temp(lay).kept();
        let used = self.b.join(1);
        let (marked, apart) = (self.b.join(0), self.b.join(0));
        let nothing = self.b.size(0);
        let is_apart = self.b.cmp(Cc::Eq, at, nothing);
        self.b.branch(is_apart, apart, marked, Hint::Unlikely);
        self.b.seal(marked);
        let p = self.pointer(outer);
        self.b.goto(used, &[p]);
        self.b.seal(apart);
        self.default_handler(node.ty, Some(own));
        let p = self.pointer(own);
        self.b.goto(used, &[p]);
        let p = self.b.seal(used);
        self.defer(Action::EndTurn { at, own, ty: node.ty });
        self.frames[self.fr].env = self.env_push_by(Provider::Turn, self.frames[self.fr].env, service, node.ty, Some(Addr::ptr(p[0])));
    }
    fn default_handler(&mut self, record: Ty, at: Option<Addr>) {
        let TyKind::Closure(_, _, parts) = record.kind() else { unreachable!() };
        self.default_value(parts[0], at);
    }
    pub fn end_turn(&mut self, at: Value, own: Addr, record: Ty) {
        let (after, apart) = (self.b.join(0), self.b.join(0));
        let nothing = self.b.size(0);
        let is_apart = self.b.cmp(Cc::Eq, at, nothing);
        self.b.branch(is_apart, apart, after, Hint::Unlikely);
        self.b.seal(apart);
        self.release_handler(Ty::tuple(&[Ty::new(TyKind::Service(self.cx.lang.alloc, &[])), record]), own);
        self.b.goto(after, &[]);
        self.b.seal(after);
    }

    fn arena_operand(&mut self) -> Operand {
        let node = self.env_find(Ty::new(TyKind::Service(self.cx.lang.alloc, &[])));
        let (place, lay) = self.handler_value(node);
        Operand { place, lay, mode: Mode::Mut }
    }
    fn mark_arena(&mut self, when: When, stays_open: bool) -> Stand {
        let lang = &self.cx.lang;
        let mark = if stays_open { lang.arena_mark_in_line } else if when == When::Always { lang.arena_mark } else { lang.arena_mark_alone };
        Stand { at: self.ask_arena(mark, Mode::Mut), chunks: self.ask_arena(self.cx.lang.arena_chunks, Mode::Read) }
    }
    pub fn has_made(&mut self, block: Value, count: Value, item: crate::layout::Lay) -> Value {
        let (at, size) = (self.b.number_of(block), self.b.size(item.size as i64));
        let bytes = self.b.bin(dream_ir::BinOp::Mul, count, size);
        let (word, out) = (self.lay(Ty::USIZE), self.frames[self.fr].out);
        let mut ops = vec![Operand { mode: Mode::Read, ..self.arena_operand() }];
        ops.extend([at, bytes].map(|v| Operand { place: Place::Val(Vals::of(&[v])), lay: word, mode: Mode::Read }));
        let (apart, is) = (std::mem::take(&mut self.apart), self.lay(Ty::BOOL));
        let is_own = self.current_alloc().is_some_and(|record| self.cx.is_own_arena(record));
        let asked = if is_own { self.cx.lang.arena_has_made } else { self.cx.lang.shared_arena_has_made };
        let made = self.call_def(asked, &[], ops, is, None, out);
        self.apart = apart;
        self.read(made, is)[0]
    }
    fn ask_arena(&mut self, def: DefId, mode: Mode) -> Value {
        let (arena, word, out) = (Operand { mode, ..self.arena_operand() }, self.lay(Ty::USIZE), self.frames[self.fr].out);
        let apart = std::mem::take(&mut self.apart);
        let at = self.call_def(def, &[], vec![arena], word, None, out);
        self.apart = apart;
        self.read(at, word)[0]
    }
    pub fn take_back(&mut self, from: Stand, when: When) {
        let lang = &self.cx.lang;
        let spoils = self.cx.opts.returning == Returning::Everywhere;
        let def = if spoils { lang.arena_take_back_spoiled } else if when == When::Always { lang.arena_take_back } else { lang.arena_take_back_alone };
        let (arena, word, unit, out) = (self.arena_operand(), self.lay(Ty::USIZE), self.lay(Ty::UNIT), self.frames[self.fr].out);
        let mut ops = vec![arena];
        ops.extend([from.at, from.chunks].map(|v| Operand { place: Place::Val(Vals::of(&[v])), lay: word, mode: Mode::Read }));
        if spoils {
            let whenever = self.b.iconst(Type::B1, (when == When::Always) as i64);
            ops.push(Operand { place: Place::Val(Vals::of(&[whenever])), lay: self.lay(Ty::BOOL), mode: Mode::Read });
        }
        let apart = std::mem::take(&mut self.apart);
        self.call_def(def, &[], ops, unit, None, out);
        self.apart = apart;
    }

    fn takes_back(&mut self, e: ExprId) -> Option<Turn> {
        if self.cx.opts.returning == Returning::Never || self.cx.lang.arena_mark.is_none() {
            return None;
        }
        let record = self.env_type(self.cx.alloc_service())?;
        let is_arena = self.cx.is_own_arena(record);
        let turn = if is_arena || self.cx.is_heap(record) { self.turn_in(e, is_arena) } else { None };
        self.note_growth(e, record, turn.is_some_and(|_| is_arena));
        turn
    }
    pub(crate) fn turn_in(&mut self, e: ExprId, is_arena: bool) -> Option<Turn> {
        let returning = self.cx.opts.returning;
        let def = self.frames[self.fr].def;
        let b = self.body();
        if self.frames[self.fr].info.by_hand || self.cx.p.frees_by_hand(def) {
            return None;
        }
        let is_body = e == b.value.0;
        if is_body && self.cx.p.is_main(def) {
            return None;
        }
        if self.frames[self.fr].info.jumps > 0 && jumps_in(b, e) {
            return None;
        }
        if returning == Returning::Useful && !self.leaves_garbage(e, is_arena) {
            return None;
        }
        if self.may_keep_by_hand(e) {
            return None;
        }
        let is_loop = self.is_turn_of_a_loop(e);
        if !is_arena && (self.cx.p.is_std(def) || is_loop && self.gives_back_what_came_in(e)) {
            return None;
        }
        let when = match self.runs_quietly(e)? {
            When::Apart if !is_loop => return None,
            _ if !is_arena && !is_loop => return None,
            _ if !is_arena => When::Apart,
            when => when,
        };
        if !(is_body && self.cx.owns(self.type_of(e)) != Owns::Nothing) && self.cx.ends_with(def, e, Leaving::Anyhow) {
            return Some(Turn { when, fails: false });
        }
        let fails = is_body && (returning == Returning::Everywhere || self.fails_late(e)) && self.cx.ends_with(def, e, Leaving::ByFailing);
        fails.then_some(Turn { when, fails })
    }
    fn may_keep_by_hand(&mut self, e: ExprId) -> bool {
        let (cx, def) = (self.cx, self.frames[self.fr].def);
        if !cx.is_so(Question::SomeKeep) {
            return false;
        }
        let mut out = Paths { asked: Asked::Keeps, ..Paths::default() };
        cx.paths_at(self.body(), e, false, self, &mut out);
        cx.keeps_by_hand(def) || out.does || out.calls.into_iter().any(|c| cx.is_so(Question::Does(Asked::Keeps, c)))
    }
    fn gives_back_what_came_in(&mut self, e: ExprId) -> bool {
        let (cx, b, def) = (self.cx, self.body(), self.frames[self.fr].def);
        let known = self.homes_here();
        let Some(outside) = known.as_ref().as_ref() else { return false };
        let within_turn = cx.homes_within(def, e);
        let Some(inside) = within_turn.as_ref().as_ref() else { return true };
        let mut nodes = vec![];
        within(b, e, &mut |x| nodes.push(x));
        let mine = bound_in(b, e);
        let is_from_outside = |x: ExprId| scan::root_local(b, x).is_some_and(|l| !mine.contains(l.0 as usize));
        let is_caught_here = |x: (ExprId, Ty)| nodes.contains(&x.0) && !inside.fails_with_ours(x.0);
        if outside.caught().filter(|x| is_caught_here(*x)).any(|x| cx.owns(self.mono(x.1)) != Owns::Nothing) {
            return true;
        }
        for x in nodes {
            if outside.whose_goes_with_a_task(x) != inside.whose_goes_with_a_task(x) || outside.lends_the_alloc_of(x) != inside.lends_the_alloc_of(x) || outside.whose_made(x).is_some() && outside.whose_made(x) != inside.whose_made(x) && cx.owns(self.type_of(x)) != Owns::Nothing || outside.whose_replaced(x) != inside.whose_replaced(x) && cx.owns(self.type_of(replaced(b, x))) != Owns::Nothing {
                return true;
            }
            if let ExprKind::Closure(c) = b.exprs[x].kind
                && (!b.closures[c].moves || crate::begun::begun_of(b, c).is_some())
                && b.closures[c].captures.iter().any(|q| q.mode == Mode::Move && !q.ghost && !inside.takes_as_in(c, q.local, outside) && cx.owns(self.mono(b.locals[q.local].ty)) != Owns::Nothing)
            {
                return true;
            }
            if let ExprKind::Closure(c) = b.exprs[x].kind
                && b.closures[c].moves
                && b.closures[c].captures.iter().any(|q| q.mode == Mode::Move && !q.ghost && inside.is_captured_from_elsewhere(c, q.local) && cx.owns_in_place(self.mono(b.locals[q.local].ty)))
            {
                return true;
            }
            if let ExprKind::Closure(c) = b.exprs[x].kind
                && outside.stays_until_over(c).chain(outside.over_with(c).map(|x| x.0)).any(|l| inside.is_captured_from_elsewhere(c, l) && !outside.is_captured_from_elsewhere(c, l) && cx.owns_in_place(self.mono(b.locals[l].ty)))
            {
                return true;
            }
            let is_tried = outside.hands_ours_out(x) && !inside.hands_ours_out(x) && cx.owns(self.type_of(x)) != Owns::Nothing;
            let fails = outside.loses_our_errors(x) && !inside.loses_our_errors(x);
            if is_tried || fails || matches!(b.exprs[x].kind, ExprKind::Closure(c) if outside.fails_with_our_errors(c) && !inside.fails_with_our_errors(c)) {
                return true;
            }
            let written = replaced(b, x);
            if outside.is_ours(x) && !inside.is_ours(x) && cx.owns(self.type_of(written)) != Owns::Nothing {
                return true;
            }
            if let ExprKind::Call { args, .. } = b.exprs[x].kind
                && b.args[args].iter().any(|a| a.mode != Mode::Read && is_from_outside(a.value) && cx.owns(self.type_of(a.value)) != Owns::Nothing)
            {
                return true;
            }
        }
        b.locals.iter_enumerated().any(|(l, _)| outside.dies(l) && !inside.dies_as_in(l, outside) && (outside.whose(l) == Some(Whose::Each) || cx.owns(self.mono(b.locals[l].ty)) != Owns::Nothing))
    }
    fn fails_late(&mut self, e: ExprId) -> bool {
        let (cx, b) = (self.cx, self.body());
        let mut course = Course::default();
        cx.follow(b, e, self, &mut course);
        course.late
    }

    pub(crate) fn is_turn_of_a_loop(&self, e: ExprId) -> bool {
        self.frames[self.fr].info.turns.contains(e.0 as usize)
    }
    pub(crate) fn leaves_garbage(&mut self, e: ExprId, marks: bool) -> bool {
        let (cx, b, info) = (self.cx, self.body(), self.frames[self.fr].info);
        let found = cx.leaves(b, info, e, false, self);
        found.leaves || marks && found.strays || found.calls.iter().any(|d| !cx.is_so(Question::IsTidy(*d, marks)))
    }

    fn runs_quietly(&mut self, e: ExprId) -> Option<When> {
        let b = self.body();
        let mine = bound_in(b, e);
        let mut nodes = vec![];
        within(b, e, &mut |x| nodes.push(x));
        let mut holds = Holds::default();
        let mut open = vec![];
        let mut used: Vec<Ty> = vec![];
        let mut seen = BitSet::default();
        for x in nodes {
            let mut needs = vec![];
            match b.exprs[x].kind {
                ExprKind::Yield(_) => return None,
                ExprKind::Local(l) if !mine.contains(l.0 as usize) && seen.insert(l.0 as usize) => {
                    let t = match self.frames[self.fr].binds.get(l) {
                        Some(bind) => bind.lay.ty,
                        None => self.mono(b.locals[l].ty),
                    };
                    self.cx.held_by(t, &mut open, &mut holds);
                }
                ExprKind::Call { callee, .. } => match callee {
                    Callee::Fn { def, args } => needs = self.cx.needs(def, self.mono_list(args)),
                    Callee::Trait { method, args, .. } => {
                        let args = self.mono_list(args);
                        needs = match self.resolve_trait(method, args) {
                            Some((d, a)) => self.cx.needs(d, a),
                            None => self.cx.needs(method, args),
                        };
                    }
                    Callee::Service { service, method, args } => {
                        needs = self.cx.needs(method, self.mono_list(args));
                        needs.push(self.mono(service));
                        let t = self.type_of(x);
                        self.cx.held_by(t, &mut open, &mut holds);
                    }
                    Callee::Value(_) => {}
                },
                ExprKind::FnItem(def, args) => needs = self.cx.needs(def, self.mono_list(args)),
                _ => {}
            }
            needs.into_iter().for_each(|n| if !used.contains(&n) { used.push(n) });
        }
        used.retain(|s| !self.cx.is_alloc(*s));
        for s in &used {
            if let Some(record) = self.env_type(*s) {
                self.cx.held_by(record, &mut open, &mut holds);
            }
        }
        if holds.arena || holds.code {
            return Some(When::Apart);
        }
        Some(if used.is_empty() && !holds.service && !self.waits(b, e) { When::Always } else { When::Alone })
    }
    fn waits(&mut self, b: &Body, e: ExprId) -> bool {
        let (cx, mut out) = (self.cx, Paths::default());
        cx.paths_at(b, e, cx.p.is_std(self.frames[self.fr].def), self, &mut out);
        out.does || out.calls.into_iter().any(|c| cx.is_so(Question::Does(Asked::Waits, c)))
    }
    pub fn lends_texts(&mut self, e: ExprId) -> bool {
        let cx = self.cx;
        if !cx.starts_threads() {
            return false;
        }
        let mut out = Paths { asked: Asked::Lends, ..Paths::default() };
        cx.paths_at(self.body(), e, false, self, &mut out);
        out.does || out.calls.into_iter().any(|c| cx.is_so(Question::Does(Asked::Lends, c))) || cx.called_by_others().iter().any(|d| cx.is_so(Question::Does(Asked::Lends, (*d, None))))
    }
}
