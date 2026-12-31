use crate::calls_any;
use crate::ctx::{When, Why};
use crate::exec::{Exec, Shown, Whole};
use crate::ops::{Key, Ops, Place, Proj};
use crate::visit::{Change, any_within, bound_within, children};
use crate::words::{Names, Words};
use crate::shared::{Shared, Source, frees_unseen, holds_elements, model_of, owner, stirs_alone};
use crate::term::{Arena, K, Op, Sort, T};
use dream_base::{FxHashMap, FxHashSet, List, Span, sym};
use dream_sema::resolve;
use dream_thir::reads::{Read, note};
use dream_thir::*;

pub mod guard;
pub mod parts;
use guard::{Gained, Passed, Speaking, is_atomic};
use parts::{Counted, Kind, Loan, Through};

fn takes_out(op: Intrinsic, e: &Expr) -> bool {
    match op {
        Intrinsic::PtrLoad => !matches!(e.ty.kind(), TyKind::MutRef(_) | TyKind::View(_)),
        Intrinsic::PtrMove | Intrinsic::PtrCopy | Intrinsic::Dispose => true,
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum State {
    Within,
    Inside,
    Ready,
    Owned,
    Lasting,
    Standing,
    Lent,
    Guards,
    Fixed,
    Alone,
}
impl State {
    const NAMED: [State; 4] = [State::Within, State::Inside, State::Ready, State::Owned];
    fn endures(self) -> bool {
        matches!(self, State::Lasting | State::Standing | State::Lent | State::Guards | State::Fixed)
    }
    fn name(self) -> &'static str {
        match self {
            State::Within => "within",
            State::Inside => "inside",
            State::Ready => "ready",
            State::Owned => "owned",
            State::Lasting => "lasting",
            State::Standing => "standing",
            State::Lent => "lent",
            State::Guards => "guards",
            State::Fixed => "fixed",
            State::Alone => "alone",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Whose {
    Lent,
    Kept,
    Copied,
}
impl Whose {
    fn serves(self, asked: Whose) -> bool {
        asked == Whose::Lent || self == asked
    }
}

#[derive(Clone, Copy)]
struct Mark {
    state: State,
    memory: T,
    base: T,
    of: Ty,
    from: T,
    count: T,
    known: T,
    shown: bool,
    whose: Whose,
    stays: bool,
    told: bool,
}

#[derive(Clone, Copy)]
struct Mine {
    memory: T,
    base: T,
    block: bool,
    from: T,
    to: T,
    known: T,
    shown: bool,
    whose: Whose,
}

struct Given {
    from: T,
    to: T,
    when: T,
    base: T,
    ways: Vec<([usize; 2], T)>,
}

#[derive(Clone, Copy)]
struct Carried {
    memory: T,
    to: T,
    earlier: T,
    from: T,
    count: T,
}

#[derive(Clone, Copy, PartialEq)]
enum Handing {
    Nothing,
    Place,
    Value,
}
pub struct Memory {
    pub on: bool,
    pub now: T,
    pub contents: T,
    pub blind: bool,
    pub assuming: bool,
    pub hidden: bool,
    pub only_asks: bool,
    pub plain: bool,
    whose: Whose,
    at_once: ExprId,
    lending: bool,
    through: bool,
    by_parts: bool,
    covering: bool,
    written: bool,
    only_bits: bool,
    taking: bool,
    refilling: bool,
    emptied: Vec<(T, Ty, T)>,
    moved_out: FxHashSet<T>,
    refilled: FxHashMap<(T, T), T>,
    handed: Vec<(T, Ty, T)>,
    handing: Handing,
    pub provided: T,
    held: FxHashSet<T>,
    turned: FxHashSet<T>,
    fields: Vec<(Ty, u32)>,
    parted_at: FxHashSet<T>,
    laid: FxHashSet<T>,
    seen_there: Vec<(T, T, Ty, T, T)>,
    pub speaking: Option<Speaking>,
    passed: Passed,
    gained: Gained,
    unfolds: u32,
    turning: T,
    pub earlier: T,
    answers: FxHashMap<((State, Whose), [bool; 8], [T; 7]), T>,
    work: u32,
    marks: Vec<Mark>,
    marked: FxHashSet<T>,
    every: Vec<(Mark, Vec<T>)>,
    mine: Vec<Mine>,
    given: Vec<Given>,
    own_words: bool,
    told: bool,
    starts: bool,
    pub repeats: bool,
    lent: Vec<(T, bool)>,
    ranges: Vec<(Ty, T, T, Kind)>,
    looked_at: Vec<T>,
    loans: Vec<Loan>,
    looks_at: Option<(ExprId, Vec<ExprId>)>,
    counted: Counted,
    rooms: FxHashSet<T>,
    led_back: FxHashSet<T>,
    kin: FxHashMap<T, Vec<T>>,
    views: FxHashMap<T, Vec<T>>,
    sees: FxHashSet<T>,
    seen_first: FxHashMap<(T, T, Ty), T>,
    loaded_from: FxHashMap<T, T>,
    looking: bool,
    beside: Vec<(T, Vec<T>)>,
    gave: Vec<T>,
    pub passes: bool,
    carried: Vec<Carried>,
    shown_to: FxHashMap<T, Vec<T>>,
    owned: FxHashSet<T>,
    slots: FxHashSet<T>,
    lies_at: FxHashMap<T, T>,
    carrying: FxHashMap<Ty, bool>,
    texts: FxHashMap<T, bool>,
    reaching: FxHashMap<Ty, bool>,
    begun: FxHashMap<T, u32>,
    parted: std::collections::BTreeSet<u32>,
    assumed: FxHashMap<T, (u32, u32)>,
}
impl Memory {
    pub fn parts_at(&mut self, node: u32) {
        if self.on {
            self.parted.insert(node);
        }
    }
    pub fn speaks_of_each(&self) -> bool {
        !self.every.is_empty()
    }
    fn surely(&self, known: T) -> T {
        match self.assumed.get(&known) {
            Some((from, to)) if self.parted.range(from..to).next().is_none() => Arena::TRUE,
            _ => known,
        }
    }
    pub fn whose(&self) -> [FxHashSet<T>; 2] {
        [self.owned.clone(), self.held.clone()]
    }
    pub fn belongs_again(&mut self, whose: [FxHashSet<T>; 2]) {
        [self.owned, self.held] = whose;
    }
    pub fn nothing_is_passed(&mut self) {
        self.gave.clear();
        self.lent.clear();
        self.ranges.clear();
        self.beside.clear();
        self.handed.clear();
        self.looked_at.clear();
    }
}

impl Default for Memory {
    fn default() -> Memory {
        Memory { on: false, now: Arena::TRUE, contents: Arena::TRUE, blind: false, earlier: Arena::TRUE, answers: FxHashMap::default(), work: 0, carried: vec![], shown_to: FxHashMap::default(), assuming: false, hidden: false, only_asks: false, plain: false, whose: Whose::Lent, at_once: ExprId::NONE, lending: false, through: false, by_parts: false, covering: false, written: false, only_bits: false, taking: false, refilling: false, emptied: vec![], moved_out: FxHashSet::default(), refilled: FxHashMap::default(), handed: vec![], handing: Handing::Nothing, provided: Arena::TRUE, held: FxHashSet::default(), turned: FxHashSet::default(), fields: vec![], parted_at: FxHashSet::default(), laid: FxHashSet::default(), seen_there: vec![], speaking: None, passed: Passed::default(), gained: Gained::default(), unfolds: 0, turning: T::NONE, marks: vec![], marked: FxHashSet::default(), every: vec![], mine: vec![], given: vec![], own_words: false, told: false, starts: false, repeats: false, lent: vec![], ranges: vec![], looked_at: vec![], loans: vec![], looks_at: None, counted: Counted::default(), rooms: FxHashSet::default(), led_back: FxHashSet::default(), kin: FxHashMap::default(), views: FxHashMap::default(), sees: FxHashSet::default(), seen_first: FxHashMap::default(), loaded_from: FxHashMap::default(), looking: false, beside: vec![], gave: vec![], passes: false, owned: FxHashSet::default(), slots: FxHashSet::default(), lies_at: FxHashMap::default(), carrying: FxHashMap::default(), reaching: FxHashMap::default(), texts: FxHashMap::default(), begun: FxHashMap::default(), parted: Default::default(), assumed: FxHashMap::default() }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Harmless,
    Shown,
    Taken,
    Changed,
    Raw,
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Loses {
    Nothing,
    Foreign,
    Values,
    Everything,
}
const MOST_FOLLOWED: usize = 2000;
const STEPS: u32 = 24;
const MOST_HELD: u32 = 60;
const LEAST_TO_SPLIT: u32 = 6;
const WORK: u32 = 300;
const MOST_LOOKED_AT: usize = 400;

const MOST_NEAR: usize = 6;
const MOST_JOINED: usize = 4;
const MOST_GIVEN: usize = 4;
const MOST_PASSED: u32 = 600;
const DEEPEST_VALUE: u32 = 6;

impl<'p> Shared<'p> {
    pub fn extent(&self, t: Ty) -> Option<(i128, i128)> {
        self.extent_within(t, DEEPEST_VALUE)
    }
    fn extent_within(&self, t: Ty, depth: u32) -> Option<(i128, i128)> {
        let depth = depth.checked_sub(1)?;
        let of_all = |all: &mut dyn Iterator<Item = Ty>| {
            let (mut size, mut align) = (0i128, 1i128);
            for t in all {
                let (s, a) = self.extent_within(t, depth)?;
                (size, align) = (size.checked_add(s)?, align.max(a));
            }
            Some((size.checked_add(align - 1)? / align * align, align))
        };
        let word = |many: i128| {
            let bytes = dream_base::word::bytes() as i128;
            (many * bytes, bytes)
        };
        Some(match t.kind() {
            TyKind::Bool => (1, 1),
            TyKind::Int(i) => (i.bits() as i128 / 8, (i.bits() as i128 / 8).min(16)),
            TyKind::Float(FloatTy::F16) => (2, 2),
            TyKind::Float(FloatTy::F32) | TyKind::Char => (4, 4),
            TyKind::Float(_) => (8, 8),
            TyKind::Ptr(_) => word(1),
            TyKind::Fn(f) => word(if f.kind == FnKind::Address { 1 } else { 2 }),
            TyKind::Array(x, n) => {
                let TyKind::ConstInt(n) = n.kind() else { return None };
                let (size, align) = self.extent_within(x, depth)?;
                (size.checked_mul(n)?, align)
            }
            TyKind::Tuple(ts) => return of_all(&mut ts.iter().copied()),
            TyKind::Adt(d, args) => {
                let a = self.p.adts.get(&d)?;
                if a.ordered || a.c.is_some() || a.align > 1 || self.p.lang.items.values().any(|i| *i == d) {
                    return None;
                }
                match &a.variants[..] {
                    [only] if !a.is_enum => return of_all(&mut only.fields.iter().map(|f| f.ty.subst(args))),
                    all if all.len() > 1 && all.len() <= 256 && all.iter().all(|v| v.fields.is_empty()) => (1, 1),
                    _ => return None,
                }
            }
            _ => return None,
        })
    }
    fn size(&self, t: Ty) -> Option<i128> {
        self.extent(t).map(|x| x.0)
    }
    fn alignment(&self, t: Ty) -> Option<i128> {
        match t.kind() {
            TyKind::Array(x, _) => self.alignment(x),
            _ => self.extent(t).map(|x| x.1),
        }
    }
    fn widest_alignment(&self, t: Ty, depth: u32) -> Option<i128> {
        let depth = depth.checked_sub(1)?;
        let of_all = |mut all: &mut dyn Iterator<Item = Ty>| (&mut all).try_fold(1, |most: i128, t| Some(most.max(self.widest_alignment(t, depth)?)));
        match t.kind() {
            TyKind::Array(x, _) => self.widest_alignment(x, depth),
            TyKind::Tuple(ts) => of_all(&mut ts.iter().copied()),
            TyKind::Adt(d, args) => {
                let a = self.p.adts.get(&d)?;
                let fields = of_all(&mut a.variants.iter().flat_map(|v| &v.fields).map(|f| f.ty.subst(args)))?;
                Some(fields.max(a.align as i128).max(8))
            }
            _ => self.extent(t).map(|x| x.1),
        }
    }
}

fn bound_in(b: &Body, p: PatId, out: &mut Vec<LocalId>) {
    let mut open = vec![p];
    while let Some(p) = open.pop() {
        match b.pats[p].kind {
            PatKind::Bind { local, sub } => {
                out.push(local);
                if !sub.is_none() {
                    open.push(sub);
                }
            }
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => open.extend(b.field_pats[fields].iter().map(|f| f.1)),
            PatKind::Tuple(all) | PatKind::Or(all) | PatKind::IterSeq { items: all, .. } => open.extend(&b.pat_lists[all]),
            PatKind::ErrorCase { pat, .. } => open.push(pat),
            PatKind::Seq { before, rest, after, .. } => {
                open.extend(b.pat_lists[before].iter().chain(&b.pat_lists[after]));
                if !rest.is_none() {
                    open.push(rest);
                }
            }
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => {}
        }
    }
}
struct Told {
    pointer: (LocalId, Vec<u32>),
    at: ExprId,
    count: ExprId,
    of: Ty,
    is_alone: bool,
}

fn pointer_of(b: &Body, e: ExprId) -> Option<(LocalId, Vec<u32>)> {
    match b.exprs[e].kind {
        ExprKind::Local(l) => b.params.contains(&l).then(|| (l, vec![])),
        ExprKind::Intrinsic { op: Intrinsic::PtrAdd | Intrinsic::PtrCast, args, .. } => pointer_of(b, *b.expr_lists[args].first()?),
        ExprKind::Coerce(_, x) => pointer_of(b, x),
        ExprKind::Field(x, i) => {
            let (l, mut fields) = pointer_of(b, x)?;
            fields.push(i);
            Some((l, fields))
        }
        _ => None,
    }
}
fn root_of(b: &Body, mut e: ExprId) -> Option<LocalId> {
    loop {
        match b.exprs[e].kind {
            ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) | ExprKind::Slice { base: x, .. } => e = x,
            ExprKind::Local(l) => return Some(l),
            _ => return None,
        }
    }
}
fn captured_within(b: &Body, e: ExprId, out: &mut Vec<(LocalId, Mode)>) {
    if let ExprKind::Closure(c) = b.exprs[e].kind {
        out.extend(b.closures[c].captures.iter().map(|x| (x.local, x.mode)));
    }
    children(b, e, &mut |c| captured_within(b, c, out));
}
fn runs_at(p: &Program, b: &Body) -> Option<(ExprId, Option<(DefId, Tys)>)> {
    let does = b.params[1];
    let is_given = |e: ExprId| matches!(b.exprs[e].kind, ExprKind::Local(x) if x == does);
    let mut e = b.value.0;
    while let ExprKind::Block { stmts, tail } = b.exprs[e].kind {
        if !b.stmts[stmts].is_empty() || tail.is_none() {
            return None;
        }
        e = tail;
    }
    let ExprKind::Call { callee, args, .. } = b.exprs[e].kind else { return None };
    match (callee, &b.args[args]) {
        (Callee::Value(f), [Arg { mode: Mode::Mut, value }]) if is_given(f) => match b.exprs[*value].kind {
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad, args, .. } => Some((b.expr_lists[args][0], None)),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if p.fns.get(&def).is_some_and(|s| s.intrinsic == Some(Intrinsic::PtrLoad)) => Some((b.args[args][0].value, None)),
            _ => None,
        },
        (Callee::Fn { def, args }, [at, f]) if is_given(f.value) && at.mode == Mode::Read => Some((at.value, Some((def, args)))),
        _ => None,
    }
}
fn leads_there(b: &Body, e: ExprId) -> bool {
    match b.exprs[e].kind {
        ExprKind::Local(l) => l == b.params[0],
        ExprKind::Intrinsic { op: Intrinsic::IntToPtr | Intrinsic::PtrCast, args, .. } => leads_there(b, b.expr_lists[args][0]),
        _ => false,
    }
}

fn addresses(b: &Body, e: ExprId, out: &mut Vec<ExprId>) {
    if let ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, args, .. } = b.exprs[e].kind {
        out.push(b.expr_lists[args][0]);
    }
    children(b, e, &mut |c| addresses(b, c, out));
}

fn leaves_early(b: &Body, e: ExprId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Return(_) | ExprKind::Fail { .. } | ExprKind::Yield(_) | ExprKind::Propagate { .. } | ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. });
    if !matches!(b.exprs[e].kind, ExprKind::Closure(_)) {
        children(b, e, &mut |c| found = found || leaves_early(b, c));
    }
    found
}

impl<'p> Shared<'p> {
    fn loses(&self, d: DefId, targs: Tys, bounds: &[Bound], seen: &mut FxHashSet<(DefId, Tys)>) -> Loses {
        let sig = self.p.fns.get(&d);
        if sig.is_some_and(FnSig::ends) {
            return Loses::Nothing;
        }
        let typed = seen.len() < MOST_FOLLOWED && (!targs.is_empty() || sig.is_some_and(|s| s.generics.params.is_empty()));
        let (targs, bounds) = if typed { (targs, bounds) } else { (&[][..], sig.map_or(&[][..], |s| &s.generics.bounds)) };
        if !seen.insert((d, targs)) || self.only_allocates(d) {
            return Loses::Nothing;
        }
        if self.p.contract(d).is_some_and(|b| b.raw_requires.iter().any(|c| self.takes_memory(b, *c))) {
            return Loses::Everything;
        }
        match self.p.body(d) {
            Some(b) if b.value.0.is_some() => b.exprs.raw.iter().map(|e| self.loses_here(b, targs, bounds, e, seen)).max().unwrap_or(Loses::Nothing),
            _ if sig.is_some_and(|s| s.intrinsic.is_some() || s.flavor == FnFlavor::Ghost) => Loses::Nothing,
            _ => Loses::Everything,
        }
    }
    fn loses_here(&self, b: &Body, own: Tys, bounds: &[Bound], e: &Expr, seen: &mut FxHashSet<(DefId, Tys)>) -> Loses {
        let whole = |t: Ty| if own.is_empty() { t } else { t.subst(own) };
        let given = |t: Tys| if own.is_empty() { t } else { subst_tys(t, own) };
        let values = |t: Ty| if resolve::is_copy_in(self.p, bounds, whole(t)) { Loses::Nothing } else { Loses::Values };
        match e.kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if self.runs_where_it_lies(b, def, args).is_some() => Loses::Nothing,
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad, targs, .. } if !matches!(e.ty.kind(), TyKind::MutRef(_) | TyKind::View(_)) => values(targs[0]),
            ExprKind::Intrinsic { op: Intrinsic::PtrCopy | Intrinsic::PtrMove, targs, .. } => values(targs[0]),
            ExprKind::Intrinsic { op: Intrinsic::Foreign | Intrinsic::ForeignWaits | Intrinsic::ForeignVariadic | Intrinsic::ForeignPointer | Intrinsic::Machine | Intrinsic::SwitchStack | Intrinsic::SwitchTask | Intrinsic::CallAddr | Intrinsic::CallCode, .. } => Loses::Everything,
            ExprKind::Call { callee, .. } => match callee {
                Callee::Fn { def, args } => self.loses(def, given(args), bounds, seen),
                Callee::Trait { method, args, .. } => {
                    let args = given(args);
                    match Some(args).filter(|a| !a[0].has(flags::PARAM)).and_then(|a| resolve::resolve_method(self.p, method, a)) {
                        Some((def, targs)) => self.loses(def, targs, bounds, seen),
                        None => self.may_run(method, args).iter().map(|m| self.loses(*m, &[], &[], seen)).max().unwrap_or(Loses::Nothing),
                    }
                }
                Callee::Service { method, .. } => if self.only_allocates(method) { Loses::Nothing } else { Loses::Everything },
                Callee::Value(f) => if b.exprs[f].ty == Ty::ERROR { Loses::Nothing } else { Loses::Everything },
            },
            _ => Loses::Nothing,
        }
    }
    pub fn runs_where_it_lies(&self, b: &Body, def: DefId, args: List<Arg>) -> Option<(ExprId, ClosureId)> {
        let [at, does] = &b.args[args] else { return None };
        let (ExprKind::Closure(c), TyKind::Ptr(_) | TyKind::Int(IntTy::Usize), Mode::Read) = (b.exprs[does.value].kind, b.exprs[at.value].ty.kind(), at.mode) else { return None };
        let cl = &b.closures[c];
        let [ClosureParam { mode: Mode::Mut, pat, .. }] = cl.params[..] else { return None };
        (pat.is_none() && !leaves_early(b, cl.body) && self.only_runs_what_it_is_given(def, DEEPEST_VALUE)).then_some((at.value, c))
    }
    fn only_runs_what_it_is_given(&self, def: DefId, depth: u32) -> bool {
        let Some(b) = self.p.body(def).filter(|b| depth > 0 && b.value.0.is_some() && b.params.len() == 2) else { return false };
        if self.p.contract(def).is_some_and(|c| !c.requires.is_empty() || !c.ensures.is_empty() || !c.raw_ensures.is_empty()) {
            return false;
        }
        match runs_at(self.p, b) {
            Some((at, inner)) => leads_there(b, at) && inner.is_none_or(|(def, _)| self.only_runs_what_it_is_given(def, depth - 1)),
            None => false,
        }
    }
    fn looks_elsewhere(&self, d: DefId, seen: &mut FxHashSet<DefId>) -> bool {
        if !seen.insert(d) || d == self.ids.system_memory[1] || self.only_allocates(d) || self.p.defs[d].parent == self.ids.alloc {
            return false;
        }
        let sig = self.p.fns.get(&d);
        let finds = |op: Intrinsic| op == Intrinsic::IntToPtr || crate::shared::asks_others(op);
        if let Some(op) = sig.and_then(|s| s.intrinsic) {
            return finds(op);
        }
        let Some(b) = self.p.body(d).filter(|b| b.value.0.is_some() && seen.len() < MOST_FOLLOWED) else { return sig.is_none_or(|s| s.flavor != FnFlavor::Ghost) };
        let alone = |e: &Expr| match e.kind {
            ExprKind::Intrinsic { op, .. } => finds(op),
            ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Provide { .. })),
            ExprKind::Call { callee: Callee::Value(_), .. } => true,
            ExprKind::Call { callee: Callee::Service { service, .. }, .. } => !self.is_alloc(service),
            ExprKind::Call { callee: Callee::Trait { method, args, .. }, .. } => self.may_run(method, args).is_empty(),
            _ => false,
        };
        b.exprs.raw.iter().any(alone) || self.called(d).iter().any(|f| self.looks_elsewhere(*f, seen))
    }
    fn leads_to_a(&self, t: Ty, of: Ty, seen: &mut FxHashSet<Ty>) -> bool {
        if t == of {
            return true;
        }
        if !seen.insert(t) {
            return false;
        }
        match t.kind() {
            TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Str | TyKind::Never | TyKind::Simd(..) | TyKind::ConstInt(_) => false,
            TyKind::Ptr(x) => matches!(x.kind(), TyKind::Int(IntTy::U8)) || x == Ty::UNIT || self.leads_to_a(x, of, seen),
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => self.leads_to_a(x, of, seen),
            TyKind::Tuple(all) => all.iter().any(|x| self.leads_to_a(*x, of, seen)),
            TyKind::Adt(d, args) if self.p.adts.contains_key(&d) => self.p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| self.leads_to_a(f.ty.subst(args), of, seen)),
            _ => true,
        }
    }
    fn only_allocates(&self, method: DefId) -> bool {
        let d = &self.p.defs[method];
        method == self.ids.system_memory[0] || d.parent == self.ids.alloc && matches!(d.name.as_str(), "alloc" | "alloc_zeroed")
    }
    fn condition_of(&self, op: Intrinsic, ret: Ty) -> Option<DefId> {
        let form = |op: Intrinsic, ret: Ty| match ret.kind() {
            TyKind::MutRef(_) if op == Intrinsic::PtrLoad => 1,
            TyKind::Simd(_, n) => n.as_const().unwrap_or(0),
            _ => 0,
        };
        let all = self.conditions.get_or_init(|| {
            let mut all: FxHashMap<(Intrinsic, i128), DefId> = FxHashMap::default();
            for (d, s) in self.p.fns.iter() {
                if let Some(op) = s.intrinsic.filter(|_| self.p.contract(*d).is_some_and(|b| !b.raw_requires.is_empty() || !b.raw_ensures.is_empty())) {
                    let slot = all.entry((op, form(op, s.ret))).or_insert(*d);
                    *slot = (*slot).min(*d);
                }
            }
            all
        });
        all.get(&(op, form(op, ret))).or_else(|| all.get(&(op, 0))).copied()
    }
    pub fn touches_memory(&self, d: DefId, b: &Body) -> bool {
        let speaks = |e: &Expr| matches!(e.kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.p.states_of_memory(def));
        let asserts = || b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. })) && b.exprs.raw.iter().any(speaks);
        self.promises_about_memory(d).is_some() || asserts() || self.does_with_memory(b, |d| !self.raw_contracts(d, &[]).is_empty())
    }
    pub fn only_asks_of_memory(&self, b: &Body) -> bool {
        let finds_an_address = |e: &Expr| matches!(e.kind, ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut | Intrinsic::SlicePtr, .. });
        !self.calls_the_system(b) && !self.takes_values(b) && !b.exprs.raw.iter().any(finds_an_address) && !self.does_with_memory(b, |d| self.p.contract(d).is_some_and(|c| c.raw_requires.iter().any(|x| self.takes_memory(c, *x))))
    }
    fn takes_values(&self, b: &Body) -> bool {
        b.exprs.raw.iter().any(|e| match e.kind {
            ExprKind::Intrinsic { .. } => self.takes_a_value(e),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => self.shows_a_value(b, args) && !self.raw_contracts(def, &[]).is_empty() && self.moves_out(def, &mut FxHashSet::default()),
            _ => false,
        })
    }
    fn takes_a_value(&self, e: &Expr) -> bool {
        matches!(e.kind, ExprKind::Intrinsic { op, targs, .. } if takes_out(op, e) && targs.iter().any(|t| !resolve::is_copy_in(self.p, &[], *t)))
    }
    fn shows_a_value(&self, b: &Body, args: List<Arg>) -> bool {
        b.args[args].iter().any(|a| b.exprs[a.value].ty.any(&mut |x| matches!(x.kind(), TyKind::Ptr(t) if !resolve::is_copy_in(self.p, &[], t))))
    }
    fn moves_out(&self, def: DefId, seen: &mut FxHashSet<DefId>) -> bool {
        if !seen.insert(def) {
            return false;
        }
        let Some(b) = self.p.body(def).filter(|_| seen.len() < MOST_FOLLOWED) else { return self.p.fns.get(&def).is_none_or(|s| s.has_body) };
        b.exprs.raw.iter().any(|e| match e.kind {
            ExprKind::Intrinsic { .. } => self.takes_a_value(e),
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => self.moves_out(def, seen),
            ExprKind::Call { args, .. } => self.shows_a_value(b, args),
            _ => false,
        })
    }
    fn does_with_memory(&self, b: &Body, stated: impl Fn(DefId) -> bool) -> bool {
        calls_any(b, &stated) || b.exprs.raw.iter().any(|e| match e.kind {
            ExprKind::Intrinsic { op, .. } => self.condition_of(op, e.ty).is_some(),
            ExprKind::Call { args, .. } if b.args[args].iter().any(|a| a.mode == Mode::Mut && self.changes_a_part(b, a.value)) => true,
            ExprKind::FnItem(..) if model_of(e.ty).is_some_and(&stated) => true,
            ExprKind::Adt { fields, .. } => self.promises_memory(e.ty) || b.field_inits[fields].iter().any(|x| x.mode == Mode::Mut && self.changes_a_part(b, x.value)),
            ExprKind::Coerce(Coercion::ToMut, place) => self.changes_a_part(b, place),
            ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => self.changes_a_part(b, place),
            ExprKind::Match { scrut, mode: Mode::Mut, arms } => self.changes_a_part(b, scrut) || b.arms[arms].iter().any(|a| self.opens_a_part(b, a.pat)),
            ExprKind::Is(scrut, Mode::Mut, pat) => self.changes_a_part(b, scrut) || self.opens_a_part(b, pat),
            ExprKind::For { pat, mode: Mode::Mut, .. } => self.opens_a_part(b, pat),
            ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Let { pat, init, mode: Mode::Mut, .. } if self.changes_a_part(b, init) || self.opens_a_part(b, pat))),
            _ => false,
        })
    }
    fn owns_what_it_points_at(&self, d: DefId) -> bool {
        self.raw_promises(d).and_then(|c| self.p.contract(c)).is_some_and(|c| c.raw_requires.iter().any(|x| self.takes_memory(c, *x)))
    }
    fn promises_memory(&self, t: Ty) -> bool {
        let t = if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
        t.as_adt().is_some_and(|(d, _)| self.raw_promises(d).is_some())
    }
    fn opens_a_part(&self, b: &Body, p: PatId) -> bool {
        let mut found = false;
        pat_nodes(b, p, &mut |q| found |= matches!(b.pats[q].kind, PatKind::Struct { .. } | PatKind::Variant { .. }) && self.promises_memory(b.pats[q].ty));
        found
    }
    fn changes_a_part(&self, b: &Body, mut place: ExprId) -> bool {
        while let ExprKind::Field(x, _) | ExprKind::Index(x, _) = b.exprs[place].kind {
            if self.promises_memory(b.exprs[x].ty) {
                return true;
            }
            place = x;
        }
        false
    }
    fn functions_in(&self, home: DefId) -> impl Iterator<Item = &FnSig> {
        let of_modules = self.of_modules.get_or_init(|| {
            let mut all: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
            for f in self.p.fns.keys() {
                all.entry(self.p.module_of(*f)).or_default().push(*f);
            }
            all
        });
        of_modules.get(&home).into_iter().flatten().map(|f| &self.p.fns[f])
    }
    pub fn lends_views(&self, d: DefId) -> bool {
        let home = self.p.module_of(d);
        note(Read::around(home));
        *self.lending.lock().unwrap().entry(home).or_insert_with(|| {
            let shows = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str));
            let holds = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Adt(d, _) if self.raw_promises(d).is_some() && self.p.module_of(d) == home));
            let given = |bounds: &[Bound], t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Fn(f) if f.params.iter().any(|(m, t)| *m == Mode::Mut || shows(*t) || !resolve::is_copy_in(self.p, bounds, *t))));
            let mut functions = self.functions_in(home).filter(|s| s.params.iter().any(|x| holds(x.ty)));
            functions.any(|s| shows(s.ret) || s.params.iter().any(|x| given(&s.generics.bounds, x.ty)))
        })
    }
    pub fn hands_out(&self, d: DefId) -> bool {
        if !self.p.is_trusted(d) {
            return false;
        }
        let home = self.p.module_of(d);
        note(Read::around(home));
        let known = self.handing_out.lock().unwrap().get(&home).map(|all| all.contains(&d));
        known.unwrap_or_else(|| {
            let all = self.all_that_hand_out(home);
            let found = all.contains(&d);
            self.handing_out.lock().unwrap().insert(home, all);
            found
        })
    }
    fn all_that_hand_out(&self, home: DefId) -> FxHashSet<DefId> {
        let mut all = FxHashSet::default();
        for s in self.functions_in(home) {
            let mut gives = vec![s.ret];
            for x in &s.params {
                if x.mode == Mode::Mut {
                    gives.push(x.ty);
                }
                x.ty.any(&mut |x| {
                    if let TyKind::Fn(f) = x.kind() {
                        gives.extend(f.params.iter().map(|p| p.1));
                    }
                    false
                });
            }
            let mut handles = self.adts_within(gives);
            handles.retain(|x| self.p.is_handle(*x));
            if !handles.is_empty() {
                let spoken_of = s.params.iter().filter(|x| x.mode != Mode::Move).map(|x| x.ty).chain([s.ret]).collect();
                all.extend(self.adts_within(spoken_of).into_iter().filter(|d| handles.len() > 1 || !handles.contains(d)));
            }
        }
        all
    }
    pub fn stays_where_it_lies(&self, d: DefId, from_std: bool) -> bool {
        let in_std = self.p.is_std(d);
        if !in_std && !self.p.is_trusted(d) {
            return false;
        }
        let home = self.p.module_of(d);
        let seen_outside = |x: DefId| self.p.defs[x].is_pub || self.p.defs[x].internal;
        let is_seen = seen_outside(d) || self.p.adts.iter().any(|(x, a)| self.p.module_of(*x) == home && seen_outside(*x) && a.variants.iter().flat_map(|v| &v.fields).any(|f| self.lies_within(f.ty, d, &mut FxHashSet::default())));
        if is_seen && !(in_std && from_std) {
            note(Read::around(home));
            return false;
        }
        let near: Vec<DefId> = if is_seen { self.modules_of_std().to_vec() } else { vec![home] };
        near.iter().for_each(|m| note(Read::around(*m)));
        if let Some(stays) = self.staying.lock().unwrap().get(&d) {
            return *stays;
        }
        let mut bodies = self.p.fns.iter().filter(|(f, s)| !s.gives_back && near.contains(&self.p.module_of(**f))).filter_map(|(f, _)| self.p.body(*f));
        let stays = !bodies.any(|b| b.exprs.raw.iter().any(|e| self.may_take(b, e, d)));
        self.staying.lock().unwrap().insert(d, stays);
        stays
    }
    fn modules_of_std(&self) -> &[DefId] {
        self.std_modules.get_or_init(|| {
            let mut all: Vec<DefId> = self.p.fns.keys().filter(|f| self.p.is_std(**f)).map(|f| self.p.module_of(*f)).collect();
            all.sort_unstable();
            all.dedup();
            all
        })
    }
    fn may_take(&self, b: &Body, e: &Expr, d: DefId) -> bool {
        let within = |t: Ty| self.lies_within(t, d, &mut FxHashSet::default());
        match e.kind {
            ExprKind::Intrinsic { op, targs, .. } => takes_out(op, e) && targs.first().is_some_and(|t| within(*t)),
            ExprKind::Call { callee: Callee::Fn { def, args }, .. } => !self.p.states_of_memory(def) && args.iter().any(|t| within(*t)) && !self.only_shows(def, e) && self.takes_what_it_is_shown(def, &mut FxHashSet::default()),
            ExprKind::Call { args, .. } => b.args[args].iter().any(|a| b.exprs[a.value].ty.any(&mut |x| matches!(x.kind(), TyKind::Ptr(t) if within(t)))),
            _ => false,
        }
    }
    fn takes_what_it_is_shown(&self, def: DefId, seen: &mut FxHashSet<DefId>) -> bool {
        if !seen.insert(def) {
            return false;
        }
        if let Some(op) = self.p.fns.get(&def).and_then(|s| s.intrinsic) {
            return matches!(op, Intrinsic::PtrLoad | Intrinsic::PtrMove | Intrinsic::PtrCopy | Intrinsic::Dispose);
        }
        let Some(b) = self.p.body(def).filter(|_| seen.len() < MOST_FOLLOWED) else { return true };
        b.exprs.raw.iter().any(|e| match e.kind {
            ExprKind::Intrinsic { op, targs, .. } => takes_out(op, e) && targs.iter().any(|t| t.has(flags::PARAM)),
            ExprKind::Call { callee: Callee::Fn { def, args }, .. } if !self.p.states_of_memory(def) => args.iter().any(|t| t.has(flags::PARAM)) && !self.only_shows(def, e) && self.takes_what_it_is_shown(def, seen),
            ExprKind::Call { args, callee: Callee::Trait { .. } | Callee::Value(_) | Callee::Service { .. }, .. } => b.args[args].iter().any(|a| b.exprs[a.value].ty.any(&mut |x| matches!(x.kind(), TyKind::Ptr(t) if t.has(flags::PARAM)))),
            _ => false,
        })
    }
    fn only_shows(&self, def: DefId, e: &Expr) -> bool {
        self.p.fns.get(&def).and_then(|s| s.intrinsic).is_some_and(|op| !takes_out(op, e))
    }
    fn lies_within(&self, t: Ty, d: DefId, seen: &mut FxHashSet<Ty>) -> bool {
        if !seen.insert(t) {
            return false;
        }
        match t.kind() {
            TyKind::Array(x, _) => self.lies_within(x, d, seen),
            TyKind::Tuple(ts) => ts.iter().any(|x| self.lies_within(*x, d, seen)),
            TyKind::Adt(x, args) => x == d || self.p.adts.get(&x).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.lies_within(f.ty.subst(args), d, seen))),
            _ => false,
        }
    }
    fn adts_within(&self, mut open: Vec<Ty>) -> FxHashSet<DefId> {
        let mut seen = FxHashSet::default();
        while let Some(t) = open.pop() {
            t.any(&mut |x| {
                if let TyKind::Adt(d, _) = x.kind()
                    && seen.insert(d)
                {
                    open.extend(self.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).map(|f| f.ty));
                }
                false
            });
        }
        seen
    }
    fn is_kept_to_itself(&self, t: Ty, lent: bool, seen: &mut FxHashSet<Ty>) -> bool {
        if !seen.insert(t) {
            return true;
        }
        match t.kind() {
            TyKind::Ptr(_) | TyKind::Fn(..) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Any(_) | TyKind::MutRef(_) => false,
            TyKind::View(x) | TyKind::Slice(x) => lent && self.is_kept_to_itself(x, lent, seen),
            TyKind::Array(x, _) => self.is_kept_to_itself(x, lent, seen),
            TyKind::Tuple(ts) => ts.iter().all(|x| self.is_kept_to_itself(*x, lent, seen)),
            TyKind::Adt(d, args) => {
                let (promised, shares) = (self.raw_promises(d).is_some(), self.p.defs[d].shared || self.hands_out(d));
                if lent && shares {
                    return false;
                }
                let Some(a) = self.p.adts.get(&d) else { return false };
                args.iter().all(|x| self.is_kept_to_itself(*x, lent, seen))
                    && a.variants.iter().flat_map(|v| &v.fields).enumerate().all(|(i, f)| {
                        let own = promised && matches!(f.ty.kind(), TyKind::Ptr(_)) && (lent || self.owns_what_lies_at(t, i as u32));
                        own || self.is_kept_to_itself(f.ty.subst(args), lent, seen)
                    })
            }
            _ => true,
        }
    }
    pub fn raw_promises(&self, d: DefId) -> Option<DefId> {
        self.p.adts.get(&d)?.invariant.filter(|i| self.p.contract(*i).is_some_and(|b| !b.raw_requires.is_empty()))
    }
    fn speaks_of(&self, b: &Body, e: ExprId, i: u32) -> bool {
        let mut found = matches!(b.exprs[e].kind, ExprKind::Local(l) if l == b.params[0] || l == b.params[i as usize + 1]);
        children(b, e, &mut |c| found = found || self.speaks_of(b, c, i));
        found
    }
    fn promises_about(&self, t: Ty, i: u32) -> Vec<(DefId, ExprId)> {
        let Some(def) = t.as_adt().and_then(|(d, _)| self.p.adts.get(&d)?.invariant) else { return vec![] };
        let Some(b) = self.p.contract(def) else { return vec![] };
        b.raw_requires.iter().chain(&b.requires).filter(|c| self.speaks_of(b, **c, i)).map(|c| (def, *c)).collect()
    }
    fn owns_what_lies_at(&self, t: Ty, i: u32) -> bool {
        self.promises_about(t, i).into_iter().any(|(def, c)| {
            let b = self.p.contract(def).unwrap();
            let mut open = vec![c];
            while let Some(e) = open.pop() {
                match b.exprs[e].kind {
                    ExprKind::Logic(LogicOp::And, x, y) => open.extend([x, y]),
                    ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.p.states_of_memory(def) && matches!(self.p.defs[def].name.as_str(), "mine" | "owned") && self.speaks_of(b, e, i) => return true,
                    _ => {}
                }
            }
            false
        })
    }
    fn says_what_is_mine(&self, b: &Body) -> bool {
        b.raw_requires.iter().chain(&b.raw_ensures).any(|c| self.mine_in(b, *c).is_some())
    }
    fn mine_in(&self, b: &Body, c: ExprId) -> Option<ExprId> {
        match b.exprs[c].kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if self.p.states_of_memory(def) && self.p.defs[def].name.as_str() == "mine" => b.args[args].get(1).map(|a| a.value),
            ExprKind::Logic(LogicOp::And, p, q) => self.mine_in(b, p).or_else(|| self.mine_in(b, q)),
            _ => None,
        }
    }
    fn takes_memory(&self, b: &Body, c: ExprId) -> bool {
        let mut found = matches!(b.exprs[c].kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.p.states_of_memory(def) && matches!(self.p.defs[def].name.as_str(), "mine" | "owned"));
        children(b, c, &mut |x| found = found || self.takes_memory(b, x));
        found
    }
    fn is_agreement(&self, b: &Body, clause: ExprId) -> bool {
        matches!(b.exprs[clause].kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.p.lang.items.get(&dream_base::Symbol::intern("agreed")) == Some(&def))
    }
    fn calls_the_system(&self, b: &Body) -> bool {
        let agrees = |d: DefId| self.p.contract(d).is_some_and(|c| c.raw_requires.iter().any(|x| self.is_agreement(c, *x)));
        b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if agrees(def)))
    }
    pub fn speaks_for_memory(&self, d: DefId) -> bool {
        self.p.is_std(d) || self.p.is_trusted(d)
    }
    pub fn relies_on_memory(&self, d: DefId) -> bool {
        self.raw_contracts(d, &[]).iter().any(|s| s.requires && !s.body.raw_requires.is_empty())
    }
    pub fn promises_about_memory(&self, d: DefId) -> Option<DefId> {
        self.raw_contracts(d, &[]).iter().find(|s| !s.body.raw_ensures.is_empty()).map(|s| s.def)
    }
    pub fn raw_contracts(&self, def: DefId, targs: Tys) -> Vec<Source<'p>> {
        let mut out = vec![];
        let states = |b: &&Body| !b.raw_requires.is_empty() || !b.raw_ensures.is_empty();
        if let Some(body) = self.p.contract(def).filter(states) {
            out.push(Source { def, body, targs, requires: true, skip: 0, own_words: false });
        }
        if let Some((t, args)) = self.p.promised(def, targs)
            && let Some(body) = self.p.contract(t).filter(states)
        {
            let own_words = self.p.defs[t].parent == self.ids.alloc && self.p.contract(def).is_some_and(|b| self.says_what_is_mine(b));
            let receivers = |d: DefId| self.p.fns[&d].has_self as usize;
            out.push(Source { def: t, body, targs: args, requires: out.is_empty() || own_words, skip: receivers(def) - receivers(t), own_words });
        }
        out
    }
}

impl<'p> Ops<'p> {
    fn prim(&mut self, name: &'static str, t: Ty, args: &[T], k: K) -> T {
        self.app(Key::Prim(name, t), args, k)
    }
    pub fn is_a_call(&self, t: T) -> bool {
        self.ar.op(t) == Op::App && (self.ar.payload(t) as usize).checked_sub(16).is_some_and(|i| matches!(self.keys.get(i), Some(Key::Fn(..))))
    }
    fn prim_of(&self, t: T) -> Option<(&'static str, Ty)> {
        if self.ar.op(t) != Op::App {
            return None;
        }
        match self.keys.get((self.ar.payload(t) as usize).checked_sub(16)?) {
            Some(Key::Prim(name, t)) => Some((name, *t)),
            _ => None,
        }
    }

    #[cfg(test)]
    pub fn said(&self, t: T, depth: u32) -> String {
        if depth == 0 {
            return "..".into();
        }
        let all: Vec<T> = self.ar.args(t).to_vec();
        let args = |from: usize| all.iter().skip(from).map(|a| self.said(*a, depth - 1)).collect::<Vec<_>>().join(", ");
        match self.ar.op(t) {
            Op::App => match self.prim_of(t) {
                Some((name, _)) if name.starts_with("loop") || name.starts_with("call") || ["stored", "taken", "moved", "given", "gives"].contains(&name) => format!("{name}{t:?}({})", args(1)),
                Some((name, _)) => format!("{name}({})", args(0)),
                None => format!("app{}({})", self.ar.payload(t), args(0)),
            },
            Op::Lin => {
                let lin = self.ar.lin(t);
                let all: Vec<String> = lin.v.iter().map(|(x, c)| if *c == 1 { self.said(*x, depth - 1) } else { format!("{c}*{}", self.said(*x, depth - 1)) }).collect();
                format!("({} + {})", all.join(" + "), lin.k)
            }
            Op::Sym => format!("{}{t:?}", self.ar.hint(t).unwrap()),
            _ if all.is_empty() => crate::show::raw(&self.ar, t),
            op => format!("{op:?}{}({})", self.ar.payload(t), args(0)),
        }
    }
    pub fn on_pointers(&mut self, op: Intrinsic, targs: Tys, v: &[T]) -> Option<T> {
        if !self.memory.on {
            return None;
        }
        Some(match op {
            Intrinsic::PtrAdd => self.moved_by(v[0], v[1]),
            Intrinsic::PtrCast | Intrinsic::LooseCast => self.recast(v[0], targs[0], targs[1]),
            Intrinsic::PtrToInt => self.address(v[0], targs[0]),
            Intrinsic::IntToPtr => self.pointer_from(v[0], targs[0]),
            _ => return None,
        })
    }
    pub fn moved_by(&mut self, p: T, count: T) -> T {
        let (base, from) = self.split(p);
        let to = self.ar.add(from, count);
        if self.ar.as_int(to) == Some(0) { base } else { self.prim("ptr_add", Ty::UNIT, &[base, to], K::VAL) }
    }
    fn split(&mut self, p: T) -> (T, T) {
        match self.prim_of(p) {
            Some(("ptr_add", _)) => (self.ar.arg(p, 0), self.ar.arg(p, 1)),
            _ => (p, self.ar.int(0)),
        }
    }
    pub fn recast(&mut self, p: T, from: Ty, to: Ty) -> T {
        let (first, then) = (self.inner(from), self.inner(to));
        if first == then {
            return p;
        }
        if let Some(("ptr_cast", t)) = self.prim_of(p)
            && let TyKind::Tuple(pair) = t.kind()
            && self.inner(pair[0]) == then
        {
            return self.ar.arg(p, 0);
        }
        self.prim("ptr_cast", Ty::tuple(&[from, to]), &[p], K::VAL)
    }
    fn inner(&self, t: Ty) -> Ty {
        let mut t = self.bare(t);
        while let TyKind::Adt(d, args) = t.kind()
            && let Some(a) = self.sh.p.adts.get(&d)
            && !a.is_enum && !a.linear && a.c.is_none() && a.align <= 1 && a.invariant.is_none() && !self.sh.p.lang.items.values().any(|i| *i == d)
            && let [one] = &a.variants[0].fields[..]
        {
            t = self.bare(one.ty.subst(args));
        }
        t
    }
    pub fn address(&mut self, p: T, t: Ty) -> T {
        let t = self.inner(t);
        let usize_ = K::int(IntTy::Usize);
        match self.prim_of(p) {
            Some(("int_to_ptr", _)) => self.ar.arg(p, 0),
            Some(("ptr_cast", pair)) => match pair.kind() {
                TyKind::Tuple(pair) => {
                    let inner = self.ar.arg(p, 0);
                    self.address(inner, pair[0])
                }
                _ => self.prim("ptr_to_int", t, &[p], usize_),
            },
            _ => {
                let address = self.prim("ptr_to_int", t, &[p], usize_);
                self.leads_back(address, p, t);
                address
            }
        }
    }
    fn leads_back(&mut self, address: T, p: T, t: Ty) {
        if self.memory.every.is_empty() || !self.bound.is_empty() || !self.memory.led_back.insert(address) {
            return;
        }
        let again = self.prim("int_to_ptr", t, &[address], K::VAL);
        let same = self.ar.eq(again, p);
        self.fact(same);
        let by = self.align_of(t);
        let whole = self.is_multiple(address, by);
        self.fact(whole);
    }
    pub fn pointer_from(&mut self, address: T, t: Ty) -> T {
        match self.prim_of(address) {
            Some(("ptr_to_int", from)) => {
                let p = self.ar.arg(address, 0);
                self.recast(p, from, t)
            }
            _ => self.prim("int_to_ptr", t, &[address], K::VAL),
        }
    }
    pub fn pointer_to_slice(&mut self, s: T, shown: bool) -> T {
        if let Some(p) = self.memory.lies_at.get(&s) {
            return *p;
        }
        self.prim("slice_ptr", Ty::UNIT, &[s, Arena::TRUE][..1 + shown as usize], K::VAL)
    }
    pub fn pointer_to(&mut self, v: T, place: Option<u32>, shown: bool) -> T {
        if let Some(p) = self.memory.lies_at.get(&v) {
            return *p;
        }
        let place = place.map_or(self.ar.len() as i128 + (1 << 40), i128::from);
        self.prim("addr_of", Ty::const_int(place), &[Arena::TRUE][..shown as usize], K::VAL)
    }
    pub fn known_place(&self, v: T) -> Option<T> {
        self.memory.lies_at.get(&v).copied()
    }
    pub fn part_of(&mut self, p: T) -> T {
        let one = Ty::const_int(self.ar.len() as i128 + (1 << 40));
        self.prim("ptr_part", one, &[p], K::VAL)
    }
    pub fn pointer_to_what_is_seen(&mut self) -> T {
        let one = Ty::const_int(self.ar.len() as i128 + (1 << 40));
        self.prim("addr_seen", one, &[], K::VAL)
    }
    pub fn found_at(&mut self, v: T, p: T) {
        if !self.ar.is_empty() && self.ar.as_int(v).is_none() && ![Arena::TRUE, Arena::FALSE].contains(&v) {
            self.memory.lies_at.insert(v, p);
        }
    }

    pub fn size_of(&mut self, t: Ty) -> T {
        self.measure("size_of", t, Shared::size)
    }
    pub fn align_of(&mut self, t: Ty) -> T {
        self.measure("align_of", t, Shared::alignment)
    }
    fn measure(&mut self, name: &'static str, t: Ty, known: fn(&Shared<'p>, Ty) -> Option<i128>) -> T {
        let t = self.inner(t);
        match known(self.sh, t) {
            Some(n) => self.ar.int(n),
            None => {
                let n = self.prim(name, t, &[], K::int(IntTy::Usize));
                if name == "align_of" {
                    let one = self.ar.int(1);
                    let some = self.ar.le(one, n);
                    self.fact(some);
                }
                n
            }
        }
    }
    fn after(&mut self, name: &'static str, args: &[T]) -> T {
        self.prim(name, Ty::UNIT, args, K::VAL)
    }
    pub fn put_at(&mut self, m: T, p: T, count: T) -> T {
        let (base, from) = self.split(p);
        self.after("stored", &[m, base, from, count])
    }
    pub fn taken(&mut self, m: T, p: T, count: T) -> T {
        let (base, from) = self.split(p);
        self.after("taken", &[m, base, from, count])
    }
    fn gives_block(&mut self, of: Ty, p: T, count: T) {
        let ((base, _), under) = (self.split(p), self.origin(p));
        let when = self.memory.provided;
        self.memory.now = self.after("given", &[self.memory.now, base, count, when]);
        if self.memory.mine.iter().any(|x| x.block && x.base == under) {
            let (from, to) = self.lies_between(of, p, count);
            self.gives(Given { from, to, when, base: under, ways: vec![] });
        }
    }
    fn gives(&mut self, given: Given) {
        let which = self.ar.int(self.memory.given.len() as i128);
        self.memory.given.push(given);
        self.memory.now = self.after("gives", &[self.memory.now, which]);
    }
    pub fn at_a_loop(&mut self, m: T, loses: Loses, among: Option<(Vec<T>, Vec<T>)>) -> T {
        let id = Ty::const_int(self.ar.len() as i128);
        let name = match loses {
            Loses::Nothing => "loop",
            Loses::Foreign => "loop calls",
            Loses::Values => "loop takes",
            Loses::Everything => "loop frees",
        };
        let mut args = vec![m];
        if loses >= Loses::Values
            && let Some((lost, taken)) = among
        {
            args.extend(lost);
            args.push(Arena::TRUE);
            args.extend(taken);
            args.push(Arena::TRUE);
        }
        self.prim(name, id, &args, K::VAL)
    }
    pub fn called(&mut self, m: T, loses: Loses, lost: &[T], taken: &[T], kept: &[T]) -> T {
        self.settle_what_was_lent(m);
        let id = Ty::const_int(self.ar.len() as i128);
        let mut args = vec![m];
        if loses != Loses::Nothing {
            for p in lost {
                let base = self.origin(*p);
                args.push(base);
            }
            if !taken.is_empty() {
                args.push(Arena::TRUE);
                args.extend(taken);
                args.push(Arena::TRUE);
                args.extend(kept);
            }
        }
        let name = match loses {
            Loses::Nothing => "call",
            Loses::Foreign | Loses::Values => "call takes",
            Loses::Everything => "call frees",
        };
        self.prim(name, id, &args, K::VAL)
    }
    fn walk(&self, from: &[T], views: bool, mut each: impl FnMut(T) -> bool) {
        let (mut open, mut seen) = (from.to_vec(), FxHashSet::default());
        while let Some(t) = open.pop() {
            if seen.insert(t) && each(t) {
                open.extend(self.ar.args(t));
                if self.memory.sees.contains(&t) {
                    open.extend(self.memory.kin.get(&t).into_iter().flatten());
                }
                if views {
                    open.extend(self.memory.views.get(&t).into_iter().flatten());
                }
            }
        }
    }
    fn is_among(&self, here: T, taken: &[T]) -> bool {
        let mut found = false;
        self.walk(&[here], true, |t| {
            found = found || taken.contains(&t);
            !found
        });
        found
    }
    pub fn is_measure(&self, t: T) -> bool {
        matches!(self.prim_of(t), Some(("size_of" | "align_of" | "is_copy", _)))
    }
    fn is_a_path(&self, t: T) -> bool {
        match self.ar.op(t) {
            Op::Sym => true,
            Op::Fld => self.is_a_path(self.ar.arg(t, 0)),
            _ => false,
        }
    }
    fn is_a_number_there(&self, t: T) -> bool {
        self.ar.op(t) == Op::Fld && self.ar.sort(t) == Sort::Int && self.is_a_path(t)
    }
    pub fn within_reach(&mut self, v: T, t: Ty, out: &mut Vec<T>) {
        let (mut symbols, mut paths) = (vec![], vec![]);
        self.walk(&[v], false, |x| {
            let number = self.is_a_number_there(x);
            if self.ar.op(x) == Op::Sym {
                symbols.push(x);
            } else if number {
                out.push(x);
            }
            !number
        });
        if self.hides(t) {
            self.walk(&[v], false, |x| {
                let path = self.is_a_path(x);
                if path {
                    paths.push(x);
                }
                !path
            });
            out.extend(paths);
        }
        let mut open: Vec<T> = symbols.iter().filter_map(|x| self.memory.kin.get(x)).flatten().copied().collect();
        let mut seen = FxHashSet::default();
        while let Some(x) = open.pop() {
            if seen.insert(x) {
                if self.is_a_number_there(x) {
                    out.push(x);
                } else if self.is_a_path(x) {
                    out.push(x);
                    let mut root = x;
                    while self.ar.op(root) != Op::Sym {
                        root = self.ar.arg(root, 0);
                    }
                    open.extend(self.memory.kin.get(&root).into_iter().flatten());
                } else {
                    open.extend(self.ar.args(x));
                }
            }
        }
    }
    fn is_known_by_address(&self, d: DefId) -> bool {
        self.sh.raw_promises(d).is_some() && self.sh.p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| f.ty.is_int())
    }
    pub fn seen_in(&mut self, x: T, from: T) {
        if self.memory.on && self.ar.op(x) == Op::Sym {
            self.memory.kin.entry(x).or_default().push(from);
            self.memory.sees.insert(x);
        }
    }
    fn hides(&mut self, t: Ty) -> bool {
        self.hides_within(t, DEEPEST_VALUE)
    }
    fn hides_within(&mut self, t: Ty, depth: u32) -> bool {
        let t = self.bare(t);
        let Some(depth) = depth.checked_sub(1) else { return self.reaches(t) };
        match t.kind() {
            TyKind::Ptr(x) | TyKind::Slice(x) | TyKind::Array(x, _) => self.reaches(x),
            TyKind::Tuple(ts) => ts.iter().any(|x| self.hides_within(*x, depth)),
            TyKind::Adt(d, args) => {
                let fields: Vec<Ty> = self.sh.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).map(|f| f.ty.subst(args)).collect();
                self.is_known_by_address(d) || fields.into_iter().any(|x| self.hides_within(x, depth))
            }
            TyKind::Fn(..) | TyKind::Closure(..) | TyKind::Opaque(..) => true,
            _ => false,
        }
    }
    pub fn reaches(&mut self, t: Ty) -> bool {
        let t = self.bare(t);
        if let Some(c) = self.memory.reaching.get(&t) {
            return *c;
        }
        self.memory.reaching.insert(t, false);
        let c = match t.kind() {
            TyKind::Ptr(_) | TyKind::Fn(..) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Any(_) => true,
            TyKind::Slice(x) | TyKind::Array(x, _) => self.reaches(x),
            TyKind::Tuple(ts) => ts.iter().any(|x| self.reaches(*x)),
            TyKind::Adt(d, args) => {
                let fields: Vec<Ty> = self.sh.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).map(|f| f.ty.subst(args)).collect();
                self.sh.raw_promises(d).is_some() || fields.into_iter().any(|x| self.reaches(x))
            }
            _ => false,
        };
        self.memory.reaching.insert(t, c);
        c
    }
    pub fn is_sure_of(&mut self, f: T, node: u32) {
        if !self.memory.on {
            return;
        }
        let mut open = vec![f];
        while let Some(t) = open.pop() {
            if self.ar.op(t) == Op::And {
                open.extend_from_slice(self.ar.args(t));
                continue;
            }
            let Some((name, _)) = self.prim_of(t) else { continue };
            if (name == "mine" || State::NAMED.iter().any(|s| s.name() == name))
                && let Some(from) = self.memory.begun.get(&self.ar.arg(t, 0))
                && self.memory.surely(t) != Arena::TRUE
            {
                self.memory.assumed.insert(t, (*from, node));
                self.memory.answers.clear();
            }
        }
    }
    pub fn is_only_shown(&self, t: Ty, mode: Mode) -> bool {
        mode == Mode::Read && self.sh.is_kept_to_itself(self.bare(t), true, &mut FxHashSet::default())
    }
    pub fn may_keep_what_it_is_shown(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::MutRef(_)) || !self.sh.is_kept_to_itself(self.bare(t), false, &mut FxHashSet::default())
    }
    pub fn takes_over(&mut self, new: T, t: Ty, from: &[T]) {
        self.comes_from(new, t, from, false);
    }
    pub fn comes_from(&mut self, new: T, t: Ty, from: &[T], as_views: bool) {
        if !self.memory.on || from.is_empty() || !self.reaches(t) {
            return;
        }
        let known: FxHashSet<T> = {
            let mut all = FxHashSet::default();
            self.walk(from, true, |x| all.insert(x));
            all
        };
        let mut fresh = vec![];
        self.walk(&[new], true, |x| {
            if self.ar.op(x) == Op::Sym && !known.contains(&x) {
                fresh.push(x);
            }
            !known.contains(&x)
        });
        let sees = !self.moves(t) || t.any(&mut |x| matches!(x.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Ptr(_)));
        for x in fresh {
            let to = if as_views { &mut self.memory.views } else { &mut self.memory.kin };
            let all = to.entry(x).or_default();
            all.extend(from);
            all.sort_unstable();
            all.dedup();
            if sees && !as_views {
                self.memory.sees.insert(x);
            }
        }
    }
    pub fn puts_away(&mut self, to: T, of: Ty, value: T) {
        if !self.reaches(of) {
            return;
        }
        let mut symbols = vec![];
        self.walk(&[to], false, |x| {
            if self.ar.op(x) == Op::Sym {
                symbols.push(x);
            }
            true
        });
        for x in symbols {
            let all = self.memory.kin.entry(x).or_default();
            if !all.contains(&value) {
                all.push(value);
            }
        }
    }
    fn lies_in_a_slot(&mut self, p: T) -> bool {
        let (base, _) = self.split(p);
        match self.prim_of(base) {
            Some(("ptr_cast" | "ptr_field", _)) => {
                let inner = self.ar.arg(base, 0);
                self.lies_in_a_slot(inner)
            }
            _ => self.memory.slots.contains(&base),
        }
    }
    fn origin(&mut self, p: T) -> T {
        let (base, _) = self.split(p);
        match self.prim_of(base) {
            Some(("ptr_cast" | "ptr_field" | "ptr_part", _)) => {
                let inner = self.ar.arg(base, 0);
                self.origin(inner)
            }
            _ => base,
        }
    }
    pub fn field_at(&mut self, p: T, t: Ty, i: u32) -> T {
        let field = Ty::tuple(&[self.bare(t), Ty::const_int(i as i128)]);
        self.prim("ptr_field", field, &[p], K::VAL)
    }
    pub fn element_at(&mut self, p: T, t: Ty, i: T) -> T {
        let TyKind::Array(x, _) = self.bare(t).kind() else { return p };
        let first = self.recast(p, t, x);
        self.moved_by(first, i)
    }
    fn steps_to(&mut self, mut p: T) -> (T, Vec<(Ty, T)>) {
        let mut steps = vec![];
        loop {
            let (base, from) = self.split(p);
            match self.prim_of(base) {
                Some(("ptr_field", field)) if self.ar.as_int(from) == Some(0) => steps.push((field, from)),
                _ => {
                    steps.push((Ty::UNIT, from));
                    steps.reverse();
                    return (base, steps);
                }
            }
            p = self.ar.arg(base, 0);
        }
    }
    fn is_beside_the_place(&mut self, (p, of, count): (T, Ty, T), (q, t, n): (T, Ty, T)) -> bool {
        if self.distinct(p, q) {
            return true;
        }
        let ((x, i), (y, j)) = (self.split(p), self.split(q));
        if x != y || self.inner(of) != self.inner(t) {
            return false;
        }
        let (one, other) = (self.ar.add(i, count), self.ar.add(j, n));
        self.ar.le(one, j) == Arena::TRUE || self.ar.le(other, i) == Arena::TRUE
    }
    fn fields_between(&mut self, mut q: T, p: T) -> Option<Vec<(Ty, u32)>> {
        let mut path = vec![];
        while q != p {
            let Some(("ptr_field", field)) = self.prim_of(q) else { return None };
            path.push(self.field_of(field));
            q = self.ar.arg(q, 0);
        }
        path.reverse();
        Some(path)
    }
    pub fn held_at(&mut self, p: T, of: Ty) -> Option<T> {
        if !self.memory.on || self.memory.blind || !self.bound.is_empty() || matches!(self.prim_of(self.root(p)), Some(("addr_of" | "slice_ptr" | "addr_seen", _))) {
            return None;
        }
        let (mut whole, mut of) = (p, self.bare(of));
        let mut path = vec![];
        while let Some(("ptr_field", field)) = self.prim_of(whole) {
            let (t, i) = self.field_of(field);
            path.push((t, i));
            (whole, of) = (self.ar.arg(whole, 0), t);
        }
        path.reverse();
        let mut v = self.held_within(whole, of, self.memory.contents, MOST_HELD)?;
        for (t, i) in path {
            let step = self.field_proj(t, 0, i);
            v = self.get(v, step);
        }
        Some(v)
    }
    fn held_within(&mut self, p: T, of: Ty, mut c: T, mut steps: u32) -> Option<T> {
        let one = self.ar.int(1);
        let mut changes = vec![];
        let v = loop {
            if steps == 0 {
                return None;
            }
            steps -= 1;
            if self.ar.op(c) == Op::Ite {
                let [when, x, y] = [0, 1, 2].map(|i| self.ar.arg(c, i));
                let (x, y) = (self.held_within(p, of, x, steps / 2)?, self.held_within(p, of, y, steps / 2)?);
                break self.choose(when, x, y);
            }
            let Some((what @ ("holds" | "changed"), t)) = self.prim_of(c) else { break self.first_seen(p, of, c) };
            let [before, q, n] = [0, 1, 2].map(|i| self.ar.arg(c, i));
            let count = if what == "holds" { one } else { n };
            if self.is_beside_the_place((p, of, one), (q, t, count)) {
                c = before;
                continue;
            }
            if what == "holds" && q == p && self.bare(t) == of {
                break n;
            }
            if what == "holds"
                && let Some(path) = self.fields_between(q, p)
                && path.first().is_some_and(|x| x.0 == of)
            {
                changes.push((path, n));
                c = before;
                continue;
            }
            break self.first_seen(p, of, c);
        };
        Some(changes.into_iter().rev().fold(v, |v, (path, new)| {
            let steps: Vec<Proj> = path.into_iter().map(|(t, i)| self.field_proj(t, 0, i)).collect();
            self.put(v, &steps, new)
        }))
    }
    fn first_seen(&mut self, p: T, of: Ty, c: T) -> T {
        if let Some(v) = self.memory.seen_first.get(&(c, p, of)) {
            return *v;
        }
        let v = self.fresh(of, dream_base::Symbol::intern("loaded"));
        self.memory.seen_first.insert((c, p, of), v);
        self.memory.loaded_from.insert(v, p);
        self.sound_where_ready(v, p, of, true);
        v
    }
    fn sound_where_ready(&mut self, v: T, p: T, of: Ty, lent: bool) {
        if self.memory.looking || !self.points(of) && !self.carries(of) {
            return;
        }
        self.memory.looking = true;
        let one = self.ar.int(1);
        let assuming = std::mem::replace(&mut self.memory.assuming, false);
        let ready = self.known_or_asked(State::Ready, of, p, one);
        self.memory.assuming = true;
        let mut out = vec![];
        let given = std::mem::replace(&mut self.memory.plain, lent);
        self.sound(v, of, &mut out);
        self.memory.plain = given;
        self.memory.assuming = assuming;
        let mut known: Vec<T> = out.into_iter().map(|x| x.0).collect();
        let valid = self.valid(v, of);
        known.push(valid);
        if self.ar.op(valid) == Op::App {
            known.extend(self.owed(v, of, sym::EMPTY).into_iter().map(|x| x.goal));
        }
        let not = self.ar.not(ready);
        for f in known {
            let f = self.ar.or(&[not, f]);
            self.side.push(f);
        }
        self.memory.looking = false;
    }
    fn other_fields(&mut self, a: T, b: T) -> bool {
        let ((x, a), (y, b)) = (self.steps_to(a), self.steps_to(b));
        let split = a.iter().zip(&b).find(|(p, q)| p != q);
        x == y && split.is_some_and(|((s, _), (t, _))| match (s.kind(), t.kind()) {
            (TyKind::Tuple(s), TyKind::Tuple(t)) if !s.is_empty() && !t.is_empty() => s[0] == t[0] && s[1] != t[1],
            _ => false,
        })
    }

    fn field_of(&self, field: Ty) -> (Ty, u32) {
        let TyKind::Tuple(ts) = field.kind() else { unreachable!() };
        let TyKind::ConstInt(i) = ts[1].kind() else { unreachable!() };
        (ts[0], i as u32)
    }
    fn is_promised(&self, field: Ty) -> bool {
        let (t, i) = self.field_of(field);
        !self.sh.promises_about(t, i).is_empty()
    }
    fn made_here(&self, base: T) -> bool {
        matches!(self.prim_of(base), Some(("slice_ptr" | "addr_of", _)))
    }
    fn is_shown(&self, base: T) -> bool {
        self.made_here(base) && self.ar.args(base).last() == Some(&Arena::TRUE)
    }
    fn is_owned(&mut self, base: T) -> bool {
        let base = self.origin(base);
        self.made_here(base) || self.memory.owned.contains(&base)
    }
    fn is_held(&mut self, base: T) -> bool {
        let base = self.origin(base);
        self.memory.held.contains(&base)
    }
    fn kept_by_what_lies_there(&mut self, a: T, place: T) -> bool {
        let root = self.root(a);
        if self.prim_of(root).is_none_or(|x| x.0 != "int_to_ptr") {
            return false;
        }
        let mut v = self.ar.arg(root, 0);
        if !self.memory.mine.iter().any(|x| x.from == v) {
            return false;
        }
        while self.ar.op(v) == Op::Fld {
            v = self.ar.arg(v, 0);
        }
        let Some(at) = self.memory.loaded_from.get(&v).copied() else { return false };
        let mut p = place;
        while p != at {
            let Some(("ptr_field", _)) = self.prim_of(p) else { return false };
            p = self.ar.arg(p, 0);
        }
        true
    }
    fn distinct(&mut self, a: T, b: T) -> bool {
        if self.other_fields(a, b) || self.kept_by_what_lies_there(a, b) || self.kept_by_what_lies_there(b, a) {
            return true;
        }
        let (x, y) = (self.origin(a), self.origin(b));
        let same = match (self.prim_of(x), self.prim_of(y)) {
            (Some(("addr_of", s)), Some(("addr_of", t))) => s == t,
            (Some(("slice_ptr", _)), Some(("slice_ptr", _))) => self.ar.arg(x, 0) == self.ar.arg(y, 0),
            _ => x == y,
        };
        let owned = [x, y].map(|p| self.is_owned(p));
        if !same {
            let kept = [x, y].map(|p| self.keeps_to_its_range(p));
            let own = [0, 1].map(|i| if self.memory.rooms.contains(&[x, y][i]) { kept[i] } else { owned[i] && !self.is_shown([x, y][i]) });
            if own[0] && (own[1] || kept[1]) || own[1] && kept[0] {
                return true;
            }
            if [x, y].iter().any(|p| self.memory.rooms.contains(p)) {
                return false;
            }
        }
        !same && (owned[0] && (owned[1] || self.memory.held.contains(&y)) || owned[1] && self.memory.held.contains(&x)) && !(self.is_shown(x) && self.is_shown(y))
    }

    pub fn the_other_way<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let (now, assuming) = (self.memory.now, self.memory.assuming);
        self.memory.assuming = !assuming;
        let r = f(self);
        self.memory.assuming = assuming;
        if assuming {
            self.memory.now = now;
        }
        r
    }
    fn stated_openly<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let hidden = std::mem::replace(&mut self.memory.hidden, false);
        let r = self.unasked(f);
        self.memory.hidden = hidden;
        r
    }
    pub fn state(&mut self, def: DefId, targs: Tys, a: &[T]) -> T {
        if self.memory.hidden {
            return self.unknown();
        }
        if !self.memory.on {
            return Arena::TRUE;
        }
        if let Some(r) = self.speaks(def, targs, a) {
            return r;
        }
        if self.memory.provided == Arena::FALSE {
            return Arena::FALSE;
        }
        let one = if a.len() > 1 { a[1] } else { Arena::TRUE };
        if !self.bound.is_empty() {
            return match self.sh.p.defs[def].name.as_str() {
                "lasting" => self.of_each(State::Lasting, targs[0], a[0], one),
                "standing" => self.of_each(State::Standing, targs[0], a[0], one),
                "aligned" => self.aligned(a[0], targs[0]),
                _ => Arena::boolean(self.memory.assuming),
            };
        }
        match self.sh.p.defs[def].name.as_str() {
            "within" => self.known_or_asked(State::Within, targs[0], a[0], one),
            "inside" => {
                let hands = !self.memory.assuming && self.memory.handing != Handing::Nothing && self.stays(targs[0]) && !self.is_doubled(targs[0]);
                if hands && ([State::Lasting, State::Standing].into_iter().any(|x| self.is_marked(a[0], x)) || self.memory.handing == Handing::Value && self.is_marked(a[0], State::Lent)) {
                    let zero = self.ar.int(0);
                    return self.ar.le(one, zero);
                }
                if hands {
                    self.memory.handed.push((a[0], targs[0], one));
                }
                self.known_or_asked(State::Inside, targs[0], a[0], one)
            }
            "ready" => self.known_or_asked(State::Ready, targs[0], a[0], one),
            "lasting" => self.lasting(State::Lasting, targs[0], a[0], one),
            "fixed" => self.lasting(State::Fixed, targs[0], a[0], one),
            "held" => self.held(targs[0], a[0], a[1]),
            "standing" => self.standing(targs[0], a[0], one),
            "lent" => self.lent(targs[0], a[0], one),
            "room" => self.room(targs[0], a[0], one),
            "mine" => self.mine(targs[0], a[0], one),
            "guarded" => self.guarded(targs[0], a[0], a[1]),
            "owned" if self.memory.own_words && (self.memory.starts || !self.memory.assuming) => Arena::TRUE,
            "owned" => {
                if self.memory.assuming {
                    self.own(a[0]);
                }
                let r = self.known_or_asked(State::Owned, targs[0], a[0], one);
                if !self.memory.assuming {
                    self.gives_block(targs[0], a[0], one);
                    return self.unless_lent(a[0], r);
                }
                if !self.memory.told && !self.memory.mine.iter().any(|x| x.known == r && !x.shown) {
                    let (from, to) = self.lies_between(targs[0], a[0], one);
                    let base = self.origin(a[0]);
                    self.memory.mine.push(Mine { memory: self.memory.now, base, block: true, from, to, known: r, shown: self.memory.plain, whose: self.memory.whose });
                }
                r
            }
            "carried" => {
                if self.memory.assuming {
                    self.has_carried(self.memory.now, a[0], self.memory.earlier, a[1], a[2]);
                    return Arena::TRUE;
                }
                self.was_carried(a[0], a[1], a[2])
            }
            "apart" => self.apart(targs[0], a[0], a[1], a[2]),
            "alone" => self.alone(targs[0], a[0], one),
            "parts" => self.parts(a[0], a[1], a[2]),
            "parted" => self.parted(targs[0], a[0], a[1], a[2], a[3]),
            "aligned" => self.aligned(a[0], targs[0]),
            "power_of_two" => self.is_power_of_two(a[0]),
            "aligned_to" => self.aligned_to(a[0], a[1], DEEPEST_VALUE),
            "is_text" if self.memory.assuming => {
                self.memory.texts.insert(a[0], true);
                Arena::TRUE
            }
            "is_text" => self.is_text(a[0]),
            _ => Arena::boolean(self.memory.assuming),
        }
    }
    fn of_each(&mut self, state: State, of: Ty, p: T, count: T) -> T {
        let (base, from) = self.split(p);
        let known = self.prim(state.name(), Ty::UNIT, &[Arena::TRUE, base, from, count], K::BOOL);
        if self.memory.assuming && (self.mentions(base, &self.bound) || self.mentions(from, &self.bound)) {
            let of = self.bare(of);
            let stays = self.stays(of);
            let bound = self.bound.clone();
            self.memory.every.push((Mark { state, memory: Arena::TRUE, base, of, from, count, known, shown: false, whose: self.memory.whose, stays, told: self.memory.told }, bound));
            self.memory.answers.clear();
        }
        known
    }
    fn one_of_each(&mut self, state: State, base: T, from: T) -> Vec<Mark> {
        let mut found = vec![];
        for i in 0..self.memory.every.len() {
            let (x, bound) = self.memory.every[i].clone();
            let mut given = vec![T::NONE; bound.len()];
            if state != State::Owned && self.is_one_of(x.base, base, &bound, &mut given) && (!given.contains(&T::NONE) || self.is_one_of(x.from, from, &bound, &mut given)) && !given.contains(&T::NONE) {
                let map: Vec<(T, T)> = bound.into_iter().zip(given).collect();
                let [there, from, count, known] = [x.base, x.from, x.count, x.known].map(|t| self.ar.replace(t, &map));
                let same = self.ar.eq(there, base);
                let known = self.ar.and(&[known, same]);
                found.push(Mark { base, from, count, known, ..x });
            }
        }
        found
    }
    fn is_one_of(&mut self, all: T, one: T, bound: &[T], given: &mut [T]) -> bool {
        if let Some(i) = bound.iter().position(|b| *b == all) {
            let new = given[i] == T::NONE;
            given[i] = if new { one } else { given[i] };
            return new || given[i] == one;
        }
        if all == one || !self.mentions(all, bound) {
            return all == one || self.ar.sort(all) == self.ar.sort(one);
        }
        if self.ar.op(all) == Op::Lin {
            let lin = self.ar.lin(all);
            let mut moving = lin.v.iter().filter(|(x, _)| self.mentions(*x, bound));
            let (Some((x, by)), None) = (moving.next().copied(), moving.next()) else { return false };
            let there = self.ar.scale(by, x);
            let rest = self.ar.sub(all, there);
            let left = self.ar.sub(one, rest);
            let lin = self.ar.lin(left);
            if lin.k % by != 0 || lin.v.iter().any(|(_, c)| c % by != 0) {
                return false;
            }
            let mut at = self.ar.int(lin.k / by);
            for (y, c) in lin.v {
                let y = self.ar.scale(c / by, y);
                at = self.ar.add(at, y);
            }
            return self.is_one_of(x, at, bound, given);
        }
        if self.ar.op(all) != self.ar.op(one) || self.ar.payload(all) != self.ar.payload(one) || self.ar.args(all).len() != self.ar.args(one).len() {
            return false;
        }
        (0..self.ar.args(all).len()).all(|i| self.is_one_of(self.ar.arg(all, i), self.ar.arg(one, i), bound, given))
    }
    fn is_text(&mut self, bytes: T) -> T {
        if self.memory.texts.get(&bytes) == Some(&true) {
            return Arena::TRUE;
        }
        match self.ar.op(bytes) {
            Op::Str => Arena::TRUE,
            Op::Sub => {
                let [of, lo, hi] = self.ar.args(bytes)[..] else { return Arena::FALSE };
                let n = self.ar.seq_len_valid(of);
                let all = [self.is_text(of), self.between_chars(of, lo, n), self.between_chars(of, hi, n)];
                self.ar.and(&all)
            }
            _ => Arena::FALSE,
        }
    }
    pub fn is_text_by_type(&mut self, bytes: T, sure: bool) {
        self.memory.texts.entry(bytes).or_insert(sure);
    }
    fn mine(&mut self, of: Ty, p: T, count: T) -> T {
        let zero = self.ar.int(0);
        if self.memory.assuming {
            let inside = self.known_or_asked(State::Inside, of, p, count);
            if self.memory.told {
                return inside;
            }
            let (from, to) = self.lies_between(of, p, count);
            let m = self.memory.now;
            let known = self.prim("mine", Ty::UNIT, &[m, from, to], K::BOOL);
            let shown = self.memory.plain;
            if !self.memory.mine.iter().any(|x| x.known == known && !x.shown) {
                let base = self.origin(p);
                self.memory.mine.push(Mine { memory: m, base, block: false, from, to, known, shown, whose: self.memory.whose });
            }
            self.own(p);
            let end = self.ar.int(1 << 62);
            let real = [self.ar.le(from, to), self.ar.le(to, end)];
            return self.ar.and(&[inside, known, real[0], real[1]]);
        }
        let none = self.ar.le(count, zero);
        if none == Arena::TRUE {
            return none;
        }
        if let Some(c) = self.choice(p).or_else(|| self.choice_of_address(p)) {
            let before = self.memory.provided;
            let [x, y] = [true, false].map(|side| {
                let [p, count] = [p, count].map(|t| self.pick(t, c, side));
                let here = if side { c } else { self.ar.not(c) };
                self.memory.provided = self.ar.and(&[before, here]);
                self.mine(of, p, count)
            });
            self.memory.provided = before;
            return self.ar.ite(c, x, y);
        }
        if matches!(self.prim_of(self.root(p)), Some(("addr_of" | "slice_ptr" | "addr_seen", _))) {
            return self.unless_lent(p, none);
        }
        let (from, to) = self.lies_between(of, p, count);
        if self.ar.as_int(from) == Some(0) {
            return none;
        }
        let ways = self.ways_to_have(p, from, to);
        #[cfg(test)]
        if ways.is_empty() && std::env::var("PROVE_WHY").is_ok_and(|x| x == "3") {
            let mut m = self.memory.now;
            let mut chain = vec![];
            while m != T::NONE {
                let own: Vec<String> = self.memory.mine.iter().filter(|x| x.memory == m).map(|x| format!("{}{}", self.said(x.from, 4), if x.shown { "?" } else { "" })).collect();
                chain.push(format!("{}{own:?}", self.prim_of(m).map_or("-", |x| x.0)));
                m = match self.ar.op(m) {
                    Op::Ite => self.before_a_choice(self.ar.arg(m, 1), self.ar.arg(m, 2)),
                    _ if self.prim_of(m).is_some() => self.ar.arg(m, 0),
                    _ => T::NONE,
                };
            }
            eprintln!("NOT MINE {} in {}", self.said(from, 5), chain.join(" "));
            for (i, x) in self.memory.mine.iter().enumerate().filter(|x| x.1.from == from) {
                eprintln!("   it is {i} known {} to {} not {}", self.said(x.known, 2), self.said(x.to, 3), self.said(to, 3));
                for (k, g) in self.memory.given.iter().enumerate().filter(|g| g.1.ways.iter().any(|w| w.0.contains(&i))) {
                    eprintln!("     given {k} {} when {} by {:?}", self.said(g.from, 3), self.said(g.when, 3), g.ways.iter().map(|w| w.0).collect::<Vec<_>>());
                }
            }
        }
        if ways.is_empty() {
            return self.unless_lent(p, none);
        }
        let mut all = vec![none];
        for ([i, j], way) in &ways {
            let cut = [i, j].into_iter().any(|i| self.memory.mine[*i].block);
            let inside = if cut { self.known_or_asked(State::Inside, of, p, count) } else { Arena::TRUE };
            all.push(self.ar.and(&[*way, inside]));
        }
        let r = self.ar.or(&all);
        let (when, base) = (self.memory.provided, self.origin(p));
        self.gives(Given { from, to, when, base, ways });
        self.unless_lent(p, r)
    }
    fn unless_lent(&mut self, p: T, given: T) -> T {
        let from = self.origin(p);
        self.memory.gave.push(from);
        if self.memory.lent.iter().any(|x| x.0 == from) { Arena::FALSE } else { given }
    }
    fn lies_between(&mut self, of: Ty, p: T, count: T) -> (T, T) {
        let (base, at) = self.split(p);
        let by = self.size_of(of);
        let start = self.lies_at(base, of);
        let away = self.ar.mul(at, by);
        let from = self.ar.add(start, away);
        let bytes = self.ar.mul(count, by);
        (from, self.ar.add(from, bytes))
    }
    fn lies_at(&mut self, base: T, of: Ty) -> T {
        match self.prim_of(base) {
            Some(("ptr_field", field)) => {
                let (t, i) = self.field_of(field);
                let (whole, at) = self.split(self.ar.arg(base, 0));
                let (start, size) = (self.lies_at(whole, t), self.size_of(t));
                let (away, offset) = (self.ar.mul(at, size), self.offset_of(t, i));
                let place = self.ar.add(start, away);
                let there = self.address(base, of);
                if self.memory.laid.insert(base) {
                    let end = self.ar.add(place, size);
                    let (known, lies) = (self.is_an_address(end), self.ar.add(place, offset));
                    let same = self.ar.eq(there, lies);
                    let same = self.ar.implies(known, same);
                    self.fact(same);
                }
                if self.memory.parted_at.insert(whole) {
                    for x in self.memory.marks.clone() {
                        self.ends_somewhere(&x);
                    }
                }
                there
            }
            Some(("ptr_cast", pair)) if let TyKind::Tuple(pair) = pair.kind() => {
                let inner = self.ar.arg(base, 0);
                let (whole, at) = self.split(inner);
                if whole != inner {
                    let (start, size) = (self.lies_at(whole, pair[0]), self.size_of(pair[0]));
                    let away = self.ar.mul(at, size);
                    let (place, named) = (self.ar.add(start, away), self.address(base, of));
                    let same = self.ar.eq(place, named);
                    self.fact(same);
                    return place;
                }
                if matches!(self.prim_of(inner), Some(("ptr_field" | "ptr_cast", _))) { self.lies_at(inner, pair[0]) } else { self.address(base, of) }
            }
            _ => self.address(base, of),
        }
    }
    fn is_an_address(&mut self, end: T) -> T {
        let usize_ = self.ar.sym(K::int(IntTy::Usize), sym::EMPTY);
        let most = self.ar.range(usize_).1;
        let most = self.ar.int(most);
        self.ar.le(end, most)
    }
    fn ends_somewhere(&mut self, x: &Mark) {
        if self.memory.parted_at.contains(&x.base) {
            let size = self.size_of(x.of);
            let to = self.ar.add(x.from, x.count);
            let (start, away) = (self.lies_at(x.base, x.of), self.ar.mul(to, size));
            let end = self.ar.add(start, away);
            let known = self.is_an_address(end);
            let f = self.ar.implies(x.known, known);
            self.fact(f);
        }
    }
    fn offset_of(&mut self, t: Ty, i: u32) -> T {
        let field = Ty::tuple(&[t, Ty::const_int(i as i128)]);
        let at = self.prim("offset_of", field, &[], K::int(IntTy::Usize));
        if !self.memory.fields.contains(&(t, i)) {
            let ft = self.field_ty(t, 0, i);
            let end = self.size_of(ft);
            let (end, whole) = (self.ar.add(at, end), self.size_of(t));
            let inside = self.ar.le(end, whole);
            self.fact(inside);
            let others: Vec<u32> = self.memory.fields.iter().filter(|x| x.0 == t).map(|x| x.1).collect();
            self.memory.fields.push((t, i));
            for k in others {
                let (kt, there) = (self.field_ty(t, 0, k), self.offset_of(t, k));
                let stop = self.size_of(kt);
                let stop = self.ar.add(there, stop);
                let apart = [self.ar.le(end, there), self.ar.le(stop, at)];
                let apart = self.ar.or(&apart);
                self.fact(apart);
            }
        }
        at
    }
    fn closes(&mut self, of: Ty, p: T, count: T, when: T) {
        let (base, at) = self.split(p);
        let (from, to) = self.lies_between(of, p, count);
        self.memory.now = self.after("closed", &[self.memory.now, base, at, count, when, from, to]);
    }
    fn ways_to_have(&mut self, p: T, from: T, to: T) -> Vec<([usize; 2], T)> {
        let mut have = vec![];
        let when = match self.memory.provided {
            all if self.ar.op(all) == Op::And => self.ar.args(all).to_vec(),
            Arena::TRUE => vec![],
            one => vec![one],
        };
        self.had(self.memory.now, T::NONE, (from, to), &mut vec![], &when, &mut { MOST_PASSED }, &mut have);
        let token = self.is_a_token(p);
        have.retain(|(i, _)| self.is_a_token(self.memory.mine[*i].base) == token);
        have.iter_mut().for_each(|x| x.1.retain(|f| !when.contains(f)));
        if have.iter().any(|(i, given)| self.is_that(*i, from, to) && !given.contains(&Arena::FALSE)) {
            have.retain(|(i, _)| self.is_that(*i, from, to));
        }
        let here = self.origin(p);
        let other: Vec<bool> = have.iter().map(|(i, _)| self.distinct(self.memory.mine[*i].base, here)).collect();
        let mut ways = vec![];
        for (i, given) in have.iter().zip(&other).filter(|x| !x.1).map(|x| x.0) {
            let x = self.memory.mine[*i];
            let way = [self.memory.surely(x.known), self.ar.le(x.from, from), self.ar.le(to, x.to)];
            let way = self.ar.and(&[&way, &given[..]].concat());
            ways.push(([*i; 2], way));
        }
        if have.len() > MOST_JOINED || ways.iter().any(|w| w.1 == Arena::TRUE) {
            return ways;
        }
        for (k, (i, a)) in have.iter().enumerate() {
            for (_, (j, b)) in have.iter().enumerate().filter(|x| x.1.0 != *i && !(other[k] && other[x.0])) {
                let (x, y) = (self.memory.mine[*i], self.memory.mine[*j]);
                let way = [self.memory.surely(x.known), self.memory.surely(y.known), self.ar.le(x.from, from), self.ar.eq(x.to, y.from), self.ar.le(to, y.to)];
                let way = self.ar.and(&[&way, &a[..], &b[..]].concat());
                ways.push(([*i, *j], way));
            }
        }
        ways
    }
    fn is_that(&self, i: usize, from: T, to: T) -> bool {
        let x = self.memory.mine[i];
        x.from == from && x.to == to
    }
    fn before_a_choice(&self, mut a: T, mut b: T) -> T {
        while a != b {
            let later = if a > b { &mut a } else { &mut b };
            *later = match self.ar.op(*later) {
                Op::Ite => self.before_a_choice(self.ar.arg(*later, 1), self.ar.arg(*later, 2)),
                _ if self.prim_of(*later).is_some() => self.ar.arg(*later, 0),
                _ => return T::NONE,
            };
            if *later == T::NONE {
                return T::NONE;
            }
        }
        a
    }
    fn is_free(&mut self, i: usize, (from, to): (T, T), given: &[(usize, T)]) -> Option<Vec<T>> {
        let of_this = |g: &&(usize, T)| {
            let (g, x) = (&self.memory.given[g.0], &self.memory.mine[i]);
            g.ways.is_empty() && x.block && x.base == g.base || g.ways.iter().any(|w| w.0.contains(&i))
        };
        let given: Vec<(usize, T)> = given.iter().filter(of_this).copied().collect();
        if given.len() > MOST_GIVEN {
            return None;
        }
        let mut free = vec![];
        for (g, only) in given {
            let g = &self.memory.given[g];
            let mut either = vec![self.ar.not(only), self.ar.not(g.when), self.ar.le(to, g.from), self.ar.le(g.to, from)];
            either.extend(g.ways.iter().filter(|w| w.0[0] == w.0[1] && w.0[0] != i).take(MOST_NEAR).map(|w| w.1));
            free.push(self.ar.or(&either));
        }
        Some(free)
    }
    #[allow(clippy::too_many_arguments)]
    fn had(&mut self, mut m: T, first: T, asked: (T, T), given: &mut Vec<(usize, T)>, when: &[T], steps: &mut u32, out: &mut Vec<(usize, Vec<T>)>) {
        while m != first && *steps > 0 {
            *steps -= 1;
            for i in 0..self.memory.mine.len() {
                let x = self.memory.mine[i];
                if x.memory != m || x.shown && !(self.memory.plain && x.whose.serves(self.memory.whose)) || x.known == Arena::FALSE {
                    continue;
                }
                if let Some(free) = self.is_free(i, asked, given) {
                    out.push((i, [when, &free].concat()));
                }
            }
            if self.ar.op(m) == Op::Ite {
                let [c, yes, no] = [0, 1, 2].map(|i| self.ar.arg(m, i));
                let not = self.ar.not(c);
                let before = self.before_a_choice(yes, no);
                let mut both = vec![];
                for (m, here, other) in [(yes, c, not), (no, not, c)] {
                    let never = when.contains(&other) || self.ar.op(other) == Op::And && self.ar.args(other).iter().all(|x| when.contains(x));
                    if !never {
                        let mut there = given.clone();
                        self.had(m, before, asked, &mut there, &[when, &[here]].concat(), steps, out);
                        both.extend(there.drain(given.len()..).map(|(g, only)| (g, self.ar.and(&[only, here]))));
                    }
                }
                given.extend(both);
                m = before;
                continue;
            }
            let Some((name, _)) = self.prim_of(m) else { return };
            if name == "gives" {
                let which = self.ar.arg(m, 1);
                given.push((self.ar.as_int(which).unwrap() as usize, Arena::TRUE));
            }
            m = self.ar.arg(m, 0);
        }
    }
    fn has_carried(&mut self, memory: T, to: T, earlier: T, from: T, count: T) {
        let (base, at) = self.split(to);
        if self.ar.as_int(at) == Some(0) {
            self.memory.carried.push(Carried { memory, to: base, earlier, from, count });
            self.memory.answers.clear();
        }
    }
    fn was_carried(&mut self, to: T, from: T, count: T) -> T {
        let zero = self.ar.int(0);
        let mut ways = vec![self.ar.le(count, zero)];
        let (base, at) = self.split(to);
        let here = self.origin(base);
        let mut m = self.memory.now;
        for _ in 0..STEPS {
            if self.ar.as_int(at) == Some(0) {
                for c in self.memory.carried.iter().filter(|c| c.memory == m && c.to == base && c.from == from).copied().collect::<Vec<_>>() {
                    ways.push(self.ar.le(count, c.count));
                }
            }
            let Some((name, _)) = self.prim_of(m) else {
                ways.push(Arena::boolean(to == from));
                break;
            };
            let there = match name {
                "stored" => Some(self.ar.arg(m, 1)),
                "call" | "call takes" | "call frees" if !self.is_owned(base) || self.ar.args(m)[1..].contains(&here) || self.memory.shown_to.get(&m).is_none_or(|all| all.contains(&here)) => break,
                "loop" | "loop calls" | "loop takes" | "loop frees" => break,
                _ => None,
            };
            if there.is_some_and(|there| !self.distinct(there, base)) {
                break;
            }
            m = self.ar.arg(m, 0);
        }
        self.ar.or(&ways)
    }
    fn aligned(&mut self, address: T, t: Ty) -> T {
        let t = self.inner(t);
        if self.sh.alignment(t) == Some(1) {
            return Arena::TRUE;
        }
        if let Some(("ptr_to_int", from)) = self.prim_of(address)
            && (self.inner(from) == t || self.sh.alignment(self.bare(from)).zip(self.sh.alignment(t)).is_some_and(|(have, want)| have >= want))
        {
            return Arena::TRUE;
        }
        let by = self.align_of(t);
        if by == address {
            return Arena::TRUE;
        }
        let known = self.is_multiple(address, by);
        if known == Arena::TRUE || self.memory.assuming || !self.is_a_power(by, DEEPEST_VALUE) {
            return known;
        }
        let parts = self.summands(address);
        let each: Vec<T> = parts.into_iter().map(|x| self.is_divided_by_a_power(x, by)).collect();
        let mut ways = vec![known, self.ar.and(&each)];
        if self.sh.alignment(t).is_none()
            && let Some(most) = self.sh.widest_alignment(t, 2 * DEEPEST_VALUE)
        {
            let most = self.ar.int(most);
            ways.push(self.aligned_to(address, most, DEEPEST_VALUE));
        }
        self.ar.or(&ways)
    }
    fn summands(&mut self, address: T) -> Vec<T> {
        let (mut open, mut found) = (vec![address], vec![]);
        while let Some(x) = open.pop() {
            if self.ar.op(x) == Op::Lin && self.ar.as_int(x).is_none() {
                let lin = self.ar.lin(x);
                let k = (lin.k != 0).then(|| self.ar.int(lin.k));
                open.extend(lin.v.iter().map(|x| x.0));
                found.extend(k);
            } else if let Some(("ptr_to_int", t)) = self.prim_of(x)
                && let (base, count) = self.split(self.ar.arg(x, 0))
                && base != self.ar.arg(x, 0)
            {
                let size = self.size_of(t);
                open.push(self.address(base, t));
                found.push(self.ar.mul(count, size));
            } else {
                found.push(x);
            }
        }
        found
    }
    fn is_power_of_two(&mut self, n: T) -> T {
        if self.is_a_power(n, DEEPEST_VALUE) {
            return Arena::TRUE;
        }
        if self.ar.as_int(n).is_some() {
            return Arena::FALSE;
        }
        if self.ar.op(n) == Op::Ite {
            let [c, x, y] = [0, 1, 2].map(|i| self.ar.arg(n, i));
            let (x, y) = (self.is_power_of_two(x), self.is_power_of_two(y));
            return self.ar.ite(c, x, y);
        }
        let known = self.prim("power_of_two", Ty::UNIT, &[n], K::BOOL);
        if !self.memory.assuming {
            return known;
        }
        let one = self.ar.int(1);
        let real = self.ar.le(one, n);
        self.ar.and(&[known, real])
    }
    fn aligned_to(&mut self, address: T, by: T, depth: u32) -> T {
        if let Some(("ptr_to_int", from)) = self.prim_of(address)
            && let from = self.inner(from)
            && (self.align_of(from) == by || self.sh.alignment(from).zip(self.ar.as_int(by)).is_some_and(|(have, want)| want > 0 && have % want == 0))
        {
            return Arena::TRUE;
        }
        let known = self.is_multiple(address, by);
        if known == Arena::TRUE || self.memory.assuming {
            return known;
        }
        if let Some(depth) = depth.checked_sub(1)
            && self.ar.op(address) == Op::Ite
        {
            let [c, x, y] = [0, 1, 2].map(|i| self.ar.arg(address, i));
            let (x, y) = (self.aligned_to(x, by, depth), self.aligned_to(y, by, depth));
            return self.ar.ite(c, x, y);
        }
        let power = self.is_power_of_two(by);
        if power == Arena::FALSE {
            return known;
        }
        let parts = self.summands(address);
        let mut each: Vec<T> = parts.into_iter().map(|x| self.is_divided(x, by)).collect();
        each.push(power);
        let each = self.ar.and(&each);
        self.ar.or(&[known, each])
    }
    fn is_divided(&mut self, x: T, by: T) -> T {
        let mut ways = vec![self.is_multiple(x, by)];
        for t in self.ar.divided_by(x).into_iter().chain([x]).filter(|t| *t != by) {
            let power = self.is_power_of_two(t);
            if power != Arena::FALSE && (t != x || power == Arena::TRUE || self.ar.op(t) == Op::Ite) {
                let way = [self.is_multiple(x, t), self.ar.le(by, t), power];
                ways.push(self.ar.and(&way));
            }
        }
        self.ar.or(&ways)
    }
    pub fn rounds_by_a_mask(&mut self, r: T, a: T, b: T) {
        if !self.memory.on || self.ar.as_int(r).is_some() {
            return;
        }
        let all = self.ar.int(crate::term::int_bounds(IntTy::Usize).1);
        let masks = |s: &Self, x: T| {
            let (mut open, mut found) = (vec![x], vec![]);
            while let Some(x) = open.pop() {
                match s.ar.op(x) {
                    Op::BitOr => open.extend(s.ar.args(x)),
                    Op::Wrap => open.push(s.ar.arg(x, 0)),
                    Op::Lin if s.ar.lin(x).k == -1 && s.ar.lin(x).v.len() == 1 && s.ar.lin(x).v[0].1 == 1 => found.push(s.ar.lin(x).v[0].0),
                    _ => {}
                }
            }
            found
        };
        let (one, zero) = (self.ar.int(1), self.ar.int(0));
        if self.ar.op(r) == Op::BitOr {
            for n in masks(self, r) {
                let power = self.is_power_of_two(n);
                let next = self.ar.add(r, one);
                let left = self.ar.rem(next, n);
                let whole = self.ar.eq(left, zero);
                let f = self.ar.implies(power, whole);
                self.fact(f);
            }
            return;
        }
        for (y, m) in [(a, b), (b, a)] {
            let away = self.ar.sub(all, m);
            let low = self.ar.as_int(away).filter(|k| crate::term::is_low_mask(*k)).map(|k| self.ar.int(k + 1));
            for n in low.map_or_else(|| masks(self, away), |n| vec![n]) {
                let power = self.is_power_of_two(n);
                let left = self.ar.rem(r, n);
                let whole = self.ar.eq(left, zero);
                let mut then = vec![whole];
                if low.is_some() || self.ar.op(away) == Op::Lin {
                    let end = self.ar.add(r, n);
                    then.extend([self.ar.le(r, y), self.ar.lt(y, end)]);
                }
                let then = self.ar.and(&then);
                let f = self.ar.implies(power, then);
                self.fact(f);
            }
        }
    }
    fn is_multiple(&mut self, x: T, by: T) -> T {
        let (left, zero) = (self.ar.rem(x, by), self.ar.int(0));
        self.ar.eq(left, zero)
    }
    fn is_a_power(&self, t: T, depth: u32) -> bool {
        let Some(depth) = depth.checked_sub(1) else { return false };
        match self.ar.as_int(t) {
            Some(n) => n > 0 && n & (n - 1) == 0,
            None if self.ar.op(t) == Op::Ite => [1, 2].iter().all(|i| self.is_a_power(self.ar.arg(t, *i), depth)),
            None if self.ar.op(t) == Op::Shl => self.ar.as_int(self.ar.arg(t, 0)) == Some(1),
            None => matches!(self.prim_of(t), Some(("align_of", _))),
        }
    }
    fn is_divided_by_a_power(&mut self, x: T, by: T) -> T {
        if self.is_a_power(x, DEEPEST_VALUE) {
            return self.ar.le(by, x);
        }
        let factors = if self.ar.op(x) == Op::Mul { self.ar.args(x).to_vec() } else { vec![x] };
        let whole = |s: &Self, f: T| f == by || matches!((s.prim_of(f), s.prim_of(by)), (Some(("size_of", t)), Some(("align_of", u))) if t == u);
        if factors.iter().any(|f| whole(self, *f)) {
            return Arena::TRUE;
        }
        let mut ways = vec![self.is_multiple(x, by)];
        for t in self.ar.divided_by(x) {
            if t != by && self.is_a_power(t, DEEPEST_VALUE) {
                let way = [self.is_multiple(x, t), self.ar.le(by, t)];
                ways.push(self.ar.and(&way));
            }
        }
        self.ar.or(&ways)
    }
    fn apart(&mut self, of: Ty, a: T, b: T, count: T) -> T {
        let told = self.prim("apart", of, &[a, b, count], K::BOOL);
        if self.memory.assuming {
            return told;
        }
        if self.distinct(a, b) {
            return Arena::TRUE;
        }
        let zero = self.ar.int(0);
        let mut either = vec![told, self.ar.le(count, zero)];
        let ((p, x), (q, y)) = (self.split(a), self.split(b));
        if p == q {
            let (xe, ye) = (self.ar.add(x, count), self.ar.add(y, count));
            either.extend([self.ar.le(xe, y), self.ar.le(ye, x)]);
            return self.ar.or(&either);
        }
        let ((x, xe), (y, ye)) = (self.lies_between(of, a, count), self.lies_between(of, b, count));
        either.extend([self.ar.le(xe, y), self.ar.le(ye, x)]);
        if self.memory.mine.is_empty() {
            return self.ar.or(&either);
        }
        let (first, second) = (self.ways_to_have(a, x, xe), self.ways_to_have(b, y, ye));
        for (has, v) in first.iter().filter(|w| w.1 != Arena::FALSE) {
            for (own, w) in second.iter().filter(|w| w.1 != Arena::FALSE) {
                if !has.iter().any(|i| own.contains(i)) {
                    either.push(self.ar.and(&[*v, *w]));
                }
            }
        }
        self.ar.or(&either)
    }
    fn stays(&self, t: Ty) -> bool {
        self.stays_within(self.bare(t), false, DEEPEST_VALUE)
    }
    fn is_doubled(&self, t: Ty) -> bool {
        self.stays_within(self.bare(t), true, DEEPEST_VALUE)
    }
    fn stays_within(&self, t: Ty, loaded: bool, depth: u32) -> bool {
        if !self.moves(t) || t.as_adt().is_some_and(|(d, _)| self.sh.stays_where_it_lies(d, self.home.is_some_and(|h| self.sh.p.is_std(h)))) {
            return true;
        }
        if loaded && t.as_adt().is_some_and(|(d, _)| self.sh.owns_what_it_points_at(d)) {
            return false;
        }
        if self.any_bits(t) {
            return true;
        }
        let Some(depth) = depth.checked_sub(1) else { return false };
        match t.kind() {
            TyKind::Tuple(ts) => ts.iter().all(|t| self.stays_within(*t, loaded, depth)),
            TyKind::Array(x, _) => self.stays_within(x, loaded, depth),
            TyKind::Adt(d, args) => self.sh.p.adts.get(&d).is_some_and(|a| !a.linear && !a.is_enum && !self.sh.p.lang.items.values().any(|i| *i == d) && a.variants[0].fields.iter().all(|f| self.stays_within(f.ty.subst(args), loaded, depth))),
            _ => false,
        }
    }
    fn was_told(&self, known: T, states: &[State]) -> bool {
        let arms = self.ar.args(known);
        match self.ar.op(known) {
            _ if known == Arena::TRUE => true,
            Op::Ite => arms[1..].iter().all(|x| self.was_told(*x, states)),
            Op::Or => arms.iter().any(|x| self.was_told(*x, states)),
            _ => self.memory.marks.iter().any(|x| states.contains(&x.state) && x.known == known),
        }
    }
    fn lasting(&mut self, state: State, of: Ty, p: T, count: T) -> T {
        let known = self.known_or_asked(state, of, p, count);
        if self.memory.assuming || self.memory.surely(known) == Arena::TRUE || state == State::Lasting && self.was_told(known, &[state]) {
            return known;
        }
        let r = self.gives_for_good(of, p, count, known, state == State::Fixed);
        self.ar.or(&[known, r])
    }
    fn gives_for_good(&mut self, of: Ty, p: T, count: T, known: T, closes: bool) -> T {
        let before = self.memory.provided;
        let not = self.ar.not(known);
        self.memory.provided = self.ar.and(&[before, not]);
        let plain = std::mem::replace(&mut self.memory.plain, false);
        let now = self.memory.now;
        let r = self.handed(of, p, count);
        if closes {
            self.closes(of, p, count, self.memory.provided);
        }
        self.turned_since(now);
        (self.memory.provided, self.memory.plain) = (before, plain);
        r
    }
    fn turned_since(&mut self, before: T) {
        let mut m = self.memory.now;
        while m != before {
            self.memory.turned.insert(m);
            m = self.ar.arg(m, 0);
        }
    }
    fn standing(&mut self, of: Ty, p: T, count: T) -> T {
        let known = self.known_or_asked(State::Standing, of, p, count);
        if self.memory.assuming || self.was_told(known, &[State::Standing, State::Lasting]) {
            return known;
        }
        let before = self.memory.provided;
        let not = self.ar.not(known);
        self.memory.provided = self.ar.and(&[before, not]);
        let plain = std::mem::replace(&mut self.memory.plain, false);
        let now = self.memory.now;
        let inside = self.known_or_asked(State::Inside, of, p, count);
        self.memory.covering = true;
        let owned = self.known_or_asked(State::Owned, of, p, count);
        self.memory.covering = false;
        let handed = self.ar.and(&[inside, owned]);
        let r = if handed == Arena::FALSE {
            self.mine(of, p, count)
        } else {
            self.gives_block(of, p, count);
            handed
        };
        self.turned_since(now);
        (self.memory.provided, self.memory.plain) = (before, plain);
        self.ar.or(&[known, r])
    }
    fn lent(&mut self, of: Ty, p: T, count: T) -> T {
        let [ready, inside] = [State::Ready, State::Inside].map(|s| self.known_or_asked(s, of, p, count));
        if self.memory.assuming {
            if !self.memory.starts && !self.memory.repeats {
                return self.ar.and(&[ready, inside]);
            }
            let lent = self.known_or_asked(State::Lent, of, p, count);
            return self.ar.and(&[ready, inside, lent]);
        }
        if self.memory.repeats {
            let stays = self.known_or_asked(State::Lent, of, p, count);
            return self.ar.and(&[ready, stays]);
        }
        let from = self.origin(p);
        if ready == Arena::FALSE || self.memory.gave.contains(&from) {
            return Arena::FALSE;
        }
        let stays = self.stays(of);
        self.memory.lent.push((from, stays));
        let beside = self.beside_the_others(of, p, count, Kind::Lent);
        let mut ways = [State::Lasting, State::Standing, State::Lent].map(|s| self.known_or_asked(s, of, p, count)).to_vec();
        if (self.is_owned(from) || self.is_held(from)) && !self.is_beside(from) {
            ways.push(inside);
        }
        let stays = self.ar.or(&ways);
        self.ar.and(&[ready, stays, beside])
    }
    fn is_beside(&self, from: T) -> bool {
        self.memory.beside.iter().any(|(p, all)| *p != from && self.is_among(from, all))
    }
    fn room(&mut self, of: Ty, p: T, count: T) -> T {
        let from = self.origin(p);
        let new = !self.memory.marks.iter().any(|x| !x.told && self.root(x.base) == from);
        let inside = self.known_or_asked(State::Inside, of, p, count);
        if self.memory.assuming {
            if !self.memory.starts || !new {
                return inside;
            }
            self.own(p);
            if !self.memory.plain {
                self.memory.rooms.insert(from);
            }
            let lent = self.known_or_asked(State::Lent, of, p, count);
            return self.ar.and(&[inside, lent]);
        }
        if self.memory.repeats || !self.is_owned(from) || self.is_shown(from) || self.memory.gave.contains(&from) || self.is_beside(from) {
            let zero = self.ar.int(0);
            return self.ar.le(count, zero);
        }
        self.memory.lent.push((from, true));
        let beside = self.beside_the_others(of, p, count, Kind::Room);
        let mut all = vec![inside, beside];
        if self.memory.rooms.contains(&from) {
            all.push(self.known_or_asked(State::Lent, of, p, count));
        }
        self.ar.and(&all)
    }
    pub fn root(&self, mut base: T) -> T {
        while let Some(("ptr_cast" | "ptr_field" | "ptr_part" | "ptr_add", _)) = self.prim_of(base) {
            base = self.ar.arg(base, 0);
        }
        base
    }
    fn lies_beside(&mut self, (p, of, count): (T, Ty, T), (q, t, n): (T, Ty, T)) -> T {
        if self.distinct(p, q) || self.is_beside_the_place((p, of, count), (q, t, n)) {
            return Arena::TRUE;
        }
        let ((x, xe), (y, ye), zero) = (self.lies_between(of, p, count), self.lies_between(t, q, n), self.ar.int(0));
        let either = [self.ar.le(xe, y), self.ar.le(ye, x), self.ar.le(count, zero), self.ar.le(n, zero)];
        self.ar.or(&either)
    }
    fn beside_the_others(&mut self, of: Ty, p: T, count: T, kind: Kind) -> T {
        let mut all = vec![];
        for (t, q, n, other) in self.memory.ranges.clone() {
            if [kind, other] != [Kind::Lent; 2] && !self.distinct(p, q) {
                let ((x, xe), (y, ye)) = (self.lies_between(of, p, count), self.lies_between(t, q, n));
                let either = [self.ar.le(xe, y), self.ar.le(ye, x)];
                all.push(self.ar.or(&either));
            }
        }
        self.memory.ranges.push((of, p, count, kind));
        self.ar.and(&all)
    }
    fn keeps_to_its_range(&self, origin: T) -> bool {
        let mut about = self.memory.marks.iter().filter(|x| !x.told && self.root(x.base) == origin && matches!(x.state, State::Inside | State::Owned | State::Lasting | State::Standing | State::Lent));
        let Some(first) = about.clone().find(|x| x.state == State::Lent) else { return false };
        about.all(|x| (x.base, x.from, x.count) == (first.base, first.from, first.count))
    }
    fn inside_and_owned(&mut self, of: Ty, p: T, count: T) -> [T; 2] {
        let inside = self.known_or_asked(State::Inside, of, p, count);
        self.memory.covering = true;
        let owned = self.known_or_asked(State::Owned, of, p, count);
        self.memory.covering = false;
        [inside, owned]
    }
    fn is_looked_at(&self, from: T) -> bool {
        self.is_among(from, &self.memory.looked_at)
    }
    fn handed(&mut self, of: Ty, p: T, count: T) -> T {
        let ready = self.known_or_asked(State::Ready, of, p, count);
        let [inside, owned] = self.inside_and_owned(of, p, count);
        if ready == Arena::FALSE {
            return ready;
        }
        let handed = self.ar.and(&[ready, inside, owned]);
        if handed != Arena::FALSE {
            self.gives_block(of, p, count);
            return handed;
        }
        let mine = self.mine(of, p, count);
        self.ar.and(&[ready, mine])
    }
    fn known_or_asked(&mut self, state: State, of: Ty, p: T, count: T) -> T {
        let (m, zero) = (self.memory.now, self.ar.int(0));
        if !self.memory.assuming {
            self.memory.work = WORK;
            let m = if state.endures() { Arena::TRUE } else { m };
            let r = self.holds(state, m, p, zero, count, None, STEPS);
            #[cfg(test)]
            if std::env::var("PROVE_WHY").is_ok_and(|x| x == "1") && r != Arena::TRUE {
                let (o, h, w) = (self.is_owned(p), self.is_held(p), self.memory.work);
                let mut chain = vec![];
                let mut at = m;
                while let Some((name, _)) = self.prim_of(at) {
                    chain.push(name);
                    at = self.ar.arg(at, 0);
                }
                let chain = format!("{chain:?} from {}", self.said(at, 2));
                for x in self.memory.marks.iter().filter(|x| x.base == p) { eprintln!("  MARK {} shown={} m={} known={} from={} count={}", x.state.name(), x.shown, self.said(x.memory, 2), self.said(x.known, 5), self.said(x.from, 3), self.said(x.count, 3)); }
                eprintln!("WHY r={} plain={} {} m={} p={} owned={o} held={h} work={w} marks={}", self.said(r, 4), self.memory.plain, state.name(), chain, self.said(p, 8), self.memory.marks.iter().filter(|x| x.base == p).count());
            }
            return r;
        }
        self.memory.answers.clear();
        let (base, from) = self.split(p);
        let lasts = state.endures();
        let known = self.prim(state.name(), Ty::UNIT, &[if lasts { Arena::TRUE } else { m }, base, from, count], K::BOOL);
        if !self.memory.marks.iter().any(|x| x.known == known && !x.shown) {
            let shown = self.memory.plain && (state == State::Owned || (state == State::Inside || lasts) && self.memory.lending);
            let of = self.bare(of);
            self.memory.marked.insert(m);
            self.memory.marks.push(Mark { state, memory: m, base, of, from, count, known, shown, whose: self.memory.whose, stays: lasts && self.stays(of), told: self.memory.told });
            let mark = *self.memory.marks.last().unwrap();
            self.ends_somewhere(&mark);
            if matches!(state, State::Lasting | State::Fixed) {
                self.never_both(base);
            }
            if matches!(state, State::Inside | State::Lasting) && self.ar.as_int(count).is_some_and(|n| n > 0) && self.sh.size(of).is_some_and(|n| n > 0) {
                let (at, _) = self.lies_between(of, p, count);
                let nowhere = self.ar.eq(at, zero);
                let somewhere = self.ar.not(nowhere);
                let f = self.ar.implies(known, somewhere);
                self.fact(f);
            }
        }
        known
    }

    #[allow(clippy::too_many_arguments)]
    fn holds(&mut self, state: State, m: T, p: T, from: T, count: T, by: Option<T>, steps: u32) -> T {
        let ways = [self.memory.plain, self.memory.by_parts, self.memory.covering, self.memory.written, self.memory.only_bits, self.memory.taking, self.memory.refilling, self.memory.counted.taking];
        let asked = ((state, self.memory.whose), ways, [m, p, from, count, by.unwrap_or(T::NONE), self.memory.turning, self.memory.counted.seen_from(self.memory.now)]);
        if let Some(known) = self.memory.answers.get(&asked) {
            return *known;
        }
        if self.memory.work == 0 {
            #[cfg(test)]
            if std::env::var("PROVE_WHY").is_ok_and(|x| x == "2") {
                eprintln!("OUT OF WORK");
            }
            return Arena::FALSE;
        }
        self.memory.work -= 1;
        let r = self.answer(state, m, p, from, count, by, steps);
        self.memory.answers.insert(asked, r);
        r
    }
    #[allow(clippy::too_many_arguments)]
    fn answer(&mut self, state: State, m: T, p: T, from: T, count: T, by: Option<T>, steps: u32) -> T {
        let zero = self.ar.int(0);
        let none = self.ar.le(count, zero);
        #[cfg(test)]
        if steps == 0 && none != Arena::TRUE && std::env::var("PROVE_WHY").is_ok_and(|x| x == "2") {
            eprintln!("OUT OF STEPS {} work={}", state.name(), self.memory.work);
        }
        if none == Arena::TRUE || steps == 0 {
            return none;
        }
        let (base, more) = self.split(p);
        let (from, by) = match by {
            Some(_) if self.ar.as_int(more) != Some(0) => return none,
            _ => (self.ar.add(from, more), by),
        };
        let mut ways = vec![none];
        self.marked(state, m, base, from, count, by, &mut ways);
        if let Some(c) = self.choice(m).or_else(|| self.choice(base)).or_else(|| self.choice_of_address(base)) {
            let [x, y] = [true, false].map(|side| {
                let [m, base, from, count] = [m, base, from, count].map(|t| self.pick(t, c, side));
                self.holds(state, m, base, from, count, by, steps.min(STEPS / 2))
            });
            ways.push(self.ar.ite(c, x, y));
            return self.ar.or(&ways);
        }
        if let Some(("ptr_cast", pair)) = self.prim_of(base)
            && let TyKind::Tuple(pair) = pair.kind()
            && let inner = self.ar.arg(base, 0)
            && let whole = self.size_of(pair[0])
            && by.is_none_or(|by| by == whole && self.sh.size(pair[1]) == Some(1))
        {
            if by.is_some() {
                let way = self.holds(state, m, inner, from, count, None, steps - 1);
                ways.push(way);
                return self.ar.or(&ways);
            }
            let way = self.recounted(state, m, inner, (pair[0], pair[1]), from, count, steps - 1);
            ways.push(way);
        }
        if by.is_none()
            && state != State::Owned
            && !self.memory.by_parts
            && let Some(("ptr_field", field)) = self.prim_of(base)
            && (self.memory.written || matches!(state, State::Ready | State::Within | State::Alone) || !self.is_promised(field))
        {
            let whole = self.ar.arg(base, 0);
            let (one, end) = (self.ar.int(1), self.ar.add(from, count));
            let here = [self.ar.le(zero, from), self.ar.le(end, one)];
            let there = self.holds(state, m, whole, zero, one, None, steps - 1);
            let way = self.ar.and(&[here[0], here[1], there]);
            ways.push(way);
        }
        if by.is_none()
            && state == State::Ready
            && !self.memory.by_parts
            && let Some(of) = self.pointed_to(base)
            && !ways.contains(&Arena::TRUE)
            && let Some(way) = self.by_fields(m, base, of, from, count, steps - 1)
        {
            ways.push(way);
        }
        if by.is_none()
            && !self.memory.through
            && let Some(("int_to_ptr", of)) = self.prim_of(base)
            && !ways.contains(&Arena::TRUE)
        {
            let address = self.ar.arg(base, 0);
            for (near, t) in self.near(address, base) {
                let start = self.address(near, t);
                let away = self.ar.sub(address, start);
                let bytes = Ty::new(TyKind::Int(IntTy::U8));
                let q = self.recast(near, t, bytes);
                let q = self.moved_by(q, away);
                let q = self.recast(q, bytes, of);
                self.memory.through = true;
                let way = self.holds(state, m, q, from, count, None, steps - 1);
                self.memory.through = false;
                ways.push(way);
            }
        }
        if ways.contains(&Arena::TRUE) {
            return Arena::TRUE;
        }
        let way = self.before(state, m, base, from, count, by, steps - 1);
        ways.push(way);
        self.ar.or(&ways)
    }
    fn pointed_to(&self, base: T) -> Option<Ty> {
        match self.prim_of(base)? {
            ("int_to_ptr", of) => Some(self.bare(of)),
            ("ptr_cast", pair) => match pair.kind() {
                TyKind::Tuple(pair) => Some(self.bare(pair[1])),
                _ => None,
            },
            _ => None,
        }
    }
    fn by_fields(&mut self, m: T, base: T, of: Ty, from: T, count: T, steps: u32) -> Option<T> {
        let TyKind::Adt(d, args) = of.kind() else { return None };
        let a = self.sh.p.adts.get(&d).filter(|a| !a.is_enum && a.invariant.is_none() && !a.linear && a.c.is_none())?;
        let fields: Vec<Ty> = a.variants[0].fields.iter().map(|f| f.ty.subst(args)).collect();
        if fields.is_empty() || !self.is_written_by_fields(m, base) {
            return None;
        }
        let (zero, one) = (self.ar.int(0), self.ar.int(1));
        let end = self.ar.add(from, count);
        let mut all = vec![self.ar.le(zero, from), self.ar.le(end, one)];
        for i in 0..fields.len() as u32 {
            let p = self.field_at(base, of, i);
            let before = std::mem::replace(&mut self.memory.by_parts, true);
            let way = self.holds(State::Ready, m, p, zero, one, None, steps);
            self.memory.by_parts = before;
                if way == Arena::FALSE {
                return None;
            }
            all.push(way);
        }
        Some(self.ar.and(&all))
    }
    fn is_written_by_fields(&self, mut m: T, base: T) -> bool {
        for _ in 0..STEPS {
            let Some((name, _)) = self.prim_of(m) else { return false };
            if name == "stored" {
                let mut p = self.ar.arg(m, 1);
                while let Some(("ptr_field", _)) = self.prim_of(p) {
                    p = self.ar.arg(p, 0);
                    if p == base {
                        return true;
                    }
                }
            }
            m = self.ar.arg(m, 0);
        }
        false
    }
    fn near(&mut self, address: T, but: T) -> Vec<(T, Ty)> {
        let (mut open, mut atoms) = (vec![address], FxHashSet::default());
        while let Some(t) = open.pop() {
            if self.ar.as_int(t).is_none() && atoms.len() < MOST_LOOKED_AT && atoms.insert(t) {
                open.extend(self.ar.args(t));
            }
        }
        let mut all: Vec<(T, Ty)> = vec![];
        for t in &atoms {
            if let Some(("ptr_to_int", of)) = self.prim_of(*t) {
                let (base, _) = self.split(self.ar.arg(*t, 0));
                all.push((base, self.bare(of)));
            }
        }
        for i in (0..self.memory.marks.len()).rev() {
            let Mark { base, of, .. } = self.memory.marks[i];
            if all.iter().any(|x| x.0 == base) {
                continue;
            }
            let shares = match self.prim_of(base) {
                Some(("int_to_ptr", _)) => {
                    let start = self.ar.arg(base, 0);
                    self.ar.lin(start).v.iter().any(|(x, _)| atoms.contains(x))
                }
                _ => false,
            };
            if shares {
                all.push((base, of));
            }
        }
        all.retain(|x| x.0 != but);
        all.sort_unstable_by_key(|x| x.0);
        all.dedup();
        let skip = all.len().saturating_sub(MOST_NEAR);
        all.split_off(skip)
    }
    fn choice(&self, mut t: T) -> Option<T> {
        while matches!(self.ar.op(t), Op::Fld | Op::Upd) {
            t = self.ar.arg(t, 0);
        }
        (self.ar.op(t) == Op::Ite).then(|| self.ar.arg(t, 0))
    }
    fn choice_of_address(&self, base: T) -> Option<T> {
        let mut t = base;
        while let Some(("int_to_ptr" | "ptr_cast" | "ptr_field" | "ptr_part", _)) = self.prim_of(t) {
            t = self.ar.arg(t, 0);
        }
        if t == base { None } else { self.choice(t).or_else(|| self.ar.lin(t).v.iter().find_map(|(x, _)| self.choice(*x))) }
    }
    fn pick(&mut self, t: T, c: T, side: bool) -> T {
        let (mut open, mut seen, mut map) = (vec![t], FxHashSet::default(), vec![]);
        while let Some(x) = open.pop() {
            if x < c || seen.len() > MOST_LOOKED_AT || !seen.insert(x) {
                continue;
            }
            if self.ar.op(x) == Op::Ite && self.ar.arg(x, 0) == c {
                map.push((x, self.ar.arg(x, if side { 1 } else { 2 })));
            } else {
                open.extend(self.ar.args(x));
            }
        }
        if map.is_empty() { t } else { self.ar.replace(t, &map) }
    }
    #[allow(clippy::too_many_arguments)]
    fn recounted(&mut self, state: State, m: T, p: T, (old, new): (Ty, Ty), from: T, count: T, steps: u32) -> T {
        if state.endures() && !(self.any_bits(old) && self.any_bits(new)) {
            return Arena::FALSE;
        }
        if state == State::Ready && old != new && !self.any_bits(new) {
            return self.moved_whole(m, p, new, from, count);
        }
        if state == State::Inside && !self.any_bits(old) && !self.is_given(p) {
            return Arena::FALSE;
        }
        if let TyKind::Array(x, n) = old.kind()
            && x == new
        {
            let n = self.const_ty(n);
            let end = self.ar.add(from, count);
            let (zero, one) = (self.ar.int(0), self.ar.int(1));
            let within = if state == State::Owned && !self.memory.covering { [self.ar.eq(zero, from), self.ar.eq(end, n)] } else { [self.ar.le(zero, from), self.ar.le(end, n)] };
            let whole = self.holds(state, m, p, zero, one, None, steps);
            return self.ar.and(&[within[0], within[1], whole]);
        }
        match (self.sh.size(old), self.sh.size(new)) {
            (Some(a), Some(b)) if a > 0 && b > 0 && b % a == 0 => {
                let (from, count) = (self.ar.scale(b / a, from), self.ar.scale(b / a, count));
                self.holds(state, m, p, from, count, None, steps)
            }
            (Some(a), Some(b)) if a > 0 && b > 0 && a % b == 0 => {
                let k = self.ar.int(a / b);
                let end = self.ar.add(from, count);
                let end = self.ar.add_k(end, a / b - 1);
                let whole = if state == State::Owned && !self.memory.covering {
                    let zero = self.ar.int(0);
                    let left = [self.ar.rem(from, k), self.ar.rem(count, k)].map(|x| self.ar.eq(x, zero));
                    self.ar.and(&left)
                } else {
                    Arena::TRUE
                };
                let (first, end) = (self.ar.div(from, k), self.ar.div(end, k));
                let count = self.ar.sub(end, first);
                let there = self.holds(state, m, p, first, count, None, steps);
                self.ar.and(&[whole, there])
            }
            (Some(1), None) if self.ar.as_int(from).is_some() && self.ar.as_int(count).is_some() => {
                let by = self.size_of(new);
                let [first, some] = [from, count].map(|n| self.ar.as_int(n).unwrap());
                let (first, some) = (self.ar.scale(first, by), self.ar.scale(some, by));
                let here = self.holds(state, m, p, first, some, None, steps);
                let there = self.holds(state, m, p, from, count, Some(by), steps);
                self.ar.or(&[here, there])
            }
            (Some(1), None) => {
                let by = self.size_of(new);
                self.holds(state, m, p, from, count, Some(by), steps)
            }
            (None, Some(1)) if self.ar.as_int(from) == Some(0) => {
                let by = self.size_of(old);
                match self.divided(count, by) {
                    Some(count) => self.holds(state, m, p, from, count, None, steps),
                    None => Arena::FALSE,
                }
            }
            _ => Arena::FALSE,
        }
    }
    fn is_given(&mut self, p: T) -> bool {
        let from = self.origin(p);
        self.memory.gave.contains(&from)
    }
    fn moved_whole(&mut self, m: T, p: T, of: Ty, from: T, count: T) -> T {
        let by = self.size_of(of);
        let (base, _) = self.split(p);
        let carried: Vec<Carried> = self.memory.carried.iter().filter(|c| c.memory == m && c.to == base).copied().collect();
        let mut ways = vec![];
        for c in carried {
            if let Some(("ptr_cast", pair)) = self.prim_of(c.from)
                && let TyKind::Tuple(pair) = pair.kind()
                && pair[0] == of
                && let Some(some) = self.divided(c.count, by)
            {
                let was = self.ar.arg(c.from, 0);
                let end = self.ar.add(from, count);
                let within = self.ar.le(end, some);
                let then = self.holds(State::Ready, c.earlier, was, from, count, None, STEPS / 2);
                ways.push(self.ar.and(&[within, then]));
            }
        }
        self.ar.or(&ways)
    }
    fn any_bits(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Int(_) | TyKind::Float(_) | TyKind::Ptr(_) => true,
            TyKind::Simd(x, _) | TyKind::Array(x, _) => self.any_bits(x),
            TyKind::Tuple(ts) => ts.iter().all(|t| self.any_bits(*t)),
            TyKind::Adt(d, args) => self.sh.p.adts.get(&d).is_some_and(|a| a.variants.len() == 1 && (!self.sh.p.defs[d].sealed || self.home == Some(self.sh.p.module_of(d))) && a.invariant.is_none() && !a.linear && a.variants[0].fields.iter().all(|f| self.any_bits(f.ty.subst(args)))),
            _ => resolve::is_plain_in(self.sh.p, &self.bounds, t),
        }
    }
    fn divided(&mut self, t: T, by: T) -> Option<T> {
        if self.ar.as_int(t) == Some(0) {
            return Some(t);
        }
        if t == by {
            return Some(self.ar.int(1));
        }
        let args: Vec<T> = self.ar.args(t).to_vec();
        match self.ar.op(t) {
            Op::Wrap => self.divided(args[0], by),
            Op::Ite => {
                let (x, y) = (self.divided(args[1], by)?, self.divided(args[2], by)?);
                Some(self.ar.ite(args[0], x, y))
            }
            Op::Mul => {
                let at = args.iter().position(|x| *x == by)?;
                let one = self.ar.int(1);
                let rest = args.iter().enumerate().filter(|(i, _)| *i != at).map(|x| *x.1);
                Some(rest.fold(one, |a, b| self.ar.mul(a, b)))
            }
            Op::Lin => {
                let lin = self.ar.lin(t);
                if lin.k != 0 {
                    return None;
                }
                let mut sum = self.ar.int(0);
                for (x, c) in lin.v {
                    let x = self.divided(x, by)?;
                    let x = self.ar.scale(c, x);
                    sum = self.ar.add(sum, x);
                }
                Some(sum)
            }
            _ => None,
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn marked(&mut self, state: State, m: T, base: T, from: T, count: T, by: Option<T>, ways: &mut Vec<T>) {
        let (plain, whose, turning) = (self.memory.plain, self.memory.whose, self.memory.turning);
        let (taking, moving) = (self.memory.counted.taking, self.memory.taking);
        let gives = |x: &Mark| match (state, x.state) {
            (State::Within, _) => true,
            (State::Ready | State::Inside, State::Guards) => x.known == turning,
            (State::Ready, State::Lasting) => x.stays && !moving,
            (State::Ready, State::Lent) => x.stays,
            (State::Ready, State::Fixed) => (x.stays || !taking) && !moving,
            (State::Inside, State::Owned | State::Lasting | State::Standing | State::Lent) => plain || !x.shown,
            (State::Standing, State::Lasting) => true,
            (a, b) => a == b && (!x.shown || b.endures() || plain && (a != State::Owned || x.whose.serves(whose))),
        };
        let only_bits = state == State::Ready && self.memory.only_bits;
        let mut found: Vec<Mark> = self.memory.marks.iter().filter(|x| (x.memory == m || x.state.endures()) && x.base == base && gives(x) && (!only_bits || self.any_bits(x.of))).copied().collect();
        if state == State::Ready && !self.memory.emptied.is_empty() {
            found.retain_mut(|x| x.state != State::Lent || self.is_refilled(m, x, base));
        }
        if !only_bits && !self.memory.every.is_empty() {
            let each = self.one_of_each(state, base, from);
            found.extend(each.into_iter().filter(|x| gives(x)));
        }
        if !only_bits && !self.memory.counted.parted.is_empty() {
            found.extend(self.by_parts_of(state, base));
        }
        let zero = self.ar.int(0);
        let known = Arena::TRUE;
        match self.prim_of(base) {
            _ if only_bits || state == State::Owned || state.endures() || state == State::Inside && self.is_shown(base) => {}
            Some(("addr_of" | "ptr_part" | "addr_seen", _)) if self.is_the_start(m, base) => found.push(Mark { state, memory: m, base, of: Ty::UNIT, from: zero, count: self.ar.int(1), known, shown: false, whose: Whose::Lent, stays: false, told: false }),
            Some(("slice_ptr", _)) if self.is_the_start(m, base) => {
                let s = self.ar.arg(base, 0);
                let count = self.ar.seq_len(s);
                found.push(Mark { state, memory: m, base, of: Ty::UNIT, from: zero, count, known, shown: false, whose: Whose::Lent, stays: false, told: false })
            }
            _ => {}
        }
        if let Some(by) = by {
            found.retain(|x| self.ar.op(x.count) != Op::Wrap);
            found.retain_mut(|x| match (self.divided(x.from, by), self.divided(x.count, by)) {
                (Some(f), Some(c)) => {
                    (x.from, x.count) = (f, c);
                    true
                }
                _ => false,
            });
        }
        for x in &mut found {
            x.known = self.memory.surely(x.known);
        }
        let end = self.ar.add(from, count);
        for x in &found {
            let stop = self.ar.add(x.from, x.count);
            let way = if state == State::Owned && !self.memory.covering { [x.known, self.ar.eq(x.from, from), self.ar.eq(end, stop)] } else { [x.known, self.ar.le(x.from, from), self.ar.le(end, stop)] };
            ways.push(self.ar.and(&way));
        }
        let carried: Vec<Carried> = self.memory.carried.iter().filter(|c| state == State::Ready && c.memory == m && c.to == base).copied().collect();
        for c in carried {
            let some = match by {
                Some(by) => self.divided(c.count, by),
                None => Some(c.count),
            };
            if let Some(some) = some {
                let within = self.ar.le(end, some);
                let then = self.holds(state, c.earlier, c.from, from, count, by, STEPS / 2);
                ways.push(self.ar.and(&[within, then]));
            }
        }
        if state == State::Owned || found.len() > 5 || ways.contains(&Arena::TRUE) {
            return;
        }
        for x in &found {
            for y in found.iter().filter(|y| (y.known, y.from, y.count) != (x.known, x.from, x.count)) {
                let (first, last) = (self.ar.add(x.from, x.count), self.ar.add(y.from, y.count));
                let way = [x.known, y.known, self.ar.le(x.from, from), self.ar.le(y.from, first), self.ar.le(end, last)];
                ways.push(self.ar.and(&way));
            }
        }
    }
    fn is_refilled(&mut self, m: T, mark: &mut Mark, base: T) -> bool {
        let (here, zero) = (self.origin(base), self.ar.int(0));
        let mut emptied = vec![];
        for (p, _, count) in self.memory.emptied.clone() {
            let from = self.origin(p);
            if from == here || !self.distinct(from, base) {
                emptied.push((p, from, count));
            }
        }
        for (p, from, count) in emptied {
            let mut full = self.is_full_since(m, mark.memory, p, from);
            if full != Arena::TRUE && !self.memory.refilling {
                self.memory.refilling = true;
                let now = self.holds(State::Ready, m, p, zero, count, None, STEPS / 2);
                self.memory.refilling = false;
                full = self.ar.or(&[full, now]);
            }
            mark.known = self.ar.and(&[mark.known, full]);
        }
        mark.known != Arena::FALSE
    }
    fn is_full_since(&mut self, m: T, since: T, p: T, from: T) -> T {
        let (mut open, mut seen, mut full) = (vec![m], FxHashSet::default(), vec![]);
        while let Some(m) = open.pop() {
            if m == since || !seen.insert(m) {
                continue;
            }
            if let Some(x) = self.memory.refilled.get(&(m, p)) {
                full.push(*x);
                continue;
            }
            let args = self.ar.args(m).to_vec();
            match self.prim_of(m) {
                Some(("taken", _)) if self.origin(args[1]) == from => return Arena::FALSE,
                Some(("call takes" | "call frees", _)) if args[1..].iter().take_while(|x| **x != Arena::TRUE).any(|x| *x == from) => return Arena::FALSE,
                Some((name, _)) if name.starts_with("loop") => {}
                Some(_) => open.push(args[0]),
                None if self.ar.op(m) == Op::Ite => open.extend(&args[1..]),
                None => {}
            }
        }
        self.ar.and(&full)
    }
    fn settle_what_was_lent(&mut self, m: T) {
        for (p, _, count) in self.memory.emptied.clone() {
            if !self.memory.refilled.contains_key(&(m, p)) {
                self.memory.answers.clear();
                self.memory.work = WORK;
                let zero = self.ar.int(0);
                let full = self.holds(State::Ready, m, p, zero, count, None, STEPS);
                if full != Arena::FALSE {
                    self.memory.refilled.insert((m, p), full);
                    self.memory.answers.clear();
                }
            }
        }
    }
    fn is_marked(&mut self, p: T, state: State) -> bool {
        let here = self.origin(p);
        let marks: Vec<T> = self.memory.marks.iter().filter(|x| x.state == state).map(|x| x.base).collect();
        marks.into_iter().any(|x| self.origin(x) == here)
    }
    fn is_the_start(&self, m: T, base: T) -> bool {
        match self.prim_of(m) {
            Some(("loop calls" | "loop takes" | "loop frees" | "call takes" | "call frees", _)) => base > m,
            Some(_) => false,
            None => self.ar.op(m) == Op::Sym,
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn before(&mut self, state: State, m: T, base: T, from: T, count: T, by: Option<T>, steps: u32) -> T {
        let Some((name, _)) = self.prim_of(m).filter(|_| !state.endures()) else { return Arena::FALSE };
        let mut old = self.ar.arg(m, 0);
        while let Some(("gives", _)) = self.prim_of(old).filter(|_| state != State::Owned)
            && !self.memory.marked.contains(&old)
        {
            old = self.ar.arg(old, 0);
        }
        if state == State::Ready && by.is_none() && name.starts_with("call") {
            let told: Vec<Mark> = self.memory.marks.iter().filter(|x| x.memory == m && x.base == base && x.state == State::Ready && (self.memory.plain || !x.shown) && (!self.memory.only_bits || self.any_bits(x.of))).copied().collect();
            if let [x] = told[..]
                && x.from != from
            {
                let (end, stop) = (self.ar.add(from, count), self.ar.add(x.from, x.count));
                let first = self.ar.sub(x.from, from);
                let last = [x.known, self.ar.le(x.from, end), self.ar.le(end, stop)];
                let last = self.ar.and(&last);
                if last != Arena::FALSE {
                    let whole = self.since(name, state, m, old, base, from, count, by, steps);
                    let before = self.since(name, state, m, old, base, from, first, by, steps / 2);
                    let both = self.ar.and(&[last, before]);
                    return self.ar.or(&[whole, both]);
                }
            }
        }
        self.since(name, state, m, old, base, from, count, by, steps)
    }
    #[allow(clippy::too_many_arguments)]
    fn since(&mut self, name: &str, state: State, m: T, old: T, base: T, from: T, count: T, by: Option<T>, steps: u32) -> T {
        let same = |s: &mut Self| s.holds(state, old, base, from, count, by, steps + 1);
        match name {
            "loop" | "call" => same(self),
            "loop takes" if state != State::Ready => same(self),
            "loop takes" | "loop frees" if self.ar.args(m).len() == 1 => Arena::FALSE,
            "loop calls" => {
                if self.is_owned(base) || self.is_held(base) { same(self) } else { Arena::FALSE }
            }
            "ended" => {
                let (gone, here) = (self.ar.args(m)[1..].to_vec(), self.origin(base));
                let root = self.root(here);
                let was_a_number = matches!(self.prim_of(root), Some(("int_to_ptr", _)));
                if self.is_among(here, &gone) || was_a_number && gone.iter().any(|g| root > *g) { Arena::FALSE } else { same(self) }
            }
            "call takes" if state != State::Ready => same(self),
            "call takes" | "call frees" | "loop takes" | "loop frees" => {
                let all = self.ar.args(m)[1..].to_vec();
                let mut parts = all.split(|x| *x == Arena::TRUE);
                let [lost, taken, kept] = [(); 3].map(|_| parts.next().unwrap_or_default());
                let here = self.origin(base);
                if !self.is_owned(here) && !self.is_held(here) {
                    return Arena::FALSE;
                }
                if !lost.contains(&here) && (kept.contains(&here) || !self.is_among(here, taken)) {
                    return same(self);
                }
                if name.ends_with("frees") && !self.lies_in_a_slot(base) {
                    #[cfg(test)]
                    if std::env::var("PROVE_WHY").is_ok_and(|x| x == "2") {
                        eprintln!("LOST {name} {} lost={} taken={:?}", self.said(here, 6), lost.contains(&here), taken.iter().map(|x| self.said(*x, 5)).collect::<Vec<_>>());
                    }
                    return Arena::FALSE;
                }
                if state != State::Ready {
                    return same(self);
                }
                let before = std::mem::replace(&mut self.memory.only_bits, true);
                let bits = same(self);
                self.memory.only_bits = before;
                bits
            }
            "stored" | "taken" | "moved" if state != State::Ready => same(self),
            "moved" => if self.origin(base) == self.ar.arg(m, 1) { Arena::FALSE } else { same(self) },
            "given" if state == State::Owned => {
                let [there, some, when] = [1, 2, 3].map(|i| self.ar.arg(m, i));
                let old = self.holds(state, old, base, from, count, by, steps + 1);
                if there != base && self.choice(there).is_none() {
                    return old;
                }
                let zero = self.ar.int(0);
                let (nothing, not) = (self.ar.le(some, zero), self.ar.not(when));
                let either = self.ar.or(&[nothing, not]);
                self.ar.and(&[either, old])
            }
            "gives" if state == State::Owned => {
                let (which, here) = (self.ar.arg(m, 1), self.origin(base));
                let g = &self.memory.given[self.ar.as_int(which).unwrap() as usize];
                let same = g.ways.iter().flat_map(|w| w.0).any(|i| self.memory.mine[i].block && self.memory.mine[i].base == here);
                let when = g.when;
                let old = self.holds(state, old, base, from, count, by, steps + 1);
                if !same {
                    return old;
                }
                let not = self.ar.not(when);
                self.ar.and(&[not, old])
            }
            "given" | "gives" | "got" | "gave" | "forgotten" => self.holds(state, old, base, from, count, by, steps + 1),
            "lost" => {
                let (there, when) = (self.ar.arg(m, 1), self.ar.arg(m, 2));
                if self.origin(base) != there {
                    return same(self);
                }
                let not = self.ar.not(when);
                if not == Arena::FALSE {
                    return not;
                }
                let old = same(self);
                self.ar.and(&[not, old])
            }
            "closed" if state == State::Within => same(self),
            "closed" => {
                let [there, at, some, when, first, last] = [1, 2, 3, 4, 5, 6].map(|i| self.ar.arg(m, i));
                let old = same(self);
                if there != base && self.distinct(there, base) {
                    return old;
                }
                if there != base || by.is_some() {
                    let Some(of) = self.pointed_to(base).filter(|_| by.is_none()) else { return Arena::FALSE };
                    let p = self.moved_by(base, from);
                    let (start, stop) = self.lies_between(of, p, count);
                    let ways = [self.ar.not(when), self.ar.le(stop, first), self.ar.le(last, start)];
                    let outside = self.ar.or(&ways);
                    return self.ar.and(&[outside, old]);
                }
                let (end, stop) = (self.ar.add(from, count), self.ar.add(at, some));
                let ways = [self.ar.not(when), self.ar.le(end, at), self.ar.le(stop, from)];
                let outside = self.ar.or(&ways);
                self.ar.and(&[outside, old])
            }
            "stored" | "taken" => {
                let [there, at, some] = [1, 2, 3].map(|i| self.ar.arg(m, i));
                if there != base {
                    return if name == "stored" || self.distinct(there, base) { same(self) } else { Arena::FALSE };
                }
                if by.is_some() {
                    return Arena::FALSE;
                }
                if state == State::Ready && self.memory.only_bits {
                    return if name == "stored" { same(self) } else { Arena::FALSE };
                }
                let (end, stop) = (self.ar.add(from, count), self.ar.add(at, some));
                let (left, right) = (self.ar.le(end, at), self.ar.le(stop, from));
                if name == "taken" {
                    let outside = self.ar.or(&[left, right]);
                    if outside == Arena::FALSE {
                        return outside;
                    }
                    let old = same(self);
                    return self.ar.and(&[outside, old]);
                }
                let within = [self.ar.le(at, from), self.ar.le(end, stop)];
                let within = self.ar.and(&within);
                if within == Arena::TRUE {
                    return within;
                }
                if left == Arena::TRUE || right == Arena::TRUE || steps < LEAST_TO_SPLIT {
                    let old = same(self);
                    return self.ar.or(&[within, old]);
                }
                let first_end = self.ar.ite(left, end, at);
                let last_from = self.ar.ite(right, from, stop);
                let (n, k) = (self.ar.sub(first_end, from), self.ar.sub(end, last_from));
                let first = self.holds(state, old, base, from, n, by, steps / 2);
                let last = self.holds(state, old, base, last_from, k, by, steps / 2);
                let both = self.ar.and(&[first, last]);
                self.ar.or(&[within, both])
            }
            _ => Arena::FALSE,
        }
    }

    pub fn points(&mut self, t: Ty) -> bool {
        let t = self.bare(t);
        if let Some(c) = self.memory.carrying.get(&t) {
            return *c;
        }
        self.memory.carrying.insert(t, false);
        let c = match t.kind() {
            TyKind::Ptr(_) => true,
            TyKind::Tuple(ts) => ts.iter().any(|x| self.points(*x)),
            TyKind::Adt(d, args) => match self.sh.p.adts.get(&d) {
                Some(_) if self.sh.raw_promises(d).is_some() => true,
                Some(a) => a.variants.iter().flat_map(|v| &v.fields).any(|f| self.points(f.ty.subst(args))),
                None => false,
            },
            _ => false,
        };
        self.memory.carrying.insert(t, c);
        c
    }
    pub fn pointers_in(&mut self, v: T, t: Ty, out: &mut Vec<T>) {
        if !self.points(t) {
            return;
        }
        let t = self.bare(t);
        if let TyKind::Ptr(_) = t.kind() {
            return out.push(v);
        }
        for (_, x, ft) in self.parts_of(v, t) {
            self.pointers_in(x, ft, out);
        }
    }
    fn parts_of(&mut self, v: T, t: Ty) -> Vec<(T, T, Ty)> {
        let mut out = vec![];
        match t.kind() {
            TyKind::Tuple(ts) => {
                for (i, x) in ts.iter().enumerate() {
                    let k = self.kind(*x);
                    out.push((Arena::TRUE, self.get(v, Proj::Field { i: i as u32, k }), *x));
                }
            }
            TyKind::Adt(d, _) => {
                let Some(adt) = self.sh.p.adts.get(&d) else { return out };
                let n = adt.variants.len() as u32;
                for (at, variant) in adt.variants.iter().enumerate() {
                    let at = at as u32;
                    let given = if n > 1 {
                        let (tag, k) = (self.ar.tag(v, n), self.ar.int(at as i128));
                        self.ar.eq(tag, k)
                    } else {
                        Arena::TRUE
                    };
                    for i in 0..variant.fields.len() as u32 {
                        let ft = self.field_ty(t, at, i);
                        if self.points(ft) {
                            let p = self.field_proj(t, at, i);
                            out.push((given, self.get(v, p), ft));
                        }
                    }
                }
            }
            _ => {}
        }
        out
    }
    pub fn sound(&mut self, v: T, t: Ty, out: &mut Vec<(T, DefId, ExprId)>) {
        if !self.points(t) {
            return;
        }
        let t = self.bare(t);
        let given = (self.memory.plain, self.memory.lending, self.memory.whose);
        let doubled = t.as_adt().is_some_and(|(d, _)| self.sh.p.defs[d].shared) || !self.moves(t);
        let copied = doubled || t.as_adt().is_some_and(|(d, _)| self.sh.hands_out(d));
        if copied {
            self.memory.whose = match doubled {
                true if self.memory.assuming || !given.0 => Whose::Copied,
                false if !given.0 => Whose::Kept,
                _ => given.2,
            };
            self.memory.plain = true;
            self.memory.lending |= self.memory.assuming;
        }
        if let TyKind::Adt(d, args) = t.kind()
            && let Some(def) = self.sh.raw_promises(d)
        {
            self.memory.lending = self.sh.lends_views(d);
            let body = self.sh.p.contract(def).unwrap();
            let mut vals = vec![v];
            for i in 0..self.field_count(t, 0) {
                let p = self.field_proj(t, 0, i);
                vals.push(self.get(v, p));
            }
            let mut fr = self.frame(&Source { def, body, targs: args, requires: false, skip: 0, own_words: false }, &vals);
            for c in &body.raw_requires {
                self.memory.counted.promised = true;
                let goal = self.stated_openly(|o| o.eval(&mut fr, *c));
                self.memory.counted.promised = false;
                out.push((goal, def, *c));
            }
            if self.memory.assuming {
                for i in 0..self.field_count(t, 0) {
                    if matches!(self.field_ty(t, 0, i).kind(), TyKind::Ptr(_)) {
                        if !copied {
                            self.own(vals[i as usize + 1]);
                        }
                    }
                }
            }
        }
        for (given, x, ft) in self.parts_of(v, t) {
            let from = out.len();
            let before = self.memory.provided;
            self.memory.provided = self.ar.and(&[before, given]);
            self.sound(x, ft, out);
            self.memory.provided = before;
            for p in &mut out[from..] {
                p.0 = self.ar.implies(given, p.0);
            }
        }
        (self.memory.plain, self.memory.lending, self.memory.whose) = given;
    }
    pub fn follow(&mut self, def: DefId, targs: Tys, args: &[T], depth: u32) -> Option<T> {
        let body = self.sh.p.body(def)?;
        if depth == 0 || body.value.0.is_none() {
            return None;
        }
        if !self.points(body.ty(body.value.0).subst(targs)) {
            let info = self.sh.info(def);
            return (depth < 4 && info.inline && info.deterministic && !info.recursive && !info.folded).then(|| self.open(def, targs, args).0);
        }
        self.followed(body, targs, args, body.value.0, depth)
    }
    fn where_it_runs(&mut self, def: DefId, targs: Tys, given: T) -> Option<T> {
        let b = self.sh.p.body(def)?;
        let (at, inner) = runs_at(self.sh.p, b)?;
        let p = self.followed(b, targs, &[given], at, 4)?;
        match inner {
            Some((def, args)) => self.where_it_runs(def, subst_tys(args, targs), p),
            None => Some(p),
        }
    }
    fn place_followed(&mut self, b: &'p Body, targs: Tys, args: &[T], e: ExprId, depth: u32) -> Option<T> {
        match b.exprs[e].kind {
            ExprKind::Field(x, i) => {
                let p = self.place_followed(b, targs, args, x, depth)?;
                Some(self.field_at(p, b.ty(x).subst(targs), i))
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad | Intrinsic::PtrPeek, args: given, .. } => self.followed(b, targs, args, b.expr_lists[given][0], depth),
            _ => None,
        }
    }
    fn followed(&mut self, b: &'p Body, targs: Tys, args: &[T], e: ExprId, depth: u32) -> Option<T> {
        let inner = |s: &mut Self, e: ExprId| s.followed(b, targs, args, e, depth);
        match b.exprs[e].kind {
            ExprKind::Local(l) => args.get(b.params.iter().position(|p| *p == l)?).copied(),
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => inner(self, tail),
            ExprKind::Field(x, i) => {
                let v = inner(self, x)?;
                let t = self.bare(b.ty(x).subst(targs));
                let p = self.field_proj(t, 0, i);
                Some(self.get(v, p))
            }
            ExprKind::Adt { variant, fields, base } if base.is_none() => {
                let vals: Option<Vec<(u32, T)>> = b.field_inits[fields].iter().map(|f| Some((f.field, inner(self, f.value)?))).collect();
                Some(self.build(b.ty(e).subst(targs), variant, &vals?, None))
            }
            ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, args: given, .. } => self.place_followed(b, targs, args, b.expr_lists[given][0], depth),
            ExprKind::Intrinsic { op: Intrinsic::PtrCast | Intrinsic::LooseCast, targs: of, args: given } => {
                let v = inner(self, b.expr_lists[given][0])?;
                let [from, to] = [of[0], of[1]].map(|t| t.subst(targs));
                Some(self.recast(v, from, to))
            }
            ExprKind::Intrinsic { op: Intrinsic::IntToPtr, targs: of, args: given } => {
                let v = inner(self, b.expr_lists[given][0])?;
                Some(self.pointer_from(v, of[0].subst(targs)))
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrToInt, targs: of, args: given } => {
                let v = inner(self, b.expr_lists[given][0])?;
                Some(self.address(v, of[0].subst(targs)))
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrPeek, targs: of, args: given } => {
                let p = inner(self, b.expr_lists[given][0])?;
                self.held_at(p, of[0].subst(targs))
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrAdd, args: given, .. } => {
                let [p, n] = [0, 1].map(|i| b.expr_lists[given][i]);
                let (p, n) = (inner(self, p)?, inner(self, n)?);
                Some(self.moved_by(p, n))
            }
            ExprKind::Call { callee: Callee::Fn { def, args: of }, args: given, .. } => {
                let vals: Option<Vec<T>> = b.args[given].iter().map(|a| inner(self, a.value)).collect();
                self.follow(def, subst_tys(of, targs), &vals?, depth - 1)
            }
            _ => None,
        }
    }
    fn gone(&mut self, before: T) -> Vec<[T; 2]> {
        let mut m = self.memory.now;
        let mut all = vec![];
        while m != before {
            let base = self.ar.arg(m, 1);
            let (bases, when) = match self.prim_of(m) {
                Some(("gives", _)) => {
                    let g = &self.memory.given[self.ar.as_int(base).unwrap() as usize];
                    let from = g.ways.iter().flat_map(|w| w.0).map(|i| self.memory.mine[i].base);
                    (from.chain([g.base]).collect(), g.when)
                }
                Some(("given", _)) => (vec![self.origin(base)], self.ar.arg(m, 3)),
                Some(("closed", _)) => (vec![self.origin(base)], self.ar.arg(m, 4)),
                _ => (vec![], Arena::FALSE),
            };
            for base in bases {
                self.memory.owned.remove(&base);
                self.memory.held.remove(&base);
                all.push([base, when]);
            }
            m = self.ar.arg(m, 0);
        }
        all.sort_unstable();
        all.dedup();
        self.memory.answers.clear();
        all
    }
    fn gone_from(&mut self, then: T, before: T) {
        let now = std::mem::replace(&mut self.memory.now, then);
        self.gone(before);
        self.memory.now = now;
    }
    pub fn own(&mut self, p: T) {
        let base = self.origin(p);
        if self.memory.plain {
            self.memory.held.insert(base);
        } else {
            self.memory.owned.insert(base);
        }
    }
    fn is_surely(&self, f: T) -> bool {
        let args = self.ar.args(f);
        f == Arena::TRUE
            || self.memory.surely(f) == Arena::TRUE
            || match self.ar.op(f) {
                Op::And => args.iter().all(|x| self.is_surely(*x)),
                Op::Or => args.iter().any(|x| self.is_surely(*x)),
                Op::Ite => args[1..].iter().all(|x| self.is_surely(*x)),
                _ => false,
            }
    }
    pub fn moves(&self, t: Ty) -> bool {
        !resolve::is_copy_in(self.sh.p, &self.bounds, self.bare(t))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Asker {
    Operation,
    Contract,
    Invariant,
}
#[derive(Clone)]
pub struct Asked {
    pub by: Asker,
    pub span: Span,
    pub what: String,
    pub outside: Option<String>,
}

impl<'p> Exec<'_, 'p> {
    pub fn starts_with_memory(&mut self) {
        if self.o.memory.on {
            let m = self.o.ar.sym(K::VAL, sym::EMPTY);
            let contents = self.o.ar.sym(K::VAL, sym::EMPTY);
            self.fr.env.extend([m, contents]);
            (self.o.memory.now, self.o.memory.contents) = (m, contents);
            self.o.memory.begun.insert(m, self.at);
        }
    }
    pub fn memory_slot(&self) -> LocalId {
        LocalId(self.fr.body.locals.len() as u32)
    }
    pub fn set_memory(&mut self, m: T) {
        let slot = self.memory_slot();
        self.fr.set(slot, m);
        self.o.memory.now = m;
        if self.o.prim_of(m).is_some_and(|(name, _)| name.starts_with("loop") || name.starts_with("call")) {
            self.o.memory.begun.entry(m).or_insert(self.at);
        }
    }
    pub fn contents_slot(&self) -> LocalId {
        LocalId(self.fr.body.locals.len() as u32 + 1)
    }
    fn set_contents(&mut self, c: T) {
        let slot = self.contents_slot();
        self.fr.set(slot, c);
        self.o.memory.contents = c;
    }
    pub fn contents_change(&mut self) {
        if self.o.memory.on {
            let c = self.o.ar.sym(K::VAL, sym::EMPTY);
            self.set_contents(c);
        }
    }
    fn whole_place(&self, place: Place) -> Place {
        let mut place = place;
        while let Some(under) = self.fr.alias.get(&place.root) {
            let proj = under.proj.iter().chain(&place.proj).copied().collect();
            place = Place { root: under.root, proj };
        }
        place
    }
    fn is_shown_at(&mut self, e: ExprId, at: Option<T>) {
        let Some((place, ty, whole)) = self.o.lent_place(&self.fr, e) else { return };
        let place = self.whole_place(place);
        if self.shown.iter().any(|x| x.place == place) {
            return;
        }
        let at = match at {
            Some(at) if whole => at,
            Some(at) => self.o.root(at),
            None => {
                let v = self.o.local(&self.fr, place.root);
                self.o.pointer_to(v, Some(place.root.0), false)
            }
        };
        self.shown.push(Shown { place, ty, at, may_be_gone: false, broken: false, unsettled: true });
    }
    fn is_only_lent(&self, place: &Place) -> bool {
        matches!(self.fr.body.locals[place.root].kind, LocalKind::Param(Mode::Read) | LocalKind::Borrow) || !place.proj.iter().all(|x| matches!(x, Proj::Field { .. } | Proj::Part { .. }))
    }
    pub fn settles(&mut self) {
        if !self.o.memory.on || self.o.memory.blind || self.o.memory.only_asks {
            return;
        }
        let one = self.o.ar.int(1);
        for i in 0..self.shown.len() {
            let Shown { place, ty, at, may_be_gone, broken, unsettled } = self.shown[i].clone();
            if !unsettled || self.fr.env[place.root.0 as usize].is_none() {
                continue;
            }
            self.shown[i].unsettled = false;
            if !self.o.points(ty) || self.is_only_lent(&place) {
                continue;
            }
            let v = self.o.read(&self.fr, &place);
            let known = self.still_whole(v, ty, self.at, self.o.memory.now);
            if known == Some(false) {
                continue;
            }
            let all = if known.is_some() { vec![] } else { self.promises_of(v, ty) };
            let whole = if all.iter().all(|x| self.o.is_surely(*x)) { Arena::TRUE } else { self.o.ar.and(&all) };
            if whole == Arena::TRUE && !broken {
                continue;
            }
            self.shown[i].broken = true;
            let now = self.o.memory.now;
            let there = if broken && !may_be_gone { self.o.put_at(now, at, one) } else { now };
            let gone = self.o.taken(now, at, one);
            let m = self.o.ar.ite(whole, there, gone);
            self.set_memory(m);
        }
    }
    fn promises_of(&mut self, v: T, t: Ty) -> Vec<T> {
        let mut all = vec![];
        self.o.sound(v, t, &mut all);
        self.flush();
        all.into_iter().map(|x| x.0).collect()
    }
    fn still_whole(&mut self, v: T, t: Ty, node: u32, memory: T) -> Option<bool> {
        let bare = self.o.bare(t);
        let mut known: Vec<Whole> = vec![];
        let mut from = v;
        loop {
            known.extend(self.whole.get(&from).into_iter().flatten().filter(|x| (from != v || x.of == bare) && self.tree.leads_to(x.node, node)));
            if self.o.ar.op(from) != Op::Fld {
                break;
            }
            from = self.o.ar.arg(from, 0);
        }
        if known.is_empty() {
            return None;
        }
        let now = self.promises_at(v, t, memory);
        known.into_iter().rev().find(|x| x.memory == memory || self.promises_at(v, t, x.memory) == now).map(|x| x.surely)
    }
    fn promises_at(&mut self, v: T, t: Ty, memory: T) -> Vec<T> {
        let now = std::mem::replace(&mut self.o.memory.now, memory);
        let all = self.promises_of(v, t);
        self.o.memory.now = now;
        all
    }
    pub fn whole_in_all(&mut self, l: LocalId, exits: &[(T, u32, T)]) -> Option<bool> {
        let t = self.fr.local_ty(l);
        if !self.o.memory.on || exits.iter().any(|x| x.0.is_none()) || exits.iter().all(|x| x.0 == exits[0].0) || !self.o.points(t) || !self.may_be_seen(l) {
            return None;
        }
        exits.iter().try_fold(true, |all, x| self.still_whole(x.0, t, x.1, x.2).map(|surely| all && surely))
    }
    pub fn unsettles(&mut self, p: &Place) {
        for x in &mut self.shown {
            x.unsettled |= x.place.root == p.root && (x.place.proj.starts_with(&p.proj) || p.proj.starts_with(&x.place.proj));
        }
    }
    fn is_whole_again(&mut self, first: T, at: Span, what: &str) {
        let Some(head) = self.heads.get(&first).copied() else { return };
        let one = self.o.ar.int(1);
        for x in self.shown.clone() {
            if !x.broken || self.fr.env[x.place.root.0 as usize].is_none() {
                continue;
            }
            let now = std::mem::replace(&mut self.o.memory.now, head);
            let was = self.o.known_or_asked(State::Ready, x.ty, x.at, one);
            self.o.memory.now = now;
            let is = self.o.known_or_asked(State::Ready, x.ty, x.at, one);
            let goal = self.o.ar.implies(was, is);
            let name = self.fr.body.locals[x.place.root].name;
            self.ask(goal, Asker::Invariant, at, format!("`{name}` is whole again in the next {what}"));
        }
    }
    fn changes_what_is_shown(&mut self, by: Option<(T, Ty, T)>, takes: bool) {
        if !self.o.memory.on || self.o.memory.blind {
            return;
        }
        if let Some(by) = by {
            for i in 0..self.shown.len() {
                self.shown[i].unsettled |= by.0 != self.shown[i].at;
            }
        }
        self.settles();
        let one = self.o.ar.int(1);
        for i in 0..self.shown.len() {
            let Shown { place, ty, at, .. } = self.shown[i].clone();
            if self.fr.env[place.root.0 as usize].is_none() || by.is_some_and(|by| self.o.is_beside_the_place((at, ty, one), by)) {
                continue;
            }
            self.shown[i].may_be_gone |= takes;
            let before = self.o.read(&self.fr, &place);
            let how = self.lent(ty);
            let v = self.changed(before, ty, how, sym::EMPTY);
            let lent = self.is_only_lent(&place);
            self.o.sound_where_ready(v, at, ty, lent);
            if !lent {
                let at = std::mem::replace(&mut self.at, crate::ctx::ROOT);
                self.is_whole(v, ty, false);
                self.at = at;
            }
            self.o.write(&mut self.fr, &place, v);
        }
        self.flush();
    }
    fn shown_may_go(&mut self, lost: &mut Vec<T>, reached: &mut Vec<T>) {
        for i in 0..self.shown.len() {
            let Shown { place, ty, .. } = self.shown[i].clone();
            if self.fr.env[place.root.0 as usize].is_some() && self.o.points(ty) {
                let v = self.o.read(&self.fr, &place);
                self.o.pointers_in(v, ty, lost);
                self.o.within_reach(v, ty, reached);
            }
        }
    }
    pub fn lies_there_again(&mut self, p: &Place) {
        if !self.o.memory.on {
            return;
        }
        let one = self.o.ar.int(1);
        for x in self.shown.clone() {
            if x.may_be_gone && x.place.root == p.root && x.place.proj.starts_with(&p.proj) {
                let m = self.o.put_at(self.o.memory.now, x.at, one);
                self.set_memory(m);
            }
        }
    }
    pub fn begins(&mut self, pat: PatId) {
        if self.shown.is_empty() {
            return;
        }
        let b = self.fr.body;
        let mut bound = vec![];
        pat_nodes(b, pat, &mut |q| {
            if let PatKind::Bind { local, .. } = b.pats[q].kind {
                bound.push(local);
            }
        });
        for l in bound {
            self.lies_there_again(&Place { root: l, proj: vec![] });
            self.shown.retain(|x| x.place.root != l);
        }
    }
    fn is_a_view_kept_in_a_value(&self, mut e: ExprId) -> bool {
        let b = self.fr.body;
        while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
            e = x;
        }
        matches!(b.exprs[e].kind, ExprKind::Field(..)) && matches!(b.exprs[e].ty.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str)
    }
    fn is_a_home(&mut self, l: LocalId, at: T) {
        let borrows = matches!(self.fr.body.locals[l].kind, LocalKind::Borrow | LocalKind::MutBorrow);
        if !borrows && matches!(self.o.prim_of(at), Some(("addr_of" | "slice_ptr", _))) && !self.homes.contains(&(l, at)) {
            self.homes.push((l, at));
        }
    }
    fn end_of(&mut self, is: impl Fn(LocalId) -> bool) {
        let gone: Vec<T> = self.homes.iter().filter(|x| is(x.0)).map(|x| x.1).collect();
        if self.o.memory.on && !gone.is_empty() {
            let m = self.o.after("ended", &[&[self.o.memory.now][..], &gone].concat());
            self.set_memory(m);
        }
    }
    pub fn end_of_what_is_bound(&mut self, e: ExprId) {
        if !self.homes.is_empty() {
            let b = self.fr.body;
            let mut bound = bound_within(b, e);
            bound.retain(|l| !matches!(b.locals[*l].ty.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str));
            self.end_of(|l| bound.contains(&l));
        }
    }
    pub fn end_of_all(&mut self) {
        let b = self.fr.body;
        match self.closures.last().filter(|_| !self.homes.is_empty()) {
            Some((c, _)) => {
                let mut bound = bound_within(b, b.closures[*c].body);
                bound.extend(b.closures[*c].params.iter().map(|p| p.local));
                self.end_of(|l| bound.contains(&l))
            }
            None => self.end_of(|_| true),
        }
    }
    fn shown_within(&mut self, e: ExprId) {
        let b = self.fr.body;
        let mut all = vec![];
        any_within(b, e, &|x| matches!(b.exprs[x].kind, ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, .. })).then(|| addresses(b, e, &mut all));
        for x in all {
            if self.o.lent_place(&self.fr, x).is_some_and(|p| self.fr.env[self.whole_place(p.0).root.0 as usize].is_some()) {
                self.is_shown_at(x, None);
            }
        }
    }
    fn find_owners(&mut self) {
        if self.owners.as_ref().is_none_or(|x| x.0 != self.fr.def) {
            let (p, b) = (self.o.sh.p, self.fr.body);
            let each = || (0..b.exprs.len()).map(|i| ExprId(i as u32));
            let stored: FxHashSet<ExprId> = each()
                .filter_map(|e| match b.exprs[e].kind {
                    ExprKind::Intrinsic { op: Intrinsic::PtrStore, args, .. } => Some(b.expr_lists[args][1]),
                    _ => None,
                })
                .collect();
            let all: FxHashSet<ExprId> = each().filter(|e| owner(p, b, *e) && !stored.contains(e)).collect();
            let any = !all.is_empty() || b.params.iter().any(|l| b.locals[*l].kind == LocalKind::Param(Mode::Move) && frees_unseen(p, b.locals[*l].ty));
            self.owners = Some((self.fr.def, all, any));
        }
    }
    pub fn freed_on_leaving(&mut self) {
        if self.o.memory.on {
            self.find_owners();
            if self.owners.as_ref().unwrap().2 {
                self.contents_change();
            }
        }
    }
    pub fn freed_after(&mut self, s: &Stmt) {
        if !self.o.memory.on {
            return;
        }
        self.find_owners();
        let all = &self.owners.as_ref().unwrap().1;
        let of = match s.kind {
            StmtKind::Let { init, els, .. } => [init, els],
            StmtKind::Provide { value, .. } => [value, ExprId::NONE],
            StmtKind::Expr(e) => [e, ExprId::NONE],
            _ => return,
        };
        let within = |e: ExprId| e.is_some() && !all.is_empty() && any_within(self.fr.body, e, &|x| all.contains(&x));
        if of.into_iter().any(within) {
            self.contents_change();
        }
    }
    pub fn is_still(&self, def: DefId, targs: Tys) -> bool {
        let info = self.o.sh.info(def);
        let p = self.o.sh.p;
        info.still || info.deterministic && self.o.runs(def, targs) && p.fns.get(&def).is_some_and(|s| s.params.iter().all(|q| matches!(q.ty.subst(targs).kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Ptr(_))))
    }
    pub fn stirs_within(&self, e: ExprId) -> bool {
        let (sh, b) = (self.o.sh, self.fr.body);
        any_within(b, e, &|x| {
            stirs_alone(sh.p, b, x)
                || match b.exprs[x].kind {
                    ExprKind::Call { callee: Callee::Fn { def, args, .. }, .. } => !sh.p.states_of_memory(def) && !self.is_still(def, subst_tys(args, self.fr.targs)),
                    ExprKind::Call { .. } => true,
                    ExprKind::Intrinsic { op, .. } => crate::shared::changes_contents(op),
                    ExprKind::Assign { mut place, .. } | ExprKind::AssignOp { mut place, .. } => {
                        while let ExprKind::Field(x, _) | ExprKind::Index(x, _) = b.exprs[place].kind {
                            place = x;
                        }
                        matches!(b.exprs[place].kind, ExprKind::Local(l) if self.is_seen(l))
                    }
                    _ => false,
                }
        })
    }
    fn find_pointed_at(&mut self) {
        if self.pointed_at.as_ref().is_some_and(|x| x.0 == self.fr.def) {
            return;
        }
        let b = self.fr.body;
        let mut all = FxHashSet::default();
        let mut note = |mut e: ExprId| {
            while let ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(_, x) = b.exprs[e].kind {
                e = x;
            }
            if let ExprKind::Local(l) = b.exprs[e].kind {
                all.insert(l);
            }
        };
        let is_a_number = |e: ExprId| matches!(b.exprs[e].ty.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Ptr(_) | TyKind::Simd(..));
        for e in &b.exprs.raw {
            match e.kind {
                ExprKind::Intrinsic { op, args, .. } => b.expr_lists[args].iter().filter(|a| op.is_address() || !is_a_number(**a)).for_each(|a| note(*a)),
                ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode == Mode::Mut || !is_a_number(a.value)).for_each(|a| note(a.value)),
                ExprKind::Coerce(Coercion::ToMut, base) => note(base),
                ExprKind::Slice { base, .. } | ExprKind::Coerce(_, base) if !is_a_number(base) => note(base),
                ExprKind::Adt { fields, .. } => b.field_inits[fields].iter().filter(|x| x.mode == Mode::Mut).for_each(|x| note(x.value)),
                _ => {}
            }
        }
        for c in &b.closures.raw {
            all.extend(c.captures.iter().map(|x| x.local));
        }
        self.pointed_at = Some((self.fr.def, all));
    }
    fn is_seen(&self, l: LocalId) -> bool {
        let b = self.fr.body;
        b.locals[l].kind == LocalKind::MutBorrow || matches!(b.locals[l].kind, LocalKind::Param(Mode::Mut)) || matches!(self.fr.local_ty(l).kind(), TyKind::MutRef(_)) || self.fr.alias.contains_key(&l) || self.pointed_at.as_ref().is_none_or(|x| x.1.contains(&l))
    }
    pub fn stirrable(&mut self) -> Vec<(LocalId, Change)> {
        if !self.o.raw || self.o.memory.on {
            return vec![];
        }
        self.find_pointed_at();
        let b = self.fr.body;
        let shows = |l: LocalId| {
            let t = self.fr.local_ty(l);
            match self.o.bare(t).kind() {
                _ if b.locals[l].kind == LocalKind::Param(Mode::Read) => false,
                TyKind::Slice(_) | TyKind::Str => true,
                _ => self.is_seen(l) && holds_elements(self.o.sh.p, t),
            }
        };
        let here = |l: &LocalId| self.fr.env[l.0 as usize].is_some() && !self.fr.alias.contains_key(l) && !self.fr.by_index_alone.contains(l);
        (0..b.locals.len() as u32).map(LocalId).filter(here).filter(|l| shows(*l)).map(|l| (l, Change::Contents)).collect()
    }
    pub fn may_be_seen(&mut self, l: LocalId) -> bool {
        self.find_pointed_at();
        self.is_seen(l)
    }
    pub fn sync_memory(&mut self) {
        if self.o.memory.on {
            let slot = self.fr.body.locals.len();
            (self.o.memory.now, self.o.memory.contents) = (self.fr.env[slot], self.fr.env[slot + 1]);
        }
    }
    pub fn supposing<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.o.memory.assuming, true);
        let now = self.o.memory.now;
        let r = f(self);
        self.o.memory.assuming = was;
        if self.o.memory.now != now {
            self.set_memory(self.o.memory.now);
        }
        r
    }
    fn ask(&mut self, goal: T, by: Asker, span: Span, what: String) {
        #[cfg(test)]
        if std::env::var("PROVE_SHOW").is_ok_and(|f| self.o.sh.p.path(self.fr.def).ends_with(&f)) {
            println!("ASKED {what}\n   {}", self.o.said(goal, 7));
        }
        self.asked.push(Asked { by, span, what, outside: None });
        self.oblige(goal, Why::Raw(self.asked.len() as u32 - 1));
    }
    pub fn speaks_of_memory(&self, e: ExprId) -> bool {
        let b = self.fr.body;
        let mut found = matches!(b.exprs[e].kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.o.sh.p.states_of_memory(def));
        children(b, e, &mut |c| found = found || self.speaks_of_memory(c));
        found
    }
    pub fn asserts_of_memory(&mut self, cond: ExprId, at: Span) -> bool {
        let asks = self.o.memory.on && self.speaks_of_memory(cond);
        if asks {
            let now = self.o.memory.now;
            let goal = self.o.eval(&mut self.fr, cond);
            self.o.memory.now = now;
            self.flush();
            self.o.memory.nothing_is_passed();
            let what = format!("assert {}", Words { p: self.o.sh.p, b: self.fr.body, names: &Names::default() }.whole(cond));
            self.ask(goal, Asker::Contract, at, what);
            let known = self.told_already(|x| x.supposing(|x| x.o.eval(&mut x.fr, cond)));
            self.flush();
            self.assume(known);
        }
        asks
    }
    pub fn asks_in_a_loop(&mut self, goal: T, clause: ExprId, at: Span) -> bool {
        let asks = self.o.memory.on && self.speaks_of_memory(clause);
        if asks {
            self.flush();
            let what = format!("invariant {}", Words { p: self.o.sh.p, b: self.fr.body, names: &Names::default() }.whole(clause));
            self.ask(goal, Asker::Invariant, at, what);
        }
        asks
    }
    fn stated(&mut self, s: &Source<'p>, args: &[T], result: Option<T>, which: &[ExprId]) -> Vec<T> {
        let mut fr = self.o.frame(s, args);
        let before = std::mem::replace(&mut self.o.memory.own_words, s.own_words);
        fr.old = fr.env.clone();
        if let Some(r) = result
            && s.body.result_local.0.is_some()
        {
            fr.env[s.body.result_local.0.0 as usize] = r;
        }
        let all = which
            .iter()
            .map(|c| {
                let v = self.o.eval(&mut fr, *c);
                self.flush();
                v
            })
            .collect();
        self.o.memory.own_words = before;
        all
    }
    fn suppose(&mut self, s: &Source<'p>, args: &[T], result: Option<T>, which: &[ExprId]) {
        for f in self.supposing(|x| x.stated(s, args, result, which)) {
            self.assume(f);
        }
    }
    fn asks_no_more_than_was_promised(&mut self, args: &[T]) {
        let all = self.o.sh.raw_contracts(self.fr.def, &[]);
        let [own, others @ ..] = &all[..] else { return };
        let Some(first) = own.body.raw_requires.first().filter(|_| own.def == self.fr.def && self.o.sh.p.promised(own.def, &[]).is_some()) else { return };
        self.flush();
        let (here, before) = (self.leaves_from(), self.o.memory.now);
        self.o.memory.starts = true;
        for s in others {
            self.suppose(s, args, None, &s.body.raw_requires);
        }
        self.o.memory.starts = false;
        self.asks_before(Asker::Contract, own, args, &[], own.body.exprs[*first].span);
        self.set_memory(before);
        self.flush();
        self.goes_on_at(here);
    }
    pub fn starts_with_what_is_stated(&mut self, args: &[T]) {
        if self.o.memory.on {
            self.asks_no_more_than_was_promised(args);
            for s in self.o.sh.raw_contracts(self.fr.def, &[]) {
                if s.requires {
                    self.o.memory.starts = true;
                    self.suppose(&s, args, None, &s.body.raw_requires);
                    self.o.memory.starts = false;
                }
            }
        }
    }
    pub fn asks_by_address(&mut self, def: DefId, targs: Tys, like: DefId, at: Span) {
        let targs: Vec<Ty> = targs.iter().map(|t| self.fr.subst(*t)).collect();
        let targs = intern_tys(&targs);
        let own = self.o.sh.raw_contracts(def, targs);
        let model = if like.is_some() { self.o.sh.raw_contracts(like, &[]) } else { vec![] };
        if like == def || own.is_empty() && model.is_empty() || matches!(self.o.sh.p.fns[&def].c, Some(CFn::Called { .. })) {
            return;
        }
        self.flush();
        let (here, before) = (self.leaves_from(), self.o.memory.now);
        self.memory_elsewhere();
        let sig = &self.o.sh.p.fns[&def];
        let vals: Vec<T> = sig.params.iter().map(|p| self.o.fresh(p.ty.subst(targs), p.name)).collect();
        for (v, p) in vals.iter().zip(&sig.params) {
            self.trust(*v, p.ty.subst(targs));
        }
        for s in &model {
            self.o.memory.starts = true;
            self.suppose(s, &vals, None, &s.body.raw_requires);
            self.o.memory.starts = false;
        }
        for s in own.iter().filter(|s| s.requires) {
            self.asks_before(Asker::Contract, s, &vals, &[], at);
        }
        if model.iter().any(|s| !s.body.raw_ensures.is_empty()) {
            self.o.memory.earlier = self.o.memory.now;
            self.memory_elsewhere();
            let result = self.o.fresh(sig.ret.subst(targs), sym::EMPTY);
            self.trust(result, sig.ret.subst(targs));
            self.told_after(&own, &vals, result);
            for s in &model {
                self.asks_after(s, &vals, result, at, false);
            }
        }
        self.set_memory(before);
        self.flush();
        self.goes_on_at(here);
    }
    fn asks_after(&mut self, s: &Source<'p>, args: &[T], result: T, at: Span, from_outside: bool) {
        let now = self.o.memory.now;
        let goals = self.stated(s, args, Some(result), &s.body.raw_ensures);
        self.o.memory.now = now;
        self.o.memory.gave.clear();
        for (goal, c) in goals.into_iter().zip(&s.body.raw_ensures) {
            let what = format!("ensures {}", Words { p: self.o.sh.p, b: s.body, names: &Names::default() }.whole(*c));
            self.ask(goal, Asker::Contract, at, what);
            if from_outside {
                let asked = self.asked.last_mut().unwrap();
                asked.outside = Some(format!("{} {}", self.o.sh.p.defs[self.fr.def].name, asked.what));
            }
        }
    }
    pub fn owes_what_is_stated(&mut self, args: &[T], result: T, at: Span) {
        if self.o.memory.on {
            for s in self.o.sh.raw_contracts(self.fr.def, &[]) {
                self.asks_after(&s, args, result, at, self.o.sh.calls_the_system(self.fr.body));
            }
        }
    }
    pub fn asks_before(&mut self, by: Asker, s: &Source<'p>, vals: &[T], args: &[ExprId], at: Span) {
        self.asks_of(by, s, vals, None, args, at)
    }
    fn asks_of(&mut self, by: Asker, s: &Source<'p>, vals: &[T], operation: Option<(ExprId, Ty, T)>, args: &[ExprId], at: Span) {
        let now = self.o.memory.now;
        let handing = if by == Asker::Contract { Handing::Place } else { Handing::Nothing };
        let handing = std::mem::replace(&mut self.o.memory.handing, handing);
        self.o.memory.counted.unbounded = by == Asker::Operation;
        let goals = self.stated(s, vals, None, &s.body.raw_requires);
        self.o.memory.counted.unbounded = false;
        self.o.memory.handing = handing;
        let then = std::mem::replace(&mut self.o.memory.now, now);
        let beside = if by == Asker::Contract { self.alone_beside(s, vals) } else { vec![] };
        self.o.memory.now = now;
        let none = Names::default();
        let caller = Words { p: self.o.sh.p, b: self.fr.body, names: &none };
        let names: Names = s.body.params.iter().zip(args.get(s.skip..).unwrap_or_default()).map(|(l, a)| (*l, caller.expr(*a))).collect();
        for (goal, c) in goals.into_iter().zip(&s.body.raw_requires) {
            let what = Words { p: self.o.sh.p, b: s.body, names: &names }.whole(*c);
            let goal = match operation {
                Some((e, of, p)) if self.says_alone(s.body, *c) => {
                    let count = vals.get(1).copied().unwrap_or_else(|| self.o.ar.int(1));
                    if self.is_a_loan(e, of, p, count, at, &what) {
                        continue;
                    }
                    goal
                }
                Some((_, of, p)) if goal != Arena::TRUE => {
                    let part = Source { targs: intern_tys(&[of]), ..s.clone() };
                    let there = self.stated(&part, &[&[p], &vals[1..]].concat(), None, &[*c])[0];
                    self.o.memory.now = now;
                    self.o.ar.or(&[goal, there])
                }
                _ => goal,
            };
            let others: Vec<T> = beside.iter().filter(|x| x.0 == *c).map(|x| x.1).collect();
            let goal = if others.is_empty() { goal } else { self.o.ar.and(&[&[goal][..], &others].concat()) };
            self.ask(goal, by, at, what);
            if self.o.sh.is_agreement(s.body, *c) {
                let b = self.fr.body;
                let first = args.first().map(|a| (caller.expr(*a).0, &b.exprs[*a].kind));
                self.asked.last_mut().unwrap().outside = Some(match (self.o.sh.p.fns[&s.def].intrinsic, first) {
                    (Some(Intrinsic::Machine | Intrinsic::MachinePure), Some((_, ExprKind::Str(text)))) => format!("asm {} {:08x}", self.o.sh.p.defs[self.fr.def].name, dream_base::hash::hash_bytes(text.as_str().as_bytes()) as u32),
                    (Some(_), Some((_, ExprKind::Str(name)))) => name.as_str().to_owned(),
                    (Some(Intrinsic::Syscall), Some((number, _))) => format!("syscall {number}"),
                    (Some(op), _) => op.stated().to_owned(),
                    _ => self.o.sh.p.path(s.def),
                });
            }
            if self.o.memory.turning.is_none() {
                self.told_already(|x| x.suppose(s, vals, None, &[*c]));
            }
        }
        if by == Asker::Contract && then != now {
            self.set_memory(then);
        }
    }
    fn alone_beside(&mut self, s: &Source<'p>, vals: &[T]) -> Vec<(ExprId, T)> {
        let b = s.body;
        let mut alone = vec![];
        for c in b.raw_requires.iter() {
            let mut all = vec![];
            self.all_told(b, *c, false, &mut all);
            alone.extend(all.into_iter().filter(|x| x.is_alone).map(|x| (*c, x)));
        }
        if alone.is_empty() {
            return vec![];
        }
        let mut told = vec![];
        b.raw_requires.iter().for_each(|c| self.all_told(b, *c, true, &mut told));
        let mut out = vec![];
        for (c, one) in alone {
            for other in told.iter().filter(|x| x.pointer != one.pointer) {
                let terms = self.stated(s, vals, None, &[one.at, one.count, other.at, other.count]);
                let of = [one.of, other.of].map(|t| t.subst(s.targs));
                let goal = self.o.lies_beside((terms[0], of[0], terms[1]), (terms[2], of[1], terms[3]));
                if goal != Arena::TRUE {
                    out.push((c, goal));
                }
            }
        }
        out
    }
    fn all_told(&self, b: &Body, c: ExprId, either: bool, out: &mut Vec<Told>) {
        match b.exprs[c].kind {
            ExprKind::Logic(op, x, y) if either || op == LogicOp::And => {
                self.all_told(b, x, either, out);
                self.all_told(b, y, either, out);
            }
            _ => out.extend(self.told_of(b, c)),
        }
    }
    fn told_of(&self, b: &Body, c: ExprId) -> Option<Told> {
        let ExprKind::Call { callee: Callee::Fn { def, args: targs }, args, .. } = b.exprs[c].kind else { return None };
        let args = &b.args[args];
        let speaks = self.o.sh.p.states_of_memory(def) && matches!(self.o.sh.p.defs[def].name.as_str(), "alone" | "ready" | "lasting" | "standing" | "inside" | "lent" | "room" | "owned" | "mine");
        let (at, count) = (args.first()?.value, args.get(1)?.value);
        speaks.then_some(())?;
        Some(Told { pointer: pointer_of(b, at)?, at, count, of: *targs.first()?, is_alone: self.says_alone(b, c) })
    }
    fn says_alone(&self, b: &Body, c: ExprId) -> bool {
        matches!(b.exprs[c].kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.o.sh.p.states_of_memory(def) && self.o.sh.p.defs[def].name.as_str() == "alone")
    }
    pub fn gone_since(&mut self, before: T) {
        let mut m = self.o.memory.now;
        if m == before {
            return;
        }
        for [base, when] in self.o.gone(before) {
            m = self.o.after("lost", &[m, base, when]);
        }
        self.set_memory(m);
    }
    fn told_already<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.o.memory.told, true);
        let r = f(self);
        self.o.memory.told = was;
        r
    }
    pub fn gives_as_well(&mut self, from: T, mut to: T) {
        let mut which = vec![];
        while to != from {
            match self.o.prim_of(to) {
                Some((name, _)) if name == "gives" || self.o.memory.turned.contains(&to) => which.push((name, self.o.ar.args(to)[1..].to_vec())),
                Some(_) => {}
                None => return,
            }
            to = self.o.ar.arg(to, 0);
        }
        let mut m = self.o.memory.now;
        for (name, args) in which.into_iter().rev() {
            m = self.o.after(name, &[&[m][..], &args].concat());
        }
        if m != self.o.memory.now {
            self.set_memory(m);
        }
    }
    pub fn told_after(&mut self, sources: &[Source<'p>], vals: &[T], result: T) {
        for s in sources {
            self.suppose(s, vals, Some(result), &s.body.raw_ensures);
        }
    }
    pub fn looks_beside(&mut self, given: &[(T, Ty, Mode)], args: usize) {
        for (i, (v, t, mode)) in given.iter().enumerate() {
            let pointer = matches!(self.o.bare(*t).kind(), TyKind::Ptr(_));
            if if pointer { i >= args } else { *mode == Mode::Read } {
                self.looks_on(&[(*v, *t, *mode)]);
            }
            if (pointer || *mode != Mode::Read) && self.o.reaches(*t) {
                let mut all = vec![];
                self.o.within_reach(*v, *t, &mut all);
                let from = if pointer { self.o.origin(*v) } else { T::NONE };
                all.sort_unstable();
                all.dedup();
                self.o.memory.beside.push((from, all));
            }
        }
    }
    pub fn looks_on(&mut self, given: &[(T, Ty, Mode)]) {
        for (v, t, _) in given {
            let mut all: Vec<T> = self.o.known_place(*v).into_iter().collect();
            if matches!(self.o.bare(*t).kind(), TyKind::Ptr(_)) {
                all.push(*v);
            }
            if self.o.reaches(*t) {
                self.o.within_reach(*v, *t, &mut all);
            }
            for p in all {
                let p = self.o.origin(p);
                self.o.memory.looked_at.push(p);
            }
        }
    }
    pub fn captured_by(&mut self, args: &[ExprId]) -> (Vec<(T, Ty, Mode)>, Vec<(T, Ty, Mode)>) {
        let b = self.fr.body;
        let mut closures = vec![];
        for e in args {
            let mut e = *e;
            while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
                e = x;
            }
            if let ExprKind::Closure(c) = b.exprs[e].kind {
                closures.push(c);
            }
            b.exprs[e].ty.any(&mut |x| {
                if let TyKind::Closure(d, c, _) = x.kind()
                    && d == self.fr.def
                    && (c as usize) < b.closures.len()
                {
                    closures.push(ClosureId(c));
                }
                false
            });
        }
        closures.sort_unstable();
        closures.dedup();
        let (mut used, mut looked) = (vec![], vec![]);
        for c in closures {
            let takes = self.locals_taken_by(c);
            for x in &b.closures[c].captures {
                let t = self.fr.local_ty(x.local);
                if self.fr.env[x.local.0 as usize].is_some() && self.o.reaches(t) {
                    let value = (self.o.local(&self.fr, x.local), t, x.mode);
                    if takes.contains(&x.local) { used.push(value) } else { looked.push(value) }
                }
            }
        }
        (used, looked)
    }
    fn locals_taken_by(&mut self, c: ClosureId) -> FxHashSet<LocalId> {
        let body = self.fr.body.closures[c].body;
        let mut uses = vec![];
        self.uses_within(body, Use::Taken, &mut uses);
        let mut flows = None;
        let mut taken = FxHashSet::default();
        for (l, _) in uses {
            taken.insert(l);
            if self.fr.env[l.0 as usize].is_none() && !self.fr.alias.contains_key(&l) {
                if flows.is_none() {
                    flows = Some(self.flows_within(body));
                }
                taken.extend(self.flown_from(l, flows.as_ref().unwrap()));
            }
        }
        taken
    }
    pub fn memory_after(&mut self, target: Option<(DefId, Tys)>, given: &[(T, Ty, Mode)], looked: &[(T, Ty, Mode)], at: Span) {
        let sh = self.o.sh;
        let loses = target.map_or(Loses::Everything, |(d, targs)| if sh.only_allocates(d) { Loses::Nothing } else { sh.loses(d, targs, &self.o.bounds, &mut FxHashSet::default()) });
        let (mut lost, mut shown) = (vec![], vec![]);
        for (v, t, mode) in given {
            let through = *mode != Mode::Read || matches!(self.o.bare(*t).kind(), TyKind::Ptr(_));
            self.o.pointers_in(*v, *t, if through { &mut lost } else { &mut shown });
        }
        for (v, t, _) in looked {
            self.o.pointers_in(*v, *t, &mut shown);
        }
        let mut reached = vec![];
        let by_hand = if loses == Loses::Nothing { vec![] } else { given.iter().filter(|x| x.2 == Mode::Move || matches!(self.o.bare(x.1).kind(), TyKind::Ptr(_))).copied().collect() };
        if loses != Loses::Nothing {
            if !self.o.memory.emptied.is_empty() && self.may_find_what_is_empty(target.map(|x| x.0), given) {
                self.owe_what_was_lent(at, "before a call");
            }
            self.shown_may_go(&mut lost, &mut reached);
        }
        let lent = std::mem::take(&mut self.o.memory.lent);
        for (p, of, count) in std::mem::take(&mut self.o.memory.handed) {
            self.empties(p, of, count);
        }
        self.o.memory.gave.clear();
        let still = target.is_some_and(|(d, targs)| self.is_still(d, targs));
        if !still {
            self.contents_change();
        }
        let shown = lost.iter().chain(&shown).map(|p| self.o.origin(*p)).collect();
        lost.retain(|p| {
            let from = self.o.origin(*p);
            lent.iter().all(|x| x.0 != from)
        });
        if loses >= Loses::Values && target.is_some() {
            for (v, t, _) in given {
                if let TyKind::Ptr(of) = self.o.bare(*t).kind()
                    && lost.contains(v)
                {
                    self.taken_from(*v, of);
                }
            }
        }
        let taken: Vec<T> = std::mem::take(&mut self.o.memory.beside).into_iter().flat_map(|x| x.1).chain(reached).collect();
        let kept: Vec<T> = lent.iter().map(|x| x.0).collect();
        let mut m = self.o.called(self.o.memory.now, loses, &lost, &taken, &kept);
        for (_, p, count, kind) in std::mem::take(&mut self.o.memory.ranges) {
            if kind == Kind::Room {
                m = self.o.taken(m, p, count);
            }
        }
        if loses >= Loses::Values {
            m = lent.into_iter().filter(|x| !x.1).fold(m, |m, x| self.o.after("moved", &[m, x.0]));
        }
        self.o.memory.shown_to.insert(m, shown);
        self.set_memory(m);
        self.breaks_by_hand(&by_hand);
        if !still || loses != Loses::Nothing {
            self.changes_what_is_shown(None, loses != Loses::Nothing);
        }
    }
    fn breaks_by_hand(&mut self, given: &[(T, Ty, Mode)]) {
        let mut taken = vec![];
        for (v, t, _) in given {
            self.o.pointers_in(*v, *t, &mut taken);
        }
        let taken: Vec<T> = taken.into_iter().map(|p| self.o.origin(p)).collect();
        for i in 0..self.shown.len() {
            let Shown { place, ty, .. } = self.shown[i].clone();
            if self.fr.env[place.root.0 as usize].is_none() {
                continue;
            }
            let v = self.o.read(&self.fr, &place);
            let mut own = vec![];
            self.o.pointers_in(v, ty, &mut own);
            self.shown[i].unsettled |= own.into_iter().any(|p| taken.contains(&self.o.origin(p)));
        }
    }
    fn written_through(&mut self, mut p: T, value: Option<T>, at: Span) {
        let mut fields = vec![];
        let mut value = value;
        loop {
            let (base, from) = self.o.split(p);
            match self.o.prim_of(base) {
                Some(("ptr_field", field)) => {
                    let (t, i) = self.o.field_of(field);
                    fields.push((t, i, Some(self.o.ar.arg(base, 0))));
                    if self.o.ar.as_int(from) != Some(0) && fields.len() == 1 {
                        value = None;
                    }
                }
                Some(("ptr_cast" | "ptr_part", _)) => {
                    if fields.is_empty() {
                        value = None;
                    } else {
                        fields.push((Ty::UNIT, 0, None));
                    }
                }
                _ => break,
            }
            p = self.o.ar.arg(base, 0);
        }
        self.fields_written(&fields, value, at);
    }
    pub fn written_at_a_place(&mut self, mut place: ExprId, value: Option<T>, at: Span) {
        self.contents_change();
        if self.leads_to_memory(place) {
            self.changes_what_is_shown(None, false);
        }
        if !self.o.memory.on || !self.leads_to_memory(place) {
            return;
        }
        let b = self.fr.body;
        let mut fields = vec![];
        loop {
            match b.exprs[place].kind {
                ExprKind::Field(x, i) => {
                    fields.push((self.o.bare(self.fr.ty(x)), i, None));
                    place = x;
                }
                ExprKind::Index(x, _) => {
                    fields.push((Ty::UNIT, 0, None));
                    place = x;
                }
                _ => break,
            }
        }
        self.fields_written(&fields, value, at);
    }
    fn fields_written(&mut self, fields: &[(Ty, u32, Option<T>)], value: Option<T>, at: Span) {
        let Some(last) = fields.iter().rposition(|(t, i, _)| !self.o.sh.promises_about(*t, *i).is_empty()) else { return };
        let mut value = value;
        for (t, i, lies) in &fields[..=last] {
            if *t == Ty::UNIT {
                value = None;
                continue;
            }
            let before = lies.and_then(|p| self.o.held_at(p, *t)).unwrap_or_else(|| self.o.fresh(*t, sym::EMPTY));
            self.trust(before, *t);
            let new = match value {
                Some(v) => v,
                None => {
                    let ft = self.o.field_ty(*t, 0, *i);
                    self.o.fresh(ft, sym::EMPTY)
                }
            };
            let p = self.o.field_proj(*t, 0, *i);
            let whole = self.o.put(before, &[p], new);
            value = Some(whole);
            let (d, args) = t.as_adt().unwrap();
            let mut vals = vec![whole];
            for k in 0..self.o.field_count(*t, 0) {
                let p = self.o.field_proj(*t, 0, k);
                vals.push(self.o.get(whole, p));
            }
            for (def, c) in self.o.sh.promises_about(*t, *i) {
                let body = self.o.sh.p.contract(def).unwrap();
                let mut fr = self.o.frame(&Source { def, body, targs: args, requires: false, skip: 0, own_words: false }, &vals);
                let needs = self.o.needs.take();
                let goal = self.o.eval(&mut fr, c);
                self.o.needs = needs;
                self.flush();
                let what = format!("{} keeps `{}` when a field is written", self.o.sh.p.defs[d].name, Words { p: self.o.sh.p, b: body, names: &Names::default() }.whole(c));
                self.ask(goal, Asker::Invariant, at, what);
            }
        }
    }
    pub fn memory_in_a_loop(&mut self, e: ExprId, first: T) {
        self.owe_what_was_lent(self.fr.body.exprs[e].span, "before a loop");
        self.find_pointed_at();
        self.shown_within(e);
        let stirs = self.stirs_within(e);
        if stirs {
            self.contents_change();
        }
        let mut loses = None;
        self.lost_within(e, &mut loses);
        if let Some(loses) = loses {
            let among = (loses >= Loses::Values).then(|| self.taken_within(e));
            let m = self.o.at_a_loop(self.o.memory.now, loses, among);
            self.set_memory(m);
        }
        self.forgets_parts();
        if stirs || loses.is_some() {
            self.changes_what_is_shown(None, loses.is_some());
        }
        self.heads.insert(first, self.o.memory.now);
    }
    pub fn gives_again(&mut self, first: T, at: Span, what: &str) {
        self.settles();
        self.owe_what_was_lent(at, &format!("at the end of a {what}"));
        self.is_whole_again(first, at, what);
        let (mut open, mut seen, mut given, mut gives) = (vec![self.o.memory.now], FxHashSet::default(), vec![], vec![]);
        while let Some(m) = open.pop() {
            if m < first || !seen.insert(m) {
                continue;
            }
            match self.o.prim_of(m) {
                Some((name, _)) => {
                    let args = self.o.ar.args(m).to_vec();
                    if name == "gives" {
                        gives.push(self.o.ar.as_int(args[1]).unwrap() as usize);
                    }
                    if name == "given" && args[1] < first {
                        given.push((args[1], args[2]));
                    }
                    open.push(args[0]);
                }
                None if self.o.ar.op(m) == Op::Ite => open.extend(&self.o.ar.args(m)[1..]),
                None => {}
            }
        }
        gives.sort_unstable();
        for g in gives {
            let Given { from, to, when, base, ref ways } = self.o.memory.given[g];
            if ways.is_empty() {
                continue;
            }
            let new = |i: usize| self.o.memory.mine[i].memory >= first;
            let mut either: Vec<T> = ways.iter().filter(|w| w.0.iter().all(|i| new(*i))).map(|w| w.1).collect();
            either.push(self.o.ar.le(to, from));
            either.push(self.o.ar.not(when));
            either.extend(self.o.ways_to_have(base, from, to).iter().map(|w| w.1));
            let goal = self.o.ar.or(&either);
            self.ask(goal, Asker::Invariant, at, format!("what a {what} gives away is its own again in the next"));
        }
        for (p, count) in given {
            let goal = self.o.known_or_asked(State::Owned, Ty::new(TyKind::Int(IntTy::U8)), p, count);
            self.ask(goal, Asker::Invariant, at, format!("what a {what} gives away is owned again in the next"));
        }
    }
    fn lost_within(&mut self, e: ExprId, loses: &mut Option<Loses>) {
        let b = self.fr.body;
        let here = match b.exprs[e].kind {
            ExprKind::Intrinsic { op: Intrinsic::PtrStore | Intrinsic::PtrSet | Intrinsic::SimdStore, .. } => Some(Loses::Nothing),
            ExprKind::Intrinsic { .. } => Some(self.loses_here(e)).filter(|l| *l != Loses::Nothing),
            ExprKind::Call { args, .. } => {
                let lent = self.lent_to(e);
                let given = b.args[args].iter().enumerate().any(|(i, a)| {
                    let t = self.fr.ty(a.value);
                    !lent.contains(&i) && (a.mode != Mode::Read || matches!(self.o.bare(t).kind(), TyKind::Ptr(_))) && self.o.points(t)
                });
                let loses = self.loses_here(e);
                Some(if given { loses } else { loses.min(Loses::Foreign) })
            }
            ExprKind::For { source: IterSource::Next { .. } | IterSource::Generator, .. } => Some(Loses::Foreign),
            _ => None,
        };
        *loses = (*loses).max(here);
        let mut below = vec![];
        children(b, e, &mut |c| below.push(c));
        below.into_iter().for_each(|c| self.lost_within(c, loses));
    }
    fn mentioned(&mut self, e: ExprId, any: bool, out: &mut Vec<LocalId>) {
        let b = self.fr.body;
        let t = self.fr.ty(e);
        if !any && matches!(self.o.bare(t).kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char) {
            return;
        }
        let any = match b.exprs[e].kind {
            ExprKind::Local(l) => {
                out.push(l);
                any
            }
            ExprKind::Call { .. } | ExprKind::Intrinsic { .. } => any || self.o.reaches(t),
            ExprKind::Adt { .. } => any || t.as_adt().is_some_and(|(d, _)| self.o.is_known_by_address(d)),
            _ => any,
        };
        let mut below = vec![];
        children(b, e, &mut |c| below.push(c));
        below.into_iter().for_each(|c| self.mentioned(c, any, out));
    }
    fn goes_by_number(&mut self, e: ExprId) -> bool {
        let b = self.fr.body;
        let mut open = vec![e];
        while let Some(e) = open.pop() {
            children(b, e, &mut |c| open.push(c));
            let found = match b.exprs[e].kind {
                ExprKind::Intrinsic { op, .. } => op == Intrinsic::IntToPtr,
                ExprKind::Call { args, .. } => {
                    let made = self.fr.ty(e);
                    self.o.reaches(made) && !b.args[args].iter().any(|a| self.may_carry(self.fr.ty(a.value)))
                }
                _ => false,
            };
            if found {
                return true;
            }
        }
        false
    }
    pub fn flows_within(&mut self, e: ExprId) -> Vec<(LocalId, LocalId)> {
        let b = self.fr.body;
        let (mut flows, mut open) = (vec![], vec![e]);
        let by_number = self.goes_by_number(e);
        while let Some(e) = open.pop() {
            children(b, e, &mut |c| open.push(c));
            let mut bound = vec![];
            let mut from = ExprId::NONE;
            match b.exprs[e].kind {
                ExprKind::Is(x, _, p) => {
                    from = x;
                    bound_in(b, p, &mut bound);
                }
                ExprKind::Match { scrut: x, arms, .. } | ExprKind::Catch { value: x, arms } | ExprKind::CatchResult { value: x, arms } => {
                    from = x;
                    b.arms[arms].iter().for_each(|a| bound_in(b, a.pat, &mut bound));
                }
                ExprKind::For { pat, iter, .. } => {
                    from = iter;
                    bound_in(b, pat, &mut bound);
                }
                ExprKind::Assign { place, value } => {
                    from = value;
                    bound.extend(root_of(b, place));
                }
                ExprKind::Block { stmts, .. } => {
                    for s in &b.stmts[stmts] {
                        let (x, mut into) = match s.kind {
                            StmtKind::Let { pat, init, .. } if !init.is_none() => {
                                let mut into = vec![];
                                bound_in(b, pat, &mut into);
                                (init, into)
                            }
                            StmtKind::Provide { handler, value, .. } => (value, vec![handler]),
                            _ => continue,
                        };
                        if let StmtKind::Provide { handler, .. } = s.kind {
                            self.mentioned(x, by_number, &mut into);
                            flows.extend(into.iter().map(|l| (handler, *l)));
                            into = vec![handler];
                        }
                        let mut all = vec![];
                        self.mentioned(x, by_number, &mut all);
                        flows.extend(into.iter().flat_map(|l| all.iter().map(|m| (*m, *l))));
                    }
                }
                ExprKind::Intrinsic { args, .. } => {
                    for x in &b.expr_lists[args] {
                        if let Some(l) = root_of(b, *x)
                            && !matches!(self.o.bare(self.fr.ty(*x)).kind(), TyKind::Ptr(_) | TyKind::Slice(_))
                            && self.loses_here(e) != Loses::Nothing
                        {
                            flows.push((LocalId::NONE, l));
                        }
                    }
                }
                ExprKind::Call { callee, args, .. } => {
                    let args = &b.args[args];
                    let sig = match callee {
                        Callee::Fn { def, .. } | Callee::Trait { method: def, .. } => self.o.sh.p.fns.get(&def),
                        _ => None,
                    };
                    let mut caught = vec![];
                    for a in args {
                        captured_within(b, a.value, &mut caught);
                    }
                    if let Callee::Value(f) = callee {
                        captured_within(b, f, &mut caught);
                    }
                    for (i, into) in args.iter().enumerate().filter(|x| x.1.mode == Mode::Mut) {
                        let Some(l) = root_of(b, into.value) else { continue };
                        let t = self.fr.local_ty(l);
                        let keeps = self.o.may_keep_what_it_is_shown(t);
                        for (k, a) in args.iter().enumerate().filter(|x| x.0 != i) {
                            let stated = sig.and_then(|s| Some((s, s.params.get(k)?)));
                            if stated.is_none_or(|(s, p)| Origin::of(&s.from, i as u32).is_some() || self.gives_content(a, p.ty, keeps)) {
                                let mut all = vec![];
                                self.mentioned(a.value, by_number, &mut all);
                                flows.extend(all.into_iter().map(|m| (m, l)));
                            }
                        }
                        flows.extend(caught.iter().map(|m| (m.0, l)));
                    }
                    for (l, _) in caught.iter().filter(|x| x.1 != Mode::Read) {
                        let mut all = vec![];
                        args.iter().for_each(|a| self.mentioned(a.value, by_number, &mut all));
                        flows.extend(all.into_iter().map(|m| (m, *l)));
                    }
                }
                _ => {}
            }
            if !from.is_none() {
                let mut all = vec![];
                self.mentioned(from, by_number, &mut all);
                flows.extend(bound.iter().flat_map(|l| all.iter().map(|m| (*m, *l))));
            }
        }
        if !by_number {
            flows.retain(|x| x.0 == LocalId::NONE || self.may_carry(self.fr.local_ty(x.0)));
        }
        flows.sort_unstable();
        flows.dedup();
        flows
    }
    fn may_carry(&mut self, t: Ty) -> bool {
        self.o.reaches(t) || t.any(&mut |x| matches!(x.kind(), TyKind::Slice(_) | TyKind::Str | TyKind::View(_) | TyKind::MutRef(_)))
    }
    fn gives_content(&mut self, a: &Arg, stated: Ty, keeps: bool) -> bool {
        let (mut t, mut stated) = (self.fr.ty(a.value), stated);
        while let (TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x), TyKind::Slice(y) | TyKind::View(y) | TyKind::MutRef(y)) = (t.kind(), stated.kind()) {
            (t, stated) = (x, y);
        }
        if !self.may_carry(t) {
            return false;
        }
        let named = stated.any(&mut |x| matches!(x.kind(), TyKind::Param(..)));
        a.mode != Mode::Read || keeps && named || !self.o.is_only_shown(t, a.mode)
    }
    pub fn flown_into(&mut self, l: LocalId, flows: &[(LocalId, LocalId)]) -> [Vec<T>; 2] {
        let mut from: Vec<LocalId> = flows.iter().filter(|x| x.1 == l).flat_map(|x| self.flown_from(x.0, flows)).collect();
        from.sort_unstable();
        from.dedup();
        let (shown, own): (Vec<LocalId>, Vec<LocalId>) = from.into_iter().partition(|l| self.fr.body.locals[*l].kind == LocalKind::Param(Mode::Read) && self.o.is_only_shown(self.fr.local_ty(*l), Mode::Read));
        [own, shown].map(|all| all.into_iter().map(|l| self.o.local(&self.fr, l)).collect())
    }
    fn flown_from(&mut self, l: LocalId, flows: &[(LocalId, LocalId)]) -> Vec<LocalId> {
        let (mut open, mut seen, mut out) = (vec![l], FxHashSet::default(), vec![]);
        while let Some(l) = open.pop() {
            if !seen.insert(l) {
                continue;
            }
            if l == LocalId::NONE {
                open.extend((0..self.fr.body.locals.len()).map(|l| LocalId(l as u32)));
                continue;
            }
            let live = self.fr.env[l.0 as usize].is_some() || self.fr.alias.contains_key(&l);
            let t = self.fr.local_ty(l);
            if live && self.o.reaches(t) {
                out.push(l);
            }
            open.extend(flows.iter().filter(|x| x.1 == l).map(|x| x.0));
        }
        out
    }
    fn used_within(&mut self, e: ExprId) -> Vec<(T, Ty)> {
        let mut uses = vec![];
        self.uses_within(e, Use::Taken, &mut uses);
        let b = self.fr.body;
        let mut used = vec![];
        let mut flows = None;
        for (l, path) in uses {
            let t = self.fr.local_ty(l);
            let new = self.fr.env[l.0 as usize].is_none() && !self.fr.alias.contains_key(&l);
            if new {
                if self.o.may_keep_what_it_is_shown(t) {
                    if flows.is_none() {
                        flows = Some(self.flows_within(e));
                    }
                    let locals = self.flown_from(l, flows.as_ref().unwrap());
                    for l in locals {
                        let t = self.fr.local_ty(l);
                        used.push((self.o.local(&self.fr, l), t));
                    }
                }
                continue;
            }
            let (mut v, mut of) = (self.o.local(&self.fr, l), t);
            for x in path {
                let ExprKind::Field(from, i) = b.exprs[x].kind else { break };
                let step = self.o.field_proj(self.fr.ty(from), 0, i);
                v = self.o.get(v, step);
                of = self.fr.ty(x);
            }
            used.push((v, of));
        }
        used
    }
    fn taken_within(&mut self, e: ExprId) -> (Vec<T>, Vec<T>) {
        let (mut lost, mut taken) = (vec![], vec![]);
        for (v, of) in self.used_within(e) {
            let mut all = vec![];
            self.o.pointers_in(v, of, &mut all);
            for p in all {
                let from = self.o.origin(p);
                lost.push(from);
            }
            self.o.within_reach(v, of, &mut taken);
        }
        let mut shown = vec![];
        self.shown_may_go(&mut shown, &mut taken);
        for p in shown {
            let from = self.o.origin(p);
            lost.push(from);
        }
        for all in [&mut lost, &mut taken] {
            all.sort_unstable();
            all.dedup();
        }
        (lost, taken)
    }
    fn is_used(&mut self, mut e: ExprId, how: Use, uses: &mut Vec<(LocalId, Vec<ExprId>)>) {
        let b = self.fr.body;
        let t = self.fr.ty(e);
        let whole = e;
        let mut path = vec![];
        loop {
            match b.exprs[e].kind {
                ExprKind::Field(x, _) => {
                    path.push(e);
                    e = x;
                }
                ExprKind::Index(x, i) => {
                    self.uses_within(i, Use::Taken, uses);
                    path.clear();
                    e = x;
                }
                ExprKind::Local(l) => {
                    if self.takes(t, how) {
                        path.reverse();
                        uses.push((l, path));
                    }
                    return;
                }
                _ => {
                    let how = if e == whole || self.takes(t, how) { Use::Taken } else { Use::Shown };
                    return self.uses_within(e, how, uses);
                }
            }
        }
    }
    fn takes(&mut self, t: Ty, how: Use) -> bool {
        let seen = t.any(&mut |x| matches!(x.kind(), TyKind::Slice(_) | TyKind::Str | TyKind::View(_) | TyKind::MutRef(_)));
        match how {
            Use::Harmless => false,
            _ if !seen && !self.o.reaches(t) => false,
            Use::Raw | Use::Changed => true,
            Use::Taken if self.o.moves(t) => true,
            Use::Taken | Use::Shown => !self.o.is_only_shown(t, Mode::Read),
        }
    }
    fn use_of_bound(&self, value: ExprId, how: Use) -> Use {
        if matches!(self.o.bare(self.fr.ty(value)).kind(), TyKind::Ptr(_)) && matches!(self.fr.body.exprs[value].kind, ExprKind::Intrinsic { .. }) { Use::Harmless } else { how }
    }
    fn uses_within(&mut self, e: ExprId, how: Use, uses: &mut Vec<(LocalId, Vec<ExprId>)>) {
        let b = self.fr.body;
        let by = |m: Mode| match m {
            Mode::Read => Use::Shown,
            Mode::Mut => Use::Changed,
            Mode::Move => Use::Taken,
        };
        match b.exprs[e].kind {
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => self.is_used(e, how, uses),
            ExprKind::Len(x) => self.uses_within(x, Use::Harmless, uses),
            ExprKind::Coerce(Coercion::ToMut, x) => self.uses_within(x, Use::Changed, uses),
            ExprKind::Coerce(_, x) | ExprKind::PropagateOption(x) => self.uses_within(x, how, uses),
            ExprKind::Slice { base, lo, hi, .. } => {
                self.uses_within(base, if how == Use::Taken { Use::Shown } else { how }, uses);
                [lo, hi].into_iter().filter(|x| !x.is_none()).for_each(|x| self.uses_within(x, Use::Taken, uses));
            }
            ExprKind::Is(x, mode, p) => self.uses_within(x, if b.steps(p) { Use::Changed } else { by(mode) }, uses),
            ExprKind::Assign { place, value } => {
                let how = if root_of(b, place).is_some() { self.use_of_bound(value, Use::Taken) } else { Use::Taken };
                self.uses_within(place, Use::Changed, uses);
                self.uses_within(value, how, uses);
            }
            ExprKind::AssignOp { place, value, .. } => {
                self.uses_within(place, Use::Changed, uses);
                self.uses_within(value, Use::Taken, uses);
            }
            ExprKind::Closure(c) => {
                for x in &b.closures[c].captures {
                    let t = self.fr.local_ty(x.local);
                    if self.takes(t, by(x.mode)) {
                        uses.push((x.local, vec![]));
                    }
                }
                b.closures[c].copies.iter().for_each(|x| self.uses_within(x.1, Use::Taken, uses));
                self.uses_within(b.closures[c].body, Use::Taken, uses);
            }
            ExprKind::Intrinsic { args, .. } => {
                let ty = self.fr.ty(e);
                let how = match self.loses_here(e) {
                    Loses::Nothing if !matches!(self.o.bare(ty).kind(), TyKind::Ptr(_) | TyKind::Slice(_) | TyKind::Str) && !self.o.reaches(ty) => Use::Harmless,
                    Loses::Nothing if how == Use::Harmless => how,
                    _ => Use::Raw,
                };
                b.expr_lists[args].iter().for_each(|x| self.uses_within(*x, how, uses));
            }
            ExprKind::Call { callee, args, .. } => {
                let ty = self.fr.ty(e);
                let quiet = self.loses_here(e) <= Loses::Foreign && !self.o.may_keep_what_it_is_shown(ty);
                if let Callee::Value(f) = callee {
                    self.uses_within(f, Use::Changed, uses);
                }
                for a in &b.args[args] {
                    self.uses_within(a.value, if quiet && a.mode != Mode::Move { Use::Harmless } else { by(a.mode) }, uses);
                }
            }
            ExprKind::Block { stmts, tail } => {
                for s in &b.stmts[stmts] {
                    match s.kind {
                        StmtKind::Let { init, els, mode, .. } => {
                            if !init.is_none() {
                                let how = self.use_of_bound(init, by(mode));
                                self.uses_within(init, how, uses);
                            }
                            if !els.is_none() {
                                self.uses_within(els, Use::Taken, uses);
                            }
                        }
                        StmtKind::Provide { value, .. } => self.uses_within(value, Use::Changed, uses),
                        StmtKind::Expr(x) | StmtKind::Defer(x) => self.uses_within(x, Use::Taken, uses),
                        StmtKind::Ghost(_) | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::Expect(_) => {}
                    }
                }
                if !tail.is_none() {
                    self.uses_within(tail, how, uses);
                }
            }
            ExprKind::Match { scrut, mode, .. } => {
                self.uses_within(scrut, by(mode), uses);
                let mut below = vec![];
                children(b, e, &mut |c| below.push(c));
                below.into_iter().filter(|x| *x != scrut).for_each(|x| self.uses_within(x, Use::Taken, uses));
            }
            ExprKind::For { iter, source, mode, .. } => {
                let changes = matches!(source, IterSource::Next { .. } | IterSource::Generator);
                self.uses_within(iter, if changes { Use::Changed } else { by(mode) }, uses);
                let mut below = vec![];
                children(b, e, &mut |c| below.push(c));
                below.into_iter().filter(|x| *x != iter).for_each(|x| self.uses_within(x, Use::Taken, uses));
            }
            kind => {
                let how = if matches!(kind, ExprKind::Binary(..) | ExprKind::Interp { .. }) { Use::Shown } else { Use::Taken };
                let mut below = vec![];
                children(b, e, &mut |c| below.push(c));
                below.into_iter().for_each(|x| self.uses_within(x, how, uses));
            }
        }
    }
    fn lent_to(&self, e: ExprId) -> Vec<usize> {
        let ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } = self.fr.body.exprs[e].kind else { return vec![] };
        let Some(b) = self.o.sh.p.contract(def) else { return vec![] };
        let (mut open, mut lent) = (b.raw_requires.iter().map(|c| (*c, false)).collect::<Vec<_>>(), vec![]);
        while let Some((x, within)) = open.pop() {
            let within = within || matches!(b.exprs[x].kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.o.sh.p.states_of_memory(def) && matches!(self.o.sh.p.defs[def].name.as_str(), "lent" | "lasting" | "standing" | "guards" | "held" | "fixed" | "parted"));
            if let ExprKind::Local(l) = b.exprs[x].kind
                && within
                && let Some(i) = b.params.iter().position(|p| *p == l)
            {
                lent.push(i);
            }
            children(b, x, &mut |c| open.push((c, within)));
        }
        lent.retain(|i| match self.o.bare(self.fr.ty(self.fr.body.args[args][*i].value)).kind() {
            TyKind::Ptr(t) => self.o.stays(t),
            _ => true,
        });
        lent
    }
    fn loses_here(&self, e: ExprId) -> Loses {
        let b = self.fr.body;
        self.o.sh.loses_here(b, self.fr.targs, &self.o.bounds, &b.exprs[e], &mut FxHashSet::default())
    }
    pub fn only_lent(&mut self, v: T, t: Ty) {
        if self.o.memory.on && !self.o.memory.only_asks && self.may_take() {
            self.only_lent_within(v, t);
        }
    }
    fn only_lent_within(&mut self, v: T, t: Ty) {
        if !self.o.points(t) || matches!(self.o.bare(t).kind(), TyKind::Ptr(_)) {
            return;
        }
        if self.o.memory.plain || matches!(t.kind(), TyKind::View(_)) || !self.o.moves(t) {
            if !self.lent_out.contains(&(v, t)) {
                self.lent_out.push((v, t));
            }
            return;
        }
        let bare = self.o.bare(t);
        for (_, x, ft) in self.o.parts_of(v, bare) {
            self.only_lent_within(x, ft);
        }
    }
    fn may_take(&mut self) -> bool {
        let (def, b) = (self.fr.def, self.fr.body);
        if let Some((_, takes)) = self.takes.filter(|x| x.0 == def) {
            return takes;
        }
        let sh = self.o.sh;
        let takes = b.exprs.raw.iter().any(|e| match e.kind {
            ExprKind::Intrinsic { .. } => sh.takes_a_value(e),
            ExprKind::Call { args, .. } => sh.shows_a_value(b, args),
            _ => false,
        });
        self.takes = Some((def, takes));
        takes
    }
    fn moved_from(&mut self, m: T, of: Ty, p: T, count: T) -> T {
        let taken = self.o.taken(m, p, count);
        if !self.fr.body.exprs.iter().any(|e| matches!(e.kind, ExprKind::Intrinsic { op: Intrinsic::IsCopy, targs, .. } if targs[0] == of)) {
            return taken;
        }
        let copies = self.o.app(Key::Prim(Intrinsic::IsCopy.name(), of), &[], K::BOOL);
        self.o.ar.ite(copies, m, taken)
    }
    fn taken_from(&mut self, p: T, of: Ty) {
        if self.o.is_doubled(of) {
            return;
        }
        let from = self.o.origin(p);
        let lent: Vec<(T, Ty)> = match self.o.prim_of(from) {
            Some(("slice_ptr", _)) => vec![(from, of)],
            _ => self.lent_out.clone().into_iter().filter(|x| self.leads_to(*x, from)).collect(),
        };
        for x in lent {
            if !self.taken.contains(&x) {
                self.taken.push(x);
            }
        }
    }
    fn empties(&mut self, p: T, of: Ty, count: T) {
        if self.o.is_marked(p, State::Lent) && !self.o.memory.emptied.contains(&(p, of, count)) {
            self.o.memory.emptied.push((p, of, count));
            self.o.memory.answers.clear();
        }
    }
    fn owe_what_was_lent(&mut self, at: Span, when: &str) {
        for (p, of, count) in self.o.memory.emptied.clone() {
            let goal = self.o.known_or_asked(State::Ready, of, p, count);
            self.ask(goal, Asker::Invariant, at, format!("what was moved out of a place that is only `lent` is put back {when}"));
        }
    }
    fn leads_to(&mut self, (v, t): (T, Ty), from: T) -> bool {
        let mut all = vec![];
        self.o.pointers_in(v, t, &mut all);
        all.into_iter().any(|p| self.o.origin(p) == from)
    }
    fn may_find_what_is_empty(&self, target: Option<DefId>, given: &[(T, Ty, Mode)]) -> bool {
        let from = |mut v: T| {
            while self.o.ar.op(v) == Op::Fld {
                v = self.o.ar.arg(v, 0);
            }
            v
        };
        let near: Vec<Ty> = given.iter().filter(|x| !self.o.memory.moved_out.contains(&from(x.0))).map(|x| x.1).collect();
        target.is_none_or(|d| self.o.sh.looks_elsewhere(d, &mut FxHashSet::default())) || self.o.memory.emptied.iter().any(|x| near.iter().any(|t| self.o.sh.leads_to_a(*t, x.1, &mut FxHashSet::default())))
    }
    pub fn owe_what_was_taken(&mut self, at: Span, how: When) {
        self.owe_what_was_lent(at, &format!("when {}", format!("{how:?}").to_lowercase()));
        for (v, t) in self.taken.clone() {
            if !matches!(self.o.prim_of(v), Some(("slice_ptr", _))) {
                self.giving(false, |x| x.plainly(true, |x| x.owe_pointers(v, t, at, how)));
                continue;
            }
            let s = self.o.ar.arg(v, 0);
            let n = self.o.ar.seq_len(s);
            let goal = self.o.known_or_asked(State::Ready, t, v, n);
            self.ask(goal, Asker::Invariant, at, format!("the elements of a slice are `ready` again when {}", format!("{how:?}").to_lowercase()));
        }
    }
    pub fn runs_here(&mut self, e: ExprId, def: DefId, targs: Tys, args: List<Arg>) -> Option<T> {
        let b = self.fr.body;
        if !self.o.memory.on || !self.guarded {
            return None;
        }
        let (at, c) = self.o.sh.runs_where_it_lies(b, def, args)?;
        let does = b.closures[c].body;
        if any_within(b, does, &|x| self.o.sh.fails_unseen(self.fr.def, b, x)) {
            return None;
        }
        let p = self.ex(at);
        if self.dead {
            return Some(self.o.unit());
        }
        self.flush();
        let span = b.exprs[e].span;
        let before = self.o.memory.now;
        let (used, looked) = self.captured_by(&[b.args[args][1].value]);
        self.looks_on(&[used, looked].concat());
        for s in self.o.sh.raw_contracts(def, targs) {
            if s.requires {
                self.asks_before(Asker::Contract, &s, &[p, Arena::TRUE], &[at], span);
            }
        }
        self.o.memory.looked_at.clear();
        self.gone_since(before);
        self.o.memory.lent.clear();
        self.o.memory.ranges.clear();
        self.o.memory.handed.clear();
        let p = self.o.where_it_runs(def, targs, p)?;
        let l = b.closures[c].params[0].local;
        let t = self.fr.local_ty(l);
        let held = self.o.held_at(p, t).unwrap_or_else(|| self.o.fresh(t, b.locals[l].name));
        self.fr.set(l, held);
        self.trust_local(l);
        self.contents_change();
        let one = self.o.ar.int(1);
        self.changes_what_is_shown(Some((p, t, one)), false);
        let v = self.ex(does);
        if !self.dead {
            self.giving(true, |x| x.owe_local(l, span, When::Left));
            self.contents_change();
            self.changes_what_is_shown(Some((p, t, one)), false);
        }
        self.flush();
        Some(v)
    }
    pub fn memory_elsewhere(&mut self) {
        self.memory_after_the_system();
        self.forgets_parts();
    }
    fn memory_after_the_system(&mut self) {
        if self.o.memory.on {
            let m = self.o.called(self.o.memory.now, Loses::Everything, &[], &[], &[]);
            self.set_memory(m);
            self.contents_change();
            self.changes_what_is_shown(None, true);
        }
    }
    pub fn trust_pointers(&mut self, v: T, t: Ty) {
        let mut out = vec![];
        self.supposing(|x| x.o.sound(v, t, &mut out));
        self.flush();
        out.into_iter().for_each(|x| self.assume(x.0));
        self.is_whole(v, t, true);
    }
    pub fn is_whole(&mut self, v: T, t: Ty, surely: bool) {
        if !self.o.memory.plain && self.o.points(t) {
            let bare = self.o.bare(t);
            self.whole.entry(v).or_default().push(Whole { of: bare, memory: self.o.memory.now, node: self.at, surely });
        }
    }
    pub fn keep_pointers(&mut self, old: T, new: T, t: Ty, at: Span) {
        self.told_already(|x| x.trust_pointers(old, t));
        let (mut had, mut has) = (vec![], vec![]);
        self.o.pointers_in(old, t, &mut had);
        self.o.pointers_in(new, t, &mut has);
        let had: Vec<T> = had.into_iter().map(|p| self.o.origin(p)).collect();
        let brings = has.into_iter().any(|p| !had.contains(&self.o.origin(p)));
        let lent = self.o.memory.lent.clone();
        self.o.memory.lent.retain(|x| !had.contains(&x.0));
        self.giving(brings, |x| x.owe_pointers(new, t, at, if brings { When::Passed } else { When::Left }));
        self.o.memory.lent = lent;
    }
    fn ask_of_part(&mut self, goal: T, of: DefId, c: ExprId, at: Span, when: When) {
        let p = self.o.sh.p;
        let body = p.contract(of).unwrap();
        let what = format!("{} keeps `{}` when {}", p.defs[p.defs[of].parent].name, Words { p, b: body, names: &Names::default() }.whole(c), format!("{when:?}").to_lowercase());
        self.ask(goal, Asker::Invariant, at, what);
    }
    pub fn owe_pointers(&mut self, v: T, t: Ty, at: Span, when: When) {
        let mut out = vec![];
        let now = self.o.memory.now;
        let handing = std::mem::replace(&mut self.o.memory.handing, Handing::Value);
        self.o.sound(v, t, &mut out);
        self.o.memory.handing = handing;
        let then = std::mem::replace(&mut self.o.memory.now, now);
        self.flush();
        for (goal, of, c) in out {
            self.ask_of_part(goal, of, c, at, when);
        }
        if then != now && std::mem::take(&mut self.gives) {
            self.told_already(|x| x.trust_pointers(v, t));
            self.set_memory(then);
            if !matches!(when, When::Left | When::Returned | When::Failed) {
                self.gone_since(now);
            }
        } else {
            if !self.o.memory.plain {
                self.gives_as_well(now, then);
            }
            if self.o.memory.passes {
                self.told_already(|x| x.trust_pointers(v, t));
            } else {
                self.trust_pointers(v, t);
            }
        }
    }
    pub fn giving<R>(&mut self, gives: bool, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.gives, gives);
        let r = f(self);
        self.gives = was;
        r
    }
    pub fn passing<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.o.memory.passes, true);
        let r = f(self);
        self.o.memory.passes = was;
        r
    }
    pub fn stored_away(&mut self, v: T, t: Ty, at: Span) {
        if self.o.memory.on && self.o.points(t) {
            self.giving(true, |x| x.owe_pointers(v, t, at, When::Passed));
        }
    }

    pub fn changes_at_once(&mut self, mut place: ExprId) {
        while let ExprKind::Field(x, _) | ExprKind::Index(x, _) = self.fr.body.exprs[place].kind {
            place = x;
        }
        self.o.memory.at_once = place;
    }
    fn may_change(&self, mut place: ExprId) -> bool {
        let b = self.fr.body;
        loop {
            match (b.exprs[place].ty.kind(), &b.exprs[place].kind) {
                (TyKind::MutRef(_), _) => return true,
                (TyKind::View(_), _) => return false,
                (_, ExprKind::Field(x, _) | ExprKind::Index(x, _)) => place = *x,
                (_, ExprKind::Local(l)) => return b.locals[*l].may_change(),
                (_, ExprKind::Intrinsic { .. } | ExprKind::Call { .. }) => return false,
                _ => return true,
            }
        }
    }
    pub fn leads_to_memory(&self, e: ExprId) -> bool {
        let b = self.fr.body;
        match b.exprs[e].kind {
            ExprKind::Field(x, _) => self.leads_to_memory(x),
            ExprKind::Index(x, _) if matches!(self.o.bare(self.fr.ty(x)).kind(), TyKind::Array(..)) => self.leads_to_memory(x),
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad | Intrinsic::PtrPeek, .. } => matches!(b.exprs[e].ty.kind(), TyKind::MutRef(_) | TyKind::View(_)),
            _ => false,
        }
    }
    pub fn address_in_memory(&mut self, e: ExprId) -> Option<T> {
        self.leads_to_memory(e).then(|| self.address_of(e))
    }
    fn slot_of(&mut self, l: LocalId, v: T, shown: bool) -> T {
        let p = self.o.pointer_to(v, Some(l.0), shown);
        let local = &self.fr.body.locals[l];
        if local.kind == LocalKind::Var && !matches!(local.ty.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str) && matches!(self.o.prim_of(p), Some(("addr_of", _))) {
            self.o.memory.slots.insert(p);
        }
        self.is_a_home(l, p);
        p
    }
    fn part_of_a_local(&mut self, e: ExprId, l: LocalId, shown: bool) -> T {
        let b = self.fr.body;
        match b.exprs[e].kind {
            ExprKind::Local(_) => {
                let v = self.o.local(&self.fr, l);
                self.slot_of(l, v, shown)
            }
            ExprKind::Field(x, i) => {
                let p = self.part_of_a_local(x, l, shown);
                self.o.field_at(p, self.fr.ty(x), i)
            }
            ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(_, x) => {
                let p = if matches!(self.fr.ty(x).kind(), TyKind::Array(..)) || matches!(b.exprs[e].kind, ExprKind::Coerce(..)) { self.part_of_a_local(x, l, shown) } else { self.first_of(x, shown) };
                self.o.part_of(p)
            }
            _ => unreachable!(),
        }
    }
    fn first_of(&mut self, slice: ExprId, shown: bool) -> T {
        match self.place_without_index(slice) {
            Some(p) if self.fr.env[p.root.0 as usize].is_some() => self.first_at(&p, shown),
            _ => self.o.pointer_to_what_is_seen(),
        }
    }
    fn first_at(&mut self, p: &Place, shown: bool) -> T {
        let v = self.o.read(&self.fr, p);
        let at = self.o.pointer_to_slice(v, shown);
        self.is_a_home(p.root, at);
        at
    }
    fn place_without_index(&mut self, e: ExprId) -> Option<Place> {
        let b = self.fr.body;
        match b.exprs[e].kind {
            ExprKind::Local(l) => Some(self.whole_place(Place { root: l, proj: vec![] })),
            ExprKind::Field(x, i) => {
                let t = self.fr.ty(x);
                let f = self.o.field_proj(t, 0, i);
                Some(self.place_without_index(x)?.then(f))
            }
            ExprKind::Coerce(Coercion::FromGhost | Coercion::ArrayToSlice | Coercion::ToView, x) => self.place_without_index(x),
            ExprKind::Coerce(Coercion::VecToSlice, x) => {
                let k = self.o.vec_kind(self.fr.ty(x));
                Some(self.place_without_index(x)?.then(Proj::VecSeq(k)))
            }
            ExprKind::Coerce(Coercion::StringToStr, x) => Some(self.place_without_index(x)?.then(Proj::Field { i: 0, k: K::VAL }).then(Proj::VecSeq(K::STR))),
            _ => None,
        }
    }
    fn address_of_place(&mut self, e: ExprId, v: T) -> T {
        let b = self.fr.body;
        let shown = !self.may_change(e);
        let mut root = e;
        while let ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(_, x) = b.exprs[root].kind {
            root = x;
        }
        let refers = matches!(b.exprs[root].ty.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str);
        match b.exprs[root].kind {
            ExprKind::Local(l) if root == e && !self.fr.alias.contains_key(&l) => self.slot_of(l, v, shown),
            ExprKind::Local(l) => match self.fr.alias.get(&l).map(|_| self.whole_place(Place { root: l, proj: vec![] })) {
                Some(p) if let Some(i) = p.proj.iter().rposition(|x| matches!(x, Proj::VecSeq(_) | Proj::VecRep(..))) => {
                    let first = match p.proj[i] {
                        Proj::VecSeq(_) => self.first_at(&Place { root: p.root, proj: p.proj[..=i].to_vec() }, shown),
                        _ => self.o.pointer_to_what_is_seen(),
                    };
                    self.o.part_of(first)
                }
                Some(Place { root: under, .. }) => {
                    let v = self.o.local(&self.fr, under);
                    let p = self.o.pointer_to(v, Some(under.0), shown);
                    self.is_a_home(under, p);
                    self.o.part_of(p)
                }
                None => self.part_of_a_local(e, l, shown),
            },
            _ if refers => match self.o.known_place(v) {
                Some(p) => p,
                None => self.o.pointer_to_what_is_seen(),
            },
            _ => self.o.pointer_to(v, None, shown),
        }
    }
    fn address_of(&mut self, e: ExprId) -> T {
        let b = self.fr.body;
        match b.exprs[e].kind {
            ExprKind::Field(x, i) => {
                let p = self.address_of(x);
                self.o.field_at(p, self.fr.ty(x), i)
            }
            ExprKind::Index(x, i) => {
                let p = self.address_of(x);
                let t = self.fr.ty(x);
                let i = self.ex(i);
                if !self.dead
                    && let TyKind::Array(_, n) = self.o.bare(t).kind()
                {
                    let n = self.o.const_ty(n);
                    self.bounds_of(e, n, i);
                }
                self.o.element_at(p, t, i)
            }
            ExprKind::Intrinsic { args, .. } => {
                self.ex(b.expr_lists[args][0])
            }
            _ => unreachable!(),
        }
    }
    pub fn raw_operation(&mut self, op: Intrinsic, targs: Tys, v: &[T], ty: Ty, args: &[ExprId], at: Span, e: ExprId) -> Option<T> {
        use Intrinsic::*;
        let of = targs.first().map_or(Ty::UNIT, |t| self.fr.subst(*t));
        let lends = op == PtrLoad && matches!(ty.kind(), TyKind::MutRef(_));
        let at_once = lends && self.o.memory.at_once == e;
        let v = &[v, &[Arena::TRUE][..at_once as usize]].concat()[..];
        let written = match op {
            PtrStore | VolatileStore | AtomicStore | AtomicPut | AtomicPublish | AtomicXchg => Some(Some(v[1])),
            AtomicCas | AtomicReplace => Some(Some(v[2])),
            AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicChange | PtrSet | SimdStore | PtrCopy | PtrMove => Some(None),
            _ => None,
        };
        self.settles();
        self.o.memory.written = written.is_some();
        let word = if is_atomic(op) { self.word_at(v[0], of) } else { None };
        self.o.memory.turning = word.as_ref().map_or(T::NONE, |w| w.known);
        self.o.memory.counted.taking = matches!(op, PtrCopy | PtrMove) || op == PtrLoad && !lends;
        let seen = if op == PtrPeek || matches!(ty.kind(), TyKind::MutRef(_)) && !at_once { Some(self.field_looked_at(e, v[0]).map_or((e, of, v[0]), |(of, p)| (e, of, p))) } else { None };
        for def in if at_once { [self.o.sh.condition_of(PtrLoad, of), self.o.sh.condition_of(PtrStore, Ty::UNIT)] } else { [self.o.sh.condition_of(op, self.fr.subst(ty)), None] }.into_iter().flatten() {
            let targs: Vec<Ty> = targs.iter().map(|t| self.fr.subst(*t)).collect();
            let s = Source { def, body: self.o.sh.p.contract(def).unwrap(), targs: intern_tys(&targs), requires: true, skip: 0, own_words: false };
            self.asks_of(Asker::Operation, &s, v, seen, args, at);
        }
        (self.o.memory.written, self.o.memory.turning, self.o.memory.counted.taking) = (false, T::NONE, false);
        let taken = match op {
            PtrLoad if !lends => Some((0, self.o.ar.int(1))),
            PtrCopy | PtrMove => Some((1, v[2])),
            _ => None,
        };
        if let Some((from, count)) = taken.filter(|_| self.o.stays(of) && !self.o.is_doubled(of)) {
            self.o.memory.taking = true;
            let goal = [State::Ready, State::Inside].map(|s| self.o.known_or_asked(s, of, v[from], count));
            self.o.memory.taking = false;
            let stays = [State::Lasting, State::Standing].into_iter().any(|x| self.o.is_marked(v[from], x));
            let goal = if stays { Arena::FALSE } else { self.o.ar.and(&goal) };
            self.empties(v[from], of, count);
            let (b, names) = (self.fr.body, Names::default());
            let words = Words { p: self.o.sh.p, b, names: &names };
            let count = args.get(2).map_or("1".to_string(), |n| words.expr(*n).0);
            self.ask(goal, Asker::Operation, at, format!("ready({0}, {count}) && inside({0}, {count})", words.expr(args[from]).0));
        }
        if written.is_some() && is_atomic(op) {
            self.owe_what_was_lent(at, "before a word is written that others read");
        }
        if let Some(value) = written {
            self.written_through(v[0], value, at);
        }
        if let Some(word) = word {
            return Some(self.takes_its_turn(&word, op, targs, v, of, at));
        }
        match op {
            PtrStore | PtrSet | PtrCopy | PtrMove | SimdStore => {}
            _ if crate::shared::changes_contents(op) => {
                self.contents_change();
                let one = self.o.ar.int(1);
                let by = matches!(op, AtomicStore | AtomicPut | AtomicPublish | AtomicXchg | AtomicCas | AtomicReplace | AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicChange | VolatileStore).then(|| (v[0], of, one));
                self.changes_what_is_shown(by, false);
            }
            _ => {}
        }
        let m = self.o.memory.now;
        let one = self.o.ar.int(1);
        let lanes = |s: &mut Self| s.o.const_ty(targs[1]);
        Some(match op {
            PtrAdd => self.o.moved_by(v[0], v[1]),
            PtrCast | LooseCast => {
                let to = self.fr.subst(targs[1]);
                self.o.recast(v[0], of, to)
            }
            PtrToInt => self.o.address(v[0], of),
            ThreadPtr | OwnPlace => {
                let r = if op == ThreadPtr { self.o.prim("thread_ptr", Ty::UNIT, &[], K::VAL) } else { self.o.prim("own_place", of, &v[..1], K::VAL) };
                if let Some(def) = self.o.sh.condition_of(op, ty).filter(|_| op == ThreadPtr || self.o.stays(of)) {
                    let targs: Vec<Ty> = targs.iter().map(|t| self.fr.subst(*t)).collect();
                    let s = Source { def, body: self.o.sh.p.contract(def).unwrap(), targs: intern_tys(&targs), requires: false, skip: 0, own_words: false };
                    self.told_after(&[s], v, r);
                }
                r
            }
            IntToPtr => self.o.pointer_from(v[0], of),
            SlicePtr => {
                let shown = !self.may_change(args[0]);
                let at = self.o.pointer_to_slice(v[0], shown);
                if let Some(p) = self.place_without_index(args[0]).filter(|_| !self.is_a_view_kept_in_a_value(args[0])) {
                    self.is_a_home(p.root, at);
                }
                at
            }
            AddrOf | AddrOfMut => {
                let r = self.address_of_place(args[0], v[0]);
                self.is_shown_at(args[0], Some(r));
                r
            }
            PtrLoad | PtrPeek => {
                let held = if lends { None } else { self.o.held_at(v[0], of) };
                let r = held.unwrap_or_else(|| self.o.fresh(ty, sym::EMPTY));
                self.o.takes_over(r, ty, &[v[0]]);
                if lends || op == PtrPeek {
                    self.o.found_at(r, v[0]);
                } else if !self.o.is_doubled(of) {
                    self.taken_from(v[0], of);
                    self.o.memory.moved_out.insert(r);
                    let m = self.moved_from(m, of, v[0], one);
                    self.set_memory(m);
                    self.changes_what_is_shown(Some((v[0], of, one)), true);
                }
                self.flush();
                let looks = op == PtrPeek || matches!(ty.kind(), TyKind::View(_));
                self.plainly(looks, |x| x.trust(r, ty));
                r
            }
            SliceFromRaw | MutSliceFromRaw => {
                let r = self.o.fresh(ty, sym::EMPTY);
                self.o.seen_in(r, v[0]);
                let n = self.o.ar.seq_len(r);
                let same = self.o.ar.eq(n, v[1]);
                self.assume(same);
                self.o.found_at(r, v[0]);
                r
            }
            PtrStore => {
                self.o.puts_away(v[0], of, v[1]);
                self.giving(true, |x| x.owe(v[1], of, at, When::Passed, sym::EMPTY));
                let m = self.o.put_at(m, v[0], one);
                self.set_memory(m);
                let c = self.o.prim("holds", of, &[self.o.memory.contents, v[0], v[1]], K::VAL);
                self.set_contents(c);
                self.changes_what_is_shown(Some((v[0], of, one)), false);
                self.o.unit()
            }
            PtrSet | SimdStore => {
                let count = if op == PtrSet { v[2] } else { lanes(self) };
                let m = self.o.put_at(m, v[0], count);
                self.set_memory(m);
                let c = self.o.prim("changed", of, &[self.o.memory.contents, v[0], count], K::VAL);
                self.set_contents(c);
                self.changes_what_is_shown(Some((v[0], of, count)), false);
                self.o.unit()
            }
            PtrCopy | PtrMove => {
                self.o.puts_away(v[0], of, v[1]);
                let before = m;
                self.taken_from(v[1], of);
                let m = if self.o.is_doubled(of) { m } else { self.moved_from(m, of, v[1], v[2]) };
                let m = self.o.put_at(m, v[0], v[2]);
                self.set_memory(m);
                let c = self.o.prim("changed", of, &[self.o.memory.contents, v[0], v[2]], K::VAL);
                self.set_contents(c);
                self.o.has_carried(m, v[0], before, v[1], v[2]);
                self.changes_what_is_shown(Some((v[0], of, v[2])), false);
                if !self.o.is_doubled(of) {
                    self.changes_what_is_shown(Some((v[1], of, v[2])), true);
                }
                self.o.unit()
            }
            Foreign | ForeignWaits | ForeignVariadic | ForeignPointer | Machine | SwitchStack | SwitchTask | CallAddr | CallCode => {
                self.owe_what_was_lent(at, "before a call");
                self.memory_after_the_system();
                return None;
            }
            _ => return None,
        })
    }
}
