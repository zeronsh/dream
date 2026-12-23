use crate::ctx::{When, Why};
use crate::exec::Exec;
use crate::ops::{Key, Ops, Proj};
use crate::visit::children;
use crate::words::{Names, Words};
use crate::shared::{Shared, Source};
use crate::term::{Arena, K, Op, T};
use dream_base::{FxHashMap, FxHashSet, Span, sym};
use dream_sema::resolve;
use dream_thir::reads::{Read, note};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum State {
    Within,
    Inside,
    Ready,
    Owned,
}
impl State {
    fn name(self) -> &'static str {
        match self {
            State::Within => "within",
            State::Inside => "inside",
            State::Ready => "ready",
            State::Owned => "owned",
        }
    }
}

#[derive(Clone, Copy)]
struct Mark {
    state: State,
    memory: T,
    base: T,
    from: T,
    count: T,
    known: T,
    shown: bool,
}

#[derive(Clone, Copy)]
struct Carried {
    memory: T,
    to: T,
    earlier: T,
    from: T,
    count: T,
}

pub struct Memory {
    pub on: bool,
    pub now: T,
    pub assuming: bool,
    pub plain: bool,
    at_once: ExprId,
    lending: bool,
    provided: T,
    held: FxHashSet<T>,
    pub earlier: T,
    answers: FxHashMap<(State, bool, [T; 5]), T>,
    work: u32,
    marks: Vec<Mark>,
    carried: Vec<Carried>,
    owned: FxHashSet<T>,
    lies_at: FxHashMap<T, T>,
    carrying: FxHashMap<Ty, bool>,
    texts: FxHashMap<T, bool>,
}
impl Default for Memory {
    fn default() -> Memory {
        Memory { on: false, now: Arena::TRUE, earlier: Arena::TRUE, answers: FxHashMap::default(), work: 0, carried: vec![], assuming: false, plain: false, at_once: ExprId::NONE, lending: false, provided: Arena::TRUE, held: FxHashSet::default(), marks: vec![], owned: FxHashSet::default(), lies_at: FxHashMap::default(), carrying: FxHashMap::default(), texts: FxHashMap::default() }
    }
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
const LEAST_TO_SPLIT: u32 = 6;
const WORK: u32 = 200;
const MOST_LOOKED_AT: usize = 400;

fn alignment(t: Ty) -> Option<i128> {
    Some(match t.kind() {
        TyKind::Bool => 1,
        TyKind::Int(i) => (i.bits() as i128 / 8).min(16),
        TyKind::Float(f) => if f == FloatTy::F32 { 4 } else { 8 },
        TyKind::Char => 4,
        TyKind::Ptr(_) => 8,
        TyKind::Array(x, _) => return alignment(x),
        _ => return None,
    })
}
fn size(t: Ty) -> Option<i128> {
    match t.kind() {
        TyKind::Array(x, n) => match n.kind() {
            TyKind::ConstInt(n) => size(x)?.checked_mul(n),
            _ => None,
        },
        TyKind::Int(i) => Some(i.bits() as i128 / 8),
        _ => alignment(t),
    }
}

impl<'p> Shared<'p> {
    fn loses(&self, d: DefId, targs: Tys, bounds: &[Bound], seen: &mut FxHashSet<(DefId, Tys)>) -> Loses {
        let sig = self.p.fns.get(&d);
        let typed = seen.len() < MOST_FOLLOWED && (!targs.is_empty() || sig.is_some_and(|s| s.generics.params.is_empty()));
        let (targs, bounds) = if typed { (targs, bounds) } else { (&[][..], sig.map_or(&[][..], |s| &s.generics.bounds)) };
        if !seen.insert((d, targs)) {
            return Loses::Nothing;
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
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad, targs, .. } if !matches!(e.ty.kind(), TyKind::MutRef(_) | TyKind::View(_)) => values(targs[0]),
            ExprKind::Intrinsic { op: Intrinsic::PtrCopy | Intrinsic::PtrMove, targs, .. } => values(targs[0]),
            ExprKind::Intrinsic { op: Intrinsic::Syscall | Intrinsic::CCall | Intrinsic::WindowsCall | Intrinsic::WindowsCallAt | Intrinsic::Foreign | Intrinsic::ForeignWaits | Intrinsic::ForeignVariadic | Intrinsic::ForeignPointer | Intrinsic::SwitchStack | Intrinsic::CallAddr | Intrinsic::CallSystem, .. } => Loses::Everything,
            ExprKind::Call { callee, .. } => match callee {
                Callee::Fn { def, args } => self.loses(def, given(args), bounds, seen),
                Callee::Trait { method, args, .. } => {
                    let args = given(args);
                    match Some(args).filter(|a| !a[0].has(flags::PARAM)).and_then(|a| resolve::resolve_method(self.p, method, a)) {
                        Some((def, targs)) => self.loses(def, targs, bounds, seen),
                        None => self.may_run(method, args).into_iter().map(|m| self.loses(m, &[], &[], seen)).max().unwrap_or(Loses::Nothing),
                    }
                }
                Callee::Service { method, .. } => if self.only_allocates(method) { Loses::Nothing } else { Loses::Everything },
                Callee::Value(f) => if b.exprs[f].ty == Ty::ERROR { Loses::Nothing } else { Loses::Everything },
            },
            _ => Loses::Nothing,
        }
    }
    fn only_allocates(&self, method: DefId) -> bool {
        let d = &self.p.defs[method];
        d.parent == self.ids.alloc && matches!(d.name.as_str(), "alloc" | "alloc_zeroed")
    }
    fn condition_of(&self, op: Intrinsic, lends: bool) -> Option<DefId> {
        let all = self.conditions.get_or_init(|| {
            let mut all: FxHashMap<(Intrinsic, bool), DefId> = FxHashMap::default();
            for (d, s) in self.p.fns.iter() {
                if let Some(op) = s.intrinsic.filter(|_| self.p.contract(*d).is_some_and(|b| !b.raw_requires.is_empty() || !b.raw_ensures.is_empty())) {
                    let slot = all.entry((op, matches!(s.ret.kind(), TyKind::MutRef(_)) && op == Intrinsic::PtrLoad)).or_insert(*d);
                    *slot = (*slot).min(*d);
                }
            }
            all
        });
        all.get(&(op, lends)).copied()
    }
    pub fn touches_memory(&self, b: &Body) -> bool {
        let stated = |d: DefId| !self.raw_contracts(d, &[]).is_empty();
        b.exprs.raw.iter().any(|e| match e.kind {
            ExprKind::Intrinsic { op, .. } => self.condition_of(op, false).is_some(),
            ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Service { method: def, .. }, .. } => stated(def),
            ExprKind::Adt { .. } => self.promises_memory(e.ty),
            ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => self.changes_a_part(b, place),
            ExprKind::Match { scrut, mode: Mode::Mut, .. } => self.promises_memory(b.exprs[scrut].ty) || self.changes_a_part(b, scrut),
            ExprKind::Call { args, .. } if b.args[args].iter().any(|a| a.mode == Mode::Mut && self.changes_a_part(b, a.value)) => true,
            _ => false,
        })
    }
    fn promises_memory(&self, t: Ty) -> bool {
        let t = if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
        t.as_adt().is_some_and(|(d, _)| self.raw_promises(d).is_some())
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
    pub fn lends_views(&self, d: DefId) -> bool {
        let home = self.p.module_of(d);
        note(Read::around(home));
        *self.lending.lock().unwrap().entry(home).or_insert_with(|| {
            let shows = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str));
            let holds = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Adt(d, _) if self.raw_promises(d).is_some() && self.p.module_of(d) == home));
            let given = |bounds: &[Bound], t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Fn(f) if f.params.iter().any(|(m, t)| *m == Mode::Mut || shows(*t) || !resolve::is_copy_in(self.p, bounds, *t))));
            let functions = self.p.fns.iter().filter(|(f, s)| self.p.module_of(**f) == home && s.params.iter().any(|x| holds(x.ty)));
            functions.map(|(_, s)| s).any(|s| shows(s.ret) || s.params.iter().any(|x| given(&s.generics.bounds, x.ty)))
        })
    }
    pub fn hands_out(&self, d: DefId) -> bool {
        if !self.p.is_trusted(d) {
            return false;
        }
        note(Read::around(self.p.module_of(d)));
        *self.handing_out.lock().unwrap().entry(d).or_insert_with(|| {
            let home = self.p.module_of(d);
            let others = |t: Ty| self.holds(t, &|x| x != d && self.p.is_handle(x));
            let given = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Fn(f) if f.params.iter().any(|(_, t)| others(*t))));
            self.p.fns.iter().filter(|(f, _)| self.p.module_of(**f) == home).any(|(_, s)| {
                let speaks = s.params.iter().map(|x| x.ty).chain([s.ret]).any(|t| self.holds(t, &|x| x == d));
                speaks && (others(s.ret) || s.params.iter().any(|x| x.mode == Mode::Mut && others(x.ty) || given(x.ty)))
            })
        })
    }
    fn holds(&self, t: Ty, wanted: &dyn Fn(DefId) -> bool) -> bool {
        let (mut open, mut seen, mut found) = (vec![t], FxHashSet::default(), false);
        while let Some(t) = open.pop().filter(|_| !found) {
            t.any(&mut |x| {
                if let TyKind::Adt(d, _) = x.kind()
                    && seen.insert(d)
                {
                    found = found || wanted(d);
                    open.extend(self.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).map(|f| f.ty));
                }
                false
            });
        }
        found
    }
    pub fn raw_promises(&self, d: DefId) -> Option<DefId> {
        self.p.adts.get(&d)?.invariant.filter(|i| self.p.contract(*i).is_some_and(|b| !b.raw_requires.is_empty()))
    }
    pub fn raw_contracts(&self, def: DefId, targs: Tys) -> Vec<Source<'p>> {
        let mut out = vec![];
        let states = |b: &&Body| !b.raw_requires.is_empty() || !b.raw_ensures.is_empty();
        if let Some(body) = self.p.contract(def).filter(states) {
            out.push(Source { def, body, targs, requires: true, skip: 0 });
        }
        if let Some((t, args)) = self.p.promised(def, targs)
            && let Some(body) = self.p.contract(t).filter(states)
        {
            let receivers = |d: DefId| self.p.fns[&d].has_self as usize;
            out.push(Source { def: t, body, targs: args, requires: out.is_empty(), skip: receivers(def) - receivers(t) });
        }
        out
    }
}

impl<'p> Ops<'p> {
    fn prim(&mut self, name: &'static str, t: Ty, args: &[T], k: K) -> T {
        self.app(Key::Prim(name, t), args, k)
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
        if from == to {
            return p;
        }
        if let Some(("ptr_cast", t)) = self.prim_of(p)
            && let TyKind::Tuple(pair) = t.kind()
            && pair[0] == to
        {
            return self.ar.arg(p, 0);
        }
        self.prim("ptr_cast", Ty::tuple(&[from, to]), &[p], K::VAL)
    }
    pub fn address(&mut self, p: T, t: Ty) -> T {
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
            _ => self.prim("ptr_to_int", t, &[p], usize_),
        }
    }
    pub fn pointer_from(&mut self, address: T, t: Ty) -> T {
        match self.prim_of(address) {
            Some(("ptr_to_int", from)) if from == t => self.ar.arg(address, 0),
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
    pub fn found_at(&mut self, v: T, p: T) {
        if !self.ar.is_empty() && self.ar.as_int(v).is_none() && ![Arena::TRUE, Arena::FALSE].contains(&v) {
            self.memory.lies_at.insert(v, p);
        }
    }

    pub fn size_of(&mut self, t: Ty) -> T {
        self.measure("size_of", t, size)
    }
    pub fn align_of(&mut self, t: Ty) -> T {
        self.measure("align_of", t, alignment)
    }
    fn measure(&mut self, name: &'static str, t: Ty, known: fn(Ty) -> Option<i128>) -> T {
        match known(self.bare(t)) {
            Some(n) => self.ar.int(n),
            None => self.prim(name, t, &[], K::int(IntTy::Usize)),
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
    fn given(&mut self, m: T, p: T, count: T) -> T {
        let (base, _) = self.split(p);
        let when = self.memory.provided;
        self.after("given", &[m, base, count, when])
    }
    pub fn at_a_loop(&mut self, m: T, loses: Loses) -> T {
        let id = Ty::const_int(self.ar.len() as i128);
        let name = match loses {
            Loses::Nothing => "loop",
            Loses::Foreign => "loop calls",
            Loses::Values => "loop takes",
            Loses::Everything => "loop frees",
        };
        self.prim(name, id, &[m], K::VAL)
    }
    pub fn called(&mut self, m: T, loses: Loses, lost: &[T]) -> T {
        let id = Ty::const_int(self.ar.len() as i128);
        let mut args = vec![m];
        if loses != Loses::Nothing {
            for p in lost {
                let base = self.origin(*p);
                args.push(base);
            }
        }
        let name = match loses {
            Loses::Nothing => "call",
            Loses::Foreign | Loses::Values => "call takes",
            Loses::Everything => "call frees",
        };
        self.prim(name, id, &args, K::VAL)
    }
    fn origin(&mut self, p: T) -> T {
        let (base, _) = self.split(p);
        match self.prim_of(base) {
            Some(("ptr_cast", _)) => {
                let inner = self.ar.arg(base, 0);
                self.origin(inner)
            }
            _ => base,
        }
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
    fn distinct(&mut self, a: T, b: T) -> bool {
        let (x, y) = (self.origin(a), self.origin(b));
        let same = match (self.prim_of(x), self.prim_of(y)) {
            (Some(("addr_of", s)), Some(("addr_of", t))) => s == t,
            (Some(("slice_ptr", _)), Some(("slice_ptr", _))) => self.ar.arg(x, 0) == self.ar.arg(y, 0),
            _ => x == y,
        };
        let owned = [x, y].map(|p| self.is_owned(p));
        !same && (owned[0] && (owned[1] || self.memory.held.contains(&y)) || owned[1] && self.memory.held.contains(&x)) && !(self.is_shown(x) && self.is_shown(y))
    }

    pub fn state(&mut self, def: DefId, targs: Tys, a: &[T]) -> T {
        if !self.memory.on || !self.bound.is_empty() {
            return Arena::TRUE;
        }
        let one = if a.len() > 1 { a[1] } else { Arena::TRUE };
        match self.sh.p.defs[def].name.as_str() {
            "within" => self.known_or_asked(State::Within, a[0], one),
            "inside" => self.known_or_asked(State::Inside, a[0], one),
            "ready" => self.known_or_asked(State::Ready, a[0], one),
            "owned" => {
                if self.memory.assuming {
                    self.own(a[0]);
                }
                let r = self.known_or_asked(State::Owned, a[0], one);
                if !self.memory.assuming {
                    self.memory.now = self.given(self.memory.now, a[0], one);
                }
                r
            }
            "carried" => {
                if self.memory.assuming {
                    let (to, _) = self.split(a[0]);
                    let c = Carried { memory: self.memory.now, to, earlier: self.memory.earlier, from: a[1], count: a[2] };
                    self.memory.carried.push(c);
                    self.memory.answers.clear();
                }
                Arena::boolean(self.memory.assuming)
            }
            "apart" => self.apart(a[0], a[1], a[2]),
            "alone" if self.memory.assuming => {
                self.own(a[0]);
                Arena::TRUE
            }
            "aligned" => self.aligned(a[0], targs[0]),
            "is_text" if self.memory.assuming => {
                self.memory.texts.insert(a[0], true);
                Arena::TRUE
            }
            "is_text" => self.is_text(a[0]),
            _ => Arena::boolean(self.memory.assuming),
        }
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
    fn aligned(&mut self, address: T, t: Ty) -> T {
        let t = self.bare(t);
        if alignment(t) == Some(1) {
            return Arena::TRUE;
        }
        if let Some(("ptr_to_int", from)) = self.prim_of(address)
            && (self.bare(from) == t || alignment(self.bare(from)).zip(alignment(t)).is_some_and(|(have, want)| have >= want))
        {
            return Arena::TRUE;
        }
        let by = self.align_of(t);
        if by == address {
            return Arena::TRUE;
        }
        let left = self.ar.rem(address, by);
        let zero = self.ar.int(0);
        self.ar.eq(left, zero)
    }
    fn apart(&mut self, a: T, b: T, count: T) -> T {
        let zero = self.ar.int(0);
        let none = self.ar.le(count, zero);
        if self.memory.assuming || self.distinct(a, b) {
            return Arena::TRUE;
        }
        let ((p, x), (q, y)) = (self.split(a), self.split(b));
        if p != q {
            return none;
        }
        let (xe, ye) = (self.ar.add(x, count), self.ar.add(y, count));
        let either = [none, self.ar.le(xe, y), self.ar.le(ye, x)];
        self.ar.or(&either)
    }
    fn known_or_asked(&mut self, state: State, p: T, count: T) -> T {
        let (m, zero) = (self.memory.now, self.ar.int(0));
        if !self.memory.assuming {
            self.memory.work = WORK;
            return self.holds(state, m, p, zero, count, None, STEPS);
        }
        self.memory.answers.clear();
        let (base, from) = self.split(p);
        let known = self.prim(state.name(), Ty::UNIT, &[m, base, from, count], K::BOOL);
        if !self.memory.marks.iter().any(|x| x.known == known && !x.shown) {
            let shown = self.memory.plain && (state == State::Owned || state == State::Inside && self.memory.lending);
            self.memory.marks.push(Mark { state, memory: m, base, from, count, known, shown });
        }
        known
    }

    #[allow(clippy::too_many_arguments)]
    fn holds(&mut self, state: State, m: T, p: T, from: T, count: T, by: Option<T>, steps: u32) -> T {
        let asked = (state, self.memory.plain, [m, p, from, count, by.unwrap_or(T::NONE)]);
        if let Some(known) = self.memory.answers.get(&asked) {
            return *known;
        }
        if self.memory.work == 0 {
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
        if let Some(c) = self.choice(m).or_else(|| self.choice(base)) {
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
            && by.is_none_or(|by| by == whole && size(pair[1]) == Some(1))
        {
            if by.is_some() {
                let way = self.holds(state, m, inner, from, count, None, steps - 1);
                ways.push(way);
                return self.ar.or(&ways);
            }
            let way = self.recounted(state, m, inner, (pair[0], pair[1]), from, count, steps - 1);
            ways.push(way);
        }
        if ways.contains(&Arena::TRUE) {
            return Arena::TRUE;
        }
        let way = self.before(state, m, base, from, count, by, steps - 1);
        ways.push(way);
        self.ar.or(&ways)
    }
    fn choice(&self, mut t: T) -> Option<T> {
        while matches!(self.ar.op(t), Op::Fld | Op::Upd) {
            t = self.ar.arg(t, 0);
        }
        (self.ar.op(t) == Op::Ite).then(|| self.ar.arg(t, 0))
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
        if state == State::Ready && old != new && !self.any_bits(new) {
            return self.moved_whole(m, p, new, from, count);
        }
        if state == State::Inside && !self.any_bits(old) {
            return Arena::FALSE;
        }
        match (size(old), size(new)) {
            (Some(a), Some(b)) if a > 0 && b > 0 && b % a == 0 => {
                let (from, count) = (self.ar.scale(b / a, from), self.ar.scale(b / a, count));
                self.holds(state, m, p, from, count, None, steps)
            }
            (Some(a), Some(b)) if a > 0 && b > 0 && a % b == 0 => {
                let k = self.ar.int(a / b);
                let end = self.ar.add(from, count);
                let end = self.ar.add_k(end, a / b - 1);
                let (first, end) = (self.ar.div(from, k), self.ar.div(end, k));
                let count = self.ar.sub(end, first);
                self.holds(state, m, p, first, count, None, steps)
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
            TyKind::Adt(d, args) => self.sh.p.adts.get(&d).is_some_and(|a| a.variants.len() == 1 && !self.sh.p.defs[d].sealed && a.invariant.is_none() && !a.linear && a.variants[0].fields.iter().all(|f| self.any_bits(f.ty.subst(args)))),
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
        let mut found: Vec<Mark> = self.memory.marks.iter().filter(|x| x.memory == m && x.base == base && (state == State::Within || (self.memory.plain || !x.shown) && (x.state == state || state == State::Inside && x.state == State::Owned))).copied().collect();
        let zero = self.ar.int(0);
        let known = Arena::TRUE;
        match self.prim_of(base) {
            _ if state == State::Owned || state == State::Inside && self.is_shown(base) => {}
            Some(("addr_of", _)) if self.is_the_start(m, base) => found.push(Mark { state, memory: m, base, from: zero, count: self.ar.int(1), known, shown: false }),
            Some(("slice_ptr", _)) if self.is_the_start(m, base) => {
                let s = self.ar.arg(base, 0);
                let count = self.ar.seq_len(s);
                found.push(Mark { state, memory: m, base, from: zero, count, known, shown: false })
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
        let end = self.ar.add(from, count);
        for x in &found {
            let stop = self.ar.add(x.from, x.count);
            let way = if state == State::Owned { [x.known, self.ar.eq(x.from, from), self.ar.eq(end, stop)] } else { [x.known, self.ar.le(x.from, from), self.ar.le(end, stop)] };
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
            for y in found.iter().filter(|y| y.known != x.known) {
                let (first, last) = (self.ar.add(x.from, x.count), self.ar.add(y.from, y.count));
                let way = [x.known, y.known, self.ar.le(x.from, from), self.ar.le(y.from, first), self.ar.le(end, last)];
                ways.push(self.ar.and(&way));
            }
        }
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
        let Some((name, _)) = self.prim_of(m) else { return Arena::FALSE };
        let old = self.ar.arg(m, 0);
        let same = |s: &mut Self| s.holds(state, old, base, from, count, by, steps);
        match name {
            "loop" | "call" => same(self),
            "loop takes" if state == State::Ready => Arena::FALSE,
            "loop takes" => same(self),
            "loop calls" => {
                if self.is_owned(base) || self.is_held(base) { same(self) } else { Arena::FALSE }
            }
            "call takes" if state != State::Ready => same(self),
            "call takes" | "call frees" => {
                let lost: Vec<T> = self.ar.args(m)[1..].to_vec();
                let here = self.origin(base);
                if lost.contains(&here) || !self.is_owned(here) && !self.is_held(here) { Arena::FALSE } else { same(self) }
            }
            "stored" | "taken" if state != State::Ready => same(self),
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
            "given" => self.holds(state, old, base, from, count, by, steps + 1),
            "stored" | "taken" => {
                let [there, at, some] = [1, 2, 3].map(|i| self.ar.arg(m, i));
                if there != base {
                    return if name == "stored" || self.distinct(there, base) { same(self) } else { Arena::FALSE };
                }
                if by.is_some() {
                    return Arena::FALSE;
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
                Some(a) => a.variants.iter().flat_map(|v| &v.fields).any(|f| self.points(f.ty.subst(args))),
                None => false,
            },
            _ => false,
        };
        self.memory.carrying.insert(t, c);
        c
    }
    pub fn pointers_in(&mut self, v: T, t: Ty, depth: u32, out: &mut Vec<T>) {
        if depth > 5 || !self.points(t) {
            return;
        }
        let t = self.bare(t);
        if let TyKind::Ptr(_) = t.kind() {
            return out.push(v);
        }
        for (_, x, ft) in self.parts_of(v, t) {
            self.pointers_in(x, ft, depth + 1, out);
        }
    }
    fn parts_of(&mut self, v: T, t: Ty) -> Vec<(T, T, Ty)> {
        let mut out = vec![];
        match t.kind() {
            TyKind::Tuple(ts) => {
                for (i, x) in ts.iter().enumerate() {
                    let k = self.kind(*x);
                    out.push((Arena::TRUE, self.get(v, Proj::Field { variant: 0, i: i as u32, k }), *x));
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
    pub fn sound(&mut self, v: T, t: Ty, depth: u32, out: &mut Vec<(T, DefId, ExprId)>) {
        if depth > 4 || !self.points(t) {
            return;
        }
        let t = self.bare(t);
        let given = (self.memory.plain, self.memory.lending);
        let copied = t.as_adt().is_some_and(|(d, _)| self.sh.p.defs[d].shared || self.sh.hands_out(d)) || !self.moves(t);
        if copied && self.memory.assuming {
            (self.memory.plain, self.memory.lending) = (true, true);
        } else if copied {
            self.memory.plain = true;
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
            let mut fr = self.frame(&Source { def, body, targs: args, requires: false, skip: 0 }, &vals);
            let needs = self.needs.take();
            for c in &body.raw_requires {
                let goal = self.eval(&mut fr, *c);
                out.push((goal, def, *c));
            }
            self.needs = needs;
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
            self.sound(x, ft, depth + 1, out);
            self.memory.provided = before;
            for p in &mut out[from..] {
                p.0 = self.ar.implies(given, p.0);
            }
        }
        (self.memory.plain, self.memory.lending) = given;
    }
    pub fn follow(&mut self, def: DefId, targs: Tys, args: &[T], depth: u32) -> Option<T> {
        let body = self.sh.p.body(def)?;
        if depth == 0 || body.value.0.is_none() || !self.points(body.ty(body.value.0).subst(targs)) {
            return None;
        }
        self.followed(body, targs, args, body.value.0, depth)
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
            ExprKind::Intrinsic { op: Intrinsic::PtrCast | Intrinsic::LooseCast, targs: of, args: given } => {
                let v = inner(self, b.expr_lists[given][0])?;
                let [from, to] = [of[0], of[1]].map(|t| t.subst(targs));
                Some(self.recast(v, from, to))
            }
            ExprKind::Call { callee: Callee::Fn { def, args: of }, args: given, .. } => {
                let vals: Option<Vec<T>> = b.args[given].iter().map(|a| inner(self, a.value)).collect();
                self.follow(def, subst_tys(of, targs), &vals?, depth - 1)
            }
            _ => None,
        }
    }
    fn gone(&mut self, before: T) {
        let mut m = self.memory.now;
        while m != before {
            let base = self.ar.arg(m, 1);
            let base = self.origin(base);
            self.memory.owned.remove(&base);
            self.memory.held.remove(&base);
            m = self.ar.arg(m, 0);
        }
        self.memory.answers.clear();
    }
    pub fn own(&mut self, p: T) {
        let base = self.origin(p);
        if self.memory.plain {
            self.memory.held.insert(base);
        } else {
            self.memory.owned.insert(base);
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
}

impl<'p> Exec<'_, 'p> {
    pub fn starts_with_memory(&mut self) {
        if self.o.memory.on {
            let m = self.o.ar.sym(K::VAL, sym::EMPTY);
            self.fr.env.push(m);
            self.o.memory.now = m;
        }
    }
    pub fn memory_slot(&self) -> LocalId {
        LocalId(self.fr.body.locals.len() as u32)
    }
    pub fn set_memory(&mut self, m: T) {
        let slot = self.memory_slot();
        self.fr.set(slot, m);
        self.o.memory.now = m;
    }
    pub fn sync_memory(&mut self) {
        if self.o.memory.on {
            self.o.memory.now = self.fr.env[self.fr.body.locals.len()];
        }
    }
    pub fn supposing<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.o.memory.assuming, true);
        let r = f(self);
        self.o.memory.assuming = was;
        r
    }
    fn ask(&mut self, goal: T, by: Asker, span: Span, what: String) {
        self.asked.push(Asked { by, span, what });
        self.oblige(goal, Why::Raw(self.asked.len() as u32 - 1));
    }
    fn speaks_of_memory(&self, e: ExprId) -> bool {
        let b = self.fr.body;
        let mut found = matches!(b.exprs[e].kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.o.sh.p.states_of_memory(def));
        children(b, e, &mut |c| found = found || self.speaks_of_memory(c));
        found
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
        fr.old = fr.env.clone();
        if let Some(r) = result
            && s.body.result_local.0.is_some()
        {
            fr.env[s.body.result_local.0.0 as usize] = r;
        }
        which
            .iter()
            .map(|c| {
                let v = self.o.eval(&mut fr, *c);
                self.flush();
                v
            })
            .collect()
    }
    fn suppose(&mut self, s: &Source<'p>, args: &[T], result: Option<T>, which: &[ExprId]) {
        for f in self.supposing(|x| x.stated(s, args, result, which)) {
            self.assume(f);
        }
    }
    pub fn starts_with_what_is_stated(&mut self, args: &[T]) {
        if self.o.memory.on {
            for s in self.o.sh.raw_contracts(self.fr.def, &[]) {
                if s.requires {
                    self.suppose(&s, args, None, &s.body.raw_requires);
                }
            }
        }
    }
    pub fn owes_what_is_stated(&mut self, args: &[T], result: T, at: Span) {
        if self.o.memory.on {
            for s in self.o.sh.raw_contracts(self.fr.def, &[]) {
                let now = self.o.memory.now;
                let goals = self.stated(&s, args, Some(result), &s.body.raw_ensures);
                self.o.memory.now = now;
                for (goal, c) in goals.into_iter().zip(&s.body.raw_ensures) {
                    let what = format!("ensures {}", Words { p: self.o.sh.p, b: s.body, names: &Names::default() }.whole(*c));
                    self.ask(goal, Asker::Contract, at, what);
                }
            }
        }
    }
    pub fn asks_before(&mut self, by: Asker, s: &Source<'p>, vals: &[T], args: &[ExprId], at: Span) {
        let now = self.o.memory.now;
        let goals = self.stated(s, vals, None, &s.body.raw_requires);
        let then = std::mem::replace(&mut self.o.memory.now, now);
        let none = Names::default();
        let caller = Words { p: self.o.sh.p, b: self.fr.body, names: &none };
        let names: Names = s.body.params.iter().zip(args.get(s.skip..).unwrap_or_default()).map(|(l, a)| (*l, caller.expr(*a))).collect();
        for (goal, c) in goals.into_iter().zip(&s.body.raw_requires) {
            let what = Words { p: self.o.sh.p, b: s.body, names: &names }.whole(*c);
            self.ask(goal, by, at, what);
            self.suppose(s, vals, None, &[*c]);
        }
        if by == Asker::Contract && then != now {
            self.set_memory(then);
            self.o.gone(now);
        }
    }
    pub fn told_after(&mut self, sources: &[Source<'p>], vals: &[T], result: T) {
        for s in sources {
            self.suppose(s, vals, Some(result), &s.body.raw_ensures);
        }
    }
    pub fn memory_after(&mut self, target: Option<(DefId, Tys)>, given: &[(T, Ty, Mode)]) {
        let sh = self.o.sh;
        let loses = target.map_or(Loses::Everything, |(d, targs)| if sh.only_allocates(d) { Loses::Nothing } else { sh.loses(d, targs, &self.o.bounds, &mut FxHashSet::default()) });
        let mut lost = vec![];
        for (v, t, mode) in given {
            if *mode != Mode::Read || matches!(self.o.bare(*t).kind(), TyKind::Ptr(_)) {
                self.o.pointers_in(*v, *t, 0, &mut lost);
            }
        }
        self.o.memory.earlier = self.o.memory.now;
        let m = self.o.called(self.o.memory.now, loses, &lost);
        self.set_memory(m);
    }
    pub fn memory_in_a_loop(&mut self, e: ExprId) {
        let mut loses = None;
        self.lost_within(e, &mut loses);
        if let Some(loses) = loses {
            let m = self.o.at_a_loop(self.o.memory.now, loses);
            self.set_memory(m);
        }
    }
    pub fn gives_in_a_loop(&mut self, first: T, at: Span) {
        let (mut open, mut seen, mut given) = (vec![self.o.memory.now], FxHashSet::default(), vec![]);
        while let Some(m) = open.pop() {
            if m < first || !seen.insert(m) {
                continue;
            }
            match self.o.prim_of(m) {
                Some((name, _)) => {
                    let args = self.o.ar.args(m).to_vec();
                    if name == "given" && args[1] < first {
                        given.push((args[1], args[2]));
                    }
                    open.push(args[0]);
                }
                None if self.o.ar.op(m) == Op::Ite => open.extend(&self.o.ar.args(m)[1..]),
                None => {}
            }
        }
        for (p, count) in given {
            let goal = self.o.known_or_asked(State::Owned, p, count);
            self.ask(goal, Asker::Invariant, at, "what a turn of this loop gives away is owned again in the next".into());
        }
    }
    fn lost_within(&mut self, e: ExprId, loses: &mut Option<Loses>) {
        let b = self.fr.body;
        let here = match b.exprs[e].kind {
            ExprKind::Intrinsic { op: Intrinsic::PtrStore | Intrinsic::PtrSet | Intrinsic::SimdStore, .. } => Some(Loses::Nothing),
            ExprKind::Intrinsic { .. } => Some(self.loses_here(e)).filter(|l| *l != Loses::Nothing),
            ExprKind::Call { args, .. } => {
                let given = b.args[args].iter().any(|a| {
                    let t = self.fr.ty(a.value);
                    (a.mode != Mode::Read || matches!(self.o.bare(t).kind(), TyKind::Ptr(_))) && self.o.points(t)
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
    fn loses_here(&self, e: ExprId) -> Loses {
        let b = self.fr.body;
        self.o.sh.loses_here(b, self.fr.targs, &self.o.bounds, &b.exprs[e], &mut FxHashSet::default())
    }
    pub fn memory_elsewhere(&mut self) {
        if self.o.memory.on {
            let m = self.o.called(self.o.memory.now, Loses::Everything, &[]);
            self.set_memory(m);
        }
    }
    pub fn trust_pointers(&mut self, v: T, t: Ty) {
        let mut out = vec![];
        self.supposing(|x| x.o.sound(v, t, 0, &mut out));
        self.flush();
        out.into_iter().for_each(|x| self.assume(x.0));
    }
    pub fn owe_pointers(&mut self, v: T, t: Ty, at: Span, when: When) {
        let mut out = vec![];
        let now = self.o.memory.now;
        self.o.sound(v, t, 0, &mut out);
        let then = std::mem::replace(&mut self.o.memory.now, now);
        self.flush();
        for (goal, of, c) in out {
            let p = self.o.sh.p;
            let body = p.contract(of).unwrap();
            let what = format!("{} keeps `{}` when {}", p.defs[p.defs[of].parent].name, Words { p, b: body, names: &Names::default() }.whole(c), format!("{when:?}").to_lowercase());
            self.ask(goal, Asker::Invariant, at, what);
        }
        self.trust_pointers(v, t);
        if then != now && std::mem::take(&mut self.gives) {
            self.set_memory(then);
            if !matches!(when, When::Left | When::Returned | When::Failed) {
                self.o.gone(now);
            }
        }
    }
    pub fn giving<R>(&mut self, gives: bool, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.gives, gives);
        let r = f(self);
        self.gives = was;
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
                (_, ExprKind::Local(l)) => return b.locals[*l].mutable,
                (_, ExprKind::Intrinsic { .. } | ExprKind::Call { .. }) => return false,
                _ => return true,
            }
        }
    }
    pub fn raw_operation(&mut self, op: Intrinsic, targs: Tys, v: &[T], ty: Ty, args: &[ExprId], at: Span, e: ExprId) -> Option<T> {
        use Intrinsic::*;
        let of = targs.first().map_or(Ty::UNIT, |t| self.fr.subst(*t));
        let lends = op == PtrLoad && matches!(ty.kind(), TyKind::MutRef(_));
        let at_once = lends && self.o.memory.at_once == e;
        let v = &[v, &[Arena::TRUE][..at_once as usize]].concat()[..];
        for def in if at_once { [self.o.sh.condition_of(PtrLoad, false), self.o.sh.condition_of(PtrStore, false)] } else { [self.o.sh.condition_of(op, lends), None] }.into_iter().flatten() {
            let targs: Vec<Ty> = targs.iter().map(|t| self.fr.subst(*t)).collect();
            let s = Source { def, body: self.o.sh.p.contract(def).unwrap(), targs: intern_tys(&targs), requires: true, skip: 0 };
            self.asks_before(Asker::Operation, &s, v, args, at);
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
            ThreadPtr => {
                let r = self.o.prim("thread_ptr", Ty::UNIT, &[], K::VAL);
                if let Some(def) = self.o.sh.condition_of(op, false) {
                    let s = Source { def, body: self.o.sh.p.contract(def).unwrap(), targs: &[], requires: false, skip: 0 };
                    self.told_after(&[s], v, r);
                }
                r
            }
            IntToPtr => self.o.pointer_from(v[0], of),
            SlicePtr => {
                let shown = !self.may_change(args[0]);
                self.o.pointer_to_slice(v[0], shown)
            }
            AddrOf => {
                let local = match self.fr.body.exprs[args[0]].kind {
                    ExprKind::Local(l) if !self.fr.alias.contains_key(&l) => Some(l.0),
                    _ => None,
                };
                let shown = !self.may_change(args[0]);
                self.o.pointer_to(v[0], local, shown)
            }
            PtrLoad | PtrPeek => {
                let r = self.o.fresh(ty, sym::EMPTY);
                if lends || op == PtrPeek {
                    self.o.found_at(r, v[0]);
                } else if self.o.moves(of) {
                    let m = self.o.taken(m, v[0], one);
                    self.set_memory(m);
                }
                self.flush();
                self.trust(r, ty);
                r
            }
            SliceFromRaw | MutSliceFromRaw => {
                let r = self.o.fresh(ty, sym::EMPTY);
                let n = self.o.ar.seq_len(r);
                let same = self.o.ar.eq(n, v[1]);
                self.assume(same);
                self.o.found_at(r, v[0]);
                r
            }
            PtrStore => {
                self.giving(true, |x| x.owe(v[1], of, at, When::Passed, sym::EMPTY));
                let m = self.o.put_at(m, v[0], one);
                self.set_memory(m);
                self.o.unit()
            }
            PtrSet | SimdStore => {
                let count = if op == PtrSet { v[2] } else { lanes(self) };
                let m = self.o.put_at(m, v[0], count);
                self.set_memory(m);
                self.o.unit()
            }
            PtrCopy | PtrMove => {
                let m = if self.o.moves(of) { self.o.taken(m, v[1], v[2]) } else { m };
                let m = self.o.put_at(m, v[0], v[2]);
                self.set_memory(m);
                self.o.unit()
            }
            Syscall | CCall | WindowsCall | WindowsCallAt | Foreign | ForeignWaits | ForeignVariadic | ForeignPointer | SwitchStack | CallAddr | CallSystem => {
                self.memory_elsewhere();
                return None;
            }
            _ => return None,
        })
    }
}
