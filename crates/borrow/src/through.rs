use crate::calm::called;
use crate::check::{Access, Checker};
use crate::flow::Flows;
use crate::props;
use crate::sets::Set;
use crate::token::{NOWHERE, Tie, Token};
use dream_base::{FxHashMap, FxHashSet};
use dream_thir::intrinsic::Intrinsic;
use dream_thir::order::children;
use dream_thir::*;
use std::sync::Arc;

const MOST_CALLS: usize = 400;

#[derive(Default)]
pub struct Through {
    writes: u64,
    runs: u64,
    shows: u64,
    same: u64,
    raises: u64,
    fills: Vec<(u32, u64)>,
    hands: Vec<(Callee, u32, u64)>,
    gives: Gives,
}

#[derive(Default)]
struct Gives {
    places: u64,
    by: Vec<(Callee, u32, u64)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Into {
    Result,
    Error,
    Param(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Written {
    Never,
    Unknown,
    Written,
}

struct Walk<'a> {
    b: &'a Body,
    of: FxHashMap<LocalId, u64>,
}

struct Places<'a> {
    b: &'a Body,
    lent: FxHashMap<LocalId, u64>,
    given: FxHashMap<LocalId, Vec<ExprId>>,
    seen: FxHashSet<ExprId>,
    gives: Gives,
}

pub fn writes_through(op: Intrinsic, t: Ty) -> bool {
    use Intrinsic::*;
    match op {
        PtrStore | PtrCopy | PtrMove | PtrSet | VolatileStore | SimdStore => true,
        PtrLoad | MutSliceFromRaw => matches!(t.kind(), TyKind::MutRef(_)),
        _ => false,
    }
}

impl Walk<'_> {
    fn leads(&self, e: ExprId) -> u64 {
        if is_a_number(self.b.exprs[e].ty) {
            return 0;
        }
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => self.of.get(&l).copied().unwrap_or(0),
            ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } => self.leads(x),
            ExprKind::Block { tail, .. } => if tail.is_some() { self.leads(tail) } else { 0 },
            ExprKind::If { then, els, .. } => [then, els].into_iter().filter(|x| x.is_some()).fold(0, |a, x| a | self.leads(x)),
            ExprKind::Match { arms, .. } => self.b.arms[arms].iter().fold(0, |a, x| a | self.leads(x.body)),
            _ => {
                let mut all = 0;
                children(self.b, e, &mut |x| all |= self.leads(x));
                all
            }
        }
    }
    fn gives(&mut self, l: LocalId, more: u64) -> bool {
        if more == 0 || is_a_number(self.b.locals[l].ty) {
            return false;
        }
        let known = self.of.entry(l).or_default();
        let before = *known;
        *known |= more;
        *known != before
    }
    fn binds(&mut self, p: PatId, from: u64) -> bool {
        let (b, mut names) = (self.b, vec![]);
        pat_nodes(b, p, &mut |q| if let PatKind::Bind { local, .. } = b.pats[q].kind { names.push(local) });
        names.into_iter().fold(false, |more, l| self.gives(l, from) | more)
    }
    fn root(&self, mut e: ExprId) -> Option<LocalId> {
        loop {
            e = match self.b.exprs[e].kind {
                ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(_, x) => x,
                ExprKind::Local(l) => return Some(l),
                _ => return None,
            }
        }
    }
    fn once(&mut self) -> bool {
        let b = self.b;
        let mut more = false;
        for s in &b.stmts.raw {
            if let StmtKind::Let { pat, init, .. } = s.kind && init.is_some() {
                more |= self.binds(pat, self.leads(init));
            }
        }
        for x in &b.exprs.raw {
            match x.kind {
                ExprKind::Is(of, _, pat) | ExprKind::For { pat, iter: of, .. } => more |= self.binds(pat, self.leads(of)),
                ExprKind::Match { scrut, arms, .. } => {
                    let from = self.leads(scrut);
                    for a in &b.arms[arms] {
                        more |= self.binds(a.pat, from);
                    }
                }
                ExprKind::Assign { place, value } => {
                    let from = self.leads(value);
                    if let Some(l) = self.root(place) {
                        more |= self.gives(l, from);
                    }
                }
                ExprKind::Call { args, .. } => {
                    let all = b.args[args].iter().fold(0, |a, x| a | self.leads(x.value));
                    for a in b.args[args].iter().filter(|a| a.mode == Mode::Mut) {
                        if let Some(l) = self.root(a.value) {
                            more |= self.gives(l, all);
                        }
                    }
                }
                _ => {}
            }
        }
        more
    }
}

impl Places<'_> {
    fn lies_in(&self, e: ExprId) -> u64 {
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => self.lent.get(&l).copied().unwrap_or(0),
            ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(_, x) => self.lies_in(x),
            ExprKind::Call { args, .. } if !holds_an_address(self.b.exprs[e].ty) => self.b.args[args].iter().fold(0, |a, x| a | self.lies_in(x.value)),
            _ => 0,
        }
    }
    fn gives(&mut self, e: ExprId) {
        if e.is_none() || !self.seen.insert(e) {
            return;
        }
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Local(l) => {
                for x in self.given.get(&l).cloned().unwrap_or_default() {
                    self.gives(x);
                }
            }
            ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut | Intrinsic::SlicePtr, args, .. } => self.gives.places |= self.lies_in(b.expr_lists[args][0]),
            ExprKind::Intrinsic { op: Intrinsic::PtrAdd | Intrinsic::PtrCast | Intrinsic::LooseCast, args, .. } => self.gives(b.expr_lists[args][0]),
            ExprKind::Intrinsic { .. } => {}
            ExprKind::Block { tail, .. } => self.gives(tail),
            ExprKind::If { then, els, .. } => {
                self.gives(then);
                self.gives(els);
            }
            ExprKind::Match { arms, .. } => b.arms[arms].iter().for_each(|a| self.gives(a.body)),
            ExprKind::Call { callee, args, .. } => {
                for (i, a) in b.args[args].iter().enumerate() {
                    let from = self.lies_in(a.value);
                    if from != 0 {
                        self.gives.by.push((callee, i as u32, from));
                    }
                }
            }
            _ => {
                let mut all = vec![];
                children(b, e, &mut |x| all.push(x));
                all.into_iter().for_each(|x| self.gives(x));
            }
        }
    }
}

fn holds_an_address(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Ptr(_))
}

fn places_given(b: &Body) -> Gives {
    let lent = b.params.iter().enumerate().take(64).filter(|x| !matches!(b.locals[*x.1].kind, LocalKind::Param(Mode::Move))).map(|(i, l)| (*l, 1 << i)).collect();
    let mut w = Places { b, lent, given: FxHashMap::default(), seen: FxHashSet::default(), gives: Gives::default() };
    for s in &b.stmts.raw {
        if let StmtKind::Let { pat, init, .. } = s.kind && init.is_some() {
            pat_nodes(b, pat, &mut |q| if let PatKind::Bind { local, .. } = b.pats[q].kind { w.given.entry(local).or_default().push(init) });
        }
    }
    for x in &b.exprs.raw {
        if let ExprKind::Assign { place, value } = x.kind && let ExprKind::Local(l) = b.exprs[place].kind {
            w.given.entry(l).or_default().push(value);
        }
    }
    let views: Vec<(LocalId, ExprId)> = w.given.iter().flat_map(|(l, all)| all.iter().map(|x| (*l, *x))).filter(|x| matches!(b.locals[x.0].ty.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str)).collect();
    loop {
        let more: Vec<(LocalId, u64)> = views.iter().map(|(l, x)| (*l, w.lies_in(*x))).filter(|(l, from)| from & !w.lent.get(l).copied().unwrap_or(0) != 0).collect();
        if more.is_empty() {
            break;
        }
        more.into_iter().for_each(|(l, from)| *w.lent.entry(l).or_default() |= from);
    }
    w.gives(b.value.0);
    for x in &b.exprs.raw {
        if let ExprKind::Return(value) = x.kind {
            w.gives(value);
        }
    }
    w.gives
}

pub fn gives_a_place_of(p: &Program, flows: &Flows<'_>, callee: Callee, param: usize) -> bool {
    let mut seen = FxHashSet::default();
    let mut work = vec![(called(p, callee, &[]), param as u32)];
    while let Some((to, i)) = work.pop() {
        let Some((f, targs)) = to else { continue };
        if i >= 64 || seen.len() > MOST_CALLS {
            return true;
        }
        if p.sig(f).intrinsic.is_some() || !seen.insert((f, targs, i)) {
            continue;
        }
        let known = flows.written_through.ask(f, || Arc::new(flows.bodies.body(f).map_or_else(Through::default, find)));
        if known.gives.places >> i & 1 != 0 {
            return true;
        }
        work.extend(known.gives.by.iter().filter(|h| h.2 >> i & 1 != 0).map(|(callee, j, _)| (called(p, *callee, targs), *j)));
    }
    false
}

fn same_pointer(b: &Body, e: ExprId) -> Option<LocalId> {
    match b.exprs[e.some()?].kind {
        ExprKind::Block { tail, .. } => same_pointer(b, tail),
        ExprKind::Intrinsic { op: Intrinsic::PtrCast, args, .. } => same_pointer(b, *b.expr_lists[args].first()?),
        ExprKind::Local(l) if !b.locals[l].mutable => Some(l),
        _ => None,
    }
}

pub fn shows_what_is_behind(p: &Program, flows: &Flows<'_>, callee: Callee, param: usize, into: Into, as_pointer: bool) -> bool {
    let of = called(p, callee, &[]).filter(|x| param < 64 && p.sig(x.0).intrinsic.is_none());
    let Some(known) = of.and_then(|(f, _)| flows.bodies.body(f).map(|b| flows.written_through.ask(f, || Arc::new(find(b))))) else { return !as_pointer };
    let from = match into {
        Into::Result if as_pointer => known.same,
        Into::Result => known.shows,
        Into::Error => known.raises,
        Into::Param(to) if to < 64 => known.fills.iter().find(|x| x.0 as usize == to).map_or(0, |x| x.1),
        Into::Param(_) => u64::MAX,
    };
    from >> param & 1 != 0
}

fn is_a_number(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char)
}

fn find(b: &Body) -> Through {
    let of = b.params.iter().enumerate().take(64).filter(|x| !is_a_number(b.locals[*x.1].ty)).map(|(i, l)| (*l, 1 << i)).collect();
    let mut w = Walk { b, of };
    while w.once() {}
    let mut found = Through { gives: places_given(b), ..Through::default() };
    found.same = same_pointer(b, b.value.0).and_then(|l| b.params.iter().take(64).position(|x| *x == l)).map_or(0, |i| 1 << i);
    found.shows = if b.value.0.is_some() { w.leads(b.value.0) } else { 0 };
    found.fills = b.params.iter().enumerate().take(64).filter(|x| matches!(b.locals[*x.1].kind, LocalKind::Param(Mode::Mut))).filter_map(|(i, l)| w.of.get(l).map(|from| (i as u32, from & !(1 << i)))).collect();
    let mut puts = |place: ExprId, value: u64| {
        let into = w.leads(place);
        found.fills.iter_mut().filter(|x| into >> x.0 & 1 != 0).for_each(|x| x.1 |= value & !(1 << x.0));
    };
    for x in &b.exprs.raw {
        match x.kind {
            ExprKind::Assign { place, value } => puts(place, w.leads(value)),
            ExprKind::Intrinsic { op, args, .. } if writes_through(op, x.ty) && b.expr_lists[args].len() > 1 => puts(b.expr_lists[args][0], w.leads(b.expr_lists[args][1])),
            _ => {}
        }
    }
    for x in &b.exprs.raw {
        match x.kind {
            ExprKind::Return(value) if value.is_some() => found.shows |= w.leads(value),
            ExprKind::Fail { value, .. } | ExprKind::PropagateResult { value, .. } => found.raises |= w.leads(value),
            ExprKind::Propagate { call, .. } => children(b, call, &mut |x| found.raises |= w.leads(x)),
            ExprKind::Intrinsic { op, args, .. } if writes_through(op, x.ty) => found.writes |= w.leads(b.expr_lists[args][0]),
            ExprKind::Call { callee, args, .. } => {
                if let Callee::Value(run) = callee {
                    found.runs |= w.leads(run);
                }
                for (i, a) in b.args[args].iter().enumerate() {
                    let from = w.leads(a.value);
                    if from != 0 {
                        found.hands.push((callee, i as u32, from));
                    }
                }
            }
            _ => {}
        }
    }
    found
}

pub fn writes_behind(p: &Program, flows: &Flows<'_>, callee: Callee, param: usize) -> Written {
    let mut seen = FxHashSet::default();
    let mut work = vec![(called(p, callee, &[]), param as u32)];
    let mut unknown = false;
    while let Some((to, i)) = work.pop() {
        let Some((f, targs)) = to else {
            unknown = true;
            continue;
        };
        if i >= 64 || seen.len() > MOST_CALLS {
            return Written::Written;
        }
        if !seen.insert((f, targs, i)) {
            continue;
        }
        if let Some(op) = p.sig(f).intrinsic {
            if i == 0 && writes_through(op, p.sig(f).ret) {
                return Written::Written;
            }
            unknown |= matches!(op, Intrinsic::Foreign | Intrinsic::ForeignWaits | Intrinsic::ForeignVariadic | Intrinsic::Syscall | Intrinsic::CallAddr | Intrinsic::CallCode | Intrinsic::Machine);
            continue;
        }
        let known = flows.written_through.ask(f, || Arc::new(flows.bodies.body(f).map_or_else(Through::default, find)));
        if known.writes >> i & 1 != 0 {
            return Written::Written;
        }
        unknown |= known.runs >> i & 1 != 0;
        work.extend(known.hands.iter().filter(|h| h.2 >> i & 1 != 0).map(|(callee, j, _)| (called(p, *callee, targs), *j)));
    }
    if unknown { Written::Unknown } else { Written::Never }
}

impl Checker<'_> {
    pub fn places_given_back(&mut self, callee: Callee, first: usize, t: Ty) -> Set {
        if !self.reach || !self.p.is_trusted(self.def) || self.props(t) & props::RAW == 0 {
            return Set::EMPTY;
        }
        let mut all = Set::EMPTY;
        for i in first..self.pending.len() {
            let op = self.pending[i];
            if op.mode == Mode::Move || !gives_a_place_of(self.p, self.flows, callee, i - first) {
                continue;
            }
            let how = if op.mode == Mode::Mut { Tie::AddressToChange } else { Tie::Address };
            let shown = match op.place {
                Some(pl) if pl.root != NOWHERE => self.token(self.loan(&pl, false)),
                Some(pl) => pl.lent,
                None => op.val.top,
            };
            let shown = self.as_addresses(shown, how);
            let shown = self.s.sets.filter(shown, |t| self.s.tokens.is_address(t));
            all = self.union(all, shown);
        }
        all
    }
    pub fn writes_behind_arguments(&mut self, e: ExprId, callee: Callee, first: usize) {
        if !self.reach || !self.p.is_trusted(self.def) {
            return;
        }
        let mut changed: Vec<Token> = vec![];
        let called = first - matches!(callee, Callee::Value(_)) as usize;
        for i in called..self.pending.len() {
            let op = self.pending[i];
            let is_a_closure = matches!(op.ty.kind(), TyKind::Closure(..)) || self.is_callback(op.ty);
            let all = self.union(op.val.top, op.val.deep);
            let of_raw = self.props(op.ty) & props::RAW != 0;
            let tokens = &self.s.tokens;
            let addresses: Vec<u32> = self.s.sets.get(all).iter().copied().filter(|t| tokens.is_address(*t)).collect();
            if addresses.is_empty() {
                continue;
            }
            if i < first || is_a_closure || op.mode == Mode::Mut || !of_raw {
                let ran: Vec<Token> = addresses.iter().filter(|t| tokens.is_changed_when_run(**t)).map(|t| tokens.all[*t as usize]).collect();
                let is_pointer = matches!(op.ty.kind(), TyKind::Ptr(_));
                if !ran.is_empty() && !is_pointer && (i < first || is_a_closure && op.mode == Mode::Read || writes_behind(self.p, self.flows, callee, i - first) != Written::Never) {
                    changed.extend(ran);
                }
                continue;
            }
            let places: Vec<(Token, bool)> = addresses.iter().map(|t| (tokens.all[*t as usize], tokens.is_address_to_change(*t))).collect();
            let how = writes_behind(self.p, self.flows, callee, i - first);
            if how == Written::Written {
                self.check_may_change(all, op.expr);
            }
            changed.extend(places.into_iter().filter(|x| how == Written::Written || how == Written::Unknown && x.1).map(|x| x.0));
        }
        for t in &changed {
            if let Token::Loan { root, path, .. } = *t {
                self.copy_beside(root, path);
            }
        }
        self.changes_places(&changed, Access::Write, self.span(e));
    }
}
