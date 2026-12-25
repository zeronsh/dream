use crate::raw::is_number;
use crate::scan::{children, root_local, stmt_children};
use dream_base::{FxHashMap, Hash128, List, StableHasher};
use dream_thir::*;

const LAST: usize = 61;
const OF_A_CALLBACK: u64 = 1 << 62;
const SOMEWHERE: u64 = 1 << 63;

fn bit(param: usize) -> u64 {
    1 << param.min(LAST)
}

#[derive(Default, Clone, Copy, PartialEq, Eq, Debug)]
pub struct Hand {
    frees: u64,
    keeps: u64,
    gives: u64,
    copies: bool,
}
impl Hand {
    fn and(self, o: Hand) -> Hand {
        Hand { frees: self.frees | o.frees, keeps: self.keeps | o.keeps, gives: self.gives | o.gives, copies: self.copies || o.copies }
    }
    pub fn touches(self, arg: usize) -> bool {
        (self.frees | self.keeps | self.gives) & bit(arg) != 0
    }
    pub fn gives_a_copy(self) -> bool {
        self.copies
    }
}

#[derive(Clone, Copy, Debug)]
struct Ours {
    def: DefId,
    declared: Option<DefId>,
    is_by_hand: bool,
    calls: (u32, u32),
}

#[derive(Default, Debug)]
struct Calls {
    ours: Vec<Ours>,
    all: Vec<DefId>,
}
impl Calls {
    fn add(&mut self, p: &Program, d: DefId, b: &Body) {
        let first = self.all.len();
        self.all.extend(called(b));
        self.all[first..].sort_unstable();
        let mut kept = first;
        for i in first..self.all.len() {
            if kept == first || self.all[kept - 1] != self.all[i] {
                self.all[kept] = self.all[i];
                kept += 1;
            }
        }
        self.all.truncate(kept);
        self.ours.push(Ours { def: d, declared: declared(p, d), is_by_hand: crate::scan::is_by_hand(b), calls: (first as u32, kept as u32) });
    }
    fn of(&self, o: &Ours) -> &[DefId] {
        &self.all[o.calls.0 as usize..o.calls.1 as usize]
    }
    fn of_program(p: &Program, bodies: &dyn Bodies) -> Calls {
        let mut calls = Calls::default();
        for (d, _) in p.fns.iter_from(p.library.fns).filter(|(d, _)| is_ours(p, **d)) {
            if let Some(b) = bodies.body(*d) {
                calls.add(p, *d, b);
            }
        }
        calls
    }
    fn after(&self, p: &Program, bodies: &dyn Bodies, changed: &[DefId]) -> Calls {
        let mut calls = Calls { ours: Vec::with_capacity(self.ours.len()), all: Vec::with_capacity(self.all.len()) };
        for o in &self.ours {
            if changed.contains(&o.def) {
                if let Some(b) = bodies.body(o.def) {
                    calls.add(p, o.def, b);
                }
                continue;
            }
            let first = calls.all.len() as u32;
            calls.all.extend_from_slice(self.of(o));
            calls.ours.push(Ours { calls: (first, calls.all.len() as u32), ..*o });
        }
        calls
    }
}

type Answers = FxHashMap<(DefId, Hash128), (Hand, Vec<DefId>)>;

#[derive(Default, Debug)]
pub struct Hands {
    of: FxHashMap<DefId, Hand>,
    freed_in_callbacks: Vec<DefId>,
    containers: Vec<DefId>,
    alloc: Option<DefId>,
    calls: Calls,
    answers: Answers,
}
impl Hands {
    pub fn of_program(p: &Program, bodies: &dyn Bodies) -> Hands {
        Hands::found(p, bodies, Calls::of_program(p, bodies), &Answers::default(), &[])
    }
    pub fn after(&self, p: &Program, bodies: &dyn Bodies, changed: &[DefId]) -> Hands {
        Hands::found(p, bodies, self.calls.after(p, bodies, changed), &self.answers, changed)
    }
    fn found(p: &Program, bodies: &dyn Bodies, calls: Calls, known: &Answers, changed: &[DefId]) -> Hands {
        let containers = ["Vec", "String", "Option", "Map", "Deque", "Box"].iter().filter_map(|name| p.lang.get(name)).collect();
        let mut hands = Hands { containers, alloc: p.lang.get("Alloc"), ..Hands::default() };
        let mut callers: Vec<(DefId, u32)> = calls.ours.iter().zip(0..).flat_map(|(o, i)| calls.of(o).iter().map(move |d| (*d, i))).collect();
        callers.sort_unstable();
        let callers_of = |d: DefId| callers[callers.partition_point(|c| c.0 < d)..].iter().take_while(move |c| c.0 == d).map(|c| c.1 as usize);
        let mut waiting: Vec<usize> = (0..calls.ours.len()).rev().filter(|i| calls.ours[*i].is_by_hand).collect();
        while let Some(i) = waiting.pop() {
            let o = &calls.ours[i];
            let key = (o.def, hands.seen_by(calls.of(o)));
            let known = if changed.contains(&o.def) { None } else { known.get(&key) };
            let (hand, freed) = match known {
                Some(answer) => answer.clone(),
                None => hand_of(p, o.def, bodies.body(o.def).expect("what calls has a body"), &hands),
            };
            hands.answers.insert(key, (hand, freed.clone()));
            let known = hands.freed_in_callbacks.len();
            hands.freed_in_callbacks.extend(freed);
            hands.freed_in_callbacks.sort_unstable_by_key(|d| d.0);
            hands.freed_in_callbacks.dedup();
            if hands.freed_in_callbacks.len() != known {
                waiting.extend(callers_of(DefId::NONE));
            }
            for d in [Some(o.def), o.declared].into_iter().flatten() {
                let old = hands.of(d).unwrap_or_default();
                let new = old.and(hand);
                if new != old {
                    hands.of.insert(d, new);
                    waiting.extend(callers_of(d));
                }
            }
        }
        hands.calls = calls;
        hands
    }
    fn seen_by(&self, calls: &[DefId]) -> Hash128 {
        let mut seen = StableHasher::default();
        for (d, hand) in calls.iter().filter_map(|d| Some((d, self.of(*d)?))) {
            seen.u64(d.0 as u64).u64(hand.frees).u64(hand.keeps).u64(hand.gives).u64(hand.copies as u64);
        }
        seen.u64(u64::MAX);
        self.freed_in_callbacks.iter().for_each(|d| _ = seen.u64(d.0 as u64));
        seen.finish()
    }
    fn of(&self, d: DefId) -> Option<Hand> {
        self.of.get(&d).copied()
    }
    pub fn may_be_freed_by(&self, known: &Callbacks, b: &Body, f: ExprId) -> bool {
        let freed = &self.freed_in_callbacks;
        if freed.is_empty() || known.of(b, f).is_some() {
            return false;
        }
        let Some(params) = known.params(b.exprs[f].ty) else { return true };
        let is_freed = |t: Ty| {
            let kind = kind_of(t);
            kind.is_none() || freed.contains(&kind) || freed.contains(&DefId::NONE)
        };
        params.iter().any(|(_, t)| !holds_none(*t) && is_freed(*t))
    }
    pub fn free_in(&self, known: &Callbacks, b: &Body) -> bool {
        b.exprs.iter().any(|x| {
            let ExprKind::Call { callee, args, .. } = x.kind else { return false };
            let of_args = |a: &Arg| self.of_callback(known, b, a.value).is_some_and(|h| h.frees != 0) || known.is_one(b.exprs[a.value].ty) && self.may_be_freed_by(known, b, a.value);
            let is_freeing = match callee {
                Callee::Value(f) => self.of_callback(known, b, f).is_some_and(|h| h.frees != 0) || self.may_be_freed_by(known, b, f),
                _ => self.at(callee).is_some_and(|h| h.frees != 0),
            };
            is_freeing || b.args[args].iter().any(of_args)
        })
    }
    pub fn of_callback(&self, known: &Callbacks, b: &Body, f: ExprId) -> Option<Hand> {
        if let Some(Callback::Function(d)) = known.of(b, f) { self.of(d) } else { None }
    }
    pub fn at(&self, callee: Callee) -> Option<Hand> {
        callee_of(callee).and_then(|d| self.of(d))
    }
    pub fn touch(&self, b: &Body) -> bool {
        !(self.of.is_empty() && self.freed_in_callbacks.is_empty()) && called(b).any(|d| if d.is_none() { !self.freed_in_callbacks.is_empty() } else { self.of.contains_key(&d) })
    }
    pub fn differ(&self, o: &Hands) -> Vec<DefId> {
        let of_both = self.of.keys().chain(o.of.keys());
        let mut found: Vec<DefId> = of_both.copied().filter(|d| self.of(*d) != o.of(*d)).collect();
        if self.freed_in_callbacks != o.freed_in_callbacks {
            found.push(DefId::NONE);
        }
        found
    }
}

pub fn is_ours(p: &Program, d: DefId) -> bool {
    !p.is_std(d) && p.is_trusted(d)
}

fn callee_of(callee: Callee) -> Option<DefId> {
    match callee {
        Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } => Some(def),
        Callee::Value(_) => None,
    }
}

pub fn called(b: &Body) -> impl Iterator<Item = DefId> + '_ {
    b.exprs.raw.iter().filter_map(|x| match x.kind {
        ExprKind::Call { callee, .. } => Some(callee_of(callee).unwrap_or(DefId::NONE)),
        ExprKind::Closure(_) => Some(DefId::NONE),
        ExprKind::Local(_) | ExprKind::Field(..) if matches!(x.ty.erase_views().kind(), TyKind::Fn(_) | TyKind::Param(..)) => Some(DefId::NONE),
        ExprKind::FnItem(d, _) => Some(d),
        _ => None,
    })
}

#[derive(Clone, Copy)]
pub enum Callback {
    Closure(ClosureId),
    Function(DefId),
}
#[derive(Default)]
pub struct Callbacks {
    named: Vec<(LocalId, Callback)>,
    given: Vec<(u32, Ty)>,
}
impl Callbacks {
    pub fn named_in(b: &Body, generics: Option<&Generics>) -> Callbacks {
        let implicit = |(g, i): (&GenericParam, u32)| if let GenericKind::Implicit(t) = g.kind && matches!(t.kind(), TyKind::Fn(_)) { Some((i, t)) } else { None };
        let given = generics.map_or(vec![], |g| g.params.iter().zip(0..).filter_map(implicit).collect());
        let mut known = Callbacks { given, named: vec![] };
        for s in &b.stmts.raw {
            if let StmtKind::Let { pat, init, .. } = s.kind
                && init.is_some()
                && let PatKind::Bind { local, .. } = b.pats[pat].kind
                && let Some(f) = written(b, init)
            {
                known.named.push((local, f));
            }
        }
        let is_changed = |l: LocalId| b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Assign { place, .. } if root_local(b, place) == Some(l)));
        known.named.retain(|(l, _)| !is_changed(*l));
        known
    }
    pub fn of(&self, b: &Body, mut e: ExprId) -> Option<Callback> {
        while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
            e = x;
        }
        match b.exprs[e].kind {
            ExprKind::Local(l) => self.named.iter().find(|x| x.0 == l).map(|x| x.1),
            _ => written(b, e),
        }
    }
    pub fn is_one(&self, t: Ty) -> bool {
        matches!(t.erase_views().kind(), TyKind::Fn(_) | TyKind::Closure(..)) || matches!(t.erase_views().kind(), TyKind::Param(k, _) if self.given.iter().any(|x| x.0 == k))
    }
    fn params(&self, t: Ty) -> Option<&'static [(Mode, Ty)]> {
        let t = t.erase_views();
        let written = if let TyKind::Param(k, _) = t.kind() { self.given.iter().find(|x| x.0 == k)?.1 } else { t };
        if let TyKind::Fn(f) = written.kind() { Some(f.params) } else { None }
    }
    pub fn closure(&self, b: &Body, e: ExprId) -> Option<ClosureId> {
        if let Some(Callback::Closure(c)) = self.of(b, e) { Some(c) } else { None }
    }
}
fn written(b: &Body, mut e: ExprId) -> Option<Callback> {
    while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
        e = x;
    }
    match b.exprs[e].kind {
        ExprKind::Closure(c) => Some(Callback::Closure(c)),
        ExprKind::FnItem(d, _) => Some(Callback::Function(d)),
        _ => None,
    }
}


fn declared(p: &Program, d: DefId) -> Option<DefId> {
    let name = p.defs[d].name;
    let methods = match p.impls.get(&p.defs[d].parent)?.of {
        ImplOf::Trait(t) => &p.traits.get(&t.def)?.methods,
        ImplOf::Service(s, _) => &p.services.get(&s)?.methods,
        ImplOf::Inherent => return None,
    };
    methods.iter().find(|m| m.0 == name).map(|m| m.1)
}

#[derive(Default, Clone, Copy, PartialEq, Eq)]
struct Origin {
    lent: u64,
    raw: u64,
}
impl Origin {
    fn all(self) -> u64 {
        self.lent | self.raw
    }
    fn and(self, o: Origin) -> Origin {
        Origin { lent: self.lent | o.lent, raw: self.raw | o.raw }
    }
}

struct Walk<'a> {
    p: &'a Program,
    hands: &'a Hands,
    b: &'a Body,
    named: Callbacks,
    locals: Vec<Origin>,
    changed: bool,
    hand: Hand,
}

fn hand_of(p: &Program, d: DefId, b: &Body, hands: &Hands) -> (Hand, Vec<DefId>) {
    let generics = p.fns.get(&d).map(|s| &s.generics);
    let mut w = Walk { p, hands, b, named: Callbacks::named_in(b, generics), locals: vec![Origin::default(); b.locals.len()], changed: true, hand: Hand::default() };
    let mut memory = SOMEWHERE;
    for (i, l) in b.params.iter().enumerate() {
        let (t, kind) = (b.locals[*l].ty, b.locals[*l].kind);
        if kind == LocalKind::Param(Mode::Move) {
            continue;
        }
        let holds_none = holds_none(t);
        if !holds_none && (is_a_loan(t) || !w.owns_nothing(t, &mut vec![])) {
            memory |= bit(i);
        }
        w.locals[l.0 as usize] = if holds_none { Origin { lent: 0, raw: bit(i) } } else { Origin { lent: bit(i), raw: 0 } };
    }
    let lent_to_closures: Vec<&ClosureParam> = b.closures.raw.iter().flat_map(|c| &c.params).filter(|p| !holds_none(b.locals[p.local].ty)).collect();
    lent_to_closures.iter().for_each(|p| w.lend_to_a_callback(p));
    w.go_until_nothing_changes();
    let is_open = p.defs[d].is_pub || declared(p, d).is_some();
    let params = !(SOMEWHERE | OF_A_CALLBACK);
    let gives = if is_open { w.hand.gives & params } else { w.hand.gives & !OF_A_CALLBACK };
    let copies = gives & memory != 0 && !w.owns_nothing(p.fns[&d].ret, &mut vec![]);
    let mut freed = vec![];
    if (w.hand.frees | w.hand.keeps) & OF_A_CALLBACK != 0 {
        let is_freed = |p: &&&ClosureParam| {
            let mut w = Walk { p: w.p, hands, b, named: Callbacks::named_in(b, generics), locals: vec![Origin::default(); b.locals.len()], changed: true, hand: Hand::default() };
            w.lend_to_a_callback(p);
            w.go_until_nothing_changes();
            (w.hand.frees | w.hand.keeps) & OF_A_CALLBACK != 0
        };
        freed.extend(lent_to_closures.iter().filter(is_freed).map(|p| kind_of(b.locals[p.local].ty)));
    }
    for x in &b.exprs.raw {
        if let ExprKind::FnItem(d, _) = x.kind
            && let Some(hand) = hands.of(d)
        {
            let lent = p.fns[&d].params.iter().zip(0..).filter(|(_, i)| (hand.frees | hand.keeps) & bit(*i) != 0);
            freed.extend(lent.filter(|(x, _)| !holds_none(x.ty)).map(|(x, _)| kind_of(x.ty)));
        }
    }
    (Hand { frees: w.hand.frees & params, keeps: if is_open { 0 } else { w.hand.keeps & params }, gives, copies }, freed)
}

fn kind_of(t: Ty) -> DefId {
    match t.kind() {
        TyKind::View(t) | TyKind::MutRef(t) => kind_of(t),
        TyKind::Adt(d, _) => d,
        _ => DefId::NONE,
    }
}

fn holds_none(t: Ty) -> bool {
    is_number(t) || matches!(t.kind(), TyKind::Ptr(_))
}

fn has_no_room(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Float(_) | TyKind::Tuple([]) | TyKind::Int(IntTy::U8 | IntTy::I8 | IntTy::U16 | IntTy::I16))
}

pub fn is_a_loan(t: Ty) -> bool {
    matches!(t.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Str | TyKind::Slice(_))
}

impl Walk<'_> {
    fn lend_to_a_callback(&mut self, p: &ClosureParam) {
        self.add(p.local, Origin { lent: OF_A_CALLBACK, raw: 0 });
        self.bind(p.pat, Origin { lent: OF_A_CALLBACK, raw: 0 });
    }
    fn go_until_nothing_changes(&mut self) {
        while std::mem::take(&mut self.changed) {
            if self.b.value.0.is_some() {
                let given = self.go(self.b.value.0);
                self.give(given);
            }
        }
    }
    fn ty(&self, e: ExprId) -> Ty {
        self.b.exprs[e].ty
    }
    fn owns_nothing(&self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        match t.kind() {
            _ if is_number(t) || is_a_loan(t) => true,
            TyKind::Tuple(ts) => ts.iter().all(|t| self.owns_nothing(*t, seen)),
            TyKind::Array(x, _) => self.owns_nothing(x, seen),
            TyKind::Adt(d, args) => {
                if seen.contains(&t) {
                    return true;
                }
                seen.push(t);
                seen.len() < 64 && self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| self.owns_nothing(f.ty.subst(args), seen)))
            }
            _ => false,
        }
    }
    fn shows_nothing(&self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        match t.kind() {
            _ if is_number(t) => true,
            TyKind::Tuple(ts) => ts.iter().all(|t| self.shows_nothing(*t, seen)),
            TyKind::Array(x, _) => self.shows_nothing(x, seen),
            TyKind::Adt(d, args) => {
                if seen.contains(&t) {
                    return true;
                }
                seen.push(t);
                let is_a_container = self.hands.containers.contains(&d);
                seen.len() < 64 && args.iter().all(|t| self.shows_nothing(*t, seen)) && (is_a_container || self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| self.shows_nothing(f.ty.subst(args), seen))))
            }
            _ => false,
        }
    }
    fn add(&mut self, l: LocalId, o: Origin) {
        let old = &mut self.locals[l.0 as usize];
        let new = old.and(o);
        self.changed |= *old != new;
        *old = new;
    }
    fn free(&mut self, what: u64) {
        self.changed |= what & !self.hand.frees != 0;
        self.hand.frees |= what;
    }
    fn keep(&mut self, what: u64) {
        self.changed |= what & !self.hand.keeps != 0;
        self.hand.keeps |= what;
    }
    fn give(&mut self, o: Origin) {
        self.changed |= o.raw & !self.hand.gives != 0;
        self.hand.gives |= o.raw;
    }
    fn bind(&mut self, pat: PatId, o: Origin) {
        if pat.is_none() || o == Origin::default() {
            return;
        }
        let mut found = vec![];
        crate::pat::locals_of(self.b, pat, &mut found);
        found.into_iter().for_each(|l| {
            let o = if is_number(self.b.locals[l].ty) { Origin { lent: 0, ..o } } else { o };
            self.add(l, o)
        });
    }
    fn store(&mut self, place: ExprId, value: ExprId, o: Origin) {
        let root = root_local(self.b, place);
        if let Some(l) = root {
            self.add(l, o);
        }
        let at = root.map_or(Origin { lent: u64::MAX, raw: 0 }, |l| self.locals[l.0 as usize]).lent;
        if at == 0 {
            return;
        }
        let own = root.and_then(|l| self.b.params.iter().position(|x| *x == l)).map_or(0, bit);
        self.keep(o.raw & !own);
        if o.raw & SOMEWHERE != 0 && root.is_some() {
            self.keep(at);
        }
        if value.is_some() && is_a_loan(self.ty(value)) {
            self.keep(o.lent & !own);
        }
    }
    fn all_below(&mut self, e: ExprId) -> Origin {
        let (b, mut found) = (self.b, vec![]);
        children(b, e, &mut |x| found.push(x));
        found.into_iter().fold(Origin::default(), |o, x| o.and(self.go(x)))
    }
    fn arms(&mut self, arms: List<Arm>, scrut: Origin) -> Origin {
        let b = self.b;
        let mut all = Origin::default();
        for a in &b.arms[arms] {
            self.bind(a.pat, scrut);
            if a.guard.is_some() {
                self.go(a.guard);
            }
            all = all.and(self.go(a.body));
        }
        all
    }
    fn go(&mut self, e: ExprId) -> Origin {
        if e.is_none() {
            return Origin::default();
        }
        let found = self.found(e);
        let t = self.ty(e);
        match t.kind() {
            _ if has_no_room(t) => Origin::default(),
            _ if is_number(t) => Origin { lent: 0, raw: found.raw },
            TyKind::Ptr(_) if matches!(self.b.exprs[e].kind, ExprKind::Field(..) | ExprKind::Index(..)) => Origin::default(),
            TyKind::Ptr(_) => Origin { lent: 0, raw: found.all() },
            _ if is_a_loan(t) => Origin { lent: found.all(), raw: 0 },
            _ => found,
        }
    }
    fn found(&mut self, e: ExprId) -> Origin {
        use ExprKind::*;
        let b = self.b;
        match b.exprs[e].kind {
            Local(l) => self.locals[l.0 as usize],
            Closure(c) => {
                let c = &b.closures[c];
                for (pat, x) in &c.copies {
                    let o = self.go(*x);
                    self.bind(*pat, o);
                }
                self.go(c.body);
                c.captures.iter().fold(Origin::default(), |o, x| o.and(self.locals[x.local.0 as usize]))
            }
            Block { stmts, tail } => {
                for s in &b.stmts[stmts] {
                    match s.kind {
                        StmtKind::Let { pat, init, els, .. } => {
                            let o = self.go(init);
                            self.bind(pat, o);
                            self.go(els);
                        }
                        StmtKind::Provide { handler, value, .. } => {
                            let o = self.go(value);
                            self.add(handler, o);
                        }
                        _ => {
                            let mut found = vec![];
                            stmt_children(s, &mut |x| found.push(x));
                            found.into_iter().for_each(|x| _ = self.go(x));
                        }
                    }
                }
                self.go(tail)
            }
            If { cond, then, els } => {
                self.go(cond);
                self.go(then).and(self.go(els))
            }
            Match { scrut, arms, .. } => {
                let o = self.go(scrut);
                self.arms(arms, o)
            }
            Catch { value, arms } | CatchResult { value, arms } => {
                let o = self.go(value);
                o.and(self.arms(arms, o))
            }
            Is(x, _, pat) => {
                let o = self.go(x);
                self.bind(pat, o);
                Origin::default()
            }
            For { pat, iter, body, .. } => {
                let o = self.go(iter);
                self.bind(pat, o);
                self.go(body);
                Origin::default()
            }
            Assign { place, value } => {
                let o = self.go(value);
                self.go(place);
                self.store(place, value, o);
                Origin::default()
            }
            Return(x) | Yield(x) => {
                let o = self.go(x);
                self.give(o);
                Origin::default()
            }
            Len(x) | AssignOp { value: x, .. } => {
                self.go(x);
                Origin::default()
            }
            Call { callee, args, .. } => self.call(e, callee, args),
            Intrinsic { op, args, .. } => {
                let given: Vec<Origin> = b.expr_lists[args].iter().map(|x| self.go(*x)).collect();
                self.act(e, op, &given)
            }
            _ => self.all_below(e),
        }
    }
    fn act(&mut self, e: ExprId, op: Intrinsic, args: &[Origin]) -> Origin {
        use Intrinsic::*;
        let t = self.ty(e);
        let all = args.iter().fold(Origin::default(), |o, x| o.and(*x));
        match op {
            Dispose => self.free(all.all()),
            PtrStore | VolatileStore | AtomicStore | AtomicPut | AtomicPublish | AtomicXchg | AtomicReplace => self.keep(args[1..].iter().fold(0, |o, x| o | x.raw)),
            PtrCopy | PtrMove if !self.copies_only_numbers(e) => self.keep(args.get(1).map_or(0, |x| x.raw)),
            PtrLoad if !is_a_loan(t) && !self.owns_nothing(t, &mut vec![]) => return Origin { lent: 0, raw: all.raw | SOMEWHERE },
            _ => {}
        }
        if is_number(t) && op != PtrToInt { Origin::default() } else { all }
    }
    fn copies_only_numbers(&self, e: ExprId) -> bool {
        let first = match self.b.exprs[e].kind {
            ExprKind::Call { args, .. } => self.b.args[args].first().map(|a| a.value),
            ExprKind::Intrinsic { args, .. } => self.b.expr_lists[args].first().copied(),
            _ => None,
        };
        first.is_some_and(|x| matches!(self.ty(x).kind(), TyKind::Ptr(t) if self.owns_nothing(t, &mut vec![])))
    }
    fn lend_to(&mut self, c: ClosureId, all: Origin) {
        for p in &self.b.closures[c].params {
            self.add(p.local, all);
            self.bind(p.pat, all);
        }
    }
    fn call(&mut self, e: ExprId, callee: Callee, args: List<Arg>) -> Origin {
        let b = self.b;
        let args = &b.args[args];
        if let Callee::Value(f) = callee {
            self.go(f);
        }
        let given: Vec<Origin> = args.iter().map(|a| self.go(a.value)).collect();
        if let Callee::Fn { def, .. } = callee
            && let Some(op) = self.p.fns.get(&def).and_then(|s| s.intrinsic)
        {
            return self.act(e, op, &given);
        }
        if let Callee::Service { method, .. } = callee
            && self.hands.alloc == Some(self.p.defs[method].parent)
        {
            given.iter().for_each(|x| self.free(x.raw));
        }
        let mut all = Origin::default();
        for (a, o) in args.iter().zip(&given) {
            if !is_number(self.ty(a.value)) {
                all = all.and(*o);
            }
        }
        if let Callee::Value(f) = callee {
            if let Some(c) = self.named.closure(b, f) {
                self.lend_to(c, all);
            }
            let is_of_the_caller = root_local(b, f).is_some_and(|l| matches!(b.exprs[f].kind, ExprKind::Local(_)) && b.params.contains(&l));
            if !is_of_the_caller && self.hands.may_be_freed_by(&self.named, b, f) {
                self.free(all.all());
            }
        }
        for a in args {
            let mut x = a.value;
            while let ExprKind::Coerce(_, y) = b.exprs[x].kind {
                x = y;
            }
            if let Some(c) = self.named.closure(b, x) {
                self.lend_to(c, all);
                continue;
            }
            if self.named.is_one(self.ty(x)) && self.hands.may_be_freed_by(&self.named, b, x) && !matches!(b.exprs[x].kind, ExprKind::Local(l) if b.params.contains(&l)) {
                self.free(all.all());
            }
            match b.exprs[x].kind {
                _ if a.mode == Mode::Mut && all.raw != 0 => self.store(a.value, ExprId::NONE, Origin { lent: 0, raw: all.raw }),
                _ => {}
            }
        }
        let t = self.ty(e);
        let mut result = match () {
            _ if is_number(t) => Origin::default(),
            _ if matches!(callee, Callee::Value(_)) => Origin { lent: all.all(), raw: 0 },
            _ if self.shows_nothing(t, &mut vec![]) => Origin { lent: 0, raw: all.raw },
            _ => all,
        };
        let hand = if let Callee::Value(f) = callee { self.hands.of_callback(&self.named, b, f) } else { self.hands.at(callee) };
        if args.iter().any(|a| self.hands.of_callback(&self.named, b, a.value).is_some_and(|h| h.frees | h.keeps != 0)) {
            self.free(all.all());
        }
        if let Some(hand) = hand {
            for (i, o) in given.iter().enumerate() {
                if hand.frees & bit(i) != 0 {
                    self.free(o.all());
                }
                if hand.keeps & bit(i) != 0 {
                    self.keep(o.all());
                }
                if hand.gives & bit(i) != 0 {
                    result.raw |= o.all();
                }
            }
            result.raw |= hand.gives & SOMEWHERE;
        }
        result
    }
}
