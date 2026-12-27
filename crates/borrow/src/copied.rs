use crate::calm::called;
use crate::flow::{Flows, source};
use crate::props::Props;
use dream_base::{Diag, FxHashMap, FxHashSet, List, Span, sym};
use dream_sema::resolve::is_copy_in;
use dream_thir::intrinsic::Intrinsic;
use dream_thir::order::children;
use dream_thir::*;

const MOST_CALLS: usize = 400;
const MOST_TYPES: usize = 64;
const SLOTS_OF_A_PARAM: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Root {
    Local(LocalId),
    Elsewhere(Ty),
}

#[derive(Clone, Default)]
struct Change {
    roots: Vec<Root>,
    call: Option<Callee>,
}

struct Names<'a> {
    p: &'a Program,
    flows: &'a Flows<'a>,
    b: &'a Body,
    given: FxHashMap<LocalId, ExprId>,
}

impl<'a> Names<'a> {
    fn new(p: &'a Program, flows: &'a Flows<'a>, b: &'a Body) -> Self {
        let mut given = FxHashMap::default();
        for s in &b.stmts.raw {
            if let StmtKind::Let { pat, init, .. } = s.kind
                && let PatKind::Bind { local, .. } = b.pats[pat].kind
                && init.is_some()
                && !b.locals[local].mutable
            {
                given.insert(local, init);
            }
        }
        Names { p, flows, b, given }
    }
    fn ty(&self, e: ExprId) -> Ty {
        self.b.exprs[e].ty
    }
    fn lenders(&self, callee: Callee, args: List<Arg>, props: &mut Props) -> Vec<ExprId> {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return vec![] };
        let from = self.flows.of(self.p, props, def).result.iter().fold(0, |a, s| a | s);
        let lends = |i: usize| (0..SLOTS_OF_A_PARAM).any(|slot| from & source(i, slot) != 0);
        let exclusive = |a: &Arg| a.mode == Mode::Mut || self.ty(a.value).any(&mut |t| matches!(t.kind(), TyKind::MutRef(_)));
        self.b.args[args].iter().enumerate().filter(|(i, a)| lends(*i) && exclusive(a)).map(|(_, a)| a.value).collect()
    }
    fn roots(&self, e: ExprId, props: &mut Props, out: &mut Vec<Root>) {
        let x = self.b.exprs[e];
        match x.kind {
            ExprKind::Field(a, _) | ExprKind::Index(a, _) | ExprKind::Slice { base: a, .. } | ExprKind::Coerce(_, a) => self.roots(a, props, out),
            ExprKind::Local(l) => match self.given.get(&l) {
                Some(init) if self.b.locals[l].kind == LocalKind::MutBorrow => self.roots(*init, props, out),
                _ => out.push(Root::Local(l)),
            },
            ExprKind::Block { tail, .. } if tail.is_some() => self.roots(tail, props, out),
            ExprKind::If { then, els, .. } => [then, els].into_iter().filter(|x| x.is_some() && self.ty(*x) != Ty::NEVER).for_each(|x| self.roots(x, props, out)),
            ExprKind::Match { arms, .. } => self.b.arms[arms].iter().filter(|a| self.ty(a.body) != Ty::NEVER).for_each(|a| self.roots(a.body, props, out)),
            ExprKind::Call { callee, args, .. } => {
                let lenders = self.lenders(callee, args, props);
                if !lenders.is_empty() {
                    return lenders.into_iter().for_each(|a| self.roots(a, props, out));
                }
                if let TyKind::MutRef(t) = x.ty.kind()
                    && !matches!(callee, Callee::Value(_))
                {
                    out.push(Root::Elsewhere(t));
                }
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad | Intrinsic::RefPlace | Intrinsic::MutSliceFromRaw, args, .. } => {
                if let (TyKind::MutRef(t), Some(at)) = (x.ty.kind(), self.b.expr_lists[args].first()) {
                    self.behind(*at, t, out);
                }
            }
            _ => {}
        }
    }
    fn behind(&self, pointer: ExprId, t: Ty, out: &mut Vec<Root>) {
        let from = out.len();
        self.owners(pointer, &mut vec![], out);
        if out.len() == from {
            out.push(Root::Elsewhere(t));
        }
    }
    fn owners(&self, e: ExprId, seen: &mut Vec<LocalId>, out: &mut Vec<Root>) {
        if let ExprKind::Local(l) = self.b.exprs[e].kind {
            if seen.contains(&l) {
                return;
            }
            seen.push(l);
            match self.given.get(&l) {
                Some(init) => self.owners(*init, seen, out),
                None if !matches!(self.b.locals[l].kind, LocalKind::Param(Mode::Read | Mode::Move)) => out.push(Root::Local(l)),
                None => {}
            }
        }
        children(self.b, e, &mut |x| self.owners(x, seen, out));
    }
    fn homes(&self, e: ExprId, props: &mut Props, seen: &mut Vec<LocalId>, out: &mut Vec<LocalId>) {
        let mut lent = vec![];
        match self.b.exprs[e].kind {
            ExprKind::Local(l) if !seen.contains(&l) => {
                seen.push(l);
                if let Some(init) = self.given.get(&l) {
                    self.homes(*init, props, seen, out);
                }
            }
            ExprKind::Call { args, .. } => self.b.args[args].iter().filter(|a| a.mode == Mode::Mut).for_each(|a| self.roots(a.value, props, &mut lent)),
            ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, args, .. } => self.b.expr_lists[args].iter().for_each(|a| self.roots(*a, props, &mut lent)),
            _ => {}
        }
        out.extend(lent.into_iter().filter_map(|r| if let Root::Local(l) = r { Some(l) } else { None }));
        children(self.b, e, &mut |x| self.homes(x, props, seen, out));
    }
    fn change(&self, e: ExprId, props: &mut Props) -> Change {
        let mut c = Change::default();
        match self.b.exprs[e].kind {
            ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => self.roots(place, props, &mut c.roots),
            ExprKind::Call { callee, args, .. } => {
                let args = &self.b.args[args];
                args.iter().filter(|a| a.mode == Mode::Mut).for_each(|a| self.roots(a.value, props, &mut c.roots));
                c.call = Some(callee).filter(|callee| self.may_change(*callee, args));
            }
            ExprKind::Intrinsic { op, args, .. } if writes(op) => {
                if let Some(at) = self.b.expr_lists[args].first()
                    && let TyKind::Ptr(t) = self.ty(*at).kind()
                {
                    self.behind(*at, t, &mut c.roots);
                }
            }
            _ => {}
        }
        c
    }
    fn may_change(&self, callee: Callee, args: &[Arg]) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return false };
        !self.p.is_std(def)
            || args.iter().any(|a| {
                let mut owners = vec![];
                matches!(self.ty(a.value).kind(), TyKind::Ptr(_)) && {
                    self.owners(a.value, &mut vec![], &mut owners);
                    owners.is_empty()
                }
            })
    }
}

fn writes(op: Intrinsic) -> bool {
    use Intrinsic::*;
    matches!(
        op,
        PtrStore | PtrCopy | PtrMove | PtrSet | VolatileStore | SimdStore | AtomicStore | AtomicPut | AtomicPublish | AtomicTally | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicCas | AtomicChange | AtomicReplace
    )
}

fn holds(p: &Program, whole: Ty, part: Ty) -> bool {
    let mut seen = vec![whole];
    let mut next = 0;
    while next < seen.len() {
        let t = seen[next];
        if t == part {
            return true;
        }
        if seen.len() > MOST_TYPES {
            return false;
        }
        let mut add = |x: Ty| {
            if !seen.contains(&x) {
                seen.push(x);
            }
        };
        match t.kind() {
            TyKind::Array(x, _) | TyKind::Slice(x) | TyKind::Simd(x, _) => add(x),
            TyKind::Tuple(ts) => ts.iter().for_each(|x| add(*x)),
            TyKind::Adt(d, args) => p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).for_each(|f| add(f.ty.subst(args))),
            _ => {}
        }
        next += 1;
    }
    false
}

#[derive(Clone, Copy)]
enum Told {
    Changed { at: Span, read: Span },
    Address(Span),
}

struct Watched {
    copy: CopyAt,
    ty: Ty,
    homes: Vec<LocalId>,
    told: Option<Told>,
}

struct Walk<'a> {
    names: Names<'a>,
    props: &'a mut Props,
    watched: Vec<Watched>,
    changed: Vec<Option<Span>>,
    of: FxHashMap<DefId, Vec<Change>>,
}

type Seen = Vec<Option<Span>>;

impl Walk<'_> {
    fn meets(&self, root: Root, w: &Watched) -> bool {
        match root {
            Root::Local(l) => w.homes.contains(&l),
            Root::Elsewhere(t) => holds(self.names.p, t, w.ty) || holds(self.names.p, w.ty, t),
        }
    }
    fn changes(&mut self, callee: Callee, k: usize) -> bool {
        let p = self.names.p;
        let mut seen = FxHashSet::default();
        let mut work = vec![called(p, callee, &[])];
        while let Some(next) = work.pop() {
            let Some((f, targs)) = next else { continue };
            if seen.len() > MOST_CALLS || !seen.insert((f, targs)) {
                continue;
            }
            if !self.of.contains_key(&f) {
                let found = self.names.flows.bodies.body(f).map_or(vec![], |b| {
                    let names = Names::new(p, self.names.flows, b);
                    b.exprs.ids().map(|e| names.change(e, self.props)).filter(|c| c.call.is_some() || !c.roots.is_empty()).collect()
                });
                self.of.insert(f, found);
            }
            for c in &self.of[&f] {
                if c.roots.iter().any(|r| matches!(r, Root::Elsewhere(t) if self.meets(Root::Elsewhere(t.subst(targs)), &self.watched[k]))) {
                    return true;
                }
                work.extend(c.call.map(|x| called(p, x, targs)));
            }
        }
        false
    }
    fn effect(&mut self, e: ExprId) {
        if self.changed.iter().all(Option::is_some) {
            return;
        }
        let c = self.names.change(e, self.props);
        for k in 0..self.watched.len() {
            if self.changed[k].is_none() && (c.roots.iter().any(|r| self.meets(*r, &self.watched[k])) || c.call.is_some_and(|x| self.changes(x, k))) {
                self.changed[k] = Some(self.names.b.exprs[e].span);
            }
        }
    }
    fn join(&mut self, other: Seen) {
        self.changed.iter_mut().zip(other).for_each(|(a, b)| *a = a.or(b));
    }
    fn ways(&mut self, ways: impl IntoIterator<Item = [ExprId; 2]>, may_pass: bool) {
        let before = self.changed.clone();
        let mut after: Option<Seen> = may_pass.then(|| before.clone());
        for way in ways {
            self.changed.clone_from(&before);
            way.into_iter().filter(|x| x.is_some()).for_each(|x| self.see(x));
            if self.names.ty(way[1]) == Ty::NEVER {
                continue;
            }
            if let Some(o) = after.take() {
                self.join(o);
            }
            after = Some(self.changed.clone());
        }
        self.changed = after.unwrap_or(before);
    }
    fn again(&mut self, all: &[ExprId]) {
        let before = self.changed.clone();
        for _ in 0..2 {
            all.iter().for_each(|x| self.see(*x));
        }
        self.join(before);
    }
    fn address(&mut self, e: ExprId) {
        let b = self.names.b;
        let ExprKind::Intrinsic { op: Intrinsic::AddrOf, args, .. } = b.exprs[e].kind else { return };
        let Some(mut whole) = b.expr_lists[args].first().copied() else { return };
        while let ExprKind::Field(a, _) | ExprKind::Index(a, _) = b.exprs[whole].kind {
            whole = a;
        }
        if let ExprKind::Local(l) = b.exprs[whole].kind
            && let Some(w) = self.watched.iter_mut().find(|w| w.copy.local == l && w.told.is_none())
        {
            w.told = Some(Told::Address(b.exprs[e].span));
        }
    }
    fn see(&mut self, e: ExprId) {
        use ExprKind::*;
        let b = self.names.b;
        match b.exprs[e].kind {
            Local(l) => {
                if let Some(k) = self.watched.iter().position(|w| w.copy.local == l)
                    && let (Some(at), None) = (self.changed[k], self.watched[k].told)
                {
                    self.watched[k].told = Some(Told::Changed { at, read: b.exprs[e].span });
                }
            }
            Assign { place, value } => {
                self.see(value);
                self.see(place);
                self.effect(e);
            }
            Logic(_, x, y) => {
                self.see(x);
                self.ways([[ExprId::NONE, y]], true);
            }
            If { cond, then, els } => {
                self.see(cond);
                if els.is_some() { self.ways([[ExprId::NONE, then], [ExprId::NONE, els]], false) } else { self.ways([[ExprId::NONE, then]], true) }
            }
            Match { scrut: value, arms, .. } => {
                self.see(value);
                self.ways(b.arms[arms].iter().map(|a| [a.guard, a.body]), false);
            }
            Catch { value, arms } | CatchResult { value, arms } => {
                self.see(value);
                self.ways(b.arms[arms].iter().map(|a| [a.guard, a.body]), true);
            }
            ElseFail { value, block } | ElseOption { value, block } | ElseResult { value, block } => {
                self.see(value);
                self.ways([[ExprId::NONE, block]], true);
            }
            Loop { body, .. } => self.again(&[body]),
            While { cond, body, .. } => self.again(&[cond, body]),
            For { iter, body, .. } => {
                self.see(iter);
                self.again(&[body]);
            }
            Closure(c) => {
                b.closures[c].copies.iter().for_each(|x| self.see(x.1));
                self.ways([[ExprId::NONE, b.closures[c].body]], true);
            }
            Block { stmts, tail } => {
                let mut late = vec![];
                for s in &b.stmts[stmts] {
                    self.stmt(s, &mut late);
                }
                if tail.is_some() {
                    self.see(tail);
                }
                late.into_iter().rev().for_each(|x| self.see(x));
            }
            _ => {
                children(b, e, &mut |x| self.see(x));
                self.address(e);
                self.effect(e);
            }
        }
    }
    fn stmt(&mut self, s: &Stmt, late: &mut Vec<ExprId>) {
        match s.kind {
            StmtKind::Let { pat, init, els, .. } => {
                if init.is_some() {
                    self.see(init);
                }
                if els.is_some() {
                    self.ways([[ExprId::NONE, els]], true);
                }
                if let PatKind::Bind { local, .. } = self.names.b.pats[pat].kind
                    && let Some(k) = self.watched.iter().position(|w| w.copy.local == local)
                {
                    self.changed[k] = None;
                }
            }
            StmtKind::Defer(e) => late.push(e),
            StmtKind::Expr(e) | StmtKind::Expect(e) | StmtKind::Assert { cond: e, .. } | StmtKind::Provide { value: e, .. } => self.see(e),
            StmtKind::Ghost(_) | StmtKind::Assume(_) => {}
        }
    }
}

pub fn warn_of_copies(p: &Program, flows: &Flows<'_>, props: &mut Props, def: DefId, b: &Body, diags: &mut Vec<Diag>) {
    if b.copies.is_empty() {
        return;
    }
    let names = Names::new(p, flows, b);
    let mut watched = vec![];
    for c in &b.copies {
        let ty = b.locals[c.local].ty;
        let mut roots = vec![];
        if !is_copy_in(p, p.bounds_of(def), ty) || ty.any(&mut |t| matches!(t.kind(), TyKind::Closure(..) | TyKind::Opaque(..))) {
            continue;
        }
        names.roots(c.from, props, &mut roots);
        if roots.is_empty() {
            continue;
        }
        let mut homes = roots.iter().filter_map(|r| if let Root::Local(l) = r { Some(*l) } else { None }).collect();
        names.homes(c.from, props, &mut vec![], &mut homes);
        watched.push(Watched { copy: *c, ty, homes, told: None });
    }
    if watched.is_empty() || b.value.0.is_none() {
        return;
    }
    let changed = vec![Some(Span::NONE); watched.len()];
    let mut w = Walk { names, props, watched, changed, of: FxHashMap::default() };
    w.see(b.value.0);
    for x in &w.watched {
        let Some(told) = x.told else { continue };
        let name = b.locals[x.copy.local].name;
        let d = Diag::warning("W0528", b.exprs[x.copy.from].span, format!("this gives a place, of which `{name}` is a copy"));
        let d = match told {
            Told::Changed { at, read } => d.label(at, "the place may change here").label(read, format!("and `{name}` still has what was there before")),
            Told::Address(at) => d.label(at, "this is the address of the copy, not of the place"),
        };
        let typed = format!("let {name}: {} = ", p.ty_str(x.ty));
        let d = d.note(format!("`{typed}..` says that a copy is meant; `let {name} = mut ..` names the place itself"));
        diags.push(match x.copy {
            CopyAt { has_name: false, .. } => d,
            CopyAt { uses, uses_at, at, .. } if uses != sym::EMPTY => d.replace(at, typed).replace(uses_at, uses.as_str()),
            CopyAt { at, .. } => d.replace(at, typed),
        });
    }
}
