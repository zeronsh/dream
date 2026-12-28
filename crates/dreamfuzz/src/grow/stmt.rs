use super::chain::Flow;
use super::{Binding, Grow};
use super::expr::{node, read, std};
use super::scope::{Bind, Path, State, Step};
use crate::helpers::helper;
use crate::model::tree::*;
use crate::model::walk::{Uses, departs, has_chains, leaves, root, speaks_of_parts};

fn usize(kind: Kind) -> Expr {
    node(&Ty::USIZE, kind)
}
fn unit(kind: Kind) -> Expr {
    node(&Ty::Unit, kind)
}

impl Grow {
    pub fn stmts(&mut self, out: &mut Vec<Stmt>, n: usize, d: usize) {
        for _ in 0..n {
            if self.f.budget == 0 {
                return;
            }
            self.stmt(out, d);
        }
    }

    pub fn body(&mut self, n: usize, d: usize) -> Block {
        self.scoped(|g| {
            let mut stmts = vec![];
            g.stmts(&mut stmts, n, d);
            Block { stmts, tail: None }
        })
    }

    pub fn departure(&mut self) -> Option<Stmt> {
        if self.f.calm > 0 {
            return None;
        }
        let ret = self.f.ret.clone();
        let returns = self.f.lambdas == 0 && ret.as_ref().is_some_and(|t| self.f.region == 0 || self.p.copies(t) && !self.p.views(t));
        match self.d.below(5) {
            0 | 1 if !self.f.loops.is_empty() => {
                let loops = self.f.loops.clone();
                let (label, gives) = if self.d.chance(40) { self.d.pick(&loops) } else { (None, None) };
                let gives = if label.is_none() { loops.last()?.1.clone() } else { gives };
                Some(match gives {
                    _ if self.d.chance(50) => Stmt::Continue(label),
                    Some(ty) if self.f.region > 0 && (!self.p.copies(&ty) || self.p.views(&ty)) => Stmt::Continue(label),
                    Some(ty) => Stmt::Give(label, self.own(&ty, true, 1)),
                    None => Stmt::Break(label),
                })
            }
            2 if self.f.lambdas == 0 && self.f.yields.is_none() && self.f.region == 0 && self.f.effects.fails.is_some() => {
                let ty = Ty::Named(self.f.effects.fails?, vec![]);
                Some(Stmt::Fail(self.own(&ty, true, 1)))
            }
            _ if self.f.yields.is_some() && self.f.lambdas == 0 => Some(Stmt::Return(None)),
            _ if returns => {
                let ty = ret?;
                if ty == Ty::Unit {
                    return Some(Stmt::Return(None));
                }
                let e = self.own(&ty, true, 1);
                let e = self.outliving(e, &ty);
                Some(Stmt::Return(Some(self.promised(e))))
            }
            _ => None,
        }
    }

    pub fn outliving(&mut self, e: Expr, ty: &Ty) -> Expr {
        if self.mentions_param(ty) && has_chains(&e) {
            return self.simplest(ty, true);
        }
        let lasts = |g: &Self, l: usize| {
            let l = &g.f.locals[l];
            l.block == 0 && !l.writable && !(l.owned && !g.p.copies(&l.ty))
        };
        let is_text = !self.p.parts_all(ty, &|t| *t != Ty::Str);
        let number = |t: &Ty| matches!(t, Ty::Int(_) | Ty::Float | Ty::Single | Ty::Char) && *t != Ty::Int(IntTy::U8);
        let has_numbers = |g: &Self, l: usize| !g.p.parts_all(&g.f.locals[l].ty, &|t| !matches!(t, Ty::Array(x, _) | Ty::Slice(x) | Ty::Vec(x) if number(x)));
        let origins = if self.p.views(ty) || self.mentions_param(ty) { self.origins(&e) } else { vec![] };
        if origins.into_iter().all(|l| lasts(self, l) && !(is_text && has_numbers(self, l))) { e } else { self.simplest(ty, true) }
    }

    fn stmt(&mut self, out: &mut Vec<Stmt>, d: usize) {
        self.f.budget = self.f.budget.saturating_sub(1);
        let d = d.min(3);
        let calm = self.f.calm > 0;
        let made = match self.d.weighted(&[24, 16, 14, 9, 8, 5, 5, 11, 4, 6, 3, 3, 3, 2, if self.f.effects.io { 9 } else { 0 }, 2, 4, 5]) {
            0 => Some(self.let_stmt(d)),
            1 if self.d.chance(12) => self.assign_parts(),
            1 => self.assign(d),
            2 => self.mutate(out, d),
            3 if self.f.effects.out && !calm => Some(Stmt::Print(self.pieces(d.min(2)))),
            4 => Some(self.if_stmt(d)),
            5 if d > 0 => {
                if self.d.chance(40)
                    && let Some(s) = self.match_and_change(d)
                {
                    return out.push(s);
                }
                let (e, origins, binding) = self.taken_or_seen(1);
                let subject = e.ty.clone();
                let arms = self.arms_of(&subject, &origins, binding, &mut |g| g.body(1, d - 1));
                Some(Stmt::Expr(unit(Kind::Match(Box::new(e), arms))))
            }
            6 if d > 0 => self.while_stmt(out, d),
            7 if d > 0 => self.for_stmt(d),
            8 if d > 0 && !calm => Some(self.scope_stmt(d)),
            9 => self.call_stmt(d),
            10 => self.let_else(d),
            11 => {
                let effects = std::mem::take(&mut self.f.effects);
                let provided = std::mem::take(&mut self.f.provided);
                let e = self.calmly(|g| g.condition(1));
                (self.f.effects, self.f.provided) = (effects, provided);
                if !speaks_of_parts(&e) {
                    return out.push(Stmt::Assert(e));
                }
                let l = self.declare(&Ty::Bool, Bind::Let, vec![]);
                out.push(Stmt::Let { pat: Pat::Bind(l), ty: None, init: e, mutable: false, otherwise: None });
                Some(Stmt::Assert(node(&Ty::Bool, Kind::Local(l))))
            }
            12 if !calm => self.each(d.min(1)).map(Stmt::Expr),
            13 => self.revive(),
            14 if self.d.chance(60) => Some(Stmt::Pause),
            15 => self.kernel(out),
            16 => self.refill(out, d.min(2)),
            17 => self.changed_copy(out),
            14 => {
                let one = |g: &mut Self| Some(g.any_ty(1, false)).filter(|t| g.heapless(t));
                let (a, b) = (one(self), one(self));
                let ty = match (a, b) {
                    (Some(a), Some(b)) if !self.f.effects.alloc || self.d.chance(50) => Some(Ty::Tuple(vec![a, b])),
                    (Some(a), _) if self.f.effects.alloc => Some(a.vec()),
                    _ => None,
                };
                ty.and_then(|ty| self.tasks(&ty, true, d.min(2)).map(|e| (ty, e))).map(|(ty, init)| {
                    let l = self.declare(&ty, Bind::Var, vec![]);
                    Stmt::Let { pat: Pat::Bind(l), ty: Some(ty), init, mutable: true, otherwise: None }
                })
            }
            _ => None,
        };
        out.extend(made);
    }

    pub fn let_stmt(&mut self, d: usize) -> Stmt {
        if self.d.chance(12) {
            let ty = Ty::Tuple(vec![self.any_ty(1, true), self.any_ty(1, false)]);
            let init = self.own(&ty, false, d);
            let origins = if self.p.views(&ty) { self.origins(&init) } else { vec![] };
            let Ty::Tuple(ts) = &ty else { unreachable!() };
            let ps = ts.iter().map(|t| self.pattern(t, &origins, false, 1).0).collect();
            return Stmt::Let { pat: Pat::Tuple(ps), ty: None, init, mutable: false, otherwise: None };
        }
        let ty = self.any_ty(2, true);
        self.let_of(&ty, d)
    }
    pub fn let_of(&mut self, ty: &Ty, d: usize) -> Stmt {
        let annotated = self.d.chance(45) || matches!(ty, Ty::Slice(_) | Ty::Map(..));
        let init = if let Ty::Slice(item) = ty { self.kept_slice(ty, item) } else { self.own(ty, annotated, d) };
        let origins = if self.p.views(ty) { self.origins(&init) } else { vec![] };
        let mutable = !matches!(ty, Ty::Slice(_)) && self.d.chance(65);
        let l = self.declare(ty, if mutable { Bind::Var } else { Bind::Let }, origins);
        Stmt::Let { pat: Pat::Bind(l), ty: annotated.then(|| ty.clone()), init, mutable, otherwise: None }
    }
    fn kept_slice(&mut self, ty: &Ty, item: &Ty) -> Expr {
        let places = self.paths(false, &|t| matches!(t, Ty::Vec(x) | Ty::Slice(x) | Ty::Array(x, _) if **x == *item));
        let Some(p) = self.d.maybe(&places) else { return self.simplest(ty, true) };
        let base = self.place(&p);
        self.part_of(base, ty)
    }

    fn let_else(&mut self, d: usize) -> Option<Stmt> {
        let leave = self.scoped(|g| g.departure())?;
        let (e, origins, _) = self.subject(d.min(1));
        if let Stmt::Return(Some(x)) | Stmt::Fail(x) | Stmt::Give(_, x) = &leave
            && Uses::of(x).named.iter().any(|l| Uses::of(&e).takes(*l) || self.f.locals.get(*l).is_some_and(|x| x.state == State::Stale))
        {
            return None;
        }
        let subject = e.ty.clone();
        let visible = self.f.visible.len();
        let (pat, full) = self.pattern(&subject, &origins, true, 2);
        if full {
            if !self.p.copies(&subject) {
                self.f.visible.truncate(visible);
                return None;
            }
            return Some(Stmt::Let { pat, ty: None, init: e, mutable: false, otherwise: None });
        }
        Some(Stmt::Let { pat, ty: None, init: e, mutable: false, otherwise: Some(Block { stmts: vec![leave], tail: None }) })
    }

    fn is_replaceable(&self, l: usize) -> bool {
        let l = &self.f.locals[l];
        l.writable && l.hidden == 0 && l.frozen == 0 && l.block == self.f.block && l.turn == self.f.turn && l.region == self.f.region && !self.p.views(&l.ty)
    }
    fn revive(&mut self) -> Option<Stmt> {
        let gone: Vec<usize> = self.f.visible.iter().copied().filter(|l| self.f.locals[*l].state == State::Moved && self.is_replaceable(*l)).collect();
        let l = self.d.maybe(&gone)?;
        Some(self.fill(l))
    }
    fn refill(&mut self, out: &mut Vec<Stmt>, d: usize) -> Option<Stmt> {
        let full: Vec<usize> = self.f.visible.iter().copied().filter(|l| self.movable(*l) && self.is_replaceable(*l)).collect();
        let l = self.d.maybe(&full)?;
        let init = self.taken(l);
        let ty = init.ty.clone();
        let mutable = self.d.chance(50);
        let pat = if !mutable && self.d.chance(50) { self.pattern(&ty, &[], false, 2).0 } else { Pat::Bind(self.declare(&ty, if mutable { Bind::Var } else { Bind::Let }, vec![])) };
        let mutable = mutable && matches!(pat, Pat::Bind(_));
        out.push(Stmt::Let { pat, ty: None, init, mutable, otherwise: None });
        for _ in 0..self.d.below(3) {
            self.stmt(out, d.saturating_sub(1));
        }
        (self.f.locals[l].state == State::Moved && self.is_replaceable(l)).then(|| self.fill(l))
    }
    fn fill(&mut self, l: usize) -> Stmt {
        let ty = self.f.locals[l].ty.clone();
        self.changed(l);
        let value = self.own(&ty, true, 1);
        self.f.locals[l].state = State::Live;
        Stmt::Assign { place: node(&ty, Kind::Local(l)), op: None, value }
    }

    fn match_and_change(&mut self, d: usize) -> Option<Stmt> {
        let wanted = |t: &Ty| matches!(t, Ty::Option(_) | Ty::Result(..) | Ty::Named(..) | Ty::Tuple(_) | Ty::Array(..) | Ty::Int(_)) && !matches!(t, Ty::Named(id, _) if *id >= super::scope::HANDLER_STATE) && !self.p.views(t);
        let places = self.paths(true, &wanted);
        let rich: Vec<_> = places.iter().filter(|p| matches!(p.ty, Ty::Option(_) | Ty::Result(..) | Ty::Named(..))).cloned().collect();
        let p = if !rich.is_empty() && self.d.chance(80) { self.d.maybe(&rich)? } else { self.d.maybe(&places)? };
        let e = self.calmly(|g| g.place(&p));
        let subject = e.ty.clone();
        self.changed(p.root);
        self.f.locals[p.root].hidden += 1;
        let arms = self.arms_of(&subject, &[], Binding::Changes, &mut |g| {
            let block = g.f.block;
            g.scoped(|g| {
                let mut stmts = vec![];
                let bound = |g: &Self, l: usize| g.f.locals[l].block == block;
                if g.d.chance(70) {
                    stmts.extend(g.assign_among(1, &bound));
                }
                let n = g.d.between(1, 2);
                g.stmts(&mut stmts, n, d - 1);
                Block { stmts, tail: None }
            })
        });
        self.f.locals[p.root].hidden -= 1;
        Some(Stmt::Expr(unit(Kind::MatchMut(Box::new(e), arms))))
    }
    fn assign_parts(&mut self) -> Option<Stmt> {
        let mut all = self.paths(true, &|t| !self.p.views(t) && !matches!(t, Ty::Slice(_) | Ty::Param(_)) && self.heapless(t));
        all.retain(|p| p.root != 0 && p.steps.iter().all(|s| matches!(s, Step::Field(_))) && !self.mentions_param(&p.ty));
        let mut parts: Vec<Path> = vec![];
        while parts.len() < 3
            && let Some(p) = self.d.maybe(&all)
        {
            all.retain(|q| q.root != p.root);
            if parts.len() == 1 && self.d.chance(60) && self.p.copies(&parts[0].ty) {
                all.retain(|q| q.ty == parts[0].ty);
            }
            parts.push(p);
        }
        if parts.len() < 2 {
            return None;
        }
        let tys: Vec<Ty> = parts.iter().map(|p| p.ty.clone()).collect();
        let places: Vec<Expr> = parts.iter().map(|p| self.place(p)).collect();
        let turned = tys.iter().all(|t| *t == tys[0]) && self.p.copies(&tys[0]) && self.d.chance(60);
        let values = if turned { places.iter().cycle().skip(1).take(places.len()).cloned().collect() } else { tys.iter().map(|t| self.own(t, true, 1)).collect() };
        let value = node(&Ty::Tuple(tys), Kind::Tuple(values));
        let used = Uses::of(&value);
        let spoils = |p: &Path| parts.iter().any(|q| self.f.locals[q.root].origins.contains(&p.root));
        if parts.iter().any(|p| used.takes(p.root) || !self.changeable(p.root) || spoils(p)) {
            return None;
        }
        parts.iter().for_each(|p| self.changed(p.root));
        Some(Stmt::AssignParts(places, value))
    }
    fn assign(&mut self, d: usize) -> Option<Stmt> {
        self.assign_among(d, &|_, _| true)
    }
    fn assign_among(&mut self, d: usize, among: &dyn Fn(&Self, usize) -> bool) -> Option<Stmt> {
        let mut places = self.paths(true, &|t| !matches!(t, Ty::Slice(_) | Ty::Param(_)) && self.heapless(t));
        places.retain(|p| among(self, p.root));
        let whole = self.d.chance(50);
        let places: Vec<_> = places.into_iter().filter(|p| !whole || p.steps.is_empty() || p.root == 0).collect();
        let p = self.d.maybe(&places)?;
        let place = self.calmly(|g| g.place(&p));
        let ty = p.ty.clone();
        let op = match &ty {
            Ty::Int(_) if self.d.chance(65) => Some(self.d.pick(&[BinOp::Add, BinOp::WrapAdd, BinOp::WrapMul, BinOp::Xor, BinOp::Sub, BinOp::WrapSub, BinOp::Or, BinOp::And, BinOp::Mul, BinOp::Rem])),
            Ty::Float | Ty::Single if self.d.chance(60) => Some(self.d.pick(&[BinOp::Add, BinOp::Mul, BinOp::Sub])),
            _ => None,
        };
        let mut value = self.own(&ty, true, d);
        let callers = !self.f.locals.get(p.root).is_some_and(|l| l.owned) && !self.f.bounds.is_empty() && (!self.p.copies(&ty) || self.mentions_param(&ty) && (has_chains(&value) || self.names_views(&value)));
        if callers || self.p.views(&ty) && (!self.origins(&value).is_empty() || Uses::has_temporaries(&value)) {
            value = self.simplest(&ty, true);
        }
        let used = Uses::of(&value);
        if used.takes(p.root) || Uses::of(&place).named.iter().any(|l| used.takes(*l)) || !self.changeable(p.root) && p.root != 0 {
            return None;
        }
        self.changed(p.root);
        Some(Stmt::Assign { place, op, value })
    }

    fn names_views(&self, e: &Expr) -> bool {
        Uses::of(e).named.iter().any(|l| self.f.locals.get(*l).is_some_and(|l| !l.origins.is_empty()))
    }
    fn changed_copy(&mut self, out: &mut Vec<Stmt>) -> Option<Stmt> {
        let places = self.paths(false, &|t| matches!(t, Ty::Array(..) | Ty::Tuple(_) | Ty::Named(..)) && self.p.copies(t) && !self.p.views(t) && self.heapless(t));
        let from = self.d.maybe(&places)?;
        let l = self.copy_and_change(out, &from);
        let shown = self.f.effects.out && self.f.calm == 0 && self.p.shown(&from.ty);
        let pieces = |g: &mut Self| vec![Piece::Show(g.place(&from), Spec::Debug), Piece::Lit(" ".into()), Piece::Show(node(&from.ty, Kind::Local(l)), Spec::Debug)];
        shown.then(|| Stmt::Print(pieces(self)))
    }
    pub fn changed_copy_of(&mut self, out: &mut Vec<Stmt>, root: usize) -> usize {
        let from = Path { root, steps: vec![], ty: self.f.locals[root].ty.clone() };
        self.copy_and_change(out, &from)
    }
    fn copy_and_change(&mut self, out: &mut Vec<Stmt>, from: &Path) -> usize {
        let init = self.calmly(|g| g.place(from));
        self.keep_and_change(out, init, vec![])
    }
    pub fn take_and_change(&mut self, out: &mut Vec<Stmt>, root: usize) -> usize {
        let origins = self.f.locals[root].origins.clone();
        let init = self.taken(root);
        self.keep_and_change(out, init, origins)
    }
    fn keep_and_change(&mut self, out: &mut Vec<Stmt>, init: Expr, origins: Vec<usize>) -> usize {
        let l = self.declare(&init.ty, Bind::Var, origins);
        out.push(Stmt::Let { pat: Pat::Bind(l), ty: None, init, mutable: true, otherwise: None });
        for _ in 0..1 + self.d.below(3) {
            let parts: Vec<Path> = self.paths(true, &|t| self.heapless(t) && !matches!(t, Ty::Slice(_))).into_iter().filter(|p| p.root == l).collect();
            let Some(part) = self.d.maybe(&parts) else { break };
            let place = self.calmly(|g| g.place(&part));
            let named = Uses::of(&place).named;
            let value = self.frozen(&named, |g| g.leaf(&part.ty, true));
            out.push(Stmt::Assign { place, op: None, value });
        }
        l
    }

    fn mutate(&mut self, out: &mut Vec<Stmt>, d: usize) -> Option<Stmt> {
        let places = self.paths(true, &|t| matches!(t, Ty::Vec(_) | Ty::Text | Ty::Map(..) | Ty::Array(..)));
        let p = self.d.maybe(&places)?;
        let e = self.calmly(|g| g.place(&p));
        let origins = self.f.locals.get(p.root).map_or(vec![], |l| l.origins.clone());
        let made = self.frozen(&origins, |g| g.without(&[p.root], |g| g.mutation(out, &e, d)));
        self.changed(p.root);
        made
    }

    fn small_index(&mut self, out: &mut Vec<Stmt>) -> Expr {
        let init = self.calmly(|g| g.own(&Ty::USIZE, true, 1));
        let init = usize(Kind::Binary(BinOp::And, Box::new(init), Box::new(usize(Kind::Int(7, false)))));
        let l = self.declare(&Ty::USIZE, Bind::Let, vec![]);
        out.push(Stmt::Let { pat: Pat::Bind(l), ty: Some(Ty::USIZE), init, mutable: false, otherwise: None });
        usize(Kind::Local(l))
    }

    fn mutation(&mut self, out: &mut Vec<Stmt>, e: &Expr, d: usize) -> Option<Stmt> {
        let alloc = self.f.effects.alloc;
        let on = |f: Std, ty: &Ty, more: Vec<Expr>| {
            let mut args = vec![Arg::Mut(e.clone())];
            let kept = !matches!(f, Std::MapRemove);
            args.extend(more.into_iter().map(|e| if kept { Arg::Move(e) } else { read(e) }));
            std(f, ty, args)
        };
        let plain = |e: Expr| Some(Stmt::Expr(e));
        let guarded = |conds: Vec<(Expr, bool)>, e2: Expr| {
            let len = || Box::new(usize(Kind::Std(Std::Len, vec![Arg::Read(e.clone())])));
            let mut all = conds.into_iter().map(|(i, touching)| node(&Ty::Bool, Kind::Binary(if touching { BinOp::Le } else { BinOp::Lt }, Box::new(i), len())));
            let first = all.next().expect("a guard");
            let cond = all.fold(first, |a, b| node(&Ty::Bool, Kind::Binary(BinOp::Both, Box::new(a), Box::new(b))));
            Some(Stmt::Expr(unit(Kind::If(Box::new(cond), Block { stmts: vec![Stmt::Expr(e2)], tail: None }, None))))
        };
        match &e.ty {
            Ty::Text if alloc => match self.d.below(6) {
                0 => plain(on(Std::PushChar, &Ty::Unit, vec![self.leaf(&Ty::Char, true)])),
                1 => plain(on(Std::PopChar, &Ty::Char.option(), vec![])),
                2 => plain(on(Std::TextClear, &Ty::Unit, vec![])),
                3 => {
                    let s = unit_text(self.pieces(d.min(1)));
                    plain(on(Std::PushStr, &Ty::Unit, vec![s]))
                }
                _ => {
                    let s = self.read(&Ty::Str, true, d.min(1));
                    plain(on(Std::PushStr, &Ty::Unit, vec![s]))
                }
            },
            Ty::Map(k, v_ty) if alloc => {
                let key = self.own(k, true, 1);
                if self.d.chance(70) {
                    let v = self.own(v_ty, true, d.min(1));
                    if (Uses::of(&v).takes_any(&key)) || Uses::of(&key).takes_any(&v) {
                        return None;
                    }
                    return plain(on(Std::MapInsert, &(**v_ty).clone().option(), vec![key, v]));
                }
                let key = self.seen(key);
                plain(on(Std::MapRemove, &(**v_ty).clone().option(), vec![key]))
            }
            Ty::Vec(t) | Ty::Array(t, _) => {
                let vec = matches!(e.ty, Ty::Vec(_));
                let copies = self.p.copies(t);
                let still = !self.p.views(t);
                match self.d.below(14) {
                    0..=3 if vec && alloc && still => {
                        let x = self.own(t, true, d.min(2));
                        plain(on(Std::VecPush, &Ty::Unit, vec![x]))
                    }
                    4 if vec && alloc && still => {
                        let x = self.own(t, true, 1);
                        let i = self.small_index(out);
                        guarded(vec![(i.clone(), true)], on(Std::VecInsert, &Ty::Unit, vec![i, x]))
                    }
                    5 if vec => {
                        let i = self.small_index(out);
                        let f = self.d.pick(&[Std::VecRemove, Std::VecSwapRemove]);
                        guarded(vec![(i.clone(), false)], on(f, t, vec![i]))
                    }
                    6 if vec && alloc && self.d.chance(20) => {
                        let n = self.small_index(out);
                        plain(on(Std::VecReserve, &Ty::Unit, vec![n]))
                    }
                    6 if vec => {
                        let f = self.d.pick(&[Std::VecPop, Std::VecClear, Std::VecTruncate]);
                        let more = if f == Std::VecTruncate { vec![self.calmly(|g| g.own(&Ty::USIZE, true, 1))] } else { vec![] };
                        plain(on(f, &if f == Std::VecPop { (**t).clone().option() } else { Ty::Unit }, more))
                    }
                    7 if vec && alloc && copies && still => {
                        let s = self.calmly(|g| g.slice(&Ty::Slice(t.clone()), 1));
                        plain(on(Std::VecExtend, &Ty::Unit, vec![s]))
                    }
                    8 if vec && copies && self.p.ordered(t) => plain(on(Std::VecDedup, &Ty::Unit, vec![])),
                    9 if self.p.ordered(t) && copies => plain(on(Std::Sort, &Ty::Unit, vec![])),
                    10 => plain(on(Std::Reverse, &Ty::Unit, vec![])),
                    11 if copies && still => {
                        let x = self.own(t, true, 1);
                        plain(on(Std::Fill, &Ty::Unit, vec![x]))
                    }
                    12 => {
                        let i = self.small_index(out);
                        guarded(vec![(i.clone(), true)], on(Std::RotateLeft, &Ty::Unit, vec![i]))
                    }
                    _ => {
                        let i = self.small_index(out);
                        let j = self.small_index(out);
                        guarded(vec![(i.clone(), false), (j.clone(), false)], on(Std::Swap, &Ty::Unit, vec![i, j]))
                    }
                }
            }
            _ => None,
        }
    }

    pub fn then(&mut self, n: usize, d: usize) -> Block {
        let mut b = self.body(n, d);
        if self.d.chance(15)
            && let Some(s) = self.scoped(|g| g.departure())
        {
            b.stmts.push(s);
        }
        b
    }

    fn if_stmt(&mut self, d: usize) -> Stmt {
        let below = d.saturating_sub(1);
        let (c, a) = self.scoped(|g| {
            if g.d.chance(8) {
                let flow = g.calmly(|g| g.flow(None, 1));
                let uses = Uses::of_chain(&flow.chain);
                if uses.changed.is_empty() && !Uses::tangled_chain(&flow.chain, None) && !Uses::chain_has_temporaries(&flow.chain) {
                    let n = g.d.between(0, 3);
                    let items: Vec<Pat> = (0..n).map(|_| g.pattern(&flow.item, &flow.origins, true, 1).0).collect();
                    let c = node(&Ty::Bool, Kind::Items(Box::new(flow.chain), items));
                    return (c, g.then(2, below));
                }
            }
            if g.d.chance(35) {
                let (e, origins, _) = g.subject(1);
                let subject = e.ty.clone();
                let (pat, _) = g.pattern(&subject, &origins, true, 2);
                let mut c = node(&Ty::Bool, Kind::Is(Box::new(e), pat));
                if g.d.chance(35) {
                    let more = g.calmly(|g| g.condition(1));
                    c = node(&Ty::Bool, Kind::Binary(BinOp::Both, Box::new(c), Box::new(more)));
                }
                (c, g.then(2, below))
            } else {
                (g.condition(d.min(2)), g.then(2, below))
            }
        });
        let mut b = if self.d.chance(45) { Some(self.then(1, below)) } else { None };
        if leaves(&a) && let Some(b) = &mut b {
            b.stmts.retain(|s| !departs(s));
        }
        Stmt::Expr(unit(Kind::If(Box::new(c), a, b)))
    }

    pub fn looped<T>(&mut self, gives: Option<&Ty>, run: impl FnOnce(&mut Self, Option<usize>) -> T) -> T {
        let label = if self.d.chance(35) {
            self.labels += 1;
            Some(self.labels)
        } else {
            None
        };
        self.f.loops.push((label, gives.cloned()));
        let r = self.turning(|g| run(g, label));
        self.f.loops.pop();
        r
    }

    fn while_stmt(&mut self, out: &mut Vec<Stmt>, d: usize) -> Option<Stmt> {
        if self.d.chance(30) {
            let stacks = self.paths(true, &|t| matches!(t, Ty::Vec(t) if self.p.copies(t)));
            if let Some(p) = self.d.maybe(&stacks) {
                let e = self.calmly(|g| g.place(&p));
                let Ty::Vec(t) = e.ty.clone() else { unreachable!() };
                self.changed(p.root);
                self.f.locals[p.root].hidden += 1;
                let s = self.looped(None, |g, label| {
                    g.scoped(|g| {
                        let pat = Pat::Some(Box::new(g.pattern(&t, &[], false, 1).0));
                        let pop = std(Std::VecPop, &t.clone().option(), vec![Arg::Mut(e)]);
                        let cond = node(&Ty::Bool, Kind::Is(Box::new(pop), pat));
                        Stmt::While { cond, body: g.then(2, d - 1), label }
                    })
                });
                self.f.locals[p.root].hidden -= 1;
                return Some(s);
            }
        }
        let ty = self.int_ty();
        let start = self.d.between(1, 9) as i128;
        let l = self.declare(&ty, Bind::Var, vec![]);
        out.push(Stmt::Let { pat: Pat::Bind(l), ty: None, init: node(&ty, Kind::Int(start, true)), mutable: true, otherwise: None });
        let local = node(&ty, Kind::Local(l));
        let number = |x| Box::new(node(&ty, Kind::Int(x, false)));
        let step = Stmt::Assign { place: local.clone(), op: Some(BinOp::Sub), value: *number(1) };
        self.f.locals[l].frozen += 1;
        let s = self.looped(None, |g, label| {
            if g.d.chance(60) {
                let mut cond = node(&Ty::Bool, Kind::Binary(BinOp::Gt, Box::new(local), number(0)));
                if g.d.chance(30) {
                    let more = g.calmly(|g| g.condition(1));
                    cond = node(&Ty::Bool, Kind::Binary(BinOp::Both, Box::new(cond), Box::new(more)));
                }
                let mut body = g.then(2, d - 1);
                body.stmts.insert(0, step);
                Stmt::While { cond, body, label }
            } else {
                let cond = node(&Ty::Bool, Kind::Binary(BinOp::Eq, Box::new(local), number(0)));
                let leave = Block { stmts: vec![Stmt::Break(None)], tail: None };
                let mut body = g.then(2, d - 1);
                body.stmts.insert(0, step);
                body.stmts.insert(0, Stmt::Expr(unit(Kind::If(Box::new(cond), leave, None))));
                Stmt::Loop { body, label }
            }
        });
        self.f.locals[l].frozen -= 1;
        Some(s)
    }

    fn for_stmt(&mut self, d: usize) -> Option<Stmt> {
        let n = self.d.between(1, 3);
        match self.d.below(6) {
            0 | 1 => {
                let (ty, a, b, inclusive) = self.range();
                Some(self.looped(None, |g, label| {
                    g.scoped(|g| {
                        let pat = if g.d.chance(10) { Pat::Wild } else { Pat::Bind(g.declare(&ty, Bind::View, vec![])) };
                        Stmt::For { pat, over: Over::Range(a, b, inclusive), body: g.then(n, d - 1), label }
                    })
                }))
            }
            2 | 3 => {
                let places = self.paths(false, &|t| matches!(t, Ty::Vec(_) | Ty::Slice(_) | Ty::Array(..)));
                let p = self.d.maybe(&places)?;
                let e = self.place(&p);
                let (Ty::Vec(t) | Ty::Slice(t) | Ty::Array(t, _)) = e.ty.clone() else { unreachable!() };
                let origins = self.origins(&e);
                self.frozen(&origins.clone(), |g| {
                    Some(g.looped(None, |g, label| {
                        g.scoped(|g| {
                            let pat = g.pattern(&t, &origins, false, 1).0;
                            Stmt::For { pat, over: Over::Elements(e), body: g.then(n, d - 1), label }
                        })
                    }))
                })
            }
            4 => {
                let places = self.paths(true, &|t| matches!(t, Ty::Vec(t) | Ty::Array(t, _) if !self.p.views(t)));
                let p = self.d.maybe(&places)?;
                let e = self.calmly(|g| g.place(&p));
                let (Ty::Vec(t) | Ty::Array(t, _)) = e.ty.clone() else { unreachable!() };
                self.changed(p.root);
                self.f.locals[p.root].hidden += 1;
                let s = self.looped(None, |g, label| {
                    g.scoped(|g| {
                        let l = g.declare(&t, Bind::Var, vec![]);
                        g.f.locals[l].owned = g.p.copies(&t);
                        Stmt::For { pat: Pat::Bind(l), over: Over::Exclusive(e), body: g.then(n, d - 1), label }
                    })
                });
                self.f.locals[p.root].hidden -= 1;
                Some(s)
            }
            _ => {
                let flow = self.flow(None, d - 1);
                self.for_flow(flow, n, d)
            }
        }
    }

    pub fn run_through(&mut self, f: usize) -> Option<Stmt> {
        let flow = self.run_of(f)?;
        let flow = self.flow_from(flow, None, 1);
        self.f.budget += 10;
        self.for_flow(flow, 2, 2)
    }

    fn for_flow(&mut self, flow: Flow, n: usize, d: usize) -> Option<Stmt> {
        let uses = Uses::of_chain(&flow.chain);
        let mut held = uses.named;
        held.retain(|l| *l < self.f.locals.len());
        if !uses.changed.is_empty() || Uses::tangled_chain(&flow.chain, None) {
            return None;
        }
        self.frozen(&held, |g| {
            Some(g.looped(None, |g, label| {
                g.scoped(|g| {
                    let pat = g.pattern(&flow.item, &flow.origins, false, 1).0;
                    let over = if g.d.chance(30) && !Uses::chain_has_temporaries(&flow.chain) { Over::Stepped(flow.chain) } else { Over::Chain(flow.chain) };
                    Stmt::For { pat, over, body: g.then(n, d - 1), label }
                })
            }))
        })
    }

    pub fn memory(&mut self) -> Stmt {
        Stmt::ProvideMemory(self.d.pick(&[Memory::Arena(64), Memory::Arena(256), Memory::Arena(4096), Memory::Growing, Memory::Heap, Memory::Heap, Memory::Heap, Memory::SharedHeap, Memory::Shared]))
    }

    fn scope_stmt(&mut self, d: usize) -> Stmt {
        let n = self.d.between(1, 3);
        Stmt::Scope(self.scoped(|g| {
            let mut stmts = vec![];
            match g.d.below(3) {
                0 if g.f.effects.alloc && g.f.yields.is_none() => {
                    stmts.push(g.memory());
                    g.f.region += 1;
                }
                1 => stmts.extend(g.defer()),
                _ => stmts.extend(g.provide(d)),
            }
            g.stmts(&mut stmts, n, d - 1);
            Block { stmts, tail: None }
        }))
    }

    pub fn defer(&mut self) -> Option<Stmt> {
        if self.f.yields.is_some() && !self.f.effects.out {
            return None;
        }
        let inside = if self.f.effects.out && (self.f.yields.is_some() || self.d.chance(60)) {
            Stmt::Print(self.calmly(|g| g.pieces(0)))
        } else {
            let places: Vec<_> = self.paths(true, &|t| matches!(t, Ty::Int(_))).into_iter().filter(|p| p.steps.is_empty()).collect();
            let p = self.d.maybe(&places)?;
            let place = self.place(&p);
            let value = self.calmly(|g| g.leaf(&p.ty, true));
            Stmt::Assign { place, op: Some(self.d.pick(&[BinOp::WrapAdd, BinOp::Xor, BinOp::WrapMul])), value }
        };
        let e = unit(Kind::Block(Block { stmts: vec![inside], tail: None }));
        let uses = Uses::of(&e);
        let locals = self.f.locals.len();
        for l in self.origins_of(&uses).into_iter().filter(|l| *l < locals && !uses.changed.contains(l)) {
            self.hold_frozen(l);
        }
        for l in &uses.changed {
            self.changed(*l);
            self.hold_hidden(*l);
        }
        Some(Stmt::Defer(e))
    }

    pub fn provide(&mut self, d: usize) -> Option<Stmt> {
        if self.f.yields.is_some() {
            return None;
        }
        let ready: Vec<usize> = (0..self.p.handlers.len()).filter(|h| self.allowed(&self.handler_effects[*h])).collect();
        let handler = self.d.maybe(&ready)?;
        self.provide_with(handler, None, d)
    }

    pub fn provide_with(&mut self, handler: usize, lent: Option<usize>, d: usize) -> Option<Stmt> {
        let (fields, borrows, of) = {
            let h = &self.p.handlers[handler];
            (h.fields.clone(), h.borrows.clone(), h.of)
        };
        let mut chosen = None;
        if let Some(ty) = &borrows {
            let certain = |p: &Path| (p.root != 0 || self.f.state.is_none()) && !p.steps.iter().any(|s| matches!(s, Step::Element));
            let all: Vec<_> = self.paths(true, &|t| t == ty).into_iter().filter(certain).filter(|p| lent.is_none_or(|l| p.root == l)).collect();
            let p = self.d.maybe(&all)?;
            chosen = Some(self.calmly(|g| g.place(&p)));
            self.f.locals[p.root].hidden += 1;
        }
        let fields: Vec<Expr> = fields.iter().map(|t| self.own(t, true, d.min(1))).collect();
        if let Some(l) = chosen.as_ref().and_then(root) {
            self.f.locals[l].hidden -= 1;
            let seen = &self.f.locals[l].origins;
            if fields.iter().map(Uses::of).any(|u| u.named.contains(&l) || seen.iter().any(|o| u.takes(*o))) {
                return None;
            }
            self.changed(l);
            self.hold_hidden(l);
        }
        self.f.provided.push(of);
        Some(Stmt::Provide { handler, fields, borrowed: chosen })
    }

    fn call_stmt(&mut self, d: usize) -> Option<Stmt> {
        let mut tys: Vec<Ty> = vec![];
        for f in &self.p.functions[..self.f.functions] {
            if !f.yields && f.generics.is_empty() {
                tys.push(f.ret.clone());
            }
        }
        for s in self.f.provided.iter().chain(&self.f.effects.services) {
            tys.extend(self.p.services[*s].methods.iter().map(|m| m.ret.clone()));
        }
        tys.extend(self.p.helpers.iter().map(|h| (helper(*h).ret)()));
        let ty = self.d.maybe(&tys)?;
        let e = self.call(&ty, false, d.min(2))?;
        Some(self.kept(e))
    }

    pub fn call_of(&mut self, s: usize) -> Option<Stmt> {
        let m = self.d.below(self.p.services[s].methods.len());
        let (params, ret, fails) = {
            let m = &self.p.services[s].methods[m];
            (m.params.iter().map(|t| (Mode::Read, t.clone())).collect(), m.ret.clone(), m.fails)
        };
        let e = self.invoke((Callee::Service(s, m), params, ret.clone(), fails), &ret, false, 1)?;
        Some(self.kept(e))
    }

    pub fn helped(&mut self, h: usize) -> Option<Stmt> {
        let ty = (helper(h).ret)();
        let e = self.invoke((Callee::Helper(h), (helper(h).params)(), ty.clone(), None), &ty, false, 1)?;
        Some(self.kept(e))
    }

    fn kept(&mut self, e: Expr) -> Stmt {
        let ty = e.ty.clone();
        if ty == Ty::Unit {
            return Stmt::Expr(e);
        }
        let origins = if self.p.views(&ty) { self.origins(&e) } else { vec![] };
        let mutable = self.d.chance(40);
        let l = self.declare(&ty, if mutable { Bind::Var } else { Bind::Let }, origins);
        Stmt::Let { pat: Pat::Bind(l), ty: None, init: e, mutable, otherwise: None }
    }

    pub fn digest(&mut self, out: &mut Vec<Stmt>) {
        let shown = self.paths(false, &|t| !matches!(t, Ty::Param(_)) && (self.p.shown(t) || t.floats()));
        let mut said: Vec<super::scope::Path> = vec![];
        for p in shown {
            let covered = said.iter().any(|q| q.root == p.root && self.p.shown(&q.ty) && q.steps.len() <= p.steps.len());
            if covered || p.steps.iter().any(|s| matches!(s, super::scope::Step::Element)) {
                continue;
            }
            let e = self.place(&p);
            let e = if p.ty.floats() { super::bits(e) } else { e };
            out.push(Stmt::Print(vec![Piece::Lit(format!("v{} ", p.root)), Piece::Show(e, Spec::Debug)]));
            said.push(p);
        }
        for p in self.paths(false, &|t| matches!(t, Ty::Map(..))) {
            let e = self.place(&p);
            let Ty::Map(k, v) = e.ty.clone() else { unreachable!() };
            let len = usize(Kind::Std(Std::Len, vec![Arg::Read(e.clone())]));
            let mut pieces = vec![Piece::Lit(format!("v{} ", p.root)), Piece::Show(len, Spec::Plain)];
            if self.p.copies(&v) && self.p.shown(&v) {
                for _ in 0..2 {
                    let key = self.calmly(|g| g.leaf(&k, true));
                    let got = std(Std::MapGet, &(*v).clone().option(), vec![Arg::Read(e.clone()), Arg::Read(key)]);
                    pieces.push(Piece::Lit(" ".into()));
                    pieces.push(Piece::Show(got, Spec::Debug));
                }
            }
            out.push(Stmt::Print(pieces));
        }
    }
}

fn unit_text(pieces: Vec<Piece>) -> Expr {
    node(&Ty::Str, Kind::Text(pieces))
}

impl Uses {
    fn takes_any(&self, other: &Expr) -> bool {
        Uses::of(other).named.iter().any(|l| self.takes(*l))
    }
}
