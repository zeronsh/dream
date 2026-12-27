use crate::check::{Checker, Operand};
use crate::flow::{Flow, Flows, MAX_PARAMS, OWNED, PARAMETRIC, PLACE, source};
use crate::props::{self, Props};
use dream_base::{FxHashSet, List};
use dream_sema::resolve;
use dream_thir::reads::tracked;
use dream_thir::*;

const MOST_CALLS: usize = 400;
const HOLDS_MORE: u32 = !props::LENDS;
const HANDS_OUT: u32 = props::EXCLUSIVE | props::ITERATOR | props::CONFINED | props::SHARED | props::REFS | props::HOLDS_RUNS;
const REACHED_OTHERWISE: u32 = props::SHARED | props::CHANNELS | props::REFS | props::HOLDS_RUNS | props::CONFINED | props::GENERIC | props::EXCLUSIVE;

#[derive(Clone, Default)]
pub struct Changes {
    puts: bool,
    hands: Vec<(Callee, u32)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Looks,
    Takes,
    Lends,
}

struct Walk<'a> {
    p: &'a Program,
    b: &'a Body,
    props: &'a mut Props,
    of: Vec<Changes>,
}

impl Walk<'_> {
    fn whose(&self, mut e: ExprId) -> Option<usize> {
        loop {
            match self.b.exprs[e].kind {
                ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(_, x) => e = x,
                ExprKind::Local(l) => return self.b.params.iter().position(|q| *q == l),
                _ => return None,
            }
        }
    }
    fn holds_nothing(&mut self, t: Ty) -> bool {
        let t = if let TyKind::MutRef(x) = t.kind() { x } else { t };
        let t = if let TyKind::Slice(x) = t.kind() { x } else { t };
        self.props.of(self.p, t) & HOLDS_MORE == 0
    }
    fn is_a_look(&mut self, t: Ty) -> bool {
        resolve::is_copy(self.p, t) && self.props.of(self.p, t) & (HANDS_OUT | props::GENERIC | props::O) == 0
    }
    fn part(&mut self, e: ExprId, how: Use, whose: usize) {
        let t = self.b.exprs[e].ty;
        let is_harmless = how == Use::Looks || self.holds_nothing(t) || how == Use::Takes && self.is_a_look(t);
        self.of[whose].puts |= !is_harmless;
    }
    fn indices(&mut self, mut e: ExprId) {
        loop {
            match self.b.exprs[e].kind {
                ExprKind::Field(x, _) | ExprKind::Coerce(_, x) => e = x,
                ExprKind::Index(x, i) => {
                    self.see(i, Use::Looks);
                    e = x;
                }
                ExprKind::Slice { base, lo, hi, .. } => {
                    [lo, hi].into_iter().filter(|x| x.is_some()).for_each(|x| self.see(x, Use::Looks));
                    e = base;
                }
                _ => return,
            }
        }
    }
    fn used(mode: Mode) -> Use {
        match mode {
            Mode::Read => Use::Looks,
            Mode::Move => Use::Takes,
            Mode::Mut => Use::Lends,
        }
    }
    fn opened(&mut self, e: ExprId, mode: Mode, pats: impl Iterator<Item = PatId>) {
        let b = self.b;
        let (mut only_looks, mut binds_nothing) = (mode == Mode::Read, true);
        for q in pats.filter(|q| q.is_some()) {
            only_looks &= !b.lends(q) && !b.steps(q);
            binds_nothing &= !b.steps(q);
            pat_nodes(b, q, &mut |q| {
                if let PatKind::Bind { local, .. } = b.pats[q].kind {
                    binds_nothing &= self.holds_nothing(b.locals[local].ty);
                }
            });
        }
        let how = match mode {
            _ if only_looks || binds_nothing => Use::Looks,
            Mode::Move => Use::Takes,
            _ => Use::Lends,
        };
        self.see(e, how);
    }
    fn call(&mut self, e: ExprId, callee: Callee, args: List<Arg>, fails: Ty) {
        let b = self.b;
        if let Callee::Value(f) = callee {
            self.see(f, Use::Lends);
        }
        let args = &b.args[args];
        for (i, a) in args.iter().enumerate() {
            let whose = self.whose(a.value).filter(|_| a.mode == Mode::Mut);
            let Some(whose) = whose else {
                self.see(a.value, Walk::used(a.mode));
                continue;
            };
            self.indices(a.value);
            if self.holds_nothing(b.exprs[a.value].ty) {
                continue;
            }
            let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else {
                self.of[whose].puts = true;
                continue;
            };
            if (self.props.of(self.p, b.exprs[e].ty) | self.props.of(self.p, fails)) & (HANDS_OUT | props::GENERIC) != 0 {
                self.of[whose].puts = true;
                continue;
            }
            let has_nothing_to_give = self.p.sig(def).needs.is_empty() && args.iter().enumerate().all(|(j, a)| j == i || self.holds_nothing(b.exprs[a.value].ty));
            if !has_nothing_to_give {
                self.of[whose].hands.push((callee, i as u32));
            }
        }
    }
    fn block(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s.kind {
                StmtKind::Let { pat, init, els, mode } => {
                    if init.is_some() {
                        self.opened(init, mode, std::iter::once(pat));
                    }
                    if els.is_some() {
                        self.see(els, Use::Takes);
                    }
                }
                StmtKind::Ghost(_) => {}
                StmtKind::Provide { value, .. } => self.see(value, Use::Lends),
                StmtKind::Expr(x) | StmtKind::Defer(x) | StmtKind::Expect(x) | StmtKind::Assume(x) | StmtKind::Assert { cond: x, .. } => self.see(x, Use::Looks),
            }
        }
    }
    fn arms(&mut self, arms: List<Arm>, how: Use) {
        for a in &self.b.arms[arms] {
            if a.guard.is_some() {
                self.see(a.guard, Use::Looks);
            }
            self.see(a.body, how);
        }
    }
    fn all(&mut self, all: impl IntoIterator<Item = ExprId>, how: Use) {
        all.into_iter().filter(|x| x.is_some()).for_each(|x| self.see(x, how));
    }
    fn see(&mut self, e: ExprId, how: Use) {
        use ExprKind::*;
        let b = self.b;
        if let Some(whose) = self.whose(e) {
            self.indices(e);
            return self.part(e, how, whose);
        }
        match b.exprs[e].kind {
            Error | Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Bytes(_) | Wide(_) | Local(_) | Const(..) | ConstParam(_) | FnItem(..) | Continue { .. } => {}
            Coerce(Coercion::ToGhost, _) | Old(_) | Quant { .. } => {}
            Interp { parts, .. } => {
                for q in &b.interp[parts] {
                    if let InterpPart::Expr { value, .. } = q {
                        self.see(*value, Use::Looks);
                    }
                }
            }
            Unary(_, _, x) | Cast(x) | Len(x) => self.see(x, Use::Looks),
            Binary(_, _, x, y) | Logic(_, x, y) => self.all([x, y], Use::Looks),
            Coerce(_, x) | Field(x, _) | Comptime(x) => self.see(x, how),
            Index(x, i) => {
                self.see(x, how);
                self.see(i, Use::Looks);
            }
            Slice { base, lo, hi, .. } => {
                self.see(base, how);
                self.all([lo, hi], Use::Looks);
            }
            Is(x, mode, pat) => self.opened(x, mode, std::iter::once(pat)),
            Adt { fields, base, .. } => {
                b.field_inits[fields].iter().for_each(|i| self.see(i.value, Walk::used(i.mode)));
                self.all([base], Use::Takes);
            }
            Tuple(l) | Array(l) | VecLit(l) | Intrinsic { args: l, .. } => self.all(b.expr_lists[l].iter().copied(), Use::Takes),
            Repeat(x, _) | Yield(x) | PropagateOption(x) | ToResult(x) | Fail { value: x, .. } | Propagate { call: x, .. } | PropagateResult { value: x, .. } => self.see(x, Use::Takes),
            VecRepeat(x, y) => self.all([x, y], Use::Takes),
            Range { lo, hi, .. } => self.all([lo, hi], Use::Takes),
            Call { callee, args, fails, .. } => self.call(e, callee, args, fails),
            Block { stmts, tail } => {
                self.block(&b.stmts[stmts]);
                self.all([tail], how);
            }
            If { cond, then, els } => {
                self.see(cond, Use::Looks);
                self.all([then, els], how);
            }
            Match { scrut, mode, arms } => {
                self.opened(scrut, mode, b.arms[arms].iter().map(|a| a.pat));
                self.arms(arms, how);
            }
            Catch { value, arms } | CatchResult { value, arms } => {
                self.see(value, Use::Takes);
                self.arms(arms, Use::Takes);
            }
            Loop { body, .. } => self.see(body, Use::Looks),
            While { cond, body, .. } => self.all([cond, body], Use::Looks),
            For { pat, iter, mode, body, .. } => {
                self.opened(iter, mode, std::iter::once(pat));
                self.see(body, Use::Looks);
            }
            Break { value, .. } | Return(value) => self.all([value], Use::Takes),
            ElseFail { value, block } | ElseOption { value, block } | ElseResult { value, block } => self.all([value, block], Use::Takes),
            Closure(c) => {
                self.all(b.closures[c].copies.iter().map(|x| x.1), Use::Takes);
                self.see(b.closures[c].body, Use::Takes);
            }
            Assign { place, value } => {
                self.see(place, Use::Lends);
                self.see(value, Use::Takes);
            }
            AssignOp { place, value, .. } => {
                self.see(place, Use::Lends);
                self.see(value, Use::Looks);
            }
        }
    }
}

fn changes<'f>(p: &Program, flows: &'f Flows<'_>, props: &mut Props, f: DefId) -> &'f [Changes] {
    if flows.changes(f).is_none() {
        let (found, reads) = tracked(|| find_changes(p, flows, props, f));
        flows.set_changes(f, found, reads);
    }
    flows.changes(f).unwrap_or_default()
}
fn find_changes(p: &Program, flows: &Flows<'_>, props: &mut Props, f: DefId) -> Vec<Changes> {
    let params = p.sig(f).params.len();
    match flows.bodies.body(f) {
        Some(b) if b.params.len() == params && !p.is_trusted(f) => {
            let mut w = Walk { p, b, props, of: vec![Changes::default(); params] };
            w.see(b.value.0, Use::Takes);
            w.of
        }
        _ => vec![Changes { puts: true, hands: vec![] }; params],
    }
}

pub fn called(p: &Program, callee: Callee, targs: Tys) -> Option<(DefId, Tys)> {
    match callee {
        Callee::Fn { def, args } => Some((def, subst_tys(args, targs))),
        Callee::Trait { method, args, .. } => {
            let mut args = subst_tys(args, targs).to_vec();
            let own = args.first_mut()?;
            *own = own.erase_views();
            resolve::resolve_method(p, method, intern_tys(&args))
        }
        _ => None,
    }
}

fn called_or_declared(p: &Program, callee: Callee, targs: Tys) -> Result<(DefId, Tys), Option<DefId>> {
    called(p, callee, targs).ok_or_else(|| match callee {
        Callee::Trait { method, args, .. } if args.first().is_some_and(|t| matches!(t.subst(targs).erase_views().kind(), TyKind::Param(..))) => Some(method),
        _ => None,
    })
}
pub fn is_declared_to_put_nothing_in(says: &Flow, param: usize) -> bool {
    let own = (OWNED..=PLACE).fold(PARAMETRIC, |a, slot| a | source(param, slot));
    param < MAX_PARAMS && says.params.get(param).is_some_and(|sink| sink.iter().all(|s| s & !own == 0))
}

fn puts_nothing_in(p: &Program, flows: &Flows<'_>, props: &mut Props, callee: Callee, param: usize) -> bool {
    let mut seen = FxHashSet::default();
    let mut work = vec![(called_or_declared(p, callee, &[]), param as u32)];
    while let Some((to, i)) = work.pop() {
        let (f, targs) = match to {
            Ok(known) => known,
            Err(Some(method)) if is_declared_to_put_nothing_in(flows.of(p, props, method), i as usize) => continue,
            Err(_) => return false,
        };
        if !seen.insert((f, targs, i)) {
            continue;
        }
        let Some(c) = changes(p, flows, props, f).get(i as usize).filter(|c| !c.puts && seen.len() <= MOST_CALLS) else { return false };
        work.extend(c.hands.iter().map(|(callee, i)| (called_or_declared(p, *callee, targs), *i)));
    }
    true
}

impl Checker<'_> {
    pub fn is_left_as_it_was(&mut self, callee: Callee, op: &Operand, at: usize) -> bool {
        let is_open = matches!(op.ty.kind(), TyKind::Param(..));
        let otherwise = if is_open { REACHED_OTHERWISE & !props::GENERIC } else { REACHED_OTHERWISE };
        if self.region.is_none() || op.mode != Mode::Mut || self.props(op.ty) & otherwise != 0 {
            return false;
        }
        if is_open && !self.sig.is_some_and(|s| self.hands_out_nothing_by_its_bounds(&s.generics.bounds, op.ty)) {
            return false;
        }
        puts_nothing_in(self.p, self.flows, &mut self.s.props, callee, at)
    }
}
