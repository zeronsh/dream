use dream_base::{Diag, List, Span};
use dream_sema::resolve::is_copy;
use dream_thir::*;

#[derive(Clone, Copy, PartialEq)]
enum End {
    Freed,
    Written,
}

struct Shown {
    view: LocalId,
    memory: LocalId,
    site: Span,
}

struct Looks<'a> {
    p: &'a Program,
    b: &'a Body,
    bodies: &'a dyn Bodies,
}

pub fn used_too_late(p: &Program, bodies: &dyn Bodies, def: DefId, b: &Body) -> Vec<Diag> {
    if !p.is_trusted(def) {
        return vec![];
    }
    let looks = Looks { p, b, bodies };
    b.exprs.iter().filter_map(|x| if let ExprKind::Block { stmts, tail } = x.kind { Some((stmts, tail)) } else { None }).flat_map(|(stmts, tail)| looks.at_block(stmts, tail)).collect()
}

impl Looks<'_> {
    fn at_block(&self, stmts: List<Stmt>, tail: ExprId) -> Vec<Diag> {
        let all = &self.b.stmts[stmts];
        let mut out = vec![];
        for (i, s) in all.iter().enumerate() {
            let Some(shown) = self.shows(s) else { continue };
            let Some((at, end, span)) = all.iter().enumerate().skip(i + 1).find_map(|(k, s)| self.ends(s, shown.memory).map(|(end, span)| (k, end, span))) else { continue };
            let mut used = None;
            for s in &all[at + 1..] {
                order::stmt_children(s, &mut |e| self.first_use(e, shown.view, &mut used));
            }
            if tail.is_some() {
                self.first_use(tail, shown.view, &mut used);
            }
            if let Some(used) = used {
                out.push(self.refused(&shown, end, span, used));
            }
        }
        out
    }
    fn shows(&self, s: &Stmt) -> Option<Shown> {
        let StmtKind::Let { pat, init, .. } = s.kind else { return None };
        let PatKind::Bind { local, sub } = self.b.pats[pat].kind else { return None };
        let l = &self.b.locals[local];
        if init.is_none() || sub.is_some() || l.mutable && !matches!(l.ty.kind(), TyKind::MutRef(_)) {
            return None;
        }
        let is_view = matches!(l.ty.kind(), TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_));
        let is_lent = matches!(l.kind, LocalKind::Borrow | LocalKind::MutBorrow) && !is_copy(self.p, l.ty);
        let pointer = self.shown_by(init).filter(|_| is_view || is_lent)?;
        Some(Shown { view: local, memory: self.memory(pointer)?, site: self.b.exprs[init].span })
    }
    fn shown_by(&self, e: ExprId) -> Option<ExprId> {
        match self.b.exprs[e].kind {
            ExprKind::Coerce(_, x) => self.shown_by(x),
            ExprKind::Intrinsic { op: Intrinsic::SliceFromRaw | Intrinsic::MutSliceFromRaw | Intrinsic::PtrPeek, args, .. } => self.b.expr_lists[args].first().copied(),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => {
                let param = match self.p.sig(def).from[..] {
                    [Origin { into: Origin::RESULT, from }] if from.count_ones() == 1 => from.trailing_zeros() as usize,
                    [] => self.param_shown_by(def)?,
                    _ => return None,
                };
                self.b.args[args].get(param).map(|a| a.value).filter(|a| matches!(self.b.ty(*a).kind(), TyKind::Ptr(_)))
            }
            _ => None,
        }
    }
    fn param_shown_by(&self, def: DefId) -> Option<usize> {
        let b = self.bodies.body(def)?;
        let mut e = Some(b.value.0).filter(|e| e.is_some())?;
        while let ExprKind::Block { stmts, tail } = b.exprs[e].kind {
            e = Some(tail).filter(|t| stmts.is_empty() && t.is_some())?;
        }
        let there = Looks { b, ..*self };
        let shown = if matches!(b.exprs[e].kind, ExprKind::Call { .. }) { None } else { there.shown_by(e) };
        let memory = there.memory(shown?)?;
        b.params.iter().position(|l| *l == memory)
    }
    fn memory(&self, e: ExprId) -> Option<LocalId> {
        match self.b.exprs[e].kind {
            ExprKind::Intrinsic { op: Intrinsic::PtrCast, args, .. } => self.memory(*self.b.expr_lists[args].first()?),
            ExprKind::Local(l) => {
                let local = &self.b.locals[l];
                let is_fixed = !local.mutable && matches!(local.kind, LocalKind::Var | LocalKind::Param(Mode::Read | Mode::Move)) && matches!(local.ty.kind(), TyKind::Ptr(_));
                let first = self.b.stmts.raw.iter().find_map(|s| match s.kind {
                    StmtKind::Let { pat, init, .. } if init.is_some() && matches!(self.b.pats[pat].kind, PatKind::Bind { local, .. } if local == l) => Some(init),
                    _ => None,
                });
                is_fixed.then(|| first.and_then(|init| self.memory(init)).unwrap_or(l))
            }
            _ => None,
        }
    }
    fn ends(&self, s: &Stmt, memory: LocalId) -> Option<(End, Span)> {
        let e = match s.kind {
            StmtKind::Expr(e) => e,
            StmtKind::Let { init, .. } if init.is_some() => init,
            _ => return None,
        };
        let x = &self.b.exprs[e];
        let (end, pointer) = match x.kind {
            ExprKind::Call { callee: Callee::Service { service, method, .. }, args, .. } => {
                let is_alloc = matches!(service.kind(), TyKind::Service(d, _) if self.p.lang.get("Alloc") == Some(d));
                let gives_back = is_alloc && matches!(self.p.defs[method].name.as_str(), "free" | "grow");
                (End::Freed, self.b.args[args].first().filter(|_| gives_back)?.value)
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrStore, args, .. } => (End::Written, *self.b.expr_lists[args].first()?),
            _ => return None,
        };
        (self.memory(pointer)? == memory).then_some((end, x.span))
    }
    fn first_use(&self, e: ExprId, view: LocalId, found: &mut Option<Span>) {
        if found.is_some() {
            return;
        }
        if matches!(self.b.exprs[e].kind, ExprKind::Local(l) if l == view) {
            *found = Some(self.b.exprs[e].span);
            return;
        }
        order::children(self.b, e, &mut |x| self.first_use(x, view, found));
    }
    fn refused(&self, shown: &Shown, end: End, span: Span, used: Span) -> Diag {
        let (view, memory) = (self.b.locals[shown.view].name, self.b.locals[shown.memory].name);
        let (said, there, note) = match end {
            End::Freed => ("memory that was given back", format!("what `{memory}` points at is given back here"), "give it back after the last use of the view, or read what is needed before"),
            End::Written => ("something that has changed", format!("what `{memory}` points at is written here"), "write after the last use of the view, or read what is needed before: a view shows what stays as it is"),
        };
        let d = Diag::error("E0502", used, format!("`{view}` points into {said}"));
        d.label(shown.site, format!("`{view}` shows the memory behind `{memory}` since here")).label(span, there).note(note)
    }
}
