use super::*;
use dream_base::{FxHashMap, List};

pub struct Hoisted {
    call: ExprId,
    first: Vec<Stmt>,
}

impl<'a> Fcx<'a> {
    fn same_whenever(&self, e: ExprId) -> bool {
        match self.body.exprs[e].kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Wide(_) => true,
            ExprKind::Const(..) | ExprKind::ConstParam(_) | ExprKind::FnItem(..) | ExprKind::Closure(_) | ExprKind::Error => true,
            ExprKind::Local(l) => !self.body.locals[l].mutable && self.body.locals[l].kind != LocalKind::MutBorrow,
            ExprKind::Field(b, _) | ExprKind::Coerce(_, b) | ExprKind::Len(b) | ExprKind::Cast(b) => self.same_whenever(b),
            _ => false,
        }
    }
    fn same_place(&self, e: ExprId) -> bool {
        match self.body.exprs[e].kind {
            ExprKind::Local(_) => true,
            ExprKind::Field(b, _) | ExprKind::Coerce(_, b) => self.same_place(b),
            ExprKind::Index(b, i) => self.same_place(b) && self.same_whenever(i),
            _ => false,
        }
    }

    pub fn as_written(&mut self, sig: &FnSig, slots: &[u32], ids: &mut [ExprId]) -> Vec<Stmt> {
        let mut order: Vec<usize> = (0..slots.len()).filter(|i| slots[*i] != u32::MAX && ids[*i].is_some()).collect();
        order.sort_by_key(|i| slots[*i]);
        order.retain(|i| !(self.same_whenever(ids[*i]) || sig.params[*i].mode == Mode::Mut && self.same_place(ids[*i])));
        let late = |k: &usize| order[k + 1..].iter().any(|i| *i < order[*k]);
        let Some(last) = (0..order.len()).rev().find(late) else { return vec![] };
        let mut first = vec![];
        for i in &order[..=last] {
            if sig.params[*i].mode != Mode::Mut {
                self.hoist(&mut ids[*i], sig.params[*i].mode, &mut first);
            }
        }
        first
    }
    fn hoist(&mut self, id: &mut ExprId, mode: Mode, out: &mut Vec<Stmt>) {
        let mut at = *id;
        let mut around = None;
        while let ExprKind::Coerce(c, x) = self.body.exprs[at].kind
            && mode == Mode::Read
            && !self.is_place(at)
        {
            around = Some((at, c));
            at = x;
        }
        let Expr { kind, span, .. } = self.body.exprs[at];
        let ty = self.shallow_ty(at);
        if matches!(kind, ExprKind::Interp { scratch: true, .. }) || ty == Ty::NEVER || ty == Ty::ERROR {
            return;
        }
        let (kind, how) = if mode == Mode::Read && self.is_place(at) { (LocalKind::Borrow, Mode::Read) } else { (LocalKind::Var, Mode::Move) };
        let local = self.local(sym::EMPTY, ty, false, kind, span);
        let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local, sub: PatId::NONE }, ty, span });
        out.push(Stmt { kind: StmtKind::Let { pat, init: at, els: ExprId::NONE, mode: how }, span });
        let value = self.push(ExprKind::Local(local), ty, span);
        match around {
            Some((c, how)) => self.body.exprs[c].kind = ExprKind::Coerce(how, value),
            None => *id = value,
        }
    }
    pub fn after(&mut self, call: ExprId, first: Vec<Stmt>) {
        if !first.is_empty() {
            self.hoisted.push(Hoisted { call, first });
        }
    }
    pub fn put_first(&mut self) {
        let hoisted = std::mem::take(&mut self.hoisted);
        if hoisted.is_empty() {
            return;
        }
        let mut whole: FxHashMap<ExprId, ExprId> = hoisted.iter().map(|h| (h.call, h.call)).collect();
        for (at, x) in self.body.exprs.iter_enumerated() {
            if let ExprKind::Propagate { call: c, .. } | ExprKind::Catch { value: c, .. } | ExprKind::ElseFail { value: c, .. } | ExprKind::ToResult(c) = x.kind
                && let Some(w) = whole.get_mut(&c)
                && *w == c
            {
                *w = at;
            }
        }
        for h in hoisted {
            let whole = whole[&h.call];
            let moved = self.body.exprs[whole];
            let tail = self.push(moved.kind, moved.ty, moved.span);
            let stmts: List<Stmt> = self.body.stmts.extend(h.first);
            self.body.exprs[whole].kind = ExprKind::Block { stmts, tail };
        }
    }
}
