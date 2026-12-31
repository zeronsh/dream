use crate::check::{Checker, Place};
use crate::flow::keeps_own_address;
use crate::path::Path;
use crate::props;
use crate::sets::Set;
use crate::state::{Cell, Val};
use crate::through::{Into, shows_what_is_behind};
use crate::token::{Death, Event, Tie, Token};
use dream_base::{Diag, FxHashMap, Span};
use dream_thir::intrinsic::Intrinsic;
use dream_thir::*;

pub struct Behind {
    pointer: LocalId,
    fields: Vec<u32>,
    root: u32,
}

impl Checker<'_> {
    fn pointer_kept(&self, e: ExprId) -> Option<(LocalId, Vec<u32>)> {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Intrinsic { op: Intrinsic::PtrCast, args, .. } => self.pointer_kept(*b.expr_lists[args].first()?),
            ExprKind::Field(x, i) => {
                let (l, mut fields) = self.pointer_kept(x)?;
                fields.push(i);
                Some((l, fields))
            }
            ExprKind::Local(l) => {
                let local = &b.locals[l];
                if local.mutable || !matches!(local.kind, LocalKind::Var | LocalKind::Borrow | LocalKind::Param(Mode::Read | Mode::Move)) {
                    return None;
                }
                let first = self.pointer_lets.get_or_init(|| self.lets()).get(&l).copied().filter(|_| matches!(local.ty.kind(), TyKind::Ptr(_)));
                Some(first.and_then(|init| self.pointer_kept(init)).unwrap_or((l, vec![])))
            }
            _ => None,
        }
    }
    fn lets(&self) -> FxHashMap<LocalId, ExprId> {
        let bound = |s: &Stmt| match s.kind {
            StmtKind::Let { pat, init, .. } if init.is_some() => if let PatKind::Bind { local, .. } = self.b.pats[pat].kind { Some((local, init)) } else { None },
            _ => None,
        };
        self.b.stmts.raw.iter().filter_map(bound).collect()
    }
    fn root_behind(&mut self, e: ExprId) -> Option<u32> {
        let (pointer, fields) = self.pointer_kept(e)?;
        if let Some(known) = self.behind.iter().find(|x| x.pointer == pointer && x.fields == fields) {
            return Some(known.root);
        }
        let root = self.s.tokens.new_root();
        self.behind.push(Behind { pointer, fields, root });
        Some(root)
    }
    pub fn mark_pointers(&mut self, first: usize, span: Span) {
        if !self.reach || !self.p.is_trusted(self.def) {
            return;
        }
        for i in first..self.pending.len() {
            let op = self.pending[i];
            if op.mode == Mode::Mut || !matches!(op.ty.kind(), TyKind::Ptr(_)) || self.s.sets.get(op.val.top).iter().any(|t| self.s.tokens.is_address(*t)) {
                continue;
            }
            if let Some(root) = self.root_behind(op.expr) {
                let t = self.s.tokens.id(Token::Behind { root, site: span });
                let t = self.s.tokens.address(t, Tie::AddressToChange);
                let one = self.s.sets.one(t);
                self.pending[i].val.top = self.union(op.val.top, one);
            }
        }
    }
    pub fn shown_behind(&mut self, callee: Callee, first: usize, v: Val, t: Ty, into: Into) -> Val {
        let is_tied = |c: &Self, t: u32| matches!(c.s.tokens.kind(t), Tie::Address | Tie::AddressToChange | Tie::AddressToRead);
        if !self.reach || !self.p.is_trusted(self.def) {
            return v;
        }
        let mut given: Vec<(usize, Vec<Token>)> = vec![];
        for i in first..self.pending.len() {
            let all = self.union(self.pending[i].val.top, self.pending[i].val.deep);
            let tied: Vec<Token> = self.s.sets.get(all).iter().filter(|t| is_tied(self, **t)).map(|t| self.s.tokens.all[*t as usize]).collect();
            if !tied.is_empty() {
                given.push((i - first, tied));
            }
        }
        if given.is_empty() {
            return v;
        }
        let as_pointer = self.props(t) & props::RAW != 0 || keeps_own_address(self.p, t);
        if as_pointer && into != Into::Result {
            return v;
        }
        given.retain(|x| shows_what_is_behind(self.p, self.flows, callee, x.0, into, as_pointer));
        let shown: Vec<Token> = given.into_iter().flat_map(|x| x.1).collect();
        let [top, deep] = [v.top, v.deep].map(|s| self.only(s, |c, t| !matches!(c.s.tokens.all[t as usize], behind @ Token::Behind { .. } if c.s.tokens.is_address(t) && !shown.contains(&behind))));
        let v = Val { top, deep, ..v };
        if as_pointer {
            return v;
        }
        let [top, deep] = [v.top, v.deep].map(|s| self.each_token(s, |c, t| match c.s.tokens.all[t as usize] {
            known if is_tied(c, t) && shown.contains(&known) => c.s.tokens.id(known),
            _ => t,
        }));
        let v = Val { top, deep, ..v };
        if into == Into::Result || shown.is_empty() {
            return v;
        }
        let mut ids: Vec<u32> = shown.into_iter().map(|t| self.s.tokens.id(t)).collect();
        ids.sort_unstable();
        ids.dedup();
        let more = self.s.sets.intern(&ids);
        let more = self.mask(Val { top: more, deep: more, ..Val::NONE }, t);
        self.join(v, more)
    }
    pub fn lent_as_a_part(&mut self, pl: &Place) -> Set {
        let is_behind = |c: &Self, t: u32| c.s.tokens.is_through(t) && matches!(c.s.tokens.all[t as usize], Token::Behind { .. });
        if self.behind.is_empty() || self.is_of_the_place_itself(pl.expr) || !self.s.sets.get(pl.lent).iter().any(|t| is_behind(self, *t)) {
            return pl.lent;
        }
        self.each_token(pl.lent, |c, t| if is_behind(c, t) { c.s.tokens.id(c.s.tokens.all[t as usize]) } else { t })
    }
    fn is_of_the_place_itself(&self, mut e: ExprId) -> bool {
        let is_in_place = |x: ExprId| {
            let mut t = self.b.exprs[x].ty;
            while let TyKind::View(of) | TyKind::MutRef(of) = t.kind() {
                t = of;
            }
            matches!(t.kind(), TyKind::Array(..))
        };
        while e.is_some() {
            e = match self.b.exprs[e].kind {
                ExprKind::Field(x, _) | ExprKind::Coerce(Coercion::ToView | Coercion::ToMut | Coercion::ArrayToSlice | Coercion::Subset | Coercion::Reveal, x) => x,
                ExprKind::Coerce(Coercion::Through, x) if matches!(self.b.exprs[x].ty.kind(), TyKind::View(_) | TyKind::MutRef(_)) => x,
                ExprKind::Coerce(..) => return false,
                ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } if is_in_place(x) => x,
                ExprKind::Index(..) | ExprKind::Slice { .. } => return false,
                _ => return true,
            };
        }
        true
    }
    pub fn changed_behind(&mut self, root: u32, death: Death, span: Span) {
        let Some(born) = self.behind.iter().find(|x| x.root == root).map(|x| self.s.state.born[x.pointer.0 as usize]) else { return };
        for r in self.runs.iter_mut().rev() {
            if born > r.born {
                break;
            }
            if !r.behind.contains(&root) {
                r.behind.push(root);
            }
        }
        if self.s.tokens.is_lent(root) {
            let before = std::mem::replace(&mut self.s.tokens.only_views, true);
            self.kill(root, Path::ROOT, death, span);
            self.s.tokens.only_views = before;
        }
    }
    pub fn given_back_behind(&mut self, callee: Callee, first: usize, span: Span) {
        let Callee::Service { service, method, .. } = callee else { return };
        let is_alloc = matches!(service.kind(), TyKind::Service(d, _) if self.p.lang.get("Alloc") == Some(d));
        if self.behind.is_empty() || !is_alloc || !matches!(self.p.defs[method].name.as_str(), "free" | "grow") {
            return;
        }
        let Some(op) = self.pending.get(first).copied() else { return };
        for t in self.s.sets.get(op.val.top).to_vec() {
            if let Token::Behind { root, .. } = self.s.tokens.all[t as usize] {
                self.changed_behind(root, Death::Freed, span);
            }
        }
    }
    pub fn forget_behind(&mut self, ended: u32) {
        let roots: Vec<u32> = self.behind.iter().filter(|x| x.pointer.0 == ended && self.s.tokens.is_lent(x.root)).map(|x| x.root).collect();
        if roots.is_empty() {
            return;
        }
        let stays = |c: &Self, t: u32| !matches!(c.s.tokens.all[t as usize], Token::Behind { root, .. } if roots.contains(&root));
        for h in self.holders.clone() {
            let c = self.s.state.cells[h as usize];
            let [top, deep, place] = [c.val.top, c.val.deep, c.place].map(|s| self.only(s, stays));
            self.s.state.set(h as usize, Cell { val: Val { top, deep, ..c.val }, place, ..c });
        }
    }
    fn only(&mut self, s: Set, stays: impl Fn(&Self, u32) -> bool) -> Set {
        let all = self.s.sets.get(s).to_vec();
        let kept: Vec<u32> = all.iter().copied().filter(|t| stays(self, *t)).collect();
        if kept.len() == all.len() { s } else { self.s.sets.intern(&kept) }
    }
    pub fn pointer_text(&self, root: u32) -> String {
        let Some(x) = self.behind.iter().find(|x| x.root == root) else { return "the pointer".into() };
        x.fields.iter().fold((self.root_text(x.pointer.0), self.b.locals[x.pointer].ty), |(text, t), i| {
            let mut t = t;
            while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
                t = x;
            }
            match t.kind() {
                TyKind::Adt(d, args) if let Some(f) = self.p.adts.get(&d).and_then(|a| a.variants.first()).and_then(|v| v.fields.get(*i as usize)) => (format!("{text}.{}", f.name), f.ty.subst(args)),
                TyKind::Tuple(ts) if (*i as usize) < ts.len() => (format!("{text}.{i}"), ts[*i as usize]),
                _ => (text, t),
            }
        }).0
    }
    pub fn labelled_behind(&self, d: Diag, ev: Event, holder: &str) -> Option<Diag> {
        let Some(&Token::Behind { root, site }) = self.s.tokens.all.get(ev.token as usize) else { return None };
        let pointer = self.pointer_text(root);
        let d = if site != ev.span { d.label(site, format!("{holder} shows the memory behind `{pointer}` since here")) } else { d };
        let what = match (ev.death, self.callee_name(ev.callee)) {
            (Death::Freed, _) => format!("what `{pointer}` points at is given back here"),
            (_, Some(by)) => format!("`{by}` may change what `{pointer}` points at here"),
            _ => format!("what `{pointer}` points at is written here"),
        };
        Some(d.label(ev.span, what))
    }
}
