use crate::check::Checker;
use dream_base::{Diag, FxHashSet, sym};
use dream_thir::*;

struct Loop<'b> {
    b: &'b Body,
    p: &'b Program,
    items: Vec<LocalId>,
    harmless: FxHashSet<ExprId>,
}

impl Loop<'_> {
    fn find_items(&mut self, pat: PatId) {
        let b = self.b;
        match b.pats[pat].kind {
            PatKind::Bind { local, sub } => {
                self.items.push(local);
                if sub.is_some() {
                    self.find_items(sub);
                }
            }
            PatKind::Tuple(all) => b.pat_lists[all].iter().for_each(|x| self.find_items(*x)),
            PatKind::Struct { fields } | PatKind::Variant { fields, .. } => b.field_pats[fields].iter().for_each(|x| self.find_items(x.1)),
            _ => {}
        }
    }
    fn place_of_an_item(&mut self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => self.items.contains(&l),
            ExprKind::Field(x, _) | ExprKind::Coerce(_, x) => self.place_of_an_item(x),
            ExprKind::Index(x, at) => {
                self.look(at, true);
                self.place_of_an_item(x)
            }
            _ => false,
        }
    }
    fn only_changes_items(&mut self, e: ExprId) -> bool {
        if e.is_none() {
            return true;
        }
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Block { stmts, tail } => b.stmts[stmts].iter().all(|s| matches!(s.kind, StmtKind::Expr(x) if self.only_changes_items(x))) && self.only_changes_items(tail),
            ExprKind::If { then, els, .. } => self.only_changes_items(then) && self.only_changes_items(els),
            ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => self.place_of_an_item(place),
            ExprKind::Tuple(all) => b.expr_lists[all].is_empty(),
            _ => false,
        }
    }
    fn changes(&mut self, place: ExprId) {
        let mut e = place;
        while let ExprKind::Field(x, _) | ExprKind::Coerce(_, x) | ExprKind::Index(x, _) = self.b.exprs[e].kind {
            if let ExprKind::Index(_, at) = self.b.exprs[e].kind {
                self.look(at, false);
            }
            e = x;
        }
        self.look(e, false);
    }
    fn look(&mut self, e: ExprId, is_used: bool) {
        if e.is_none() {
            return;
        }
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Local(l) if !is_used && self.items.contains(&l) => _ = self.harmless.insert(e),
            ExprKind::Assign { place, value } | ExprKind::AssignOp { place, value, .. } => {
                let is_item = self.place_of_an_item(place);
                if is_item {
                    self.changes(place);
                }
                self.look(value, !is_item);
            }
            ExprKind::Block { stmts, tail } => {
                for s in &b.stmts[stmts] {
                    match s.kind {
                        StmtKind::Expr(x) => self.look(x, false),
                        StmtKind::Let { init, .. } => self.look(init, true),
                        _ => {}
                    }
                }
                self.look(tail, is_used);
            }
            ExprKind::If { cond, then, els } => {
                let decides = is_used || !(self.only_changes_items(then) && self.only_changes_items(els));
                self.look(cond, decides);
                self.look(then, is_used);
                self.look(els, is_used);
            }
            ExprKind::Loop { body, .. } | ExprKind::While { body, .. } | ExprKind::For { body, .. } => self.look(body, false),
            ExprKind::Binary(_, _, x, y) | ExprKind::Logic(_, x, y) => {
                self.look(x, is_used);
                self.look(y, is_used);
            }
            ExprKind::Index(x, at) => {
                self.look(x, is_used);
                self.look(at, is_used);
            }
            ExprKind::Unary(_, _, x) | ExprKind::Cast(x) | ExprKind::Coerce(_, x) | ExprKind::Field(x, _) | ExprKind::Len(x) => self.look(x, is_used),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, fails, .. } => {
                let args = &b.args[args];
                let (changed, read): (Vec<&Arg>, Vec<&Arg>) = args.iter().partition(|a| a.mode == Mode::Mut);
                let is_silent = self.p.sig(def).needs.is_empty() && fails == Ty::error_set(&[]) && !read.iter().any(|a| matches!(b.exprs[a.value].ty.kind(), TyKind::Closure(..) | TyKind::Fn(_)));
                match changed[..] {
                    [] if is_silent && b.exprs[e].ty != Ty::UNIT => read.iter().for_each(|a| self.look(a.value, is_used)),
                    [one] if is_silent && !is_used && self.place_of_an_item(one.value) => {
                        self.changes(one.value);
                        read.iter().for_each(|a| self.look(a.value, false));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

fn is_plain(p: &Program, t: Ty, depth: u32) -> bool {
    match t.kind() {
        TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Str => true,
        TyKind::Array(of, _) => is_plain(p, of, depth),
        TyKind::Tuple(all) => all.iter().all(|t| is_plain(p, *t, depth)),
        TyKind::Adt(d, args) if [sym::VEC, sym::STRING].iter().any(|name| p.lang.items.get(name) == Some(&d)) => args.iter().all(|t| is_plain(p, *t, depth)),
        TyKind::Adt(d, args) => depth < 4 && p.adts.get(&d).is_some_and(|a| !a.linear && a.variants.iter().flat_map(|v| &v.fields).all(|f| is_plain(p, f.ty.subst(args), depth + 1))),
        _ => false,
    }
}

impl Checker<'_> {
    pub(crate) fn warn_lost_changes(&mut self) {
        for x in &self.b.exprs.raw {
            let ExprKind::For { pat, mut iter, source: IterSource::Slice | IterSource::Array, mode: Mode::Mut | Mode::Move, body, .. } = x.kind else { continue };
            while let ExprKind::Coerce(Coercion::ArrayToSlice | Coercion::VecToSlice, inner) = self.b.exprs[iter].kind {
                iter = inner;
            }
            let made = &self.b.exprs[iter];
            let is_made_here = matches!(made.kind, ExprKind::Call { .. } | ExprKind::Array(_) | ExprKind::Repeat(..) | ExprKind::VecLit(_) | ExprKind::VecRepeat(..));
            if !is_made_here || matches!(made.ty.kind(), TyKind::Slice(_)) || !is_plain(self.p, made.ty, 0) {
                continue;
            }
            let mut l = Loop { b: self.b, p: self.p, items: vec![], harmless: FxHashSet::default() };
            l.find_items(pat);
            l.look(body, false);
            let all = self.b.exprs.raw.iter().filter(|x| matches!(x.kind, ExprKind::Local(i) if l.items.contains(&i))).count();
            if all == 0 || all != l.harmless.len() {
                continue;
            }
            let name = self.b.locals[l.items[0]].name;
            let what = match made.kind {
                ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }, .. } => format!("what `{}` returns", self.p.defs[def].name),
                _ => "this value".into(),
            };
            let d = Diag::warning("W0527", made.span, format!("nothing sees the changes to `{name}`: {what} ends with the loop"));
            self.report(d.note("put it into a `var` first, and loop over that with `mut`; or let the function return the place of its items, as in `-> mut [T]`"));
        }
    }
    pub(crate) fn warn_changes_of_what_is_made(&mut self) {
        let b = self.b;
        let mut dropped = None;
        for (i, x) in b.exprs.raw.iter().enumerate() {
            let ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, args, fails, .. } = x.kind else { continue };
            let args = &b.args[args];
            let mut changed = args.iter().filter(|a| a.mode == Mode::Mut).map(|a| a.value);
            let (Some(place), None) = (changed.next(), changed.next()) else { continue };
            if x.ty != Ty::UNIT && !(is_plain(self.p, x.ty, 0) && dropped.get_or_insert_with(|| b.stmts.raw.iter().filter_map(|s| if let StmtKind::Expr(x) = s.kind { Some(x) } else { None }).collect::<FxHashSet<_>>()).contains(&ExprId(i as u32))) || !self.p.sig(def).needs.is_empty() || fails != Ty::error_set(&[]) {
                continue;
            }
            if !args.iter().all(|a| self.is_plain_place(a.value)) || !self.is_made_here(place) {
                continue;
            }
            let d = Diag::warning("W0527", b.exprs[place].span, "this changes only a copy that nobody keeps");
            self.report(d.note("change the place itself, as in `list[i]`, or a copy of your own, as in `var copy = ..`"));
        }
    }
    fn is_plain_place(&self, mut e: ExprId) -> bool {
        loop {
            let x = self.b.exprs[e];
            let t = if let TyKind::View(t) = x.ty.kind() { t } else { x.ty };
            let is_lent = matches!(t.kind(), TyKind::Slice(of) if is_plain(self.p, of, 0));
            if !is_lent && !is_plain(self.p, t, 0) {
                return false;
            }
            e = match x.kind {
                ExprKind::Coerce(_, b) => b,
                _ => return true,
            };
        }
    }
    fn is_made_here(&self, mut e: ExprId) -> bool {
        loop {
            let x = self.b.exprs[e];
            e = match x.kind {
                ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b) => b,
                _ if !is_plain(self.p, x.ty, 0) || x.ty == Ty::STR => return false,
                ExprKind::Field(b, _) | ExprKind::Index(b, _) => b,
                ExprKind::Call { .. } | ExprKind::Adt { .. } | ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::Repeat(..) | ExprKind::VecLit(_) | ExprKind::VecRepeat(..) => return true,
                _ => return false,
            };
        }
    }
}
