use super::select::Sel;
use super::*;
use dream_ast::ExprKind as E;
use dream_base::List;

pub struct DeferredOp {
    pub at: ExprId,
    pub op: ast::BinOp,
    pub l: ExprId,
    pub r: ExprId,
}

fn overflow(op: ast::BinOp) -> (BinOp, Overflow) {
    use ast::BinOp as B;
    match op {
        B::Add => (BinOp::Add, Overflow::Trap),
        B::Sub => (BinOp::Sub, Overflow::Trap),
        B::Mul => (BinOp::Mul, Overflow::Trap),
        B::Div => (BinOp::Div, Overflow::Trap),
        B::Rem => (BinOp::Rem, Overflow::Trap),
        B::WAdd => (BinOp::Add, Overflow::Wrap),
        B::WSub => (BinOp::Sub, Overflow::Wrap),
        B::WMul => (BinOp::Mul, Overflow::Wrap),
        B::SAdd => (BinOp::Add, Overflow::Saturate),
        B::SSub => (BinOp::Sub, Overflow::Saturate),
        B::Shl => (BinOp::Shl, Overflow::Trap),
        B::Shr => (BinOp::Shr, Overflow::Trap),
        B::WShl => (BinOp::Shl, Overflow::Wrap),
        B::WShr => (BinOp::Shr, Overflow::Wrap),
        B::BitAnd => (BinOp::And, Overflow::Wrap),
        B::BitOr => (BinOp::Or, Overflow::Wrap),
        B::BitXor => (BinOp::Xor, Overflow::Wrap),
        B::Eq => (BinOp::Eq, Overflow::Wrap),
        B::Ne => (BinOp::Ne, Overflow::Wrap),
        B::Lt => (BinOp::Lt, Overflow::Wrap),
        B::Le => (BinOp::Le, Overflow::Wrap),
        B::Gt => (BinOp::Gt, Overflow::Wrap),
        B::Ge => (BinOp::Ge, Overflow::Wrap),
        B::And | B::Or | B::Implies => unreachable!(),
    }
}
fn is_shift(op: BinOp) -> bool {
    matches!(op, BinOp::Shl | BinOp::Shr)
}
fn is_bitwise(op: BinOp) -> bool {
    matches!(op, BinOp::And | BinOp::Or | BinOp::Xor)
}

const RANGE: &str = "a range needs integers";
pub(super) const MEASURE: &str = "what `decreases` must be an integer";

impl<'a> Fcx<'a> {
    pub fn expr(&mut self, e: ast::ExprId, want: Ty) -> ExprId {
        let r = self.fallible(e, want);
        if let ExprKind::Call { fails, .. } = self.body.exprs[r].kind
            && fails != self.no_fails
        {
            if self.unhandled(r, fails) {
                self.body.exprs[r].ty = Ty::ERROR;
            }
            self.body.exprs[r].kind = ExprKind::Error;
        }
        self.given_place(r)
    }

    pub fn fallible(&mut self, e: ast::ExprId, want: Ty) -> ExprId {
        let ast::Expr { kind, span } = self.ast.exprs[e];
        if matches!(kind, E::Path(_) | E::Field(..) | E::Closure { .. })
            && self.c_function(want).is_some()
            && let Some(f) = self.entry_for_c(e, want)
        {
            return f;
        }
        if matches!(kind, E::Path(_) | E::Field(..) | E::Closure { .. })
            && let Some(TyKind::Fn(FnTy { kind: FnKind::Address, .. })) = self.hint_kind(want)
            && let Some(f) = self.address_of(e, self.s.infer.shallow(want))
        {
            return f;
        }
        match kind {
            E::Error => self.error(span),
            E::Int { value, suffix } => self.int(value as i128, suffix, want, span),
            E::Float { bits, single, suffix } => {
                let want = self.past_a_box(want);
                let ty = match suffix {
                    sym::F16 => Ty::F16,
                    sym::F32 => Ty::F32,
                    sym::F64 => Ty::F64,
                    _ if matches!(want, Ty::F64 | Ty::F32 | Ty::F16) => want,
                    _ => self.s.infer.fresh(Kind::Float, span),
                };
                let x = self.push(ExprKind::Float(bits), ty, span);
                if (f64::from_bits(bits) as f32).to_bits() == single {
                    self.singles.remove(&x);
                } else {
                    self.singles.insert(x, single);
                }
                x
            }
            E::Bool(b) => self.push(ExprKind::Bool(b), Ty::BOOL, span),
            E::Char(c) => self.push(ExprKind::Char(c), Ty::CHAR, span),
            E::Byte(b) => self.push(ExprKind::Int(b as i128), Ty::U8, span),
            E::Str(s) if s.as_str().is_empty() && want != NO && self.is_lang(self.s.infer.shallow(want), self.cx.lang.string) => self.empty_string(span),
            E::Str(s) if want != NO && self.is_lang(self.s.infer.shallow(want), self.cx.lang.string) => {
                self.need_alloc(span, "a `String`");
                let parts = self.body.interp.extend([InterpPart::Lit(s)]);
                let ty = Ty::adt(self.cx.lang.string, &[]);
                self.push(ExprKind::Interp { parts, scratch: false }, ty, span)
            }
            E::Str(s) if self.is_c_text(want) => self.c_literal(s, span),
            E::Str(s) if self.is_wide_text(want) => self.wide_literal(s, span),
            E::Str(s) => self.push(ExprKind::Str(s), Ty::STR, span),
            E::ByteStr(s) => self.push(ExprKind::Bytes(s), Ty::slice(Ty::U8), span),
            E::Interp(parts) if self.is_c_text(want) => self.c_interp(parts, false, span),
            E::Interp(parts) => self.interp(parts, false, want, span),
            E::Path(p) => self.path(p, want),
            E::Unary(op, x) => self.unary(op, x, want, span),
            E::Binary(op, l, r) => self.binary(op, l, r, want, span),
            E::Assign { op, place, value } => self.assign(op, place, value, span),
            E::Cast(x, t) => self.cast(x, t, span),
            E::Is(..) => {
                let mark = self.undo.len();
                let r = self.cond(e);
                self.unbind(mark);
                r
            }
            E::Field(b, name) => self.field_expr(e, b, name, want),
            E::Index(b, i) => self.index(b, i, want, span),
            E::Call { callee, args } => self.call_expr(e, callee, args, want),
            E::Method { recv, name, targs, args } => self.method_call(e, recv, name, targs, args, want),
            E::Range { lo, hi, inclusive } => self.range(lo, hi, inclusive, want, span),
            E::Struct { path, fields, base } => self.struct_lit(path, fields, base, want, span, e),
            E::Tuple(es) => {
                let hints: Tys = match self.hint_kind(want) {
                    Some(TyKind::Tuple(ts)) if ts.len() == es.len() => ts,
                    _ => &[],
                };
                let borrowed = std::mem::take(&mut self.borrows_tuple);
                let mut ids = self.take_ids();
                let mut tys = self.take_tys();
                for (i, x) in self.ast.expr_lists[es].iter().enumerate() {
                    let v = match (self.ast.exprs[*x].kind, hints.get(i)) {
                        (E::Place(x), h) => {
                            let to = h.map_or_else(|| self.s.infer.fresh(Kind::Any, span), |h| *h);
                            self.lent_part(x, to)
                        }
                        (_, Some(h)) => self.expr_to(*x, *h),
                        (_, None) => self.expr(*x, NO),
                    };
                    if !borrowed && !matches!(self.ast.exprs[*x].kind, E::Place(_)) {
                        self.hand_over(*x, v);
                    }
                    ids.push(v);
                    tys.push(self.body.exprs[v].ty);
                }
                let l = self.body.expr_lists.extend(ids.iter().copied());
                let t = Ty::tuple(&tys);
                self.give_ids(ids);
                self.give_tys(tys);
                self.push(ExprKind::Tuple(l), t, span)
            }
            E::Array(es) => self.array(es, want, span),
            E::Repeat(v, n) => self.repeat(v, n, want, span),
            E::Paren(x) => self.fallible(x, want),
            E::Place(x) => self.expr(x, want),
            E::Move(x) => {
                let v = self.expr(x, want);
                let v = self.lent_by_call(v);
                if !self.is_place(v) {
                    self.diags.push(Diag::warning("W0205", span, "`move` has no effect on a temporary value"));
                }
                v
            }
            E::Block { stmts, tail } => self.block(e, stmts, tail, want, false, span),
            E::If { cond, then, els } => self.if_expr(cond, then, els, want, span),
            E::Match { scrut, mode, arms } => self.match_expr(scrut, mode, arms, want, span),
            E::Loop { label, specs, body } => {
                let id = self.begin_loop(label, want, true);
                let (invariants, decreases) = self.loop_specs(specs);
                let b = self.discard(body);
                let l = self.loops.pop().unwrap();
                let ty = if !l.breaks {
                    Ty::NEVER
                } else if l.value == NO {
                    Ty::UNIT
                } else {
                    l.value
                };
                self.push(ExprKind::Loop { id, invariants, decreases, body: b }, ty, span)
            }
            E::While { label, cond, specs, body } => {
                let mark = self.undo.len();
                let c = self.cond(cond);
                let id = self.begin_loop(label, Ty::UNIT, false);
                let (invariants, decreases) = self.loop_specs(specs);
                let b = self.discard(body);
                self.loops.pop();
                self.unbind(mark);
                self.push(ExprKind::While { id, cond: c, invariants, decreases, body: b }, Ty::UNIT, span)
            }
            E::For { label, pat, iter, mode, specs, body } => self.for_loop(label, pat, iter, mode, specs, body, span),
            E::Break { label, value } => self.break_expr(label, value, span),
            E::Continue { label } => match self.find_loop(label, span, "continue") {
                Some(i) => {
                    let id = self.loops[i].id;
                    self.push(ExprKind::Continue { id }, Ty::NEVER, span)
                }
                None => self.push(ExprKind::Error, Ty::NEVER, span),
            },
            E::Return(x) => self.return_expr(x, span),
            E::Become(x) => self.become_expr(x, span),
            E::Fail(x) => self.fail(x, span),
            E::Yield(x) => {
                let item = self.frames.last().unwrap().item;
                if item == NO {
                    let msg = if self.frames.len() > 1 { "`yield` cannot be used inside a callback" } else { "`yield` is only allowed in a function returning `Iter<T>`" };
                    self.diags.push(Diag::error("E0239", span, msg));
                    self.expr(x, NO);
                    return self.push(ExprKind::Error, Ty::UNIT, span);
                }
                let v = self.expr_to(x, item);
                self.yields += 1;
                self.push(ExprKind::Yield(v), Ty::UNIT, span)
            }
            E::Propagate(x) => self.propagate_expr(x, want, span),
            E::ToResult(x) => {
                let v = self.fallible(x, NO);
                let Some(set) = self.fails_of(v) else {
                    if self.shallow_ty(v) != Ty::ERROR {
                        self.diags.push(Diag::error("E0304", span, "`try` needs a call that can fail"));
                    }
                    return self.error(span);
                };
                let errors = self.error_types(set);
                let err = if let [one] = errors { *one } else { set };
                let ty = self.cx.lang_adt(self.cx.lang.result, "Result", &[self.body.exprs[v].ty, err], span, &mut self.diags);
                self.push(ExprKind::ToResult(v), ty, span)
            }
            E::Catch { value, arms } => self.catch(value, arms, want, span),
            E::Else { value, block } => self.else_expr(value, block, want, span),
            E::Closure { .. } => {
                let expected = match self.hint_kind(want) {
                    Some(TyKind::Fn(f)) => Some(f),
                    Some(TyKind::View(t)) if let Some(TyKind::Fn(f)) = self.hint_kind(t) => Some(f),
                    _ => None,
                };
                self.closure(e, expected, None)
            }
            E::Comptime(x) => {
                let early = self.early.replace(self.body.locals.len());
                let (services, provides) = (std::mem::take(&mut self.services), std::mem::take(&mut self.provides));
                let loops = self.loops.len();
                self.frames.push(Frame { closure: ClosureId::NONE, ret: NO, item: NO, fails: &[], raised: vec![], used: vec![], services_base: 0, loops_base: loops, defer: None, is_test: false });
                self.run_early();
                self.early = Some(self.body.locals.len());
                let asserting = std::mem::replace(&mut self.asserting, true);
                let v = self.expr(x, want);
                self.asserting = asserting;
                self.frames.pop();
                (self.services, self.provides) = (services, provides);
                self.early = early;
                if early.is_some() {
                    return v;
                }
                let t = self.body.exprs[v].ty;
                self.push(ExprKind::Comptime(v), t, span)
            }
            E::Quote(_) => {
                if !self.cx.p.fns.get(&self.owner).is_some_and(|f| matches!(f.flavor, FnFlavor::Comptime | FnFlavor::Macro)) {
                    self.diags.push(Diag::error("E0305", span, "`quote` can only be used in a `comptime fn` or a `macro`"));
                }
                self.quotes = true;
                let t = self.cx.lang_adt(self.cx.lang.code, "Code", &[], span, &mut self.diags);
                self.push(ExprKind::Error, t, span)
            }
            E::MacroCall { path, .. } => {
                self.diags.push(Diag::error("E0102", path.span, format!("there is no macro `{}` in scope", self.ast.path_string(path))));
                self.error(span)
            }
            E::Quant { forall, var, range, body } => self.quantifier(forall, var, range, body, span),
        }
    }

    fn quantifier(&mut self, forall: bool, var: ast::Ident, range: ast::ExprId, body: ast::ExprId, span: Span) -> ExprId {
        if !self.spec {
            self.diags.push(Diag::error("E0305", span, "`forall` and `exists` can only be used in contracts"));
        }
        let mark = self.undo.len();
        let at = self.ast.exprs[range].span;
        match self.ast.exprs[range].kind {
            E::Range { lo, hi, inclusive } => {
                let known = self.diags.len();
                let (start, end) = (lo, hi);
                let (lo, hi, t) = self.range_ends(lo, hi, NO, span);
                if inclusive && hi.is_some() {
                    let d = Diag::error("E0200", at, "a quantifier goes over a range without its end: `a..b + 1` instead of `a..=b`");
                    let after = |e: ast::ExprId| self.ast.exprs[e].span;
                    let d = if start.is_some() { d.replace(Span::new(after(start).hi, after(end).lo), "..").replace(Span::new(after(end).hi, after(end).hi), " + 1") } else { d };
                    self.diags.push(d);
                } else if lo.is_none() || hi.is_none() {
                    self.diags.push(Diag::error("E0200", at, "a quantifier needs a range `a..b` with both ends"));
                }
                self.same_range(range, known);
                if lo.is_none() || hi.is_none() {
                    return self.error(span);
                }
                let l = self.local(var.sym, t, false, LocalKind::Quant, var.span);
                self.bind(var.sym, l);
                let body = self.cond(body);
                self.unbind(mark);
                self.push(ExprKind::Quant { forall, var: l, lo, hi, body }, Ty::BOOL, span)
            }
            E::Path(_) | E::Field(..) if let Some(t) = self.named_type(range) => {
                let known = self.diags.len();
                let plain = t.as_adt().is_some_and(|(d, _)| self.cx.p.adts[&d].is_enum && self.cx.p.adts[&d].variants.iter().all(|v| v.fields.is_empty()));
                if !plain && t != Ty::ERROR {
                    self.diags.push(Diag::error("E0200", at, format!("the values of {} cannot be listed", self.quoted(t))).note("a quantifier goes over a range, the elements of a collection, or an enum whose variants carry nothing"));
                }
                self.same_range(range, known);
                if !plain {
                    return self.error(span);
                }
                let l = self.local(var.sym, t, false, LocalKind::Quant, var.span);
                self.bind(var.sym, l);
                let body = self.cond(body);
                self.unbind(mark);
                self.push(ExprKind::Quant { forall, var: l, lo: ExprId::NONE, hi: ExprId::NONE, body }, Ty::BOOL, span)
            }
            _ => {
                let known = self.diags.len();
                let v = self.matched(range);
                self.settle();
                let t = self.shallow_ty(v);
                let all = if matches!(self.see_through(t).kind(), TyKind::Slice(_)) { Some(v) } else { self.as_view(v, t) };
                let Some((all, TyKind::Slice(item))) = all.map(|v| (v, self.see_through(self.body.exprs[v].ty).kind())) else {
                    if t != Ty::ERROR {
                        self.diags.push(Diag::error("E0245", at, format!("a quantifier cannot go over {}", self.quoted(t))).note("it goes over a range, the elements of a `Vec`, an array or a slice, or an enum whose variants carry nothing"));
                    }
                    self.same_range(range, known);
                    return self.error(span);
                };
                self.same_range(range, known);
                let (t, by) = (self.body.exprs[all].ty, self.scrutinee(all, Mode::Read));
                let (whole, all_pat) = self.named(sym::EMPTY, t, by, at);
                let (zero, len) = (self.push(ExprKind::Int(0), Ty::USIZE, at), self.push(ExprKind::Local(whole), t, at));
                let len = self.push(ExprKind::Len(len), Ty::USIZE, at);
                let index = self.local(sym::EMPTY, Ty::USIZE, false, LocalKind::Quant, var.span);
                let (from, i) = (self.push(ExprKind::Local(whole), t, at), self.push(ExprKind::Local(index), Ty::USIZE, at));
                let element = self.push(ExprKind::Index(from, i), item, at);
                let (l, pat) = self.named(var.sym, item, pat::By::Borrow, var.span);
                self.bind(var.sym, l);
                let body = self.cond(body);
                self.unbind(mark);
                let body = self.only(element, pat, body, span);
                let q = self.push(ExprKind::Quant { forall, var: index, lo: zero, hi: len, body }, Ty::BOOL, span);
                self.only(all, all_pat, q, span)
            }
        }
    }
    fn same_range(&mut self, range: ast::ExprId, known: usize) {
        if self.last_range.replace(range) == Some(range) {
            self.diags.truncate(known);
        }
    }
    fn only(&mut self, scrut: ExprId, pat: PatId, body: ExprId, span: Span) -> ExprId {
        let arms = self.body.arms.extend([Arm { pat, guard: ExprId::NONE, body }]);
        self.push(ExprKind::Match { scrut, mode: Mode::Read, arms }, Ty::BOOL, span)
    }
    fn named_type(&mut self, e: ast::ExprId) -> Option<Ty> {
        let known = self.diags.len();
        if let E::Path(p) = self.ast.exprs[e].kind
            && self.value_name(self.ast.segs[p.segs][0].name, NO).is_some()
        {
            return None;
        }
        match self.static_base(e) {
            Some(super::path::Base::Ty(t)) => Some(t),
            _ => {
                self.diags.truncate(known);
                None
            }
        }
    }

    pub fn hint_kind(&self, want: Ty) -> Option<TyKind> {
        (want != NO).then(|| self.s.infer.shallow(want).kind())
    }

    fn int(&mut self, value: i128, suffix: Symbol, want: Ty, span: Span) -> ExprId {
        let want = self.past_a_box(want);
        let ty = if suffix != sym::EMPTY {
            crate::types::primitive(suffix).unwrap_or(Ty::ERROR)
        } else if want != NO && want.is_numeric() {
            want
        } else {
            self.s.infer.fresh(Kind::Int, span)
        };
        self.push(ExprKind::Int(value), ty, span)
    }

    pub fn is_handed_over(&self, e: ast::ExprId) -> bool {
        match self.ast.exprs[e].kind {
            E::Move(_) => true,
            E::Paren(x) => self.is_handed_over(x),
            E::Tuple(es) => self.ast.expr_lists[es].iter().any(|x| matches!(self.ast.exprs[*x].kind, E::Move(_))),
            _ => false,
        }
    }
    pub fn matched(&mut self, e: ast::ExprId) -> ExprId {
        self.borrows_tuple = matches!(self.ast.exprs[e].kind, E::Tuple(_));
        self.expr(e, NO)
    }
    pub fn cond(&mut self, e: ast::ExprId) -> ExprId {
        let ast::Expr { kind, span } = self.ast.exprs[e];
        match kind {
            E::Paren(x) => self.cond(x),
            E::Is(x, p) => {
                let moved = self.is_handed_over(x);
                let mut v = if moved { self.expr(x, NO) } else { self.matched(x) };
                if !moved && self.is_lent_to_an_operator(v) && self.binds_to_change(p) {
                    self.diags.push(self.stays_as_it_is(v));
                }
                let changes = !moved && self.binds_to_change(p) && (self.is_place(v) || self.lies_in_a_given_place(v));
                let mode = if moved {
                    Mode::Move
                } else if changes {
                    Mode::Mut
                } else {
                    Mode::Read
                };
                if changes {
                    v = self.to_change(v);
                    self.settle();
                }
                v = self.opened(v, mode);
                let t = self.shallow_ty(v);
                let by = if changes && self.is_place(v) { pat::By::Borrow } else { self.scrutinee(v, mode) };
                let p = self.pattern(p, t, by);
                if moved {
                    let span = self.body.exprs[v].span;
                    v = self.push(ExprKind::Block { stmts: List::EMPTY, tail: v }, t, span);
                }
                self.push(ExprKind::Is(v, if changes { Mode::Mut } else { Mode::Read }, p), Ty::BOOL, span)
            }
            E::Binary(op @ (ast::BinOp::And | ast::BinOp::Implies), l, r) => {
                let a = self.cond(l);
                let mark = self.undo.len();
                let b = self.cond(r);
                if op == ast::BinOp::Implies {
                    self.unbind(mark);
                }
                let op = if op == ast::BinOp::And { LogicOp::And } else { LogicOp::Implies };
                self.push(ExprKind::Logic(op, a, b), Ty::BOOL, span)
            }
            _ => self.asked(e),
        }
    }

    fn unary(&mut self, op: ast::UnOp, x: ast::ExprId, want: Ty, span: Span) -> ExprId {
        if op == ast::UnOp::Neg {
            match self.ast.exprs[x].kind {
                E::Int { value, suffix } => return self.int(-(value as i128), suffix, want, span),
                E::Float { bits, .. } => {
                    let v = self.expr(x, want);
                    self.body.exprs[v].kind = ExprKind::Float((-f64::from_bits(bits)).to_bits());
                    self.body.exprs[v].span = span;
                    return v;
                }
                _ => {}
            }
        }
        let hint = if op == ast::UnOp::Not { Ty::BOOL } else { want };
        let v = self.expr(x, hint);
        let v = if op == ast::UnOp::Not { self.lent_as_bool(v) } else { v };
        let mut t = self.shallow_ty(v);
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.settle();
            t = self.shallow_ty(v);
        }
        if t == Ty::ERROR || t == Ty::NEVER {
            return v;
        }
        let k = self.s.infer.kind(t);
        let numeric = t.is_numeric() || matches!(k, Some(Kind::Int | Kind::Float));
        let integer = t.is_int() || k == Some(Kind::Int);
        let (op, ov) = match op {
            ast::UnOp::Neg if numeric => {
                if let TyKind::Int(i) = t.kind()
                    && !i.signed()
                {
                    self.diags.push(self.negated(t, span));
                    return self.error(span);
                }
                (UnOp::Neg, Overflow::Trap)
            }
            ast::UnOp::Neg => {
                if let Some(r) = self.turned(UnOp::Neg, v, span) {
                    return r;
                }
                let tr = self.cx.lang.neg;
                if tr.is_some()
                    && let Some(r) = self.operator_call(tr, None, vec![v], span)
                {
                    return r;
                }
                let d = Diag::error("E0207", span, format!("`-` cannot be applied to {}", self.quoted(t)));
                let d = self.told_what_is_lent(d, v);
                self.diags.push(d);
                return self.error(span);
            }
            ast::UnOp::Not if t == Ty::BOOL || matches!(k, Some(Kind::Any)) && self.s.infer.unify(t, Ty::BOOL) => (UnOp::Not, Overflow::Wrap),
            ast::UnOp::BitNot if integer => (UnOp::BitNot, Overflow::Wrap),
            ast::UnOp::Not => {
                let d = Diag::error("E0207", span, format!("`!` needs a `bool`, found {}", self.quoted(t)));
                let inside = self.lent_at_last(t).unwrap_or(t);
                let d = match self.test_of(self.cx.sm.text(self.span_of(v)), inside) {
                    _ if integer => d.note("use `~` to invert bits"),
                    Some(test) if inside != t => d.note(format!("write the test, for example `!({test})`")),
                    _ => d,
                };
                self.diags.push(d);
                return self.error(span);
            }
            ast::UnOp::BitNot => {
                if let Some(r) = self.turned(UnOp::BitNot, v, span) {
                    return r;
                }
                let tr = self.cx.lang.not;
                if tr.is_some()
                    && let Some(r) = self.operator_call(tr, None, vec![v], span)
                {
                    return r;
                }
                let d = self.told_what_is_lent(self.inverted(t, span), v);
                self.diags.push(d);
                return self.error(span);
            }
        };
        self.push(ExprKind::Unary(op, ov, v), t, span)
    }

    fn negated(&self, t: Ty, span: Span) -> Diag {
        Diag::error("E0207", span, format!("an unsigned {} cannot be negated", self.quoted(t))).note("use `0 -% x` for the wrapping negation")
    }
    fn inverted(&self, t: Ty, span: Span) -> Diag {
        Diag::error("E0207", span, format!("`~` needs an integer, found {}", self.quoted(t)))
    }
    pub(super) fn check_settled(&mut self, kind: ExprKind, span: Span) {
        let of = |v: ExprId| self.see_through(self.s.infer.zonk(self.body.exprs[v].ty));
        let d = match kind {
            ExprKind::Unary(UnOp::BitNot, _, v) if of(v).is_float() => self.inverted(of(v), span),
            ExprKind::Unary(UnOp::Neg, _, v) if matches!(of(v).kind(), TyKind::Int(i) if !i.signed()) => self.negated(of(v), span),
            ExprKind::Binary(op, ov, a, b) | ExprKind::AssignOp { op, ov, place: a, value: b } => {
                let whole = is_shift(op) || is_bitwise(op) || matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && ov != Overflow::Trap;
                if !whole || !of(a).is_float() && !of(b).is_float() {
                    return;
                }
                let s = format!("{}{}", crate::print::binop(op), crate::print::overflow(op, ov));
                Diag::error("E0207", span, format!("`{s}` cannot be applied to {} and {}", self.quoted(of(a)), self.quoted(of(b))))
            }
            _ => return,
        };
        self.diags.push(d);
    }

    pub fn binary(&mut self, op: ast::BinOp, l: ast::ExprId, r: ast::ExprId, want: Ty, span: Span) -> ExprId {
        use ast::BinOp as B;
        if op.is_logic() {
            let mark = self.undo.len();
            let (a, b) = if op == B::Or {
                let a = self.asked(l);
                (a, self.cond(r))
            } else {
                let a = self.cond(l);
                (a, self.cond(r))
            };
            self.unbind(mark);
            let op = match op {
                B::And => LogicOp::And,
                B::Or => LogicOp::Or,
                _ => LogicOp::Implies,
            };
            return self.push(ExprKind::Logic(op, a, b), Ty::BOOL, span);
        }
        let hint = if op.is_compare() || want == NO { NO } else { self.hint_of_operand(l, want) };
        let a = self.expr(l, hint);
        let a = self.compared(op, a);
        let mut ta = self.see_through(self.shallow_ty(a));
        if self.s.infer.kind(ta) == Some(Kind::Any) {
            self.settle();
            ta = self.see_through(self.shallow_ty(a));
        }
        if op.is_compare() {
            if let Some(view) = self.as_view(a, ta) {
                let tv = self.body.exprs[view].ty;
                let b = self.expr(r, tv);
                let b = self.compared(op, b);
                let b = self.read_as(b, tv);
                return self.operator(op, view, b, span);
            }
            let hint = if matches!(ta.kind(), TyKind::Infer(_)) { NO } else { ta };
            let b = if hint != NO && self.chooses(r) { self.lent_to(r, hint) } else { self.expr(r, hint) };
            let b = self.compared(op, b);
            let tb = self.shallow_ty(b);
            if matches!(ta.kind(), TyKind::Slice(_) | TyKind::Str)
                && let Some(b) = self.as_view(b, tb)
            {
                return self.operator(op, a, b, span);
            }
            return self.operator(op, a, b, span);
        }
        let (bop, _) = overflow(op);
        let hint = if is_shift(bop) { NO } else { self.hint_of_operand(r, ta) };
        let b = self.expr(r, hint);
        self.operator(op, a, b, span)
    }
    fn hint_of_operand(&self, e: ast::ExprId, other: Ty) -> Ty {
        if other.is_numeric() {
            return other;
        }
        let Some((el, _)) = self.list_of(other) else { return NO };
        match self.ast.exprs[e].kind {
            E::Int { .. } | E::Float { .. } if el.is_numeric() => el,
            E::Array(_) | E::Repeat(..) => other,
            _ => NO,
        }
    }
    fn scalar_view(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Str => true,
            TyKind::Slice(x) => self.is_scalar(self.s.infer.shallow(x)),
            _ => false,
        }
    }
    fn is_scalar(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char) || matches!(self.s.infer.kind(t), Some(Kind::Int | Kind::Float))
    }

    pub fn operator(&mut self, op: ast::BinOp, a: ExprId, b: ExprId, span: Span) -> ExprId {
        let (a, b) = (self.compared(op, a), self.compared(op, b));
        let (ta, tb) = (self.see_through(self.shallow_ty(a)), self.see_through(self.shallow_ty(b)));
        if ta == Ty::NEVER || tb == Ty::NEVER {
            let stmts = self.body.stmts.extend([Stmt { kind: StmtKind::Expr(a), span: self.body.exprs[a].span }, Stmt { kind: StmtKind::Expr(b), span: self.body.exprs[b].span }]);
            return self.push(ExprKind::Block { stmts, tail: ExprId::NONE }, Ty::NEVER, span);
        }
        if ta == Ty::ERROR || tb == Ty::ERROR {
            let t = if op.is_compare() { Ty::BOOL } else { Ty::ERROR };
            return self.push(ExprKind::Error, t, span);
        }
        let (bop, ov) = overflow(op);
        let (ka, kb) = (self.s.infer.kind(ta), self.s.infer.kind(tb));
        let scalar_a = self.is_scalar(ta);
        let scalar_b = self.is_scalar(tb);
        if is_shift(bop) {
            let int = |t: Ty, k| t.is_int() || k == Some(Kind::Int);
            if int(ta, ka) && int(tb, kb) {
                return self.push(ExprKind::Binary(bop, ov, a, b), ta, span);
            }
            if scalar_a && ka != Some(Kind::Any) && kb != Some(Kind::Any) {
                return self.bad_operands(op, a, b, span);
            }
        }
        if ka == Some(Kind::Any) || kb == Some(Kind::Any) {
            if !op.is_compare() && (scalar_a || scalar_b) || ka == kb || op.is_compare() {
                if !self.s.infer.unify(ta, tb) {
                    return self.bad_operands(op, a, b, span);
                }
                if !self.is_scalar(self.shallow_ty(a)) {
                    let t = if op.is_compare() { Ty::BOOL } else { ta };
                    let at = self.push(ExprKind::Binary(bop, ov, a, b), t, span);
                    self.deferred.push(DeferredOp { at, op, l: a, r: b });
                    return at;
                }
            } else {
                self.diags.push(Diag::error("E0201", span, format!("the type of this operand of `{}` must be known here", op.as_str())).note("add a type annotation where the value is introduced"));
                return self.error(span);
            }
        }
        let (ta, tb) = (self.s.infer.shallow(ta), self.s.infer.shallow(tb));
        if self.is_scalar(ta) && self.is_scalar(tb) {
            if !self.s.infer.unify(ta, tb) {
                return self.bad_operands(op, a, b, span);
            }
            let t = self.shallow_ty(a);
            let k = self.s.infer.kind(t);
            let numeric = t.is_numeric() || k.is_some();
            let ok = if op.is_compare() {
                true
            } else if is_bitwise(bop) {
                t.is_int() || t == Ty::BOOL || k == Some(Kind::Int)
            } else if ov != Overflow::Trap {
                t.is_int() || k == Some(Kind::Int)
            } else {
                numeric
            };
            if !ok {
                return self.bad_operands(op, a, b, span);
            }
            return self.push(ExprKind::Binary(bop, ov, a, b), if op.is_compare() { Ty::BOOL } else { t }, span);
        }
        if !op.is_compare() && self.is_joined(ta, tb) {
            return self.joined(op, a, b, span);
        }
        if op.is_compare() {
            if self.scalar_view(ta) && self.scalar_view(tb) {
                if !self.s.infer.unify(ta, tb) {
                    return self.bad_operands(op, a, b, span);
                }
                return self.push(ExprKind::Binary(bop, ov, a, b), Ty::BOOL, span);
            }
            return self.compare_call(op, a, b, span);
        }
        let tr = self.operator_trait(op, false);
        self.settle_number(ta, tr, tb);
        if let Some(r) = self.operator_call(tr, None, vec![a, b], span) {
            return r;
        }
        self.bad_operands(op, a, b, span)
    }
    fn settle_number(&mut self, number: Ty, tr: DefId, other: Ty) {
        let all: &[Ty] = match self.s.infer.kind(number) {
            Some(Kind::Int) => &[Ty::I64, Ty::I32, Ty::U32, Ty::U64, Ty::USIZE, Ty::ISIZE, Ty::U8, Ty::I8, Ty::U16, Ty::I16],
            Some(Kind::Float) => &[Ty::F64, Ty::F32, Ty::F16],
            _ => return,
        };
        let p = &self.cx.p;
        let Some(other) = crate::cx::head_key(other) else { return };
        let takes = |t: &Ty| {
            let own = crate::cx::head_key(*t).and_then(|k| p.impl_index.get(&(tr, k)));
            own.is_some_and(|l| l.iter().any(|d| matches!(p.impls[d].of, ImplOf::Trait(t) if t.args.first().is_some_and(|a| crate::cx::head_key(*a) == Some(other)))))
        };
        if let Some(t) = all.iter().copied().find(takes) {
            self.s.infer.unify(number, t);
        }
    }
    fn operator_trait(&self, op: ast::BinOp, assigns: bool) -> DefId {
        let l = &self.cx.lang;
        let (plain, assigning) = match op {
            ast::BinOp::Add => (l.add, l.add_assign),
            ast::BinOp::Sub => (l.sub, l.sub_assign),
            ast::BinOp::Mul => (l.mul, l.mul_assign),
            ast::BinOp::Div => (l.div, l.div_assign),
            ast::BinOp::Rem => (l.rem, l.rem_assign),
            ast::BinOp::BitAnd => (l.bit_and, l.bit_and_assign),
            ast::BinOp::BitOr => (l.bit_or, l.bit_or_assign),
            ast::BinOp::BitXor => (l.bit_xor, l.bit_xor_assign),
            ast::BinOp::Shl => (l.shl, l.shl_assign),
            ast::BinOp::Shr => (l.shr, l.shr_assign),
            _ => (DefId::NONE, DefId::NONE),
        };
        if assigns { assigning } else { plain }
    }
    pub(super) fn bad_operands(&mut self, op: ast::BinOp, left: ExprId, right: ExprId, span: Span) -> ExprId {
        let (a, b) = (self.see_through(self.shallow_ty(left)), self.see_through(self.shallow_ty(right)));
        let (a, b) = (self.zonk(a), self.zonk(b));
        let (at, bt) = (self.span_of(left), self.span_of(right));
        let s = op.as_str();
        let compound = !op.is_compare() && self.cx.sm.text(Span::new(at.hi, bt.lo.max(at.hi))).contains('=');
        let text = |t: Ty| t == Ty::STR || matches!(t.kind(), TyKind::Adt(d, _) if d == self.cx.lang.string);
        let lender = [left, right].into_iter().find(|e| self.lends(self.shallow_ty(*e)).is_some());
        let d = if a.is_numeric() && b.is_numeric() && a != b {
            let d = Diag::error("E0207", span, format!("`{s}` needs operands of the same type, found {} and {}", self.quoted(a), self.quoted(b))).note("convert one side explicitly with `as`");
            match (wider(a), wider(b)) {
                (Some(x), Some(y)) if x < y && !compound => self.with_cast(d, at, b),
                (Some(x), Some(y)) if y < x => self.with_cast(d, bt, a),
                _ => d,
            }
        } else if op.is_compare() && a != b {
            let d = Diag::error("E0207", span, format!("cannot compare {} with {}", self.quoted(a), self.quoted(b)));
            let character = |t: Span| self.cx.sm.text(t).starts_with('\'');
            match (a, b) {
                (Ty::U8, Ty::CHAR) if character(bt) => d.note("a `str` consists of bytes: `text[i]` is a `u8`, compared with `b'x'`").insert_before(bt, "b"),
                (Ty::CHAR, Ty::U8) if character(at) => d.note("a `str` consists of bytes: `text[i]` is a `u8`, compared with `b'x'`").insert_before(at, "b"),
                (Ty::CHAR, Ty::U8) if self.cx.sm.text(bt).starts_with("b'") => d.replace(bt, self.cx.sm.text(bt)[1..].to_owned()),
                (Ty::CHAR, Ty::STR) if self.one_char(bt) => d.note("single quotes are for one character").replace(bt, self.requoted(bt, "'")),
                (Ty::U8, Ty::STR) if self.one_char(bt) => d.note("a byte is written `b'x'`").replace(bt, self.requoted(bt, "b'")),
                (Ty::U8, Ty::CHAR) => d.note("convert the byte with `as char`"),
                _ if let Some(e) = lender => self.told_who_compares(d, op, e),
                _ if self.is_lang(a, self.cx.lang.option) => d.note("compare with `Some(..)`, or get the value with `else { .. }`"),
                _ => d,
            }
        } else if op == ast::BinOp::Add && text(a) {
            let d = Diag::error("E0207", span, "text is not joined with `+`").note("write an interpolated string `\"{a}{b}\"`, or append to a `String` with `s.push_str(text)`");
            let (from, to) = (self.cx.sm.text(at), self.cx.sm.text(bt));
            if compound && !from.is_empty() && !to.is_empty() {
                let push = if b == Ty::CHAR { "push" } else { "push_str" };
                d.replace(span, format!("{from}.{push}({to})"))
            } else {
                d
            }
        } else {
            let d = Diag::error("E0207", span, format!("`{s}` cannot be applied to {} and {}", self.quoted(a), self.quoted(b)));
            match s.trim_end_matches(['%', '|']) {
                plain if matches!(a.kind(), TyKind::Simd(..)) && s.len() == 2 && matches!(plain, "+" | "-" | "*") => {
                    let d = d.note("`+`, `-` and `*` of vectors wrap in every lane, `add_saturating` and `sub_saturating` stop at the ends of the type");
                    let between = Span::new(at.hi, bt.lo.max(at.hi));
                    if s.ends_with('%') { d.replace(between, self.cx.sm.text(between).replacen(s, plain, 1)) } else { d }
                }
                _ if compound && let Some(why) = self.why_only_read(left) => d.note(why),
                _ if let Some(e) = lender => self.told_what_is_lent(d, e),
                "*" if let Some(why) = self.wrong_sizes(a, b) => d.note(why),
                _ => d,
            }
        };
        self.diags.push(d);
        let t = match a.kind() {
            _ if op.is_compare() => Ty::BOOL,
            TyKind::Simd(..) if a == b && matches!(s.trim_end_matches(['%', '|']), "+" | "-" | "*") => a,
            _ => Ty::ERROR,
        };
        self.push(ExprKind::Error, t, span)
    }
    pub fn operator_call(&mut self, tr: DefId, name: Option<Symbol>, ids: Vec<ExprId>, span: Span) -> Option<ExprId> {
        let methods = &self.cx.p.traits.get(&tr)?.methods;
        let (_, m) = *match name {
            Some(n) => methods.iter().find(|m| m.0 == n)?,
            None => methods.first()?,
        };
        let t = self.see_through(self.shallow_ty(ids[0]));
        let n = self.cx.p.traits[&tr].generics.params.len() - 1;
        let args: Vec<Ty> = (0..n).map(|i| if i == 0 && ids.len() > 1 { self.see_through(self.shallow_ty(ids[1])) } else { self.s.infer.fresh(Kind::Any, span) }).collect();
        if [self.cx.lang.shl, self.cx.lang.shr, self.cx.lang.shl_assign, self.cx.lang.shr_assign].contains(&tr) && self.s.infer.kind(args[0]) == Some(Kind::Int) {
            self.s.infer.unify(args[0], Ty::U32);
        }
        let wanted = TraitRef { def: tr, args: intern_tys(&args) };
        match self.select(t, wanted) {
            Sel::None => return None,
            Sel::Unknown => self.pending.push(Obligation { ty: t, trait_: wanted, span, depth: 0 }),
            _ => {}
        }
        let target = self.trait_target(tr, m, t, Some(args), span);
        let sig = &self.cx.p.fns[&target.def];
        let mut inst = target.inst;
        for _ in inst.len()..sig.generics.params.len() {
            inst.push(self.s.infer.fresh(Kind::Any, span));
        }
        if sig.params.len() != ids.len() {
            return None;
        }
        let ids: Vec<ExprId> = ids
            .iter()
            .zip(&sig.params)
            .map(|(e, p)| {
                let to = p.ty.subst(&inst);
                let to = self.normalize(to);
                if p.mode == Mode::Read { self.read_as(*e, to) } else { self.coerce(*e, to) }
            })
            .collect();
        Some(self.finish_call(target.def, target.trait_, sig, inst, &ids, vec![], span, span))
    }
    fn compare_call(&mut self, op: ast::BinOp, a: ExprId, b: ExprId, span: Span) -> ExprId {
        use ast::BinOp as B;
        let (ta, tb) = (self.see_through(self.shallow_ty(a)), self.see_through(self.shallow_ty(b)));
        let equality = matches!(op, B::Eq | B::Ne);
        let l = &self.cx.lang;
        let (tr, name) = if equality { (l.eq, "Eq") } else { (l.ord, "Ord") };
        if !self.s.infer.unify(ta, tb) {
            return self.bad_operands(op, a, b, span);
        }
        if tr.is_none() {
            self.diags.push(Diag::error("E0199", span, format!("the standard library does not define `{name}`")));
            return self.push(ExprKind::Error, Ty::BOOL, span);
        }
        let method = match op {
            B::Eq => sym::EQ_FN,
            B::Ne => sym::NE_FN,
            B::Lt => sym::LT_FN,
            B::Le => sym::LE_FN,
            B::Gt => sym::GT_FN,
            _ => sym::GE_FN,
        };
        self.operator_call(tr, Some(method), vec![a, b], span).unwrap_or_else(|| {
            let t = self.zonk(ta);
            let what = if equality { "compared with `==`" } else { "ordered" };
            let d = Diag::error("E0240", span, format!("`{}` cannot be {what}: it does not implement `{name}`", self.show(t)));
            let d = match t.kind() {
                TyKind::Param(_, p) => d.note(format!("add the bound `{p}: {name}`")),
                _ => self.suggest_derive(d, t, tr),
            };
            self.diags.push(d);
            self.push(ExprKind::Error, Ty::BOOL, span)
        })
    }

    pub fn is_place(&self, e: ExprId) -> bool {
        match self.body.exprs[e].kind {
            ExprKind::Local(_) => true,
            ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } => self.is_place(b) || matches!(self.shallow_ty(b).kind(), TyKind::Slice(_) | TyKind::Str | TyKind::MutRef(_)),
            ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::StringToStr | Coercion::ToView | Coercion::Behind, b) => self.is_place(b),
            ExprKind::Const(..) | ExprKind::Comptime(_) | ExprKind::Coerce(Coercion::Through, _) => true,
            _ => false,
        }
    }

    pub(super) fn repeatable(&self, e: ExprId) -> bool {
        match self.body.exprs[e].kind {
            ExprKind::Local(_) | ExprKind::Int(_) | ExprKind::Const(..) | ExprKind::ConstParam(_) => true,
            ExprKind::Field(b, _) | ExprKind::Coerce(_, b) | ExprKind::Len(b) => self.repeatable(b),
            ExprKind::Index(b, i) | ExprKind::Binary(_, _, b, i) => self.repeatable(b) && self.repeatable(i),
            _ => false,
        }
    }
    fn assignable(&mut self, p: ExprId) -> bool {
        let e = self.body.exprs[p];
        if self.shallow_ty(p) == Ty::ERROR {
            return true;
        }
        if let ExprKind::Slice { .. } = e.kind {
            self.diags.push(Diag::error("E0208", e.span, "a slice cannot be assigned to: it is a view of its elements, not a variable").note("assign the elements one by one in a loop"));
            return false;
        }
        let ok = matches!(e.kind, ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Coerce(Coercion::Through, _));
        if !ok {
            self.diags.push(Diag::error("E0208", e.span, "this expression cannot be assigned to"));
        }
        ok
    }
    fn part_to_assign(&mut self, place: ast::ExprId, writes: &mut Vec<Stmt>) -> PatId {
        let span = self.ast.exprs[place].span;
        match self.ast.exprs[place].kind {
            E::Tuple(parts) if !parts.is_empty() => {
                let pats: Vec<PatId> = self.ast.expr_lists[parts].iter().map(|x| self.part_to_assign(*x, writes)).collect();
                let tys: Vec<Ty> = pats.iter().map(|p| self.body.pats[*p].ty).collect();
                let pats = self.body.pat_lists.extend(pats);
                self.body.pats.push(Pat { kind: PatKind::Tuple(pats), ty: Ty::tuple(&tys), span })
            }
            E::Path(p) if self.ast.single_ident(p).is_some_and(|i| i.sym == sym::UNDERSCORE) => {
                let ty = self.s.infer.fresh(Kind::Any, span);
                self.body.pats.push(Pat { kind: PatKind::Wild, ty, span })
            }
            _ => {
                let p = self.expr(place, NO);
                let p = self.read_from(p).unwrap_or(p);
                let p = self.given_place(p);
                let t = if self.assignable(p) { self.shallow_ty(p) } else { Ty::ERROR };
                let t = if let TyKind::MutRef(x) = t.kind() { x } else { t };
                let local = self.local(sym::UNDERSCORE, t, false, LocalKind::Var, span);
                let value = self.push(ExprKind::Local(local), t, span);
                let kind = StmtKind::Expr(self.push(ExprKind::Assign { place: p, value }, Ty::UNIT, span));
                writes.push(Stmt { kind, span });
                self.body.pats.push(Pat { kind: PatKind::Bind { local, sub: PatId::NONE }, ty: t, span })
            }
        }
    }
    fn assign_parts(&mut self, places: ast::ExprId, value: ast::ExprId, span: Span) -> ExprId {
        let mut writes = vec![];
        let pat = self.part_to_assign(places, &mut writes);
        let init = self.give(value, self.body.pats[pat].ty);
        let first = Stmt { kind: StmtKind::Let { pat, init, els: ExprId::NONE, mode: Mode::Move }, span };
        let stmts = self.body.stmts.extend(std::iter::once(first).chain(writes));
        self.push(ExprKind::Block { stmts, tail: ExprId::NONE }, Ty::UNIT, span)
    }
    #[cold]
    fn undeclared(&mut self, name: ast::Ident, value: ast::ExprId, span: Span) -> ExprId {
        self.expr(value, NO);
        self.unknown_value(name);
        let d = self.diags.last_mut().unwrap();
        if d.fix.is_empty() && d.notes.is_empty() {
            d.notes.push(format!("a new variable is declared with `var {0} = ..`, or `let {0} = ..` if it never changes", name.sym));
        }
        let l = self.local(name.sym, Ty::ERROR, true, LocalKind::Var, name.span);
        self.bind(name.sym, l);
        self.push(ExprKind::Error, Ty::UNIT, span)
    }
    fn assign(&mut self, op: Option<ast::BinOp>, place: ast::ExprId, value: ast::ExprId, span: Span) -> ExprId {
        if let E::Path(p) = self.ast.exprs[place].kind
            && op.is_none()
            && self.ast.single_ident(p).is_some_and(|i| i.sym == sym::UNDERSCORE)
        {
            let v = self.expr(value, NO);
            return self.to_unit(v);
        }
        if let E::Tuple(parts) = self.ast.exprs[place].kind
            && op.is_none()
            && !parts.is_empty()
        {
            return self.assign_parts(place, value, span);
        }
        if let E::Path(p) = self.ast.exprs[place].kind
            && let Some(name) = self.ast.single_ident(p)
            && op.is_none()
            && name.sym != sym::SELF_VALUE
            && self.value_name(name, NO).is_none()
        {
            return self.undeclared(name, value, span);
        }
        if let Some(r) = self.assign_named_parts(op, place, value, span) {
            return r;
        }
        let p = self.expr(place, NO);
        let p = self.read_from(p).unwrap_or(p);
        let p = self.to_change(p);
        if p == self.veiled {
            let name = self.cx.sm.text(self.ast.exprs[place].span);
            let d = self.diags.last_mut().unwrap();
            d.msg = format!("`{name}` is ghost: only ghost code can change it");
            d.notes = vec![];
            d.fix.push((Span::new(span.lo, span.lo), "ghost ".into()));
        }
        let p = if op.is_some() { self.opened(p, Mode::Mut) } else { p };
        let p = self.given_place(p);
        let t = self.shallow_ty(p);
        if !self.assignable(p) {
            self.expr(value, NO);
            return self.push(ExprKind::Error, Ty::UNIT, span);
        }
        let Some(op) = op else {
            let t = if let TyKind::MutRef(x) = t.kind() { x } else { t };
            let v = self.give(value, t);
            if self.is_lasting(p) {
                self.keep_as_written(v);
            }
            return self.push(ExprKind::Assign { place: p, value: v }, Ty::UNIT, span);
        };
        let (bop, ov) = overflow(op);
        let hint = if is_shift(bop) { NO } else { self.hint_of_operand(value, t) };
        let v = self.expr(value, hint);
        let tv = self.shallow_ty(v);
        if t == Ty::ERROR || tv == Ty::ERROR {
            return self.push(ExprKind::Error, Ty::UNIT, span);
        }
        if self.is_scalar(t) {
            let int = |k: Ty, s: &Self| k.is_int() || s.s.infer.kind(k) == Some(Kind::Int);
            let ok = if is_shift(bop) {
                int(t, self) && int(tv, self)
            } else {
                self.s.infer.unify(t, tv) && if is_bitwise(bop) { int(t, self) || t == Ty::BOOL } else { (ov == Overflow::Trap || int(t, self)) && (t.is_numeric() || self.s.infer.kind(t).is_some()) }
            };
            if !ok {
                self.bad_operands(op, p, v, span);
                return self.push(ExprKind::Error, Ty::UNIT, span);
            }
            return self.push(ExprKind::AssignOp { op: bop, ov, place: p, value: v }, Ty::UNIT, span);
        }
        if let Some(r) = self.operator_call(self.operator_trait(op, true), None, vec![p, v], span) {
            return r;
        }
        if !self.repeatable(p) {
            let l = self.local(sym::EMPTY, t, true, LocalKind::MutBorrow, span);
            let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local: l, sub: PatId::NONE }, ty: t, span });
            let again = self.push(ExprKind::Local(l), t, self.span_of(p));
            let r = self.operator(op, again, v, span);
            let r = self.coerce(r, t);
            let place = self.push(ExprKind::Local(l), t, self.span_of(p));
            let body = self.push(ExprKind::Assign { place, value: r }, Ty::UNIT, span);
            let arms = self.body.arms.extend([Arm { pat, guard: ExprId::NONE, body }]);
            return self.push(ExprKind::Match { scrut: p, mode: Mode::Mut, arms }, Ty::UNIT, span);
        }
        if self.is_joined(t, tv) {
            return self.assign_joined(op, place, p, v, span);
        }
        let again = self.expr(place, NO);
        let r = self.operator(op, again, v, span);
        let r = self.coerce(r, t);
        self.push(ExprKind::Assign { place: p, value: r }, Ty::UNIT, span)
    }

    fn cast(&mut self, x: ast::ExprId, t: ast::TyId, span: Span) -> ExprId {
        let to = self.lower_ty(t);
        let v = self.expr(x, NO);
        self.settle();
        let from = self.shallow_ty(v);
        if from == Ty::ERROR || to == Ty::ERROR {
            return self.push(ExprKind::Error, to, span);
        }
        if from == Ty::NEVER {
            return self.coerce(v, to);
        }
        let kind = self.s.infer.kind(from);
        if kind == Some(Kind::Any) && !self.s.infer.unify(from, to) {
            return self.error(span);
        }
        if let ExprKind::Int(n) = self.body.exprs[v].kind
            && kind == Some(Kind::Int)
        {
            let fits = match to.kind() {
                TyKind::Int(i) => (crate::types::int_min(i)..=crate::types::int_max(i)).contains(&n),
                TyKind::Float(_) => true,
                _ => false,
            };
            if fits {
                self.s.infer.unify(from, to);
                self.body.exprs[v].span = span;
                return v;
            }
        }
        let numeric = |t: Ty| t.is_numeric();
        let is_one_number = numeric(from) || matches!(from.kind(), TyKind::Bool | TyKind::Char | TyKind::Ptr(_));
        if from == to && kind.is_none() && !is_one_number {
            return v;
        }
        let in_std = self.cx.in_std(self.owner);
        if kind == Some(Kind::Int) && to == Ty::CHAR && matches!(self.body.exprs[v].kind, ExprKind::Int(0..=255)) {
            self.s.infer.unify(from, Ty::U8);
            return self.push(ExprKind::Cast(v), to, span);
        }
        let ok = match (from.kind(), to.kind()) {
            (_, _) if kind.is_some() => numeric(to),
            (TyKind::Bool | TyKind::Char, TyKind::Int(_)) => true,
            (TyKind::Int(i), TyKind::Char) => i == IntTy::U8 || in_std,
            (TyKind::Ptr(_), TyKind::Ptr(_)) => true,
            (TyKind::Adt(d, _), TyKind::Int(_)) => {
                let a = &self.cx.p.adts[&d];
                a.is_enum && a.variants.iter().all(|v| v.fields.is_empty())
            }
            _ => numeric(from) && numeric(to) || from == to && is_one_number,
        };
        if !ok {
            let d = Diag::error("E0209", span, format!("`{}` cannot be converted to `{}` with `as`", self.show(from), self.show(to)));
            let is_number = matches!(from.kind(), TyKind::Int(_)) || kind == Some(Kind::Int);
            self.diags.push(if to == Ty::CHAR && is_number { d.note("not every number is a character: `char.from_u32(x)` gives `None` for the others, and a `u8` can be converted") } else { d });
            return self.error(span);
        }
        self.push(ExprKind::Cast(v), to, span)
    }

    fn chosen(&self, list: ast::ExprId, want: Ty) -> Ty {
        match self.ast.exprs[list].kind {
            E::Paren(x) => self.chosen(x, want),
            E::Array(es) if !matches!(self.hint_kind(want), None | Some(TyKind::Slice(_))) && !self.s.infer.is_open(want) && crate::resolve::is_copy(&self.cx.p, self.s.infer.shallow(want)) => Ty::array(want, es.len() as u64),
            _ => NO,
        }
    }
    fn position(&mut self, e: ast::ExprId) -> ExprId {
        if e.is_none() {
            return ExprId::NONE;
        }
        let v = self.expr(e, Ty::USIZE);
        if matches!(self.shallow_ty(v).kind(), TyKind::Int(i) if !i.signed()) { v } else { self.coerce(v, Ty::USIZE) }
    }
    fn index(&mut self, b: ast::ExprId, i: ast::ExprId, want: Ty, span: Span) -> ExprId {
        let mut whole = i;
        while let E::Paren(x) = self.ast.exprs[whole].kind {
            whole = x;
        }
        let wanted = if let E::Range { .. } = self.ast.exprs[whole].kind { NO } else { self.chosen(b, want) };
        let mut base = self.expr(b, wanted);
        let mut t = self.shallow_ty(base);
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.settle();
            t = self.shallow_ty(base);
        }
        if t == Ty::ERROR {
            self.expr(i, NO);
            return self.error(span);
        }
        if let TyKind::MutRef(x) = t.kind() {
            base = self.push(ExprKind::Coerce(Coercion::Through, base), x, self.span_of(base));
            t = self.s.infer.shallow(x);
        }
        if let Some(lent) = self.lent_to_index(base) {
            base = lent;
            t = self.shallow_ty(base);
        }
        let shared = if let TyKind::Array(..) = t.kind() { self.read_from(base) } else { None };
        if let TyKind::Array(..) = t.kind() {
        } else if let Some(v) = self.as_view(base, t) {
            base = v;
            t = self.body.exprs[base].ty;
        }
        let el = match t.kind() {
            TyKind::Slice(x) | TyKind::Array(x, _) => x,
            TyKind::Str => Ty::U8,
            TyKind::Infer(_) => {
                self.diags.push(Diag::error("E0201", self.span_of(base), "the type of this value must be known before it can be indexed"));
                self.expr(i, NO);
                return self.error(span);
            }
            _ => return self.index_call(base, t, i, span),
        };
        let ispan = self.ast.exprs[i].span;
        let view = if t == Ty::STR { Ty::STR } else { Ty::slice(el) };
        if let E::Range { lo, hi, inclusive } = self.ast.exprs[whole].kind {
            let (lo, hi) = (self.position(lo), self.position(hi));
            return self.push(ExprKind::Slice { base, lo, hi, inclusive }, view, span);
        }
        if let E::Unary(ast::UnOp::Neg, x) = self.ast.exprs[whole].kind
            && let E::Int { .. } = self.ast.exprs[x].kind
        {
            let shown = self.cx.sm.text(self.span_of(base));
            let back = self.cx.sm.text(self.ast.exprs[x].span);
            self.diags.push(Diag::error("E0222", ispan, "an index is counted from the start, so it cannot be negative").note(format!("counted from the end: `{shown}[{shown}.len - {back}]`, or `.last()` for the last element as an `Option`")));
            return self.push(ExprKind::Error, el, span);
        }
        let ix = self.expr(i, Ty::USIZE);
        let ti = self.shallow_ty(ix);
        if self.is_range(ti) {
            if !matches!(self.body.exprs[ix].kind, ExprKind::Local(_)) {
                self.diags.push(Diag::error("E0200", ispan, "bind this range to a variable before slicing with it"));
                return self.push(ExprKind::Error, view, span);
            }
            let TyKind::Adt(_, ends) = ti.kind() else { unreachable!() };
            let of = self.s.infer.shallow(ends[0]);
            if !matches!(of.kind(), TyKind::Int(i) if !i.signed()) && !self.s.infer.unify(of, Ty::USIZE) {
                self.diags.push(Diag::error("E0200", ispan, format!("the ends of a slice must be unsigned, such as `usize`, found `{}`", self.show(ti))));
                return self.push(ExprKind::Error, view, span);
            }
            let kind = self.body.exprs[ix].kind;
            let l = &self.cx.lang;
            let (start, end) = if self.is_lang(ti, l.range_from) {
                (Some(0), None)
            } else if self.is_lang(ti, l.range_to) {
                (None, Some(0))
            } else {
                (Some(0), Some(1))
            };
            let inclusive = self.is_lang(ti, l.range_inclusive);
            let of = self.s.infer.shallow(of);
            let mut part = |i: Option<u32>| match i {
                Some(i) => {
                    let r = self.push(kind, ti, ispan);
                    self.push(ExprKind::Field(r, i), of, ispan)
                }
                None => ExprId::NONE,
            };
            let (lo, hi) = (part(start), part(end));
            return self.push(ExprKind::Slice { base, lo, hi, inclusive }, view, span);
        }
        let unsigned = matches!(ti.kind(), TyKind::Int(i) if !i.signed());
        if ti.is_int() && !unsigned {
            self.diags.push(Diag::error("E0200", ispan, format!("an index must be unsigned, such as `usize`, found `{}`", self.show(ti))).note("convert it with `as usize`"));
            let d = self.diags.pop().unwrap();
            let d = self.with_cast(d, ispan, Ty::USIZE);
            self.diags.push(d);
            return self.push(ExprKind::Error, el, span);
        }
        let ix = if unsigned { ix } else { self.coerce(ix, Ty::USIZE) };
        match shared {
            Some(place) => {
                let element = self.push(ExprKind::Index(place, ix), el, span);
                self.copied_out(element)
            }
            None => {
                let element = self.push(ExprKind::Index(base, ix), el, span);
                self.indexed.push(element);
                match self.s.infer.shallow(el).kind() {
                    TyKind::MutRef(x) => self.push(ExprKind::Coerce(Coercion::Through, element), x, span),
                    _ => element,
                }
            }
        }
    }
    pub fn range_ends(&mut self, lo: ast::ExprId, hi: ast::ExprId, want: Ty, span: Span) -> (ExprId, ExprId, Ty) {
        let one = |s: &mut Self, e: ast::ExprId, t: Ty| if e.is_some() { s.expr(e, t) } else { ExprId::NONE };
        let a = one(self, lo, want);
        let ta = if a.is_some() { self.shallow_ty(a) } else { want };
        let b = one(self, hi, if ta != NO && ta.is_int() { ta } else { want });
        let t = if want != NO {
            want
        } else if a.is_some() {
            ta
        } else if b.is_some() {
            self.shallow_ty(b)
        } else {
            Ty::USIZE
        };
        let t2 = if t == Ty::ERROR && b.is_some() { self.shallow_ty(b) } else { t };
        let a = if a.is_some() { self.coerce(a, t2) } else { a };
        let b = if b.is_some() { self.coerce(b, t2) } else { b };
        let t = self.s.infer.shallow(t2);
        match self.s.infer.kind(t) {
            Some(Kind::Int) => self.counted.push((t, span, RANGE)),
            _ => self.counts(t, span, RANGE),
        }
        (a, b, t)
    }
    pub(super) fn counts(&mut self, t: Ty, span: Span, what: &str) {
        if !(t.is_int() || self.is_generic_int(t) || t == Ty::CHAR && what == RANGE || t == Ty::ERROR || self.s.infer.kind(t).is_some()) {
            self.diags.push(Diag::error("E0200", span, format!("{what}, found {}", self.quoted(t))));
        }
    }
    pub(super) fn is_generic_int(&self, t: Ty) -> bool {
        let int = self.cx.lang.int;
        t.has(flags::PARAM) && int.is_some() && crate::resolve::in_env(&self.cx.p, &self.generics.bounds, t, TraitRef { def: int, args: &[] })
    }
    fn range(&mut self, lo: ast::ExprId, hi: ast::ExprId, inclusive: bool, want: Ty, span: Span) -> ExprId {
        let hint = match self.hint_kind(want) {
            Some(TyKind::Adt(_, args)) if self.is_range(self.s.infer.shallow(want)) => args[0],
            _ => NO,
        };
        let hint = if hint != NO && self.s.infer.is_open(hint) { NO } else { hint };
        let (lo, hi, t) = self.range_ends(lo, hi, hint, span);
        let l = &self.cx.lang;
        let (d, name) = match (lo.is_some(), hi.is_some()) {
            (true, true) if inclusive => (l.range_inclusive, "RangeInclusive"),
            (true, true) => (l.range, "Range"),
            (true, false) => (l.range_from, "RangeFrom"),
            (false, true) if !inclusive => (l.range_to, "RangeTo"),
            _ => {
                self.diags.push(Diag::error("E0200", span, "a range without a start can only be used for slicing"));
                return self.error(span);
            }
        };
        let ty = self.cx.lang_adt(d, name, &[t], span, &mut self.diags);
        self.push(ExprKind::Range { lo, hi, inclusive }, ty, span)
    }
    pub fn is_range(&self, t: Ty) -> bool {
        self.is_lang(t, self.cx.lang.range) || self.is_lang(t, self.cx.lang.range_inclusive) || self.is_lang(t, self.cx.lang.range_from) || self.is_lang(t, self.cx.lang.range_to)
    }

    fn array(&mut self, es: List<ast::ExprId>, want: Ty, span: Span) -> ExprId {
        let hint = self.hint_kind(want);
        let vec = match hint {
            Some(TyKind::Adt(d, args)) if d == self.cx.lang.vec => Some(args[0]),
            Some(TyKind::Slice(x)) if self.early.is_some() => Some(x),
            _ => None,
        };
        let mut el = match hint {
            Some(TyKind::Array(x, _) | TyKind::Slice(x)) => x,
            _ => vec.unwrap_or(NO),
        };
        let mut ids = self.take_ids();
        let mut stmts = vec![];
        let spreads = self.spreads(es);
        if spreads {
            el = self.spread_out(es, el, &mut stmts, &mut ids);
        }
        for x in if spreads { &[][..] } else { &self.ast.expr_lists[es] } {
            if let E::Place(place) = self.ast.exprs[*x].kind {
                if el == NO {
                    el = self.s.infer.fresh(Kind::Any, span);
                }
                ids.push(self.lent_part(place, el));
                continue;
            }
            let v = if el == NO {
                let v = self.expr(*x, NO);
                if self.shallow_ty(v) != Ty::NEVER {
                    el = self.shallow_ty(v);
                }
                v
            } else {
                self.expr_to(*x, el)
            };
            self.hand_over(*x, v);
            ids.push(v);
        }
        if el == NO {
            el = self.s.infer.fresh(Kind::Any, span);
        }
        let n = ids.len() as u64;
        let l = self.body.expr_lists.extend(ids.iter().copied());
        self.give_ids(ids);
        if vec.is_some() {
            if n > 0 {
                self.need_alloc(span, "a `Vec` with elements");
            }
            let ty = Ty::adt(self.cx.lang.vec, &[el]);
            let list = self.push(ExprKind::VecLit(l), ty, span);
            return self.with_before(stmts, list, span);
        }
        let list = self.push(ExprKind::Array(l), Ty::array(el, n), span);
        self.with_before(stmts, list, span)
    }
    fn empty_string(&mut self, span: Span) -> ExprId {
        let value = self.push(ExprKind::VecLit(List::EMPTY), Ty::adt(self.cx.lang.vec, &[Ty::U8]), span);
        let fields = self.body.field_inits.extend([FieldInit { field: 0, mode: Mode::Move, value }]);
        self.push(ExprKind::Adt { variant: 0, fields, base: ExprId::NONE }, Ty::adt(self.cx.lang.string, &[]), span)
    }
    fn repeat(&mut self, v: ast::ExprId, n: ast::ExprId, want: Ty, span: Span) -> ExprId {
        let hint = self.hint_kind(want);
        let item = match hint {
            Some(TyKind::Adt(d, args)) if d == self.cx.lang.vec => Some(args[0]),
            Some(TyKind::Slice(x)) if self.early.is_some() => Some(x),
            _ => None,
        };
        if let Some(item) = item {
            let value = self.expr_to(v, item);
            self.hand_over(v, value);
            let n = self.expr_to(n, Ty::USIZE);
            self.need_alloc(span, "a `Vec` with elements");
            let list = self.push(ExprKind::VecRepeat(value, n), Ty::adt(self.cx.lang.vec, &[item]), span);
            self.repeated.push(list);
            return list;
        }
        let el = match hint {
            Some(TyKind::Slice(x) | TyKind::Array(x, _)) => x,
            _ => NO,
        };
        let v = if el == NO { self.expr(v, NO) } else { self.expr_to(v, el) };
        let env = self.env();
        let count = self.cx.array_length(self.ast, env, n, &mut Sink { diags: &mut self.diags, infer: Some(&mut self.s.infer) });
        let el = self.body.exprs[v].ty;
        let array = self.push(ExprKind::Repeat(v, count), Ty::new(TyKind::Array(el, count)), span);
        self.repeated.push(array);
        array
    }
    pub fn need_alloc(&mut self, span: Span, what: &str) {
        let a = self.cx.lang.alloc;
        if a.is_none() {
            return;
        }
        let s = Ty::new(TyKind::Service(a, &[]));
        let before = self.diags.len();
        self.use_service(s, span, None);
        if self.diags.len() > before {
            let d = &mut self.diags[before];
            d.msg = format!("{what} allocates, which needs the service `Alloc`");
        }
    }

    pub fn is_interp(&self, e: ast::ExprId) -> bool {
        match self.ast.exprs[e].kind {
            E::Interp(_) => true,
            E::Paren(x) => self.is_interp(x),
            _ => false,
        }
    }
    pub fn scratch_interp(&mut self, e: ast::ExprId, to: Ty) -> ExprId {
        match self.ast.exprs[e].kind {
            E::Interp(parts) => {
                let span = self.ast.exprs[e].span;
                if self.is_c_text(to) {
                    return self.c_interp(parts, true, span);
                }
                let v = self.interp(parts, true, NO, span);
                self.coerce(v, to)
            }
            E::Paren(x) => self.scratch_interp(x, to),
            _ => unreachable!(),
        }
    }
    pub fn c_function(&mut self, t: Ty) -> Option<Tys> {
        let (d, args) = (t != NO).then(|| self.s.infer.shallow(t).as_adt())??;
        (self.cx.p.lang.items.get(&sym::C_FUNCTION) == Some(&d)).then_some(args)
    }
    fn entry_for_c(&mut self, e: ast::ExprId, want: Ty) -> Option<ExprId> {
        let span = self.ast.exprs[e].span;
        if let E::Closure { .. } = self.ast.exprs[e].kind {
            self.diags.push(Diag::error("E0720", span, "C cannot call a closure: the address of a function carries no captured values").note("declare it as `foreign fn name(..) { .. }` and pass `name`"));
            return Some(self.error(span));
        }
        let Some((super::path::Value::Fn(d), _)) = self.function_value(e) else { return None };
        let sig = &self.cx.p.fns[&d];
        let name = self.cx.name(d);
        let by_address = match (&sig.c, sig.place.as_deref()) {
            (Some(CFn::Called { by_address, .. }), _) => *by_address,
            (Some(CFn::Imported), Some((_, by_address))) => *by_address,
            (c, _) => {
                let is_import = *c == Some(CFn::Imported);
                let what = if is_import { "says more in its declaration than the type of a C function can" } else { "is a function of Dream, which C cannot call" };
                let note = if is_import { "`out`, `fails`, `requires`, `...` and a callback with `user` belong to the call: declare it a second time without them, under another name with `@symbol`".to_string() } else { format!("write `foreign fn {name}(..)` where it is defined") };
                self.diags.push(Diag::error("E0720", span, format!("`{name}` {what}")).label(def_span(self.cx, d), "defined here").note(note));
                return Some(self.error(span));
            }
        };
        if let Some(why) = self.cx.said_only_in_a_header(d, sig) {
            let d = Diag::error("E0720", span, format!("`{name}` {why}, which the type of a C function does not say")).label(def_span(self.cx, d), "defined here");
            self.diags.push(d.note("others call it by its name: for an address write a `foreign fn` without `pub` that takes what C passes, such as `ptr<T>` and a length"));
            return Some(self.error(span));
        }
        let inst = self.fresh_args(&sig.generics);
        self.require_of_a_value(sig, &inst, span);
        let given: Vec<Ty> = sig.params.iter().enumerate().map(|(i, p)| {
            let t = p.ty.subst(&inst);
            match t.kind() {
                TyKind::View(x) | TyKind::Slice(x) => Ty::ptr(x),
                TyKind::Str => Ty::ptr(Ty::U8),
                _ if p.mode == Mode::Mut || i < 64 && by_address >> i & 1 != 0 => Ty::ptr(t),
                _ => t,
            }
        }).collect();
        let (function, _) = self.s.infer.shallow(want).as_adt()?;
        let made = Ty::adt(function, &[Ty::tuple(&given), sig.ret.subst(&inst)]);
        if !self.s.infer.unify(want, made) {
            self.mismatch(span, want, made);
            return Some(self.error(span));
        }
        let ps: Vec<(Mode, Ty)> = sig.params.iter().map(|p| (p.mode, p.ty.subst(&inst))).collect();
        let ty = Ty::func(FnKind::Many, &ps, sig.ret.subst(&inst), &[], &[]);
        let f = self.push(ExprKind::FnItem(d, intern_tys(&inst)), ty, span);
        let args = self.body.expr_lists.extend([f]);
        Some(self.push(ExprKind::Intrinsic { op: Intrinsic::ForeignEntry, targs: intern_tys(&[ty]), args }, made, span))
    }
    fn is_c_text(&mut self, t: Ty) -> bool {
        t != NO && self.s.infer.shallow(t).as_adt().is_some_and(|(d, _)| self.cx.p.lang.items.get(&sym::CSTR) == Some(&d))
    }
    fn is_wide_text(&mut self, t: Ty) -> bool {
        t != NO && self.s.infer.shallow(t).as_adt().is_some_and(|(d, _)| self.cx.p.lang.items.get(&sym::WSTR) == Some(&d))
    }
    fn wide_literal(&mut self, s: Symbol, span: Span) -> ExprId {
        self.refuse_zero(s, span);
        let text = self.push(ExprKind::Wide(Symbol::intern(&format!("{s}\0"))), Ty::slice(Ty::U16), span);
        self.c_text(sym::C_WIDE, text, span)
    }
    fn refuse_zero(&mut self, s: Symbol, span: Span) {
        if s.as_str().contains('\0') {
            self.diags.push(Diag::error("E0719", span, "a text for C ends at its first zero, so it cannot have one inside"));
        }
    }
    fn c_text(&mut self, made_by: Symbol, text: ExprId, span: Span) -> ExprId {
        let Some(d) = self.cx.p.lang.items.get(&made_by).copied() else { return self.error(span) };
        let sig = &self.cx.p.fns[&d];
        self.finish_call(d, false, sig, vec![], &[text], vec![], span, span)
    }
    fn c_literal(&mut self, s: Symbol, span: Span) -> ExprId {
        self.refuse_zero(s, span);
        let text = self.push(ExprKind::Str(Symbol::intern(&format!("{s}\0"))), Ty::STR, span);
        self.c_text(sym::C_LITERAL, text, span)
    }
    fn c_interp(&mut self, parts: List<ast::InterpPart>, scratch: bool, span: Span) -> ExprId {
        let text = self.interp_ended(parts, scratch, NO, span, true);
        self.c_text(sym::C_TEXT, text, span)
    }
    fn interp(&mut self, parts: List<ast::InterpPart>, scratch: bool, want: Ty, span: Span) -> ExprId {
        self.interp_ended(parts, scratch, want, span, false)
    }
    fn interp_ended(&mut self, parts: List<ast::InterpPart>, scratch: bool, want: Ty, span: Span, ended: bool) -> ExprId {
        let scratch = scratch && self.early.is_none();
        let mut out = vec![];
        for p in &self.ast.interp[parts] {
            out.push(match *p {
                ast::InterpPart::Lit(s) => InterpPart::Lit(s),
                ast::InterpPart::Expr { value, spec } => {
                    let v = if self.is_interp(value) { self.scratch_interp(value, NO) } else { self.expr(value, NO) };
                    if spec != sym::EMPTY && format_spec(spec.as_str()).is_none() {
                        self.diags.push(Diag::error("E0240", self.span_of(v), format!("`{spec}` is not a valid format")).note("a format is `[[fill]align][+][#][0][width][.precision][kind]`, for example `>10`, `08x`, `.3` or `?`"));
                    }
                    InterpPart::Expr { value: v, spec, method: Callee::Trait { method: DefId::NONE, self_ty: self.body.exprs[v].ty, args: &[] } }
                }
            });
        }
        if ended {
            out.push(InterpPart::Lit(Symbol::intern("\0")));
        }
        let parts = self.body.interp.extend(out);
        let owned = want != NO && self.is_lang(self.s.infer.shallow(want), self.cx.lang.string);
        if !scratch {
            self.need_alloc(span, "an interpolated string that is kept");
        }
        let ty = if owned && !scratch { Ty::adt(self.cx.lang.string, &[]) } else { Ty::STR };
        let e = self.push(ExprKind::Interp { parts, scratch }, ty, span);
        self.interps.push(e);
        self.shows_texts = true;
        if scratch {
            let alloc = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
            self.open_text.push((e, self.services.contains(&alloc)));
        }
        e
    }
    pub fn end_text(&mut self, (from, yields): (usize, u32)) {
        if yields == self.yields {
            self.open_text.truncate(from);
            return;
        }
        for (e, can_allocate) in self.open_text.split_off(from) {
            let ExprKind::Interp { scratch, .. } = &mut self.body.exprs[e].kind else { continue };
            *scratch = false;
            if !can_allocate {
                let services = std::mem::take(&mut self.services);
                self.need_alloc(self.body.exprs[e].span, "text in a statement that yields");
                self.services = services;
            }
        }
    }

    fn struct_lit(&mut self, path: ast::Path, fields: List<ast::FieldInit>, base: ast::ExprId, want: Ty, span: Span, e: ast::ExprId) -> ExprId {
        let is_handler = std::mem::replace(&mut self.handler_value, ast::ExprId::NONE) == e;
        let Some(target) = self.struct_target(path, want) else {
            for f in &self.ast.field_inits[fields] {
                self.expr(f.value, NO);
            }
            return self.error(span);
        };
        if target.0.as_adt().is_some_and(|(d, _)| self.cx.p.adts.contains_key(&d)) {
            self.note_variant(path, target);
        }
        self.struct_value(target, &self.ast.segs[path.segs], path.span, fields, base, want, span, is_handler)
    }
    #[allow(clippy::too_many_arguments)]
    pub fn struct_value(&mut self, (ty, variant): (Ty, u32), named: &[ast::PathSeg], name_span: Span, fields: List<ast::FieldInit>, base: ast::ExprId, want: Ty, span: Span, is_handler: bool) -> ExprId {
        let Some((d, _)) = ty.as_adt().filter(|(d, _)| self.cx.p.adts.contains_key(d)) else {
            self.diags.push(Diag::error("E0202", name_span, format!("`{}` is not a struct", self.show(ty))));
            return self.error(span);
        };
        let v = &self.cx.p.adts[&d].variants[variant as usize];
        if want != NO && ty.has(flags::INFER) {
            let snap = self.s.infer.snapshot();
            if self.s.infer.unify(ty, want) { self.s.infer.commit(snap) } else { self.s.infer.rollback(snap) }
        }
        self.well_formed(ty, name_span);
        let TyKind::Adt(_, inst) = ty.kind() else { unreachable!() };
        let mut out: Vec<FieldInit> = vec![];
        let mut seen = vec![false; v.fields.len()];
        let mut later = vec![];
        let written = &self.ast.field_inits[fields];
        for (at, f) in written.iter().enumerate().filter(|_| ty.has(flags::INFER)) {
            let field = v.fields.iter().find(|x| x.name == f.name.sym && x.ty.has(flags::ASSOC));
            if field.is_some_and(|x| self.waits(x.ty.subst(inst))) {
                later.push(at);
            }
        }
        let order: Vec<usize> = (0..written.len()).filter(|k| !later.contains(k)).chain(later.iter().copied()).collect();
        for f in order.iter().map(|k| &written[*k]) {
            if self.cx.asks(f.name) {
                self.offer_fields(ty, variant, self.ast.field_inits[fields].iter().filter(|x| x.name.span != f.name.span).map(|x| x.name.sym));
            }
            let Some(i) = v.fields.iter().position(|x| x.name == f.name.sym) else {
                let mut c = Closest::new(f.name.sym.as_str());
                v.fields.iter().for_each(|x| c.offer(x.name));
                let e = Diag::error("E0112", f.name.span, format!("`{}` has no field `{}`", v.name, f.name.sym));
                self.diags.push(did_you_mean(self.name_the_enum(e, d), c.get()));
                self.expr(f.value, NO);
                continue;
            };
            self.cx.note(f.name, crate::uses::Meaning::Field(d, variant, i as u32));
            if std::mem::replace(&mut seen[i], true) {
                self.diags.push(Diag::error("E0202", f.name.span, format!("field `{}` is given twice", f.name.sym)));
            }
            let ft = self.settled_later(v.fields[i].ty.subst(inst), self.ast.exprs[f.value].span);
            let mut mode = crate::types::mode(f.mode);
            let found = self.diags.len();
            let value = if let TyKind::MutRef(x) = ft.kind() {
                if mode != Mode::Mut {
                    self.diags.push(Diag::error("E0205", self.ast.exprs[f.value].span, format!("field `{0}` borrows exclusively: write `{0}: mut ..`", f.name.sym)));
                }
                if !is_handler {
                    self.diags.push(Diag::error("E0253", self.ast.exprs[f.value].span, "a borrow can only be stored in a handler, for as long as its `provide` lasts").note(format!("write `provide .. = {} {{ .. }}`, or pass the value down as a `mut` argument", v.name)));
                }
                let v = self.expr(f.value, x);
                self.lend_mut(v, x, false)
            } else {
                if mode == Mode::Mut {
                    self.diags.push(Diag::error("E0205", self.ast.exprs[f.value].span, format!("field `{}` holds a value, not a borrow: remove the `mut`", f.name.sym)));
                }
                mode = Mode::Move;
                if is_handler {
                    self.handler_value = f.value;
                }
                if f.mode == ast::Mode::Move { self.expr_to(f.value, ft) } else { self.give(f.value, ft) }
            };
            if v.fields[i].lasting {
                self.keep_as_written(value);
            }
            out.push(FieldInit { field: i as u32, mode, value });
            if self.ast.exprs[f.value].span == f.name.span {
                let whole = if f.mode == ast::Mode::Move { self.with_its_move(f.name.span) } else { f.name.span };
                self.diags[found..].iter_mut().for_each(|d| write_out(d, f.name, whole));
            }
        }
        if !later.is_empty() {
            let place = |x: &FieldInit| written.iter().position(|f| f.name.sym == v.fields[x.field as usize].name);
            out.sort_by_key(place);
        }
        self.check_struct_access(d, named, name_span, fields.is_empty() && base.is_none());
        let base = if base.is_some() { self.expr_to(base, ty) } else { ExprId::NONE };
        if base.is_none() {
            let mut missing = vec![];
            for (i, f) in v.fields.iter().enumerate().filter(|(i, _)| !seen[*i]) {
                match f.default {
                    Some(t) => {
                        let value = self.default_arg(t, inst, f.ty, span);
                        out.push(FieldInit { field: i as u32, mode: Mode::Move, value });
                    }
                    None if self.ghost_of(f.ty).is_some() => {}
                    None => missing.push(format!("`{}`", f.name)),
                }
            }
            if !missing.is_empty() {
                let plural = if missing.len() == 1 { "" } else { "s" };
                let e = Diag::error("E0202", name_span, format!("missing field{plural} {} of `{}`", missing.join(", "), v.name));
                self.diags.push(self.name_the_enum(e, d));
            }
        }
        let fields = self.body.field_inits.extend(out);
        self.push(ExprKind::Adt { variant, fields, base }, ty, span)
    }
    pub fn name_the_enum(&self, e: Diag, d: DefId) -> Diag {
        let a = &self.cx.p.adts[&d];
        if a.is_enum { e.note(format!("this name is a case of the enum `{}` here", self.cx.name(d))) } else { e }
    }
    fn check_struct_access(&mut self, d: DefId, named: &[ast::PathSeg], span: Span, by_defaults: bool) {
        let def = &self.cx.p.defs[d];
        if self.cx.p.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Opaque)) {
            let e = Diag::error("E0103", span, format!("only C can make a `{}`", def.name));
            self.diags.push(e.note("its name is all that is known of it here; a function of its library gives its address"));
            return;
        }
        let expanded = named.iter().any(|s| self.cx.is_written_at_home(s.name.sym, d));
        if !expanded && !by_defaults && !self.cx.unsealed_for(d, self.owner) {
            self.diags.push(Diag::error("E0103", span, format!("{} can build `{}` from its fields", self.cx.who_may(d), def.name)).note("use one of its functions, such as `new`"));
        }
        if !def.is_pub && self.cx.package_of(d) != self.cx.package_of(self.owner) {
            self.diags.push(Diag::error("E0103", span, format!("`{}` is private to its package", def.name)));
        }
    }
    fn struct_target(&mut self, path: ast::Path, want: Ty) -> Option<(Ty, u32)> {
        let segs = &self.ast.segs[path.segs];
        let last = segs[segs.len() - 1];
        if self.cx.asks(last.name) && segs.len() == 1 {
            self.offer_values(want);
        }
        if segs.len() == 1 {
            let w = if want == NO { want } else { self.s.infer.shallow(want) };
            if want != NO
                && let Some(v) = self.variant_named(w, last.name.sym)
            {
                return Some((w, v));
            }
            let n = self.cx.lookup(self.scope, last.name.sym, TY | VARIANT);
            if n.ty.is_none() && n.variant.0.is_some() {
                return Some((self.adt_instance(n.variant.0, want), n.variant.1));
            }
            if n.ty.is_none()
                && let Some((d, v)) = self.own_variant(last.name.sym)
            {
                return Some((self.adt_instance(d, want), v));
            }
            if n.ty.is_none() && last.name.sym != sym::SELF_TYPE && self.cx.param_index(self.env(), last.name.sym).is_none() {
                self.unknown_value(last.name);
                return None;
            }
        } else {
            let head = ast::Path { segs: path.segs.sub(0, segs.len() - 1), span: path.span };
            let env = self.env();
            if matches!(self.cx.type_if_known(self.ast, env, head), Some(crate::types::TypeRes::Def(_) | crate::types::TypeRes::Ty(_))) {
                let t = self.path_type(head);
                if t == Ty::ERROR {
                    return None;
                }
                return match self.variant_named(t, last.name.sym) {
                    Some(v) => Some((t, v)),
                    None => {
                        self.no_member(t, last.name, true, None);
                        None
                    }
                };
            }
        }
        let t = self.path_type(path);
        if t == Ty::ERROR {
            return None;
        }
        if t.as_adt().is_some_and(|(d, _)| self.cx.p.adts.get(&d).is_some_and(|a| a.is_enum)) {
            self.diags.push(Diag::error("E0202", path.span, format!("`{}` is an enum; name one of its variants", self.show(t))));
            return None;
        }
        Some((t, 0))
    }

    fn propagate_expr(&mut self, x: ast::ExprId, want: Ty, span: Span) -> ExprId {
        let _ = want;
        let v = self.fallible(x, NO);
        if let Some(set) = self.fails_of(v) {
            return self.propagate(v, set, span);
        }
        self.settle();
        let t = self.shallow_ty(v);
        if t == Ty::ERROR {
            return v;
        }
        if self.leaves_test()
            && let TyKind::Adt(d, args) = t.kind()
            && d.is_some()
            && (d == self.cx.lang.option || d == self.cx.lang.result)
        {
            let block = self.fail_test(args[0], span);
            let kind = if d == self.cx.lang.option { ExprKind::ElseOption { value: v, block } } else { ExprKind::ElseResult { value: v, block } };
            return self.push(kind, args[0], span);
        }
        if self.in_defer() {
            self.diags.push(Diag::error("E0302", span, "`?` cannot leave a `defer`"));
        }
        if self.is_lang(t, self.cx.lang.option) {
            let TyKind::Adt(_, args) = t.kind() else { unreachable!() };
            let ret = self.frames.last().unwrap().ret;
            let r = if ret == NO { Ty::ERROR } else { self.s.infer.shallow(ret) };
            if matches!(r.kind(), TyKind::Infer(_)) {
                let inner = self.s.infer.fresh(Kind::Any, span);
                self.s.infer.unify(r, Ty::adt(self.cx.lang.option, &[inner]));
            } else if !self.is_lang(r, self.cx.lang.option) {
                self.diags.push(Diag::error("E0304", span, "`?` on an `Option` returns `None`, but this function does not return an `Option`").note("handle the missing value with `else { .. }`"));
                return self.push(ExprKind::Error, args[0], span);
            }
            return self.push(ExprKind::PropagateOption(v), args[0], span);
        }
        if self.is_lang(t, self.cx.lang.result) {
            let TyKind::Adt(_, args) = t.kind() else { unreachable!() };
            let e = self.errors_in(args[1]);
            let errors = match e.kind() {
                TyKind::ErrorSet(ts) => ts,
                _ => intern_tys(&[e]),
            };
            let mut maps = vec![];
            for x in errors {
                match self.raise(*x, span) {
                    Some(m) => maps.push(m),
                    None => return self.push(ExprKind::Error, args[0], span),
                }
            }
            if errors.len() > 1 && maps.iter().any(|m| matches!(m, ErrorMap::From { .. })) {
                return self.convert_result(v, e, errors, &maps, args[0], span);
            }
            let map = match maps[..] {
                [m @ ErrorMap::From { .. }] => m,
                _ => ErrorMap::Same,
            };
            return self.push(ExprKind::PropagateResult { value: v, map }, args[0], span);
        }
        let d = Diag::error("E0304", span, format!("`?` needs a call that can fail, an `Option` or a `Result`, found {}", self.quoted(t)));
        let inside = self.looks_inside(t);
        self.diags.push(if let Some((inside, _)) = inside { d.note(inside) } else { d });
        self.error(span)
    }

    fn catch(&mut self, value: ast::ExprId, arms: List<ast::Arm>, want: Ty, span: Span) -> ExprId {
        let v = self.fallible(value, want);
        let t = self.shallow_ty(v);
        if let Some(set) = self.fails_of(v) {
            let (arms, ty) = self.arms(arms, set, pat::By::Value, want, Some(v), false);
            self.coverage.push(Coverage { kind: CoverKind::Arms(arms), span, ty: set });
            return self.push(ExprKind::Catch { value: v, arms }, ty, span);
        }
        if self.is_lang(t, self.cx.lang.result) {
            let TyKind::Adt(_, args) = t.kind() else { unreachable!() };
            let value = self.push(ExprKind::Error, args[0], span);
            let (arms, ty) = self.arms(arms, args[1], pat::By::Value, want, Some(value), false);
            self.coverage.push(Coverage { kind: CoverKind::Arms(arms), span, ty: args[1] });
            return self.push(ExprKind::CatchResult { value: v, arms }, ty, span);
        }
        if t != Ty::ERROR {
            self.diags.push(Diag::error("E0304", self.span_of(v), "`catch` needs a call that can fail or a `Result`"));
        }
        self.error(span)
    }
    fn else_expr(&mut self, value: ast::ExprId, block: ast::ExprId, want: Ty, span: Span) -> ExprId {
        let v = self.fallible(value, NO);
        self.else_on(v, block, want, span)
    }
    pub fn else_on(&mut self, v: ExprId, block: ast::ExprId, want: Ty, span: Span) -> ExprId {
        let mut t = self.shallow_ty(v);
        let drops = want != NO && self.s.infer.shallow(want) == Ty::UNIT;
        if self.fails_of(v).is_some() {
            if want != NO && !drops && matches!(t.kind(), TyKind::Infer(_)) {
                self.s.infer.unify(t, want);
            }
            let to = if drops { Ty::UNIT } else { t };
            let b = self.expr_to_or_diverge(block, to);
            return self.push(ExprKind::ElseFail { value: v, block: b }, to, span);
        }
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.settle();
            t = self.shallow_ty(v);
        }
        let l = &self.cx.lang;
        let is_option = self.is_lang(t, l.option);
        if is_option || self.is_lang(t, l.result) {
            let TyKind::Adt(_, args) = t.kind() else { unreachable!() };
            if want != NO && !drops && matches!(self.s.infer.shallow(args[0]).kind(), TyKind::Infer(_)) {
                self.s.infer.unify(args[0], want);
            }
            if drops && args[0].has(flags::INFER) {
                self.dropped.push(args[0]);
            }
            let to = if drops { Ty::UNIT } else { args[0] };
            let b = self.expr_to_or_diverge(block, to);
            let k = if is_option { ExprKind::ElseOption { value: v, block: b } } else { ExprKind::ElseResult { value: v, block: b } };
            return self.push(k, to, span);
        }
        let block_value = self.expr(block, NO);
        if t != Ty::ERROR {
            let at = self.span_of(v);
            let d = Diag::error("E0304", at, format!("`else` needs a call that can fail, an `Option` or a `Result`, found {}", self.quoted(t)));
            let rest = Span::new(at.hi, self.ast.exprs[block].span.hi);
            let unneeded = self.cx.sm.text(rest).trim_start().strip_prefix("else").is_some_and(|r| r.trim_start().starts_with('{'));
            let undeclared = match self.body.exprs[v].kind {
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => self.ends_with_an_error(def),
                _ => false,
            };
            let inside = self.looks_inside(t);
            let ends = self.s.infer.shallow(self.body.exprs[block_value].ty) == Ty::NEVER;
            let named = inside.as_ref().filter(|_| ends).and_then(|i| Some((self.named_by(at)?, i.1)));
            self.diags.push(if let Some(inside) = inside {
                let d = d.note(inside.0);
                match named {
                    Some((name, found)) => d.insert_before(name, format!("{found}(")).insert_after(name, ")"),
                    None => d,
                }
            } else if undeclared {
                d.note("the function that is called uses `fail` or `?`, but does not declare its errors with `fails`")
            } else if unneeded { d.note("the value is always there, so nothing comes after it").replace(rest, "") } else { d });
        }
        self.error(span)
    }
    fn named_by(&self, value: Span) -> Option<Span> {
        let settled = self.cx.sm.settled_span(value).lo;
        let file = self.cx.sm.file(self.cx.sm.file_at(settled)?);
        let all = file.text.get(..(settled - file.base) as usize)?;
        let before = all.trim_end().strip_suffix('=')?.trim_end();
        let name = before.rsplit(|c: char| !c.is_alphanumeric() && c != '_').next().filter(|n| !n.is_empty())?;
        let is_plain = before[..before.len() - name.len()].trim_end().rsplit(char::is_whitespace).next() == Some("let");
        let end = value.lo - (all.len() - before.len()) as u32;
        is_plain.then(|| Span::new(end - name.len() as u32, end))
    }
    fn looks_inside(&mut self, t: Ty) -> Option<(String, &'static str)> {
        let TyKind::View(of) = t.kind() else { return None };
        let of = self.s.infer.shallow(of);
        let is_option = self.is_lang(of, self.cx.lang.option);
        let found = if is_option { "Some" } else { "Ok" };
        (is_option || self.is_lang(of, self.cx.lang.result)).then(|| (format!("it is owned elsewhere and only looked at here: `let {found}(x) = .. else {{ .. }}` and `is {found}(x)` look at what is inside"), found))
    }
    fn ends_with_an_error(&self, def: DefId) -> bool {
        if self.cx.in_std(def) {
            return false;
        }
        let ast::ItemKind::Fn(f) = self.cx.item(def).kind else { return false };
        self.cx.ast(def).tokens.get(f.body_tokens.range()).is_some_and(|t| t.iter().any(|t| matches!(t.kind, ast::TokenKind::KwFail | ast::TokenKind::Question)))
    }
    fn expr_to_or_diverge(&mut self, e: ast::ExprId, t: Ty) -> ExprId {
        if self.s.infer.shallow(t) == Ty::UNIT { self.discard(e) } else { self.expr_to(e, t) }
    }
}

fn write_out(d: &mut Diag, field: ast::Ident, whole: Span) {
    let Some(at) = d.fix.iter().position(|(s, text)| s.lo >= field.span.lo && s.hi <= field.span.hi && text != "move ") else { return };
    let (span, text) = &mut d.fix[at];
    if span.lo == field.span.lo {
        text.insert_str(0, &format!("{}: ", field.sym));
        *span = Span::new(whole.lo, span.hi);
    } else {
        *text = format!("{0}: {0}{text}", field.sym);
        *span = whole;
    }
}

fn wider(t: Ty) -> Option<u32> {
    [Ty::U8, Ty::U16, Ty::U32, Ty::USIZE, Ty::U64].iter().position(|x| *x == t).map(|i| i as u32)
}
