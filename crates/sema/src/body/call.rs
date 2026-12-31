use super::path::{Base, Value};
use super::*;
use crate::uses::Meaning;
use dream_ast::GenericArg;
use dream_base::List;

pub struct Target {
    pub def: DefId,
    pub inst: Vec<Ty>,
    pub trait_: bool,
}

const ANY_NUMBER: &str = "...";

impl<'a> Fcx<'a> {
    pub fn call_expr(&mut self, e: ast::ExprId, callee: ast::ExprId, args: List<ast::Arg>, want: Ty) -> ExprId {
        let span = self.ast.exprs[e].span;
        if let ast::ExprKind::Path(p) = self.ast.exprs[callee].kind {
            let segs = &self.ast.segs[p.segs];
            if let [seg] = segs {
                return self.named_call(seg.name, seg.args, args, want, span);
            }
            let last = segs[segs.len() - 1];
            let head = ast::Path { segs: p.segs.sub(0, segs.len() - 1), span: p.span };
            let env = self.env();
            let b = match self.cx.type_if_known(self.ast, env, head) {
                Some(crate::types::TypeRes::Def(_) | crate::types::TypeRes::Ty(_)) => Base::Ty(self.path_type(head)),
                _ => match self.cx.module_path(self.scope, segs, &mut self.diags) {
                    Some((n, _)) if n.val.is_some() => return self.def_call(n.val, last.args, args, want, span, last.name.span),
                    _ => Base::Bad,
                },
            };
            return self.static_call(b, last.name, last.args, args, want, span);
        }
        let f = self.expr(callee, NO);
        self.call_value(f, args, want, span)
    }

    fn named_call(&mut self, name: ast::Ident, targs: List<GenericArg>, args: List<ast::Arg>, want: Ty, span: Span) -> ExprId {
        if name.sym == sym::OLD && self.find_local(name.sym).is_none() {
            return self.old(args, want, span);
        }
        match self.value_name(name, want) {
            Some(Value::Fn(d)) => self.def_call(d, targs, args, want, span, name.span),
            Some(Value::Variant(d, i)) => self.construct(d, i, args, want, NO, span),
            Some(Value::Struct(d)) => self.struct_call(d, targs, args, want, span, name),
            Some(v) => {
                let f = self.value(v, List::EMPTY, NO, name.span);
                self.call_value(f, args, want, span)
            }
            None => {
                if name.sym == sym::SELF_TYPE
                    && let Some((d, _)) = self.self_ty.and_then(|t| t.as_adt())
                {
                    let t = self.self_ty.unwrap();
                    if self.cx.p.adts[&d].variants[0].tuple {
                        return self.construct(d, 0, args, want, t, span);
                    }
                    return self.static_call(Base::Ty(t), ast::Ident { sym: sym::NEW, span: name.span }, targs, args, want, span);
                }
                if self.cx.param_index(self.env(), name.sym).is_some() || self.cx.lookup(self.scope, name.sym, TY).ty.is_some() {
                    self.diags.push(Diag::error("E0204", name.span, format!("`{}` cannot be called", name.sym)));
                } else if name.sym == sym::EXPECT
                    && let [checked, more @ ..] = &self.ast.args[args]
                    && more.len() < 2
                {
                    let inner = self.ast.exprs[checked.value].span;
                    let d = Diag::error("E0111", name.span, "a test checks with the statement `expect a == b`, without parentheses");
                    let d = if self.stands_alone(span) { d.replace(Span::new(name.span.hi, inner.lo), " ").replace(Span::new(inner.hi, span.hi), "") } else { d };
                    self.diags.push(d);
                } else {
                    self.unknown_value(name);
                }
                self.check_args_loosely(args);
                self.error(span)
            }
        }
    }
    fn stands_alone(&self, span: Span) -> bool {
        let is_here = |e: ast::ExprId| e.is_some() && self.ast.exprs[e].span == span;
        self.ast.stmts.raw.iter().any(|s| matches!(s.kind, ast::StmtKind::Expr(e) if is_here(e))) || self.ast.exprs.raw.iter().any(|x| matches!(x.kind, ast::ExprKind::Block { tail, .. } if is_here(tail)))
    }
    fn is_empty_block(&self, e: ast::ExprId) -> bool {
        let ast::ExprKind::Closure { params, body, trailing: true, .. } = self.ast.exprs[e].kind else { return false };
        params.is_empty() && matches!(self.ast.exprs[body].kind, ast::ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_none())
    }
    fn struct_call(&mut self, d: DefId, targs: List<GenericArg>, args: List<ast::Arg>, want: Ty, span: Span, name: ast::Ident) -> ExprId {
        let adt = &self.cx.p.adts[&d];
        let mut t = NO;
        if !targs.is_empty() {
            let env = self.env();
            let mut s = Sink { diags: &mut self.diags, infer: Some(&mut self.s.infer) };
            let given: Vec<Ty> = self.ast.generic_args[targs].iter().zip(&adt.generics.params).map(|(g, p)| self.cx.generic_arg(self.ast, env, *g, p.kind.constant(), &mut s, 0)).collect();
            if given.len() == adt.generics.params.len() {
                t = Ty::adt(d, &given);
            }
        }
        if adt.variants[0].tuple {
            return self.construct(d, 0, args, want, t, span);
        }
        if t == NO {
            t = self.adt_instance(d, want);
        }
        if let [only] = self.ast.args[args]
            && self.is_empty_block(only.value)
        {
            return self.struct_value((t, 0), &[ast::PathSeg { name, args: targs }], name.span, List::EMPTY, ast::ExprId::NONE, want, span, false);
        }
        self.static_call(Base::Ty(t), ast::Ident { sym: sym::NEW, span: name.span }, List::EMPTY, args, want, span)
    }

    pub fn static_call(&mut self, b: Base, name: ast::Ident, targs: List<GenericArg>, args: List<ast::Arg>, want: Ty, span: Span) -> ExprId {
        if self.cx.asks(name) {
            self.offer_statics(b);
        }
        match b {
            Base::Module(m) => match self.module_value(m, name) {
                Value::Fn(d) => self.def_call(d, targs, args, want, span, name.span),
                Value::Struct(d) => self.struct_call(d, targs, args, want, span, name),
                Value::Variant(d, i) => self.construct(d, i, args, want, NO, span),
                Value::Bad => {
                    self.check_args_loosely(args);
                    self.error(span)
                }
                v => {
                    let f = self.value(v, List::EMPTY, NO, name.span);
                    self.call_value(f, args, want, span)
                }
            },
            Base::Ty(t) => {
                if let Some((d, _)) = t.as_adt()
                    && let Some(v) = self.variant_named(t, name.sym)
                {
                    self.cx.note(name, Meaning::Variant(d, v));
                    return self.construct(d, v, args, want, t, span);
                }
                match self.find_static(t, name.sym, name.span) {
                    Some(target) => {
                        self.cx.note_def(name, target.def);
                        self.check_visible(target.def, name);
                        self.call(target, None, targs, args, want, span, name.span)
                    }
                    None => {
                        self.no_member(t, name, true, Some(args.len()));
                        self.check_args_loosely(args);
                        self.error(span)
                    }
                }
            }
            Base::Service(s) => self.service_call(s, name, targs, args, want, span),
            Base::Trait(t) => {
                let methods = &self.cx.p.traits[&t].methods;
                let Some(&(_, m)) = methods.iter().find(|m| m.0 == name.sym) else {
                    let mut c = Closest::new(name.sym.as_str());
                    methods.iter().for_each(|m| c.offer(m.0));
                    let names: Vec<&str> = methods.iter().filter(|m| !self.cx.p.defs[m.1].internal).map(|m| m.0.as_str()).collect();
                    let d = Diag::error("E0112", name.span, format!("trait `{}` has no method `{}`", self.cx.name(t), name.sym));
                    self.diags.push(match vocabulary::service(self.cx.name(t).as_str(), name.sym.as_str()) {
                        Some(w) => foreign_word(d, w),
                        None if names.is_empty() => d,
                        None => did_you_mean(d, c.get()).note(format!("it has {}", names.join(", "))),
                    });
                    self.check_args_loosely(args);
                    return self.error(span);
                };
                self.check_internal(m, name);
                let me = self.s.infer.fresh(Kind::Any, name.span);
                let target = self.trait_target(t, m, me, None, name.span);
                let of = intern_tys(&target.inst[1..]);
                self.require(me, TraitRef { def: t, args: of }, name.span);
                self.call(target, None, targs, args, want, span, name.span)
            }
            Base::Bad => {
                self.check_args_loosely(args);
                self.error(span)
            }
        }
    }

    pub fn service_call(&mut self, s: Ty, name: ast::Ident, targs: List<GenericArg>, args: List<ast::Arg>, want: Ty, span: Span) -> ExprId {
        let TyKind::Service(d, sargs) = s.kind() else {
            self.check_args_loosely(args);
            return self.error(span);
        };
        let methods = &self.cx.p.services[&d].methods;
        let Some((_, m)) = methods.iter().find(|m| m.0 == name.sym) else {
            let mut c = Closest::new(name.sym.as_str());
            methods.iter().for_each(|m| c.offer(m.0));
            let names: Vec<&str> = methods.iter().filter(|m| !self.cx.p.defs[m.1].internal).map(|m| m.0.as_str()).collect();
            let diag = Diag::error("E0112", name.span, format!("service `{}` has no method `{}`", self.cx.name(d), name.sym));
            self.diags.push(match vocabulary::service(self.cx.name(d).as_str(), name.sym.as_str()) {
                Some(w) => foreign_word(diag, w),
                None => did_you_mean(diag, c.get()).note(format!("it has {}", names.join(", "))),
            });
            self.use_service(s, name.span, None);
            self.check_args_loosely(args);
            return self.error(span);
        };
        let m = *m;
        self.cx.note_def(name, m);
        self.check_internal(m, name);
        self.use_service(s, name.span, Some(m));
        self.call(Target { def: m, inst: sargs.to_vec(), trait_: false }, None, targs, args, want, span, name.span)
    }

    fn def_call(&mut self, d: DefId, targs: List<GenericArg>, args: List<ast::Arg>, want: Ty, span: Span, name_span: Span) -> ExprId {
        if !matches!(self.cx.p.defs[d].kind, DefKind::Fn | DefKind::Law) {
            let f = self.value(Value::Const(d), List::EMPTY, NO, name_span);
            return self.call_value(f, args, want, span);
        }
        if d == self.cx.lang.stays_text {
            return self.stays_text(args, span);
        }
        self.call(Target { def: d, inst: vec![], trait_: false }, None, targs, args, want, span, name_span)
    }

    fn stays_text(&mut self, args: List<ast::Arg>, span: Span) -> ExprId {
        let ast = self.ast;
        let mut given = ast.args[args].iter().map(|a| match ast.exprs[a.value].kind {
            ast::ExprKind::Str(s) => s.as_str(),
            _ => "",
        });
        let (text, why) = (given.next().unwrap_or_default(), given.next().unwrap_or_default());
        let end = text.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(text.len());
        if end > 0 {
            let is_value = match self.find_value(ast::Ident { sym: Symbol::intern(&text[..end]), span }, NO) {
                Some(Value::Local(_) | Value::Const(_) | Value::ConstParam(_)) => true,
                Some(Value::Fn(_)) => text[end..].starts_with('('),
                _ => false,
            };
            if is_value {
                self.diags.push(Diag::error("E0311", span, why));
            }
        }
        self.push(ExprKind::Tuple(List::EMPTY), Ty::UNIT, span)
    }

    pub fn explicit_args(&mut self, d: DefId, sig: &FnSig, inst: &mut [Ty], targs: List<GenericArg>, span: Span) {
        if targs.is_empty() {
            return;
        }
        let from = sig.generics.parent_count as usize;
        let own = &sig.generics.params[from..];
        let declared = own.iter().filter(|p| matches!(p.kind, GenericKind::Type | GenericKind::Const(_)) || p.is_named && matches!(p.kind, GenericKind::Implicit(_))).count();
        let given = &self.ast.generic_args[targs];
        if given.len() != declared {
            let plural = if declared == 1 { "" } else { "s" };
            self.diags.push(Diag::error("E0216", span, format!("`{}` takes {declared} type argument{plural}, found {}", self.cx.name(d), given.len())).label(def_span(self.cx, d), "defined here"));
            return;
        }
        let env = self.env();
        for (i, g) in given.iter().enumerate() {
            let t = self.cx.generic_arg(self.ast, env, *g, own[i].kind.constant(), &mut Sink { diags: &mut self.diags, infer: Some(&mut self.s.infer) }, 0);
            self.well_formed(t, span);
            self.s.infer.unify(inst[from + i], t);
            if let GenericKind::Implicit(bound) = own[i].kind {
                let wrong = self.diags.len();
                self.fits_callback(t, bound.subst(inst), span);
                if self.diags.len() > wrong {
                    inst[from + i] = Ty::ERROR;
                }
            }
        }
    }

    fn kind_and_origins(&self, t: Ty) -> (Option<FnKind>, Vec<Origin>) {
        match t.kind() {
            TyKind::Closure(d, i, _) if d == self.owner => {
                let c = &self.body.closures[ClosureId(i)];
                (Some(c.kind), c.from.clone())
            }
            TyKind::Fn(f) => (Some(f.kind), f.from.to_vec()),
            TyKind::Param(i, _) => match self.generics.params[i as usize].kind {
                GenericKind::Implicit(b) if let TyKind::Fn(f) = b.kind() => (Some(f.kind), f.from.to_vec()),
                _ => (None, vec![]),
            },
            _ => (None, vec![]),
        }
    }
    pub fn fits_callback(&mut self, t: Ty, bound: Ty, span: Span) {
        let bound = self.normalize(bound);
        let t = self.s.infer.shallow(t);
        let TyKind::Fn(want) = bound.kind() else { return };
        if t == Ty::ERROR {
            return;
        }
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.callbacks.push((t, bound, span));
            return;
        }
        let (kind, from) = self.kind_and_origins(t);
        let mut unlisted = vec![];
        let is_same = (kind == Some(want.kind) || want.kind == FnKind::Single && kind == Some(FnKind::Owned))
            && Origin::fits(&from, want.from)
            && self.callable(t).is_some_and(|(ps, ret, needs, fails)| {
                let is_same = self.asks_for_more(&needs, want).is_none() && ps.len() == want.params.len() && ps.iter().zip(want.params).all(|(a, b)| a.0 == b.0 && self.s.infer.unify(b.1, a.1)) && self.s.infer.unify(want.ret, ret);
                self.bind_errors(want, &fails, &mut unlisted);
                is_same
            });
        if !is_same || !unlisted.is_empty() {
            let found = match (t.kind(), self.callable(t)) {
                (TyKind::Closure(..), Some((ps, ret, _, fails))) => Ty::func_from(kind.unwrap(), &ps, ret, &[], &fails, &from),
                _ => t,
            };
            self.mismatch(span, bound, found);
        } else if let (TyKind::Closure(_, i, _), FnKind::Owned | FnKind::Single) = (t.kind(), want.kind) {
            self.owns_what_it_uses(ClosureId(i), bound, span);
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn call(&mut self, t: Target, recv: Option<ExprId>, targs: List<GenericArg>, args: List<ast::Arg>, want: Ty, span: Span, name_span: Span) -> ExprId {
        let items = std::mem::replace(&mut self.items_wanted, NO);
        let Some(sig) = self.cx.p.fns.get(&t.def) else {
            self.diags.push(Diag::error("E0204", span, format!("`{}` cannot be called", self.cx.name(t.def))));
            return self.error(span);
        };
        if !self.spec && self.runs_too_late(t.def, name_span) {
            self.check_args_loosely(args);
            return self.error(span);
        }
        let mut inst = t.inst;
        for _ in inst.len()..sig.generics.params.len() {
            let v = self.s.infer.fresh(Kind::Any, span);
            inst.push(v);
        }
        self.explicit_args(t.def, sig, &mut inst, targs, name_span);
        let given = &self.ast.args[args];
        let skip = recv.is_some() as usize;
        let is_open = sig.c == Some(CFn::Imported) && sig.params.last().is_some_and(|p| p.name.as_str() == ANY_NUMBER);
        let (given, more) = given.split_at(if is_open { given.len().min(sig.params.len() - 1) } else { given.len() });
        if is_open && (given.len() + 1 < sig.params.len() || given.iter().chain(more).any(|g| !g.name.is_none())) {
            self.count_error(t.def, sig, skip, given.len(), span);
            self.check_args_loosely(args);
            return self.error(span);
        }
        let mut ids = self.take_ids();
        ids.resize(sig.params.len(), ExprId::NONE);
        if let Some(r) = recv {
            let p = &sig.params[0];
            ids[0] = self.receiver(r, p, sig, &inst);
        }
        if want != NO && self.s.infer.shallow(want) != Ty::UNIT && sig.ret.has(flags::PARAM) && !self.is_told_by_a_place(sig, want) && !matches!(sig.ret.kind(), TyKind::Param(..) if self.s.infer.is_open(want) || matches!(self.see_through(self.s.infer.shallow(want)).kind(), TyKind::Any(_))) {
            let ret = match sig.ret.subst(&inst) {
                ret if matches!(self.s.infer.shallow(want).kind(), TyKind::MutRef(_)) => ret,
                ret => if let TyKind::MutRef(x) = ret.kind() { x } else { ret },
            };
            let snap = self.s.infer.snapshot();
            if ret.has(flags::ASSOC) || !self.s.infer.unify(ret, want) { self.s.infer.rollback(snap) } else { self.s.infer.commit(snap) }
        }
        if items != NO
            && let TyKind::Opaque(d, args) = sig.ret.kind()
            && let Some(o) = self.cx.p.opaque.get(&d)
        {
            let item = o.item.subst(args).subst(&inst);
            let snap = self.s.infer.snapshot();
            if item.has(flags::ASSOC) || !self.s.infer.unify(item, items) { self.s.infer.rollback(snap) } else { self.s.infer.commit(snap) }
        }
        let simple = given.len() + skip + is_open as usize == sig.params.len() && given.iter().all(|g| g.name.is_none());
        let mut slots: Vec<u32> = vec![];
        if !simple {
            slots = vec![u32::MAX; sig.params.len()];
            let told = self.diags.len();
            if !self.assign_slots(t.def, sig, given, skip, &mut slots, span, name_span) {
                self.give_ids(ids);
                let first = self.body.exprs.len();
                self.check_args_loosely(args);
                self.repair_older_call(told, t.def, given, name_span, first);
                let ret = sig.ret.subst(&inst);
                return self.push(ExprKind::Error, if ret.has(flags::PARAM | flags::INFER | flags::ASSOC) { Ty::ERROR } else { ret }, span);
            }
        }
        let mut hidden: Vec<Ty> = vec![];
        let mut open: Vec<(u32, u32)> = vec![];
        let receiver = recv.filter(|_| sig.params[0].mode == Mode::Mut);
        let mut later: Vec<usize> = vec![];
        for pass in 0..4 {
            if pass == 1 && later.is_empty() && open.is_empty() || pass == 3 && later.is_empty() {
                continue;
            }
            if pass == 1 && !open.is_empty() {
                self.settle_lent_types(sig, &inst, &ids, &open);
            }
            for i in skip..sig.params.len() {
                let at = if simple { i - skip } else { slots[i] as usize };
                let p = &sig.params[i];
                let implicit = self.implicit_bound(sig, p.ty);
                let is_callback = matches!(implicit.map(|b| b.1.kind()), Some(TyKind::Fn(_)));
                let in_turn = match pass {
                    0 => !is_callback,
                    2 => is_callback,
                    _ => later.contains(&i),
                };
                if !in_turn {
                    continue;
                }
                let asked = if is_callback { implicit.map(|b| b.1) } else { implicit.is_none().then_some(p.ty) };
                if pass < 3 && asked.is_some_and(|t| self.waits(t.subst(&inst))) {
                    if pass != 1 {
                        later.push(i);
                    }
                    continue;
                }
                if pass == 1 {
                    later.retain(|k| *k != i);
                }
                if at == given.len() && is_open {
                    ids[i] = self.any_number(more, inst[inst.len() - 1], span);
                    continue;
                }
                if at == u32::MAX as usize {
                    ids[i] = self.default_arg(p.default.unwrap(), &inst, p.ty, span);
                    continue;
                }
                let g = given[at];
                let gspan = self.ast.exprs[g.value].span;
                let before = self.diags.len();
                if p.mode != Mode::Mut && implicit.is_none() {
                    let pt = self.normalize(p.ty.subst(&inst));
                    if let TyKind::MutRef(_) = self.s.infer.shallow(pt).kind() {
                        ids[i] = self.place_handed_over(g, pt);
                        continue;
                    }
                }
                self.check_mode(p.mode, g, p.name);
                let written = self.diags.len();
                ids[i] = match implicit {
                    Some((slot, bound)) if is_callback => {
                        let bound = self.settled_later(bound.subst(&inst), gspan);
                        let TyKind::Fn(ft) = bound.kind() else { unreachable!() };
                        if self.cx.p.lang.items.get(&sym::TRIED) == Some(&t.def) {
                            self.body_of_a_test = g.value;
                        }
                        self.callback(g.value, ft, inst[slot], &mut hidden, receiver, may_keep(sig, i))
                    }
                    Some((slot, bound)) => {
                        let v = self.expr(g.value, NO);
                        let bound = self.normalize(bound.subst(&inst));
                        self.iterator_arg(v, inst[slot], bound, gspan)
                    }
                    None => {
                        let pt = self.settled_later(p.ty.subst(&inst), gspan);
                        if let TyKind::Param(k, _) = p.ty.kind()
                            && p.mode == Mode::Read
                            && !sig.generics.bounds.is_empty()
                            && let Some(var) = self.s.infer.open_var(pt)
                        {
                            open.push((k, var));
                        }
                        let v = if p.mode == Mode::Read && sig.intrinsic.is_some_and(Intrinsic::is_address) && self.s.infer.is_open(pt) && !self.is_interp(g.value) {
                            let v = self.expr(g.value, NO);
                            self.read_as(v, pt)
                        } else {
                            self.argument(g, p.mode, pt, matches!(p.ty.kind(), TyKind::Any(_)))
                        };
                        if p.mode == Mode::Mut && self.diags.len() > written && matches!(self.body.exprs[v].kind, ExprKind::Error) {
                            self.diags.drain(before..written);
                            self.one_value_for_a_list(t.def, pt, name_span);
                        }
                        if Origin::asks(&sig.from, i) {
                            self.keep_as_written(v);
                        }
                        if p.mode == Mode::Mut
                            && matches!(self.body.exprs[v].kind, ExprKind::Slice { .. })
                            && matches!(p.ty.kind(), TyKind::Param(..))
                            && !sig.generics.bounds.iter().any(|b| b.ty == p.ty && self.can_change(b))
                        {
                            let d = Diag::error("E0208", gspan, format!("`{}` can only replace this slice as a whole, which changes none of its elements", self.cx.name(t.def)));
                            self.diags.push(d.note("change the elements one by one in a loop"));
                        }
                        v
                    }
                };
            }
        }
        self.produced_iterators(sig, &inst, span);
        let first = if simple || self.spec { vec![] } else { self.as_written(sig, &slots, &mut ids) };
        let r = self.finish_call(t.def, t.trait_, sig, inst, &ids, hidden, span, name_span);
        self.after(r, first);
        self.give_ids(ids);
        r
    }
    fn is_told_by_a_place(&self, sig: &FnSig, want: Ty) -> bool {
        matches!(self.s.infer.shallow(want).kind(), TyKind::Str | TyKind::Slice(_) | TyKind::View(_))
            && matches!(sig.ret.kind(), TyKind::Param(..))
            && sig.params.iter().any(|p| p.mode == Mode::Mut && p.ty.any(&mut |t| t == sig.ret))
    }
    pub fn waits(&mut self, t: Ty) -> bool {
        t.has(flags::ASSOC) && {
            let t = self.normalize(t);
            t.has(flags::ASSOC) && t.has(flags::INFER)
        }
    }
    pub fn settled_later(&mut self, t: Ty, span: Span) -> Ty {
        let t = self.normalize(t);
        if !t.has(flags::ASSOC) || !t.has(flags::INFER) {
            return t;
        }
        if !matches!(t.kind(), TyKind::Assoc { .. }) {
            return t.map(&mut |x| self.settled_later(x, span));
        }
        let is = self.s.infer.fresh(Kind::Any, span);
        self.require_same(t, TraitRef { def: self.cx.lang.is, args: intern_tys(&[is]) }, span);
        is
    }
    fn one_value_for_a_list(&mut self, def: DefId, want: Ty, name_span: Span) {
        if self.is_lang(want, self.cx.lang.vec)
            && self.cx.name(def).as_str() == "append"
            && let Some(d) = self.diags.pop()
        {
            self.diags.push(d.note("`append` empties another list into this one, `push` adds one value").replace(name_span, "push"));
        }
    }
    fn can_change(&self, b: &Bound) -> bool {
        let p = &self.cx.p;
        crate::resolve::with_supers(p, b.ty, b.trait_).iter().any(|t| p.traits[&t.def].methods.iter().any(|m| p.fns[&m.1].params.iter().any(|p| p.mode == Mode::Mut)))
    }
    fn produced_iterators(&mut self, sig: &FnSig, inst: &[Ty], span: Span) {
        for (k, g) in sig.generics.params.iter().enumerate() {
            if let GenericKind::Implicit(b) = g.kind
                && let TyKind::Adt(_, args) = b.kind()
                && !sig.params.iter().any(|p| matches!(p.ty.kind(), TyKind::Param(i, _) if i as usize == k))
            {
                let made = self.s.infer.shallow(inst[k]);
                let item = args[0].subst(inst);
                match self.iterated(made) {
                    Some(i) if self.s.infer.unify(item, i) => {}
                    _ if made == Ty::ERROR => {}
                    _ => self.diags.push(Diag::error("E0200", span, format!("the callback must return an iterator over `{}`, not `{}`", self.show(item), self.show(made)))),
                }
            }
        }
    }
    pub fn implicit_bound(&self, sig: &FnSig, t: Ty) -> Option<(usize, Ty)> {
        if let TyKind::Param(i, _) = t.kind()
            && let GenericKind::Implicit(b) = sig.generics.params[i as usize].kind
        {
            return Some((i as usize, b));
        }
        None
    }
    fn receiver(&mut self, r: ExprId, p: &Param, sig: &FnSig, inst: &[Ty]) -> ExprId {
        let r = if p.mode == Mode::Mut {
            let r = self.to_change(r);
            self.lent_by_call(r)
        } else {
            r
        };
        if let Some((slot, bound)) = self.implicit_bound(sig, p.ty) {
            let span = self.span_of(r);
            return self.iterator_arg(r, inst[slot], bound.subst(inst), span);
        }
        let to = p.ty.subst(inst);
        let to = self.normalize(to);
        if p.mode == Mode::Read {
            return self.read_as(r, to);
        }
        let from = self.shallow_ty(r);
        match from.kind() {
            TyKind::View(_) if from != self.s.infer.shallow(to) => {
                let span = self.span_of(r);
                let what = if p.mode == Mode::Mut { "changes its receiver" } else { "consumes its receiver" };
                let mut root = r;
                while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(_, b) = self.body.exprs[root].kind {
                    root = b;
                }
                let advice = self.advice_on(root, p.mode).unwrap_or("`.clone()` it to get a value of your own".into());
                self.diags.push(Diag::error("E0205", span, format!("this method {what}, but the value is only a view of one owned elsewhere")).note(advice));
                self.error(span)
            }
            TyKind::MutRef(x) if p.mode == Mode::Mut && self.s.infer.unify(x, to) => r,
            _ if p.mode == Mode::Mut => self.lend_mut(r, to, matches!(p.ty.kind(), TyKind::Any(_))),
            _ => self.coerce(r, to),
        }
    }
    pub fn lend_mut(&mut self, v: ExprId, to: Ty, declared_behind: bool) -> ExprId {
        let wanted = self.s.infer.shallow(to);
        if !matches!(wanted.kind(), TyKind::Infer(_)) && self.in_a_box(wanted).is_none() && self.in_a_box(self.see_through(self.shallow_ty(v))).is_some() {
            let inside = self.opened(v, Mode::Mut);
            return match self.shallow_ty(inside).kind() {
                TyKind::MutRef(x) if self.s.infer.unify(x, to) => inside,
                _ => self.lend_mut(inside, to, declared_behind),
            };
        }
        if let TyKind::Any(any) = self.s.infer.shallow(to).kind()
            && !matches!(self.shallow_ty(v).kind(), TyKind::Error | TyKind::Never)
        {
            let source = self.shallow_ty(v);
            let source = if let TyKind::MutRef(x) = source.kind() { x } else { source };
            let whole = self.normalize(source);
            if whole != self.normalize(to) && !(matches!(whole.kind(), TyKind::Infer(_) | TyKind::Any(_)) && self.s.infer.unify(whole, to)) {
                return self.change_behind(v, source, any, declared_behind);
            }
        }
        let lent = self.coerce(v, to);
        if let ExprKind::Coerce(Coercion::StringToStr | Coercion::ToView | Coercion::StrToString | Coercion::SliceToVec, x) = self.body.exprs[lent].kind {
            let (from, to) = (self.show(self.body.exprs[x].ty), self.show(self.body.exprs[lent].ty));
            let d = Diag::error("E0208", self.span_of(x), format!("this `{from}` is only viewed as `{to}` here: replacing that view would not change it"));
            self.diags.push(d.note(format!("a parameter of type `mut {from}` can change it, and a variable that holds a `{to}` can be replaced")));
            return self.error(self.span_of(x));
        }
        lent
    }
    fn argument(&mut self, g: ast::Arg, mode: Mode, to: Ty, declared_behind: bool) -> ExprId {
        match mode {
            Mode::Read if self.is_interp(g.value) => self.scratch_interp(g.value, to),
            Mode::Read => {
                self.lends = self.chooses(g.value);
                self.expr_as(g.value, to)
            }
            Mode::Move if g.mode == ast::Mode::Read => self.give(g.value, to),
            Mode::Move => self.expr_to(g.value, to),
            Mode::Mut => {
                let v = self.expr(g.value, to);
                let v = self.to_change(v);
                if let TyKind::MutRef(_) = self.s.infer.shallow(to).kind()
                    && let Some(cell) = self.cell_behind(v)
                    && self.shallow_ty(cell) == self.s.infer.shallow(to)
                {
                    return cell;
                }
                let v = self.lent_by_call(v);
                match self.shallow_ty(v).kind() {
                    TyKind::MutRef(x) if self.s.infer.unify(x, to) => v,
                    _ => self.lend_mut(v, to, declared_behind),
                }
            }
        }
    }
    fn any_number(&mut self, given: &[ast::Arg], to: Ty, span: Span) -> ExprId {
        let text = self.cx.p.lang.items.get(&sym::CSTR).map_or(NO, |d| Ty::adt(*d, &[]));
        let mut values = vec![];
        for g in given {
            if g.mode == ast::Mode::Mut {
                values.push(self.changed_by_c(g.value));
                continue;
            }
            self.check_mode(Mode::Read, *g, sym::UNDERSCORE);
            let is_text = self.is_interp(g.value) || matches!(self.ast.exprs[g.value].kind, ast::ExprKind::Str(_));
            values.push(if is_text { self.argument(*g, Mode::Read, text, false) } else { self.expr(g.value, NO) });
        }
        let tys: Vec<Ty> = values.iter().map(|v| self.body.exprs[*v].ty).collect();
        self.given_to_c.extend(values.iter().zip(given).map(|(v, g)| (*v, g.mode == ast::Mode::Mut)));
        let values = self.body.expr_lists.extend(values);
        let tuple = self.push(ExprKind::Tuple(values), Ty::tuple(&tys), span);
        self.s.infer.unify(to, self.body.exprs[tuple].ty);
        tuple
    }
    fn changed_by_c(&mut self, given: ast::ExprId) -> ExprId {
        let span = self.ast.exprs[given].span;
        let v = self.expr(given, NO);
        let v = self.to_change(v);
        let v = self.lent_by_call(v);
        let t = self.shallow_ty(v);
        let t = if let TyKind::MutRef(x) = t.kind() { self.s.infer.shallow(x) } else { t };
        let elements = match t.kind() {
            TyKind::Slice(x) | TyKind::Array(x, _) => Some(x),
            TyKind::Adt(_, args) if self.is_lang(t, self.cx.lang.vec) => Some(args[0]),
            _ => None,
        };
        let (name, of, to) = elements.map_or((sym::C_CHANGED, t, t), |x| (sym::C_ALL_CHANGED, x, Ty::slice(x)));
        let Some(d) = self.cx.p.lang.items.get(&name).copied() else { return self.error(span) };
        let lent = if to == t { v } else { self.lend_mut(v, to, false) };
        self.finish_call(d, false, &self.cx.p.fns[&d], vec![of], &[lent], vec![], span, span)
    }
    pub fn iterator_arg(&mut self, v: ExprId, slot: Ty, bound: Ty, span: Span) -> ExprId {
        let t = self.shallow_ty(v);
        let TyKind::Adt(_, args) = bound.kind() else { return v };
        self.cause = span;
        match self.iterated(t) {
            Some(i) => {
                if !self.s.infer.unify(args[0], i) {
                    self.mismatch_of_a_part(span, args[0], i);
                }
                if !self.s.infer.unify(slot, t) {
                    self.mismatch(span, slot, t);
                }
                v
            }
            None => {
                if t != Ty::ERROR {
                    let d = Diag::error("E0200", span, format!("expected an iterator over `{}`, found `{}`", self.show(args[0]), self.show(t)));
                    let growable = self.is_lang(t, self.cx.lang.vec);
                    let elem = match t.kind() {
                        TyKind::Slice(x) | TyKind::Array(x, _) => x,
                        TyKind::Adt(_, a) if growable => a[0],
                        _ => Ty::ERROR,
                    };
                    let copied = elem != Ty::ERROR && self.is_copy(elem);
                    self.diags.push(match (elem, growable) {
                        (Ty::ERROR, _) => d,
                        _ if copied => d.note("call `.iter()` on it"),
                        (_, true) => d.note("`.into_iter()` hands over its elements, `.iter()` lends them"),
                        _ => d.note("put the elements in a `Vec` first: `.into_iter()` hands them over"),
                    });
                }
                self.s.infer.unify(slot, Ty::ERROR);
                self.error(span)
            }
        }
    }
    fn check_mode(&mut self, want: Mode, g: ast::Arg, name: Symbol) {
        let have = crate::types::mode(g.mode);
        let is_move = matches!(self.ast.exprs[g.value].kind, ast::ExprKind::Move(_));
        let have = if is_move && have == Mode::Read { Mode::Move } else { have };
        if have == want {
            return;
        }
        let span = self.ast.exprs[g.value].span;
        let src = self.cx.sm.text(span);
        let short = if src.len() < 30 && !src.contains('\n') { src } else { ".." };
        let what = if name == sym::UNDERSCORE { "this parameter".to_string() } else { format!("parameter `{name}`") };
        let moved = Span::new(span.lo.saturating_sub(5), span.lo);
        let before = if have == Mode::Move && self.cx.sm.text(moved) == "move " { moved } else { Span::new(span.lo, span.lo) };
        let d = match (want, have) {
            (Mode::Mut, _) => Diag::error("E0205", span, format!("{what} is `mut`: write `mut {short}`")).replace(before, "mut "),
            (Mode::Move, Mode::Mut) => Diag::error("E0205", span, format!("{what} takes ownership: write `move {short}`")),
            (Mode::Move, _) => return,
            (Mode::Read, Mode::Mut) => Diag::error("E0205", span, format!("{what} is read-only: remove the `mut`")),
            _ => Diag::error("E0205", span, format!("{what} only borrows its argument: remove the `move`")),
        };
        self.diags.push(d);
    }
    #[allow(clippy::too_many_arguments)]
    fn assign_slots(&mut self, d: DefId, sig: &FnSig, given: &[ast::Arg], skip: usize, slots: &mut [u32], span: Span, name_span: Span) -> bool {
        let mut next = skip;
        let name = self.cx.name(d);
        let declared = def_span(self.cx, d);
        for (i, g) in given.iter().enumerate() {
            let gspan = self.ast.exprs[g.value].span;
            let trailing = matches!(self.ast.exprs[g.value].kind, ast::ExprKind::Closure { trailing: true, .. });
            let at = if !g.name.is_none() {
                match sig.params[skip..].iter().position(|p| p.name == g.name.sym) {
                    Some(p) => p + skip,
                    None => {
                        let mut c = Closest::new(g.name.sym.as_str());
                        sig.params[skip..].iter().for_each(|p| c.offer(p.name));
                        self.diags.push(did_you_mean(Diag::error("E0203", g.name.span, format!("`{name}` has no parameter `{}`", g.name.sym)).label(declared, "defined here"), c.get()));
                        return false;
                    }
                }
            } else if trailing && i + 1 == given.len() && sig.params.len() > skip {
                sig.params.len() - 1
            } else {
                next += 1;
                next - 1
            };
            if at >= sig.params.len() {
                self.count_error(d, sig, skip, given.len(), gspan);
                return false;
            }
            if slots[at] != u32::MAX {
                self.diags.push(Diag::error("E0203", gspan, format!("parameter `{}` is given twice", sig.params[at].name)));
                return false;
            }
            slots[at] = i as u32;
        }
        for (i, p) in sig.params.iter().enumerate().skip(skip) {
            if slots[i] == u32::MAX && p.default.is_none() {
                if given.iter().all(|g| g.name.is_none()) {
                    self.count_error(d, sig, skip, given.len(), name_span);
                } else {
                    self.diags.push(Diag::error("E0203", span, format!("parameter `{}` of `{name}` is missing", p.name)).label(declared, "defined here"));
                }
                return false;
            }
        }
        true
    }
    fn count_error(&mut self, d: DefId, sig: &FnSig, skip: usize, found: usize, span: Span) {
        let is_open = sig.params.last().is_some_and(|p| p.name.as_str() == ANY_NUMBER);
        let most = sig.params.len() - skip - is_open as usize;
        let least = sig.params[skip..].iter().filter(|p| p.default.is_none() && p.name.as_str() != ANY_NUMBER).count();
        let want = if is_open { format!("at least {least}") } else if least == most { format!("{most}") } else { format!("{least} to {most}") };
        let plural = if most == 1 { "" } else { "s" };
        let name = self.cx.name(d);
        let shape: Vec<String> = sig.params[skip..].iter().map(|p| p.name.to_string()).collect();
        let wrong = Diag::error("E0203", span, format!("`{name}` takes {want} argument{plural} ({}), found {found}", shape.join(", ")));
        let written = self.signature(d);
        self.diags.push(if written.is_empty() { wrong } else { wrong.note(format!("`{written}`")) });
    }
    fn signature(&self, d: DefId) -> String {
        let src = &self.cx.src[d];
        let name = self.cx.name(d);
        let Some(a) = self.cx.asts.get(src.ast as usize) else { return name.to_string() };
        let item = &a.items[src.item];
        let end = match item.kind {
            ast::ItemKind::Fn(f) if !f.body_tokens.is_empty() => f.body_tokens.start,
            _ => item.tokens.end,
        };
        let last = a.tokens[..end as usize].last().map_or(item.name.span, |t| t.span());
        self.cx.sm.text(Span::new(item.name.span.lo, last.hi)).split_whitespace().collect::<Vec<_>>().join(" ")
    }

    pub fn default_arg(&mut self, thunk: DefId, inst: &[Ty], ty: Ty, span: Span) -> ExprId {
        let ty = ty.subst(inst);
        if let Some(t) = self.ghost_of(ty) {
            let v = self.default_arg(thunk, inst, t, span);
            return self.push(ExprKind::Coerce(Coercion::ToGhost, v), ty, span);
        }
        let Literal { is_negated: neg, kind } = self.cx.literal_of(thunk);
        let literal = match kind {
            ast::ExprKind::Int { value, .. } if ty.is_int() => Some(ExprKind::Int(if neg { -(value as i128) } else { value as i128 })),
            ast::ExprKind::Int { value, .. } if ty.is_float() => Some(ExprKind::Float((if neg { -(value as f64) } else { value as f64 }).to_bits())),
            ast::ExprKind::Float { bits, single, .. } if ty.is_float() => {
                let v = literal_as(ty, f64::from_bits(bits), single);
                Some(ExprKind::Float(if neg { -v } else { v }.to_bits()))
            }
            ast::ExprKind::Bool(b) if ty == Ty::BOOL => Some(ExprKind::Bool(b)),
            ast::ExprKind::Char(c) if ty == Ty::CHAR => Some(ExprKind::Char(c)),
            ast::ExprKind::Str(s) if ty == Ty::STR => Some(ExprKind::Str(s)),
            _ => None,
        };
        if let Some(k) = literal {
            return self.push(k, ty, span);
        }
        let n = self.cx.p.fns[&thunk].generics.params.len();
        let args = intern_tys(&inst[..n]);
        self.push(ExprKind::Call { callee: Callee::Fn { def: thunk, args }, args: List::EMPTY, fails: self.no_fails, jumps: false }, ty, span)
    }

    pub fn require_bounds(&mut self, sig: &'a FnSig, inst: &[Ty], span: Span) {
        for b in &sig.generics.bounds {
            let ty = b.ty.subst(inst);
            let t = TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, inst) };
            if t.def == self.cx.lang.is {
                self.require_same(ty, t, span);
                continue;
            }
            let ty = self.normalize(ty);
            self.require(ty, t, span);
        }
        for (i, g) in sig.generics.params.iter().enumerate() {
            if let GenericKind::Implicit(b) = g.kind
                && g.is_named
                && !sig.params.iter().any(|p| matches!(p.ty.kind(), TyKind::Param(k, _) if k as usize == i))
            {
                self.fits_callback(inst[i], b.subst(inst), span);
            }
        }
    }
    pub fn require_of_a_value(&mut self, sig: &'a FnSig, inst: &[Ty], span: Span) {
        self.require_bounds(sig, inst, span);
        for (slot, bound) in sig.params.iter().filter_map(|p| self.implicit_bound(sig, p.ty)).collect::<Vec<_>>() {
            match bound.kind() {
                TyKind::Adt(_, item) => self.require(inst[slot], TraitRef { def: self.cx.lang.iter, args: subst_tys(item, inst) }, span),
                _ => self.fits_callback(inst[slot], bound.subst(inst), span),
            }
        }
    }
    pub fn check_ghost(&mut self, def: DefId, sig: &FnSig, span: Span) {
        if self.cx.p.laws.get(&def).is_some_and(|l| l.sampled) {
            let name = self.cx.name(def);
            if self.spec {
                self.diags.push(Diag::error("E0305", span, format!("`{name}` is only sampled: nothing can rest on it, because random cases do not prove it")).note("without `@sampled` the law is proven"));
            } else if self.cx.p.defs[self.owner].kind != DefKind::Test {
                self.diags.push(Diag::error("E0305", span, format!("the law `{name}` only runs in a `test`")));
            }
        } else if !self.spec && sig.flavor == FnFlavor::Ghost {
            self.diags.push(Diag::error("E0305", span, format!("`{}` is a ghost function: it can only be used in contracts, `assert` and `law`", self.cx.name(def))));
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn finish_call(&mut self, def: DefId, trait_: bool, sig: &'a FnSig, inst: Vec<Ty>, ids: &[ExprId], hidden: Vec<Ty>, span: Span, name_span: Span) -> ExprId {
        self.require_bounds(sig, &inst, name_span);
        if self.runs_too_late(def, name_span) {
            return self.error(span);
        }
        for s in &sig.needs {
            let s = s.subst(&inst);
            self.use_service(s, name_span, Some(def));
        }
        self.check_ghost(def, sig, name_span);
        if let Some(t) = hidden.first()
            && (sig.keeps || sig.callbacks != Callbacks::IN_TURN || sig.c.is_some())
        {
            let why = if sig.c.is_some() { "an error cannot pass through the functions of C that stand between: handle it inside the callback" } else { "it runs beside its caller: handle the error inside the callback" };
            self.diags.push(Diag::error("E0301", span, format!("this callback can fail with `{}`, which `{}` cannot pass on", self.show(*t), self.cx.name(def))).note(why));
        }
        let fails = if sig.fails.is_empty() && hidden.is_empty() {
            self.no_fails
        } else {
            let mut all = hidden;
            for f in &sig.fails {
                let f = f.subst(&inst);
                self.s.infer.raises_no_more(f);
                let f = self.errors_in(f);
                match f.kind() {
                    TyKind::Infer(_) => drop(self.s.infer.unify(f, self.no_fails)),
                    TyKind::ErrorSet(ts) => all.extend_from_slice(ts),
                    _ => all.push(f),
                }
            }
            Ty::error_set(&all)
        };
        let ret = self.settled_later(sig.ret.subst(&inst), span);
        let ret = if trait_ || !self.tells_handlers { ret } else { self.with_its_handlers(def, sig, &inst, ret) };
        if let Some(op) = sig.intrinsic {
            let args = self.body.expr_lists.extend(ids.iter().copied());
            return self.push(ExprKind::Intrinsic { op, targs: intern_tys(&inst), args }, ret, span);
        }
        let args = self.body.args.extend(ids.iter().zip(&sig.params).map(|(v, p)| Arg { mode: p.mode, value: *v }));
        let parent = self.cx.p.defs[def].parent;
        let targs = intern_tys(&inst);
        let callee = if trait_ {
            if self.cx.p.lang.get("Release") == Some(parent) {
                self.diags.push(Diag::error("E0305", name_span, "`release` can only be called on a value whose type is known").note("it runs by itself when the `provide` block of the handler ends"));
            }
            Callee::Trait { method: def, self_ty: inst[0], args: targs }
        } else if parent.is_some() && self.cx.p.defs[parent].kind == DefKind::Service {
            let n = self.cx.p.services[&parent].generics.params.len();
            Callee::Service { service: Ty::new(TyKind::Service(parent, intern_tys(&inst[..n]))), method: def, args: targs }
        } else {
            Callee::Fn { def, args: targs }
        };
        self.push(ExprKind::Call { callee, args, fails, jumps: false }, ret, span)
    }
    pub fn given_place(&mut self, e: ExprId) -> ExprId {
        let TyKind::MutRef(t) = self.shallow_ty(e).kind() else { return e };
        if matches!(self.s.infer.shallow(t).kind(), TyKind::Slice(_)) {
            return e;
        }
        match self.body.exprs[e].kind {
            ExprKind::Field(..)
            | ExprKind::Call { .. }
            | ExprKind::Propagate { .. }
            | ExprKind::PropagateOption(_)
            | ExprKind::PropagateResult { .. }
            | ExprKind::Catch { .. }
            | ExprKind::CatchResult { .. }
            | ExprKind::ElseFail { .. }
            | ExprKind::ElseOption { .. }
            | ExprKind::ElseResult { .. } => self.push(ExprKind::Coerce(Coercion::Through, e), t, self.span_of(e)),
            _ => e,
        }
    }
    pub fn lent_by_call(&self, e: ExprId) -> ExprId {
        match self.body.exprs[e].kind {
            ExprKind::Coerce(Coercion::Through, x) if !matches!(self.body.exprs[x].kind, ExprKind::Index(..)) && !self.names_a_cell(x) => x,
            _ => e,
        }
    }
    pub fn cell_behind(&mut self, v: ExprId) -> Option<ExprId> {
        let x = self.body.exprs[v];
        match x.kind {
            ExprKind::Coerce(Coercion::Through, x) => self.is_place(x).then_some(x),
            ExprKind::Field(b, i) => {
                let TyKind::Adt(d, args) = self.see_through(self.shallow_ty(b)).kind() else { return None };
                let kept = self.normalize(self.cx.p.adts.get(&d)?.variants[0].fields.get(i as usize)?.ty.subst(args));
                let is_seen_through = matches!(kept.kind(), TyKind::MutRef(t) if self.s.infer.shallow(t) == self.s.infer.shallow(x.ty));
                is_seen_through.then(|| self.push(ExprKind::Field(b, i), kept, x.span))
            }
            _ => None,
        }
    }
    pub fn names_a_cell(&self, e: ExprId) -> bool {
        matches!(self.body.exprs[e].kind, ExprKind::Local(l) if self.body.locals[l].kind == LocalKind::MutBorrow)
    }

    pub fn call_value(&mut self, f: ExprId, args: List<ast::Arg>, want: Ty, span: Span) -> ExprId {
        let _ = want;
        let t = match self.shallow_ty(f) {
            t if let TyKind::View(x) = t.kind() && let x = self.s.infer.shallow(x) && matches!(x.kind(), TyKind::Fn(_) | TyKind::Param(..)) => x,
            t => t,
        };
        let given = &self.ast.args[args];
        if t == Ty::ERROR {
            self.check_args_loosely(args);
            return self.error(span);
        }
        if let Some(of) = self.c_function(t) {
            return self.call_c_function(f, of, args, span);
        }
        let seen = match t.kind() {
            TyKind::View(x) if matches!(x.kind(), TyKind::Fn(_)) => x,
            _ => t,
        };
        let Some((params, ret, needs, fails)) = self.callable(seen) else {
            let d = Diag::error("E0204", self.span_of(f), format!("{} is not a function", self.quoted(t)));
            let listed = matches!(self.body.exprs[f].kind, ExprKind::Tuple(_));
            self.diags.push(if listed { d.note("two tuples in a row need a `,` between them") } else { d });
            self.check_args_loosely(args);
            return self.error(span);
        };
        if params.len() != given.len() {
            let plural = if params.len() == 1 { "" } else { "s" };
            self.diags.push(Diag::error("E0203", span, format!("this function takes {} argument{plural}, found {}", params.len(), given.len())));
            self.check_args_loosely(args);
            return self.push(ExprKind::Error, ret, span);
        }
        if let TyKind::Fn(ft) = t.kind()
            && !self.fits_its_model(ft, span)
        {
            self.check_args_loosely(args);
            return self.push(ExprKind::Error, ret, span);
        }
        for s in needs {
            self.use_service(s, span, None);
        }
        let mut out = vec![];
        let from = self.kind_and_origins(seen).1;
        for (i, (g, (m, t))) in given.iter().zip(&params).enumerate() {
            self.check_mode(*m, *g, sym::UNDERSCORE);
            let value = self.argument(*g, *m, *t, false);
            if Origin::asks(&from, i) {
                self.keep_as_written(value);
            }
            out.push(Arg { mode: *m, value });
        }
        self.call_of_value(f, out, ret, fails, span)
    }
    fn call_of_value(&mut self, f: ExprId, given: Vec<Arg>, ret: Ty, mut fails: Vec<Ty>, span: Span) -> ExprId {
        let args = self.body.args.extend(given);
        fails.iter_mut().for_each(|f| *f = self.errors_in(*f));
        let mut flat = vec![];
        for f in fails {
            match f.kind() {
                TyKind::ErrorSet(ts) => flat.extend_from_slice(ts),
                _ => flat.push(f),
            }
        }
        let fails = if flat.is_empty() { self.no_fails } else { Ty::error_set(&flat) };
        self.push(ExprKind::Call { callee: Callee::Value(f), args, fails, jumps: false }, ret, span)
    }
    fn call_c_function(&mut self, f: ExprId, of: Tys, args: List<ast::Arg>, span: Span) -> ExprId {
        let given = &self.ast.args[args];
        let TyKind::Tuple(params) = self.s.infer.shallow(of[0]).kind() else {
            self.check_args_loosely(args);
            return self.error(span);
        };
        if !self.cx.in_std(self.owner) && !self.cx.trusts(self.owner) {
            self.diags.push(Diag::error("E0716", span, "only a module that begins with the line `@trusted` may call a C function").note("nobody checks what C does with its arguments: wrap the call into a function of a trusted module"));
        }
        if params.len() != given.len() {
            let plural = if params.len() == 1 { "" } else { "s" };
            self.diags.push(Diag::error("E0203", span, format!("this function takes {} argument{plural}, found {}", params.len(), given.len())));
            self.check_args_loosely(args);
            return self.error(span);
        }
        let mut values = vec![];
        for (g, t) in given.iter().zip(params) {
            self.check_mode(Mode::Read, *g, sym::UNDERSCORE);
            values.push(self.argument(*g, Mode::Read, *t, false));
        }
        let Some(call) = self.cx.p.lang.items.get(&sym::C_CALL).copied() else { return self.error(span) };
        let values = self.body.expr_lists.extend(values);
        let tuple = self.push(ExprKind::Tuple(values), of[0], span);
        self.finish_call(call, false, &self.cx.p.fns[&call], of.to_vec(), &[f, tuple], vec![], span, span)
    }
    #[allow(clippy::type_complexity)]
    pub fn callable(&self, t: Ty) -> Option<(Vec<(Mode, Ty)>, Ty, Vec<Ty>, Vec<Ty>)> {
        let from_fn = |f: &FnTy| (f.params.to_vec(), f.ret, f.needs.to_vec(), f.fails.to_vec());
        match t.kind() {
            TyKind::Fn(f) => Some(from_fn(f)),
            TyKind::Param(i, _) => match self.generics.params[i as usize].kind {
                GenericKind::Implicit(b) => match b.kind() {
                    TyKind::Fn(f) => Some(from_fn(f)),
                    _ => None,
                },
                _ => None,
            },
            TyKind::Closure(d, i, _) if d == self.owner => {
                let c = self.body.closures.get(ClosureId(i))?;
                let ps = c.params.iter().map(|p| (p.mode, self.body.locals[p.local].ty)).collect();
                Some((ps, c.ret, vec![], c.fails.clone()))
            }
            _ => None,
        }
    }

    pub fn construct(&mut self, d: DefId, variant: u32, args: List<ast::Arg>, want: Ty, known: Ty, span: Span) -> ExprId {
        let adt = &self.cx.p.adts[&d];
        let v = &adt.variants[variant as usize];
        let ty = if known != NO { known } else { self.adt_instance(d, NO) };
        if want != NO && ty.has(flags::INFER) {
            let snap = self.s.infer.snapshot();
            if self.s.infer.unify(ty, want) { self.s.infer.commit(snap) } else { self.s.infer.rollback(snap) }
        }
        self.well_formed(ty, span);
        let given = &self.ast.args[args];
        if !v.tuple || given.len() != v.fields.len() {
            let msg = if v.fields.is_empty() {
                format!("`{}` carries no data", v.name)
            } else if !v.tuple {
                format!("`{0}` has named fields: write `{0} {{ .. }}`", v.name)
            } else {
                format!("`{}` takes {} value{}, found {}", v.name, v.fields.len(), if v.fields.len() == 1 { "" } else { "s" }, given.len())
            };
            self.diags.push(Diag::error("E0202", span, msg));
            self.check_args_loosely(args);
            return self.push(ExprKind::Error, ty, span);
        }
        let TyKind::Adt(_, inst) = ty.kind() else { unreachable!() };
        let mut fs = vec![];
        let (now, later): (Vec<usize>, Vec<usize>) = (0..given.len()).partition(|i| !self.waits(v.fields[*i].ty.subst(inst)));
        for i in now.into_iter().chain(later) {
            let (g, f) = (&given[i], &v.fields[i]);
            let ft = self.settled_later(f.ty.subst(inst), self.ast.exprs[g.value].span);
            let value = if g.mode == ast::Mode::Mut {
                self.lent_part(g.value, ft)
            } else if let TyKind::MutRef(_) = self.s.infer.shallow(ft).kind() {
                let at = self.ast.exprs[g.value].span;
                self.diags.push(Diag::error("E0205", at, format!("`{}` holds a place here: write `mut {}`", v.name, self.cx.sm.text(at))).insert_before(at, "mut "));
                self.expr(g.value, NO)
            } else if g.mode == ast::Mode::Move { self.expr_to(g.value, ft) } else { self.give(g.value, ft) };
            if f.lasting {
                self.keep_as_written(value);
            }
            fs.push(FieldInit { field: i as u32, mode: Mode::Move, value });
        }
        fs.sort_by_key(|f| f.field);
        let fields = self.body.field_inits.extend(fs);
        self.push(ExprKind::Adt { variant, fields, base: ExprId::NONE }, ty, span)
    }

    fn place_handed_over(&mut self, g: ast::Arg, to: Ty) -> ExprId {
        if g.mode == ast::Mode::Mut {
            return self.lent_part(g.value, to);
        }
        let v = self.expr(g.value, NO);
        let v = self.lent_by_call(v);
        if self.is_place(v) && !matches!(self.shallow_ty(v).kind(), TyKind::MutRef(_)) {
            let at = self.ast.exprs[g.value].span;
            self.diags.push(Diag::error("E0205", at, format!("this parameter is handed a place: write `mut {}`", self.cx.sm.text(at))).insert_before(at, "mut "));
        }
        self.coerce(v, to)
    }
    pub fn lent_part(&mut self, e: ast::ExprId, ft: Ty) -> ExprId {
        let v = self.expr(e, NO);
        let v = self.to_change(v);
        let (t, ft) = (self.shallow_ty(v), self.s.infer.shallow(ft));
        if t == Ty::ERROR {
            return v;
        }
        let place = Ty::new(TyKind::MutRef(self.see_through(t)));
        if matches!(ft.kind(), TyKind::MutRef(_)) || self.s.infer.unify(ft, place) {
            return self.coerce(v, ft);
        }
        let at = self.ast.exprs[e].span;
        self.diags.push(Diag::error("E0205", at, format!("this holds {}, not a place: remove the `mut`", self.quoted(ft))));
        self.error(at)
    }

    pub fn callback(&mut self, e: ast::ExprId, ft: &'static FnTy, slot: Ty, hidden: &mut Vec<Ty>, receiver: Option<ExprId>, stays: bool) -> ExprId {
        let span = self.ast.exprs[e].span;
        let v = match self.ast.exprs[e].kind {
            ast::ExprKind::Paren(x) => return self.callback(x, ft, slot, hidden, receiver, stays),
            ast::ExprKind::Closure { .. } => {
                let lent = receiver.and_then(|r| self.receiver_lent_to_block(e, ft, r));
                let id = self.body.closures.next_id();
                if ft.kind.is_owned() {
                    self.in_place.push(id);
                }
                let made = self.closure(e, Some(ft), lent);
                if ft.kind.is_owned() && matches!(self.body.exprs[made].kind, ExprKind::Closure(_)) {
                    self.owns_what_it_uses(id, Ty::new(TyKind::Fn(ft)), span);
                }
                made
            }
            _ => match self.function_value(e) {
                Some((f, inst)) => {
                    let known = self.diags.len();
                    let named = if let Value::Fn(d) = f { Some(d) } else { None };
                    let made = self.eta(f, inst, ft, span);
                    if let Some(d) = named {
                        self.lead_to_the_one_that_fits(e, d, ft, known);
                    }
                    made
                }
                None => self.callback_value(e, ft, span, stays),
            },
        };
        let t = self.shallow_ty(v);
        if t == Ty::ERROR {
            self.s.infer.unify(slot, Ty::ERROR);
            return v;
        }
        match self.callable(t) {
            Some((ps, ret, needs, fails)) => {
                let same = ps.len() == ft.params.len() && ps.iter().zip(ft.params).all(|(a, b)| a.0 == b.0 && self.s.infer.unify(b.1, a.1));
                if !same || !self.s.infer.unify(ft.ret, ret) && ft.ret != Ty::UNIT && self.shallow_owned(ret) != Ty::NEVER {
                    let want = Ty::new(TyKind::Fn(ft));
                    let got = Ty::func(ft.kind, &ps, ret, &[], &[]);
                    self.mismatch(span, want, got);
                } else {
                    let from = self.kind_and_origins(self.behind_a_view(t)).1;
                    self.check_asks_no_more(&from, ft, &ps, ret, span);
                    if let Some(s) = self.asks_for_more(&needs, ft) {
                        let given = (0..ps.len()).map(|i| format!("x{i}")).collect::<Vec<_>>().join(", ");
                        let note = format!("give it a name and hand over a closure, which has the services of this place: `let f = {}` and `|{given}| f({given})`", self.cx.sm.text(span));
                        self.diags.push(Diag::error("E0300", span, format!("this callback gets its `{}` from who calls it, and a parameter `{}` hands none over", self.show(s), self.show(Ty::new(TyKind::Fn(ft))))).note(note));
                    }
                }
                self.bind_errors(ft, &fails, hidden);
            }
            None => {
                let want = Ty::new(TyKind::Fn(ft));
                self.mismatch(span, want, t);
                self.s.infer.unify(slot, Ty::ERROR);
                return self.error(span);
            }
        }
        if !self.s.infer.unify(slot, t) {
            let known = self.s.infer.shallow(slot);
            if known != Ty::ERROR {
                let what = if let TyKind::Closure(..) = known.kind() { "that of another callback".to_string() } else { self.quoted(known) };
                let note = "every closure has a type of its own: loop over each iterator on its own or collect both into a `Vec`, give each callback a type parameter of its own, or take it as `move fn(..)`";
                self.diags.push(Diag::error("E0200", span, format!("the type that is wanted here is already {what}")).note(note));
            }
        }
        v
    }
    fn check_asks_no_more(&mut self, from: &[Origin], ft: &'static FnTy, ps: &[(Mode, Ty)], ret: Ty, span: Span) {
        if !Origin::asks_no_more(from, ft.from) {
            let got = Ty::func_from(ft.kind, ps, ret, &[], ft.fails, from);
            self.mismatch(span, Ty::new(TyKind::Fn(ft)), got);
        }
    }
    fn shallow_owned(&self, t: Ty) -> Ty {
        self.s.infer.shallow(t)
    }
    fn bind_errors(&mut self, ft: &FnTy, raised: &[Ty], hidden: &mut Vec<Ty>) {
        let mut open = None;
        let mut listed = vec![];
        for f in ft.fails {
            let t = self.errors_in(*f);
            match t.kind() {
                TyKind::Infer(_) => open = Some(*f),
                TyKind::ErrorSet(ts) => listed.extend_from_slice(ts),
                _ => listed.push(t),
            }
        }
        let mut extra = vec![];
        for t in raised {
            let t = self.errors_in(*t);
            let each = if let TyKind::ErrorSet(ts) = t.kind() { ts } else { &[t][..] };
            extra.extend(each.iter().copied().filter(|t| !listed.contains(t)));
        }
        match open {
            Some(v) => self.s.infer.raise(v, &extra),
            None => hidden.extend_from_slice(&extra),
        }
    }

    pub fn function_value(&mut self, e: ast::ExprId) -> Option<(Value, Option<Vec<Ty>>)> {
        match self.ast.exprs[e].kind {
            ast::ExprKind::Path(p) => {
                let i = self.ast.single_ident(p)?;
                match self.value_name(i, NO)? {
                    Value::Variant(d, i) if self.cx.p.adts[&d].variants[i as usize].fields.is_empty() => None,
                    v @ (Value::Fn(_) | Value::Variant(..)) => Some((v, None)),
                    Value::Struct(d) if self.cx.p.adts[&d].variants[0].tuple => Some((Value::Variant(d, 0), None)),
                    _ => None,
                }
            }
            ast::ExprKind::Field(b, name) => match self.static_base(b)? {
                Base::Module(m) => match self.module_value(m, name) {
                    Value::Fn(d) => Some((Value::Fn(d), None)),
                    _ => None,
                },
                Base::Ty(t) => {
                    if let Some((d, _)) = t.as_adt()
                        && let Some(v) = self.variant_named(t, name.sym)
                    {
                        return (!self.cx.p.adts[&d].variants[v as usize].fields.is_empty()).then_some((Value::Variant(d, v), None));
                    }
                    let t = self.find_static(t, name.sym, name.span)?;
                    self.cx.note_def(name, t.def);
                    self.check_visible(t.def, name);
                    if self.cx.p.defs[t.def].kind != DefKind::Fn {
                        return None;
                    }
                    let mut inst = t.inst;
                    for _ in inst.len()..self.cx.p.fns[&t.def].generics.params.len() {
                        inst.push(self.s.infer.fresh(Kind::Any, Span::NONE));
                    }
                    Some((Value::Fn(t.def), Some(inst)))
                }
                _ => None,
            },
            _ => None,
        }
    }
    pub fn eta(&mut self, f: Value, inst: Option<Vec<Ty>>, ft: &'static FnTy, span: Span) -> ExprId {
        self.eta_by(ft, span, |c, ids| c.called_by_eta(f, inst, ft, ids, span))
    }
    fn eta_of_a_value(&mut self, e: ast::ExprId, ft: &'static FnTy, span: Span) -> ExprId {
        self.eta_by(ft, span, |c, ids| {
            let f = c.expr(e, NO);
            c.call_by_eta(f, ids, span)
        })
    }
    fn call_by_eta(&mut self, f: ExprId, ids: Vec<ExprId>, span: Span) -> ExprId {
        let t = self.shallow_ty(f);
        let Some((params, ret, needs, fails)) = self.callable(self.behind_a_view(t)) else { return self.error(span) };
        for s in needs {
            self.use_service(s, span, None);
        }
        let given: Vec<Arg> = ids.into_iter().zip(params).map(|(v, (mode, t))| Arg { mode, value: if mode == Mode::Read { self.read_as(v, t) } else { self.coerce(v, t) } }).collect();
        self.call_of_value(f, given, ret, fails, span)
    }
    fn callback_value(&mut self, e: ast::ExprId, ft: &'static FnTy, span: Span, stays: bool) -> ExprId {
        let v = self.expr(e, NO);
        let given = self.shallow_ty(v);
        if ft.kind.is_borrowed() && self.runs_once_and_is_owned(given) {
            if ft.kind == FnKind::Once {
                return self.run_by_who_lends_it(v, given, ft, span);
            }
            self.mismatch(span, Ty::new(TyKind::Fn(ft)), given);
            return self.error(span);
        }
        if ft.kind.is_borrowed()
            && let TyKind::View(seen) | TyKind::MutRef(seen) = given.kind()
            && self.runs_once_and_is_owned(seen)
        {
            self.only_borrowed_for_its_run(span, seen);
            return self.error(span);
        }
        let t = self.behind_a_view(given);
        match self.callable(t) {
            Some((takes, ret, needs, _)) if self.only_hands_over_otherwise(e, &takes, ft) || (self.asks_for_more(&needs, ft).is_some() || !stays && self.gives_what_nobody_reads(ret, ft)) && takes.len() == ft.params.len() && self.is_written_again(e) => {
                let before = self.diags.len();
                let is_as_good = self.asks_for_more(&needs, ft).is_none() && !self.only_hands_over_otherwise(e, &takes, ft);
                let made = self.eta_of_a_value(e, ft, span);
                if self.diags[before..].iter().any(|d| d.code == "E0200" || is_as_good) {
                    self.diags.truncate(before);
                    return v;
                }
                made
            }
            _ => v,
        }
    }
    pub fn runs_once_and_is_owned(&self, t: Ty) -> bool {
        let is_single = |t: Ty| matches!(t.kind(), TyKind::Fn(f) if f.kind == FnKind::Single);
        match t.kind() {
            TyKind::Param(i, _) => self.generics.params.get(i as usize).is_some_and(|q| matches!(q.kind, GenericKind::Implicit(b) if is_single(b))),
            _ => is_single(t),
        }
    }
    pub fn only_borrowed_for_its_run(&mut self, span: Span, ty: Ty) {
        let d = Diag::error("E0506", span, format!("this `{}` is only borrowed here, and its one run uses it up", self.show(ty)));
        self.diags.push(d.note("take it out of where it lies first: `for f in move list`, `list.pop()`, `option.take()`, or a parameter that is `move`"));
    }
    fn run_by_who_lends_it(&mut self, v: ExprId, t: Ty, ft: &'static FnTy, span: Span) -> ExprId {
        if let ExprKind::Local(l) = self.body.exprs[v].kind {
            return self.eta_that(ft, false, span, |c, ids| {
                let f = c.push(ExprKind::Local(l), t, span);
                c.call_by_eta(f, ids, span)
            });
        }
        let held = self.local(sym::UNDERSCORE, t, false, LocalKind::Var, span);
        let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local: held, sub: PatId::NONE }, ty: t, span });
        let made = self.eta_that(ft, true, span, |c, ids| {
            let f = c.push(ExprKind::Local(held), t, span);
            c.call_by_eta(f, ids, span)
        });
        let stmts = self.body.stmts.extend([Stmt { kind: StmtKind::Let { pat, init: v, els: ExprId::NONE, mode: Mode::Move }, span }]);
        let of = self.body.exprs[made].ty;
        let lent = self.push(ExprKind::Block { stmts, tail: made }, of, span);
        self.lent_out.push(lent);
        lent
    }
    fn gives_what_nobody_reads(&self, ret: Ty, ft: &FnTy) -> bool {
        !ft.kind.is_owned() && self.s.infer.shallow(ft.ret) == Ty::UNIT && self.shallow_owned(ret) != Ty::NEVER && !self.is_copy(ret)
    }
    fn asks_for_more(&self, needs: &[Ty], ft: &FnTy) -> Option<Ty> {
        let zonked: Vec<Ty> = ft.needs.iter().map(|n| self.zonk(*n)).collect();
        needs.iter().map(|n| self.zonk(*n)).find(|n| !zonked.contains(n))
    }
    fn behind_a_view(&self, t: Ty) -> Ty {
        match t.kind() {
            TyKind::View(x) => self.s.infer.shallow(x),
            _ => t,
        }
    }
    fn only_hands_over_otherwise(&self, e: ast::ExprId, takes: &[(Mode, Ty)], ft: &FnTy) -> bool {
        let is_seen = |t: Ty| matches!(self.s.infer.shallow(t).kind(), TyKind::View(_));
        let shows = |(a, b): (&(Mode, Ty), &(Mode, Ty))| a.0 == Mode::Read && (b.0 == Mode::Move || b.0 == Mode::Read && is_seen(b.1) && !is_seen(a.1));
        let fits = |x: (&(Mode, Ty), &(Mode, Ty))| x.0.0 == x.1.0 || shows(x);
        let pairs = || takes.iter().zip(ft.params);
        !ft.kind.is_owned() && takes.len() == ft.params.len() && pairs().all(fits) && pairs().any(shows) && self.names_a_value(e)
    }
    fn names_a_value(&self, e: ast::ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ast::ExprKind::Path(p) => self.ast.single_ident(p).is_some(),
            ast::ExprKind::Field(b, _) => self.names_a_value(b),
            _ => false,
        }
    }
    fn is_written_again(&self, e: ast::ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ast::ExprKind::Index(b, i) => self.is_written_again(b) && (matches!(self.ast.exprs[i].kind, ast::ExprKind::Int { .. }) || self.names_a_value(i)),
            ast::ExprKind::Field(b, _) => self.is_written_again(b),
            ast::ExprKind::Paren(x) => self.is_written_again(x),
            _ => self.names_a_value(e),
        }
    }
    fn called_by_eta(&mut self, f: Value, inst: Option<Vec<Ty>>, ft: &'static FnTy, mut ids: Vec<ExprId>, span: Span) -> ExprId {
        match f {
            Value::Fn(d) => {
                let sig = &self.cx.p.fns[&d];
                let inst = inst.unwrap_or_else(|| self.fresh_args(&sig.generics));
                if sig.params.len() != ids.len() {
                    self.count_error(d, sig, 0, ids.len(), span);
                    self.error(span)
                } else {
                    for i in 0..ids.len() {
                        let (wants, gets) = (sig.params[i].mode, ft.params[i].0);
                        if wants == Mode::Move && gets == Mode::Read {
                            self.given.push((ids[i], span));
                        } else if wants != gets && wants != Mode::Read {
                            self.diags.push(Diag::error("E0205", span, format!("parameter `{}` of `{}` must be {}", sig.params[i].name, self.cx.name(d), crate::headers::mode_words(ft.params[i].0))));
                        }
                        ids[i] = match self.implicit_bound(sig, sig.params[i].ty) {
                            Some((slot, b)) if matches!(b.kind(), TyKind::Adt(..)) => self.iterator_arg(ids[i], inst[slot], b.subst(&inst), span),
                            Some((slot, b)) => {
                                if !self.s.infer.unify(inst[slot], ft.params[i].1) {
                                    self.mismatch_of_a_part(span, inst[slot], ft.params[i].1);
                                }
                                self.fits_callback(inst[slot], b.subst(&inst), span);
                                ids[i]
                            }
                            None => {
                                let to = sig.params[i].ty.subst(&inst);
                                if sig.params[i].mode == Mode::Read { self.read_as(ids[i], to) } else { self.coerce(ids[i], to) }
                            }
                        };
                    }
                    let is_of_a_trait = self.cx.p.traits.contains_key(&self.cx.p.defs[d].parent);
                    self.finish_call(d, is_of_a_trait, sig, inst, &ids, vec![], span, span)
                }
            }
            Value::Variant(d, i) => {
                let ty = self.adt_instance(d, ft.ret);
                let v = &self.cx.p.adts[&d].variants[i as usize];
                let TyKind::Adt(_, inst) = ty.kind() else { unreachable!() };
                if v.fields.len() != ids.len() {
                    self.diags.push(Diag::error("E0202", span, format!("`{}` takes {} values, the callback gets {}", v.name, v.fields.len(), ids.len())));
                    self.error(span)
                } else {
                    let mut fs = vec![];
                    for (k, f) in v.fields.iter().enumerate() {
                        let value = self.coerce(ids[k], f.ty.subst(inst));
                        fs.push(FieldInit { field: k as u32, mode: Mode::Move, value });
                    }
                    let fields = self.body.field_inits.extend(fs);
                    self.push(ExprKind::Adt { variant: i, fields, base: ExprId::NONE }, ty, span)
                }
            }
            _ => self.error(span),
        }
    }
    fn eta_by(&mut self, ft: &'static FnTy, span: Span, call: impl FnOnce(&mut Self, Vec<ExprId>) -> ExprId) -> ExprId {
        self.eta_that(ft, ft.kind.is_owned(), span, call)
    }
    fn eta_that(&mut self, ft: &'static FnTy, moves: bool, span: Span, call: impl FnOnce(&mut Self, Vec<ExprId>) -> ExprId) -> ExprId {
        let before = self.diags.len();
        let id = self.begin_closure(ft.kind.of_a_closure(), moves);
        let mut params = vec![];
        let mut ids = vec![];
        for (m, t) in ft.params {
            let local = self.local(sym::EMPTY, *t, false, LocalKind::Param(*m), span);
            params.push(ClosureParam { mode: *m, local, pat: PatId::NONE });
            ids.push(self.push(ExprKind::Local(local), *t, span));
        }
        self.body.closures[id].from = ft.from.to_vec();
        self.enter_closure(id, ft, ft.ret);
        let v = call(self, ids);
        let v = match self.fails_of(v) {
            Some(set) => self.propagate(v, set, span),
            None => v,
        };
        let v = if ft.ret == Ty::UNIT { self.to_unit(v) } else { self.coerce(v, ft.ret) };
        self.convert_nothing_since(before);
        self.end_closure(id, ft.kind.of_a_closure(), params, v, span)
    }

    fn receiver_lent_to_block(&self, e: ast::ExprId, ft: &FnTy, receiver: ExprId) -> Option<LocalId> {
        let ast::Expr { kind: ast::ExprKind::Closure { params, body, trailing: true, .. }, span } = self.ast.exprs[e] else { return None };
        let (ExprKind::Local(l), [(Mode::Mut, t)]) = (self.body.exprs[receiver].kind, ft.params) else { return None };
        let bare = params.is_empty() && self.ast.exprs[body].span == span;
        (bare && self.zonk(*t) == self.zonk(self.body.locals[l].ty)).then_some(l)
    }
    pub fn closure(&mut self, e: ast::ExprId, expected: Option<&'static FnTy>, lent: Option<LocalId>) -> ExprId {
        let ast::Expr { kind: ast::ExprKind::Closure { params, ret: written, body, owned, .. }, span } = self.ast.exprs[e] else { unreachable!() };
        let kind = match expected {
            Some(f) => f.kind.of_a_closure(),
            None if owned => FnKind::Owned,
            None => FnKind::Many,
        };
        if let Some(f) = expected
            && f.kind.is_owned()
            && !owned
        {
            self.diags.push(Diag::error("E0206", span, "an owned callback must capture by move: write `move` before it").insert_before(span, "move "));
        }
        let given = &self.ast.closure_params[params];
        if let Some(f) = expected
            && f.params.len() != given.len() + lent.is_some() as usize
        {
            let plural = if f.params.len() == 1 { "" } else { "s" };
            self.diags.push(Diag::error("E0203", span, format!("this callback gets {} argument{plural}, found {} parameter{}", f.params.len(), given.len(), if given.len() == 1 { "" } else { "s" })));
            return self.error(span);
        }
        let id = self.begin_closure(kind, owned);
        self.frames.last_mut().unwrap().is_test = e == self.body_of_a_test;
        let mark = self.undo.len();
        let mut ps = vec![];
        let mut patterns = vec![];
        let first = lent.is_some() as u32;
        let mut stated = vec![];
        if let Some(l) = lent {
            let (name, ty) = (self.body.locals[l].name, self.body.locals[l].ty);
            let local = self.local(name, ty, true, LocalKind::Param(Mode::Mut), span);
            self.bind(name, local);
            ps.push(ClosureParam { mode: Mode::Mut, local, pat: PatId::NONE });
        }
        for (i, p) in given.iter().enumerate() {
            let pspan = self.ast.pats[p.pat].span;
            let mut mode = crate::types::mode(p.mode);
            let mut pat_mode = None;
            if let ast::PatKind::Bind { mode: m, .. } = self.ast.pats[p.pat].kind
                && m != ast::Mode::Read
            {
                pat_mode = Some(crate::types::mode(m));
            }
            mode = pat_mode.unwrap_or(mode);
            let mut handed = false;
            let mut ty = if p.ty.is_some() { self.lower_ty(p.ty) } else { NO };
            if let Some(f) = expected {
                let (m, t) = f.params[i];
                if ty != NO && !self.s.infer.unify(t, ty) {
                    self.wrong_type_of_callback(self.ast.tys[p.ty].span, pspan, t, ty);
                }
                ty = self.s.infer.shallow(t);
                handed = m == Mode::Move && mode == Mode::Mut && matches!(ty.kind(), TyKind::MutRef(x) if !matches!(self.s.infer.shallow(x).kind(), TyKind::Slice(_)));
                if mode != m && mode != Mode::Read && !handed {
                    self.diags.push(Diag::error("E0205", pspan, format!("this callback parameter is {}", crate::headers::mode_words(m))));
                }
                mode = m;
            } else if ty == NO {
                ty = self.s.infer.fresh(Kind::Any, pspan);
            }
            let name = if let ast::PatKind::Bind { name, .. } = self.ast.pats[p.pat].kind { name.sym } else { sym::UNDERSCORE };
            stated.push(crate::from::stated(self.cx, &self.generics.bounds, first + i as u32, name, (mode, ty), p.from));
            match self.ast.pats[p.pat].kind {
                ast::PatKind::Bind { name, sub: ast::PatId::NONE, .. } if !handed => {
                    let l = self.local(name.sym, ty, mode == Mode::Mut, LocalKind::Param(mode), pspan);
                    self.once(name, mark);
                    self.bind(name.sym, l);
                    ps.push(ClosureParam { mode, local: l, pat: PatId::NONE });
                }
                ast::PatKind::Wild => {
                    let l = self.local(sym::UNDERSCORE, ty, false, LocalKind::Param(mode), pspan);
                    ps.push(ClosureParam { mode, local: l, pat: PatId::NONE });
                }
                _ => {
                    let l = self.local(sym::EMPTY, ty, false, LocalKind::Param(mode), pspan);
                    ps.push(ClosureParam { mode, local: l, pat: PatId::NONE });
                    patterns.push((i, p.pat, ty, if handed { Mode::Mut } else { mode }));
                }
            }
        }
        for (i, p, ty, mode) in patterns {
            let by = match mode {
                Mode::Read => pat::By::Borrow,
                Mode::Mut => pat::By::Mut,
                Mode::Move => pat::By::Value,
            };
            self.bound_from = Some(mark);
            let q = self.pattern(p, ty, by);
            self.bound_from = None;
            self.coverage.push(Coverage { kind: CoverKind::Irrefutable(q, "a callback parameter"), span: self.ast.pats[p].span, ty });
            ps[i].pat = q;
        }
        let mut from = crate::from::clauses(self.ast, &stated, [List::EMPTY; 2], false, false, &mut self.diags);
        let known = expected.map_or(&[][..], |f| f.from);
        from.extend(known.iter().filter(|c| Origin::of(&from, c.into).is_none()).copied().collect::<Vec<_>>());
        from.sort_unstable();
        for (p, q) in given.iter().zip(&ps[first as usize..]).enumerate().filter(|(i, _)| Origin::asks(&from, first as usize + i)).map(|(_, x)| x).collect::<Vec<_>>() {
            let t = self.zonk(self.body.locals[q.local].ty);
            if !t.has(flags::INFER | flags::ERROR) && let Some(why) = crate::owned::never_written(&self.cx.p, &self.generics.bounds, t) {
                self.diags.push(crate::owned::cannot_ask(&self.cx.p, self.ast.pats[p.pat].span, t, why));
            }
        }
        self.body.closures[id].from = from;
        let written = if written.is_some() { Some((self.lower_ty(written), self.ast.tys[written].span)) } else { None };
        let ret = match (expected, written) {
            (Some(f), Some((t, at))) => {
                if !self.s.infer.unify(f.ret, t) {
                    self.mismatch_of_a_part(at, f.ret, t);
                }
                f.ret
            }
            (Some(f), None) => f.ret,
            (None, Some((t, _))) => t,
            (None, None) => self.s.infer.fresh(Kind::Any, span),
        };
        self.enter_closure(id, expected.unwrap_or(plain_fn()), ret);
        let v = if self.s.infer.shallow(ret) == Ty::UNIT { self.discard(body) } else { self.closure_body(body, ret) };
        self.unbind(mark);
        self.end_closure(id, kind, ps, v, span)
    }
    fn closure_body(&mut self, body: ast::ExprId, ret: Ty) -> ExprId {
        let text = self.open_text.len();
        let v = self.expr(body, ret);
        self.open_text.truncate(text);
        let t = self.shallow_ty(v);
        if t == Ty::NEVER && self.s.infer.kind(ret) == Some(Kind::Any) && self.s.infer.shallow(ret) == ret {
            return v;
        }
        self.coerce(v, ret)
    }
    fn begin_closure(&mut self, kind: FnKind, moves: bool) -> ClosureId {
        let parent = self.frames.last().map_or(ClosureId::NONE, |f| f.closure);
        self.closure_parents.push(parent);
        self.closure_ranges.push((self.body.exprs.len() as u32, 0));
        let id = self.body.closures.push(Closure { kind, moves, params: vec![], captures: vec![], copies: vec![], body: ExprId::NONE, ret: Ty::UNIT, needs: vec![], given: vec![], fails: vec![], from: vec![] });
        self.frames.push(Frame { closure: id, ret: NO, item: NO, fails: &[], raised: vec![], used: vec![], services_base: self.services.len(), loops_base: self.loops.len(), defer: None, is_test: false });
        id
    }
    fn enter_closure(&mut self, id: ClosureId, ft: &FnTy, ret: Ty) {
        debug_assert_eq!(self.frames.last().unwrap().closure, id);
        let mut fails: Vec<Ty> = vec![];
        for f in ft.fails {
            match self.s.infer.raises(*f) {
                Some(known) => fails.extend_from_slice(known),
                None => fails.extend(Some(self.errors_in(*f)).filter(|f| !f.has(flags::INFER))),
            }
        }
        let f = self.frames.last_mut().unwrap();
        f.ret = ret;
        f.fails = intern_tys(&fails);
        if !ft.kind.is_owned() {
            return;
        }
        for s in ft.needs {
            let service = self.zonk(*s);
            let handler = self.local(sym::EMPTY, Ty::UNIT, false, LocalKind::Var, Span::NONE);
            self.services.push(service);
            self.body.closures[id].given.push((service, handler));
        }
    }
    fn end_closure(&mut self, id: ClosureId, kind: FnKind, params: Vec<ClosureParam>, body: ExprId, span: Span) -> ExprId {
        let f = self.frames.pop().unwrap();
        self.closure_ranges[id.0 as usize].1 = self.body.exprs.len() as u32;
        self.leave_services(f.services_base);
        if kind == FnKind::Owned && !self.in_place.contains(&id) && self.captures_anything(id) {
            self.need_alloc(span, "an owned callback that captures");
        }
        let mut fails = f.fails.to_vec();
        fails.extend(f.raised);
        let c = &mut self.body.closures[id];
        *c = Closure { kind, moves: c.moves, params, captures: vec![], copies: vec![], body, ret: f.ret, needs: f.used, given: std::mem::take(&mut c.given), fails, from: std::mem::take(&mut c.from) };
        let args: Vec<Ty> = self.generics.params.iter().enumerate().map(|(i, p)| Ty::param(i as u32, p.name)).collect();
        let ty = Ty::new(TyKind::Closure(self.owner, id.0, intern_tys(&args)));
        self.push(ExprKind::Closure(id), ty, span)
    }
    fn captures_anything(&self, id: ClosureId) -> bool {
        let (from, to) = self.closure_ranges[id.0 as usize];
        self.body.exprs.raw[from as usize..to as usize].iter().any(|x| matches!(x.kind, ExprKind::Local(l) if !self.inside(self.owners[l.0 as usize], id)))
    }
    pub fn own_closure(&mut self, e: ExprId, id: ClosureId, f: &'static FnTy, to: Ty, span: Span) -> ExprId {
        let c = &self.body.closures[id];
        let (n, ret) = (c.params.len(), c.ret);
        let ps: Vec<(Mode, Ty)> = c.params.iter().map(|p| (p.mode, self.body.locals[p.local].ty)).collect();
        let same = n == f.params.len() && ps.iter().zip(f.params).all(|(a, b)| a.0 == b.0 && self.s.infer.unify(a.1, b.1));
        if !same || !self.s.infer.unify(f.ret, ret) {
            let got = Ty::func(FnKind::Owned, &ps, ret, &[], &[]);
            self.mismatch(span, to, got);
            return self.error(span);
        }
        let from = self.body.closures[id].from.clone();
        self.check_asks_no_more(&from, f, &ps, ret, span);
        if matches!(self.body.exprs[e].kind, ExprKind::Closure(_)) && self.body.closures[id].from.is_empty() {
            self.body.closures[id].from = f.from.to_vec();
        }
        let alloc = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        if self.body.closures[id].kind != FnKind::Owned && self.body.closures[id].needs.iter().all(|s| *s == alloc) {
            let made = self.body.exprs.iter().find(|x| matches!(x.kind, ExprKind::Closure(c) if c == id)).map_or(span, |x| x.span);
            let d = Diag::error("E0206", span, "an owned callback must capture by move: write `move` before it");
            let d = if made == span { d } else { d.label(made, "written here") };
            self.diags.push(d.insert_before(made, "move "));
        }
        if self.body.closures[id].given.is_empty() && !f.needs.is_empty() && !self.is_handed_its_services(e, id, f) {
            let to = self.show(to);
            self.diags.push(Diag::error("E0300", span, format!("this callback is used elsewhere with the services of the function it is written in, and `{to}` gets them from its callers")).note(format!("give it this type where it is made: `let name: {to} = move |..| ..`")));
            return self.error(span);
        }
        let raised = self.body.closures[id].fails.clone();
        let mut extra = vec![];
        self.bind_errors(f, &raised, &mut extra);
        if let Some(t) = extra.first() {
            self.diags.push(Diag::error("E0301", span, format!("this callback can fail with `{}`, which its type `{}` does not allow", self.show(*t), self.show(to))));
        }
        self.body.closures[id].fails.extend_from_slice(f.fails);
        self.owns_what_it_uses(id, to, span);
        let kept = self.push(ExprKind::Coerce(Coercion::Closure, e), to, span);
        self.kept.push((id, kept));
        kept
    }
    pub fn check_kept_as_one_type(&mut self) {
        let kept = std::mem::take(&mut self.kept);
        for (k, (id, e)) in kept.iter().enumerate() {
            let Some((_, first)) = kept[..k].iter().find(|x| x.0 == *id) else { continue };
            let (a, b) = (&self.body.exprs[*first], &self.body.exprs[*e]);
            let (TyKind::Fn(f), TyKind::Fn(g)) = (a.ty.kind(), b.ty.kind()) else { continue };
            if f.needs == g.needs && Ty::error_set(f.fails) == Ty::error_set(g.fails) {
                continue;
            }
            let (one, other, at, before) = (self.show(a.ty), self.show(b.ty), b.span, a.span);
            self.diags.push(Diag::error("E0301", at, format!("this callback is kept as `{other}` here and as `{one}` elsewhere")).label(before, "kept with the other type here").note("one closure has one list of errors and services: write one closure for each type, or let both places take the same type"));
        }
    }
    fn is_handed_its_services(&mut self, e: ExprId, id: ClosureId, f: &'static FnTy) -> bool {
        let is_named = match self.body.exprs[e].kind {
            ExprKind::Closure(_) => false,
            ExprKind::Local(_) => true,
            _ => return false,
        };
        let types: Vec<Ty> = self.body.exprs.iter().map(|x| x.ty).collect();
        let owner = self.owner;
        let uses = types.into_iter().filter(|t| self.zonk(*t).any(&mut |t| matches!(t.kind(), TyKind::Closure(d, i, _) if d == owner && i == id.0))).count();
        if uses != 1 + is_named as usize {
            return false;
        }
        for s in f.needs {
            let service = self.zonk(*s);
            let handler = self.local(sym::EMPTY, Ty::UNIT, false, LocalKind::Var, Span::NONE);
            let c = &mut self.body.closures[id];
            c.given.push((service, handler));
            c.needs.retain(|n| *n != service);
        }
        true
    }
    fn owns_what_it_uses(&mut self, id: ClosureId, to: Ty, span: Span) {
        let alloc = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        if let Some(s) = self.body.closures[id].needs.iter().find(|s| **s != alloc) {
            let s = self.show(*s);
            let named = format!("it may be called where the service no longer exists: write `needs {s}` behind its type `{}` and let its callers hand the service over; a function that only calls it can take it as `fn(..)`, which may use the services of the function it is written in", self.show(to));
            self.diags.push(Diag::error("E0300", span, format!("an owned callback cannot capture the service `{s}`")).note(named));
        }
    }

    fn old(&mut self, args: List<ast::Arg>, want: Ty, span: Span) -> ExprId {
        let [a] = self.ast.args[args] else {
            self.diags.push(Diag::error("E0203", span, "`old` takes one argument"));
            return self.error(span);
        };
        if !self.old_ok {
            self.diags.push(Diag::error("E0305", span, "`old` can only be used in `ensures`, `assert`, `assume` and loop invariants"));
        }
        let v = self.expr(a.value, want);
        if let Some(l) = self.without_value_on_entry(v) {
            let name = self.body.locals[l].name;
            let told = format!("`{name}` has no value there: keep it in a `let` before it changes, and state something about that");
            self.diags.push(Diag::error("E0305", span, "`old(x)` is the value that a parameter of the function had when the function was called").note(told));
        }
        let t = self.body.exprs[v].ty;
        self.push(ExprKind::Old(v), t, span)
    }
    fn without_value_on_entry(&self, mut e: ExprId) -> Option<LocalId> {
        loop {
            match self.body.exprs[e].kind {
                ExprKind::Field(a, _) | ExprKind::Index(a, _) | ExprKind::Slice { base: a, .. } | ExprKind::Coerce(_, a) | ExprKind::Len(a) => e = a,
                ExprKind::Local(l) => return (self.body.locals[l].may_change() && !self.body.params.contains(&l)).then_some(l),
                _ => return None,
            }
        }
    }
}

fn plain_fn() -> &'static FnTy {
    static PLAIN: FnTy = FnTy { kind: FnKind::Many, params: &[], ret: Ty::UNIT, needs: &[], fails: &[], from: &[], like: DefId::NONE };
    &PLAIN
}
fn may_keep(sig: &FnSig, param: usize) -> bool {
    let is_bare = matches!(sig.ret.kind(), TyKind::Never | TyKind::Int(_) | TyKind::Bool | TyKind::Char | TyKind::Float(_)) || sig.ret == Ty::UNIT;
    let leads_on = |o: &Origin| o.into != Origin::ERROR && (param >= Origin::MOST || o.from & 1 << param != 0);
    sig.callbacks != Callbacks::IN_TURN || sig.keeps || sig.params[param].mode == Mode::Move || sig.from.iter().any(leads_on) || sig.from.is_empty() && !is_bare
}
