mod arrays;
mod behind;
mod boxes;
mod call;
mod cards;
mod capture;
mod effects;
mod exhaust;
mod expr;
mod finish;
mod indexed;
mod jump;
mod lend;
mod lent_types;
mod method;
mod offer;
mod older;
mod order;
mod owners;
mod pat;
mod path;
mod places;
mod pure;
mod reads;
mod select;
mod stays;
mod stmt;
mod taken;
mod texts;
mod viewed;
mod written;

use crate::cx::*;
use crate::uses::{Reader, read_by};
use crate::vocabulary;
use crate::headers::EMPTY;
use crate::infer::{Infer, Kind};
use crate::resolve::LARGEST;
use crate::types::{Sink, TyEnv, too_large};
use dream_ast as ast;
use dream_ast::{Ast, ItemKind};
use dream_base::{Diag, Severity, Span, Symbol, sym};
use dream_thir::*;

pub const NO: Ty = Ty(u32::MAX);

#[derive(Default)]
pub struct Scratch<'a> {
    names: Vec<u32>,
    infer: Infer<'a>,
    ty_bufs: Vec<Vec<Ty>>,
    id_bufs: Vec<Vec<ExprId>>,
    body: Body,
    owners: Vec<ClosureId>,
    undo: Vec<(Symbol, u32)>,
    given: Vec<(ExprId, Span)>,
}

fn exact<T: Clone>(work: &mut Vec<T>) -> Vec<T> {
    let out = work.clone();
    work.clear();
    out
}
fn exact_body(w: &mut Body) -> Box<Body> {
    let mut out = Box::new(Body { result_local: std::mem::take(&mut w.result_local), value: std::mem::take(&mut w.value), ..Body::default() });
    out.exprs.raw = exact(&mut w.exprs.raw);
    out.pats.raw = exact(&mut w.pats.raw);
    out.locals.raw = exact(&mut w.locals.raw);
    out.closures.raw = std::mem::take(&mut w.closures.raw);
    out.stmts.raw = exact(&mut w.stmts.raw);
    out.expr_lists.raw = exact(&mut w.expr_lists.raw);
    out.pat_lists.raw = exact(&mut w.pat_lists.raw);
    out.args.raw = exact(&mut w.args.raw);
    out.arms.raw = exact(&mut w.arms.raw);
    out.field_inits.raw = exact(&mut w.field_inits.raw);
    out.field_pats.raw = exact(&mut w.field_pats.raw);
    out.interp.raw = exact(&mut w.interp.raw);
    out.params = std::mem::take(&mut w.params);
    out.requires = std::mem::take(&mut w.requires);
    out.ensures = std::mem::take(&mut w.ensures);
    out.raw_requires = std::mem::take(&mut w.raw_requires);
    out.raw_ensures = std::mem::take(&mut w.raw_ensures);
    out.asks = std::mem::take(&mut w.asks);
    out.sinks = std::mem::take(&mut w.sinks);
    out.needs_at = std::mem::take(&mut w.needs_at);
    out.copies = std::mem::take(&mut w.copies);
    out.stops_a_test = std::mem::take(&mut w.stops_a_test);
    out
}

struct How {
    tells_handlers: bool,
    glances: bool,
}

pub struct Checked<'a> {
    scratch: Scratch<'a>,
    pub body: Option<Box<Body>>,
    pub diags: Vec<Diag>,
    pub refs: Vec<DefId>,
    pub hidden: Option<Ty>,
    pub needs: Vec<Ty>,
    named_handlers: bool,
}

struct Frame {
    closure: ClosureId,
    ret: Ty,
    item: Ty,
    fails: Tys,
    raised: Vec<Ty>,
    used: Vec<Ty>,
    services_base: usize,
    loops_base: usize,
    defer: Option<usize>,
    is_test: bool,
}
struct LoopCx {
    id: LoopId,
    label: Symbol,
    value: Ty,
    breaks: bool,
    takes_value: bool,
}
struct Obligation {
    ty: Ty,
    trait_: TraitRef,
    span: Span,
    depth: u32,
}
struct Coverage {
    kind: CoverKind,
    span: Span,
    ty: Ty,
}
enum CoverKind {
    Arms(dream_base::List<Arm>),
    Irrefutable(PatId, &'static str),
}

pub struct Fcx<'a> {
    pub cx: &'a Cx<'a>,
    ast: &'a Ast,
    block_scopes: &'a dream_base::FxHashMap<ast::ExprId, ScopeId>,
    scope: ScopeId,
    owner: DefId,
    generics: &'a Generics,
    self_ty: Option<Ty>,
    assoc: &'a [(Symbol, Ty)],
    body: Body,
    owners: Vec<ClosureId>,
    closure_parents: Vec<ClosureId>,
    in_place: Vec<ClosureId>,
    closure_ranges: Vec<(u32, u32)>,
    handler_value: ast::ExprId,
    asserting: bool,
    singles: dream_base::FxHashMap<ExprId, u32>,
    looked_at: Vec<LocalId>,
    gathered: (ast::ExprId, Ty),
    items_wanted: Ty,
    s: Scratch<'a>,
    undo: Vec<(Symbol, u32)>,
    diags: Vec<Diag>,
    loops: Vec<LoopCx>,
    next_loop: u32,
    frames: Vec<Frame>,
    services: Vec<Ty>,
    provides: Vec<(usize, Option<Ty>)>,
    tells_handlers: bool,
    glances: bool,
    named_handlers: bool,
    start_services: usize,
    pending: Vec<Obligation>,
    lent_types: Vec<lent_types::LentType>,
    callbacks: Vec<(Ty, Ty, Span)>,
    coverage: Vec<Coverage>,
    interps: Vec<ExprId>,
    open_text: Vec<(ExprId, bool)>,
    yields: u32,
    deferred: Vec<expr::DeferredOp>,
    counted: Vec<(Ty, Span, &'static str)>,
    given: Vec<(ExprId, Span)>,
    places: places::Places,
    repeated: Vec<ExprId>,
    given_to_c: Vec<(ExprId, bool)>,
    lent_out: Vec<ExprId>,
    kept: Vec<(ClosureId, ExprId)>,
    by_index: Vec<(ExprId, Ty)>,
    by_lending: Vec<ExprId>,
    lent_to_operators: Vec<ExprId>,
    lends: bool,
    views_in_arms: Vec<ExprId>,
    handlers: Vec<DefId>,
    missing: Vec<Ty>,
    cause: Span,
    depth: u32,
    bound_from: Option<usize>,
    last_range: Option<ast::ExprId>,
    ghostly: bool,
    veiled: ExprId,
    dropped: Vec<Ty>,
    no_fails: Ty,
    early: Option<usize>,
    quotes: bool,
    spec: bool,
    spec_code: Vec<pure::SpecCode>,
    hoisted: Vec<order::Hoisted>,
    indexed: Vec<ExprId>,
    shows_texts: bool,
    body_of_a_test: ast::ExprId,
    silent: Vec<(Span, [Span; 2])>,
    borrows_tuple: bool,
    old_ok: bool,
    alternatives: Vec<(Symbol, LocalId)>,
    in_alternative: bool,
    hidden: Option<Ty>,
}

fn literal_as(ty: Ty, wide: f64, noted: u32) -> f64 {
    use dream_base::half;
    match ty {
        Ty::F16 => half::to_f64(half::half_of(wide, noted)),
        Ty::F32 => half::single_of(wide, noted) as f64,
        _ => wide,
    }
}

pub fn check_body<'a>(cx: &'a Cx<'a>, owner: DefId, s: &mut Scratch<'a>) -> Checked<'a> {
    let mut c = read_by(Reader::Body(owner), || {
        let c = check(cx, owner, std::mem::take(s), true);
        let is_in_doubt = c.named_handlers && c.diags.iter().any(|d| d.is_error());
        if is_in_doubt { check(cx, owner, c.scratch, false) } else { c }
    });
    *s = std::mem::take(&mut c.scratch);
    c
}
fn check<'a>(cx: &'a Cx<'a>, owner: DefId, s: Scratch<'a>, tells_handlers: bool) -> Checked<'a> {
    check_as(cx, owner, s, How { tells_handlers, glances: false })
}
fn check_as<'a>(cx: &'a Cx<'a>, owner: DefId, s: Scratch<'a>, how: How) -> Checked<'a> {
    let src = cx.src[owner];
    let sig = cx.p.fns.get(&owner);
    let kind = cx.p.defs[owner].kind;
    let (container, self_ty) = if src.thunk.is_some() { (None, cx.container(cx.p.defs[owner].parent).1) } else { cx.container(owner) };
    let generics = match sig {
        Some(s) => &s.generics,
        None => container.unwrap_or(&EMPTY),
    };
    let mut f = start(cx, owner, src, generics, self_ty, s);
    (f.tells_handlers, f.glances) = (how.tells_handlers, how.glances);
    let item = cx.item(owner);
    if src.thunk.is_some() && src.thunk_ty.is_none() {
        return f.invariants(sig.unwrap(), item.kind);
    }
    if src.thunk.is_some() {
        let ret = sig.unwrap().ret;
        f.enter(ret, &[], NO);
        let v = f.expr_to(src.thunk, ret);
        f.keep_as_written(v);
        return f.done(v);
    }
    match (kind, item.kind) {
        (DefKind::Fn, ItemKind::Fn(d)) => f.function(sig.unwrap(), d),
        (DefKind::Const, ItemKind::Const { value, .. }) => {
            let ty = cx.p.consts[&owner];
            f.enter(NO, &[], NO);
            if value.is_none() {
                return f.nothing();
            }
            f.run_early();
            let v = f.expr_to(value, ty);
            f.done(v)
        }
        (DefKind::Law, ItemKind::Law { body, .. }) => f.law(sig.unwrap(), body),
        (DefKind::Test, ItemKind::Test { body, .. }) => {
            f.enter(Ty::UNIT, &[], NO);
            f.provide_roots();
            f.start_services = f.services.len();
            let v = f.discard(body);
            f.done(v)
        }
        _ => f.nothing(),
    }
}
fn glance<'a>(cx: &'a Cx<'a>, of: DefId) -> Option<Box<Body>> {
    if of.0 as usize >= cx.src.len() {
        return None;
    }
    let c = check_as(cx, of, Scratch::default(), How { tells_handlers: false, glances: true });
    c.body.filter(|b| b.value.0.is_some())
}
pub fn check_number<'a>(cx: &'a Cx<'a>, owner: DefId, src: Src, ty: Ty) -> (Option<Box<Body>>, Vec<Diag>) {
    let mut f = start(cx, owner, src, &EMPTY, None, Scratch::default());
    f.enter(NO, &[], NO);
    f.run_early();
    let v = f.expr_to(src.thunk, ty);
    let c = f.done(v);
    (c.body, c.diags)
}
fn start<'a>(cx: &'a Cx<'a>, owner: DefId, src: Src, generics: &'a Generics, self_ty: Option<Ty>, mut s: Scratch<'a>) -> Fcx<'a> {
    s.infer.reset(&cx.p, &generics.bounds);
    Fcx {
        cx,
        ast: &cx.asts[src.ast as usize],
        block_scopes: &cx.block_scopes[src.ast as usize],
        scope: src.scope,
        owner,
        generics,
        self_ty,
        assoc: cx.own_assoc(if src.thunk.is_some() { cx.p.defs[owner].parent } else { owner }),
        body: std::mem::take(&mut s.body),
        owners: std::mem::take(&mut s.owners),
        closure_parents: vec![],
        in_place: vec![],
        singles: Default::default(),
        looked_at: vec![],
        gathered: (ast::ExprId::NONE, NO),
        items_wanted: NO,
        closure_ranges: vec![],
        undo: std::mem::take(&mut s.undo),
        diags: vec![],
        loops: vec![],
        next_loop: 0,
        frames: vec![],
        services: vec![],
        provides: vec![],
        tells_handlers: false,
        glances: false,
        named_handlers: false,
        start_services: 0,
        pending: vec![],
        lent_types: vec![],
        callbacks: vec![],
        coverage: vec![],
        interps: vec![],
        open_text: vec![],
        yields: 0,
        handler_value: ast::ExprId::NONE,
        asserting: false,
        deferred: vec![],
        counted: vec![],
        given: std::mem::take(&mut s.given),
        places: Default::default(),
        repeated: vec![],
        given_to_c: vec![],
        lent_out: vec![],
        kept: vec![],
        by_index: vec![],
        by_lending: vec![],
        lent_to_operators: vec![],
        lends: false,
        views_in_arms: vec![],
        s,
        handlers: vec![],
        missing: vec![],
        cause: Span::NONE,
        depth: 0,
        bound_from: None,
        last_range: None,
        ghostly: false,
        veiled: ExprId::NONE,
        dropped: vec![],
        no_fails: Ty::error_set(&[]),
        early: None,
        quotes: false,
        spec: false,
        spec_code: vec![],
        hoisted: vec![],
        indexed: vec![],
        shows_texts: false,
        body_of_a_test: ast::ExprId::NONE,
            silent: vec![],
        borrows_tuple: false,
        old_ok: false,
        alternatives: vec![],
        in_alternative: false,
        hidden: None,
    }
}

impl<'a> Fcx<'a> {
    fn enter(&mut self, ret: Ty, fails: Tys, item: Ty) {
        let fails = if fails.iter().any(|t| t.has(flags::ASSOC)) { self.error_types(Ty::error_set(fails)) } else { fails };
        self.frames.push(Frame { closure: ClosureId::NONE, ret, item, fails, raised: vec![], used: vec![], services_base: 0, loops_base: 0, defer: None, is_test: self.cx.p.defs[self.owner].kind == DefKind::Test });
    }
    fn nothing(self) -> Checked<'a> {
        self.close(vec![], false)
    }
    fn close(mut self, refs: Vec<DefId>, keep: bool) -> Checked<'a> {
        let needs = self.frames.first_mut().map_or(vec![], |f| std::mem::take(&mut f.used));
        let body = exact_body(&mut self.body);
        self.owners.clear();
        self.undo.clear();
        self.given.clear();
        let scratch = Scratch { body: self.body, owners: self.owners, undo: self.undo, given: self.given, ..self.s };
        Checked { scratch, body: keep.then_some(body), diags: self.diags, refs, hidden: self.hidden, needs, named_handlers: self.named_handlers }
    }

    fn function(mut self, sig: &'a FnSig, d: ast::FnDecl) -> Checked<'a> {
        let has_body = d.body.is_some() || !d.body_tokens.is_empty();
        if !has_body && !sig.has_contracts {
            return self.nothing();
        }
        let item = match (sig.generator, sig.ret.kind()) {
            (Some(t), _) => t,
            _ => NO,
        };
        let ret = if sig.generator.is_some() { Ty::UNIT } else { sig.ret };
        self.enter(ret, intern_tys(&sig.fails), item);
        self.services.extend_from_slice(&sig.needs);
        let written = &self.ast.tokens[d.body_tokens.start as usize..d.body_tokens.end as usize];
        self.tells_handlers &= written.iter().filter(|t| t.kind == dream_ast::token::TokenKind::KwProvide).count() + !sig.needs.is_empty() as usize > 1;
        let parent = self.cx.p.defs[self.owner].parent;
        if let Some(s) = self.cx.p.services.get(&parent) {
            let args: Vec<Ty> = s.generics.params.iter().enumerate().map(|(i, p)| Ty::param(i as u32, p.name)).collect();
            self.services.push(Ty::new(TyKind::Service(parent, intern_tys(&args))));
        }
        for (p, q) in sig.params.iter().zip(&self.ast.params[d.params]) {
            let l = self.local(p.name, p.ty, p.mode == Mode::Mut, LocalKind::Param(p.mode), q.name.span);
            self.bind(p.name, l);
            self.body.params.push(l);
        }
        if matches!(sig.flavor, FnFlavor::Comptime | FnFlavor::Macro) {
            self.run_early();
        }
        let mark = self.undo.len();
        for &r in &self.ast.expr_lists[d.requires] {
            let c = self.contract(r);
            if sig.intrinsic.is_some() || self.speaks_of_memory(c) { self.body.raw_requires.push(c) } else { self.body.requires.push(c) }
            self.unbind(mark);
        }
        if !d.ensures.is_empty() {
            let ret = if sig.ret.has(flags::OPAQUE) { Ty::ERROR } else { sig.ret };
            let l = self.local(sym::RESULT, ret, false, LocalKind::Result, item_span(self.cx, self.owner));
            self.body.result_local = LocalIdOpt(l);
            self.old_ok = true;
            for &r in &self.ast.expr_lists[d.ensures] {
                self.bind(sym::RESULT, l);
                let c = self.contract(r);
                if sig.intrinsic.is_some() || self.speaks_of_memory(c) { self.body.raw_ensures.push(c) } else { self.body.ensures.push(c) }
                self.unbind(mark);
            }
            self.old_ok = false;
        }
        if !has_body {
            self.finish();
            let refs = self.references();
            return self.close(refs, true);
        }
        self.body.asks = crate::owned::asked(self.cx, self.owner, sig, d.generics);
        let end = |t: ast::TyId, name: Span| if t.is_some() { self.ast.tys[t].span } else { name };
        let filled = self.ast.params[d.params].iter().zip(0..).zip(&sig.params).filter(|(_, q)| crate::from::may_store(q.mode, q.ty)).map(|(p, _)| p);
        let needs_brackets = |t: ast::TyId| t.is_some() && matches!(self.ast.tys[t].kind, ast::TyKind::Fn { ret, .. } if ret.is_some()) && !self.cx.sm.text(self.ast.tys[t].span).starts_with('(');
        let bare = |p: &ast::Param| if p.from.is_empty() && needs_brackets(p.ty) { self.ast.tys[p.ty].span } else { Span::NONE };
        self.body.sinks = filled.map(|(p, into)| SinkAt { into, at: crate::from::sink_at(self.ast, end(p.ty, p.name.span), p.from), lends: bare(p) }).collect();
        if d.ret.is_some() {
            let ret = self.ast.tys[d.ret].span;
            let text = self.cx.sm.text(ret);
            let is_lent = d.from.is_empty() && (text == "str" || text.starts_with('[') && text.ends_with(']'));
            self.body.sinks.push(SinkAt { into: Origin::RESULT, at: crate::from::sink_at(self.ast, ret, d.from), lends: if is_lent { ret } else { Span::NONE } });
        }
        if let Some(last) = self.ast.ty_lists[d.fails].last() {
            self.body.sinks.push(SinkAt { into: Origin::ERROR, at: crate::from::sink_at(self.ast, self.ast.tys[*last].span, d.fails_from), lends: Span::NONE });
        }
        let needed = &self.ast.ty_lists[d.needs];
        if needed.len() == sig.needs.len() {
            self.body.needs_at = sig.needs.iter().zip(needed).map(|(s, t)| (*s, self.ast.tys[*t].span)).collect();
        }
        let v = if sig.flavor == FnFlavor::Ghost { self.in_spec(true, |f| f.function_body(d.body, ret)) } else { self.function_body(d.body, ret) };
        let is_called = !self.cx.for_wasm && matches!(sig.c, Some(CFn::Called { .. })) && sig.needs.iter().any(|n| matches!(n.kind(), TyKind::Service(s, _) if s == self.cx.lang.alloc)) && self.cx.p.owner_of_the_call(sig).is_none();
        let v = if is_called { self.within_its_call(v) } else { v };
        if matches!(sig.c, Some(CFn::Imported)) {
            self.given.clear();
        }
        self.done(v)
    }
    fn function_body(&mut self, body: ast::ExprId, ret: Ty) -> ExprId {
        if ret == Ty::UNIT {
            self.discard(body)
        } else if let TyKind::Opaque(f, _) = ret.kind()
            && f == self.owner
        {
            self.iterator_body(body)
        } else {
            self.expr_to(body, ret)
        }
    }

    fn invariants(mut self, sig: &'a FnSig, item: ItemKind) -> Checked<'a> {
        let ItemKind::Struct { invariants, fields, .. } = item else { return self.nothing() };
        self.enter(Ty::BOOL, &[], NO);
        self.spec = true;
        let spans = [item_span(self.cx, self.owner)].into_iter().chain(self.ast.fields[fields].iter().map(|f| f.name.span));
        for (p, span) in sig.params.iter().zip(spans) {
            let l = self.local(p.name, p.ty, false, LocalKind::Param(Mode::Read), span);
            self.bind(p.name, l);
            self.body.params.push(l);
        }
        let mark = self.undo.len();
        for &e in &self.ast.expr_lists[invariants] {
            let c = self.contract(e);
            if self.speaks_of_memory(c) { self.body.raw_requires.push(c) } else { self.body.requires.push(c) }
            self.unbind(mark);
        }
        self.finish();
        let refs = self.references();
        self.close(refs, true)
    }

    fn iterator_body(&mut self, e: ast::ExprId) -> ExprId {
        let v = self.expr(e, NO);
        let v = self.reveal(v);
        if self.hidden.is_none() && self.diags.iter().all(|d| d.severity != Severity::Error) {
            let span = item_span(self.cx, self.owner);
            self.diags.push(Diag::error("E0239", span, "this function neither returns an iterator nor yields a value, so it is not known which kind of iterator it gives").note("`yield` the values in a loop, or return the iterator of something else"));
        }
        v
    }
    fn reveal(&mut self, v: ExprId) -> ExprId {
        let t = self.shallow_ty(v);
        let span = self.body.exprs[v].span;
        if t == Ty::NEVER || t == Ty::ERROR {
            return v;
        }
        let item = self.cx.p.opaque[&self.owner].item;
        let hidden = match self.iterated(t) {
            Some(i) => {
                if !self.s.infer.unify(i, item) {
                    self.mismatch_of_a_part(span, item, i);
                }
                self.s.infer.zonk(t)
            }
            None => {
                let d = Diag::error("E0200", span, format!("expected an iterator over `{}`, found `{}`", self.show(item), self.show(t)));
                self.diags.push(if matches!(t.kind(), TyKind::Slice(_) | TyKind::Array(..)) || self.is_lang(t, self.cx.lang.vec) { d.note("call `.iter()` on it, or `yield` the elements in a loop") } else { d.note("a function returning `Iter` either yields values or returns another iterator") });
                return self.error(span);
            }
        };
        match self.hidden {
            Some(h) if h != hidden => {
                self.diags.push(Diag::error("E0239", span, "every return of this function must give the same kind of iterator").note("use `yield` in the branches instead"));
            }
            _ => self.hidden = Some(hidden),
        }
        let ret = self.frames[0].ret;
        self.push(ExprKind::Coerce(Coercion::Reveal, v), ret, span)
    }

    fn law(mut self, sig: &'a FnSig, body: ast::ExprId) -> Checked<'a> {
        self.enter(Ty::UNIT, &[], NO);
        let ast::ItemKind::Law { params, .. } = self.cx.item(self.owner).kind else { unreachable!() };
        for (p, q) in sig.params.iter().zip(&self.ast.params[params]) {
            let l = self.local(p.name, p.ty, false, LocalKind::Param(Mode::Read), q.name.span);
            self.bind(p.name, l);
            self.body.params.push(l);
        }
        let ast::ExprKind::Block { stmts, tail } = self.ast.exprs[body].kind else { return self.nothing() };
        let span = self.ast.exprs[body].span;
        let out = self.in_spec(false, |f| f.law_body(stmts, tail));
        let stmts = self.body.stmts.extend(out);
        let v = self.push(ExprKind::Block { stmts, tail: ExprId::NONE }, Ty::UNIT, span);
        self.done(v)
    }
    fn law_body(&mut self, stmts: dream_base::List<ast::Stmt>, tail: ast::ExprId) -> Vec<Stmt> {
        let mut out = vec![];
        let sampled = self.cx.p.laws[&self.owner].sampled;
        for st in &self.ast.stmts[stmts] {
            if sampled
                && let ast::StmtKind::Step { by, .. } | ast::StmtKind::Assert { by, .. } = st.kind
                && by.is_some()
            {
                self.diags.push(Diag::error("E0305", self.ast.exprs[by].span, "a sampled law is not proven, so nothing is needed after `by`"));
                continue;
            }
            match st.kind {
                ast::StmtKind::Expr(e) => {
                    let c = self.contract(e);
                    out.push(Stmt { kind: StmtKind::Expr(c), span: st.span });
                }
                ast::StmtKind::Step { goal, by } => {
                    let cond = self.push(ExprKind::Bool(true), Ty::BOOL, st.span);
                    let by = self.lemma(by);
                    let c = self.contract(goal);
                    out.push(Stmt { kind: StmtKind::Assert { cond, by }, span: st.span });
                    out.push(Stmt { kind: StmtKind::Expr(c), span: self.ast.exprs[goal].span });
                }
                _ => self.stmt(st, &mut out),
            }
        }
        if tail.is_some() {
            let c = self.contract(tail);
            out.push(Stmt { kind: StmtKind::Expr(c), span: self.ast.exprs[tail].span });
        }
        out
    }

    fn done(mut self, v: ExprId) -> Checked<'a> {
        self.body.value = ExprIdOpt(v);
        self.finish();
        let refs = self.references();
        let keep = !self.quotes;
        self.close(refs, keep)
    }

    fn speaks_of_memory(&self, e: ExprId) -> bool {
        self.states_of_memory(e) > 0
    }
    fn states_of_memory(&self, e: ExprId) -> usize {
        match self.body.exprs[e].kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if self.cx.p.states_of_memory(def) => 1 + self.body.args[args].iter().map(|a| self.states_of_memory(a.value)).sum::<usize>(),
            ExprKind::Closure(c) => self.states_of_memory(self.body.closures[c].body),
            ExprKind::Logic(LogicOp::Implies, _, y) => self.states_of_memory(y),
            ExprKind::Logic(_, x, y) => self.states_of_memory(x) + self.states_of_memory(y),
            ExprKind::If { then, els, .. } => [then, els].into_iter().filter(|e| e.is_some()).map(|e| self.states_of_memory(e)).sum(),
            ExprKind::Block { tail, .. } if tail.is_some() => self.states_of_memory(tail),
            ExprKind::Quant { body: x, .. } | ExprKind::Old(x) | ExprKind::Coerce(_, x) => self.states_of_memory(x),
            _ => 0,
        }
    }
    fn contract(&mut self, e: ast::ExprId) -> ExprId {
        let first = self.body.exprs.len();
        let c = self.in_spec(false, |f| f.cond(e));
        let states = |x: &&Expr| matches!(x.kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.cx.p.states_of_memory(def));
        let mut all = self.body.exprs.raw[first..].iter().filter(states);
        if let Some(x) = all.next()
            && 1 + all.count() != self.states_of_memory(c)
        {
            let d = Diag::error("E0305", x.span, "what is said of raw memory can neither be denied nor compared, nor decide something");
            self.diags.push(d.note("such a condition stands alone, beside `&&` and `||`, after `implies`, in `forall` or in the branches of an `if`"));
        }
        c
    }

    #[inline]
    fn push(&mut self, kind: ExprKind, ty: Ty, span: Span) -> ExprId {
        let ty = if ty != NO && ty.size() > LARGEST || self.s.infer.outgrown() { self.too_large(span) } else { ty };
        self.body.exprs.push(Expr { kind, ty, span })
    }
    #[cold]
    fn too_large(&mut self, span: Span) -> Ty {
        if self.diags.iter().all(|d| d.code != "E0249") {
            self.diags.push(too_large(span));
        }
        Ty::ERROR
    }
    fn error(&mut self, span: Span) -> ExprId {
        self.push(ExprKind::Error, Ty::ERROR, span)
    }
    #[inline]
    fn shallow_ty(&self, e: ExprId) -> Ty {
        self.s.infer.shallow(self.body.exprs[e].ty)
    }
    fn span_of(&self, e: ExprId) -> Span {
        self.body.exprs[e].span
    }
    fn show(&self, t: Ty) -> String {
        let t = self.s.infer.zonk(t);
        if let Some(k) = self.s.infer.kind(t) {
            return match k {
                Kind::Any => "_".into(),
                Kind::Int => "an integer".into(),
                Kind::Float => "a float".into(),
            };
        }
        let mut names = |x: Ty| self.readable(x);
        fn walk(t: Ty, f: &mut dyn FnMut(Ty) -> Ty) -> Ty {
            f(t).map(&mut |x| walk(x, f))
        }
        self.cx.show(walk(t, &mut names))
    }
    fn readable(&self, x: Ty) -> Ty {
        match (x.kind(), self.s.infer.kind(x)) {
            (_, Some(k)) => Ty::param(u32::MAX, Symbol::intern(if k == Kind::Any { "_" } else if k == Kind::Int { "{integer}" } else { "{float}" })),
            _ => x,
        }
    }

    fn local(&mut self, name: Symbol, ty: Ty, mutable: bool, kind: LocalKind, span: Span) -> LocalId {
        self.owners.push(self.frames.last().map_or(ClosureId::NONE, |f| f.closure));
        let l = self.body.locals.push(Local { name, ty, mutable, kind, span });
        if self.cx.uses.is_some() {
            self.cx.note(ast::Ident { sym: name, span }, self.local_meaning(l));
        }
        l
    }
    fn unnamed_local(&mut self, ty: Ty, span: Span) -> LocalId {
        self.owners.push(self.frames.last().map_or(ClosureId::NONE, |f| f.closure));
        self.body.locals.push(Local { name: Symbol::intern("_"), ty, mutable: false, kind: LocalKind::Var, span })
    }
    fn bind(&mut self, name: Symbol, l: LocalId) {
        let i = name.0 as usize;
        if i >= self.s.names.len() {
            self.s.names.resize(i + 1024, 0);
        }
        self.undo.push((name, self.s.names[i]));
        self.s.names[i] = l.0 + 1;
    }
    fn unbind(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (n, old) = self.undo.pop().unwrap();
            self.s.names[n.0 as usize] = old;
        }
    }
    #[inline]
    fn find_local(&self, name: Symbol) -> Option<LocalId> {
        match self.s.names.get(name.0 as usize) {
            Some(n) if *n != 0 => Some(LocalId(n - 1)),
            _ => None,
        }
    }

    fn env(&self) -> TyEnv<'a> {
        TyEnv { scope: self.scope, generics: self.generics, self_ty: self.self_ty, assoc: self.assoc }
    }
    fn lower_ty(&mut self, t: ast::TyId) -> Ty {
        let env = self.env();
        let ty = self.cx.lower_ty(self.ast, env, t, &mut Sink { diags: &mut self.diags, infer: Some(&mut self.s.infer) }).as_stored();
        self.well_formed(ty, self.ast.tys[t].span);
        self.normalize(ty)
    }

    fn quoted(&self, t: Ty) -> String {
        if self.s.infer.kind(t).is_some() { self.show(t) } else { format!("`{}`", self.show(t)) }
    }
    fn wrong_type_of_callback(&mut self, written: Span, name: Span, given: Ty, stated: Ty) {
        let (given, stated) = (self.s.infer.zonk(given), self.s.infer.zonk(stated));
        if given.has(flags::ERROR) || stated.has(flags::ERROR) {
            return;
        }
        let d = Diag::error("E0200", written, format!("this callback is given {}, not {}", self.quoted(given), self.quoted(stated)));
        self.diags.push(d.note("the function it is passed to decides that, so the type can be left out").replace(Span::new(name.hi, written.hi), ""));
    }
    fn lead_to_its_silent_type(&mut self, e: ExprId, to: Ty, from: Ty, known: usize) {
        let (to, from) = (self.s.infer.zonk(to), self.s.infer.zonk(from));
        let (TyKind::Fn(asked), TyKind::Fn(has), ExprKind::Local(local), [_]) = (to.kind(), from.kind(), self.body.exprs[e].kind, &self.diags[known..]) else { return };
        let is_missing = |into: u32| Origin::of(asked.from, into) == Some(0) && Origin::of(has.from, into).is_none();
        let missing = [Origin::RESULT, Origin::ERROR].map(is_missing);
        if missing == [false; 2] || asked.kind != has.kind || asked.params.len() != has.params.len() {
            return;
        }
        let l = &self.body.locals[local];
        let declared = self.silent.iter().find(|x| x.0.lo <= l.span.lo && l.span.hi <= x.0.hi).map(|x| x.1);
        let of_param = || if matches!(l.kind, LocalKind::Param(_)) {
            let sig = self.cx.p.fns.get(&self.owner)?;
            sig.params.iter().position(|q| q.name == l.name).map(|i| sig.silent_ends(i))
        } else {
            None
        };
        let Some(ends) = declared.or_else(of_param) else { return };
        for ((at, _), what) in ends.into_iter().zip(missing).zip(["result", "error"]).filter(|((at, m), _)| *m && !at.is_none()) {
            let d = self.diags.pop().unwrap();
            self.diags.push(d.note(format!("the type of `{}` has to say too that its {what} is no view of what it is handed", self.body.locals[local].name)).replace(at, " from ()"));
        }
    }
    fn mismatch_of_a_part(&mut self, span: Span, want: Ty, got: Ty) {
        let before = self.diags.len();
        self.mismatch(span, want, got);
        self.convert_nothing_since(before);
    }
    fn convert_nothing_since(&mut self, before: usize) {
        for d in self.diags[before..].iter_mut().filter(|d| d.code == "E0200") {
            d.fix.clear();
            d.notes.clear();
        }
    }
    fn callback_of(&self, param: u32) -> Option<FnKind> {
        match self.generics.params.get(param as usize)?.kind {
            GenericKind::Implicit(b) if let TyKind::Fn(f) = b.kind() => Some(f.kind),
            _ => None,
        }
    }
    fn mismatch(&mut self, span: Span, want: Ty, got: Ty) {
        let (w, g) = (self.s.infer.zonk(want), self.s.infer.zonk(got));
        if w.has(flags::ERROR) || g.has(flags::ERROR) {
            return;
        }
        if matches!(w.kind(), TyKind::Opaque(..)) && matches!(g.kind(), TyKind::Opaque(..)) {
            self.diags.push(Diag::error("E0239", span, "this iterator is made in another way than the one before it, so the two have different types").note("loop over each of them and `yield` the items, or collect both into a `Vec`"));
            return;
        }
        let mut d = Diag::error("E0200", span, format!("expected {}, found {}", self.quoted(w), self.quoted(g)));
        let is_lent = |t: Ty| t.any(&mut |t| t.is_lent_behind());
        if self.quoted(w) == self.quoted(g) && is_lent(w) != is_lent(g) {
            d = d.note("one lends what is behind the trait, as `mut any ..` in a type does, the other one is a place that holds an `any` and can be given another one: no type that is written out says the second, `_` finds it");
        } else if self.quoted(w) == self.quoted(g) {
            let (p, packages) = (&self.cx.p, &self.cx.sm.packages);
            let whole = |t: Ty| t.display(&|d: DefId| if d.is_none() { "start".into() } else { p.path(d) });
            d.msg = format!("expected `{}`, found `{}`", whole(w), whole(g));
            let from = |t: Ty| {
                let mut found = vec![];
                t.any(&mut |t| {
                    found.extend(t.as_adt().and_then(|(a, _)| packages.member_of(&p.path(a))).map(|m| (m.global.clone(), m.title())));
                    false
                });
                found
            };
            let mut found: Vec<(String, String)> = from(w).into_iter().chain(from(g)).collect();
            found.sort();
            found.dedup();
            if found.len() > 1 {
                let shown: Vec<String> = found.into_iter().map(|(global, title)| format!("`{global}` is {title}")).collect();
                d = d.note(format!("{}: types of two packages are two types, also where the packages have the same name", shown.join(", ")));
            }
        }
        let inside = self.lent_at_last(g).unwrap_or(g);
        if inside != g && inside == w && self.is_copy(w) && self.lends(inside).is_none() {
            let d = self.told_to_take(d, span, g);
            self.diags.push(d);
            return;
        }
        let lang = &self.cx.lang;
        if let Some(why) = self.wrong_shader(w, g) {
            self.diags.push(d.note(why));
            return;
        }
        match (w.kind(), g.kind()) {
            (TyKind::Fn(a), TyKind::Param(i, _)) if a.kind == FnKind::Single && let Some(b) = self.callback_of(i) => d = d.note(two_kinds(a.kind, b)),
            (TyKind::Fn(a), TyKind::Fn(b)) if (a.kind == FnKind::Single) != (b.kind == FnKind::Single) => d = d.note(two_kinds(a.kind, b.kind)),
            (TyKind::Fn(a), TyKind::Fn(b)) if !Origin::asks_no_more(b.from, a.from) => d = d.note("whoever calls it by the type that is wanted here may give any text: write `from ()` there too"),
            (TyKind::Bool, _) => {
                let src = self.cx.sm.text(span);
                if let Some(test) = self.test_of(src, inside) {
                    d = d.note(format!("only `bool` is true or false: write the test, for example `{test}`"));
                }
            }
            (TyKind::Adt(c, _), TyKind::Str | TyKind::Adt(..)) if self.cx.p.lang.items.get(&sym::CSTR) == Some(&c) && (g == Ty::STR || g.as_adt().is_some_and(|(s, _)| s == lang.string)) => {
                d = d.note("C looks for a zero at the end of a text: `\"{text}\"` with the text inside has one, and needs no `Alloc`");
            }
            (TyKind::Adt(c, _), TyKind::Str | TyKind::Adt(..)) if self.cx.p.lang.items.get(&sym::WSTR) == Some(&c) && (g == Ty::STR || g.as_adt().is_some_and(|(s, _)| s == lang.string)) => {
                d = d.note("only a literal becomes UTF-16 by itself: `let wide = utf16.to_wide(text)` makes a text at run time, and `WStr.ended(wide)` passes it");
            }
            _ if self.is_part_of_a_json_tree(w) => d = d.note(older::TREES_ARE_READ),
            (TyKind::Adt(f, _), _) if self.cx.p.path(f) == "std.os.File" && self.is_text(g) => {
                d = d.note("a file is opened first: `let file = Fs.open(path)?`; `Fs.read_text(path)` and `Fs.write_text(path, text)` take the path itself");
            }
            (TyKind::Slice(x), _) if x == Ty::U8 && self.is_text(g) => d = d.note("the bytes of a text are asked for: `.bytes()`").insert_after(span, ".bytes()"),
            (TyKind::Array(x, n), TyKind::Slice(y)) if x == y => {
                let bytes = self.bytes_one_by_one(span);
                d = match (bytes, n.as_const()) {
                    (Some(all), Some(n)) if all.len() as i128 == n as i128 => d.note("bytes in quotes are a view of them; an array holds its items itself, one by one").replace(span, format!("[{}]", all.join(", "))),
                    (Some(all), Some(_)) => d.note(format!("bytes in quotes are a view of them, here of {}; an array holds its items itself, one by one", all.len())),
                    _ => d.note("how many items a view has is known when the program runs: a pattern takes them out, `if xs is [a, b, c] { .. }`, and `[a, b, c]` is an array of them"),
                };
            }
            _ if w.is_numeric() && g.is_numeric() => {
                d = d.note(format!("convert it explicitly with `as {}`", self.show(w)));
                d = self.with_cast(d, span, w);
            }
            (TyKind::Adt(o, args), _) if o == lang.option && self.fits_in(g, args[0]) => {
                let own = if self.is_lang(args[0], lang.string) && g == Ty::STR { ".to_string()" } else { "" };
                d = d.note("a value that is there is written `Some(..)`").insert_before(span, "Some(").insert_after(span, format!("{own})"));
            }
            (_, TyKind::Adt(o, args)) if o == lang.option && args[0] == w => d = d.note("the value may be missing: handle it with `else { .. }`, or pass the `None` on with `?`"),
            (_, TyKind::Adt(o, args)) if o == lang.result && args[0] == w => d = d.note("handle the error with `?`, `catch` or `else`"),
            (TyKind::Adt(o, _), TyKind::Str) if o == lang.string => d = d.note("a `String` owns its text; build one from the `str`").insert_after(span, ".to_string()"),
            (TyKind::Adt(o, _), TyKind::Opaque(..)) if o == lang.vec => d = d.note("an iterator makes its items when they are asked for; `.collect()` puts them into a `Vec`").insert_after(span, ".collect()"),
            (TyKind::Slice(_), _) if matches!(g.kind(), TyKind::Opaque(..)) || self.is_range(g) => {
                d = d.note("an iterator makes its items when they are asked for: `xs.extend_iter(move items)` puts them at the end of a `Vec`, `.collect()` into a new one");
                let method = Span::new(span.lo.saturating_sub(7), span.lo);
                if self.cx.sm.text(method) == "extend(" {
                    d = d.replace(method, "extend_iter(move ");
                }
            }
            (TyKind::Adt(o, _), TyKind::Adt(found, _)) if o != found && found == lang.vec && let Some((items, maker)) = self.made_from_items(span, w) => {
                d = d.note(format!("`.collect()` makes a `Vec`; from an iterator `{maker}` makes this")).replace(span, format!("{maker}({items})"));
            }
            (TyKind::Str, _) if g.is_numeric() || g == Ty::CHAR || self.s.infer.kind(g).is_some() => {
                let text = self.cx.sm.text(span);
                d = d.note("put the value into a string");
                if !text.contains('\n') {
                    d = d.replace(span, format!("\"{{{text}}}\""));
                }
            }
            (TyKind::Char, TyKind::Str) if self.one_char(span) => {
                d = d.note("single quotes are for one character").replace(span, self.requoted(span, "'"));
            }
            (TyKind::Adt(want, _), TyKind::Adt(got, _)) if self.cx.name(want).as_str() == "Surface" => d = self.surface_of_a_window(d, span, want, got),
            (_, TyKind::View(x)) if self.s.infer.shallow(x) == w => d = d.note("this is only a view of a value owned elsewhere: `.clone()` it to get one of your own"),
            (TyKind::Adt(o, _), TyKind::Tuple([])) if o == lang.map || o == lang.vec || o == lang.string => {
                d = d.note(format!("an empty one is written `{}.new()`", self.cx.name(o)));
                if self.cx.sm.text(span).trim_start_matches('{').trim_end_matches('}').trim().is_empty() {
                    d = d.replace(span, format!("{}.new()", self.cx.name(o)));
                }
            }
            (TyKind::Adt(o, _), TyKind::Array(..)) if self.cx.sm.text(span) == "[]" && self.cx.inherent.contains_key(&(head_key(w).unwrap_or(0), Symbol::intern("new"))) => {
                let new = format!("{}.new()", self.cx.name(o));
                d = d.note(format!("an empty one is written `{new}`")).replace(span, new);
            }
            (_, TyKind::Tuple([])) if self.cx.sm.text(span).trim_end_matches(['}', ' ', '\n']).ends_with(';') => d = d.note("the last value of a block has no `;` after it"),
            (_, TyKind::Tuple([])) => d = d.note("this expression gives no value"),
            _ => {}
        }
        self.diags.push(d);
    }

    fn bytes_one_by_one(&self, span: Span) -> Option<Vec<String>> {
        const MOST: usize = 64;
        let text = self.cx.sm.text(span).strip_prefix("b\"")?.strip_suffix('"')?;
        let is_plain = text.len() <= MOST && text.bytes().all(|c| matches!(c, b' '..=b'~') && !matches!(c, b'\\' | b'\'' | b'"'));
        is_plain.then(|| text.chars().map(|c| format!("b'{c}'")).collect())
    }
    fn is_text(&self, t: Ty) -> bool {
        t == Ty::STR || self.is_lang(t, self.cx.lang.string)
    }
    fn made_from_items(&self, span: Span, want: Ty) -> Option<(&str, String)> {
        let items = self.cx.sm.text(span).strip_suffix(".collect()")?;
        let head = head_key(want)?;
        let maker = ["from_iter", "from_chars"].into_iter().find(|n| self.cx.inherent.contains_key(&(head, Symbol::intern(n))))?;
        Some((items, format!("{}.{maker}", self.cx.name(want.as_adt()?.0))))
    }
    fn with_cast(&self, d: Diag, span: Span, to: Ty) -> Diag {
        let text = self.cx.sm.text(span);
        if text.is_empty() || text.contains('\n') {
            return d;
        }
        let whole = !text.contains(' ') || text.starts_with(|c: char| c.is_alphabetic()) && text.ends_with(')') && !text.split('(').next().unwrap_or("").contains(' ') && text.matches('(').count() == 1;
        let to = self.show(to);
        if let Some((_, old)) = text.rsplit_once(" as ").filter(|t| t.1.chars().all(char::is_alphanumeric)) {
            return d.replace(Span::new(span.hi - old.len() as u32, span.hi), to);
        }
        if whole { d.insert_after(span, format!(" as {to}")) } else { d.replace(span, format!("({text}) as {to}")) }
    }
    fn fits_in(&self, g: Ty, t: Ty) -> bool {
        g == t || self.is_lang(t, self.cx.lang.string) && g == Ty::STR || match self.s.infer.kind(g) {
            Some(Kind::Int) => t.is_int(),
            Some(Kind::Float) => t.is_float(),
            _ => false,
        }
    }
    fn one_char(&self, span: Span) -> bool {
        let text = self.cx.sm.text(span);
        text.len() > 2 && text.starts_with('"') && text.ends_with('"') && {
            let inner = &text[1..text.len() - 1];
            inner.chars().count() == 1 && !matches!(inner, "'" | "\\") || matches!(inner, "\\n" | "\\t" | "\\r" | "\\0" | "\\\\" | "\\\"")
        }
    }
    fn requoted(&self, span: Span, quote: &str) -> String {
        let text = self.cx.sm.text(span);
        format!("{quote}{}{}", &text[1..text.len() - 1], quote.trim_start_matches('b'))
    }

    fn is_lang(&self, t: Ty, d: DefId) -> bool {
        d.is_some() && matches!(t.kind(), TyKind::Adt(x, _) if x == d)
    }

    pub fn coerce(&mut self, e: ExprId, to: Ty) -> ExprId {
        if self.body.exprs[e].ty == to || to == NO {
            return e;
        }
        self.convert(e, to, false)
    }
    pub fn read_as(&mut self, e: ExprId, to: Ty) -> ExprId {
        if self.body.exprs[e].ty == to || to == NO {
            return e;
        }
        self.convert(e, to, true)
    }
    fn convert(&mut self, e: ExprId, to: Ty, read: bool) -> ExprId {
        let (from, to) = (self.shallow_ty(e), self.s.infer.shallow(to));
        if from == to {
            return e;
        }
        let span = self.span_of(e);
        if from == Ty::NEVER {
            return self.push(ExprKind::Coerce(Coercion::NeverToAny, e), to, span);
        }
        if let TyKind::MutRef(t) = to.kind()
            && from != Ty::ERROR
        {
            let mut e = self.to_change(e);
            let inside = self.s.infer.shallow(t);
            if self.in_a_box(inside).is_none() && !matches!(inside.kind(), TyKind::Infer(_)) {
                e = self.opened(e, Mode::Mut);
            }
            return self.lend_as_result(e, t, to, span);
        }
        if to == Ty::ERROR || from == Ty::ERROR {
            self.s.infer.give_up(if to == Ty::ERROR { from } else { to });
            return e;
        }
        let source = self.see_through(from);
        let target = if let TyKind::View(x) = to.kind() { self.s.infer.shallow(x) } else { to };
        let (vec, string) = (self.cx.lang.vec, self.cx.lang.string);
        if let TyKind::Any(_) = target.kind()
            && self.in_a_box(source).is_some()
        {
            let inside = self.opened(e, if read || target != to { Mode::Read } else { Mode::Move });
            return self.convert(inside, to, read);
        }
        if let TyKind::Any(any) = target.kind()
            && let Some(v) = self.put_behind(e, source, any, if read || target != to { Mode::Read } else { Mode::Move })
        {
            return v;
        }
        if let Some(v) = self.boxed(e, source, to, read) {
            return v;
        }
        match (source.kind(), target.kind()) {
            (TyKind::Adt(d, args), TyKind::Slice(x)) if d == vec => {
                if self.s.infer.unify(args[0], x) {
                    return self.push(ExprKind::Coerce(Coercion::VecToSlice, e), to, span);
                }
            }
            (TyKind::Array(y, _), TyKind::Slice(x)) => {
                if self.s.infer.unify(x, y) {
                    return self.push(ExprKind::Coerce(Coercion::ArrayToSlice, e), to, span);
                }
            }
            (TyKind::Adt(d, _), TyKind::Str) if d == string => {
                self.shows_texts = true;
                return self.push(ExprKind::Coerce(Coercion::StringToStr, e), to, span);
            }
            (TyKind::Str, TyKind::Adt(d, _)) if d == string && (read || target != to) => return self.push(ExprKind::Coerce(Coercion::StrToString, e), Ty::view(target), span),
            (TyKind::Slice(x) | TyKind::Array(x, _), TyKind::Adt(d, args)) if d == vec && (read || target != to) => {
                if self.s.infer.unify(args[0], x) {
                    let slice = self.read_as(e, Ty::slice(x));
                    return self.push(ExprKind::Coerce(Coercion::SliceToVec, slice), Ty::view(target), span);
                }
            }
            (TyKind::Closure(_, i, _), TyKind::Fn(f)) if f.kind.is_owned() => return self.own_closure(e, ClosureId(i), f, to, span),
            (TyKind::Fn(f), TyKind::Fn(g)) if f.kind == FnKind::Owned && g.kind == FnKind::Single && source == from && target == to => {
                let once = f.runs_once();
                if self.fits(once, to, once, to, false) {
                    return self.push(ExprKind::Coerce(Coercion::Reveal, e), to, span);
                }
            }
            (_, TyKind::ErrorSet(want)) => {
                let have: &[Ty] = match from.kind() {
                    TyKind::ErrorSet(h) => h,
                    _ => &[from],
                };
                if have.iter().all(|h| want.contains(h)) {
                    return self.push(ExprKind::Coerce(Coercion::Subset, e), to, span);
                }
            }
            _ => {
                if self.fits(from, to, source, target, read) {
                    return self.viewed(e, from, to);
                }
                self.settle();
                let (f2, t2) = (self.normalize(from), self.normalize(to));
                let (source, target) = (self.normalize(source), self.normalize(target));
                if self.fits(f2, t2, source, target, read) {
                    return self.viewed(e, f2, t2);
                }
            }
        }
        let known = self.diags.len();
        self.mismatch(span, to, from);
        self.lead_to_its_silent_type(e, to, from, known);
        self.error(span)
    }
    pub fn put_behind(&mut self, e: ExprId, source: Ty, any: Tys, how: Mode) -> Option<ExprId> {
        let span = self.span_of(e);
        let source = self.normalize(source);
        if matches!(source.kind(), TyKind::Infer(_)) && self.s.infer.kind(source) == Some(Kind::Any) {
            return None;
        }
        let to = Ty::new(TyKind::Any(any));
        let from_view = matches!(self.shallow_ty(e).kind(), TyKind::View(_));
        if from_view && how != Mode::Read || matches!(source.kind(), TyKind::Any(_)) && (source == to || self.s.infer.unify(source, to)) {
            return None;
        }
        if !crate::any::widens(source, to) {
            let asked: Vec<(TraitRef, Vec<(Symbol, Ty)>)> = crate::any::meets(&self.cx.p, any).collect();
            let known = self.diags.len();
            for (t, is) in asked {
                self.require(source, t, span);
                if self.diags.len() > known {
                    return Some(self.error(span));
                }
                for (name, want) in is {
                    let of = Ty::new(TyKind::Assoc { of: source, trait_: t.def, args: t.args, name });
                    self.require_same(of, TraitRef { def: self.cx.lang.is, args: intern_tys(&[want]) }, span);
                }
            }
            if how == Mode::Move {
                self.use_service(Ty::new(TyKind::Service(self.cx.lang.alloc, &[])), span, None);
            }
        }
        Some(match how {
            Mode::Read => self.push(ExprKind::Coerce(Coercion::Behind, e), Ty::view(to), span),
            Mode::Mut => self.push(ExprKind::Coerce(Coercion::Behind, e), to, span),
            Mode::Move => self.push(ExprKind::Coerce(Coercion::Boxed, e), to, span),
        })
    }
    fn lend_as_result(&mut self, e: ExprId, t: Ty, to: Ty, span: Span) -> ExprId {
        let lent = self.lent_by_call(e);
        if let TyKind::Any(any) = t.kind()
            && t.is_lent_behind()
            && self.shallow_ty(lent) != to
        {
            let place = if let TyKind::MutRef(x) = self.shallow_ty(e).kind() { self.push(ExprKind::Coerce(Coercion::Through, e), x, span) } else { e };
            if !self.names_a_place(place) {
                return self.has_no_place(t, span);
            }
            let source = self.shallow_ty(place);
            let v = self.put_behind(place, source, any, Mode::Mut).unwrap_or(place);
            return if self.shallow_ty(v) == Ty::ERROR { v } else { self.push(ExprKind::Coerce(Coercion::ToMut, v), to, span) };
        }
        if lent != e || matches!(self.shallow_ty(e).kind(), TyKind::MutRef(_)) {
            if !self.s.infer.unify(self.shallow_ty(lent), to) {
                self.mismatch(span, to, self.shallow_ty(lent));
            }
            return lent;
        }
        let v = self.coerce(e, t);
        if self.shallow_ty(v) == Ty::ERROR {
            return v;
        }
        if !self.names_a_place(v) {
            return self.has_no_place(t, span);
        }
        self.push(ExprKind::Coerce(Coercion::ToMut, v), to, span)
    }
    fn has_no_place(&mut self, t: Ty, span: Span) -> ExprId {
        self.diags.push(Diag::error("E0208", span, format!("`mut {}` is a place that stays: a parameter, a variable or a part of one", self.show(t))).note("a value that is made here has no place that could be handed on: give it as it is, without `mut`"));
        self.error(span)
    }
    pub fn lies_in_a_given_place(&self, mut e: ExprId) -> bool {
        loop {
            if let TyKind::MutRef(_) = self.shallow_ty(e).kind() {
                return true;
            }
            e = match self.body.exprs[e].kind {
                ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(_, b) => b,
                _ => return false,
            };
        }
    }
    pub fn names_a_place(&self, mut e: ExprId) -> bool {
        while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b) = self.body.exprs[e].kind {
            e = b;
            if let TyKind::MutRef(_) = self.shallow_ty(e).kind() {
                return true;
            }
        }
        matches!(self.body.exprs[e].kind, ExprKind::Local(_) | ExprKind::Coerce(Coercion::Through, _) | ExprKind::Intrinsic { .. })
    }
    #[inline]
    pub fn see_through(&self, t: Ty) -> Ty {
        if t.has_no_parts() {
            return t;
        }
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) => self.s.infer.shallow(x),
            _ => t,
        }
    }
    fn fits(&mut self, from: Ty, to: Ty, source: Ty, target: Ty, read: bool) -> bool {
        if self.s.infer.kind(to) == Some(Kind::Any) {
            return self.s.infer.unify(to, if read { source } else { from });
        }
        if read || target != to { self.s.infer.unify(target, source) } else { self.s.infer.unify(to, from) }
    }
    fn viewed(&mut self, e: ExprId, from: Ty, to: Ty) -> ExprId {
        if matches!(self.s.infer.shallow(to).kind(), TyKind::View(_)) && !matches!(self.s.infer.shallow(from).kind(), TyKind::View(_)) {
            let span = self.span_of(e);
            return self.push(ExprKind::Coerce(Coercion::ToView, e), to, span);
        }
        e
    }

    pub fn ghost_of(&self, t: Ty) -> Option<Ty> {
        match self.see_through(t).kind() {
            TyKind::Adt(d, args) if d == self.cx.lang.ghost => Some(args[0]),
            _ => None,
        }
    }
    pub fn unveiled(&mut self, v: ExprId, name: Symbol) -> ExprId {
        let Some(t) = self.ghost_of(self.body.exprs[v].ty) else { return v };
        let span = self.span_of(v);
        if !self.spec {
            self.diags.push(Diag::error("E0305", span, format!("`{name}` is ghost: only contracts and ghost code can read it")).note("nothing of it is left when the program runs"));
            let e = self.error(span);
            self.veiled = e;
            return e;
        }
        self.push(ExprKind::Coerce(Coercion::FromGhost, v), t, span)
    }
    pub fn as_ghost(&mut self, v: ExprId) -> ExprId {
        let (t, span) = (self.shallow_ty(v), self.span_of(v));
        if t == Ty::ERROR {
            return v;
        }
        let t = self.cx.ghostly(self.see_through(t));
        self.push(ExprKind::Coerce(Coercion::ToGhost, v), t, span)
    }
    fn expr_to(&mut self, e: ast::ExprId, ty: Ty) -> ExprId {
        if let Some(t) = self.ghost_of(ty) {
            let v = self.in_ghost(|f| f.expr_to(e, t));
            return self.as_ghost(v);
        }
        let r = self.meant_as(e, ty);
        self.coerce(r, ty)
    }
    fn meant_as(&mut self, e: ast::ExprId, ty: Ty) -> ExprId {
        match self.ast.exprs[e] {
            ast::Expr { kind: ast::ExprKind::Block { stmts, tail }, span } if tail.is_some() && ty != NO => self.block(e, stmts, tail, ty, true, span),
            _ => self.expr(e, ty),
        }
    }

    pub fn arm_to(&mut self, e: ast::ExprId, ty: Ty) -> ExprId {
        let v = match self.ast.exprs[e] {
            ast::Expr { kind: ast::ExprKind::Block { stmts, tail }, span } if tail.is_some() => self.block(e, stmts, tail, ty, true, span),
            _ => self.expr(e, ty),
        };
        if self.shallow_ty(v) == Ty::NEVER { v } else { self.coerce(v, ty) }
    }
    pub fn lent_to(&mut self, e: ast::ExprId, ty: Ty) -> ExprId {
        self.lends = self.chooses(e);
        let v = self.expr(e, ty);
        if self.shallow_ty(v) == Ty::NEVER {
            return v;
        }
        let read = self.read_as(v, ty);
        if matches!(self.shallow_ty(read).kind(), TyKind::View(_)) {
            self.views_in_arms.push(read);
        }
        read
    }
    pub fn chooses(&self, mut e: ast::ExprId) -> bool {
        while let ast::ExprKind::Paren(x) = self.ast.exprs[e].kind {
            e = x;
        }
        matches!(self.ast.exprs[e].kind, ast::ExprKind::If { .. } | ast::ExprKind::Match { .. } | ast::ExprKind::Block { .. })
    }
    fn expr_as(&mut self, e: ast::ExprId, ty: Ty) -> ExprId {
        let r = self.expr(e, ty);
        self.read_as(r, ty)
    }
    fn give(&mut self, e: ast::ExprId, ty: Ty) -> ExprId {
        if self.ghost_of(ty).is_some() {
            return self.expr_to(e, ty);
        }
        let r = self.expr(e, ty);
        let r = self.coerce(r, ty);
        self.hand_over(e, r);
        r
    }
    fn hand_over(&mut self, e: ast::ExprId, r: ExprId) {
        let mut e = e;
        while let ast::ExprKind::Paren(x) = self.ast.exprs[e].kind {
            e = x;
        }
        if self.is_place(r) && !matches!(self.body.exprs[r].kind, ExprKind::Const(..) | ExprKind::Comptime(_)) && !matches!(self.ast.exprs[e].kind, ast::ExprKind::Move(_)) {
            self.given.push((r, self.ast.exprs[e].span));
        }
    }

    fn take_tys(&mut self) -> Vec<Ty> {
        self.s.ty_bufs.pop().unwrap_or_default()
    }
    fn give_tys(&mut self, mut v: Vec<Ty>) {
        v.clear();
        self.s.ty_bufs.push(v);
    }
    fn take_ids(&mut self) -> Vec<ExprId> {
        self.s.id_bufs.pop().unwrap_or_default()
    }
    fn give_ids(&mut self, mut v: Vec<ExprId>) {
        v.clear();
        self.s.id_bufs.push(v);
    }
}

pub fn item_span(cx: &Cx, d: DefId) -> Span {
    def_span(cx, d)
}
fn two_kinds(want: FnKind, got: FnKind) -> String {
    let in_words = |kind: FnKind| match kind {
        FnKind::Single => "runs once and is owned",
        FnKind::Once => "runs once and is lent for one call",
        FnKind::Owned => "is owned and may run any number of times",
        FnKind::Many => "is lent and may run any number of times",
        FnKind::Address => "is the address of a function",
    };
    let way = match (want, got) {
        (_, FnKind::Once) => ": take it as `move f: once fn(..)`, then it is owned here",
        (FnKind::Many, FnKind::Single) => ": write `once fn(..)` for the parameter if it is called once",
        (FnKind::Owned, _) => ": write `once fn(..)` in the type that is wanted, or make a `move fn` there",
        _ => "",
    };
    format!("what is wanted here {}, what is given {}{way}", in_words(want), in_words(got))
}
