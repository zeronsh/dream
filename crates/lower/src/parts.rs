use crate::cx::Cx;
use crate::fx::*;
use crate::layout::Lay;
use crate::scan;
use crate::ssa::*;
use dream_base::List;
use dream_sema::{any, resolve};
use dream_thir::*;

const MOST_CALLS_ON_A_WAY: usize = 6;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum End {
    Part(ExprId),
    Around(ExprId),
}

pub fn passed_on(p: &Program, b: &Body, d: DefId) -> Option<Vec<DefId>> {
    let sig = p.fns.get(&d)?;
    let is_large = matches!(sig.ret.kind(), TyKind::Adt(..) | TyKind::Array(..) | TyKind::Tuple(_) | TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::View(_));
    if !is_large || b.value.0.is_none() {
        return None;
    }
    let mut calls = vec![];
    let ends = ends(b);
    let all = ends.iter().all(|x| match *x {
        End::Around(_) => true,
        End::Part(e) => match b.exprs[e].kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => {
                calls.push(def);
                b.args[args].iter().all(|a| a.mode == Mode::Read && (is_number(b.exprs[a.value].ty) || lies_in_a_parameter(p, b, a.value)))
            }
            _ => lies_in_a_parameter(p, b, e),
        },
    });
    (all && !ends.is_empty()).then_some(calls)
}
fn is_number(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char)
}
fn lies_in_a_parameter(p: &Program, b: &Body, mut e: ExprId) -> bool {
    loop {
        match b.exprs[e].kind {
            ExprKind::Local(l) => return b.locals[l].kind == LocalKind::Param(Mode::Read),
            ExprKind::Field(x, _) if !is_packed(p, b.exprs[x].ty) => e = x,
            ExprKind::Index(x, _) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::ToView, x) => e = x,
            _ => return false,
        }
    }
}
fn is_packed(p: &Program, t: Ty) -> bool {
    t.as_adt().is_some_and(|(d, _)| p.adts[&d].c == Some(CKind::Packed))
}

pub fn ends(b: &Body) -> Vec<End> {
    let mut out = vec![];
    end_in(b, b.value.0, &mut out);
    returned_in(b, b.value.0, &mut out);
    out
}
fn returned_in(b: &Body, e: ExprId, out: &mut Vec<End>) {
    match b.exprs[e].kind {
        ExprKind::Closure(_) => return,
        ExprKind::Return(v) if v.is_some() => end_in(b, v, out),
        _ => {}
    }
    scan::children(b, e, &mut |x| returned_in(b, x, out));
}
fn end_in(b: &Body, e: ExprId, out: &mut Vec<End>) {
    if b.exprs[e].ty == Ty::NEVER {
        return;
    }
    let inner: Vec<ExprId> = match b.exprs[e].kind {
        ExprKind::Block { tail, .. } if tail.is_some() => vec![tail],
        ExprKind::If { then, els, .. } if els.is_some() => vec![then, els],
        ExprKind::Match { arms, .. } => b.arms[arms].iter().map(|a| a.body).collect(),
        _ => return out.push(End::Part(e)),
    };
    out.push(End::Around(e));
    inner.into_iter().for_each(|x| end_in(b, x, out));
}

impl Cx<'_> {
    fn lends(&self, d: DefId, on_the_way: usize) -> bool {
        let face = self.face(d);
        !face.jumps && on_the_way < MOST_CALLS_ON_A_WAY && face.passed_on.as_ref().is_some_and(|calls| calls.iter().all(|x| self.lends(*x, on_the_way + 1)))
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    #[inline]
    pub fn ends_here(&self, e: ExprId) -> bool {
        !self.frames[self.fr].ends.is_empty() && self.end_here(e).is_some()
    }
    pub fn end_here(&self, e: ExprId) -> Option<End> {
        self.frames[self.fr].ends.iter().find(|x| matches!(x, End::Part(at) | End::Around(at) if *at == e)).copied()
    }
    pub fn give_address(&mut self, e: ExprId, want: Lay) -> Place {
        let ends = std::mem::take(&mut self.frames[self.fr].ends);
        self.lent.push((self.fr, e));
        let p = if self.is_place(e) { self.place(e) } else { self.eval(e, None) };
        self.lent.pop();
        self.frames[self.fr].ends = ends;
        if self.b.dead() {
            return self.dead_place(want);
        }
        let Place::Mem(at @ Addr { loose: false, .. }) = p else { panic!("a part of a parameter has an address") };
        assert!(self.frames[self.fr].ret > 0 || !matches!(at.base, Base::Slot(_)), "a part of a parameter outlives the call");
        Place::Val(Vals::of(&[self.pointer(at)]))
    }

    pub fn is_lent(&self, call: ExprId) -> bool {
        self.lent.contains(&(self.fr, call))
    }
    fn call_it_is_a_part_of(&self, mut e: ExprId) -> Option<(ExprId, List<Arg>)> {
        loop {
            match self.kind(e) {
                ExprKind::Field(x, _) | ExprKind::Coerce(Coercion::ToView | Coercion::ArrayToSlice, x) => e = x,
                ExprKind::Index(x, i) if self.only_names(i) => e = x,
                ExprKind::Slice { base, lo, hi, .. } if [lo, hi].into_iter().all(|i| i.is_none() || self.only_names(i)) => e = base,
                ExprKind::Call { args, .. } => return Some((e, args)),
                _ => return None,
            }
        }
    }
    fn lending_call(&mut self, e: ExprId) -> Option<ExprId> {
        let (e, args) = self.call_it_is_a_part_of(e)?;
        let l = self.lay_of(e);
        if l.ssa || l.zero() || l.lazy() || !resolve::is_copy(self.cx.p, l.ty) || !self.body().args[args].iter().all(|a| a.mode == Mode::Read && self.lies_in_a_variable(a.value)) {
            return None;
        }
        let ExprKind::Call { callee, .. } = self.kind(e) else { unreachable!() };
        let (def, args) = match callee {
            Callee::Fn { def, args } => (def, self.mono_list(args)),
            Callee::Trait { method, args, .. } => {
                let args = self.mono_list(args);
                self.resolve_trait(method, args)?
            }
            Callee::Service { .. } | Callee::Value(_) => return None,
        };
        (!any::dispatches(self.cx.p, def, args) && self.cx.lends(def, 0)).then_some(e)
    }
    fn lies_in_a_variable(&self, e: ExprId) -> bool {
        match self.kind(e) {
            _ if is_number(self.body().exprs[e].ty) => true,
            ExprKind::Call { callee: Callee::Fn { .. } | Callee::Trait { .. }, args, .. } => matches!(self.body().exprs[e].ty.kind(), TyKind::View(_)) && self.body().args[args].iter().all(|a| a.mode == Mode::Read && self.lies_in_a_variable(a.value)),
            ExprKind::Field(x, _) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::ToView, x) => self.lies_in_a_variable(x),
            ExprKind::Index(x, i) => self.lies_in_a_variable(x) && self.only_names(i),
            _ => self.only_names(e),
        }
    }
    fn only_names(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Local(_) | ExprKind::Const(..) | ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) => true,
            ExprKind::Field(x, _) | ExprKind::Cast(x) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::ToView, x) => self.only_names(x),
            ExprKind::Index(x, i) => self.only_names(x) && self.only_names(i),
            _ => false,
        }
    }
    fn may_read_there(&self) -> bool {
        let (p, d) = (self.cx.p, self.frames[self.fr].def);
        !self.b.dead() && !self.cx.opts.card && !p.is_trusted(d) && !p.impls.get(&p.defs[d].parent).is_some_and(|i| matches!(i.of, ImplOf::Service(..)))
    }

    pub fn lend_to_a_read(&mut self, e: ExprId) {
        if matches!(self.kind(e), ExprKind::Field(..) | ExprKind::Index(..)) && self.call_it_is_a_part_of(e).is_some() && self.may_read_there()
            && let Some(call) = self.lending_call(e)
        {
            self.lent.push((self.fr, call));
        }
    }
    pub fn lend_to_a_call(&mut self, e: ExprId) {
        let ExprKind::Call { args, .. } = self.kind(e) else { return };
        if self.may_read_there() {
            self.body().args[args].iter().filter(|a| a.mode == Mode::Read).for_each(|a| _ = self.lend_what_stays(a.value));
        }
    }
    pub fn lend_to_a_match(&mut self, e: ExprId) -> bool {
        let ExprKind::Match { scrut, arms, mode: Mode::Read } = self.kind(e) else { return false };
        let b = self.body();
        let mut changes = false;
        b.arms[arms].iter().for_each(|a| pat_nodes(b, a.pat, &mut |p| changes |= matches!(b.pats[p].kind, PatKind::Bind { local, .. } if b.locals[local].mutable)));
        !changes && self.may_read_there() && self.lend_what_stays(scrut)
    }
    fn lend_what_stays(&mut self, e: ExprId) -> bool {
        let Some(call) = self.lending_call(e) else { return false };
        let stays = self.cx.noticed(self.frames[self.fr].def).parts_that_stay.contains(call.0 as usize);
        if stays {
            self.lent.push((self.fr, call));
        }
        stays
    }
}
