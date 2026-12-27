use super::*;
use dream_base::FxHashMap;

impl Fcx<'_> {
    pub(super) fn check_changed_views(&mut self) {
        let mut changed: Vec<ExprId> = vec![];
        for x in self.body.exprs.iter() {
            match x.kind {
                ExprKind::Call { args, .. } => changed.extend(self.body.args[args].iter().filter(|a| a.mode == Mode::Mut).map(|a| a.value)),
                ExprKind::Adt { fields, .. } => changed.extend(self.body.field_inits[fields].iter().filter(|f| f.mode == Mode::Mut).map(|f| f.value)),
                ExprKind::Coerce(Coercion::ToMut, place) => changed.push(place),
                _ => {}
            }
        }
        changed.retain(|e| self.is_made(*e) && !self.is_lent_to_an_operator(*e));
        if changed.is_empty() {
            return;
        }
        let named = self.body.stmts.raw.iter().filter_map(|s| match s.kind {
            StmtKind::Let { pat, init, .. } if init.is_some() => match self.body.pats[pat].kind {
                PatKind::Bind { local, sub } if sub.is_none() && !self.body.locals[local].mutable => Some((local, init)),
                _ => None,
            },
            _ => None,
        });
        let named: FxHashMap<LocalId, ExprId> = named.collect();
        for place in changed {
            let Some(call) = self.viewed_by(place, &named) else { continue };
            let span = self.body.exprs[place].span;
            let error = |text: &str| Diag::error("E0208", span, text);
            let d = match self.advice_on(call, Mode::Mut) {
                Some(said) => error("this cannot be changed here").note(said),
                None => {
                    let what = self.cx.sm.text(self.body.exprs[call].span);
                    let (who, what) = if what.contains('\n') || what.len() > LONGEST_SHOWN { ("the call".into(), "..") } else { (format!("`{what}`"), what) };
                    let note = format!("{who} gives a view, which can only be read: change the place itself, as in `list[i]`, or a copy of your own, as in `var copy = {what}`");
                    error("this would change only a copy that nobody keeps").note(note)
                }
            };
            self.diags.push(d);
        }
    }
    fn is_made(&self, mut e: ExprId) -> bool {
        loop {
            e = match self.body.exprs[e].kind {
                ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(_, b) => b,
                ExprKind::Local(_) | ExprKind::Const(..) | ExprKind::Comptime(_) | ExprKind::Intrinsic { .. } | ExprKind::Error => return false,
                _ => return true,
            };
        }
    }
    fn viewed_by(&self, place: ExprId, named: &FxHashMap<LocalId, ExprId>) -> Option<ExprId> {
        let mut e = place;
        let mut viewed = false;
        loop {
            match self.type_written(e, named).kind() {
                TyKind::Slice(_) if matches!(self.body.exprs[e].kind, ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, _)) => {}
                TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str | TyKind::Ptr(_) | TyKind::Error => return None,
                TyKind::View(_) => viewed = true,
                _ => {}
            }
            e = match self.body.exprs[e].kind {
                ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(_, b) => b,
                _ => return viewed.then_some(e),
            };
        }
    }
    fn type_written(&self, e: ExprId, named: &FxHashMap<LocalId, ExprId>) -> Ty {
        let of = |e: ExprId| self.type_written(e, named);
        let x = self.body.exprs[e];
        let known = self.s.infer.as_given(x.ty);
        let first_of = |t: Ty| if let TyKind::Adt(_, [first, ..]) = seen(t).kind() { *first } else { known };
        let either = |a: Ty, b: Ty| if matches!(a.kind(), TyKind::View(_)) { a } else { b };
        match x.kind {
            ExprKind::Local(l) => named.get(&l).map_or(known, |init| of(*init)),
            ExprKind::Field(b, i) => match seen(of(b)).kind() {
                TyKind::Tuple(ts) => ts[i as usize],
                TyKind::Adt(d, args) => self.cx.p.adts[&d].variants[0].fields[i as usize].ty.subst(args),
                _ => known,
            },
            ExprKind::Index(b, _) => match seen(of(b)).kind() {
                TyKind::Array(t, _) | TyKind::Slice(t) => t,
                TyKind::Adt(d, args) if d == self.cx.lang.vec => args[0],
                _ => known,
            },
            ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b) => match seen(of(b)).kind() {
                TyKind::Array(t, _) => Ty::slice(t),
                TyKind::Adt(d, args) if d == self.cx.lang.vec => Ty::slice(args[0]),
                _ => known,
            },
            ExprKind::PropagateOption(v) | ExprKind::PropagateResult { value: v, .. } => first_of(of(v)),
            ExprKind::ElseOption { value, block } | ExprKind::ElseResult { value, block } => either(first_of(of(value)), of(block)),
            ExprKind::Propagate { call, .. } => of(call),
            ExprKind::Catch { value, .. } | ExprKind::ElseFail { value, .. } => of(value),
            ExprKind::Block { tail, .. } if tail.is_some() => of(tail),
            ExprKind::If { then, els, .. } if els.is_some() => either(of(then), of(els)),
            ExprKind::Match { arms, .. } => self.body.arms[arms].iter().fold(known, |t, a| either(of(a.body), t)),
            ExprKind::Call { callee: Callee::Fn { def, args: inst } | Callee::Trait { method: def, args: inst, .. } | Callee::Service { method: def, args: inst, .. }, args, .. } => {
                let sig = self.cx.p.sig(def);
                let gives = if sig.written == Ty::UNIT || matches!(sig.ret.kind(), TyKind::Opaque(..)) { sig.ret } else { sig.written };
                if !gives.has(flags::VIEW | flags::PARAM | flags::ASSOC) {
                    return known;
                }
                let mut inst: Vec<Ty> = inst.iter().map(|t| self.s.infer.as_given(*t)).collect();
                let of_an_iterator = self.cx.p.defs[def].parent == self.cx.lang.iter && self.cx.lang.iter.is_some();
                if of_an_iterator
                    && let Some(first) = self.body.args[args].first()
                    && let TyKind::Opaque(f, given) = seen(of(first.value)).kind()
                    && let Some(o) = self.cx.p.opaque.get(&f)
                {
                    inst[1] = if let TyKind::Adt(_, [item]) = self.cx.p.sig(f).written.kind() { *item } else { o.item }.subst(given);
                }
                for (p, a) in sig.params.iter().zip(&self.body.args[args]) {
                    if p.ty.has(flags::PARAM) {
                        bind_views(p.ty, seen(self.type_written(a.value, named)), &mut inst);
                    }
                }
                self.projected(gives.subst(&inst), 0).unwrap_or(known)
            }
            _ => known,
        }
    }
    fn projected(&self, t: Ty, steps: u32) -> Option<Ty> {
        if !t.has(flags::ASSOC) {
            return Some(t);
        }
        if steps > MOST_PROJECTIONS {
            return None;
        }
        let mut all = true;
        let t = t.map(&mut |x| self.projected(x, steps).unwrap_or_else(|| {
            all = false;
            x
        }));
        match t.kind() {
            _ if !all => None,
            TyKind::Assoc { of, trait_, args, name } => {
                self.projected(crate::resolve::assoc_type(&self.cx.p, &self.generics.bounds, of, trait_, args, name)?, steps + 1)
            }
            _ => Some(t),
        }
    }
}

const LONGEST_SHOWN: usize = 60;
const MOST_PROJECTIONS: u32 = 16;

fn seen(t: Ty) -> Ty {
    if let TyKind::View(x) = t.kind() { x } else { t }
}

fn bind_views(p: Ty, given: Ty, inst: &mut [Ty]) {
    let mut all = |ps: &[Ty], gs: &[Ty]| ps.iter().zip(gs).for_each(|(p, g)| bind_views(*p, *g, inst));
    match (p.kind(), given.kind()) {
        (TyKind::Param(i, _), _) if given.has(flags::VIEW) => {
            if let Some(slot) = inst.get_mut(i as usize) {
                *slot = given;
            }
        }
        (TyKind::View(p) | TyKind::MutRef(p), TyKind::View(g) | TyKind::MutRef(g)) => bind_views(p, g, inst),
        (TyKind::View(p) | TyKind::MutRef(p), _) => bind_views(p, given, inst),
        (_, TyKind::View(g) | TyKind::MutRef(g)) => bind_views(p, g, inst),
        (TyKind::Adt(d, ps), TyKind::Adt(e, gs)) | (TyKind::Opaque(d, ps), TyKind::Opaque(e, gs)) if d == e => all(ps, gs),
        (TyKind::Tuple(ps), TyKind::Tuple(gs)) => all(ps, gs),
        (TyKind::Array(p, _) | TyKind::Slice(p), TyKind::Array(g, _) | TyKind::Slice(g)) => bind_views(p, g, inst),
        _ => {}
    }
}
