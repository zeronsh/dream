use crate::consts;
use crate::cx::*;
use crate::layout::*;
use dream_base::{FxHashMap, SourceMap};
use dream_ir::Laws;
use dream_sema::resolve;
use dream_thir::*;

#[derive(Default)]
pub struct Known {
    of: FxHashMap<DefId, Vec<(DefId, LawShape)>>,
    undone: Vec<DefId>,
}

impl Known {
    pub fn new(p: &Program, sources: &SourceMap) -> Known {
        let mut k = Known::default();
        for (law, l) in p.laws.iter().filter(|(_, l)| l.proven) {
            for s in &l.shapes {
                k.of.entry(s.of).or_default().push((*law, *s));
                if let LawKind::Undoes(g) = s.kind {
                    k.undone.push(g);
                }
            }
        }
        for laws in k.of.values_mut().filter(|l| l.len() > 1) {
            laws.sort_by_key(|(law, _)| sources.settled(p.defs[*law].span.lo));
        }
        k
    }
    pub fn differences(&self, new: &Known) -> Vec<DefId> {
        let both = self.of.keys().chain(new.of.keys()).filter(|d| self.of.get(d) != new.of.get(d));
        let undone = self.undone.iter().filter(|d| !new.undone.contains(d)).chain(new.undone.iter().filter(|d| !self.undone.contains(d)));
        both.chain(undone).copied().collect()
    }
    pub fn lawful(&self, d: DefId) -> bool {
        !self.of.is_empty() && (self.of.contains_key(&d) || self.undone.contains(&d))
    }
}

pub fn of(cx: &Cx, key: InstKey) -> Laws {
    let known = &cx.shared.laws;
    if !known.lawful(key.def) || !key.args.is_empty() {
        return Laws::NONE;
    }
    let sig = cx.p.sig(key.def);
    let ret = cx.layout(sig.ret);
    let given: Vec<Lay> = sig.params.iter().map(|p| cx.layout(p.ty)).collect();
    let plain = |l: &Lay| l.ssa && l.n() > 0 && l.comps.iter().all(|c| !c.ty.is_ptr()) && (!cx.opts.check_facts || exact(l));
    let values = given.iter().all(plain) && plain(&ret) && sig.params.iter().all(|p| p.mode != Mode::Mut);
    if !values {
        return Laws::NONE;
    }
    let mut laws = Laws { name: key.def.0 + 1, ..Laws::NONE };
    let hold = |laws: &mut Laws, bit: u8, s: &LawShape| {
        laws.hold |= bit;
        laws.defined_alike |= if s.defined_alike { bit } else { 0 };
    };
    for (law, s) in known.of.get(&key.def).into_iter().flatten() {
        let closed = given.iter().all(|l| l.ty == ret.ty);
        let element = || {
            let data = consts::bytes_of(cx, (*law, &[], s.at.0), ret.ty).ok()?;
            let read = |c: &Comp| {
                let mut word = [0; 8];
                let n = c.ty.bytes() as usize;
                word[..n].copy_from_slice(data.get(c.off as usize..c.off as usize + n)?);
                Some(i64::from_le_bytes(word))
            };
            Some(&*ret.comps.iter().map(read).collect::<Option<Vec<i64>>>()?.leak())
        };
        match s.kind {
            LawKind::Associative if closed => hold(&mut laws, Laws::ASSOCIATIVE, s),
            LawKind::Commutative if closed => hold(&mut laws, Laws::COMMUTATIVE, s),
            LawKind::Idempotent if closed => hold(&mut laws, Laws::IDEMPOTENT, s),
            LawKind::LeftIdentity | LawKind::RightIdentity if closed && exact(ret) => {
                let Some(e) = element() else { continue };
                if laws.identity.is_empty() || laws.identity == e {
                    laws.identity = e;
                    let bit = if s.kind == LawKind::LeftIdentity { Laws::LEFT_IDENTITY } else { Laws::RIGHT_IDENTITY };
                    laws.hold |= bit;
                    laws.defined_alike |= if s.defined_alike { bit } else { 0 };
                }
            }
            LawKind::Undoes(g) if laws.undoes == 0 => {
                laws.undoes = g.0 + 1;
                laws.hold |= Laws::UNDOES;
                laws.defined_alike |= if s.defined_alike { Laws::UNDOES } else { 0 };
            }
            _ => {}
        }
    }
    laws
}

pub fn associative(cx: &Cx, callback: Ty) -> bool {
    let TyKind::Closure(def, id, _) = callback.kind() else { return false };
    if cx.opts.check_facts || !cx.opts.laws {
        return false;
    }
    let Some((body, [a, b], e)) = answer(cx, def, id) else { return false };
    let both = |x: ExprId, y: ExprId| is_given(body, x, a) && is_given(body, y, b) || is_given(body, x, b) && is_given(body, y, a);
    match body.exprs[e].kind {
        ExprKind::Call { callee: Callee::Fn { def, args: &[] }, args, .. } => {
            let [x, y] = body.args[args] else { return false };
            let holds = |k: &(DefId, LawShape)| k.1.kind == LawKind::Associative && k.1.defined_alike;
            cx.p.changeable.note_summary(def);
            both(x.value, y.value) && cx.shared.laws.of.get(&def).is_some_and(|all| all.iter().any(holds))
        }
        ExprKind::Binary(op, overflow, x, y) => {
            let ty = body.exprs[e].ty;
            let bits = matches!(op, BinOp::And | BinOp::Or | BinOp::Xor);
            both(x, y)
                && match ty.kind() {
                    TyKind::Bool => bits,
                    TyKind::Int(i) => bits || matches!(op, BinOp::Add | BinOp::Mul) && overflow == Overflow::Wrap || op == BinOp::Add && !i.signed(),
                    _ => false,
                }
        }
        _ => false,
    }
}

fn answer<'a>(cx: &Cx<'a>, def: DefId, id: u32) -> Option<(&'a Body, &'a [ClosureParam], ExprId)> {
    let body = cx.bodies.body(def)?;
    let c = &body.closures[ClosureId(id)];
    Some((body, &c.params, bare(body, c.body)?))
}

fn bare(body: &Body, mut e: ExprId) -> Option<ExprId> {
    while let ExprKind::Block { stmts, tail } = body.exprs[e].kind {
        if !stmts.is_empty() || tail.is_none() {
            return None;
        }
        e = tail;
    }
    Some(e)
}

fn is_given(body: &Body, e: ExprId, p: &ClosureParam) -> bool {
    let ExprKind::Local(v) = body.exprs[e].kind else { return false };
    let named = p.pat.is_some() && matches!(body.pats[p.pat].kind, PatKind::Bind { local, sub } if sub.is_none() && v == local);
    p.mode != Mode::Mut && (named || v == p.local)
}

const MOST_PARTS: usize = 8;

pub struct NumberPart {
    pub path: Vec<u32>,
    pub bits: u32,
    pub signed: bool,
    pub down: bool,
    pub equals_differ: bool,
}

pub struct NumberOrder {
    pub parts: Vec<NumberPart>,
}

impl NumberOrder {
    pub fn answers(&self, asked: Intrinsic) -> bool {
        let differ = self.parts.iter().any(|p| p.equals_differ);
        match asked {
            Intrinsic::OrdersNumbers => !differ && self.parts.len() == 1 && self.parts[0].path.is_empty(),
            Intrinsic::OrdersFloats => differ,
            _ => true,
        }
    }
}

fn is_float(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Float(_))
}

pub fn order_of_numbers(cx: &Cx, callback: Ty) -> Option<NumberOrder> {
    let TyKind::Closure(def, id, outer) = callback.kind() else { return None };
    let (body, params, e) = answer(cx, def, id)?;
    let mut parts = vec![];
    numbers_of(cx, body, params, e, outer, false, &mut parts)?;
    (1..=64).contains(&parts.iter().map(|p| p.bits).sum::<u32>()).then_some(NumberOrder { parts })
}

fn numbers_of(cx: &Cx, body: &Body, params: &[ClosureParam], e: ExprId, outer: Tys, turned: bool, parts: &mut Vec<NumberPart>) -> Option<()> {
    let number = |t: Ty| is_float(t) && !crate::half::is_half(t) || matches!(t.kind(), TyKind::Int(i) if i.bits() <= 64);
    let e = bare(body, e)?;
    if let Some((path, down, on, is_total)) = compared(cx, body, params, e, outer, number) {
        let (bits, signed) = match on.kind() {
            TyKind::Int(i) => (i.bits(), i.signed()),
            _ => (cx.layout(on).size as u32 * 8, true),
        };
        parts.push(NumberPart { path, bits, signed, down: down != turned, equals_differ: is_float(on) && !is_total });
        return (parts.len() <= MOST_PARTS).then_some(());
    }
    if let [_] = params {
        let ExprKind::Tuple(all) = body.exprs[e].kind else { return None };
        return body.expr_lists[all].iter().try_for_each(|x| numbers_of(cx, body, params, *x, outer, turned, parts));
    }
    let ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } = body.exprs[e].kind else { return None };
    let of = cx.p.impls.get(&cx.p.defs[def].parent).filter(|of| matches!(of.of, ImplOf::Inherent) && of.ty == body.exprs[e].ty)?;
    if of.ty != Ty::adt(cx.lang.ordering, &[]) {
        return None;
    }
    match (cx.p.defs[def].name.as_str(), &body.args[args]) {
        ("reverse", [x]) => numbers_of(cx, body, params, x.value, outer, !turned, parts),
        ("then", [x, y]) => {
            numbers_of(cx, body, params, x.value, outer, turned, parts)?;
            numbers_of(cx, body, params, y.value, outer, turned, parts)
        }
        ("then_with", [x, y]) => {
            numbers_of(cx, body, params, x.value, outer, turned, parts)?;
            let ExprKind::Closure(next) = body.exprs[y.value].kind else { return None };
            numbers_of(cx, body, params, body.closures[next].body, outer, turned, parts)
        }
        _ => None,
    }
}

pub fn order_of_texts(cx: &Cx, callback: Ty) -> Option<Vec<u32>> {
    let text = |t: Ty| t == Ty::STR || t.as_adt().is_some_and(|x| x.0 == cx.lang.string);
    let (path, down, on, _) = order_of(cx, callback, text)?;
    (!down && text(on)).then_some(path)
}

fn order_of(cx: &Cx, callback: Ty, known: impl Fn(Ty) -> bool) -> Option<(Vec<u32>, bool, Ty, bool)> {
    let TyKind::Closure(def, id, outer) = callback.kind() else { return None };
    let (body, params, e) = answer(cx, def, id)?;
    compared(cx, body, params, e, outer, known)
}

fn compared(cx: &Cx, body: &Body, params: &[ClosureParam], e: ExprId, outer: Tys, known: impl Fn(Ty) -> bool) -> Option<(Vec<u32>, bool, Ty, bool)> {
    if let [one] = params {
        let ty = body.exprs[e].ty.subst(outer);
        return Some((path_from(body, e, one).filter(|_| known(ty))?, false, ty, false));
    }
    let [a, b] = params else { return None };
    let ExprKind::Call { callee, args, .. } = body.exprs[e].kind else { return None };
    let [x, y] = body.args[args] else { return None };
    let (method, on) = match callee {
        Callee::Fn { def, .. } => (def, body.exprs[x.value].ty.subst(outer)),
        Callee::Trait { method, self_ty, args } => {
            let on = self_ty.subst(outer);
            let all = std::iter::once(on).chain(args.iter().map(|t| t.subst(outer))).collect::<Vec<_>>();
            (resolve::resolve_method(cx.p, method, intern_tys(&all))?.0, on)
        }
        _ => return None,
    };
    let of = cx.p.impls.get(&cx.p.defs[method].parent)?;
    let is_total = matches!(of.of, ImplOf::Inherent);
    let is_order = match (of.of, cx.p.defs[method].name.as_str()) {
        (ImplOf::Trait(t), "cmp") => t.def == cx.lang.ord && known(on),
        (ImplOf::Inherent, "total_cmp") => is_float(on),
        _ => false,
    };
    if !is_order || of.ty != on {
        return None;
    }
    let both = |a, b| path_from(body, x.value, a).filter(|p| path_from(body, y.value, b).as_ref() == Some(p));
    let (path, down) = both(a, b).map(|p| (p, false)).or_else(|| both(b, a).map(|p| (p, true)))?;
    Some((path, down, on, is_total))
}

fn path_from(body: &Body, mut e: ExprId, p: &ClosureParam) -> Option<Vec<u32>> {
    let mut path = vec![];
    while let ExprKind::Field(of, i) = body.exprs[e].kind {
        if !matches!(body.exprs[of].ty.kind(), TyKind::Adt(..) | TyKind::Tuple(_)) {
            return None;
        }
        path.push(i);
        e = of;
    }
    path.reverse();
    is_given(body, e, p).then_some(path)
}

fn exact(l: Lay) -> bool {
    match &l.kind {
        Kind::Struct(fields) => fields.iter().all(|f| exact(f.lay)),
        Kind::Array { elem, .. } => exact(elem),
        Kind::Enum { variants, .. } => variants.iter().all(|v| v.fields.is_empty()),
        _ => true,
    }
}
