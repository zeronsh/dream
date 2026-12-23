use crate::*;
use dream_base::{List, Symbol, sym};

pub fn compared(p: &Program, t: Ty, names: &[(Symbol, &str)], f: &mut dyn FnMut(Callee)) {
    if !matches!(t.erase_views().kind(), TyKind::Adt(..) | TyKind::Tuple(_) | TyKind::Slice(_) | TyKind::Array(..)) {
        return;
    }
    t.any(&mut |x| {
        if let TyKind::Adt(d, _) = x.kind()
            && !p.is_std(d)
            && !x.has(flags::PARAM | flags::ASSOC)
        {
            for (item, name) in names {
                let method = p.lang.items.get(item).and_then(|t| p.trait_method(*t, Symbol::intern(name)));
                method.into_iter().for_each(|method| f(Callee::Trait { method, self_ty: x, args: intern_tys(&[x]) }));
            }
        }
        false
    });
}
pub const BY_EQ: (Symbol, &str) = (sym::EQ, "eq");
pub const BY_ORD: (Symbol, &str) = (sym::ORD, "cmp");

pub fn implied(p: &Program, b: &Body, e: ExprId, f: &mut dyn FnMut(Callee)) {
    let named = |def: DefId, args: Tys| if p.traits.contains_key(&p.defs[def].parent) { Callee::Trait { method: def, self_ty: args[0], args } } else { Callee::Fn { def, args } };
    match b.exprs[e].kind {
        ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), _, l, _) => compared(p, b.ty(l), &[if matches!(op, BinOp::Eq | BinOp::Ne) { BY_EQ } else { BY_ORD }], f),
        ExprKind::Call { callee: Callee::Fn { def, args }, .. } | ExprKind::FnItem(def, args) if !args.is_empty() && p.fns.get(&def).is_some_and(|s| s.generics.bounds.iter().any(|b| p.promises_order(b.trait_.def))) => {
            args.iter().for_each(|t| compared(p, *t, &[BY_EQ, BY_ORD], f));
        }
        ExprKind::For { source: IterSource::Next { method, args }, .. } => f(named(method, args)),
        ExprKind::Propagate { map: ErrorMap::From { def, args }, .. } | ExprKind::PropagateResult { map: ErrorMap::From { def, args }, .. } => f(named(def, args)),
        ExprKind::Interp { parts, .. } => b.interp[parts].iter().for_each(|x| {
            if let InterpPart::Expr { method, .. } = x
                && !matches!(method, Callee::Trait { method: DefId::NONE, .. })
            {
                f(*method)
            }
        }),
        _ => {}
    }
    let mut steps = |q: PatId| {
        pat_nodes(b, q, &mut |q| {
            if let PatKind::IterSeq { next, .. } = b.pats[q].kind {
                f(next)
            }
        })
    };
    match b.exprs[e].kind {
        ExprKind::Is(_, _, q) => steps(q),
        ExprKind::Match { arms, .. } => b.arms[arms].iter().for_each(|a| steps(a.pat)),
        ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().for_each(|s| {
            if let StmtKind::Let { pat, .. } = s.kind {
                steps(pat)
            }
        }),
        _ => {}
    }
}

pub fn pat_nodes(b: &Body, p: PatId, f: &mut dyn FnMut(PatId)) {
    if p.is_none() {
        return;
    }
    f(p);
    let list = |l: List<PatId>, f: &mut dyn FnMut(PatId)| b.pat_lists[l].iter().for_each(|q| pat_nodes(b, *q, f));
    match b.pats[p].kind {
        PatKind::Bind { sub, .. } => pat_nodes(b, sub, f),
        PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().for_each(|q| pat_nodes(b, q.1, f)),
        PatKind::Tuple(l) | PatKind::Or(l) | PatKind::IterSeq { items: l, .. } => list(l, f),
        PatKind::ErrorCase { pat, .. } => pat_nodes(b, pat, f),
        PatKind::Seq { before, rest, after, .. } => {
            list(before, f);
            pat_nodes(b, rest, f);
            list(after, f)
        }
        _ => {}
    }
}
