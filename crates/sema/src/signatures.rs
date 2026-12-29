use crate::cx::Cx;
use crate::headers::Head;
use crate::mentions::Sight;
use crate::uses::{Reader, Uses, read_by};
use crate::{Known, Rewritten};
use dream_ast::{ItemKind, Sheet};
use dream_base::SourceMap;
use dream_thir::*;

pub(crate) fn may_change(p: &Program, d: DefId) -> bool {
    let def = &p.defs[d];
    let own = match p.defs[def.parent].kind {
        DefKind::Module => true,
        DefKind::Impl => p.impls[&def.parent].of == ImplOf::Inherent,
        _ => false,
    };
    own && def.kind == DefKind::Fn && !def.name.is_known() && !p.is_main(d) && !p.lang.items.values().chain(p.gives_back.values()).any(|x| *x == d)
}

pub(crate) fn renewed(cx: &Cx, r: &Rewritten) -> Option<FnSig> {
    let a = &cx.asts[r.ast];
    let ItemKind::Fn(f) = a.items[r.item].kind else { return None };
    if a.params[f.params].iter().any(|p| p.default.is_some()) {
        return None;
    }
    let mut diags = vec![];
    let Head::Fn(new, None) = read_by(Reader::Header(r.def), || cx.header(r.def, &mut diags)) else { return None };
    cx.check_signature_bounds(r.def, &new, &mut diags);
    cx.check_c_signature(r.def, &new, &mut diags);
    let old = cx.p.sig(r.def);
    let is_plain = |s: &FnSig| s.flavor == FnFlavor::Normal && s.generator.is_none() && s.intrinsic.is_none() && s.params.iter().all(|p| p.default.is_none() && !p.ty.has(flags::VIEW)) && !s.ret.has(flags::VIEW | flags::OPAQUE);
    let same = old.generics == new.generics && old.has_self == new.has_self && old.has_body == new.has_body;
    (diags.is_empty() && same && is_plain(old) && is_plain(&new)).then_some(new)
}

pub(crate) fn with_users(known: &Known, asts: &[Sheet], sm: &SourceMap, bodies: &[Rewritten], left_out: &[DefId]) -> Option<Vec<Rewritten>> {
    let mut sight = None;
    let mut users = |d: DefId, all: bool| known.users(sight.get_or_insert_with(|| Sight::new(&known.0.mentions, asts, sm)), d, all);
    let mut all = bodies.to_vec();
    let as_it_was = |d: DefId| Rewritten { def: d, ast: known.0.src[d].ast as usize, item: known.0.src[d].item, header: false };
    for r in bodies.iter().filter(|r| r.header) {
        if !may_change(&known.0.p, r.def) {
            return None;
        }
        for user in users(r.def, false)? {
            all.push(as_it_was(user));
        }
    }
    for d in left_out {
        all.push(as_it_was(*d));
        all.extend(users(*d, true)?.into_iter().map(as_it_was));
    }
    let mut seen = dream_base::FxHashSet::default();
    all.retain(|r| seen.insert(r.def));
    Some(all)
}

pub(crate) fn renew(known: &mut Known, asts: &[Sheet], sm: &SourceMap, bodies: &[Rewritten], uses: Option<&Uses>) -> Option<Vec<(DefId, FnSig)>> {
    if !bodies.iter().any(|r| r.header) {
        return Some(vec![]);
    }
    let cx = Cx { asts, sm, uses, numbers: crate::cx::Numbers::new(false), known: std::mem::take(&mut known.0) };
    let new: Option<Vec<(DefId, FnSig)>> = bodies.iter().filter(|r| r.header).map(|r| Some((r.def, renewed(&cx, r)?))).collect();
    let refused = cx.numbers.values.refused();
    known.0 = cx.known;
    if refused {
        return None;
    }
    Some(new?.into_iter().filter_map(|(d, sig)| known.0.p.fns.insert(d, sig).map(|old| (d, old))).collect())
}
