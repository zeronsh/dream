use dream_base::{FxHashSet, sym};
use dream_thir::*;

const MOST_TYPES: usize = 64;

pub fn types_of_c_made_here(p: &Program) -> MadeHere {
    let mut search = Search { p, known: MadeHere::default() };
    if p.trusting.is_empty() || !p.adts.iter().any(|(_, a)| a.c == Some(CKind::Opaque)) {
        return search.known;
    }
    let with_code: Vec<DefId> = p.with_bodies_from(p.library.defs).filter(|d| !p.is_std(*d)).collect();
    loop {
        let before = search.found();
        for step in STEPS {
            for d in &with_code {
                let had = search.found();
                search.take(step, *d);
                if search.found() != had {
                    search.known.by.insert(*d);
                }
            }
        }
        if search.found() == before {
            return search.known;
        }
    }
}

pub fn stays_after(p: &mut Program, changed: &[DefId], gone: &[DefId], is_all_else_alike: bool) -> bool {
    let mut known = std::mem::take(&mut p.made_here);
    if is_all_else_alike && !known.is_of_before && !changed.iter().chain(gone).any(|d| known.by.contains(d)) {
        let types = known.types.clone();
        let mut search = Search { p, known };
        let before = search.found();
        for d in changed.iter().filter(|d| !p.is_std(**d) && p.contract(**d).is_some()) {
            STEPS.into_iter().for_each(|step| search.take(step, *d));
        }
        if search.found() == before {
            p.made_here = search.known;
            return true;
        }
        known = MadeHere { types, ..search.known };
    }
    let now = types_of_c_made_here(p);
    let stays = now.types == known.types;
    p.made_here = if stays { now } else { MadeHere { is_of_before: true, ..known } };
    stays
}

#[derive(Clone, Copy)]
enum Step {
    Casts,
    Calls,
    Numbers,
}
const STEPS: [Step; 3] = [Step::Casts, Step::Calls, Step::Numbers];

fn is_named_in(b: &Body, pat: PatId, l: LocalId) -> bool {
    if pat.is_none() {
        return false;
    }
    let any = |all: &[PatId]| all.iter().any(|q| is_named_in(b, *q, l));
    match b.pats[pat].kind {
        PatKind::Bind { local, sub } => local == l || is_named_in(b, sub, l),
        PatKind::ErrorCase { pat, .. } => is_named_in(b, pat, l),
        PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().any(|f| is_named_in(b, f.1, l)),
        PatKind::Tuple(all) | PatKind::Or(all) | PatKind::IterSeq { items: all, .. } => any(&b.pat_lists[all]),
        PatKind::Seq { before, rest, after, .. } => is_named_in(b, rest, l) || any(&b.pat_lists[before]) || any(&b.pat_lists[after]),
        PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => false,
    }
}

fn given_to(b: &Body, l: LocalId) -> Vec<(ExprId, Option<u32>)> {
    let names = |pat: PatId| is_named_in(b, pat, l);
    let part = |pat: PatId| match b.pats[pat].kind {
        PatKind::Tuple(all) => b.pat_lists[all].iter().position(|q| names(*q)).map(|i| i as u32),
        PatKind::Struct { fields } | PatKind::Variant { fields, .. } => b.field_pats[fields].iter().find(|f| names(f.1)).map(|f| f.0),
        _ => None,
    };
    let inits = b.stmts.raw.iter().filter_map(|s| match s.kind {
        StmtKind::Let { pat, init, .. } if init.is_some() && names(pat) => Some((init, part(pat))),
        _ => None,
    });
    let others = b.exprs.raw.iter().filter_map(|x| match x.kind {
        ExprKind::Assign { place, value, .. } | ExprKind::AssignOp { place, value, .. } if matches!(b.exprs[place].kind, ExprKind::Local(to) if to == l) => Some((value, None)),
        ExprKind::Is(value, _, pat) if names(pat) => Some((value, part(pat))),
        ExprKind::For { iter: value, pat, .. } if names(pat) => Some((value, None)),
        ExprKind::Match { scrut: value, arms, .. } | ExprKind::Catch { value, arms } | ExprKind::CatchResult { value, arms } => b.arms[arms].iter().find(|a| names(a.pat)).map(|a| (value, part(a.pat))),
        _ => None,
    });
    inits.chain(others).collect()
}

fn lies_in_a_constant(b: &Body, e: ExprId) -> bool {
    match b.exprs[e].kind {
        ExprKind::Const(..) => true,
        ExprKind::Field(of, _) => b.exprs[of].ty.as_adt().is_some() && lies_in_a_constant(b, of),
        ExprKind::Index(of, _) => matches!(b.exprs[of].ty.kind(), TyKind::Array(..)) && lies_in_a_constant(b, of),
        _ => false,
    }
}

fn holds_a_number(t: Ty) -> bool {
    !matches!(t.kind(), TyKind::Ptr(_)) && t.any(&mut |t| matches!(t.kind(), TyKind::Int(_) | TyKind::Param(..) | TyKind::Assoc { .. }) || t.as_adt().is_some())
}

struct Search<'a> {
    p: &'a Program,
    known: MadeHere,
}

impl Search<'_> {
    fn found(&self) -> (usize, usize, usize, bool) {
        (self.known.types.len(), self.known.hands_on.len(), self.known.addresses.len(), self.known.asks_numbers)
    }
    fn take(&mut self, step: Step, d: DefId) {
        let is_asked = match step {
            Step::Casts => self.p.is_trusted(d),
            Step::Calls => !self.known.hands_on.is_empty(),
            Step::Numbers => self.known.asks_numbers,
        };
        if is_asked {
            let b = self.p.contract(d).unwrap();
            match step {
                Step::Casts => self.casts(d, b),
                Step::Calls => self.calls(d, b),
                Step::Numbers => self.numbers(d, b),
            }
        }
    }
    fn note(&mut self, within: DefId, t: Ty) {
        match t.kind() {
            TyKind::Param(i, _) => _ = self.known.hands_on.insert((within, i, None)),
            TyKind::Adt(d, _) if self.is_opaque(t) => _ = self.known.types.insert(d),
            _ => {}
        }
    }
    fn is_alloc(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Service(d, _) if self.p.lang.items.get(&sym::ALLOC) == Some(&d))
    }
    fn is_opaque(&self, t: Ty) -> bool {
        t.as_adt().is_some_and(|(d, _)| self.p.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Opaque)))
    }
    fn casts(&mut self, d: DefId, b: &Body) {
        for x in &b.exprs.raw {
            let TyKind::Ptr(to) = x.ty.kind() else { continue };
            match x.kind {
                ExprKind::Intrinsic { op: Intrinsic::PtrCast | Intrinsic::LooseCast | Intrinsic::IntToPtr, args, .. } => {
                    let from = b.expr_lists[args][0];
                    let is_number = matches!(b.exprs[from].ty.kind(), TyKind::Int(_));
                    self.known.asks_numbers |= is_number && (self.is_opaque(to) || matches!(to.kind(), TyKind::Param(..)));
                    if is_number {
                        self.note_by_number(d, b, from, to);
                    } else if !self.comes_from_c(b, from, d) {
                        self.note(d, to);
                    }
                    self.note_what_is_read_as_another(b.exprs[from].ty, to);
                }
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if self.p.is_std(def) && self.p.sig(def).needs.iter().any(|n| self.is_alloc(*n)) => self.note(d, to),
                _ => {}
            }
        }
    }
    fn note_what_is_read_as_another(&mut self, from: Ty, to: Ty) {
        let named = if self.is_opaque(to) { vec![] } else { self.named_behind(to).0 };
        if let TyKind::Ptr(from) = from.kind()
            && !named.is_empty()
            && let (known, true) = self.named_behind(from)
        {
            self.known.types.extend(named.into_iter().filter(|d| !known.contains(d)));
        }
    }
    fn named_behind(&self, t: Ty) -> (Vec<DefId>, bool) {
        let (mut named, mut ours, mut types, mut next) = (vec![], false, vec![t], 0);
        while let Some(t) = types.get(next).copied().filter(|_| next < MOST_TYPES) {
            next += 1;
            let mut among = |x: Ty| {
                if !types.contains(&x) {
                    types.push(x);
                }
                false
            };
            match t.kind() {
                TyKind::Ptr(of) if self.is_opaque(of) => named.push(of.as_adt().unwrap().0),
                TyKind::Adt(d, args) if self.p.adts.contains_key(&d) => self.p.adts[&d].variants.iter().flat_map(|v| &v.fields).for_each(|f| _ = among(f.ty.subst(args))),
                _ => _ = t.any_part(&mut among),
            }
            ours |= matches!(t.kind(), TyKind::Ptr(of) if !self.is_opaque(of));
        }
        (named, ours)
    }
    fn note_by_number(&mut self, d: DefId, b: &Body, number: ExprId, to: Ty) {
        let (is_ours, params) = self.address_of_ours(b, (number, None), d);
        if is_ours {
            return self.note(d, to);
        }
        for k in params {
            match to.kind() {
                TyKind::Param(i, _) => _ = self.known.hands_on.insert((d, i, Some(k))),
                _ if self.known.addresses.contains(&Number::Param(d, k)) => self.note(d, to),
                _ => {}
            }
        }
    }
    fn calls(&mut self, d: DefId, b: &Body) {
        for x in &b.exprs.raw {
            let (def, targs, given) = match x.kind {
                ExprKind::Call { callee: Callee::Fn { def, args: targs }, args, .. } => (def, targs, Some(args)),
                ExprKind::Call { callee: Callee::Trait { method, args: targs, .. } | Callee::Service { method, args: targs, .. }, args, .. } => (method, targs, Some(args)),
                ExprKind::FnItem(def, targs) => (def, targs, None),
                _ => continue,
            };
            let handed: Vec<(u32, Option<u32>)> = self.known.hands_on.iter().filter(|h| h.0 == def).map(|h| (h.1, h.2)).collect();
            for (i, number) in handed {
                let Some(t) = targs.get(i as usize).copied() else { continue };
                match (number, given) {
                    (Some(k), Some(given)) => {
                        match b.args[given].get(k as usize) {
                            Some(a) => self.note_by_number(d, b, a.value, t),
                            None => self.note(d, t),
                        }
                    }
                    _ => {
                        t.any(&mut |t| {
                            self.note(d, t);
                            false
                        });
                    }
                }
            }
        }
    }
    fn numbers(&mut self, d: DefId, b: &Body) {
        for x in &b.exprs.raw {
            let given: Vec<(Number, ExprId)> = match x.kind {
                ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if !self.p.is_std(def) => b.args[args].iter().enumerate().map(|(i, a)| (Number::Param(def, i as u32), a.value)).collect(),
                ExprKind::Adt { variant, fields, .. } if let Some((of, _)) = x.ty.as_adt().filter(|t| !self.p.is_std(t.0)) => b.field_inits[fields].iter().map(|f| (Number::Field(of, variant, f.field), f.value)).collect(),
                ExprKind::Assign { place, value } | ExprKind::AssignOp { place, value, .. } if let ExprKind::Field(of, i) = b.exprs[place].kind && let Some((of, _)) = b.exprs[of].ty.erase_views().as_adt() => vec![(Number::Field(of, 0, i), value)],
                ExprKind::Return(value) if value.is_some() => vec![(Number::Result(d), value)],
                _ => continue,
            };
            given.into_iter().for_each(|(to, value)| self.note_number(d, b, to, value));
        }
        if b.value.0.is_some() {
            self.note_number(d, b, Number::Result(d), b.value.0);
        }
    }
    fn note_number(&mut self, d: DefId, b: &Body, to: Number, value: ExprId) {
        if !holds_a_number(b.exprs[value].ty) || self.known.addresses.contains(&to) {
            return;
        }
        match (to, b.exprs[value].ty.kind()) {
            (Number::Result(of), TyKind::Tuple(all)) => {
                for i in 0..all.len() as u32 {
                    let (is_ours, params) = self.address_of_ours(b, (value, Some(i)), d);
                    if is_ours || self.is_any_ours(d, params) {
                        self.known.addresses.insert(Number::Part(of, i));
                    }
                }
            }
            _ if self.is_an_address_of_ours(b, value, d) => _ = self.known.addresses.insert(to),
            _ => {}
        }
    }
    fn is_any_ours(&self, within: DefId, params: Vec<u32>) -> bool {
        params.into_iter().any(|k| self.known.addresses.contains(&Number::Param(within, k)))
    }
    fn is_an_address_of_ours(&self, b: &Body, e: ExprId, within: DefId) -> bool {
        let (is_ours, params) = self.address_of_ours(b, (e, None), within);
        is_ours || self.is_any_ours(within, params)
    }
    fn address_of_ours(&self, b: &Body, whole: (ExprId, Option<u32>), within: DefId) -> (bool, Vec<u32>) {
        let (mut asked, mut names, mut next, mut params) = (vec![whole], vec![], 0, vec![]);
        while let Some((e, part)) = asked.get(next).copied() {
            next += 1;
            let ty = b.exprs[e].ty.erase_views();
            if !holds_a_number(ty) || matches!((ty.kind(), part), (TyKind::Tuple(all), Some(i)) if !all.get(i as usize).copied().is_some_and(holds_a_number)) {
                continue;
            }
            let holds_one = |of: DefId, i: Option<u32>| self.known.addresses.iter().any(|n| matches!(n, Number::Field(d, _, k) if *d == of && i.is_none_or(|i| i == *k)));
            match b.exprs[e].kind {
                ExprKind::Intrinsic { op: Intrinsic::PtrToInt, args, .. } => {
                    if !self.comes_from_c(b, b.expr_lists[args][0], within) {
                        return (true, params);
                    }
                }
                ExprKind::Field(of, i) => match b.exprs[of].ty.erase_views().as_adt() {
                    Some((d, _)) if holds_one(d, Some(i)) => return (true, params),
                    Some((d, _)) if !self.p.is_std(d) => {}
                    _ => asked.push((of, Some(i))),
                },
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if !self.p.is_std(def) => {
                    if self.known.addresses.iter().any(|n| matches!(n, Number::Result(d) if *d == def) || matches!(n, Number::Part(d, i) if *d == def && part.is_none_or(|k| k == *i))) {
                        return (true, params);
                    }
                }
                ExprKind::Local(l) => {
                    if !names.contains(&(l, part)) {
                        names.push((l, part));
                        params.extend(b.params.iter().position(|q| *q == l).map(|i| i as u32));
                        asked.extend(given_to(b, l).into_iter().map(|(x, of)| (x, of.or(part))));
                    }
                }
                ExprKind::Adt { fields, .. } if let Some(i) = part => asked.extend(b.field_inits[fields].iter().filter(|f| f.field == i).map(|f| (f.value, None))),
                ExprKind::Tuple(all) if let Some(i) = part => asked.push((b.expr_lists[all][i as usize], None)),
                ExprKind::Coerce(_, x) => asked.push((x, part)),
                ExprKind::Block { tail, .. } => asked.extend(Some((tail, part)).filter(|x| x.0.is_some())),
                ExprKind::If { then, els, .. } => asked.extend([(then, part), (els, part)].into_iter().filter(|x| x.0.is_some())),
                ExprKind::Match { arms, .. } => asked.extend(b.arms[arms].iter().map(|a| (a.body, part))),
                _ => order::children(b, e, &mut |x| asked.push((x, None))),
            }
            if ty.as_adt().is_some_and(|(d, _)| holds_one(d, part)) {
                return (true, params);
            }
        }
        (false, params)
    }
    fn comes_from_c(&self, b: &Body, e: ExprId, within: DefId) -> bool {
        let (mut asked, mut names, mut next) = (vec![e], vec![], 0);
        while let Some(e) = asked.get(next).copied() {
            next += 1;
            match b.exprs[e].ty.kind() {
                TyKind::Never => continue,
                TyKind::Ptr(of) if self.is_opaque(of) && !of.as_adt().is_some_and(|(d, _)| self.known.types.contains(&d)) => continue,
                TyKind::Ptr(of) if !self.is_opaque(of) => {}
                _ => return false,
            }
            match b.exprs[e].kind {
                ExprKind::Const(..) => {}
                ExprKind::Intrinsic { op: Intrinsic::IntToPtr, args, .. } => {
                    if self.is_an_address_of_ours(b, b.expr_lists[args][0], within) {
                        return false;
                    }
                }
                ExprKind::Intrinsic { op: Intrinsic::AddrOf, args, .. } if lies_in_a_constant(b, b.expr_lists[args][0]) => {}
                ExprKind::Intrinsic { op: Intrinsic::PtrCast | Intrinsic::LooseCast | Intrinsic::PtrAdd, args, .. } => asked.push(b.expr_lists[args][0]),
                ExprKind::Coerce(_, x) => asked.push(x),
                ExprKind::Block { tail, .. } if tail.is_some() => asked.push(tail),
                ExprKind::If { then, els, .. } if els.is_some() => asked.extend([then, els]),
                ExprKind::Match { arms, .. } => asked.extend(b.arms[arms].iter().map(|a| a.body)),
                ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if matches!(self.p.sig(def).c, Some(CFn::Imported)) => {}
                ExprKind::Call { callee: Callee::Value(f), .. } if b.exprs[f].ty.as_adt().is_some_and(|(d, _)| self.p.is_address_of_c(d)) => {}
                ExprKind::Local(l) if names.contains(&l) => {}
                ExprKind::Local(l) if b.locals[l].may_change() => return false,
                ExprKind::Local(l) if matches!(b.locals[l].kind, LocalKind::Param(_)) => {
                    if !matches!(self.p.sig(within).c, Some(CFn::Called { .. })) || !b.params.contains(&l) {
                        return false;
                    }
                }
                ExprKind::Local(l) => {
                    let given = given_to(b, l);
                    if given.is_empty() {
                        return false;
                    }
                    names.push(l);
                    asked.extend(given.into_iter().map(|x| x.0));
                }
                _ => return false,
            }
        }
        true
    }
}
