use crate::fx::*;
use dream_base::BitSet;
use dream_ir::{AliasClass, AliasId};
use dream_thir::*;

#[derive(Default)]
pub struct Undisturbed {
    pub names: BitSet,
    pub given: BitSet,
    stated: Vec<(LocalId, ExprId)>,
    late: BitSet,
}
impl Undisturbed {
    pub fn of(b: &Body, left: dream_borrow::Undisturbed) -> Undisturbed {
        let mut late = BitSet::default();
        for s in &b.stmts.raw {
            if let StmtKind::Let { pat, init: ExprId::NONE, .. } = s.kind
                && let PatKind::Bind { local, .. } = b.pats[pat].kind
            {
                late.insert(local.0 as usize);
            }
        }
        Undisturbed { names: left.names, given: left.given, stated: left.stated, late }
    }
}

pub fn holds_names(b: &Body) -> bool {
    b.locals.raw.iter().any(|l| l.kind == LocalKind::MutBorrow) && !crate::scan::is_by_hand(b) && !b.exprs.raw.iter().any(|x| matches!(x.kind, ExprKind::Intrinsic { op: Intrinsic::RefPlace | Intrinsic::RefLoad, .. }))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Inside {
    ThroughMemory,
    Somewhere,
    AtAFixedPlace,
}
struct Way {
    within: Vec<(LocalId, Inside)>,
    since: Option<LocalId>,
}
#[derive(Clone)]
pub struct Name {
    local: LocalId,
    domain: u32,
    depth: u32,
    known: bool,
    elements: bool,
    within: Vec<(LocalId, Inside)>,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn way(&mut self, mut e: ExprId, mut item: bool) -> Option<Way> {
        let (mut stays, mut foreign, mut elements) = (Inside::AtAFixedPlace, false, false);
        let root = loop {
            let kind = self.kind(e);
            if let ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } = if item { ExprKind::Index(e, ExprId::NONE) } else { kind } {
                let t = self.type_of(x);
                foreign |= elements || matches!(t.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Ptr(_));
                elements = false;
                if item || !matches!(kind, ExprKind::Field(..)) {
                    elements = matches!(t.kind(), TyKind::Slice(_) | TyKind::Str) && !matches!(self.kind(x), ExprKind::Coerce(..) | ExprKind::Slice { .. });
                    stays = if matches!(t.kind(), TyKind::Array(..) | TyKind::Slice(_)) { stays.min(Inside::Somewhere) } else { Inside::ThroughMemory };
                }
                (e, item) = (x, false);
                continue;
            }
            e = match kind {
                ExprKind::Local(l) => break l,
                ExprKind::Coerce(Coercion::ArrayToSlice, x) => x,
                ExprKind::Coerce(Coercion::VecToSlice | Coercion::StringToStr, x) => {
                    stays = Inside::ThroughMemory;
                    x
                }
                _ => return None,
            };
        };
        let local = &self.body().locals[root];
        match local.kind {
            LocalKind::MutBorrow => {
                let name = self.frames[self.fr].names.iter().rev().find(|n| n.local == root)?;
                if foreign || elements && !name.elements {
                    return None;
                }
                let within = name.within.iter().map(|(l, inside)| (*l, stays.min(*inside))).chain([(root, stays)]).collect();
                Some(Way { within, since: None })
            }
            LocalKind::Param(Mode::Mut) if !foreign => Some(Way { within: vec![], since: None }),
            LocalKind::Param(_) | LocalKind::Var if !foreign && !elements => Some(Way { within: vec![], since: None }),
            LocalKind::Param(_) | LocalKind::Var | LocalKind::Borrow if !local.may_change() && !self.cx.undisturbed(self.frames[self.fr].def).late.contains(root.0 as usize) => Some(Way { within: vec![], since: Some(root) }),
            _ => None,
        }
    }

    pub fn name_a_place(&mut self, pat: PatId, place: ExprId, item: bool) {
        let PatKind::Bind { local, sub: PatId::NONE } = self.body().pats[pat].kind else { return };
        if self.b.dead() || !self.cx.opts.contracts || self.body().locals[local].kind != LocalKind::MutBorrow || !matches!(self.frames[self.fr].binds.get(local), Some(Bind { place: Place::Mem(_), .. })) && !self.is_sequence(local) {
            return;
        }
        if self.type_of(place).has(flags::OPAQUE) {
            return;
        }
        let def = self.frames[self.fr].def;
        let names = self.cx.undisturbed(def);
        let Some(way) = self.way(place, item) else { return };
        if way.since.is_some_and(|l| self.frames[self.fr].names.iter().any(|n| n.known && n.local.0 < l.0)) {
            return;
        }
        let elements = !item && matches!(self.kind(place), ExprKind::Slice { .. });
        let known = names.names.contains(local.0 as usize) && names.stated.iter().filter(|s| s.0 == local).all(|s| self.fact(s.1, fact::HOLDS) && !self.cx.opts.check_facts);
        let (domain, depth) = (self.domains, self.b.loops_around());
        self.domains += 1;
        self.frames[self.fr].names.push(Name { local, domain, depth, known, elements, within: way.within });
    }
    pub fn name_what_a_call_gives(&mut self, local: LocalId) {
        if self.b.dead() || !self.cx.opts.contracts || self.body().locals[local].kind != LocalKind::MutBorrow || self.type_of_local(local).has(flags::OPAQUE) {
            return;
        }
        let def = self.frames[self.fr].def;
        if !self.cx.undisturbed(def).given.contains(local.0 as usize) || !matches!(self.frames[self.fr].binds.get(local), Some(Bind { place: Place::Mem(_), .. })) && !self.is_sequence(local) {
            return;
        }
        let (domain, depth, elements) = (self.domains, self.b.loops_around(), self.is_sequence(local));
        self.domains += 1;
        let within = self.frames[self.fr].names.iter().map(|n| (n.local, Inside::ThroughMemory)).collect();
        self.frames[self.fr].names.push(Name { local, domain, depth, known: true, elements, within });
    }
    pub fn type_of_local(&mut self, l: LocalId) -> Ty {
        let t = self.body().locals[l].ty;
        self.mono(t)
    }
    fn is_sequence(&self, l: LocalId) -> bool {
        matches!(self.body().locals[l].ty.kind(), TyKind::Slice(_))
    }

    pub fn known_place(&mut self, e: ExprId, a: Addr) -> Addr {
        if a.temp || a.header || !self.frames[self.fr].names.iter().any(|n| n.known) {
            return a;
        }
        let Some(way) = self.way(e, false) else { return a };
        let mut alias = AliasId::NONE;
        for n in self.frames[self.fr].names.clone() {
            if !n.known || way.since.is_some_and(|l| n.local.0 < l.0) {
                continue;
            }
            let inside = match way.within.iter().find(|w| w.0 == n.local) {
                Some((_, Inside::ThroughMemory)) => continue,
                Some((_, inside)) => Some(*inside),
                None => None,
            };
            let f = &mut self.b.f;
            alias = *self.places.entry((alias, n.domain, inside)).or_insert_with(|| f.alias.push(AliasClass { domain: n.domain, class: inside.is_some() as u32, depth: n.depth, parent: alias, owned: inside.is_some(), mapped: inside == Some(Inside::AtAFixedPlace) }));
        }
        Addr { alias, ..a }
    }
}
