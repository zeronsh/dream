use crate::fx::{Addr, Base, Fx, Place, Visit};
use crate::layout::Lay;
use crate::ssa::Sites;
use dream_base::written::base_name;
use dream_base::{Span, Symbol, sym};
use dream_ir::Slot;
use dream_thir::{Body, DefId, ExprId, ExprKind, LocalId, PatId, PatKind, StmtKind, Tys};

#[derive(Clone, Debug)]
pub struct Home {
    pub frame: u32,
    pub local: LocalId,
    pub name: Symbol,
    pub lay: Lay,
    pub slot: Slot,
    pub off: i32,
    pub through: Option<i32>,
}

#[derive(Clone, Debug)]
pub struct Inside {
    pub def: DefId,
    pub args: Tys,
    pub frame: u32,
    pub from: u32,
    pub at: Span,
    pub callback: bool,
    pub mark: Mark,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    Body,
    Enters,
    Returns,
    Fails,
}

#[derive(Default)]
pub struct Record {
    pub homes: Vec<Home>,
    pub inside: Vec<Inside>,
    pub insts: Vec<u32>,
    pub terms: Vec<u32>,
    pub(crate) made: Sites,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn keep_home(&mut self, l: LocalId, place: Place, lay: Lay) {
        let name = self.body().locals[l].name;
        if !base_name(name).is_empty() && !lay.lazy() && !lay.zero() {
            self.keep(l, name, place, lay);
        }
    }

    fn keep(&mut self, l: LocalId, name: Symbol, place: Place, lay: Lay) {
        let (slot, off, through) = match place {
            Place::Mem(Addr { base: Base::Slot(s), off, .. }) => (s, off, None),
            Place::Mem(Addr { base: Base::Ptr(p), off, .. }) => {
                let slot = self.home_slot(l, self.cx.word() as u64, self.cx.word() as u32);
                self.store(Addr::slot(slot), p);
                (slot, 0, Some(off))
            }
            Place::Val(v) => {
                let slot = self.home_slot(l, lay.size, lay.align);
                self.store_all(Addr::slot(slot), lay, &v);
                (slot, 0, None)
            }
            Place::Vars(v) => match self.b.home(v) {
                Some((slot, off)) => (slot, off - lay.comps[0].off as i32, None),
                None => {
                    let slot = self.home_slot(l, lay.size, lay.align);
                    for (i, c) in lay.comps.iter().enumerate() {
                        self.b.set_home(v + i as u32, slot, c.off as i32);
                    }
                    (slot, 0, None)
                }
            },
            Place::Packed(first, _) => {
                let p = self.pieces[first as usize];
                let Some((slot, off)) = self.b.home(p.var) else { return };
                (slot, off + p.shift as i32 / 8 - lay.comps[0].off as i32, None)
            }
            Place::Mem(Addr { base: Base::Global(_), .. }) | Place::Known(_) => return,
        };
        if self.cx.opts.record {
            self.found.push(Home { frame: self.frames[self.fr].kept, local: l, name, lay, slot, off, through });
        }
    }

    fn home_slot(&mut self, l: LocalId, size: u64, align: u32) -> Slot {
        let kept = self.frames[self.fr].homes.as_ref().and_then(|h| h.get(&l).copied());
        if let Some(s) = kept
            && self.b.f.slots[s].size as u64 >= size
        {
            return s;
        }
        let slot = self.b.slot(size, align);
        if let Some(h) = &mut self.frames[self.fr].homes {
            h.insert(l, slot);
        }
        slot
    }

    pub fn marked<R>(&mut self, mark: Mark, act: impl FnOnce(&mut Self) -> R) -> R {
        if !self.cx.opts.record {
            return act(self);
        }
        let site = self.b.site;
        self.visits.push(Visit { frame: self.fr, from: site, at: self.b.span, callback: false, mark });
        self.b.site = self.visits.len() as u32 - 1;
        let r = act(self);
        self.b.site = site;
        r
    }

    pub fn keep_result(&mut self, place: Place, lay: Lay, mark: Mark) {
        if self.frames[self.fr].homes.is_none() || self.b.dead() {
            return;
        }
        self.marked(mark, |s| {
            let l = LocalId(s.body().locals.len() as u32 + (mark == Mark::Fails) as u32);
            if lay.zero() || lay.lazy() || matches!(place, Place::Known(_)) {
                let slot = s.b.slot(1, 1);
                let one = s.b.iconst(dream_ir::Type::I8, 1);
                return s.store(Addr::slot(slot), one);
            }
            let kept = if lay.ssa {
                Place::Val(s.read(place, lay))
            } else {
                let at = match place {
                    Place::Mem(a) => a,
                    p => {
                        let t = s.temp(lay);
                        s.put(t, p, lay);
                        t
                    }
                };
                Place::Mem(Addr::ptr(s.pointer(at)))
            };
            s.keep(l, sym::NONE, kept, lay);
        });
    }

    pub fn visit(&mut self, frame: usize, callback: bool) -> u32 {
        if !self.cx.opts.record {
            return 0;
        }
        self.visits.push(Visit { frame, from: self.b.site, at: self.b.span, callback, mark: Mark::Body });
        self.visits.len() as u32 - 1
    }

    pub fn record(&mut self) -> Option<Box<Record>> {
        let made = self.b.sites.take()?;
        let inside = self.visits.iter().map(|v| {
            let f = &self.frames[v.frame];
            Inside { def: f.def, args: f.args, frame: f.kept, from: v.from, at: v.at, callback: v.callback, mark: v.mark }
        });
        let inside = inside.collect();
        Some(Box::new(Record { homes: std::mem::take(&mut self.found), inside, made, ..Default::default() }))
    }
}

pub fn scopes(body: &Body) -> Vec<Span> {
    let mut found = vec![Span::NONE; body.locals.len()];
    let end = |e: ExprId| body.exprs[e].span.hi;
    for p in &body.params {
        found[p.0 as usize] = body.value.0.is_some().then(|| body.exprs[body.value.0].span).unwrap_or(Span::NONE);
    }
    for c in body.closures.iter() {
        for p in &c.params {
            let all = body.exprs[c.body].span;
            found[p.local.0 as usize] = all;
            if p.pat.is_some() {
                bound(body, p.pat, all, &mut found);
            }
        }
    }
    for a in &body.arms.raw {
        bound(body, a.pat, Span::new(body.pats[a.pat].span.hi, end(a.body)), &mut found);
    }
    for e in body.exprs.iter() {
        match e.kind {
            ExprKind::Block { stmts, .. } => {
                for s in &body.stmts[stmts] {
                    if let StmtKind::Let { pat, .. } = s.kind {
                        bound(body, pat, Span::new(s.span.hi, e.span.hi), &mut found);
                    }
                }
            }
            ExprKind::For { pat, body: inner, .. } => bound(body, pat, body.exprs[inner].span, &mut found),
            ExprKind::If { cond, then, .. } => conditions(body, cond, end(then), &mut found),
            ExprKind::While { cond, body: inner, .. } => conditions(body, cond, end(inner), &mut found),
            _ => {}
        }
    }
    found
}

fn conditions(body: &Body, e: ExprId, until: u32, found: &mut [Span]) {
    match body.exprs[e].kind {
        ExprKind::Is(x, _, pat) => {
            bound(body, pat, Span::new(body.exprs[e].span.hi, until), found);
            conditions(body, x, until, found);
        }
        ExprKind::Logic(_, a, b) => {
            conditions(body, a, until, found);
            conditions(body, b, until, found);
        }
        _ => {}
    }
}

fn bound(body: &Body, pat: PatId, scope: Span, found: &mut [Span]) {
    match body.pats[pat].kind {
        PatKind::Bind { local, sub } => {
            found[local.0 as usize] = scope;
            if sub.is_some() {
                bound(body, sub, scope, found);
            }
        }
        PatKind::Variant { fields, .. } | PatKind::Struct { fields } => body.field_pats[fields].iter().for_each(|f| bound(body, f.1, scope, found)),
        PatKind::Tuple(l) | PatKind::Or(l) | PatKind::IterSeq { items: l, .. } => body.pat_lists[l].iter().for_each(|p| bound(body, *p, scope, found)),
        PatKind::ErrorCase { pat, .. } => bound(body, pat, scope, found),
        PatKind::Seq { before, rest, has_rest, after } => {
            body.pat_lists[before].iter().chain(&body.pat_lists[after]).for_each(|p| bound(body, *p, scope, found));
            if has_rest && rest.is_some() {
                bound(body, rest, scope, found);
            }
        }
        _ => {}
    }
}
