use crate::fx::{Addr, Base, Fx, Place, Visit};
use crate::layout::Lay;
use crate::ssa::Sites;
use dream_base::FxHashMap;
use dream_base::written::base_name;
use dream_base::{Span, Symbol, sym};
use dream_ir::{Block, Slot};
use dream_thir::{Body, DefId, ExprId, ExprKind, LocalId, Mode, PatId, PatKind, StmtKind, Tys};

#[derive(Clone, Debug)]
pub struct Home {
    pub frame: u32,
    pub local: LocalId,
    pub name: Symbol,
    pub lay: Lay,
    pub slot: Slot,
    pub off: i32,
    pub through: Option<i32>,
    pub alive: Option<Slot>,
    pub site: u32,
    pub since: (Block, u32),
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Presence {
    Empty = 0,
    There = 1,
    Moved = 2,
}

#[derive(Clone, Default)]
pub struct Kept {
    pub slots: FxHashMap<LocalId, Slot>,
    alive: FxHashMap<LocalId, Slot>,
    empty: Vec<LocalId>,
}
impl Kept {
    pub fn follows_nothing(&self) -> bool {
        self.alive.is_empty()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    Body,
    Enters,
    Returns,
    Fails,
    LetsGo,
}

#[derive(Default)]
pub struct Record {
    pub homes: Vec<Home>,
    pub inside: Vec<Inside>,
    pub insts: Vec<u32>,
    pub terms: Vec<u32>,
    pub wraps: bool,
    pub(crate) made: Sites,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn keep_home(&mut self, l: LocalId, place: Place, lay: Lay) {
        let name = self.body().locals[l].name;
        if !base_name(name).is_empty() && !lay.lazy() && !lay.zero() {
            self.keep_presence(l);
            if self.b.f.blocks[self.b.cur].insts.is_empty() && !self.b.dead() {
                self.keep_sign();
            }
            self.keep(l, name, place, lay);
        }
    }

    pub fn keeps_empty(&mut self, l: LocalId) {
        if let Some(h) = self.frames[self.fr].homes.as_mut().filter(|h| !h.empty.contains(&l)) {
            h.empty.push(l);
        }
    }

    fn keep_presence(&mut self, l: LocalId) {
        let is_empty = self.frames[self.fr].homes.as_ref().is_some_and(|h| h.empty.contains(&l));
        let may_leave = |s: &Self| !dream_sema::resolve::is_copy(s.cx.p, s.body().locals[l].ty) && (s.homes_here().as_ref().as_ref().is_some_and(|h| h.leaves(l)) || s.body().closures.iter().any(|c| c.captures.iter().any(|c| c.local == l && c.mode == Mode::Move)));
        if !is_empty && !may_leave(self) {
            return;
        }
        if !self.frames[self.fr].homes.as_ref().unwrap().alive.contains_key(&l) {
            let slot = self.b.slot(1, 1);
            self.frames[self.fr].homes.as_mut().unwrap().alive.insert(l, slot);
        }
        self.keep_alive(l, if is_empty { Presence::Empty } else { Presence::There });
    }

    pub fn keep_alive(&mut self, l: LocalId, now: Presence) {
        if let Some(slot) = self.frames[self.fr].homes.as_ref().and_then(|h| h.alive.get(&l).copied())
            && !self.b.dead()
        {
            let now = self.b.iconst(dream_ir::Type::I8, now as i64);
            self.store(Addr::slot(slot), now);
        }
    }

    pub fn keep_written(&mut self, place: ExprId) {
        if self.frames[self.fr].homes.as_ref().is_none_or(|h| h.alive.is_empty()) {
            return;
        }
        let Some(l) = crate::scan::root_local(self.body(), place) else { return };
        let path = self.fields_to(place);
        let is_whole = match self.kind(place) {
            ExprKind::Local(_) => true,
            ExprKind::Field(..) => self.homes_here().as_ref().as_ref().is_some_and(|h| h.leaves(l) && h.parts_of(l).all(|p| p.starts_with(&path))),
            _ => false,
        };
        if is_whole {
            self.keep_alive(l, Presence::There);
        }
    }

    #[inline]
    pub fn keep_taken(&mut self, e: ExprId) {
        if self.frames[self.fr].homes.as_ref().is_some_and(|h| !h.alive.is_empty()) {
            self.keep_what_was_taken(e);
        }
    }
    fn keep_what_was_taken(&mut self, e: ExprId) {
        if self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_away(e) || h.takes_a_part(e))
            && let Some(l) = crate::scan::root_local(self.body(), e)
        {
            self.keep_alive(l, Presence::Moved);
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
            let alive = self.frames[self.fr].homes.as_ref().and_then(|h| h.alive.get(&l).copied());
            let since = (self.b.cur, self.b.f.blocks[self.b.cur].insts.len() as u32);
            self.found.push(Home { frame: self.frames[self.fr].kept, local: l, name, lay, slot, off, through, alive, site: self.b.site, since });
        }
    }

    pub fn home_of(&self, place: Place, lay: Lay) -> Option<Addr> {
        let Place::Vars(v) = place else { return None };
        let first = lay.comps.first()?.off as i32;
        let (slot, off) = self.b.home(v)?;
        let lies_whole = lay.comps.iter().enumerate().all(|(i, c)| self.b.home(v + i as u32) == Some((slot, off - first + c.off as i32)));
        lies_whole.then(|| Addr { off: off - first, ..Addr::slot(slot) })
    }

    fn home_slot(&mut self, l: LocalId, size: u64, align: u32) -> Slot {
        let kept = self.frames[self.fr].homes.as_ref().and_then(|h| h.slots.get(&l).copied());
        if let Some(s) = kept
            && self.b.f.slots[s].size as u64 >= size
        {
            return s;
        }
        let slot = self.b.slot(size, align);
        if let Some(h) = &mut self.frames[self.fr].homes {
            h.slots.insert(l, slot);
        }
        slot
    }

    pub fn marked<R>(&mut self, mark: Mark, act: impl FnOnce(&mut Self) -> R) -> R {
        if !self.cx.opts.record {
            return act(self);
        }
        let site = self.b.site;
        self.visits.push(Visit { frame: self.fr, from: site, at: self.b.span, callback: false, ret: 0, mark });
        self.b.site = self.visits.len() as u32 - 1;
        let r = act(self);
        self.b.site = site;
        r
    }

    pub fn keep_entry(&mut self, before: usize) {
        if self.frames[self.fr].homes.is_none() || self.b.dead() || self.b.f.insts.len() > before {
            return;
        }
        self.marked(Mark::Enters, |s| s.keep_sign());
    }

    fn keep_sign(&mut self) {
        let slot = self.b.slot(1, 1);
        let one = self.b.iconst(dream_ir::Type::I8, 1);
        self.store(Addr::slot(slot), one);
    }

    pub fn keep_result(&mut self, place: Place, lay: Lay, mark: Mark) {
        if self.frames[self.fr].homes.is_none() || self.b.dead() {
            return;
        }
        let (place, lay) = if mark == Mark::Returns && !self.frames[self.fr].ends.is_empty() { self.through(place, lay) } else { (place, lay) };
        self.marked(mark, |s| {
            let l = LocalId(s.body().locals.len() as u32 + (mark == Mark::Fails) as u32);
            if lay.zero() || lay.lazy() || matches!(place, Place::Known(_)) {
                return s.keep_sign();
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

    pub fn keep_failures(&mut self, place: Place, lay: Lay, target: usize) {
        if !self.keeps_homes {
            return;
        }
        let (frame, site, span) = (self.fr, self.b.site, self.b.span);
        let own = self.frames[frame].visit;
        let mut at = own;
        loop {
            let v = self.visits[at as usize];
            if v.mark == Mark::Body {
                if target > v.ret {
                    break;
                }
                if !v.callback || at == own {
                    (self.fr, self.b.site) = (v.frame, at);
                    self.keep_result(place, lay, Mark::Fails);
                }
            }
            if v.from == at {
                break;
            }
            (at, self.b.span) = (v.from, v.at);
        }
        (self.fr, self.b.site, self.b.span) = (frame, site, span);
    }

    pub fn visit(&mut self, frame: usize, callback: bool, ret: usize) -> u32 {
        if !self.cx.opts.record && !self.keeps_homes {
            return 0;
        }
        self.visits.push(Visit { frame, from: self.b.site, at: self.b.span, callback, ret, mark: Mark::Body });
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
