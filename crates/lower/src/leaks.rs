use crate::call::Operand;
use crate::cx::{Cx, Told};
use crate::fx::*;
use crate::layout::Lay;
use crate::ssa::*;
use crate::turns::Owns;
use dream_base::{Diag, Span};
use dream_ir::{Global, Inst, Mem, Value};
use dream_thir::*;

const TABLE_BYTES: u64 = 8192 * 16 + 16;
const MAKER_WORD: i32 = 161;
const SHARES_WORD: i32 = 162;

#[derive(Clone, Copy)]
pub enum Kept {
    Made { heap: Value, size: Value },
    Other,
}

impl Cx<'_> {
    fn lasts(&self, t: Ty, open: &mut Vec<Ty>) -> Option<Ty> {
        if self.owns(t) == Owns::Nothing || open.contains(&t) || open.len() > 60 {
            return None;
        }
        open.push(t);
        match t.kind() {
            TyKind::Array(x, _) => self.lasts(x, open),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().find_map(|t| self.lasts(*t, open)),
            TyKind::Adt(d, args) => {
                let lang = &self.lang;
                let a = self.p.adts.get(&d)?;
                if d == lang.string || a.linear {
                    return None;
                }
                if [lang.vec, lang.map, lang.deque].contains(&d) || self.p.gives_back.get(&d).is_some() {
                    return args.iter().find_map(|t| self.lasts(*t, open));
                }
                if self.is_a_handle_of_its_own(d, t) {
                    return a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_))).then_some(t);
                }
                a.variants.iter().flat_map(|v| &v.fields).find_map(|f| self.lasts(self.mono(f.ty, args), open))
            }
            _ => None,
        }
    }
}

impl<'a> Cx<'a> {
    pub fn is_a_handle_of_its_own(&self, d: DefId, t: Ty) -> bool {
        d != self.lang.string && self.p.is_trusted(d) && (dream_sema::resolve::is_copy(self.p, t) || self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_)))))
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn tells_leaks(&self) -> bool {
        match self.cx.opts.tells_leaks {
            Told::Nothing => false,
            Told::WhatStays => self.frees_all() && self.current_alloc().and_then(|record| self.cx.allocator(record)).is_some_and(|d| self.cx.p.is_std(d)),
            Told::WhatMayStay => true,
        }
    }
    fn is_of_the_user(&self, d: DefId) -> bool {
        !self.cx.p.is_std(d) || self.cx.p.defs[d].kind == DefKind::Test || self.cx.bodies.body(d).is_some_and(|b| b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Provide { service, .. } if matches!(service.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc))))
    }
    pub fn tell_kept(&mut self, span: Span, what: &str, ty: Ty) {
        if !self.tells_leaks() || self.b.dead() || self.cx.owns(ty) == Owns::Nothing || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        if self.holds_nothing(ty) {
            return;
        }
        let f = &self.frames[self.fr];
        if self.cx.opts.tells_leaks == Told::WhatStays && f.info.raw.as_ref().is_some_and(|r| r.is_freed_by_hand()) {
            return;
        }
        let name = self.cx.p.defs[f.def].name;
        let why = match self.current_alloc() {
            Some(record) if !self.cx.takes_single_values_back(record) => return,
            None if !self.cx.provides_heaps() => return,
            None => format!("`{name}` has no allocator to give it back to: add `needs Alloc`"),
            Some(_) if f.info.yields > 0 => "what a generator holds is not followed".to_string(),
            Some(_) if !f.info.plain => format!("`{name}` uses raw pointers, and what they have seen is not given back by itself: call `free`"),
            Some(_) => "it is not certain here that nobody else has it".to_string(),
        };
        let ty = self.cx.p.ty_str(ty);
        let head = format!("the memory of {what}, a `{ty}`, is not given back to the `Heap` before that ends");
        crate::told::tell(Diag::warning("W0526", span, head).note(why));
    }
    pub fn tell_not_lent(&mut self, call: ExprId, def: DefId) {
        if !self.tells_leaks() || self.b.dead() || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let head = format!("what `{}` drops here is not given back to the `Heap` before that ends", self.cx.p.defs[def].name);
        crate::told::tell(Diag::warning("W0526", self.body().exprs[call].span, head).note("it is not certain that all of it was made with the `Alloc` of this place"));
    }
    fn holds_nothing(&self, ty: Ty) -> bool {
        let TyKind::Opaque(d, args) = ty.kind() else { return false };
        let sig = self.cx.p.sig(d);
        let holds = |t: Ty| self.cx.owns(t) != Owns::Nothing && !self.holds_nothing(t);
        let allocates = sig.needs.iter().any(|n| matches!(n.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc));
        !allocates && !sig.params.iter().any(|p| p.mode == Mode::Move && holds(self.cx.mono(p.ty, args)))
    }
    pub fn tell_kept_temporary(&mut self, e: ExprId, l: Lay) {
        if self.tells_leaks() && self.frames[self.fr].info.lent.contains(e.0 as usize) {
            self.tell_kept(self.body().exprs[e].span, "this value", l.ty);
        }
    }
    pub fn tell_kept_iterator(&mut self, ty: Ty) {
        if !self.tells_leaks() || self.b.dead() || self.holds_nothing(ty) {
            return;
        }
        let is_heap = self.current_alloc().map_or(self.cx.provides_heaps(), |r| self.cx.takes_single_values_back(r));
        let Some(span) = self.maker().filter(|_| is_heap) else { return };
        let head = "what this iterator holds is not given back to the `Heap` before that ends";
        crate::told::tell(Diag::warning("W0526", span, head).note("only a `for` that takes the items one by one where the iterator is made gives them back"));
    }
    pub fn tell_kept_text(&mut self, e: ExprId, scratch: bool) {
        if !self.tells_leaks() || scratch || self.type_of(e) != Ty::STR || !self.frees_all() {
            return;
        }
        let (b, info) = (self.body(), self.frames[self.fr].info);
        let is_let = |s: &Stmt| matches!(s.kind, StmtKind::Let { pat, init, .. } if init == e && matches!(b.pats[pat].kind, PatKind::Bind { local, .. } if info.released.contains(local.0 as usize) || info.lasting.contains(local.0 as usize)));
        if info.loose.contains_key(&e) || info.loose_in_branches.values().any(|x| x.1.contains(&e)) || b.stmts.raw.iter().any(is_let) || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let head = "the memory of this text is not given back to the `Heap` before that ends";
        crate::told::tell(Diag::warning("W0526", b.exprs[e].span, head).note("a `str` does not own what it shows: `.to_string()` makes a `String`, which is given back when it dies"));
    }
    pub fn tell_kept_locals(&mut self, locals: &[LocalId]) {
        if !self.tells_leaks() {
            return;
        }
        let is_test = self.cx.p.defs[self.frames[self.fr].def].kind == DefKind::Test;
        for l in locals {
            let local = &self.body().locals[*l];
            let is_left = matches!(local.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && self.homes_here().as_ref().as_ref().is_none_or(|h| h.is_left(*l));
            if !is_left || !is_test && self.frames[self.fr].info.lasting.contains(l.0 as usize) {
                continue;
            }
            let ty = self.mono(local.ty);
            if self.is_handed_on(*l, ty) {
                continue;
            }
            if !self.may_die(*l) {
                self.tell_kept(local.span, &format!("`{}`", local.name), ty);
            } else if let Some(lasting) = self.cx.lasts(ty, &mut vec![])
                && self.is_of_the_user(self.frames[self.fr].def)
            {
                let (name, whole, part) = (local.name, self.cx.p.ty_str(ty), self.cx.p.ty_str(lasting));
                let head = format!("the memory of `{name}`, a `{whole}`, is not given back to the `Heap` before that ends");
                crate::told::tell(Diag::warning("W0526", local.span, head).note(format!("a `{part}` can be known elsewhere as well and stays until the allocator ends")));
            }
        }
    }
    fn is_freed_by_hand(&self, l: LocalId) -> bool {
        let b = self.body();
        b.exprs.iter().any(|x| match x.kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => {
                let frees = self.cx.p.defs[def].name.as_str() == "free" || self.cx.roles.manages.contains(&def);
                frees && b.args[args].first().is_some_and(|a| crate::scan::root_local(b, a.value) == Some(l))
            }
            ExprKind::Intrinsic { op: Intrinsic::Dispose, args, .. } => b.expr_lists[args].iter().any(|a| crate::scan::root_local(b, *a) == Some(l)),
            _ => false,
        })
    }
    pub fn tell_kept_place(&mut self, e: ExprId, ty: Ty) {
        let place = if let ExprKind::Assign { place, .. } = self.kind(e) { place } else { e };
        if self.tells_leaks() && !crate::scan::root_local(self.body(), place).is_some_and(|l| self.is_freed_by_hand(l)) {
            self.tell_kept(self.body().exprs[e].span, "what is replaced here", ty);
        }
    }
    fn is_handed_on(&self, l: LocalId, ty: Ty) -> bool {
        if self.is_freed_by_hand(l) {
            return true;
        }
        let (b, homes) = (self.body(), self.homes_here());
        let Some(homes) = homes.as_ref() else { return false };
        let def = self.frames[self.fr].def;
        if self.cx.roles.manages.contains(&def) {
            return true;
        }
        if !self.frames[self.fr].info.plain || self.cx.p.frees_by_hand(def) {
            return b.exprs.iter_enumerated().any(|(e, _)| homes.takes_away(e) && crate::scan::root_local(b, e) == Some(l));
        }
        let TyKind::Adt(d, args) = ty.kind() else { return false };
        let Some(adt) = self.cx.p.adts.get(&d).filter(|a| !a.is_enum) else { return false };
        let goes = |i: usize| b.exprs.iter_enumerated().any(|(e, x)| matches!(x.kind, ExprKind::Field(of, k) if k as usize == i && matches!(b.exprs[of].kind, ExprKind::Local(m) if m == l)) && homes.takes_a_part(e));
        let owns = |t: Ty| self.cx.owns(self.cx.mono(t, args)) != Owns::Nothing;
        adt.variants.iter().flat_map(|v| &v.fields).enumerate().all(|(i, f)| !owns(f.ty) || goes(i))
    }
    fn makes_a_handle(&self, def: DefId) -> bool {
        self.cx.p.fns.get(&def).is_some_and(|s| matches!(s.ret.kind(), TyKind::Adt(d, _) if self.cx.p.is_handle(d) && dream_sema::resolve::is_copy(self.cx.p, s.ret)))
    }
    fn maker(&self) -> Option<Span> {
        let (mut at, mut span, mut is_new) = (self.fr, self.b.span, true);
        while !self.is_of_the_user(self.frames[at].def) {
            is_new &= self.cx.is_generator(self.frames[at].def);
            if at == 0 || !is_new {
                return None;
            }
            span = self.frames[at].site;
            at -= 1;
        }
        Some(span)
    }
    pub fn note_maker(&mut self, def: DefId, env: &[EnvNode]) -> Vec<(i32, Value)> {
        let lang = &self.cx.lang;
        let allocates = |s: &Self| env.iter().any(|n| matches!(n.service.kind(), TyKind::Service(d, _) if d == lang.alloc) && !s.cx.is_arena(n.ty));
        if !self.cx.opts.leaks || self.jumping || self.b.dead() || !(allocates(self) || self.is_of_the_heap(def)) {
            return vec![];
        }
        let mut before = vec![];
        if self.cx.p.is_std(def)
            && let Some(span) = self.maker()
        {
            let text = format!("{}\n", self.cx.place_of(span));
            let maker = self.bytes_value(text.as_bytes())[0];
            before.push(self.note(MAKER_WORD, maker));
        }
        if self.makes_a_handle(def) {
            let yes = self.b.iconst(self.b.pointer(), 1);
            before.push(self.note(SHARES_WORD, yes));
        }
        before
    }
    fn note(&mut self, word: i32, v: Value) -> (i32, Value) {
        let before = self.noted(word);
        self.set_noted(word, v);
        (word, before)
    }
    pub fn forget_maker(&mut self, before: Vec<(i32, Value)>) {
        if !self.b.dead() {
            before.into_iter().for_each(|(word, v)| self.set_noted(word, v));
        }
    }
    pub fn maker_word(&mut self) -> Value {
        self.noted(MAKER_WORD)
    }
    pub fn set_maker(&mut self, maker: Value) {
        self.set_noted(MAKER_WORD, maker);
    }
    fn noted(&mut self, word: i32) -> Value {
        let thread = self.b.ins(Inst::ThreadPtr);
        self.b.load(self.b.pointer(), thread, self.b.word_at(word), Mem::natural(self.b.word()))
    }
    fn set_noted(&mut self, word: i32, v: Value) {
        let thread = self.b.ins(Inst::ThreadPtr);
        self.b.store(v, thread, self.b.word_at(word), Mem::natural(self.b.word()));
    }
    fn is_of_the_heap(&self, def: DefId) -> bool {
        let lang = &self.cx.lang;
        [lang.heap_alloc, lang.heap_alloc_zeroed, lang.heap_grow, lang.heap_free, lang.heap_free_spoiled, lang.heap_release].contains(&def)
    }
    fn is_of_the_watcher(&self, def: DefId) -> bool {
        let lang = &self.cx.lang;
        [lang.watch_alloc, lang.watch_alloc_written, lang.watch_grow, lang.watch_grow_written, lang.watch_free].contains(&def)
    }
    fn tell(&mut self, what: DefId, args: &[Value]) {
        let table = self.cx.global(Global { name: "std.leaks.table".into(), zeroed: TABLE_BYTES, align_log2: 4, writable: true, ..Global::default() });
        let table = self.b.ins(Inst::GlobalAddr(table, 0));
        let (word, pointer, unit) = (self.lay(Ty::USIZE), self.lay(Ty::ptr(Ty::USIZE)), self.lay(Ty::UNIT));
        let mut ops = vec![Operand { place: Place::Val(Vals::of(&[table])), lay: pointer, mode: Mode::Read }];
        for v in args {
            let v = if self.b.ty(*v).is_ptr() { self.b.number_of(*v) } else { *v };
            ops.push(Operand { place: Place::Val(Vals::of(&[v])), lay: word, mode: Mode::Read });
        }
        self.call_def(what, &[], ops, unit, None, 0);
    }
    pub fn before_heap(&mut self, def: DefId, ops: &[Operand], env: &[EnvNode]) -> Kept {
        if !self.cx.opts.leaks || self.b.dead() {
            return Kept::Other;
        }
        let (p, lang) = (self.cx.p, self.cx.lang);
        let (direct, watched) = (self.is_of_the_heap(def), self.is_of_the_watcher(def));
        let Some(caller) = self.frames.get(self.fr).map(|f| f.def) else { return Kept::Other };
        let is_inside = p.defs[caller].parent == p.defs[lang.heap_free].parent || caller == lang.heap_free_spoiled || self.is_of_the_watcher(caller);
        if !direct && !watched || is_inside {
            return Kept::Other;
        }
        let (heap, rest) = if direct {
            (ops[0].place.clone(), &ops[1..])
        } else {
            let Some(node) = env.iter().find(|n| self.cx.is_heap(n.ty)) else { return Kept::Other };
            (self.handler_value(*node).0, ops)
        };
        let Place::Mem(heap) = heap else { return Kept::Other };
        let heap = self.pointer(heap);
        let mut given = |i: usize| self.read(rest[i].place.clone(), rest[i].lay)[0];
        if def == lang.heap_release {
            let is_told = self.b.size(std::mem::take(&mut self.ending) as i64);
            self.tell(lang.leaks_ended, &[heap, is_told]);
        } else if [lang.heap_free, lang.heap_free_spoiled, lang.watch_free].contains(&def) {
            let (at, size) = (given(0), given(1));
            self.tell(lang.leaks_freed, &[heap, at, size]);
        } else if [lang.heap_grow, lang.watch_grow, lang.watch_grow_written].contains(&def) {
            let (at, before, size) = (given(0), given(1), given(2));
            self.tell(lang.leaks_freed, &[heap, at, before]);
            return Kept::Made { heap, size };
        } else {
            return Kept::Made { heap, size: given(0) };
        }
        Kept::Other
    }
    pub fn after_heap(&mut self, kept: Kept, made: Place, l: Lay) -> Place {
        let Kept::Made { heap, size } = kept else { return made };
        if self.b.dead() {
            return made;
        }
        let at = self.read(made, l);
        self.tell(self.cx.lang.leaks_made, &[heap, at[0], size]);
        Place::Val(at)
    }
}
