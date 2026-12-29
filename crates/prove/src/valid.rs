use crate::ctx::{Clause, Named};
use crate::ops::{Key, OWN_KEYS, Ops, Proj};
use crate::shared::{Shared, Source};
use crate::term::{Arena, K, Op, T};
use crate::visit::{any_within, children};
use dream_base::{FxHashMap, FxHashSet, Span, Symbol, sym};
use dream_thir::*;
use std::rc::Rc;

#[derive(Clone)]
pub struct Part<'p> {
    pub goal: T,
    pub from: Option<Clause<'p>>,
    pub clause: Span,
    pub of: DefId,
    pub path: Symbol,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct How {
    depth: u32,
    in_math: bool,
    in_body: bool,
    ghost_calls: bool,
    at_run_time: bool,
}
#[derive(Clone)]
struct Seen<R> {
    r: R,
    side: Vec<T>,
    layered: bool,
}
#[derive(Default)]
pub struct Known<'p> {
    clauses: FxHashMap<(DefId, ExprId, Tys, How, Vec<T>), Seen<T>>,
    values: FxHashMap<(T, Ty, Symbol, How), Seen<Vec<Part<'p>>>>,
    reads: FxHashMap<(DefId, ExprId), Option<Rc<[usize]>>>,
    unchanged: FxHashMap<(T, Ty), T>,
    put_together: FxHashMap<T, bool>,
    speaks: FxHashMap<T, bool>,
}
pub struct Definition {
    pub goal: T,
    pub side: Vec<T>,
    pub versions: Vec<(Vec<T>, T)>,
}
#[derive(Default)]
pub struct Folded {
    pub is_off: bool,
    pub is_used: bool,
    is_shut: bool,
    pub is_asked: bool,
    pub stones: Vec<(u32, T)>,
    wholes: FxHashMap<T, T>,
    asked: FxHashMap<T, (T, Ty)>,
    wanted: Option<Ty>,
    leading: FxHashMap<(Ty, Ty), bool>,
    versions: Option<Vec<(Vec<T>, T)>>,
    given: Vec<T>,
}
impl Folded {
    pub fn clear(&mut self) {
        *self = Folded { is_off: self.is_off, ..Folded::default() };
    }
}
impl Known<'_> {
    pub fn clear(&mut self) {
        self.clauses.clear();
        self.values.clear();
        self.unchanged.clear();
        self.put_together.clear();
        self.speaks.clear();
    }
}

fn params_read(b: &Body, e: ExprId) -> Option<Rc<[usize]>> {
    fn walk(b: &Body, e: ExprId, out: &mut Vec<usize>) {
        if let ExprKind::Local(l) = b.exprs[e].kind {
            out.extend(b.params.iter().position(|p| *p == l));
        }
        children(b, e, &mut |x| walk(b, x, out));
    }
    if any_within(b, e, &|x| matches!(b.exprs[x].kind, ExprKind::Closure { .. })) {
        return None;
    }
    let mut out = vec![];
    walk(b, e, &mut out);
    out.sort_unstable();
    out.dedup();
    Some(out.into())
}

impl Shared<'_> {
    pub fn promises(&self, d: DefId) -> Option<DefId> {
        if !self.any_invariant {
            return None;
        }
        self.p.adts.get(&d)?.invariant.filter(|i| self.p.contract(*i).is_none_or(|b| !b.requires.is_empty()))
    }
    pub fn may_carry(&self, types: impl Iterator<Item = Ty>) -> bool {
        self.any_invariant && {
            let has_parts = |t: Ty| !matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Never | TyKind::Str | TyKind::Ptr(_));
            let (mut last, mut news) = (None, vec![]);
            let known = self.carrying.lock();
            for t in types {
                if last.replace(t) == Some(t) || known.nothing.contains(t.0 as usize) || !has_parts(t) {
                    continue;
                }
                if known.something.contains(t.0 as usize) {
                    return true;
                }
                news.push(t);
            }
            drop(known);
            news.into_iter().any(|t| self.may_carry_one(t))
        }
    }
    fn may_carry_one(&self, t: Ty) -> bool {
        let carries_nothing = |t: Ty| self.carrying.lock().nothing.contains(t.0 as usize);
        if carries_nothing(t) {
            return false;
        }
        let mut seen = FxHashSet::default();
        let mut parts = |t: Ty, out: &mut Vec<Ty>| {
            if !carries_nothing(t) {
                self.parts(t, out);
            }
        };
        let does = leads_over(vec![t], &mut parts, |t| matches!(t.kind(), TyKind::Assoc { .. }) || matches!(t.kind(), TyKind::Adt(d, _) if self.promises(d).is_some()), &mut seen);
        let mut known = self.carrying.lock();
        if does {
            known.something.insert(t.0 as usize);
        } else {
            seen.iter().for_each(|t| _ = known.nothing.insert(t.0 as usize));
        }
        does
    }
    pub fn ghost(&self, t: Ty) -> Option<Ty> {
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) => self.ghost(x),
            TyKind::Adt(d, args) if d == self.ids.ghost => Some(args[0]),
            _ => None,
        }
    }
    pub fn holds_ghosts(&self, t: Ty) -> bool {
        self.any_ghost && leads(vec![t], &mut |t, out| self.parts(t, out), |t| self.ghost(t).is_some())
    }
    fn hides_its_parts(&self, d: DefId) -> bool {
        let points = |f: &Field| f.ty.any(&mut |t| matches!(t.kind(), TyKind::Ptr(_)));
        self.p.lang.items.get(&sym::BLANK) == Some(&d) || (self.is_std(d) || self.p.is_trusted(d)) && d != self.ids.vec && self.p.adts.get(&d).is_some_and(|a| a.variants.iter().any(|v| v.fields.iter().any(points)))
    }
    fn parts(&self, t: Ty, out: &mut Vec<Ty>) {
        match t.kind() {
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Slice(x) | TyKind::Array(x, _) => out.push(x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => out.extend(ts),
            TyKind::Adt(d, args) if [self.ids.vec, self.ids.ghost].contains(&d) => out.extend(args),
            TyKind::Adt(d, args) if self.hides_its_parts(d) => {
                let fields = self.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields);
                out.extend(args.iter().copied().chain(fields.map(|f| f.ty.subst(args)).filter(|t| !matches!(t.kind(), TyKind::Ptr(_)))));
            }
            TyKind::Adt(d, args) => out.extend(self.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).map(|f| f.ty.subst(args))),
            _ => {}
        }
    }
}

const MANY: usize = 4096;
const MOST_PARTS_BELOW: usize = 2;
pub const BUT: &str = "valid but";

fn leads(open: Vec<Ty>, parts: &mut dyn FnMut(Ty, &mut Vec<Ty>), to: impl Fn(Ty) -> bool) -> bool {
    leads_over(open, parts, to, &mut FxHashSet::default())
}
fn leads_over(mut open: Vec<Ty>, parts: &mut dyn FnMut(Ty, &mut Vec<Ty>), to: impl Fn(Ty) -> bool, seen: &mut FxHashSet<Ty>) -> bool {
    let many = MANY + open.len();
    while let Some(t) = open.pop() {
        if to(t) || seen.len() > many {
            return true;
        }
        if seen.insert(t) {
            parts(t, &mut open);
        }
    }
    false
}

impl<'p> Ops<'p> {
    pub fn carries(&mut self, t: Ty) -> bool {
        if !self.sh.any_invariant {
            return false;
        }
        if let Some(c) = self.carrying.get(&t) {
            return *c;
        }
        let c = self.leads_to_an_invariant(t);
        self.carrying.insert(t, c);
        c
    }
    fn leads_to_an_invariant(&self, t: Ty) -> bool {
        let sh = self.sh;
        leads(vec![t], &mut |t, out| sh.parts(self.bare(t), out), |t| matches!(self.bare(t).kind(), TyKind::Adt(d, _) if sh.promises(d).is_some()))
    }
    fn is_opaque(&self, d: DefId) -> bool {
        self.sh.hides_its_parts(d) && !((self.memory.on || self.sh.p.is_trusted(d)) && self.home == Some(self.sh.p.module_of(d)))
    }
    fn contains_itself(&mut self, t: Ty) -> bool {
        if let Some(c) = self.recursive.get(&t) {
            return *c;
        }
        let (sh, mut below) = (self.sh, vec![]);
        sh.parts(t, &mut below);
        let same = t.erase_views();
        let c = below.into_iter().any(|x| leads(vec![x], &mut |t, out| sh.parts(self.bare(t), out), |x| self.bare(x).erase_views() == same));
        self.recursive.insert(t, c);
        c
    }

    fn has_many_parts(&mut self, t: Ty) -> bool {
        !self.folded.is_off && self.parts_below(t) > MOST_PARTS_BELOW && self.says_something_of_each(t)
    }
    fn says_something_of_each(&mut self, t: Ty) -> bool {
        if let Some(known) = self.says_of_each.get(&t) {
            return *known;
        }
        let (sh, mut below) = (self.sh, vec![]);
        sh.parts(t, &mut below);
        let is_plain = |d: DefId| {
            let body = sh.promises(d).and_then(|i| sh.p.body(i));
            body.is_none_or(|b| b.requires.iter().all(|c| !any_within(b, *c, &|x| matches!(b.exprs[x].kind, ExprKind::Quant { .. } | ExprKind::Call { .. }))))
        };
        let is = leads(below, &mut |t, out| sh.parts(self.bare(t), out), |t| match self.bare(t).kind() {
            TyKind::Slice(x) | TyKind::Array(x, _) => self.leads_to_an_invariant(x),
            TyKind::Adt(d, args) if d == sh.ids.vec => self.leads_to_an_invariant(args[0]),
            TyKind::Adt(d, _) => !is_plain(d),
            _ => false,
        });
        self.says_of_each.insert(t, is);
        is
    }
    fn parts_below(&mut self, t: Ty) -> usize {
        if let Some(n) = self.counts.get(&t) {
            return *n;
        }
        let (sh, mut below) = (self.sh, vec![]);
        sh.parts(t, &mut below);
        let n = below.into_iter().map(|x| self.count_from_outside(x)).sum();
        self.counts.insert(t, n);
        n
    }
    fn own_count(&self, t: Ty) -> usize {
        match t.kind() {
            TyKind::Adt(d, _) => self.sh.promises(d).and_then(|i| self.sh.p.body(i)).map_or(0, |b| b.requires.len()),
            _ => 0,
        }
    }
    fn count_from_outside(&mut self, t: Ty) -> usize {
        if !self.carries(t) {
            return 0;
        }
        let t = self.bare(t);
        match t.kind() {
            TyKind::Adt(d, _) if self.is_opaque(d) || self.contains_itself(t) => 1,
            TyKind::Adt(d, _) if ![self.sh.ids.vec, self.sh.ids.option, self.sh.ids.result].contains(&d) && self.has_many_parts(t) => 1,
            _ => self.own_count(t) + self.parts_below(t),
        }
    }

    pub fn valid(&mut self, v: T, t: Ty) -> T {
        if !self.carries(t) {
            return Arena::TRUE;
        }
        let mut out = vec![];
        self.valid_parts(v, t, sym::EMPTY, &mut out);
        let all: Vec<T> = out.into_iter().map(|p| p.goal).collect();
        self.ar.and(&all)
    }
    pub fn valid_parts(&mut self, v: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        if !self.carries(t) {
            return;
        }
        let t = self.bare(t);
        let ids = &self.sh.ids;
        if let TyKind::Adt(d, _) = t.kind()
            && ![ids.vec, ids.option, ids.result].contains(&d)
        {
            if self.is_opaque(d) || self.contains_itself(t) {
                return self.valid_as_a_whole(v, t, d, path, out);
            }
            if self.has_many_parts(t) {
                return self.valid_where_it_changed(v, t, d, path, out);
            }
        }
        self.valid_inside(v, t, path, out);
    }
    fn valid_as_a_whole(&mut self, v: T, t: Ty, d: DefId, path: Symbol, out: &mut Vec<Part<'p>>) {
        let goal = self.valid_whole(v, t);
        out.push(Part { goal, from: None, clause: self.sh.p.defs[d].span, of: d, path });
    }
    fn valid_whole(&mut self, v: T, t: Ty) -> T {
        self.layered |= !matches!(t.kind(), TyKind::Slice(_)) && !self.is_looked_at_where_it_changed(t);
        let mut about = vec![v];
        self.numbers_named_by(t, &mut about);
        let whole = self.app(Key::Prim("valid", t.erase_views()), &about, K::BOOL);
        if self.folded.versions.is_some() && self.is_a_version(v) {
            let given = self.folded.given.clone();
            self.folded.versions.as_mut().unwrap().push((given, whole));
        }
        whole
    }
    fn valid_where_it_changed(&mut self, v: T, t: Ty, d: DefId, path: Symbol, out: &mut Vec<Part<'p>>) {
        self.folded.is_used = true;
        let v = self.unchanged(v, t);
        match self.ar.op(v) {
            Op::Upd => self.valid_after_a_change(v, t, d, path, out),
            Op::Mk => self.valid_inside(v, t, path, out),
            _ => self.valid_as_a_whole(v, t, d, path, out),
        }
    }
    fn valid_after_a_change(&mut self, v: T, t: Ty, d: DefId, path: Symbol, out: &mut Vec<Part<'p>>) {
        let (mut base, mut changed) = (v, vec![]);
        while self.ar.op(base) == Op::Upd {
            changed.push(self.ar.payload(base) as u32);
            base = self.ar.arg(base, 0);
        }
        changed.sort_unstable();
        changed.dedup();
        self.valid_in(v, t, &changed, true, path, out);
        let whole = self.valid_whole(base, t);
        let but: Vec<T> = changed.iter().map(|i| self.ar.int(*i as i128)).collect();
        let others = self.valid_but(base, t, &but);
        out.push(Part { goal: others, from: None, clause: self.sh.p.defs[d].span, of: d, path });
        let mut before = vec![];
        self.valid_in(base, t, &changed, true, path, &mut before);
        let known: Vec<T> = before.into_iter().map(|p| p.goal).chain([others]).collect();
        let known = self.ar.and(&known);
        let known = self.ar.implies(whole, known);
        self.fact(known);
    }
    fn valid_in(&mut self, v: T, t: Ty, fields: &[u32], is_in: bool, path: Symbol, out: &mut Vec<Part<'p>>) {
        let mut own = vec![];
        self.own_parts(v, t, path, &mut own);
        let clauses = self.clauses_that_read(t, fields);
        out.extend(own.into_iter().zip(clauses).filter(|x| x.1 == is_in).map(|x| x.0));
        self.valid_fields(v, t, |i| fields.contains(&i) == is_in, path, out);
    }
    fn valid_fields(&mut self, v: T, t: Ty, is_wanted: impl Fn(u32) -> bool, path: Symbol, out: &mut Vec<Part<'p>>) {
        for i in (0..self.field_count(t, 0) as u32).filter(|i| is_wanted(*i)) {
            let ft = self.field_ty(t, 0, i);
            if self.carries(ft) {
                let p = self.field_proj(t, 0, i);
                let x = self.get(v, p);
                self.valid_parts(x, ft, path, out);
            }
        }
    }
    fn clauses_that_read(&mut self, t: Ty, fields: &[u32]) -> Vec<bool> {
        let TyKind::Adt(d, _) = t.kind() else { return vec![] };
        let Some(def) = self.sh.promises(d) else { return vec![] };
        let Some(body) = self.sh.p.body(def) else { return vec![] };
        let reads = |c: &ExprId| {
            let reads = self.known.reads.entry((def, *c)).or_insert_with(|| params_read(body, *c));
            reads.as_ref().is_none_or(|reads| reads.iter().any(|r| *r == 0 || fields.contains(&(*r as u32 - 1))))
        };
        body.requires.iter().map(reads).collect()
    }
    fn valid_but(&mut self, v: T, t: Ty, but: &[T]) -> T {
        let mut about = vec![v];
        self.numbers_named_by(t, &mut about);
        about.extend(but);
        self.app(Key::Prim(BUT, t.erase_views()), &about, K::BOOL)
    }
    pub fn but_unfolded(&mut self, app: T, t: Ty) -> Option<T> {
        let v = self.ar.arg(app, 0);
        let mut about = vec![v];
        self.numbers_named_by(t, &mut about);
        let but = self.ar.args(app)[about.len()..].to_vec();
        let mut out = vec![];
        match t.kind() {
            TyKind::Slice(x) => {
                let n = self.ar.seq_len(v);
                self.each_is_valid(v, n, x, sym::EMPTY, &but, &mut out);
            }
            _ => {
                let but: Vec<u32> = but.iter().filter_map(|i| Some(self.ar.as_int(*i)? as u32)).collect();
                self.valid_in(v, t, &but, false, sym::EMPTY, &mut out);
            }
        }
        let all: Vec<T> = out.into_iter().map(|p| p.goal).collect();
        Some(self.ar.and(&all))
    }
    fn is_a_version(&mut self, v: T) -> bool {
        self.ar.op(v) == Op::Ite && self.is_put_together(v)
    }
    pub fn is_put_together(&mut self, v: T) -> bool {
        if let Some(is) = self.known.put_together.get(&v) {
            return *is;
        }
        let is = match self.ar.op(v) {
            Op::Upd | Op::Mk | Op::Store => true,
            Op::Ite => [1, 2].into_iter().any(|i| self.is_put_together(self.ar.arg(v, i))),
            _ => false,
        };
        self.known.put_together.insert(v, is);
        is
    }
    pub fn speaks_of_a_version(&mut self, f: T) -> bool {
        if let Some(known) = self.known.speaks.get(&f) {
            return *known;
        }
        let is = matches!(self.ar.op(f), Op::Upd | Op::Store) || (0..self.ar.args(f).len()).any(|i| self.speaks_of_a_version(self.ar.arg(f, i)));
        self.known.speaks.insert(f, is);
        is
    }
    pub fn lay_a_stone(&mut self, v: T, t: Ty, node: u32) {
        if !self.is_looked_at_where_it_changed(t) || !matches!(self.bare(t).kind(), TyKind::Adt(..)) {
            return;
        }
        let t = self.bare(t);
        let v = self.unchanged(v, t);
        if self.is_a_version(v) {
            let whole = self.valid_whole(v, t);
            self.folded.stones.push((node, whole));
        }
    }
    pub fn is_whole_or(&mut self, whole: T, v: T, t: Ty, part: T) -> T {
        let goal = if self.ar.op(whole) == Op::App { self.ar.or(&[whole, part]) } else { part };
        if self.folded.is_used && (goal != part || self.ar.op(whole) == Op::And) {
            let t = self.bare(t).erase_views();
            self.folded.asked.insert(whole, (v, t));
            self.folded.wholes.insert(goal, whole);
        }
        goal
    }
    pub fn whole_of(&self, goal: T) -> Option<T> {
        self.folded.wholes.get(&goal).copied()
    }
    pub fn is_folded_here(&self) -> bool {
        self.folded.is_used && self.folded.is_asked
    }
    pub fn keeps_shut(&mut self, all: bool) {
        self.folded.is_shut = all;
    }
    pub fn wants_only(&mut self, not_goal: Option<T>) {
        let goal = not_goal.filter(|g| self.ar.op(*g) == Op::Not).map(|g| self.ar.arg(g, 0));
        self.folded.wanted = goal.and_then(|g| self.folded.asked.get(&g)).map(|x| x.1);
    }
    pub fn links_to(&mut self, whole: T, facts: &[T]) -> Vec<T> {
        let Some((v, t)) = self.folded.asked.get(&whole).copied() else { return vec![] };
        let known = self.valid_among(facts);
        let mut links = vec![];
        let reaches = self.links_down(v, &known, Some((whole, t)), &mut links);
        if reaches.is_some() { links } else { vec![] }
    }
    pub fn links_within(&mut self, goal: T, facts: &[T]) -> Vec<T> {
        let known = self.valid_among(facts);
        let (mut links, mut seen, mut work) = (vec![], FxHashSet::default(), vec![goal]);
        while let Some(x) = work.pop() {
            if !seen.insert(x) || self.ar.op(x) == Op::Forall {
                continue;
            }
            if let Op::Fld | Op::Sel = self.ar.op(x) {
                let _ = self.links_down(x, &known, None, &mut links);
            }
            work.extend_from_slice(self.ar.args(x));
        }
        links.sort_unstable();
        links.dedup();
        links
    }
    fn valid_among(&self, facts: &[T]) -> Vec<(T, T, Ty)> {
        facts.iter().flat_map(|f| if self.ar.op(*f) == Op::And { self.ar.args(*f) } else { std::slice::from_ref(f) }).filter_map(|f| self.valid_of(*f).map(|(y, t)| (*f, y, t))).collect()
    }
    fn links_down(&mut self, to: T, known: &[(T, T, Ty)], wanted: Option<(T, Ty)>, links: &mut Vec<T>) -> Option<()> {
        let mut path = vec![to];
        while let Op::Fld | Op::Sel = self.ar.op(path[path.len() - 1]) {
            path.push(self.ar.arg(path[path.len() - 1], 0));
        }
        let (end, from, of) = known.iter().filter_map(|(f, y, t)| Some((path.iter().position(|x| x == y)?, *f, *t))).filter(|x| x.0 > 0).min_by_key(|x| x.0)?;
        let before = std::mem::take(&mut self.side);
        let reaches = self.links_along(&path[..=end], from, of, wanted, links);
        self.side = before;
        reaches
    }
    fn links_along(&mut self, path: &[T], from: T, of: Ty, wanted: Option<(T, Ty)>, links: &mut Vec<T>) -> Option<()> {
        let (mut holds, mut at) = (from, self.bare(of));
        for (x, below) in path.iter().zip(&path[1..]).rev() {
            match at.kind() {
                TyKind::Slice(each) | TyKind::Array(each, _) if self.ar.op(*x) == Op::Sel => {
                    let (n, i, zero) = (self.length(*below, at, false), self.ar.arg(*x, 1), self.ar.int(0));
                    let within = [holds, self.ar.le(zero, i), self.ar.lt(i, n)];
                    holds = self.ar.and(&within);
                    at = self.bare(each);
                }
                TyKind::Adt(d, args) if d == self.sh.ids.vec && *x == self.seq_of(*below, at) => at = Ty::slice(args[0]),
                TyKind::Adt(d, _) if d == self.sh.ids.vec || self.is_opaque(d) => return None,
                TyKind::Adt(..) | TyKind::Tuple(_) if self.ar.op(*x) == Op::Fld => {
                    let place = self.ar.payload(*x);
                    let (variant, i, n) = ((place >> 32) as u32, place as u32, self.variants(at));
                    if n > 1 {
                        let (tag, k) = (self.ar.tag(*below, n), self.ar.int(variant as i128));
                        let here = self.ar.eq(tag, k);
                        holds = self.ar.and(&[holds, here]);
                    }
                    at = self.bare(self.field_ty(at, variant, i));
                }
                _ => return None,
            }
            if !self.carries(at) {
                return None;
            }
            let goal = match wanted.filter(|_| *x == path[0]) {
                Some((_, t)) if at.erase_views() != t => return None,
                Some((whole, _)) => whole,
                None => self.valid(*x, at),
            };
            if wanted.is_none() || *x == path[0] || self.valid_of(goal).is_some() {
                links.push(self.ar.implies(holds, goal));
                holds = goal;
            }
        }
        Some(())
    }
    pub fn is_kept_shut(&mut self, t: Ty) -> bool {
        if self.folded.is_shut && (matches!(t.kind(), TyKind::Slice(_)) || self.is_looked_at_where_it_changed(t)) {
            return true;
        }
        let Some(wanted) = self.folded.wanted else { return false };
        if let Some(known) = self.folded.leading.get(&(t, wanted)) {
            return !known;
        }
        let (sh, mut below) = (self.sh, vec![]);
        sh.parts(t, &mut below);
        let is = leads(below, &mut |t, out| sh.parts(self.bare(t), out), |x| self.bare(x).erase_views() == wanted);
        self.folded.leading.insert((t, wanted), is);
        !is
    }
    fn valid_of(&self, app: T) -> Option<(T, Ty)> {
        if self.ar.op(app) != Op::App {
            return None;
        }
        match self.keys.get((self.ar.payload(app) as usize).checked_sub(OWN_KEYS)?)? {
            Key::Prim("valid", t) => Some((self.ar.arg(app, 0), *t)),
            _ => None,
        }
    }
    pub fn defined(&mut self, app: T) -> Option<Definition> {
        let (v, t) = self.valid_of(app)?;
        if !self.is_a_version(v) {
            return None;
        }
        let before = std::mem::take(&mut self.side);
        self.folded.versions = Some(vec![]);
        let goal = self.valid_on_both_sides(v, t);
        let versions = self.folded.versions.take().unwrap_or_default();
        let side = std::mem::replace(&mut self.side, before);
        Some(Definition { goal, side, versions })
    }
    pub fn opened(&mut self, app: T) -> T {
        let Some((v, t)) = self.valid_of(app) else { return Arena::TRUE };
        let before = std::mem::take(&mut self.side);
        let inside = self.valid_unfolded(v, t);
        self.side = before;
        inside.map_or(Arena::TRUE, |x| self.ar.iff(app, x))
    }
    fn valid_on_both_sides(&mut self, v: T, t: Ty) -> T {
        let [c, a, b] = [0, 1, 2].map(|i| self.ar.arg(v, i));
        let other = self.ar.not(c);
        let mut goals = vec![];
        for (given, side) in [(c, a), (other, b)] {
            let mut out = vec![];
            self.folded.given.push(given);
            match t.kind() {
                TyKind::Slice(x) => {
                    let n = self.ar.seq_len(side);
                    self.valid_elements(side, n, x, sym::EMPTY, &mut out);
                }
                _ => self.valid_parts(side, t, sym::EMPTY, &mut out),
            }
            self.folded.given.pop();
            self.only_if(given, &mut out);
            goals.extend(out.into_iter().map(|p| p.goal));
        }
        self.ar.and(&goals)
    }
    fn unchanged(&mut self, v: T, t: Ty) -> T {
        if !matches!(self.ar.op(v), Op::Ite | Op::Upd | Op::Store | Op::Sel) {
            return v;
        }
        if let Some(known) = self.known.unchanged.get(&(v, t)) {
            return *known;
        }
        let r = self.unchanged_afresh(v, t);
        self.known.unchanged.insert((v, t), r);
        r
    }
    fn unchanged_afresh(&mut self, v: T, t: Ty) -> T {
        let element = |o: &mut Self| match t.kind() {
            TyKind::Slice(x) | TyKind::Array(x, _) => Some(o.bare(x)),
            _ => None,
        };
        match self.ar.op(v) {
            Op::Ite => {
                let [c, a, b] = [0, 1, 2].map(|i| self.ar.arg(v, i));
                let (a, b) = (self.unchanged(a, t), self.unchanged(b, t));
                self.ar.ite(c, a, b)
            }
            Op::Upd => {
                let (y, x, i) = (self.ar.arg(v, 0), self.ar.arg(v, 1), self.ar.payload(v) as u32);
                let is_same = match t.kind() {
                    TyKind::Adt(d, args) if d == self.sh.ids.vec => i > 0 || {
                        let (s, all) = (self.seq_of(y, t), Ty::slice(self.bare(args[0])));
                        self.unchanged(x, all) == self.unchanged(s, all)
                    },
                    TyKind::Adt(d, _) if self.is_opaque(d) => false,
                    TyKind::Adt(..) if !self.is_read_by_an_invariant(t, i as usize) => {
                        let ft = self.field_ty(t, 0, i);
                        !self.carries(ft) || {
                            let (k, ft) = (self.kind(ft), self.bare(ft));
                            let old = self.ar.fld(0, i, y, k);
                            self.unchanged(x, ft) == self.unchanged(old, ft)
                        }
                    }
                    _ => false,
                };
                if is_same { self.unchanged(y, t) } else { v }
            }
            Op::Store => {
                let [s, i, x] = [0, 1, 2].map(|i| self.ar.arg(v, i));
                let Some(each) = element(self) else { return v };
                let old = self.ar.sel(s, i);
                if self.unchanged(x, each) == self.unchanged(old, each) { self.unchanged(s, t) } else { v }
            }
            Op::Sel => {
                let (s, i) = (self.ar.arg(v, 0), self.ar.arg(v, 1));
                let below = self.unchanged(s, Ty::slice(t));
                if below == s {
                    return v;
                }
                let x = self.ar.sel(below, i);
                self.unchanged(x, t)
            }
            _ => v,
        }
    }
    fn is_read_by_an_invariant(&mut self, t: Ty, field: usize) -> bool {
        self.clauses_that_read(t, &[field as u32]).contains(&true)
    }
    fn numbers_named_by(&mut self, t: Ty, out: &mut Vec<T>) {
        if !t.has(flags::PARAM) {
            return;
        }
        let mut numbers = vec![];
        t.any(&mut |x| {
            match x.kind() {
                TyKind::Adt(d, args) => {
                    let params = self.sh.p.adts.get(&d).into_iter().flat_map(|a| &a.generics.params);
                    numbers.extend(params.zip(args).filter_map(|(g, x)| Some((*x, g.kind.constant()?))));
                }
                TyKind::Array(_, n) => numbers.push((n, Ty::new(TyKind::Int(IntTy::Usize)))),
                _ => {}
            }
            false
        });
        for (n, ty) in numbers.into_iter().filter(|n| matches!(n.0.kind(), TyKind::Param(..))) {
            let n = self.const_param(n, ty);
            if !out.contains(&n) {
                out.push(n);
            }
        }
    }
    pub fn owed(&mut self, v: T, t: Ty, path: Symbol) -> Vec<Part<'p>> {
        let mut out = vec![];
        if self.carries(t) {
            let t = self.bare(t);
            let v = if self.is_looked_at_where_it_changed(t) { self.unchanged(v, t) } else { v };
            match t.kind() {
                TyKind::Adt(d, _) if self.is_opaque(d) => self.valid_parts(v, t, path, &mut out),
                _ => self.valid_inside(v, t, path, &mut out),
            }
        }
        out
    }
    pub fn valid_unfolded(&mut self, v: T, t: Ty) -> Option<T> {
        match t.kind() {
            TyKind::Slice(x) => {
                let (mut out, n) = (vec![], self.ar.seq_len(v));
                let each = Symbol::intern("[i]");
                self.each_is_valid(v, n, x, each, &[], &mut out);
                let all: Vec<T> = out.into_iter().map(|p| p.goal).collect();
                Some(self.ar.and(&all))
            }
            TyKind::Adt(d, _) if !self.is_opaque(d) => {
                let mut out = vec![];
                self.valid_inside(v, t, sym::EMPTY, &mut out);
                let all: Vec<T> = out.into_iter().map(|p| p.goal).collect();
                Some(self.ar.and(&all))
            }
            _ => None,
        }
    }
    fn once<R: Clone, Q: std::hash::Hash + Eq>(&mut self, of: for<'a> fn(&'a mut Known<'p>) -> &'a mut FxHashMap<Q, Seen<R>>, key: impl FnOnce(How) -> Q, terms: impl Fn(&R) -> Vec<T>, f: impl FnOnce(&mut Self) -> R) -> R {
        if self.memory.on || !self.bound.is_empty() || self.watch.is_some() || self.folded.versions.is_some() {
            return f(self);
        }
        let key = key(How { depth: self.depth, in_math: self.in_math, in_body: self.in_body, ghost_calls: self.ghost_calls, at_run_time: self.at_run_time });
        if let Some(seen) = of(&mut self.known).get(&key) {
            let Seen { r, side, layered } = seen.clone();
            self.side.extend(side);
            self.layered |= layered;
            return r;
        }
        let (terms_before, facts_before, layered) = (self.ar.len(), self.side.len(), std::mem::take(&mut self.layered));
        let r = f(self);
        let side = self.side[facts_before..].to_vec();
        let told = [terms(&r), side.clone()].concat();
        if !self.holds_an_unknown(told, terms_before) {
            let seen = Seen { r: r.clone(), side, layered: self.layered };
            of(&mut self.known).insert(key, seen);
        }
        self.layered |= layered;
        r
    }
    fn holds_an_unknown(&self, mut open: Vec<T>, since: usize) -> bool {
        let mut seen = FxHashSet::default();
        while let Some(t) = open.pop() {
            if (t.0 as usize) < since || !seen.insert(t) {
                continue;
            }
            if self.ar.op(t) == Op::Sym || self.is_unknown(t) {
                return true;
            }
            open.extend_from_slice(self.ar.args(t));
        }
        false
    }
    fn valid_inside(&mut self, v: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        let parts = self.once(
            |k| &mut k.values,
            |how| (v, t, path, how),
            |parts| parts.iter().map(|p| p.goal).collect(),
            |o| {
                let mut out = vec![];
                o.valid_afresh(v, t, path, &mut out);
                out
            },
        );
        out.extend(parts);
    }
    fn valid_afresh(&mut self, v: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        match t.kind() {
            TyKind::Slice(x) | TyKind::Array(x, _) => {
                let n = self.length(v, t, false);
                self.valid_elements(v, n, x, path, out);
            }
            TyKind::Tuple(ts) => {
                for (i, x) in ts.iter().enumerate() {
                    let k = self.kind(*x);
                    let f = self.get(v, Proj::Field { i: i as u32, k });
                    self.valid_parts(f, *x, inner(path, &i.to_string()), out);
                }
            }
            TyKind::ErrorSet(ts) => {
                for x in ts {
                    let (k, from) = (self.kind(*x), out.len());
                    let e = self.app(Key::Prim("error", *x), &[v], k);
                    self.valid_parts(e, *x, path, out);
                    if ts.len() > 1 {
                        let here = self.app(Key::Prim("is error", *x), &[v], K::BOOL);
                        self.only_if(here, &mut out[from..]);
                    }
                }
            }
            TyKind::Adt(d, args) if d == self.sh.ids.vec => {
                let s = self.seq_of(v, t);
                let n = self.ar.seq_len(s);
                self.valid_elements(s, n, args[0], path, out);
            }
            TyKind::Adt(d, args) if d == self.sh.ids.ghost => self.valid_parts(v, args[0], path, out),
            TyKind::Adt(d, _) => {
                self.own_parts(v, t, path, out);
                let Some(adt) = self.sh.p.adts.get(&d) else { return };
                let n = adt.variants.len() as u32;
                for (at, variant) in adt.variants.iter().enumerate() {
                    let from = out.len();
                    for (i, field) in variant.fields.iter().enumerate() {
                        let ft = self.field_ty(t, at as u32, i as u32);
                        if self.carries(ft) {
                            let p = self.field_proj(t, at as u32, i as u32);
                            let x = self.get(v, p);
                            self.valid_parts(x, ft, inner(path, field.name.as_str()), out);
                        }
                    }
                    if n > 1 && out.len() > from {
                        let (tag, k) = (self.ar.tag(v, n), self.ar.int(at as i128));
                        let here = self.ar.eq(tag, k);
                        self.only_if(here, &mut out[from..]);
                    }
                }
            }
            _ => {}
        }
    }
    fn where_it_stands(&self, t: Ty) -> (Span, DefId) {
        match self.bare(t).kind() {
            TyKind::Adt(d, args) if [self.sh.ids.vec, self.sh.ids.option, self.sh.ids.result].contains(&d) => self.where_it_stands(args[0]),
            TyKind::Adt(d, _) => (self.sh.p.defs[d].span, d),
            _ => (Span::default(), DefId::NONE),
        }
    }
    fn not_the_same(&mut self, a: T, b: T) -> T {
        let same = self.ar.eq(a, b);
        self.ar.not(same)
    }
    fn is_looked_at_where_it_changed(&mut self, t: Ty) -> bool {
        let t = self.bare(t);
        let ids = &self.sh.ids;
        match t.kind() {
            TyKind::Adt(d, args) if [ids.vec, ids.option, ids.result].contains(&d) => args.iter().any(|x| self.is_looked_at_where_it_changed(*x)),
            TyKind::Adt(d, _) => !self.is_opaque(d) && !self.contains_itself(t) && self.has_many_parts(t),
            _ => false,
        }
    }
    fn only_if(&mut self, given: T, parts: &mut [Part<'p>]) {
        for p in parts {
            p.goal = self.ar.implies(given, p.goal);
            p.from.iter_mut().for_each(|c| c.given.push(given));
        }
    }
    fn valid_elements(&mut self, s: T, n: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        let each = Symbol::intern(&format!("{}[i]", path.as_str()));
        if self.is_looked_at_where_it_changed(t) {
            let s = self.unchanged(s, Ty::slice(self.bare(t)));
            return self.valid_elements_but(s, n, t, each, &[], out);
        }
        self.each_is_valid(s, n, t, each, &[], out);
    }
    fn valid_elements_but(&mut self, s: T, n: T, t: Ty, each: Symbol, others: &[T], out: &mut Vec<Part<'p>>) {
        match self.ar.op(s) {
            Op::Ite if others.is_empty() && self.is_a_version(s) => {
                let goal = self.valid_whole(s, Ty::slice(t));
                let (clause, of) = self.where_it_stands(t);
                out.push(Part { goal, from: None, clause, of, path: each });
            }
            Op::Store => {
                let [below, at, x] = [0, 1, 2].map(|i| self.ar.arg(s, i));
                let zero = self.ar.int(0);
                let mut here = vec![self.ar.le(zero, at), self.ar.lt(at, n)];
                here.extend(others.iter().map(|other| self.not_the_same(at, *other)));
                let (here, from) = (self.ar.and(&here), out.len());
                self.folded.given.push(here);
                self.valid_parts(x, t, each, out);
                self.folded.given.pop();
                self.only_if(here, &mut out[from..]);
                let others = [others, &[at]].concat();
                if self.is_a_version(below) {
                    let all = Ty::slice(self.bare(t));
                    let whole = self.valid_whole(below, all);
                    let goal = self.valid_but(below, all, &others);
                    let old = self.ar.sel(below, at);
                    let known = self.valid(old, t);
                    let known = self.ar.implies(here, known);
                    let known = self.ar.and(&[goal, known]);
                    let known = self.ar.implies(whole, known);
                    self.fact(known);
                    let (clause, of) = self.where_it_stands(t);
                    out.push(Part { goal, from: None, clause, of, path: each });
                } else {
                    self.valid_elements_but(below, n, t, each, &others, out);
                }
            }
            _ => self.each_is_valid(s, n, t, each, others, out),
        }
    }
    fn each_is_valid(&mut self, s: T, n: T, t: Ty, each: Symbol, others: &[T], out: &mut Vec<Part<'p>>) {
        let i = self.ar.sym(K::MATH, Symbol::intern("i"));
        self.bound.push(i);
        let (x, from) = (self.ar.sel(s, i), out.len());
        self.valid_parts(x, t, each, out);
        self.bound.pop();
        let zero = self.ar.int(0);
        let mut within = vec![self.ar.le(zero, i), self.ar.lt(i, n)];
        within.extend(others.iter().map(|other| self.not_the_same(i, *other)));
        let within = self.ar.and(&within);
        for p in &mut out[from..] {
            let q = self.ar.implies(within, p.goal);
            p.goal = self.quantify(&[i], q);
            if let Some(c) = &mut p.from {
                c.given.push(within);
                c.each.push(i);
            }
        }
    }
    pub fn own_parts(&mut self, v: T, t: Ty, path: Symbol, out: &mut Vec<Part<'p>>) {
        let TyKind::Adt(d, args) = t.kind() else { return };
        let Some(def) = self.sh.promises(d) else { return };
        let Some(body) = self.sh.p.body(def) else { return };
        if !self.orders_are_kept(&self.sh.p.adts[&d].generics.bounds, args) {
            let names = |i: &u32| args.iter().any(|t| t.any(&mut |x| matches!(x.kind(), TyKind::Param(j, _) if j == *i)));
            self.partly_lawless |= !self.lawless.iter().all(names);
            return;
        }
        let mut vals = vec![v];
        for i in 0..self.field_count(t, 0) {
            let p = self.field_proj(t, 0, i);
            vals.push(self.get(v, p));
        }
        let mut fr = self.frame(&Source { def, body, targs: args, requires: false, skip: 0, own_words: false }, &vals);
        let whole = Rc::new(fr.clone());
        for c in &body.requires {
            let reads = self.known.reads.entry((def, *c)).or_insert_with(|| params_read(body, *c)).clone();
            let read = match reads {
                Some(reads) => reads.iter().map(|i| vals[*i]).collect(),
                None => vals.clone(),
            };
            let goal = self.once(|k| &mut k.clauses, |how| (def, *c, args, how, read), |goal| vec![*goal], |o| o.unasked(|o| o.eval(&mut fr, *c)));
            out.push(Part { goal, from: Some(Clause::of(&whole, *c, Named::Value(path))), clause: body.exprs[*c].span, of: d, path });
        }
    }
}

fn inner(path: Symbol, step: &str) -> Symbol {
    Symbol::intern(&format!("{}.{step}", path.as_str()))
}
