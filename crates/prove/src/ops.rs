use crate::shared::{FnInfo, Shared, Source};
use crate::smt::{Opened, Unfold};
use crate::term::{Arena, K, Kind, Op, Sort, T, int_bounds};
use dream_base::{FxHashMap, FxHashSet, Span, Symbol, sym};
use dream_sema::resolve;
use dream_thir::*;
use std::sync::Arc;

#[derive(Clone, Copy)]
pub struct LeftOut {
    pub node: u32,
    pub at: Span,
    pub def: DefId,
    pub targs: Tys,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    Fn(DefId, Tys),
    Ran(DefId, Tys),
    Prim(&'static str, Ty),
    Behind(Ty),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Proj {
    Field { i: u32, k: K },
    Part { of: Ty, variant: u32, i: u32, k: K },
    VecSeq(K),
    VecLen(K),
    VecRep(u32, K),
    Index(T),
    Sub(T, T),
    Somewhere(K),
    Behind(Ty, Ty),
}
#[derive(Clone, PartialEq, Debug)]
pub struct Place {
    pub root: LocalId,
    pub proj: Vec<Proj>,
}
impl Place {
    pub fn then(&self, p: Proj) -> Place {
        let mut r = self.clone();
        r.proj.push(p);
        r
    }
}

#[derive(Clone)]
pub struct Frame<'p> {
    pub def: DefId,
    pub body: &'p Body,
    pub targs: Tys,
    pub env: Vec<T>,
    pub old: Vec<T>,
    pub in_old: bool,
    pub math: bool,
    pub alias: FxHashMap<LocalId, Place>,
    pub log: Vec<(LocalId, T)>,
    pub lent_out: Vec<(Place, Ty)>,
    pub by_index_alone: Vec<LocalId>,
    pub chosen: Vec<PatId>,
}
const MOST_LAYERS: usize = 7;

impl<'p> Frame<'p> {
    pub fn now(&self) -> Frame<'p> {
        let Frame { ref env, ref old, ref alias, ref lent_out, ref by_index_alone, .. } = *self;
        Frame { env: env.clone(), old: old.clone(), alias: alias.clone(), lent_out: lent_out.clone(), by_index_alone: by_index_alone.clone(), log: vec![], math: true, chosen: vec![], ..*self }
    }
    pub fn new(def: DefId, body: &'p Body, targs: Tys) -> Frame<'p> {
        Frame { def, body, targs, env: vec![T::NONE; body.locals.len()], old: vec![], in_old: false, math: true, alias: FxHashMap::default(), log: vec![], lent_out: vec![], by_index_alone: vec![], chosen: vec![] }
    }
    pub fn knows_elements(&self, e: ExprId) -> bool {
        matches!(self.body.exprs[e].kind, ExprKind::Local(l) if self.by_index_alone.contains(&l))
    }
    pub fn subst(&self, t: Ty) -> Ty {
        if self.targs.is_empty() { t } else { t.subst(self.targs) }
    }
    pub fn ty(&self, e: ExprId) -> Ty {
        self.subst(self.body.exprs[e].ty)
    }
    pub fn local_ty(&self, l: LocalId) -> Ty {
        self.subst(self.body.locals[l].ty)
    }
    pub fn set(&mut self, l: LocalId, v: T) {
        let slot = &mut self.env[l.0 as usize];
        self.log.push((l, *slot));
        *slot = v;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Need {
    InBounds,
    NoOverflow,
    Nonzero,
    ShiftOk,
    BetweenChars,
    Ends,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lack {
    Of(Need),
    Result(DefId),
    Requires(DefId, Span),
}
#[derive(Clone, Copy, Debug)]
pub struct Gap {
    pub at: ExprId,
    pub lack: Lack,
    pub cond: T,
}

pub struct Ops<'p> {
    pub sh: &'p Shared<'p>,
    pub ar: Arena,
    pub bounds: Vec<Bound>,
    pub home: Option<DefId>,
    kinds: FxHashMap<Ty, K>,
    orders: FxHashMap<(Ty, bool), Option<bool>>,
    pub carrying: FxHashMap<Ty, bool>,
    pub recursive: FxHashMap<Ty, bool>,
    pub counts: FxHashMap<Ty, usize>,
    pub says_of_each: FxHashMap<Ty, bool>,
    pub keys: Vec<Key>,
    key_ids: FxHashMap<Key, u32>,
    unfolded: FxHashMap<T, T>,
    claimed: FxHashSet<DefId>,
    pub side: Vec<T>,
    pub bound: Vec<T>,
    pub needs: Option<Vec<(Need, T)>>,
    pub gaps: Option<Vec<Gap>>,
    pub site: ExprId,
    pub granted: T,
    pub path: Vec<T>,
    pub depth: u32,
    pub in_math: bool,
    pub layered: bool,
    pub raw: bool,
    pub lawless: Vec<u32>,
    pub partly_lawless: bool,
    pub lawless_of: Option<DefId>,
    pub left_out: Vec<LeftOut>,
    pub proving: Option<DefId>,
    pub in_body: bool,
    pub ghost_calls: bool,
    pub at_run_time: bool,
    pub watch: Option<Watch>,
    pub family: Arc<[DefId]>,
    pub memory: crate::memory::Memory,
    pub words: Vec<crate::memory::guard::Word<'p>>,
    pub known: crate::valid::Known<'p>,
    pub folded: crate::valid::Folded,
    pub tables: crate::tables::Tables,
    pub about: Option<DefId>,
    asked: Option<(DefId, FxHashSet<DefId>)>,
}

#[derive(Default)]
pub struct Watch {
    pub family: Arc<[DefId]>,
    pub calls: Vec<Watched>,
    pub in_a_step: bool,
}
pub struct Watched {
    pub to: DefId,
    pub path: T,
    pub args: Vec<T>,
    pub in_a_step: bool,
    pub keeps_orders: bool,
}

pub const OWN_KEYS: usize = 16;
pub const INLINE_DEPTH: u32 = 6;
const PLAIN_DEPTH: u32 = 3;
const PLAIN_FIELDS: usize = 12;
const MOST_CONJUNCTS: usize = 8;

impl<'p> Ops<'p> {
    pub fn new(sh: &'p Shared<'p>) -> Ops<'p> {
        Ops {
            sh,
            ar: Arena::new(),
            bounds: vec![],
            home: None,
            kinds: FxHashMap::default(),
            orders: FxHashMap::default(),
            carrying: FxHashMap::default(),
            recursive: FxHashMap::default(),
            counts: FxHashMap::default(),
            says_of_each: FxHashMap::default(),
            keys: vec![],
            key_ids: FxHashMap::default(),
            unfolded: FxHashMap::default(),
            claimed: FxHashSet::default(),
            side: vec![],
            bound: vec![],
            needs: None,
            gaps: None,
            site: ExprId::NONE,
            granted: Arena::TRUE,
            path: vec![],
            depth: 0,
            in_math: false,
            layered: false,
            raw: false, lawless: vec![], partly_lawless: false, lawless_of: None, left_out: vec![],
            proving: None,
            in_body: false,
            ghost_calls: false,
            at_run_time: false,
            watch: None,
            family: Arc::default(),
            memory: Default::default(),
            words: vec![],
            known: Default::default(),
            folded: Default::default(),
            tables: Default::default(),
            about: None,
            asked: None,
        }
    }
    pub fn reset(&mut self, bounds: Vec<Bound>, raw: bool) {
        self.layered = false;
        self.ar.reset();
        self.bounds = bounds;
        self.home = None;
        self.kinds.clear();
        self.orders.clear();
        self.carrying.clear();
        self.recursive.clear();
        self.counts.clear();
        self.says_of_each.clear();
        self.folded.clear();
        self.keys.clear();
        self.key_ids.clear();
        self.unfolded.clear();
        self.claimed.clear();
        self.side.clear();
        self.bound.clear();
        self.needs = None;
        self.gaps = None;
        self.path.clear();
        self.depth = 0;
        self.raw = raw;
        self.lawless.clear();
        self.partly_lawless = false;
        self.lawless_of = None;
        self.left_out.clear();
        self.proving = None;
        self.about = None;
        self.family = Arc::default();
        self.memory = Default::default();
        self.words.clear();
        self.known.clear();
        self.tables.clear();
    }

    pub fn bare(&self, mut t: Ty) -> Ty {
        loop {
            t = match t.kind() {
                TyKind::View(x) | TyKind::MutRef(x) => x,
                TyKind::Assoc { .. } => match resolve::normalize_in(self.sh.p, &self.bounds, t) {
                    n if n == t => return t,
                    n => n,
                },
                _ => return t,
            }
        }
    }
    pub fn kind(&mut self, t: Ty) -> K {
        if let Some(k) = self.kinds.get(&t) {
            return *k;
        }
        if let Some(x) = self.sh.ghost(t) {
            let k = self.math_kind(x);
            self.kinds.insert(t, k);
            return k;
        }
        let whole = self.bare(t);
        if whole != t {
            let k = self.kind(whole);
            self.kinds.insert(t, k);
            return k;
        }
        let k = match t.kind() {
            TyKind::Bool => K::BOOL,
            TyKind::Int(i) => K::int(i),
            TyKind::Char => K::CHAR,
            TyKind::Str => K::STR,
            TyKind::Slice(x) | TyKind::Array(x, _) => {
                let e = self.kind(x);
                self.ar.seq_kind(e)
            }
            TyKind::Tuple(_) | TyKind::Adt(..) if self.plain(t, 0) => return self.shaped(t),
            _ => K::VAL,
        };
        self.kinds.insert(t, k);
        k
    }
    fn plain(&mut self, t: Ty, depth: u32) -> bool {
        let t = self.bare(t);
        match t.kind() {
            TyKind::Bool | TyKind::Int(_) | TyKind::Char => true,
            TyKind::Tuple(ts) => depth < PLAIN_DEPTH && ts.iter().all(|x| self.plain(*x, depth + 1)),
            TyKind::Adt(..) if depth < PLAIN_DEPTH => {
                let fields: Vec<Ty> = (0..self.variants(t)).flat_map(|v| (0..self.field_count(t, v)).map(move |i| (v, i))).map(|(v, i)| self.field_ty(t, v, i)).collect();
                fields.len() <= PLAIN_FIELDS && fields.iter().all(|f| self.plain(*f, depth + 1))
            }
            _ => false,
        }
    }
    fn shaped(&mut self, t: Ty) -> K {
        let k = self.ar.shaped();
        self.kinds.insert(t, k);
        if k != K::VAL {
            let fields: Vec<Vec<Ty>> = (0..self.variants(t)).map(|v| (0..self.field_count(t, v)).map(|i| self.field_ty(t, v, i)).collect()).collect();
            let shape = fields.iter().map(|v| v.iter().map(|f| self.kind(*f)).collect()).collect();
            self.ar.give_shape(k, shape);
        }
        k
    }
    pub fn is_whole(&mut self, t: Ty) -> bool {
        let k = self.kind(t);
        k == K::VAL || self.ar.kind(k).shape > 0
    }
    pub fn math_kind(&mut self, t: Ty) -> K {
        let k = self.kind(t);
        if self.ar.kind(k).sort == Sort::Int { K::MATH } else { k }
    }
    pub fn fresh(&mut self, t: Ty, hint: Symbol) -> T {
        let k = self.kind(t);
        let s = if self.bound.is_empty() {
            self.ar.sym(k, hint)
        } else {
            let (id, bound) = (Ty::const_int(self.ar.len() as i128), self.bound.clone());
            self.app(Key::Prim("unknown", id), &bound, k)
        };
        self.array_len(s, t);
        s
    }
    pub fn is_unknown(&self, t: T) -> bool {
        self.ar.op(t) == Op::App && matches!((self.ar.payload(t) as usize).checked_sub(OWN_KEYS).and_then(|i| self.keys.get(i)), Some(Key::Prim("unknown", _)))
    }
    pub fn array_len(&mut self, v: T, t: Ty) {
        if let Some(x) = self.sh.ghost(t) {
            return self.array_len(v, x);
        }
        if let TyKind::Array(_, n) = self.bare(t).kind() {
            let (n, l) = (self.const_ty(n), self.ar.seq_len(v));
            let f = self.ar.eq(l, n);
            self.fact(f);
        }
    }
    pub fn const_ty(&mut self, n: Ty) -> T {
        match n.kind() {
            TyKind::ConstInt(k) => self.ar.int(k),
            _ => self.app(Key::Prim("const", n), &[], K::int(IntTy::Usize)),
        }
    }
    pub fn const_param(&mut self, n: Ty, ty: Ty) -> T {
        let kind = self.kind(ty);
        match n.kind() {
            TyKind::ConstInt(k) if kind == K::BOOL => Arena::boolean(k != 0),
            TyKind::ConstInt(k) => self.ar.int(k),
            _ => self.app(Key::Prim("const", n), &[], kind),
        }
    }
    pub fn fact(&mut self, f: T) {
        if f != Arena::TRUE && (self.bound.is_empty() || self.closed(f)) {
            self.side.push(f);
        }
    }
    pub fn key(&mut self, k: Key) -> u64 {
        let next = self.keys.len() as u32;
        let id = *self.key_ids.entry(k).or_insert(next);
        if id == next {
            if matches!(k, Key::Fn(def, _) if def == self.sh.ids.boxed[0]) {
                self.ar.hold_parts.push(id as u64 + OWN_KEYS as u64);
            }
            self.keys.push(k);
        }
        id as u64 + OWN_KEYS as u64
    }
    pub fn app(&mut self, k: Key, args: &[T], kind: K) -> T {
        let id = self.key(k);
        self.ar.app(id, args, kind)
    }
    pub fn unit(&mut self) -> T {
        self.ar.mk(0, 1, &[])
    }
    pub fn mentions(&self, t: T, of: &[T]) -> bool {
        let low = of.iter().min().copied().unwrap_or(T(u32::MAX));
        let mut stack = vec![t];
        let mut seen = dream_base::FxHashSet::default();
        while let Some(t) = stack.pop() {
            if t < low || !seen.insert(t) {
                continue;
            }
            if of.contains(&t) {
                return true;
            }
            stack.extend_from_slice(self.ar.args(t));
        }
        false
    }
    pub fn closed(&self, t: T) -> bool {
        self.bound.is_empty() || !self.mentions(t, &self.bound)
    }

    pub fn is_vec(&self, t: Ty) -> bool {
        matches!(self.bare(t).kind(), TyKind::Adt(d, _) if d == self.sh.ids.vec)
    }
    pub fn vec_kind(&mut self, t: Ty) -> K {
        let TyKind::Adt(_, a) = self.bare(t).kind() else { return K::SEQ };
        let e = self.kind(a[0]);
        self.ar.seq_kind(e)
    }
    pub fn seq_of(&mut self, v: T, t: Ty) -> T {
        match self.bare(t).kind() {
            TyKind::Adt(d, _) if d == self.sh.ids.vec => {
                let k = self.vec_kind(t);
                self.ar.fld(0, 0, v, k)
            }
            TyKind::Adt(d, _) if d == self.sh.ids.string => {
                let b = self.ar.fld(0, 0, v, K::VAL);
                self.ar.fld(0, 0, b, K::STR)
            }
            TyKind::Array(..) => {
                self.array_len(v, t);
                v
            }
            _ => v,
        }
    }
    pub fn variants(&self, t: Ty) -> u32 {
        match self.bare(t).kind() {
            TyKind::Adt(d, _) => self.sh.p.adts.get(&d).map_or(1, |a| a.variants.len() as u32),
            _ => 1,
        }
    }
    pub fn field_name(&self, t: Ty, i: u32) -> Symbol {
        match self.bare(t).kind() {
            TyKind::Adt(d, _) => self.sh.p.adts.get(&d).and_then(|a| a.variants[0].fields.get(i as usize)).map_or(sym::EMPTY, |f| f.name),
            _ => sym::EMPTY,
        }
    }
    pub fn field_ty(&self, t: Ty, variant: u32, i: u32) -> Ty {
        match self.bare(t).kind() {
            TyKind::Adt(d, a) => self.sh.p.adts.get(&d).and_then(|x| x.variants.get(variant as usize)?.fields.get(i as usize)).map_or(Ty::ERROR, |f| f.ty.subst(a)),
            TyKind::Tuple(ts) => ts.get(i as usize).copied().unwrap_or(Ty::ERROR),
            _ => Ty::ERROR,
        }
    }
    pub fn is_one_shape(&self, t: Ty) -> bool {
        match self.bare(t).kind() {
            TyKind::Adt(d, _) => self.sh.p.adts.get(&d).is_some_and(|x| !x.is_enum && x.variants.len() == 1),
            TyKind::Tuple(_) => true,
            _ => false,
        }
    }
    pub fn field_count(&self, t: Ty, variant: u32) -> u32 {
        match self.bare(t).kind() {
            TyKind::Adt(d, _) => self.sh.p.adts.get(&d).and_then(|x| x.variants.get(variant as usize)).map_or(0, |v| v.fields.len() as u32),
            TyKind::Tuple(ts) => ts.len() as u32,
            _ => 0,
        }
    }
    pub fn field_proj(&mut self, t: Ty, variant: u32, i: u32) -> Proj {
        let ft = self.field_ty(t, variant, i);
        if self.is_vec(t) {
            let k = self.vec_kind(t);
            return if i == 1 { Proj::VecLen(k) } else { Proj::VecRep(i, self.kind(ft)) };
        }
        let k = self.kind(ft);
        if self.variants(t) > 1 { Proj::Part { of: t, variant, i, k } } else { Proj::Field { i, k } }
    }
    pub fn get(&mut self, v: T, p: Proj) -> T {
        match p {
            Proj::Field { i, k } => self.seen(0, i, v, k),
            Proj::Part { variant, i, k, .. } => self.seen(variant, i, v, k),
            Proj::VecSeq(k) => self.ar.fld(0, 0, v, k),
            Proj::VecLen(k) => {
                let s = self.ar.fld(0, 0, v, k);
                self.ar.seq_len(s)
            }
            Proj::VecRep(i, k) => {
                let r = self.ar.fld(0, 1, v, K::VAL);
                self.ar.fld(0, i, r, k)
            }
            Proj::Index(i) => self.element(v, i),
            Proj::Sub(a, b) => self.ar.sub_seq(v, a, b),
            Proj::Somewhere(k) => self.ar.sym(k, sym::EMPTY),
            Proj::Behind(t, to) => self.behind(v, t, to),
        }
    }
    fn seen(&mut self, variant: u32, i: u32, v: T, k: K) -> T {
        let x = self.ar.fld(variant, i, v, k);
        self.is_read(x);
        x
    }
    pub fn behind(&mut self, v: T, t: Ty, to: Ty) -> T {
        if dream_sema::any::widens(self.bare(t), self.bare(to)) {
            return v;
        }
        self.app(Key::Behind(self.bare(t)), &[v], K::VAL)
    }
    pub fn seen_behind(&self, v: T) -> Option<(Ty, T)> {
        if self.ar.op(v) != Op::App {
            return None;
        }
        let Some(Key::Behind(t)) = self.keys.get((self.ar.payload(v) as usize).checked_sub(16)?) else { return None };
        Some((*t, self.ar.arg(v, 0)))
    }
    pub fn element(&mut self, s: T, i: T) -> T {
        if self.raw && !self.memory.speaks_of_each() {
            let k = self.ar.elem_kind(s);
            let x = self.ar.sym(k, sym::EMPTY);
            self.seen_in(x, s);
            return x;
        }
        let x = self.ar.sel_valid(s, i);
        self.is_read(x);
        x
    }
    pub fn put(&mut self, v: T, p: &[Proj], new: T) -> T {
        let Some((&first, rest)) = p.split_first() else { return new };
        match first {
            Proj::Field { i, .. } => {
                let old = if rest.is_empty() { new } else { self.get(v, first) };
                let x = self.put(old, rest, new);
                self.ar.upd(i, v, x)
            }
            Proj::Part { of, variant, i, .. } => {
                let old = if rest.is_empty() { new } else { self.get(v, first) };
                let x = self.put(old, rest, new);
                self.build(of, variant, &[(i, x)], Some(v))
            }
            Proj::VecSeq(_) => {
                let old = if rest.is_empty() { new } else { self.get(v, first) };
                let x = self.put(old, rest, new);
                self.ar.upd(0, v, x)
            }
            Proj::VecLen(k) => {
                let s = self.ar.sym(k, sym::EMPTY);
                let l = self.ar.seq_len(s);
                let f = self.ar.eq(l, new);
                self.fact(f);
                self.ar.upd(0, v, s)
            }
            Proj::VecRep(i, _) => {
                let r = self.ar.fld(0, 1, v, K::VAL);
                let r = self.ar.upd(i, r, new);
                self.ar.upd(1, v, r)
            }
            Proj::Index(i) => {
                let old = if rest.is_empty() { new } else { self.get(v, first) };
                let x = self.put(old, rest, new);
                self.ar.store(v, i, x)
            }
            Proj::Sub(a, b) => {
                let old = if rest.is_empty() { new } else { self.get(v, first) };
                let x = self.put(old, rest, new);
                let n = self.ar.seq_len_valid(v);
                let below = if self.layers(v) < MOST_LAYERS { v } else { self.of_the_same_length(v, n) };
                let z = self.ar.int(0);
                let (pre, post) = (self.ar.sub_seq(below, z, a), self.ar.sub_seq(below, b, n));
                let y = self.ar.cat(x, post);
                self.ar.cat(pre, y)
            }
            Proj::Behind(t, _) => self.fresh(t, sym::EMPTY),
            Proj::Somewhere(_) => {
                let k = self.ar.node(v).k;
                let changed = self.ar.sym(k, sym::EMPTY);
                if self.ar.is_seq(v) {
                    let (n, m) = (self.ar.seq_len(changed), self.ar.seq_len(v));
                    let same = self.ar.eq(n, m);
                    self.fact(same);
                }
                changed
            }
        }
    }
    fn of_the_same_length(&mut self, list: T, len: T) -> T {
        let k = self.ar.node(list).k;
        let other = self.ar.sym(k, sym::EMPTY);
        let n = self.ar.seq_len(other);
        let same = self.ar.eq(n, len);
        self.fact(same);
        other
    }
    pub fn is_written_in_parts(&self, list: T) -> bool {
        self.layers(if self.ar.op(list) == Op::Sub { self.ar.arg(list, 0) } else { list }) > 0
    }
    fn layers(&self, list: T) -> usize {
        let (mut below, mut n) = (list, 0);
        while self.ar.op(below) == Op::Cat && self.ar.op(self.ar.arg(below, 0)) == Op::Sub && n < MOST_LAYERS {
            below = self.ar.arg(self.ar.arg(below, 0), 0);
            n += 1;
        }
        n
    }
    pub fn read(&mut self, fr: &Frame<'p>, p: &Place) -> T {
        let v = self.local(fr, p.root);
        if let [Proj::Index(i)] = p.proj[..]
            && fr.by_index_alone.contains(&p.root)
        {
            return self.ar.sel_valid(v, i);
        }
        p.proj.iter().fold(v, |v, x| self.get(v, *x))
    }
    pub fn ranged(&mut self, fr: &Frame<'p>, v: T, p: &Place) -> T {
        if self.ar.sort(v) != Sort::Int || !self.bound.is_empty() || !p.proj.iter().any(|x| matches!(x, Proj::Index(_))) {
            return v;
        }
        let k = match p.proj.last() {
            Some(&(Proj::Field { k, .. } | Proj::Part { k, .. })) => k,
            Some(Proj::Index(_)) => {
                let list = self.read(fr, &Place { root: p.root, proj: p.proj[..p.proj.len() - 1].to_vec() });
                self.ar.elem_kind(list)
            }
            _ => return v,
        };
        let (Kind { sort, lo, hi, .. }, (l, h)) = (self.ar.kind(k), self.ar.range(v));
        if sort != Sort::Int || l >= lo && h <= hi {
            return v;
        }
        let x = self.ar.sym(k, sym::EMPTY);
        let (lo, hi) = (self.ar.int(lo), self.ar.int(hi));
        let (fits, same) = ([self.ar.le(lo, v), self.ar.le(v, hi)], self.ar.eq(x, v));
        let fits = self.ar.and(&fits);
        let f = self.ar.implies(fits, same);
        self.fact(f);
        x
    }
    pub fn write(&mut self, fr: &mut Frame<'p>, p: &Place, new: T) {
        let cur = if p.proj.is_empty() { new } else { fr.env[p.root.0 as usize] };
        let cur = if cur.is_none() { self.fresh(fr.local_ty(p.root), sym::EMPTY) } else { cur };
        let v = self.put(cur, &p.proj, new);
        fr.set(p.root, v);
    }
    pub fn local(&mut self, fr: &Frame<'p>, l: LocalId) -> T {
        if fr.in_old
            && let Some(v) = fr.old.get(l.0 as usize).filter(|v| v.is_some())
        {
            return *v;
        }
        let v = match fr.alias.get(&l).cloned() {
            Some(p) => self.read(fr, &p),
            None => fr.env[l.0 as usize],
        };
        let v = if v.is_some() { v } else { self.fresh(fr.local_ty(l), fr.body.locals[l].name) };
        fr.lent_out.iter().filter(|x| x.0.root == l).fold(v, |v, (p, t)| {
            let now = self.fresh(*t, sym::EMPTY);
            self.put(v, &p.proj, now)
        })
    }
    pub fn lent_place(&mut self, fr: &Frame<'p>, e: ExprId) -> Option<(Place, Ty, bool)> {
        let b = fr.body;
        match b.exprs[e].kind {
            ExprKind::Local(l) => b.locals[l].may_change().then(|| (Place { root: l, proj: vec![] }, fr.local_ty(l), true)),
            ExprKind::Field(a, i) => {
                let (p, t, whole) = self.lent_place(fr, a)?;
                if !whole {
                    return Some((p, t, false));
                }
                let f = self.field_proj(fr.ty(a), 0, i);
                Some((p.then(f), fr.ty(e), true))
            }
            ExprKind::Index(a, _) | ExprKind::Slice { base: a, .. } | ExprKind::Coerce(_, a) => self.lent_place(fr, a).map(|(p, t, _)| (p, t, false)),
            _ => None,
        }
    }
    pub fn lent_out(&mut self, fr: &Frame<'p>) -> Vec<(Place, Ty)> {
        let b = fr.body;
        let mut out: Vec<(Place, Ty)> = vec![];
        for x in &b.exprs.raw {
            if let ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, args, .. } = x.kind
                && let Some((p, t, _)) = self.lent_place(fr, b.expr_lists[args][0])
                && !out.iter().any(|o| o.0 == p)
            {
                out.push((p, t));
            }
        }
        out
    }

    pub fn need(&mut self, n: Need, cond: T) {
        if self.needs.is_none() {
            return self.gap(Lack::Of(n), cond);
        }
        if cond == Arena::TRUE {
            return;
        }
        let path = self.path.clone();
        let cond = self.beyond(&path, cond);
        let p = self.ar.and(&path);
        let c = self.ar.implies(p, cond);
        if c != Arena::TRUE {
            self.needs.as_mut().unwrap().push((n, c));
        }
    }
    fn beyond(&mut self, path: &[T], cond: T) -> T {
        let known: Vec<T> = path.iter().flat_map(|p| if self.ar.op(*p) == Op::And { self.ar.args(*p) } else { std::slice::from_ref(p) }).copied().collect();
        let asked = if self.ar.op(cond) == Op::And { self.ar.args(cond).to_vec() } else { vec![cond] };
        let left: Vec<T> = asked.iter().copied().filter(|c| !known.contains(c)).collect();
        if left.len() == asked.len() { cond } else { self.ar.and(&left) }
    }
    pub fn gap(&mut self, lack: Lack, cond: T) {
        if self.gaps.is_none() || cond == Arena::TRUE {
            return;
        }
        let mut path = self.path.clone();
        if let Lack::Result(_) = lack {
            path.push(self.granted);
        }
        let cond = self.beyond(&path, cond);
        let p = self.ar.and(&path);
        let cond = self.ar.implies(p, cond);
        if cond != Arena::TRUE {
            self.gaps.as_mut().unwrap().push(Gap { at: self.site, lack, cond });
        }
    }
    pub fn unasked<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let asked = (self.needs.take(), self.gaps.take(), self.site);
        let r = f(self);
        (self.needs, self.gaps, self.site) = asked;
        r
    }
    pub fn requirements(&mut self, def: DefId, targs: Tys, args: &[T]) {
        self.granted = Arena::TRUE;
        if self.gaps.is_none() || !self.sh.demands(def) {
            return;
        }
        for s in self.sh.contracts(def, targs) {
            if !s.requires {
                continue;
            }
            let mut fr = self.frame(&s, args);
            for c in &s.body.requires {
                let v = self.unasked(|o| o.eval(&mut fr, *c));
                self.gap(Lack::Requires(s.def, s.body.exprs[*c].span), v);
                self.granted = self.ar.and(&[self.granted, v]);
            }
        }
    }
    pub fn in_range(&mut self, t: IntTy, v: T) -> T {
        let (lo, hi) = int_bounds(t);
        let (l, h) = (self.ar.int(lo), self.ar.int(hi));
        let (a, b) = (self.ar.le(l, v), self.ar.le(v, h));
        self.ar.and(&[a, b])
    }

    pub fn fits(&mut self, b: &Body, targs: Tys, args: &[T]) -> T {
        let mut all = vec![];
        for (l, a) in b.params.iter().zip(args) {
            let t = b.locals[*l].ty;
            let t = if targs.is_empty() { t } else { t.subst(targs) };
            if let TyKind::Int(i) = self.bare(t).kind() {
                all.push(self.in_range(i, *a));
            }
            all.push(self.valid(*a, t));
        }
        self.ar.and(&all)
    }
    pub fn stored(&mut self, v: T, t: Ty, math: bool) -> T {
        let TyKind::Int(i) = self.bare(t).kind() else { return v };
        let ok = if math { self.in_range(i, v) } else { Arena::TRUE };
        if ok == Arena::TRUE {
            return v;
        }
        let k = self.kind(t);
        let other = self.app(Key::Prim("beyond", t), &[v], k);
        self.ar.ite(ok, v, other)
    }

    pub fn unary(&mut self, op: UnOp, ov: Overflow, a: T, t: Ty, math: bool) -> T {
        match (op, self.bare(t).kind()) {
            (UnOp::Not, TyKind::Bool) => self.ar.not(a),
            (UnOp::Neg, TyKind::Int(i)) => {
                let z = self.ar.int(0);
                self.arith(BinOp::Sub, ov, z, a, i, math)
            }
            (UnOp::BitNot | UnOp::Not, TyKind::Int(i)) => {
                let top = self.ar.int(if i.signed() { -1 } else { int_bounds(i).1 });
                self.ar.sub(top, a)
            }
            _ => {
                let k = self.kind(t);
                self.app(Key::Prim(if op == UnOp::Neg { "neg" } else { "not" }, t), &[a], k)
            }
        }
    }
    pub fn arith(&mut self, op: BinOp, ov: Overflow, a: T, b: T, i: IntTy, math: bool) -> T {
        let zero = self.ar.int(0);
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let r = match op {
                    BinOp::Add => self.ar.add(a, b),
                    BinOp::Sub => self.ar.sub(a, b),
                    _ => self.ar.mul(a, b),
                };
                match ov {
                    Overflow::Trap => {
                        if !math {
                            let ok = self.in_range(i, r);
                            self.need(Need::NoOverflow, ok);
                        }
                        r
                    }
                    Overflow::Wrap => self.ar.wrap(i, r),
                    Overflow::Saturate => {
                        let (lo, hi) = int_bounds(i);
                        let (l, h) = (self.ar.int(lo), self.ar.int(hi));
                        let (under, over) = (self.ar.lt(r, l), self.ar.lt(h, r));
                        let x = self.ar.ite(over, h, r);
                        self.ar.ite(under, l, x)
                    }
                }
            }
            BinOp::Div | BinOp::Rem => {
                let nz = self.ar.eq(b, zero);
                let nz = self.ar.not(nz);
                self.need(Need::Nonzero, nz);
                if i.signed() && !math {
                    let (lo, m) = (self.ar.int(int_bounds(i).0), self.ar.int(-1));
                    let (x, y) = (self.ar.eq(a, lo), self.ar.eq(b, m));
                    let bad = self.ar.and(&[x, y]);
                    let ok = self.ar.not(bad);
                    self.need(Need::NoOverflow, ok);
                }
                if op == BinOp::Div { self.ar.div(a, b) } else { self.ar.rem(a, b) }
            }
            BinOp::Shl | BinOp::Shr => {
                let bits = self.ar.int(i.bits() as i128);
                let n = if ov == Overflow::Wrap {
                    let m = self.ar.int(i.bits() as i128 - 1);
                    self.ar.bit(Op::BitAnd, b, m)
                } else {
                    let (x, y) = (self.ar.le(zero, b), self.ar.lt(b, bits));
                    let ok = self.ar.and(&[x, y]);
                    self.need(Need::ShiftOk, ok);
                    b
                };
                if op == BinOp::Shl {
                    let r = self.ar.bit(Op::Shl, a, n);
                    self.ar.wrap(i, r)
                } else {
                    self.ar.bit(Op::Shr, a, n)
                }
            }
            BinOp::And | BinOp::Or => {
                let (a, b) = if op == BinOp::And && !i.signed() { (self.masked(i, a, b), self.masked(i, b, a)) } else { (a, b) };
                let r = self.ar.bit(if op == BinOp::And { Op::BitAnd } else { Op::BitOr }, a, b);
                if i == IntTy::Usize {
                    self.rounds_by_a_mask(r, a, b);
                }
                r
            }
            BinOp::Xor => self.ar.bit(Op::BitXor, a, b),
            _ => unreachable!(),
        }
    }
    fn masked(&mut self, i: IntTy, a: T, mask: T) -> T {
        let most = int_bounds(i).1;
        let is_open_above = |k: i128| k > 0 && k <= most && k | ((1 << k.trailing_zeros()) - 1) == most;
        if self.ar.as_int(mask).is_some_and(is_open_above) { self.ar.wrap(i, a) } else { a }
    }
    pub fn binary(&mut self, op: BinOp, ov: Overflow, a: T, b: T, operand: Ty, result: Ty, math: bool) -> T {
        use BinOp::*;
        match op {
            Eq => return self.equal(a, b, operand),
            Ne => {
                let e = self.equal(a, b, operand);
                return self.ar.not(e);
            }
            Lt | Le | Gt | Ge => return self.ordered(op, a, b, operand),
            _ => {}
        }
        match self.bare(operand).kind() {
            TyKind::Int(i) => self.arith(op, ov, a, b, i, math),
            TyKind::Bool if op == And => self.ar.and(&[a, b]),
            TyKind::Bool if op == Or => self.ar.or(&[a, b]),
            TyKind::Bool if op == Xor => {
                let e = self.ar.iff(a, b);
                self.ar.not(e)
            }
            _ => {
                let k = self.kind(result);
                let name = match op {
                    Add => "add",
                    Sub => "sub",
                    Mul => "mul",
                    Div => "div",
                    Rem => "rem",
                    Shl => "shl",
                    Shr => "shr",
                    And => "and",
                    Or => "or",
                    _ => "xor",
                };
                self.app(Key::Prim(name, operand), &[a, b], k)
            }
        }
    }
    fn ordered(&mut self, op: BinOp, a: T, b: T, t: Ty) -> T {
        let Some((x, y)) = self.ranks(a, b, t) else {
            let (x, y, name) = match op {
                BinOp::Lt => (a, b, "lt"),
                BinOp::Gt => (b, a, "lt"),
                BinOp::Le => (a, b, "le"),
                _ => (b, a, "le"),
            };
            return self.compared(name, t, x, y);
        };
        match op {
            BinOp::Lt => self.ar.lt(x, y),
            BinOp::Le => self.ar.le(x, y),
            BinOp::Gt => self.ar.lt(y, x),
            _ => self.ar.le(y, x),
        }
    }

    fn has_trait(&self, t: Ty, trait_: DefId) -> bool {
        trait_.is_some() && resolve::holds(self.sh.p, &self.bounds, t, TraitRef { def: trait_, args: &[] })
    }
    pub fn order(&mut self, t: Ty, total: bool) -> Option<bool> {
        let t = self.bare(t);
        if let Some(r) = self.orders.get(&(t, total)) {
            return *r;
        }
        self.orders.insert((t, total), None);
        let r = match t.kind() {
            TyKind::Bool | TyKind::Int(_) | TyKind::Char | TyKind::Str => Some(true),
            TyKind::Slice(x) | TyKind::Array(x, _) => self.order(x, total),
            TyKind::Tuple(ts) => ts.iter().try_fold(true, |s, x| self.order(*x, total).map(|y| y && s)),
            TyKind::Param(..) | TyKind::Assoc { .. } => {
                let t = self.lawless.is_empty() && self.has_trait(t, if total { self.sh.ids.ord } else { self.sh.ids.eq });
                t.then_some(false)
            }
            TyKind::Adt(d, args) => {
                let ids = &self.sh.ids;
                let want = if total { ids.ord } else { ids.eq };
                let plain = [ids.option, ids.result, ids.ordering].contains(&d);
                match resolve::find_impl_in(self.sh.p, &self.bounds, want, t, &[], 0) {
                    Some((im, _)) if self.sh.is_std(im) => args.iter().try_fold(plain, |s, x| if matches!(self.bare(*x).kind(), TyKind::ConstInt(_)) { Some(s) } else { self.order(*x, total).map(|y| y && s) }),
                    Some((im, iargs)) => (crate::law::lawful(self.sh, im) && self.orders_are_kept(&self.sh.p.impls[&im].generics.bounds, iargs)).then_some(false),
                    None => None,
                }
            }
            _ => None,
        };
        self.orders.insert((t, total), r);
        r
    }
    fn orders_of(&self, t: Ty, of: TraitRef, depth: usize, found: &mut Vec<(Ty, bool)>) -> bool {
        const DEEPEST: usize = 8;
        let ids = &self.sh.ids;
        if [ids.ord, ids.eq].contains(&of.def) {
            found.push((t, of.def == ids.ord));
            return true;
        }
        let p = self.sh.p;
        if !p.promises_something(of.def) {
            return true;
        }
        let tr = &p.traits[&of.def];
        let given = intern_tys(&[&[t], of.args].concat());
        let is_open = !self.lawless.is_empty() && matches!(self.bare(t).kind(), TyKind::Param(..) | TyKind::Assoc { .. });
        !is_open
            && depth < DEEPEST
            && resolve::find_impl_in(p, &self.bounds, of.def, self.bare(t), of.args, 0).is_none_or(|(im, iargs)| {
                p.impls[&im].generics.bounds.iter().all(|b| self.orders_of(b.ty.subst(iargs), TraitRef { def: b.trait_.def, args: dream_thir::subst_tys(b.trait_.args, iargs) }, depth + 1, found))
            })
            && tr.supers.iter().all(|s| self.orders_of(t, TraitRef { def: s.def, args: dream_thir::subst_tys(s.args, given) }, depth + 1, found))
            && tr.promises.iter().all(|(name, promised)| {
                let part = Ty::new(TyKind::Assoc { of: t, trait_: of.def, args: of.args, name: *name });
                self.orders_of(part, TraitRef { def: promised.def, args: dream_thir::subst_tys(promised.args, given) }, depth + 1, found)
            })
    }
    fn orders_given(&self, bounds: &[Bound], targs: Tys) -> Option<Vec<(Ty, bool)>> {
        let mut found = vec![];
        bounds.iter().all(|b| self.orders_of(b.ty.subst(targs), TraitRef { def: b.trait_.def, args: dream_thir::subst_tys(b.trait_.args, targs) }, 0, &mut found)).then_some(found)
    }
    pub fn orders_are_kept(&mut self, bounds: &[Bound], targs: Tys) -> bool {
        self.orders_given(bounds, targs).is_some_and(|all| all.into_iter().all(|(t, total)| self.order(t, total).is_some()))
    }
    pub fn keeps_orders_of(&mut self, def: DefId, targs: Tys) -> bool {
        let sh = self.sh;
        sh.p.fns.get(&def).is_none_or(|s| self.orders_are_kept(&s.generics.bounds, targs))
    }
    fn terminates_with(&mut self, def: DefId, targs: Tys) -> bool {
        self.keeps_orders_of(def, targs) && crate::law::terminates(self.sh, def) || crate::law::terminates_in_any_order(self.sh, def)
    }
    pub fn is_told(&mut self, def: DefId, targs: Tys) -> bool {
        let Some(sig) = self.sh.p.fns.get(&def) else { return true };
        if self.orders_are_kept(&sig.generics.bounds, targs) {
            return true;
        }
        let is_itself = self.lawless_of == Some(def) && sig.flavor == FnFlavor::Normal;
        self.others_keep_theirs(&sig.generics.bounds, targs) && self.compares_steadily_with(def, targs) && (is_itself || crate::any_order::holds(self.sh, def))
    }
    fn others_keep_theirs(&mut self, bounds: &[Bound], targs: Tys) -> bool {
        let ids = &self.sh.ids;
        bounds.iter().filter(|b| ![ids.ord, ids.eq].contains(&b.trait_.def) && self.sh.p.promises_something(b.trait_.def)).all(|b| self.orders_are_kept(std::slice::from_ref(b), targs))
    }
    pub fn who_breaks_the_laws(&mut self, def: DefId, targs: Tys) -> Option<(Ty, bool)> {
        let all = self.orders_given(&self.sh.p.fns.get(&def)?.generics.bounds, targs)?;
        all.into_iter().find(|(t, total)| self.order(*t, *total).is_none())
    }
    pub fn order_key(&mut self, t: Ty) -> Option<u64> {
        let t = self.bare(t);
        let exact = self.order(t, true).or_else(|| self.order(t, false))?;
        Some((t.erase_views().0 as u64) << 1 | exact as u64)
    }
    fn ranks(&mut self, a: T, b: T, t: Ty) -> Option<(T, T)> {
        self.order(t, true)?;
        let key = self.order_key(t)?;
        Some((self.ar.rank(key, a), self.ar.rank(key, b)))
    }
    pub fn identity(&mut self, t: Ty) -> bool {
        let t = self.bare(t);
        match t.kind() {
            TyKind::Bool | TyKind::Int(_) | TyKind::Char | TyKind::Str => true,
            TyKind::Slice(x) | TyKind::Array(x, _) => self.identity(x),
            TyKind::Tuple(ts) => ts.iter().all(|x| self.identity(*x)),
            TyKind::Adt(d, args) => {
                let ids = &self.sh.ids;
                [ids.option, ids.result, ids.ordering].contains(&d) && args.iter().all(|x| self.identity(*x))
            }
            _ => false,
        }
    }
    pub fn equal(&mut self, a: T, b: T, t: Ty) -> T {
        let t = self.bare(t);
        if self.identity(t) {
            return self.ar.eq(a, b);
        }
        match t.kind() {
            TyKind::Slice(_) | TyKind::Array(..) => self.rank_equal(a, b, t),
            TyKind::Tuple(ts) => {
                let v: Vec<T> = ts
                    .iter()
                    .enumerate()
                    .map(|(i, x)| {
                        let k = self.kind(*x);
                        let (p, q) = (self.ar.fld(0, i as u32, a, k), self.ar.fld(0, i as u32, b, k));
                        self.equal(p, q, *x)
                    })
                    .collect();
                self.ar.and(&v)
            }
            TyKind::Adt(d, args) => {
                let ids = &self.sh.ids;
                if d == ids.vec {
                    let (p, q) = (self.seq_of(a, t), self.seq_of(b, t));
                    return self.equal(p, q, Ty::slice(args[0]));
                }
                if d == ids.string {
                    let (p, q) = (self.seq_of(a, t), self.seq_of(b, t));
                    return self.ar.eq(p, q);
                }
                if d == ids.option || d == ids.result {
                    return self.equal_variants(a, b, t);
                }
                let method = self.sh.p.trait_method(ids.eq, Symbol::intern("eq"));
                let found = method.and_then(|m| {
                    let args = intern_tys(&[t]);
                    let (im, iargs) = resolve::find_impl_in(self.sh.p, &self.bounds, ids.eq, t, &[], 0)?;
                    match self.sh.p.impls[&im].methods.get(&self.sh.p.defs[m].name) {
                        Some(x) => Some((*x, iargs)),
                        None => Some((m, args)),
                    }
                });
                let Some((f, fargs)) = found else { return self.app(Key::Prim("eq", t), &[a, b], K::BOOL) };
                let inlined = self.inline(f, fargs, &[a, b]);
                let ranked = self.order(t, true).or_else(|| self.order(t, false)).map(|_| self.rank_equal(a, b, t));
                match (inlined, ranked) {
                    (Some(x), Some(y)) => {
                        let same = self.ar.iff(x, y);
                        self.fact(same);
                        x
                    }
                    (Some(x), None) | (None, Some(x)) => x,
                    _ if self.sh.info(f).deterministic && self.sh.compares_steadily(t) => self.app(Key::Fn(f, fargs), &[a, b], K::BOOL),
                    _ => self.fresh(Ty::BOOL, sym::EMPTY),
                }
            }
            _ => self.rank_equal(a, b, t),
        }
    }
    fn equal_variants(&mut self, a: T, b: T, t: Ty) -> T {
        let n = self.variants(t);
        let (x, y) = (self.ar.tag(a, n), self.ar.tag(b, n));
        let mut out = vec![self.ar.eq(x, y)];
        for v in 0..n {
            let z = self.ar.int(v as i128);
            let at = self.ar.eq(x, z);
            for i in 0..self.field_count(t, v) {
                let ft = self.field_ty(t, v, i);
                let k = self.kind(ft);
                let (p, q) = (self.ar.fld(v, i, a, k), self.ar.fld(v, i, b, k));
                let e = self.equal(p, q, ft);
                out.push(self.ar.implies(at, e));
            }
        }
        self.ar.and(&out)
    }
    fn rank_equal(&mut self, a: T, b: T, t: Ty) -> T {
        if self.order(t, true).is_some() {
            let (x, y) = self.ranks(a, b, t).unwrap();
            return self.ar.eq(x, y);
        }
        if self.order(t, false).is_some() {
            let key = self.order_key(t).unwrap();
            let (x, y) = (self.ar.rank(key, a), self.ar.rank(key, b));
            let e = self.ar.eq(x, y);
            let ok = |s: &mut Self, v: T| s.app(Key::Prim("reflexive", t), &[v], K::BOOL);
            let (p, q) = (ok(self, a), ok(self, b));
            return self.ar.and(&[p, q, e]);
        }
        self.compared("eq", t, a, b)
    }
    fn compared(&mut self, name: &'static str, t: Ty, a: T, b: T) -> T {
        if self.sh.compares_steadily(t) { self.app(Key::Prim(name, t), &[a, b], K::BOOL) } else { self.fresh(Ty::BOOL, sym::EMPTY) }
    }
    pub fn ordering(&mut self, a: T, b: T, t: Ty) -> Option<T> {
        let (x, y) = self.ranks(a, b, t)?;
        let (l, e) = (self.ar.lt(x, y), self.ar.eq(x, y));
        let v: Vec<T> = (0..3).map(|i| self.ar.mk(i, 3, &[])).collect();
        let r = self.ar.ite(e, v[1], v[2]);
        Some(self.ar.ite(l, v[0], r))
    }

    pub fn twin(&mut self, v: T, t: Ty) -> Option<T> {
        let t = self.bare(t);
        if self.sh.holds_ghosts(t) {
            return None;
        }
        if resolve::is_copy_in(self.sh.p, &self.bounds, t) {
            return Some(v);
        }
        let TyKind::Adt(d, args) = t.kind() else { return None };
        let string = d == self.sh.ids.string && self.field_count(t, 0) == 1;
        if d != self.sh.ids.vec && !string {
            return None;
        }
        let s = self.seq_of(v, t);
        let same = if string || resolve::is_copy_in(self.sh.p, &self.bounds, args[0]) {
            s
        } else {
            let k = self.vec_kind(t);
            let other = self.ar.sym(k, sym::EMPTY);
            let (n, m) = (self.ar.seq_len(other), self.ar.seq_len(s));
            let counted = self.ar.eq(n, m);
            self.fact(counted);
            other
        };
        let rep = self.ar.sym(K::VAL, sym::EMPTY);
        let vec = self.ar.mk(0, 1, &[same, rep]);
        Some(if string { self.ar.mk(0, 1, &[vec]) } else { vec })
    }

    pub fn cast(&mut self, v: T, from: Ty, to: Ty) -> T {
        let to_kind = self.bare(to).kind();
        match (self.bare(from).kind(), to_kind) {
            (TyKind::Int(_) | TyKind::Char, TyKind::Int(i)) => self.ar.wrap(i, v),
            (TyKind::Bool, TyKind::Int(_)) => {
                let (o, z) = (self.ar.int(1), self.ar.int(0));
                self.ar.ite(v, o, z)
            }
            (TyKind::Int(IntTy::U8), TyKind::Char) => v,
            (TyKind::Adt(..), TyKind::Int(i)) => {
                let n = self.variants(from);
                let t = self.ar.tag(v, n);
                self.ar.wrap(i, t)
            }
            (a, b) if a == b => v,
            _ => {
                let k = self.kind(to);
                self.app(Key::Prim("cast", Ty::tuple(&[from, to])), &[v], k)
            }
        }
    }

    pub fn intrinsic(&mut self, op: Intrinsic, targs: Tys, a: &[T], ret: Ty) -> Option<T> {
        let int = targs.first().and_then(|t| if let TyKind::Int(i) = self.bare(*t).kind() { Some(i) } else { None });
        Some(match (op, int) {
            (Intrinsic::PtrPeek | Intrinsic::PtrLoad, _) if self.memory.on => return self.held_at(a[0], targs[0]),
            (Intrinsic::RefLoad | Intrinsic::Likely | Intrinsic::Unlikely | Intrinsic::BlackBox, _) => a[0],
            (Intrinsic::StrBytes | Intrinsic::StrFromBytes, _) => {
                self.is_text_by_type(a[0], op == Intrinsic::StrBytes);
                a[0]
            }
            (Intrinsic::Min | Intrinsic::Max, Some(_)) => {
                let c = self.ar.le(a[0], a[1]);
                if op == Intrinsic::Min { self.ar.ite(c, a[0], a[1]) } else { self.ar.ite(c, a[1], a[0]) }
            }
            (Intrinsic::AddOverflow | Intrinsic::SubOverflow | Intrinsic::MulOverflow, Some(i)) => {
                let r = match op {
                    Intrinsic::AddOverflow => self.ar.add(a[0], a[1]),
                    Intrinsic::SubOverflow => self.ar.sub(a[0], a[1]),
                    _ => self.ar.mul(a[0], a[1]),
                };
                let ok = self.in_range(i, r);
                let (w, over) = (self.ar.wrap(i, r), self.ar.not(ok));
                self.ar.mk(0, 1, &[w, over])
            }
            (Intrinsic::AddCarry | Intrinsic::SubBorrow, Some(i)) => {
                let (zero, one) = (self.ar.int(0), self.ar.int(1));
                let carried = self.ar.ite(a[2], one, zero);
                let part = if op == Intrinsic::AddCarry { self.ar.add(a[0], a[1]) } else { self.ar.sub(a[0], a[1]) };
                let r = if op == Intrinsic::AddCarry { self.ar.add(part, carried) } else { self.ar.sub(part, carried) };
                let ok = self.in_range(i, r);
                let over = self.ar.not(ok);
                if i.signed() {
                    let w = self.ar.wrap(i, r);
                    return Some(self.ar.mk(0, 1, &[w, over]));
                }
                let all = 1i128 << i.bits();
                let turns = self.ar.ite(over, one, zero);
                let turned = self.ar.scale(if op == Intrinsic::AddCarry { all } else { -all }, turns);
                let w = self.fresh(targs[0], sym::EMPTY);
                let whole = self.ar.add(w, turned);
                let same = self.ar.eq(whole, r);
                self.fact_if_they_fit(i, &a[..2], same);
                self.ar.mk(0, 1, &[w, over])
            }
            (Intrinsic::MulWide, Some(i)) if !i.signed() => {
                let low = self.fresh(targs[0], sym::EMPTY);
                let high = self.fresh(targs[0], sym::EMPTY);
                let (product, above) = (self.ar.mul(a[0], a[1]), self.ar.scale(1i128 << i.bits(), high));
                let whole = self.ar.add(low, above);
                let same = self.ar.eq(whole, product);
                self.fact_if_they_fit(i, a, same);
                let zero = self.ar.int(0);
                for f in a {
                    let below = self.ar.lt(high, *f);
                    let (none, most) = (self.ar.le(*f, zero), self.ar.le(high, *f));
                    let known = self.ar.or(&[below, none]);
                    self.fact_if_they_fit(i, a, known);
                    self.fact_if_they_fit(i, a, most);
                }
                self.ar.mk(0, 1, &[low, high])
            }
            (Intrinsic::Clz | Intrinsic::Ctz | Intrinsic::Popcnt, Some(i)) if let Some(v) = self.ar.as_int(a[0]) => {
                let set = v as u128 & ((1 << i.bits()) - 1);
                let n = match op {
                    Intrinsic::Clz => set.leading_zeros() + i.bits() - 128,
                    Intrinsic::Ctz => set.trailing_zeros().min(i.bits()),
                    _ => set.count_ones(),
                };
                let k = self.kind(ret);
                let (r, n) = (self.app(Key::Prim(op.stated(), targs[0]), a, k), self.ar.int(n as i128));
                let f = self.ar.eq(r, n);
                self.fact(f);
                n
            }
            (Intrinsic::Clz | Intrinsic::Ctz | Intrinsic::Popcnt, _) => {
                let k = self.kind(ret);
                let r = self.app(Key::Prim(op.stated(), targs[0]), a, k);
                let top = self.ar.int(int.map_or(64, |i| i.bits()) as i128);
                let f = self.ar.le(r, top);
                self.fact(f);
                if let Some(i) = int
                    && op != Intrinsic::Popcnt
                {
                    let zero = self.ar.int(0);
                    let (none, within) = (self.ar.eq(a[0], zero), self.ar.lt(r, top));
                    let f = self.ar.or(&[none, within]);
                    self.fact_if_they_fit(i, a, f);
                    if !i.signed() {
                        self.first_bit(op, i, a[0], r, top);
                        self.bits_in_order(op, i, targs[0], a[0], (r, k));
                    }
                }
                r
            }
            (Intrinsic::ExtractBits | Intrinsic::DepositBits, Some(i)) => {
                let k = self.kind(ret);
                let r = self.app(Key::Prim(op.stated(), targs[0]), a, k);
                if !i.signed() {
                    let known = if op == Intrinsic::DepositBits {
                        self.ar.le(r, a[1])
                    } else {
                        let count = self.intrinsic(Intrinsic::Popcnt, targs, &a[1..], Ty::U32)?;
                        let (one, width) = (self.ar.int(1), self.ar.int(i.bits() as i128));
                        let most = self.ar.bit(Op::Shl, one, count);
                        let (all, below) = (self.ar.eq(count, width), self.ar.lt(r, most));
                        self.ar.or(&[all, below])
                    };
                    self.fact_if_they_fit(i, a, known);
                }
                r
            }
            (Intrinsic::SimdMask | Intrinsic::SimdMaskWide, _) => {
                let k = self.kind(ret);
                let r = self.app(Key::Prim(op.stated(), Ty::tuple(targs)), a, k);
                if let Some(lanes @ 0..64) = targs.get(1).and_then(|n| n.as_const()) {
                    let most = self.ar.int(1 << lanes);
                    let f = self.ar.lt(r, most);
                    self.fact(f);
                }
                r
            }
            (Intrinsic::Abs, Some(i)) => {
                let z = self.ar.int(0);
                let (c, n) = (self.ar.le(z, a[0]), self.ar.neg(a[0]));
                let r = self.ar.ite(c, a[0], n);
                self.ar.wrap(i, r)
            }
            (Intrinsic::SizeOf, _) => self.size_of(targs[0]),
            (Intrinsic::AlignOf, _) => self.align_of(targs[0]),
            (Intrinsic::OnCard, _) => {
                let k = self.kind(ret);
                self.app(Key::Prim(op.stated(), Ty::UNIT), &[], k)
            }
            (Intrinsic::IsCopy | Intrinsic::IsLinear | Intrinsic::OwnsMemory | Intrinsic::IsHidden | Intrinsic::TypeName | Intrinsic::TypeTable, _) => {
                let k = self.kind(ret);
                self.app(Key::Prim(op.stated(), targs.first().copied().unwrap_or(Ty::UNIT)), &[], k)
            }
            _ => return None,
        })
    }

    fn fact_if_they_fit(&mut self, i: IntTy, given: &[T], f: T) {
        let fit: Vec<T> = given.iter().map(|a| self.in_range(i, *a)).collect();
        let fit = self.ar.and(&fit);
        let f = self.ar.implies(fit, f);
        self.fact(f);
    }

    fn conjuncts(&self, w: T) -> Vec<T> {
        let (mut open, mut out) = (vec![w], vec![]);
        while let Some(t) = open.pop() {
            if self.ar.op(t) == Op::BitAnd && out.len() + open.len() < MOST_CONJUNCTS {
                open.extend([0, 1].map(|i| self.ar.arg(t, i)));
            } else {
                out.push(t);
            }
        }
        out
    }

    fn bits_in_order(&mut self, op: Intrinsic, i: IntTy, ty: Ty, w: T, (r, kind): (T, K)) {
        let (zero, one, last) = (self.ar.int(0), self.ar.int(1), self.ar.int(i.bits() as i128 - 1));
        let none = self.ar.eq(w, zero);
        let at = if op == Intrinsic::Ctz { r } else { self.ar.sub(last, r) };
        for k in [8, 16, 32].into_iter().filter(|k| *k < i.bits()) {
            let (wide, place) = (self.ar.int(1 << k), self.ar.int(k as i128));
            let (above, below) = (self.ar.le(wide, w), self.ar.lt(at, place));
            let f = self.ar.or(&[none, above, below]);
            self.fact_if_they_fit(i, &[w], f);
        }
        let all = self.conjuncts(w);
        if all.len() < 2 {
            return;
        }
        let ones = self.ar.int(int_bounds(i).1);
        for c in &all {
            let x = if op == Intrinsic::Ctz { *c } else { self.ar.sub(ones, *c) };
            let before = self.ar.sub(x, one);
            let before = self.ar.wrap(i, before);
            if !all.contains(&before) {
                continue;
            }
            let lowest = self.app(Key::Prim(Intrinsic::Ctz.stated(), ty), &[x], kind);
            let f = if op == Intrinsic::Ctz { self.ar.lt(lowest, r) } else { self.ar.lt(at, lowest) };
            let f = self.ar.or(&[none, f]);
            self.fact_if_they_fit(i, &[w, *c], f);
        }
    }

    fn first_bit(&mut self, op: Intrinsic, i: IntTy, w: T, r: T, top: T) {
        let (zero, one, two) = (self.ar.int(0), self.ar.int(1), self.ar.int(2));
        let last = self.ar.sub(top, one);
        let at = if op == Intrinsic::Ctz { r } else { self.ar.sub(last, r) };
        let j = self.ar.sym(K::MATH, sym::EMPTY);
        let mut bit = |i: T| {
            let v = self.ar.bit(Op::Shr, w, i);
            self.ar.rem(v, two)
        };
        let (here, there) = (bit(at), bit(j));
        let (none, set) = (self.ar.eq(w, zero), self.ar.eq(here, one));
        let f = self.ar.or(&[none, set]);
        self.fact_if_they_fit(i, &[w], f);
        let (low, high) = if op == Intrinsic::Ctz { (zero, self.ar.sub(at, one)) } else { (self.ar.add(at, one), last) };
        let range = [self.ar.le(low, j), self.ar.le(j, high)];
        let range = self.ar.and(&range);
        let clear = self.ar.eq(there, zero);
        let f = self.ar.implies(range, clear);
        let f = self.ar.forall(&[j], f);
        self.fact_if_they_fit(i, &[w], f);
    }

    pub fn watched(&mut self, def: DefId, keeps_orders: impl FnOnce(&mut Self) -> bool, args: &[T]) {
        if self.watch.as_ref().is_some_and(|w| w.family.binary_search(&def).is_ok()) {
            let path = self.path.clone();
            let path = self.ar.and(&path);
            let keeps_orders = keeps_orders(self);
            let w = self.watch.as_mut().unwrap();
            w.calls.push(Watched { to: def, path, args: args.to_vec(), in_a_step: w.in_a_step, keeps_orders });
        }
    }
    pub fn may_call_anything(&mut self) {
        let family = self.watch.as_ref().map_or_else(Arc::default, |w| w.family.clone());
        for d in family.iter().copied() {
            let Some(b) = self.sh.p.body(d) else { continue };
            let args: Vec<T> = b.params.iter().map(|l| self.fresh(b.locals[*l].ty, sym::EMPTY)).collect();
            self.watched(d, |o| !crate::law::relies_on_laws(o.sh, d), &args);
        }
    }
    pub fn call(&mut self, def: DefId, targs: Tys, args: &[T], ret: Ty) -> T {
        let p = self.sh.p;
        self.watched(def, |o| o.keeps_orders_of(def, targs), args);
        let Some(sig) = p.fns.get(&def) else {
            let k = self.kind(ret);
            return self.app(Key::Fn(def, targs), args, k);
        };
        if let Some(op) = sig.intrinsic
            && let Some(v) = self.intrinsic(op, targs, args, ret)
        {
            return v;
        }
        if self.memory.on && !p.states_of_memory(def) {
            if let Some(v) = self.follow(def, targs, args, 4) {
                return v;
            }
            let info = self.sh.info(def);
            if info.inline && info.deterministic && !info.recursive && !info.folded {
                let (v, ok) = self.open(def, targs, args);
                self.fact(ok);
                return v;
            }
        }
        if self.sh.info(def).varies {
            let r = self.fresh(ret, sym::EMPTY);
            self.takes_over(r, ret, args);
            return r;
        }
        if sig.flavor == FnFlavor::Ghost && !sig.has_body && p.states_of_memory(def) {
            return self.state(def, targs, args);
        }
        let ids = &self.sh.ids;
        if def == ids.identical {
            return self.ar.eq(args[0], args[1]);
        }
        let ids = &self.sh.ids;
        if def == ids.permutation {
            return self.ar.perm(args[0], args[1]);
        }
        if def == ids.is_boundary {
            let n = self.ar.seq_len_valid(args[0]);
            let ends = [self.ar.le(args[1], n), self.between_chars(args[0], args[1], n)];
            return self.ar.and(&ends);
        }
        if def == ids.sorted
            && let Some(key) = self.order_key(targs[0])
            && self.order(targs[0], true).is_some()
        {
            return self.ar.sorted(key, args[0]);
        }
        if let Some((t, im)) = self.sh.comparison_impl(def)
            && let Some(v) = self.comparison(t, p.defs[def].name, im.ty.subst(targs), args)
        {
            return v;
        }
        if let Some(v) = self.inline(def, targs, args) {
            return v;
        }
        if self.raw && !self.memory.on && self.reads_memory(def, targs) {
            return self.fresh(ret, sym::EMPTY);
        }
        let k = if sig.flavor == FnFlavor::Ghost { self.math_kind(ret) } else { self.kind(ret) };
        let r = self.app(Key::Fn(def, targs), args, k);
        let FnInfo { heavy, steps, .. } = self.sh.info(def);
        if (steps || heavy) && !self.at_run_time {
            self.claimed.insert(def);
        }
        self.layered |= heavy;
        if self.needs.is_some() && !self.in_math && heavy {
            let ran = self.ran(def, targs, args);
            self.need(Need::NoOverflow, ran);
        }
        if sig.flavor != FnFlavor::Ghost {
            self.array_len(r, ret);
        }
        if sig.flavor == FnFlavor::Ghost && self.may_be_told(args) && self.keeps_promise(def, targs, self.depth == 0) {
            self.told(def, targs, args, r, self.family.binary_search(&def).is_ok());
        }
        if sig.flavor == FnFlavor::Normal && !self.at_run_time && self.may_be_told(args) && crate::ends::has_a_word(self.sh, def) && self.keeps_promise(def, targs, false) && self.asks_for(def) && crate::ends::keeps_its_word(self.sh, def) {
            self.told(def, targs, args, r, false);
        }
        r
    }
    fn asks_for(&mut self, def: DefId) -> bool {
        let Some(p) = self.about else { return false };
        if self.asked.as_ref().is_none_or(|a| a.0 != p) {
            self.asked = Some((p, crate::ends::asked_by(self.sh, p)));
        }
        crate::ends::has_a_word(self.sh, def) && self.asked.as_ref().is_some_and(|a| a.1.contains(&def))
    }
    fn may_be_told(&self, args: &[T]) -> bool {
        self.depth < 3 && !self.ghost_calls && args.iter().all(|a| self.closed(*a))
    }
    fn told(&mut self, def: DefId, targs: Tys, args: &[T], result: T, only_here: bool) {
        let mark = self.side.len();
        let f = self.promise(def, targs, args, result);
        self.side.truncate(mark);
        let mut path = if only_here { self.path.clone() } else { vec![] };
        if self.sh.p.fns[&def].flavor == FnFlavor::Normal {
            for (p, a) in self.sh.p.fns[&def].params.iter().zip(args) {
                path.push(self.typed(*a, p.ty.subst(targs)));
            }
        }
        let path = self.ar.and(&path);
        let f = self.ar.implies(path, f);
        self.fact(f);
    }
    fn reads_memory(&self, def: DefId, targs: Tys) -> bool {
        let shows = |t: Ty| crate::shared::shows_contents(self.sh.p, t, &mut dream_base::FxHashSet::default());
        let is_said = self.sh.p.body(def).is_none_or(|b| b.value.0.is_none()) && self.sh.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost);
        !self.sh.p.states_of_memory(def) && (!is_said && !self.sh.info(def).deterministic || self.sh.p.fns.get(&def).is_some_and(|s| s.params.iter().any(|q| shows(q.ty.subst(targs)))))
    }
    fn keeps_promise(&mut self, def: DefId, targs: Tys, smaller: bool) -> bool {
        self.each_keeps_promise(def, targs, &[def], smaller)
    }
    fn each_keeps_promise(&mut self, def: DefId, targs: Tys, runs: &[DefId], smaller: bool) -> bool {
        let fine = match self.proving {
            Some(_) if runs.iter().any(|d| self.family.binary_search(d).is_ok()) => smaller && self.in_body,
            Some(p) => !runs.iter().any(|d| self.sh.reaches(*d, p)),
            None => true,
        };
        let ends = |d: &DefId| !self.sh.info(*d).recursive || crate::law::terminates_somehow(self.sh, *d);
        fine && self.watch.is_none() && runs.iter().all(ends) && self.is_told(def, targs)
    }
    fn promise(&mut self, def: DefId, targs: Tys, args: &[T], result: T) -> T {
        let mut all = vec![];
        for s in self.sh.contracts(def, targs) {
            let mut fr = self.frame(&s, args);
            fr.old = fr.env.clone();
            if s.body.result_local.0.is_some() {
                fr.env[s.body.result_local.0.0 as usize] = result;
            }
            self.depth += 1;
            let (r, e) = self.unasked(|o| {
                let r: Vec<T> = s.body.requires.iter().map(|e| o.eval(&mut fr, *e)).collect();
                let e: Vec<T> = s.body.ensures.iter().map(|e| o.eval(&mut fr, *e)).collect();
                (r, e)
            });
            self.depth -= 1;
            let (r, e) = (self.ar.and(&r), self.ar.and(&e));
            let fits = self.fits(s.body, s.targs, args);
            let e = self.ar.implies(fits, e);
            all.push(self.ar.implies(r, e));
        }
        self.ar.and(&all)
    }
    pub fn frame(&mut self, s: &Source<'p>, args: &[T]) -> Frame<'p> {
        let mut fr = Frame::new(s.def, s.body, s.targs);
        for (l, a) in s.body.params.iter().zip(&args[s.skip..]) {
            fr.env[l.0 as usize] = *a;
        }
        fr
    }
    pub fn comparison(&mut self, trait_: DefId, name: Symbol, t: Ty, a: &[T]) -> Option<T> {
        let (ids, name) = (&self.sh.ids, name.as_str());
        if trait_ == ids.eq {
            let e = match name {
                "eq" | "ne" => self.equal(a[0], a[1], t),
                _ => return None,
            };
            return Some(if name == "ne" { self.ar.not(e) } else { e });
        }
        if trait_ != ids.ord {
            return None;
        }
        let op = match name {
            "cmp" => return self.ordering(a[0], a[1], t),
            "lt" => BinOp::Lt,
            "le" => BinOp::Le,
            "gt" => BinOp::Gt,
            "ge" => BinOp::Ge,
            _ => return None,
        };
        self.order(t, true)?;
        Some(self.ordered(op, a[0], a[1], t))
    }
    fn compares_steadily_with(&self, def: DefId, targs: Tys) -> bool {
        let Some(sig) = self.sh.p.fns.get(&def).filter(|_| !targs.is_empty()) else { return true };
        self.orders_given(&sig.generics.bounds, targs).is_some_and(|all| all.into_iter().all(|(t, _)| self.sh.compares_steadily(self.bare(t))))
    }
    pub fn gives_the_same_again(&self, method: DefId, targs: Tys) -> bool {
        !self.raw && !self.sh.p.services.contains_key(&self.sh.p.defs[method].parent) && self.sh.info(method).steady_in_all && self.compares_steadily_with(method, targs)
    }
    pub fn runs(&self, def: DefId, targs: Tys) -> bool {
        let p = self.sh.p;
        let (parent, name) = (p.defs[def].parent, p.defs[def].name);
        if p.services.contains_key(&parent) {
            return false;
        }
        if !self.compares_steadily_with(def, targs) {
            return false;
        }
        let Some(t) = p.traits.get(&parent) else { return true };
        let n = t.generics.params.len();
        let found = resolve::find_impl_in(p, &self.bounds, parent, self.bare(targs[0]), intern_tys(&targs[1..n]), 0);
        found.is_some_and(|(im, _)| !p.impls[&im].methods.contains_key(&name))
    }
    fn is_shut(&self, def: DefId) -> bool {
        self.sh.info(def).folded && self.home != Some(self.sh.p.module_of(def))
    }
    pub fn folded_call(&self, ar: &Arena, t: T) -> Option<DefId> {
        match self.keys.get((ar.payload(t) as usize).checked_sub(16)?)? {
            Key::Fn(def, _) if ar.op(t) == Op::App && self.is_shut(*def) => Some(*def),
            _ => None,
        }
    }
    pub fn ran(&mut self, def: DefId, targs: Tys, args: &[T]) -> T {
        self.layered = true;
        self.app(Key::Ran(def, targs), args, K::BOOL)
    }
    fn typed(&mut self, v: T, t: Ty) -> T {
        let t = self.bare(t);
        match t.kind() {
            TyKind::Int(i) => self.in_range(i, v),
            _ if !self.ar.node(v).loose => Arena::TRUE,
            TyKind::Tuple(_) | TyKind::Adt(..) if self.variants(t) == 1 && !self.is_vec(t) && self.ar.op(v) != Op::App => {
                let fields: Vec<T> = (0..self.field_count(t, 0))
                    .map(|i| {
                        let p = self.field_proj(t, 0, i);
                        let x = self.get(v, p);
                        if self.ar.node(x).loose { self.typed(x, self.field_ty(t, 0, i)) } else { Arena::TRUE }
                    })
                    .collect();
                self.ar.and(&fields)
            }
            _ => Arena::FALSE,
        }
    }
    pub fn inline(&mut self, def: DefId, targs: Tys, args: &[T]) -> Option<T> {
        let info = self.sh.info(def);
        if !info.inline || info.recursive || info.heavy || info.folded || info.steps || self.depth >= INLINE_DEPTH || !self.runs(def, targs) {
            return None;
        }
        let in_math = self.in_math;
        let (v, fits, ends) = self.open_parts(def, targs, args);
        if self.needs.is_some() && !in_math {
            self.need(Need::NoOverflow, fits);
            self.need(Need::Ends, ends);
            return Some(v);
        }
        let ok = self.ar.and(&[fits, ends]);
        if ok == Arena::TRUE {
            return Some(v);
        }
        if self.sh.p.fns[&def].flavor != FnFlavor::Ghost {
            self.gap(Lack::Result(def), ends);
        }
        let other = self.named(def, targs, args, self.sh.p.fns[&def].ret.subst(targs));
        Some(self.ar.ite(ok, v, other))
    }
    pub fn held_by_a_box(&self, t: T) -> Option<Ty> {
        match self.keys.get((self.ar.payload(t) as usize).checked_sub(OWN_KEYS)?)? {
            Key::Fn(def, targs) if *def == self.sh.ids.boxed[0] => Some(targs[0]),
            _ => None,
        }
    }
    pub fn named(&mut self, def: DefId, targs: Tys, args: &[T], ret: Ty) -> T {
        let k = self.kind(ret);
        self.app(Key::Fn(def, targs), args, k)
    }
    pub fn open(&mut self, def: DefId, targs: Tys, args: &[T]) -> (T, T) {
        let (v, fits, ends) = self.open_parts(def, targs, args);
        (v, self.ar.and(&[fits, ends]))
    }
    fn open_parts(&mut self, def: DefId, targs: Tys, args: &[T]) -> (T, T, T) {
        let body = self.sh.p.body(def).unwrap();
        let mut fr = self.frame(&Source { def, body, targs, requires: false, skip: 0, own_words: false }, args);
        let path = std::mem::take(&mut self.path);
        let (needs, gaps, site, granted) = (self.needs.replace(vec![]), self.gaps.take(), self.site, self.granted);
        self.depth += 1;
        fr.math = self.sh.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost);
        let v = self.eval(&mut fr, body.value.0);
        self.depth -= 1;
        self.path = path;
        let inner = std::mem::replace(&mut self.needs, needs).unwrap();
        (self.gaps, self.site, self.granted) = (gaps, site, granted);
        let mut of = |overflow: bool| {
            let conds: Vec<T> = inner.iter().filter(|n| (n.0 == Need::NoOverflow) == overflow).map(|n| n.1).collect();
            self.ar.and(&conds)
        };
        let (fits, ends) = (of(true), of(false));
        (v, fits, ends)
    }
    pub fn trait_call(&mut self, method: DefId, args_ty: Tys, args: &[T], ret: Ty) -> T {
        let p = self.sh.p;
        let trait_ = p.defs[method].parent;
        if let Some(v) = self.comparison(trait_, p.defs[method].name, args_ty[0], args) {
            return v;
        }
        if matches!(self.bare(args_ty[0]).kind(), TyKind::Any(_))
            && let Some((t, v)) = self.seen_behind(args[0])
        {
            let (mut tys, mut vals) = (args_ty.to_vec(), args.to_vec());
            (tys[0], vals[0]) = (t, v);
            return self.trait_call(method, intern_tys(&tys), &vals, ret);
        }
        let n = p.traits[&trait_].generics.params.len();
        if let Some((im, iargs)) = resolve::find_impl_in(p, &self.bounds, trait_, self.bare(args_ty[0]), intern_tys(&args_ty[1..n]), 0) {
            let (f, fargs) = match p.impls[&im].methods.get(&p.defs[method].name) {
                Some(f) => {
                    let mut v = iargs.to_vec();
                    v.extend_from_slice(&args_ty[n..]);
                    (*f, intern_tys(&v))
                }
                None => (method, args_ty),
            };
            return self.call(f, fargs, args, ret);
        }
        if self.sh.may_vary(method, args_ty) {
            let r = self.fresh(ret, sym::EMPTY);
            self.takes_over(r, ret, args);
            return r;
        }
        let sig = &p.fns[&method];
        let is_ghost = sig.flavor == FnFlavor::Ghost;
        let k = if is_ghost { self.math_kind(ret) } else { self.kind(ret) };
        let r = self.app(Key::Fn(method, args_ty), args, k);
        if is_ghost && sig.has_contracts && self.may_be_told(args) {
            let runs = self.sh.may_run(method, args_ty);
            if self.each_keeps_promise(method, args_ty, &runs, self.depth == 0) {
                self.told(method, args_ty, args, r, runs.iter().any(|d| self.family.binary_search(d).is_ok()));
            }
        }
        r
    }
}

pub struct Unfolder<'a, 'p> {
    pub sh: &'p Shared<'p>,
    pub ops: &'a mut Ops<'p>,
}
impl Unfolder<'_, '_> {
    fn unfold_valid(&mut self, ar: &mut Arena, app: T, t: Ty, is_whole: bool) -> Option<T> {
        let v = ar.arg(app, 0);
        std::mem::swap(ar, &mut self.ops.ar);
        let (side, bound) = (std::mem::take(&mut self.ops.side), std::mem::take(&mut self.ops.bound));
        let inside = match self.ops.defined(app) {
            Some(by) => Some(by.goal),
            None if !is_whole => self.ops.but_unfolded(app, t),
            None => self.ops.valid_unfolded(v, t),
        };
        let same = inside.map(|x| self.ops.ar.iff(app, x));
        (self.ops.side, self.ops.bound) = (side, bound);
        std::mem::swap(ar, &mut self.ops.ar);
        same
    }
}
impl Unfold for Unfolder<'_, '_> {
    fn opened(&self, ar: &Arena, app: T) -> Opened {
        let key = (ar.payload(app) as usize).checked_sub(16).and_then(|i| self.ops.keys.get(i));
        match key {
            Some(Key::Fn(def, _)) => match self.sh.info(*def) {
                FnInfo { steps: true, .. } => Opened::Steps,
                FnInfo { heavy: true, .. } | FnInfo { folded: true, .. } => Opened::Large,
                _ => Opened::Always,
            },
            Some(Key::Prim("valid" | crate::valid::BUT, _)) => Opened::Large,
            _ => Opened::Always,
        }
    }
    fn unfold(&mut self, ar: &mut Arena, app: T) -> Option<T> {
        let key = *self.ops.keys.get((ar.payload(app) as usize).checked_sub(16)?)?;
        let (def, targs) = match key {
            Key::Fn(def, targs) => (def, targs),
            Key::Prim("valid" | crate::valid::BUT, t) if self.ops.is_kept_shut(t) => return None,
            Key::Prim("valid", t) => return self.unfold_valid(ar, app, t, true),
            Key::Prim(crate::valid::BUT, t) => return self.unfold_valid(ar, app, t, false),
            _ => return None,
        };
        let sig = self.sh.p.fns.get(&def)?;
        let info = self.sh.info(def);
        if let Some(known) = self.ops.unfolded.get(&app) {
            return Some(*known);
        }
        if info.steps && !self.ops.claimed.contains(&def) || self.ops.is_shut(def) || !info.recursive && !info.heavy && !info.steps && !info.folded || !info.inline || info.recursive && !self.ops.terminates_with(def, targs) || !self.ops.runs(def, targs) {
            return None;
        }
        let args = ar.args(app).to_vec();
        std::mem::swap(ar, &mut self.ops.ar);
        let (side, bound) = (std::mem::take(&mut self.ops.side), std::mem::take(&mut self.ops.bound));
        self.ops.at_run_time = sig.flavor != FnFlavor::Ghost && !self.ops.claimed.contains(&def);
        let (v, ok) = self.ops.open(def, targs, &args);
        self.ops.at_run_time = false;
        let mut within = vec![];
        for (p, a) in sig.params.iter().zip(&args) {
            within.push(self.ops.typed(*a, p.ty.subst(targs)));
        }
        within.push(ok);
        let (mut g, mut defined) = (self.ops.ar.and(&within), Arena::TRUE);
        if info.heavy {
            let ran = self.ops.ran(def, targs, &args);
            defined = self.ops.ar.iff(ran, g);
            g = ran;
        }
        let e = if self.ops.ar.sort(app) == self.ops.ar.sort(v) { self.ops.ar.eq(app, v) } else { Arena::TRUE };
        let mut r = self.ops.ar.implies(g, e);
        r = self.ops.ar.and(&[defined, r]);
        if sig.flavor == FnFlavor::Ghost && self.ops.keeps_promise(def, targs, false) {
            let promise = self.ops.promise(def, targs, &args, app);
            let promise = self.ops.ar.implies(g, promise);
            r = self.ops.ar.and(&[r, promise]);
        }
        self.ops.side = side;
        self.ops.bound = bound;
        std::mem::swap(ar, &mut self.ops.ar);
        self.ops.unfolded.insert(app, r);
        Some(r)
    }
}
