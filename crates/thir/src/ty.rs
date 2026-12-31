use crate::program::DefId;
use dream_base::hash::StableHasher;
use dream_base::ids::Ids;
use dream_base::image::{Root, Saved, lasting, lasting_room};
use dream_base::lock::Lock;
use std::alloc::Layout;
use dream_base::{FxHashMap, Symbol};
use std::cell::Cell;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicPtr, AtomicU32, Ordering};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct Ty(pub u32);
pub type Tys = &'static [Ty];

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
#[repr(u8)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    Isize,
    U8,
    U16,
    U32,
    U64,
    Usize,
}
impl IntTy {
    pub fn signed(self) -> bool {
        self <= IntTy::Isize
    }
    pub fn bits(self) -> u32 {
        [8, 16, 32, 64, dream_base::word::bits()][self as usize % 5]
    }
    pub fn name(self) -> &'static str {
        ["i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize"][self as usize]
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum FloatTy {
    F32,
    F64,
    F16,
}
impl FloatTy {
    pub fn bytes(self) -> u32 {
        [4, 8, 2][self as usize]
    }
    pub fn name(self) -> &'static str {
        ["f32", "f64", "f16"][self as usize]
    }
    pub fn nearest(self, v: f64) -> f64 {
        match self {
            FloatTy::F16 => dream_base::half::nearest(v),
            FloatTy::F32 => v as f32 as f64,
            FloatTy::F64 => v,
        }
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Mode {
    Read,
    Mut,
    Move,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum FnKind {
    Many,
    Once,
    Owned,
    Single,
    Address,
}
impl FnTy {
    pub fn runs_once(&self) -> Ty {
        Ty::func_from(FnKind::Single, self.params, self.ret, self.needs, self.fails, self.from)
    }
}
impl FnKind {
    pub fn written(self) -> &'static str {
        match self {
            FnKind::Many => "",
            FnKind::Once | FnKind::Single => "once ",
            FnKind::Owned => "move ",
            FnKind::Address => "static ",
        }
    }
    pub fn is_owned(self) -> bool {
        matches!(self, FnKind::Owned | FnKind::Single)
    }
    pub fn of_a_closure(self) -> FnKind {
        if self == FnKind::Single { FnKind::Owned } else { self }
    }
    pub fn is_borrowed(self) -> bool {
        matches!(self, FnKind::Many | FnKind::Once)
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FnTy {
    pub kind: FnKind,
    pub params: &'static [(Mode, Ty)],
    pub ret: Ty,
    pub needs: Tys,
    pub fails: Tys,
    pub from: &'static [Origin],
    pub like: DefId,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Origin {
    pub into: u32,
    pub from: u32,
}
impl Origin {
    pub const RESULT: u32 = u32::MAX;
    pub const ERROR: u32 = u32::MAX - 1;
    pub const MOST: usize = 31;
    pub const ALLOC: u32 = 1 << 31;
    pub fn in_types(from: &[Origin]) -> Vec<Origin> {
        from.iter().filter(|o| o.into != Origin::ERROR && o.from != Origin::ALLOC).map(|o| Origin { from: o.from & !Origin::ALLOC, ..*o }).collect()
    }
    pub fn is_given_back(self) -> bool {
        self.into >= Origin::ERROR
    }
    pub fn is_filled(self) -> bool {
        !self.is_given_back() && self.from != 0
    }
    pub fn is_asked(self) -> bool {
        !self.is_given_back() && self.from == 0
    }
    pub fn asks(from: &[Origin], param: usize) -> bool {
        from.iter().any(|o| o.is_asked() && o.into as usize == param)
    }
    pub fn asks_no_more(from: &[Origin], than: &[Origin]) -> bool {
        from.iter().all(|o| !o.is_asked() || than.contains(o))
    }
    pub fn fits(from: &[Origin], wanted: &[Origin]) -> bool {
        let same = |a: &[Origin], b: &[Origin]| a.iter().all(|o| o.is_asked() || b.contains(o));
        Origin::asks_no_more(from, wanted) && same(from, wanted) && same(wanted, from)
    }
    pub fn covers(told: &[Origin], done: &[Origin], params: usize) -> bool {
        let all = (1u32 << params.min(Origin::MOST)) - 1;
        let result = Origin::of(done, Origin::RESULT).unwrap_or(all);
        let is_told = |into: u32, from: u32| Origin::of(told, into).map_or(into == Origin::RESULT, |t| from & !t == 0);
        Origin::asks_no_more(done, told) && is_told(Origin::RESULT, result) && done.iter().all(|o| is_told(o.into, o.from))
    }
    pub fn of(from: &[Origin], into: u32) -> Option<u32> {
        from.iter().find(|c| c.into == into).map(|c| c.from)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TyKind {
    Error,
    Never,
    Bool,
    Char,
    Int(IntTy),
    Float(FloatTy),
    Str,
    Slice(Ty),
    Array(Ty, Ty),
    Tuple(Tys),
    Adt(DefId, Tys),
    Fn(&'static FnTy),
    Closure(DefId, u32, Tys),
    Opaque(DefId, Tys),
    MutRef(Ty),
    View(Ty),
    Ptr(Ty),
    Simd(Ty, Ty),
    ErrorSet(Tys),
    ConstInt(i128),
    Service(DefId, Tys),
    Any(Tys),
    Param(u32, Symbol),
    Assoc { of: Ty, trait_: DefId, args: Tys, name: Symbol },
    Infer(u32),
}

pub mod flags {
    pub const PARAM: u16 = 1;
    pub const INFER: u16 = 2;
    pub const ASSOC: u16 = 4;
    pub const ERROR: u16 = 8;
    pub const OPAQUE: u16 = 16;
    pub const VIEW: u16 = 64;
    pub const CLOSURE: u16 = 32;
    pub const PTR: u16 = 128;
    pub const SINGLE: u16 = 256;
}

#[derive(Clone, Copy)]
struct Entry {
    kind: TyKind,
    flags: u16,
    size: u32,
}
const SHARDS: usize = 32;
const BASE: usize = 1024;
struct Interner {
    shards: [Lock<Ids>; SHARDS],
    lists: [Lock<FxHashMap<Tys, ()>>; SHARDS],
    chunks: [AtomicPtr<Entry>; 22],
    next: AtomicU32,
}
macro_rules! common {
    ($($name:ident = $kind:expr),* $(,)?) => {
        #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
        #[repr(u32)]
        enum CommonIdx { $($name),* }
        pub const C_FUNCTION_NAME: &str = "foreign fn";

impl Ty { $(pub const $name: Ty = Ty((CommonIdx::$name as u32) << 1 | (CommonIdx::$name as u32 == 0) as u32);)* }
        const COMMON: &[TyKind] = &[$($kind),*];
    };
}
common! {
    ERROR = TyKind::Error, NEVER = TyKind::Never, BOOL = TyKind::Bool, CHAR = TyKind::Char, STR = TyKind::Str, UNIT = TyKind::Tuple(&[]),
    I8 = TyKind::Int(IntTy::I8), I16 = TyKind::Int(IntTy::I16), I32 = TyKind::Int(IntTy::I32), I64 = TyKind::Int(IntTy::I64), ISIZE = TyKind::Int(IntTy::Isize),
    U8 = TyKind::Int(IntTy::U8), U16 = TyKind::Int(IntTy::U16), U32 = TyKind::Int(IntTy::U32), U64 = TyKind::Int(IntTy::U64), USIZE = TyKind::Int(IntTy::Usize),
    F32 = TyKind::Float(FloatTy::F32), F64 = TyKind::Float(FloatTy::F64), F16 = TyKind::Float(FloatTy::F16),
}

static INTERNER: Root<Interner> = Root::new(|| {
    let i = Interner {
        shards: std::array::from_fn(|_| Lock::default()),
        lists: std::array::from_fn(|_| Lock::default()),
        chunks: std::array::from_fn(|_| AtomicPtr::new(std::ptr::null_mut())),
        next: AtomicU32::new(0),
    };
    for (n, k) in COMMON.iter().enumerate() {
        assert_eq!(i.intern_shared(*k, hash_of(k)).0 as usize >> 1, n);
    }
    i
});

fn copies<T: Clone, const N: usize>(shards: &[Lock<T>; N]) -> [Lock<T>; N] {
    shards.each_ref().map(|s| Lock::new(s.lock().clone()))
}
impl Clone for Interner {
    fn clone(&self) -> Interner {
        Interner { shards: copies(&self.shards), lists: copies(&self.lists), chunks: self.chunks.each_ref().map(|c| AtomicPtr::new(c.load(Ordering::Acquire))), next: AtomicU32::new(self.next.load(Ordering::Acquire)) }
    }
}
#[derive(Default)]
struct FnTypes(Lock<FxHashMap<u64, Vec<&'static FnTy>>>);
impl Clone for FnTypes {
    fn clone(&self) -> FnTypes {
        FnTypes(Lock::new(self.0.lock().clone()))
    }
}
static FNS: Root<FnTypes> = Root::new(FnTypes::default);

pub fn settle() {
    INTERNER.settle();
    FNS.settle();
}

pub fn saved() -> [&'static dyn Saved; 2] {
    [&INTERNER, &FNS]
}

const RECENT_SLOTS: usize = 512;
struct Recent {
    kinds: [Cell<u32>; RECENT_SLOTS],
    lists: [Cell<Option<Tys>>; RECENT_SLOTS],
}
unsafe impl Sync for Recent {}
static NOTHING_RECENT: Recent = Recent { kinds: [const { Cell::new(0) }; RECENT_SLOTS], lists: [const { Cell::new(None) }; RECENT_SLOTS] };
struct Owned(Cell<*mut Recent>);
impl Owned {
    fn forget(&self) {
        RECENT.set(&NOTHING_RECENT);
        let own = self.0.replace(std::ptr::null_mut());
        if !own.is_null() {
            drop(unsafe { Box::from_raw(own) });
        }
    }
}
impl Drop for Owned {
    fn drop(&mut self) {
        self.forget();
    }
}
thread_local! {
    static RECENT: Cell<*const Recent> = const { Cell::new(&NOTHING_RECENT) };
    static OWNED: Owned = const { Owned(Cell::new(std::ptr::null_mut())) };
}
fn recent() -> &'static Recent {
    unsafe { &*RECENT.get() }
}
#[cold]
fn recent_of_this_thread() -> Option<&'static Recent> {
    OWNED.try_with(|owned| {
        let own = dream_base::alloc::apart(|| Box::into_raw(unsafe { Box::<Recent>::new_zeroed().assume_init() }));
        owned.0.set(own);
        RECENT.set(own);
        unsafe { &*own }
    }).ok()
}
fn note_recent(put: impl FnOnce(&Recent)) {
    let r = recent();
    if let Some(r) = if std::ptr::eq(r, &NOTHING_RECENT) { recent_of_this_thread() } else { Some(r) } {
        put(r);
    }
}
pub fn forget_the_recent() {
    OWNED.with(Owned::forget);
}

fn hash_of(k: &TyKind) -> u64 {
    let mut h = dream_base::hash::FxHasher::default();
    k.hash(&mut h);
    h.finish()
}
fn locate(id: u32) -> (usize, usize) {
    let v = id as usize / BASE + 1;
    let k = usize::BITS as usize - 1 - v.leading_zeros() as usize;
    (k, id as usize - BASE * ((1 << k) - 1))
}

impl Interner {
    #[inline]
    fn entry(&self, id: u32) -> &'static Entry {
        let (k, o) = locate(id >> 1);
        unsafe { &*self.chunks[k].load(Ordering::Acquire).add(o) }
    }
    fn intern(&self, kind: TyKind) -> Ty {
        let h = hash_of(&kind);
        let slot = h as usize >> 7 & (RECENT_SLOTS - 1);
        let t = Ty(recent().kinds[slot].get() ^ Ty::ERROR.0);
        if self.entry(t.0).kind == kind {
            return t;
        }
        let t = self.intern_shared(kind, h);
        note_recent(|r| r.kinds[slot].set(t.0 ^ Ty::ERROR.0));
        t
    }
    fn intern_shared(&self, kind: TyKind, h: u64) -> Ty {
        let mut g = self.shards[h as usize >> 17 & (SHARDS - 1)].lock();
        let short = (h >> 32) as u32;
        if let Some(t) = g.find(short, |t| self.entry(t).kind == kind) {
            return Ty(t);
        }
        let flags = self.flags_of(&kind);
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        let (k, o) = locate(id);
        let mut p = self.chunks[k].load(Ordering::Acquire);
        if p.is_null() {
            let fresh = lasting_room(Layout::array::<Entry>(BASE << k).unwrap()).cast::<Entry>();
            p = match self.chunks[k].compare_exchange(std::ptr::null_mut(), fresh, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => fresh,
                Err(c) => c,
            };
        }
        unsafe { p.add(o).write(Entry { kind, flags, size: self.size_of(&kind) }) };
        let t = Ty(id << 1 | (flags != 0) as u32);
        g.insert(short, t.0);
        t
    }
    fn size_of(&self, k: &TyKind) -> u32 {
        let f = |t: Ty| self.entry(t.0).size;
        let l = |ts: Tys| ts.iter().fold(0u32, |a, t| a.saturating_add(f(*t)));
        let parts = match *k {
            TyKind::Slice(t) | TyKind::MutRef(t) | TyKind::Ptr(t) | TyKind::View(t) => f(t),
            TyKind::Array(t, n) | TyKind::Simd(t, n) => f(t).saturating_add(f(n)),
            TyKind::Tuple(ts) | TyKind::Adt(_, ts) | TyKind::ErrorSet(ts) | TyKind::Service(_, ts) | TyKind::Any(ts) | TyKind::Closure(_, _, ts) | TyKind::Opaque(_, ts) => l(ts),
            TyKind::Assoc { of, args, .. } => f(of).saturating_add(l(args)),
            TyKind::Fn(ft) => ft.params.iter().fold(f(ft.ret).saturating_add(l(ft.needs)).saturating_add(l(ft.fails)), |a, (_, t)| a.saturating_add(f(*t))),
            _ => 0,
        };
        parts.saturating_add(1)
    }
    fn flags_of(&self, k: &TyKind) -> u16 {
        let f = |t: Ty| self.entry(t.0).flags;
        let l = |ts: Tys| ts.iter().fold(0, |a, t| a | f(*t));
        match *k {
            TyKind::Error => flags::ERROR,
            TyKind::Param(..) => flags::PARAM,
            TyKind::Infer(_) => flags::INFER,
            TyKind::Slice(t) | TyKind::MutRef(t) => f(t),
            TyKind::Ptr(t) => f(t) | flags::PTR,
            TyKind::View(t) => f(t) | flags::VIEW,
            TyKind::Array(t, n) | TyKind::Simd(t, n) => f(t) | f(n),
            TyKind::Tuple(ts) | TyKind::Adt(_, ts) | TyKind::ErrorSet(ts) | TyKind::Service(_, ts) | TyKind::Any(ts) => l(ts),
            TyKind::Closure(_, _, ts) => l(ts) | flags::CLOSURE,
            TyKind::Opaque(_, ts) => l(ts) | flags::OPAQUE,
            TyKind::Assoc { of, args, .. } => f(of) | l(args) | flags::ASSOC,
            TyKind::Fn(ft) => ft.params.iter().fold(f(ft.ret) | l(ft.needs) | l(ft.fails), |a, (_, t)| a | f(*t)) | if ft.kind == FnKind::Single { flags::SINGLE } else { 0 },
            _ => 0,
        }
    }
}

pub fn intern_tys(ts: &[Ty]) -> Tys {
    if ts.is_empty() {
        return &[];
    }
    let h = ts.iter().fold(ts.len() as u64, |h, t| (h.rotate_left(5) ^ t.0 as u64).wrapping_mul(0x517c_c1b7_2722_0a95)) >> 32;
    let slot = h as usize & (RECENT_SLOTS - 1);
    if let Some(l) = recent().lists[slot].get().filter(|l| *l == ts) {
        return l;
    }
    let mut g = INTERNER.get().lists[h as usize >> 16 & (SHARDS - 1)].lock();
    let l = match g.get_key_value(ts) {
        Some((k, _)) => *k,
        None => {
            let l: Tys = lasting(ts);
            g.insert(l, ());
            l
        }
    };
    drop(g);
    note_recent(|r| r.lists[slot].set(Some(l)));
    l
}

impl Ty {
    pub fn as_stored(self) -> Ty {
        match self.kind() {
            TyKind::Fn(f) if f.kind == FnKind::Once => Ty::func_like(FnKind::Single, f.params, f.ret, f.needs, f.fails, f.from, f.like),
            _ => self,
        }
    }
    pub fn known() -> usize {
        INTERNER.get().next.load(Ordering::Acquire) as usize
    }
    #[inline]
    pub fn place(self) -> usize {
        self.0 as usize >> 1
    }
    #[inline]
    pub fn new(k: TyKind) -> Ty {
        INTERNER.get().intern(k)
    }
    #[inline]
    pub fn kind(self) -> TyKind {
        INTERNER.get().entry(self.0).kind
    }
    #[inline]
    pub fn flags(self) -> u16 {
        INTERNER.get().entry(self.0).flags
    }
    pub fn size(self) -> u32 {
        INTERNER.get().entry(self.0).size
    }
    #[inline]
    pub fn has(self, f: u16) -> bool {
        self.0 & 1 != 0 && self.flags() & f != 0
    }
    pub fn slice(t: Ty) -> Ty {
        Ty::new(TyKind::Slice(t))
    }
    pub fn array(t: Ty, n: u64) -> Ty {
        Ty::new(TyKind::Array(t, Ty::const_int(n as i128)))
    }
    pub fn const_int(n: i128) -> Ty {
        Ty::new(TyKind::ConstInt(n))
    }
    pub fn tuple(ts: &[Ty]) -> Ty {
        Ty::new(TyKind::Tuple(intern_tys(ts)))
    }
    pub fn adt(d: DefId, args: &[Ty]) -> Ty {
        Ty::new(TyKind::Adt(d, intern_tys(args)))
    }
    pub fn lent_behind(self) -> Ty {
        match self.kind() {
            TyKind::Any(ts) if !self.is_lent_behind() => Ty::new(TyKind::Any(intern_tys(&[ts, &[Ty::UNIT]].concat()))),
            _ => self,
        }
    }
    #[inline]
    pub fn has_no_parts(self) -> bool {
        self.0 >> 1 < COMMON.len() as u32
    }
    #[inline]
    pub fn is_lent_behind(self) -> bool {
        !self.has_no_parts() && matches!(self.kind(), TyKind::Any([.., last]) if *last == Ty::UNIT)
    }
    pub fn as_kept_behind(self) -> Ty {
        match self.kind() {
            TyKind::Any([ts @ .., last]) if *last == Ty::UNIT => Ty::new(TyKind::Any(ts)),
            _ => self,
        }
    }
    pub fn lies_apart(self) -> bool {
        matches!(self.kind(), TyKind::Slice(_)) || self.is_lent_behind()
    }
    pub fn mut_ref(t: Ty) -> Ty {
        Ty::new(TyKind::MutRef(t))
    }
    pub fn view(t: Ty) -> Ty {
        if t.always_copy() || matches!(t.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Error | TyKind::Never) { t } else { Ty::new(TyKind::View(t)) }
    }
    pub fn always_copy(self) -> bool {
        match self.kind() {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Str | TyKind::Slice(_) | TyKind::Ptr(_) | TyKind::Simd(..) | TyKind::View(_) => true,
            TyKind::Array(t, _) => t.always_copy(),
            TyKind::Tuple(ts) => ts.iter().all(|t| t.always_copy()),
            _ => false,
        }
    }
    pub fn erase_views(self) -> Ty {
        if !self.has(flags::VIEW) {
            return self;
        }
        match self.kind() {
            TyKind::View(t) => t.erase_views(),
            _ => self.map(&mut |t| t.erase_views()),
        }
    }
    pub fn ptr(t: Ty) -> Ty {
        Ty::new(TyKind::Ptr(t))
    }
    pub fn param(i: u32, name: Symbol) -> Ty {
        Ty::new(TyKind::Param(i, name))
    }
    pub fn func(kind: FnKind, params: &[(Mode, Ty)], ret: Ty, needs: &[Ty], fails: &[Ty]) -> Ty {
        Ty::func_from(kind, params, ret, needs, fails, &[])
    }
    pub fn func_from(kind: FnKind, params: &[(Mode, Ty)], ret: Ty, needs: &[Ty], fails: &[Ty], from: &[Origin]) -> Ty {
        Ty::func_like(kind, params, ret, needs, fails, from, DefId::NONE)
    }
    pub fn func_like(kind: FnKind, params: &[(Mode, Ty)], ret: Ty, needs: &[Ty], fails: &[Ty], from: &[Origin], like: DefId) -> Ty {
        let (needs, fails) = (intern_tys(needs), error_list(fails));
        let mut h = dream_base::hash::FxHasher::default();
        (kind, params, ret, needs, fails, from, like).hash(&mut h);
        let mut g = FNS.get().0.lock();
        let bucket = g.entry(h.finish()).or_default();
        let same = |f: &&&'static FnTy| f.kind == kind && f.params == params && f.ret == ret && f.needs == needs && f.fails == fails && f.from == from && f.like == like;
        let ft: &'static FnTy = match bucket.iter().find(same) {
            Some(f) => f,
            None => {
                let f: &'static FnTy = &lasting(&[FnTy { kind, params: lasting(params), ret, needs, fails, from: lasting(from), like }])[0];
                bucket.push(f);
                f
            }
        };
        drop(g);
        Ty::new(TyKind::Fn(ft))
    }
    pub fn error_set(ts: &[Ty]) -> Ty {
        Ty::new(TyKind::ErrorSet(error_list(ts)))
    }
    pub fn is_int(self) -> bool {
        matches!(self.kind(), TyKind::Int(_))
    }
    pub fn is_float(self) -> bool {
        matches!(self.kind(), TyKind::Float(_))
    }
    pub fn is_numeric(self) -> bool {
        matches!(self.kind(), TyKind::Int(_) | TyKind::Float(_))
    }
    pub fn is_address(self) -> bool {
        matches!(self.kind(), TyKind::Fn(f) if f.kind == FnKind::Address)
    }
    pub fn is_unit(self) -> bool {
        self == Ty::UNIT
    }
    #[inline]
    pub fn as_adt(self) -> Option<(DefId, Tys)> {
        match self.kind() {
            TyKind::Adt(d, a) => Some((d, a)),
            _ => None,
        }
    }
    pub fn as_const(self) -> Option<i128> {
        match self.kind() {
            TyKind::ConstInt(n) => Some(n),
            _ => None,
        }
    }

    pub fn map(self, f: &mut dyn FnMut(Ty) -> Ty) -> Ty {
        let l = |ts: Tys, f: &mut dyn FnMut(Ty) -> Ty| -> Tys {
            let n: Vec<Ty> = ts.iter().map(|t| f(*t)).collect();
            if n[..] == *ts { ts } else { intern_tys(&n) }
        };
        let k = self.kind();
        let n = match k {
            TyKind::Slice(t) => TyKind::Slice(f(t)),
            TyKind::MutRef(t) => TyKind::MutRef(f(t)),
            TyKind::View(t) => return Ty::view(f(t)),
            TyKind::Ptr(t) => TyKind::Ptr(f(t)),
            TyKind::Array(t, n) => TyKind::Array(f(t), f(n)),
            TyKind::Simd(t, n) => TyKind::Simd(f(t), f(n)),
            TyKind::Tuple(ts) => TyKind::Tuple(l(ts, f)),
            TyKind::Adt(d, ts) => TyKind::Adt(d, l(ts, f)),
            TyKind::Closure(d, i, ts) => TyKind::Closure(d, i, l(ts, f)),
            TyKind::Opaque(d, ts) => TyKind::Opaque(d, l(ts, f)),
            TyKind::Service(d, ts) => TyKind::Service(d, l(ts, f)),
            TyKind::Any(ts) => TyKind::Any(l(ts, f)),
            TyKind::ErrorSet(ts) => {
                let ts: Vec<Ty> = ts.iter().map(|t| f(*t)).collect();
                return Ty::error_set(&ts);
            }
            TyKind::Assoc { of, trait_, args, name } => TyKind::Assoc { of: f(of), trait_, args: l(args, f), name },
            TyKind::Fn(ft) => {
                let ps: Vec<(Mode, Ty)> = ft.params.iter().map(|(m, t)| (*m, f(*t))).collect();
                let (ret, needs, fails) = (f(ft.ret), l(ft.needs, f), l(ft.fails, f));
                if ps[..] == *ft.params && ret == ft.ret && needs == ft.needs && fails == ft.fails {
                    return self;
                }
                return Ty::func_like(ft.kind, &ps, ret, needs, fails, ft.from, ft.like);
            }
            _ => return self,
        };
        if n == k { self } else { Ty::new(n) }
    }
    pub fn subst(self, args: &[Ty]) -> Ty {
        if !self.has(flags::PARAM) {
            return self;
        }
        match self.kind() {
            TyKind::Param(i, _) => args.get(i as usize).copied().unwrap_or(self),
            _ => self.map(&mut |t| t.subst(args)),
        }
    }
    pub fn any(self, f: &mut dyn FnMut(Ty) -> bool) -> bool {
        f(self) || !self.has_no_parts() && self.any_part(&mut |t| t.any(f))
    }
    pub fn any_part(self, f: &mut dyn FnMut(Ty) -> bool) -> bool {
        let mut among = |ts: Tys| ts.iter().any(|t| f(*t));
        match self.kind() {
            TyKind::Slice(t) | TyKind::MutRef(t) | TyKind::View(t) | TyKind::Ptr(t) => f(t),
            TyKind::Array(t, n) | TyKind::Simd(t, n) => f(t) || f(n),
            TyKind::Tuple(ts) | TyKind::Adt(_, ts) | TyKind::Closure(_, _, ts) | TyKind::Opaque(_, ts) | TyKind::Service(_, ts) | TyKind::Any(ts) | TyKind::ErrorSet(ts) => among(ts),
            TyKind::Assoc { of, args, .. } => f(of) || args.iter().any(|t| f(*t)),
            TyKind::Fn(ft) => ft.params.iter().any(|p| f(p.1)) || [ft.ret].iter().chain(ft.needs).chain(ft.fails).any(|t| f(*t)),
            TyKind::Error | TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Str | TyKind::ConstInt(_) | TyKind::Param(..) | TyKind::Infer(_) => false,
        }
    }
}

pub fn subst_tys(ts: Tys, args: &[Ty]) -> Tys {
    if ts.iter().all(|t| !t.has(flags::PARAM)) { ts } else { intern_tys(&ts.iter().map(|t| t.subst(args)).collect::<Vec<_>>()) }
}

fn error_list(ts: &[Ty]) -> Tys {
    let mut v: Vec<Ty> = vec![];
    for t in ts {
        match t.kind() {
            TyKind::ErrorSet(inner) => v.extend_from_slice(inner),
            TyKind::Never => {}
            _ => v.push(*t),
        }
    }
    v.sort_by_key(|t| (stable_key(*t), t.0));
    v.dedup();
    intern_tys(&v)
}
struct Ranks {
    first: u32,
    ranks: Vec<u128>,
}

pub fn rank_from(first: DefId, ranks: Vec<u128>) {
    let ranks: &Ranks = Box::leak(Box::new(Ranks { first: first.0, ranks }));
    dream_base::par::set_inherited(std::ptr::from_ref(ranks) as usize);
}
fn rank_of(d: DefId) -> u128 {
    let known = unsafe { (dream_base::par::inherited() as *const Ranks).as_ref() };
    known.and_then(|r| r.ranks.get(d.0.checked_sub(r.first)? as usize)).filter(|r| **r != 0).copied().unwrap_or((d.0 as u128) << 20)
}
fn stable_key(t: Ty) -> u128 {
    match t.kind() {
        TyKind::Adt(d, args) => args.iter().fold(rank_of(d), |h, a| {
            let key = stable_key(*a);
            h >> 64 << 64 | (h as u64).wrapping_mul(31).wrapping_add((key >> 64) as u64 ^ key as u64) as u128
        }),
        TyKind::Param(i, _) => 1 << 52 | i as u128,
        TyKind::Int(i) => i as u128,
        _ => 1 << 53,
    }
}

impl std::fmt::Debug for Ty {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.display(&|d: DefId| format!("{d:?}")))
    }
}
pub trait TypeNames {
    fn name(&self, d: DefId) -> String;
    fn parts_of_trait(&self, _: DefId) -> (usize, Vec<Symbol>) {
        (usize::MAX, vec![])
    }
    fn is_implied(&self, _: DefId, _: Tys) -> bool {
        false
    }
}
impl<F: Fn(DefId) -> String> TypeNames for F {
    fn name(&self, d: DefId) -> String {
        self(d)
    }
}

impl Ty {
    fn display_any(ts: Tys, name: &dyn TypeNames) -> String {
        let (mut all, mut left) = (vec![], vec![]);
        for t in ts {
            let TyKind::Service(d, args) = t.kind() else { continue };
            let (own, assoc) = name.parts_of_trait(d);
            let (args, is) = args.split_at(own.min(args.len()));
            let is: Vec<String> = assoc.iter().zip(is).map(|(n, t)| format!("{n} = {}", t.display(name))).collect();
            if name.is_implied(d, ts) {
                left.extend(is);
            } else {
                all.push((name.name(d), args.iter().map(|t| t.display(name)).chain(is).collect::<Vec<_>>()));
            }
        }
        if let Some(first) = all.first_mut() {
            first.1.extend(left);
        }
        let all: Vec<String> = all.into_iter().map(|(n, args)| if args.is_empty() { n } else { format!("{n}<{}>", args.join(", ")) }).collect();
        format!("any {}", all.join(" + "))
    }
    pub fn display(self, name: &dyn TypeNames) -> String {
        let l = |ts: Tys| ts.iter().map(|t| t.display(name)).collect::<Vec<_>>().join(", ");
        let app = |d: DefId, ts: Tys| match (name.name(d), ts) {
            (n, []) => n,
            (n, [takes, gives]) if n == C_FUNCTION_NAME => {
                let result = if *gives == Ty::UNIT { String::new() } else { format!(" -> {}", gives.display(name)) };
                match takes.kind() {
                    TyKind::Tuple(ts) => format!("foreign fn({}){result}", l(ts)),
                    _ => format!("foreign fn(..){result}"),
                }
            }
            (n, _) => format!("{n}<{}>", l(ts)),
        };
        match self.kind() {
            TyKind::Error => "<error>".into(),
            TyKind::Never => "never".into(),
            TyKind::Bool => "bool".into(),
            TyKind::Char => "char".into(),
            TyKind::Int(i) => i.name().into(),
            TyKind::Float(f) => f.name().into(),
            TyKind::Str => "str".into(),
            TyKind::Slice(t) => format!("[{}]", t.display(name)),
            TyKind::Array(t, n) => format!("[{}; {}]", t.display(name), n.display(name)),
            TyKind::Tuple([t]) => format!("({},)", t.display(name)),
            TyKind::Tuple(ts) => format!("({})", l(ts)),
            TyKind::Adt(d, ts) | TyKind::Service(d, ts) => app(d, ts),
            TyKind::Any(ts) => Ty::display_any(ts, name),
            TyKind::Closure(d, i, _) => format!("closure#{i} in {}", name.name(d)),
            TyKind::Opaque(d, ts) => {
                let own: Vec<Ty> = ts.iter().copied().filter(|t| !matches!(t.kind(), TyKind::Service(..))).collect();
                format!("Iter from {}", app(d, intern_tys(&own)))
            }
            TyKind::MutRef(t) => format!("mut {}", t.display(name)),
            TyKind::View(t) => format!("view {}", t.display(name)),
            TyKind::Ptr(t) => format!("ptr<{}>", t.display(name)),
            TyKind::Simd(t, n) => format!("Simd<{}, {}>", t.display(name), n.display(name)),
            TyKind::ErrorSet(ts) => ts.iter().map(|t| t.display(name)).collect::<Vec<_>>().join(" | "),
            TyKind::ConstInt(n) => n.to_string(),
            TyKind::Param(_, s) => s.to_string(),
            TyKind::Assoc { of, name: n, .. } => format!("{}.{n}", of.display(name)),
            TyKind::Infer(i) => format!("?{i}"),
            TyKind::Fn(ft) => {
                let pre = ft.kind.written();
                let letter = |i: u32| (b'a' + (i % 26) as u8) as char;
                let from = |into: u32| Origin::of(ft.from, into).map_or(String::new(), |set| match (0..32).filter(|i| set >> i & 1 != 0).map(|i| letter(i).to_string()).collect::<Vec<_>>() {
                    one if one.len() == 1 => format!(" from {}", one[0]),
                    all => format!(" from ({})", all.join(", ")),
                });
                let ps = ft.params.iter().zip(0..).map(|((m, t), i)| {
                    let mode = match m {
                        Mode::Read => "",
                        Mode::Mut => "mut ",
                        Mode::Move => "move ",
                    };
                    let label = if ft.from.is_empty() { String::new() } else { format!("{}: ", letter(i)) };
                    format!("{mode}{label}{}{}", t.display(name), from(i))
                });
                let ps: Vec<String> = ps.collect();
                let mut s = format!("{pre}fn({})", ps.join(", "));
                if ft.ret != Ty::UNIT {
                    s += &format!(" -> {}{}", ft.ret.display(name), from(Origin::RESULT));
                }
                if !ft.needs.is_empty() {
                    s += &format!(" needs {}", l(ft.needs));
                }
                if !ft.fails.is_empty() {
                    s += &format!(" fails {}{}", l(ft.fails), from(Origin::ERROR));
                }
                if ft.like.is_some() {
                    s += &format!(" like {}", name.name(ft.like));
                }
                s
            }
        }
    }
    pub fn stable_hash(self, h: &mut StableHasher, def: &dyn Fn(DefId) -> dream_base::Hash128) {
        let l = |ts: Tys, h: &mut StableHasher| {
            h.u64(ts.len() as u64);
            ts.iter().for_each(|t| t.stable_hash(h, def));
        };
        let tag = |n: u64, h: &mut StableHasher| {
            h.u64(n);
        };
        match self.kind() {
            TyKind::Error => tag(0, h),
            TyKind::Never => tag(1, h),
            TyKind::Bool => tag(2, h),
            TyKind::Char => tag(3, h),
            TyKind::Int(i) => tag(0x100 + i as u64, h),
            TyKind::Float(x) => tag(0x200 + x as u64, h),
            TyKind::Str => tag(4, h),
            TyKind::Slice(t) => {
                tag(5, h);
                t.stable_hash(h, def)
            }
            TyKind::Array(t, n) => {
                tag(6, h);
                t.stable_hash(h, def);
                n.stable_hash(h, def)
            }
            TyKind::Tuple(ts) => {
                tag(7, h);
                l(ts, h)
            }
            TyKind::Adt(d, ts) => {
                tag(8, h);
                h.hash(def(d));
                l(ts, h)
            }
            TyKind::Any(ts) => {
                tag(22, h);
                l(ts, h)
            }
            TyKind::Service(d, ts) => {
                tag(9, h);
                h.hash(def(d));
                l(ts, h)
            }
            TyKind::Closure(d, i, ts) => {
                tag(10, h);
                h.hash(def(d)).u32(i);
                l(ts, h)
            }
            TyKind::Opaque(d, ts) => {
                tag(11, h);
                h.hash(def(d));
                l(ts, h)
            }
            TyKind::MutRef(t) => {
                tag(12, h);
                t.stable_hash(h, def)
            }
            TyKind::View(t) => {
                tag(21, h);
                t.stable_hash(h, def)
            }
            TyKind::Ptr(t) => {
                tag(13, h);
                t.stable_hash(h, def)
            }
            TyKind::Simd(t, n) => {
                tag(14, h);
                t.stable_hash(h, def);
                n.stable_hash(h, def)
            }
            TyKind::ErrorSet(ts) => {
                tag(15, h);
                l(ts, h)
            }
            TyKind::ConstInt(n) => {
                tag(16, h);
                h.u64(n as u64).u64((n >> 64) as u64);
            }
            TyKind::Param(i, _) => {
                tag(17, h);
                h.u32(i);
            }
            TyKind::Assoc { of, trait_, args, name } => {
                tag(18, h);
                of.stable_hash(h, def);
                h.hash(def(trait_)).u64(name.stable_hash());
                l(args, h)
            }
            TyKind::Infer(i) => {
                tag(19, h);
                h.u32(i);
            }
            TyKind::Fn(ft) => {
                tag(20, h);
                h.u64(ft.kind as u64).u64(ft.params.len() as u64);
                for (m, t) in ft.params {
                    h.u64(*m as u64);
                    t.stable_hash(h, def);
                }
                ft.ret.stable_hash(h, def);
                l(ft.needs, h);
                l(ft.fails, h);
                ft.from.iter().for_each(|c| _ = h.u32(c.into).u32(c.from));
                if ft.like.is_some() {
                    h.hash(def(ft.like));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn interning_and_subst() {
        let p = Ty::param(0, Symbol::intern("T"));
        let v = Ty::tuple(&[p, Ty::slice(p), Ty::array(p, 3)]);
        assert_eq!(v, Ty::tuple(&[p, Ty::slice(p), Ty::array(p, 3)]));
        let s = v.subst(&[Ty::U8]);
        assert_eq!(s, Ty::tuple(&[Ty::U8, Ty::slice(Ty::U8), Ty::array(Ty::U8, 3)]));
        assert!(!s.has(flags::PARAM) && v.has(flags::PARAM));
        assert_eq!(format!("{s:?}"), "(u8, [u8], [u8; 3])");
        let f = |t| Ty::func(FnKind::Many, &[(Mode::Mut, t)], t, &[], &[]);
        assert_eq!(f(p).subst(&[Ty::I32]), f(Ty::I32));
        let w = Ty::view(p);
        assert_eq!(w.subst(&[Ty::U32]), Ty::U32);
        assert_eq!(w.subst(&[w]), w);
        assert_eq!(Ty::slice(w).erase_views(), Ty::slice(p));
        assert_eq!(Ty::error_set(&[Ty::I32, Ty::U8, Ty::I32]), Ty::error_set(&[Ty::U8, Ty::I32]));
    }
}
