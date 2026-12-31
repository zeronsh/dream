use crate::body::Body;
use crate::ty::{flags, Origin, Mode, Ty, TyKind, Tys};
use crate::reads::{self, Read};
use crate::{ExprId, Intrinsic, LocalId, OwnBody};
use dream_base::packages::{GivesBack, Worlds};
use dream_base::{FxHashMap, FxHashSet, Hash128, IndexVec, Seldom, Span, Symbol, newtype_index, sym};
use dream_base::lock::Lock;
use std::sync::Arc;

newtype_index!(pub struct DefId, "d");

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefKind {
    Module,
    Struct,
    Enum,
    Alias,
    Trait,
    Service,
    Impl,
    Fn,
    Const,
    Law,
    Test,
    Import,
}

#[derive(Clone, Debug)]
pub struct Def {
    pub kind: DefKind,
    pub name: Symbol,
    pub parent: DefId,
    pub span: Span,
    pub is_pub: bool,
    pub internal: bool,
    pub sealed: bool,
    pub trusted: bool,
    pub small: bool,
    pub raw: bool,
    pub shared: bool,
    pub exclusive: bool,
    pub hash: Hash128,
}

#[derive(Clone, Debug)]
pub struct DefMap<T> {
    slots: Vec<u32>,
    entries: Vec<(DefId, T)>,
}
impl<T> Default for DefMap<T> {
    fn default() -> Self {
        DefMap { slots: vec![], entries: vec![] }
    }
}
impl<T> DefMap<T> {
    #[inline]
    fn slot(&self, d: DefId) -> Option<usize> {
        self.slots.get(d.0 as usize).filter(|s| **s != u32::MAX).map(|s| *s as usize)
    }
    #[inline]
    pub fn get(&self, d: &DefId) -> Option<&T> {
        self.slot(*d).map(|s| &self.entries[s].1)
    }
    pub fn get_mut(&mut self, d: &DefId) -> Option<&mut T> {
        self.slot(*d).map(|s| &mut self.entries[s].1)
    }
    pub fn reserve(&mut self, ids: usize, entries: usize) {
        self.slots.reserve_exact(ids);
        self.entries.reserve_exact(entries);
    }
    pub fn contains_key(&self, d: &DefId) -> bool {
        self.slot(*d).is_some()
    }
    pub fn insert(&mut self, d: DefId, v: T) -> Option<T> {
        if let Some(s) = self.slot(d) {
            return Some(std::mem::replace(&mut self.entries[s].1, v));
        }
        if self.slots.len() <= d.0 as usize {
            self.slots.resize(d.0 as usize + 1, u32::MAX);
        }
        self.slots[d.0 as usize] = self.entries.len() as u32;
        self.entries.push((d, v));
        None
    }
    pub fn remove_all(&mut self, gone: &[DefId]) {
        let Some(first) = gone.iter().filter_map(|d| self.slot(*d)).min() else { return };
        gone.iter().for_each(|d| self.slots.get_mut(d.0 as usize).into_iter().for_each(|s| *s = u32::MAX));
        let slots = &self.slots;
        self.entries.retain(|(d, _)| slots[d.0 as usize] != u32::MAX);
        for (i, (d, _)) in self.entries.iter().enumerate().skip(first) {
            self.slots[d.0 as usize] = i as u32;
        }
    }
    pub fn take_out(&mut self, gone: &[DefId]) {
        for d in gone {
            let Some(at) = self.slot(*d) else { continue };
            self.slots[d.0 as usize] = u32::MAX;
            self.entries.swap_remove(at);
            if let Some((last, _)) = self.entries.get(at) {
                self.slots[last.0 as usize] = at as u32;
            }
        }
    }
    pub fn or_default(&mut self, d: DefId) -> &mut T
    where
        T: Default,
    {
        if self.slot(d).is_none() {
            self.insert(d, T::default());
        }
        self.get_mut(&d).unwrap()
    }
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&DefId, &T)> {
        self.entries.iter().map(|(d, t)| (d, t))
    }
    pub fn entries_from(&self, first: usize) -> &[(DefId, T)] {
        &self.entries[first..]
    }
    pub fn append(&mut self, parts: Vec<Vec<(DefId, T)>>)
    where
        T: Send,
    {
        struct Place<T>(*mut T);
        unsafe impl<T: Send> Sync for Place<T> {}
        let parts: Vec<Vec<(DefId, T)>> = parts.into_iter().filter(|p| !p.is_empty()).collect();
        assert!(parts.windows(2).all(|w| w[0][w[0].len() - 1].0 < w[1][0].0), "definitions are not in order");
        let Some(last) = parts.last().map(|p| p[p.len() - 1].0) else { return };
        let mut at = self.entries.len();
        let mut placed = Vec::with_capacity(parts.len());
        for part in parts {
            let first = at;
            at += part.len();
            placed.push((first, part));
        }
        self.slots.resize(self.slots.len().max(last.0 as usize + 1), u32::MAX);
        self.entries.reserve(at - self.entries.len());
        let (slots, entries) = (&Place(self.slots.as_mut_ptr()), &Place(self.entries.as_mut_ptr()));
        dream_base::par::par_convert(placed, 1, |_, (first, mut part)| unsafe {
            assert!(part.windows(2).all(|w| w[0].0 < w[1].0), "definitions are not in order");
            for (i, x) in part.iter().enumerate() {
                let slot = slots.0.add(x.0.0 as usize);
                assert!(*slot == u32::MAX, "a definition is there already");
                *slot = (first + i) as u32;
            }
            entries.0.add(first).copy_from_nonoverlapping(part.as_ptr(), part.len());
            part.set_len(0);
        });
        unsafe { self.entries.set_len(at) };
    }
    pub fn iter_from(&self, first: usize) -> impl ExactSizeIterator<Item = (&DefId, &T)> {
        self.entries[first..].iter().map(|(d, t)| (d, t))
    }
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &DefId> {
        self.entries.iter().map(|(d, _)| d)
    }
    pub fn values(&self) -> impl ExactSizeIterator<Item = &T> {
        self.entries.iter().map(|(_, t)| t)
    }
    pub fn values_mut(&mut self) -> impl ExactSizeIterator<Item = &mut T> {
        self.entries.iter_mut().map(|(_, t)| t)
    }
}
impl<T> std::ops::Index<&DefId> for DefMap<T> {
    type Output = T;
    #[inline]
    fn index(&self, d: &DefId) -> &T {
        self.get(d).unwrap_or_else(|| panic!("no entry for {d:?}"))
    }
}

type ImplKey = (DefId, Ty, Tys);
type ImplAnswer = Option<(DefId, Tys)>;
#[derive(Default, Clone)]
pub struct ImplCache {
    shards: [Lock<FxHashMap<ImplKey, ImplAnswer>>; 16],
    copyable: [Lock<FxHashMap<Ty, bool>>; 16],
    owned: [Lock<FxHashMap<Ty, bool>>; 16],
    leads_to: [Lock<FxHashMap<Ty, Tys>>; 16],
}
impl ImplCache {
    pub fn leads_to(&self, t: Ty) -> Option<Tys> {
        self.leads_to[t.0 as usize % 16].lock().get(&t).copied()
    }
    pub fn set_leads_to(&self, t: Ty, all: Tys) {
        self.leads_to[t.0 as usize % 16].lock().insert(t, all);
    }
    fn shard(&self, k: &ImplKey) -> &Lock<FxHashMap<ImplKey, ImplAnswer>> {
        &self.shards[(k.0.0 ^ k.1.0) as usize % 16]
    }
    pub fn get(&self, k: &ImplKey) -> Option<ImplAnswer> {
        self.shard(k).lock().get(k).copied()
    }
    pub fn put(&self, k: ImplKey, v: ImplAnswer) {
        self.shard(&k).lock().insert(k, v);
    }
    pub fn copyable(&self, t: Ty) -> Option<bool> {
        self.copyable[t.0 as usize % 16].lock().get(&t).copied()
    }
    pub fn forget_failures(&mut self) {
        self.shards.iter_mut().for_each(|s| s.get_mut().retain(|_, answer| answer.is_some()));
        self.copyable.iter_mut().chain(&mut self.owned).for_each(|s| s.get_mut().retain(|_, holds| *holds));
    }
    pub fn forget_copyable(&mut self) {
        self.copyable.iter_mut().for_each(|s| s.get_mut().clear());
    }
    pub fn owned(&self, t: Ty) -> Option<bool> {
        self.owned[t.0 as usize % 16].lock().get(&t).copied()
    }
    pub fn set_owned(&self, t: Ty, v: bool) {
        self.owned[t.0 as usize % 16].lock().insert(t, v);
    }
    pub fn set_copyable(&self, t: Ty, v: bool) {
        self.copyable[t.0 as usize % 16].lock().insert(t, v);
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Generics {
    pub params: Seldom<Vec<GenericParam>>,
    pub parent_count: u32,
    pub bounds: Seldom<Vec<Bound>>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenericParam {
    pub name: Symbol,
    pub kind: GenericKind,
    pub at: Written,
    pub is_named: bool,
}
#[derive(Clone, Copy, Debug, Default)]
pub struct Written(pub Span);
impl PartialEq for Written {
    fn eq(&self, _: &Written) -> bool {
        true
    }
}
impl Eq for Written {}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenericKind {
    Type,
    Const(Ty),
    Implicit(Ty),
    Errors,
}
impl GenericKind {
    pub fn constant(self) -> Option<Ty> {
        match self {
            GenericKind::Const(t) => Some(t),
            _ => None,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Bound {
    pub ty: Ty,
    pub trait_: TraitRef,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraitRef {
    pub def: DefId,
    pub args: Tys,
}

#[derive(Clone, Debug)]
pub struct Adt {
    pub generics: Generics,
    pub linear: bool,
    pub is_enum: bool,
    pub ordered: bool,
    pub c: Option<CKind>,
    pub kept: bool,
    pub align: u32,
    pub bits: Option<Symbol>,
    pub lends: Option<Lends>,
    pub variants: Vec<Variant>,
    pub invariant: Option<DefId>,
    pub zero_keeps: bool,
    pub lasts: bool,
    pub owns: bool,
}
impl Adt {
    pub fn fields_of_c(&self) -> impl Iterator<Item = (&str, Option<(&str, u32)>)> {
        let all = self.bits.map_or("", |b| b.as_str());
        all.split(';').filter(|f| !f.is_empty()).map(|f| {
            let mut words = f.split(' ');
            (words.next().unwrap_or(""), words.next().zip(words.next().and_then(|w| w.parse().ok())))
        })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Lends {
    pub method: Symbol,
    pub changes: Symbol,
    pub advice: Symbol,
}
impl Lends {
    pub fn why_only_read(&self, by: Symbol, value: &str) -> String {
        if self.advice != sym::EMPTY {
            self.advice.to_string()
        } else if self.changes != sym::EMPTY {
            format!("operators only read what `{by}` lends: `{value}.{}()` lends it to be changed", self.changes)
        } else {
            format!("`{by}` lends what it holds to be read, not to be changed")
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CKind {
    Struct,
    Packed,
    Union,
    Opaque,
    Number,
}
#[derive(Clone, Debug)]
pub struct Variant {
    pub name: Symbol,
    pub fields: Vec<Field>,
    pub tuple: bool,
}
#[derive(Clone, Debug)]
pub struct Field {
    pub name: Symbol,
    pub ty: Ty,
    pub lasting: bool,
    pub default: Option<DefId>,
    pub span: Span,
    pub silent: [Span; 2],
}
impl Field {
    pub fn held(&self) -> Ty {
        if self.lasting { Ty::UNIT } else { self.ty }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnFlavor {
    Normal,
    Comptime,
    Ghost,
    Macro,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum InlineHint {
    #[default]
    Auto,
    Always,
    Never,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Callbacks(pub u8);
impl Callbacks {
    const MEETS_OTHERS: u8 = 1;
    const MEETS_ITSELF: u8 = 2;
    const CROSSES: u8 = 4;
    pub const IN_TURN: Callbacks = Callbacks(0);
    pub const OVERLAPPING: Callbacks = Callbacks(Callbacks::MEETS_OTHERS | Callbacks::MEETS_ITSELF);
    pub const ELSEWHERE: Callbacks = Callbacks(Callbacks::MEETS_OTHERS | Callbacks::CROSSES);
    pub const PARALLEL: Callbacks = Callbacks(Callbacks::OVERLAPPING.0 | Callbacks::CROSSES);
    pub fn and(self, o: Callbacks) -> Callbacks {
        Callbacks(self.0 | o.0)
    }
    pub fn of_one_run(self) -> Callbacks {
        Callbacks(self.0 & !Callbacks::MEETS_ITSELF)
    }
    pub fn covers(self, o: Callbacks) -> bool {
        self.0 & o.0 == o.0
    }
    pub fn meets_others(self) -> bool {
        self.0 & Callbacks::MEETS_OTHERS != 0
    }
    pub fn meets_itself(self) -> bool {
        self.0 & Callbacks::MEETS_ITSELF != 0
    }
    pub fn crosses(self) -> bool {
        self.0 & Callbacks::CROSSES != 0
    }
    pub fn told(self) -> &'static str {
        match self {
            Callbacks::IN_TURN => "one after the other",
            _ if self.crosses() && self.meets_itself() => "on several threads at once",
            _ if self.crosses() => "on another thread",
            _ if self.meets_itself() => "in several tasks at once",
            _ => "in another task",
        }
    }
}
#[derive(Clone, Debug)]
pub struct FnSig {
    pub generics: Generics,
    pub flavor: FnFlavor,
    pub params: Box<[Param]>,
    pub has_self: bool,
    pub ret: Ty,
    pub written: Ty,
    pub generator: Option<Ty>,
    pub needs: Box<[Ty]>,
    pub shared: Seldom<Vec<Ty>>,
    pub fails: Seldom<Vec<Ty>>,
    pub from: Seldom<Vec<Origin>>,
    pub silent: Seldom<Vec<(u32, [Span; 2])>>,
    pub inline: InlineHint,
    pub cold: bool,
    pub folded: bool,
    pub newer: bool,
    pub align_log2: u8,
    pub scalar: bool,
    pub callbacks: Callbacks,
    pub keeps: bool,
    pub empties: bool,
    pub gives_back: bool,
    pub in_turns: bool,
    pub never_loses: u64,
    pub intrinsic: Option<Intrinsic>,
    pub has_body: bool,
    pub has_contracts: bool,
    pub checked: bool,
    pub only_with: Seldom<Vec<DefId>>,
    pub c: Option<CFn>,
    pub place: Option<Box<(Symbol, u64)>>,
}
impl FnSig {
    pub fn has_errors(&self) -> bool {
        self.params.iter().map(|p| &p.ty).chain([&self.ret]).chain(&self.needs).chain(self.fails.iter()).any(|t| t.has(flags::ERROR))
    }
    pub fn silent_ends(&self, param: usize) -> [Span; 2] {
        self.silent.iter().find(|s| s.0 as usize == param).map_or([Span::NONE; 2], |s| s.1)
    }
    pub fn ends(&self) -> bool {
        let mut calls = |t: Ty| matches!(t.kind(), TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Any(_) | TyKind::Param(..) | TyKind::Assoc { .. });
        self.ret == Ty::NEVER && self.fails.is_empty() && !self.params.iter().any(|p| p.ty.any(&mut calls))
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Moment {
    #[default]
    Any,
    Loaded,
    Unloaded,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CFn {
    Imported,
    Called { symbol: Symbol, by_address: u64, moment: Moment, system: Option<Symbol> },
    Own { symbol: Symbol },
}
#[derive(Clone, Debug)]
pub struct Param {
    pub name: Symbol,
    pub mode: Mode,
    pub ty: Ty,
    pub default: Option<DefId>,
}

#[derive(Clone, Debug, Default)]
pub struct Trait {
    pub generics: Generics,
    pub supers: Vec<TraitRef>,
    pub methods: Vec<(Symbol, DefId)>,
    pub consts: Vec<(Symbol, DefId)>,
    pub assoc: Vec<Symbol>,
    pub assoc_at: Vec<Span>,
    pub promises: Vec<(Symbol, TraitRef)>,
    pub equal: Vec<Bound>,
}
#[derive(Clone, Debug, Default)]
pub struct Service {
    pub generics: Generics,
    pub methods: Vec<(Symbol, DefId)>,
    pub root_handler: Option<DefId>,
    pub lacks: Vec<(Symbol, Symbol)>,
}
#[derive(Clone, Debug)]
pub struct Impl {
    pub generics: Generics,
    pub of: ImplOf,
    pub ty: Ty,
    pub methods: FxHashMap<Symbol, DefId>,
    pub assoc: Vec<(Symbol, Ty)>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImplOf {
    Inherent,
    Trait(TraitRef),
    Service(DefId, Tys),
}
#[derive(Clone, Debug)]
pub struct Law {
    pub proven: bool,
    pub sampled: bool,
    pub shapes: Vec<LawShape>,
}
impl Law {
    pub fn unproven(returns: Ty) -> Law {
        Law { proven: false, sampled: returns == Ty::BOOL, shapes: vec![] }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LawShape {
    pub kind: LawKind,
    pub of: DefId,
    pub at: ExprId,
    pub defined_alike: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LawKind {
    Associative,
    Commutative,
    LeftIdentity,
    RightIdentity,
    Idempotent,
    Undoes(DefId),
}
impl LawKind {
    pub fn has_a_value(self) -> bool {
        matches!(self, LawKind::LeftIdentity | LawKind::RightIdentity)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Lang {
    pub items: FxHashMap<Symbol, DefId>,
    pub changes: u32,
}
impl Lang {
    pub fn insert(&mut self, name: Symbol, d: DefId) {
        self.changes += 1;
        self.items.insert(name, d);
    }
    pub fn get(&self, name: &str) -> Option<DefId> {
        self.items.get(&Symbol::intern(name)).copied()
    }
}

#[derive(Clone, Default)]
pub struct Library {
    pub defs: usize,
    pub adts: usize,
    pub fns: usize,
    pub impls: usize,
    of_c: Vec<DefId>,
    with_invariant: Vec<DefId>,
    with_ghosts: Vec<DefId>,
    companions: Vec<DefId>,
    pub constants: Vec<Constant>,
    pub shown: Vec<(DefId, [u32; 3])>,
    pub doings: Vec<(DefId, u32)>,
    pub paths: Vec<Hash128>,
    pub prepared: Option<Arc<dyn Prepared>>,
}

pub trait Prepared: Send + Sync {
    fn as_any(&self) -> &dyn std::any::Any;
    fn copied(&self) -> Arc<dyn Prepared>;
}

#[derive(Clone, Debug, PartialEq)]
pub struct Constant {
    pub def: DefId,
    pub pieces: Vec<Bytes>,
}

#[derive(Clone, Debug)]
pub struct WorkedOut {
    pub constant: Constant,
    pub reads: reads::Reads,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Bytes {
    pub data: Vec<u8>,
    pub align_log2: u8,
    pub links: Vec<(u32, u32, i64)>,
}

#[derive(Clone, Default)]
pub struct Program {
    pub defs: IndexVec<DefId, Def>,
    pub adts: DefMap<Adt>,
    pub fns: DefMap<FnSig>,
    pub traits: DefMap<Trait>,
    pub services: DefMap<Service>,
    pub impls: DefMap<Impl>,
    pub impls_of_trait: DefMap<Vec<DefId>>,
    pub impls_of_service: DefMap<Vec<DefId>>,
    pub impl_index: FxHashMap<(DefId, u64), Vec<DefId>>,
    pub own_clone: FxHashSet<DefId>,
    pub gives_back: DefMap<DefId>,
    pub in_turns: DefMap<[DefId; 3]>,
    pub impl_cache: ImplCache,
    pub consts: DefMap<Ty>,
    pub lengths: Vec<(DefId, i128)>,
    pub laws: DefMap<Law>,
    pub bodies: IndexVec<DefId, Option<OwnBody>>,
    pub packed: crate::compact::Bodies,
    pub library: Library,
    pub opaque: DefMap<OpaqueIter>,
    pub tests: Vec<DefId>,
    pub main: Option<DefId>,
    pub mains: Vec<DefId>,
    pub worlds: std::sync::Arc<Worlds>,
    pub homes: FxHashMap<DefId, u32>,
    pub lang: Lang,
    pub trusting: FxHashSet<DefId>,
    pub giving_back: FxHashMap<DefId, GivesBack>,
    pub unlawful: FxHashSet<DefId>,
    pub made_here: MadeHere,
    pub std_is_built_in: bool,
    pub left_out: FxHashSet<DefId>,
    pub changeable: Changeable,
    pub worked_out: Vec<WorkedOut>,
}
#[derive(Clone, Default, Debug)]
pub struct MadeHere {
    pub types: FxHashSet<DefId>,
    pub hands_on: FxHashSet<(DefId, u32, Option<u32>)>,
    pub addresses: FxHashSet<Number>,
    pub asks_numbers: bool,
    pub by: FxHashSet<DefId>,
    pub is_of_before: bool,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Number {
    Param(DefId, u32),
    Field(DefId, u32, u32),
    Result(DefId),
    Part(DefId, u32),
}
#[derive(Clone, Copy, Debug)]
pub struct Changeable {
    pub first: DefId,
}
impl Default for Changeable {
    fn default() -> Changeable {
        Changeable { first: DefId::NONE }
    }
}
impl Changeable {
    #[inline]
    pub fn says_what_is_read(self) -> bool {
        !self.first.is_none()
    }
    #[inline]
    pub fn note(self, d: DefId) {
        if d >= self.first {
            reads::note(Read::body(d));
        }
    }
    #[inline]
    pub fn note_closures(self, d: DefId) {
        if d >= self.first {
            reads::note(Read::closures(d));
        }
    }
    pub fn note_summary(self, d: DefId) {
        if d >= self.first {
            reads::note(Read::summary(d));
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct OpaqueIter {
    pub item: Ty,
    pub hidden: Option<Ty>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Assumption {
    pub span: Span,
    pub owner: DefId,
    pub what: Symbol,
    pub raw: bool,
    pub outside: Option<Symbol>,
}

pub trait Bodies: Sync {
    fn body(&self, d: DefId) -> Option<&Body>;
    fn contract(&self, d: DefId) -> Option<&Body> {
        self.body(d)
    }
    fn is_there(&self, d: DefId) -> bool {
        self.contract(d).is_some()
    }
    fn hidden(&self, d: DefId) -> Option<Ty>;
    fn facts(&self, d: DefId) -> &[u8] {
        self.contract(d).map_or(&[], |b| &b.facts)
    }
    fn finished_shader(&self, _key: Hash128) -> Option<&[u8]> {
        None
    }
    fn keep_shader(&self, _key: Hash128, _finished: &[u8]) {}
}
impl crate::ty::TypeNames for Program {
    fn name(&self, d: DefId) -> String {
        match d {
            _ if d.is_none() => "start".into(),
            _ if self.lang.items.get(&sym::C_FUNCTION) == Some(&d) => crate::ty::C_FUNCTION_NAME.into(),
            _ => self.defs[d].name.to_string(),
        }
    }
    fn parts_of_trait(&self, d: DefId) -> (usize, Vec<Symbol>) {
        self.traits.get(&d).map_or((usize::MAX, vec![]), |t| (t.generics.params.len() - 1, t.assoc.clone()))
    }
    fn is_implied(&self, d: DefId, by: Tys) -> bool {
        by.iter().any(|t| matches!(t.kind(), TyKind::Service(other, _) if other != d && self.is_below(other, d, 0)))
    }
}
impl Program {
    pub fn is_below(&self, trait_: DefId, above: DefId, depth: u32) -> bool {
        depth < 32 && self.traits.get(&trait_).is_some_and(|t| t.supers.iter().any(|s| s.def == above || self.is_below(s.def, above, depth + 1)))
    }
}
impl Bodies for Program {
    fn body(&self, d: DefId) -> Option<&Body> {
        Program::body(self, d)
    }
    fn contract(&self, d: DefId) -> Option<&Body> {
        Program::contract(self, d)
    }
    fn is_there(&self, d: DefId) -> bool {
        matches!(self.bodies.get(d), Some(Some(_))) || self.packed.has(d)
    }
    fn hidden(&self, d: DefId) -> Option<Ty> {
        self.opaque.get(&d).and_then(|o| o.hidden)
    }
}

pub const MEMORY_STATES: [&str; 23] = ["guards", "parts", "parted", "guarded", "held", "fixed", "power_of_two", "aligned_to", "lasting", "standing", "lent", "room", "mine", "within", "inside", "ready", "owned", "carried", "apart", "alone", "aligned", "is_text", "agreed"];

impl Program {
    pub fn export(&self, d: DefId) -> Option<Symbol> {
        match self.fns.get(&d)? {
            FnSig { c: Some(CFn::Called { symbol, .. }), generics, .. } if self.defs[d].is_pub && generics.params.is_empty() => Some(*symbol),
            _ => None,
        }
    }
    pub fn system_of_export(&self, d: DefId) -> Option<Symbol> {
        self.fns.get(&d).and_then(|s| if let Some(CFn::Called { system, .. }) = s.c { system } else { None })
    }
    pub fn is_called_by_the_system(&self, d: DefId) -> bool {
        self.fns.get(&d).is_some_and(|s| matches!(s.c, Some(CFn::Called { moment: Moment::Loaded | Moment::Unloaded, .. })))
    }
    pub fn shown_place(&self, d: DefId) -> Option<Symbol> {
        match self.fns.get(&d)?.c {
            Some(CFn::Own { symbol }) if self.defs[d].is_pub => Some(symbol),
            _ => None,
        }
    }
    pub fn reserve(&mut self, defs: usize) {
        self.defs.raw.reserve_exact(defs);
        self.bodies.raw.reserve_exact(defs);
        self.adts.reserve(defs, self.adts.len() / 2);
        self.fns.reserve(defs, self.fns.len() / 2);
        self.traits.reserve(defs, self.traits.len() / 2);
        self.services.reserve(defs, self.services.len() / 2);
        self.impls.reserve(defs, self.impls.len() / 2);
        self.impls_of_trait.reserve(defs, self.impls_of_trait.len() / 2);
        self.impls_of_service.reserve(defs, self.impls_of_service.len() / 2);
        self.consts.reserve(defs, self.consts.len() / 2);
        self.laws.reserve(defs, self.laws.len() / 2);
        self.opaque.reserve(defs, self.opaque.len() / 2);
        self.impl_index.reserve(self.impl_index.len() / 8);
    }
    pub fn path(&self, d: DefId) -> String {
        let mut parts = vec![];
        let mut c = d;
        while c.is_some() {
            let def = &self.defs[c];
            if def.kind == DefKind::Impl {
                parts.push(self.impls.get(&c).map_or("impl".into(), |i| self.ty_str(i.ty)));
            } else if def.name != dream_base::sym::EMPTY {
                parts.push(def.name.to_string());
            }
            c = def.parent;
        }
        parts.reverse();
        parts.join(".")
    }
    pub fn ty_str(&self, t: Ty) -> String {
        t.display(self)
    }
    pub fn name_and_type(&self, name: &str, t: Ty) -> String {
        match t.as_adt() {
            Some((d, [x])) if self.lang.items.get(&sym::GHOST) == Some(&d) => format!("ghost {name}: {}", self.ty_str(*x)),
            _ => format!("{name}: {}", self.ty_str(t)),
        }
    }
    pub fn sig(&self, d: DefId) -> &FnSig {
        &self.fns[&d]
    }
    pub fn holds_memory(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Ptr(_) => return true,
            TyKind::Adt(d, _) if self.is_address_of_c(d) => return false,
            TyKind::Adt(d, _) if self.lang.items.get(&dream_base::sym::KEEPS_TYPE) == Some(&d) => return true,
            _ => {}
        }
        t.any_part(&mut |x| self.holds_memory(x))
    }
    pub fn is_only_known_to_c(&self, t: Ty) -> bool {
        self.is_named_by_c(t) && t.as_adt().is_some_and(|(d, _)| !self.made_here.types.contains(&d))
    }
    pub fn is_named_by_c(&self, t: Ty) -> bool {
        t.as_adt().is_some_and(|(d, _)| self.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Opaque)))
    }
    pub fn is_address_of_c(&self, d: DefId) -> bool {
        self.lang.items.get(&sym::C_FUNCTION) == Some(&d)
    }
    pub fn is_handle(&self, d: DefId) -> bool {
        self.is_trusted(d) && self.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.holds_memory(f.ty)))
    }
    pub fn is_empty_variant(&self, e: &crate::Expr) -> bool {
        matches!(e.kind, crate::ExprKind::Adt { fields, base, .. } if fields.is_empty() && base.is_none()) && e.ty.as_adt().is_some_and(|(d, _)| self.adts[&d].is_enum && !self.adts[&d].linear)
    }
    pub fn handler_that_waits(&self, d: DefId) -> Option<&Impl> {
        let sig = self.fns.get(&d).filter(|s| s.has_self && s.generator.is_some())?;
        debug_assert!(!sig.params.is_empty());
        self.impls.get(&self.defs[d].parent).filter(|i| matches!(i.of, ImplOf::Service(..)))
    }
    pub fn is_main(&self, d: DefId) -> bool {
        self.main == Some(d) || self.mains.contains(&d)
    }
    pub fn home_of(&self, mut d: DefId) -> Option<u32> {
        if self.homes.is_empty() || d.is_none() {
            return None;
        }
        while d.is_some() {
            if let Some(home) = self.homes.get(&d) {
                return Some(*home);
            }
            d = self.defs[d].parent;
        }
        None
    }
    pub fn meet(&self, a: DefId, b: DefId) -> bool {
        self.meets_home(self.home_of(a), b)
    }
    pub fn meets_home(&self, a: Option<u32>, b: DefId) -> bool {
        self.homes.is_empty() || self.worlds.meet(a, self.home_of(b))
    }
    pub fn module_of(&self, mut d: DefId) -> DefId {
        while self.defs[d].kind != DefKind::Module && self.defs[d].parent.is_some() {
            d = self.defs[d].parent;
        }
        d
    }
    pub fn is_trusted(&self, d: DefId) -> bool {
        self.defs[self.module_of(d)].trusted
    }
    pub fn frees_by_hand(&self, d: DefId) -> bool {
        self.is_trusted(d) && self.gives_back_in(d) == GivesBack::Nothing
    }
    fn gives_back_in(&self, d: DefId) -> GivesBack {
        self.giving_back.get(&self.module_of(d)).copied().unwrap_or(GivesBack::Nothing)
    }
    pub fn keep_worked_out(&mut self, new: Vec<WorkedOut>) {
        self.worked_out.extend(new);
        self.worked_out.sort_by_key(|w| w.constant.def.0);
        self.worked_out.dedup_by_key(|w| w.constant.def);
    }
    pub fn worked_out(&self, d: DefId) -> Option<&WorkedOut> {
        self.worked_out.binary_search_by_key(&d.0, |w| w.constant.def.0).ok().map(|i| &self.worked_out[i])
    }
    pub fn forget_what_was_proven(&mut self) {
        let first = self.changeable.first;
        std::mem::forget(std::mem::take(&mut self.unlawful));
        for b in self.bodies.raw.iter_mut().skip(first.0 as usize).flatten() {
            b.forget_what_was_proven();
        }
        let own: Vec<(DefId, Ty)> = self.laws.keys().filter(|d| **d >= first).map(|d| (*d, self.fns[d].ret)).collect();
        for (d, returns) in own {
            std::mem::forget(self.laws.insert(d, Law::unproven(returns)));
        }
    }
    pub fn forget_what_rests_on(&mut self, changed: &[DefId], is_reshaped: bool) {
        let stays = |r: &Read| matches!(r.what(), reads::What::Body(d) if changed.binary_search(&d).is_err());
        self.worked_out.retain(|w| !is_reshaped && w.reads.iter().all(stays));
    }
    pub fn may_keep_by_hand(&self, d: DefId) -> bool {
        self.is_trusted(d) && !self.is_std(d) && self.gives_back_in(d) != GivesBack::All
    }
    pub fn image(&self, main: DefId) -> Option<DefId> {
        let module = self.defs[main].parent;
        let is_image = |d: &DefId| {
            let def = &self.defs[*d];
            def.parent == module && def.kind == DefKind::Const && matches!(self.consts.get(d).map(|t| t.kind()), Some(TyKind::Adt(t, _)) if self.is_named_in_std(t, "bare.Image"))
        };
        self.defs.ids().find(is_image)
    }
    pub fn why_missing(&self, s: DefId, known: &'static [(&'static str, &'static str)], system: &str) -> Option<&'static str> {
        let said = || self.services.get(&s)?.lacks.iter().find(|l| l.0.as_str() == system).map(|l| l.1.as_str());
        known.iter().find(|l| self.is_named_in_std(s, l.0)).map(|l| l.1).or_else(said)
    }
    pub fn is_named_in_std(&self, d: DefId, name: &str) -> bool {
        let path = self.path(d);
        path.strip_prefix("std.").is_some_and(|own| own == name || own.rsplit('.').next() == Some(name))
    }
    pub fn kept(&self, t: Ty) -> Option<(DefId, Ty)> {
        let t = if let TyKind::View(inner) = t.kind() { inner } else { t };
        let (d, _) = t.as_adt()?;
        self.adts.get(&d).is_some_and(|a| a.kept).then_some((d, t))
    }
    pub fn owner_of_the_call(&self, s: &FnSig) -> Option<Ty> {
        let lent = s.params.iter().filter(|p| p.mode != Mode::Read).find_map(|p| self.kept(p.ty));
        lent.or_else(|| self.kept(s.ret)).filter(|_| matches!(s.c, Some(CFn::Called { .. }))).map(|k| k.1)
    }
    pub fn unit_of_c_text(&self, d: DefId) -> Option<Ty> {
        [(sym::CSTR, Ty::U8), (sym::WSTR, Ty::U16)].into_iter().find(|(name, _)| self.lang.items.get(name) == Some(&d)).map(|x| x.1)
    }
    pub fn is_std(&self, d: DefId) -> bool {
        let mut at = d;
        while self.defs[at].parent.is_some() {
            at = self.defs[at].parent;
        }
        self.defs[at].name == dream_base::sym::STD
    }
    pub fn rank_types(&self, first: DefId) {
        crate::ty::rank_from(first, self.ranks_of_types(first));
    }
    pub fn ranks_of_types(&self, first: DefId) -> Vec<u128> {
        let rank = |d: DefId| {
            let def = &self.defs[d];
            if !matches!(def.kind, DefKind::Struct | DefKind::Enum) {
                return 0;
            }
            let (mut h, mut at, mut root) = (dream_base::StableHasher::default(), d, d);
            while at.is_some() {
                h.u64(self.defs[at].name.stable_hash());
                (root, at) = (at, self.defs[at].parent);
            }
            if self.defs[root].name == dream_base::sym::STD {
                return 0;
            }
            let mut start = [0; 8];
            start.iter_mut().zip(def.name.as_str().bytes()).for_each(|(to, b)| *to = b);
            (u64::from_be_bytes(start) as u128) << 64 | h.finish().0 as u128
        };
        (first.0..self.defs.len() as u32).map(DefId).map(rank).collect()
    }
    pub fn is_lawful(&self, t: Ty) -> bool {
        !t.any(&mut |t| match t.kind() {
            TyKind::Float(_) => true,
            TyKind::Adt(d, _) => self.unlawful.contains(&d),
            _ => false,
        })
    }
    pub fn promises_something(&self, trait_: DefId) -> bool {
        let has_contracts = |t: &Trait| t.methods.iter().any(|m| self.fns.get(&m.1).is_some_and(|s| s.has_contracts));
        self.promises(trait_, &has_contracts, &mut vec![])
    }
    pub fn service_promises(&self, service: Ty) -> bool {
        let TyKind::Service(s, _) = service.kind() else { return false };
        self.services.get(&s).is_some_and(|s| s.methods.iter().any(|m| self.fns.get(&m.1).is_some_and(|f| f.has_contracts)))
    }
    pub fn promises_order(&self, trait_: DefId) -> bool {
        self.promises(trait_, &|_| false, &mut vec![])
    }
    fn promises(&self, trait_: DefId, itself: &dyn Fn(&Trait) -> bool, seen: &mut Vec<DefId>) -> bool {
        if seen.contains(&trait_) {
            return false;
        }
        seen.push(trait_);
        let of_order = [dream_base::sym::EQ, dream_base::sym::ORD].iter().any(|s| self.lang.items.get(s) == Some(&trait_));
        of_order || self.traits.get(&trait_).is_some_and(|t| itself(t) || t.supers.iter().chain(t.promises.iter().map(|p| &p.1)).any(|s| self.promises(s.def, itself, seen)))
    }
    pub fn bounds_of(&self, d: DefId) -> &[Bound] {
        if let Some(s) = self.fns.get(&d) {
            return &s.generics.bounds;
        }
        let parent = self.defs[d].parent;
        self.impls.get(&parent).map(|i| &i.generics).or_else(|| self.traits.get(&parent).map(|t| &t.generics)).map_or(&[], |g| &g.bounds)
    }
    pub fn trait_method(&self, trait_: DefId, name: Symbol) -> Option<DefId> {
        self.traits.get(&trait_)?.methods.iter().find(|m| m.0 == name).map(|m| m.1)
    }
    pub fn promised(&self, def: DefId, targs: Tys) -> Option<(DefId, Tys)> {
        let parent = self.defs[def].parent;
        let im = self.impls.get(&parent)?;
        let name = self.defs[def].name;
        let shared = im.generics.params.len();
        let own: Vec<Ty> = match targs.get(shared..) {
            Some(own) if !targs.is_empty() => own.to_vec(),
            _ => self.fns.get(&def)?.generics.params.iter().enumerate().skip(shared).map(|(i, q)| Ty::param(i as u32, q.name)).collect(),
        };
        let subst = |t: Ty| if targs.is_empty() { t } else { t.subst(targs) };
        match im.of {
            ImplOf::Inherent => None,
            ImplOf::Trait(t) => {
                let m = self.trait_method(t.def, name)?;
                let mut v = vec![subst(im.ty)];
                v.extend(t.args.iter().map(|x| subst(*x)));
                v.extend_from_slice(&own);
                Some((m, crate::intern_tys(&v)))
            }
            ImplOf::Service(s, a) => {
                let m = self.services.get(&s)?.methods.iter().find(|m| m.0 == name)?.1;
                let mut v: Vec<Ty> = a.iter().map(|x| subst(*x)).collect();
                v.extend_from_slice(&own);
                Some((m, crate::intern_tys(&v)))
            }
        }
    }
    #[inline]
    pub fn body(&self, d: DefId) -> Option<&Body> {
        self.changeable.note(d);
        self.contract(d)
    }
    pub fn trust(&mut self, module: DefId, is_trusted: bool, gives_back: GivesBack) {
        if gives_back == GivesBack::Nothing {
            self.giving_back.remove(&module);
        } else {
            self.giving_back.insert(module, gives_back);
        }
        self.defs[module].trusted = is_trusted;
        if is_trusted && !self.is_std(module) {
            self.trusting.insert(module);
        } else {
            self.trusting.remove(&module);
        }
    }
    pub fn trusts(&self) -> bool {
        !self.trusting.is_empty()
    }
    pub fn states_of_memory(&self, d: DefId) -> bool {
        self.lang.items.get(&self.defs[d].name) == Some(&d) && MEMORY_STATES.contains(&self.defs[d].name.as_str())
    }
    #[inline]
    pub fn contract(&self, d: DefId) -> Option<&Body> {
        match self.bodies.get(d) {
            Some(Some(b)) => Some(b),
            _ => self.packed.get(d).or_else(|| self.not_looked_at(d)),
        }
    }
    #[cold]
    fn not_looked_at(&self, d: DefId) -> Option<&Body> {
        if self.is_std(d) && self.fns.get(&d).is_some_and(|s| s.has_body || s.has_contracts) {
            reads::note(Read::unread());
        }
        None
    }
    pub fn has_body(&self, d: DefId) -> bool {
        self.changeable.note(d);
        self.is_there(d)
    }
    pub fn with_bodies(&self) -> impl Iterator<Item = DefId> {
        self.with_bodies_from(0)
    }
    pub fn with_bodies_from(&self, first: usize) -> impl Iterator<Item = DefId> {
        let own = |d: &DefId| self.bodies[*d].is_some();
        (first as u32..self.bodies.len() as u32).map(DefId).filter(move |d| own(d) || self.packed.has(*d))
    }
    pub fn fold_bodies(&mut self) {
        self.bodies.raw.iter_mut().flatten().for_each(OwnBody::fold);
    }
    pub fn pack_bodies(&mut self) {
        self.packed = crate::compact::Bodies::pack(&self.bodies.raw);
        self.bodies.raw.fill_with(|| None);
    }
    pub fn note_library(&mut self) {
        self.library = Library { defs: self.defs.len(), adts: self.adts.len(), fns: self.fns.len(), impls: self.impls.len(), of_c: self.of_c().map(|f| f.0).collect(), with_invariant: self.with_invariant().collect(), with_ghosts: self.with_ghosts().collect(), companions: self.companions().collect(), paths: vec![], constants: vec![], shown: vec![], doings: vec![], prepared: None };
    }
    pub fn with_invariant(&self) -> impl Iterator<Item = DefId> {
        let says_one = |a: &Adt| a.invariant.is_some_and(|i| self.contract(i).is_none_or(|b| !b.requires.is_empty()));
        let new = self.adts.iter_from(self.library.adts).filter(move |a| says_one(a.1)).map(|a| *a.0);
        self.library.with_invariant.iter().copied().chain(new)
    }
    pub fn with_ghosts(&self) -> impl Iterator<Item = DefId> {
        let ghost = self.lang.get("Ghost").unwrap_or(DefId::NONE);
        let has_one = move |a: &Adt| ghost.is_some() && a.variants.iter().any(|v| v.fields.iter().any(|f| f.ty.as_adt().is_some_and(|x| x.0 == ghost)));
        let new = self.adts.iter_from(self.library.adts).filter(move |a| has_one(a.1)).map(|a| *a.0);
        self.library.with_ghosts.iter().copied().chain(new)
    }
    pub fn companions(&self) -> impl Iterator<Item = DefId> {
        let new = self.fns.iter_from(self.library.fns).flat_map(|f| f.1.only_with.iter().copied());
        self.library.companions.iter().copied().chain(new)
    }
    pub fn of_c(&self) -> impl Iterator<Item = (DefId, &FnSig)> {
        let mut new: Vec<DefId> = self.fns.iter_from(self.library.fns).filter(|(_, s)| s.c.is_some()).map(|(d, _)| *d).collect();
        new.sort_unstable();
        self.library.of_c.clone().into_iter().chain(new).map(|d| (d, &self.fns[&d]))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capture {
    pub ghost: bool,
    pub local: LocalId,
    pub mode: Mode,
    pub ty: Ty,
}
