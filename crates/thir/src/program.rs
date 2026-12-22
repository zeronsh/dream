use crate::body::Body;
use crate::ty::{Mode, Ty, Tys};
use crate::{Intrinsic, LocalId};
use dream_base::{FxHashMap, Hash128, IndexVec, Span, Symbol, newtype_index};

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
    pub hash: Hash128,
}

#[derive(Clone, Debug, Default)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    pub parent_count: u32,
    pub bounds: Vec<Bound>,
}
#[derive(Clone, Copy, Debug)]
pub struct GenericParam {
    pub name: Symbol,
    pub kind: GenericKind,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenericKind {
    Type,
    Const(Ty),
    Implicit,
    Errors,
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
    pub variants: Vec<Variant>,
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
    pub default: Option<DefId>,
    pub span: Span,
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
#[derive(Clone, Debug)]
pub struct FnSig {
    pub generics: Generics,
    pub flavor: FnFlavor,
    pub params: Vec<Param>,
    pub has_self: bool,
    pub ret: Ty,
    pub generator: Option<Ty>,
    pub needs: Vec<Ty>,
    pub fails: Vec<Ty>,
    pub inline: InlineHint,
    pub cold: bool,
    pub intrinsic: Option<Intrinsic>,
    pub has_body: bool,
    pub has_contracts: bool,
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
    pub assoc: Vec<Symbol>,
}
#[derive(Clone, Debug, Default)]
pub struct Service {
    pub generics: Generics,
    pub methods: Vec<(Symbol, DefId)>,
    pub root_handler: Option<DefId>,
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
    pub shape: Option<LawShape>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LawShape {
    Associative(DefId),
    Commutative(DefId),
    LeftIdentity(DefId),
    RightIdentity(DefId),
    Idempotent(DefId),
}

#[derive(Clone, Debug, Default)]
pub struct Lang {
    pub items: FxHashMap<Symbol, DefId>,
}
impl Lang {
    pub fn get(&self, name: &str) -> Option<DefId> {
        self.items.get(&Symbol::intern(name)).copied()
    }
}

#[derive(Default)]
pub struct Program {
    pub defs: IndexVec<DefId, Def>,
    pub adts: FxHashMap<DefId, Adt>,
    pub fns: FxHashMap<DefId, FnSig>,
    pub traits: FxHashMap<DefId, Trait>,
    pub services: FxHashMap<DefId, Service>,
    pub impls: FxHashMap<DefId, Impl>,
    pub impls_of_trait: FxHashMap<DefId, Vec<DefId>>,
    pub impls_of_service: FxHashMap<DefId, Vec<DefId>>,
    pub consts: FxHashMap<DefId, Ty>,
    pub laws: FxHashMap<DefId, Law>,
    pub bodies: IndexVec<DefId, Option<Box<Body>>>,
    pub opaque: FxHashMap<DefId, OpaqueIter>,
    pub tests: Vec<DefId>,
    pub main: Option<DefId>,
    pub lang: Lang,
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
}

impl Program {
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
        t.display(&|d| self.defs[d].name.to_string())
    }
    pub fn sig(&self, d: DefId) -> &FnSig {
        &self.fns[&d]
    }
    pub fn body(&self, d: DefId) -> Option<&Body> {
        self.bodies.get(d).and_then(|b| b.as_deref())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capture {
    pub local: LocalId,
    pub mode: Mode,
    pub ty: Ty,
}
