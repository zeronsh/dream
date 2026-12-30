use dream_base::packages::{GivesBack, Reach};
use dream_ast::{Ast, Sheet, ExprId, ItemId, TyId};
pub use dream_base::similar::Closest;
use dream_base::unread::{Hint, Sort};
use dream_expand::elsewhere::{Elsewhere, Wanted};
use dream_base::{Diag, FxHashMap, IndexVec, SourceMap, Span, Symbol, newtype_index, sym};
use dream_thir::{CKind, DefId, ImplOf, Program, Ty};
use std::ops::{Deref, DerefMut};
use std::sync::Mutex;

newtype_index!(pub struct ScopeId, "scope");

const MODULES_OF_SYSTEM_CALLS: [&str; 6] = ["sys", "windows", "freebsd", "vdso", "wasm", "wasi"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Names {
    pub ty: DefId,
    pub val: DefId,
    pub module: DefId,
    pub below: DefId,
    pub variant: (DefId, u32),
    pub exported: u8,
}
pub const TY: u8 = 1;
pub const VAL: u8 = 2;
pub const MODULE: u8 = 4;
pub const VARIANT: u8 = 8;
impl Names {
    pub const NONE: Names = Names { ty: DefId::NONE, val: DefId::NONE, module: DefId::NONE, below: DefId::NONE, variant: (DefId::NONE, 0), exported: 0 };
    pub fn is_empty(&self) -> bool {
        self.ty.is_none() && self.val.is_none() && self.module.is_none() && self.variant.0.is_none()
    }
    pub fn has_below(&mut self, module: DefId) {
        if self.module.is_none() || self.module == self.below {
            self.module = module;
        }
        self.below = module;
        self.exported |= MODULE;
    }
    pub fn of_a_path(mut self) -> Names {
        if self.below.is_some() {
            self.module = self.below;
        }
        self
    }
    pub fn only_exported(mut self) -> Names {
        if self.exported & TY == 0 {
            self.ty = DefId::NONE;
        }
        if self.exported & VAL == 0 {
            self.val = DefId::NONE;
        }
        if self.exported & MODULE == 0 {
            self.module = DefId::NONE;
        }
        if self.exported & VARIANT == 0 {
            self.variant = (DefId::NONE, 0);
        }
        self
    }
}

#[derive(Clone)]
pub struct Scope {
    pub parent: ScopeId,
    pub module: DefId,
    pub names: FxHashMap<Symbol, Names>,
    pub key: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct Src {
    pub ast: u32,
    pub item: ItemId,
    pub scope: ScopeId,
    pub thunk: ExprId,
    pub thunk_ty: TyId,
}

macro_rules! lang_items {
    ($($field:ident = $name:expr),* $(,)?) => {
        #[derive(Clone, Copy, Debug)]
        pub struct LangIds { $(pub $field: DefId),* }
        impl LangIds {
            pub const NONE: LangIds = LangIds { $($field: DefId::NONE),* };
            pub fn load(p: &Program) -> LangIds {
                LangIds { $($field: p.lang.get($name).unwrap_or(DefId::NONE)),* }
            }
        }
    };
}
lang_items! {
    option = "Option", result = "Result", vec = "Vec", string = "String", map = "Map", boxed = "Box", iter = "Iter", release = "Release",
    range = "Range", range_inclusive = "RangeInclusive", range_from = "RangeFrom", range_to = "RangeTo",
    eq = "Eq", ord = "Ord", display = "Display", debug = "Debug", copy = "Copy", owned = "Owned", is = "Is", downcast = "Downcast", clone = "Clone", from = "From", index = "Index", index_mut = "IndexMut", int = "Int",
    add = "Add", sub = "Sub", mul = "Mul", div = "Div", rem = "Rem", neg = "Neg", not = "Not",
    bit_and = "BitAnd", bit_or = "BitOr", bit_xor = "BitXor", shl = "Shl", shr = "Shr",
    add_assign = "AddAssign", sub_assign = "SubAssign", mul_assign = "MulAssign", div_assign = "DivAssign", rem_assign = "RemAssign",
    bit_and_assign = "BitAndAssign", bit_or_assign = "BitOrAssign", bit_xor_assign = "BitXorAssign", shl_assign = "ShlAssign", shr_assign = "ShrAssign",
    code = "Code", item = "Item", alloc = "Alloc", c_region = "c.region", reference = "Ref", ghost = "Ghost", stays_text = "stays_text",
}

pub type MemberMap = FxHashMap<(u64, Symbol), Vec<(DefId, DefId)>>;
pub type InnerMap = FxHashMap<(u64, Symbol, Option<u64>), Vec<(DefId, DefId)>>;
pub const CROWDED: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Number {
    pub ast: u32,
    pub expr: ExprId,
    pub scope: ScopeId,
    pub ty: Ty,
    pub value: i128,
}
pub struct Numbers {
    pub values: dream_expand::Numbers,
    pub constants: Mutex<FxHashMap<(DefId, Ty), i128>>,
    pub used: Mutex<Vec<Number>>,
    pub aliases: Mutex<FxHashMap<DefId, Ty>>,
    pub open: std::sync::atomic::AtomicBool,
}
impl Numbers {
    pub fn new(whole: bool) -> Numbers {
        Numbers { values: dream_expand::Numbers::new(whole), constants: Mutex::default(), used: Mutex::default(), aliases: Mutex::default(), open: Default::default() }
    }
}

pub struct Cx<'a> {
    pub asts: &'a [Sheet],
    pub sm: &'a SourceMap,
    pub uses: Option<&'a crate::uses::Uses>,
    pub numbers: Numbers,
    pub known: State,
}
impl Deref for Cx<'_> {
    type Target = State;
    #[inline]
    fn deref(&self) -> &State {
        &self.known
    }
}
impl DerefMut for Cx<'_> {
    #[inline]
    fn deref_mut(&mut self) -> &mut State {
        &mut self.known
    }
}

#[derive(Clone)]
pub struct Declared {
    pub constants: Vec<Option<Ty>>,
    pub alias: Ty,
}
#[derive(Clone, Copy)]
pub struct Literal {
    pub is_negated: bool,
    pub kind: dream_ast::ExprKind,
}

#[derive(Clone)]
pub struct State {
    pub p: Program,
    pub src: IndexVec<DefId, Src>,
    pub scopes: IndexVec<ScopeId, Scope>,
    pub modules: FxHashMap<Symbol, DefId>,
    pub module_scope: FxHashMap<DefId, ScopeId>,
    pub prelude: ScopeId,
    pub item_defs: Vec<FxHashMap<ItemId, DefId>>,
    pub block_scopes: Vec<FxHashMap<ExprId, ScopeId>>,
    pub thunks: FxHashMap<(u32, ExprId), DefId>,
    pub inherent: MemberMap,
    pub handler_methods: MemberMap,
    pub crowded: [InnerMap; 2],
    pub own_variants: FxHashMap<(DefId, Symbol), (DefId, u32)>,
    pub trait_methods: FxHashMap<Symbol, Vec<(DefId, DefId)>>,
    pub traits_with_type: FxHashMap<Symbol, Vec<DefId>>,
    pub lang: LangIds,
    pub old: Extent,
    pub knows_impls: bool,
    pub mentions: crate::mentions::Mentions,
    pub looked_into: (Vec<(u32, ItemId)>, Vec<u32>, Vec<dream_expand::InVain>),
    pub proof_scopes: FxHashMap<DefId, ScopeId>,
    pub held: Option<FxHashMap<DefId, Vec<bool>>>,
    pub declared: FxHashMap<DefId, Declared>,
    pub literals: FxHashMap<DefId, Literal>,
    pub for_wasm: bool,
    pub lacks: &'static [(&'static str, &'static str)],
    pub system: &'static str,
}
impl Default for State {
    fn default() -> State {
        State {
            p: Program::default(),
            src: IndexVec::new(),
            scopes: IndexVec::new(),
            modules: FxHashMap::default(),
            module_scope: FxHashMap::default(),
            prelude: ScopeId::NONE,
            item_defs: vec![],
            block_scopes: vec![],
            thunks: FxHashMap::default(),
            inherent: FxHashMap::default(),
            handler_methods: FxHashMap::default(),
            crowded: Default::default(),
            own_variants: FxHashMap::default(),
            trait_methods: FxHashMap::default(),
            traits_with_type: FxHashMap::default(),
            lang: LangIds::NONE,
            old: Extent::default(),
            knows_impls: false,
            mentions: Default::default(),
            looked_into: Default::default(),
            proof_scopes: Default::default(),
            held: None,
            declared: Default::default(),
            literals: Default::default(),
            for_wasm: false,
            lacks: &[],
            system: "",
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct Extent {
    pub asts: usize,
    pub defs: usize,
    pub scopes: usize,
    pub adts: usize,
    pub fns: usize,
    pub traits: usize,
    pub impls: usize,
    pub consts: usize,
}
impl State {
    pub fn extent(&self) -> Extent {
        let p = &self.p;
        Extent { asts: self.item_defs.len(), defs: p.defs.len(), scopes: self.scopes.len(), adts: p.adts.len(), fns: p.fns.len(), traits: p.traits.len(), impls: p.impls.len(), consts: p.consts.len() }
    }
    pub fn is_old(&self, d: DefId) -> bool {
        (d.0 as usize) < self.old.defs
    }
    pub fn in_library(&self, d: DefId) -> bool {
        (d.0 as usize) < self.p.library.defs
    }
    pub fn new_defs(&self) -> impl Iterator<Item = DefId> + use<> {
        (self.old.defs as u32..self.p.defs.len() as u32).map(DefId)
    }
}

impl<'a> Cx<'a> {
    pub fn literal_of(&self, thunk: DefId) -> Literal {
        if self.in_library(thunk) {
            return self.literals.get(&thunk).copied().unwrap_or(Literal { is_negated: false, kind: dream_ast::ExprKind::Error });
        }
        let src = self.src[thunk];
        let a = &self.asts[src.ast as usize];
        match a.exprs[src.thunk].kind {
            dream_ast::ExprKind::Unary(dream_ast::UnOp::Neg, x) => Literal { is_negated: true, kind: a.exprs[x].kind },
            kind => Literal { is_negated: false, kind },
        }
    }
    pub fn ast(&self, d: DefId) -> &'a Ast {
        &self.asts[self.src[d].ast as usize]
    }
    pub fn item(&self, d: DefId) -> &'a dream_ast::Item {
        let s = self.src[d];
        &self.asts[s.ast as usize].items[s.item]
    }
    pub fn name(&self, d: DefId) -> Symbol {
        self.p.defs[d].name
    }
    pub fn module_of(&self, mut d: DefId) -> DefId {
        while self.p.defs[d].kind != dream_thir::DefKind::Module {
            d = self.p.defs[d].parent;
        }
        d
    }
    pub fn place_members(&mut self) {
        let (worlds, packages) = (&self.sm.worlds, &self.sm.packages);
        let number = |(name, d): (&Symbol, &DefId)| match worlds.of_std.get(name.as_str()) {
            Some(n) => Some((*d, *n)),
            None if self.known.p.defs[*d].parent.is_none() => Some((*d, packages.number_of(name.as_str())? as u32)),
            None => None,
        };
        let homes = if worlds.is_one() { Default::default() } else { self.known.modules.iter().filter_map(number).collect() };
        (self.known.p.homes, self.known.p.worlds) = (homes, worlds.clone());
    }
    pub fn package_of(&self, mut d: DefId) -> DefId {
        while self.p.defs[d].parent.is_some() {
            d = self.p.defs[d].parent;
        }
        d
    }
    pub fn add_test(&mut self, d: DefId) {
        if self.sm.packages.tested || self.sm.packages.owns(self.module_name_of(d)) {
            self.p.tests.push(d);
        }
    }
    pub fn module_name_of(&self, d: DefId) -> &str {
        self.name(self.package_of(d)).as_str()
    }
    pub fn reach<'s>(&'s self, home: DefId, first: Symbol) -> Reach<'s> {
        if self.sm.packages.is_alone() { Reach::Module(first.as_str().into()) } else { self.sm.packages.reach(self.module_name_of(home), first.as_str()) }
    }
    pub fn first_names(&self, home: DefId) -> Vec<Symbol> {
        let packages = &self.sm.packages;
        let member = packages.member_of(self.module_name_of(home));
        let listed = member.map_or(&packages.uses, |m| &m.uses).iter().map(|u| Symbol::intern(&u.0));
        let own: Vec<Symbol> = match member {
            Some(m) if m.program.is_some() => {
                let own = |s: &Symbol| s.as_str().strip_suffix(&m.global[..]).filter(|n| !n.contains('.')).map(Symbol::intern);
                self.modules.keys().filter_map(own).chain([sym::STD]).collect()
            }
            Some(m) => vec![Symbol::intern(&m.name), sym::STD],
            None => self.modules.keys().copied().filter(|m| !m.as_str().contains('.') && packages.number_of(m.as_str()).is_none()).collect(),
        };
        own.into_iter().chain(listed).collect()
    }
    pub fn about_packages(&self, d: Diag, home: DefId, first: Symbol) -> Diag {
        let packages = &self.sm.packages;
        match packages.member_of(self.module_name_of(home)) {
            Some(m) if m.program.is_none() && !m.is_ours && self.modules.contains_key(&first) => d.note(format!("the package `{}` sees only itself, std and the packages below `[dependencies]` in its `dream.toml`", m.name)),
            _ if packages.official.iter().any(|o| o.name == first.as_str()) => d.note(format!("it is a package that comes with the compiler: `dream add {first}`")),
            _ => d,
        }
    }
    pub fn writer(&self, home: DefId, first: Symbol) -> DefId {
        first.as_str().split_once('#').and_then(|(_, module)| self.modules.get(&Symbol::intern(module))).copied().unwrap_or(home)
    }
    pub fn hidden_module(&self, home: DefId, module: DefId, name: dream_ast::Ident) -> Option<Diag> {
        let packages = &self.sm.packages;
        if packages.is_alone() {
            return None;
        }
        let path = self.p.path(module);
        let member = packages.member_of(&path)?;
        if packages.sees(&self.p.path(self.module_of(home)), &path) || member.global == self.module_name_of(home) {
            return None;
        }
        let shown = packages.called_from("", &path);
        let public = member.public.iter().map(|m| format!("`{m}`")).collect::<Vec<_>>().join(", ");
        Some(Diag::error("E0103", name.span, format!("the module `{shown}` is private to the package `{}`", member.name)).note(format!("its public modules are {public}")))
    }
    pub fn in_std(&self, d: DefId) -> bool {
        self.name(self.package_of(d)) == sym::STD
    }
    pub fn is_in_sight(&self, from: DefId, d: DefId) -> bool {
        if self.in_library(d) || self.in_std(d) {
            return true;
        }
        let [from, to] = [from, d].map(|d| self.package_of(d));
        if from == to || self.name(from) == sym::STD {
            return from == to;
        }
        let packages = &self.sm.packages;
        let [from, to] = [from, to].map(|d| packages.number_of(self.name(d).as_str()));
        from.is_none_or(|from| to.is_some_and(|to| packages.builds_on(from, to)))
    }
    pub fn trusts(&self, d: DefId) -> bool {
        self.p.defs[self.module_of(d)].trusted
    }
    pub fn in_package(&self, d: DefId) -> bool {
        self.sm.packages.package_of(self.module_name_of(d)).is_some()
    }
    pub fn comes_with_the_compiler(&self, d: DefId) -> bool {
        let (packages, module) = (&self.sm.packages, self.module_name_of(d));
        self.in_std(d) || packages.member_of(module).map_or_else(|| packages.package_of(module).is_some_and(|name| packages.official.iter().any(|o| o.name == name)), |m| packages.is_of_compiler(m))
    }
    pub fn package_gives_back(&self, module: DefId) -> GivesBack {
        if self.in_std(module) { GivesBack::Nothing } else { self.sm.packages.gives_back(self.module_name_of(module)) }
    }
    fn is_of_one_package(&self, d: DefId, from: DefId) -> bool {
        self.package_of(d) == self.package_of(from) && self.in_package(d)
    }
    fn home_shown(&self, d: DefId) -> String {
        match self.sm.packages.package_of(self.module_name_of(d)) {
            Some(package) => format!("the package `{package}`"),
            None => "std".into(),
        }
    }
    pub fn may_use(&self, inside: DefId, from: DefId) -> bool {
        self.is_open_to(inside, from) && self.declared_in_interface(inside).is_none_or(|m| self.is_open_to(m, from))
    }
    fn is_open_to(&self, inside: DefId, from: DefId) -> bool {
        let d = &self.p.defs[inside];
        !d.internal || self.in_std(from) || self.is_of_one_package(inside, from) || d.raw && self.trusts(from)
    }
    fn declared_in_interface(&self, d: DefId) -> Option<DefId> {
        let methods = match self.p.impls.get(&self.p.defs[d].parent)?.of {
            ImplOf::Inherent => return None,
            ImplOf::Trait(t) => &self.p.traits.get(&t.def)?.methods,
            ImplOf::Service(s, _) => &self.p.services.get(&s)?.methods,
        };
        methods.iter().find(|m| m.0 == self.p.defs[d].name).map(|m| m.1)
    }
    pub fn unsealed_for(&self, d: DefId, from: DefId) -> bool {
        if self.union_field(d).is_some() {
            return self.in_std(from);
        }
        if !self.p.defs[d].sealed {
            return true;
        }
        if self.in_std(d) { self.in_std(from) } else { self.module_of(d) == self.module_of(from) || self.trusts(from) && self.is_of_one_package(d, from) }
    }
    pub fn union_field(&self, d: DefId) -> Option<Symbol> {
        let a = self.p.adts.get(&d).filter(|a| a.c == Some(CKind::Union))?;
        Some(a.variants.first()?.fields.first()?.name)
    }
    pub fn who_may(&self, d: DefId) -> String {
        if let Some(f) = self.union_field(d) {
            return format!("only the functions of a union, such as `of_{f}`,");
        }
        if self.in_std(d) || self.in_package(d) { format!("only {}", self.home_shown(d)) } else { format!("only the module `{}`", self.p.path(self.module_of(d))) }
    }
    pub fn is_written_at_home(&self, name: Symbol, d: DefId) -> bool {
        let Some((_, home)) = name.as_str().split_once('#') else { return false };
        let packages = &self.sm.packages;
        home.starts_with("std.") || packages.package_of(home).is_some_and(|p| packages.package_of(self.module_name_of(d)) == Some(p))
    }
    pub fn internal_name(&self, n: Names, from: DefId, name: dream_ast::Ident) -> Option<Diag> {
        let hidden = [n.ty, n.val].into_iter().find(|d| d.is_some() && !self.may_use(*d, from));
        hidden.filter(|d| !self.is_written_at_home(name.sym, *d)).map(|d| self.internal(d, name))
    }
    pub fn makes_system_calls(&self, module: DefId) -> bool {
        MODULES_OF_SYSTEM_CALLS.contains(&self.p.defs[module].name.as_str()) && self.in_std(module)
    }
    pub fn is_edited_here(&self, d: DefId) -> bool {
        let packages = &self.sm.packages;
        !self.in_std(d) && packages.member_of(self.module_name_of(d)).is_none_or(|m| m.is_ours || m.kept().is_none())
    }
    pub fn internal(&self, d: DefId, name: dream_ast::Ident) -> Diag {
        let d = if self.p.defs[d].internal { d } else { self.declared_in_interface(d).unwrap_or(d) };
        if self.p.defs[d].raw {
            let home = self.p.path(self.module_of(d));
            if matches!((home.as_str(), name.sym.as_str()), ("std.os", "bytes" | "text") | ("std.shared", "read_in_place" | "change_in_place") | ("gpu", "of_file" | "bytes" | "change")) {
                return Diag::error("E0103", name.span, format!("`{}` lends what other programs can change", name.sym))
                    .note("what is read twice of it may be two things, so read out of it and look at the copy: `read_from`, `load` and `read_text` of `Mapped`, `read` and `change` of `Shared`")
                    .note("only a module that begins with the line `@trusted` may use it, where it is certain that nobody changes or cuts the file");
            }
            let does = if self.makes_system_calls(self.module_of(d)) { "asks the system itself" } else { "works on raw memory" };
            return Diag::error("E0103", name.span, format!("`{}` {does}", name.sym)).note("only a module that begins with the line `@trusted` may use it");
        }
        Diag::error("E0103", name.span, format!("`{}` is internal to {}", name.sym, self.home_shown(d)))
    }
    pub fn lookup(&self, mut s: ScopeId, name: Symbol, ns: u8) -> Names {
        while s.is_some() {
            let sc = &self.scopes[s];
            if let Some(n) = sc.names.get(&name)
                && n.has(ns)
            {
                return *n;
            }
            if sc.key != 0 {
                self.sm.unread.looked_up(sc.key, name);
            }
            s = sc.parent;
        }
        self.at_home(name, ns)
    }
    fn at_home(&self, name: Symbol, ns: u8) -> Names {
        let Some((base, home)) = name.as_str().split_once('#') else { return Names::NONE };
        let scope = self.modules.get(&Symbol::intern(home)).and_then(|m| self.module_scope.get(m));
        let found = scope.and_then(|s| self.scopes[*s].names.get(&Symbol::intern(base)).copied());
        found.filter(|n| n.has(ns)).unwrap_or(Names::NONE)
    }
    pub fn suggest(&self, mut s: ScopeId, name: Symbol, ns: u8) -> Option<Symbol> {
        let mut best = Closest::new(name.as_str());
        while s.is_some() {
            let sc = &self.scopes[s];
            if sc.key != 0 {
                self.sm.unread.offer(Hint::Name { module: sc.key }, |_, name, sort| {
                    if sort.fits(ns) {
                        best.offer(name);
                    }
                });
            }
            for (k, n) in &sc.names {
                if n.has(ns) {
                    best.offer(*k);
                }
            }
            s = sc.parent;
        }
        best.get()
    }
    pub fn elsewhere(&self, scope: ScopeId, name: Symbol, ns: u8) -> Vec<String> {
        self.known_makers(scope, name, ns).into_iter().map(|m| m.1).collect()
    }
    fn known_makers(&self, scope: ScopeId, name: Symbol, ns: u8) -> Vec<(String, String)> {
        let home = self.scopes[scope].module;
        let mut makers: Vec<(String, String)> = vec![];
        self.sm.unread.offer(Hint::Anywhere { name }, |module, name, sort| {
            if sort.fits(ns) && module != self.p.path(home) && self.sm.packages.sees(self.module_name_of(home), module) {
                makers.push((module.to_owned(), format!("{module}.{name}")));
            }
        });
        let shown = |m: DefId| self.sm.packages.called_from(self.module_name_of(home), &self.p.path(m));
        let can_be_named = |m: &str| m.split('.').all(|part| !part.is_empty() && part.chars().all(|c| c == '_' || c.is_alphanumeric()));
        for (&m, &s) in &self.module_scope {
            let Some(n) = self.scopes[s].names.get(&name) else { continue };
            let n = n.only_exported();
            let d = if ns & TY != 0 && n.ty.is_some() { n.ty } else if ns & VAL != 0 { n.val } else { DefId::NONE };
            if d.is_some() && m != home && can_be_named(&shown(m)) && self.sm.packages.sees(self.module_name_of(home), &self.p.path(m)) && self.module_of(d) == m && (!self.p.defs[d].internal || self.p.defs[d].raw && self.p.defs[home].trusted) {
                makers.push((self.p.path(m), format!("{}.{name}", shown(m))));
            }
        }
        makers
    }
    pub fn anywhere(&self, scope: ScopeId, name: Symbol, ns: u8) -> Vec<String> {
        let from = self.module_name_of(self.scopes[scope].module);
        let mut out = Elsewhere::in_packages(&self.sm, from, if ns & VAL != 0 { Wanted::Item(name) } else { Wanted::Type(name) });
        for (maker, path) in self.known_makers(scope, name, ns) {
            out.offer(maker.clone(), &maker, path);
        }
        out.paths()
    }
    pub fn made_public(&self, d: Diag, at: DefId, seen_in: DefId) -> Diag {
        if at.is_none() {
            return d;
        }
        let home = self.module_of(at);
        let name = self.p.defs[at].name;
        let is_public = home != seen_in && self.module_scope.get(&home).and_then(|s| self.scopes[*s].names.get(&name)).is_some_and(|n| !n.only_exported().is_empty());
        if is_public {
            return d.note(format!("it comes from another module: `{}`", self.p.path(at)));
        }
        if self.is_edited_here(at) { d.label(self.p.defs[at].span, "add `pub` here to use it from other modules") } else { d }
    }
    pub fn import_missing(&self, d: Diag, scope: ScopeId, name: Symbol, ns: u8) -> Result<Diag, Diag> {
        let paths = self.anywhere(scope, name, ns);
        let [path] = &paths[..] else {
            let shown: Vec<String> = paths.iter().take(4).map(|p| format!("`use {p}`")).collect();
            return if paths.is_empty() { Err(d) } else { Ok(d.note(format!("bring it into scope with {}", shown.join(" or ")))) };
        };
        Ok(self.with_use(d.note(format!("bring it into scope with `use {path}`")), path))
    }
    pub fn with_trait_named(&self, d: Diag, scope: ScopeId, of: DefId) -> Diag {
        let name = self.p.defs[of].name;
        if self.lookup(scope, name, TY).ty.is_some() {
            return d;
        }
        let own = self.p.path(of);
        match self.anywhere(scope, name, TY).contains(&own) {
            true => self.with_use(d.note(format!("bring it into scope with `use {own}`")), &own),
            false => self.import_missing(d, scope, name, TY).unwrap_or_else(|d| d),
        }
    }
    pub fn with_use(&self, d: Diag, path: &str) -> Diag {
        self.sm.with_use(d, path)
    }
    pub fn with_word_before(&self, s: Span, word: &str) -> Span {
        let Some(file) = self.sm.file_of(s.lo).filter(|_| !s.is_made()).map(|f| self.sm.file(f)) else { return s };
        let before = file.text[..(self.sm.settled(s.lo) - file.base) as usize].trim_end();
        match before.strip_suffix(word) {
            Some(rest) => Span::new(self.sm.unsettled(file.base + rest.trim_end().len() as u32), s.hi),
            None => s,
        }
    }
    pub fn unread_module_with(&self, ty: DefId, name: Symbol) -> Option<(String, bool)> {
        let home = self.sm.file(self.sm.file_of(self.p.defs[ty].span.lo)?);
        let root = home.path.ancestors().nth(home.module.split('.').count())?;
        let ty = self.p.defs[ty].name;
        let is_read = |module: &str| self.modules.contains_key(&Symbol::intern(module));
        dream_base::package::modules_below(root).filter(|(module, _)| !is_read(module)).find_map(|(module, path)| {
            let text = std::fs::read_to_string(path).ok()?;
            has_method(&text, ty.as_str(), name.as_str()).then(|| (module, has_type(&text, ty.as_str())))
        })
    }
    pub fn show(&self, t: Ty) -> String {
        self.p.ty_str(t)
    }
}

trait Fits {
    fn fits(self, ns: u8) -> bool;
}
impl Fits for Sort {
    fn fits(self, ns: u8) -> bool {
        match self {
            Sort::Type => ns & TY != 0,
            Sort::Value => ns & VAL != 0,
            Sort::Any => true,
        }
    }
}

fn has_type(text: &str, ty: &str) -> bool {
    text.lines().filter(|l| !l.starts_with([' ', '\t'])).any(|line| {
        let mut words = line.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|w| !w.is_empty()).skip_while(|w| !matches!(*w, "struct" | "enum" | "type" | "union"));
        words.next().is_some() && words.next() == Some(ty)
    })
}

fn has_method(text: &str, ty: &str, name: &str) -> bool {
    let words = |line: &str| line.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|w| !w.is_empty()).map(str::to_owned).collect::<Vec<_>>();
    let mut is_inside = false;
    text.lines().any(|line| {
        if !line.starts_with([' ', '\t', '}', '{']) && !line.is_empty() {
            is_inside = line.starts_with("impl") && words(line).iter().any(|w| w == ty);
        }
        is_inside && words(line).windows(2).any(|w| w[0] == "fn" && w[1] == name)
    })
}

impl Names {
    pub fn has(&self, ns: u8) -> bool {
        ns & TY != 0 && self.ty.is_some() || ns & VAL != 0 && self.val.is_some() || ns & MODULE != 0 && self.module.is_some() || ns & VARIANT != 0 && self.variant.0.is_some()
    }
}

pub fn did_you_mean(d: Diag, s: Option<Symbol>) -> Diag {
    match s {
        Some(s) => {
            let at = d.span;
            d.label(at, format!("did you mean `{s}`?")).replace(at, s.as_str())
        }
        None => d,
    }
}

pub fn foreign_word(d: Diag, (advice, instead): (&'static str, Option<&'static str>)) -> Diag {
    let at = d.span;
    let d = if advice.is_empty() { d } else { d.note(advice) };
    match instead {
        Some(s) if advice.is_empty() => d.label(at, format!("write `{s}`")).replace(at, s),
        Some(s) => d.replace(at, s),
        None => d,
    }
}

pub fn head_key(t: Ty) -> Option<u64> {
    use dream_thir::TyKind::*;
    Some(match t.kind() {
        Adt(d, _) => 1 << 32 | d.0 as u64,
        Never => 2,
        Bool => 3,
        Char => 4,
        Int(i) => 16 + i as u64,
        Float(f) => 32 + f as u64,
        Str => 5,
        Slice(_) => 6,
        Array(..) => 7,
        Tuple(ts) => 64 + ts.len() as u64,
        Fn(_) => 8,
        Closure(..) => 9,
        Ptr(_) => 10,
        Simd(..) => 11,
        MutRef(_) => 12,
        View(_) => 1,
        ErrorSet(_) => 13,
        Service(d, _) => 2 << 32 | d.0 as u64,
        Any(ts) => 3 << 32 | crate::any::parts(ts).next().map_or(0, |x| x.0.0 as u64),
        Opaque(..) => 14,
        ConstInt(_) => 15,
        Error | Param(..) | Assoc { .. } | Infer(_) => return None,
    })
}

pub fn inner_key(t: Ty) -> Option<u64> {
    use dream_thir::TyKind::*;
    let first = match t.kind() {
        Adt(_, args) => *args.first()?,
        Slice(x) | Array(x, _) => x,
        Tuple(ts) => *ts.first()?,
        _ => return None,
    };
    if matches!(first.kind(), Adt(..) | Bool | Char | Int(_) | Float(_) | Str) { head_key(first) } else { None }
}
pub fn differ_inside(a: Ty, b: Ty) -> bool {
    matches!((inner_key(a), inner_key(b)), (Some(x), Some(y)) if x != y && head_key(a) == head_key(b))
}

pub(crate) fn param_span(cx: &Cx, d: DefId, i: usize) -> Span {
    let src = &cx.src[d];
    match cx.asts.get(src.ast as usize).map(|a| (a, a.items[src.item].kind)) {
        Some((a, dream_ast::ItemKind::Fn(f))) => a.params[f.params].get(i).map_or(def_span(cx, d), |p| p.name.span),
        _ => def_span(cx, d),
    }
}
pub fn def_span(cx: &Cx, d: DefId) -> Span {
    cx.p.defs[d].span
}
impl Cx<'_> {
    pub fn std_root(&self) -> DefId {
        self.p.defs.iter_enumerated().find(|(_, d)| d.kind == dream_thir::DefKind::Module && d.parent.is_none() && d.name == sym::STD).map_or(DefId::NONE, |(d, _)| d)
    }
}
