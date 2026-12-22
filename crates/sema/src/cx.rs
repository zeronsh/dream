use dream_ast::{Ast, ExprId, ItemId, TyId};
use dream_base::{Diag, FxHashMap, IndexVec, SourceMap, Span, Symbol, newtype_index, sym};
use dream_thir::{DefId, Program, Ty};
use std::sync::OnceLock;

newtype_index!(pub struct ScopeId, "scope");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Names {
    pub ty: DefId,
    pub val: DefId,
    pub module: DefId,
    pub variant: (DefId, u32),
    pub exported: u8,
}
pub const TY: u8 = 1;
pub const VAL: u8 = 2;
pub const MODULE: u8 = 4;
pub const VARIANT: u8 = 8;
impl Names {
    pub const NONE: Names = Names { ty: DefId::NONE, val: DefId::NONE, module: DefId::NONE, variant: (DefId::NONE, 0), exported: 0 };
    pub fn is_empty(&self) -> bool {
        self.ty.is_none() && self.val.is_none() && self.module.is_none() && self.variant.0.is_none()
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

pub struct Scope {
    pub parent: ScopeId,
    pub module: DefId,
    pub names: FxHashMap<Symbol, Names>,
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
    option = "Option", result = "Result", vec = "Vec", string = "String", iter = "Iter", release = "Release",
    range = "Range", range_inclusive = "RangeInclusive", range_from = "RangeFrom", range_to = "RangeTo",
    eq = "Eq", ord = "Ord", display = "Display", debug = "Debug", copy = "Copy", from = "From", index = "Index", int = "Int",
    add = "Add", sub = "Sub", mul = "Mul", div = "Div", rem = "Rem", neg = "Neg", not = "Not",
    bit_and = "BitAnd", bit_or = "BitOr", bit_xor = "BitXor", shl = "Shl", shr = "Shr",
    code = "Code", alloc = "Alloc",
}

pub type MemberMap = FxHashMap<(u64, Symbol), Vec<(DefId, DefId)>>;

pub struct Cx<'a> {
    pub asts: &'a [Ast],
    pub sm: &'a SourceMap,
    pub p: Program,
    pub src: IndexVec<DefId, Src>,
    pub scopes: IndexVec<ScopeId, Scope>,
    pub module_scope: FxHashMap<DefId, ScopeId>,
    pub prelude: ScopeId,
    pub item_defs: Vec<FxHashMap<ItemId, DefId>>,
    pub block_scopes: Vec<FxHashMap<ExprId, ScopeId>>,
    pub late_bodies: Vec<OnceLock<Box<dream_parse::Body>>>,
    pub thunks: FxHashMap<(u32, ExprId), DefId>,
    pub inherent: MemberMap,
    pub handler_methods: MemberMap,
    pub own_variants: FxHashMap<(DefId, Symbol), (DefId, u32)>,
    pub trait_methods: FxHashMap<Symbol, Vec<(DefId, DefId)>>,
    pub lang: LangIds,
}

impl<'a> Cx<'a> {
    pub fn ast(&self, d: DefId) -> &'a Ast {
        &self.asts[self.src[d].ast as usize]
    }
    pub fn item(&self, d: DefId) -> &'a dream_ast::Item {
        let s = self.src[d];
        &self.asts[s.ast as usize].items[s.item]
    }
    pub fn late_body(&self, d: DefId) -> &dream_parse::Body {
        self.late_bodies[d.0 as usize].get_or_init(|| {
            let body = dream_parse::parse_body(self.ast(d), self.src[d].item);
            assert!(body.ast.items.is_empty(), "a function with items inside cannot be parsed late");
            Box::new(body)
        })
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
    pub fn package_of(&self, mut d: DefId) -> DefId {
        while self.p.defs[d].parent.is_some() {
            d = self.p.defs[d].parent;
        }
        d
    }
    pub fn lookup(&self, mut s: ScopeId, name: Symbol, ns: u8) -> Names {
        while s.is_some() {
            let sc = &self.scopes[s];
            if let Some(n) = sc.names.get(&name)
                && n.has(ns)
            {
                return *n;
            }
            s = sc.parent;
        }
        Names::NONE
    }
    pub fn suggest(&self, mut s: ScopeId, name: Symbol, ns: u8) -> Option<Symbol> {
        let mut best = Closest::new(name);
        while s.is_some() {
            let sc = &self.scopes[s];
            for (k, n) in &sc.names {
                if n.has(ns) {
                    best.offer(*k);
                }
            }
            s = sc.parent;
        }
        best.get()
    }
    pub fn show(&self, t: Ty) -> String {
        self.p.ty_str(t)
    }
}
impl Names {
    pub fn has(&self, ns: u8) -> bool {
        ns & TY != 0 && self.ty.is_some() || ns & VAL != 0 && self.val.is_some() || ns & MODULE != 0 && self.module.is_some() || ns & VARIANT != 0 && self.variant.0.is_some()
    }
}

pub struct Closest {
    want: &'static str,
    best: Option<(usize, Symbol)>,
}
impl Closest {
    pub fn new(want: Symbol) -> Closest {
        Closest { want: want.as_str(), best: None }
    }
    pub fn offer(&mut self, s: Symbol) {
        let limit = (self.want.len() / 3).max(1);
        let d = edit_distance(self.want, s.as_str(), limit);
        if d <= limit && s != sym::EMPTY && s.as_str() != self.want && self.best.is_none_or(|(b, t)| d < b || d == b && s.as_str() < t.as_str()) {
            self.best = Some((d, s));
        }
    }
    pub fn get(&self) -> Option<Symbol> {
        self.best.map(|b| b.1)
    }
}
fn edit_distance(a: &str, b: &str, limit: usize) -> usize {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len().abs_diff(b.len()) > limit {
        return limit + 1;
    }
    if a.eq_ignore_ascii_case(b) {
        return 0;
    }
    let mut prev2: Vec<usize> = vec![0; b.len() + 1];
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut cur = vec![i; b.len() + 1];
        for j in 1..=b.len() {
            cur[j] = (prev[j] + 1).min(cur[j - 1] + 1).min(prev[j - 1] + (a[i - 1] != b[j - 1]) as usize);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                cur[j] = cur[j].min(prev2[j - 2] + 1);
            }
        }
        prev2 = std::mem::replace(&mut prev, cur);
    }
    prev[b.len()]
}

pub fn did_you_mean(d: Diag, s: Option<Symbol>) -> Diag {
    match s {
        Some(s) => d.note(format!("did you mean `{s}`?")),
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
        Opaque(..) => 14,
        ConstInt(_) => 15,
        Error | Param(..) | Assoc { .. } | Infer(_) => return None,
    })
}

pub fn def_span(cx: &Cx, d: DefId) -> Span {
    cx.p.defs[d].span
}
impl Cx<'_> {
    pub fn std_root(&self) -> DefId {
        self.p.defs.iter_enumerated().find(|(_, d)| d.kind == dream_thir::DefKind::Module && d.parent.is_none() && d.name == sym::STD).map_or(DefId::NONE, |(d, _)| d)
    }
}
