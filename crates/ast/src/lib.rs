pub mod attribute;
mod compact;
mod join;
pub use join::{Moved, Offsets};
mod nest;
mod sheet;
pub use join::leave_images;
pub use sheet::{Sheet, Written};

use dream_base::source::is_text;
use dream_base::{Folding, FileId, IndexVec, List, Pool, Span, Symbol, newtype_index};
pub use dream_base::token::{self, Token, TokenKind, TokenRange};

newtype_index!(pub struct ItemId, "item");
newtype_index!(pub struct ExprId, "e");
newtype_index!(pub struct PatId, "p");
newtype_index!(pub struct TyId, "t");

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ident {
    pub sym: Symbol,
    pub span: Span,
}
impl Ident {
    pub const NONE: Ident = Ident { sym: dream_base::sym::EMPTY, span: Span::NONE };
    pub fn is_none(self) -> bool {
        self.sym == dream_base::sym::EMPTY
    }
}
impl std::fmt::Debug for Ident {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.sym)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Ast {
    pub file: FileIdOpt,
    pub damaged: Span,
    pub strays: u32,
    pub tokens: Folding<Vec<Token>>,
    pub written: usize,
    pub sites: Vec<u32>,
    pub root: Vec<ItemId>,
    pub trusted: Option<Span>,
    pub small: Option<Span>,
    pub speaks_c: bool,
    pub items: IndexVec<ItemId, Item>,
    pub exprs: Folding<IndexVec<ExprId, Expr>>,
    pub pats: Folding<IndexVec<PatId, Pat>>,
    pub tys: Folding<IndexVec<TyId, Ty>>,
    pub stmts: Folding<Pool<Stmt>>,
    pub expr_lists: Folding<Pool<ExprId>>,
    pub pat_lists: Folding<Pool<PatId>>,
    pub ty_lists: Folding<Pool<TyId>>,
    pub item_lists: Pool<ItemId>,
    pub segs: Folding<Pool<PathSeg>>,
    pub generic_args: Folding<Pool<GenericArg>>,
    pub generic_params: Pool<GenericParam>,
    pub args: Folding<Pool<Arg>>,
    pub params: Pool<Param>,
    pub fn_ty_params: Folding<Pool<FnTyParam>>,
    pub closure_params: Folding<Pool<ClosureParam>>,
    pub fields: Pool<FieldDecl>,
    pub variants: Pool<VariantDecl>,
    pub field_inits: Folding<Pool<FieldInit>>,
    pub field_pats: Folding<Pool<FieldPat>>,
    pub arms: Folding<Pool<Arm>>,
    pub interp: Folding<Pool<InterpPart>>,
    pub attrs: Pool<Attr>,
    pub wheres: Pool<WhereClause>,
    pub loop_specs: Folding<Pool<LoopSpec>>,
    pub uses: Pool<UseTree>,
    pub idents: Pool<Ident>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileIdOpt(pub FileId);
impl Default for FileIdOpt {
    fn default() -> Self {
        FileIdOpt(FileId::NONE)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum Mode {
    #[default]
    Read,
    Mut,
    Move,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Path {
    pub segs: List<PathSeg>,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PathSeg {
    pub name: Ident,
    pub args: List<GenericArg>,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum GenericArg {
    Ty(TyId),
    Const(ExprId),
    Is(Ident, TyId),
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GenericParam {
    pub name: Ident,
    pub bounds: List<TyId>,
    pub const_ty: TyId,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct WhereClause {
    pub ty: TyId,
    pub bounds: List<TyId>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Ty {
    pub kind: TyKind,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum TyKind {
    Error,
    Infer,
    Path(Path),
    Slice(TyId),
    Array(TyId, ExprId),
    Tuple(List<TyId>),
    Option(TyId),
    Mut(TyId),
    View(TyId),
    Any(List<TyId>),
    Shared(TyId),
    Fn { kind: FnTyKind, params: List<FnTyParam>, ret: TyId, from: List<Ident>, needs: List<TyId>, fails: List<TyId>, fails_from: List<Ident>, like: Option<Path> },
    MacroCall { path: Path, tokens: TokenRange },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FnTyKind {
    Many,
    Once,
    Owned,
    Address,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FnTyParam {
    pub name: Ident,
    pub mode: Mode,
    pub ty: TyId,
    pub from: List<Ident>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Attr {
    pub name: Ident,
    pub args: List<ExprId>,
    pub arguments: TokenRange,
    pub applied: bool,
    pub refused: bool,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Item {
    pub kind: ItemKind,
    pub name: Ident,
    pub span: Span,
    pub is_pub: bool,
    pub attrs: List<Attr>,
    pub tokens: TokenRange,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ItemKind {
    Error,
    Fn(FnDecl),
    Struct { generics: Generics, fields: List<FieldDecl>, invariants: List<ExprId>, linear: bool, tuple: bool },
    Enum { generics: Generics, variants: List<VariantDecl> },
    TypeAlias { generics: Generics, ty: TyId, bounds: List<TyId> },
    Const { ty: TyId, value: ExprId },
    Trait { generics: Generics, supers: List<TyId>, items: List<ItemId> },
    Service { generics: Generics, items: List<ItemId> },
    Impl { generics: Generics, of: TyId, ty: TyId, items: List<ItemId> },
    Foreign { library: Symbol, alone: bool, items: List<ItemId> },
    Law { params: List<Param>, body: ExprId },
    Test { params: List<Param>, requires: List<ExprId>, body: ExprId },
    Use(UseTree),
    MacroCall { path: Path, tokens: TokenRange },
}
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Generics {
    pub params: List<GenericParam>,
    pub wheres: List<WhereClause>,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FnDecl {
    pub flavor: FnFlavor,
    pub generics: Generics,
    pub params: List<Param>,
    pub ret: TyId,
    pub from: List<Ident>,
    pub needs: List<TyId>,
    pub fails: List<TyId>,
    pub fails_from: List<Ident>,
    pub requires: List<ExprId>,
    pub ensures: List<ExprId>,
    pub body: ExprId,
    pub body_tokens: TokenRange,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FnFlavor {
    Normal,
    Comptime,
    Ghost,
    Macro,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Param {
    pub name: Ident,
    pub mode: Mode,
    pub ty: TyId,
    pub from: List<Ident>,
    pub default: ExprId,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TyId,
    pub from: List<Ident>,
    pub default: ExprId,
    pub attrs: List<Attr>,
    pub ghost: bool,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct VariantDecl {
    pub name: Ident,
    pub fields: List<FieldDecl>,
    pub shape: VariantShape,
    pub attrs: List<Attr>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VariantShape {
    Unit,
    Tuple,
    Record,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct UseTree {
    pub path: List<Ident>,
    pub alias: Ident,
    pub children: List<UseTree>,
    pub braced: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PatKind {
    Error,
    Wild,
    Bind { name: Ident, mode: Mode, sub: PatId },
    Lit(ExprId),
    Range { lo: ExprId, hi: ExprId, inclusive: bool },
    Tuple(List<PatId>),
    Seq { before: List<PatId>, rest: Option<PatId>, after: List<PatId> },
    Path(Path),
    TupleVariant { path: Path, pats: List<PatId> },
    Record { path: Path, fields: List<FieldPat>, rest: bool },
    Or(List<PatId>),
    MacroCall { path: Path, tokens: TokenRange },
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FieldPat {
    pub name: Ident,
    pub pat: PatId,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ExprKind {
    Error,
    Int { value: u64, suffix: Symbol },
    Float { bits: u64, single: u32, suffix: Symbol },
    Bool(bool),
    Char(u32),
    Byte(u8),
    Str(Symbol),
    ByteStr(Symbol),
    Interp(List<InterpPart>),
    Path(Path),
    Unary(UnOp, ExprId),
    Binary(BinOp, ExprId, ExprId),
    Assign { op: Option<BinOp>, place: ExprId, value: ExprId },
    Cast(ExprId, TyId),
    Is(ExprId, PatId),
    Field(ExprId, Ident),
    Index(ExprId, ExprId),
    Call { callee: ExprId, args: List<Arg> },
    Method { recv: ExprId, name: Ident, targs: List<GenericArg>, args: List<Arg> },
    Range { lo: ExprId, hi: ExprId, inclusive: bool },
    Struct { path: Path, fields: List<FieldInit>, base: ExprId },
    Tuple(List<ExprId>),
    Array(List<ExprId>),
    Repeat(ExprId, ExprId),
    Paren(ExprId),
    Move(ExprId),
    Place(ExprId),
    Block { stmts: List<Stmt>, tail: ExprId },
    If { cond: ExprId, then: ExprId, els: ExprId },
    Match { scrut: ExprId, mode: Mode, arms: List<Arm> },
    Loop { label: Ident, specs: List<LoopSpec>, body: ExprId },
    While { label: Ident, cond: ExprId, specs: List<LoopSpec>, body: ExprId },
    For { label: Ident, pat: PatId, iter: ExprId, mode: Mode, specs: List<LoopSpec>, body: ExprId },
    Break { label: Ident, value: ExprId },
    Continue { label: Ident },
    Return(ExprId),
    Become(ExprId),
    Fail(ExprId),
    Yield(ExprId),
    Propagate(ExprId),
    ToResult(ExprId),
    Catch { value: ExprId, arms: List<Arm> },
    Else { value: ExprId, block: ExprId },
    Closure { params: List<ClosureParam>, ret: TyId, body: ExprId, owned: bool, trailing: bool },
    Comptime(ExprId),
    Quote(TokenRange),
    MacroCall { path: Path, tokens: TokenRange },
    Quant { forall: bool, var: Ident, range: ExprId, body: ExprId },
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum InterpPart {
    Lit(Symbol),
    Expr { value: ExprId, spec: Symbol },
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Arg {
    pub name: Ident,
    pub mode: Mode,
    pub value: ExprId,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FieldInit {
    pub name: Ident,
    pub mode: Mode,
    pub value: ExprId,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ClosureParam {
    pub pat: PatId,
    pub mode: Mode,
    pub ty: TyId,
    pub from: List<Ident>,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Arm {
    pub pat: PatId,
    pub guard: ExprId,
    pub body: ExprId,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum LoopSpec {
    Invariant(ExprId),
    Decreases(ExprId),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum StmtKind {
    Let { pat: PatId, mutable: bool, ty: TyId, init: ExprId, els: ExprId, ghost: bool, place: bool },
    Expr(ExprId),
    Ghost(ExprId),
    Provide { service: TyId, value: ExprId },
    Defer(ExprId),
    Assert { cond: ExprId, by: ExprId },
    Assume(ExprId),
    Step { goal: ExprId, by: ExprId },
    Expect(ExprId),
    Item(ItemId),
}

macro_rules! op_enum {
    ($name:ident { $($v:ident = $t:expr),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum $name { $($v),* }
        impl $name {
            const ALL: &[$name] = &[$($name::$v),*];
            pub fn as_str(self) -> &'static str { match self { $($name::$v => $t),* } }
        }
    };
}
op_enum!(UnOp { Neg = "-", Not = "!", BitNot = "~" });
op_enum!(BinOp {
    Add = "+", Sub = "-", Mul = "*", Div = "/", Rem = "%",
    WAdd = "+%", WSub = "-%", WMul = "*%", SAdd = "+|", SSub = "-|",
    Shl = "<<", Shr = ">>", WShl = "<<%", WShr = ">>%",
    BitAnd = "&", BitOr = "|", BitXor = "^",
    Eq = "==", Ne = "!=", Lt = "<", Le = "<=", Gt = ">", Ge = ">=",
    And = "&&", Or = "||", Implies = "implies",
});
impl BinOp {
    pub fn is_compare(self) -> bool {
        use BinOp::*;
        matches!(self, Eq | Ne | Lt | Le | Gt | Ge)
    }
    pub fn is_logic(self) -> bool {
        matches!(self, BinOp::And | BinOp::Or | BinOp::Implies)
    }
}

impl Ast {
    pub fn single_ident(&self, p: Path) -> Option<Ident> {
        match &self.segs[p.segs] {
            [s] if s.args.is_empty() => Some(s.name),
            _ => None,
        }
    }
    pub fn origins(&self, items: usize, tys: usize, [params, of_types, of_closures, fields]: [usize; 4]) -> impl Iterator<Item = List<Ident>> {
        let results = |k: &ItemKind| if let ItemKind::Fn(f) = k { [f.from, f.fails_from] } else { [List::EMPTY; 2] };
        let of_type = |k: &TyKind| if let TyKind::Fn { from, fails_from, .. } = k { [*from, *fails_from] } else { [List::EMPTY; 2] };
        let params = self.params.raw[params..].iter().map(|p| p.from).chain(self.fn_ty_params.raw[of_types..].iter().map(|p| p.from)).chain(self.closure_params.raw[of_closures..].iter().map(|p| p.from));
        let fields = self.fields.raw[fields..].iter().map(|f| f.from);
        params.chain(fields).chain(self.items.raw[items..].iter().flat_map(move |i| results(&i.kind))).chain(self.tys.raw[tys..].iter().flat_map(move |t| of_type(&t.kind))).filter(|l| !l.is_empty())
    }
    pub fn written_tokens(&self) -> &[Token] {
        &self.tokens[..self.written.min(self.tokens.len())]
    }
    pub fn extents(&self, range: TokenRange) -> impl Iterator<Item = Span> {
        let tokens = self.tokens.get(range.range()).unwrap_or_default();
        let ends = tokens.first().zip(tokens.last()).map(|(a, b)| (a.span(), b.span()));
        let is_mixed = range.end as usize > self.written;
        let of = |made: bool| tokens.iter().filter(move |t| t.span().is_made() == made).map(|t| t.span()).reduce(Span::to);
        let (written, made) = if is_mixed { (of(false), of(true)) } else { (ends.map(|(a, b)| a.to(b)), None) };
        written.into_iter().chain(made)
    }
    pub fn path_string(&self, p: Path) -> String {
        self.segs[p.segs].iter().map(|s| s.name.sym.as_str()).collect::<Vec<_>>().join(".")
    }
    pub fn same_tree(&self, other: &Ast) -> bool {
        macro_rules! same {
            ($($arena:ident)*) => { self.root == other.root && self.trusted == other.trusted && self.small == other.small && self.speaks_c == other.speaks_c $(&& self.$arena.raw == other.$arena.raw)* };
        }
        same!(items exprs pats tys stmts expr_lists pat_lists ty_lists item_lists segs generic_args generic_params args params fn_ty_params closure_params fields variants field_inits field_pats arms interp attrs wheres loop_specs uses idents)
    }
    pub fn append_made(&mut self, toks: &[Token], position: Option<u32>) -> TokenRange {
        let start = self.tokens.len();
        self.tokens.extend_from_slice(toks);
        if let Some(first) = position {
            let new = self.tokens[start..].iter_mut().zip(first..);
            new.filter(|(t, _)| t.is_made() || is_text(t.lo)).for_each(|(t, at)| (t.lo, t.hi) = (at, at + 1));
        }
        let end = self.tokens.len();
        token::link_brackets(&mut self.tokens, start..end);
        TokenRange { start: start as u32, end: end as u32 }
    }
}
