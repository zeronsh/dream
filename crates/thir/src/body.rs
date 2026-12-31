use crate::intrinsic::Intrinsic;
use crate::program::{Bound, Capture, DefId};
use crate::ty::{Origin, FnKind, Mode, Ty, TyKind, Tys};
use dream_base::{FxHashMap, IndexVec, List, Pool, Span, Symbol, newtype_index};

newtype_index!(pub struct ExprId, "e");
newtype_index!(pub struct PatId, "p");
newtype_index!(pub struct LocalId, "_");
newtype_index!(pub struct LoopId, "loop");
newtype_index!(pub struct ClosureId, "closure");

#[derive(Clone, Debug, Default)]
pub struct Body {
    pub exprs: IndexVec<ExprId, Expr>,
    pub pats: IndexVec<PatId, Pat>,
    pub locals: IndexVec<LocalId, Local>,
    pub closures: IndexVec<ClosureId, Closure>,
    pub stmts: Pool<Stmt>,
    pub expr_lists: Pool<ExprId>,
    pub pat_lists: Pool<PatId>,
    pub args: Pool<Arg>,
    pub arms: Pool<Arm>,
    pub field_inits: Pool<FieldInit>,
    pub field_pats: Pool<(u32, PatId)>,
    pub interp: Pool<InterpPart>,
    pub params: Vec<LocalId>,
    pub requires: Vec<ExprId>,
    pub ensures: Vec<ExprId>,
    pub raw_requires: Vec<ExprId>,
    pub raw_ensures: Vec<ExprId>,
    pub result_local: LocalIdOpt,
    pub value: ExprIdOpt,
    pub facts: Vec<u8>,
    pub asks: Vec<Ask>,
    pub sinks: Vec<SinkAt>,
    pub needs_at: Vec<(Ty, Span)>,
    pub copies: Vec<CopyAt>,
    pub stops_a_test: Vec<ExprId>,
}
#[derive(Clone, Copy, Debug)]
pub struct SinkAt {
    pub into: u32,
    pub at: Span,
    pub lends: Span,
}
#[derive(Clone, Copy, Debug)]
pub struct CopyAt {
    pub local: LocalId,
    pub from: ExprId,
    pub at: Span,
    pub has_name: bool,
    pub uses_at: Span,
    pub uses: Symbol,
}
#[derive(Clone, Copy, Debug)]
pub struct Ask {
    pub bound: Bound,
    pub at: Span,
    pub cut: Span,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExprIdOpt(pub ExprId);
impl Default for ExprIdOpt {
    fn default() -> Self {
        ExprIdOpt(ExprId::NONE)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalIdOpt(pub LocalId);
impl Default for LocalIdOpt {
    fn default() -> Self {
        LocalIdOpt(LocalId::NONE)
    }
}

pub mod fact {
    pub const IN_BOUNDS: u8 = 1;
    pub const NO_OVERFLOW: u8 = 2;
    pub const NONZERO: u8 = 4;
    pub const UNREACHABLE: u8 = 8;
    pub const SHIFT_OK: u8 = 16;
    pub const HOLDS: u8 = 32;
    pub const CAST_EXACT: u8 = 64;
    pub const REQUIREMENTS_MET: u8 = 128;
    pub const BETWEEN_CHARS: u8 = CAST_EXACT;
    pub const NEEDS_LAWS: u8 = NONZERO | SHIFT_OK;
}

#[derive(Clone, Debug)]
pub struct Local {
    pub name: Symbol,
    pub ty: Ty,
    pub mutable: bool,
    pub kind: LocalKind,
    pub span: Span,
}
impl Local {
    pub fn may_change(&self) -> bool {
        self.mutable || matches!(self.kind, LocalKind::MutBorrow | LocalKind::Param(Mode::Mut))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    Param(Mode),
    Var,
    Borrow,
    MutBorrow,
    Result,
    Quant,
}

#[derive(Clone, Copy, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    Fn { def: DefId, args: Tys },
    Trait { method: DefId, self_ty: Ty, args: Tys },
    Service { service: Ty, method: DefId, args: Tys },
    Value(ExprId),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overflow {
    Trap,
    Wrap,
    Saturate,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    And,
    Or,
    Xor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LogicOp {
    And,
    Or,
    Implies,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
    BitNot,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coercion {
    ArrayToSlice,
    VecToSlice,
    StringToStr,
    ToView,
    StrToString,
    SliceToVec,
    NeverToAny,
    Subset,
    Closure,
    Reveal,
    ToGhost,
    FromGhost,
    Behind,
    Boxed,
    ToMut,
    Through,
}

#[derive(Clone, Copy, Debug)]
pub enum ExprKind {
    Error,
    Int(i128),
    Float(u64),
    Bool(bool),
    Char(u32),
    Str(Symbol),
    Bytes(Symbol),
    Wide(Symbol),
    Local(LocalId),
    Const(DefId, Tys),
    ConstParam(Ty),
    FnItem(DefId, Tys),
    Interp { parts: List<InterpPart>, scratch: bool },
    Unary(UnOp, Overflow, ExprId),
    Binary(BinOp, Overflow, ExprId, ExprId),
    Logic(LogicOp, ExprId, ExprId),
    Cast(ExprId),
    Coerce(Coercion, ExprId),
    Is(ExprId, Mode, PatId),
    Field(ExprId, u32),
    Len(ExprId),
    Index(ExprId, ExprId),
    Slice { base: ExprId, lo: ExprId, hi: ExprId, inclusive: bool },
    Adt { variant: u32, fields: List<FieldInit>, base: ExprId },
    Tuple(List<ExprId>),
    Array(List<ExprId>),
    Repeat(ExprId, Ty),
    VecLit(List<ExprId>),
    VecRepeat(ExprId, ExprId),
    Range { lo: ExprId, hi: ExprId, inclusive: bool },
    Call { callee: Callee, args: List<Arg>, fails: Ty, jumps: bool },
    Intrinsic { op: Intrinsic, targs: Tys, args: List<ExprId> },
    Block { stmts: List<Stmt>, tail: ExprId },
    If { cond: ExprId, then: ExprId, els: ExprId },
    Match { scrut: ExprId, mode: Mode, arms: List<Arm> },
    Loop { id: LoopId, invariants: List<ExprId>, decreases: List<ExprId>, body: ExprId },
    While { id: LoopId, cond: ExprId, invariants: List<ExprId>, decreases: List<ExprId>, body: ExprId },
    For { id: LoopId, pat: PatId, iter: ExprId, source: IterSource, mode: Mode, invariants: List<ExprId>, body: ExprId },
    Break { id: LoopId, value: ExprId },
    Continue { id: LoopId },
    Return(ExprId),
    Fail { value: ExprId, set: Ty },
    Yield(ExprId),
    Propagate { call: ExprId, map: ErrorMap },
    PropagateOption(ExprId),
    PropagateResult { value: ExprId, map: ErrorMap },
    ToResult(ExprId),
    Catch { value: ExprId, arms: List<Arm> },
    CatchResult { value: ExprId, arms: List<Arm> },
    ElseFail { value: ExprId, block: ExprId },
    ElseOption { value: ExprId, block: ExprId },
    ElseResult { value: ExprId, block: ExprId },
    Closure(ClosureId),
    Assign { place: ExprId, value: ExprId },
    AssignOp { op: BinOp, ov: Overflow, place: ExprId, value: ExprId },
    Comptime(ExprId),
    Quant { forall: bool, var: LocalId, lo: ExprId, hi: ExprId, body: ExprId },
    Old(ExprId),
}
impl ExprKind {
    #[inline]
    pub fn has_no_parts(&self) -> bool {
        use ExprKind::*;
        matches!(self, Error | Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Bytes(_) | Wide(_) | Local(_) | Const(..) | ConstParam(_) | FnItem(..))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorMap {
    Same,
    Widen,
    From { def: DefId, args: Tys },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IterSource {
    Range,
    Slice,
    Array,
    Generator,
    Next { method: DefId, args: Tys },
}
#[derive(Clone, Copy, Debug)]
pub enum InterpPart {
    Lit(Symbol),
    Expr { value: ExprId, spec: Symbol, method: Callee },
}
#[derive(Clone, Copy, Debug)]
pub struct Arg {
    pub mode: Mode,
    pub value: ExprId,
}
#[derive(Clone, Copy, Debug)]
pub struct FieldInit {
    pub field: u32,
    pub mode: Mode,
    pub value: ExprId,
}
#[derive(Clone, Copy, Debug)]
pub struct Arm {
    pub pat: PatId,
    pub guard: ExprId,
    pub body: ExprId,
}

#[derive(Clone, Debug)]
pub struct Closure {
    pub kind: FnKind,
    pub moves: bool,
    pub params: Vec<ClosureParam>,
    pub captures: Vec<Capture>,
    pub copies: Vec<(PatId, ExprId)>,
    pub body: ExprId,
    pub ret: Ty,
    pub needs: Vec<Ty>,
    pub given: Vec<(Ty, LocalId)>,
    pub fails: Vec<Ty>,
    pub from: Vec<Origin>,
}
#[derive(Clone, Copy, Debug)]
pub struct ClosureParam {
    pub mode: Mode,
    pub local: LocalId,
    pub pat: PatId,
}

#[derive(Clone, Copy, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}
#[derive(Clone, Copy, Debug)]
pub enum StmtKind {
    Let { pat: PatId, init: ExprId, els: ExprId, mode: Mode },
    Expr(ExprId),
    Ghost(ExprId),
    Provide { service: Ty, handler: LocalId, value: ExprId },
    Defer(ExprId),
    Assert { cond: ExprId, by: ExprId },
    Assume(ExprId),
    Expect(ExprId),
}

#[derive(Clone, Copy, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub ty: Ty,
    pub span: Span,
}
#[derive(Clone, Copy, Debug)]
pub enum PatKind {
    Error,
    Wild,
    Bind { local: LocalId, sub: PatId },
    Lit(ExprId),
    Range { lo: ExprId, hi: ExprId, inclusive: bool },
    Variant { variant: u32, fields: List<(u32, PatId)> },
    Struct { fields: List<(u32, PatId)> },
    Tuple(List<PatId>),
    ErrorCase { ty: Ty, pat: PatId },
    Seq { before: List<PatId>, rest: PatId, has_rest: bool, after: List<PatId> },
    IterSeq { items: List<PatId>, next: Callee },
    Or(List<PatId>),
}

impl Body {
    pub fn is_written_out(&self) -> bool {
        let is_data = |e: &Expr| match e.kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Tuple(_) | ExprKind::Array(_) => true,
            ExprKind::Adt { base, .. } => base.is_none(),
            _ => false,
        };
        self.value.0.is_some() && self.exprs.raw.iter().all(is_data)
    }
    pub fn lends(&self, p: PatId) -> bool {
        let mut found = false;
        crate::pat_nodes(self, p, &mut |q| found |= matches!(self.pats[q].kind, PatKind::Bind { local, .. } if self.locals[local].kind == LocalKind::MutBorrow));
        found
    }
    pub fn steps(&self, p: PatId) -> bool {
        match self.pats[p].kind {
            PatKind::IterSeq { .. } => true,
            PatKind::Or(l) => self.pat_lists[l].iter().any(|p| self.steps(*p)),
            PatKind::Bind { sub, .. } => sub.is_some() && self.steps(sub),
            _ => false,
        }
    }
    fn apart(&self, p: PatId, q: PatId) -> bool {
        let all = |a: &[PatId], b: &[PatId]| a.iter().zip(b).any(|(x, y)| self.apart(*x, *y));
        match (self.pats[p].kind, self.pats[q].kind) {
            (PatKind::Bind { sub, .. }, _) if sub.is_some() => self.apart(sub, q),
            (_, PatKind::Bind { sub, .. }) if sub.is_some() => self.apart(p, sub),
            (PatKind::Or(l), _) => self.pat_lists[l].iter().all(|x| self.apart(*x, q)),
            (_, PatKind::Or(l)) => self.pat_lists[l].iter().all(|y| self.apart(p, *y)),
            (PatKind::Variant { variant: a, .. }, PatKind::Variant { variant: b, .. }) if a != b => true,
            (PatKind::Variant { fields: a, .. } | PatKind::Struct { fields: a }, PatKind::Variant { fields: b, .. } | PatKind::Struct { fields: b }) => self.field_pats[a].iter().any(|x| self.field_pats[b].iter().any(|y| x.0 == y.0 && self.apart(x.1, y.1))),
            (PatKind::Tuple(a), PatKind::Tuple(b)) => all(&self.pat_lists[a], &self.pat_lists[b]),
            (PatKind::ErrorCase { ty: a, pat: p }, PatKind::ErrorCase { ty: b, pat: q }) => a == b && self.apart(p, q),
            (PatKind::Lit(a), PatKind::Lit(b)) => match (self.exprs[a].kind, self.exprs[b].kind) {
                (ExprKind::Int(a), ExprKind::Int(b)) => a != b,
                (ExprKind::Char(a), ExprKind::Char(b)) => a != b,
                (ExprKind::Bool(a), ExprKind::Bool(b)) => a != b,
                _ => false,
            },
            _ => false,
        }
    }
    pub fn decides(&self, p: PatId) -> bool {
        p.is_none()
            || match self.pats[p].kind {
                PatKind::Or(l) => {
                    let all = &self.pat_lists[l];
                    all.iter().all(|a| self.names_nothing(*a)) || all.iter().enumerate().all(|(i, a)| self.decides(*a) && all[..i].iter().all(|b| self.apart(*a, *b)))
                }
                PatKind::Bind { sub: x, .. } | PatKind::ErrorCase { pat: x, .. } => self.decides(x),
                PatKind::Variant { fields, .. } | PatKind::Struct { fields } => self.field_pats[fields].iter().all(|f| self.decides(f.1)),
                PatKind::Tuple(l) | PatKind::IterSeq { items: l, .. } => self.pat_lists[l].iter().all(|p| self.decides(*p)),
                PatKind::Seq { before, rest, after, .. } => self.decides(rest) && self.pat_lists[before].iter().chain(&self.pat_lists[after]).all(|p| self.decides(*p)),
                PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            }
    }
    fn names_nothing(&self, p: PatId) -> bool {
        p.is_none()
            || match self.pats[p].kind {
                PatKind::Bind { .. } => false,
                PatKind::ErrorCase { pat, .. } => self.names_nothing(pat),
                PatKind::Variant { fields, .. } | PatKind::Struct { fields } => self.field_pats[fields].iter().all(|f| self.names_nothing(f.1)),
                PatKind::Or(l) | PatKind::Tuple(l) | PatKind::IterSeq { items: l, .. } => self.pat_lists[l].iter().all(|p| self.names_nothing(*p)),
                PatKind::Seq { before, rest, after, .. } => self.names_nothing(rest) && self.pat_lists[before].iter().chain(&self.pat_lists[after]).all(|p| self.names_nothing(*p)),
                PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            }
    }
    pub fn ways(&self, p: PatId, most: usize) -> Option<Vec<Vec<PatId>>> {
        if p.is_none() {
            return Some(vec![vec![]]);
        }
        let parts: Vec<PatId> = match self.pats[p].kind {
            PatKind::Or(all) => {
                let mut out = vec![];
                for a in &self.pat_lists[all] {
                    out.extend(self.ways(*a, most)?.into_iter().map(|w| [&[*a], &w[..]].concat()));
                }
                return (out.len() <= most).then_some(out);
            }
            PatKind::Bind { sub: x, .. } | PatKind::ErrorCase { pat: x, .. } => vec![x],
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => self.field_pats[fields].iter().map(|f| f.1).collect(),
            PatKind::Tuple(all) | PatKind::IterSeq { items: all, .. } => self.pat_lists[all].to_vec(),
            PatKind::Seq { before, rest, after, .. } => [&self.pat_lists[before], &[rest], &self.pat_lists[after]].concat(),
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => return Some(vec![vec![]]),
        };
        let mut out = vec![vec![]];
        for x in parts {
            let more = self.ways(x, most)?;
            if more.len() > 1 || !more[0].is_empty() {
                if out.len() * more.len() > most {
                    return None;
                }
                out = out.iter().flat_map(|a| more.iter().map(move |b| [&a[..], &b[..]].concat())).collect();
            }
        }
        Some(out)
    }
    fn steps_of(&self, mut e: ExprId) -> Option<(LocalId, Vec<Option<u32>>)> {
        let mut steps = vec![];
        loop {
            e = match self.exprs[e].kind {
                ExprKind::Local(l) => {
                    steps.reverse();
                    return Some((l, steps));
                }
                ExprKind::Field(x, i) => {
                    steps.push(Some(i));
                    x
                }
                ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } => {
                    steps.push(None);
                    x
                }
                ExprKind::Coerce(_, x) => x,
                _ => return None,
            };
        }
    }
    pub fn goes_along(&self, def: DefId, c: ClosureId) -> bool {
        self.goes_along_with(def, c, &mut FxHashMap::default())
    }
    fn goes_along_with(&self, def: DefId, c: ClosureId, known: &mut FxHashMap<ClosureId, bool>) -> bool {
        if let Some(answer) = known.get(&c) {
            return *answer;
        }
        known.insert(c, false);
        let is_it = |l: &Local| matches!(l.ty.kind(), TyKind::Closure(d, id, _) if d == def && id == c.0) && l.kind == LocalKind::Var;
        let Some((name, _)) = self.locals.iter_enumerated().find(|(_, l)| is_it(l)) else { return false };
        let is_named = |e: ExprId| matches!(self.exprs[e].kind, ExprKind::Local(l) if l == name);
        let uses = self.exprs.iter_enumerated().filter(|(e, _)| is_named(*e)).count();
        let has_every_use = |x: &Closure| {
            let (mut open, mut found) = (vec![x.body], 0);
            while let Some(e) = open.pop() {
                found += is_named(e) as usize;
                crate::order::children(self, e, &mut |x| open.push(x));
            }
            found == uses
        };
        let takes = |x: &Closure| x.captures.iter().find(|q| q.local == name && !q.ghost).map(|q| q.mode);
        let mut taking = self.closures.iter_enumerated().filter(|(k, _)| *k != c).filter_map(|(k, x)| Some((k, x, takes(x)?)));
        let answer = uses > 0 && taking.any(|(k, x, mode)| has_every_use(x) && (mode == Mode::Move || self.goes_along_with(def, k, known)));
        known.insert(c, answer);
        answer
    }
    pub fn is_inside(&self, whole: ExprId, part: ExprId) -> bool {
        let (Some((a, outer)), Some((b, inner))) = (self.steps_of(whole), self.steps_of(part)) else { return false };
        a == b && inner.starts_with(&outer) && !outer.contains(&None)
    }
    pub fn stated_of(&self, mut e: ExprId) -> Vec<LocalId> {
        let mut bound = vec![];
        loop {
            e = match self.exprs[e].kind {
                ExprKind::Quant { forall: true, var, body, .. } => {
                    bound.push(var);
                    body
                }
                ExprKind::Match { arms, .. } if self.arms[arms].len() == 1 => {
                    let a = &self.arms[arms][0];
                    if let PatKind::Bind { local, .. } = self.pats[a.pat].kind {
                        bound.push(local);
                    }
                    a.body
                }
                ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => tail,
                ExprKind::Logic(LogicOp::Implies, _, then) => then,
                _ => return bound,
            };
        }
    }
    pub fn ty(&self, e: ExprId) -> Ty {
        self.exprs[e].ty
    }
    pub fn has_fact(&self, e: ExprId, f: u8) -> bool {
        holds(&self.facts, e, f)
    }
    pub fn add_fact(&mut self, e: ExprId, f: u8) {
        if self.facts.len() < self.exprs.len() {
            self.facts.resize(self.exprs.len(), 0);
        }
        self.facts[e.0 as usize] |= f;
    }
}

fn is_text(mut t: Ty) -> bool {
    while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
        t = x;
    }
    t == Ty::STR
}

pub fn checks(b: &Body, e: &Expr) -> u8 {
    let int = |x: ExprId| if let TyKind::Int(i) = b.ty(x).kind() { Some(i) } else { None };
    let op = |op: BinOp, ov: Overflow, x: ExprId| match (op, int(x)) {
        (_, None) => 0,
        (BinOp::Add | BinOp::Sub | BinOp::Mul, _) if ov == Overflow::Trap => fact::NO_OVERFLOW,
        (BinOp::Div | BinOp::Rem, Some(i)) => fact::NONZERO | if i.signed() { fact::NO_OVERFLOW } else { 0 },
        (BinOp::Shl | BinOp::Shr, _) if ov != Overflow::Wrap => fact::SHIFT_OK,
        _ => 0,
    };
    match e.kind {
        ExprKind::Slice { base, .. } if is_text(b.ty(base)) => fact::IN_BOUNDS | fact::BETWEEN_CHARS,
        ExprKind::Index(..) | ExprKind::Slice { .. } => fact::IN_BOUNDS,
        ExprKind::Binary(o, ov, x, _) => op(o, ov, x),
        ExprKind::AssignOp { op: o, ov, place, .. } => op(o, ov, place),
        ExprKind::Unary(UnOp::Neg, Overflow::Trap, x) if int(x).is_some() => fact::NO_OVERFLOW,
        _ => 0,
    }
}

pub fn holds(facts: &[u8], e: ExprId, f: u8) -> bool {
    facts.get(e.0 as usize).is_some_and(|x| x & f == f)
}
