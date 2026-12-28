use crate::eval::{Ctl, Evaluator};
use crate::native::{self, Nat, StaticTy};
use crate::value::*;
use crate::world::{Def, Head, ItemRef, ModId};
use dream_ast::token::TokenKind;
use dream_ast::*;
use dream_base::written::base_name;
use dream_base::{List as Range, Span, Symbol, sym};
use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

pub type N = u32;

#[derive(Clone, PartialEq, Debug)]
pub enum TyLite {
    Any,
    Int(IntTy),
    Float(FloatTy),
    Code,
    List(Rc<TyLite>),
    Option(Rc<TyLite>),
    Tuple(Rc<Vec<TyLite>>),
    Adt(AdtId),
}
impl TyLite {
    pub fn matters(&self) -> bool {
        match self {
            TyLite::Any | TyLite::Code => false,
            TyLite::Int(_) | TyLite::Float(_) | TyLite::Adt(_) => true,
            TyLite::List(t) => **t == TyLite::Code || t.matters(),
            TyLite::Option(t) => t.matters(),
            TyLite::Tuple(ts) => ts.iter().any(TyLite::matters),
        }
    }
    fn element(&self) -> TyLite {
        if let TyLite::List(t) = self { TyLite::clone(t) } else { TyLite::Any }
    }
    fn is_of_numbers(&self) -> bool {
        match self {
            TyLite::Int(_) | TyLite::Float(_) => true,
            TyLite::List(t) | TyLite::Option(t) => t.is_of_numbers(),
            _ => false,
        }
    }
    fn adt(&self) -> Option<AdtId> {
        match self {
            TyLite::Adt(a) => Some(*a),
            TyLite::Option(_) => Some(AdtId::OPTION),
            _ => None,
        }
    }
}

pub struct ParamInfo {
    pub name: Symbol,
    pub mode: Mode,
    pub ty: TyLite,
    pub default: Option<N>,
    pub pat: Option<Pt>,
}
pub struct Func {
    pub name: Symbol,
    pub module: ModId,
    pub params: Vec<ParamInfo>,
    pub slots: u32,
    pub body: N,
    pub nodes: Vec<Node>,
    pub spans: Vec<Span>,
    pub fails: bool,
    pub generator: bool,
    pub makes_code: bool,
}

pub struct LazyFn {
    pub item: ItemRef,
    pub func: OnceCell<Rc<Func>>,
}
pub struct ArgN {
    pub mode: Mode,
    pub name: Symbol,
    pub node: N,
}
pub enum InterpN {
    Lit(Symbol),
    Expr(N, Symbol),
}
pub enum Stm {
    Local(u32, N),
    Let { pat: Pt, init: Option<N>, els: Option<N>, lends: bool },
    Expr(N),
    Provide(ItemRef, N),
    Defer(N),
}
pub struct ArmN {
    pub pat: Pt,
    pub guard: Option<N>,
    pub body: N,
}

pub enum Node {
    Const(Value),
    Local(u32),
    Up(u32, u32),
    Unary(UnOp, N),
    Binary(BinOp, N, N),
    Interp(Vec<InterpN>),
    List(Vec<N>),
    Repeat(N, N),
    Tuple(Vec<N>),
    Struct { adt: AdtId, fields: Vec<(u32, N)>, base: Option<N> },
    Variant { adt: AdtId, name: Symbol, args: Vec<N> },
    RecordVariant { adt: AdtId, variant: u32, fields: Vec<(u32, N)> },
    Field(N, Symbol, Nat),
    Index(N, N),
    Range(Option<N>, Option<N>, bool),
    Call(LazyFn, Vec<ArgN>),
    Function(LazyFn),
    CallValue(N, Vec<ArgN>),
    Method { recv: N, name: Symbol, nat: Nat, args: Vec<ArgN> },
    Static { ty: StaticTy, name: Symbol, nat: Nat, args: Vec<ArgN> },
    Service { item: ItemRef, name: Symbol, args: Vec<ArgN> },
    Block { stmts: Vec<Stm>, tail: Option<N>, scoped: bool },
    If(N, N, Option<N>),
    Match(N, Vec<ArmN>, bool),
    Loop(u32, N),
    While(u32, N, N),
    For(u32, Pt, N, N),
    ForMut(u32, Pt, N, N),
    Break(u32, Option<N>),
    Continue(u32),
    Return(Option<N>),
    Fail(N),
    Yield(N),
    Propagate(N),
    ToResult(N),
    Catch(N, Vec<ArmN>),
    Else(N, N),
    Is(N, Pt, bool),
    Cast(N, TyLite),
    Coerce(N, TyLite),
    Assign(Option<BinOp>, N, N),
    Closure { func: Rc<Func>, captures: Vec<(N, u32)>, owned: bool },
    Quote(Vec<Op>),
    Assert(N, Symbol),
    Trap(String),
    Unknown(String),
    Nowhere,
}

pub enum Pt {
    Wild,
    Bind(u32, Option<Box<Pt>>),
    Const(Value),
    Range(Option<Value>, Option<Value>, bool),
    Tuple(Vec<Pt>),
    Seq(Vec<Pt>, Option<Box<Pt>>, Vec<Pt>),
    Name(Symbol, Vec<Pt>),
    Record(Symbol, Vec<(Symbol, Pt)>),
    Or(Vec<Pt>),
}

pub enum Op {
    Token(Token),
    Name(Token),
    Splice { node: N, fields: Vec<(Token, Token)>, name: bool, commas: bool, at: Token },
    For { pat: Pt, iter: N, body: Vec<Op>, commas: bool, at: Token },
    If { arms: Vec<(N, Vec<Op>)>, els: Vec<Op>, at: Token },
}

#[derive(Clone, Copy)]
pub struct Src<'s> {
    pub ast: &'s Ast,
    pub toks: &'s [Token],
}

type Name = (Symbol, u32);

#[derive(Default)]
struct Later {
    known: dream_base::FxHashMap<Name, TyLite>,
    found: dream_base::FxHashMap<Name, TyLite>,
}

fn is_shift(op: BinOp) -> bool {
    matches!(op, BinOp::Shl | BinOp::Shr | BinOp::WShl | BinOp::WShr)
}
fn is_test(op: BinOp) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies)
}

struct Ctx {
    names: Vec<(Symbol, u32)>,
    open: dream_base::FxHashMap<u32, Name>,
    slots: u32,
    nodes: Vec<Node>,
    spans: Vec<Span>,
    owned: bool,
    captures: Vec<(N, u32)>,
    tys: dream_base::FxHashMap<u32, TyLite>,
    labels: Vec<(Symbol, u32)>,
    next_label: u32,
    yields: bool,
}
impl Ctx {
    fn new(owned: bool) -> Ctx {
        Ctx { names: vec![], open: Default::default(), slots: 0, nodes: vec![], spans: vec![], owned, captures: vec![], tys: Default::default(), labels: vec![], next_label: 0, yields: false }
    }
}

fn hands_out_places(ast: &Ast, t: TyId) -> bool {
    if t.is_none() {
        return false;
    }
    match ast.tys[t].kind {
        TyKind::Mut(_) => true,
        TyKind::Option(t) | TyKind::View(t) | TyKind::Slice(t) | TyKind::Array(t, _) => hands_out_places(ast, t),
        TyKind::Tuple(ts) => ast.ty_lists[ts].iter().any(|t| hands_out_places(ast, *t)),
        TyKind::Path(p) => ast.segs[p.segs].iter().any(|s| ast.generic_args[s.args].iter().any(|a| matches!(a, GenericArg::Ty(t) if hands_out_places(ast, *t)))),
        _ => false,
    }
}

pub struct Compiler<'c, 'w> {
    ev: &'c mut Evaluator<'w>,
    module: ModId,
    self_ty: Option<AdtId>,
    self_head: Option<Head>,
    cx: Vec<Ctx>,
    want: TyLite,
    guessing: u32,
    hints: Vec<AdtId>,
    ret: TyLite,
    fails: Vec<AdtId>,
    names: crate::settle::Names,
    inner_quote: usize,
    later: Rc<RefCell<Later>>,
}

#[derive(Clone, Copy)]
enum Target {
    Module(ModId),
    Item(ItemRef),
    Type(StaticTy),
    Variant(AdtId, u32),
}

impl<'c, 'w> Compiler<'c, 'w> {
    pub fn new(ev: &'c mut Evaluator<'w>, module: ModId) -> Compiler<'c, 'w> {
        Compiler { ev, module, self_ty: None, self_head: None, cx: vec![Ctx::new(false)], want: TyLite::Any, guessing: 0, hints: vec![], ret: TyLite::Any, fails: vec![], names: Default::default(), inner_quote: 0, later: Default::default() }
    }

    pub fn function(ev: &mut Evaluator<'w>, r: ItemRef) -> Rc<Func> {
        const MOST_ROUNDS: u32 = 16;
        let later: Rc<RefCell<Later>> = Default::default();
        for _ in 1..MOST_ROUNDS {
            let f = Compiler::function_once(ev, r, later.clone());
            let Later { known, found } = &mut *later.borrow_mut();
            if found.is_empty() {
                return f;
            }
            known.extend(found.drain());
        }
        Compiler::function_once(ev, r, later)
    }
    fn function_once(ev: &'c mut Evaluator<'w>, r: ItemRef, later: Rc<RefCell<Later>>) -> Rc<Func> {
        let world = ev.world;
        let ast = world.ast(r);
        let item = &ast.items[r.item];
        let mut c = Compiler::new(ev, ModId(r.file));
        c.later = later;
        if let Some(i) = world.impl_of(r)
            && let ItemKind::Impl { generics, ty, .. } = ast.items[i.item].kind
        {
            c.self_head = world.head(ast, c.module, &generics, ty);
            if let Some(Head::Adt(a)) = c.self_head {
                c.self_ty = Some(a);
            }
        }
        let ItemKind::Fn(f) = item.kind else {
            let src = Src { ast, toks: &ast.tokens };
            let body = match item.kind {
                ItemKind::Const { value, ty } => c.constant(src, item, value, ty).0,
                _ => c.trap(item.span, "this is not a function"),
            };
            return c.finish(item.name.sym, vec![], body, false);
        };
        let src = Src { ast, toks: &ast.tokens };
        c.ret = c.ty(src, f.ret);
        c.fails = ast.ty_lists[f.fails].iter().filter_map(|t| c.ty(src, *t).adt()).collect();
        c.hints = c.fails.clone();
        c.hints.extend(c.ret.adt());
        let params = c.params(src, f.params);
        c.hints.extend(params.iter().filter_map(|p| p.ty.adt()));
        let body = if f.body_tokens.is_empty() {
            let what = item.name.sym;
            let intrinsic = ast.attrs[item.attrs].iter().any(|a| a.name.sym == sym::INTRINSIC);
            let native = if intrinsic { native::of_intrinsic(what.as_str()) } else { None };
            if let Some(nat) = native {
                c.intrinsic(item.span, nat, params.len())
            } else {
                c.trap(item.span, format!("`{what}` has no body and cannot run at compile time"))
            }
        } else if f.body.is_none() {
            let b = dream_parse::parse_body(ast, r.item);
            if b.root.is_none() || !b.diags.is_empty() { c.trap(item.span, "this function does not parse") } else { c.body(Src { ast: &b.ast, toks: &ast.tokens }, b.root) }
        } else {
            c.body(src, f.body)
        };
        let body = if hands_out_places(ast, f.ret) { c.trap(item.span, format!("`{}` hands out a place to change, which is not possible at compile time", item.name.sym)) } else { body };
        c.finish(item.name.sym, params, body, !f.fails.is_empty())
    }
    fn intrinsic(&mut self, s: Span, nat: Nat, count: usize) -> N {
        let recv = self.push(Node::Local(0), s);
        let args = (1..count as u32).map(|k| ArgN { mode: Mode::Read, name: sym::SELF_VALUE, node: self.push(Node::Local(k), s) }).collect();
        self.push(Node::Method { recv, name: sym::SELF_VALUE, nat, args }, s)
    }
    fn constant(&mut self, src: Src, item: &Item, value: ExprId, ty: TyId) -> (N, TyLite) {
        let t = self.ty(src, ty);
        if value.is_none() {
            return (self.trap(item.span, format!("the constant `{}` has no value", item.name.sym)), t);
        }
        let v = self.expr_as(src, value, &t);
        (self.coerced(v, t.clone()), t)
    }
    pub fn expression(ev: &'c mut Evaluator<'w>, module: ModId, ast: &Ast, e: ExprId, ty: TyLite) -> Rc<Func> {
        let mut c = Compiler::new(ev, module);
        let v = c.expr_as(Src { ast, toks: &ast.tokens }, e, &ty);
        let body = c.coerced(v, ty);
        c.finish(Symbol::intern("constant"), vec![], body, false)
    }
    pub fn field_default(ev: &'c mut Evaluator<'w>, adt: AdtId, variant: usize, field: usize) -> Rc<Func> {
        let world = ev.world;
        let info = world.adt(adt);
        let mut c = Compiler::new(ev, info.module);
        let decl = info.item.map(|r| (world.ast(r), world.ast(r).fields[info.variants[variant].fields][field]));
        let body = match decl {
            Some((ast, d)) if d.default.is_some() => {
                let src = Src { ast, toks: &ast.tokens };
                let t = c.ty(src, d.ty);
                let v = c.expr_as(src, d.default, &t);
                c.coerced(v, t)
            }
            _ => c.trap(Span::NONE, format!("field `{}` of `{}` has no value", info.variants[variant].names[field], info.name)),
        };
        c.finish(info.name, vec![], body, false)
    }
    pub fn field_type(ev: &'c mut Evaluator<'w>, adt: AdtId, variant: usize, field: usize) -> TyLite {
        let world = ev.world;
        let info = world.adt(adt);
        let Some(r) = info.item else { return TyLite::Any };
        let ast = world.ast(r);
        let c = Compiler::new(ev, info.module);
        c.ty(Src { ast, toks: &ast.tokens }, ast.fields[info.variants[variant].fields][field].ty)
    }
    fn finish(mut self, name: Symbol, params: Vec<ParamInfo>, body: N, fails: bool) -> Rc<Func> {
        let cx = self.cx.pop().unwrap();
        Rc::new(Func {
            name,
            module: self.module,
            params,
            slots: cx.slots,
            body,
            nodes: cx.nodes,
            spans: cx.spans,
            fails,
            generator: cx.yields,
            makes_code: self.ret == TyLite::Code,
        })
    }
    fn body(&mut self, src: Src, e: ExprId) -> N {
        let t = self.ret.clone();
        let n = self.expr_as(src, e, &t);
        if self.cur().yields { n } else { self.coerced(n, t) }
    }

    fn cur(&mut self) -> &mut Ctx {
        self.cx.last_mut().unwrap()
    }
    fn push(&mut self, n: Node, s: Span) -> N {
        let c = self.cur();
        c.nodes.push(n);
        c.spans.push(s);
        c.nodes.len() as u32 - 1
    }
    fn trap(&mut self, s: Span, m: impl Into<String>) -> N {
        self.push(Node::Trap(m.into()), s)
    }
    fn unknown(&mut self, s: Span, m: impl Into<String>) -> N {
        self.push(Node::Unknown(m.into()), s)
    }
    fn declare(&mut self, name: Symbol) -> u32 {
        let c = self.cur();
        let s = c.slots;
        c.slots += 1;
        c.names.push((name, s));
        s
    }
    fn find(&mut self, depth: usize, name: Symbol) -> Option<Node> {
        if let Some((_, s)) = self.cx[depth].names.iter().rev().find(|n| n.0 == name) {
            return Some(Node::Local(*s));
        }
        if depth == 0 {
            return None;
        }
        let found = self.find(depth - 1, name)?;
        if self.cx[depth].owned {
            let span = Span::NONE;
            let known = match &found {
                Node::Local(s) => self.cx[depth - 1].tys.get(s).cloned(),
                _ => None,
            };
            let up = &mut self.cx[depth - 1];
            up.nodes.push(found);
            up.spans.push(span);
            let n = up.nodes.len() as u32 - 1;
            let c = &mut self.cx[depth];
            let s = c.slots;
            c.slots += 1;
            c.names.insert(0, (name, s));
            c.captures.push((n, s));
            if let Some(t) = known {
                c.tys.insert(s, t);
            }
            return Some(Node::Local(s));
        }
        Some(match found {
            Node::Local(s) => Node::Up(1, s),
            Node::Up(d, s) => Node::Up(d + 1, s),
            _ => unreachable!(),
        })
    }
    fn local(&mut self, name: Symbol) -> Option<Node> {
        self.find(self.cx.len() - 1, name)
    }

    fn params(&mut self, src: Src, ps: Range<Param>) -> Vec<ParamInfo> {
        let mut out = vec![];
        for p in &src.ast.params[ps] {
            let slot = self.declare(p.name.sym);
            let mut ty = if p.ty.is_none() { TyLite::Any } else { self.ty(src, p.ty) };
            if p.name.sym == sym::SELF_VALUE
                && let Some(Head::Prim(s)) = self.self_head
                && let Some(i) = IntTy::named(s.as_str())
            {
                ty = TyLite::Int(i);
            }
            self.typed(slot, ty.clone());
            let default = p.default.some().map(|d| {
                let n = self.expr_as(src, d, &ty);
                self.coerced(n, ty.clone())
            });
            out.push(ParamInfo { name: p.name.sym, mode: p.mode, ty, default, pat: None });
        }
        out
    }

    pub fn ty(&self, src: Src, t: TyId) -> TyLite {
        if t.is_none() {
            return TyLite::Any;
        }
        match src.ast.tys[t].kind {
            TyKind::Path(p) => {
                let segs = &src.ast.segs[p.segs];
                let last = segs[segs.len() - 1];
                let arg = |i: usize| match src.ast.generic_args[last.args].get(i) {
                    Some(GenericArg::Ty(t)) => Rc::new(self.ty(src, *t)),
                    _ => Rc::new(TyLite::Any),
                };
                let name = last.name.sym;
                if segs.len() == 1 {
                    if let Some(i) = IntTy::named(name.as_str()) {
                        return TyLite::Int(i);
                    }
                    if let Some(f) = FloatTy::named(name.as_str()) {
                        return TyLite::Float(f);
                    }
                    match name.as_str() {
                        "Vec" => return TyLite::List(arg(0)),
                        "Option" => return TyLite::Option(arg(0)),
                        "Code" => return TyLite::Code,
                        "str" | "String" | "bool" | "char" | "Tokens" | "Type" | "Map" | "Set" => return TyLite::Any,
                        "Self" => {
                            return match (self.self_ty, self.self_head) {
                                (Some(a), _) => TyLite::Adt(a),
                                (_, Some(Head::Prim(s))) => IntTy::named(s.as_str()).map(TyLite::Int).or_else(|| FloatTy::named(s.as_str()).map(TyLite::Float)).unwrap_or(TyLite::Any),
                                _ => TyLite::Any,
                            };
                        }
                        _ => {}
                    }
                }
                let path: Vec<Symbol> = segs.iter().map(|s| s.name.sym).collect();
                match self.ev.world.resolve_path(self.module, &path) {
                    Some(Def::Item(r)) => match self.ev.world.adt_of(r) {
                        Some(AdtId::OPTION) => TyLite::Option(arg(0)),
                        Some(a) => TyLite::Adt(a),
                        None => match self.ev.world.item(r).kind {
                            ItemKind::TypeAlias { ty, .. } if ty.is_some() && r.file == self.module.0 => {
                                let ast = self.ev.world.ast(r);
                                self.ty(Src { ast, toks: &ast.tokens }, ty)
                            }
                            _ => TyLite::Any,
                        },
                    },
                    _ => match name.as_str() {
                        "MacroError" => TyLite::Adt(AdtId::ERROR),
                        "Result" => TyLite::Adt(AdtId::RESULT),
                        "Ordering" => TyLite::Adt(AdtId::ORDERING),
                        _ => TyLite::Any,
                    },
                }
            }
            TyKind::Slice(t) | TyKind::Array(t, _) => TyLite::List(Rc::new(self.ty(src, t))),
            TyKind::Option(t) => TyLite::Option(Rc::new(self.ty(src, t))),
            TyKind::Tuple(ts) => TyLite::Tuple(Rc::new(src.ast.ty_lists[ts].iter().map(|t| self.ty(src, *t)).collect())),
            TyKind::Mut(t) | TyKind::View(t) => self.ty(src, t),
            _ => TyLite::Any,
        }
    }
    fn settle(&mut self, n: N, t: &TyLite) {
        if !t.is_of_numbers() {
            return;
        }
        let last = self.cx.len() - 1;
        let list = |b: N| vec![(b, TyLite::List(Rc::new(t.clone())))];
        let same = |of: &[N]| of.iter().map(|x| (*x, t.clone())).collect::<Vec<_>>();
        let (cx, slot) = match &self.cx[last].nodes[n as usize] {
            Node::Local(s) => (last, *s),
            Node::Up(d, s) => (last - *d as usize, *s),
            inner => {
                let parts = match inner {
                    Node::Index(b, _) => list(*b),
                    Node::Unary(UnOp::Neg | UnOp::BitNot, x) => same(&[*x]),
                    Node::Binary(op, x, _) if is_shift(*op) => same(&[*x]),
                    Node::Binary(op, x, y) if !is_test(*op) => same(&[*x, *y]),
                    Node::If(_, x, Some(y)) => same(&[*x, *y]),
                    Node::Block { tail: Some(x), .. } => same(&[*x]),
                    Node::Match(_, arms, _) => same(&arms.iter().map(|a| a.body).collect::<Vec<_>>()),
                    Node::Variant { adt: AdtId::OPTION, args, .. } if let TyLite::Option(of) = t => args.iter().map(|x| (*x, TyLite::clone(of))).collect(),
                    Node::List(xs) if let TyLite::List(of) = t => xs.iter().map(|x| (*x, TyLite::clone(of))).collect(),
                    _ => return,
                };
                return parts.into_iter().for_each(|(x, t)| self.settle(x, &t));
            }
        };
        if let Some(name) = self.cx[cx].open.remove(&slot) {
            self.later.borrow_mut().found.insert(name, t.clone());
        }
    }
    fn coerced(&mut self, n: N, t: TyLite) -> N {
        if !t.matters() {
            return n;
        }
        self.settle(n, &t);
        let c = self.cur();
        if let (Node::Const(Value::Int(i)), TyLite::Int(to)) = (&c.nodes[n as usize], &t)
            && i.ty == IntTy::Lit
            && to.holds(i.wide())
        {
            c.nodes[n as usize] = Node::Const(Value::Int(Int { ty: *to, ..*i }));
            return n;
        }
        let s = c.spans[n as usize];
        self.push(Node::Coerce(n, t), s)
    }
    fn numbered(&mut self, n: N, t: &TyLite) -> N {
        if matches!(t, TyLite::Int(_)) {
            return self.coerced(n, t.clone());
        }
        self.settle(n, t);
        n
    }
    fn typed(&mut self, slot: u32, t: TyLite) {
        if t != TyLite::Any {
            self.cur().tys.insert(slot, t);
        }
    }
    fn guess(&mut self, src: Src, e: ExprId) -> TyLite {
        const DEEPEST: u32 = 24;
        if self.guessing == DEEPEST {
            return TyLite::Any;
        }
        self.guessing += 1;
        let t = self.guess_inside(src, e);
        self.guessing -= 1;
        t
    }
    fn guess_inside(&mut self, src: Src, e: ExprId) -> TyLite {
        let of_item = |c: &mut Self, r: ItemRef| {
            let ast = c.ev.world.ast(r);
            let ty = match ast.items[r.item].kind {
                ItemKind::Const { ty, .. } => ty,
                ItemKind::Fn(f) if f.generics.params.is_empty() => f.ret,
                _ => return TyLite::Any,
            };
            Compiler::new(c.ev, ModId(r.file)).ty(Src { ast, toks: &ast.tokens }, ty)
        };
        let of_const = |c: &mut Self, t: Option<Target>| match t {
            Some(Target::Item(r)) if matches!(c.ev.world.item(r).kind, ItemKind::Const { .. }) => of_item(c, r),
            _ => TyLite::Any,
        };
        match src.ast.exprs[e].kind {
            ExprKind::Int { suffix, .. } => IntTy::named(suffix.as_str()).map_or(TyLite::Any, TyLite::Int),
            ExprKind::Byte(_) => TyLite::Int(IntTy::U8),
            ExprKind::Float { suffix, .. } => FloatTy::named(suffix.as_str()).map_or(TyLite::Any, TyLite::Float),
            ExprKind::Cast(_, t) => self.ty(src, t),
            ExprKind::Paren(x) | ExprKind::Move(x) | ExprKind::Comptime(x) => self.guess(src, x),
            ExprKind::Unary(UnOp::Neg | UnOp::BitNot, x) => self.guess(src, x),
            ExprKind::Binary(BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies, ..) => TyLite::Any,
            ExprKind::Binary(BinOp::Shl | BinOp::Shr | BinOp::WShl | BinOp::WShr, a, _) => self.guess(src, a),
            ExprKind::Binary(_, a, b) => match self.guess(src, a) {
                TyLite::Any => self.guess(src, b),
                t => t,
            },
            ExprKind::If { then, els, .. } if els.is_some() => match self.guess(src, then) {
                TyLite::Any => self.guess(src, els),
                t => t,
            },
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => self.guess(src, tail),
            ExprKind::Path(p) => {
                if let Some(n) = src.ast.single_ident(p)
                    && let Some(at) = self.local(n.sym)
                {
                    let last = self.cx.len() - 1;
                    let (cx, slot) = match at {
                        Node::Local(s) => (last, s),
                        Node::Up(d, s) => (last - d as usize, s),
                        _ => return TyLite::Any,
                    };
                    return self.cx[cx].tys.get(&slot).cloned().unwrap_or(TyLite::Any);
                }
                let t = self.target(src, e);
                of_const(self, t)
            }
            ExprKind::Field(b, name) => {
                let t = self.target(src, e);
                match of_const(self, t) {
                    TyLite::Any => {}
                    t => return t,
                }
                match self.guess(src, b) {
                    TyLite::Adt(a) if !self.ev.world.adt(a).is_enum => self.ev.world.adt(a).field_index(name.sym).map_or(TyLite::Any, |i| Compiler::field_type(self.ev, a, 0, i)),
                    TyLite::Tuple(ts) => name.sym.as_str().parse().ok().and_then(|i: usize| ts.get(i).cloned()).unwrap_or(TyLite::Any),
                    _ if name.sym.as_str() == "len" => TyLite::Int(IntTy::Usize),
                    _ => TyLite::Any,
                }
            }
            ExprKind::Index(b, i) if !matches!(src.ast.exprs[i].kind, ExprKind::Range { .. }) => self.guess(src, b).element(),
            ExprKind::Index(b, _) => self.guess(src, b),
            ExprKind::Method { recv, name, .. } if self.target(src, recv).is_none() => match native::find(name.sym) {
                Nat::iter | Nat::into_iter | Nat::to_vec | Nat::collect | Nat::clone | Nat::as_slice | Nat::filter | Nat::skip | Nat::take | Nat::rev | Nat::step_by | Nat::skip_while | Nat::take_while => self.guess(src, recv),
                Nat::sum | Nat::product => self.guess(src, recv).element(),
                Nat::abs | Nat::pow | Nat::signum | Nat::rotate_left | Nat::rotate_right | Nat::swap_bytes | Nat::min | Nat::max | Nat::clamp => self.number_of(src, recv),
                Nat::overflowing_add | Nat::overflowing_sub | Nat::overflowing_mul | Nat::carrying_add | Nat::borrowing_sub => match self.number_of(src, recv) {
                    TyLite::Any => TyLite::Any,
                    t => TyLite::Tuple(Rc::new(vec![t, TyLite::Any])),
                },
                _ => TyLite::Any,
            },
            ExprKind::Tuple(items) => TyLite::Tuple(Rc::new(src.ast.expr_lists[items].iter().map(|x| self.guess(src, *x)).collect())),
            ExprKind::Array(items) if !items.is_empty() => TyLite::List(Rc::new(self.guess(src, src.ast.expr_lists[items][0]))),
            ExprKind::Call { callee, .. } => match self.target(src, callee) {
                Some(Target::Item(r)) if native::function(self.ev.world, r).is_none() => of_item(self, r),
                _ => TyLite::Any,
            },
            _ => TyLite::Any,
        }
    }
    fn number_of(&mut self, src: Src, e: ExprId) -> TyLite {
        Some(self.guess(src, e)).filter(|t| matches!(t, TyLite::Int(_))).unwrap_or(TyLite::Any)
    }
    fn operands(&mut self, src: Src, l: Range<Arg>, first: usize, t: &TyLite) -> Vec<ArgN> {
        let args = src.ast.args[l].iter().enumerate().map(|(i, a)| {
            let of = if i < first { t } else { &TyLite::Any };
            let node = self.expr_as(src, a.value, of);
            ArgN { mode: a.mode, name: a.name.sym, node: self.numbered(node, of) }
        });
        args.collect()
    }
    fn learn(&mut self, src: Src, p: PatId, t: &TyLite) {
        match (src.ast.pats[p].kind, t) {
            (PatKind::Bind { name, .. }, TyLite::Int(_)) => {
                if let Some(Node::Local(s)) = self.local(name.sym) {
                    self.typed(s, t.clone());
                }
            }
            (PatKind::Tuple(l), TyLite::Tuple(ts)) if src.ast.pat_lists[l].len() == ts.len() => {
                for (p, t) in src.ast.pat_lists[l].iter().zip(ts.iter()) {
                    self.learn(src, *p, t);
                }
            }
            _ => {}
        }
    }
    fn args_as(&mut self, src: Src, l: Range<Arg>, r: ItemRef) -> Vec<ArgN> {
        let world = self.ev.world;
        let ast = world.ast(r);
        let ItemKind::Fn(f) = ast.items[r.item].kind else { return self.args(src, l) };
        if !f.generics.params.is_empty() {
            return self.args(src, l);
        }
        let params = &ast.params[f.params];
        let tys: Vec<TyLite> = params.iter().map(|p| Compiler::new(self.ev, ModId(r.file)).ty(Src { ast, toks: &ast.tokens }, p.ty)).collect();
        let args = src.ast.args[l].iter().enumerate().map(|(i, a)| {
            let at = if a.name.sym == sym::EMPTY { Some(i) } else { params.iter().position(|p| p.name.sym == a.name.sym) };
            let t = at.and_then(|i| tys.get(i)).unwrap_or(&TyLite::Any);
            let node = self.expr_as(src, a.value, t);
            self.settle(node, t);
            ArgN { mode: a.mode, name: a.name.sym, node }
        });
        args.collect()
    }
    fn expr_as(&mut self, src: Src, e: ExprId, t: &TyLite) -> N {
        self.want = t.clone();
        self.expr(src, e)
    }

    fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let n = self.cur().names.len();
        let grown = self.cur().captures.len();
        let r = f(self);
        let c = self.cur();
        let extra = c.captures.len() - grown;
        c.names.truncate(n + extra);
        r
    }

    fn target(&mut self, src: Src, e: ExprId) -> Option<Target> {
        match src.ast.exprs[e].kind {
            ExprKind::Path(p) => {
                let segs: Vec<Symbol> = src.ast.segs[p.segs].iter().map(|s| s.name.sym).collect();
                if segs.len() == 1 && self.local(segs[0]).is_some() {
                    return None;
                }
                if segs.len() == 1 && segs[0] == sym::SELF_TYPE {
                    return match (self.self_ty, self.self_head) {
                        (Some(a), _) => Some(Target::Type(StaticTy::Adt(a))),
                        (_, Some(Head::Prim(s))) => StaticTy::builtin(s.as_str()).map(Target::Type),
                        _ => None,
                    };
                }
                let def = self.ev.world.resolve_path(self.module, &segs);
                if segs.len() == 1
                    && let Some(b) = StaticTy::builtin(segs[0].as_str())
                {
                    let in_std = |r: ItemRef| self.ev.world.module_of(r).name.starts_with("std");
                    if !matches!(def, Some(Def::Item(r)) if !in_std(r)) {
                        return Some(Target::Type(b));
                    }
                }
                self.def_target(def?)
            }
            ExprKind::Field(b, name) => match self.target(src, b)? {
                Target::Module(m) => {
                    let path = self.ev.world.path_of(Def::Module(m)).into_iter().chain([name.sym]).collect::<Vec<_>>();
                    let d = self.ev.world.absolute(&path, 0)?;
                    self.def_target(d)
                }
                Target::Type(StaticTy::Adt(a)) => self.ev.world.adt(a).variant(name.sym).filter(|_| self.ev.world.adt(a).is_enum).map(|v| Target::Variant(a, v as u32)),
                _ => None,
            },
            ExprKind::Paren(e) => self.target(src, e),
            _ => None,
        }
    }
    fn def_target(&self, d: Def) -> Option<Target> {
        Some(match d {
            Def::Module(m) => Target::Module(m),
            Def::Variant(a, v) => Target::Variant(a, v),
            Def::Item(r) => match self.ev.world.adt_of(r) {
                Some(a) => Target::Type(StaticTy::Adt(a)),
                None => Target::Item(r),
            },
        })
    }
    fn variant(&self, name: Symbol, want: Option<AdtId>) -> Option<(AdtId, u32)> {
        let w = self.ev.world;
        let of = |a: AdtId| w.adt(a).is_enum.then(|| w.adt(a).variant(name)).flatten().map(|v| (a, v as u32));
        want.and_then(of)
            .or_else(|| match w.lookup(self.module, name) {
                Some(Def::Variant(a, v)) => Some((a, v)),
                _ => None,
            })
            .or_else(|| self.hints.iter().find_map(|a| of(*a)))
            .or_else(|| (0..w.adt_count()).rev().map(|i| AdtId(i as u32)).filter(|a| w.adt(*a).item.is_some() && w.adt(*a).module == self.module).find_map(of))
            .or_else(|| (0..w.adt_count()).map(|i| AdtId(i as u32)).find_map(of))
    }

    fn path_expr(&mut self, src: Src, e: ExprId, p: Path, want: TyLite) -> N {
        let span = src.ast.exprs[e].span;
        let segs = &src.ast.segs[p.segs];
        if segs.len() == 1
            && let Some(n) = self.local(segs[0].name.sym)
        {
            return self.push(n, span);
        }
        let name = segs[segs.len() - 1].name.sym;
        if segs.len() == 1 && name == sym::UNDERSCORE {
            return self.push(Node::Nowhere, span);
        }
        let target = self.target(src, e);
        if let Some(t) = target
            && self.is_value(t)
        {
            return self.target_value(t, name, span);
        }
        if segs.len() == 1
            && let Some((a, v)) = self.variant(name, want.adt())
        {
            return self.target_value(Target::Variant(a, v), name, span);
        }
        match target {
            Some(t) => self.target_value(t, name, span),
            None => self.unknown(span, format!("`{}` is not known to the macro", src.ast.path_string(p))),
        }
    }
    fn is_value(&self, t: Target) -> bool {
        match t {
            Target::Variant(..) => true,
            Target::Item(r) => matches!(self.ev.world.item(r).kind, ItemKind::Const { .. } | ItemKind::Fn(_)),
            Target::Type(StaticTy::Adt(a)) => {
                let adt = self.ev.world.adt(a);
                !adt.is_enum && adt.variants[0].shape != VariantShape::Record
            }
            _ => false,
        }
    }
    fn target_value(&mut self, t: Target, name: Symbol, span: Span) -> N {
        match t {
            Target::Variant(a, v) => {
                let info = &self.ev.world.adt(a).variants[v as usize];
                if info.shape == VariantShape::Unit {
                    return self.push(Node::Const(Value::Enum(Variant { adt: a, name: info.name, fields: None })), span);
                }
                let func = self.constructor(a, v, info.name, info.names.len());
                self.push(Node::Const(Value::Func(func)), span)
            }
            Target::Item(r) => match self.ev.world.item(r).kind {
                ItemKind::Const { .. } => self.push(Node::Call(LazyFn { item: r, func: OnceCell::new() }, vec![]), span),
                ItemKind::Fn(_) => self.push(Node::Function(LazyFn { item: r, func: OnceCell::new() }), span),
                _ => self.trap(span, format!("`{name}` is not a value")),
            },
            Target::Type(StaticTy::Adt(a)) if !self.ev.world.adt(a).is_enum => {
                let info = &self.ev.world.adt(a).variants[0];
                match info.shape {
                    VariantShape::Tuple => {
                        let func = self.constructor(a, u32::MAX, info.name, info.names.len());
                        self.push(Node::Const(Value::Func(func)), span)
                    }
                    _ => self.push(Node::Struct { adt: a, fields: vec![], base: None }, span),
                }
            }
            _ => self.trap(span, format!("`{name}` is not a value")),
        }
    }
    fn constructor(&mut self, adt: AdtId, variant: u32, name: Symbol, n: usize) -> Rc<Func> {
        let nodes: Vec<Node> = (0..n as u32).map(Node::Local).collect();
        let args: Vec<N> = (0..n as u32).collect();
        let last = if variant == u32::MAX { Node::Struct { adt, fields: args.iter().map(|i| (*i, *i)).collect(), base: None } } else { Node::Variant { adt, name, args } };
        let params = (0..n).map(|_| ParamInfo { name: sym::EMPTY, mode: Mode::Move, ty: TyLite::Any, default: None, pat: None }).collect();
        let spans = vec![Span::NONE; n + 1];
        Rc::new(Func { name, module: self.module, params, slots: n as u32, body: n as u32, nodes: nodes.into_iter().chain([last]).collect(), spans, fails: false, generator: false, makes_code: false })
    }

    fn args(&mut self, src: Src, l: Range<Arg>) -> Vec<ArgN> {
        src.ast.args[l].iter().map(|a| ArgN { mode: a.mode, name: a.name.sym, node: self.expr(src, a.value) }).collect()
    }
    fn opt(&mut self, src: Src, e: ExprId) -> Option<N> {
        e.some().map(|e| self.expr(src, e))
    }

    pub fn expr(&mut self, src: Src, e: ExprId) -> N {
        let want = std::mem::replace(&mut self.want, TyLite::Any);
        let Expr { kind, span } = src.ast.exprs[e];
        let again = |c: &mut Self, e: ExprId| {
            c.want = want.clone();
            c.expr(src, e)
        };
        let node = match kind {
            ExprKind::Error => Node::Trap("this expression does not parse".into()),
            ExprKind::Int { value, suffix } => {
                let known = match want {
                    TyLite::Int(t) if t.holds(value as i128) => t,
                    _ if value > i64::MAX as u64 => IntTy::U64,
                    _ => IntTy::Lit,
                };
                let ty = IntTy::named(suffix.as_str()).unwrap_or(known);
                Node::Const(Value::Int(Int { bits: value as i64, ty, differs_in: IntTys::NONE }))
            }
            ExprKind::Float { bits, single, suffix } => {
                let known = if let TyLite::Float(t) = want { t } else { FloatTy::Lit };
                let ty = FloatTy::named(suffix.as_str()).unwrap_or(known);
                Node::Const(Value::float(if ty == FloatTy::F32 { f32::from_bits(single) as f64 } else { f64::from_bits(bits) }, ty))
            }
            ExprKind::Bool(b) => Node::Const(Value::Bool(b)),
            ExprKind::Char(c) => Node::Const(Value::Char(c)),
            ExprKind::Byte(b) => Node::Const(Value::typed(b as i128, IntTy::U8)),
            ExprKind::Str(s) => Node::Const(Value::str(s.as_str())),
            ExprKind::ByteStr(s) => Node::Const(Value::list(s.as_str().chars().map(|c| Value::typed(c as i128, IntTy::U8)).collect())),
            ExprKind::Interp(parts) => {
                let parts = src.ast.interp[parts].iter().map(|p| match p {
                    InterpPart::Lit(s) => InterpN::Lit(*s),
                    InterpPart::Expr { value, spec } => InterpN::Expr(self.expr(src, *value), *spec),
                });
                Node::Interp(parts.collect())
            }
            ExprKind::Path(p) => return self.path_expr(src, e, p, want),
            ExprKind::Unary(op, x) => Node::Unary(op, again(self, x)),
            ExprKind::Binary(op, a, b) => {
                let (is_shift, is_test) = (is_shift(op), is_test(op));
                let of = match self.guess(src, a) {
                    TyLite::Any if !is_shift => self.guess(src, b),
                    t => t,
                };
                let of = if of == TyLite::Any && !is_test { want } else { of };
                let l = self.expr_as(src, a, &of);
                let l = self.numbered(l, &of);
                let of = if is_shift { TyLite::Any } else { of };
                let r = self.expr_as(src, b, &of);
                Node::Binary(op, l, self.numbered(r, &of))
            }
            ExprKind::Assign { op, place, value } => {
                let shifts = op.is_some_and(is_shift);
                let of = if shifts { TyLite::Any } else { self.guess(src, place) };
                let place = self.expr(src, place);
                if of == TyLite::Any && !shifts {
                    let met = self.guess(src, value);
                    self.settle(place, &met);
                }
                let value = self.expr_as(src, value, &of);
                Node::Assign(op, place, self.numbered(value, &of))
            }
            ExprKind::Cast(x, t) => {
                let x = self.expr(src, x);
                Node::Cast(x, self.ty(src, t))
            }
            ExprKind::Is(x, p) => {
                let x = self.expr(src, x);
                Node::Is(x, self.pattern(src, p), lends(src.ast, p))
            }
            ExprKind::Field(b, name) => {
                let is_value = |t: &Target| matches!(t, Target::Item(r) if matches!(self.ev.world.item(*r).kind, ItemKind::Const { .. }));
                if let Some(t) = self.target(src, b).filter(|t| !is_value(t)) {
                    if let Some(t) = self.target(src, e) {
                        return self.target_value(t, name.sym, span);
                    }
                    if let Target::Type(ty) = t {
                        let n = Node::Static { ty, name: name.sym, nat: native::find(name.sym), args: vec![] };
                        return self.push(n, span);
                    }
                    return self.unknown(span, format!("`{}` is not known to the macro", name.sym));
                }
                Node::Field(self.expr(src, b), name.sym, native::find(name.sym))
            }
            ExprKind::Index(b, i) => Node::Index(self.expr(src, b), self.expr_as(src, i, &TyLite::Int(IntTy::Usize))),
            ExprKind::Call { callee, args } => return self.call(src, callee, args, span, want),
            ExprKind::Method { recv, name, targs, args } => {
                if let Some(t) = self.target(src, recv) {
                    return self.static_call(src, t, name.sym, args, span);
                }
                let outer = recv;
                let recv = self.expr(src, recv);
                let nat = native::find(name.sym);
                let given = src.ast.args[args].last().map(|a| a.value);
                let alike = match nat {
                    Nat::clamp => 2,
                    Nat::min | Nat::max | Nat::abs_diff | Nat::mul_wide | Nat::checked_add | Nat::checked_sub | Nat::checked_mul => 1,
                    Nat::overflowing_add | Nat::overflowing_sub | Nat::overflowing_mul | Nat::carrying_add | Nat::borrowing_sub => 1,
                    _ => 0,
                };
                let mut args = match self.number_of(src, outer) {
                    TyLite::Any => self.args(src, args),
                    t => self.operands(src, args, alike, &t),
                };
                if matches!(nat, Nat::push | Nat::insert)
                    && let (Some(x), Some(a)) = (given, args.last_mut())
                {
                    match self.guess(src, outer).element() {
                        TyLite::Any => {
                            let t = self.guess(src, x);
                            self.settle(recv, &TyLite::List(Rc::new(t)));
                        }
                        t => a.node = self.coerced(a.node, t),
                    }
                }
                if nat == Nat::to_int {
                    let asked = match src.ast.generic_args[targs].first() {
                        Some(GenericArg::Ty(t)) => self.ty(src, *t),
                        _ => if let TyLite::Option(t) = &want { TyLite::clone(t) } else { TyLite::Any },
                    };
                    let ty = if let TyLite::Int(t) = asked { t } else { IntTy::Lit };
                    args.push(ArgN { mode: Mode::Read, name: sym::EMPTY, node: self.push(Node::Const(Value::typed(0, ty)), span) });
                }
                if matches!(nat, Nat::sum | Nat::product) {
                    let of = match self.guess(src, e) {
                        TyLite::Any => want.clone(),
                        t => t,
                    };
                    let total = self.push(Node::Method { recv, name: name.sym, nat, args }, span);
                    return self.coerced(total, of);
                }
                Node::Method { recv, name: name.sym, nat, args }
            }
            ExprKind::Range { lo, hi, inclusive } => {
                let of = [lo, hi].into_iter().filter_map(|e| e.some()).fold(if matches!(want, TyLite::Int(_)) { want } else { TyLite::Any }, |t, e| if t == TyLite::Any { self.guess(src, e) } else { t });
                let end = |s: &mut Self, e: ExprId| {
                    e.some().map(|e| {
                        let n = s.expr_as(src, e, &of);
                        s.numbered(n, &of)
                    })
                };
                Node::Range(end(self, lo), end(self, hi), inclusive)
            }
            ExprKind::Struct { path, fields, base } => return self.struct_lit(src, path, fields, base, span, want),
            ExprKind::Tuple(l) if l.is_empty() => Node::Const(Value::Unit),
            ExprKind::Tuple(l) => {
                let of = if let TyLite::Tuple(ts) = &want { ts.to_vec() } else { vec![] };
                Node::Tuple(src.ast.expr_lists[l].iter().enumerate().map(|(i, x)| self.expr_as(src, *x, of.get(i).unwrap_or(&TyLite::Any))).collect())
            }
            ExprKind::Array(l) => {
                let of = want.element();
                Node::List(src.ast.expr_lists[l].iter().map(|x| self.expr_as(src, *x, &of)).collect())
            }
            ExprKind::Repeat(v, n) => Node::Repeat(self.expr_as(src, v, &want.element()), self.expr_as(src, n, &TyLite::Int(IntTy::Usize))),
            ExprKind::Paren(x) | ExprKind::Move(x) | ExprKind::Comptime(x) => return again(self, x),
            ExprKind::Block { stmts, tail } => return self.block(src, stmts, tail, span, want),
            ExprKind::If { cond, then, els } => {
                let (c, t) = self.scoped(|s| (s.expr(src, cond), again(s, then)));
                Node::If(c, t, els.some().map(|x| again(self, x)))
            }
            ExprKind::Match { scrut, mode, arms } => {
                let s = self.expr(src, scrut);
                let changes = mode == Mode::Mut || src.ast.arms[arms].iter().any(|a| lends(src.ast, a.pat));
                Node::Match(s, self.arms(src, arms, &want), changes)
            }
            ExprKind::Loop { label, body, .. } => {
                let l = self.enter_loop(label.sym);
                let b = self.expr(src, body);
                self.cur().labels.pop();
                Node::Loop(l, b)
            }
            ExprKind::While { label, cond, body, .. } => {
                let l = self.enter_loop(label.sym);
                let (c, b) = self.scoped(|s| (s.expr(src, cond), s.expr(src, body)));
                self.cur().labels.pop();
                Node::While(l, c, b)
            }
            ExprKind::For { label, pat, iter, mode, body, .. } => {
                let changes = matches!(src.ast.pats[pat].kind, PatKind::Bind { mode: Mode::Mut, sub: PatId::NONE, .. });
                let (iter, mode) = match src.ast.exprs[iter].kind {
                    ExprKind::Method { recv, name, .. } if changes && name.sym.as_str() == "iter_mut" => (recv, Mode::Mut),
                    _ => (iter, mode),
                };
                let of = match src.ast.exprs[iter].kind {
                    ExprKind::Range { lo, hi, .. } if lo.is_some() => match self.guess(src, lo) {
                        TyLite::Any if hi.is_some() => self.guess(src, hi),
                        t => t,
                    },
                    ExprKind::Range { .. } => TyLite::Any,
                    _ => self.guess(src, iter).element(),
                };
                let it = self.expr_as(src, iter, &of);
                let l = self.enter_loop(label.sym);
                let (p, b) = self.scoped(|s| {
                    let p = s.pattern(src, pat);
                    if let Pt::Bind(slot, ..) = &p {
                        s.typed(*slot, of);
                    }
                    (p, s.expr(src, body))
                });
                self.cur().labels.pop();
                if mode == Mode::Mut { Node::ForMut(l, p, it, b) } else { Node::For(l, p, it, b) }
            }
            ExprKind::Break { label, value } => match self.label(label.sym) {
                Some(l) => Node::Break(l, self.opt(src, value)),
                None => Node::Trap("`break` outside of a loop".into()),
            },
            ExprKind::Continue { label } => match self.label(label.sym) {
                Some(l) => Node::Continue(l),
                None => Node::Trap("`continue` outside of a loop".into()),
            },
            ExprKind::Return(v) => {
                let t = if self.cx.len() == 1 { self.ret.clone() } else { TyLite::Any };
                let v = v.some().map(|v| {
                    let n = self.expr_as(src, v, &t);
                    self.coerced(n, t)
                });
                Node::Return(v)
            }
            ExprKind::Become(v) => {
                let t = if self.cx.len() == 1 { self.ret.clone() } else { TyLite::Any };
                let n = self.expr_as(src, v, &t);
                Node::Return(Some(self.coerced(n, t)))
            }
            ExprKind::Fail(v) => {
                let first = self.fails.first().copied();
                self.want = first.map_or(TyLite::Any, TyLite::Adt);
                let saved = self.hints.len();
                let fails = self.fails.clone();
                self.hints.splice(0..0, fails.iter().copied());
                let n = self.expr(src, v);
                self.hints.drain(..fails.len());
                debug_assert_eq!(saved, self.hints.len());
                Node::Fail(n)
            }
            ExprKind::Yield(v) => {
                self.cx[0].yields = true;
                Node::Yield(self.expr(src, v))
            }
            ExprKind::Propagate(x) => Node::Propagate(self.expr(src, x)),
            ExprKind::ToResult(x) => Node::ToResult(self.expr(src, x)),
            ExprKind::Catch { value, arms } => {
                let v = again(self, value);
                Node::Catch(v, self.arms(src, arms, &want))
            }
            ExprKind::Else { value, block } => {
                let v = again(self, value);
                Node::Else(v, again(self, block))
            }
            ExprKind::Closure { params, body, owned, .. } => {
                let ps: Vec<ClosureParam> = src.ast.closure_params[params].to_vec();
                return self.closure(src, &ps, body, owned, span);
            }
            ExprKind::Quote(range) => {
                let within = std::mem::take(&mut self.inner_quote);
                let ops = self.template(src, range, false);
                self.inner_quote = within;
                Node::Quote(ops)
            }
            ExprKind::MacroCall { path, tokens } => return self.nested_macro(src, path, tokens, span),
            ExprKind::Place(_) => Node::Trap("a place in a tuple or a list cannot be changed at compile time".into()),
            ExprKind::Quant { .. } => Node::Trap("`forall` and `exists` cannot run".into()),
        };
        self.push(node, span)
    }

    fn enter_loop(&mut self, name: Symbol) -> u32 {
        let c = self.cur();
        let l = c.next_label;
        c.next_label += 1;
        c.labels.push((name, l));
        l
    }
    fn label(&mut self, name: Symbol) -> Option<u32> {
        let c = self.cur();
        if name == sym::EMPTY { c.labels.last().map(|l| l.1) } else { c.labels.iter().rev().find(|l| l.0 == name).map(|l| l.1) }
    }
    fn arms(&mut self, src: Src, l: Range<Arm>, want: &TyLite) -> Vec<ArmN> {
        let mut out = vec![];
        for a in &src.ast.arms[l] {
            out.push(self.scoped(|s| {
                let pat = s.pattern(src, a.pat);
                let guard = s.opt(src, a.guard);
                s.want = want.clone();
                ArmN { pat, guard, body: s.expr(src, a.body) }
            }));
        }
        out
    }
    fn closure(&mut self, src: Src, ps: &[ClosureParam], body: ExprId, owned: bool, span: Span) -> N {
        self.cx.push(Ctx::new(owned));
        let mut params = vec![];
        let slots: Vec<u32> = ps.iter().map(|_| self.declare(sym::EMPTY)).collect();
        for (p, slot) in ps.iter().zip(slots) {
            let ty = self.ty(src, p.ty);
            self.typed(slot, ty.clone());
            let (name, mode, pat) = match src.ast.pats[p.pat].kind {
                PatKind::Bind { name, mode, sub: PatId::NONE } => {
                    self.cur().names.push((name.sym, slot));
                    (name.sym, if mode == Mode::Read { p.mode } else { mode }, None)
                }
                _ => (sym::EMPTY, p.mode, Some(self.pattern(src, p.pat))),
            };
            params.push(ParamInfo { name, mode, ty, default: None, pat });
        }
        let body = self.expr(src, body);
        let c = self.cx.pop().unwrap();
        let makes_code = self.makes_code(&c.nodes, body);
        let func = Func { name: sym::EMPTY, module: self.module, params, slots: c.slots, body, nodes: c.nodes, spans: c.spans, fails: false, generator: false, makes_code };
        self.push(Node::Closure { func: Rc::new(func), captures: c.captures, owned }, span)
    }
    fn makes_code(&self, nodes: &[Node], n: N) -> bool {
        match &nodes[n as usize] {
            Node::Quote(_) | Node::Static { ty: StaticTy::Code, .. } | Node::Method { nat: Nat::code, .. } => true,
            Node::Call(f, _) => {
                let ast = self.ev.world.ast(f.item);
                let ret = if let ItemKind::Fn(f) = ast.items[f.item.item].kind { f.ret } else { TyId::NONE };
                ret.is_some() && matches!(ast.tys[ret].kind, TyKind::Path(p) if ast.single_ident(p).is_some_and(|n| n.sym.as_str() == "Code"))
            }
            Node::Block { tail: Some(x), .. } | Node::Coerce(x, _) | Node::Propagate(x) | Node::Else(x, _) | Node::Return(Some(x)) => self.makes_code(nodes, *x),
            Node::If(_, x, y) => self.makes_code(nodes, *x) || y.is_some_and(|y| self.makes_code(nodes, y)),
            Node::Match(_, arms, _) => arms.iter().any(|a| self.makes_code(nodes, a.body)),
            _ => false,
        }
    }
    fn local_function(&mut self, src: Src, it: &Item, f: &FnDecl) -> Stm {
        let slot = self.declare(it.name.sym);
        self.cx.push(Ctx::new(false));
        let saved = (std::mem::replace(&mut self.ret, TyLite::Any), std::mem::take(&mut self.fails));
        self.ret = self.ty(src, f.ret);
        self.fails = src.ast.ty_lists[f.fails].iter().filter_map(|t| self.ty(src, *t).adt()).collect();
        let params = self.params(src, f.params);
        let body = if f.body.is_none() { self.trap(it.span, "this function has no body") } else { self.body(src, f.body) };
        let c = self.cx.pop().unwrap();
        let makes_code = self.ret == TyLite::Code;
        self.ret = saved.0;
        self.fails = saved.1;
        let func = Func { name: it.name.sym, module: self.module, params, slots: c.slots, body, nodes: c.nodes, spans: c.spans, fails: !f.fails.is_empty(), generator: false, makes_code };
        let n = self.push(Node::Closure { func: Rc::new(func), captures: vec![], owned: false }, it.span);
        Stm::Local(slot, n)
    }
    fn block(&mut self, src: Src, stmts: Range<dream_ast::Stmt>, tail: ExprId, span: Span, want: TyLite) -> N {
        let (out, tail) = self.scoped(|s| {
            let mut out = vec![];
            for st in &src.ast.stmts[stmts] {
                let x = s.stmt(src, st);
                out.push(x);
            }
            s.want = want;
            let t = s.opt(src, tail);
            (out, t)
        });
        if out.is_empty()
            && let Some(t) = tail
        {
            return t;
        }
        let scoped = out.iter().any(|s| matches!(s, Stm::Defer(_) | Stm::Provide(..)));
        self.push(Node::Block { stmts: out, tail, scoped }, span)
    }
    fn stmt(&mut self, src: Src, st: &dream_ast::Stmt) -> Stm {
        match st.kind {
            StmtKind::Expr(e) => Stm::Expr(self.expr(src, e)),
            StmtKind::Ghost(_) | StmtKind::Let { ghost: true, .. } => Stm::Expr(self.push(Node::Const(Value::Unit), st.span)),
            StmtKind::Let { pat, ty, init, els, place: named, .. } => {
                let named_so = if let PatKind::Bind { name, .. } = src.ast.pats[pat].kind { Some((name.sym, name.span.lo)) } else { None };
                let t = match self.ty(src, ty) {
                    TyLite::Any => named_so.and_then(|name| self.later.borrow().known.get(&name).cloned()).unwrap_or(TyLite::Any),
                    t => t,
                };
                let known = if t == TyLite::Any { init.some().map_or(t.clone(), |i| self.guess(src, i)) } else { t.clone() };
                let init = init.some().map(|i| {
                    let n = self.expr_as(src, i, &t);
                    self.coerced(n, t)
                });
                let els = self.opt(src, els);
                if let (PatKind::Bind { name, sub: PatId::NONE, .. }, Some(init), None) = (src.ast.pats[pat].kind, init, els)
                    && !named
                {
                    let s = self.declare(name.sym);
                    if ty.is_none() && matches!(&known, TyLite::Any | TyLite::List(_)) && !known.is_of_numbers() && !self.later.borrow().known.contains_key(&(name.sym, name.span.lo)) {
                        self.cur().open.insert(s, (name.sym, name.span.lo));
                    }
                    self.typed(s, known);
                    return Stm::Local(s, init);
                }
                let to = self.pattern(src, pat);
                self.learn(src, pat, &known);
                Stm::Let { pat: to, init, els, lends: named || lends(src.ast, pat) }
            }
            StmtKind::Provide { service, value } => {
                let v = self.expr(src, value);
                let TyKind::Path(p) = src.ast.tys[service].kind else { return Stm::Expr(v) };
                let segs: Vec<Symbol> = src.ast.segs[p.segs].iter().map(|s| s.name.sym).collect();
                if segs == [sym::ALLOC] {
                    return Stm::Expr(self.push(Node::Const(Value::Unit), st.span));
                }
                match self.ev.world.resolve_path(self.module, &segs) {
                    Some(Def::Item(r)) => Stm::Provide(r, v),
                    _ => Stm::Expr(self.trap(st.span, "unknown service")),
                }
            }
            StmtKind::Defer(e) => Stm::Defer(self.expr(src, e)),
            StmtKind::Assert { cond, .. } | StmtKind::Expect(cond) => {
                let c = self.expr(src, cond);
                let text = Symbol::intern(&self.ev.world.sm.written(src.ast.exprs[cond].span));
                Stm::Expr(self.push(Node::Assert(c, text), st.span))
            }
            StmtKind::Assume(_) | StmtKind::Step { .. } => Stm::Expr(self.push(Node::Const(Value::Unit), st.span)),
            StmtKind::Item(i) => {
                let it = src.ast.items[i];
                match it.kind {
                    ItemKind::Fn(f) => self.local_function(src, &it, &f),
                    ItemKind::Const { value, ty } => {
                        let (n, t) = self.constant(src, &it, value, ty);
                        let s = self.declare(it.name.sym);
                        self.typed(s, t);
                        Stm::Local(s, n)
                    }
                    _ => Stm::Expr(self.trap(st.span, "declare this at module level to use it at compile time")),
                }
            }
        }
    }

    fn call(&mut self, src: Src, callee: ExprId, args: Range<Arg>, span: Span, want: TyLite) -> N {
        let name = match src.ast.exprs[callee].kind {
            ExprKind::Path(p) => src.ast.single_ident(p).filter(|n| self.local(n.sym).is_none()),
            _ => None,
        };
        let target = self.target(src, callee);
        if let (Some(t), Some(n)) = (target, name)
            && !self.is_value(t)
            && let Some((a, v)) = self.variant(n.sym, want.adt())
        {
            return self.construct(src, a, v, args, span);
        }
        if let Some(t) = target {
            match t {
                Target::Item(r) if matches!(self.ev.world.item(r).kind, ItemKind::Fn(_)) => {
                    let a = self.args_as(src, args, r);
                    if let Some(n) = native::function(self.ev.world, r) {
                        return self.push(Node::Static { ty: StaticTy::None, name: self.ev.world.item(r).name.sym, nat: n, args: a }, span);
                    }
                    return self.push(Node::Call(LazyFn { item: r, func: OnceCell::new() }, a), span);
                }
                Target::Variant(a, v) => return self.construct(src, a, v, args, span),
                Target::Type(ty) => {
                    if let StaticTy::Adt(a) = ty
                        && self.ev.world.adt(a).variants[0].shape == VariantShape::Tuple
                        && !self.ev.world.adt(a).is_enum
                    {
                        let vals = self.args(src, args);
                        if let Some(why) = self.miscounted(a, 0, vals.len()) {
                            return self.trap(span, why);
                        }
                        let fields = vals
                            .iter()
                            .enumerate()
                            .map(|(i, x)| {
                                let t = Compiler::field_type(self.ev, a, 0, i);
                                (i as u32, self.coerced(x.node, t))
                            })
                            .collect();
                        return self.push(Node::Struct { adt: a, fields, base: None }, span);
                    }
                    let name = Symbol::intern("new");
                    let args = self.args(src, args);
                    return self.push(Node::Static { ty, name, nat: native::find(name), args }, span);
                }
                _ => return self.trap(span, "this cannot be called"),
            }
        }
        if let Some(n) = name {
            if let Some((a, v)) = self.variant(n.sym, want.adt()) {
                return self.construct(src, a, v, args, span);
            }
            let nat = native::find(n.sym);
            let args = self.args(src, args);
            return self.push(Node::Static { ty: StaticTy::None, name: n.sym, nat, args }, span);
        }
        let f = self.expr(src, callee);
        let args = self.args(src, args);
        self.push(Node::CallValue(f, args), span)
    }
    fn construct(&mut self, src: Src, a: AdtId, v: u32, args: Range<Arg>, span: Span) -> N {
        let name = self.ev.world.adt(a).variants[v as usize].name;
        let args: Vec<N> = self.args(src, args).into_iter().map(|a| a.node).collect();
        match self.miscounted(a, v, args.len()) {
            Some(why) => self.trap(span, why),
            None => self.push(Node::Variant { adt: a, name, args }, span),
        }
    }
    fn miscounted(&self, a: AdtId, v: u32, found: usize) -> Option<String> {
        let info = &self.ev.world.adt(a).variants[v as usize];
        if info.shape == VariantShape::Unit {
            return Some(format!("`{}` carries no data", info.name));
        }
        let wanted = info.names.len();
        (found != wanted).then(|| format!("`{}` takes {wanted} value{}, found {found}", info.name, if wanted == 1 { "" } else { "s" }))
    }
    fn static_call(&mut self, src: Src, t: Target, name: Symbol, args: Range<Arg>, span: Span) -> N {
        match t {
            Target::Module(m) => {
                let path: Vec<Symbol> = self.ev.world.path_of(Def::Module(m)).into_iter().chain([name]).collect();
                let Some(d) = self.ev.world.absolute(&path, 0) else {
                    let m = &self.ev.world.module(m).name;
                    let message = format!("module `{m}` has no `{name}`");
                    return self.trap(span, message);
                };
                match self.def_target(d) {
                    Some(Target::Item(r)) => {
                        let args = self.args(src, args);
                        self.push(Node::Call(LazyFn { item: r, func: OnceCell::new() }, args), span)
                    }
                    Some(Target::Variant(a, v)) => self.construct(src, a, v, args, span),
                    _ => self.trap(span, format!("`{name}` cannot be called")),
                }
            }
            Target::Item(r) => match self.ev.world.item(r).kind {
                ItemKind::Service { .. } => {
                    let args = self.args(src, args);
                    self.push(Node::Service { item: r, name, args }, span)
                }
                ItemKind::Const { .. } => {
                    let recv = self.target_value(Target::Item(r), name, span);
                    let args = self.args(src, args);
                    self.push(Node::Method { recv, name, nat: native::find(name), args }, span)
                }
                _ => self.trap(span, format!("`{name}` cannot be called here at compile time")),
            },
            Target::Type(ty) => {
                if let StaticTy::Adt(a) = ty
                    && let Some(v) = self.ev.world.adt(a).variant(name)
                    && self.ev.world.adt(a).is_enum
                {
                    return self.construct(src, a, v as u32, args, span);
                }
                let args = self.args(src, args);
                self.push(Node::Static { ty, name, nat: native::find(name), args }, span)
            }
            Target::Variant(a, v) => {
                let recv = self.target_value(Target::Variant(a, v), name, span);
                let args = self.args(src, args);
                self.push(Node::Method { recv, name, nat: native::find(name), args }, span)
            }
        }
    }
    fn struct_lit(&mut self, src: Src, path: Path, fields: Range<FieldInit>, base: ExprId, span: Span, want: TyLite) -> N {
        let segs: Vec<Symbol> = src.ast.segs[path.segs].iter().map(|s| s.name.sym).collect();
        let name = segs[segs.len() - 1];
        let w = self.ev.world;
        let found = if name == sym::SELF_TYPE {
            self.self_ty.map(|a| (a, None))
        } else {
            let named = match w.resolve_path(self.module, &segs) {
                Some(Def::Item(r)) => w.adt_of(r).map(|a| (a, None)),
                Some(Def::Variant(a, v)) => Some((a, Some(v))),
                _ => None,
            };
            let variant = self.variant(name, want.adt()).filter(|_| segs.len() == 1 || named.is_none()).map(|(a, v)| (a, Some(v)));
            let has_fields = |c: &(AdtId, Option<u32>)| {
                let names = &w.adt(c.0).variants[c.1.unwrap_or(0) as usize].names;
                src.ast.field_inits[fields].iter().all(|f| names.contains(&f.name.sym))
            };
            let wanted = variant.filter(|v| want.adt() == Some(v.0));
            [wanted, named, variant].into_iter().flatten().find(has_fields).or(named).or(variant)
            .or_else(|| (0..w.adt_count()).map(|i| AdtId(i as u32)).find(|a| !w.adt(*a).is_enum && w.adt(*a).name == name).map(|a| (a, None)))
        };
        let Some((adt, variant)) = found else {
            return self.unknown(path.span, format!("`{name}` is not known to the macro"));
        };
        let info = &w.adt(adt).variants[variant.unwrap_or(0) as usize];
        let mut out = vec![];
        for f in &src.ast.field_inits[fields] {
            let Some(i) = info.names.iter().position(|n| *n == f.name.sym) else {
                return self.trap(f.name.span, format!("`{name}` has no field `{}`", f.name.sym));
            };
            let t = Compiler::field_type(self.ev, adt, variant.unwrap_or(0) as usize, i);
            let n = self.expr_as(src, f.value, &t);
            out.push((i as u32, self.coerced(n, t)));
        }
        let node = match variant {
            None => Node::Struct { adt, fields: out, base: self.opt(src, base) },
            Some(v) => Node::RecordVariant { adt, variant: v, fields: out },
        };
        self.push(node, span)
    }

    fn literal(&mut self, src: Src, e: ExprId) -> Option<Value> {
        Some(match src.ast.exprs[e].kind {
            ExprKind::Int { value, .. } => Value::int(value as i64),
            ExprKind::Float { bits, .. } => Value::float(f64::from_bits(bits), FloatTy::Lit),
            ExprKind::Bool(b) => Value::Bool(b),
            ExprKind::Char(c) => Value::Char(c),
            ExprKind::Byte(b) => Value::int(b as i64),
            ExprKind::Str(s) => Value::str(s.as_str()),
            ExprKind::ByteStr(s) => Value::list(s.as_str().chars().map(|c| Value::int(c as i64)).collect()),
            ExprKind::Unary(UnOp::Neg, x) => match self.literal(src, x)? {
                Value::Int(i) => Value::int(i.bits.wrapping_neg()),
                Value::Float(f) => Value::float(-f.v, f.ty),
                _ => return None,
            },
            ExprKind::Path(p) => {
                let segs: Vec<Symbol> = src.ast.segs[p.segs].iter().map(|s| s.name.sym).collect();
                let Some(Def::Item(r)) = self.ev.world.resolve_path(self.module, &segs) else { return None };
                if !matches!(self.ev.world.item(r).kind, ItemKind::Const { .. }) {
                    return None;
                }
                self.ev.constant(r).ok()?
            }
            _ => return None,
        })
    }
    fn patterns(&mut self, src: Src, l: Range<PatId>) -> Vec<Pt> {
        src.ast.pat_lists[l].iter().map(|p| self.pattern(src, *p)).collect()
    }
    fn pattern(&mut self, src: Src, p: PatId) -> Pt {
        match src.ast.pats[p].kind {
            PatKind::Error | PatKind::Wild | PatKind::MacroCall { .. } => Pt::Wild,
            PatKind::Bind { name, sub, .. } => {
                let s = self.declare(name.sym);
                Pt::Bind(s, sub.some().map(|s| Box::new(self.pattern(src, s))))
            }
            PatKind::Lit(e) => self.literal(src, e).map_or(Pt::Or(vec![]), Pt::Const),
            PatKind::Range { lo, hi, inclusive } => {
                let lo = lo.some().and_then(|e| self.literal(src, e));
                let hi = hi.some().and_then(|e| self.literal(src, e));
                Pt::Range(lo, hi, inclusive)
            }
            PatKind::Tuple(l) => Pt::Tuple(self.patterns(src, l)),
            PatKind::Seq { before, rest, after } => {
                let b = self.patterns(src, before);
                let r = rest.map(|r| Box::new(r.some().map_or(Pt::Wild, |r| self.pattern(src, r))));
                Pt::Seq(b, r, self.patterns(src, after))
            }
            PatKind::Path(path) => {
                let segs: Vec<Symbol> = src.ast.segs[path.segs].iter().map(|s| s.name.sym).collect();
                if let Some(Def::Item(r)) = self.ev.world.resolve_path(self.module, &segs)
                    && matches!(self.ev.world.item(r).kind, ItemKind::Const { .. })
                {
                    return self.ev.constant(r).map_or(Pt::Or(vec![]), Pt::Const);
                }
                Pt::Name(segs[segs.len() - 1], vec![])
            }
            PatKind::TupleVariant { path, pats } => {
                let name = src.ast.segs[path.segs].last().unwrap().name.sym;
                Pt::Name(name, self.patterns(src, pats))
            }
            PatKind::Record { path, fields, .. } => {
                let name = src.ast.segs[path.segs].last().unwrap().name.sym;
                Pt::Record(name, src.ast.field_pats[fields].iter().map(|f| (f.name.sym, self.pattern(src, f.pat))).collect())
            }
            PatKind::Or(l) => {
                let pats: Vec<PatId> = src.ast.pat_lists[l].to_vec();
                let start = self.cur().names.len();
                let first = self.pattern(src, pats[0]);
                let bound: Vec<(Symbol, u32)> = self.cur().names[start..].to_vec();
                let mut out = vec![first];
                for p in &pats[1..] {
                    let at = self.cur().names.len();
                    let mut q = self.pattern(src, *p);
                    let fresh = self.cur().names.split_off(at);
                    let map: Vec<(u32, u32)> = fresh.iter().filter_map(|(n, s)| bound.iter().find(|b| b.0 == *n).map(|b| (*s, b.1))).collect();
                    rename(&mut q, &map);
                    out.push(q);
                }
                Pt::Or(out)
            }
        }
    }

    fn nested_macro(&mut self, src: Src, path: Path, tokens: TokenRange, span: Span) -> N {
        let toks: Vec<Token> = src.toks[tokens.range()].to_vec();
        let name = src.ast.segs[path.segs].last().unwrap().name.sym;
        let out = match self.ev.expand_inside(self.module, name, &toks, span) {
            Ok(out) => out,
            Err(Ctl::Unknown) => return self.unknown(span, "a macro used by this function is not known"),
            Err(_) => {
                let why = self.ev.trap.take().map(|t| t.msg);
                return self.trap(span, why.unwrap_or_else(|| "a macro used by this function failed".into()));
            }
        };
        let mut ast = Ast { file: src.ast.file, ..Default::default() };
        let (root, diags) = dream_parse::parse_fragment(&mut ast, &out, None, span, |p| p.block_contents());
        if !diags.is_empty() {
            return self.trap(span, format!("the code made by `{name}!` does not parse: {}", diags[0].msg));
        }
        let mut s = crate::settle::Settler { world: self.ev.world, marks: crate::settle::Marks { here: &self.ev.inside, before: &Default::default() }, names: &mut self.names, call: self.module, site: Span::NONE, diags: vec![] };
        s.run(&mut ast, &Default::default());
        if let Some(d) = s.diags.pop() {
            return self.trap(span, d.msg);
        }
        let toks = std::mem::take(&mut ast.tokens);
        self.expr(Src { ast: &ast, toks: &toks }, root)
    }

    fn template(&mut self, src: Src, range: TokenRange, commas: bool) -> Vec<Op> {
        let toks = src.toks;
        let mut out = vec![];
        let mut nesting: Vec<bool> = vec![commas];
        let mut i = range.start as usize;
        let end = range.end as usize;
        while i < end {
            let t = toks[i];
            if t.kind != TokenKind::Dollar || i + 1 >= end {
                if t.kind == TokenKind::KwQuote && i + 1 < end && toks[i + 1].kind == TokenKind::LBrace && i >= self.inner_quote {
                    self.inner_quote = toks[i + 1].close_index();
                }
                if t.kind.is_open() {
                    nesting.push(t.kind != TokenKind::LBrace);
                } else if t.kind.is_close() && nesting.len() > 1 {
                    nesting.pop();
                }
                let plain = !matches!(t.kind, TokenKind::Ident | TokenKind::Label) || matches!(t.sym(), sym::SELF_VALUE | sym::SELF_TYPE | sym::UNDERSCORE | sym::RESULT | sym::OLD);
                let word = !t.kind.is_open() && t.kind != TokenKind::Label && dream_parse::word::ALL.contains(&t.sym());
                let of_several = word && i + 1 < end && t.sym() == sym::COMES_FROM && toks[i + 1].kind == TokenKind::LParen && toks[i + 1].ws;
                let contextual = word && i + 1 < end && matches!(toks[i + 1].kind, TokenKind::Ident | TokenKind::KwFn | TokenKind::Str | TokenKind::KwStruct | TokenKind::KwEnum | TokenKind::LBracket | TokenKind::Dollar)
                    || word && i + 1 < end && toks[i + 1].ws && !toks[i + 1].nl && matches!(toks[i + 1].kind, TokenKind::LParen | TokenKind::Bang | TokenKind::Int | TokenKind::Float | TokenKind::Char | TokenKind::KwTrue | TokenKind::KwFalse);
                let pointer = !plain && t.sym() == sym::PTR && i + 1 < end && toks[i + 1].kind == TokenKind::Lt && !toks[i + 1].ws;
                let member = i > range.start as usize && toks[i - 1].kind == TokenKind::Dot;
                let of_c = !plain && matches!(t.sym(), sym::SYMBOL | sym::OPTIONAL | sym::FLAGS) && i > range.start as usize && toks[i - 1].kind == TokenKind::At;
                out.push(if plain || contextual || of_several || pointer || member || of_c { Op::Token(t) } else { Op::Name(t) });
                i += 1;
                continue;
            }
            let next = toks[i + 1];
            let here = *nesting.last().unwrap() || i > range.start as usize && toks[i - 1].kind == TokenKind::Lt;
            match next.kind {
                TokenKind::KwFor => {
                    let mut ast = Ast::default();
                    let mut p = dream_parse::Parser::new(&mut ast, toks, TokenRange { start: i as u32 + 2, end: end as u32 });
                    let head = p.for_head();
                    let at = p.position();
                    let Some((pat, iter)) = head.ok().filter(|_| at < end && toks[at].kind == TokenKind::LBrace) else {
                        return self.bad_template(next.span(), "write `$for x in xs { ... }`");
                    };
                    let inner = Src { ast: &ast, toks };
                    let iter = self.expr(inner, iter);
                    let close = toks[at].close_index();
                    let (pat, body) = self.scoped(|s| (s.pattern(inner, pat), s.template(src, TokenRange { start: at as u32 + 1, end: close as u32 }, here)));
                    out.push(Op::For { pat, iter, body, commas: here, at: t });
                    i = close + 1;
                }
                TokenKind::KwIf => {
                    let mut arms = vec![];
                    let mut els = vec![];
                    let mut from = i + 2;
                    loop {
                        let mut ast = Ast::default();
                        let mut p = dream_parse::Parser::new(&mut ast, toks, TokenRange { start: from as u32, end: end as u32 });
                        let cond = p.head_expr();
                        let at = p.position();
                        let Some(cond) = cond.ok().filter(|_| at < end && toks[at].kind == TokenKind::LBrace) else {
                            return self.bad_template(next.span(), "write `$if cond { ... } else { ... }`");
                        };
                        let close = toks[at].close_index();
                        arms.push(self.scoped(|s| {
                            let c = s.expr(Src { ast: &ast, toks }, cond);
                            (c, s.template(src, TokenRange { start: at as u32 + 1, end: close as u32 }, here))
                        }));
                        i = close + 1;
                        if i >= end || toks[i].kind != TokenKind::KwElse {
                            break;
                        }
                        if i + 1 < end && toks[i + 1].kind == TokenKind::KwIf {
                            from = i + 2;
                            continue;
                        }
                        if i + 1 < end && toks[i + 1].kind == TokenKind::LBrace {
                            let close = toks[i + 1].close_index();
                            els = self.scoped(|s| s.template(src, TokenRange { start: i as u32 + 2, end: close as u32 }, here));
                            i = close + 1;
                        }
                        break;
                    }
                    out.push(Op::If { arms, els, at: t });
                }
                TokenKind::LParen => {
                    let close = next.close_index();
                    let mut ast = Ast::default();
                    let mut p = dream_parse::Parser::new(&mut ast, toks, TokenRange { start: i as u32 + 2, end: close as u32 });
                    let e = p.expr();
                    let whole = p.position() == close;
                    let Some(e) = e.ok().filter(|_| whole) else { return self.bad_template(next.span(), "`$( )` takes one expression") };
                    let node = self.expr(Src { ast: &ast, toks }, e);
                    let name = names_something(toks, range, i, close + 1);
                    out.push(Op::Splice { node, fields: vec![], name, commas: here, at: t });
                    i = close + 1;
                }
                TokenKind::Dollar => {
                    out.push(Op::Token(t));
                    i += 2;
                }
                TokenKind::Ident => {
                    let node = match self.local(next.sym()) {
                        Some(n) => self.push(n, next.span()),
                        None => {
                            let mut ast = Ast::default();
                            let mut p = dream_parse::Parser::new(&mut ast, toks, TokenRange { start: i as u32 + 1, end: i as u32 + 2 });
                            let e = p.expr().unwrap();
                            let node = self.expr(Src { ast: &ast, toks }, e);
                            if i < self.inner_quote
                                && let Node::Unknown(m) = &mut self.cur().nodes[node as usize]
                            {
                                let name = base_name(next.sym());
                                *m = format!("`${name}` belongs to the outer `quote`, which does not know `{name}`; write `$${name}` to leave it to the inner one");
                            }
                            node
                        }
                    };
                    let mut j = i + 2;
                    let mut fields = vec![];
                    while j + 1 < end && toks[j].kind == TokenKind::Dot && !toks[j].nl && toks[j + 1].kind == TokenKind::Ident && !(j + 2 < end && toks[j + 2].kind == TokenKind::LParen) {
                        fields.push((toks[j], toks[j + 1]));
                        j += 2;
                    }
                    let name = names_something(toks, range, i, j);
                    out.push(Op::Splice { node, fields, name, commas: here, at: Token { nl: t.nl, ws: t.ws, ..next } });
                    i = j;
                }
                k if k.is_keyword() => return self.bad_template(next.span(), "only `$for` and `$if` are directives inside `quote`"),
                _ => {
                    out.push(Op::Token(t));
                    i += 1;
                }
            }
        }
        out
    }
    fn bad_template(&mut self, span: Span, msg: &str) -> Vec<Op> {
        let node = self.trap(span, msg);
        let at = Token::synth(TokenKind::Dollar, sym::EMPTY, span);
        vec![Op::Splice { node, fields: vec![], name: false, commas: false, at }]
    }
}

fn names_something(toks: &[Token], range: TokenRange, dollar: usize, after: usize) -> bool {
    use TokenKind::*;
    let start = range.start as usize;
    let before = if dollar > start { toks[dollar - 1].kind } else { Eof };
    if matches!(before, Dot | KwFn | KwStruct | KwEnum | KwTrait | KwService | KwConst | KwType | KwLet | KwVar | KwMut | KwMacro | KwUse | At) {
        return true;
    }
    if after >= range.end as usize {
        return false;
    }
    let next = toks[after];
    match next.kind {
        LParen => !next.ws,
        Colon => {
            let opened = (start..dollar).rev().find(|i| toks[*i].kind.is_open() && toks[*i].close_index() > dollar);
            opened.is_some() || before == Eof || toks[dollar].nl
        }
        Bang => after + 1 < range.end as usize && toks[after + 1].kind == LBrace,
        LBrace => before != KwIf && before != KwMatch && before != KwWhile && before != KwIn,
        _ => false,
    }
}

fn lends(ast: &Ast, p: PatId) -> bool {
    let any = |l: Range<PatId>| ast.pat_lists[l].iter().any(|p| lends(ast, *p));
    match ast.pats[p].kind {
        PatKind::Bind { mode, sub, .. } => mode == Mode::Mut || sub.is_some() && lends(ast, sub),
        PatKind::Tuple(l) | PatKind::Or(l) | PatKind::TupleVariant { pats: l, .. } => any(l),
        PatKind::Seq { before, rest, after } => any(before) || any(after) || rest.is_some_and(|r| r.is_some() && lends(ast, r)),
        PatKind::Record { fields, .. } => ast.field_pats[fields].iter().any(|f| lends(ast, f.pat)),
        _ => false,
    }
}
fn rename(p: &mut Pt, map: &[(u32, u32)]) {
    match p {
        Pt::Bind(s, sub) => {
            if let Some((_, to)) = map.iter().find(|m| m.0 == *s) {
                *s = *to;
            }
            if let Some(q) = sub {
                rename(q, map);
            }
        }
        Pt::Tuple(l) | Pt::Or(l) | Pt::Name(_, l) => l.iter_mut().for_each(|q| rename(q, map)),
        Pt::Seq(a, r, b) => {
            a.iter_mut().chain(b).for_each(|q| rename(q, map));
            if let Some(q) = r {
                rename(q, map);
            }
        }
        Pt::Record(_, l) => l.iter_mut().for_each(|q| rename(&mut q.1, map)),
        Pt::Wild | Pt::Const(_) | Pt::Range(..) => {}
    }
}
