use crate::eval::Evaluator;
use crate::quote::input;
use crate::value::{Scope, TokenText, Tokens, TypeInfo, Value};
use crate::world::{Def, ItemRef, ModId};
use dream_ast::token::{Token, TokenKind, TokenRange, link_brackets};
use dream_ast::{Ast, ExprId, GenericArg, ItemKind, TyId, TyKind};
use dream_base::written::{base_name, render};
use dream_base::{FxHashMap, Span, Symbol, sym};
use dream_parse::{Parser, Places};
use std::borrow::Cow;
use std::rc::Rc;

const LONGEST_ROW_OF_ALIASES: usize = 16;

fn is_joined(t: &Token) -> bool {
    matches!(t.kind, TokenKind::Shr | TokenKind::Ge | TokenKind::ShrEq)
}
pub fn halves(t: Token, times: usize) -> Vec<Token> {
    let kinds: &[TokenKind] = match (t.kind, times) {
        (TokenKind::Shr, _) => &[TokenKind::Gt, TokenKind::Gt],
        (TokenKind::Ge, _) => &[TokenKind::Gt, TokenKind::Eq],
        (TokenKind::ShrEq, 1) => &[TokenKind::Gt, TokenKind::Ge],
        (TokenKind::ShrEq, _) => &[TokenKind::Gt, TokenKind::Gt, TokenKind::Eq],
        _ => return vec![t],
    };
    let mut lo = t.lo;
    let parts = kinds.iter().enumerate().map(|(i, kind)| {
        let long = if *kind == TokenKind::Ge { 2 } else { 1 };
        let (from, to) = if t.is_made() { (t.lo, t.hi) } else { (lo, lo + long) };
        lo = to;
        Token { kind: *kind, lo: from, hi: to, ws: i == 0 && t.ws, nl: i == 0 && t.nl, ..t }
    });
    parts.collect()
}
pub fn apart<'a>(toks: &'a [Token], r: TokenRange, read: impl FnOnce(&mut Parser)) -> Option<Vec<Token>> {
    if !toks[r.range()].iter().any(is_joined) {
        return None;
    }
    let mut ast = Ast::default();
    let mut p = Parser::new(&mut ast, toks, r);
    p.places = Some(Box::default());
    read(&mut p);
    let mut halved = p.places.unwrap().halved;
    if halved.is_empty() {
        return None;
    }
    halved.sort_unstable();
    let mut out = Vec::with_capacity(r.range().len() + halved.len() * 2);
    let mut next = halved.into_iter().peekable();
    for i in r.range() {
        let mut times = 0;
        while next.next_if(|at| *at as usize == i).is_some() {
            times += 1;
        }
        if times == 0 { out.push(toks[i]) } else { out.extend(halves(toks[i], times)) }
    }
    let end = out.len();
    link_brackets(&mut out, 0..end);
    Some(out)
}
pub fn item_apart(toks: &[Token], r: TokenRange) -> Option<Vec<Token>> {
    apart(toks, r, |p| drop(p.item()))
}
pub fn tokens_of_item(ast: &Ast, r: TokenRange) -> (Cow<'_, [Token]>, TokenRange) {
    match item_apart(&ast.tokens, r) {
        Some(toks) => {
            let end = toks.len() as u32;
            (toks.into(), TokenRange { start: 0, end })
        }
        None => (ast.tokens[..].into(), r),
    }
}

struct Read<'a> {
    ast: &'a Ast,
    toks: &'a [Token],
    tys: FxHashMap<TyId, TokenRange>,
    consts: FxHashMap<ExprId, TokenRange>,
    scope: &'a Scope,
}

impl Evaluator<'_> {
    pub fn type_of_tokens(&mut self, toks: &[Token], r: TokenRange, scope: &Scope) -> Value {
        let code = input(toks, r, Span::NONE);
        let read = |p: &mut Parser| drop(p.ty());
        let split = apart(&code.rc.tokens, TokenRange { start: 0, end: code.hi }, read);
        let toks: &[Token] = split.as_deref().unwrap_or(&code.rc.tokens);
        let whole = TokenRange { start: 0, end: toks.len() as u32 };
        let mut ast = Ast::default();
        let mut p = Parser::new(&mut ast, toks, whole);
        p.places = Some(Box::default());
        let ty = p.ty();
        let Places { tys, consts, .. } = *p.places.unwrap();
        let read = Read { ast: &ast, toks, tys: tys.into_iter().collect(), consts: consts.into_iter().collect(), scope };
        match ty {
            Ok(ty) => self.type_read(&read, ty, whole),
            Err(()) => self.type_with(&read, whole, None, None, vec![]),
        }
    }
    fn type_with(&mut self, of: &Read, r: TokenRange, name: Option<Symbol>, found: Option<ItemRef>, args: Vec<Value>) -> Value {
        let mut tokens = input(of.toks, r, Span::NONE).rc.tokens.clone();
        if let Some(t) = tokens.first_mut() {
            t.nl = false;
        }
        let hi = tokens.len() as u32;
        let code = Tokens { rc: Rc::new(TokenText::new(tokens, Span::NONE)), lo: 0, hi };
        let name = name.unwrap_or_else(|| Symbol::intern(&render(code.items())));
        let span = code.span();
        let (item, through) = match found {
            Some(r) => self.declared_by(r),
            None => (None, vec![]),
        };
        Value::Type(Rc::new(TypeInfo { name, scope: of.scope.clone(), item, through, own: None, args, code, span }))
    }
    fn type_read(&mut self, of: &Read, ty: TyId, whole: TokenRange) -> Value {
        let r = of.tys.get(&ty).copied().unwrap_or(whole);
        let of_all = |s: &mut Self, all: &[TyId]| all.iter().map(|t| s.type_read(of, *t, r)).collect::<Vec<_>>();
        let (name, found, args) = match of.ast.tys[ty].kind {
            TyKind::Path(p) => {
                let segs = &of.ast.segs[p.segs];
                let Some(last) = segs.last() else { return self.type_with(of, r, None, None, vec![]) };
                let path: Vec<Symbol> = segs.iter().map(|s| Symbol::intern(base_name(s.name.sym))).collect();
                let is_own = of.scope.generics.contains(&segs[0].name.sym);
                let found = match self.world.resolve_path(of.scope.module, &path) {
                    Some(Def::Item(r)) if !is_own => Some(r),
                    _ => None,
                };
                let given = segs.iter().flat_map(|s| of.ast.generic_args[s.args].iter());
                let args = given.map(|a| match *a {
                    GenericArg::Ty(t) => self.type_read(of, t, r),
                    GenericArg::Const(e) => self.type_with(of, of.consts.get(&e).copied().unwrap_or(r), None, None, vec![]),
                    GenericArg::Is(name, t) => {
                        let is = of.tys.get(&t).copied().unwrap_or(r);
                        let inner = self.type_read(of, t, r);
                        self.type_with(of, TokenRange { start: is.start.saturating_sub(2), ..is }, Some(name.sym), None, vec![inner])
                    }
                });
                (Some(Symbol::intern(base_name(last.name.sym))), found, args.collect())
            }
            TyKind::Option(t) => {
                let found = match self.world.absolute(&["std", "option", "Option"].map(Symbol::intern), 0) {
                    Some(Def::Item(r)) => Some(r),
                    _ => None,
                };
                (Some(sym::OPTION), found, of_all(self, &[t]))
            }
            TyKind::Slice(t) | TyKind::Array(t, _) | TyKind::Mut(t) | TyKind::View(t) | TyKind::Shared(t) => (None, None, of_all(self, &[t])),
            TyKind::Tuple(l) | TyKind::Any(l) => (None, None, of_all(self, &of.ast.ty_lists[l])),
            TyKind::Fn { params, ret, .. } => {
                let all: Vec<TyId> = of.ast.fn_ty_params[params].iter().map(|p| p.ty).collect();
                let mut args = of_all(self, &all);
                args.push(if ret.is_some() { self.type_read(of, ret, r) } else { self.no_value_at(of.toks[r.start as usize], of.scope) });
                (None, None, args)
            }
            TyKind::Error | TyKind::Infer | TyKind::MacroCall { .. } => (None, None, vec![]),
        };
        self.type_with(of, r, name, found, args)
    }
    fn no_value_at(&mut self, at: Token, scope: &Scope) -> Value {
        let mut toks = [TokenKind::LParen, TokenKind::RParen].map(|kind| Token { kind, val: 0, nl: false, ws: false, ..at });
        link_brackets(&mut toks, 0..2);
        self.type_of_tokens(&toks, TokenRange { start: 0, end: 2 }, scope)
    }
    fn declared_by(&self, first: ItemRef) -> (Option<ItemRef>, Vec<ItemRef>) {
        let (mut r, mut through) = (first, vec![]);
        while self.world.adt_of(r).is_none() {
            through.push(r);
            let ast = self.world.ast(r);
            let ItemKind::TypeAlias { generics, ty, .. } = self.world.item(r).kind else { return (None, through) };
            let Some(TyKind::Path(p)) = ty.is_some().then(|| ast.tys[ty].kind) else { return (None, through) };
            let path: Vec<Symbol> = ast.segs[p.segs].iter().map(|s| Symbol::intern(base_name(s.name.sym))).collect();
            let is_own = ast.generic_params[generics.params].iter().any(|g| path.first() == Some(&g.name.sym));
            match self.world.resolve_path(ModId(r.file), &path) {
                Some(Def::Item(next)) if !is_own && through.len() < LONGEST_ROW_OF_ALIASES => r = next,
                _ => return (None, through),
            }
        }
        (Some(r), through)
    }
}
