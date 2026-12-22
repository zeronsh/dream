pub mod lexer;
mod expr;
mod item;
#[cfg(test)]
mod tests;

use dream_ast::*;
use dream_base::{Diag, FileId, List, SourceFile, Span, Symbol, sym};
use token::TokenKind::{self, *};

pub fn parse_file(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    let (tokens, mut diags) = lexer::lex(&file.text, file.base);
    let n = tokens.len();
    let mut ast = Ast { file: FileIdOpt(id), tokens, ..Default::default() };
    ast.exprs.raw.reserve(n / 2);
    ast.stmts.raw.reserve(n / 16);
    ast.segs.raw.reserve(n / 3);
    ast.expr_lists.raw.reserve(n / 16);
    ast.args.raw.reserve(n / 8);
    let mut p = Parser::new(&mut ast, TokenRange { start: 0, end: n as u32 - 1 });
    let mut root = vec![];
    p.items_until_end(&mut root);
    diags.append(&mut p.diags);
    ast.root = root;
    (ast, diags)
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Ctx {
    newlines: bool,
    head: bool,
}

pub struct Parser<'a> {
    pub ast: &'a mut Ast,
    pub diags: Vec<Diag>,
    i: usize,
    end: usize,
    eof: Token,
    cx: Ctx,
    exprs: Vec<ExprId>,
    pats: Vec<PatId>,
    tys: Vec<TyId>,
    stmts: Vec<Stmt>,
    segs: Vec<PathSeg>,
    gargs: Vec<GenericArg>,
    args: Vec<Arg>,
    arms: Vec<Arm>,
    fields: Vec<FieldDecl>,
}

type R<T> = Result<T, ()>;
type Name = dream_ast::Ident;

impl<'a> Parser<'a> {
    pub fn new(ast: &'a mut Ast, range: TokenRange) -> Parser<'a> {
        let end = range.end as usize;
        let at = ast.tokens.get(end).or(ast.tokens.last()).map_or(Span::NONE, |t| Span::new(t.lo, t.lo + 1));
        Parser {
            ast,
            diags: vec![],
            i: range.start as usize,
            end,
            eof: Token { lo: at.lo, hi: at.hi, val: sym::EMPTY.0, kind: Eof, nl: true, ws: true },
            cx: Ctx { newlines: true, head: false },
            exprs: vec![],
            pats: vec![],
            tys: vec![],
            stmts: vec![],
            segs: vec![],
            gargs: vec![],
            args: vec![],
            arms: vec![],
            fields: vec![],
        }
    }

    #[inline]
    fn tok(&self) -> Token {
        if self.i < self.end { self.ast.tokens[self.i] } else { self.eof }
    }
    #[inline]
    fn peek(&self) -> TokenKind {
        self.tok().kind
    }
    #[inline]
    fn nth(&self, n: usize) -> Token {
        if self.i + n < self.end { self.ast.tokens[self.i + n] } else { self.eof }
    }
    #[inline]
    fn span(&self) -> Span {
        self.tok().span()
    }
    fn prev_span(&self) -> Span {
        if self.i > 0 { self.ast.tokens[self.i - 1].span() } else { self.eof.span() }
    }
    #[inline]
    fn bump(&mut self) -> Token {
        let t = self.tok();
        self.i += 1;
        t
    }
    #[inline]
    fn at(&self, k: TokenKind) -> bool {
        self.peek() == k
    }
    #[inline]
    fn eat(&mut self, k: TokenKind) -> bool {
        let y = self.at(k);
        self.i += y as usize;
        y
    }
    fn at_word(&self, s: Symbol) -> bool {
        let t = self.tok();
        t.kind == Ident && t.sym() == s
    }
    fn eat_word(&mut self, s: Symbol) -> bool {
        let y = self.at_word(s);
        self.i += y as usize;
        y
    }
    #[inline]
    fn line_break(&self) -> bool {
        self.cx.newlines && self.tok().nl
    }
    pub fn at_end(&self) -> bool {
        self.i >= self.end
    }

    fn err<T>(&mut self, code: &'static str, span: Span, msg: impl Into<String>) -> R<T> {
        self.diags.push(Diag::error(code, span, msg));
        Err(())
    }
    fn unexpected<T>(&mut self, wanted: &str) -> R<T> {
        let t = self.tok();
        let found = match t.kind {
            Ident => format!("`{}`", t.sym()),
            Eof => "end of input".into(),
            k => format!("`{}`", k.text()),
        };
        self.err("E0010", t.span(), format!("expected {wanted}, found {found}"))
    }
    fn expect(&mut self, k: TokenKind) -> R<Token> {
        if self.at(k) { Ok(self.bump()) } else { self.unexpected(&format!("`{}`", k.text())) }
    }

    fn within<T>(&mut self, newlines: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let save = self.cx;
        self.cx = Ctx { newlines, head: false };
        let r = f(self);
        self.cx = save;
        r
    }
    fn in_head<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let save = self.cx;
        self.cx.head = true;
        let r = f(self);
        self.cx = save;
        r
    }
    fn delimited<T>(&mut self, open: TokenKind, newlines: bool, mut each: impl FnMut(&mut Self) -> R<T>, mut done: impl FnMut(&mut Self, T)) -> R<Span> {
        let o = self.expect(open)?;
        let close = open.closer();
        self.within(newlines, |p| {
            while !p.at(close) {
                let x = each(p)?;
                done(p, x);
                if !p.eat(Comma) && !p.at(close) && !(newlines && (p.eat(Semi) || p.tok().nl)) {
                    return p.unexpected(&format!("`,` or `{}`", close.text()));
                }
            }
            Ok(())
        })?;
        let c = self.expect(close)?;
        Ok(o.span().to(c.span()))
    }

    fn ident(&mut self) -> R<Name> {
        let t = self.tok();
        match t.kind {
            Ident => {
                self.i += 1;
                Ok(Name { sym: t.sym(), span: t.span() })
            }
            GroupOpen if self.nth(1).kind == Ident && self.nth(2).kind == GroupClose => {
                let t = self.nth(1);
                self.i += 3;
                Ok(Name { sym: t.sym(), span: t.span() })
            }
            _ => self.unexpected("an identifier"),
        }
    }
    fn member_name(&mut self) -> R<Name> {
        let t = self.tok();
        if t.kind.is_keyword() || t.kind == Int {
            self.i += 1;
            return Ok(Name { sym: t.sym(), span: t.span() });
        }
        self.ident()
    }

    pub fn ty(&mut self) -> R<TyId> {
        let s = self.span();
        let mut kind = self.ty_kind()?;
        while self.at(Question) && !self.line_break() {
            self.bump();
            let inner = self.ast.tys.push(Ty { kind, span: s.to(self.prev_span()) });
            kind = TyKind::Option(inner);
        }
        Ok(self.ast.tys.push(Ty { kind, span: s.to(self.prev_span()) }))
    }
    fn ty_kind(&mut self) -> R<TyKind> {
        Ok(match self.peek() {
            LBracket => {
                self.bump();
                let k = self.within(false, |p| {
                    let el = p.ty()?;
                    Ok(if p.eat(Semi) { TyKind::Array(el, p.expr()?) } else { TyKind::Slice(el) })
                })?;
                self.expect(RBracket)?;
                k
            }
            LParen => {
                let from = self.tys.len();
                let before = self.i;
                self.delimited(LParen, false, |p| p.ty(), |p, t| p.tys.push(t))?;
                let trailing = self.ast.tokens[self.i - 2].kind == Comma;
                if self.tys.len() == from + 1 && !trailing && self.i > before {
                    self.ast.tys[self.tys.pop().unwrap()].kind
                } else {
                    TyKind::Tuple(self.ast.ty_lists.commit(&mut self.tys, from))
                }
            }
            KwMut => {
                self.bump();
                TyKind::Mut(self.ty()?)
            }
            KwFn | KwMove => self.fn_ty()?,
            GroupOpen => {
                self.bump();
                let t = self.ty()?;
                self.expect(GroupClose)?;
                self.ast.tys[t].kind
            }
            Ident if self.at_word(sym::UNDERSCORE) => {
                self.bump();
                TyKind::Infer
            }
            Ident if self.at_word(sym::ONCE) && self.nth(1).kind == KwFn => self.fn_ty()?,
            Ident if self.at_word(sym::VIEW) && matches!(self.nth(1).kind, Ident | LBracket | LParen | GroupOpen) => {
                self.bump();
                let s = self.span();
                let kind = self.ty_kind()?;
                TyKind::View(self.ast.tys.push(Ty { kind, span: s.to(self.prev_span()) }))
            }
            Ident => TyKind::Path(self.path(true)?),
            _ => return self.unexpected("a type"),
        })
    }
    fn fn_ty(&mut self) -> R<TyKind> {
        let kind = if self.eat(KwMove) {
            FnTyKind::Owned
        } else if self.eat_word(sym::ONCE) {
            FnTyKind::Once
        } else {
            FnTyKind::Many
        };
        self.expect(KwFn)?;
        let mut ps = vec![];
        self.delimited(LParen, false, |p| {
            if p.at(Ident) && p.nth(1).kind == Colon {
                p.i += 2;
            }
            let mode = p.mode();
            Ok(FnTyParam { mode, ty: p.ty()? })
        }, |_, t| ps.push(t))?;
        let params = self.ast.fn_ty_params.extend(ps);
        let ret = if self.eat(Arrow) { self.ty()? } else { TyId::NONE };
        let (mut needs, mut fails) = (List::EMPTY, List::EMPTY);
        loop {
            if self.eat(KwNeeds) {
                needs = self.ty_seq()?;
            } else if self.eat(KwFails) {
                fails = self.ty_seq()?;
            } else {
                return Ok(TyKind::Fn { kind, params, ret, needs, fails });
            }
        }
    }
    fn ty_seq(&mut self) -> R<List<TyId>> {
        let from = self.tys.len();
        loop {
            let t = self.ty()?;
            self.tys.push(t);
            if !self.at(Comma) || matches!(self.nth(1).kind, KwMut | KwMove) || self.nth(1).kind == Ident && self.nth(2).kind == Colon {
                break;
            }
            self.bump();
        }
        Ok(self.ast.ty_lists.commit(&mut self.tys, from))
    }
    fn bounds(&mut self) -> R<List<TyId>> {
        let from = self.tys.len();
        loop {
            let t = self.ty()?;
            self.tys.push(t);
            if !self.eat(Plus) {
                break;
            }
        }
        Ok(self.ast.ty_lists.commit(&mut self.tys, from))
    }
    fn mode(&mut self) -> Mode {
        if self.eat(KwMut) {
            Mode::Mut
        } else if self.at(KwMove) && self.nth(1).kind != KwFn && self.nth(1).kind != LBrace && self.nth(1).kind != Pipe && self.nth(1).kind != PipePipe {
            self.bump();
            Mode::Move
        } else {
            Mode::Read
        }
    }

    pub fn path(&mut self, ty: bool) -> R<Path> {
        let s = self.span();
        let from = self.segs.len();
        loop {
            let name = self.ident()?;
            let args = if self.at(Lt) && (ty || self.generic_args_ahead()) { self.generic_args()? } else { List::EMPTY };
            self.segs.push(PathSeg { name, args });
            if !ty || !self.at(Dot) || self.nth(1).kind != Ident {
                break;
            }
            self.bump();
        }
        let segs = self.ast.segs.commit(&mut self.segs, from);
        Ok(Path { segs, span: s.to(self.prev_span()) })
    }
    fn generic_args_ahead(&self) -> bool {
        let mut j = self.i;
        let mut depth = 0i32;
        while j < self.end {
            let t = self.ast.tokens[j];
            match t.kind {
                Lt => depth += 1,
                Gt => depth -= 1,
                Shr => depth -= 2,
                LBracket | LParen => {
                    j = t.close_index();
                }
                Ident | Comma | Dot | Question | Int | KwFn | KwMut | KwMove | Arrow | GroupOpen | GroupClose | KwNeeds | KwFails => {}
                _ => return false,
            }
            if depth <= 0 {
                let n = if j + 1 < self.end { self.ast.tokens[j + 1] } else { self.eof };
                return depth == 0 && !n.nl && matches!(n.kind, LParen | Dot | LBrace);
            }
            j += 1;
        }
        false
    }
    fn generic_args(&mut self) -> R<List<GenericArg>> {
        self.expect(Lt)?;
        let from = self.gargs.len();
        let save = self.cx;
        self.cx = Ctx { newlines: false, head: false };
        while !self.at_gt() {
            let a = match self.peek() {
                Int | LBrace | KwTrue | KwFalse => GenericArg::Const(self.primary()?),
                _ => GenericArg::Ty(self.ty()?),
            };
            self.gargs.push(a);
            if !self.eat(Comma) && !self.at_gt() {
                return self.unexpected("`,` or `>`");
            }
        }
        self.cx = save;
        self.eat_gt();
        Ok(self.ast.generic_args.commit(&mut self.gargs, from))
    }
    fn at_gt(&self) -> bool {
        matches!(self.peek(), Gt | Shr | Ge | ShrEq | ShrW)
    }
    fn eat_gt(&mut self) {
        let t = self.tok();
        let rest = match t.kind {
            Shr => Gt,
            Ge => Eq,
            ShrEq => Ge,
            ShrW => {
                self.diags.push(Diag::error("E0011", t.span(), "write `> >%` with a space here"));
                Gt
            }
            _ => {
                self.i += 1;
                return;
            }
        };
        let t = &mut self.ast.tokens[self.i];
        t.kind = rest;
        t.lo += 1;
        t.nl = false;
        t.ws = false;
    }

    fn sync_line(&mut self) {
        loop {
            let t = self.tok();
            match t.kind {
                Eof | RBrace | GroupClose => return,
                k if k.is_open() => self.i = (t.close_index() + 1).min(self.end),
                _ => self.i += 1,
            }
            if self.tok().nl {
                return;
            }
        }
    }
}
