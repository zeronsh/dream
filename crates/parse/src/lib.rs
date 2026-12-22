pub mod dump;
mod expr;
mod item;
pub mod lexer;
pub mod packed;
mod pattern;
mod scan;
#[cfg(test)]
mod tests;
mod ty;

use dream_ast::*;
use dream_base::{Diag, FileId, List, SourceFile, Span, Symbol, sym};
use token::TokenKind::{self, *};

pub use expr::binding_strength;

pub fn parse_file(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    parse_with(id, file, false)
}

pub fn parse_lazily(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    parse_with(id, file, true)
}

fn parse_with(id: FileId, file: &SourceFile, lazy: bool) -> (Ast, Vec<Diag>) {
    parse_lexed(id, lexer::lex(&file.text, file.base), lazy)
}

pub fn parse_lexed(id: FileId, lexed: lexer::Lexed, lazy: bool) -> (Ast, Vec<Diag>) {
    let lexer::Lexed { tokens, sites, mut diags, damaged } = lexed;
    let n = tokens.len();
    let mut ast = Ast { file: FileIdOpt(id), sites, ..Default::default() };
    let scale = if lazy { 8 } else { 1 };
    ast.exprs.raw.reserve(n / 3 / scale);
    ast.stmts.raw.reserve(n / 16 / scale);
    ast.segs.raw.reserve(n / 4 / scale);
    ast.expr_lists.raw.reserve(n / 32 / scale);
    ast.args.raw.reserve(n / 12 / scale);
    ast.pats.raw.reserve(n / 24 / scale);
    ast.tys.raw.reserve(n / 12);
    ast.items.raw.reserve(n / 64);
    let mut p = Parser::new(&mut ast, &tokens, TokenRange { start: 0, end: n as u32 - 1 });
    p.lazy = lazy && diags.is_empty();
    let root = p.root_items();
    diags.extend(p.diags.drain(..).filter(|d| d.span.lo < damaged.lo || d.span.lo >= damaged.hi));
    ast.root = root;
    ast.tokens = tokens;
    (ast, diags)
}

pub struct Body {
    pub ast: Ast,
    pub root: ExprId,
    pub diags: Vec<Diag>,
}

pub fn is_unparsed(item: &Item) -> bool {
    match item.kind {
        ItemKind::Fn(f) => f.body.is_none() && !f.body_tokens.is_empty(),
        ItemKind::Test { body } => body.is_none(),
        _ => false,
    }
}

fn body_range(ast: &Ast, item: ItemId) -> TokenRange {
    let it = &ast.items[item];
    match it.kind {
        ItemKind::Fn(f) => f.body_tokens,
        _ => {
            let open = it.tokens.range().find(|i| ast.tokens[*i].kind == LBrace).unwrap_or(it.tokens.end as usize);
            TokenRange { start: open as u32, end: it.tokens.end }
        }
    }
}

pub fn parse_body(ast: &Ast, item: ItemId) -> Body {
    let range = body_range(ast, item);
    let mut out = Ast { file: ast.file, ..Default::default() };
    let mut p = Parser::new(&mut out, &ast.tokens, range);
    let root = p.block().unwrap_or(ExprId::NONE);
    let diags = std::mem::take(&mut p.diags);
    Body { ast: out, root, diags }
}

pub fn parse_body_in_place(ast: &mut Ast, item: ItemId) -> Vec<Diag> {
    let range = body_range(ast, item);
    let tokens = std::mem::take(&mut ast.tokens);
    let mut p = Parser::new(ast, &tokens, range);
    let root = p.block().unwrap_or(ExprId::NONE);
    let diags = std::mem::take(&mut p.diags);
    ast.tokens = tokens;
    match &mut ast.items[item].kind {
        ItemKind::Fn(f) => f.body = root,
        ItemKind::Test { body } => *body = root,
        _ => {}
    }
    diags
}

pub fn parse_fragment<T>(ast: &mut Ast, toks: &[Token], f: impl FnOnce(&mut Parser) -> T) -> (T, Vec<Diag>) {
    let range = ast.append_tokens(toks);
    let tokens = std::mem::take(&mut ast.tokens);
    let mut p = Parser::new(ast, &tokens, range);
    let r = f(&mut p);
    let diags = std::mem::take(&mut p.diags);
    ast.tokens = tokens;
    (r, diags)
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Ctx {
    newlines: bool,
    head: bool,
}

const MAX_DEPTH: u32 = 256;
const MAX_ELSE_IF: u32 = 4096;

pub struct Parser<'a> {
    pub ast: &'a mut Ast,
    pub diags: Vec<Diag>,
    toks: &'a [Token],
    cur: Token,
    prev: Span,
    i: usize,
    end: usize,
    eof: Token,
    cx: Ctx,
    lazy: bool,
    site: usize,
    depth: u32,
    last_error: u32,
    exprs: Vec<ExprId>,
    pats: Vec<PatId>,
    tys: Vec<TyId>,
    stmts: Vec<Stmt>,
    segs: Vec<PathSeg>,
    gargs: Vec<GenericArg>,
    args: Vec<Arg>,
    arms: Vec<Arm>,
    fields: Vec<FieldDecl>,
    params: Vec<Param>,
    inits: Vec<FieldInit>,
}

pub type R<T> = Result<T, ()>;
type Name = dream_ast::Ident;

impl<'a> Parser<'a> {
    pub fn new(ast: &'a mut Ast, toks: &'a [Token], range: TokenRange) -> Parser<'a> {
        let end = range.end as usize;
        let at = toks.get(end).or(toks.last()).map_or(Span::NONE, |t| Span::new(t.lo, t.lo + 1));
        let eof = Token { lo: at.lo, hi: at.hi, val: sym::EMPTY.0, kind: Eof, nl: true, ws: true };
        let start = range.start as usize;
        Parser {
            ast,
            diags: vec![],
            toks,
            cur: if start < end { toks[start] } else { eof },
            prev: if start > 0 { toks[start - 1].span() } else { at },
            i: start,
            end,
            eof,
            cx: Ctx { newlines: true, head: false },
            lazy: false,
            site: 0,
            depth: 0,
            last_error: u32::MAX,
            exprs: vec![],
            pats: vec![],
            tys: vec![],
            stmts: vec![],
            segs: vec![],
            gargs: vec![],
            args: vec![],
            arms: vec![],
            fields: vec![],
            params: vec![],
            inits: vec![],
        }
    }
    pub fn position(&self) -> usize {
        self.i
    }

    #[inline(always)]
    fn tok(&self) -> Token {
        self.cur
    }
    #[inline(always)]
    fn peek(&self) -> TokenKind {
        self.cur.kind
    }
    #[inline(always)]
    fn token_at(&self, i: usize) -> Token {
        if i < self.end { self.toks[i] } else { self.eof }
    }
    #[inline(always)]
    fn nth(&self, n: usize) -> Token {
        self.token_at(self.i + n)
    }
    #[inline(always)]
    fn span(&self) -> Span {
        self.cur.span()
    }
    #[inline(always)]
    fn spanning(&self, s: Span) -> Span {
        Span { lo: s.lo.min(self.prev.lo), hi: s.hi.max(self.prev.hi) }
    }
    #[inline(always)]
    fn bump(&mut self) -> Token {
        let t = self.cur;
        self.prev = t.span();
        self.i += 1;
        self.cur = self.token_at(self.i);
        t
    }
    fn seek(&mut self, i: usize) {
        self.i = i.min(self.end);
        self.cur = self.token_at(self.i);
        if self.i > 0 {
            self.prev = self.toks[self.i - 1].span();
        }
    }
    #[inline(always)]
    fn at(&self, k: TokenKind) -> bool {
        self.cur.kind == k
    }
    #[inline(always)]
    fn eat(&mut self, k: TokenKind) -> bool {
        let y = self.cur.kind == k;
        if y {
            self.bump();
        }
        y
    }
    #[inline]
    fn at_word(&self, s: Symbol) -> bool {
        self.cur.kind == Ident && self.cur.val == s.0
    }
    fn eat_word(&mut self, s: Symbol) -> bool {
        let y = self.at_word(s);
        if y {
            self.bump();
        }
        y
    }
    #[inline(always)]
    fn line_break(&self) -> bool {
        self.cx.newlines && self.cur.nl
    }
    pub fn at_end(&self) -> bool {
        self.i >= self.end
    }

    #[cold]
    fn report(&mut self, d: Diag) {
        if self.last_error != d.span.lo {
            self.last_error = d.span.lo;
            self.diags.push(d);
        }
    }
    #[cold]
    fn err<T>(&mut self, code: &'static str, span: Span, msg: impl Into<String>) -> R<T> {
        self.report(Diag::error(code, span, msg));
        Err(())
    }
    fn describe(t: Token) -> String {
        match t.kind {
            Ident | Int | Float => format!("`{}`", t.sym()),
            Eof => "the end of the file".into(),
            Str | StrHead | StrMid | StrTail => "a string".into(),
            Label => format!("the label `'{}`", t.sym()),
            Char | Byte => "a character".into(),
            ByteStr => "a byte string".into(),
            Unknown => format!("the unknown character `{}`", t.sym()),
            GroupOpen | GroupClose => "the edge of spliced code".into(),
            k if k.is_keyword() => format!("the keyword `{}`", k.text()),
            k => format!("`{}`", k.text()),
        }
    }
    #[cold]
    fn unexpected<T>(&mut self, wanted: &str) -> R<T> {
        let t = self.cur;
        let mut d = Diag::error("E0010", t.span(), format!("expected {wanted}, found {}", Self::describe(t)));
        if let Some(n) = self.hint(t) {
            d = d.note(n);
        }
        self.report(d);
        Err(())
    }
    fn hint(&self, t: Token) -> Option<String> {
        let prev = if self.i > 0 { self.toks[self.i - 1].kind } else { Eof };
        let adjacent = !t.ws && !t.nl;
        let text = |t: Token| if t.kind == Ident { t.sym().as_str() } else { "" };
        Some(match t.kind {
            Colon if prev == Colon && adjacent || self.nth(1).kind == Colon && !self.nth(1).ws => "paths are written with `.`, not `::`".into(),
            Amp => "there are no reference expressions: write `mut x` or `move x` at the call, or just `x` to borrow".into(),
            Plus if prev == Plus && adjacent => "there is no `++`: write `x += 1`".into(),
            Arrow if prev == RParen => "the return type goes right after the parameters, before the clauses".into(),
            Unknown => "this character is not part of the language".into(),
            Ident if matches!(text(t), "elif" | "elseif") => "write `else if`".into(),
            Ident if matches!(text(t), "and" | "or" | "not") => "write `&&`, `||` or `!`".into(),
            Ident if matches!(text(t), "func" | "function" | "def" | "fun") => "functions start with `fn`".into(),
            Ident if matches!(text(t), "class" | "interface") => "use `struct` for data, `trait` for shared behaviour and `service` for effects".into(),
            Ident if matches!(text(t), "import" | "include") => "imports are written `use path.name`".into(),
            Ident if matches!(text(t), "async" | "await") => "pausing is a service: use `Io.spawn` and `Io.wait`".into(),
            Ident if matches!(text(t), "unsafe") => "there is no `unsafe`".into(),
            k if k.is_keyword() => format!("`{}` is a keyword and cannot be used as a name", k.text()),
            _ => return None,
        })
    }
    #[inline]
    fn expect(&mut self, k: TokenKind) -> R<Token> {
        if self.at(k) { Ok(self.bump()) } else { self.missing(k) }
    }
    #[cold]
    fn missing(&mut self, k: TokenKind) -> R<Token> {
        self.unexpected(&format!("`{}`", k.text()))
    }

    #[inline]
    fn within<T>(&mut self, newlines: bool, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let save = self.cx;
        self.cx = Ctx { newlines, head: false };
        let r = f(self);
        self.cx = save;
        r
    }
    #[inline]
    fn in_head<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let save = self.cx;
        self.cx.head = true;
        let r = f(self);
        self.cx = save;
        r
    }
    #[inline]
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if self.depth >= MAX_DEPTH {
            let s = self.span();
            return self.err("E0016", s, format!("nested more than {MAX_DEPTH} levels deep"));
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    fn group_fills_slot(&self, newlines: bool) -> bool {
        let c = self.cur.close_index();
        let next = self.token_at(c + 1);
        match next.kind {
            Comma | Semi | Eof | GroupClose | GroupOpen => true,
            k if k.is_close() => true,
            k => newlines && next.nl && !continues_line(k),
        }
    }

    fn separated<T>(&mut self, close: TokenKind, newlines: bool, mut each: impl FnMut(&mut Self) -> R<T>, mut done: impl FnMut(&mut Self, T)) -> R<()> {
        let mut groups = 0;
        while !self.at(close) {
            if self.at(GroupOpen) && self.group_fills_slot(newlines) {
                self.bump();
                groups += 1;
                continue;
            }
            if groups > 0 && self.at(GroupClose) {
                self.bump();
                groups -= 1;
                self.eat(Comma);
                continue;
            }
            let at = self.i;
            match each(self) {
                Ok(x) => done(self, x),
                Err(()) if newlines && self.recover_in_list(at, close) => continue,
                Err(()) => return Err(()),
            }
            if self.eat(Comma) || self.at(close) || groups > 0 && self.at(GroupClose) || newlines && (self.eat(Semi) || self.cur.nl) || self.at(GroupOpen) {
                continue;
            }
            let _ = self.unexpected::<()>(&format!("`,` or `{}`", close.text()));
            if !newlines || !self.recover_in_list(at, close) {
                return Err(());
            }
        }
        Ok(())
    }
    #[cold]
    fn recover_in_list(&mut self, at: usize, close: TokenKind) -> bool {
        if self.i == at {
            self.bump();
        }
        self.sync_line();
        self.cx = Ctx { newlines: true, head: false };
        !self.at(Eof) && (self.at(close) || self.cur.nl)
    }
    #[inline]
    fn delimited<T>(&mut self, open: TokenKind, newlines: bool, each: impl FnMut(&mut Self) -> R<T>, done: impl FnMut(&mut Self, T)) -> R<()> {
        self.expect(open)?;
        let close = open.closer();
        self.within(newlines, |p| p.separated(close, newlines, each, done))?;
        self.expect(close)?;
        Ok(())
    }

    #[inline]
    fn ident(&mut self) -> R<Name> {
        let t = self.cur;
        if t.kind == Ident || matches!(t.kind, KwType | KwMacro) {
            self.bump();
            return Ok(Name { sym: t.sym(), span: t.span() });
        }
        self.unexpected("a name")
    }
    fn member_name(&mut self) -> R<Name> {
        let t = self.cur;
        if t.kind.is_keyword() || t.kind == Int {
            self.bump();
            return Ok(Name { sym: t.sym(), span: t.span() });
        }
        self.ident()
    }
    fn mode(&mut self) -> Mode {
        match self.cur.kind {
            KwMut => {
                self.bump();
                Mode::Mut
            }
            KwMove if !matches!(self.nth(1).kind, KwFn | LBrace | Pipe | PipePipe) => {
                self.bump();
                Mode::Move
            }
            _ => Mode::Read,
        }
    }

    fn sync_line(&mut self) {
        let mut i = self.i;
        while i < self.end {
            let t = self.toks[i];
            if t.nl && i > self.i || t.kind.is_close() {
                break;
            }
            i = if t.kind.is_open() { (t.close_index()).saturating_add(1) } else { i + 1 };
        }
        self.seek(i);
    }
}

pub fn continues_line(k: TokenKind) -> bool {
    match k {
        Dot | Question | KwElse | KwCatch | KwIs | KwImplies | KwAs | Comma => true,
        Pipe | Minus => false,
        k => expr::binary(k).is_some(),
    }
}
