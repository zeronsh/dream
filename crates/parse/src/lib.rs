mod asm;
mod bits;
mod c;
pub mod comments;
pub mod dump;
mod expr;
mod foreign;
pub mod glance;
mod item;
pub mod lexer;
pub mod packed;
mod pattern;
mod pieces;
mod scan;
#[cfg(test)]
mod tests;
mod ty;
pub mod word;

use dream_ast::*;
use dream_base::alloc::apart;
use dream_base::written::base_name;
use dream_base::{Diag, FileId, List, SourceFile, Span, Symbol, sym};
use std::cell::Cell;
use token::TokenKind::{self, *};

pub use expr::binding_strength;
pub use c::{OF_THE_PAGE, is_of_the_page};
pub use item::is_of_c;

fn says(name: Symbol, word: Symbol) -> bool {
    name == word || base_name(name) == word.as_str()
}

pub fn forget_the_recent() {
    scan::Cache::forget();
}

pub fn parse_file(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    match pieces::parse(id, &file.text, file.base, pieces::worth_making(file.text.len())) {
        Some(ast) => (ast, vec![]),
        None => parse_with(id, file, false),
    }
}

pub fn parse_in_pieces(id: FileId, file: &SourceFile, pieces: usize) -> Option<Ast> {
    pieces::parse(id, &file.text, file.base, pieces)
}

pub fn parse_as_written(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    parse_text(id, &file.text, file.base, Manner::AsWritten)
}

pub fn parse_whole(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    parse_with(id, file, false)
}

pub fn parse_again(file: FileId, text: &str, base: u32) -> Ast {
    parse_text(file, text, base, Manner::Whole).0
}

pub fn parse_lazily(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    parse_with(id, file, true)
}

fn parse_with(id: FileId, file: &SourceFile, lazy: bool) -> (Ast, Vec<Diag>) {
    parse_text(id, &file.text, file.base, if lazy { Manner::Lazy } else { Manner::Whole })
}

pub fn parse_lexed(id: FileId, lexed: lexer::Lexed, manner: Manner) -> (Ast, Vec<Diag>) {
    parse_tokens(id, lexed, manner, ("", 0))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Manner {
    Whole,
    Lazy,
    AsWritten,
}

const LARGE: usize = 1 << 17;
const USUAL: usize = 1 << 14;
thread_local!(static DRAFT: Cell<Option<Box<Ast>>> = const { Cell::new(None) });

pub fn parse_folded(id: FileId, file: &SourceFile) -> (Ast, Vec<Diag>) {
    let text = file.text.read_once();
    let parsed = parse_in_draft(id, &text, file.base, Manner::Whole, Ast::take_folded);
    if lexer::most_tokens(&text) > USUAL {
        DRAFT.take();
    }
    parsed
}

fn parse_text(id: FileId, text: &str, base: u32, manner: Manner) -> (Ast, Vec<Diag>) {
    if lexer::most_tokens(text) > LARGE {
        return parse_tokens(id, lexer::lex(text, base), manner, (text, base));
    }
    parse_in_draft(id, text, base, manner, Ast::take_all)
}

fn parse_in_draft(id: FileId, text: &str, base: u32, manner: Manner, take: impl Fn(&mut Ast) -> Ast) -> (Ast, Vec<Diag>) {
    let most = lexer::most_tokens(text);
    let mut draft = DRAFT.take().unwrap_or_else(|| apart(new_draft));
    let mut tokens = std::mem::take(&mut *draft.tokens);
    if tokens.capacity() < most {
        apart(|| tokens.reserve(most));
    }
    let diags = parse_into(&mut draft, id, lexer::lex_into(tokens, text, base), manner, (text, base));
    let ast = take(&mut draft);
    DRAFT.set(Some(draft));
    (ast, diags)
}

fn new_draft() -> Box<Ast> {
    let mut draft = Box::new(Ast { tokens: Vec::with_capacity(2 * USUAL).into(), ..Default::default() });
    make_room(&mut draft, USUAL);
    draft
}

fn make_room(ast: &mut Ast, tokens: usize) {
    ast.exprs.raw.reserve(tokens * 5 / 8);
    ast.segs.raw.reserve(tokens / 4);
    ast.args.raw.reserve(tokens / 12);
    ast.stmts.raw.reserve(tokens / 24);
    ast.pats.raw.reserve(tokens / 28);
    ast.tys.raw.reserve(tokens / 20);
    ast.items.raw.reserve(tokens / 64);
    ast.params.raw.reserve(tokens / 64);
    ast.interp.raw.reserve(tokens / 64);
    ast.idents.raw.reserve(tokens / 64);
}

fn parse_tokens(id: FileId, lexed: lexer::Lexed, manner: Manner, source: (&str, u32)) -> (Ast, Vec<Diag>) {
    let mut ast = Ast::default();
    make_room(&mut ast, if manner == Manner::Lazy { lexed.tokens.len() / 8 } else { lexed.tokens.len() });
    let diags = parse_into(&mut ast, id, lexed, manner, source);
    (ast, diags)
}

fn parse_into(ast: &mut Ast, id: FileId, lexed: lexer::Lexed, manner: Manner, source: (&str, u32)) -> Vec<Diag> {
    let lexer::Lexed { tokens, sites, mut diags, damaged, strays, resumes } = lexed;
    let n = tokens.len();
    (ast.file, ast.damaged, ast.strays, ast.sites) = (FileIdOpt(id), damaged, strays, sites);
    let mut p = Parser::new(ast, &tokens, TokenRange { start: 0, end: n as u32 - 1 });
    p.source = source;
    p.lazy = manner == Manner::Lazy && diags.is_empty();
    p.as_written = manner == Manner::AsWritten;
    let root = p.file_items(resumes);
    let end = tokens.last().map_or(u32::MAX, |t| t.lo);
    diags.extend(p.diags.drain(..).filter(|d| damaged.is_none() || d.span.lo < damaged.lo || d.span.lo >= damaged.hi && d.span.lo < end));
    ast.root = root;
    ast.written = n;
    *ast.tokens = tokens;
    diags
}

pub const MARKS: [dream_base::Symbol; 2] = [sym::TRUSTED, sym::SMALL];

pub fn marks(text: &str) -> [bool; MARKS.len()] {
    past_marks(text).0
}

pub(crate) fn past_marks(text: &str) -> ([bool; MARKS.len()], &str) {
    fn past_blanks(text: &str) -> &str {
        let mut rest = text.trim_start();
        while let Some(comment) = rest.strip_prefix("//") {
            rest = comment.split_once('\n').map_or("", |c| c.1).trim_start();
        }
        rest
    }
    let mut left = text;
    let found = MARKS.map(|mark| {
        let after = past_blanks(left).strip_prefix('@').and_then(|rest| past_blanks(rest).strip_prefix(mark.as_str()));
        let after = after.filter(|after| !after.starts_with(|c: char| c == '_' || c.is_alphanumeric()));
        left = after.unwrap_or(left);
        after.is_some()
    });
    (found, left)
}

pub struct Body {
    pub ast: Ast,
    pub root: ExprId,
    pub diags: Vec<Diag>,
}

pub fn is_unparsed(item: &Item) -> bool {
    match item.kind {
        ItemKind::Fn(f) => f.body.is_none() && !f.body_tokens.is_empty(),
        ItemKind::Test { body, .. } => body.is_none(),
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
        ItemKind::Test { body, .. } => *body = root,
        _ => {}
    }
    diags
}

pub fn parse_block_as_written(ast: &mut Ast, tokens: &[Token], range: TokenRange) -> Option<ExprId> {
    let mut p = Parser::new(ast, tokens, range);
    p.as_written = true;
    let root = p.block().ok()?;
    (p.diags.is_empty() && p.at_end()).then_some(root)
}

pub fn parse_fragment<T>(ast: &mut Ast, toks: &[Token], position: Option<u32>, site: Span, f: impl FnOnce(&mut Parser) -> T) -> (T, Vec<Diag>) {
    let range = ast.append_made(toks, position);
    let tokens = std::mem::take(&mut ast.tokens);
    let mut p = Parser::new(ast, &tokens, range);
    if toks.is_empty() {
        (p.eof.lo, p.eof.hi) = (site.lo, site.hi);
        (p.cur, p.prev) = (p.eof, site);
    }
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
const MAX_LINKS: u32 = 4000;
const MAX_ELSE_IF: u32 = 4096;
const CLOSING: &str = "`}` closing the interpolation";

#[derive(Default)]
pub struct Places {
    pub tys: Vec<(TyId, TokenRange)>,
    pub consts: Vec<(ExprId, TokenRange)>,
    pub halved: Vec<u32>,
}
pub struct Parser<'a> {
    pub ast: &'a mut Ast,
    pub places: Option<Box<Places>>,
    pub diags: Vec<Diag>,
    toks: &'a [Token],
    cur: Token,
    prev: Span,
    i: usize,
    end: usize,
    eof: Token,
    cx: Ctx,
    lazy: bool,
    as_written: bool,
    in_law: bool,
    site: usize,
    depth: u32,
    links: u32,
    last_error: Option<u32>,
    item_start: usize,
    mentioned: dream_base::FxHashSet<(usize, String)>,
    last_line: std::cell::Cell<(usize, usize)>,
    source: (&'a str, u32),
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
    kept: [usize; 10],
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
            places: None,
            diags: vec![],
            toks,
            cur: if start < end { toks[start] } else { eof },
            prev: if start > 0 { toks[start - 1].span() } else { at },
            i: start,
            end,
            eof,
            cx: Ctx { newlines: true, head: false },
            in_law: false,
            lazy: false,
            as_written: false,
            site: 0,
            depth: 0,
            links: 0,
            last_error: None,
            item_start: start,
            mentioned: Default::default(),
            last_line: Default::default(),
            source: ("", 0),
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
            kept: [0; 10],
        }
    }
    pub fn position(&self) -> usize {
        self.i
    }
    pub fn rest_of_a_token(&self) -> Option<TokenKind> {
        (self.i < self.end && self.cur.kind != self.toks[self.i].kind).then_some(self.cur.kind)
    }
    #[cold]
    fn place(&mut self, start: usize, what: impl FnOnce(&mut Places, TokenRange)) {
        let range = TokenRange { start: start as u32, end: self.i as u32 };
        what(self.places.as_mut().unwrap(), range);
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
        s.to(self.prev)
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
        if self.last_error != Some(d.span.lo) {
            self.last_error = Some(d.span.lo);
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
            GroupOpen | GroupClose => "the edge of inserted code".into(),
            k if k.is_keyword() => format!("the keyword `{}`", k.text()),
            k => format!("`{}`", k.text()),
        }
    }
    #[cold]
    fn unexpected<T>(&mut self, wanted: &str) -> R<T> {
        let t = self.cur;
        let mut d = Diag::error("E0010", t.span(), format!("expected {wanted}, found {}", Self::describe(t)));
        if let Some(n) = Self::hint(t, matches!(wanted, "a name" | "a pattern")) {
            d = d.note(n);
        }
        if wanted == CLOSING {
            d = d.note("for the character `{` in a string write `\\{`, or a raw string `r\"..\"`");
        }
        self.report(d);
        Err(())
    }
    fn hint(t: Token, names: bool) -> Option<String> {
        Some(match t.kind {
            Unknown => "this character is not part of the language".into(),
            k if k.is_keyword() && names => format!("`{}` is a word of the language and cannot be used as a name", k.text()),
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

    #[inline]
    fn chained(&mut self, f: impl FnOnce(&mut Self) -> R<ExprId>) -> R<ExprId> {
        let around = std::mem::replace(&mut self.links, 0);
        let r = f(self);
        self.links = self.links.max(around);
        r
    }
    #[inline]
    fn link(&mut self) -> R<()> {
        self.links += 1;
        if self.links > MAX_LINKS {
            self.links = 0;
            let s = self.span();
            return self.err("E0016", s, format!("more than {MAX_LINKS} operators or calls in one expression; name a part of it with `let`"));
        }
        Ok(())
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
            if !newlines && self.cur.nl && self.i > at && matches!(self.peek(), Ident | Int | Float | Str | StrHead | ByteStr | Char | Byte | LParen | LBracket | KwTrue | KwFalse | KwIf | KwMatch | KwMut | KwMove) {
                self.report(Diag::error("E0010", self.prev, format!("a comma is missing after this line, before {}", Self::describe(self.cur))).insert_after(self.prev, ","));
                continue;
            }
            match self.stray(at) {
                Some(Ok(())) if self.eat(Comma) || self.at(close) || newlines && self.cur.nl => continue,
                Some(Err(())) => {}
                _ => _ = self.unexpected::<()>(&format!("`,` or `{}`", close.text())),
            }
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
