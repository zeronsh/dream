use dream_ast::TokenKind::*;
use dream_ast::*;
use dream_base::sym;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Role {
    #[default]
    Plain,
    Prefix,
    AngleOpen,
    AngleClose,
    PipeOpen,
    PipeClose,
    Word,
    ImplClose,
    Quoted,
}

pub struct Roles<'a> {
    toks: &'a [Token],
    of: Vec<Role>,
}

pub fn ends_operand(k: TokenKind) -> bool {
    matches!(k, Ident | Int | Float | Str | StrTail | ByteStr | Char | Byte | KwTrue | KwFalse | RParen | RBracket | RBrace | Question)
}

pub fn keyword_as_name(toks: &[Token], i: usize) -> bool {
    i > 0 && toks[i].kind.is_keyword() && matches!(toks[i - 1].kind, Dot | KwFn)
}

impl<'a> Roles<'a> {
    pub fn of(ast: &'a Ast) -> Vec<Role> {
        let mut r = Roles { toks: &ast.tokens, of: vec![Role::Plain; ast.tokens.len()] };
        r.prefixes();
        for s in &ast.segs.raw {
            if !s.args.is_empty() {
                r.angles_after(s.name);
            }
        }
        for e in &ast.exprs.raw {
            match e.kind {
                ExprKind::Method { name, targs, .. } if !targs.is_empty() => r.angles_after(name),
                ExprKind::Closure { .. } => {
                    let at = r.index(e.span.lo);
                    r.pipes(at);
                }
                ExprKind::Quote(range) => r.of[range.range()].fill(Role::Quoted),
                _ => {}
            }
        }
        for p in &ast.pats.raw {
            if let PatKind::Bind { name, sub, .. } = p.kind
                && sub.is_some()
            {
                let at = r.index(name.span.lo) + 1;
                r.of[at] = Role::Word;
            }
        }
        for t in &ast.tys.raw {
            if let TyKind::View(_) = t.kind {
                let at = r.index(t.span.lo);
                r.of[at] = Role::Word;
            }
        }
        for s in &ast.stmts.raw {
            if let StmtKind::Expect(_) = s.kind {
                let at = r.index(s.span.lo);
                r.of[at] = Role::Word;
            }
        }
        for i in &ast.items.raw {
            match i.kind {
                ItemKind::Impl { .. } => {
                    let from = i.tokens.start as usize;
                    if let Some(k) = r.toks[from..i.tokens.end as usize].iter().position(|t| t.kind == KwImpl) {
                        let close = r.angles(from + k + 1);
                        if r.of[close] == Role::AngleClose {
                            r.of[close] = Role::ImplClose;
                        }
                    }
                }
                _ => r.angles_after(i.name),
            }
        }
        r.of
    }
    fn index(&self, lo: u32) -> usize {
        self.toks.partition_point(|t| t.lo < lo).min(self.toks.len() - 1)
    }
    fn prefixes(&mut self) {
        for i in 0..self.toks.len() {
            let t = self.toks[i];
            let after_name = || i > 0 && (ends_operand(self.toks[i - 1].kind) || keyword_as_name(self.toks, i - 1));
            let prefix = match t.kind {
                Minus => !after_name() || t.nl && !self.toks[i + 1].ws,
                Bang => t.nl || t.ws || !after_name(),
                Tilde => true,
                _ => false,
            };
            if prefix {
                self.of[i] = Role::Prefix;
            }
        }
    }
    fn angles_after(&mut self, name: dream_ast::Ident) {
        if name.sym != sym::EMPTY {
            self.angles(self.index(name.span.lo) + 1);
        }
    }
    fn angles(&mut self, open: usize) -> usize {
        if self.toks[open].kind != Lt {
            return open;
        }
        let mut depth = 0;
        let mut i = open;
        while i < self.toks.len() {
            let t = self.toks[i];
            match t.kind {
                Lt => {
                    depth += 1;
                    self.of[i] = Role::AngleOpen;
                }
                Gt | Ge | Shr | ShrEq => {
                    depth -= if matches!(t.kind, Gt | Ge) { 1 } else { 2 };
                    self.of[i] = Role::AngleClose;
                }
                Eof => return i,
                k if k.is_open() => i = t.close_index(),
                _ => {}
            }
            if depth <= 0 {
                return i;
            }
            i += 1;
        }
        open
    }
    fn pipes(&mut self, from: usize) {
        let mut i = from;
        while matches!(self.toks[i].kind, KwMove | Ident) {
            i += 1;
        }
        if self.toks[i].kind == PipePipe {
            self.of[i] = Role::PipeClose;
        }
        if self.toks[i].kind != Pipe {
            return;
        }
        self.of[i] = Role::PipeOpen;
        i += 1;
        while !matches!(self.toks[i].kind, Pipe | Eof) {
            i = if self.toks[i].kind.is_open() { self.toks[i].close_index() } else { i } + 1;
        }
        self.of[i] = Role::PipeClose;
    }
}
