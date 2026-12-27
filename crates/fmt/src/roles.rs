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
    TightBrace,
    InnerClause,
    Quoted,
    Machine,
}

pub struct Tokens<'a> {
    pub all: &'a [Token],
    near: usize,
}

impl<'a> Tokens<'a> {
    pub fn new(all: &'a [Token]) -> Tokens<'a> {
        Tokens { all, near: 0 }
    }
    pub fn from(&mut self, lo: u32) -> usize {
        let all = self.all;
        let (mut low, mut high, mut step) = (self.near, self.near, 1);
        if all[low].lo < lo {
            while high < all.len() && all[high].lo < lo {
                low = high;
                high += step;
                step *= 2;
            }
        } else {
            while low > 0 && all[low].lo >= lo {
                high = low;
                low = low.saturating_sub(step);
                step *= 2;
            }
        }
        let high = high.min(all.len());
        self.near = (low + all[low..high].partition_point(|t| t.lo < lo)).min(all.len() - 1);
        self.near
    }
}

pub fn ends_operand(k: TokenKind) -> bool {
    matches!(k, Ident | Int | Float | Str | StrTail | ByteStr | Char | Byte | KwTrue | KwFalse | RParen | RBracket | RBrace | Question)
}

pub fn keyword_as_name(toks: &[Token], i: usize) -> bool {
    i > 0 && toks[i].kind.is_keyword() && matches!(toks[i - 1].kind, Dot | KwFn)
}

pub fn is_machine(f: &FnDecl) -> bool {
    f.body.is_none() && !f.body_tokens.is_empty()
}

pub struct Roles<'a> {
    toks: Tokens<'a>,
    of: Vec<Role>,
}

impl<'a> Roles<'a> {
    pub fn of(ast: &'a Ast) -> Vec<Role> {
        let mut r = Roles { toks: Tokens::new(&ast.tokens), of: vec![Role::Plain; ast.tokens.len()] };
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
                    let at = r.toks.from(e.span.lo);
                    r.pipes(at);
                }
                ExprKind::Binary(BinOp::Sub, _, right) => {
                    let at = r.toks.from(ast.exprs[right].span.lo);
                    if at > 0 && r.toks.all[at - 1].kind == Minus {
                        r.of[at - 1] = Role::Plain;
                    }
                }
                ExprKind::Quote(range) => r.of[range.range()].fill(Role::Quoted),
                _ => {}
            }
        }
        for p in &ast.pats.raw {
            if let PatKind::Bind { name, sub, .. } = p.kind
                && sub.is_some()
            {
                let at = r.toks.from(name.span.lo) + 1;
                r.of[at] = Role::Word;
            }
        }
        for t in &ast.tys.raw {
            match t.kind {
                TyKind::View(_) | TyKind::Any(_) | TyKind::Shared(_) => r.set(t.span.lo, Role::Word),
                TyKind::Fn { needs, fails, .. } => {
                    for first in [needs, fails].iter().filter_map(|l| ast.ty_lists[*l].first()) {
                        let at = r.toks.from(ast.tys[*first].span.lo) - 1;
                        r.of[at] = Role::InnerClause;
                    }
                }
                _ => {}
            }
        }
        for from in ast.origins(0, 0, [0; 4]) {
            let word = r.toks.from(ast.idents[from][0].span.lo) - 1;
            r.of[word - (r.toks.all[word].kind == LParen) as usize] = Role::Word;
        }
        for s in &ast.stmts.raw {
            if let StmtKind::Expect(_) = s.kind {
                r.set(s.span.lo, Role::Word);
            }
        }
        for u in &ast.uses.raw {
            r.import(ast, u);
        }
        for i in &ast.items.raw {
            match i.kind {
                ItemKind::Impl { .. } => {
                    let from = i.tokens.start as usize;
                    if let Some(k) = r.toks.all[from..i.tokens.end as usize].iter().position(|t| t.kind == KwImpl) {
                        let close = r.angles(from + k + 1);
                        if r.of[close] == Role::AngleClose {
                            r.of[close] = Role::ImplClose;
                        }
                    }
                }
                ItemKind::Use(tree) => r.import(ast, &tree),
                ItemKind::Fn(f) if is_machine(&f) => {
                    r.angles_after(i.name);
                    let body = f.body_tokens.range();
                    r.of[body.start + 1..body.end - 1].fill(Role::Machine);
                }
                _ => r.angles_after(i.name),
            }
        }
        r.of
    }
    fn set(&mut self, lo: u32, role: Role) {
        let at = self.toks.from(lo);
        self.of[at] = role;
    }
    fn import(&mut self, ast: &Ast, tree: &UseTree) {
        if let (true, Some(last)) = (tree.braced, ast.idents[tree.path].last()) {
            let open = self.toks.from(last.span.hi) + 1;
            if self.toks.all[open].kind == LBrace {
                self.of[open] = Role::TightBrace;
                self.of[self.toks.all[open].close_index().min(self.toks.all.len() - 1)] = Role::TightBrace;
            }
        }
    }
    fn prefixes(&mut self) {
        let toks = self.toks.all;
        for (i, t) in toks.iter().enumerate() {
            let after_name = || i > 0 && (ends_operand(toks[i - 1].kind) || keyword_as_name(toks, i - 1));
            let prefix = match t.kind {
                Minus => !after_name() || t.nl && !toks[i + 1].ws,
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
            let at = self.toks.from(name.span.lo) + 1;
            self.angles(at);
        }
    }
    fn angles(&mut self, open: usize) -> usize {
        let toks = self.toks.all;
        if toks.get(open).is_none_or(|t| t.kind != Lt) {
            return open.min(toks.len() - 1);
        }
        let mut depth = 0;
        let mut i = open;
        while i < toks.len() {
            let t = toks[i];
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
        let toks = self.toks.all;
        let mut i = from;
        while matches!(toks[i].kind, KwMove | Ident) {
            i += 1;
        }
        if toks[i].kind == PipePipe {
            self.of[i] = Role::PipeClose;
        }
        if toks[i].kind != Pipe {
            return;
        }
        self.of[i] = Role::PipeOpen;
        i += 1;
        while !matches!(toks[i].kind, Pipe | Eof) {
            i = if toks[i].kind.is_open() { toks[i].close_index().min(toks.len() - 2) } else { i } + 1;
        }
        self.of[i] = Role::PipeClose;
    }
}

fn in_assembly(toks: &[Token], i: usize) -> bool {
    let (p, t) = (toks[i - 1], toks[i]);
    match (p.kind, t.kind) {
        (Comma, Colon) | (Int, Ident) | (Colon, _) => t.ws,
        (_, Comma | RBracket | RParen | RBrace | Colon | Bang | Dot) | (LBracket | LParen | LBrace | Dot | Hash, _) => false,
        (Minus, _) => !matches!(toks[i - 2].kind, Hash | LBracket | Comma),
        _ => true,
    }
}

pub fn spaced(toks: &[Token], roles: &[Role], i: usize) -> bool {
    let (p, t) = (toks[i - 1], toks[i]);
    let (was, role) = (roles[i - 1], roles[i]);
    if was == Role::Quoted || role == Role::Quoted {
        return t.ws;
    }
    if role == Role::Machine {
        return was != Role::Machine || in_assembly(toks, i);
    }
    if matches!(p.kind, StrHead | StrMid) || matches!(t.kind, StrMid | StrTail | FmtSpec) || was == Role::TightBrace && p.kind == LBrace || role == Role::TightBrace {
        return false;
    }
    let operand = (ends_operand(p.kind) || keyword_as_name(toks, i - 1) || was == Role::AngleClose && !matches!(p.kind, Ge | ShrEq)) && was != Role::Word;
    match t.kind {
        _ if role == Role::AngleOpen => return false,
        Pipe if role == Role::PipeClose && was == Role::PipeOpen => return true,
        Gt | Ge | Shr | ShrEq if role == Role::AngleClose && p.kind == Gt => return t.ws || t.nl,
        _ if matches!(role, Role::AngleClose | Role::ImplClose | Role::PipeClose) && t.kind != PipePipe => return false,
        Comma | Semi | RParen | RBracket | Question | Colon => return false,
        Dot if p.kind == Int && toks[i + 1].kind == Int && (i < 2 || toks[i - 2].kind != Dot) => return true,
        Dot | DotDot | DotDotEq if operand => return false,
        Bang if role == Role::Plain => return false,
        RBrace => return p.kind != LBrace,
        LParen if operand && p.kind != RBrace => return false,
        LParen if matches!(p.kind, KwFn | KwType | KwMacro) => return false,
        LBracket if operand && p.kind != RBrace => return false,
        _ => {}
    }
    match p.kind {
        At => was == Role::Word,
        LParen | LBracket | Dot | Dollar => false,
        DotDot | DotDotEq => t.kind.is_keyword() || matches!(t.kind, FatArrow | Eq | LBrace),
        Minus if was == Role::Prefix && matches!(t.kind, Pipe | PipePipe) => true,
        _ => !matches!(was, Role::Prefix | Role::AngleOpen | Role::PipeOpen),
    }
}
