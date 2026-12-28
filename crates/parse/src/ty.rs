use super::*;

pub(crate) fn is_type_name(s: Symbol) -> bool {
    s.as_str().as_bytes().first().is_some_and(|c| c.is_ascii_uppercase())
}

impl Parser<'_> {
    pub fn ty(&mut self) -> R<TyId> {
        self.nested(Self::ty_unguarded)
    }
    fn ty_unguarded(&mut self) -> R<TyId> {
        let s = self.span();
        let start = self.i;
        let mut kind = self.ty_kind()?;
        while self.at(LBracket) && !self.cur.ws && !self.cur.nl {
            self.bracketed_type(start)?;
        }
        while self.at(Question) && !self.line_break() {
            let inner = self.typed(kind, s, start);
            self.bump();
            kind = TyKind::Option(inner);
        }
        Ok(self.typed(kind, s, start))
    }
    #[inline(always)]
    fn typed(&mut self, kind: TyKind, s: Span, start: usize) -> TyId {
        let span = self.spanning(s);
        let ty = self.ast.tys.push(Ty { kind, span });
        if self.places.is_some() {
            self.place(start, |p, range| p.tys.push((ty, range)));
        }
        ty
    }
    fn ty_kind(&mut self) -> R<TyKind> {
        Ok(match self.peek() {
            Ident if self.cur.val == sym::UNDERSCORE.0 => {
                self.bump();
                TyKind::Infer
            }
            Ident if (self.cur.val == word::ONCE.0 || self.cur.val == word::STATIC.0) && self.nth(1).kind == KwFn => self.fn_ty()?,
            Ident if self.cur.val == word::VIEW.0 && matches!(self.nth(1).kind, Ident | LBracket | LParen | GroupOpen) => {
                self.bump();
                let (s, start) = (self.span(), self.i);
                let kind = self.ty_kind()?;
                TyKind::View(self.typed(kind, s, start))
            }
            Ident if self.cur.val == word::ANY.0 && self.nth(1).kind == Ident => {
                self.bump();
                TyKind::Any(self.bounds()?)
            }
            Ident if self.cur.val == word::SHARED.0 && self.nth(1).kind == Ident => {
                self.bump();
                let (s, start) = (self.span(), self.i);
                let kind = self.ty_kind()?;
                TyKind::Shared(self.typed(kind, s, start))
            }
            Ident if self.cur.val == sym::FOREIGN.0 && self.nth(1).kind == KwFn => self.foreign_fn_ty()?,
            Ident if self.nth(1).kind == Bang && self.macro_ahead() => {
                let path = self.path(false)?;
                self.bump();
                TyKind::MacroCall { path, tokens: self.token_block()? }
            }
            Ident => {
                let path = self.path(true)?;
                if path.segs.len() == 0 { TyKind::Error } else { TyKind::Path(path) }
            }
            LBracket => {
                self.bump();
                if self.at(RBracket) {
                    self.empty_bracket_type()?;
                    return Ok(TyKind::Infer);
                }
                let k = self.within(false, |p| {
                    let el = p.ty()?;
                    Ok(if p.eat(Semi) { TyKind::Array(el, p.expr()?) } else { TyKind::Slice(el) })
                })?;
                self.expect(RBracket)?;
                k
            }
            LParen => {
                let from = self.tys.len();
                self.delimited(LParen, false, |p| p.ty(), |p, t| p.tys.push(t))?;
                if self.tys.len() == from + 1 && self.toks[self.i - 2].kind != Comma {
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
            Amp | Star => {
                let t = self.reference_type(None)?;
                self.ast.tys[t].kind
            }
            Question => self.prefixed_option()?,
            KwImpl => self.abstract_type()?,
            GroupOpen => {
                self.bump();
                let t = self.within(false, |p| p.ty())?;
                self.expect(GroupClose)?;
                self.ast.tys[t].kind
            }
            _ => return self.unexpected("a type"),
        })
    }
    pub(crate) fn fn_ty(&mut self) -> R<TyKind> {
        let kind = if self.eat(KwMove) {
            FnTyKind::Owned
        } else if self.eat_word(word::ONCE) {
            FnTyKind::Once
        } else if self.eat_word(word::STATIC) {
            FnTyKind::Address
        } else {
            FnTyKind::Many
        };
        self.expect(KwFn)?;
        let mut ps = vec![];
        self.delimited(LParen, false, |p| {
            let mut mode = p.mode();
            let mut name = Name { sym: sym::EMPTY, span: p.span() };
            if p.at(Ident) && p.nth(1).kind == Colon {
                name = p.ident()?;
                p.bump();
                if mode == Mode::Read {
                    mode = p.mode();
                }
            }
            Ok(FnTyParam { name, mode, ty: p.ty()?, from: p.from_clause()? })
        }, |_, t| ps.push(t))?;
        let params = self.ast.fn_ty_params.extend(ps);
        let ret = if self.eat(Arrow) { self.ty()? } else { TyId::NONE };
        let from = if ret.is_some() { self.from_clause()? } else { List::EMPTY };
        let (mut needs, mut fails, mut fails_from) = (List::EMPTY, List::EMPTY, List::EMPTY);
        while !self.line_break() {
            if self.eat(KwNeeds) {
                needs = self.services()?;
            } else if self.eat(KwFails) {
                fails = self.ty_seq()?;
                fails_from = self.from_clause()?;
            } else {
                break;
            }
        }
        let like = if kind == FnTyKind::Address && !self.line_break() && self.at_word(word::LIKE) && self.nth(1).kind == Ident {
            self.bump();
            Some(self.path(true)?)
        } else {
            None
        };
        Ok(TyKind::Fn { kind, params, ret, from, needs, fails, fails_from, like })
    }
    pub fn from_clause(&mut self) -> R<List<Name>> {
        if !self.at_word(word::COMES_FROM) || !matches!(self.nth(1).kind, Ident | LParen) {
            return Ok(List::EMPTY);
        }
        self.bump();
        let mut names = vec![];
        if self.at(LParen) {
            if self.nth(1).kind == RParen {
                let open = self.bump().span();
                let span = open.to(self.bump().span());
                return Ok(self.ast.idents.extend([Name { sym: sym::EMPTY, span }]));
            }
            self.delimited(LParen, false, |p| p.ident(), |_, name| names.push(name))?;
        } else {
            names.push(self.ident()?);
        }
        Ok(self.ast.idents.extend(names))
    }
    pub(crate) fn services(&mut self) -> R<List<TyId>> {
        if matches!((self.peek(), self.nth(1).kind), (LParen, Ident) | (LBracket, Ident)) { self.services_in_brackets() } else { self.ty_seq() }
    }
    pub(crate) fn ty_seq(&mut self) -> R<List<TyId>> {
        let from = self.tys.len();
        loop {
            let t = self.ty()?;
            self.tys.push(t);
            let next = self.nth(1).kind;
            if matches!(self.peek(), Plus | Pipe | AmpAmp | Amp) && !self.cur.nl {
                self.clause_separator();
                continue;
            }
            if !self.at(Comma) || matches!(next, KwMut | KwMove) || next == Ident && self.nth(2).kind == Colon {
                break;
            }
            self.bump();
        }
        Ok(self.ast.ty_lists.commit(&mut self.tys, from))
    }
    pub(crate) fn bounds(&mut self) -> R<List<TyId>> {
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

    #[inline]
    pub fn path(&mut self, ty: bool) -> R<Path> {
        let t = self.cur;
        let next = self.nth(1).kind;
        if t.kind == Ident && next != Lt && (!ty || next != Dot && next != Colon && (next != Ident || self.nth(1).nl)) {
            self.bump();
            let start = self.ast.segs.raw.len() as u32;
            self.ast.segs.raw.push(PathSeg { name: Name { sym: t.sym(), span: t.span() }, args: List::EMPTY });
            return Ok(Path { segs: List::new(start, 1), span: t.span() });
        }
        self.long_path(ty)
    }
    fn long_path(&mut self, ty: bool) -> R<Path> {
        let s = self.span();
        let from = self.segs.len();
        loop {
            let name = self.ident()?;
            let generic = self.at(Lt) && if ty { is_type_name(name.sym) || name.sym == sym::PTR } else { self.generic_args_ahead() };
            if ty && self.at(Ident) && !self.cur.nl && name.sym.as_str() == "dyn" {
                self.segs.truncate(from);
                self.seek(self.i - 1);
                self.abstract_type()?;
                return Ok(Path { segs: List::EMPTY, span: s });
            }
            let mut args = if generic { self.generic_args()? } else { List::EMPTY };
            if ty && self.at_colons() {
                self.colons();
                if self.at(Lt) {
                    args = self.generic_args()?;
                }
                self.segs.push(PathSeg { name, args });
                if self.at(Ident) {
                    continue;
                }
                break;
            }
            self.segs.push(PathSeg { name, args });
            if !ty || !self.at(Dot) || self.nth(1).kind != Ident {
                break;
            }
            self.bump();
        }
        let segs = self.ast.segs.commit(&mut self.segs, from);
        Ok(Path { segs, span: self.spanning(s) })
    }
    pub(crate) fn generic_args_ahead(&self) -> bool {
        let mut j = self.i;
        let mut depth = 0i32;
        let mut bounds = false;
        while j < self.end {
            let t = self.toks[j];
            let starts = matches!(t.kind, Ident | Int | KwTrue | KwFalse | KwFn | LParen | LBracket | LBrace);
            let ended = j > self.i && matches!(self.toks[j - 1].kind, Ident | Int | KwTrue | KwFalse | Question | Gt | Shr | RParen | RBracket | RBrace);
            if t.nl && self.cx.newlines && starts && ended {
                return false;
            }
            match t.kind {
                Lt => depth += 1,
                Gt => depth -= 1,
                Shr => depth -= 2,
                Ident if t.val == word::ANY.0 => bounds = true,
                Eq | Plus if bounds => {}
                LBracket | LParen | GroupOpen => j = t.close_index(),
                LBrace if matches!(self.toks[j - 1].kind, Lt | Comma) => j = t.close_index(),
                Ident | Comma | Dot | Question | Int | KwTrue | KwFalse | KwFn | KwMut | KwMove | Arrow | KwNeeds | KwFails => {}
                _ => return false,
            }
            if depth <= 0 {
                let n = self.token_at(j.saturating_add(1));
                let ends_here = matches!(n.kind, Comma | RParen | RBracket | RBrace) || n.nl && self.cx.newlines && !matches!(n.kind, LParen | LBrace);
                return depth == 0 && (n.kind == Dot || ends_here || matches!(n.kind, LParen | LBrace) && !(n.nl && self.cx.newlines));
            }
            j = j.saturating_add(1);
        }
        false
    }
    pub(crate) fn generic_args(&mut self) -> R<List<GenericArg>> {
        self.expect(Lt)?;
        let from = self.gargs.len();
        self.within(false, |p| {
            while !p.at_gt() {
                if p.at(Label) {
                    p.lifetime();
                    continue;
                }
                let a = match p.peek() {
                    Int | LBrace | KwTrue | KwFalse => {
                        let start = p.i;
                        let value = p.primary()?;
                        if p.places.is_some() {
                            p.place(start, |p, range| p.consts.push((value, range)));
                        }
                        GenericArg::Const(value)
                    }
                    Ident if p.nth(1).kind == Eq => {
                        let name = p.ident()?;
                        p.bump();
                        GenericArg::Is(name, p.ty()?)
                    }
                    _ => GenericArg::Ty(p.ty()?),
                };
                if !matches!(a, GenericArg::Is(..)) && matches!(p.gargs[from..].last(), Some(GenericArg::Is(..))) {
                    p.report(Diag::error("E0011", p.prev, "the arguments of a trait come before what its associated types are: `Bag<u8, Item = usize>`"));
                }
                p.gargs.push(a);
                if !p.eat(Comma) && !p.at_gt() {
                    return p.unexpected("`,` or `>`");
                }
            }
            Ok(())
        })?;
        self.eat_gt();
        Ok(self.ast.generic_args.commit(&mut self.gargs, from))
    }
    pub(crate) fn at_gt(&self) -> bool {
        matches!(self.peek(), Gt | Shr | Ge | ShrEq | ShrW)
    }
    pub(crate) fn eat_gt(&mut self) {
        let t = self.cur;
        let rest = match t.kind {
            Shr => Gt,
            Ge => Eq,
            ShrEq => Ge,
            ShrW => {
                self.report(Diag::error("E0011", t.span(), "write `> >%` with a space here"));
                Gt
            }
            _ => {
                self.bump();
                return;
            }
        };
        if self.places.is_some() {
            self.place(self.i, |p, range| p.halved.push(range.start));
        }
        self.prev = Span::new(t.lo, t.lo + 1);
        self.cur = Token { kind: rest, lo: if t.span().is_made() { t.lo } else { t.lo + 1 }, nl: false, ws: false, ..t };
    }
}
