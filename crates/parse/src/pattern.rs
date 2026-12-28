use super::ty::is_type_name;
use super::*;

impl Parser<'_> {
    pub fn pattern(&mut self) -> R<PatId> {
        let s = self.span();
        let first = self.pattern_single()?;
        if !self.at(Pipe) {
            return Ok(first);
        }
        let from = self.pats.len();
        self.pats.push(first);
        while self.eat(Pipe) {
            let p = self.pattern_single()?;
            self.pats.push(p);
        }
        let l = self.ast.pat_lists.commit(&mut self.pats, from);
        Ok(self.mkp(PatKind::Or(l), s))
    }
    #[inline(always)]
    fn mkp(&mut self, kind: PatKind, s: Span) -> PatId {
        let span = self.spanning(s);
        self.ast.pats.push(Pat { kind, span })
    }
    pub(crate) fn pattern_single(&mut self) -> R<PatId> {
        self.nested(Self::pattern_unguarded)
    }
    fn pattern_unguarded(&mut self) -> R<PatId> {
        let t = self.tok();
        let s = t.span();
        let kind = match t.kind {
            Ident if t.sym() == sym::UNDERSCORE => {
                self.bump();
                PatKind::Wild
            }
            KwMut | KwMove => {
                self.bump();
                let name = self.ident()?;
                let sub = if !self.line_break() && self.eat(At) { self.pattern_single()? } else { PatId::NONE };
                PatKind::Bind { name, mode: if t.kind == KwMut { Mode::Mut } else { Mode::Move }, sub }
            }
            Ident | KwType | KwMacro if self.nth(1).kind != Dot && !is_type_name(t.sym()) && !self.macro_ahead() => {
                let name = self.ident()?;
                let sub = if !self.line_break() && self.eat(At) { self.pattern_single()? } else { PatId::NONE };
                PatKind::Bind { name, mode: Mode::Read, sub }
            }
            Ident if self.macro_ahead() => {
                let path = self.path(false)?;
                self.bump();
                PatKind::MacroCall { path, tokens: self.token_block()? }
            }
            Ident => {
                let path = self.path(true)?;
                match self.peek() {
                    LParen if !self.line_break() => {
                        let from = self.pats.len();
                        self.delimited(LParen, false, |p| p.pattern(), |p, x| p.pats.push(x))?;
                        PatKind::TupleVariant { path, pats: self.ast.pat_lists.commit(&mut self.pats, from) }
                    }
                    LBrace if !self.line_break() && !self.head_body_ahead() => self.record_pat(path)?,
                    DotDot | DotDotEq => {
                        let lo = self.ast.exprs.push(Expr { kind: ExprKind::Path(path), span: path.span });
                        self.range_pat(lo)?
                    }
                    _ => PatKind::Path(path),
                }
            }
            LParen => {
                let from = self.pats.len();
                self.delimited(LParen, false, |p| p.pattern(), |p, x| p.pats.push(x))?;
                if self.pats.len() == from + 1 && self.toks[self.i - 2].kind != Comma {
                    return Ok(self.pats.pop().unwrap());
                }
                PatKind::Tuple(self.ast.pat_lists.commit(&mut self.pats, from))
            }
            LBracket => self.sequence_pat(s)?,
            Int | Float | Char | Byte | Str | ByteStr | KwTrue | KwFalse | Minus => {
                let e = self.literal()?;
                if matches!(self.peek(), DotDot | DotDotEq) { self.range_pat(e)? } else { PatKind::Lit(e) }
            }
            StrHead => return self.err("E0017", s, "a pattern cannot interpolate; write a plain string or use a guard"),
            DotDot | DotDotEq => self.range_pat(ExprId::NONE)?,
            GroupOpen => {
                self.bump();
                let p = self.within(false, |p| p.pattern())?;
                self.expect(GroupClose)?;
                return Ok(p);
            }
            Amp | AmpAmp => return self.reference_pattern(),
            Label => return self.quoted_pattern(),
            _ => return self.unexpected("a pattern"),
        };
        Ok(self.mkp(kind, s))
    }
    fn record_pat(&mut self, path: Path) -> R<PatKind> {
        let mut fs = vec![];
        let mut rest = false;
        self.delimited(LBrace, true, |p| {
            if p.eat(DotDot) {
                rest = true;
                return Ok(None);
            }
            let mode = p.mode();
            let name = p.ident()?;
            let pat = if p.eat(Colon) { p.pattern()? } else { p.ast.pats.push(Pat { kind: PatKind::Bind { name, mode, sub: PatId::NONE }, span: name.span }) };
            Ok(Some(FieldPat { name, pat }))
        }, |_, f| fs.extend(f))?;
        Ok(PatKind::Record { path, fields: self.ast.field_pats.extend(fs), rest })
    }
    fn sequence_pat(&mut self, s: Span) -> R<PatKind> {
        let mut before = vec![];
        let mut after = vec![];
        let mut rest = None;
        let mut dup = false;
        self.delimited(LBracket, false, |p| {
            if p.eat(DotDot) {
                dup |= rest.is_some();
                rest = Some(if matches!(p.peek(), Ident | KwMut) { p.pattern_single()? } else { PatId::NONE });
            } else {
                let x = p.pattern()?;
                if rest.is_some() { after.push(x) } else { before.push(x) }
            }
            Ok(())
        }, |_, _| {})?;
        if dup {
            return self.err("E0015", s, "only one `..` is allowed in a sequence pattern");
        }
        Ok(PatKind::Seq { before: self.ast.pat_lists.extend(before), rest, after: self.ast.pat_lists.extend(after) })
    }
    fn head_body_ahead(&self) -> bool {
        if !self.cx.head {
            return false;
        }
        let (a, b) = (self.nth(1), self.nth(2));
        let field = matches!(a.kind, Ident) && matches!(b.kind, Colon | Comma | RBrace) || a.kind == DotDot || a.kind == KwMut;
        if !field {
            return true;
        }
        let next = self.token_at(self.tok().close_index().saturating_add(1));
        !(matches!(next.kind, LBrace | Pipe | AmpAmp | PipePipe | KwImplies | RParen | FatArrow | KwInvariant | KwDecreases | KwEnsures | KwRequires | KwNeeds | KwFails) || a.kind == DotDot)
    }
    fn literal(&mut self) -> R<ExprId> {
        let s = self.span();
        if self.eat(Minus) {
            let v = self.primary()?;
            return Ok(self.mk(ExprKind::Unary(UnOp::Neg, v), s));
        }
        self.primary()
    }
    fn range_pat(&mut self, lo: ExprId) -> R<PatKind> {
        let inclusive = self.bump().kind == DotDotEq;
        let hi = match self.peek() {
            Int | Float | Char | Byte | Minus => self.literal()?,
            Ident if !self.line_break() => {
                let path = self.path(true)?;
                self.ast.exprs.push(Expr { kind: ExprKind::Path(path), span: path.span })
            }
            _ => ExprId::NONE,
        };
        Ok(PatKind::Range { lo, hi, inclusive })
    }
}
