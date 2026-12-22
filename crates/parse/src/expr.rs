use super::*;

const PREC_IMPLIES: u8 = 1;
const PREC_COMPARE: u8 = 4;
const PREC_RANGE: u8 = 5;
const PREC_CAST: u8 = 12;

fn binary(k: TokenKind) -> Option<(BinOp, u8)> {
    use BinOp as B;
    Some(match k {
        KwImplies => (B::Implies, PREC_IMPLIES),
        PipePipe => (B::Or, 2),
        AmpAmp => (B::And, 3),
        EqEq => (B::Eq, PREC_COMPARE),
        Ne => (B::Ne, PREC_COMPARE),
        Lt => (B::Lt, PREC_COMPARE),
        Le => (B::Le, PREC_COMPARE),
        Gt => (B::Gt, PREC_COMPARE),
        Ge => (B::Ge, PREC_COMPARE),
        Pipe => (B::BitOr, 6),
        Caret => (B::BitXor, 7),
        Amp => (B::BitAnd, 8),
        Shl => (B::Shl, 9),
        Shr => (B::Shr, 9),
        ShlW => (B::WShl, 9),
        ShrW => (B::WShr, 9),
        Plus => (B::Add, 10),
        Minus => (B::Sub, 10),
        PlusW => (B::WAdd, 10),
        MinusW => (B::WSub, 10),
        PlusS => (B::SAdd, 10),
        MinusS => (B::SSub, 10),
        Star => (B::Mul, 11),
        Slash => (B::Div, 11),
        Percent => (B::Rem, 11),
        StarW => (B::WMul, 11),
        _ => return None,
    })
}
fn assign(k: TokenKind) -> Option<Option<BinOp>> {
    use BinOp as B;
    Some(Some(match k {
        Eq => return Some(None),
        PlusEq => B::Add,
        MinusEq => B::Sub,
        StarEq => B::Mul,
        SlashEq => B::Div,
        PercentEq => B::Rem,
        AmpEq => B::BitAnd,
        PipeEq => B::BitOr,
        CaretEq => B::BitXor,
        ShlEq => B::Shl,
        ShrEq => B::Shr,
        PlusWEq => B::WAdd,
        MinusWEq => B::WSub,
        StarWEq => B::WMul,
        _ => return None,
    }))
}
fn is_type_name(s: Symbol) -> bool {
    s.as_str().as_bytes().first().is_some_and(|c| c.is_ascii_uppercase())
}

impl Parser<'_> {
    #[inline]
    fn mk(&mut self, kind: ExprKind, s: Span) -> ExprId {
        let span = s.to(self.prev_span());
        self.ast.exprs.push(Expr { kind, span })
    }
    fn espan(&self, e: ExprId) -> Span {
        self.ast.exprs[e].span
    }

    pub fn expr(&mut self) -> R<ExprId> {
        let e = self.expr_no_else()?;
        self.handlers(e, true)
    }
    fn expr_no_else(&mut self) -> R<ExprId> {
        let s = self.span();
        let lhs = self.prec(0)?;
        if !self.line_break()
            && let Some(op) = assign(self.peek())
        {
            self.bump();
            let value = self.expr()?;
            return Ok(self.mk(ExprKind::Assign { op, place: lhs, value }, s));
        }
        Ok(lhs)
    }
    fn handlers(&mut self, mut e: ExprId, allow_else: bool) -> R<ExprId> {
        if self.cx.head {
            return Ok(e);
        }
        loop {
            let s = self.espan(e);
            match self.peek() {
                KwCatch => {
                    self.bump();
                    let arms = if self.at(LBrace) {
                        self.arms()?
                    } else {
                        let pat = self.pattern()?;
                        let body = self.block()?;
                        let from = self.arms.len();
                        self.arms.push(Arm { pat, guard: ExprId::NONE, body });
                        self.ast.arms.commit(&mut self.arms, from)
                    };
                    e = self.mk(ExprKind::Catch { value: e, arms }, s);
                }
                KwElse if allow_else => {
                    self.bump();
                    let block = self.block()?;
                    e = self.mk(ExprKind::Else { value: e, block }, s);
                }
                _ => return Ok(e),
            }
        }
    }

    fn prec(&mut self, min: u8) -> R<ExprId> {
        let s = self.span();
        let mut lhs = if matches!(self.peek(), DotDot | DotDotEq) {
            let inclusive = self.bump().kind == DotDotEq;
            let hi = if self.range_end_ahead() { self.prec(PREC_RANGE + 1)? } else { ExprId::NONE };
            self.mk(ExprKind::Range { lo: ExprId::NONE, hi, inclusive }, s)
        } else {
            self.unary()?
        };
        loop {
            let t = self.tok();
            let brk = self.line_break();
            match t.kind {
                KwAs if PREC_CAST >= min => {
                    self.bump();
                    let ty = self.ty()?;
                    lhs = self.mk(ExprKind::Cast(lhs, ty), s);
                    continue;
                }
                KwIs if PREC_COMPARE >= min => {
                    self.bump();
                    let p = self.pattern()?;
                    lhs = self.mk(ExprKind::Is(lhs, p), s);
                    continue;
                }
                DotDot | DotDotEq if PREC_RANGE >= min && !brk => {
                    self.bump();
                    let hi = if self.range_end_ahead() { self.prec(PREC_RANGE + 1)? } else { ExprId::NONE };
                    lhs = self.mk(ExprKind::Range { lo: lhs, hi, inclusive: t.kind == DotDotEq }, s);
                    continue;
                }
                _ => {}
            }
            let Some((op, p)) = binary(t.kind) else { return Ok(lhs) };
            if p < min {
                return Ok(lhs);
            }
            if brk && (t.kind == Pipe || t.kind == Minus && !self.nth(1).ws) {
                return Ok(lhs);
            }
            self.bump();
            let rhs = self.prec(if op == BinOp::Implies { p } else { p + 1 })?;
            if op.is_compare() && binary(self.peek()).is_some_and(|(o, _)| o.is_compare()) {
                let sp = self.span();
                return self.err("E0012", sp, "comparisons cannot be chained; join them with `&&`");
            }
            lhs = self.mk(ExprKind::Binary(op, lhs, rhs), s);
        }
    }
    fn range_end_ahead(&self) -> bool {
        let t = self.tok();
        !(self.line_break() || self.cx.head && t.kind == LBrace || matches!(t.kind, RBracket | RParen | RBrace | Comma | Semi | Eof | FatArrow | GroupClose))
    }

    fn unary(&mut self) -> R<ExprId> {
        let s = self.span();
        let op = match self.peek() {
            Minus => UnOp::Neg,
            Bang => UnOp::Not,
            Tilde => UnOp::BitNot,
            KwTry => {
                self.bump();
                let e = self.unary()?;
                return Ok(self.mk(ExprKind::ToResult(e), s));
            }
            KwComptime => {
                self.bump();
                let e = self.unary()?;
                return Ok(self.mk(ExprKind::Comptime(e), s));
            }
            _ => return self.postfix(),
        };
        self.bump();
        let e = self.unary()?;
        Ok(self.mk(ExprKind::Unary(op, e), s))
    }

    fn postfix(&mut self) -> R<ExprId> {
        let s = self.span();
        let mut e = self.primary()?;
        loop {
            let t = self.tok();
            let brk = self.line_break();
            match t.kind {
                Dot => {
                    self.bump();
                    let name = self.member_name()?;
                    let targs = if self.at(Lt) && self.generic_args_ahead() { self.generic_args()? } else { List::EMPTY };
                    if self.at(LParen) && !self.line_break() || self.trailing_ahead() {
                        let args = self.call_args()?;
                        e = self.mk(ExprKind::Method { recv: e, name, targs, args }, s);
                    } else if is_type_name(name.sym) && self.at(LBrace) && !self.cx.head && !self.line_break() {
                        let path = self.expr_to_path(e, name, targs)?;
                        e = self.struct_lit(path, s)?;
                    } else if !targs.is_empty() {
                        let path = self.expr_to_path(e, name, targs)?;
                        e = self.mk(ExprKind::Path(path), s);
                    } else {
                        e = self.mk(ExprKind::Field(e, name), s);
                    }
                }
                LParen if !brk => {
                    let args = self.call_args()?;
                    e = self.mk(ExprKind::Call { callee: e, args }, s);
                }
                LBracket if !brk => {
                    self.bump();
                    let i = self.within(false, |p| p.expr())?;
                    self.expect(RBracket)?;
                    e = self.mk(ExprKind::Index(e, i), s);
                }
                Question if !brk => {
                    self.bump();
                    e = self.mk(ExprKind::Propagate(e), s);
                }
                LBrace if !brk && self.trailing_ahead() && self.is_plain_fn_name(e) => {
                    let args = self.call_args()?;
                    e = self.mk(ExprKind::Call { callee: e, args }, s);
                }
                _ => return Ok(e),
            }
        }
    }
    fn is_plain_fn_name(&self, e: ExprId) -> bool {
        match self.ast.exprs[e].kind {
            ExprKind::Path(p) => self.ast.single_ident(p).is_some_and(|i| !is_type_name(i.sym)),
            _ => false,
        }
    }
    fn expr_to_path(&mut self, e: ExprId, name: Name, args: List<GenericArg>) -> R<Path> {
        let mut segs = vec![PathSeg { name, args }];
        let mut cur = e;
        loop {
            match self.ast.exprs[cur].kind {
                ExprKind::Field(b, n) => {
                    segs.push(PathSeg { name: n, args: List::EMPTY });
                    cur = b;
                }
                ExprKind::Path(p) => {
                    segs.extend(self.ast.segs[p.segs].iter().rev());
                    break;
                }
                _ => return self.err("E0013", name.span, "expected a type path before this"),
            }
        }
        segs.reverse();
        let span = self.espan(e).to(name.span);
        Ok(Path { segs: self.ast.segs.extend(segs), span })
    }

    fn trailing_ahead(&self) -> bool {
        if self.cx.head || self.line_break() {
            return false;
        }
        match self.peek() {
            LBrace => true,
            PipePipe => self.nth(1).kind == LBrace && !self.nth(1).nl,
            Pipe => {
                let mut j = self.i + 1;
                while j < self.end {
                    let t = self.ast.tokens[j];
                    match t.kind {
                        Pipe => return j + 1 < self.end && self.ast.tokens[j + 1].kind == LBrace && !self.ast.tokens[j + 1].nl,
                        Ident | Comma | Colon | KwMut | KwMove | Lt | Gt | Dot | Question => j += 1,
                        LParen | LBracket => j = t.close_index() + 1,
                        _ => return false,
                    }
                }
                false
            }
            _ => false,
        }
    }
    fn call_args(&mut self) -> R<List<Arg>> {
        let from = self.args.len();
        if self.at(LParen) {
            self.delimited(LParen, false, |p| {
                let name = if p.at(Ident) && p.nth(1).kind == Colon {
                    let n = p.ident()?;
                    p.bump();
                    n
                } else {
                    Name::NONE
                };
                let mode = p.mode();
                Ok(Arg { name, mode, value: p.expr()? })
            }, |p, a| p.args.push(a))?;
        }
        if self.trailing_ahead() {
            let value = self.closure(false, true)?;
            self.args.push(Arg { name: Name::NONE, mode: Mode::Read, value });
        }
        Ok(self.ast.args.commit(&mut self.args, from))
    }
    fn closure(&mut self, owned: bool, trailing: bool) -> R<ExprId> {
        let s = self.span();
        let mut ps = vec![];
        if self.eat(Pipe) {
            while !self.at(Pipe) {
                let mode = self.mode();
                let pat = self.pattern_single()?;
                let ty = if self.eat(Colon) { self.ty()? } else { TyId::NONE };
                ps.push(ClosureParam { pat, mode, ty });
                if !self.eat(Comma) {
                    break;
                }
            }
            self.expect(Pipe)?;
        } else {
            self.eat(PipePipe);
        }
        let params = self.ast.closure_params.extend(ps);
        let body = if self.at(LBrace) { self.block()? } else { self.expr()? };
        Ok(self.mk(ExprKind::Closure { params, body, owned, trailing }, s))
    }

    pub(crate) fn primary(&mut self) -> R<ExprId> {
        let t = self.tok();
        let s = t.span();
        let kind = match t.kind {
            Int => {
                self.bump();
                self.int(t)?
            }
            Float => {
                self.bump();
                let raw = t.sym().as_str().replace('_', "");
                let (n, suffix) = match raw.find(['f']) {
                    Some(i) => (&raw[..i], Symbol::intern(&raw[i..])),
                    None => (&raw[..], sym::EMPTY),
                };
                match n.parse::<f64>() {
                    Ok(v) if matches!(suffix, sym::EMPTY | sym::F32 | sym::F64) => ExprKind::Float { bits: if suffix == sym::F32 { n.parse::<f32>().unwrap() as f64 } else { v }.to_bits(), suffix },
                    _ => return self.err("E0014", s, "invalid float literal"),
                }
            }
            KwTrue | KwFalse => {
                self.bump();
                ExprKind::Bool(t.kind == KwTrue)
            }
            Char => {
                self.bump();
                ExprKind::Char(t.sym().as_str().chars().next().map_or(0, |c| c as u32))
            }
            Byte => {
                self.bump();
                ExprKind::Byte(t.sym().as_str().chars().next().map_or(0, |c| c as u32 as u8))
            }
            Str => {
                self.bump();
                ExprKind::Str(t.sym())
            }
            ByteStr => {
                self.bump();
                ExprKind::ByteStr(t.sym())
            }
            StrHead => self.interp()?,
            Ident if self.nth(1).kind == Bang && self.nth(2).kind == LBrace && !self.nth(1).ws => {
                let path = self.path(false)?;
                self.bump();
                ExprKind::MacroCall { path, tokens: self.token_block()? }
            }
            Ident if matches!(t.sym(), s if s.as_str() == "scope") && self.nth(1).kind != LBrace => {
                let p = self.path(false)?;
                ExprKind::Path(p)
            }
            Ident => {
                let p = self.path(false)?;
                if self.at(LBrace) && !self.cx.head && !self.line_break() && is_type_name(t.sym()) {
                    return self.struct_lit(p, s);
                }
                ExprKind::Path(p)
            }
            KwUse if self.nth(1).kind == LParen => {
                self.bump();
                let segs = self.ast.segs.extend([PathSeg { name: Name { sym: t.sym(), span: s }, args: List::EMPTY }]);
                ExprKind::Path(Path { segs, span: s })
            }
            LParen => {
                let from = self.exprs.len();
                self.delimited(LParen, false, |p| p.expr(), |p, e| p.exprs.push(e))?;
                if self.exprs.len() == from + 1 && self.ast.tokens[self.i - 2].kind != Comma {
                    ExprKind::Paren(self.exprs.pop().unwrap())
                } else {
                    ExprKind::Tuple(self.ast.expr_lists.commit(&mut self.exprs, from))
                }
            }
            LBracket => self.array()?,
            GroupOpen => {
                self.bump();
                let close = t.close_index();
                let e = self.within(true, |p| {
                    let e = p.expr()?;
                    if p.i >= close { Ok(e) } else { p.unexpected("the end of the spliced expression") }
                })?;
                self.expect(GroupClose)?;
                ExprKind::Paren(e)
            }
            LBrace => return self.block(),
            KwIf => return self.if_expr(),
            KwMatch => {
                self.bump();
                let mode = self.mode();
                let scrut = self.in_head(|p| p.expr())?;
                let arms = self.arms()?;
                ExprKind::Match { scrut, mode, arms }
            }
            KwLoop | KwWhile | KwFor => self.loop_expr(Name::NONE)?,
            Label => {
                self.bump();
                self.expect(Colon)?;
                self.loop_expr(Name { sym: t.sym(), span: s })?
            }
            KwBreak => {
                self.bump();
                let label = self.label();
                ExprKind::Break { label, value: self.opt_operand()? }
            }
            KwContinue => {
                self.bump();
                ExprKind::Continue { label: self.label() }
            }
            KwReturn => {
                self.bump();
                ExprKind::Return(self.opt_operand()?)
            }
            KwFail => {
                self.bump();
                ExprKind::Fail(self.expr_no_else()?)
            }
            KwYield => {
                self.bump();
                ExprKind::Yield(self.expr_no_else()?)
            }
            Pipe | PipePipe => return self.closure(false, false),
            KwMove => {
                self.bump();
                if matches!(self.peek(), LBrace | Pipe | PipePipe) {
                    return self.closure(true, false);
                }
                ExprKind::Move(self.unary()?)
            }
            KwQuote => {
                self.bump();
                ExprKind::Quote(self.token_block()?)
            }
            KwForall | KwExists => {
                self.bump();
                let var = self.ident()?;
                self.expect(KwIn)?;
                let range = self.prec(PREC_RANGE)?;
                self.expect(Colon)?;
                let body = self.prec(PREC_IMPLIES)?;
                ExprKind::Quant { forall: t.kind == KwForall, var, range, body }
            }
            _ => return self.unexpected("an expression"),
        };
        Ok(self.mk(kind, s))
    }
    fn label(&mut self) -> Name {
        let t = self.tok();
        if t.kind == Label && !self.line_break() {
            self.bump();
            return Name { sym: t.sym(), span: t.span() };
        }
        Name::NONE
    }
    fn opt_operand(&mut self) -> R<ExprId> {
        if self.line_break() || matches!(self.peek(), RBrace | RParen | RBracket | Comma | Semi | Eof | KwElse | KwCatch | GroupClose) { Ok(ExprId::NONE) } else { self.expr_no_else() }
    }
    fn int(&mut self, t: Token) -> R<ExprKind> {
        let raw = t.sym().as_str();
        let (radix, body) = match raw.as_bytes() {
            [b'0', b'x', ..] => (16, &raw[2..]),
            [b'0', b'b', ..] => (2, &raw[2..]),
            [b'0', b'o', ..] => (8, &raw[2..]),
            _ => (10, raw),
        };
        let cut = body.find(['i', 'u']).unwrap_or(body.len());
        let suffix = &body[cut..];
        let digits = body[..cut].replace('_', "");
        let suffix = match suffix {
            "" | "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize" => Symbol::intern(suffix),
            _ => return self.err("E0014", t.span(), format!("unknown integer suffix `{suffix}`")),
        };
        match u64::from_str_radix(&digits, radix) {
            Ok(value) => Ok(ExprKind::Int { value, suffix }),
            Err(_) => self.err("E0014", t.span(), "integer literal is malformed or does not fit in 64 bits"),
        }
    }
    fn interp(&mut self) -> R<ExprKind> {
        let mut parts = vec![InterpPart::Lit(self.bump().sym())];
        loop {
            let value = self.within(false, |p| p.expr())?;
            let spec = if self.at(FmtSpec) { self.bump().sym() } else { sym::EMPTY };
            parts.push(InterpPart::Expr { value, spec });
            let t = self.tok();
            match t.kind {
                StrMid | StrTail => {
                    self.bump();
                    parts.push(InterpPart::Lit(t.sym()));
                    if t.kind == StrTail {
                        break;
                    }
                }
                _ => return self.unexpected("`}` closing the interpolation"),
            }
        }
        parts.retain(|p| !matches!(p, InterpPart::Lit(s) if *s == sym::EMPTY));
        Ok(ExprKind::Interp(self.ast.interp.extend(parts)))
    }
    fn array(&mut self) -> R<ExprKind> {
        self.bump();
        let from = self.exprs.len();
        let rep = self.within(false, |p| {
            while !p.at(RBracket) {
                let e = p.expr()?;
                if p.exprs.len() == from && p.eat(Semi) {
                    return Ok(Some((e, p.expr()?)));
                }
                p.exprs.push(e);
                if !p.eat(Comma) && !p.at(RBracket) {
                    return p.unexpected("`,` or `]`");
                }
            }
            Ok(None)
        })?;
        self.expect(RBracket)?;
        Ok(match rep {
            Some((v, n)) => ExprKind::Repeat(v, n),
            None => ExprKind::Array(self.ast.expr_lists.commit(&mut self.exprs, from)),
        })
    }
    fn struct_lit(&mut self, path: Path, s: Span) -> R<ExprId> {
        self.expect(LBrace)?;
        let mut v = vec![];
        let mut base = ExprId::NONE;
        self.within(true, |p| {
            while !p.at(RBrace) {
                if p.eat(DotDot) {
                    base = p.expr()?;
                } else {
                    let name = p.member_name()?;
                    if p.eat(Colon) {
                        let mode = p.mode();
                        v.push(FieldInit { name, mode, value: p.expr()? });
                    } else {
                        let segs = p.ast.segs.extend([PathSeg { name, args: List::EMPTY }]);
                        let value = p.ast.exprs.push(Expr { kind: ExprKind::Path(Path { segs, span: name.span }), span: name.span });
                        v.push(FieldInit { name, mode: Mode::Read, value });
                    }
                }
                if !p.eat(Comma) && !p.at(RBrace) && !p.tok().nl {
                    return p.unexpected("`,` or `}`");
                }
            }
            Ok(())
        })?;
        self.expect(RBrace)?;
        let fields = self.ast.field_inits.extend(v);
        Ok(self.mk(ExprKind::Struct { path, fields, base }, s))
    }
    fn if_expr(&mut self) -> R<ExprId> {
        let s = self.expect(KwIf)?.span();
        let cond = self.in_head(|p| p.expr())?;
        let then = self.block()?;
        let els = if self.eat(KwElse) {
            if self.at(KwIf) { self.if_expr()? } else { self.block()? }
        } else {
            ExprId::NONE
        };
        Ok(self.mk(ExprKind::If { cond, then, els }, s))
    }
    fn arms(&mut self) -> R<List<Arm>> {
        let from = self.arms.len();
        self.delimited(LBrace, true, |p| {
            let pat = p.pattern()?;
            let guard = if p.eat(KwIf) { p.in_head(|p| p.expr())? } else { ExprId::NONE };
            p.expect(FatArrow)?;
            Ok(Arm { pat, guard, body: p.expr()? })
        }, |p, a| p.arms.push(a))?;
        Ok(self.ast.arms.commit(&mut self.arms, from))
    }
    fn loop_expr(&mut self, label: Name) -> R<ExprKind> {
        Ok(match self.bump().kind {
            KwLoop => ExprKind::Loop { label, body: self.block()? },
            KwWhile => {
                let cond = self.in_head(|p| p.expr())?;
                let specs = self.loop_specs()?;
                ExprKind::While { label, cond, specs, body: self.block()? }
            }
            KwFor => {
                let pat = self.pattern()?;
                self.expect(KwIn)?;
                let mode = self.mode();
                let iter = self.in_head(|p| p.expr())?;
                let specs = self.loop_specs()?;
                ExprKind::For { label, pat, iter, mode, specs, body: self.block()? }
            }
            _ => {
                self.i -= 1;
                return self.unexpected("a loop");
            }
        })
    }
    fn loop_specs(&mut self) -> R<List<LoopSpec>> {
        let mut v = vec![];
        loop {
            if self.eat(KwInvariant) {
                v.push(LoopSpec::Invariant(self.in_head(|p| p.expr())?));
            } else if self.eat(KwDecreases) {
                v.push(LoopSpec::Decreases(self.in_head(|p| p.expr())?));
            } else {
                return Ok(self.ast.loop_specs.extend(v));
            }
        }
    }

    pub fn block(&mut self) -> R<ExprId> {
        let s = self.expect(LBrace)?.span();
        self.within(true, |p| p.block_rest(s))
    }
    pub(crate) fn block_rest(&mut self, s: Span) -> R<ExprId> {
        let (stmts, tail) = self.stmts_until(RBrace);
        self.expect(RBrace)?;
        Ok(self.mk(ExprKind::Block { stmts, tail }, s))
    }
    pub fn stmts_until(&mut self, close: TokenKind) -> (List<Stmt>, ExprId) {
        let from = self.stmts.len();
        let mut ended = false;
        while !self.at(close) && !self.at_end() {
            if self.eat(Semi) {
                ended = true;
                continue;
            }
            if self.at(GroupOpen) && self.group_is_stmts() {
                self.bump();
                let mark = self.stmts.len();
                let (l, tail) = self.stmts_until(GroupClose);
                self.stmts.truncate(mark);
                self.stmts.extend_from_slice(&self.ast.stmts[l]);
                if tail.is_some() {
                    let span = self.espan(tail);
                    self.stmts.push(Stmt { kind: StmtKind::Expr(tail), span });
                }
                self.eat(GroupClose);
                ended = false;
                continue;
            }
            let at = self.i;
            let cx = self.cx;
            match self.stmt() {
                Ok(st) => {
                    self.stmts.push(st);
                    ended = false;
                    if !self.at(close) && !self.at(Semi) && !self.tok().nl && !self.at_end() && !self.at(GroupOpen) {
                        let _ = self.unexpected::<()>("a new line or `;` after this statement");
                        self.sync_line();
                    }
                }
                Err(()) => {
                    self.cx = cx;
                    self.i = self.i.max(at + 1);
                    if !self.tok().nl {
                        self.sync_line();
                    }
                }
            }
        }
        let mut tail = ExprId::NONE;
        if !ended
            && self.stmts.len() > from
            && let StmtKind::Expr(e) = self.stmts.last().unwrap().kind
        {
            tail = e;
            self.stmts.pop();
        }
        (self.ast.stmts.commit(&mut self.stmts, from), tail)
    }
    fn group_is_stmts(&self) -> bool {
        let c = self.tok().close_index();
        let next = if c + 1 < self.end { self.ast.tokens[c + 1] } else { self.eof };
        if !(next.nl || matches!(next.kind, RBrace | Eof | Semi | GroupClose | GroupOpen)) {
            return false;
        }
        c <= self.i + 1 || matches!(self.nth(1).kind, KwLet | KwVar | KwProvide | KwDefer | KwAssert | KwAssume | GroupOpen) || (self.i + 2..c).any(|j| self.ast.tokens[j].nl || self.ast.tokens[j].kind == Semi)
    }

    pub fn stmt(&mut self) -> R<Stmt> {
        let s = self.span();
        let t = self.tok();
        let kind = match t.kind {
            KwLet | KwVar => {
                self.bump();
                let pat = self.pattern()?;
                let ty = if self.eat(Colon) { self.ty()? } else { TyId::NONE };
                let mut init = ExprId::NONE;
                let mut els = ExprId::NONE;
                if self.eat(Eq) {
                    let e = self.expr_no_else()?;
                    init = self.handlers(e, false)?;
                    if self.at(KwElse) {
                        if matches!(self.ast.pats[pat].kind, PatKind::Bind { sub: PatId::NONE, .. } | PatKind::Wild) {
                            init = self.handlers(init, true)?;
                        } else {
                            self.bump();
                            els = self.block()?;
                        }
                    }
                }
                StmtKind::Let { pat, mutable: t.kind == KwVar, ty, init, els }
            }
            KwProvide => {
                self.bump();
                let service = self.ty()?;
                self.expect(Eq)?;
                StmtKind::Provide { service, value: self.expr()? }
            }
            KwDefer => {
                self.bump();
                StmtKind::Defer(self.expr()?)
            }
            KwAssert => {
                self.bump();
                let cond = self.expr()?;
                let by = if self.eat_word(sym::BY) { self.expr()? } else { ExprId::NONE };
                StmtKind::Assert { cond, by }
            }
            KwAssume => {
                self.bump();
                StmtKind::Assume(self.expr()?)
            }
            Ident if t.sym() == sym::EXPECT && !self.nth(1).nl && !matches!(self.nth(1).kind, Dot | Eq | LParen | RBrace | Comma) => {
                self.bump();
                StmtKind::Expect(self.expr()?)
            }
            Ident if t.sym() == sym::EXPECT && self.nth(1).kind == LParen && self.nth(1).ws => {
                self.bump();
                StmtKind::Expect(self.expr()?)
            }
            _ if self.at_item() => StmtKind::Item(self.item()?),
            _ => StmtKind::Expr(self.expr()?),
        };
        Ok(Stmt { kind, span: s.to(self.prev_span()) })
    }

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
    fn mkp(&mut self, kind: PatKind, s: Span) -> PatId {
        let span = s.to(self.prev_span());
        self.ast.pats.push(Pat { kind, span })
    }
    fn pattern_single(&mut self) -> R<PatId> {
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
                PatKind::Bind { name, mode: if t.kind == KwMut { Mode::Mut } else { Mode::Move }, sub: PatId::NONE }
            }
            Ident if !is_type_name(t.sym()) && self.nth(1).kind != Dot => {
                let name = self.ident()?;
                let sub = if self.eat(At) { self.pattern_single()? } else { PatId::NONE };
                PatKind::Bind { name, mode: Mode::Read, sub }
            }
            Ident => {
                let path = self.path(true)?;
                match self.peek() {
                    LParen if !self.line_break() => {
                        let from = self.pats.len();
                        self.delimited(LParen, false, |p| p.pattern(), |p, x| p.pats.push(x))?;
                        PatKind::TupleVariant { path, pats: self.ast.pat_lists.commit(&mut self.pats, from) }
                    }
                    LBrace if !self.line_break() && !self.head_body_ahead() => {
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
                        PatKind::Record { path, fields: self.ast.field_pats.extend(fs), rest }
                    }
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
                if self.pats.len() == from + 1 && self.ast.tokens[self.i - 2].kind != Comma {
                    return Ok(self.pats.pop().unwrap());
                }
                PatKind::Tuple(self.ast.pat_lists.commit(&mut self.pats, from))
            }
            LBracket => {
                let mut before = vec![];
                let mut after = vec![];
                let mut rest = None;
                let mut dup = false;
                self.delimited(LBracket, false, |p| {
                    if p.eat(DotDot) {
                        dup |= rest.is_some();
                        rest = Some(if p.at(Ident) { p.pattern_single()? } else { PatId::NONE });
                    } else {
                        let x = p.pattern()?;
                        if rest.is_some() { after.push(x) } else { before.push(x) }
                    }
                    Ok(())
                }, |_, _| {})?;
                if dup {
                    return self.err("E0015", s, "only one `..` is allowed in a sequence pattern");
                }
                PatKind::Seq { before: self.ast.pat_lists.extend(before), rest, after: self.ast.pat_lists.extend(after) }
            }
            Int | Float | Char | Byte | Str | ByteStr | KwTrue | KwFalse | Minus => {
                let e = if self.eat(Minus) {
                    let v = self.primary()?;
                    self.mk(ExprKind::Unary(UnOp::Neg, v), s)
                } else {
                    self.primary()?
                };
                if matches!(self.peek(), DotDot | DotDotEq) { self.range_pat(e)? } else { PatKind::Lit(e) }
            }
            DotDot | DotDotEq => self.range_pat(ExprId::NONE)?,
            GroupOpen => {
                self.bump();
                let p = self.pattern()?;
                self.expect(GroupClose)?;
                return Ok(p);
            }
            _ => return self.unexpected("a pattern"),
        };
        Ok(self.mkp(kind, s))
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
        let c = self.tok().close_index() + 1;
        let next = if c < self.end { self.ast.tokens[c] } else { self.eof };
        !(matches!(next.kind, LBrace | AmpAmp | PipePipe | KwImplies | RParen | KwInvariant | KwDecreases | KwEnsures | KwRequires | KwNeeds | KwFails) || a.kind == DotDot)
    }
    fn range_pat(&mut self, lo: ExprId) -> R<PatKind> {
        let inclusive = self.bump().kind == DotDotEq;
        let hi = if matches!(self.peek(), Int | Float | Char | Byte | Minus | Ident) {
            let s = self.span();
            if self.eat(Minus) {
                let v = self.primary()?;
                self.mk(ExprKind::Unary(UnOp::Neg, v), s)
            } else {
                self.primary()?
            }
        } else {
            ExprId::NONE
        };
        Ok(PatKind::Range { lo, hi, inclusive })
    }
}
