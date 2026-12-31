use super::ty::is_type_name;
use super::*;

const PREC_IMPLIES: u8 = 1;
const PREC_COMPARE: u8 = 4;
const PREC_RANGE: u8 = 5;
const PREC_CAST: u8 = 12;

const fn operator(k: TokenKind) -> Option<(BinOp, u8)> {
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
const TOKEN_KINDS: usize = Eof as usize + 1;
static OPERATORS: [Option<(BinOp, u8)>; TOKEN_KINDS] = {
    let mut t = [None; TOKEN_KINDS];
    let mut i = 0;
    while i < BINARY.len() {
        t[BINARY[i] as usize] = operator(BINARY[i]);
        i += 1;
    }
    t
};
const BINARY: [TokenKind; 26] = [KwImplies, PipePipe, AmpAmp, EqEq, Ne, Lt, Le, Gt, Ge, Pipe, Caret, Amp, Shl, Shr, ShlW, ShrW, Plus, Minus, PlusW, MinusW, PlusS, MinusS, Star, Slash, Percent, StarW];
static PRECEDENCE: [u8; TOKEN_KINDS] = {
    let mut t = [0; TOKEN_KINDS];
    let mut i = 0;
    while i < BINARY.len() {
        if let Some((_, p)) = operator(BINARY[i]) {
            t[BINARY[i] as usize] = p;
        }
        i += 1;
    }
    t[KwAs as usize] = PREC_CAST;
    t[KwIs as usize] = PREC_COMPARE;
    t[DotDot as usize] = PREC_RANGE;
    t[DotDotEq as usize] = PREC_RANGE;
    t
};
pub fn binding_strength(k: TokenKind) -> u8 {
    PRECEDENCE[k as usize]
}
#[inline(always)]
pub(crate) fn binary(k: TokenKind) -> Option<(BinOp, u8)> {
    OPERATORS[k as usize]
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
        PlusSEq => B::SAdd,
        MinusSEq => B::SSub,
        StarWEq => B::WMul,
        _ => return None,
    }))
}
impl Parser<'_> {
    #[inline(always)]
    pub(crate) fn mk(&mut self, kind: ExprKind, s: Span) -> ExprId {
        let span = self.spanning(s);
        self.ast.exprs.push(Expr { kind, span })
    }
    #[inline]
    fn espan(&self, e: ExprId) -> Span {
        self.ast.exprs[e].span
    }

    fn tuple_part(&mut self) -> R<ExprId> {
        if !self.at(KwMut) {
            return self.expr();
        }
        let s = self.bump().span();
        let e = self.expr()?;
        Ok(self.mk(ExprKind::Place(e), s.to(self.ast.exprs[e].span)))
    }
    pub fn expr(&mut self) -> R<ExprId> {
        let e = self.expr_no_else()?;
        match self.peek() {
            KwElse => self.handlers(e, true),
            KwCatch if !self.cx.head => self.handlers(e, true),
            _ => Ok(e),
        }
    }
    fn expr_no_else(&mut self) -> R<ExprId> {
        let s = self.span();
        let lhs = self.prec(0)?;
        if self.peek() < Eq || self.peek() > MinusSEq || self.line_break() {
            return Ok(lhs);
        }
        let Some(op) = assign(self.peek()) else { return Ok(lhs) };
        if self.cx.head {
            let at = self.span();
            self.report(Diag::error("E0018", at, "assignment is not allowed in a condition").note("write `==` to compare"));
            return Err(());
        }
        if matches!(self.ast.exprs[lhs].kind, ExprKind::Binary(BinOp::Mul, ..)) {
            self.pointer_on_a_line_of_its_own(lhs)?;
        }
        self.bump();
        let value = self.expr()?;
        Ok(self.mk(ExprKind::Assign { op, place: lhs, value }, s))
    }
    fn handlers(&mut self, mut e: ExprId, allow_else: bool) -> R<ExprId> {
        let around = std::mem::replace(&mut self.links, 0);
        loop {
            self.link()?;
            let s = self.espan(e);
            match self.peek() {
                KwCatch if !self.cx.head => {
                    let catch = self.bump().span();
                    if self.at(LBrace) && matches!(self.nth(1).kind, KwReturn | KwFail | KwBreak | KwContinue) {
                        self.catch_without_arms(catch);
                        let block = self.block()?;
                        e = self.mk(ExprKind::Else { value: e, block }, s);
                        continue;
                    }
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
                    let from = self.i;
                    self.bump();
                    let block = self.block()?;
                    e = self.mk(ExprKind::Else { value: e, block }, s);
                    if !self.line_break() {
                        e = self.infix(e, s, from, 0)?;
                    }
                }
                _ => {
                    self.links = self.links.max(around);
                    return Ok(e);
                }
            }
        }
    }

    pub(crate) fn prec(&mut self, min: u8) -> R<ExprId> {
        self.nested(|p| p.chained(|p| p.prec_unguarded(min)))
    }
    fn prec_unguarded(&mut self, min: u8) -> R<ExprId> {
        let s = self.span();
        let start = self.i;
        let lhs = if matches!(self.peek(), DotDot | DotDotEq) {
            let inclusive = self.bump().kind == DotDotEq;
            let hi = self.range_end(inclusive)?;
            self.mk(ExprKind::Range { lo: ExprId::NONE, hi, inclusive }, s)
        } else {
            self.unary()?
        };
        self.infix(lhs, s, start, min)
    }
    fn infix(&mut self, mut lhs: ExprId, s: Span, start: usize, min: u8) -> R<ExprId> {
        loop {
            let t = self.tok();
            let p = PRECEDENCE[t.kind as usize];
            if p < min.max(1) {
                return Ok(lhs);
            }
            if self.line_break() && (matches!(t.kind, Pipe | DotDot | DotDotEq) || t.kind == Minus && !self.nth(1).ws) {
                return Ok(lhs);
            }
            let operator = self.i;
            self.bump();
            let kind = match t.kind {
                KwAs => ExprKind::Cast(lhs, self.ty()?),
                KwIs => ExprKind::Is(lhs, self.pattern()?),
                DotDot | DotDotEq => {
                    let inclusive = t.kind == DotDotEq;
                    ExprKind::Range { lo: lhs, hi: self.range_end(inclusive)?, inclusive }
                }
                k => {
                    if !self.cur.ws && !self.cur.nl && (PRECEDENCE[self.cur.kind as usize] != 0 || self.at(Eq))
                        && let Some(e) = self.double_operator(k, start)?
                    {
                        self.link()?;
                        lhs = e;
                        continue;
                    }
                    let op = binary(k).unwrap().0;
                    if k == Star && self.at(Pipe) && !self.cur.ws && !self.cur.nl {
                        self.saturating_product();
                    }
                    let rhs = self.prec(if op == BinOp::Implies { p } else { p + 1 })?;
                    ExprKind::Binary(op, lhs, rhs)
                }
            };
            self.link()?;
            lhs = self.mk(kind, s);
            if p == PREC_COMPARE && PRECEDENCE[self.peek() as usize] == PREC_COMPARE {
                return self.chained_comparison(operator);
            }
        }
    }
    fn range_end(&mut self, inclusive: bool) -> R<ExprId> {
        let t = self.tok();
        let open = self.line_break() || self.cx.head && t.kind == LBrace || matches!(t.kind, RBracket | RParen | RBrace | Comma | Colon | Semi | Eof | FatArrow | GroupClose);
        if !open {
            return self.prec(PREC_RANGE + 1);
        }
        if inclusive {
            let _ = self.err::<()>("E0019", self.prev, "`..=` needs an upper end");
        }
        Ok(ExprId::NONE)
    }

    #[inline]
    pub(crate) fn unary(&mut self) -> R<ExprId> {
        match self.peek() {
            Minus | Bang | Tilde | KwTry | KwComptime => self.nested(Self::prefixed),
            _ => self.postfix(),
        }
    }
    fn prefixed(&mut self) -> R<ExprId> {
        let s = self.span();
        let k = self.bump().kind;
        if k == KwTry && matches!(self.peek(), LBrace | Colon) {
            return self.try_block(s);
        }
        let e = self.unary()?;
        let kind = match k {
            Minus => ExprKind::Unary(UnOp::Neg, e),
            Bang => ExprKind::Unary(UnOp::Not, e),
            Tilde => ExprKind::Unary(UnOp::BitNot, e),
            KwTry => ExprKind::ToResult(e),
            _ => ExprKind::Comptime(e),
        };
        Ok(self.mk(kind, s))
    }

    pub(crate) fn postfix(&mut self) -> R<ExprId> {
        self.chained(Self::links)
    }
    fn links(&mut self) -> R<ExprId> {
        let s = self.span();
        let mut e = self.primary()?;
        loop {
            self.link()?;
            match self.peek() {
                Dot | Colon if self.at(Dot) || self.at_colons() => {
                    if self.at(Dot) {
                        self.bump();
                    } else {
                        self.colons();
                        if self.at(Lt) && self.generic_args_ahead() {
                            self.generic_args()?;
                            continue;
                        }
                    }
                    let name = self.member_name()?;
                    let targs = if self.at(Lt) && self.generic_args_ahead() { self.generic_args()? } else { List::EMPTY };
                    if self.at(LParen) && !self.line_break() {
                        let args = self.call_args()?;
                        e = self.mk(ExprKind::Method { recv: e, name, targs, args }, s);
                    } else if self.at(LBrace) && !self.line_break() && if self.cx.head { self.literal_in_head(s) } else { is_type_name(name.sym) || self.fields_ahead() } {
                        let path = self.expr_to_path(e, name, targs)?;
                        e = self.struct_lit(path, s)?;
                    } else if self.trailing_ahead() {
                        let args = self.call_args()?;
                        e = self.mk(ExprKind::Method { recv: e, name, targs, args }, s);
                    } else if !targs.is_empty() {
                        let path = self.expr_to_path(e, name, targs)?;
                        e = self.mk(ExprKind::Path(path), s);
                    } else {
                        e = self.mk(ExprKind::Field(e, name), s);
                    }
                }
                LParen | LBracket if self.cur.nl && !self.cx.newlines && self.begins_a_row(e) => return Ok(e),
                LParen if !self.line_break() => {
                    let args = self.call_args()?;
                    e = self.mk(ExprKind::Call { callee: e, args }, s);
                }
                LBracket if !self.line_break() => {
                    self.bump();
                    let i = self.within(false, Self::index)?;
                    self.expect(RBracket)?;
                    e = self.mk(ExprKind::Index(e, i), s);
                }
                Question => {
                    self.bump();
                    e = self.mk(ExprKind::Propagate(e), s);
                }
                Bang if !self.cur.ws && !self.cur.nl => match self.bang_after(e)? {
                    Some(x) => e = x,
                    None => return Ok(e),
                },
                LBrace if self.trailing_ahead() && self.is_plain_fn_name(e) => {
                    let args = self.call_args()?;
                    e = self.mk(ExprKind::Call { callee: e, args }, s);
                }
                _ => return Ok(e),
            }
        }
    }
    #[cold]
    fn begins_a_row(&self, before: ExprId) -> bool {
        match (self.peek(), self.ast.exprs[before].kind) {
            (LParen, ExprKind::Tuple(_)) | (LBracket, ExprKind::Array(_)) => true,
            (LBracket, _) => {
                let (mut at, end) = (self.i + 1, self.tok().close_index());
                while at < end && self.toks[at].kind != Comma {
                    at = if self.toks[at].kind.is_open() { self.toks[at].close_index().max(at) + 1 } else { at + 1 };
                }
                at < end
            }
            _ => false,
        }
    }
    fn index(&mut self) -> R<ExprId> {
        let first = self.i;
        let e = if self.at(Colon) { ExprId::NONE } else { self.expr()? };
        if self.at(Colon) {
            self.slice_colon(first)?;
        }
        Ok(e)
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

    fn fields_ahead(&self) -> bool {
        self.nth(1).kind == Ident && self.nth(2).kind == Colon
    }
    fn literal_in_head(&mut self, s: Span) -> bool {
        let close = self.cur.close_index();
        let after = self.token_at(close + 1);
        let literal = self.fields_ahead() || self.nth(1).kind == RBrace && !after.nl && matches!(after.kind, LBrace | AmpAmp | PipePipe);
        if literal {
            let end = self.token_at(close).span();
            let d = Diag::error("E0010", s.to(end), "in a condition `{` begins the block, so a literal of a struct stands in parentheses there");
            self.report(d.insert_before(s, "(").insert_after(end, ")"));
        }
        literal
    }
    #[inline]
    fn trailing_ahead(&self) -> bool {
        matches!(self.peek(), LBrace | Pipe | PipePipe) && self.trailing_block_ahead()
    }
    fn trailing_block_ahead(&self) -> bool {
        if self.cx.head || self.line_break() {
            return false;
        }
        match self.peek() {
            LBrace => true,
            PipePipe => self.nth(1).kind == LBrace && !self.nth(1).nl,
            Pipe => {
                let mut j = self.i + 1;
                while j < self.end {
                    let t = self.toks[j];
                    match t.kind {
                        Pipe => return j + 1 < self.end && self.toks[j + 1].kind == LBrace && !self.toks[j + 1].nl,
                        Ident | Comma | Colon | KwMut | KwMove | Lt | Gt | Dot | Question => j += 1,
                        LParen | LBracket => j = t.close_index().saturating_add(1),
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
            self.delimited(LParen, false, Self::arg, |p, a| p.args.push(a))?;
        }
        if self.trailing_ahead() {
            let value = self.closure(false, true)?;
            self.args.push(Arg { name: Name::NONE, mode: Mode::Read, value });
        }
        Ok(self.ast.args.commit(&mut self.args, from))
    }
    #[inline]
    fn arg(&mut self) -> R<Arg> {
        let mut name = Name::NONE;
        if self.nth(1).kind == Colon && matches!(self.peek(), Ident | KwType | KwMacro) {
            name = self.ident()?;
            self.bump();
        } else if self.nth(1).kind == Eq && self.at(Ident) {
            self.named_argument();
        }
        let mode = self.mode();
        Ok(Arg { name, mode, value: self.expr()? })
    }
    fn closure(&mut self, owned: bool, trailing: bool) -> R<ExprId> {
        let s = self.span();
        let mut ps = vec![];
        if self.eat(Pipe) {
            while !self.at(Pipe) {
                let mode = self.mode();
                let pat = self.pattern_single()?;
                let ty = if self.eat(Colon) { self.ty()? } else { TyId::NONE };
                let from = self.from_clause()?;
                ps.push(ClosureParam { pat, mode, ty, from });
                if !self.eat(Comma) {
                    break;
                }
            }
            self.expect(Pipe)?;
        } else {
            self.eat(PipePipe);
        }
        let params = self.ast.closure_params.extend(ps);
        let ret = if !trailing && self.eat(Arrow) { self.ty()? } else { TyId::NONE };
        let body = if self.at(LBrace) || ret.is_some() { self.block()? } else { self.expr()? };
        Ok(self.mk(ExprKind::Closure { params, ret, body, owned, trailing }, s))
    }

    pub(crate) fn macro_ahead(&self) -> bool {
        self.at(Ident) && self.nth(1).kind == Bang && !self.nth(1).ws && self.nth(2).kind == LBrace
    }
    fn jump_ahead(&self) -> bool {
        let next = self.nth(1);
        !next.nl && next.kind == Ident
    }
    pub(crate) fn primary(&mut self) -> R<ExprId> {
        let t = self.tok();
        let s = t.span();
        let kind = match t.kind {
            Ident if t.sym() == word::BECOME && self.jump_ahead() => {
                self.bump();
                ExprKind::Become(self.expr()?)
            }
            Ident => {
                if self.nth(1).kind == Bang && self.macro_ahead() {
                    let path = self.path(false)?;
                    self.bump();
                    ExprKind::MacroCall { path, tokens: self.token_block()? }
                } else {
                    let p = self.path(false)?;
                    if self.at(LBrace) && !self.line_break() && if self.cx.head { self.literal_in_head(s) } else { is_type_name(t.sym()) || self.fields_ahead() } {
                        return self.struct_lit(p, s);
                    }
                    ExprKind::Path(p)
                }
            }
            Int => {
                self.bump();
                self.int(t)?
            }
            Float => {
                self.bump();
                self.float(t)?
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
            KwUse if self.nth(1).kind == LParen => {
                self.bump();
                let segs = self.ast.segs.extend([PathSeg { name: Name { sym: t.sym(), span: s }, args: List::EMPTY }]);
                ExprKind::Path(Path { segs, span: s })
            }
            KwType | KwMacro if self.nth(1).kind != Ident => {
                let name = self.ident()?;
                let segs = self.ast.segs.extend([PathSeg { name, args: List::EMPTY }]);
                ExprKind::Path(Path { segs, span: s })
            }
            LParen => {
                let from = self.exprs.len();
                self.delimited(LParen, false, |p| p.tuple_part(), |p, e| p.exprs.push(e))?;
                if self.exprs.len() == from + 1 && self.toks[self.i - 2].kind != Comma {
                    let e = self.exprs.pop().unwrap();
                    if let ExprKind::Place(x) = self.ast.exprs[e].kind {
                        let (at, x) = (self.ast.exprs[e].span, self.ast.exprs[x].span);
                        self.diags.push(Diag::error("E0024", at, "one place in parentheses is no tuple").note("`mut` says which parts of a tuple can be changed, as in `(mut a, b)`").replace(Span::new(at.lo, x.lo), ""));
                    }
                    ExprKind::Paren(e)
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
            Label if self.nth(1).kind == Colon => {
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
                ExprKind::Fail(self.expr()?)
            }
            KwYield => {
                self.bump();
                ExprKind::Yield(self.expr()?)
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
            KwForall | KwExists if self.nth(1).kind == LParen => {
                self.bump();
                let segs = self.ast.segs.extend([PathSeg { name: Name { sym: t.sym(), span: s }, args: List::EMPTY }]);
                ExprKind::Path(Path { segs, span: s })
            }
            KwForall | KwExists => {
                self.bump();
                return self.quantifier(t.kind == KwForall, s);
            }
            _ => return self.foreign_operand(),
        };
        Ok(self.mk(kind, s))
    }
    fn quantifier(&mut self, forall: bool, s: Span) -> R<ExprId> {
        let mut vars = vec![];
        loop {
            let from = vars.len();
            loop {
                vars.push((self.ident()?, ExprId::NONE));
                if !self.eat(Comma) {
                    break;
                }
            }
            self.expect(KwIn)?;
            let range = self.prec(PREC_RANGE)?;
            vars[from..].iter_mut().for_each(|v| v.1 = range);
            if !self.eat(Comma) {
                break;
            }
        }
        self.expect(Colon)?;
        let mut body = self.prec(PREC_IMPLIES)?;
        for (i, (var, range)) in vars.into_iter().enumerate().rev() {
            body = self.mk(ExprKind::Quant { forall, var, range, body }, if i == 0 { s } else { var.span });
        }
        Ok(body)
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
        if self.line_break() || matches!(self.peek(), RBrace | RParen | RBracket | Comma | Semi | Eof | KwElse | KwCatch | GroupClose) { Ok(ExprId::NONE) } else { self.expr() }
    }
    fn int(&mut self, t: Token) -> R<ExprKind> {
        let raw = t.sym().as_str().as_bytes();
        let (radix, skip) = match raw {
            [b'0', b'x', ..] => (16, 2),
            [b'0', b'b', ..] => (2, 2),
            [b'0', b'o', ..] => (8, 2),
            _ => (10, 0),
        };
        let mut value = 0u64;
        let mut digits = 0;
        let mut i = skip;
        while i < raw.len() {
            let c = raw[i];
            if c != b'_' {
                let Some(d) = (c as char).to_digit(radix) else { break };
                digits += 1;
                let Some(v) = value.checked_mul(radix as u64).and_then(|v| v.checked_add(d as u64)) else {
                    return self.err("E0014", t.span(), "this integer does not fit in 64 bits");
                };
                value = v;
            }
            i += 1;
        }
        if digits == 0 {
            return self.err("E0014", t.span(), "this integer has no digits");
        }
        if i == raw.len() {
            return Ok(ExprKind::Int { value, suffix: sym::EMPTY });
        }
        let suffix = &t.sym().as_str()[i..];
        match suffix {
            "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize" => Ok(ExprKind::Int { value, suffix: Symbol::intern(suffix) }),
            _ => self.err("E0014", t.span(), format!("`{suffix}` is not an integer type; suffixes are `i32`, `u8` and so on")),
        }
    }
    fn float(&mut self, t: Token) -> R<ExprKind> {
        let raw = t.sym().as_str().replace('_', "");
        let (n, suffix) = match raw.find('f') {
            Some(i) => (&raw[..i], Symbol::intern(&raw[i..])),
            None => (&raw[..], sym::EMPTY),
        };
        match (n.parse::<f64>(), n.parse::<f32>()) {
            (Ok(_), Ok(v)) if suffix == sym::F32 => Ok(ExprKind::Float { bits: (v as f64).to_bits(), single: v.to_bits(), suffix }),
            (Ok(v), Ok(single)) if matches!(suffix, sym::EMPTY | sym::F64 | sym::F16) => Ok(ExprKind::Float { bits: v.to_bits(), single: dream_base::half::single_with_side(n, v, single).to_bits(), suffix }),
            _ => self.err("E0014", t.span(), "this is not a valid float literal"),
        }
    }
    fn interp(&mut self) -> R<ExprKind> {
        let mut parts = vec![InterpPart::Lit(self.bump().sym())];
        loop {
            if matches!(self.peek(), StrMid | StrTail | FmtSpec) {
                let s = self.prev;
                return self.err("E0020", s, "empty `{}` in a string; name a value, or write `\\{\\}` for the characters");
            }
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
                _ => return self.unexpected(CLOSING),
            }
        }
        parts.retain(|p| !matches!(p, InterpPart::Lit(s) if *s == sym::EMPTY));
        Ok(ExprKind::Interp(self.ast.interp.extend(parts)))
    }
    fn array(&mut self) -> R<ExprKind> {
        self.bump();
        let from = self.exprs.len();
        let mut count = ExprId::NONE;
        self.within(false, |p| p.separated(RBracket, false, |p| {
            let is_place = p.at(KwMut);
            let e = p.tuple_part()?;
            if !is_place && count.is_none() && p.eat(Semi) {
                count = p.expr()?;
            }
            Ok(e)
        }, |p, e| p.exprs.push(e)))?;
        self.expect(RBracket)?;
        if count.is_some() {
            if self.exprs.len() != from + 1 {
                return self.err("E0021", self.prev, "`[value; count]` takes one value");
            }
            return Ok(ExprKind::Repeat(self.exprs.pop().unwrap(), count));
        }
        Ok(ExprKind::Array(self.ast.expr_lists.commit(&mut self.exprs, from)))
    }
    fn struct_lit(&mut self, path: Path, s: Span) -> R<ExprId> {
        let from = self.inits.len();
        let mut base = ExprId::NONE;
        self.delimited(LBrace, true, |p| {
            if p.eat(DotDot) {
                base = p.expr()?;
                return Ok(None);
            }
            if p.at(KwGhost) && p.nth(1).kind == Ident {
                p.ghost_in_a_literal();
            }
            let shorthand = if p.at(KwMove) && p.nth(1).kind == Ident { p.mode() } else { Mode::Read };
            let name = p.member_name()?;
            if shorthand == Mode::Read && (p.eat(Colon) || p.at(Eq) && p.field_with_equals()) {
                let mode = p.mode();
                return Ok(Some(FieldInit { name, mode, value: p.expr()? }));
            }
            let segs = p.ast.segs.extend([PathSeg { name, args: List::EMPTY }]);
            let value = p.ast.exprs.push(Expr { kind: ExprKind::Path(Path { segs, span: name.span }), span: name.span });
            Ok(Some(FieldInit { name, mode: shorthand, value }))
        }, |p, f| p.inits.extend(f))?;
        let fields = self.ast.field_inits.commit(&mut self.inits, from);
        Ok(self.mk(ExprKind::Struct { path, fields, base }, s))
    }
    fn if_expr(&mut self) -> R<ExprId> {
        let mut chain = vec![];
        let mut els = ExprId::NONE;
        let mut foreign = false;
        loop {
            let s = if foreign { self.prev } else { self.expect(KwIf)?.span() };
            let cond = self.in_head(|p| p.expr())?;
            let then = self.block()?;
            chain.push((s, cond, then));
            foreign = self.at(Ident) && self.else_if_word();
            if foreign {
                continue;
            }
            if !self.eat(KwElse) {
                break;
            }
            if !self.at(KwIf) {
                els = self.block()?;
                break;
            }
            if chain.len() as u32 >= MAX_ELSE_IF {
                let s = self.span();
                return self.err("E0016", s, format!("more than {MAX_ELSE_IF} `else if` branches; use `match`"));
            }
        }
        while let Some((s, cond, then)) = chain.pop() {
            els = self.mk(ExprKind::If { cond, then, els }, s);
        }
        Ok(els)
    }
    fn arms(&mut self) -> R<List<Arm>> {
        let from = self.arms.len();
        if !self.at(LBrace) {
            self.missing_body()?;
        }
        self.delimited(LBrace, true, |p| {
            let start = p.i;
            let pat = p.pattern()?;
            if p.at(Comma) {
                p.listed_patterns()?;
            }
            let guard = if p.eat(KwIf) { p.in_head(|p| p.expr())? } else { ExprId::NONE };
            if !p.eat(FatArrow) {
                p.arm_arrow(start)?;
            }
            Ok(Arm { pat, guard, body: p.arm_body()? })
        }, |p, a| p.arms.push(a))?;
        Ok(self.ast.arms.commit(&mut self.arms, from))
    }
    fn arm_body(&mut self) -> R<ExprId> {
        let s = self.span();
        let kind = if self.at_expect() {
            self.bump();
            StmtKind::Expect(self.expr()?)
        } else if matches!(self.peek(), KwAssert | KwAssume) {
            self.stmt()?.kind
        } else {
            return self.expr();
        };
        let from = self.stmts.len();
        self.stmts.push(Stmt { kind, span: self.spanning(s) });
        let stmts = self.ast.stmts.commit(&mut self.stmts, from);
        Ok(self.mk(ExprKind::Block { stmts, tail: ExprId::NONE }, s))
    }
    fn at_expect(&self) -> bool {
        let (t, next) = (self.tok(), self.nth(1));
        t.kind == Ident && t.sym() == word::EXPECT && (!next.nl && !matches!(next.kind, Dot | Eq | LParen | RBrace | Comma) || next.kind == LParen && next.ws)
    }
    fn loop_expr(&mut self, label: Name) -> R<ExprKind> {
        if !matches!(self.peek(), KwLoop | KwWhile | KwFor) {
            return self.unexpected("`for`, `while` or `loop` after the label");
        }
        Ok(match self.bump().kind {
            KwLoop => {
                let specs = self.loop_specs()?;
                ExprKind::Loop { label, specs, body: self.block()? }
            }
            KwWhile => {
                let cond = self.in_head(|p| p.expr())?;
                let specs = self.loop_specs()?;
                ExprKind::While { label, cond, specs, body: self.block()? }
            }
            KwFor => {
                let first = self.i;
                let tuple = self.at(LParen) && self.token_at(self.cur.close_index().saturating_add(1)).kind != KwIn;
                if tuple || !matches!(self.peek(), Ident | LParen | LBracket | KwMut | KwType | KwMacro | GroupOpen) {
                    return self.foreign_loop(first);
                }
                let pat = self.pattern()?;
                if !self.at(KwIn) {
                    return self.foreign_loop(first);
                }
                self.bump();
                let mode = self.mode();
                let iter = self.in_head(|p| p.expr())?;
                let specs = self.loop_specs()?;
                ExprKind::For { label, pat, iter, mode, specs, body: self.block()? }
            }
            _ => unreachable!(),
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
        if !self.at(LBrace) {
            self.missing_body()?;
        }
        let s = self.expect(LBrace)?.span();
        self.within(true, |p| p.block_rest(s))
    }
    pub(crate) fn block_rest(&mut self, s: Span) -> R<ExprId> {
        let (stmts, tail) = self.stmts_until(RBrace);
        self.expect(RBrace)?;
        Ok(self.mk(ExprKind::Block { stmts, tail }, s))
    }
    pub fn block_contents(&mut self) -> ExprId {
        let s = self.span();
        let (stmts, tail) = self.stmts_until(Eof);
        if stmts.is_empty() && tail.is_some() { tail } else { self.mk(ExprKind::Block { stmts, tail }, s) }
    }
    pub fn for_head(&mut self) -> R<(PatId, ExprId)> {
        let pat = self.pattern()?;
        self.expect(KwIn)?;
        Ok((pat, self.head_expr()?))
    }
    pub fn head_expr(&mut self) -> R<ExprId> {
        self.in_head(|p| p.expr())
    }
    pub fn stmts_until(&mut self, close: TokenKind) -> (List<Stmt>, ExprId) {
        let from = self.stmts.len();
        let mut ended = false;
        let mut groups = 0;
        while !self.at(close) && !self.at_end() {
            match self.peek() {
                Semi => {
                    self.bump();
                    ended = true;
                    continue;
                }
                GroupOpen if self.group_fills_slot(true) => {
                    self.bump();
                    groups += 1;
                    continue;
                }
                GroupClose if groups > 0 => {
                    self.bump();
                    groups -= 1;
                    continue;
                }
                _ => {}
            }
            let at = self.i;
            let cx = self.cx;
            match self.stmt() {
                Ok(st) => {
                    self.stmts.push(st);
                    ended = false;
                    while !self.at(close) && !self.tok().nl && !matches!(self.peek(), Semi | Eof | GroupOpen | GroupClose) {
                        let before = self.i;
                        match self.stray(at) {
                            Some(Ok(())) if self.i > before => continue,
                            Some(Err(())) => {}
                            _ => _ = self.unexpected::<()>("a new line after this statement"),
                        }
                        if self.i == before {
                            self.bump();
                        }
                        self.cx = cx;
                        if !self.cur.nl {
                            self.sync_line();
                        }
                        break;
                    }
                }
                Err(()) => {
                    self.cx = cx;
                    if self.i == at {
                        self.bump();
                    }
                    if !self.tok().nl {
                        self.sync_line();
                    }
                    if self.tok().kind.is_close() && !self.at(close) {
                        self.bump();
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

    pub fn stmt(&mut self) -> R<Stmt> {
        let s = self.span();
        let t = self.tok();
        let ghost = t.kind == KwGhost && self.nth(1).kind != KwFn;
        if ghost {
            self.bump();
        }
        let t = self.tok();
        let kind = match t.kind {
            _ if ghost && !matches!(t.kind, KwLet | KwVar) => StmtKind::Ghost(self.expr()?),
            KwLet | KwVar => {
                self.bump();
                let names_place = t.kind == KwLet && self.at(KwMut) && self.nth(1).kind == Ident && self.nth(2).kind == Eq && self.nth(3).kind == KwMut;
                let mutable = t.kind == KwVar || self.at(KwMut) && !names_place;
                if self.at(KwMut) {
                    self.mutable_let(s, names_place);
                }
                let first = self.i;
                let pat = self.pattern()?;
                let ty = if self.at(Colon) && self.nth(1).kind != Eq {
                    self.bump();
                    self.ty()?
                } else if self.at(Eq) || self.cur.nl || matches!(self.peek(), Semi | RBrace | Eof | GroupClose | GroupOpen) {
                    TyId::NONE
                } else {
                    self.declaration(s, pat, first)?
                };
                let mut init = ExprId::NONE;
                let mut els = ExprId::NONE;
                let mut place = false;
                if self.eat(Eq) {
                    if self.at(KwMut) {
                        let m = self.bump().span();
                        place = true;
                        if mutable || ghost {
                            let d = Diag::error("E0024", s.to(m), "a place that is changed under a name of its own is named with `let`: `let name = mut place`");
                            self.diags.push(if ghost { d } else { d.replace(t.span(), "let") });
                        }
                    }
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
                } else if !ghost && !matches!(self.ast.pats[pat].kind, PatKind::Bind { sub: PatId::NONE, .. }) {
                    let d = Diag::error("E0010", self.ast.pats[pat].span, "a pattern takes a value apart, and here is none");
                    self.diags.push(d.note("only a variable with a name of its own can get its value later: `let name: Type`"));
                }
                StmtKind::Let { pat, mutable, ty, init, els, ghost, place }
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
                if self.at(Bang) && !self.cur.ws && self.nth(1).kind == LParen {
                    self.assert_macro();
                }
                let cond = self.expr()?;
                let by = if self.eat_word(word::BY) { self.expr()? } else { ExprId::NONE };
                StmtKind::Assert { cond, by }
            }
            KwAssume => {
                self.bump();
                StmtKind::Assume(self.expr()?)
            }
            _ if self.at_expect() => {
                let called = self.nth(1).kind == LParen;
                self.bump();
                let checked = self.expr()?;
                if !called && self.at(Comma) && self.nth(1).kind == Str {
                    self.message_of_expect();
                }
                StmtKind::Expect(checked)
            }
            k if ((k < Ident || matches!(k, At | Ident)) && self.at_item()) => StmtKind::Item(self.item_within()?),
            _ => {
                let e = self.expr()?;
                if self.in_law && self.eat_word(word::BY) { StmtKind::Step { goal: e, by: self.expr()? } } else { StmtKind::Expr(e) }
            }
        };
        Ok(Stmt { kind, span: self.spanning(s) })
    }
}
