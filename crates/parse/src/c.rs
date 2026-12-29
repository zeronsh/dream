use super::*;
use dream_ast::attribute::{C_IMPORT, C_KEPT, C_NUMBER, C_OPAQUE, C_STRUCT, C_UNION};
use token::link_brackets;

pub(crate) const INTRINSICS: &str = "std.intrinsics";
const C: &str = "std.c";
const LAST_ERRORS: [(&str, &str); 3] = [("Errno", "last_errno"), ("WinError", "last_win_error"), (THROWN, "last_thrown")];
const THROWN: &str = "Thrown";
const MORE: &str = "...";
pub const OF_THE_PAGE: &str = "dream";
const AT_HOME: [(&str, &str); 11] = [
    ("Eq", "std.traits"),
    ("BitOr", "std.traits"),
    ("BitAnd", "std.traits"),
    ("BitXor", "std.traits"),
    ("Debug", "std.fmt"),
    ("Fmt", "std.fmt"),
    ("shown_number", C),
    ("shown_flags", C),
    ("member_of", C),
    ("change_member", C),
    ("empty_union", C),
];

pub fn is_of_the_page(library: Symbol) -> bool {
    library.as_str() == OF_THE_PAGE
}

#[derive(Clone, Copy)]
pub(crate) struct Library {
    name: Symbol,
    needs: Option<List<TyId>>,
    is_block: bool,
}

#[derive(Clone, Copy)]
pub(crate) enum Given {
    Value,
    Address,
    Changed,
    Slice,
    Text,
    Callback(u64),
    User(Name),
}

struct Failure {
    ty: TyId,
    cond: ExprId,
}

pub(crate) struct Weave {
    toks: Vec<Token>,
    span: Span,
}
impl Weave {
    pub(crate) fn new(span: Span) -> Weave {
        Weave { toks: vec![], span }
    }
    pub(crate) fn text(&mut self, text: &str) -> &mut Weave {
        let lexed = lexer::lex(text, 0).tokens;
        self.toks.extend(lexed.into_iter().filter(|t| t.kind != Eof).enumerate().map(|(i, mut t)| {
            t.nl &= i > 0 || text.starts_with('\n');
            if t.kind == Ident
                && let Some((name, home)) = AT_HOME.iter().find(|n| n.0 == t.sym().as_str())
            {
                t.val = at_home(name, home).0;
            }
            Token { lo: self.span.lo, hi: self.span.hi, ..t }
        }));
        self
    }
    pub(crate) fn written(&mut self, toks: &[Token]) -> &mut Weave {
        self.toks.extend(toks.iter().map(|t| Token { nl: false, ..*t }));
        self
    }
    pub(crate) fn string(&mut self, text: Symbol) -> &mut Weave {
        self.toks.push(Token::synth(Str, text, self.span));
        self
    }
    pub(crate) fn name(&mut self, name: Name) -> &mut Weave {
        self.toks.push(Token::synth(Ident, name.sym, name.span));
        self
    }
}

pub(crate) fn at_home(name: &str, home: &str) -> Symbol {
    Symbol::intern(&format!("{name}#{home}"))
}

impl Parser<'_> {
    pub(crate) fn at_foreign(&self, i: usize) -> bool {
        let (t, next) = (self.token_at(i), self.token_at(i + 1));
        t.kind == Ident && t.val == sym::FOREIGN.0 && !next.nl && ((matches!(next.kind, Str | KwFn | LBrace) || next.kind == KwLet && self.token_at(i + 2).kind == Ident) || self.at_type_of_c(i + 1))
    }
    fn at_type_of_c(&self, i: usize) -> bool {
        let t = self.token_at(i);
        matches!(t.kind, KwStruct | KwEnum | KwType) || t.kind == Ident && t.val == sym::UNION.0 && self.token_at(i + 1).kind == Ident
    }
    pub(crate) fn foreign_type(&mut self, attrs: List<Attr>, is_pub: bool, start: usize, s: Span) -> R<Option<(Name, ItemKind)>> {
        if !self.at_foreign(self.i) || !self.at_type_of_c(self.i + 1) {
            return Ok(None);
        }
        self.bump();
        self.ast.speaks_c = true;
        let mut items = vec![];
        self.member(Library { name: sym::EMPTY, needs: None, is_block: false }, (attrs, is_pub, start, s), &mut items)?;
        if self.as_written {
            let own = items.last().map(|i| self.ast.items[*i]);
            self.ast.items.raw.pop();
            return Ok(own.map(|i| (i.name, i.kind)));
        }
        let items = self.ast.item_lists.extend(items);
        Ok(Some((Name { sym: sym::EMPTY, span: s }, ItemKind::Foreign { library: sym::EMPTY, alone: true, items })))
    }
    pub(crate) fn foreign_block_or_fn(&mut self, s: Span) -> R<(Name, ItemKind)> {
        let word = self.bump().span();
        self.ast.speaks_c |= !(self.at(Str) && is_of_the_page(self.tok().sym()));
        if self.at(KwFn) {
            return self.func(FnFlavor::Normal);
        }
        if self.at(LBrace) {
            let d = Diag::error("E0717", word, "a `foreign` block names its library: `foreign \"c\" { .. }`");
            self.report(d);
            return Err(());
        }
        let library = self.bump();
        let mut needs = None;
        if self.eat(KwNeeds) {
            needs = Some(self.needs_or_none()?);
        }
        let library = Library { name: library.sym(), needs, is_block: true };
        let mut items = vec![];
        self.expect(LBrace)?;
        self.within(true, |p| {
            while !p.at(RBrace) && !p.at_end() {
                if p.eat(Semi) {
                    continue;
                }
                let (at, stmts, made) = (p.i, p.ast.stmts.raw.len(), p.ast.items.len());
                if p.member_of(library, &mut items).is_err() {
                    p.drop_items(stmts, made);
                    items.retain(|i: &ItemId| (i.0 as usize) < made);
                    p.recover_item(at);
                }
            }
            Ok(())
        })?;
        self.expect(RBrace)?;
        let items = self.ast.item_lists.extend(items);
        Ok((Name { sym: sym::EMPTY, span: s }, ItemKind::Foreign { library: library.name, alone: false, items }))
    }
    fn needs_or_none(&mut self) -> R<List<TyId>> {
        let l = self.services()?;
        let nothing = matches!(self.ast.ty_lists[l], [t] if self.ast.tys[t].kind == TyKind::Tuple(List::EMPTY));
        Ok(if nothing { List::EMPTY } else { l })
    }

    fn member_of(&mut self, library: Library, out: &mut Vec<ItemId>) -> R<()> {
        let (s, start) = (self.span(), self.i);
        let attrs = self.attrs()?;
        let is_pub = self.eat(KwPub);
        self.member(library, (attrs, is_pub, start, s), out)
    }
    fn member(&mut self, library: Library, (attrs, is_pub, start, s): (List<Attr>, bool, usize, Span), out: &mut Vec<ItemId>) -> R<()> {
        let t = self.tok();
        let (mut mark, mut known) = (None, None);
        let (name, kind) = match t.kind {
            KwFn => {
                mark = Some(C_IMPORT);
                let (name, kind, place) = self.foreign_fn(library, attrs)?;
                known = place;
                (name, kind)
            }
            KwStruct => {
                mark = Some(C_STRUCT);
                let (name, kind) = self.strukt(false)?;
                if let ItemKind::Struct { fields, .. } = kind
                    && !self.as_written
                    && self.has_bits(fields)
                {
                    let is_packed = self.ast.attrs[attrs].iter().any(|a| a.name.sym == sym::PACKED);
                    return self.with_bits(name, fields, is_packed, (attrs, is_pub, start, s), out);
                }
                (name, kind)
            }
            KwType if self.nth(1).kind == Ident && matches!(self.nth(2).kind, LBrace | Lt) && !self.nth(2).nl => {
                if library.is_block {
                    return self.err("E0717", t.span(), "a type of a library has no fields that are known here: `type Name` alone, or `struct Name { .. }` where C shows them");
                }
                mark = Some(C_KEPT);
                self.record(false)?
            }
            KwType => {
                self.bump();
                let name = self.ident()?;
                if self.eat(Eq) {
                    (name, ItemKind::TypeAlias { generics: Generics::default(), ty: self.ty()?, bounds: List::EMPTY })
                } else {
                    mark = Some(C_OPAQUE);
                    (name, ItemKind::Struct { generics: Generics::default(), fields: List::EMPTY, invariants: List::EMPTY, linear: false, tuple: false })
                }
            }
            KwConst => self.item_kind(s)?,
            KwLet => self.variable(library, attrs)?,
            KwEnum => {
                let is_flags = |a: &Attr| says(a.name.sym, sym::FLAGS) && a.args.is_empty();
                let flags = self.ast.attrs[attrs].iter().any(is_flags);
                if let Some(a) = self.ast.attrs[attrs].iter().find(|a| !is_flags(a)).copied() {
                    self.report(Diag::error("E0104", a.span, "an `enum` of C knows only `@flags`"));
                }
                return self.numbers(flags, (attrs, is_pub, start, s), out);
            }
            Ident if t.val == sym::UNION.0 && self.nth(1).kind == Ident => {
                self.bump();
                return self.union((attrs, is_pub, start, s), out);
            }
            _ => return self.unexpected("what C has: `fn`, `type`, `struct`, `union`, `enum`, `const` or `let`"),
        };
        let attrs = match mark {
            Some(mark) if !self.as_written => {
                let args = known.map(|(symbol, by_address)| [ExprKind::Str(symbol), ExprKind::Int { value: by_address, suffix: sym::EMPTY }].map(|e| self.made(e, name.span)));
                let args = self.ast.expr_lists.extend(args.into_iter().flatten().collect::<Vec<_>>());
                self.marked_with(attrs, mark, args, name.span)
            }
            _ => attrs,
        };
        let tokens = TokenRange { start: start as u32, end: self.i as u32 };
        out.push(self.ast.items.push(Item { kind, name, span: self.spanning(s), is_pub, attrs, tokens }));
        Ok(())
    }
    pub(crate) fn marked(&mut self, attrs: List<Attr>, mark: Symbol, span: Span) -> List<Attr> {
        self.marked_with(attrs, mark, List::EMPTY, span)
    }
    pub(crate) fn marked_with(&mut self, attrs: List<Attr>, mark: Symbol, args: List<ExprId>, span: Span) -> List<Attr> {
        let mark = Attr { name: Name { sym: mark, span }, args, arguments: TokenRange::default(), applied: true, refused: false, span };
        let all: Vec<Attr> = self.ast.attrs[attrs].iter().copied().chain([mark]).collect();
        self.ast.attrs.extend(all)
    }

    pub(crate) fn made(&mut self, kind: ExprKind, span: Span) -> ExprId {
        self.ast.exprs.push(Expr { kind, span })
    }
    pub(crate) fn made_path(&mut self, name: Symbol, span: Span) -> Path {
        let start = self.ast.segs.raw.len() as u32;
        self.ast.segs.raw.push(PathSeg { name: Name { sym: name, span }, args: List::EMPTY });
        Path { segs: List::new(start, 1), span }
    }
    pub(crate) fn made_name(&mut self, name: Symbol, span: Span) -> ExprId {
        let path = self.made_path(name, span);
        self.made(ExprKind::Path(path), span)
    }
    pub(crate) fn made_call(&mut self, name: Symbol, args: &[(Mode, ExprId)], span: Span) -> ExprId {
        let callee = self.made_name(name, span);
        let args = self.ast.args.extend(args.iter().map(|(mode, value)| Arg { name: Name::NONE, mode: *mode, value: *value }));
        self.made(ExprKind::Call { callee, args }, span)
    }
    fn made_let(&mut self, name: Name, mutable: bool, ty: TyId, init: ExprId) -> Stmt {
        let pat = self.ast.pats.push(Pat { kind: PatKind::Bind { name, mode: Mode::Read, sub: PatId::NONE }, span: name.span });
        Stmt { kind: StmtKind::Let { pat, mutable, ty, init, els: ExprId::NONE, ghost: false, place: false }, span: name.span }
    }
    pub(crate) fn made_block(&mut self, stmts: Vec<Stmt>, tail: ExprId, span: Span) -> ExprId {
        let stmts = self.ast.stmts.extend(stmts);
        self.made(ExprKind::Block { stmts, tail }, span)
    }
    fn made_ty(&mut self, name: Symbol, args: &[TyId], span: Span) -> TyId {
        let args = self.ast.generic_args.extend(args.iter().map(|t| GenericArg::Ty(*t)).collect::<Vec<_>>());
        let start = self.ast.segs.raw.len() as u32;
        self.ast.segs.raw.push(PathSeg { name: Name { sym: name, span }, args });
        self.ast.tys.push(Ty { kind: TyKind::Path(Path { segs: List::new(start, 1), span }), span })
    }

    fn is_optional(&self, attrs: List<Attr>) -> bool {
        self.ast.attrs[attrs].iter().any(|a| a.name.sym == sym::OPTIONAL)
    }
    fn symbol(&mut self, attrs: List<Attr>, name: Name, library: Library) -> Symbol {
        let given = self.ast.attrs[attrs].iter().find(|a| a.name.sym == sym::SYMBOL).copied();
        let given = given.and_then(|a| match self.ast.expr_lists[a.args] {
            [e] => if let ExprKind::Str(s) = self.ast.exprs[e].kind { Some(s) } else { None },
            _ => None,
        });
        let may_miss = if self.is_optional(attrs) { "?" } else { "" };
        Symbol::intern(&format!("{}@{}{may_miss}", given.unwrap_or(name.sym), library.name))
    }

    pub(crate) fn foreign_fn_ty(&mut self) -> R<TyKind> {
        self.ast.speaks_c = true;
        let s = self.bump().span();
        let written = self.fn_ty()?;
        let TyKind::Fn { params, ret, needs, fails, .. } = written else { return Err(()) };
        let clause = self.ast.ty_lists[needs].first().or(self.ast.ty_lists[fails].first()).copied();
        if let Some(t) = clause {
            let s = self.ast.tys[t].span;
            return self.err("E0717", s, "the type of a C function has no clauses: C knows neither services nor errors");
        }
        if self.as_written {
            return Ok(written);
        }
        let mut given = vec![];
        for p in self.ast.fn_ty_params[params].to_vec() {
            given.push(match self.ast.tys[p.ty].kind {
                TyKind::View(inner) => self.made_ty(sym::PTR, &[inner], s),
                _ if p.mode == Mode::Mut => self.made_ty(sym::PTR, &[p.ty], s),
                _ => p.ty,
            });
        }
        let t = self.type_of_c_function(given, ret, s);
        Ok(self.ast.tys[t].kind)
    }
    fn type_of_c_function(&mut self, given: Vec<TyId>, ret: TyId, s: Span) -> TyId {
        let given = self.ast.ty_lists.extend(given);
        let given = self.ast.tys.push(Ty { kind: TyKind::Tuple(given), span: s });
        let ret = if ret.is_some() { ret } else { self.ast.tys.push(Ty { kind: TyKind::Tuple(List::EMPTY), span: s }) };
        self.made_ty(at_home("Function", C), &[given, ret], s)
    }
    fn function_that_may_miss(&mut self, name: Name, symbol: Symbol, given: &[(Name, Given)], written: &[Param], result: TyId) -> R<(Name, ItemKind)> {
        let mut tys = vec![];
        for ((at, how), p) in given.iter().zip(written) {
            tys.push(match (how, self.ast.tys[p.ty].kind) {
                (Given::Value, _) => p.ty,
                (Given::Changed, _) => self.made_ty(sym::PTR, &[p.ty], at.span),
                (Given::Address, TyKind::View(inner)) => self.made_ty(sym::PTR, &[inner], at.span),
                _ => return self.err("E0717", at.span, "a function that may be missing is called through its address, which takes only what C has: write `ptr<T>` for memory and `foreign fn(..)` for a callback"),
            });
        }
        let s = name.span;
        let function = self.type_of_c_function(tys, result, s);
        let ret = self.made_ty(at_home("Option", "std.option"), &[function], s);
        let symbol = self.made(ExprKind::Str(symbol), s);
        let place = self.made_call(at_home("foreign_place", INTRINSICS), &[(Mode::Read, symbol)], s);
        let found = self.made_call(at_home("found", C), &[(Mode::Read, place)], s);
        let body = self.made_block(vec![], found, s);
        let decl = FnDecl { flavor: FnFlavor::Normal, generics: Generics::default(), params: List::EMPTY, ret, from: List::EMPTY, needs: List::EMPTY, fails: List::EMPTY, fails_from: List::EMPTY, requires: List::EMPTY, ensures: List::EMPTY, body, body_tokens: TokenRange::default() };
        Ok((name, ItemKind::Fn(decl)))
    }

    fn foreign_fn(&mut self, library: Library, attrs: List<Attr>) -> R<(Name, ItemKind, Option<(Symbol, u64)>)> {
        self.expect(KwFn)?;
        let name = self.ident()?;
        let mut generics = self.generics()?;
        let from = self.params.len();
        let mut outs: Vec<Param> = vec![];
        let mut given: Vec<(Name, Given)> = vec![];
        let mut variadic = None;
        let mut callback: Option<Name> = None;
        let mut written: Vec<Param> = vec![];
        self.delimited(LParen, false, |p| {
            if p.at(DotDot) && p.nth(1).kind == Dot {
                let s = p.bump().span();
                p.bump();
                variadic = Some(p.spanning(s));
                let ty = p.made_ty(Symbol::intern(MORE), &[], s);
                written.push(Param { name: Name { sym: Symbol::intern(MORE), span: s }, mode: Mode::Read, ty, from: List::EMPTY, default: ExprId::NONE });
                return Ok(None);
            }
            if let Some(s) = variadic {
                return p.err("E0717", s, "`...` stands at the end of the parameters");
            }
            let first = p.span();
            let is_out = p.at_word(sym::OUT_WORD) && p.nth(1).kind == Ident;
            if is_out {
                p.bump();
            }
            let mode = p.mode();
            let name = p.ident()?;
            let shown = written.len();
            written.push(Param { name: if is_out { Name { sym: name.sym, span: first } } else { name }, mode, ty: TyId::NONE, from: List::EMPTY, default: ExprId::NONE });
            if says(name.sym, sym::USER) && !p.at(Colon) {
                given.push((name, Given::User(name)));
                written[shown].ty = p.made_ty(name.sym, &[], name.span);
                return Ok(None);
            }
            p.expect(Colon)?;
            let is_of_c = p.at_word(sym::FOREIGN);
            let mut ty = p.ty()?;
            written[shown].ty = ty;
            let from = if is_out { List::EMPTY } else { p.from_clause()? };
            written[shown].from = from;
            if let TyKind::Fn { params, .. } = p.ast.tys[ty].kind
                && !is_of_c
            {
                let (at, rest) = p.without_user(ty, params)?;
                if callback.replace(name).is_some() {
                    return p.err("E0720", name.span, "C passes one `user` pointer, which can carry one callback");
                }
                ty = rest;
                given.push((name, Given::Callback(at)));
                let default = ExprId::NONE;
                return Ok(Some(Param { name, mode, ty, from, default }));
            }
            let how = match (mode, p.ast.tys[ty].kind) {
                _ if is_out => Given::Changed,
                (_, TyKind::Slice(_)) => Given::Slice,
                (Mode::Mut, _) => Given::Changed,
                (_, TyKind::View(inner)) => {
                    ty = inner;
                    Given::Address
                }
                (_, TyKind::Path(path)) if p.ast.single_ident(path).is_some_and(|n| says(n.sym, sym::STR)) => Given::Text,
                _ => Given::Value,
            };
            given.push((name, how));
            let default = if p.eat(Eq) { p.expr()? } else { ExprId::NONE };
            written[shown].default = default;
            let param = Param { name, mode, ty, from, default };
            if is_out {
                outs.push(param);
                return Ok(None);
            }
            Ok(Some(param))
        }, |p, x| p.params.extend(x))?;
        let end = self.prev;
        for (name, how) in &mut given {
            if let Given::User(carried) = how {
                let Some(c) = callback else {
                    return self.err("E0720", name.span, "`user` is the pointer that C passes on to a callback: a parameter of the type `fn(user, ..)` belongs to it");
                };
                *carried = c;
            }
        }
        if let Some(c) = callback
            && !given.iter().any(|g| matches!(g.1, Given::User(_)))
        {
            return self.err("E0720", c.span, format!("where does C take the pointer that it passes to `{}`? write `user` in its place among the parameters", c.sym));
        }
        if let Some(span) = variadic
            && !self.as_written
        {
            let more = Name { sym: Symbol::intern(MORE), span };
            let ty = self.made_ty(more.sym, &[], span);
            self.params.push(Param { name: more, mode: Mode::Read, ty, from: List::EMPTY, default: ExprId::NONE });
            let own = GenericParam { name: more, bounds: List::EMPTY, const_ty: TyId::NONE };
            let all: Vec<GenericParam> = self.ast.generic_params[generics.params].iter().copied().chain([own]).collect();
            generics.params = self.ast.generic_params.extend(all);
        }
        let params = self.ast.params.commit(&mut self.params, from);
        let result = if self.eat(Arrow) { self.ty()? } else { TyId::NONE };
        let from = if result.is_some() { self.from_clause()? } else { List::EMPTY };
        let mut needs = library.needs;
        let mut failures = vec![];
        let (mut requires, mut ensures) = (vec![], vec![]);
        loop {
            match self.peek() {
                KwNeeds => {
                    self.bump();
                    needs = Some(self.needs_or_none()?);
                }
                KwFails => {
                    self.bump();
                    let ty = self.ty()?;
                    if !self.eat_word(sym::WHEN) {
                        let s = self.ast.tys[ty].span;
                        if let TyKind::Path(p) = self.ast.tys[ty].kind
                            && self.ast.segs[p.segs].last().is_some_and(|l| l.name.sym.as_str() == THROWN)
                        {
                            failures.push(Failure { ty, cond: self.made_call(at_home("has_thrown", C), &[], s) });
                            continue;
                        }
                        return self.err("E0717", s, "C does not say when a function fails: write the condition, as in `fails Status when result != Status.OK`");
                    }
                    failures.push(Failure { ty, cond: self.in_head(|p| p.expr())? });
                }
                KwRequires => {
                    self.bump();
                    requires.push(self.in_head(|p| p.expr())?);
                }
                KwEnsures => {
                    self.bump();
                    ensures.push(self.in_head(|p| p.expr())?);
                }
                KwWhere => self.wheres(&mut generics)?,
                _ => break,
            }
        }
        if self.at(LBrace) {
            let s = self.span();
            return self.err("E0717", s, format!("`{}` is written in C and has no body here; a function of Dream that C calls is declared outside of the block, with `foreign fn`", name.sym));
        }
        if !self.cur.nl && !matches!(self.peek(), RBrace | Eof | Semi) {
            return self.unexpected("the next declaration on a line of its own");
        }
        let symbol = self.symbol(attrs, name, library);
        let waits = needs.is_some_and(|l| self.ast.ty_lists[l].iter().any(|t| matches!(self.ast.tys[*t].kind, TyKind::Path(p) if self.ast.single_ident(p).is_some_and(|n| says(n.sym, sym::IO)))));
        let refused = if variadic.is_some() { Some("takes any number of arguments") } else { callback.map(|_| "calls back") };
        if let Some(why) = refused.filter(|_| waits) {
            return self.err("E0717", name.span, format!("`{}` {why}, so it cannot run beside the other tasks: leave out `needs Io`", name.sym));
        }
        let is_optional = self.is_optional(attrs);
        if is_optional && (variadic.is_some() || !(failures.is_empty() && requires.is_empty() && ensures.is_empty())) {
            return self.err("E0717", name.span, format!("`{}` may be missing, so its name gives its address or `None`: it takes no `...` and has no clauses", name.sym));
        }
        if self.as_written {
            let params = self.ast.params.extend(written);
            let fails = self.ast.ty_lists.extend(failures.iter().map(|f| f.ty).collect::<Vec<_>>());
            let requires = self.ast.expr_lists.extend(requires.into_iter().chain(failures.iter().map(|f| f.cond)));
            let ensures = self.ast.expr_lists.extend(ensures);
            let needs = needs.unwrap_or(List::EMPTY);
            return Ok((name, ItemKind::Fn(FnDecl { flavor: FnFlavor::Normal, generics, params, ret: result, from, needs, fails, fails_from: List::EMPTY, requires, ensures, body: ExprId::NONE, body_tokens: TokenRange::default() }), None));
        }
        if is_optional {
            let (name, kind) = self.function_that_may_miss(name, symbol, &given, &written, result)?;
            return Ok((name, kind, None));
        }
        let is_far = given.iter().skip(64).any(|g| matches!(g.1, Given::Address));
        let is_plain = !is_far && variadic.is_none() && outs.is_empty() && failures.is_empty() && requires.is_empty() && !given.iter().any(|g| matches!(g.1, Given::Callback(_) | Given::User(_)));
        let by_address = given.iter().take(64).enumerate().map(|(i, g)| (matches!(g.1, Given::Address) as u64) << i).sum();
        let (ret, body) = self.crossing(name, symbol, &given, variadic, waits, &outs, result, &failures);
        let from = if ret.is_some() { from } else { List::EMPTY };
        let needs = needs.unwrap_or_else(|| {
            let t = self.made_ty(at_home("Foreign", C), &[], end);
            self.ast.ty_lists.extend([t])
        });
        let fails = self.ast.ty_lists.extend(failures.iter().map(|f| f.ty).collect::<Vec<_>>());
        let requires = self.ast.expr_lists.extend(requires);
        let ensures = self.ast.expr_lists.extend(ensures);
        Ok((name, ItemKind::Fn(FnDecl { flavor: FnFlavor::Normal, generics, params, ret, from, needs, fails, fails_from: List::EMPTY, requires, ensures, body, body_tokens: TokenRange::default() }), is_plain.then_some((symbol, by_address))))
    }

    fn without_user(&mut self, ty: TyId, params: List<FnTyParam>) -> R<(u64, TyId)> {
        let span = self.ast.tys[ty].span;
        let is_user = |a: &Ast, p: &FnTyParam| matches!(a.tys[p.ty].kind, TyKind::Path(path) if a.single_ident(path).is_some_and(|n| says(n.sym, sym::USER)));
        let all = self.ast.fn_ty_params[params].to_vec();
        let Some(at) = all.iter().position(|p| is_user(self.ast, p)) else {
            return self.err("E0720", span, "C calls the address of a function: write `foreign fn(..)` for its type, or `fn(user, ..)` where C passes on a pointer of the caller, which then carries a closure");
        };
        if self.as_written {
            return Ok((0, ty));
        }
        let rest: Vec<FnTyParam> = all.into_iter().filter(|p| !is_user(self.ast, p)).collect();
        let rest = self.ast.fn_ty_params.extend(rest);
        let mut kind = self.ast.tys[ty].kind;
        if let TyKind::Fn { params, .. } = &mut kind {
            *params = rest;
        }
        let is_view = |a: &Ast, p: &FnTyParam| matches!(a.tys[p.ty].kind, TyKind::View(_));
        let beyond = self.ast.fn_ty_params[rest].iter().skip(32).find(|p| is_view(self.ast, p)).map(|p| self.ast.tys[p.ty].span);
        if let Some(s) = beyond.or((at >= 64).then_some(span)) {
            return self.err("E0717", s, "of a callback of C only the first 32 parameters can be a `view`, and `user` is one of the first 64");
        }
        let views = self.ast.fn_ty_params[rest].iter().take(32).enumerate().map(|(i, p)| (is_view(self.ast, p) as u64) << i);
        let how = at as u64 | views.sum::<u64>() << 8;
        Ok((how, self.ast.tys.push(Ty { kind, span })))
    }
    fn tells_nothing_else(&self, f: &Failure) -> bool {
        let ExprKind::Binary(BinOp::Ne, a, b) = self.ast.exprs[f.cond].kind else { return false };
        [a, b].into_iter().any(|e| matches!(self.ast.exprs[e].kind, ExprKind::Path(p) if self.ast.single_ident(p).is_some_and(|n| says(n.sym, sym::RESULT))))
    }

    pub(crate) fn handed(&mut self, given: &[(Name, Given)]) -> Vec<ExprId> {
        let mut args = vec![];
        for &(name, how) in given {
            let s = name.span;
            let v = self.made_name(name.sym, s);
            args.push(match how {
                Given::Value => v,
                Given::Address => self.made_call(at_home("addr_of", INTRINSICS), &[(Mode::Read, v)], s),
                Given::Changed => self.made_call(at_home("addr_of_mut", INTRINSICS), &[(Mode::Mut, v)], s),
                Given::Slice => self.made_call(at_home("slice_ptr", INTRINSICS), &[(Mode::Read, v)], s),
                Given::Callback(at) => {
                    let at = self.made(ExprKind::Int { value: at, suffix: sym::EMPTY }, s);
                    self.made_call(at_home("foreign_closure", INTRINSICS), &[(Mode::Read, v), (Mode::Read, at)], s)
                }
                Given::User(callback) => {
                    let v = self.made_name(callback.sym, s);
                    self.made_call(at_home("addr_of", INTRINSICS), &[(Mode::Read, v)], s)
                }
                Given::Text => {
                    let bytes = self.made_call(at_home("str_bytes", INTRINSICS), &[(Mode::Read, v)], s);
                    self.made_call(at_home("slice_ptr", INTRINSICS), &[(Mode::Read, bytes)], s)
                }
            });
        }
        args
    }
    #[allow(clippy::too_many_arguments)]
    fn crossing(&mut self, name: Name, symbol: Symbol, given: &[(Name, Given)], variadic: Option<Span>, waits: bool, outs: &[Param], result: TyId, failures: &[Failure]) -> (TyId, ExprId) {
        let s = name.span;
        let mut stmts = vec![];
        for o in outs {
            let zero = self.made_call(at_home("zeroed", INTRINSICS), &[], o.name.span);
            stmts.push(self.made_let(o.name, true, o.ty, zero));
        }
        let args = self.handed(given);
        let args = self.ast.expr_lists.extend(args);
        let args = self.made(ExprKind::Tuple(args), s);
        let symbol = self.made(ExprKind::Str(symbol), s);
        let call = match variadic {
            Some(at) => {
                let more = self.made_name(Symbol::intern(MORE), at);
                self.made_call(at_home("foreign_variadic", INTRINSICS), &[(Mode::Read, symbol), (Mode::Read, args), (Mode::Read, more)], s)
            }
            None => self.made_call(at_home(if waits { "foreign_waits" } else { "foreign" }, INTRINSICS), &[(Mode::Read, symbol), (Mode::Read, args)], s),
        };
        let r = Name { sym: sym::RESULT, span: s };
        let unit = self.ast.tys.push(Ty { kind: TyKind::Tuple(List::EMPTY), span: s });
        stmts.push(self.made_let(r, false, if result.is_some() { result } else { unit }, call));
        for f in failures {
            let named = |t: TyId| if t.is_some() && let TyKind::Path(p) = self.ast.tys[t].kind { self.ast.segs[p.segs].last().map(|s| s.name.sym) } else { None };
            let span = self.ast.tys[f.ty].span;
            let of_thread = named(f.ty).filter(|_| named(result) != named(f.ty)).and_then(|n| LAST_ERRORS.iter().find(|e| e.0 == n.as_str()));
            let error = match of_thread {
                Some((_, function)) => self.made_call(at_home(function, C), &[], span),
                None => self.made_name(sym::RESULT, span),
            };
            let fail = self.made(ExprKind::Fail(error), span);
            let then = self.made_block(vec![], fail, span);
            let check = self.made(ExprKind::If { cond: f.cond, then, els: ExprId::NONE }, span);
            stmts.push(Stmt { kind: StmtKind::Expr(check), span });
        }
        let is_kept = result.is_some() && !failures.iter().any(|f| self.tells_nothing_else(f));
        let mut tys = vec![];
        let mut values = vec![];
        if is_kept {
            tys.push(result);
            values.push(self.made_name(sym::RESULT, s));
        }
        for o in outs {
            tys.push(o.ty);
            let v = self.made_name(o.name.sym, o.name.span);
            values.push(self.made(ExprKind::Move(v), o.name.span));
        }
        let (ty, tail) = match (&tys[..], &values[..]) {
            ([], _) => (TyId::NONE, ExprId::NONE),
            ([t], [v]) => (*t, *v),
            _ => {
                let kind = TyKind::Tuple(self.ast.ty_lists.extend(tys));
                let values = self.ast.expr_lists.extend(values);
                (self.ast.tys.push(Ty { kind, span: s }), self.made(ExprKind::Tuple(values), s))
            }
        };
        (ty, self.made_block(stmts, tail, s))
    }

    pub(crate) fn at_own_variable(&self) -> bool {
        self.at_foreign(self.i) && self.nth(1).kind == KwLet
    }
    fn word_of(&self, attrs: List<Attr>, name: &str) -> String {
        let all = &self.ast.attrs[attrs];
        let Some(a) = all.iter().find(|a| a.name.sym.as_str() == name) else { return String::new() };
        match self.ast.expr_lists[a.args] {
            [] => "yes".into(),
            [e] => match self.ast.exprs[e].kind {
                ExprKind::Str(s) => s.to_string(),
                ExprKind::Int { value, .. } => value.to_string(),
                _ => String::new(),
            },
            _ => String::new(),
        }
    }
    pub(crate) fn own_variable(&mut self, attrs: List<Attr>, is_pub: bool) -> R<(Name, ItemKind)> {
        self.bump();
        self.ast.speaks_c = true;
        self.bump();
        let name = self.ident()?;
        self.expect(Colon)?;
        let ty = self.ty()?;
        self.expect(Eq)?;
        let value = self.expr()?;
        if self.as_written {
            return Ok((name, ItemKind::Const { ty, value }));
        }
        let s = name.span;
        let mut words = vec![if is_pub { "pub".to_string() } else { String::new() }];
        words.extend(["symbol", "thread", "weak", "align", "section"].map(|w| self.word_of(attrs, w).replace('|', "")));
        if words[1].is_empty() {
            words[1] = name.sym.to_string();
        }
        let symbol = self.made(ExprKind::Str(Symbol::intern(&words.join("|"))), s);
        let of_thread = !words[2].is_empty();
        let place = self.made_call(at_home(if of_thread { "own_place_of_thread" } else { "own_place" }, INTRINSICS), &[(Mode::Read, symbol), (Mode::Read, value)], s);
        let ensures = if of_thread {
            List::EMPTY
        } else {
            let (result, one) = (self.made_name(sym::RESULT, s), self.made(ExprKind::Int { value: 1, suffix: sym::EMPTY }, s));
            let lasting = self.made_call(at_home("lasting", "std.memory"), &[(Mode::Read, result), (Mode::Read, one)], s);
            self.ast.expr_lists.extend([lasting])
        };
        let body = self.made_block(vec![], place, s);
        let ret = self.made_ty(sym::PTR, &[ty], s);
        let decl = FnDecl { flavor: FnFlavor::Normal, generics: Generics::default(), params: List::EMPTY, ret, from: List::EMPTY, needs: List::EMPTY, fails: List::EMPTY, fails_from: List::EMPTY, requires: List::EMPTY, ensures, body, body_tokens: TokenRange::default() };
        Ok((name, ItemKind::Fn(decl)))
    }

    fn variable(&mut self, library: Library, attrs: List<Attr>) -> R<(Name, ItemKind)> {
        self.expect(KwLet)?;
        let name = self.ident()?;
        self.expect(Colon)?;
        let ty = self.ty()?;
        let s = name.span;
        if self.as_written {
            return Ok((name, ItemKind::Const { ty, value: ExprId::NONE }));
        }
        let symbol = self.symbol(attrs, name, library);
        let symbol = self.made(ExprKind::Str(symbol), s);
        let place = self.made_call(at_home("foreign_place", INTRINSICS), &[(Mode::Read, symbol)], s);
        let body = self.made_block(vec![], place, s);
        let ret = self.made_ty(sym::PTR, &[ty], s);
        let flavor = FnFlavor::Normal;
        let decl = FnDecl { flavor, generics: Generics::default(), params: List::EMPTY, ret, from: List::EMPTY, needs: List::EMPTY, fails: List::EMPTY, fails_from: List::EMPTY, requires: List::EMPTY, ensures: List::EMPTY, body, body_tokens: TokenRange::default() };
        Ok((name, ItemKind::Fn(decl)))
    }

    pub(crate) fn woven(&mut self, mut w: Weave, tokens: TokenRange, attrs: &[(usize, Symbol)], out: &mut Vec<ItemId>) {
        w.toks.push(Token::synth(Eof, sym::EMPTY, w.span));
        let n = w.toks.len();
        link_brackets(&mut w.toks, 0..n);
        let first = self.ast.items.len();
        let first_attr = self.ast.attrs.raw.len();
        let mut p = Parser::new(self.ast, &w.toks, TokenRange { start: 0, end: n as u32 - 1 });
        let from = out.len();
        p.items(out);
        self.diags.extend(p.diags);
        self.ast.attrs.raw[first_attr..].iter_mut().for_each(|a| (a.applied, a.arguments) = (true, TokenRange::default()));
        for i in &mut self.ast.items.raw[first..] {
            i.tokens = tokens;
            if let ItemKind::Fn(f) = &mut i.kind {
                f.body_tokens = TokenRange::default();
            }
        }
        for (at, mark) in attrs {
            let Some(i) = out.get(from + at).copied() else { continue };
            let Item { attrs, name, .. } = self.ast.items[i];
            self.ast.items[i].attrs = self.marked(attrs, *mark, name.span);
        }
    }

    fn numbers(&mut self, flags: bool, (attrs, is_pub, first, s): (List<Attr>, bool, usize, Span), out: &mut Vec<ItemId>) -> R<()> {
        let start = self.i;
        self.expect(KwEnum)?;
        let name = self.ident()?;
        self.expect(Colon)?;
        let ty = self.i;
        self.ty()?;
        let ty = self.toks[ty..self.i].to_vec();
        let mut members: Vec<(Name, Option<Vec<Token>>)> = vec![];
        self.delimited(LBrace, true, |p| {
            let name = p.ident()?;
            let mut value = None;
            if p.eat(Eq) {
                let from = p.i;
                p.expr()?;
                value = Some(p.toks[from..p.i].to_vec());
            }
            Ok((name, value))
        }, |_, m| members.push(m))?;
        if self.as_written {
            let member = |name: Name| VariantDecl { name, fields: List::EMPTY, shape: VariantShape::Unit, attrs: List::EMPTY };
            let variants = self.ast.variants.extend(members.iter().map(|m| member(m.0)).collect::<Vec<_>>());
            let tokens = TokenRange { start: first as u32, end: self.i as u32 };
            out.push(self.ast.items.push(Item { kind: ItemKind::Enum { generics: Generics::default(), variants }, name, span: self.spanning(s), is_pub, attrs, tokens }));
            return Ok(());
        }
        let mut w = Weave { toks: vec![], span: name.span };
        w.text(if is_pub { "pub" } else { "" }).text("struct").name(name).text("{ code:").written(&ty).text("}\nimpl").name(name).text("{\n");
        let mut before = None;
        let mut has_none = false;
        for (m, value) in &members {
            has_none |= says(m.sym, sym::NONE_FLAGS);
            w.text("\npub const").name(*m).text(":").name(name).text("=").name(name).text("{ code:");
            match (value, before) {
                (Some(v), _) => w.written(v),
                (None, None) => w.text("0"),
                (None, Some((b, by))) => w.name(name).text(".").name(b).text(&format!(".code + {by}")),
            };
            w.text("}\n");
            before = Some(match (value, before) {
                (None, Some((b, by))) => (b, by + 1),
                _ => (*m, 1u32),
            });
        }
        if flags {
            if !has_none {
                w.text("\npub const NONE:").name(name).text("=").name(name).text("{ code: 0 }\n");
            }
            w.text("\n@inline pub fn has(self, other:").name(name).text(") -> bool { self.code & other.code == other.code }\n");
            w.text("\n@inline pub fn without(self, other:").name(name).text(") ->").name(name).text("{").name(name).text("{ code: self.code & ~other.code } }\n");
        }
        w.text("}\nimpl Eq for").name(name).text("{ @inline fn eq(self, other:").name(name).text(") -> bool { self.code == other.code } }\n");
        w.text("impl Debug for").name(name).text("{ fn debug(self, mut out: Fmt) {").text(if flags { "shown_flags(mut out, self.code as i64, " } else { "shown_number(mut out, self.code as i64, " });
        w.string(name.sym).text(", [");
        for (m, _) in &members {
            w.text("(").string(m.sym).text(",").name(name).text(".").name(*m).text(".code as i64),");
        }
        w.text("]) } }\n");
        if flags {
            for (of, method, op) in [("BitOr", "bit_or", "|"), ("BitAnd", "bit_and", "&"), ("BitXor", "bit_xor", "^")] {
                w.text("\nimpl").text(of).text("<").name(name).text("> for").name(name).text("{ @inline fn").text(method).text("(self, other:").name(name).text(") ->").name(name);
                w.text("{").name(name).text("{ code: self.code").text(op).text("other.code } } }\n");
            }
        }
        let tokens = TokenRange { start: start as u32, end: self.i as u32 };
        self.woven(w, tokens, &[(0, C_NUMBER)], out);
        Ok(())
    }
    fn union(&mut self, (attrs, is_pub, before, s): (List<Attr>, bool, usize, Span), out: &mut Vec<ItemId>) -> R<()> {
        let start = self.i - 1;
        let name = self.ident()?;
        let mut fields: Vec<(Name, Vec<Token>)> = vec![];
        let mut types = vec![];
        self.delimited(LBrace, true, |p| {
            let name = p.ident()?;
            p.expect(Colon)?;
            let from = p.i;
            types.push(p.ty()?);
            Ok((name, p.toks[from..p.i].to_vec()))
        }, |_, f| fields.push(f))?;
        if self.as_written {
            let field = |(name, ty): (Name, TyId)| FieldDecl { name, ty, from: List::EMPTY, default: ExprId::NONE, attrs: List::EMPTY, ghost: false };
            let shown = self.ast.fields.extend(fields.iter().map(|f| f.0).zip(types).map(field).collect::<Vec<_>>());
            let tokens = TokenRange { start: before as u32, end: self.i as u32 };
            let kind = ItemKind::Struct { generics: Generics::default(), fields: shown, invariants: List::EMPTY, linear: false, tuple: false };
            out.push(self.ast.items.push(Item { kind, name, span: self.spanning(s), is_pub, attrs, tokens }));
            return Ok(());
        }
        let mut w = Weave { toks: vec![], span: name.span };
        w.text(if is_pub { "pub" } else { "" }).text("struct").name(name).text("{");
        for (f, ty) in &fields {
            w.text("\n").name(*f).text(":").written(ty).text(",");
        }
        w.text("}\nimpl").name(name).text("{\n");
        let mut seen = dream_base::FxHashSet::default();
        for (f, ty) in fields.iter().filter(|f| seen.insert(f.0.sym)) {
            let named = |before: &str| Name { sym: Symbol::intern(&format!("{before}{}", f.sym)), span: f.span };
            w.text("\n@internal @raw @inline pub fn").name(*f).text("(self) ->").written(ty).text("{ member_of<").name(name).text(",").written(ty).text(">(self) }\n");
            w.text("\n@inline pub fn").name(named("of_")).text("(value:").written(ty).text(") ->").name(name);
            w.text("{ var made = empty_union<").name(name).text(">()\nchange_member<").name(name).text(",").written(ty).text(">(mut made, value)\nmade }\n");
        }
        w.text("}\n");
        let tokens = TokenRange { start: start as u32, end: self.i as u32 };
        let first = out.len();
        self.woven(w, tokens, &[(0, C_UNION)], out);
        if let Some(i) = out.get(first).copied() {
            let own = self.ast.attrs[self.ast.items[i].attrs].to_vec();
            let all: Vec<Attr> = self.ast.attrs[attrs].iter().copied().chain(own).collect();
            self.ast.items[i].attrs = self.ast.attrs.extend(all);
        }
        Ok(())
    }
}
