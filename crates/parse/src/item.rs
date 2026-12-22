use super::*;

const ITEM_START: &[TokenKind] = &[KwFn, KwStruct, KwEnum, KwTrait, KwService, KwImpl, KwConst, KwUse, KwPub, KwType, KwGhost, KwMacro, At];

impl Parser<'_> {
    pub fn items_until_end(&mut self, out: &mut Vec<ItemId>) {
        while !self.at_end() && !self.at(RBrace) {
            if self.eat(Semi) {
                continue;
            }
            if self.at(GroupOpen) {
                self.bump();
                self.items_until_end(out);
                self.eat(GroupClose);
                continue;
            }
            if self.at(GroupClose) {
                return;
            }
            let at = self.i;
            match self.item() {
                Ok(i) => out.push(i),
                Err(()) => self.recover_item(at),
            }
        }
    }
    fn recover_item(&mut self, at: usize) {
        self.cx = Ctx { newlines: true, head: false };
        self.clear_scratch();
        self.i = self.i.max(at + 1);
        while !self.at_end() && !self.at(RBrace) && !(self.tok().nl && self.at_item()) {
            let t = self.tok();
            self.i = if t.kind.is_open() { (t.close_index() + 1).min(self.end) } else { self.i + 1 };
        }
    }
    fn clear_scratch(&mut self) {
        self.exprs.clear();
        self.pats.clear();
        self.tys.clear();
        self.segs.clear();
        self.gargs.clear();
        self.args.clear();
        self.arms.clear();
        self.fields.clear();
    }

    pub(crate) fn at_item(&self) -> bool {
        let n = self.nth(1).kind;
        match self.peek() {
            KwConst | KwUse => n == Ident,
            KwComptime => matches!(n, KwFn),
            KwMacro => n == Ident,
            Ident => {
                let t = self.tok();
                t.sym() == sym::LINEAR && n == KwStruct || t.sym() == sym::TEST && n == Str || t.sym() == sym::LAW && n == Ident && self.nth(2).kind == LBrace
            }
            k => ITEM_START.contains(&k),
        }
    }

    pub fn item(&mut self) -> R<ItemId> {
        let start = self.i;
        let s = self.span();
        let attrs = self.attrs()?;
        let is_pub = self.eat(KwPub);
        let (name, kind) = self.item_kind(s)?;
        let tokens = TokenRange { start: start as u32, end: self.i as u32 };
        Ok(self.ast.items.push(Item { kind, name, span: s.to(self.prev_span()), is_pub, attrs, tokens }))
    }

    fn attrs(&mut self) -> R<List<Attr>> {
        let mut v = vec![];
        while self.at(At) {
            let s = self.bump().span();
            let name = self.ident()?;
            let args = if self.at(LParen) && !self.tok().ws {
                let from = self.exprs.len();
                self.delimited(LParen, false, |p| p.expr(), |p, e| p.exprs.push(e))?;
                self.ast.expr_lists.commit(&mut self.exprs, from)
            } else {
                List::EMPTY
            };
            v.push(Attr { name, args, span: s.to(self.prev_span()) });
        }
        Ok(self.ast.attrs.extend(v))
    }

    fn item_kind(&mut self, s: Span) -> R<(Name, ItemKind)> {
        let t = self.tok();
        match t.kind {
            KwFn => self.func(FnFlavor::Normal),
            KwComptime => {
                self.bump();
                self.func(FnFlavor::Comptime)
            }
            KwGhost => {
                self.bump();
                self.func(FnFlavor::Ghost)
            }
            KwMacro => self.func(FnFlavor::Macro),
            KwStruct => self.strukt(false),
            Ident if t.sym() == sym::LINEAR && self.nth(1).kind == KwStruct => {
                self.bump();
                self.strukt(true)
            }
            KwEnum => {
                self.bump();
                let name = self.ident()?;
                let mut generics = self.generics()?;
                self.wheres(&mut generics)?;
                let mut vs = vec![];
                self.delimited(LBrace, true, |p| p.variant(), |_, v| vs.push(v))?;
                Ok((name, ItemKind::Enum { generics, variants: self.ast.variants.extend(vs) }))
            }
            KwType => {
                self.bump();
                let name = self.ident()?;
                let generics = self.generics()?;
                let bounds = if self.eat(Colon) { self.bounds()? } else { List::EMPTY };
                let ty = if self.eat(Eq) { self.ty()? } else { TyId::NONE };
                Ok((name, ItemKind::TypeAlias { generics, ty, bounds }))
            }
            KwConst => {
                self.bump();
                let name = self.ident()?;
                let ty = if self.eat(Colon) { self.ty()? } else { TyId::NONE };
                let value = if self.eat(Eq) { self.expr()? } else { ExprId::NONE };
                Ok((name, ItemKind::Const { ty, value }))
            }
            KwTrait => {
                self.bump();
                let name = self.ident()?;
                let mut generics = self.generics()?;
                let supers = if self.eat(Colon) { self.bounds()? } else { List::EMPTY };
                self.wheres(&mut generics)?;
                Ok((name, ItemKind::Trait { generics, supers, items: self.item_block()? }))
            }
            KwService => {
                self.bump();
                let name = self.ident()?;
                let mut generics = self.generics()?;
                self.wheres(&mut generics)?;
                Ok((name, ItemKind::Service { generics, items: self.item_block()? }))
            }
            KwImpl => {
                self.bump();
                let mut generics = self.generics()?;
                let first = self.ty()?;
                let (of, ty) = if self.eat(KwFor) { (first, self.ty()?) } else { (TyId::NONE, first) };
                self.wheres(&mut generics)?;
                Ok((Name { sym: sym::EMPTY, span: s }, ItemKind::Impl { generics, of, ty, items: self.item_block()? }))
            }
            KwUse => {
                self.bump();
                let u = self.use_tree()?;
                Ok((u.alias, ItemKind::Use(u)))
            }
            Ident if t.sym() == sym::LAW => {
                self.bump();
                let name = self.ident()?;
                self.law(name)
            }
            Ident if t.sym() == sym::TEST && self.nth(1).kind == Str => {
                self.bump();
                let n = self.bump();
                let body = self.block()?;
                Ok((Name { sym: n.sym(), span: n.span() }, ItemKind::Test { body }))
            }
            Ident => {
                let path = self.path(true)?;
                self.expect(Bang)?;
                let tokens = self.token_block()?;
                Ok((Name::NONE, ItemKind::MacroCall { path, tokens }))
            }
            _ => self.unexpected("an item"),
        }
    }

    pub(crate) fn token_block(&mut self) -> R<TokenRange> {
        let t = self.tok();
        if t.kind != LBrace {
            return self.unexpected("`{`");
        }
        let c = t.close_index().min(self.end);
        let r = TokenRange { start: self.i as u32 + 1, end: c as u32 };
        self.i = (c + 1).min(self.end);
        Ok(r)
    }

    fn item_block(&mut self) -> R<List<ItemId>> {
        self.expect(LBrace)?;
        let mut v = vec![];
        self.within(true, |p| {
            p.items_until_end(&mut v);
            Ok(())
        })?;
        self.expect(RBrace)?;
        Ok(self.ast.item_lists.extend(v))
    }

    fn use_tree(&mut self) -> R<UseTree> {
        let mut path = vec![];
        let mut children = vec![];
        let mut braced = false;
        loop {
            path.push(self.ident()?);
            if !self.eat(Dot) {
                break;
            }
            if self.at(LBrace) {
                braced = true;
                self.delimited(LBrace, true, |p| p.use_tree(), |_, u| children.push(u))?;
                break;
            }
        }
        let alias = if !braced && self.eat(KwAs) { self.ident()? } else { *path.last().unwrap() };
        Ok(UseTree { path: self.ast.idents.extend(path), alias, children: self.ast.uses.extend(children), braced })
    }

    fn strukt(&mut self, linear: bool) -> R<(Name, ItemKind)> {
        self.expect(KwStruct)?;
        let name = self.ident()?;
        let mut generics = self.generics()?;
        if self.at(LParen) {
            let fields = self.tuple_fields()?;
            self.wheres(&mut generics)?;
            return Ok((name, ItemKind::Struct { generics, fields, linear, tuple: true }));
        }
        self.wheres(&mut generics)?;
        let fields = if self.at(LBrace) { self.record_fields()? } else { List::EMPTY };
        Ok((name, ItemKind::Struct { generics, fields, linear, tuple: false }))
    }
    fn record_fields(&mut self) -> R<List<FieldDecl>> {
        let from = self.fields.len();
        self.delimited(LBrace, true, |p| {
            let attrs = p.attrs()?;
            p.eat(KwPub);
            let name = p.ident()?;
            p.expect(Colon)?;
            let ty = p.ty()?;
            let default = if p.eat(Eq) { p.expr()? } else { ExprId::NONE };
            Ok(FieldDecl { name, ty, default, attrs })
        }, |p, f| p.fields.push(f))?;
        Ok(self.ast.fields.commit(&mut self.fields, from))
    }
    fn tuple_fields(&mut self) -> R<List<FieldDecl>> {
        let from = self.fields.len();
        self.delimited(LParen, false, |p| {
            let s = p.span();
            let ty = p.ty()?;
            let n = p.fields.len() - from;
            Ok(FieldDecl { name: Name { sym: Symbol::intern(&n.to_string()), span: s }, ty, default: ExprId::NONE, attrs: List::EMPTY })
        }, |p, f| p.fields.push(f))?;
        Ok(self.ast.fields.commit(&mut self.fields, from))
    }
    fn variant(&mut self) -> R<VariantDecl> {
        let attrs = self.attrs()?;
        let name = self.ident()?;
        let (fields, shape) = match self.peek() {
            LParen if !self.tok().nl => (self.tuple_fields()?, VariantShape::Tuple),
            LBrace if !self.tok().nl => (self.record_fields()?, VariantShape::Record),
            _ => (List::EMPTY, VariantShape::Unit),
        };
        Ok(VariantDecl { name, fields, shape, attrs })
    }

    fn generics(&mut self) -> R<Generics> {
        let mut v = vec![];
        if self.at(Lt) {
            self.bump();
            while !self.at_gt() {
                if self.eat(KwConst) {
                    let name = self.ident()?;
                    self.expect(Colon)?;
                    v.push(GenericParam { name, bounds: List::EMPTY, const_ty: self.ty()? });
                } else {
                    let name = self.ident()?;
                    let bounds = if self.eat(Colon) { self.bounds()? } else { List::EMPTY };
                    v.push(GenericParam { name, bounds, const_ty: TyId::NONE });
                }
                if !self.eat(Comma) && !self.at_gt() {
                    return self.unexpected("`,` or `>`");
                }
            }
            self.eat_gt();
        }
        Ok(Generics { params: self.ast.generic_params.extend(v), wheres: List::EMPTY })
    }
    fn wheres(&mut self, g: &mut Generics) -> R<()> {
        let mut v: Vec<WhereClause> = self.ast.wheres[g.wheres].to_vec();
        let had = v.len();
        while self.eat(KwWhere) {
            loop {
                let ty = self.ty()?;
                self.expect(Colon)?;
                let bounds = self.bounds()?;
                v.push(WhereClause { ty, bounds });
                if !self.eat(Comma) {
                    break;
                }
            }
        }
        if v.len() != had {
            g.wheres = self.ast.wheres.extend(v);
        }
        Ok(())
    }

    fn func(&mut self, flavor: FnFlavor) -> R<(Name, ItemKind)> {
        self.bump();
        let name = self.member_name()?;
        let mut generics = self.generics()?;
        let params = self.params()?;
        let ret = if self.eat(Arrow) { self.ty()? } else { TyId::NONE };
        let (mut needs, mut fails) = (vec![], vec![]);
        let (mut requires, mut ensures) = (vec![], vec![]);
        loop {
            match self.peek() {
                KwNeeds => {
                    self.bump();
                    let l = self.ty_seq()?;
                    needs.extend_from_slice(&self.ast.ty_lists[l]);
                }
                KwFails => {
                    self.bump();
                    let l = self.ty_seq()?;
                    fails.extend_from_slice(&self.ast.ty_lists[l]);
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
        let needs = self.ast.ty_lists.extend(needs);
        let fails = self.ast.ty_lists.extend(fails);
        let requires = self.ast.expr_lists.extend(requires);
        let ensures = self.ast.expr_lists.extend(ensures);
        let start = self.i as u32;
        let body = if self.at(LBrace) { self.block()? } else { ExprId::NONE };
        let body_tokens = TokenRange { start, end: self.i as u32 };
        Ok((name, ItemKind::Fn(FnDecl { flavor, generics, params, ret, needs, fails, requires, ensures, body, body_tokens })))
    }
    fn params(&mut self) -> R<List<Param>> {
        let mut v = vec![];
        self.delimited(LParen, false, |p| {
            let mode = p.mode();
            let name = p.ident()?;
            let ty = if p.eat(Colon) { p.ty()? } else if name.sym == sym::SELF_VALUE { TyId::NONE } else { return p.unexpected("`:` and a type") };
            let default = if p.eat(Eq) { p.expr()? } else { ExprId::NONE };
            Ok(Param { name, mode, ty, default })
        }, |_, x| v.push(x))?;
        Ok(self.ast.params.extend(v))
    }
    fn law(&mut self, name: Name) -> R<(Name, ItemKind)> {
        let open = self.tok();
        self.expect(LBrace)?;
        let mut params = vec![];
        let body = self.within(true, |p| {
            while p.at_word(sym::ANY) && p.nth(1).kind == Ident {
                p.bump();
                loop {
                    let name = p.ident()?;
                    p.expect(Colon)?;
                    params.push(Param { name, mode: Mode::Read, ty: p.ty()?, default: ExprId::NONE });
                    if !p.eat(Comma) {
                        break;
                    }
                }
            }
            p.block_rest(open.span())
        })?;
        Ok((name, ItemKind::Law { params: self.ast.params.extend(params), body }))
    }
}
