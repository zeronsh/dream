use super::*;

impl Parser<'_> {
    pub fn root_items(&mut self) -> Vec<ItemId> {
        let mut out = vec![];
        loop {
            self.items(&mut out);
            if self.at_end() {
                return out;
            }
            let _ = self.unexpected::<()>("an item");
            self.bump();
        }
    }
    pub fn items(&mut self, out: &mut Vec<ItemId>) {
        let mut groups = 0;
        while !self.at_end() && !self.at(RBrace) {
            match self.peek() {
                Semi => {
                    self.bump();
                    continue;
                }
                GroupOpen => {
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
            match self.item() {
                Ok(i) => out.push(i),
                Err(()) => self.recover_item(at),
            }
        }
    }
    #[cold]
    fn recover_item(&mut self, at: usize) {
        self.cx = Ctx { newlines: true, head: false };
        self.clear_scratch();
        let mut i = self.i.max(at + 1);
        while i < self.end {
            let t = self.toks[i];
            if t.kind == RBrace || t.nl && self.item_starts_at(i) {
                break;
            }
            i = if t.kind.is_open() { t.close_index().saturating_add(1) } else { i + 1 };
        }
        self.seek(i);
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
        self.params.clear();
        self.inits.clear();
    }

    pub(crate) fn at_item(&self) -> bool {
        self.item_starts_at(self.i)
    }
    fn item_starts_at(&self, i: usize) -> bool {
        let t = if i == self.i { self.cur } else { self.token_at(i) };
        let next = || self.token_at(i + 1).kind;
        match t.kind {
            KwFn | KwStruct | KwEnum | KwTrait | KwService | KwImpl | KwPub | KwGhost | At => true,
            KwConst | KwUse | KwType | KwMacro => next() == Ident,
            KwComptime => next() == KwFn,
            Ident => match t.sym() {
                sym::LINEAR => next() == KwStruct,
                sym::TEST => next() == Str,
                sym::LAW => next() == Ident && self.token_at(i + 2).kind == LBrace,
                _ => false,
            },
            _ => false,
        }
    }

    pub fn item(&mut self) -> R<ItemId> {
        self.nested(Self::item_unguarded)
    }
    fn item_unguarded(&mut self) -> R<ItemId> {
        let start = self.i;
        let s = self.span();
        let attrs = self.attrs()?;
        let is_pub = self.eat(KwPub);
        let (name, kind) = self.item_kind(s)?;
        let tokens = TokenRange { start: start as u32, end: self.i as u32 };
        Ok(self.ast.items.push(Item { kind, name, span: self.spanning(s), is_pub, attrs, tokens }))
    }

    fn attrs(&mut self) -> R<List<Attr>> {
        let mut v = vec![];
        if !self.at(At) {
            return Ok(List::EMPTY);
        }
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
            v.push(Attr { name, args, span: self.spanning(s) });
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
                let body = if self.can_skip_body() { self.skip_body() } else { self.block()? };
                Ok((Name { sym: n.sym(), span: n.span() }, ItemKind::Test { body }))
            }
            Ident => {
                let path = self.path(true)?;
                if !self.at(Bang) {
                    self.seek(self.i - 1);
                    return self.unexpected("an item");
                }
                self.bump();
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
        self.seek(c + 1);
        Ok(r)
    }

    fn item_block(&mut self) -> R<List<ItemId>> {
        self.expect(LBrace)?;
        let mut v = vec![];
        self.within(true, |p| {
            p.items(&mut v);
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
        if !self.at(Lt) {
            return Ok(Generics::default());
        }
        self.within(false, Self::generic_params)
    }
    fn generic_params(&mut self) -> R<Generics> {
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
        if !self.at(KwWhere) {
            return Ok(());
        }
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

    fn can_skip_body(&mut self) -> bool {
        if !self.lazy || !self.at(LBrace) {
            return false;
        }
        while self.ast.sites.get(self.site).is_some_and(|s| (*s as usize) < self.i) {
            self.site += 1;
        }
        self.ast.sites.get(self.site).is_none_or(|s| *s as usize > self.cur.close_index())
    }
    fn skip_body(&mut self) -> ExprId {
        self.seek(self.cur.close_index().saturating_add(1));
        ExprId::NONE
    }
    fn join(&mut self, a: List<TyId>, b: List<TyId>) -> List<TyId> {
        if a.is_empty() {
            return b;
        }
        let both = [&self.ast.ty_lists[a], &self.ast.ty_lists[b]].concat();
        self.ast.ty_lists.extend(both)
    }
    fn func(&mut self, flavor: FnFlavor) -> R<(Name, ItemKind)> {
        if flavor == FnFlavor::Macro { self.expect(KwMacro)? } else { self.expect(KwFn)? };
        let name = self.member_name()?;
        let mut generics = self.generics()?;
        let params = self.params()?;
        let ret = if self.eat(Arrow) { self.ty()? } else { TyId::NONE };
        let (mut needs, mut fails) = (List::EMPTY, List::EMPTY);
        let (mut requires, mut ensures) = (vec![], vec![]);
        let mut groups = 0;
        loop {
            match self.peek() {
                KwNeeds => {
                    self.bump();
                    let l = self.ty_seq()?;
                    needs = self.join(needs, l);
                }
                KwFails => {
                    self.bump();
                    let l = self.ty_seq()?;
                    fails = self.join(fails, l);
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
                GroupOpen if matches!(self.nth(1).kind, KwNeeds | KwFails | KwRequires | KwEnsures | KwWhere | GroupOpen) => {
                    self.bump();
                    groups += 1;
                }
                GroupClose if groups > 0 => {
                    self.bump();
                    groups -= 1;
                }
                _ => break,
            }
        }
        let requires = self.ast.expr_lists.extend(requires);
        let ensures = self.ast.expr_lists.extend(ensures);
        let start = self.i as u32;
        let body = match self.peek() {
            LBrace if self.can_skip_body() => self.skip_body(),
            LBrace => self.block()?,
            GroupOpen if self.nth(1).kind == LBrace => {
                self.bump();
                let b = self.block()?;
                self.expect(GroupClose)?;
                b
            }
            _ if self.tok().nl || matches!(self.peek(), RBrace | Eof | Semi | GroupClose | GroupOpen) => ExprId::NONE,
            _ => return self.unexpected("a clause or the body in `{ }`"),
        };
        let body_tokens = TokenRange { start, end: self.i as u32 };
        Ok((name, ItemKind::Fn(FnDecl { flavor, generics, params, ret, needs, fails, requires, ensures, body, body_tokens })))
    }
    fn params(&mut self) -> R<List<Param>> {
        let from = self.params.len();
        self.delimited(LParen, false, |p| {
            let mode = p.mode();
            let name = p.ident()?;
            let ty = if p.eat(Colon) {
                p.ty()?
            } else if name.sym == sym::SELF_VALUE {
                TyId::NONE
            } else {
                return p.unexpected("`:` and a type");
            };
            let default = if p.eat(Eq) { p.expr()? } else { ExprId::NONE };
            Ok(Param { name, mode, ty, default })
        }, |p, x| p.params.push(x))?;
        Ok(self.ast.params.commit(&mut self.params, from))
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
