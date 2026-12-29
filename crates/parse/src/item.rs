use super::*;

enum Member {
    Field(FieldDecl),
    Invariant(ExprId),
}

impl Parser<'_> {
    pub fn root_items(&mut self) -> Vec<ItemId> {
        let mut out = vec![];
        self.all_items(&mut out);
        out
    }
    fn mark_of_the_module(&mut self) {
        for mark in crate::MARKS {
            if self.at(At) && self.nth(1).kind == Ident && self.nth(1).sym() == mark {
                let at = self.bump().span();
                self.bump();
                let span = Some(self.spanning(at));
                if mark == sym::TRUSTED { self.ast.trusted = span } else { self.ast.small = span }
            }
        }
    }
    pub(crate) fn file_items(&mut self, resumes: Option<u32>) -> Vec<ItemId> {
        let mut out = vec![];
        self.mark_of_the_module();
        if let Some(at) = resumes.map(|at| at as usize).filter(|at| self.item_starts_at(*at)) {
            let (end, eof) = (self.end, self.eof);
            let t = self.toks[at];
            (self.end, self.eof) = (at, Token { kind: Eof, val: sym::EMPTY.0, ..t });
            self.all_items(&mut out);
            (self.end, self.eof) = (end, eof);
            self.diags.retain(|d| d.span.lo != t.lo);
            self.last_error = None;
            self.seek(at);
        }
        self.all_items(&mut out);
        out
    }
    fn all_items(&mut self, out: &mut Vec<ItemId>) {
        loop {
            self.items(out);
            if self.at_end() {
                return;
            }
            let _ = self.unexpected::<()>("a declaration such as `fn`, `struct`, `enum` or `use`");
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
            let (at, stmts, items) = (self.i, self.ast.stmts.raw.len(), self.ast.items.len());
            match self.item() {
                Ok(i) => out.push(i),
                Err(()) => {
                    self.drop_items(stmts, items);
                    self.recover_item(at)
                }
            }
        }
    }
    #[cold]
    pub(crate) fn drop_items(&mut self, stmts: usize, items: usize) {
        for s in &mut self.ast.stmts.raw[stmts..] {
            if let StmtKind::Item(_) = s.kind {
                s.kind = StmtKind::Expr(ExprId::NONE);
            }
        }
        for i in &mut self.ast.items.raw[items..] {
            (i.kind, i.tokens, i.attrs) = (ItemKind::Error, TokenRange::default(), List::EMPTY);
        }
    }
    #[cold]
    pub(crate) fn recover_item(&mut self, at: usize) {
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
    fn scratch_lens(&self) -> [usize; 10] {
        [self.exprs.len(), self.pats.len(), self.tys.len(), self.segs.len(), self.gargs.len(), self.args.len(), self.arms.len(), self.fields.len(), self.params.len(), self.inits.len()]
    }
    fn clear_scratch(&mut self) {
        let [exprs, pats, tys, segs, gargs, args, arms, fields, params, inits] = self.kept;
        self.exprs.truncate(exprs);
        self.pats.truncate(pats);
        self.tys.truncate(tys);
        self.segs.truncate(segs);
        self.gargs.truncate(gargs);
        self.args.truncate(args);
        self.arms.truncate(arms);
        self.fields.truncate(fields);
        self.params.truncate(params);
        self.inits.truncate(inits);
    }
    pub(crate) fn item_within(&mut self) -> R<ItemId> {
        let here = self.scratch_lens();
        let outer = std::mem::replace(&mut self.kept, here);
        let r = self.item();
        self.kept = outer;
        r
    }

    pub(crate) fn at_item(&self) -> bool {
        self.item_starts_at(self.i)
    }
    fn item_starts_at(&self, i: usize) -> bool {
        let t = if i == self.i { self.cur } else { self.token_at(i) };
        let next = || self.token_at(i + 1).kind;
        match t.kind {
            KwFn | KwStruct | KwEnum | KwTrait | KwService | KwImpl | KwPub | At => true,
            KwConst | KwUse | KwType | KwMacro => next() == Ident,
            KwComptime | KwGhost => next() == KwFn,
            Ident => match t.sym() {
                word::LINEAR => matches!(next(), KwStruct | KwEnum),
                word::TEST => next() == Str,
                sym::FOREIGN => self.at_foreign(i),
                sym::ASM => self.at_asm(i),
                word::LAW => next() == Ident && self.token_at(i + 2).kind == LBrace,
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
        self.item_start = start;
        let s = self.span();
        let attrs = self.attrs()?;
        let is_pub = self.eat(KwPub);
        if is_pub && self.at(LParen) {
            self.restricted_pub();
        }
        let word = self.span();
        let (is_foreign, is_asm) = (self.at_foreign(self.i), self.at_asm(self.i));
        if let Some((name, kind)) = self.foreign_type(attrs, is_pub, start, s)? {
            let tokens = TokenRange { start: start as u32, end: self.i as u32 };
            return Ok(self.ast.items.push(Item { kind, name, span: self.spanning(s), is_pub: is_pub && self.as_written, attrs: if self.as_written { attrs } else { List::EMPTY }, tokens }));
        }
        let is_own = self.at_own_variable();
        let (name, mut kind) = if is_own { self.own_variable(attrs, is_pub)? } else { self.item_kind(s)? };
        if let ItemKind::Fn(f) = &mut kind
            && !self.as_written
            && let Some(a) = self.ast.attrs[attrs].iter().find(|a| a.name.sym == sym::NEWER_CPU).copied()
        {
            let asked = self.made_call(c::at_home("on_newer_cpu", "std.cpu"), &[], a.span);
            let all: Vec<ExprId> = self.ast.expr_lists[f.requires].iter().copied().chain([asked]).collect();
            f.requires = self.ast.expr_lists.extend(all);
        }
        let attrs = if is_own && !self.as_written {
            let marked = self.marked(attrs, sym::C_OWN, word);
            self.marked(marked, sym::INLINE, word)
        } else if is_foreign && !self.as_written && matches!(kind, ItemKind::Fn(_)) {
            self.marked(attrs, sym::FOREIGN, word)
        } else if is_asm && !self.as_written {
            let marked = self.marked(attrs, sym::OF_ASM, word);
            self.marked(marked, sym::INLINE, word)
        } else {
            attrs
        };
        let tokens = TokenRange { start: start as u32, end: self.i as u32 };
        Ok(self.ast.items.push(Item { kind, name, span: self.spanning(s), is_pub, attrs, tokens }))
    }

    pub(crate) fn attrs(&mut self) -> R<List<Attr>> {
        let mut v = vec![];
        if !self.at(At) {
            return Ok(List::EMPTY);
        }
        while self.at(At) {
            let s = self.bump().span();
            let name = self.attribute_name()?;
            let mut arguments = TokenRange::default();
            let args = if self.at(LParen) && !self.tok().ws {
                arguments = TokenRange::between(self.i, self.cur.close_index().min(self.end));
                self.attribute_arguments(name.sym)?
            } else {
                List::EMPTY
            };
            v.push(Attr { name, args, arguments, applied: false, refused: false, span: self.spanning(s) });
        }
        Ok(self.ast.attrs.extend(v))
    }

    fn attribute_name(&mut self) -> R<Name> {
        let first = self.ident()?;
        let mut name = first;
        while self.at(Dot) && !self.tok().ws && !self.tok().nl && self.nth(1).kind == Ident {
            self.bump();
            let next = self.ident()?;
            name = Name { sym: Symbol::intern(&format!("{}.{}", name.sym, next.sym)), span: self.spanning(first.span) };
        }
        let base = base_name(name.sym);
        if base.len() < name.sym.as_str().len() {
            let base = Symbol::intern(base);
            name.sym = if attribute::is_of_the_language(base) { base } else { name.sym };
        }
        Ok(name)
    }
    fn attribute_arguments(&mut self, name: Symbol) -> R<List<ExprId>> {
        let from = self.exprs.len();
        let close = self.cur.close_index();
        if attribute::is_of_the_language(name) || close >= self.end {
            self.delimited(LParen, false, |p| p.expr(), |p, e| p.exprs.push(e))?;
            return Ok(self.ast.expr_lists.commit(&mut self.exprs, from));
        }
        self.seek(close + 1);
        Ok(List::EMPTY)
    }

    pub(crate) fn item_kind(&mut self, s: Span) -> R<(Name, ItemKind)> {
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
            Ident if t.sym() == word::LINEAR && self.nth(1).kind == KwStruct => {
                self.bump();
                self.strukt(true)
            }
            Ident if t.sym() == word::LINEAR && self.nth(1).kind == KwEnum => {
                let word = self.bump().span();
                self.mention(Diag::error("E0010", word, "only a `struct` is declared `linear`").note("an enum with a part that is linear is linear by itself").replace(Span::new(word.lo, self.cur.lo), ""));
                self.item_kind(s)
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
                if matches!(self.peek(), KwStruct | KwEnum | KwTrait | Ident) && !self.cur.nl {
                    return self.keyword_after_name(name);
                }
                let ty = if self.eat(Eq) { self.ty()? } else { TyId::NONE };
                if self.at(Pipe) {
                    self.union_type()?;
                }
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
                self.ast.speaks_c |= is_of_c(&self.ast.idents[u.path]);
                Ok((u.alias, ItemKind::Use(u)))
            }
            Ident if self.at_foreign(self.i) => self.foreign_block_or_fn(s),
            Ident if self.at_asm(self.i) => self.asm_fn(),
            Ident if t.sym() == word::LAW => {
                self.bump();
                let name = self.ident()?;
                self.law(name)
            }
            Ident if t.sym() == word::TEST && self.nth(1).kind == Str => {
                self.bump();
                let n = self.bump();
                let params = if self.at(LParen) { self.params()? } else { List::EMPTY };
                let mut requires = vec![];
                while !params.is_empty() && self.eat(KwRequires) {
                    requires.push(self.in_head(|p| p.expr())?);
                }
                let requires = self.ast.expr_lists.extend(requires);
                let body = if params.is_empty() && self.can_skip_body() { self.skip_body() } else { self.block()? };
                Ok((Name { sym: n.sym(), span: n.span() }, ItemKind::Test { params, requires, body }))
            }
            Ident => {
                let at = self.i;
                let path = self.path(true)?;
                if !self.at(Bang) || self.nth(1).kind == Ident {
                    self.seek(at);
                    return self.foreign_item(s);
                }
                self.bump();
                let tokens = self.token_block()?;
                Ok((Name::NONE, ItemKind::MacroCall { path, tokens }))
            }
            _ => self.foreign_item(s),
        }
    }

    pub(crate) fn token_block(&mut self) -> R<TokenRange> {
        let t = self.tok();
        if t.kind != LBrace {
            return self.unexpected("`{`");
        }
        let c = t.close_index().min(self.end);
        let r = TokenRange::between(self.i, c);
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
            if self.at(Star) {
                return self.star_import(&path);
            }
            path.push(self.ident()?);
            if self.at_colons() {
                self.colons();
            } else if !self.eat(Dot) {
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

    pub(crate) fn strukt(&mut self, linear: bool) -> R<(Name, ItemKind)> {
        self.expect(KwStruct)?;
        self.shape(linear)
    }
    pub(crate) fn record(&mut self, linear: bool) -> R<(Name, ItemKind)> {
        self.expect(KwType)?;
        self.shape(linear)
    }
    fn shape(&mut self, linear: bool) -> R<(Name, ItemKind)> {
        let name = self.ident()?;
        let mut generics = self.generics()?;
        if self.at(LParen) {
            let fields = self.tuple_fields()?;
            self.wheres(&mut generics)?;
            return Ok((name, ItemKind::Struct { generics, fields, invariants: List::EMPTY, linear, tuple: true }));
        }
        self.wheres(&mut generics)?;
        if !self.cur.nl && matches!(self.peek(), Colon | Ident) {
            self.inheritance();
        }
        let mut invariants = vec![];
        let fields = if self.at(LBrace) { self.record_fields(&mut invariants)? } else { List::EMPTY };
        let invariants = self.ast.expr_lists.extend(invariants);
        Ok((name, ItemKind::Struct { generics, fields, invariants, linear, tuple: false }))
    }
    fn record_fields(&mut self, invariants: &mut Vec<ExprId>) -> R<List<FieldDecl>> {
        let from = self.fields.len();
        self.delimited(LBrace, true, |p| {
            let attrs = p.attrs()?;
            if attrs.is_empty() && p.eat(KwInvariant) {
                return Ok(Member::Invariant(p.expr()?));
            }
            p.eat(KwPub);
            let ghost = p.at(KwGhost) && p.nth(1).kind != KwFn && p.eat(KwGhost);
            if p.at(KwFn) || p.at(KwGhost) {
                return p.method_in_struct();
            }
            let name = p.ident()?;
            let ty = if p.eat(Colon) { p.ty()? } else { p.untyped_parameter(name, true)? };
            if p.at(Pipe) {
                p.union_type()?;
            }
            let from = p.from_clause()?;
            let default = if p.eat(Eq) { p.expr()? } else { ExprId::NONE };
            Ok(Member::Field(FieldDecl { name, ty, from, default, attrs, ghost }))
        }, |p, m| match m {
            Member::Field(f) => p.fields.push(f),
            Member::Invariant(e) => invariants.push(e),
        })?;
        Ok(self.ast.fields.commit(&mut self.fields, from))
    }
    fn tuple_fields(&mut self) -> R<List<FieldDecl>> {
        let first = self.fields.len();
        self.delimited(LParen, false, |p| {
            let s = p.span();
            let ty = p.ty()?;
            let n = p.fields.len() - first;
            let from = p.from_clause()?;
            Ok(FieldDecl { name: Name { sym: Symbol::intern(&n.to_string()), span: s }, ty, from, default: ExprId::NONE, attrs: List::EMPTY, ghost: false })
        }, |p, f| p.fields.push(f))?;
        Ok(self.ast.fields.commit(&mut self.fields, first))
    }
    fn variant(&mut self) -> R<VariantDecl> {
        let attrs = self.attrs()?;
        let name = self.ident()?;
        let (fields, shape) = match self.peek() {
            LParen if !self.tok().nl => (self.tuple_fields()?, VariantShape::Tuple),
            LBrace if !self.tok().nl => {
                let mut invariants = vec![];
                let fields = self.record_fields(&mut invariants)?;
                if let Some(e) = invariants.first() {
                    self.invariant_of_a_variant(*e);
                }
                (fields, VariantShape::Record)
            }
            _ => (List::EMPTY, VariantShape::Unit),
        };
        if self.at(Eq) {
            self.numbered_variant()?;
        }
        Ok(VariantDecl { name, fields, shape, attrs })
    }

    pub(crate) fn generics(&mut self) -> R<Generics> {
        if !self.at(Lt) {
            if self.at(LBracket) && !self.cur.nl && !self.cur.ws {
                self.bracketed_generics();
            }
            return Ok(Generics::default());
        }
        self.within(false, Self::generic_params)
    }
    fn generic_params(&mut self) -> R<Generics> {
        let mut v = vec![];
        if self.at(Lt) {
            self.bump();
            while !self.at_gt() {
                if self.at(Label) {
                    self.lifetime();
                    continue;
                }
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
    pub(crate) fn wheres(&mut self, g: &mut Generics) -> R<()> {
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
                if matches!(self.peek(), LBrace | KwWhere | KwNeeds | KwFails | KwRequires | KwEnsures) {
                    self.trailing_comma();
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
    pub(crate) fn join(&mut self, a: List<TyId>, b: List<TyId>) -> List<TyId> {
        if a.is_empty() {
            return b;
        }
        let both = [&self.ast.ty_lists[a], &self.ast.ty_lists[b]].concat();
        self.ast.ty_lists.extend(both)
    }
    pub(crate) fn func(&mut self, flavor: FnFlavor) -> R<(Name, ItemKind)> {
        if flavor == FnFlavor::Macro { self.expect(KwMacro)? } else { self.expect(KwFn)? };
        self.func_after_keyword(flavor)
    }
    pub(crate) fn func_after_keyword(&mut self, flavor: FnFlavor) -> R<(Name, ItemKind)> {
        if self.at(LParen) {
            self.method_receiver();
        }
        let name = if self.at(Int) { self.ident()? } else { self.member_name()? };
        let mut generics = self.generics()?;
        if self.at(LBrace) {
            return self.unexpected("the parameters in `( )`, which are written even if there are none");
        }
        let params = self.params()?;
        let parameters = self.prev;
        let mut ret = if self.eat(Arrow) {
            self.ty()?
        } else if self.foreign_clause() {
            let l = self.ty_seq()?;
            let _ = l;
            TyId::NONE
        } else if !self.cur.nl && matches!(self.peek(), Colon | Eq | FatArrow | Ident | LBracket | LParen | Star | Amp) {
            self.return_type_without_arrow()?
        } else {
            TyId::NONE
        };
        if self.at(Pipe) {
            self.union_type()?;
        }
        let from = if ret.is_some() { self.from_clause()? } else { List::EMPTY };
        let (mut needs, mut fails, mut fails_from) = (List::EMPTY, List::EMPTY, List::EMPTY);
        let (mut requires, mut ensures) = (vec![], vec![]);
        let mut groups = 0;
        loop {
            match self.peek() {
                KwNeeds => {
                    self.bump();
                    let l = self.services()?;
                    needs = self.join(needs, l);
                }
                KwFails => {
                    self.bump();
                    let l = self.ty_seq()?;
                    fails = self.join(fails, l);
                    if self.at_word(word::COMES_FROM) {
                        fails_from = self.from_clause()?;
                    }
                }
                KwRequires => {
                    self.bump();
                    requires.push(self.in_head(|p| p.expr())?);
                }
                KwEnsures => {
                    self.bump();
                    ensures.push(self.in_head(|p| p.expr())?);
                }
                KwDecreases | KwInvariant => self.clause_of_a_loop()?,
                KwWhere => self.wheres(&mut generics)?,
                Ident if ret.is_some() && !self.cur.nl && self.foreign_clause() => {
                    let l = self.ty_seq()?;
                    fails = self.join(fails, l);
                }
                Arrow if ret.is_none() => ret = self.late_return_type(parameters)?,
                GroupOpen if matches!(self.nth(1).kind, KwNeeds | KwFails | KwRequires | KwEnsures | KwDecreases | KwInvariant | KwWhere | GroupOpen) => {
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
            _ => {
                self.missing_body()?;
                self.block()?
            }
        };
        let body_tokens = TokenRange { start, end: self.i as u32 };
        Ok((name, ItemKind::Fn(FnDecl { flavor, generics, params, ret, from, needs, fails, fails_from, requires, ensures, body, body_tokens })))
    }
    fn params(&mut self) -> R<List<Param>> {
        let from = self.params.len();
        self.delimited(LParen, false, |p| {
            if p.at(Amp) {
                p.reference_parameter();
            }
            if p.at(KwVar) {
                p.variable_parameter();
            }
            let mut mode = p.mode();
            let name = p.ident()?;
            let ty = if p.eat(Colon) {
                if p.at(KwMut) {
                    p.misplaced_mut(name, mode);
                    mode = Mode::Mut;
                }
                if matches!(p.peek(), Amp | Star) { p.reference_type(Some((name, mode)))? } else { p.ty()? }
            } else if name.sym == sym::SELF_VALUE {
                TyId::NONE
            } else {
                p.untyped_parameter(name, false)?
            };
            if p.at(Pipe) {
                p.union_type()?;
            }
            let from = p.from_clause()?;
            let default = if p.eat(Eq) { p.expr()? } else { ExprId::NONE };
            Ok(Param { name, mode, ty, from, default })
        }, |p, x| p.params.push(x))?;
        Ok(self.ast.params.commit(&mut self.params, from))
    }
    fn law(&mut self, name: Name) -> R<(Name, ItemKind)> {
        let open = self.tok();
        self.expect(LBrace)?;
        let mut params = vec![];
        let body = self.within(true, |p| {
            while p.at_word(word::ANY) && p.nth(1).kind == Ident {
                p.bump();
                loop {
                    let name = p.ident()?;
                    p.expect(Colon)?;
                    params.push(Param { name, mode: Mode::Read, ty: p.ty()?, from: List::EMPTY, default: ExprId::NONE });
                    if !p.eat(Comma) {
                        break;
                    }
                }
            }
            p.in_law = true;
            let body = p.block_rest(open.span());
            p.in_law = false;
            body
        })?;
        Ok((name, ItemKind::Law { params: self.ast.params.extend(params), body }))
    }
}

pub fn is_of_c(path: &[dream_ast::Ident]) -> bool {
    matches!(path, [a, b, ..] if a.sym.as_str() == "std" && b.sym.as_str() == "c")
}
