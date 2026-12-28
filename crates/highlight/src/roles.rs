use crate::tokens::Named;
use crate::{Class, Mark, Modifiers, tokens};
use dream_ast::*;
use dream_ast::TokenKind::{Bang, Colon};
use dream_base::{FxHashMap, FxHashSet, List, Span, Symbol, sym};
use dream_parse::word;

pub struct Roles<'a> {
    pub ast: &'a Ast,
    pub marks: &'a mut [Mark],
    named: Named,
    associated: FxHashSet<usize>,
}

fn is_lower(s: Symbol) -> bool {
    matches!(tokens::shape(s), Class::Variable)
}

impl<'a> Roles<'a> {
    pub fn assign(ast: &'a Ast, marks: &'a mut [Mark]) {
        let mut r = Roles { ast, marks, named: Named::default(), associated: Default::default() };
        r.clauses();
        r.types();
        r.exprs();
        r.patterns();
        r.items();
        r.stmts();
        r.contracts();
        r.origins();
        r.name_kinds();
        r.scopes();
        for (i, t) in ast.tokens.iter().enumerate().filter(|(_, t)| t.kind == TokenKind::Ident) {
            if tokens::is_word_of_c(&ast.tokens[..i], t.sym(), &ast.tokens[i + 1..]) {
                r.marks[i] = Class::Keyword.into();
                let named = match t.sym() {
                    sym::UNION => Class::Type,
                    sym::OUT_WORD => Class::Parameter,
                    _ => continue,
                };
                r.marks[i + 1] = Mark { class: named, modifiers: Modifiers::DECLARATION };
            }
        }
    }

    fn at(&self, pos: u32) -> Option<usize> {
        let i = self.ast.tokens.partition_point(|t| t.lo < pos);
        (self.ast.tokens.get(i)?.lo == pos).then_some(i)
    }
    fn set(&mut self, at: Span, class: Class) {
        self.mark(at, class.into());
    }
    fn mark(&mut self, at: Span, mark: Mark) {
        if let Some(i) = self.at(at.lo).filter(|_| !at.is_none()) {
            self.marks[i] = mark;
        }
    }
    fn declare(&mut self, name: Ident, class: Class, more: Modifiers) {
        self.mark(name.span, Mark { class, modifiers: Modifiers::DECLARATION.with(more) });
    }
    fn word_at(&mut self, i: Option<usize>, words: &[Symbol], class: Class) {
        let Some(i) = i else { return };
        if self.ast.tokens[i].kind == TokenKind::Ident && words.contains(&self.ast.tokens[i].sym()) {
            self.marks[i] = class.into();
        }
    }
    fn word_before(&mut self, pos: u32, word: Symbol, class: Class) {
        self.word_at(self.at(pos).and_then(|i| i.checked_sub(1)), &[word], class);
    }

    fn path(&mut self, p: Path, last: Class) {
        let segs = &self.ast.segs[p.segs];
        let n = segs.len();
        for (i, s) in segs.iter().enumerate() {
            let class = if i + 1 == n { last } else if is_lower(s.name.sym) { Class::Module } else { Class::Type };
            self.set(s.name.span, class);
        }
    }
    fn macro_call(&mut self, p: Path) {
        self.path(p, Class::Macro);
        if let Some(i) = self.ast.segs[p.segs].last().and_then(|s| self.at(s.name.span.lo))
            && self.ast.tokens.get(i + 1).is_some_and(|t| t.kind == Bang)
        {
            self.marks[i + 1] = Class::Macro.into();
        }
    }
    fn listed(&mut self, tys: List<TyId>, class: Class) {
        for t in &self.ast.ty_lists[tys] {
            if let TyKind::Path(p) = self.ast.tys[*t].kind
                && let Some(last) = self.ast.segs[p.segs].last()
            {
                self.path(p, class);
                let named = match class {
                    Class::Effect => &mut self.named.effects,
                    Class::Error => &mut self.named.errors,
                    _ => &mut self.named.traits,
                };
                named.insert(last.name.sym);
            }
        }
    }

    fn origins(&mut self) {
        for from in self.ast.origins(0, 0, [0; 4]) {
            let names = &self.ast.idents[from];
            let Some(first) = self.at(names[0].span.lo) else { continue };
            let before = first.checked_sub(1).map(|i| if self.ast.tokens[i].kind == TokenKind::LParen { i.saturating_sub(1) } else { i });
            self.word_at(before, &[word::COMES_FROM], Class::Keyword);
            for n in names.iter().filter(|n| ![sym::SELF_VALUE, sym::EMPTY].contains(&n.sym)) {
                self.set(n.span, Class::Parameter);
            }
        }
    }

    fn clauses(&mut self) {
        for (t, m) in self.ast.tokens.iter().zip(&*self.marks).filter(|(t, _)| t.kind == TokenKind::Ident) {
            match m.class {
                Class::Effect => _ = self.named.effects.insert(t.sym()),
                Class::Error => _ = self.named.errors.insert(t.sym()),
                _ => {}
            }
        }
    }

    fn types(&mut self) {
        for a in &self.ast.generic_args.raw {
            if let GenericArg::Is(name, _) = *a {
                self.is_associated(name);
            }
        }
        for t in &self.ast.tys.raw {
            match t.kind {
                TyKind::Path(p) => {
                    let Some(last) = self.ast.segs[p.segs].last() else { continue };
                    let class = tokens::shape(last.name.sym);
                    self.path(p, if class == Class::Primitive { class } else { Class::Type });
                    let segs = &self.ast.segs[p.segs];
                    for (of, s) in segs.iter().zip(&segs[1..]) {
                        if !is_lower(of.name.sym) {
                            self.is_associated(s.name);
                        }
                    }
                }
                TyKind::MacroCall { path, .. } => self.macro_call(path),
                TyKind::View(_) => self.word_at(self.at(t.span.lo), &[word::VIEW], Class::Keyword),
                TyKind::Any(_) => self.word_at(self.at(t.span.lo), &[word::ANY], Class::Keyword),
                TyKind::Shared(_) => self.word_at(self.at(t.span.lo), &[word::SHARED], Class::Keyword),
                TyKind::Fn { needs, fails, like, .. } => {
                    self.word_at(self.at(t.span.lo), &[word::ONCE, word::STATIC], Class::Keyword);
                    self.word_before(t.span.lo, word::ONCE, Class::Keyword);
                    self.word_before(t.span.lo, word::STATIC, Class::Keyword);
                    self.listed(needs, Class::Effect);
                    self.listed(fails, Class::Error);
                    if let Some(p) = like {
                        self.word_before(p.span.lo, word::LIKE, Class::Keyword);
                        self.path(p, Class::Function);
                    }
                }
                _ => {}
            }
        }
    }

    fn is_associated(&mut self, name: Ident) {
        self.associated.extend(self.at(name.span.lo));
    }

    fn exprs(&mut self) {
        for e in &self.ast.exprs.raw {
            match e.kind {
                ExprKind::Struct { path, fields, .. } => {
                    let segs = &self.ast.segs[path.segs];
                    let of_type = segs.len() > 1 && !is_lower(segs[segs.len() - 2].name.sym);
                    self.path(path, if of_type { Class::Variant } else { Class::Type });
                    for f in &self.ast.field_inits[fields] {
                        self.set(f.name.span, Class::Field);
                        if f.value.is_some() && self.ast.exprs[f.value].span.lo == f.name.span.lo {
                            self.set(f.name.span, Class::Variable);
                        }
                    }
                }
                ExprKind::Call { args, .. } => self.arguments(args),
                ExprKind::Method { name, args, .. } => {
                    self.set(name.span, if tokens::shape(name.sym) == Class::Type { Class::Variant } else { Class::Method });
                    self.arguments(args);
                }
                ExprKind::MacroCall { path, .. } => self.macro_call(path),
                ExprKind::Quant { var, .. } => self.declare(var, Class::Variable, Modifiers::NONE),
                ExprKind::Closure { params, .. } => {
                    for p in &self.ast.closure_params[params] {
                        if let Some(PatKind::Bind { name, .. }) = self.ast.pats.get(p.pat).map(|p| p.kind) {
                            self.declare(name, Class::Parameter, if p.mode == Mode::Mut { Modifiers::MUTABLE } else { Modifiers::NONE });
                        }
                    }
                }
                _ => {}
            }
        }
    }
    fn arguments(&mut self, args: List<Arg>) {
        for a in self.ast.args[args].iter().filter(|a| !a.name.is_none()) {
            if a.value.is_none() || self.ast.exprs[a.value].span.lo != a.name.span.lo {
                self.set(a.name.span, Class::Parameter);
            }
        }
    }

    fn patterns(&mut self) {
        for p in &self.ast.pats.raw {
            match p.kind {
                PatKind::Bind { name, mode, .. } if is_lower(name.sym) => {
                    let known = self.at(name.span.lo).is_some_and(|i| self.marks[i].class == Class::Parameter);
                    if !known {
                        self.declare(name, Class::Variable, if mode == Mode::Mut { Modifiers::MUTABLE } else { Modifiers::NONE });
                    }
                }
                PatKind::Bind { name, .. } if tokens::shape(name.sym) == Class::Type => self.set(name.span, Class::Variant),
                PatKind::Path(path) | PatKind::TupleVariant { path, .. } => {
                    let last = self.ast.segs[path.segs].last().map_or(Class::Type, |s| tokens::shape(s.name.sym));
                    self.path(path, if last == Class::Type { Class::Variant } else { last });
                }
                PatKind::Record { path, fields, .. } => {
                    self.path(path, Class::Variant);
                    for f in &self.ast.field_pats[fields] {
                        if self.ast.pats.get(f.pat).is_none_or(|p| p.span.lo != f.name.span.lo) {
                            self.set(f.name.span, Class::Field);
                        }
                    }
                }
                PatKind::MacroCall { path, .. } => self.macro_call(path),
                _ => {}
            }
        }
    }
    fn field_name(&self, i: usize) -> bool {
        self.ast.tokens.get(i + 1).is_some_and(|t| t.kind == Colon)
    }
    fn within(&self, span: Span) -> std::ops::Range<usize> {
        if span.is_none() {
            return 0..0;
        }
        let from = self.ast.tokens.partition_point(|t| t.lo < span.lo);
        from..from.max(self.ast.tokens.partition_point(|t| t.lo < span.hi))
    }

    fn stmts(&mut self) {
        for s in &self.ast.stmts.raw {
            match s.kind {
                StmtKind::Let { pat, mutable, place, .. } if mutable || place => {
                    let Some(span) = self.ast.pats.get(pat).map(|p| p.span) else { continue };
                    for i in self.within(span) {
                        if self.marks[i].modifiers.has(Modifiers::DECLARATION) {
                            self.marks[i].modifiers = self.marks[i].modifiers.with(Modifiers::MUTABLE);
                        }
                    }
                }
                StmtKind::Provide { service, .. } => {
                    if let Some(TyKind::Path(p)) = self.ast.tys.get(service).map(|t| t.kind) {
                        self.path(p, Class::Effect);
                    }
                }
                StmtKind::Assert { by, .. } | StmtKind::Step { by, .. } if by.is_some() => self.word_before(self.ast.exprs[by].span.lo, word::BY, Class::Contract),
                StmtKind::Expect(_) => self.word_at(self.at(s.span.lo), &[word::EXPECT], Class::Keyword),
                _ => {}
            }
        }
    }

    fn generics(&mut self, g: Generics) {
        for p in &self.ast.generic_params[g.params] {
            self.declare(p.name, Class::TypeParam, Modifiers::NONE);
            self.listed(p.bounds, Class::Trait);
        }
        for w in &self.ast.wheres[g.wheres] {
            self.listed(w.bounds, Class::Trait);
        }
    }
    fn attributes(&mut self, attrs: List<Attr>) {
        for a in &self.ast.attrs[attrs] {
            for i in self.at(a.name.span.lo).into_iter().flat_map(|i| (i..self.ast.tokens.len()).step_by(2)).take_while(|i| self.ast.tokens[*i].hi <= a.name.span.hi) {
                self.marks[i] = Class::Attribute.into();
            }
            for e in &self.ast.expr_lists[a.args] {
                if let ExprKind::Path(p) = self.ast.exprs[*e].kind {
                    self.path(p, Class::Attribute);
                }
            }
        }
    }
    fn fields(&mut self, fields: List<FieldDecl>) {
        for f in &self.ast.fields[fields] {
            self.attributes(f.attrs);
            if self.at(f.name.span.lo).is_some_and(|i| self.field_name(i)) {
                self.declare(f.name, Class::Field, Modifiers::NONE);
            }
        }
    }
    fn params(&mut self, params: List<Param>) {
        for p in self.ast.params[params].iter().filter(|p| p.name.sym != sym::SELF_VALUE) {
            self.declare(p.name, Class::Parameter, if p.mode == Mode::Mut { Modifiers::MUTABLE } else { Modifiers::NONE });
        }
    }

    fn machine(&mut self, it: &Item, f: FnDecl) {
        let body = f.body_tokens.range();
        let words = [sym::PURE, sym::READS, sym::CHANGES, sym::STACK];
        for i in it.tokens.range().start..body.start {
            if self.ast.tokens[i].nl {
                self.word_at(Some(i), &words, Class::Attribute);
            }
        }
        for i in body.start + 1..body.end {
            let t = self.ast.tokens[i];
            if t.kind == TokenKind::Ident && self.marks[i].class != Class::Number {
                let starts = t.nl || i == body.start + 1 || self.ast.tokens[i - 1].kind == TokenKind::Semi;
                let is_label = self.ast.tokens[i + 1].kind == Colon;
                self.marks[i] = if starts && !is_label { Class::Function } else { Class::Variable }.into();
            }
        }
    }

    fn items(&mut self) {
        for it in &self.ast.items.raw {
            self.attributes(it.attrs);
            if matches!(it.kind, ItemKind::Struct { .. } | ItemKind::Enum { .. } | ItemKind::TypeAlias { .. }) {
                self.named.types.insert(it.name.sym);
            }
            match it.kind {
                ItemKind::Fn(f) => {
                    if f.body.is_none() && !f.body_tokens.is_empty() {
                        self.machine(it, f);
                    }
                    self.declare(it.name, if f.flavor == FnFlavor::Macro { Class::Macro } else { Class::Function }, Modifiers::NONE);
                    self.generics(f.generics);
                    self.params(f.params);
                    self.listed(f.needs, Class::Effect);
                    self.listed(f.fails, Class::Error);
                }
                ItemKind::Struct { generics, fields, linear, .. } => {
                    self.declare(it.name, Class::Type, Modifiers::NONE);
                    self.generics(generics);
                    self.fields(fields);
                    if linear && let Some(i) = self.at(it.name.span.lo) {
                        self.word_at(i.checked_sub(2), &[word::LINEAR], Class::Keyword);
                    }
                }
                ItemKind::Enum { generics, variants } => {
                    self.declare(it.name, Class::Type, Modifiers::NONE);
                    self.generics(generics);
                    for v in &self.ast.variants[variants] {
                        self.attributes(v.attrs);
                        self.declare(v.name, Class::Variant, Modifiers::NONE);
                        self.named.variants.insert(v.name.sym);
                        self.fields(v.fields);
                    }
                }
                ItemKind::TypeAlias { generics, bounds, .. } => {
                    self.declare(it.name, Class::Type, Modifiers::NONE);
                    self.generics(generics);
                    self.listed(bounds, Class::Trait);
                }
                ItemKind::Const { .. } => self.declare(it.name, Class::Constant, Modifiers::NONE),
                ItemKind::Trait { generics, supers, items } => {
                    self.declare(it.name, Class::Trait, Modifiers::NONE);
                    self.named.traits.insert(it.name.sym);
                    self.generics(generics);
                    self.listed(supers, Class::Trait);
                    self.methods(items);
                }
                ItemKind::Service { generics, items } => {
                    self.declare(it.name, Class::Effect, Modifiers::NONE);
                    self.named.effects.insert(it.name.sym);
                    self.generics(generics);
                    self.methods(items);
                }
                ItemKind::Impl { generics, of, items, .. } => {
                    self.generics(generics);
                    if let Some(TyKind::Path(p)) = self.ast.tys.get(of).map(|t| t.kind)
                        && let Some(last) = self.ast.segs[p.segs].last()
                    {
                        let effect = self.named.effects.contains(&last.name.sym);
                        self.path(p, if effect { Class::Effect } else { Class::Trait });
                    }
                    self.methods(items);
                }
                ItemKind::Foreign { items, .. } => {
                    for i in self.within(it.span) {
                        let edge = |i: Option<usize>, open: TokenKind| i.and_then(|i| self.ast.tokens.get(i)).is_some_and(|t| t.kind == open || t.kind == TokenKind::Comma);
                        if edge(i.checked_sub(1), TokenKind::LParen) && edge(Some(i + 1), TokenKind::RParen) {
                            self.word_at(Some(i), &[sym::USER], Class::Receiver);
                        }
                    }
                    self.methods(items);
                }
                ItemKind::Law { params, .. } => {
                    self.word_before(it.name.span.lo, word::LAW, Class::Contract);
                    self.declare(it.name, Class::Function, Modifiers::NONE);
                    for p in &self.ast.params[params] {
                        self.word_before(p.name.span.lo, word::ANY, Class::Contract);
                    }
                    self.params(params);
                }
                ItemKind::Test { .. } => self.word_before(it.name.span.lo, word::TEST, Class::Keyword),
                ItemKind::Use(tree) => self.import(&tree),
                ItemKind::MacroCall { path, .. } => self.macro_call(path),
                ItemKind::Error => {}
            }
        }
    }
    fn methods(&mut self, items: List<ItemId>) {
        for i in &self.ast.item_lists[items] {
            let it = &self.ast.items[*i];
            if matches!(it.kind, ItemKind::TypeAlias { .. }) {
                self.is_associated(it.name);
            }
            if !matches!(it.kind, ItemKind::Fn(_)) {
                continue;
            }
            let Some(at) = self.at(it.name.span.lo) else { continue };
            let near = |i: Option<usize>| i.and_then(|i| self.ast.tokens.get(i)).map(|t| t.kind);
            if near(at.checked_sub(1)) == Some(TokenKind::KwFn) {
                self.declare(it.name, Class::Method, Modifiers::NONE);
            } else if near(Some(at + 1)) == Some(Colon) && near(at.checked_sub(1)) != Some(TokenKind::KwEnum) {
                self.declare(it.name, Class::Field, Modifiers::NONE);
            }
        }
    }
    fn import(&mut self, tree: &UseTree) {
        let names = &self.ast.idents[tree.path];
        for (i, n) in names.iter().enumerate() {
            let class = match tokens::shape(n.sym) {
                Class::Variable if i + 1 < names.len() || tree.braced => Class::Module,
                Class::Primitive => Class::Module,
                class => class,
            };
            self.set(n.span, class);
        }
        if !tree.alias.is_none() {
            self.set(tree.alias.span, tokens::shape(tree.alias.sym));
        }
        for t in &self.ast.uses[tree.children] {
            self.import(t);
        }
    }

    fn contracts(&mut self) {
        for it in &self.ast.items.raw {
            let ItemKind::Fn(f) = it.kind else { continue };
            for e in self.ast.expr_lists[f.requires].iter().chain(&self.ast.expr_lists[f.ensures]) {
                for i in self.within(self.ast.exprs[*e].span) {
                    if self.marks[i].class != Class::Field && self.marks[i].class != Class::Method {
                        self.word_at(Some(i), &[sym::OLD, sym::RESULT], Class::Contract);
                    }
                }
            }
        }
        for i in 0..self.ast.tokens.len() {
            if !matches!(self.ast.tokens[i].kind, TokenKind::KwRequires | TokenKind::KwEnsures) {
                continue;
            }
            let rest = self.ast.tokens[i + 1..].iter().take_while(|t| !t.nl && t.kind != TokenKind::LBrace).count();
            for at in i + 1..i + 1 + rest {
                if self.ast.tokens[at - 1].kind != TokenKind::Dot {
                    self.word_at(Some(at), &[sym::OLD, sym::RESULT], Class::Contract);
                }
            }
        }
    }

    fn name_kinds(&mut self) {
        for (i, (t, m)) in self.ast.tokens.iter().zip(self.marks.iter_mut()).enumerate() {
            if t.kind == TokenKind::Ident
                && m.class == Class::Type
                && !self.associated.contains(&i)
                && let Some(class) = self.named.class(t.sym())
            {
                m.class = class;
            }
        }
    }

    fn scopes(&mut self) {
        let mut names: FxHashMap<Symbol, Mark> = Default::default();
        for it in &self.ast.items.raw {
            names.clear();
            let generics = match it.kind {
                ItemKind::Fn(f) => f.generics,
                ItemKind::Struct { generics, .. } | ItemKind::Enum { generics, .. } | ItemKind::TypeAlias { generics, .. } | ItemKind::Trait { generics, .. } | ItemKind::Service { generics, .. } | ItemKind::Impl { generics, .. } => generics,
                _ => Generics::default(),
            };
            names.extend(self.ast.generic_params[generics.params].iter().map(|p| (p.name.sym, Class::TypeParam.into())));
            let range = it.tokens.range();
            let body = matches!(it.kind, ItemKind::Fn(_) | ItemKind::Law { .. } | ItemKind::Test { .. });
            if names.is_empty() && !body || range.end > self.marks.len() {
                continue;
            }
            for i in range {
                let t = self.ast.tokens[i];
                if t.kind != TokenKind::Ident {
                    continue;
                }
                let m = self.marks[i];
                if m.modifiers.has(Modifiers::DECLARATION) {
                    if body && matches!(m.class, Class::Variable | Class::Parameter) {
                        let modifiers = Modifiers(m.modifiers.0 & !Modifiers::DECLARATION.0);
                        names.insert(t.sym(), Mark { modifiers, ..m });
                    }
                } else if matches!(m.class, Class::Type | Class::Variable | Class::Constant | Class::Function | Class::Error | Class::Trait)
                    && let Some(found) = names.get(&t.sym())
                {
                    self.marks[i] = *found;
                }
            }
        }
    }
}
