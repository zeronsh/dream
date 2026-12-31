use dream_base::written::{ONLY_NAMED, TAKEN_BY, as_written, base_name, names_without_right};
use crate::value::IntTy;
use crate::world::{Def, ModId, World};
use dream_ast::*;
use dream_base::{Diag, FxHashMap, FxHashSet, Symbol, sym};

pub type MarkMap = FxHashMap<Symbol, (Symbol, ModId)>;

#[derive(Clone, Copy)]
pub struct Marks<'m> {
    pub here: &'m MarkMap,
    pub before: &'m MarkMap,
}
impl Marks<'_> {
    fn get(&self, s: Symbol) -> Option<(Symbol, ModId)> {
        let s = as_written(s);
        match self.here.get(&s) {
            None if !self.before.is_empty() => self.before.get(&s).copied(),
            found => found.copied(),
        }
    }
    fn has(&self, s: Symbol) -> bool {
        self.get(s).is_some()
    }
}

macro_rules! sizes {
    ($($f:ident)*) => {
        #[derive(Clone, Copy, Default)]
        pub struct Sizes { $(pub $f: usize,)* pub tokens: usize }
        impl Sizes {
            pub fn of(a: &Ast) -> Sizes {
                Sizes { $($f: a.$f.raw.len(),)* tokens: a.tokens.len() }
            }
            pub fn reserve(&self, a: &mut Ast, tokens: usize) {
                let done = (a.tokens.len() - self.tokens).max(1);
                a.tokens.reserve(tokens);
                $(let grown = a.$f.raw.len() - self.$f; a.$f.raw.reserve((grown as u64 * tokens as u64 * 9 / 8 / done as u64) as usize);)*
            }
        }
    };
}
sizes! { items exprs pats tys stmts segs generic_params args params fields variants field_inits field_pats attrs uses idents fn_ty_params closure_params }

#[derive(Default)]
pub struct Names {
    pub bound: FxHashSet<Symbol>,
    pub imports: FxHashMap<Symbol, Vec<Symbol>>,
    settled: FxHashMap<(Symbol, ModId, bool), Symbol>,
    pub places: FxHashMap<Symbol, dream_base::Span>,
    asked: FxHashSet<Symbol>,
    in_patterns: FxHashSet<Symbol>,
    pub looked_up: FxHashSet<Symbol>,
    labels: FxHashSet<Symbol>,
}

pub struct Settler<'s, 'w> {
    pub world: &'s World<'w>,
    pub marks: Marks<'s>,
    pub names: &'s mut Names,
    pub call: ModId,
    pub site: dream_base::Span,
    pub diags: Vec<Diag>,
}

impl Settler<'_, '_> {
    pub fn run(&mut self, ast: &mut Ast, from: &Sizes) {
        let toks = &ast.tokens[from.tokens..];
        if !toks.iter().any(|t| matches!(t.kind, TokenKind::Ident | TokenKind::Label) && self.marks.has(t.sym())) {
            return;
        }
        let was_taken = toks.iter().any(|t| t.kind == TokenKind::Ident && as_written(t.sym()) != t.sym());
        if was_taken {
            bind_as_written(ast, from);
        }
        let toks = &ast.tokens[from.tokens..];
        let mut local: FxHashSet<ItemId> = Default::default();
        for s in &ast.stmts.raw[from.stmts..] {
            if let StmtKind::Item(i) = s.kind {
                local.insert(i);
            }
        }
        let mut members: FxHashSet<ItemId> = Default::default();
        for it in &ast.items.raw[from.items..] {
            if let ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } = it.kind {
                members.extend(&ast.item_lists[items]);
            }
        }
        let mut made: FxHashSet<Symbol> = Default::default();
        let mut plain: FxHashSet<Symbol> = Default::default();
        let mut quotes = false;
        for p in &ast.pats.raw[from.pats..] {
            if let PatKind::Bind { name, .. } = p.kind {
                self.bind(name.sym);
                if self.marks.has(name.sym) {
                    self.names.in_patterns.insert(name.sym);
                }
            }
        }
        for e in &ast.exprs.raw[from.exprs..] {
            match e.kind {
                ExprKind::Quant { var, .. } => self.bind(var.sym),
                ExprKind::Quote(_) => quotes = true,
                ExprKind::Loop { label, .. } | ExprKind::While { label, .. } | ExprKind::For { label, .. } if self.marks.has(label.sym) => {
                    self.names.labels.insert(label.sym);
                }
                _ => {}
            }
        }
        let given = |base: Symbol| toks.iter().any(|t| t.kind == TokenKind::Ident && t.sym() == base);
        for p in &ast.params.raw[from.params..] {
            if let Some((base, _)) = self.marks.get(p.name.sym) {
                if given(base) || self.names.bound.contains(&p.name.sym) {
                    self.bind(p.name.sym);
                } else {
                    plain.insert(p.name.sym);
                }
            }
        }
        for (i, it) in ast.items.raw.iter().enumerate().skip(from.items) {
            if local.contains(&ItemId(i as u32)) {
                self.bind(it.name.sym);
            } else {
                plain.insert(it.name.sym);
                if matches!(it.kind, ItemKind::Fn(_)) && !members.contains(&ItemId(i as u32)) {
                    made.insert(it.name.sym);
                }
            }
        }
        plain.extend(ast.generic_params.raw[from.generic_params..].iter().map(|g| g.name.sym));

        let macros: FxHashSet<u32> = {
            let paths = ast.exprs.raw[from.exprs..].iter().filter_map(|e| if let ExprKind::MacroCall { path, .. } = e.kind { Some(path) } else { None });
            let pats = ast.pats.raw[from.pats..].iter().filter_map(|e| if let PatKind::MacroCall { path, .. } = e.kind { Some(path) } else { None });
            let tys = ast.tys.raw[from.tys..].iter().filter_map(|e| if let TyKind::MacroCall { path, .. } = e.kind { Some(path) } else { None });
            let items = ast.items.raw[from.items..].iter().filter_map(|e| if let ItemKind::MacroCall { path, .. } = e.kind { Some(path) } else { None });
            paths.chain(pats).chain(tys).chain(items).map(|p| p.segs.start).collect()
        };
        for i in from.segs..ast.segs.raw.len() {
            let mut name = ast.segs.raw[i].name;
            if !self.marks.has(name.sym) {
                continue;
            }
            let written = as_written(name.sym);
            if self.names.bound.contains(&written) || plain.contains(&written) {
                name.sym = written;
                ast.segs.raw[i].name = name;
            }
            if self.names.bound.contains(&name.sym) {
                if made.contains(&name.sym) {
                    self.made_here(name.sym);
                } else {
                    self.outside(name.sym);
                }
                continue;
            }
            let settled = if plain.contains(&name.sym) {
                Symbol::intern(base_name(name.sym))
            } else if macros.contains(&(i as u32)) {
                self.macro_name(name.sym)
            } else {
                self.free(name)
            };
            ast.segs.raw[i].name.sym = settled;
        }

        for i in from.attrs..ast.attrs.raw.len() {
            let name = ast.attrs.raw[i].name.sym;
            let Some((base, _)) = self.marks.get(name) else { continue };
            ast.attrs.raw[i].name.sym = if dream_ast::attribute::is_of_the_language(base) { base } else { self.macro_name(name) };
        }

        if quotes {
            self.settle_quotes(ast, from);
        }

        let marks = self.marks;
        let bound = &self.names.bound;
        let bare = |n: &mut Ident| {
            if let Some((base, _)) = marks.get(n.sym) {
                n.sym = Symbol::intern(base_name(base));
            }
        };
        let kept = |n: &mut Ident| {
            if !bound.contains(&n.sym) {
                bare(n);
            }
        };
        ast.items.raw.iter_mut().enumerate().skip(from.items).for_each(|(i, x)| {
            let id = ItemId(i as u32);
            let is_seen = members.contains(&id) || matches!(x.kind, ItemKind::Fn(_)) && !local.contains(&id);
            if is_seen { bare(&mut x.name) } else { kept(&mut x.name) }
            if let ItemKind::Use(u) = &mut x.kind {
                bare(&mut u.alias);
            }
        });
        ast.params.raw[from.params..].iter_mut().for_each(|x| kept(&mut x.name));
        ast.fn_ty_params.raw[from.fn_ty_params..].iter_mut().for_each(|x| kept(&mut x.name));
        ast.generic_params.raw[from.generic_params..].iter_mut().for_each(|x| bare(&mut x.name));
        ast.args.raw[from.args..].iter_mut().for_each(|x| bare(&mut x.name));
        ast.fields.raw[from.fields..].iter_mut().for_each(|x| bare(&mut x.name));
        ast.variants.raw[from.variants..].iter_mut().for_each(|x| bare(&mut x.name));
        ast.field_inits.raw[from.field_inits..].iter_mut().for_each(|x| bare(&mut x.name));
        ast.field_pats.raw[from.field_pats..].iter_mut().for_each(|x| bare(&mut x.name));
        let params: FxHashSet<u32> = ast.origins(from.items, from.tys, [from.params, from.fn_ty_params, from.closure_params, from.fields]).flat_map(|l| l.start..l.start + l.len).collect();
        ast.idents.raw.iter_mut().enumerate().skip(from.idents).for_each(|(i, x)| if params.contains(&(i as u32)) { kept(x) } else { bare(x) });
        ast.uses.raw[from.uses..].iter_mut().for_each(|x| bare(&mut x.alias));
        for e in &mut ast.exprs.raw[from.exprs..] {
            if let ExprKind::Field(_, name) | ExprKind::Method { name, .. } = &mut e.kind {
                bare(name);
            }
            if let ExprKind::Break { label, .. } | ExprKind::Continue { label } = &mut e.kind
                && !self.names.labels.contains(&label.sym)
            {
                bare(label);
            }
        }
    }
    fn settle_quotes(&self, ast: &mut Ast, from: &Sizes) {
        for e in &ast.exprs.raw[from.exprs..] {
            let ExprKind::Quote(range) = e.kind else { continue };
            for i in range.range() {
                let t = ast.tokens[i];
                if t.kind == TokenKind::Label
                    && !self.names.labels.contains(&t.sym())
                    && let Some((base, _)) = self.marks.get(t.sym())
                {
                    ast.tokens[i].val = Symbol::intern(base_name(base)).0;
                }
                if t.kind != TokenKind::Ident {
                    continue;
                }
                if self.names.bound.contains(&as_written(t.sym())) {
                    ast.tokens[i].val = as_written(t.sym()).0;
                    continue;
                }
                let Some((base, home, right)) = self.origin(t.sym()) else { continue };
                let before = ast.tokens[i - 1].kind;
                let is_macro = before == TokenKind::At && !dream_ast::attribute::is_of_the_language(base) || ast.tokens.get(i + 1).is_some_and(|n| n.kind == TokenKind::Bang && !n.ws);
                let known = match before {
                    TokenKind::Dot => false,
                    _ if is_macro => self.world.find_macro(home, base).is_some(),
                    _ => !primitive(base.as_str()) && self.world.lookup(home, base).is_some(),
                };
                ast.tokens[i].val = if known { self.at_home(base, home, right) } else { base }.0;
            }
        }
    }
    fn origin(&self, s: Symbol) -> Option<(Symbol, ModId, bool)> {
        let (base, home) = self.marks.get(s)?;
        let had_right = !names_without_right(base);
        let (base, home) = self.world.alias(base).unwrap_or((base, home));
        let takers = s.as_str().split(TAKEN_BY).skip(1);
        let right = had_right && takers.filter_map(|by| by.parse().ok()).all(|by| self.world.are_of_one_house(ModId(by), home));
        Some((base, home, right))
    }
    fn bind(&mut self, s: Symbol) {
        if self.marks.has(s) {
            self.names.bound.insert(s);
        }
    }
    fn made_here(&mut self, name: Symbol) {
        if self.names.asked.insert(name) {
            let own = Symbol::intern(base_name(name));
            let path = self.world.module(self.call).path.iter().copied().chain([own]).collect();
            self.names.imports.insert(name, path);
        }
    }
    fn outside(&mut self, name: Symbol) {
        if !self.names.asked.insert(name) {
            return;
        }
        let Some((base, home, _)) = self.origin(name) else { return };
        if !self.world.is_new(home) {
            self.names.looked_up.insert(base);
        }
        let is_fn = |def: Def| matches!(def, Def::Item(r) if matches!(self.world.item(r).kind, ItemKind::Fn(_)));
        if let Some(def) = self.world.lookup(home, base)
            && (is_fn(def) || !self.names.in_patterns.contains(&name))
        {
            self.names.imports.entry(name).or_insert_with(|| self.world.path_of(def));
        }
    }
    fn macro_name(&self, s: Symbol) -> Symbol {
        let Some((base, home, right)) = self.origin(s) else { return s };
        if self.world.find_macro(home, base).is_some() { self.at_home(base, home, right) } else { base }
    }
    fn at_home(&self, base: Symbol, home: ModId, right: bool) -> Symbol {
        let home = &self.world.module(home).name;
        Symbol::intern(&if right { format!("{base}#{home}") } else { format!("{base}#{ONLY_NAMED}{home}") })
    }
    fn is_guarded(&self, def: Def) -> bool {
        let Def::Item(r) = def else { return false };
        self.world.is_guarded(r)
    }
    fn free(&mut self, name: Ident) -> Symbol {
        let Some((base, home, right)) = self.origin(name.sym) else { return name.sym };
        if let Some(s) = self.names.settled.get(&(base, home, right)) {
            return *s;
        }
        let text = base.as_str();
        if primitive(text) {
            return base;
        }
        let lower = text.starts_with(|c: char| c.is_ascii_lowercase() || c == '_');
        let found = self.world.lookup(home, base);
        let stays = if lower { !self.world.is_new(home) } else { home == self.call && !found.is_some_and(|d| self.is_guarded(d)) };
        if !stays {
            self.names.looked_up.insert(base);
        }
        let Some(def) = found else {
            if lower {
                let d = Diag::error("E0312", name.span, format!("`{text}` is not known where the macro is defined"));
                self.diags.push(d.note(format!("code in `quote` cannot see names at the call; splice them with `$` instead of writing `{text}`")));
            }
            return base;
        };
        if !lower && !self.is_guarded(def) && self.world.lookup(self.call, base) == Some(def) {
            self.names.settled.insert((base, home, right), base);
            return base;
        }
        let alias = self.at_home(base, home, right);
        self.names.settled.insert((base, home, right), alias);
        if !right {
            self.names.places.insert(alias, self.site);
        }
        self.names.imports.entry(alias).or_insert_with(|| self.world.path_of(def));
        alias
    }
}

fn bind_as_written(ast: &mut Ast, from: &Sizes) {
    let written = |n: &mut Ident| n.sym = as_written(n.sym);
    ast.pats.raw[from.pats..].iter_mut().for_each(|p| {
        if let PatKind::Bind { name, .. } = &mut p.kind {
            written(name);
        }
    });
    ast.exprs.raw[from.exprs..].iter_mut().for_each(|e| {
        if let ExprKind::Quant { var, .. } = &mut e.kind {
            written(var);
        }
    });
    ast.items.raw[from.items..].iter_mut().for_each(|x| written(&mut x.name));
    ast.params.raw[from.params..].iter_mut().for_each(|x| written(&mut x.name));
    ast.fn_ty_params.raw[from.fn_ty_params..].iter_mut().for_each(|x| written(&mut x.name));
    ast.generic_params.raw[from.generic_params..].iter_mut().for_each(|x| written(&mut x.name));
    ast.idents.raw[from.idents..].iter_mut().for_each(written);
}

pub fn primitive(s: &str) -> bool {
    IntTy::named(s).is_some() || matches!(s, "f16" | "f32" | "f64" | "bool" | "char" | "str" | "never" | "ptr" | "_")
}

pub fn import_items(ast: &mut Ast, names: &Names, done: &mut FxHashSet<Symbol>) {
    let mut fresh: Vec<_> = names.imports.iter().filter(|(a, _)| !done.contains(a)).collect();
    fresh.sort_by_key(|(a, _)| a.as_str());
    for (alias, path) in fresh {
        done.insert(*alias);
        let at = names.places.get(alias).copied().unwrap_or(dream_base::Span::NONE);
        let ident = |s: Symbol| Ident { sym: s, span: at };
        let path = ast.idents.extend(path.iter().map(|s| ident(*s)));
        let tree = UseTree { path, alias: ident(*alias), children: dream_base::List::EMPTY, braced: false };
        let item = Item { kind: ItemKind::Use(tree), name: ident(sym::EMPTY), span: dream_base::Span::NONE, is_pub: false, attrs: dream_base::List::EMPTY, tokens: TokenRange::default() };
        let id = ast.items.push(item);
        ast.root.push(id);
    }
}
