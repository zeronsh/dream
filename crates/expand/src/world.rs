use crate::value::AdtId;
use dream_ast::*;
use dream_base::{FxHashMap, List, SourceMap, Symbol, sym};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct ItemRef {
    pub file: u32,
    pub item: ItemId,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct ModId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Def {
    Item(ItemRef),
    Module(ModId),
    Variant(AdtId, u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Head {
    Adt(AdtId),
    Prim(Symbol),
    Slice,
    Tuple,
    Any,
}

pub struct VariantShapeInfo {
    pub name: Symbol,
    pub fields: List<FieldDecl>,
    pub names: Vec<Symbol>,
    pub shape: VariantShape,
}
pub struct Adt {
    pub name: Symbol,
    pub module: ModId,
    pub item: Option<ItemRef>,
    pub is_enum: bool,
    pub variants: Vec<VariantShapeInfo>,
}
impl Adt {
    pub fn field_index(&self, name: Symbol) -> Option<usize> {
        self.variants[0].names.iter().position(|n| *n == name)
    }
    pub fn variant(&self, name: Symbol) -> Option<usize> {
        self.variants.iter().position(|v| v.name == name)
    }
}

#[derive(Default)]
pub struct Module {
    pub name: String,
    pub path: Vec<Symbol>,
    pub items: FxHashMap<Symbol, ItemRef>,
    pub macros: FxHashMap<Symbol, ItemRef>,
    pub uses: FxHashMap<Symbol, Vec<Symbol>>,
}

pub struct World<'a> {
    pub asts: &'a [Ast],
    pub sm: &'a SourceMap,
    pub modules: Vec<Module>,
    pub by_name: FxHashMap<String, ModId>,
    pub prelude: Option<ModId>,
    pub adts: Vec<Adt>,
    pub adt_of: FxHashMap<ItemRef, AdtId>,
    pub methods: FxHashMap<(Head, Symbol), Vec<ItemRef>>,
    pub impls: FxHashMap<Head, Vec<ItemRef>>,
    pub impl_of: FxHashMap<ItemRef, ItemRef>,
    std_adts: FxHashMap<Symbol, AdtId>,
    pub heads: Heads,
}

const BUILTIN_ADTS: [(&str, &[(&str, &[&str])]); 7] = [
    ("Option", &[("None", &[]), ("Some", &["0"])]),
    ("Result", &[("Ok", &["0"]), ("Err", &["0"])]),
    ("Ordering", &[("Less", &[]), ("Equal", &[]), ("Greater", &[])]),
    ("MacroError", &[("MacroError", &["msg", "span"])]),
    ("TokenKind", &[("Name", &[]), ("Keyword", &[]), ("Int", &[]), ("Float", &[]), ("Str", &[]), ("Char", &[]), ("Open", &[]), ("Close", &[]), ("Punct", &[])]),
    ("TypeKind", &[("Struct", &[]), ("Enum", &[]), ("Other", &[])]),
    ("range", &[("range", &["start", "end", "inclusive"])]),
];

macro_rules! heads {
    ($($f:ident = $name:literal),*) => {
        pub struct Heads { $(pub $f: Head),* }
        impl Default for Heads {
            fn default() -> Heads {
                Heads { $($f: Head::Any),* }
            }
        }
        impl Heads {
            fn new(w: &World) -> Heads {
                Heads { $($f: w.std_head(Symbol::intern($name))),* }
            }
        }
    };
}
heads! { string = "String", vec = "Vec", map = "Map", set = "Set", code = "Code", token = "Token", parser = "Parser", ty = "Type", field = "Field", variant = "Variant", attr = "Attr", span = "Span" }

impl<'a> World<'a> {
    pub fn std_head(&self, name: Symbol) -> Head {
        self.std_adts.get(&name).map_or(Head::Prim(name), |a| Head::Adt(*a))
    }
    pub fn new(asts: &'a [Ast], sm: &'a SourceMap) -> World<'a> {
        let mut w = World {
            asts,
            sm,
            modules: Vec::with_capacity(asts.len()),
            by_name: Default::default(),
            prelude: None,
            adts: vec![],
            adt_of: Default::default(),
            methods: Default::default(),
            impls: Default::default(),
            impl_of: Default::default(),
            std_adts: Default::default(),
            heads: Heads::default(),
        };
        for (name, variants) in BUILTIN_ADTS {
            let variants = variants.iter().map(|(n, fields)| VariantShapeInfo {
                name: Symbol::intern(n),
                fields: List::EMPTY,
                names: fields.iter().map(|f| Symbol::intern(f)).collect(),
                shape: if fields.is_empty() { VariantShape::Unit } else if matches!(*n, "MacroError" | "range") { VariantShape::Record } else { VariantShape::Tuple },
            });
            w.adts.push(Adt { name: Symbol::intern(name), module: ModId(0), item: None, is_enum: !matches!(name, "MacroError" | "range"), variants: variants.collect() });
        }
        for file in 0..asts.len() as u32 {
            w.add_module(file);
        }
        w.prelude = w.by_name.get("std.prelude").copied();
        w.heads = Heads::new(&w);
        for file in 0..asts.len() as u32 {
            w.add_impls(file);
        }
        w
    }
    pub fn ast(&self, r: ItemRef) -> &'a Ast {
        &self.asts[r.file as usize]
    }
    pub fn item(&self, r: ItemRef) -> &'a Item {
        &self.asts[r.file as usize].items[r.item]
    }
    pub fn module(&self, m: ModId) -> &Module {
        &self.modules[m.0 as usize]
    }
    pub fn adt(&self, a: AdtId) -> &Adt {
        &self.adts[a.0 as usize]
    }

    fn add_module(&mut self, file: u32) {
        let ast = &self.asts[file as usize];
        let id = ModId(self.modules.len() as u32);
        let name = match ast.file.0 {
            f if (f.0 as usize) < self.sm.files.len() => self.sm.file(f).module.clone(),
            _ => format!("module{file}"),
        };
        let path = name.split('.').map(Symbol::intern).collect();
        let mut m = Module { path, name: name.clone(), ..Default::default() };
        for &i in &ast.root {
            let it = &ast.items[i];
            let r = ItemRef { file, item: i };
            match it.kind {
                ItemKind::Fn(f) if f.flavor == FnFlavor::Macro => {
                    m.macros.entry(it.name.sym).or_insert(r);
                }
                ItemKind::Use(u) => add_use(ast, &u, &mut vec![], &mut m.uses),
                ItemKind::Impl { .. } | ItemKind::Test { .. } | ItemKind::MacroCall { .. } | ItemKind::Error => {}
                _ => {
                    m.items.entry(it.name.sym).or_insert(r);
                }
            }
            self.add_adt(id, r, name.starts_with("std."));
        }
        self.by_name.entry(name).or_insert(id);
        self.modules.push(m);
    }
    fn add_adt(&mut self, module: ModId, r: ItemRef, in_std: bool) {
        let ast = self.ast(r);
        let it = self.item(r);
        let names = |fs: List<FieldDecl>| ast.fields[fs].iter().map(|f| f.name.sym).collect();
        let (is_enum, variants) = match it.kind {
            ItemKind::Struct { fields, tuple, .. } => {
                let shape = if tuple { VariantShape::Tuple } else if fields.is_empty() { VariantShape::Unit } else { VariantShape::Record };
                (false, vec![VariantShapeInfo { name: it.name.sym, fields, names: names(fields), shape }])
            }
            ItemKind::Enum { variants, .. } => (true, ast.variants[variants].iter().map(|v| VariantShapeInfo { name: v.name.sym, fields: v.fields, names: names(v.fields), shape: v.shape }).collect()),
            _ => return,
        };
        let adt = Adt { name: it.name.sym, module, item: Some(r), is_enum, variants };
        let known = if in_std { self.adts[..BUILTIN_ADTS.len()].iter().position(|a| a.name == adt.name) } else { None };
        let id = match known {
            Some(i) => {
                self.adts[i] = adt;
                i
            }
            None => {
                self.adts.push(adt);
                self.adts.len() - 1
            }
        };
        self.adt_of.insert(r, AdtId(id as u32));
        if in_std {
            self.std_adts.entry(self.adts[id].name).or_insert(AdtId(id as u32));
        }
    }

    fn add_impls(&mut self, file: u32) {
        let ast = &self.asts[file as usize];
        let m = ModId(file);
        for &i in &ast.root {
            let r = ItemRef { file, item: i };
            let ItemKind::Impl { generics, ty, items, .. } = ast.items[i].kind else { continue };
            let Some(head) = self.head(ast, m, &generics, ty) else { continue };
            self.impls.entry(head).or_default().push(r);
            for &f in &ast.item_lists[items] {
                let fr = ItemRef { file, item: f };
                self.methods.entry((head, ast.items[f].name.sym)).or_default().push(fr);
                self.impl_of.insert(fr, r);
            }
        }
    }
    pub fn head(&self, ast: &Ast, m: ModId, generics: &Generics, ty: TyId) -> Option<Head> {
        Some(match ast.tys[ty].kind {
            TyKind::Path(p) => {
                if let Some(n) = ast.single_ident(p)
                    && ast.generic_params[generics.params].iter().any(|g| g.name.sym == n.sym)
                {
                    return Some(Head::Any);
                }
                let segs = ast.segs[p.segs].iter().map(|s| s.name.sym).collect::<Vec<_>>();
                match self.resolve_path(m, &segs) {
                    Some(Def::Item(r)) if self.adt_of.contains_key(&r) => Head::Adt(self.adt_of[&r]),
                    _ => Head::Prim(segs[0]),
                }
            }
            TyKind::Slice(_) | TyKind::Array(..) => Head::Slice,
            TyKind::Tuple(_) => Head::Tuple,
            TyKind::Mut(t) | TyKind::View(t) => return self.head(ast, m, generics, t),
            TyKind::Option(_) => Head::Adt(AdtId::OPTION),
            _ => return None,
        })
    }

    pub fn lookup(&self, m: ModId, name: Symbol) -> Option<Def> {
        match self.alias(name) {
            Some((base, home)) => self.lookup_depth(home, base, 0, true),
            None => self.lookup_depth(m, name, 0, true),
        }
    }
    pub fn alias(&self, name: Symbol) -> Option<(Symbol, ModId)> {
        let (base, home) = name.as_str().split_once('#')?;
        Some((Symbol::intern(base), *self.by_name.get(home)?))
    }
    fn lookup_depth(&self, m: ModId, name: Symbol, depth: u32, outer: bool) -> Option<Def> {
        if depth > 16 {
            return None;
        }
        let module = self.module(m);
        if let Some(r) = module.items.get(&name) {
            return Some(Def::Item(*r));
        }
        if let Some(path) = module.uses.get(&name)
            && let Some(d) = self.absolute(path, depth + 1)
        {
            return Some(d);
        }
        if !outer {
            return None;
        }
        if let Some(p) = self.prelude
            && p != m
            && let Some(d) = self.lookup_depth(p, name, depth + 1, false)
        {
            return Some(d);
        }
        let first = self.by_name.get(name.as_str()).copied();
        first.map(Def::Module)
    }
    pub fn absolute(&self, path: &[Symbol], depth: u32) -> Option<Def> {
        let mut name = String::new();
        let mut best = None;
        for (i, s) in path.iter().enumerate() {
            if i > 0 {
                name.push('.');
            }
            name.push_str(s.as_str());
            if let Some(m) = self.by_name.get(name.as_str()) {
                best = Some((*m, i + 1));
            }
        }
        let (m, used) = best?;
        self.descend(Def::Module(m), &path[used..], depth)
    }
    fn descend(&self, mut d: Def, rest: &[Symbol], depth: u32) -> Option<Def> {
        for s in rest {
            d = match d {
                Def::Module(m) => match self.lookup_depth(m, *s, depth + 1, false) {
                    Some(d) => d,
                    None => Def::Module(*self.by_name.get(&format!("{}.{s}", self.module(m).name))?),
                },
                Def::Item(r) => {
                    let a = *self.adt_of.get(&r)?;
                    Def::Variant(a, self.adt(a).variant(*s)? as u32)
                }
                Def::Variant(..) => return None,
            };
        }
        Some(d)
    }
    pub fn resolve_path(&self, m: ModId, path: &[Symbol]) -> Option<Def> {
        match self.lookup(m, *path.first()?) {
            Some(d) => self.descend(d, &path[1..], 0),
            None => self.absolute(path, 0),
        }
    }
    pub fn find_macro(&self, m: ModId, name: Symbol) -> Option<ItemRef> {
        let (name, m) = self.alias(name).unwrap_or((name, m));
        let own = |m: ModId| self.module(m).macros.get(&name).copied();
        if let Some(r) = own(m) {
            return Some(r);
        }
        for source in [Some(m), self.prelude].into_iter().flatten() {
            if let Some(path) = self.module(source).uses.get(&name) {
                if let Some(r) = self.exported_macro(path, 0) {
                    return Some(r);
                }
            }
        }
        match self.lookup(m, name) {
            Some(Def::Module(m)) => own(m),
            _ => None,
        }
    }
    pub fn macro_at(&self, m: ModId, path: &[Symbol]) -> Option<ItemRef> {
        let (last, prefix) = path.split_last()?;
        match self.resolve_path(m, prefix)? {
            Def::Module(m) => self.module(m).macros.get(last).copied(),
            _ => None,
        }
    }
    fn exported_macro(&self, path: &[Symbol], depth: u32) -> Option<ItemRef> {
        let (last, prefix) = path.split_last()?;
        if depth > 16 {
            return None;
        }
        if let Some(Def::Module(m)) = self.absolute(prefix, 0) {
            if let Some(r) = self.module(m).macros.get(last) {
                return Some(*r);
            }
            if let Some(p) = self.module(m).uses.get(last) {
                return self.exported_macro(p, depth + 1);
            }
        }
        match self.absolute(path, 0) {
            Some(Def::Module(m)) => self.module(m).macros.get(last).copied(),
            _ => None,
        }
    }
    pub fn path_of(&self, d: Def) -> Vec<Symbol> {
        match d {
            Def::Module(m) => self.module(m).path.clone(),
            Def::Item(r) => {
                let mut p = self.modules[r.file as usize].path.clone();
                p.push(self.item(r).name.sym);
                p
            }
            Def::Variant(a, v) => {
                let adt = self.adt(a);
                let mut p = adt.item.map_or(vec![adt.name], |r| self.path_of(Def::Item(r)));
                p.push(adt.variants[v as usize].name);
                p
            }
        }
    }
    pub fn find_methods(&self, head: Head, name: Symbol) -> &[ItemRef] {
        self.methods.get(&(head, name)).map_or(&[], |v| v)
    }
    pub fn trait_default(&self, head: Head, name: Symbol) -> Option<ItemRef> {
        for r in self.impls.get(&head).into_iter().flatten() {
            let ast = self.ast(*r);
            let ItemKind::Impl { of, .. } = self.item(*r).kind else { continue };
            if of.is_none() {
                continue;
            }
            if let TyKind::Path(p) = ast.tys[of].kind
                && let segs = ast.segs[p.segs].iter().map(|s| s.name.sym).collect::<Vec<_>>()
                && let Some(Def::Item(t)) = self.resolve_path(ModId(r.file), &segs)
                && let Some(f) = self.trait_method(t, name, 0)
            {
                return Some(f);
            }
        }
        None
    }
    pub fn trait_method(&self, t: ItemRef, name: Symbol, depth: u32) -> Option<ItemRef> {
        let ast = self.ast(t);
        let ItemKind::Trait { items, supers, .. } = self.item(t).kind else { return None };
        for &i in &ast.item_lists[items] {
            if ast.items[i].name.sym == name && matches!(ast.items[i].kind, ItemKind::Fn(f) if !f.body_tokens.is_empty()) {
                return Some(ItemRef { file: t.file, item: i });
            }
        }
        if depth > 8 {
            return None;
        }
        ast.ty_lists[supers].iter().find_map(|s| {
            let TyKind::Path(p) = ast.tys[*s].kind else { return None };
            let segs = ast.segs[p.segs].iter().map(|s| s.name.sym).collect::<Vec<_>>();
            let Some(Def::Item(r)) = self.resolve_path(ModId(t.file), &segs) else { return None };
            self.trait_method(r, name, depth + 1)
        })
    }
}

fn add_use(ast: &Ast, u: &UseTree, prefix: &mut Vec<Symbol>, out: &mut FxHashMap<Symbol, Vec<Symbol>>) {
    let depth = prefix.len();
    prefix.extend(ast.idents[u.path].iter().map(|i| i.sym));
    if u.braced {
        for c in &ast.uses[u.children] {
            add_use(ast, c, prefix, out);
        }
    } else if u.alias.sym == sym::SELF_VALUE {
        prefix.pop();
        if let Some(l) = prefix.last() {
            out.insert(*l, prefix.clone());
        }
    } else {
        out.insert(u.alias.sym, prefix.clone());
    }
    prefix.truncate(depth);
}
