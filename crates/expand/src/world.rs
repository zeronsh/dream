use crate::elsewhere::{Elsewhere, Wanted};
use crate::value::AdtId;
use dream_base::packages::Reach;
use dream_base::written::ONLY_NAMED;
use dream_base::par::par_map;
use dream_ast::*;
use dream_base::source::Text;
use dream_base::{FxHashMap, FxHashSet, List, SourceMap, Symbol, sym};
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::Mutex;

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

#[derive(Clone)]
pub struct VariantShapeInfo {
    pub name: Symbol,
    pub fields: List<FieldDecl>,
    pub names: Vec<Symbol>,
    pub shape: VariantShape,
}
#[derive(Clone)]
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

#[derive(Clone, Default)]
pub struct Module {
    pub name: String,
    pub path: Vec<Symbol>,
    pub items: FxHashMap<Symbol, ItemRef>,
    pub macros: FxHashMap<Symbol, ItemRef>,
    pub uses: FxHashMap<Symbol, Vec<Symbol>>,
}

pub struct Brought {
    pub name: Symbol,
    pub module: ModId,
    pub item: Option<String>,
    pub is_pub: bool,
}

#[derive(Clone, Default)]
pub struct Layer {
    modules: Vec<Module>,
    by_name: FxHashMap<String, ModId>,
    prelude: Option<ModId>,
    adts: Vec<Adt>,
    adt_of: FxHashMap<ItemRef, AdtId>,
    methods: FxHashMap<(Head, Symbol), Vec<ItemRef>>,
    impls: FxHashMap<Head, Vec<ItemRef>>,
    impl_of: FxHashMap<ItemRef, ItemRef>,
    std_adts: FxHashMap<Symbol, AdtId>,
    guarded: FxHashSet<ItemRef>,
    heads: Heads,
}

impl Layer {
    pub fn files(&self) -> usize {
        self.modules.len()
    }
    fn adts_in(&self, file: ModId) -> std::ops::Range<usize> {
        self.adts.partition_point(|a| a.module.0 < file.0)..self.adts.partition_point(|a| a.module.0 <= file.0)
    }
    fn stands_for(&self, i: usize, file: ModId, new: &Module, adts: &[(ItemRef, Adt)]) -> bool {
        let old = &self.modules[i];
        let had = &self.adts[self.adts_in(file)];
        let is_adt = |m: &Module, name: Symbol, of: &dyn Fn(ItemRef) -> bool| m.items.get(&name).map(|r| of(*r));
        let is_as_before = |name: &Symbol| {
            let was = is_adt(old, *name, &|r| self.adt_of.contains_key(&r));
            let is = is_adt(new, *name, &|r| adts.iter().any(|a| a.0 == r));
            was.unwrap_or(false) == is.unwrap_or(false) && (was.is_some() == is.is_some() || !new.uses.contains_key(name) && !self.by_name.contains_key(&format!("{}.{name}", old.name)))
        };
        old.name == new.name && old.uses == new.uses && had.iter().map(|a| (a.name, a.is_enum)).eq(adts.iter().map(|a| (a.1.name, a.1.is_enum))) && old.items.keys().chain(new.items.keys()).all(is_as_before)
    }
    pub fn may_have(&self, file: usize, name: Symbol) -> bool {
        self.modules.get(file).is_none_or(|m| m.items.contains_key(&name))
    }
}

struct ImplIn {
    head: Head,
    item: ItemRef,
    members: Vec<(Symbol, ItemRef)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct InVain {
    pub method: Symbol,
    pub of: Symbol,
}

struct Written<'a> {
    layer: &'a Layer,
    is_anew: Vec<bool>,
    again: FxHashMap<usize, usize>,
}

pub struct World<'a> {
    pub asts: &'a [Sheet],
    pub sm: &'a SourceMap,
    old: &'a Layer,
    written: Option<Written<'a>>,
    new: Layer,
    homes: Vec<u32>,
    looked_into: Mutex<Vec<ItemRef>>,
    pub is_settled: bool,
    all: Vec<Option<Vec<ItemRef>>>,
    first_of_all: usize,
    noted_from: usize,
    missed: Mutex<Vec<u32>>,
    uses_read: Mutex<Vec<u32>>,
    in_vain: Mutex<Vec<InVain>>,
    named: Mutex<FxHashSet<Symbol>>,
    wanted: Mutex<BTreeMap<(PathBuf, String), Text>>,
}

const BUILTIN_ADTS: [(&str, &[(&str, &[&str])]); 9] = [
    ("Option", &[("None", &[]), ("Some", &["0"])]),
    ("Result", &[("Ok", &["0"]), ("Err", &["0"])]),
    ("Ordering", &[("Less", &[]), ("Equal", &[]), ("Greater", &[])]),
    ("MacroError", &[("MacroError", &["msg", "span"])]),
    ("TokenKind", &[("Name", &[]), ("Keyword", &[]), ("Int", &[]), ("Float", &[]), ("Str", &[]), ("Char", &[]), ("Open", &[]), ("Close", &[]), ("Punct", &[])]),
    ("TypeKind", &[("Struct", &[]), ("Enum", &[]), ("Other", &[])]),
    ("range", &[("range", &["start", "end", "inclusive"])]),
    ("ItemKind", &[("Fn", &[]), ("Macro", &[]), ("Struct", &[]), ("Enum", &[]), ("Trait", &[]), ("Service", &[]), ("Impl", &[]), ("Const", &[]), ("Alias", &[]), ("Test", &[]), ("Law", &[]), ("Other", &[])]),
    ("Passing", &[("Read", &[]), ("Mut", &[]), ("Move", &[])]),
];

macro_rules! heads {
    ($($f:ident = $name:literal),*) => {
        #[derive(Clone, Copy)]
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
pub type Roots = [Option<Vec<(u32, ItemId)>>];

heads! { string = "String", vec = "Vec", map = "Map", set = "Set", code = "Code", token = "Token", parser = "Parser", ty = "Type", field = "Field", variant = "Variant", attr = "Attr", span = "Span", item = "Item", param = "Param", module = "Module" }

impl<'a> World<'a> {
    pub fn std_head(&self, name: Symbol) -> Head {
        self.std_adt(name).map_or(Head::Prim(name), Head::Adt)
    }
    pub fn of_macros(&self, name: &str) -> Option<AdtId> {
        let home = self.module_named("std.macros")?;
        self.adt_of(*self.module(home).items.get(&Symbol::intern(name))?)
    }
    fn std_adt(&self, name: Symbol) -> Option<AdtId> {
        self.old.std_adts.get(&name).or_else(|| self.new.std_adts.get(&name)).copied()
    }
    fn empty(asts: &'a [Sheet], sm: &'a SourceMap, old: &'a Layer) -> World<'a> {
        World { asts, sm, old, written: None, new: Layer::default(), homes: vec![], looked_into: Mutex::default(), missed: Mutex::default(), uses_read: Mutex::default(), in_vain: Mutex::default(), named: Mutex::default(), wanted: Mutex::default(), is_settled: false, all: vec![], first_of_all: 0, noted_from: old.files() }
    }
    pub fn new(asts: &'a [Sheet], sm: &'a SourceMap, old: &'a Layer, written: Option<(&'a Layer, &[bool])>) -> World<'a> {
        let files: Vec<u32> = (old.files() as u32..asts.len() as u32).collect();
        let all = |w: &World, i: usize| w.root_of(files[i]);
        World::of_roots(World::empty(asts, sm, old), files.len(), written, &all)
    }
    pub fn of_pieces(asts: &'a [Sheet], sm: &'a SourceMap, old: &'a Layer, written: Option<&'a Layer>, roots: &Roots, pieces: &[usize]) -> World<'a> {
        let first = old.files();
        let homes = pieces.iter().map(|of| (first + *of) as u32).collect();
        let is_anew: Vec<bool> = roots.iter().map(Option::is_some).collect();
        let of = |w: &World, i: usize| match &roots[i] {
            Some(root) => root.iter().map(|(file, item)| ItemRef { file: *file, item: *item }).collect(),
            None => w.written_in((first + i) as u32),
        };
        World::of_roots(World { homes, ..World::empty(asts, sm, old) }, roots.len(), written.map(|l| (l, &is_anew[..])), &of)
    }
    fn of_roots(mut w: World<'a>, files: usize, written: Option<(&'a Layer, &[bool])>, root: &(dyn Fn(&World, usize) -> Vec<ItemRef> + Sync)) -> World<'a> {
        let first = w.old.files();
        if w.adt_count() == 0 {
            w.add_builtin_adts();
        }
        let written = written.filter(|(layer, is_anew)| layer.files() == files && is_anew.len() == files);
        let work: Vec<usize> = (0..files).filter(|i| written.is_none_or(|(_, is_anew)| is_anew[*i])).collect();
        let found = par_map(work.len(), 8, |k| w.module_in((first + work[k]) as u32, &root(&w, work[k])));
        if let Some((layer, is_anew)) = written {
            let fits = work.iter().zip(&found).all(|(i, (m, adts))| layer.stands_for(*i, ModId((first + *i) as u32), m, adts));
            if !fits {
                return World::of_roots(w, files, None, root);
            }
            w.written = Some(Written { layer, is_anew: is_anew.to_vec(), again: FxHashMap::default() });
            w.new.modules = vec![Module::default(); files];
        }
        w.new.modules.reserve(found.len());
        w.new.by_name.reserve(found.len());
        w.new.adt_of.reserve(found.iter().map(|f| f.1.len()).sum());
        work.iter().zip(found).for_each(|(i, found)| w.add_module((first + *i) as u32, found));
        let of_pieces: Vec<Module> = w.homes.iter().map(|m| w.module(ModId(*m)).clone()).collect();
        w.new.modules.extend(of_pieces);
        w.new.prelude = w.module_named("std.prelude");
        w.new.heads = if first == 0 { Heads::new(&w) } else { w.old.heads };
        let found = par_map(work.len(), 8, |k| w.impls_in(&root(&w, work[k])));
        let members = found.iter().flatten().map(|i| i.members.len()).sum();
        w.new.impl_of.reserve(members);
        w.new.methods.reserve(members / 2);
        found.into_iter().for_each(|f| w.add_impls(f));
        w
    }
    pub fn written_layer(asts: &'a [Sheet], sm: &'a SourceMap, old: &'a Layer) -> Layer {
        World::of_pieces(asts, sm, old, None, &vec![None; asts.len() - old.files()], &[]).new
    }
    fn written_in(&self, file: u32) -> Vec<ItemRef> {
        let a = &self.asts[file as usize];
        let is_written = |item: &&ItemId| !a.items[**item].tokens.is_empty() && a.items[**item].tokens.end as usize <= a.written;
        a.root.iter().filter(is_written).map(|item| ItemRef { file, item: *item }).collect()
    }
    fn stands_as_written(&self, file: u32) -> Option<(&'a Layer, usize)> {
        let w = self.written.as_ref()?;
        let i = (file as usize).checked_sub(self.old.files())?;
        w.is_anew.get(i).is_some_and(|is_anew| !is_anew).then_some((w.layer, i))
    }
    fn home_of(&self, r: &ItemRef) -> u32 {
        let first_piece = self.old.files() + self.new.modules.len() - self.homes.len();
        (r.file as usize).checked_sub(first_piece).and_then(|i| self.homes.get(i)).copied().unwrap_or(r.file)
    }
    fn all_of(&self, of: impl Fn(&Layer) -> Option<&Vec<ItemRef>>) -> Cow<'_, [ItemRef]> {
        let new = of(&self.new);
        let Some(w) = &self.written else { return Cow::Borrowed(new.or_else(|| of(self.old)).map_or(&[], |v| v)) };
        let known = of(w.layer).or_else(|| of(self.old)).map_or(&[][..], |v| v);
        let stays = |r: &ItemRef| (r.file as usize) < self.old.files() || self.stands_as_written(r.file).is_some();
        if new.is_none() && known.iter().all(stays) {
            return Cow::Borrowed(known);
        }
        let mut all: Vec<ItemRef> = known.iter().copied().filter(stays).chain(new.into_iter().flatten().copied()).collect();
        all.sort_by_key(|r| self.home_of(r));
        Cow::Owned(all)
    }
    pub fn settle(&mut self, roots: &Roots, pieces: &[usize]) {
        let all: Vec<Option<Vec<ItemRef>>> = roots.iter().map(|root| Some(root.as_ref()?.iter().map(|(file, item)| ItemRef { file: *file, item: *item }).collect())).collect();
        self.all = all.iter().chain(pieces.iter().map(|of| &all[*of])).cloned().collect();
        (self.is_settled, self.first_of_all) = (true, self.old.files());
    }
    pub fn items_in(&self, m: ModId) -> Vec<ItemRef> {
        let known = (m.0 as usize).checked_sub(self.first_of_all).and_then(|i| self.all.get(i)?.clone());
        known.unwrap_or_else(|| self.root_of(m.0))
    }
    pub fn into_layer(self) -> Layer {
        let items = (self.old.files()..self.asts.len()).flat_map(|f| self.asts[f].items.ids().map(move |item| ItemRef { file: f as u32, item }));
        let guarded = items.filter(|r| self.has_guard(*r)).collect();
        Layer { guarded, ..self.new }
    }
    fn has_guard(&self, r: ItemRef) -> bool {
        let ast = self.ast(r);
        ast.attrs[ast.items[r.item].attrs].iter().any(|a| matches!(a.name.sym, sym::SEALED | sym::INTERNAL))
    }
    pub fn is_guarded(&self, r: ItemRef) -> bool {
        if (r.file as usize) < self.old.files() { self.old.guarded.contains(&r) } else { self.has_guard(r) }
    }
    pub fn look_into(&self, r: ItemRef) {
        if r.file as usize >= self.noted_from {
            self.looked_into.lock().unwrap().push(r);
        }
    }
    pub fn noting_all(self) -> World<'a> {
        World { noted_from: 0, ..self }
    }
    pub fn noted(&self) -> Vec<(u32, ItemId)> {
        self.looked_into.lock().unwrap().iter().map(|r| (r.file, r.item)).collect()
    }
    pub fn miss(&self, by: ModId) {
        let mut all = self.missed.lock().unwrap();
        if !all.contains(&by.0) {
            all.push(by.0);
        }
    }
    pub fn found_none(&self, of: InVain) {
        let mut all = self.in_vain.lock().unwrap();
        if !all.contains(&of) {
            all.push(of);
        }
    }
    pub fn names_of_types(&self) -> FxHashSet<Symbol> {
        self.named.lock().unwrap().clone()
    }
    pub fn type_named(&self, m: ModId, path: &[Symbol]) -> Option<Def> {
        if m.0 as usize >= self.noted_from {
            self.named.lock().unwrap().extend(path);
        }
        self.resolve_path(m, path)
    }
    pub fn named_head(&self, head: Head) -> Option<Symbol> {
        match head {
            Head::Adt(a) => Some(self.adt(a).name),
            Head::Prim(name) => Some(name),
            Head::Slice => Some(Symbol::intern("[]")),
            Head::Tuple => Some(Symbol::intern("()")),
            Head::Any => None,
        }
    }
    pub fn looked_for_in_vain(&self) -> Vec<InVain> {
        self.in_vain.lock().unwrap().clone()
    }
    pub fn want(&self, path: PathBuf, module: String, text: Text) {
        self.wanted.lock().unwrap().insert((path, module), text);
    }
    pub fn wanted(&self) -> BTreeMap<(PathBuf, String), Text> {
        std::mem::take(&mut self.wanted.lock().unwrap())
    }
    pub fn uses_read(&self) -> Vec<u32> {
        self.uses_read.lock().unwrap().clone()
    }
    pub fn uses_in(&self, m: ModId) -> Vec<Brought> {
        let mut read = self.uses_read.lock().unwrap();
        if !read.contains(&m.0) {
            read.push(m.0);
        }
        drop(read);
        let name = &self.module(m).name;
        let mut out: Vec<Brought> = vec![];
        for r in self.items_in(m) {
            let ItemKind::Use(tree) = self.item(r).kind else { continue };
            if self.item(r).tokens.is_empty() {
                continue;
            }
            let mut names = FxHashMap::default();
            add_use(self.ast(r), &tree, &mut vec![], &mut names);
            for (alias, mut path) in names {
                path[0] = self.reached(name, path[0]);
                let Some((module, used)) = self.module_within(&path) else { continue };
                let item = (used < path.len()).then(|| path[used..].iter().map(|s| s.as_str()).collect::<Vec<_>>().join("."));
                out.push(Brought { name: alias, module, item, is_pub: self.item(r).is_pub });
            }
        }
        out.sort_by(|a, b| (a.name.as_str(), a.is_pub).cmp(&(b.name.as_str(), b.is_pub)));
        out
    }
    pub fn missed(&self) -> Vec<u32> {
        self.missed.lock().unwrap().clone()
    }
    pub fn looked_into(self) -> Vec<ItemRef> {
        self.looked_into.into_inner().unwrap()
    }
    fn add_builtin_adts(&mut self) {
        for (name, variants) in BUILTIN_ADTS {
            let variants = variants.iter().map(|(n, fields)| VariantShapeInfo {
                name: Symbol::intern(n),
                fields: List::EMPTY,
                names: fields.iter().map(|f| Symbol::intern(f)).collect(),
                shape: if fields.is_empty() { VariantShape::Unit } else if matches!(*n, "MacroError" | "range") { VariantShape::Record } else { VariantShape::Tuple },
            });
            self.new.adts.push(Adt { name: Symbol::intern(name), module: ModId(0), item: None, is_enum: !matches!(name, "MacroError" | "range"), variants: variants.collect() });
        }
    }
    pub fn ast(&self, r: ItemRef) -> &'a Ast {
        &self.asts[r.file as usize]
    }
    pub fn item(&self, r: ItemRef) -> &'a Item {
        &self.asts[r.file as usize].items[r.item]
    }
    pub fn module(&self, m: ModId) -> &Module {
        let i = m.0 as usize;
        match self.stands_as_written(m.0) {
            Some((layer, i)) => &layer.modules[i],
            None => self.old.modules.get(i).unwrap_or_else(|| &self.new.modules[i - self.old.modules.len()]),
        }
    }
    pub fn named(&self, m: ModId) -> String {
        self.sm.packages.named(&self.module(m).name).into_owned()
    }
    pub fn module_of(&self, r: ItemRef) -> &Module {
        self.module(ModId(r.file))
    }
    pub fn is_new(&self, m: ModId) -> bool {
        m.0 as usize >= self.old.files()
    }
    pub fn module_named(&self, name: &str) -> Option<ModId> {
        self.old.by_name.get(name).or_else(|| self.written.as_ref().and_then(|w| w.layer.by_name.get(name))).or_else(|| self.new.by_name.get(name)).copied()
    }
    pub fn are_of_one_house(&self, a: ModId, b: ModId) -> bool {
        let (packages, x, y) = (&self.sm.packages, &self.module(a).name[..], &self.module(b).name[..]);
        a == b || x.starts_with("std.") && y.starts_with("std.") || packages.package_of(x).is_some_and(|p| packages.package_of(y) == Some(p))
    }
    pub fn are_of_one_package(&self, a: ModId, b: ModId) -> bool {
        self.sm.packages.are_of_one_package(&self.module(a).name, &self.module(b).name)
    }
    pub fn elsewhere(&self, from: ModId, wanted: Wanted) -> Vec<String> {
        self.sm.unread.looked_for_everywhere();
        let (packages, home) = (&self.sm.packages, &self.module(from).name[..]);
        let mut out = Elsewhere::in_packages(self.sm, home, wanted);
        for m in (0..self.old.files() + self.new.modules.len()).map(|i| self.module(ModId(i as u32))).filter(|m| m.name != home && (packages.is_alone() || packages.sees(home, &m.name))) {
            let maker = match wanted {
                Wanted::Macro(name) | Wanted::Attribute(name) => m.macros.get(&name),
                Wanted::Item(_) | Wanted::Type(_) => None,
                Wanted::Derive { name, by } => m.items.get(&by).filter(|_| m.items.contains_key(&name) || m.uses.contains_key(&name)),
            };
            if maker.is_some_and(|r| wanted.is_made_by(self.item(*r))) {
                out.offer(m.name.clone(), &m.name, format!("{}.{}", packages.called_from(home, &m.name), wanted.name()));
            }
        }
        out.paths()
    }
    pub fn holds_the_name(&self, m: ModId, name: Symbol) -> bool {
        let m = self.module(m);
        m.items.contains_key(&name) || m.uses.get(&name).is_some_and(|path| path.len() > 1)
    }
    pub fn adt(&self, a: AdtId) -> &Adt {
        let i = a.0 as usize;
        let Some(new) = i.checked_sub(self.old.adts.len()) else { return &self.old.adts[i] };
        match &self.written {
            Some(w) => w.again.get(&new).map_or_else(|| &w.layer.adts[new], |i| &self.new.adts[*i]),
            None => &self.new.adts[new],
        }
    }
    pub fn adt_count(&self) -> usize {
        self.old.adts.len() + self.written.as_ref().map_or(self.new.adts.len(), |w| w.layer.adts.len())
    }
    pub fn derives(&self, adt: AdtId, what: Symbol) -> bool {
        let Some(r) = self.adt(adt).item else { return true };
        let ast = self.ast(r);
        let named = |e: &dream_ast::ExprId| match ast.exprs[*e].kind {
            dream_ast::ExprKind::Path(p) => ast.segs[p.segs].last().is_some_and(|s| s.name.sym == what),
            dream_ast::ExprKind::Field(_, n) => n.sym == what,
            _ => false,
        };
        ast.attrs[ast.items[r.item].attrs].iter().filter(|a| a.name.sym == dream_base::sym::DERIVE).any(|a| ast.expr_lists[a.args].iter().any(named))
    }
    fn layer_of(&self, r: ItemRef) -> &Layer {
        if (r.file as usize) < self.old.files() { self.old } else { self.stands_as_written(r.file).map_or(&self.new, |w| w.0) }
    }
    pub fn adt_of(&self, r: ItemRef) -> Option<AdtId> {
        self.layer_of(r).adt_of.get(&r).copied()
    }
    pub fn impl_of(&self, r: ItemRef) -> Option<ItemRef> {
        self.layer_of(r).impl_of.get(&r).copied()
    }
    pub fn heads(&self) -> &Heads {
        &self.new.heads
    }
    fn prelude(&self) -> Option<ModId> {
        self.new.prelude
    }

    fn root_of(&self, file: u32) -> Vec<ItemRef> {
        self.asts[file as usize].root.iter().map(|i| ItemRef { file, item: *i }).collect()
    }
    fn add_module(&mut self, file: u32, (module, adts): (Module, Vec<(ItemRef, Adt)>)) {
        let in_std = module.name.starts_with("std.");
        if let Some(w) = &mut self.written {
            let known = w.layer.adts_in(ModId(file));
            for (known, (r, adt)) in known.zip(adts) {
                w.again.insert(known, self.new.adts.len());
                self.new.adt_of.insert(r, AdtId((self.old.adts.len() + known) as u32));
                self.new.adts.push(adt);
            }
            self.new.modules[file as usize - self.old.files()] = module;
            return;
        }
        adts.into_iter().for_each(|(r, adt)| self.add_adt(r, adt, in_std));
        if self.module_named(&module.name).is_none() {
            self.new.by_name.insert(module.name.clone(), ModId(file));
        }
        self.new.modules.push(module);
    }
    fn module_in(&self, file: u32, root: &[ItemRef]) -> (Module, Vec<(ItemRef, Adt)>) {
        let ast = &self.asts[file as usize];
        let mut adts = vec![];
        let name = match ast.file.0 {
            f if (f.0 as usize) < self.sm.files.len() => self.sm.file(f).module.clone(),
            _ => format!("module{file}"),
        };
        let path = name.split('.').map(Symbol::intern).collect();
        let mut m = Module { path, name: name.clone(), ..Default::default() };
        let of_c = |r: &ItemRef| {
            let ast = &self.asts[r.file as usize];
            let ItemKind::Foreign { items, .. } = ast.items[r.item].kind else { return vec![] };
            ast.item_lists[items].iter().map(|i| ItemRef { file: r.file, item: *i }).collect()
        };
        let root: Vec<ItemRef> = root.iter().flat_map(|r| std::iter::once(*r).chain(of_c(r))).collect();
        for r in root {
            let ast = &self.asts[r.file as usize];
            let it = &ast.items[r.item];
            match it.kind {
                ItemKind::Fn(f) if f.flavor == FnFlavor::Macro => {
                    m.macros.entry(it.name.sym).or_insert(r);
                }
                ItemKind::Use(u) => add_use(ast, &u, &mut vec![], &mut m.uses),
                ItemKind::Impl { .. } | ItemKind::Test { .. } | ItemKind::MacroCall { .. } | ItemKind::Foreign { .. } | ItemKind::Error => {}
                _ => {
                    m.items.entry(it.name.sym).or_insert(r);
                }
            }
            adts.extend(self.adt_in(ModId(file), r).map(|a| (r, a)));
        }
        if !self.sm.packages.is_alone() {
            m.uses.iter_mut().filter(|(alias, _)| !alias.as_str().contains('#')).for_each(|(_, path)| path[0] = self.reached(&name, path[0]));
        }
        (m, adts)
    }
    fn adt_in(&self, module: ModId, r: ItemRef) -> Option<Adt> {
        let ast = self.ast(r);
        let it = self.item(r);
        let names = |fs: List<FieldDecl>| ast.fields[fs].iter().map(|f| f.name.sym).collect();
        let (is_enum, variants) = match it.kind {
            ItemKind::Struct { fields, tuple, .. } => {
                let shape = if tuple { VariantShape::Tuple } else if fields.is_empty() { VariantShape::Unit } else { VariantShape::Record };
                (false, vec![VariantShapeInfo { name: it.name.sym, fields, names: names(fields), shape }])
            }
            ItemKind::Enum { variants, .. } => (true, ast.variants[variants].iter().map(|v| VariantShapeInfo { name: v.name.sym, fields: v.fields, names: names(v.fields), shape: v.shape }).collect()),
            _ => return None,
        };
        Some(Adt { name: it.name.sym, module, item: Some(r), is_enum, variants })
    }
    fn add_adt(&mut self, r: ItemRef, adt: Adt, in_std: bool) {
        let name = adt.name;
        let known = if in_std && self.old.adts.is_empty() { self.new.adts[..BUILTIN_ADTS.len()].iter().position(|a| a.name == name) } else { None };
        let id = match known {
            Some(i) => {
                self.new.adts[i] = adt;
                i
            }
            None => {
                self.new.adts.push(adt);
                self.adt_count() - 1
            }
        };
        self.new.adt_of.insert(r, AdtId(id as u32));
        if in_std {
            self.new.std_adts.entry(name).or_insert(AdtId(id as u32));
        }
    }

    fn add_impls(&mut self, found: Vec<ImplIn>) {
        let old = self.old;
        let has_all = self.written.is_none();
        for ImplIn { head, item, members } in found {
            self.new.impls.entry(head).or_insert_with(|| old.impls.get(&head).filter(|_| has_all).cloned().unwrap_or_default()).push(item);
            for (name, member) in members {
                let key = (head, name);
                self.new.methods.entry(key).or_insert_with(|| old.methods.get(&key).filter(|_| has_all).cloned().unwrap_or_default()).push(member);
                self.new.impl_of.insert(member, item);
            }
        }
    }
    fn impls_in(&self, root: &[ItemRef]) -> Vec<ImplIn> {
        let found = |r: &ItemRef| {
            let ast = &self.asts[r.file as usize];
            let ItemKind::Impl { generics, ty, items, .. } = ast.items[r.item].kind else { return None };
            let head = self.head(ast, ModId(r.file), &generics, ty)?;
            Some(ImplIn { head, item: *r, members: ast.item_lists[items].iter().map(|f| (ast.items[*f].name.sym, ItemRef { file: r.file, item: *f })).collect() })
        };
        root.iter().filter_map(found).collect()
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
                    Some(Def::Item(r)) => self.adt_of(r).map_or(Head::Prim(segs[0]), Head::Adt),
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
        Some((Symbol::intern(base), self.module_named(home.trim_start_matches(ONLY_NAMED))?))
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
        if let Some(p) = self.prelude()
            && p != m
            && let Some(d) = self.lookup_depth(p, name, depth + 1, false)
        {
            return Some(d);
        }
        let first = self.module_named(self.reached(&self.module(m).name, name).as_str());
        first.map(Def::Module)
    }
    fn reached(&self, from: &str, first: Symbol) -> Symbol {
        match self.sm.packages.reach(from, first.as_str()) {
            Reach::Module(global) => Symbol::intern(&global),
            Reach::Unlisted(_) | Reach::Outside => sym::EMPTY,
        }
    }
    fn absolute_from(&self, m: ModId, path: &[Symbol]) -> Option<Def> {
        if self.sm.packages.is_alone() {
            return self.absolute(path, 0);
        }
        let global: Vec<Symbol> = std::iter::once(self.reached(&self.module(m).name, *path.first()?)).chain(path[1..].iter().copied()).collect();
        self.absolute(&global, 0)
    }
    pub fn seen_from(&self, m: ModId, path: &[Symbol]) -> Option<ModId> {
        match self.resolve_path(m, path).filter(|d| matches!(d, Def::Module(_))).or_else(|| self.absolute_from(m, path)) {
            Some(Def::Module(found)) if self.sm.packages.sees(&self.module(m).name, &self.module(found).name) => Some(found),
            _ => None,
        }
    }
    pub fn absolute(&self, path: &[Symbol], depth: u32) -> Option<Def> {
        let (m, used) = self.module_within(path)?;
        self.descend(Def::Module(m), &path[used..], depth)
    }
    fn module_within(&self, path: &[Symbol]) -> Option<(ModId, usize)> {
        let mut name = String::new();
        let mut best = None;
        for (i, s) in path.iter().enumerate() {
            if i > 0 {
                name.push('.');
            }
            name.push_str(s.as_str());
            if let Some(m) = self.module_named(&name) {
                best = Some((m, i + 1));
            }
        }
        best
    }
    fn descend(&self, mut d: Def, rest: &[Symbol], depth: u32) -> Option<Def> {
        for s in rest {
            d = match d {
                Def::Module(m) => match self.lookup_depth(m, *s, depth + 1, false) {
                    Some(d) => d,
                    None => Def::Module(self.module_named(&format!("{}.{s}", self.module(m).name))?),
                },
                Def::Item(r) => {
                    let a = self.adt_of(r)?;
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
            None => self.absolute_from(m, path),
        }
    }
    pub fn module_it_is_taken_from(&self, here: ModId, segs: &[Symbol]) -> Option<ModId> {
        let (last, before) = segs.split_last()?;
        let found = if before.is_empty() {
            let (name, m) = self.alias(*last).unwrap_or((*last, here));
            let path = self.module(m).uses.get(&name)?;
            self.absolute(&path[..path.len() - 1], 0)
        } else {
            self.resolve_path(here, before)
        };
        match found { Some(Def::Module(m)) => Some(m), _ => None }
    }
    pub fn find_macro(&self, m: ModId, name: Symbol) -> Option<ItemRef> {
        let (name, m) = self.alias(name).unwrap_or((name, m));
        let own = |m: ModId| self.module(m).macros.get(&name).copied();
        if let Some(r) = own(m) {
            return Some(r);
        }
        for source in [Some(m), self.prelude()].into_iter().flatten() {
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
    pub fn find_attribute(&self, m: ModId, name: Symbol) -> Option<ItemRef> {
        let found = if name.as_str().contains('.') {
            let path: Vec<Symbol> = name.as_str().split('.').map(Symbol::intern).collect();
            self.macro_at(m, &path)
        } else {
            self.find_macro(m, name)
        };
        found.filter(|r| self.takes_an_item(*r))
    }
    pub fn takes_an_item(&self, r: ItemRef) -> bool {
        matches!(self.item(r).kind, ItemKind::Fn(f) if f.params.len() == 2)
    }
    pub fn returns_an_item(&self, r: ItemRef) -> bool {
        let ItemKind::Fn(f) = self.item(r).kind else { return false };
        let ast = self.ast(r);
        f.ret.is_some() && matches!(ast.tys[f.ret].kind, TyKind::Path(p) if ast.segs[p.segs].last().is_some_and(|s| dream_base::written::base_name(s.name.sym) == "Item"))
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
                let m = self.module_of(r);
                let mut p = m.path.clone();
                p.push(m.items.iter().find(|i| *i.1 == r).map_or_else(|| self.item(r).name.sym, |i| *i.0));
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
    pub fn find_methods(&self, head: Head, name: Symbol) -> Cow<'_, [ItemRef]> {
        self.all_of(|l| l.methods.get(&(head, name)))
    }
    pub fn trait_default(&self, head: Head, name: Symbol) -> Option<ItemRef> {
        for r in self.all_of(|l| l.impls.get(&head)).iter() {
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

pub fn add_use(ast: &Ast, u: &UseTree, prefix: &mut Vec<Symbol>, out: &mut FxHashMap<Symbol, Vec<Symbol>>) {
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
