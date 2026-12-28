use crate::choices::{Choice, NEAR, Place};
use crate::cx::*;
use crate::moved::named_as_before;
use crate::uses::{Meaning, Uses};
use dream_ast as ast;
use dream_base::packages::Reach;
use dream_base::written::names_without_right;
use dream_ast::{Ast, Sheet, ExprKind, ItemId, ItemKind, StmtKind};
use dream_base::par::par_map;
use dream_base::{Diag, FxHashMap, FxHashSet, Hash128, SYSTEMS, SourceMap, Span, Symbol, sym};
use dream_expand::elsewhere::{Elsewhere, Wanted};
use dream_thir::{Def, DefId, DefKind};
use std::collections::VecDeque;

pub type Owned = (DefId, Diag);

pub struct Collector<'a> {
    pub cx: Cx<'a>,
    pub diags: Vec<Owned>,
    pub(crate) uses: Vec<Use>,
    pub(crate) unknown_attributes: Vec<(DefId, ScopeId, ast::Ident)>,
}
pub(crate) struct Use {
    pub ast: u32,
    pub item: ItemId,
    pub tree: ast::UseTree,
    pub prefix: Vec<ast::Ident>,
    pub scope: ScopeId,
    pub exported: bool,
}
impl Use {
    fn enter(&self, names: &mut FxHashMap<Symbol, Names>, found: Names) -> Option<DefId> {
        let e = names.entry(self.tree.alias.sym).or_insert(Names::NONE);
        let mut clash = None;
        for (ns, slot, new) in [(TY, &mut e.ty, found.ty), (VAL, &mut e.val, found.val), (MODULE, &mut e.module, found.module)] {
            if new.is_none() {
                continue;
            }
            let is_below = ns == MODULE && *slot == e.below && !self.exported;
            if slot.is_some() && *slot != new && !is_below {
                clash = Some(*slot);
                continue;
            }
            *slot = new;
            if self.exported {
                e.exported |= ns;
            }
        }
        if found.variant.0.is_some() {
            e.variant = found.variant;
            if self.exported {
                e.exported |= VARIANT;
            }
        }
        clash
    }
}

const FEW_FILES: usize = 4;

enum Found {
    Names(Names),
    Nothing,
    Later,
}
struct Imports {
    scope: ScopeId,
    first: usize,
    uses: Vec<Use>,
    found: Vec<Found>,
    asked: Vec<(ScopeId, Symbol)>,
    ends: Vec<u32>,
    names: Vec<Symbol>,
    is_open: bool,
}
struct Event {
    at: (u8, usize),
    is_clash: bool,
    diag: Diag,
}
struct Groups {
    of_scope: Vec<u32>,
    names: Vec<Vec<Symbol>>,
}
impl Groups {
    fn new(scopes: usize, imports: &mut [Imports]) -> Groups {
        let mut groups = Groups { of_scope: vec![u32::MAX; scopes], names: imports.iter_mut().map(|i| std::mem::take(&mut i.names)).collect() };
        for i in 0..imports.len() {
            let first = &mut groups.of_scope[imports[i].scope.0 as usize];
            if *first == u32::MAX {
                *first = i as u32;
                continue;
            }
            let first = *first as usize;
            (imports[i].is_open, imports[first].is_open) = (true, true);
            let more = std::mem::take(&mut groups.names[i]);
            groups.names[first].extend(more);
            groups.names[first].sort_unstable();
        }
        groups
    }
    fn writes(&self, (scope, name): (ScopeId, Symbol)) -> Option<u32> {
        let group = self.of_scope[scope.0 as usize];
        (group != u32::MAX && self.names[group as usize].binary_search(&name).is_ok()).then_some(group)
    }
}
impl Imports {
    fn waits_for(&self, groups: &Groups, all: bool) -> (Vec<u32>, Vec<u32>) {
        let (mut later, mut others, mut start) = (vec![], vec![], 0);
        for (k, end) in self.ends.iter().enumerate() {
            let before = others.len();
            others.extend(self.asked[start as usize..*end as usize].iter().filter_map(|a| groups.writes(*a)));
            if all || others.len() > before {
                later.push(k as u32);
            }
            start = *end;
        }
        (later, others)
    }
    fn fill(&self, names: &mut FxHashMap<Symbol, Names>, of: &Collector) -> Vec<Event> {
        let known = || self.uses.iter().zip(&self.found).enumerate().filter_map(|(k, (u, f))| if let Found::Names(n) = f { Some((k, u, *n)) } else { None });
        let mut clashes = vec![];
        for (k, u, n) in known() {
            clashes.extend(u.enter(names, n).map(|c| Event { at: (0, self.first + k), is_clash: true, diag: of.twice(u, c) }));
        }
        known().filter(|(_, _, n)| n.variant.0.is_some()).for_each(|(_, u, n)| _ = u.enter(names, n));
        clashes
    }
}

pub const PROOF_FILE: &str = ".proof.dream";
pub const PROOF: &str = "#proof";
const NO_BITS: &str = "only a field of a `foreign struct` has a number of bits, because C decides where they lie; a type of your own keeps them in a number, with functions that read and write its parts";
const HARMLESS_INTRINSICS: [&str; 25] = ["before_avx", "for_debug", "closes_what_ended", "closes_every_page", "interpreted", "on_cores", "by_cores", "on_ios", "on_android", "on_freebsd", "on_bsd", "on_arm", "on_riscv", "on_x64", "on_macos", "on_windows", "pause", "size_of", "align_of", "type_name", "is_copy", "is_linear", "likely", "unlikely", "cycle_count"];

fn works_with_pointers(a: &Ast, item: &ItemKind) -> bool {
    let ItemKind::Fn(f) = item else { return false };
    a.params[f.params].iter().any(|p| has_pointer(a, p.ty)) || has_pointer(a, f.ret)
}
fn has_pointer(a: &Ast, t: ast::TyId) -> bool {
    if t.is_none() {
        return false;
    }
    match a.tys[t].kind {
        ast::TyKind::Path(p) => a.segs[p.segs].iter().any(|s| s.name.sym.as_str() == "ptr" || a.generic_args[s.args].iter().any(|x| matches!(x, ast::GenericArg::Ty(t) if has_pointer(a, *t)))),
        ast::TyKind::Slice(t) | ast::TyKind::Array(t, _) | ast::TyKind::Option(t) | ast::TyKind::Mut(t) | ast::TyKind::View(t) => has_pointer(a, t),
        ast::TyKind::Tuple(ts) => a.ty_lists[ts].iter().any(|t| has_pointer(a, *t)),
        _ => false,
    }
}

pub fn blocks_with_items(a: &Ast) -> impl Iterator<Item = (Span, ast::ExprId, dream_base::List<ast::Stmt>)> {
    a.exprs.iter_enumerated().filter_map(|(e, x)| match x.kind {
        ExprKind::Block { stmts, .. } if a.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Item(_))) => Some((x.span, e, stmts)),
        _ => None,
    })
}

fn is_marked_raw(a: &Ast, first: &ast::Item) -> bool {
    matches!(first.kind, ItemKind::Use(_)) && a.attrs[first.attrs].iter().any(|x| x.name.sym == sym::RAW)
}

fn only_for_std(name: Symbol, at: Span) -> Diag {
    let d = Diag::error("E0104", at, format!("`@{name}` can only be used inside std"));
    if name == sym::ONLY_WITH { d.note("whoever reads a call must see that it may do nothing: ask for it with a parameter or a field") } else { d }
}

impl<'a> Collector<'a> {
    pub fn new(asts: &'a [Sheet], sm: &'a SourceMap, uses: Option<&'a Uses>, mut known: State) -> Self {
        known.old = known.extent();
        known.item_defs.resize_with(asts.len(), Default::default);
        known.block_scopes.resize_with(asts.len(), Default::default);
        Collector { cx: Cx { asts, sm, uses, numbers: crate::cx::Numbers::new(true), known }, diags: vec![], uses: vec![], unknown_attributes: vec![] }
    }

    pub fn run(mut self) -> (Cx<'a>, Vec<Owned>) {
        let old = self.cx.old;
        let modules: Vec<(DefId, bool)> = self.cx.asts[old.asts..].iter().map(|a| self.home(a)).collect();
        self.cx.prelude = self.cx.modules.get(&Symbol::intern("std.prelude")).map_or(ScopeId::NONE, |m| self.cx.module_scope[m]);
        let prelude = self.cx.prelude;
        for (_, s) in self.cx.scopes.raw.iter_mut().enumerate().skip(old.scopes).filter(|(i, _)| *i as u32 != prelude.0) {
            s.parent = prelude;
        }
        for (i, (m, proof)) in (old.asts..).zip(modules) {
            let ast = &self.cx.asts[i];
            let scope = self.scope_of(m, proof);
            if ast.trusted.is_some() && !proof {
                let gives_back = self.cx.package_gives_back(m);
                self.cx.known.p.trust(m, true, gives_back);
            }
            self.cx.known.p.defs[m].small |= ast.small.is_some() && !proof;
            self.cx.known.p.defs[m].raw |= self.cx.in_std(m) && ast.root.first().is_some_and(|x| is_marked_raw(ast, &ast.items[*x]));
            if proof {
                self.only_proofs(ast, &ast.root);
            }
            self.cx.known.scopes[scope].names.reserve(ast.root.len());
            self.cx.known.item_defs[i].reserve(ast.items.len());
            self.cx.known.src.raw.reserve(ast.items.len());
            self.cx.known.p.defs.raw.reserve(ast.items.len());
            for &it in &ast.root {
                self.item(i as u32, it, m, scope);
            }
            if proof {
                self.share_proofs(scope, self.cx.module_scope[&m]);
            }
            if ast.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Item(_))) {
                self.local_items(i as u32, m, scope, |_| true);
            }
        }
        self.cx.p.rank_types(DefId(old.defs as u32));
        self.cx.lang = LangIds::load(&self.cx.p);
        self.resolve_uses();
        self.report_unknown_attributes();
        (self.cx, self.diags)
    }
    pub(crate) fn report_unknown_attributes(&mut self) {
        let mut elsewhere: FxHashMap<(DefId, Symbol), Vec<String>> = FxHashMap::default();
        for (owner, scope, name) in std::mem::take(&mut self.unknown_attributes) {
            let mut closest = Closest::new(name.sym.as_str());
            ast::attribute::FOR_ALL.iter().for_each(|a| closest.offer(*a));
            let mut s = scope;
            while s.is_some() {
                let sc = &self.cx.scopes[s];
                sc.names.iter().filter(|(_, n)| n.val.is_some() && self.is_attribute_macro(n.val)).for_each(|(k, _)| closest.offer(*k));
                s = sc.parent;
            }
            let mut d = Diag::error("E0104", name.span, format!("there is no attribute `@{}`", name.sym));
            let same = self.cx.lookup(scope, name.sym, VAL).val;
            if same.is_some() && self.cx.p.defs[same].kind == DefKind::Fn && matches!(self.cx.item(same).kind, ItemKind::Fn(f) if f.flavor == ast::FnFlavor::Macro) {
                d = d.note(format!("the macro `{0}` is called as `{0}! {{ .. }}`; an attribute takes its arguments and the item, `macro {0}(args: Tokens, item: Item) -> Code`", name.sym));
            } else {
                let home = self.cx.scopes[scope].module;
                let is_taken = same.is_some() || self.is_imported(name);
                d = match &elsewhere.entry((home, name.sym)).or_insert_with(|| self.attributes_elsewhere(home, name.sym))[..] {
                    [path] if !is_taken => self.cx.sm.with_use(d.note(format!("`use {path}` brings one into scope")), path),
                    [] => match (self.cx.sm.packages.bringing(self.cx.module_name_of(home), &format!("@{}", name.sym)).filter(|_| !is_taken), closest.get()) {
                        (Some((package, path)), _) => self.cx.sm.with_use_of_package(d.note(format!("the package `{package}` has it: `dream add {package}` and `use {path}`")), package, path),
                        (None, Some(n)) => d.note(format!("did you mean `@{n}`?")).replace(name.span, n.as_str()),
                        (None, None) => d,
                    },
                    paths => d.note(format!("it is in {}", dream_expand::elsewhere::one_of(paths))),
                };
            }
            self.complain(owner, d);
        }
    }
    fn is_attribute_macro(&self, d: DefId) -> bool {
        self.cx.p.defs[d].kind == DefKind::Fn && matches!(self.cx.item(d).kind, ItemKind::Fn(f) if f.flavor == ast::FnFlavor::Macro && f.params.len() == 2)
    }
    fn is_imported(&self, name: ast::Ident) -> bool {
        self.cx.sm.file_of(name.span.lo).and_then(|f| self.cx.asts.get(f.0 as usize)).is_some_and(|a| dream_expand::elsewhere::is_imported(a, name.sym))
    }
    fn attributes_elsewhere(&self, home: DefId, name: Symbol) -> Vec<String> {
        let (packages, from) = (&self.cx.sm.packages, self.cx.module_name_of(home));
        self.cx.sm.unread.looked_for_everywhere();
        let mut out = Elsewhere::in_packages(&self.cx.sm, from, Wanted::Attribute(name));
        for (m, s) in self.cx.module_scope.iter().filter(|(m, _)| **m != home) {
            let module = self.cx.p.path(*m);
            let is_it = self.cx.scopes[*s].names.get(&name).is_some_and(|n| n.exported & VAL != 0 && n.val.is_some() && self.is_attribute_macro(n.val) && self.cx.module_of(n.val) == *m);
            if is_it && (packages.is_alone() || packages.sees(from, &module)) {
                out.offer(module.clone(), &module, format!("{}.{name}", packages.called_from(from, &module)));
            }
        }
        out.paths()
    }

    pub(crate) fn share_proofs(&mut self, from: ScopeId, to: ScopeId) {
        let names = std::mem::take(&mut self.cx.known.scopes[from].names);
        let mut found: Vec<(Symbol, DefId, u8, bool)> = names.into_iter().flat_map(|(sym, n)| [(sym, n.val, VAL, n.exported & VAL != 0), (sym, n.ty, TY, n.exported & TY != 0)]).filter(|x| x.1.is_some()).collect();
        found.sort_by_key(|x| x.1);
        for (sym, d, ns, exported) in found {
            let span = self.cx.p.defs[d].span;
            self.bind(to, ast::Ident { sym, span }, d, ns, exported);
        }
    }
    pub(crate) fn only_proofs(&mut self, ast: &Ast, items: &[ItemId]) {
        for it in items.iter().map(|i| &ast.items[*i]) {
            let what = match it.kind {
                ItemKind::Law { .. } | ItemKind::Use(_) | ItemKind::Error => continue,
                ItemKind::Fn(f) if f.flavor == ast::FnFlavor::Ghost => continue,
                ItemKind::Test { .. } => "a test",
                ItemKind::Fn(_) => "an ordinary function",
                _ => "this",
            };
            let d = Diag::error("E0711", if it.name.span.is_none() { it.span } else { it.name.span }, format!("{what} cannot stand in a proof file"));
            self.complain(DefId::NONE, d.note("a proof file holds the laws and the `ghost fn`s of the module next to it; nothing else of the program depends on it"));
        }
    }

    pub(crate) fn home(&mut self, a: &Ast) -> (DefId, bool) {
        let name = self.module_name(a);
        let shown = name.strip_suffix(PROOF);
        (self.module(shown.unwrap_or(&name)), shown.is_some())
    }
    pub(crate) fn scope_of(&mut self, module: DefId, proof: bool) -> ScopeId {
        let scope = self.cx.module_scope[&module];
        if !proof {
            return scope;
        }
        let State { proof_scopes, scopes, .. } = &mut self.cx.known;
        *proof_scopes.entry(module).or_insert_with(|| scopes.push(Scope { parent: scope, module, names: FxHashMap::default(), key: 0 }))
    }
    fn complain(&mut self, owner: DefId, d: Diag) {
        self.diags.push((owner, d));
    }

    pub(crate) fn module_name(&self, a: &Ast) -> String {
        if a.file.0.is_none() { "main".into() } else { self.cx.sm.file(a.file.0).module.clone() }
    }
    pub(crate) fn module(&mut self, path: &str) -> DefId {
        let key = Symbol::intern(path);
        if let Some(m) = self.cx.modules.get(&key) {
            return *m;
        }
        let (parent, name) = match path.rsplit_once('.') {
            Some((p, n)) => (self.module(p), n),
            None => (DefId::NONE, path),
        };
        let name = Symbol::intern(name);
        let d = self.def(DefKind::Module, name, parent, Span::NONE, true, Src { ast: 0, item: ItemId::NONE, scope: ScopeId::NONE, thunk: ast::ExprId::NONE, thunk_ty: ast::TyId::NONE });
        let s = self.cx.scopes.push(Scope { parent: ScopeId::NONE, module: d, names: FxHashMap::default(), key: dream_base::hash::hash_bytes(path.as_bytes()) });
        self.cx.src[d].scope = s;
        self.cx.module_scope.insert(d, s);
        self.cx.modules.insert(key, d);
        if parent.is_some() {
            let ps = self.cx.module_scope[&parent];
            let n = self.cx.known.scopes[ps].names.entry(name).or_insert(Names::NONE);
            n.has_below(d);
        }
        d
    }

    fn def(&mut self, kind: DefKind, name: Symbol, parent: DefId, span: Span, is_pub: bool, src: Src) -> DefId {
        self.cx.src.push(src);
        let raw = kind != DefKind::Module && parent.is_some() && self.cx.p.defs[self.cx.module_of(parent)].raw;
        self.cx.p.defs.push(Def { kind, name, parent, span, is_pub, internal: raw, sealed: false, trusted: false, small: false, raw, shared: false, exclusive: false, hash: Hash128::default() })
    }

    pub(crate) fn bind(&mut self, scope: ScopeId, name: ast::Ident, d: DefId, ns: u8, exported: bool) {
        let n = self.cx.known.scopes[scope].names.entry(name.sym).or_insert(Names::NONE);
        let slot = if ns == TY { &mut n.ty } else { &mut n.val };
        if slot.is_some() {
            let old = self.cx.known.p.defs[*slot].span;
            self.complain(DefId::NONE, Diag::error("E0100", name.span, format!("`{}` is defined twice in this module", name.sym)).label(old, "first defined here"));
            return;
        }
        *slot = d;
        if exported {
            n.exported |= ns;
        }
    }

    pub(crate) fn item(&mut self, ai: u32, id: ItemId, parent: DefId, scope: ScopeId) -> DefId {
        let a = &self.cx.asts[ai as usize];
        let it = a.items[id];
        let src = Src { ast: ai, item: id, scope, thunk: ast::ExprId::NONE, thunk_ty: ast::TyId::NONE };
        let (kind, ns) = match it.kind {
            ItemKind::Error => return DefId::NONE,
            ItemKind::Fn(_) => (DefKind::Fn, VAL),
            ItemKind::Struct { .. } => (DefKind::Struct, TY),
            ItemKind::Enum { .. } => (DefKind::Enum, TY),
            ItemKind::TypeAlias { .. } => (DefKind::Alias, TY),
            ItemKind::Const { .. } => (DefKind::Const, VAL),
            ItemKind::Trait { .. } => (DefKind::Trait, TY),
            ItemKind::Service { .. } => (DefKind::Service, TY),
            ItemKind::Impl { .. } => (DefKind::Impl, 0),
            ItemKind::Foreign { items, .. } => {
                self.foreign(a, it, parent);
                a.item_lists[items].iter().for_each(|m| _ = self.item(ai, *m, parent, scope));
                return DefId::NONE;
            }
            ItemKind::Law { .. } => (DefKind::Law, VAL),
            ItemKind::Test { .. } => (DefKind::Test, 0),
            ItemKind::Use(tree) => {
                self.uses.push(Use { ast: ai, item: id, tree, prefix: vec![], scope, exported: it.is_pub });
                return DefId::NONE;
            }
            ItemKind::MacroCall { path, .. } => {
                self.complain(DefId::NONE, Diag::error("E0102", path.span, format!("there is no macro `{}` in scope", a.path_string(path))));
                return DefId::NONE;
            }
        };
        let is_member = matches!(self.cx.p.defs[parent].kind, DefKind::Impl | DefKind::Trait | DefKind::Service);
        let of_trait = is_member && (self.cx.p.defs[parent].kind != DefKind::Impl || matches!(self.cx.item(parent).kind, ItemKind::Impl { of, .. } if of.is_some()));
        let d = self.def(kind, it.name.sym, parent, if it.name.span.is_none() { it.span } else { it.name.span }, it.is_pub || of_trait, src);
        self.cx.item_defs[ai as usize].insert(id, d);
        if ns != 0 && !is_member {
            self.bind(scope, it.name, d, ns, it.is_pub);
        }
        if of_trait {
            self.cx.p.defs[d].internal = false;
        }
        let derives = a.attrs[it.attrs].iter().any(|at| at.name.sym == sym::DERIVE);
        let (in_std, trusts) = (self.cx.in_std(d), self.cx.trusts(d));
        if in_std && self.cx.p.defs[parent].kind == DefKind::Module && (self.cx.makes_system_calls(parent) || it.is_pub && works_with_pointers(a, &it.kind)) {
            self.cx.p.defs[d].internal = true;
            self.cx.p.defs[d].raw = true;
        }
        let of_c = |s: Symbol| a.attrs[it.attrs].iter().any(|x| x.applied && x.name.sym == s);
        if of_c(sym::FOREIGN) || of_c(sym::C_OWN) {
            self.foreign(a, it, parent);
        }
        if of_c(sym::OF_ASM) && !in_std && !trusts {
            let d = Diag::error("E0716", it.name.span, "only a module that begins with the line `@trusted` may have functions of assembly");
            self.complain(DefId::NONE, d.note("nobody checks what the instructions mean: put them into a module of its own whose public functions cannot be used wrongly"));
        }
        for at in &a.attrs[it.attrs] {
            let name = at.name.sym;
            if ast::attribute::FOR_STD.contains(&name) {
                if !in_std && !at.applied && !(trusts && ast::attribute::FOR_TRUSTED.contains(&name)) && !(name == sym::ONLY_WITH && self.cx.comes_with_the_compiler(d)) && !(name == sym::INTERNAL && self.cx.in_package(d)) && !(name == sym::RAW && trusts && self.cx.in_package(d)) {
                    self.complain(d, only_for_std(name, at.name.span));
                    continue;
                }
                self.cx.p.defs[d].internal |= name == sym::INTERNAL || name == sym::RAW || name == sym::INTRINSIC && !HARMLESS_INTRINSICS.contains(&it.name.sym.as_str());
                self.cx.p.defs[d].sealed |= name == sym::SEALED;
                self.cx.p.defs[d].raw |= name == sym::RAW;
                self.cx.p.defs[d].shared |= name == sym::SHARED;
                self.cx.p.defs[d].exclusive |= name == sym::EXCLUSIVE;
            } else if name == sym::TRUSTED || name == sym::SMALL {
                self.complain(d, Diag::error("E0104", at.name.span, format!("`@{name}` marks a whole module")).note("write it on a line of its own at the very beginning of the file"));
            } else if !derives && !at.applied && !ast::attribute::FOR_ALL.contains(&name) {
                self.unknown_attributes.push((d, scope, at.name));
            }
            if ast::attribute::WITHOUT_ARGUMENTS.contains(&name) && !at.args.is_empty() {
                let never = name == sym::INLINE && a.expr_lists[at.args].iter().any(|e| matches!(a.exprs[*e].kind, ExprKind::Path(p) if a.single_ident(p).is_some_and(|n| n.sym.as_str() == "never")));
                let right = if never { sym::NOINLINE } else { name };
                self.complain(d, Diag::error("E0104", at.span, format!("`@{name}` takes no arguments")).note(format!("write `@{right}`")).replace(at.span, format!("@{right}")));
            }
            if name == sym::SAMPLED && !matches!(it.kind, ItemKind::Law { .. }) {
                self.complain(d, Diag::error("E0104", at.name.span, "only a `law` can be `@sampled`"));
            }
            if name == sym::CASE && !matches!(it.kind, ItemKind::Test { params, .. } if !params.is_empty()) {
                self.complain(d, Diag::error("E0104", at.name.span, "`@case` gives values to the parameters of a test"));
            }
            let has_code = matches!(it.kind, ItemKind::Fn(f) if f.flavor == ast::FnFlavor::Normal && (f.body.is_some() || !f.body_tokens.is_empty())) && !of_c(sym::C_IMPORT) && !of_c(sym::C_OWN);
            if name == sym::ALIGN && !has_code && !matches!(it.kind, ItemKind::Struct { .. }) && !of_c(sym::C_OWN) {
                self.complain(d, Diag::error("E0104", at.name.span, "only a `struct`, a function that has code of its own and a variable declared with `foreign let` can be `@align`"));
            }
            if [sym::ORDERED, sym::LENDS].contains(&name) && !matches!(it.kind, ItemKind::Struct { .. }) {
                self.complain(d, Diag::error("E0104", at.name.span, format!("only a `struct` can be `@{name}`")));
            }
            if name == sym::FOLDED && !matches!(it.kind, ItemKind::Fn(f) if f.flavor == ast::FnFlavor::Ghost) {
                self.complain(d, Diag::error("E0104", at.name.span, "only a `ghost fn` can be `@folded`").note("it hides what the function says from the proofs of other files"));
            }
            if name == sym::FORMAT && !matches!(it.kind, ItemKind::Fn(f) if f.flavor == ast::FnFlavor::Macro) {
                self.complain(d, Diag::error("E0104", at.name.span, "only a `macro` can be `@format`").note("it says that `dream fmt` lays out what stands between the braces of a call as ordinary code"));
            }
            if name == sym::FORMAT && !at.args.is_empty() {
                let args = &a.expr_lists[at.args];
                let by = args.first().and_then(|e| if let ExprKind::Path(p) = a.exprs[*e].kind { a.single_ident(p) } else { None });
                let lays_out = |n: ast::Ident| a.root.iter().map(|i| &a.items[*i]).any(|i| i.name.sym == n.sym && matches!(i.kind, ItemKind::Fn(f) if f.flavor == ast::FnFlavor::Comptime && f.params.len() == 2));
                if args.len() != 1 || !by.is_some_and(lays_out) {
                    let shown = by.map_or("lines", |n| n.sym.as_str());
                    self.complain(d, Diag::error("E0104", at.span, "`@format(..)` takes the name of a function of this file that lays out the calls").note(format!("it is declared as `comptime fn {shown}(input: Tokens, width: usize) -> String`; `dream guide format` shows one")));
                }
            }
            if name == sym::PACKED && !of_c(sym::C_STRUCT) {
                self.complain(d, Diag::error("E0104", at.name.span, "only a `struct` in a `foreign` block can be `@packed`"));
            }
            if name == sym::OPTIONAL && !of_c(sym::C_IMPORT) {
                self.complain(d, Diag::error("E0104", at.name.span, "only a function in a `foreign` block can be `@optional`"));
            }
            if [sym::THREAD, sym::SECTION].contains(&name) && !of_c(sym::C_OWN) {
                self.complain(d, Diag::error("E0104", at.name.span, format!("only a variable declared with `foreign let` can be `@{name}`")));
            }
            if [sym::AT_LOAD, sym::AT_UNLOAD].contains(&name) && !of_c(sym::FOREIGN) {
                self.complain(d, Diag::error("E0104", at.name.span, format!("only a `foreign fn` can be `@{name}`")));
            }
            if name == sym::BITS {
                self.complain(d, Diag::error("E0104", at.name.span, NO_BITS));
            }
            if name == sym::WEAK && !of_c(sym::C_OWN) && !of_c(sym::FOREIGN) {
                self.complain(d, Diag::error("E0104", at.name.span, "only a function or variable that C can see is `@weak`"));
            }
            if name == sym::SECTION && !matches!(a.expr_lists[at.args], [e] if matches!(a.exprs[e].kind, ExprKind::Str(_))) {
                self.complain(d, Diag::error("E0104", at.span, "`@section` takes the name of a section, as in `@section(\"registry\")`"));
            }
            if name == sym::ALIGN && (of_c(sym::C_OWN) || has_code) && !matches!(a.expr_lists[at.args], [e] if matches!(a.exprs[e].kind, ExprKind::Int { value, .. } if value.is_power_of_two() && value <= 4096)) {
                self.complain(d, Diag::error("E0104", at.span, "`@align` takes one power of two up to 4096, as in `@align(64)`"));
            }
            if name == sym::LACKS {
                let text = |e: &ast::ExprId| if let ExprKind::Str(s) = a.exprs[*e].kind { Some(s) } else { None };
                let is_right = matches!(a.expr_lists[at.args], [system, why] if text(&system).is_some_and(|s| SYSTEMS.contains(&s.as_str())) && text(&why).is_some());
                if !is_right || !a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::ROOT) {
                    self.complain(d, Diag::error("E0104", at.span, "`@lacks` stands beside `@root` and takes a system and why it has no such service, as in `@lacks(\"web\", \"a page has no windows\")`").note(format!("the systems are {}", SYSTEMS.join(", "))));
                }
            }
            if name == sym::SYMBOL {
                let text = |e: &ast::ExprId| if let ExprKind::Str(s) = a.exprs[*e].kind { Some(s) } else { None };
                match a.expr_lists[at.args].iter().map(text).collect::<Vec<_>>()[..] {
                    [Some(_)] => {}
                    [Some(_), Some(system)] if of_c(sym::FOREIGN) => {
                        if !SYSTEMS.contains(&system.as_str()) {
                            let known = SYSTEMS.map(|s| format!("`{s}`")).join(", ");
                            self.complain(d, Diag::error("E0104", at.span, format!("`{system}` is no system that Dream makes programs for")).note(format!("they are {known}")));
                        }
                    }
                    _ => self.complain(d, Diag::error("E0104", at.span, "`@symbol` takes the name that C knows, as in `@symbol(\"compress2\")`, and for a function that C calls the only system that asks for it, as in `@symbol(\"DllMain\", \"windows\")`")),
                }
            }
            if at.name.sym == sym::LANG
                && let [arg] = a.expr_lists[at.args]
                && let ExprKind::Str(s) = a.exprs[arg].kind
            {
                self.cx.p.lang.insert(s, d);
            }
        }
        match it.kind {
            ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } | ItemKind::Impl { items, .. } => {
                for &m in &a.item_lists[items] {
                    self.item(ai, m, d, scope);
                }
            }
            ItemKind::Fn(f) => {
                for p in &a.params[f.params] {
                    self.thunk(src, d, p.name, p.default, p.ty);
                }
            }
            ItemKind::Struct { fields, invariants, .. } => {
                let has_a_macro = a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::DERIVE || !ast::attribute::is_of_the_language(x.name.sym));
                for at in a.fields[fields].iter().filter(|_| !has_a_macro).filter_map(|f| a.attrs[f.attrs].iter().find(|at| at.name.sym == sym::BITS)) {
                    self.complain(d, Diag::error("E0104", at.name.span, NO_BITS));
                }
                self.field_thunks(src, d, fields);
                if let [first, ..] = a.expr_lists[invariants] {
                    self.thunk(src, d, ast::Ident { sym: sym::KW_INVARIANT, span: a.exprs[first].span }, first, ast::TyId::NONE);
                }
            }
            ItemKind::Enum { variants, .. } => {
                self.own_variants(parent, d, &a.variants[variants]);
                a.variants[variants].iter().for_each(|v| self.field_thunks(src, d, v.fields));
            }
            ItemKind::Test { .. } => self.cx.add_test(d),
            _ => {}
        }
        d
    }
    pub(crate) fn foreign(&mut self, a: &Ast, it: ast::Item, parent: DefId) {
        let is_of_a_package = self.cx.sm.packages.member_of(self.cx.module_name_of(parent)).is_some_and(|m| m.program.is_none());
        let is_own = |i: ast::Item| match i.kind {
            ItemKind::Fn(_) => !is_of_a_package && a.attrs[i.attrs].iter().any(|x| x.applied && x.name.sym == sym::FOREIGN),
            ItemKind::Struct { .. } => !a.attrs[i.attrs].iter().any(|x| x.applied && x.name.sym == sym::C_OPAQUE),
            _ => false,
        };
        let made_here = match it.kind {
            ItemKind::Foreign { alone: true, items, .. } => a.item_lists[items].iter().all(|m| !matches!(a.items[*m].kind, ItemKind::Struct { .. }) || is_own(a.items[*m])),
            ItemKind::Foreign { .. } => false,
            _ => is_own(it),
        };
        if made_here {
            return;
        }
        if !self.cx.trusts(parent) && !self.cx.in_std(parent) {
            let at = a.tokens.get(it.tokens.range()).unwrap_or_default().iter().find(|t| t.kind == ast::TokenKind::Ident && t.sym() == sym::FOREIGN).map_or(it.span, |t| t.span());
            let d = Diag::error("E0716", at, "only a module that begins with the line `@trusted` may declare what C has");
            self.complain(DefId::NONE, d.note("nobody checks that C keeps to a declaration: put it into a module of its own whose public functions cannot be used wrongly"));
        }
    }
    pub(crate) fn own_variants(&mut self, module: DefId, d: DefId, variants: &[ast::VariantDecl]) {
        for (i, v) in variants.iter().enumerate() {
            self.cx.own_variants.entry((module, v.name.sym)).and_modify(|o| o.0 = DefId::NONE).or_insert((d, i as u32));
        }
    }
    pub(crate) fn empty_group(&mut self, ai: u32, id: ItemId, parent: DefId, scope: ScopeId) -> DefId {
        let it = self.cx.asts[ai as usize].items[id];
        let d = self.def(DefKind::Impl, it.name.sym, parent, if it.name.span.is_none() { it.span } else { it.name.span }, it.is_pub, Src { ast: ai, item: id, scope, thunk: ast::ExprId::NONE, thunk_ty: ast::TyId::NONE });
        self.cx.item_defs[ai as usize].insert(id, d);
        d
    }
    fn field_thunks(&mut self, src: Src, d: DefId, fields: dream_base::List<ast::FieldDecl>) {
        let a = &self.cx.asts[src.ast as usize];
        for f in &a.fields[fields] {
            self.thunk(src, d, f.name, f.default, f.ty);
        }
    }
    fn thunk(&mut self, src: Src, owner: DefId, name: ast::Ident, default: ast::ExprId, ty: ast::TyId) {
        if default.is_some() {
            let d = self.def(DefKind::Fn, name.sym, owner, name.span, true, Src { thunk: default, thunk_ty: ty, ..src });
            self.cx.thunks.insert((src.ast, default), d);
        }
    }

    pub(crate) fn local_items(&mut self, ai: u32, module: DefId, module_scope: ScopeId, wanted: impl Fn(Span) -> bool) {
        let a = &self.cx.asts[ai as usize];
        let mut blocks: Vec<(Span, ast::ExprId, dream_base::List<ast::Stmt>)> = blocks_with_items(a).filter(|b| wanted(b.0)).map(|(span, e, stmts)| (self.cx.sm.called(span), e, stmts)).collect();
        blocks.sort_by_key(|b| (b.0.lo, std::cmp::Reverse(b.0.hi), a.exprs[b.1].span.lo, std::cmp::Reverse(a.exprs[b.1].span.hi)));
        let nested: Option<FxHashMap<ast::ExprId, (usize, ast::ExprId)>> = blocks.iter().any(|b| a.exprs[b.1].span.is_made()).then(|| {
            let ours: FxHashSet<ast::ExprId> = blocks.iter().map(|b| b.1).collect();
            a.nested(|e| ours.contains(&e)).into_iter().enumerate().map(|(k, (e, around))| (e, (k, around))).collect()
        });
        if let Some(nested) = &nested {
            blocks.sort_by_key(|b| nested.get(&b.1).map_or(usize::MAX, |n| n.0));
        }
        let mut open: Vec<(Span, ScopeId)> = vec![];
        for (span, e, stmts) in blocks {
            while open.last().is_some_and(|o| o.0.hi < span.hi) {
                open.pop();
            }
            let parent = match &nested {
                Some(n) => n.get(&e).and_then(|n| self.cx.block_scopes[ai as usize].get(&n.1)).copied().unwrap_or(module_scope),
                None => open.last().map_or(module_scope, |o| o.1),
            };
            let scope = self.cx.scopes.push(Scope { parent, module, names: FxHashMap::default(), key: 0 });
            open.push((span, scope));
            self.cx.block_scopes[ai as usize].insert(e, scope);
            for s in &a.stmts[stmts] {
                if let StmtKind::Item(i) = s.kind {
                    self.item(ai, i, module, scope);
                }
            }
        }
    }

    pub(crate) fn resolve_uses(&mut self) {
        let written = std::mem::take(&mut self.uses);
        let groups: Vec<&[Use]> = written.chunk_by(|a, b| a.scope == b.scope).collect();
        let this = &*self;
        let mut imports: Vec<Imports> = par_map(groups.len(), FEW_FILES, |i| this.look_up(groups[i]));
        let group_of = Groups::new(this.cx.scopes.len(), &mut imports);
        let asks_later = par_map(imports.len(), FEW_FILES, |i| imports[i].waits_for(&group_of, this.cx.uses.is_some()));
        for (i, (later, others)) in asks_later.into_iter().enumerate() {
            imports[i].is_open |= !later.is_empty();
            later.into_iter().for_each(|k| imports[i].found[k as usize] = Found::Later);
            others.into_iter().for_each(|g| imports[g as usize].is_open = true);
        }
        let mut first = 0;
        for i in &mut imports {
            i.first = first;
            first += i.uses.len();
        }
        let known = &mut self.cx.known;
        let closed: Vec<(&Imports, FxHashMap<Symbol, Names>)> = imports.iter().filter(|i| !i.is_open).map(|i| (i, std::mem::take(&mut known.scopes[i.scope].names))).collect();
        let this = &*self;
        let filled = dream_base::par::par_convert(closed, FEW_FILES, |_, (i, mut names)| (i.scope, i.fill(&mut names, this), names));
        let mut events: Vec<Event> = vec![];
        for (scope, clashes, names) in filled {
            self.cx.known.scopes[scope].names = names;
            events.extend(clashes);
        }
        self.resolve_in_turn(&imports, &mut events);
        events.sort_by_key(|e| e.at);
        for e in events {
            if !e.is_clash || !self.diags.iter().any(|x| x.1.span == e.diag.span && x.1.code == e.diag.code) {
                self.complain(DefId::NONE, e.diag);
            }
        }
    }
    fn look_up(&self, written: &[Use]) -> Imports {
        let mut i = Imports { scope: written[0].scope, first: 0, uses: vec![], found: vec![], asked: vec![], ends: vec![], names: vec![], is_open: false };
        written.iter().for_each(|u| self.flatten(u, u.tree, &u.prefix, &mut i.uses));
        for u in &i.uses {
            i.found.push(if self.cx.uses.is_some() { Found::Later } else { self.find_use(u, Some(&mut i.asked)).map_or(Found::Nothing, Found::Names) });
            if let Some((base, home)) = u.prefix[0].sym.as_str().split_once('#') {
                let scope = self.cx.modules.get(&Symbol::intern(home)).and_then(|m| self.cx.module_scope.get(m));
                i.asked.extend(scope.map(|s| (*s, Symbol::intern(base))));
            }
            i.ends.push(i.asked.len() as u32);
        }
        i.names = i.uses.iter().map(|u| u.tree.alias.sym).collect();
        i.names.sort_unstable();
        i.names.dedup();
        i
    }
    fn flatten(&self, u: &Use, tree: ast::UseTree, before: &[ast::Ident], out: &mut Vec<Use>) {
        let a = &self.cx.asts[u.ast as usize];
        let path = [before, &a.idents[tree.path]].concat();
        if tree.braced {
            a.uses[tree.children].iter().for_each(|c| self.flatten(u, *c, &path, out));
        } else {
            out.push(Use { ast: u.ast, item: u.item, tree, prefix: path, scope: u.scope, exported: u.exported });
        }
    }
    fn resolve_in_turn(&mut self, imports: &[Imports], events: &mut Vec<Event>) {
        let all = || imports.iter().enumerate().flat_map(|(g, i)| (0..i.uses.len()).map(move |k| (g, k)));
        let mut done: Vec<Vec<bool>> = imports.iter().map(|i| vec![false; if i.is_open { i.uses.len() } else { 0 }]).collect();
        let mut waiting: FxHashMap<(ScopeId, Symbol), Vec<(usize, usize)>> = FxHashMap::default();
        let mut next: VecDeque<(usize, usize)> = all().filter(|(g, _)| imports[*g].is_open).collect();
        let mut asked = vec![];
        let (at_once, mut turn) = (next.len(), 0);
        while let Some((g, k)) = next.pop_front() {
            turn += 1;
            if done[g][k] {
                continue;
            }
            let i = &imports[g];
            let u = &i.uses[k];
            asked.clear();
            let found = match i.found[k] {
                Found::Names(n) => Some(n),
                Found::Nothing => continue,
                Found::Later => self.find_use(u, Some(&mut asked)).ok(),
            };
            let Some(n) = found else {
                asked.iter().for_each(|key| waiting.entry(*key).or_default().push((g, k)));
                continue;
            };
            done[g][k] = true;
            let at = if turn <= at_once { (0, i.first + k) } else { (1, turn) };
            events.extend(self.import(u, n).map(|diag| Event { at, is_clash: true, diag }));
            next.extend(waiting.remove(&(u.scope, u.tree.alias.sym)).into_iter().flatten());
        }
        for (g, k) in all().filter(|(g, k)| imports[*g].is_open || matches!(imports[*g].found[*k], Found::Nothing)) {
            let i = &imports[g];
            let is_done = i.is_open && done[g][k];
            let found = match i.found[k] {
                Found::Names(n) => Ok(n),
                _ => self.find_use(&i.uses[k], None),
            };
            let event = match found {
                Ok(n) if is_done => self.import(&i.uses[k], n).map(|d| (true, d)),
                Err(Some(d)) if !is_done => Some((false, d)),
                _ => None,
            };
            events.extend(event.map(|(is_clash, diag)| Event { at: (2, i.first + k), is_clash, diag }));
        }
    }
    fn import(&mut self, u: &Use, found: Names) -> Option<Diag> {
        self.cx.note_names(u.tree.alias, found);
        let clash = u.enter(&mut self.cx.known.scopes[u.scope].names, found);
        clash.map(|c| self.twice(u, c))
    }
    fn twice(&self, u: &Use, before: DefId) -> Diag {
        let d = &self.cx.p.defs[before];
        if d.kind == DefKind::Module && d.parent == self.cx.scopes[u.scope].module {
            let name = u.tree.alias.sym;
            return Diag::error("E0100", u.tree.alias.span, format!("`pub use` gives others a second `{name}` beside the module `{}`", self.cx.p.path(before))).note("import it under another name with `as`");
        }
        let old = d.span;
        Diag::error("E0100", u.tree.alias.span, format!("`{}` is already defined in this module", u.tree.alias.sym)).label(old, "defined here").note("import it under another name with `as`")
    }
    fn find_use(&self, u: &Use, mut asked: Option<&mut Vec<(ScopeId, Symbol)>>) -> Result<Names, Option<Diag>> {
        let cx = &self.cx;
        let home = cx.scopes[u.scope].module;
        let first = u.prefix[0];
        if cx.asks(first) {
            cx.offer(Place::Import, cx.root_modules(home));
        }
        let is_named = u.tree.alias.sym.as_str().contains('#');
        let is_made = is_named && !names_without_right(u.tree.alias.sym);
        let is_shown = |m: DefId| m == home || is_made || is_named && !cx.trusts(m) && !cx.in_std(m) && (!cx.in_package(m) || cx.package_of(m) == cx.package_of(home));
        let names_itself = is_named || cx.sm.packages.is_alone();
        let reach = if names_itself { Reach::Module("".into()) } else { cx.reach(home, first.sym) };
        let known = match reach {
            Reach::Module(_) if names_itself => cx.modules.get(&first.sym),
            Reach::Module(global) => cx.modules.get(&Symbol::intern(&global)),
            Reach::Unlisted(m) => return Err(Some(Diag::error("E0101", first.span, format!("this program does not list the package `{}`", m.name)).note(format!("it is only in the program since another package uses it: `dream add {}` lists it too", m.name)))),
            Reach::Outside if cx.sm.packages.name == first.sym.as_str() => {
                let by = cx.sm.packages.member_of(cx.module_name_of(home)).map_or("", |m| &m.name);
                return Err(Some(Diag::error("E0725", first.span, format!("`{by}` uses `{0}`, and `{0}` depends on `{by}`: packages cannot depend on each other in a circle", first.sym)).note("put what they share into a package of its own")));
            }
            Reach::Outside => None,
        };
        let mut ask = |scope: ScopeId, name: Symbol| asked.as_mut().map(|a| a.push((scope, name))).is_some();
        let mut cur = match known {
            Some(m) => *m,
            None => {
                let sibling = cx.p.defs[home].parent;
                let mut early = false;
                if sibling.is_some() {
                    early = ask(cx.module_scope[&sibling], first.sym);
                }
                let mut s = u.scope;
                while s.is_some() {
                    early |= ask(s, first.sym);
                    s = cx.scopes[s].parent;
                }
                let n = if sibling.is_some() { cx.scopes[cx.module_scope[&sibling]].names.get(&first.sym).copied().unwrap_or(Names::NONE).of_a_path() } else { Names::NONE };
                let n = if n.module.is_some() { n } else { cx.lookup(u.scope, first.sym, MODULE | TY) };
                if n.module.is_some() && u.prefix.len() > 1 {
                    n.module
                } else if n.ty.is_some() && u.prefix.len() > 1 {
                    return self.variant_use(n.ty, u, 1).map_err(|d| (!early).then_some(d));
                } else if early {
                    return Err(None);
                } else {
                    if let Reach::Module(global) = cx.reach(home, first.sym) {
                        cx.sm.unread.asked_for_module(&global);
                    }
                    let mut c = Closest::new(first.sym.as_str());
                    cx.first_names(home).into_iter().for_each(|m| c.offer(m));
                    let d = Diag::error("E0101", first.span, format!("there is no module `{}`", first.sym));
                    return Err(Some(cx.about_packages(did_you_mean(d, c.get()), home, first.sym)));
                }
            }
        };
        cx.note_def(first, cur);
        if u.prefix.len() == 1 {
            return Ok(Names { module: cur, ..Names::NONE });
        }
        for (i, seg) in u.prefix.iter().enumerate().skip(1) {
            let scope = cx.module_scope[&cur];
            if cx.asks(*seg) {
                cx.offer(Place::Import, cx.names_of(home, cur, TY | VAL | MODULE));
            }
            let early = ask(scope, seg.sym);
            let all = cx.scopes[scope].names.get(&seg.sym).copied().unwrap_or(Names::NONE).of_a_path();
            let n = if is_shown(cur) { all } else { all.only_exported() };
            if n.module.is_some()
                && !is_made
                && let Some(d) = cx.hidden_module(home, n.module, *seg)
                && (i + 1 < u.prefix.len() || !n.has(TY | VAL))
            {
                return Err(Some(d));
            }
            if i + 1 == u.prefix.len() {
                if ![n.ty, n.val].iter().any(|d| d.is_some() && cx.is_written_at_home(u.tree.alias.sym, *d))
                    && let Some(d) = cx.internal_name(n, home, *seg)
                {
                    return Err(Some(d));
                }
                if !n.is_empty() {
                    cx.note_names(*seg, n);
                    return Ok(n);
                }
            } else if n.module.is_some() {
                cx.note_def(*seg, n.module);
                cur = n.module;
                continue;
            } else if n.ty.is_some() {
                return self.variant_use(n.ty, u, i + 1).map_err(|d| (!early).then_some(d));
            }
            if early {
                return Err(None);
            }
            let path = cx.p.path(cur);
            if !all.is_empty() {
                let d = Diag::error("E0103", seg.span, format!("`{}` is private to module `{path}`", seg.sym));
                let at = if all.ty.is_some() { all.ty } else { all.val };
                return Err(Some(cx.made_public(d, at, cur)));
            }
            if path == "std"
                && let Some((d, new)) = cx.left_std(home, u.prefix[i - 1].span.to(seg.span), seg.sym)
            {
                let Some(new) = new else { return Err(Some(d)) };
                let keeps_its_name = i + 1 < u.prefix.len() || u.tree.alias.span != seg.span;
                return Err(Some(self.of_a_package(u, d, seg.sym, if keeps_its_name { new.to_string() } else { named_as_before(new, seg.sym) })));
            }
            cx.sm.unread.asked_for_module(&format!("{path}.{}", seg.sym));
            let mut c = Closest::new(seg.sym.as_str());
            cx.scopes[scope].names.iter().filter(|(_, n)| n.exported != 0).for_each(|(k, _)| c.offer(*k));
            cx.sm.unread.offer(dream_base::unread::Hint::Name { module: cx.scopes[scope].key }, |_, name, sort| {
                if sort != dream_base::unread::Sort::Any {
                    c.offer(name);
                }
            });
            let d = Diag::error("E0101", seg.span, format!("module `{path}` has no `{}`", seg.sym));
            return Err(Some(self.imported_from(u, d).unwrap_or_else(|d| crate::types::absent(d, &path, seg.sym, c.get()))));
        }
        unreachable!()
    }
    fn imported_from(&self, u: &Use, d: Diag) -> Result<Diag, Diag> {
        let cx = &self.cx;
        let name = *u.prefix.last().unwrap();
        let whole = u.prefix[0].span.to(name.span);
        let simple = u.prefix.windows(2).all(|w| w[0].span.hi + 1 == w[1].span.lo);
        if cx.lookup(cx.prelude, name.sym, TY | VAL).has(TY | VAL) {
            let d = d.note(format!("`{}` is always in scope: remove this line", name.sym));
            let line = Span::new(whole.lo.saturating_sub(4), whole.hi + 1);
            let alone = simple && cx.sm.text(line).len() as u32 == line.hi - line.lo && cx.sm.text(line).starts_with("use ") && cx.sm.text(line).ends_with('\n');
            return Ok(if alone { d.replace(line, "") } else { d });
        }
        let paths = cx.anywhere(u.scope, name.sym, TY | VAL);
        match &paths[..] {
            [] => Err(d),
            [path] if simple => Ok(d.note(format!("it is in `{path}`")).replace(whole, path.as_str())),
            _ => Ok(d.note(format!("it is in {}", paths.iter().take(4).map(|p| format!("`{p}`")).collect::<Vec<_>>().join(" or ")))),
        }
    }
    fn variant_use(&self, ty: DefId, u: &Use, at: usize) -> Result<Names, Diag> {
        let cx = &self.cx;
        let name = u.prefix[at];
        cx.note_def(u.prefix[at - 1], ty);
        if at + 1 == u.prefix.len()
            && let ItemKind::Enum { variants, .. } = cx.item(ty).kind
        {
            let vs = &cx.ast(ty).variants[variants];
            if cx.asks(name) {
                let all = vs.iter().enumerate().map(|(i, v)| Choice::of(v.name.sym, Meaning::Variant(ty, i as u32), NEAR));
                cx.offer(Place::Import, all.collect());
            }
            if let Some(i) = vs.iter().position(|v| v.name.sym == name.sym) {
                cx.note(name, Meaning::Variant(ty, i as u32));
                return Ok(Names { variant: (ty, i as u32), ..Names::NONE });
            }
            let mut c = Closest::new(name.sym.as_str());
            vs.iter().for_each(|v| c.offer(v.name.sym));
            return Err(did_you_mean(Diag::error("E0101", name.span, format!("`{}` has no variant `{}`", cx.name(ty), name.sym)), c.get()));
        }
        Err(Diag::error("E0101", name.span, format!("`{}` is not a module", u.prefix[at - 1].sym)))
    }
}
