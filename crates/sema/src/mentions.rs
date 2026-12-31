use crate::{Known, PROOF};
use crate::headers::Starts;
use dream_ast::token::TokenKind;
use dream_ast::{Ast, Sheet, FnFlavor, ItemId, ItemKind, UseTree};
use dream_base::{BitSet, FxHashMap, FxHashSet, SourceMap, Symbol, sym};
use dream_thir::{DefId, DefKind};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mention {
    name: Symbol,
    by: By,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct By(u32);
impl By {
    const STRAY: u32 = 1 << 29;
    fn new(node: u32, in_header: bool) -> By {
        By(node << 2 | in_header as u32)
    }
    fn stray(ast: u32) -> By {
        By::new(By::STRAY | ast, true)
    }
    fn written_by(self, elsewhere: bool) -> By {
        By(self.0 | (elsewhere as u32) << 1)
    }
    pub fn node(self) -> u32 {
        self.0 >> 2
    }
    pub fn strays_in(self) -> Option<u32> {
        (self.node() & By::STRAY != 0).then_some(self.node() & !By::STRAY)
    }
    pub fn in_header(self) -> bool {
        self.0 & 1 != 0
    }
    fn is_named_elsewhere(self) -> bool {
        self.0 & 2 != 0
    }
}

#[derive(Clone, Copy)]
pub struct Node {
    pub ast: u32,
    pub item: ItemId,
    pub def: DefId,
    pub outer: u32,
    pub hides: bool,
    pub computes: bool,
    pub nests: bool,
    pub is_macro: bool,
}

#[derive(Clone, Default)]
pub struct Mentions {
    all: Vec<Mention>,
    pub nodes: Vec<Node>,
    pub of_c: Vec<(u32, ItemId, u32)>,
    pub hiding: Vec<u32>,
    renamed: Vec<(Symbol, Symbol)>,
    used: Vec<(Symbol, u32)>,
    handed_on: FxHashSet<Symbol>,
    with_macros: FxHashSet<u32>,
    first: u32,
    starts: Vec<Vec<u32>>,
    pub introduced: Introduced,
}

#[derive(Clone, Default)]
pub struct Introduced {
    types: FxHashSet<Symbol>,
    other_names: FxHashSet<Symbol>,
    aliases: FxHashSet<Symbol>,
    renamed: FxHashSet<Symbol>,
    traits: FxHashMap<Symbol, Vec<Symbol>>,
    types_of_traits: FxHashMap<Symbol, Vec<Symbol>>,
}
impl Introduced {
    pub fn add(&mut self, a: &Ast, item: ItemId) {
        let it = &a.items[item];
        match it.kind {
            ItemKind::Struct { .. } | ItemKind::Enum { .. } | ItemKind::TypeAlias { .. } => {
                self.types.insert(plain(it.name.sym));
                if matches!(it.kind, ItemKind::TypeAlias { .. }) {
                    self.other_names.insert(plain(it.name.sym));
                }
            }
            ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } => {
                let methods = a.item_lists[items].iter().map(|m| plain(a.items[*m].name.sym));
                self.traits.entry(plain(it.name.sym)).or_default().extend(methods);
                let types: Vec<Symbol> = a.item_lists[items].iter().map(|m| &a.items[*m]).filter(|m| matches!(m.kind, ItemKind::TypeAlias { .. })).map(|m| plain(m.name.sym)).collect();
                if !types.is_empty() {
                    self.types_of_traits.entry(plain(it.name.sym)).or_default().extend(types);
                }
            }
            ItemKind::Use(u) => {
                let mut all = vec![];
                aliases(a, &u, &mut all);
                self.aliases.extend(all);
                renamings(a, &u, &mut self.renamed);
            }
            ItemKind::Foreign { items, .. } => a.item_lists[items].iter().for_each(|i| self.add(a, *i)),
            _ => {}
        }
    }
    pub fn has_type(&self, s: Symbol) -> bool {
        self.types.contains(&s)
    }
    pub fn is_other_name(&self, s: Symbol) -> bool {
        self.other_names.contains(&s)
    }
    pub fn has_alias(&self, s: Symbol) -> bool {
        self.aliases.contains(&s)
    }
    pub fn is_renamed(&self, s: Symbol) -> bool {
        self.renamed.contains(&s)
    }
    pub fn types_of(&self, of: Symbol) -> &[Symbol] {
        self.types_of_traits.get(&of).map_or(&[], |t| &t[..])
    }
    pub fn methods_of(&self, of: Symbol) -> Option<&[Symbol]> {
        self.traits.get(&of).map(|m| &m[..])
    }
}

pub fn plain(name: Symbol) -> Symbol {
    name.as_str().split_once('#').map_or(name, |(base, _)| Symbol::intern(base))
}

fn is_named_elsewhere(name: Symbol) -> bool {
    name.as_str().split_once('#').is_some_and(|(_, home)| {
        let first = home.trim_start_matches(|c: char| !c.is_alphanumeric()).split('.').next().unwrap_or(home);
        first != "std" && !first.starts_with(|c: char| c.is_ascii_digit())
    })
}

fn expands(a: &Ast, item: ItemId) -> bool {
    let t = a.items[item].tokens;
    let sites = &a.sites[a.sites.partition_point(|s| *s < t.start)..a.sites.partition_point(|s| *s < t.end)];
    sites.iter().any(|s| a.tokens[*s as usize].kind != TokenKind::At)
}

fn is_group(kind: &ItemKind) -> bool {
    matches!(kind, ItemKind::Impl { .. } | ItemKind::Trait { .. } | ItemKind::Service { .. })
}

impl Mentions {
    fn add(&mut self, a: &Ast, index: u32, def: impl Fn(ItemId) -> Option<DefId>) {
        let first = self.nodes.len() as u32;
        let mut by: Vec<By> = vec![By::stray(index); a.tokens.len()];
        let mut items: Vec<ItemId> = a.items.iter_enumerated().filter(|(_, i)| !i.tokens.is_empty() && !matches!(i.kind, ItemKind::MacroCall { .. } | ItemKind::Error)).map(|(id, _)| id).collect();
        let is_foreign = |i: ItemId| matches!(a.items[i].kind, ItemKind::Foreign { .. });
        items.sort_by_key(|i| (a.items[*i].tokens.start, std::cmp::Reverse(a.items[*i].tokens.end), !is_foreign(*i)));
        let mut open: Vec<u32> = vec![];
        for id in items {
            let item = &a.items[id];
            let tokens = item.tokens.range();
            while open.last().is_some_and(|n| a.items[self.nodes[*n as usize].item].tokens.range().end <= tokens.start) {
                open.pop();
            }
            let outer = open.last().copied();
            if let Some(o) = outer
                && !(open.len() == 1 && is_group(&a.items[self.nodes[o as usize].item].kind) && self.nodes[o as usize].item != id)
            {
                by[tokens].fill(By::new(o, true));
                self.nodes[o as usize].nests = true;
                if is_foreign(self.nodes[o as usize].item) {
                    self.of_c.push((index, id, o));
                }
                continue;
            }
            let at = self.nodes.len() as u32;
            let head = match item.kind {
                ItemKind::Fn(f) if f.flavor != FnFlavor::Macro && !f.body_tokens.is_empty() => tokens.start..f.body_tokens.start as usize,
                _ => tokens.clone(),
            };
            let lends = a.attrs[item.attrs].iter().any(|x| x.name.sym == sym::LENDS);
            let promises = matches!(item.kind, ItemKind::Struct { invariants, .. } if !invariants.is_empty());
            let computes = lends || promises || a.tokens[head.clone()].iter().any(|t| matches!(t.kind, TokenKind::Eq | TokenKind::Semi));
            self.nodes.push(Node { ast: index, item: id, def: def(id).unwrap_or(DefId::NONE), outer: outer.unwrap_or(u32::MAX), hides: expands(a, id), computes, nests: false, is_macro: matches!(item.kind, ItemKind::Fn(f) if f.flavor == FnFlavor::Macro) });
            by[tokens].fill(By::new(at, false));
            by[head].fill(By::new(at, true));
            open.push(at);
        }
        let made: Vec<(ItemId, u32)> = self.nodes[first as usize..].iter().zip(first..).filter(|(n, _)| n.outer == u32::MAX && a.items[n.item].tokens.start as usize >= a.written).map(|(n, at)| (n.item, at)).collect();
        for group in (first..self.nodes.len() as u32).filter(|_| !made.is_empty()) {
            let (ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. }) = a.items[self.nodes[group as usize].item].kind else { continue };
            for (_, member) in made.iter().filter(|(item, _)| a.item_lists[items].contains(item)) {
                self.nodes[*member as usize].outer = group;
            }
        }
        let of_root: FxHashSet<ItemId> = a.root.iter().copied().filter(|_| !made.is_empty()).collect();
        let of_bodies: Vec<(ItemId, u32)> = made.into_iter().filter(|(item, at)| self.nodes[*at as usize].outer == u32::MAX && !of_root.contains(item)).collect();
        if !of_bodies.is_empty() {
            let node_of: FxHashMap<ItemId, u32> = self.nodes[first as usize..].iter().zip(first..).map(|(n, at)| (n.item, at)).collect();
            let holder_of: FxHashMap<ItemId, ItemId> = a.items_of_bodies().into_iter().collect();
            for (item, at) in of_bodies {
                if let Some(holder) = holder_of.get(&item).and_then(|holder| node_of.get(holder)) {
                    self.nodes[at as usize].outer = *holder;
                    self.nodes[*holder as usize].nests = true;
                }
            }
        }
        self.nodes[first as usize..].iter().filter(|n| n.outer == u32::MAX).for_each(|n| self.introduced.add(a, n.item));
        self.hiding.extend((first..self.nodes.len() as u32).filter(|n| self.nodes[*n as usize].hides));
        self.all.extend(a.tokens.iter().zip(by).filter(|(t, _)| t.kind.can_be_a_name()).map(|(t, by)| Mention { name: plain(t.sym()), by: by.written_by(is_named_elsewhere(t.sym())) }));
        let is_of_std = |u: &UseTree| a.idents[u.path].first().is_some_and(|first| first.sym.as_str() == "std");
        for (item, u) in a.items.iter().filter_map(|i| if let ItemKind::Use(u) = i.kind { Some((i, u)) } else { None }).filter(|(_, u)| !is_of_std(u)) {
            if u.alias.sym.as_str().contains('#') {
                self.with_macros.insert(index);
            }
            let named = names_of_use(a, u, &mut self.renamed);
            self.used.extend(named.iter().map(|n| (*n, index)));
            self.handed_on.extend(named.into_iter().filter(|_| item.is_pub));
        }
    }

    pub fn of(&self, name: Symbol) -> impl Iterator<Item = By> + '_ {
        let first = self.all.partition_point(|m| m.name < name);
        self.all[first..].iter().take_while(move |m| m.name == name).map(|m| m.by)
    }

    pub(crate) fn start_of(&self, ast: u32, item: ItemId) -> Option<u32> {
        self.starts.get(ast.checked_sub(self.first)? as usize)?.get(item.0 as usize).copied()
    }

    pub fn ast_of(&self, by: By) -> u32 {
        by.strays_in().unwrap_or_else(|| self.nodes[by.node() as usize].ast)
    }
}

fn sees(sm: &SourceMap, from: Option<u32>, to: Option<u32>) -> bool {
    !(from.is_some() && to.is_none()) && sm.worlds.sees(from, to)
}

fn module_of<'s>(a: &Sheet, sm: &'s SourceMap) -> &'s str {
    let name = if a.file().is_none() { "main" } else { &sm.file(a.file()).module[..] };
    name.strip_suffix(PROOF).unwrap_or(name)
}

fn package_of(module: &str, sm: &SourceMap) -> Option<u32> {
    sm.packages.number_of(module).map(|n| n as u32)
}

fn names_of_use(a: &Ast, u: UseTree, renamed: &mut Vec<(Symbol, Symbol)>) -> Vec<Symbol> {
    let mut names: Vec<Symbol> = a.idents[u.path].iter().map(|i| plain(i.sym)).collect();
    if u.braced {
        a.uses[u.children].iter().for_each(|c| names.extend(names_of_use(a, *c, renamed)));
        return names;
    }
    let alias = plain(u.alias.sym);
    renamed.extend(names.last().filter(|last| **last != alias && alias != sym::SELF_VALUE).map(|last| (*last, alias)));
    names.push(alias);
    names
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reach<'a> {
    Everywhere,
    Package(Option<u32>),
    Module(&'a str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum From {
    Anywhere,
    Package(Option<u32>),
}

struct Home<'a> {
    module: &'a str,
    package: Option<u32>,
}

pub struct Sight<'a> {
    mentions: &'a Mentions,
    asts: &'a [Sheet],
    sm: &'a SourceMap,
    homes: Vec<Home<'a>>,
    at: FxHashMap<&'a str, Vec<usize>>,
    ways: FxHashMap<&'a str, Vec<Symbol>>,
    of: FxHashMap<&'a str, BitSet>,
    left: FxHashMap<(Symbol, bool), Vec<(From, Vec<By>)>>,
}
impl<'a> Sight<'a> {
    pub fn new(mentions: &'a Mentions, asts: &'a [Sheet], sm: &'a SourceMap) -> Sight<'a> {
        let homes: Vec<Home> = asts.iter().map(|a| module_of(a, sm)).map(|module| Home { module, package: package_of(module, sm) }).collect();
        let mut at: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
        for (i, home) in homes.iter().enumerate() {
            at.entry(home.module).or_default().push(i);
        }
        Sight { mentions, asts, sm, homes, at, ways: FxHashMap::default(), of: FxHashMap::default(), left: FxHashMap::default() }
    }
    pub fn module_of(&self, ast: usize, item: ItemId) -> Option<&'a str> {
        let is_known_by_name = matches!(self.asts[ast].items[item].kind, ItemKind::Fn(f) if f.flavor == FnFlavor::Macro);
        (!is_known_by_name).then(|| self.homes[ast].module)
    }
    pub fn package_of(&self, ast: usize) -> Option<u32> {
        self.homes[ast].package
    }
    pub fn users(&mut self, name: Symbol, declared_in: Reach<'a>) -> Vec<By> {
        let mentions = self.mentions;
        let all = mentions.of(name);
        let module = match declared_in {
            Reach::Everywhere => return all.collect(),
            Reach::Package(of) => {
                let is_meant = |by: &By| {
                    let ast = mentions.ast_of(*by);
                    by.is_named_elsewhere() || mentions.with_macros.contains(&ast) || sees(self.sm, self.package_of(ast as usize), of)
                };
                return all.filter(is_meant).collect();
            }
            Reach::Module(module) => module,
        };
        let seen = self.seen_by(module);
        all.filter(|by| by.is_named_elsewhere() || seen.contains(mentions.ast_of(*by) as usize)).collect()
    }

    pub fn new_users(&mut self, name: Symbol, declared_in: Reach<'a>, what: bool) -> Vec<By> {
        let mut left = self.left.remove(&(name, what)).unwrap_or_else(|| self.users_by_package(name));
        let mut found = vec![];
        let sees = |from: From, to: Option<u32>| match from {
            From::Anywhere => true,
            From::Package(from) => sees(self.sm, from, to),
        };
        match declared_in {
            Reach::Everywhere => left.drain(..).for_each(|(_, users)| found.extend(users)),
            Reach::Package(of) => left.extract_if(.., |x| sees(x.0, of)).for_each(|(_, users)| found.extend(users)),
            Reach::Module(module) => {
                let (of, mentions) = (package_of(module, self.sm), self.mentions);
                let mut near = left.iter_mut().filter(|x| sees(x.0, of)).peekable();
                if near.peek().is_some() {
                    let seen = self.seen_by(module);
                    for (from, users) in near {
                        found.extend(users.extract_if(.., |by| *from == From::Anywhere || seen.contains(mentions.ast_of(*by) as usize)));
                    }
                    left.retain(|x| !x.1.is_empty());
                }
            }
        }
        self.left.insert((name, what), left);
        found
    }

    fn users_by_package(&self, name: Symbol) -> Vec<(From, Vec<By>)> {
        let mut out: Vec<(From, Vec<By>)> = vec![];
        for by in self.mentions.of(name) {
            let ast = self.mentions.ast_of(by);
            let is_open = by.is_named_elsewhere() || self.mentions.with_macros.contains(&ast);
            let from = if is_open { From::Anywhere } else { From::Package(self.package_of(ast as usize)) };
            match out.iter_mut().find(|x| x.0 == from) {
                Some((_, users)) => users.push(by),
                None => out.push((from, vec![by])),
            }
        }
        out
    }

    fn seen_by(&mut self, module: &'a str) -> &BitSet {
        if !self.of.contains_key(module) {
            let seen = self.find_seen_by(module);
            self.of.insert(module, seen);
        }
        &self.of[module]
    }

    fn find_seen_by(&mut self, module: &'a str) -> BitSet {
        let Sight { mentions, asts, sm, homes, at, ways, .. } = self;
        let packages = &sm.packages;
        let (root, below) = module.split_once('.').unwrap_or((module, ""));
        let mut way: Vec<Symbol> = below.split('.').rev().filter(|part| !part.is_empty()).map(Symbol::intern).collect();
        let last = way.first().copied();
        way.extend(ways.entry(root).or_insert_with(|| match packages.number_of(root) {
            Some(n) => packages.names_for(n, root).map(Symbol::intern).collect(),
            None => vec![Symbol::intern(root)],
        }).iter().copied());
        let of_module = package_of(module, sm);
        let is_open = |i: usize| mentions.with_macros.contains(&(i as u32));
        let may_see = |i: &usize| !is_open(*i) && sees(sm, homes[*i].package, of_module);
        let of = |module: &str| at.get(module).into_iter().flatten().copied().filter(may_see);
        let mut has_way = BitSet::new(asts.len());
        for name in &way {
            let first = mentions.used.partition_point(|u| u.0 < *name);
            let users = mentions.used[first..].iter().take_while(|u| u.0 == *name).map(|u| u.1 as usize);
            users.filter(|i| is_open(*i) || may_see(i)).for_each(|i| _ = has_way.insert(i));
        }
        if way.iter().any(|n| mentions.handed_on.contains(n)) {
            (0..asts.len()).filter(may_see).for_each(|i| _ = has_way.insert(i));
        }
        let mut outer = module;
        while let Some((around, _)) = outer.rsplit_once('.') {
            of(around).for_each(|i| _ = has_way.insert(i));
            outer = around;
        }
        let mut seen = BitSet::new(asts.len());
        mentions.with_macros.iter().map(|i| *i as usize).chain(of(module)).for_each(|i| _ = seen.insert(i));
        let mut names = last.map_or(way, |last| vec![last]);
        let mut done = 0;
        while let Some(name) = names.get(done).copied() {
            done += 1;
            mentions.of(name).map(|by| mentions.ast_of(by) as usize).filter(|ast| has_way.contains(*ast)).for_each(|ast| _ = seen.insert(ast));
            let first = mentions.renamed.partition_point(|r| r.0 < name);
            for (_, other) in mentions.renamed[first..].iter().take_while(|r| r.0 == name) {
                if !names.contains(other) {
                    names.push(*other);
                }
            }
        }
        seen
    }
}

pub fn aliases(a: &Ast, u: &UseTree, out: &mut Vec<Symbol>) {
    if u.braced {
        a.uses[u.children].iter().for_each(|c| aliases(a, c, out));
    } else {
        let last = a.idents[u.path].last().map(|i| i.sym);
        out.extend(if u.alias.sym == sym::SELF_VALUE { last } else { Some(u.alias.sym).filter(|s| !s.as_str().contains('#')) });
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Import {
    pub path: Vec<Symbol>,
    pub alias: Option<Symbol>,
    is_pub: bool,
}
impl Import {
    pub fn names(&self, s: Symbol) -> bool {
        self.path.contains(&s) || self.alias.is_some_and(|a| plain(a) == s)
    }
}

pub fn imports_of(a: &Ast, u: &UseTree, is_pub: bool) -> Vec<Import> {
    fn below(a: &Ast, u: &UseTree, way: &[Symbol], is_pub: bool, out: &mut Vec<Import>) {
        let mut path = way.to_vec();
        path.extend(a.idents[u.path].iter().map(|i| plain(i.sym)));
        if u.braced {
            return a.uses[u.children].iter().for_each(|c| below(a, c, &path, is_pub, out));
        }
        let mut alias = vec![];
        aliases(a, u, &mut alias);
        out.push(Import { path, alias: alias.pop(), is_pub });
    }
    let mut out = vec![];
    below(a, u, &[], is_pub, &mut out);
    out
}

fn renamings(a: &Ast, u: &UseTree, out: &mut FxHashSet<Symbol>) {
    a.uses[u.children].iter().filter(|_| u.braced).for_each(|c| renamings(a, c, out));
    let last = a.idents[u.path].last().map(|i| plain(i.sym));
    out.extend(Some(plain(u.alias.sym)).filter(|s| !u.braced && *s != sym::SELF_VALUE && last != Some(*s)));
}

impl Known {
    pub fn index_mentions(&mut self, asts: &[Sheet], first: usize, sm: &SourceMap) {
        let s = &mut self.0;
        let mut all = Mentions { first: first as u32, ..Mentions::default() };
        let starts = Starts::default();
        for (i, a) in asts.iter().enumerate().skip(first) {
            let defs = &s.item_defs[i];
            all.add(a, i as u32, |id| defs.get(&id).copied());
            all.starts.push(a.items.ids().map(|item| starts.of(i as u32, a, item, sm)).collect());
        }
        all.all.sort_unstable();
        all.all.dedup();
        all.used.sort_unstable();
        all.used.dedup();
        all.renamed.sort_unstable();
        all.renamed.dedup();
        s.mentions = all;
    }

    pub(crate) fn users(&self, sight: &mut Sight, d: DefId, is_as_it_was: bool) -> Option<Vec<DefId>> {
        let m = &self.0.mentions;
        let mut users = FxHashSet::default();
        let (p, src) = (&self.0.p, self.0.src[d]);
        let is_of_module = p.defs[p.defs[d].parent].kind == DefKind::Module && src.item.is_some();
        let declared_in = if is_of_module { sight.module_of(src.ast as usize, src.item) } else { None }.map_or(Reach::Everywhere, Reach::Module);
        for by in sight.users(plain(self.0.p.defs[d].name), declared_in) {
            let n = m.nodes.get(by.node() as usize)?;
            if n.def.is_none() {
                if n.nests {
                    return None;
                }
                continue;
            }
            match self.0.p.defs[n.def].kind {
                _ if n.hides || n.nests || by.in_header() && n.computes && !(n.is_macro && is_as_it_was) => return None,
                DefKind::Struct | DefKind::Enum => users.extend(self.0.p.adts.get(&n.def).and_then(|a| a.invariant)),
                DefKind::Fn | DefKind::Test | DefKind::Law => _ = users.insert(n.def),
                _ => return None,
            }
        }
        Some(users.into_iter().collect())
    }
}
