use crate::collect::{Collector, Owned, PROOF, blocks_with_items};
use crate::cx::*;
use crate::mentions::{By, Import, Introduced, Reach, Sight, imports_of, plain};
use crate::uses::Uses;
use crate::{Known, Noted, body};
use dream_ast::{Sheet, ItemId, ItemKind, TokenKind, TyKind};
use dream_base::packages::GivesBack;
use dream_base::{BitSet, FxHashMap, FxHashSet, SourceMap, Span, Symbol};
use dream_thir::*;

const FAR_AND_WIDE: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Was {
    Same(usize, ItemId),
    New,
    Rewritten(DefId),
    Extended(usize, ItemId),
}
#[derive(Clone, Debug, PartialEq)]
pub struct Unit {
    pub ast: usize,
    pub item: ItemId,
    pub was: Was,
    pub members: Vec<Unit>,
}
pub type Shape = Vec<Option<Vec<Unit>>>;

pub struct Reshaped {
    pub changed: Vec<DefId>,
    pub gone: Vec<DefId>,
    pub around: Vec<DefId>,
    pub noted: Noted,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fate {
    Kept,
    Regrouped,
    Gone,
}

fn is_whole(kind: DefKind) -> bool {
    matches!(kind, DefKind::Const | DefKind::Law | DefKind::Test)
}
fn members_of(kind: ItemKind) -> dream_base::List<ItemId> {
    match kind {
        ItemKind::Impl { items, .. } | ItemKind::Trait { items, .. } | ItemKind::Service { items, .. } => items,
        _ => dream_base::List::EMPTY,
    }
}
fn is_inherent(kind: ItemKind) -> bool {
    matches!(kind, ItemKind::Impl { of, .. } if of.is_none())
}

struct Spread<'a> {
    s: &'a State,
    asts: &'a [Sheet],
    sight: Sight<'a>,
    node_of: FxHashMap<(u32, ItemId), u32>,
    inside: FxHashMap<u32, Vec<u32>>,
    fresh: Introduced,
    names: FxHashSet<(Symbol, Reach<'a>)>,
    members: FxHashSet<(Symbol, Reach<'a>)>,
    homes: FxHashMap<Symbol, Home>,
    declared: FxHashSet<(Symbol, &'a str)>,
    work: Vec<Lost<'a>>,
    fates: Vec<Fate>,
    again: FxHashSet<DefId>,
    strayed: FxHashSet<u32>,
    unmoved: FxHashSet<(&'a str, Import)>,
    failed: bool,
}

struct Lost<'a> {
    name: Symbol,
    reach: Reach<'a>,
    is_member: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Home {
    Package(Option<u32>),
    Several,
}

impl<'a> Spread<'a> {
    fn new(s: &'a State, asts: &'a [Sheet], sm: &'a SourceMap) -> Spread<'a> {
        let nodes = &s.mentions.nodes;
        let mut out = Spread {
            s,
            asts,
            sight: Sight::new(&s.mentions, asts, sm),
            node_of: nodes.iter().enumerate().map(|(i, n)| ((n.ast, n.item), i as u32)).chain(s.mentions.of_c.iter().map(|(ast, item, node)| ((*ast, *item), *node))).collect(),
            inside: FxHashMap::default(),
            fresh: Introduced::default(),
            names: FxHashSet::default(),
            members: FxHashSet::default(),
            homes: FxHashMap::default(),
            declared: FxHashSet::default(),
            work: vec![],
            fates: vec![Fate::Kept; nodes.len()],
            again: FxHashSet::default(),
            strayed: FxHashSet::default(),
            unmoved: FxHashSet::default(),
            failed: false,
        };
        for (i, n) in nodes.iter().enumerate() {
            if n.outer != u32::MAX {
                out.inside.entry(n.outer).or_default().push(i as u32);
            }
        }
        out
    }
    fn introduced(&self) -> [&Introduced; 2] {
        [&self.s.mentions.introduced, &self.fresh]
    }
    fn types_of(&self, traits: &[Symbol]) -> Vec<Symbol> {
        traits.iter().flat_map(|t| self.introduced().into_iter().flat_map(|i| i.types_of(*t))).copied().collect()
    }
    fn is_trait(&self, s: Symbol) -> bool {
        self.introduced().iter().any(|i| i.methods_of(s).is_some())
    }
    fn name(&mut self, s: Symbol) {
        self.name_within(Reach::Everywhere, s);
    }
    fn name_within(&mut self, reach: Reach<'a>, s: Symbol) {
        let s = plain(s);
        if !self.names.contains(&(s, Reach::Everywhere)) && self.names.insert((s, reach)) {
            self.work.push(Lost { name: s, reach, is_member: false });
        }
    }
    fn name_in(&mut self, ast: usize, item: ItemId, s: Symbol) {
        let reach = self.sight.module_of(ast, item).map_or(Reach::Everywhere, Reach::Module);
        self.name_within(reach, s);
    }
    fn member(&mut self, reach: Reach<'a>, s: Symbol) {
        let s = plain(s);
        let is_known = [Reach::Everywhere, reach].iter().any(|r| self.members.contains(&(s, *r)) || self.names.contains(&(s, *r)));
        if !is_known {
            self.members.insert((s, reach));
            self.work.push(Lost { name: s, reach, is_member: true });
        }
    }

    fn note_home(&mut self, s: Symbol, home: Home, place: Option<(usize, ItemId)>) {
        let module = place.filter(|_| home != Home::Several).and_then(|(ast, item)| self.sight.module_of(ast, item));
        self.declared.extend(module.map(|m| (plain(s), m)));
        let known = self.homes.entry(plain(s)).or_insert(home);
        if *known != home {
            *known = Home::Several;
        }
    }
    fn find_homes(&mut self, fresh: &[(usize, ItemId, Option<(usize, ItemId)>)]) {
        let is_type = |d: &DefId| matches!(self.s.p.defs[*d].kind, DefKind::Struct | DefKind::Enum | DefKind::Alias);
        let of_ast: Vec<Home> = (0..self.asts.len()).map(|i| Home::Package(self.sight.package_of(i))).collect();
        for d in self.s.p.defs.ids().filter(is_type) {
            let src = &self.s.src[d];
            let is_known = !self.s.p.is_std(d) && self.s.p.defs[d].kind != DefKind::Alias && src.item.is_some();
            let is_of_a_module = is_known && self.s.p.defs[self.s.p.defs[d].parent].kind == DefKind::Module;
            self.note_home(self.s.p.defs[d].name, if is_known { of_ast[src.ast as usize] } else { Home::Several }, is_of_a_module.then_some((src.ast as usize, src.item)));
        }
        for (ast, item, _) in fresh {
            let it = &self.asts[*ast].items[*item];
            match it.kind {
                ItemKind::Struct { .. } | ItemKind::Enum { .. } => self.note_home(it.name.sym, of_ast[*ast], Some((*ast, *item))),
                ItemKind::TypeAlias { .. } => self.note_home(it.name.sym, Home::Several, None),
                _ => {}
            }
        }
    }
    fn reach_of_type(&self, (ast, item): (usize, ItemId), s: Symbol) -> Reach<'a> {
        if s != plain(s) {
            return Reach::Everywhere;
        }
        let of = self.sight.package_of(ast);
        let is_own = self.sight.module_of(ast, item).is_some_and(|m| self.declared.contains(&(s, m))) || self.homes.get(&s) == Some(&Home::Package(of)) && !self.introduced().iter().any(|i| i.is_renamed(s));
        if is_own { Reach::Package(of) } else { Reach::Everywhere }
    }
    fn reach_of_members(&self, (ast, group): (usize, ItemId)) -> Reach<'a> {
        let a = &self.asts[ast];
        let ItemKind::Impl { ty, .. } = a.items[group].kind else { return Reach::Everywhere };
        let TyKind::Path(path) = a.tys[ty].kind else { return Reach::Everywhere };
        match a.segs[path.segs] {
            [only] => self.reach_of_type((ast, group), only.name.sym),
            _ => Reach::Everywhere,
        }
    }

    fn declare(&mut self, ast: usize, item: ItemId, group: Option<(usize, ItemId)>) {
        let a = &self.asts[ast];
        let it = a.items[item];
        match it.kind {
            ItemKind::Use(u) => {
                let module = self.sight.module_of(ast, item);
                for x in imports_of(a, &u, it.is_pub) {
                    if !module.is_some_and(|m| self.unmoved.contains(&(m, x.clone()))) {
                        self.imported(ast, item, &x);
                    }
                }
            }
            ItemKind::Fn(_) if let Some(group) = group => self.member(self.reach_of_members(group), it.name.sym),
            ItemKind::Impl { of, items, .. } => {
                if of.is_some() {
                    return self.implemented(ast, item);
                }
                a.item_lists[items].iter().for_each(|m| self.declare(ast, *m, Some((ast, item))));
            }
            ItemKind::Enum { variants, .. } => {
                self.name_in(ast, item, it.name.sym);
                let reach = Reach::Package(self.sight.package_of(ast));
                a.variants[variants].iter().for_each(|v| self.member(reach, v.name.sym));
            }
            ItemKind::Foreign { items, .. } => a.item_lists[items].iter().for_each(|i| self.declare(ast, *i, None)),
            ItemKind::Test { .. } | ItemKind::Error => {}
            ItemKind::MacroCall { .. } => self.failed = true,
            _ => self.name_in(ast, item, it.name.sym),
        }
    }

    fn imported(&mut self, ast: usize, item: ItemId, x: &Import) {
        x.alias.into_iter().for_each(|s| self.name_in(ast, item, s));
        let behind: Vec<Symbol> = x.path.last().copied().into_iter().collect();
        self.types_of(&behind).into_iter().for_each(|s| self.name_in(ast, item, s));
    }

    fn import_again(&mut self, i: u32, lost: Symbol) -> bool {
        let n = self.s.mentions.nodes[i as usize];
        let a = &self.asts[n.ast as usize];
        let ItemKind::Use(u) = a.items[n.item].kind else { return false };
        let all = imports_of(a, &u, false);
        let mut meant = all.iter().filter(|x| x.names(lost)).peekable();
        if n.outer != u32::MAX || meant.peek().is_none() {
            return false;
        }
        meant.for_each(|x| self.imported(n.ast as usize, n.item, x));
        true
    }

    fn compare_imports(&mut self, lost: &[(usize, ItemId)], fresh: &[(usize, ItemId, Option<(usize, ItemId)>)]) {
        let of = |s: &Self, (ast, item): (usize, ItemId)| -> Vec<(&'a str, Import)> {
            let it = s.asts[ast].items[item];
            let (ItemKind::Use(u), Some(module)) = (it.kind, s.sight.module_of(ast, item)) else { return vec![] };
            imports_of(&s.asts[ast], &u, it.is_pub).into_iter().map(|x| (module, x)).collect()
        };
        let mut count: FxHashMap<(&str, Import), (u32, u32)> = FxHashMap::default();
        lost.iter().flat_map(|at| of(self, *at)).for_each(|x| count.entry(x).or_default().0 += 1);
        fresh.iter().flat_map(|f| of(self, (f.0, f.1))).for_each(|x| count.entry(x).or_default().1 += 1);
        self.unmoved = count.into_iter().filter(|(_, (before, now))| before == now).map(|(x, _)| x).collect();
    }

    fn implemented(&mut self, ast: usize, item: ItemId) {
        let a = &self.asts[ast];
        let tokens = &a.tokens[a.items[item].tokens.range()];
        let end = tokens.iter().position(|t| matches!(t.kind, TokenKind::LBrace | TokenKind::KwWhere)).unwrap_or(tokens.len());
        let middle = tokens[..end].iter().position(|t| t.kind == TokenKind::KwFor).unwrap_or(0);
        let names = |part: &[dream_ast::token::Token]| -> Vec<Symbol> { part.iter().filter(|t| t.kind.can_be_a_name()).map(|t| plain(t.sym())).collect() };
        let of: Vec<Symbol> = names(&tokens[..middle]).into_iter().filter(|s| !self.is_trait(*s)).collect();
        let traits: Vec<Symbol> = names(&tokens[..middle]).into_iter().filter(|s| self.is_trait(*s)).collect();
        let is_type = |t: &dream_ast::token::Token| t.kind == TokenKind::Gt || t.kind.can_be_a_name() && self.introduced().iter().any(|i| i.has_type(plain(t.sym())));
        let of_itself = &tokens[middle..end];
        let is_behind = of_itself.windows(2).any(|w| w[1].kind == TokenKind::Dot && is_type(&w[0])) || names(of_itself).iter().any(|s| self.introduced().iter().any(|i| i.is_other_name(*s)));
        if is_behind {
            self.uses_of(&traits);
        }
        for (part, is_of_trait) in [(names(&tokens[middle..end]), false), (of, true)] {
            let types: Vec<Symbol> = part.into_iter().filter(|s| self.introduced().iter().any(|i| i.has_type(*s))).collect();
            if !types.is_empty() {
                if is_of_trait {
                    self.types_of(&traits).into_iter().for_each(|s| self.name(s));
                }
                let is_direct = !tokens[..end].iter().any(|t| t.kind == TokenKind::Dot || t.kind.can_be_a_name() && t.sym() != plain(t.sym()));
                return types.into_iter().for_each(|s| self.name_within(if is_direct { self.reach_of_type((ast, item), s) } else { Reach::Everywhere }, s));
            }
        }
        self.uses_of(&traits);
        if !traits.is_empty() {
            return;
        }
        match tokens[middle..end] {
            [_, t] if t.kind.can_be_a_name() && !names(&tokens[..middle]).contains(&plain(t.sym())) && !self.is_known(t.sym()) => self.name(t.sym()),
            _ => self.failed = true,
        }
    }

    fn uses_of(&mut self, traits: &[Symbol]) {
        self.types_of(traits).into_iter().for_each(|s| self.name(s));
        for t in traits {
            self.name(*t);
            let methods = self.introduced().iter().filter_map(|i| i.methods_of(*t)).collect::<Vec<_>>().concat();
            methods.into_iter().for_each(|m| self.member(Reach::Everywhere, m));
        }
    }
    fn is_known(&self, s: Symbol) -> bool {
        crate::types::primitive(s).is_some() || self.introduced().iter().any(|i| i.has_alias(s)) || self.s.p.defs.iter().any(|d| d.name == s)
    }

    fn check_again(&mut self, i: u32) {
        let n = self.s.mentions.nodes[i as usize];
        if n.def.is_none() || is_whole(self.s.p.defs[n.def].kind) || self.s.p.opaque.contains_key(&n.def) {
            return self.lose(i);
        }
        self.again.insert(n.def);
        self.again.extend(self.s.p.adts.get(&n.def).and_then(|a| a.invariant));
    }

    fn lose(&mut self, i: u32) {
        if self.fates[i as usize] == Fate::Gone {
            return;
        }
        let n = self.s.mentions.nodes[i as usize];
        if n.outer != u32::MAX {
            let outer = self.s.mentions.nodes[n.outer as usize];
            if !is_inherent(self.asts[outer.ast as usize].items[outer.item].kind) {
                return self.lose(n.outer);
            }
            if self.fates[n.outer as usize] == Fate::Kept {
                self.fates[n.outer as usize] = Fate::Regrouped;
            }
        }
        self.fates[i as usize] = Fate::Gone;
        let group = (n.outer != u32::MAX).then(|| self.s.mentions.nodes[n.outer as usize]).map(|o| (o.ast as usize, o.item));
        self.declare(n.ast as usize, n.item, group);
        let mut within = self.inside.get(&i).cloned().unwrap_or_default();
        while let Some(m) = within.pop() {
            self.fates[m as usize] = Fate::Gone;
            within.extend(self.inside.get(&m).into_iter().flatten());
        }
    }
    fn on(&mut self, by: By, lost: Symbol, is_name: bool) {
        if let Some(ast) = by.strays_in() {
            if self.strayed.insert(ast) {
                let mentions = &self.s.mentions;
                mentions.hiding.iter().filter(|i| mentions.nodes[**i as usize].ast == ast).for_each(|i| self.lose(*i));
            }
            return;
        }
        if is_name && self.import_again(by.node(), lost) {
            return;
        }
        let n = self.s.mentions.nodes[by.node() as usize];
        if by.in_header() && (is_name || n.computes || n.nests) { self.lose(by.node()) } else { self.check_again(by.node()) }
    }

    fn node(&self, ast: usize, item: ItemId) -> Option<u32> {
        self.node_of.get(&(ast as u32, item)).copied()
    }
    fn written_again(&self, d: DefId) -> Option<u32> {
        let src = self.s.src[d];
        self.node(src.ast as usize, src.item)
    }

    fn start(&mut self, shape: &Shape, first_file: usize) {
        let mut stays = BitSet::new(self.fates.len());
        let mut fresh: Vec<(usize, ItemId, Option<(usize, ItemId)>)> = vec![];
        let mut lost: Vec<u32> = vec![];
        for u in shape.iter().flatten().flatten() {
            match u.was {
                Was::New => fresh.push((u.ast, u.item, None)),
                Was::Same(ast, old) => self.node(ast, old).iter().for_each(|i| _ = stays.insert(*i as usize)),
                Was::Rewritten(d) => self.written_again(d).filter(|_| !self.s.p.opaque.contains_key(&d)).iter().for_each(|i| _ = stays.insert(*i as usize)),
                Was::Extended(ast, old) => {
                    let Some(group) = self.node(ast, old) else { continue };
                    let mut left: FxHashSet<u32> = self.inside.get(&group).into_iter().flatten().copied().collect();
                    let mut added = vec![];
                    for m in &u.members {
                        let was = match m.was {
                            Was::Same(ast, old) => self.node(ast, old),
                            Was::Rewritten(d) if !self.s.p.opaque.contains_key(&d) => self.written_again(d),
                            _ => None,
                        };
                        if !was.is_some_and(|i| left.remove(&i)) {
                            added.push((m.ast, m.item, Some((u.ast, u.item))));
                        }
                    }
                    if !(left.is_empty() && added.is_empty()) {
                        if !is_inherent(self.asts[u.ast].items[u.item].kind) {
                            fresh.push((u.ast, u.item, None));
                            continue;
                        }
                        self.fates[group as usize] = Fate::Regrouped;
                    }
                    stays.insert(group as usize);
                    fresh.extend(added);
                    lost.extend(left);
                }
            }
        }
        for (ast, item, _) in &fresh {
            self.fresh.add(&self.asts[*ast], *item);
        }
        self.find_homes(&fresh);
        let nodes = &self.s.mentions.nodes;
        let left_out: Vec<u32> = (0..nodes.len()).filter(|i| nodes[*i].outer == u32::MAX && !stays.contains(*i) && shape[nodes[*i].ast as usize - first_file].is_some()).map(|i| i as u32).collect();
        self.compare_imports(&left_out.iter().map(|i| (nodes[*i as usize].ast as usize, nodes[*i as usize].item)).collect::<Vec<_>>(), &fresh);
        lost.into_iter().chain(left_out).for_each(|i| self.lose(i));
        for (ast, item, group) in fresh {
            self.declare(ast, item, group);
        }
        self.unmoved.clear();
    }

    fn compare_modules<'m>(&mut self, files: impl Iterator<Item = &'m str>, first: DefId) {
        let mut now: FxHashSet<&str> = FxHashSet::default();
        for mut path in files {
            while now.insert(path) {
                let Some((outer, _)) = path.rsplit_once('.') else { break };
                path = outer;
            }
        }
        let had: FxHashSet<&str> = self.s.modules.iter().filter(|(_, m)| **m >= first).map(|(path, _)| path.as_str()).collect();
        for path in now.symmetric_difference(&had) {
            self.name(Symbol::intern(path.rsplit('.').next().unwrap_or(path)));
        }
    }

    fn run(&mut self) {
        while let Some(lost) = self.work.pop() {
            self.sight.new_users(lost.name, lost.reach, lost.is_member).into_iter().for_each(|by| self.on(by, lost.name, !lost.is_member));
        }
    }

    fn gone(&self, first: DefId) -> Vec<DefId> {
        let mut lost: FxHashMap<u32, Vec<(u32, u32)>> = FxHashMap::default();
        let mut regrouped: FxHashSet<DefId> = FxHashSet::default();
        for (n, fate) in self.s.mentions.nodes.iter().zip(&self.fates) {
            let tokens = self.asts[n.ast as usize].items[n.item].tokens;
            match fate {
                Fate::Gone => lost.entry(n.ast).or_default().push((tokens.start, tokens.end)),
                Fate::Regrouped => _ = regrouped.insert(n.def),
                Fate::Kept => {}
            }
        }
        lost.values_mut().for_each(|l| l.sort_unstable());
        let is_lost = |src: &Src| {
            let Some(l) = lost.get(&src.ast) else { return false };
            let at = self.asts[src.ast as usize].items[src.item].tokens.start;
            let before = l.partition_point(|x| x.0 <= at);
            l[..before].iter().rev().take(2).any(|x| at < x.1)
        };
        let users = (first.0..self.s.p.defs.len() as u32).map(DefId);
        users.filter(|d| regrouped.contains(d) || self.s.src[*d].item.is_some() && is_lost(&self.s.src[*d])).collect()
    }
}

fn surroundings(p: &Program, defs: &[DefId]) -> Vec<DefId> {
    let of = |d: &DefId| match p.impls.get(d).map(|i| i.of) {
        Some(ImplOf::Trait(t)) => Some(t.def),
        Some(ImplOf::Service(s, _)) => Some(s),
        Some(ImplOf::Inherent) => None,
        None => Some(p.module_of(*d)).filter(|m| p.fns.contains_key(d) && m.is_some() && p.defs[*m].trusted),
    };
    defs.iter().filter_map(of).collect()
}

fn forget(s: &mut State, gone: &[DefId]) {
    let dead: FxHashSet<DefId> = gone.iter().copied().collect();
    let lives = |d: &DefId| !dead.contains(d);
    for d in gone {
        if let Some(i) = s.p.impls.get(d) {
            let head = head_key(i.ty);
            let of = match i.of {
                ImplOf::Trait(t) => Some((t.def, s.p.impls_of_trait.get_mut(&t.def))),
                ImplOf::Service(t, _) => Some((t, s.p.impls_of_service.get_mut(&t))),
                ImplOf::Inherent => None,
            };
            if let Some((target, impls)) = of {
                impls.into_iter().for_each(|l| l.retain(lives));
                let at = (target, head.unwrap_or(0));
                if let Some(list) = s.p.impl_index.get_mut(&at) {
                    list.retain(lives);
                    if list.is_empty() {
                        s.p.impl_index.remove(&at);
                    }
                }
            }
            let which = match i.of {
                ImplOf::Trait(_) => continue,
                ImplOf::Inherent => 0,
                ImplOf::Service(..) => 1,
            };
            let map = if which == 0 { &mut s.inherent } else { &mut s.handler_methods };
            for (name, head) in i.methods.keys().filter_map(|m| Some((*m, head?))) {
                let Some(list) = map.get_mut(&(head, name)) else { continue };
                let was_crowded = list.len() > CROWDED;
                list.retain(|x| lives(&x.0));
                let is_empty = list.is_empty();
                if was_crowded {
                    let stays_crowded = list.len() > CROWDED;
                    let inner = list.iter().map(|x| inner_key(s.p.impls[&x.0].ty)).chain([inner_key(i.ty)]);
                    for k in inner.collect::<FxHashSet<_>>() {
                        let near = s.crowded[which].get_mut(&(head, name, k));
                        near.into_iter().for_each(|l| if stays_crowded { l.retain(|x| lives(&x.0)) } else { l.clear() });
                    }
                }
                if is_empty {
                    map.remove(&(head, name));
                }
            }
        }
        if let Some(t) = s.p.traits.get(d) {
            for name in &t.assoc {
                let Some(list) = s.traits_with_type.get_mut(name) else { continue };
                list.retain(lives);
                if list.is_empty() {
                    s.traits_with_type.remove(name);
                }
            }
            for (name, _) in t.methods.iter().chain(&t.consts) {
                let Some(list) = s.trait_methods.get_mut(name) else { continue };
                list.retain(|x| lives(&x.0));
                if list.is_empty() {
                    s.trait_methods.remove(name);
                }
            }
        }
    }
    s.p.adts.remove_all(gone);
    s.p.fns.take_out(gone);
    s.p.traits.remove_all(gone);
    s.p.services.remove_all(gone);
    s.p.impls.remove_all(gone);
    s.p.impls_of_trait.remove_all(gone);
    s.p.impls_of_service.remove_all(gone);
    s.p.consts.remove_all(gone);
    s.p.laws.remove_all(gone);
    s.p.opaque.remove_all(gone);
    s.p.own_clone.retain(lives);
    s.p.gives_back.remove_all(gone);
    s.p.in_turns.remove_all(gone);
    std::mem::forget(std::mem::take(&mut s.p.impl_cache));
    s.thunks.retain(|_, d| lives(d));
    for d in gone {
        if let Some(b) = s.p.bodies.raw.get_mut(d.0 as usize) {
            std::mem::forget(b.take());
        }
        let def = &mut s.p.defs[*d];
        def.kind = DefKind::Import;
        def.name = dream_base::sym::EMPTY;
    }
    if s.p.main.is_some_and(|m| dead.contains(&m)) {
        s.p.main = None;
    }
    s.p.mains.retain(|m| !dead.contains(m));
}

struct Plan<'p> {
    shape: &'p Shape,
    first_file: usize,
    fates: FxHashMap<(usize, ItemId), Fate>,
}
impl Plan<'_> {
    fn fate(&self, ast: usize, item: ItemId) -> Fate {
        self.fates.get(&(ast, item)).copied().unwrap_or(Fate::Kept)
    }
}

impl<'a> Collector<'a> {
    fn again(mut self, plan: &Plan, first: DefId) -> Option<(Cx<'a>, Vec<Owned>)> {
        let mut files: Vec<usize> = (plan.first_file..plan.first_file + plan.shape.len()).filter(|i| self.cx.asts[*i].file.0.is_some()).collect();
        files.sort_by_key(|i| self.cx.asts[*i].file.0);
        let homes: Vec<(DefId, bool)> = files.iter().map(|i| self.home(&self.cx.asts[*i])).collect();
        self.forget_modules(&homes, first);
        let (known, prelude) = (self.cx.old.scopes, self.cx.prelude);
        self.cx.scopes.raw.iter_mut().skip(known).for_each(|s| s.parent = prelude);
        let modules: Vec<(DefId, ScopeId)> = self.cx.module_scope.iter().filter(|(m, _)| **m >= first).map(|(m, s)| (*m, *s)).collect();
        let State { scopes, proof_scopes, .. } = &mut self.cx.known;
        modules.iter().map(|m| m.1).chain(proof_scopes.iter().filter(|p| *p.0 >= first).map(|p| *p.1)).for_each(|s| scopes[s].names.clear());
        for (m, _) in &modules {
            let (parent, name) = (self.cx.p.defs[*m].parent, self.cx.p.defs[*m].name);
            if parent >= first && parent.is_some() {
                let scope = self.cx.module_scope[&parent];
                let n = self.cx.known.scopes[scope].names.entry(name).or_insert(Names::NONE);
                n.has_below(*m);
            }
            self.cx.known.p.trust(*m, false, GivesBack::Nothing);
            self.cx.known.p.defs[*m].small = false;
        }
        self.cx.known.own_variants.retain(|(m, _), _| *m < first);
        self.cx.known.p.tests.clear();
        let mut new: FxHashMap<usize, Vec<Span>> = FxHashMap::default();
        for (ast, (m, proof)) in files.into_iter().zip(homes) {
            let scope = self.scope_of(m, proof);
            if self.cx.asts[ast].trusted.is_some() && !proof {
                let gives_back = self.cx.package_gives_back(m);
                self.cx.known.p.trust(m, true, gives_back);
            }
            self.cx.known.p.defs[m].small |= self.cx.asts[ast].small.is_some() && !proof;
            if proof {
                let units = plan.shape[ast - plan.first_file].as_ref();
                let items: Vec<(usize, ItemId)> = units.map_or_else(|| self.cx.asts[ast].root.iter().map(|i| (ast, *i)).collect(), |units| units.iter().map(|u| (u.ast, u.item)).collect());
                items.into_iter().for_each(|(ast, item)| self.only_proofs(&self.cx.asts[ast], &[item]));
            }
            match &plan.shape[ast - plan.first_file] {
                Some(units) => units.iter().for_each(|u| self.unit(plan, u, m, scope, &mut new)),
                None => {
                    for item in &self.cx.asts[ast].root {
                        self.unit(plan, &Unit { ast, item: *item, was: Was::Same(ast, *item), members: vec![] }, m, scope, &mut new);
                    }
                }
            }
            if proof {
                self.share_proofs(scope, self.cx.module_scope[&m]);
            }
        }
        for (ast, places) in new {
            let a = &self.cx.asts[ast];
            let sm = self.cx.sm;
            let is_new = |s: Span| places.iter().any(|p| sm.holds(*p, s.lo));
            let is_old = |s: Span| a.items.iter().any(|i| sm.holds(i.span, s.lo));
            if ast >= plan.first_file + plan.shape.len() {
                if blocks_with_items(a).any(|b| !is_new(b.0) && !is_old(b.0)) {
                    return None;
                }
            } else if self.cx.block_scopes[ast].is_empty() {
                continue;
            } else if self.cx.block_scopes[ast].keys().any(|e| !is_old(a.exprs[*e].span)) {
                return None;
            }
            let (module, proof) = self.home(a);
            let scope = self.scope_of(module, proof);
            self.local_items(ast as u32, module, scope, is_new);
        }
        self.cx.p.rank_types(first);
        self.cx.known.lang = LangIds::load(&self.cx.p);
        self.resolve_uses();
        if !self.unknown_attributes.is_empty() {
            return None;
        }
        Some((self.cx, self.diags))
    }

    fn forget_modules(&mut self, homes: &[(DefId, bool)], first: DefId) {
        let mut lives: FxHashSet<DefId> = FxHashSet::default();
        for (home, _) in homes {
            let mut m = *home;
            while m.is_some() && lives.insert(m) {
                m = self.cx.p.defs[m].parent;
            }
        }
        let known = &mut self.cx.known;
        known.modules.retain(|_, m| *m < first || lives.contains(m));
        let gone: Vec<DefId> = known.module_scope.keys().copied().filter(|m| *m >= first && !lives.contains(m)).collect();
        for m in gone {
            known.module_scope.remove(&m);
            known.proof_scopes.remove(&m);
            known.p.trust(m, false, GivesBack::Nothing);
            let def = &mut known.p.defs[m];
            (def.kind, def.name) = (DefKind::Import, dream_base::sym::EMPTY);
        }
    }

    fn unit(&mut self, plan: &Plan, u: &Unit, m: DefId, scope: ScopeId, new: &mut FxHashMap<usize, Vec<Span>>) {
        let mut make = |c: &mut Self, ast: usize, item: ItemId, parent: DefId| {
            new.entry(ast).or_default().push(c.cx.asts[ast].items[item].span);
            c.item(ast as u32, item, parent, scope)
        };
        let (ast, item, members) = match u.was {
            Was::New => {
                make(self, u.ast, u.item, m);
                return;
            }
            Was::Same(ast, old) => match plan.fate(ast, old) {
                Fate::Gone => {
                make(self, ast, old, m);
                return;
            }
                Fate::Kept => {
                    if let Some(d) = self.cx.item_defs[ast].get(&old).copied() {
                        return self.keep(ast, old, d, m, scope);
                    }
                    let a = &self.cx.asts[ast];
                    let ItemKind::Foreign { items, .. } = a.items[old].kind else {
                        self.item(ast as u32, old, m, scope);
                        return;
                    };
                    self.foreign(a, a.items[old], m);
                    for i in &a.item_lists[items] {
                        if let Some(d) = self.cx.item_defs[ast].get(i).copied() {
                            self.keep(ast, *i, d, m, scope);
                        }
                    }
                    return;
                }
                Fate::Regrouped => {
                    let a = &self.cx.asts[ast];
                    let members = a.item_lists[members_of(a.items[old].kind)].iter().map(|i| Unit { ast, item: *i, was: Was::Same(ast, *i), members: vec![] });
                    (ast, old, members.collect::<Vec<_>>())
                }
            },
            Was::Rewritten(d) if self.cx.p.defs[d].kind != DefKind::Import => {
                self.rewrite(u.ast, u.item, d);
                return self.keep(u.ast, u.item, d, m, scope);
            }
            Was::Rewritten(_) => {
                make(self, u.ast, u.item, m);
                return;
            }
            Was::Extended(ast, old) => match plan.fate(ast, old) {
                Fate::Gone => {
                make(self, u.ast, u.item, m);
                return;
            }
                Fate::Regrouped => (u.ast, u.item, u.members.clone()),
                Fate::Kept => {
                    let d = self.cx.item_defs[ast][&old];
                    self.rewrite(u.ast, u.item, d);
                    for x in &u.members {
                        match x.was {
                            Was::Rewritten(d) => self.rewrite(x.ast, x.item, d),
                            Was::Same(ast, old) => {
                                if let Some(d) = self.cx.item_defs[ast].get(&old).copied() {
                                    self.cx.item_defs[x.ast].insert(x.item, d);
                                }
                            }
                            _ => {}
                        }
                    }
                    return self.keep(u.ast, u.item, d, m, scope);
                }
            },
        };
        let group = self.empty_group(ast as u32, item, m, scope);
        for x in members {
            let kept = match x.was {
                Was::Same(ast, old) if plan.fate(ast, old) == Fate::Kept => self.cx.item_defs[ast].get(&old).copied(),
                Was::Rewritten(d) if self.cx.p.defs[d].kind != DefKind::Import => {
                    self.rewrite(x.ast, x.item, d);
                    Some(d)
                }
                _ => None,
            };
            match kept {
                Some(d) => {
                    self.cx.known.p.defs[d].parent = group;
                    self.cx.item_defs[x.ast].insert(x.item, d);
                }
                None => {
                    make(self, x.ast, x.item, group);
                }
            }
        }
    }

    fn rewrite(&mut self, ast: usize, item: ItemId, d: DefId) {
        let it = &self.cx.asts[ast].items[item];
        let src = &mut self.cx.known.src[d];
        src.ast = ast as u32;
        src.item = item;
        self.cx.known.p.defs[d].span = if it.name.span.is_none() { it.span } else { it.name.span };
        self.cx.item_defs[ast].insert(item, d);
    }

    fn keep(&mut self, ast: usize, item: ItemId, d: DefId, module: DefId, scope: ScopeId) {
        let a = &self.cx.asts[ast];
        let it = a.items[item];
        let ns = match it.kind {
            ItemKind::Fn(_) | ItemKind::Const { .. } | ItemKind::Law { .. } => VAL,
            ItemKind::Struct { .. } | ItemKind::Enum { .. } | ItemKind::TypeAlias { .. } | ItemKind::Trait { .. } | ItemKind::Service { .. } => TY,
            _ => 0,
        };
        if ns != 0 {
            self.bind(scope, it.name, d, ns, it.is_pub);
        }
        match it.kind {
            ItemKind::Enum { variants, .. } => self.own_variants(module, d, &a.variants[variants]),
            ItemKind::Test { .. } => self.cx.add_test(d),
            _ => {}
        }
    }
}

impl Known {
    pub fn reshape(&mut self, asts: &[Sheet], sm: &SourceMap, shape: &Shape, first_file: usize, noted: &Noted, by_names: &[DefId], left_out: &[DefId], uses: Option<&Uses>) -> Option<Reshaped> {
        if !crate::recursion::iterators_in_circles(&self.0.p).is_empty() {
            return None;
        }
        let first = self.0.p.changeable.first;
        let is_known_twice = |found: &[Owned]| found.iter().any(|(_, d)| d.code == "E0100" && d.msg.contains("is already defined for"));
        if is_known_twice(&noted.headers) {
            return None;
        }
        if self.has_length(noted.bodies.iter().map(|b| b.0).chain(left_out.iter().copied())) {
            return None;
        }
        let mut spread = Spread::new(&self.0, asts, sm);
        spread.start(shape, first_file);
        spread.compare_modules(asts[first_file..first_file + shape.len()].iter().filter(|a| a.file.0.is_some()).map(|a| &sm.file(a.file.0).module[..]).map(|m| m.strip_suffix(PROOF).unwrap_or(m)), first);
        noted.headers.iter().map(|h| h.0).filter(|d| d.is_some()).chain(left_out.iter().copied()).filter_map(|d| spread.written_again(d)).collect::<Vec<_>>().into_iter().for_each(|i| spread.lose(i));
        spread.run();
        if spread.failed {
            return None;
        }
        let mut gone = spread.gone(first);
        let nodes = self.0.mentions.nodes.iter().zip(&spread.fates).filter(|(_, f)| **f != Fate::Kept);
        let plan = Plan { shape, first_file, fates: nodes.map(|(n, f)| ((n.ast as usize, n.item), *f)).collect() };
        let mut again = spread.again;
        let had_mains = (self.0.p.main, self.0.p.mains.clone());
        again.extend(noted.bodies.iter().map(|b| b.0).chain(by_names.iter().chain(left_out).copied()));
        for u in shape.iter().flatten().flatten() {
            again.extend([u].into_iter().chain(&u.members).filter_map(|u| if let Was::Rewritten(d) = u.was { Some(d) } else { None }));
        }

        let is_most = again.len() * FAR_AND_WIDE >= self.0.p.defs.len() - first.0 as usize;
        let _unpacked = is_most.then(dream_base::kept::expect_everything);

        let lost = |ast: u32| plan.fates.iter().filter(move |(at, f)| at.0 == ast as usize && **f == Fate::Gone).map(|(at, _)| at.1);
        let lengths: Vec<DefId> = self.lengths_in(asts, sm, lost).collect();
        let checked_again = |ast: u32| again.iter().map(|d| self.0.src[*d]).filter(move |s| s.ast == ast && s.item.is_some()).map(|s| s.item);
        if self.lengths_in(asts, sm, checked_again).any(|d| !lengths.contains(&d)) {
            return None;
        }
        gone.extend(&lengths);
        gone.sort_unstable();
        let mut around = surroundings(&self.0.p, &gone);
        let brings_types = |d: &Def| !matches!(d.kind, DefKind::Fn | DefKind::Impl | DefKind::Const | DefKind::Law | DefKind::Test);
        let types_change = gone.iter().any(|d| brings_types(&self.0.p.defs[*d]));
        let trusted = self.0.p.trusting.clone();
        forget(&mut self.0, &gone);
        self.0.p.lengths.retain(|l| !lengths.contains(&l.0));

        let old = self.0.old;
        let mut collector = Collector::new(asts, sm, uses, std::mem::take(&mut self.0));
        collector.cx.numbers = Numbers::new(false);
        let modules: Vec<DefId> = collector.cx.known.module_scope.keys().copied().collect();
        let (mut cx, mut headers) = collector.again(&plan, first)?;
        gone.extend(modules.into_iter().filter(|m| !cx.known.module_scope.contains_key(m)));
        gone.sort_unstable();
        cx.place_members();
        cx.build_headers(&mut headers, true);
        if is_known_twice(&headers) {
            return None;
        }
        crate::find_main_again(&mut cx, asts, first_file, had_mains, &mut headers);

        let fresh: Vec<DefId> = cx.new_defs().collect();
        around.extend(surroundings(&cx.p, &fresh));
        around.sort_unstable();
        around.dedup();
        let has_code = |d: &DefId| matches!(cx.p.defs[*d].kind, DefKind::Fn | DefKind::Const | DefKind::Law | DefKind::Test);
        let mut list: Vec<DefId> = again.into_iter().chain(fresh).filter(has_code).collect();
        list.sort_unstable();
        list.dedup();
        let chunk = 8;
        let checked = dream_base::par::par_map(list.len().div_ceil(chunk), 1, |i| {
            let mut scratch = body::Scratch::default();
            list[i * chunk..list.len().min((i + 1) * chunk)].iter().map(|d| body::check_body(&cx, *d, &mut scratch)).map(|c| (c.body, c.diags, c.hidden, c.needs)).collect::<Vec<_>>()
        });
        if cx.numbers.values.refused() {
            return None;
        }
        let boundary = cx.old.defs;
        self.0 = cx.known;
        self.0.old = old;
        let s = &mut self.0.p;
        s.bodies.raw.resize_with(s.defs.len(), || None);
        let mut bodies = vec![];
        for (d, (body, diags, new_hidden, needs)) in list.iter().zip(checked.into_iter().flatten()) {
            let is_new = d.0 as usize >= boundary;
            let hidden = s.opaque.get(d).and_then(|o| o.hidden);
            if !is_new && (new_hidden != hidden || s.defs[*d].kind == DefKind::Test && *needs != *s.fns[d].needs) {
                return None;
            }
            if is_new && !needs.is_empty() {
                s.fns.get_mut(d)?.needs = needs.into();
            }
            if let (true, Some(h), Some(o)) = (is_new, new_hidden, s.opaque.get_mut(d)) {
                o.hidden = Some(h);
            }
            bodies.extend(diags.into_iter().map(|x| (*d, x)));
            s.bodies[*d] = body.map(OwnBody::from);
        }
        if !crate::recursion::iterators_in_circles(s).is_empty() {
            return None;
        }
        let is_all_else_alike = s.trusting == trusted && !types_change && !s.defs.raw[boundary..].iter().any(brings_types);
        if !crate::made_here::stays_after(s, &list, &gone, is_all_else_alike) {
            return None;
        }
        Some(Reshaped { changed: list, gone, around, noted: Noted { headers, bodies } })
    }
}
