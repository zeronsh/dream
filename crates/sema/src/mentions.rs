use crate::Known;
use dream_ast::token::TokenKind;
use dream_ast::{Ast, Sheet, FnFlavor, ItemId, ItemKind, UseTree};
use dream_base::{FxHashSet, Symbol, sym};
use dream_thir::{DefId, DefKind};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mention {
    name: Symbol,
    by: By,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct By(u32);
impl By {
    pub const STRAY: u32 = u32::MAX >> 1;
    fn new(node: u32, in_header: bool) -> By {
        By(node << 1 | in_header as u32)
    }
    pub fn node(self) -> u32 {
        self.0 >> 1
    }
    pub fn in_header(self) -> bool {
        self.0 & 1 != 0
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
}

pub fn plain(name: Symbol) -> Symbol {
    name.as_str().split_once('#').map_or(name, |(base, _)| Symbol::intern(base))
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
        let mut by: Vec<By> = vec![By::new(By::STRAY, true); a.tokens.len()];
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
            let computes = lends || a.tokens[head.clone()].iter().any(|t| matches!(t.kind, TokenKind::Eq | TokenKind::Semi));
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
        self.hiding.extend((first..self.nodes.len() as u32).filter(|n| self.nodes[*n as usize].hides));
        self.all.extend(a.tokens.iter().zip(by).filter(|(t, _)| t.kind.can_be_a_name()).map(|(t, by)| Mention { name: plain(t.sym()), by }));
    }

    pub fn of(&self, name: Symbol) -> impl Iterator<Item = By> + '_ {
        let first = self.all.partition_point(|m| m.name < name);
        self.all[first..].iter().take_while(move |m| m.name == name).map(|m| m.by)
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

impl Known {
    pub fn index_mentions(&mut self, asts: &[Sheet], first: usize) {
        let s = &mut self.0;
        let mut all = Mentions::default();
        for (i, a) in asts.iter().enumerate().skip(first) {
            let defs = &s.item_defs[i];
            all.add(a, i as u32, |id| defs.get(&id).copied());
        }
        all.all.sort_unstable();
        all.all.dedup();
        s.mentions = all;
    }

    pub(crate) fn users(&self, d: DefId, is_as_it_was: bool) -> Option<Vec<DefId>> {
        let m = &self.0.mentions;
        let mut users = FxHashSet::default();
        for by in m.of(plain(self.0.p.defs[d].name)) {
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
