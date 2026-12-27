use crate::world::{ModId, World};
use dream_ast::{Ast, FnFlavor, ItemKind, UseTree};
use dream_base::packages::{Member, Place, Reach};
use dream_base::{Diag, FileId, SourceFile, SourceMap, Symbol};
use std::collections::BTreeMap;
use std::path::Path;

const LONGEST_WAY: u32 = 8;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Wanted {
    Item(Symbol),
    Type(Symbol),
    Macro(Symbol),
    Attribute(Symbol),
    Derive { name: Symbol, by: Symbol },
}

impl Wanted {
    pub fn name(self) -> Symbol {
        match self {
            Wanted::Item(name) | Wanted::Type(name) | Wanted::Macro(name) | Wanted::Attribute(name) | Wanted::Derive { name, .. } => name,
        }
    }
    fn called(self, name: Symbol) -> Wanted {
        match self {
            Wanted::Item(_) => Wanted::Item(name),
            Wanted::Type(_) => Wanted::Type(name),
            Wanted::Macro(_) => Wanted::Macro(name),
            Wanted::Attribute(_) => Wanted::Attribute(name),
            Wanted::Derive { by, .. } => Wanted::Derive { name, by },
        }
    }
    pub fn is_made_by(self, item: &dream_ast::Item) -> bool {
        if let Wanted::Item(name) | Wanted::Type(name) = self {
            let is_type = matches!(item.kind, ItemKind::Struct { .. } | ItemKind::Enum { .. } | ItemKind::TypeAlias { .. } | ItemKind::Trait { .. } | ItemKind::Service { .. });
            let is_left_out = matches!(item.kind, ItemKind::Use(_)) || matches!(self, Wanted::Type(_)) && !is_type;
            return item.is_pub && item.name.sym == name && !is_left_out;
        }
        let ItemKind::Fn(f) = item.kind else { return false };
        item.is_pub && match self {
            Wanted::Item(_) | Wanted::Type(_) => false,
            Wanted::Macro(name) => item.name.sym == name && f.flavor == FnFlavor::Macro && f.params.len() != 2,
            Wanted::Attribute(name) => item.name.sym == name && f.flavor == FnFlavor::Macro && f.params.len() == 2,
            Wanted::Derive { by, .. } => item.name.sym == by,
        }
    }
}

#[derive(Default)]
pub struct Elsewhere(BTreeMap<String, String>);

impl Elsewhere {
    pub fn in_packages(sm: &SourceMap, from: &str, wanted: Wanted) -> Elsewhere {
        let packages = &sm.packages;
        let mut out = Elsewhere::default();
        for m in packages.members.iter().filter(|m| m.program.is_none()) {
            for module in m.public.iter().filter_map(|p| Some(format!("{}{}", m.global, p.strip_prefix(&m.name[..])?))) {
                if module != from && packages.sees(from, &module) && let Some(maker) = maker(sm, &module, wanted, 0) {
                    out.offer(maker, &module, format!("{}.{}", packages.called_from(from, &module), wanted.name()));
                }
            }
        }
        out
    }
    pub fn offer(&mut self, maker: String, module: &str, path: String) {
        match self.0.get_mut(&maker) {
            Some(known) if maker == module => *known = path,
            Some(_) => {}
            None => _ = self.0.insert(maker, path),
        }
    }
    pub fn paths(self) -> Vec<String> {
        let mut all: Vec<String> = self.0.into_values().collect();
        all.sort();
        all.dedup();
        all
    }
}

pub fn one_of(paths: &[String]) -> String {
    paths.iter().take(4).map(|p| format!("`{p}`")).collect::<Vec<_>>().join(" or ")
}

pub fn is_imported(ast: &Ast, name: Symbol) -> bool {
    uses(ast, false).any(|u| u.0 == name && u.1.len() > 1)
}

pub fn with_the_way_to(world: &World, here: ModId, wanted: Wanted, paths: &[String], d: Diag) -> Diag {
    let (sm, home) = (world.sm, &world.module(here).name[..]);
    let (brings, is_taken) = (|what: &str| sm.packages.bringing(home, what), world.holds_the_name(here, wanted.name()));
    match (paths, wanted) {
        ([path], Wanted::Derive { .. }) if !is_taken => sm.with_use(d.note(format!("bring it into scope with `use {path}`")), path),
        ([path], _) if !is_taken => sm.with_use(d.note(format!("it is in `{path}`")), path),
        ([], Wanted::Derive { by, .. }) => match brings(by.as_str()) {
            Some(_) if is_taken => d,
            Some((package, path)) => sm.with_use_of_package(d.note(format!("the package `{package}` has it: `dream add {package}`")).note(format!("bring it into scope with `use {path}`")), package, path),
            None => d.note(format!("a derive is a function `comptime fn {by}(t: Type) -> Code`, found in scope or next to the trait")),
        },
        ([], _) => match brings(&format!("{}!", wanted.name())) {
            Some((package, path)) if !is_taken => sm.with_use_of_package(d.note(format!("the package `{package}` has one: `dream add {package}` and `use {path}`")), package, path),
            _ => d,
        },
        _ => d.note(format!("it is in {}", one_of(paths))),
    }
}

fn uses(ast: &Ast, only_pub: bool) -> impl Iterator<Item = (Symbol, Vec<Symbol>)> {
    let mut out = Default::default();
    for i in ast.root.iter().map(|i| &ast.items[*i]).filter(|i| i.is_pub || !only_pub) {
        if let ItemKind::Use(tree) = i.kind {
            let tree: UseTree = tree;
            crate::world::add_use(ast, &tree, &mut vec![], &mut out);
        }
    }
    out.into_iter()
}

fn maker(sm: &SourceMap, module: &str, wanted: Wanted, way: u32) -> Option<String> {
    let packages = &sm.packages;
    let ast = read(sm, packages.member_of(module)?, module, wanted.name()).filter(|_| way < LONGEST_WAY)?;
    let items = || ast.root.iter().map(|i| &ast.items[*i]);
    let further = uses(&ast, true).find(|u| u.0 == wanted.name()).map(|u| u.1);
    let is_shown = || further.is_some() || items().any(|i| i.is_pub && i.name.sym == wanted.name());
    if items().any(|i| wanted.is_made_by(i)) && is_shown() {
        return Some(module.to_owned());
    }
    let further = further?;
    let [first, between @ .., last] = &further[..] else { return None };
    let Reach::Module(first) = packages.reach(module, first.as_str()) else { return None };
    let next = between.iter().fold(first.into_owned(), |path, part| format!("{path}.{part}"));
    maker(sm, &next, wanted.called(*last), way + 1)
}

fn read(sm: &SourceMap, member: &Member, module: &str, name: Symbol) -> Option<Ast> {
    let text = match sm.files.iter().find(|f| f.module == module) {
        Some(f) => sm.whole_text(f).clone(),
        None => {
            let within = match member.place_of(module) {
                Place::Kept(within) => within,
                Place::Loose(at) => at.strip_prefix(member.folder()).ok()?.to_str()?.to_owned(),
            };
            String::from_utf8(member.files.text(Path::new(""), &within).ok()?.to_vec()).ok()?.into()
        }
    };
    let holds_it = text.contains(name.as_str());
    holds_it.then(|| dream_parse::parse_file(FileId(0), &SourceFile { path: Default::default(), module: module.to_owned(), text, base: 0 }).0)
}
