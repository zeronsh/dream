use crate::content::Kept;
use crate::package::{Package, Stamp};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub struct Known {
    pub name: &'static str,
    pub moved: &'static [(&'static str, &'static str)],
    pub brings: &'static [(&'static str, &'static str)],
}

#[derive(Default)]
pub struct Packages {
    pub own: Package,
    pub members: Vec<Member>,
    pub uses: Vec<(String, u32)>,
    pub name: String,
    pub stamps: Vec<Stamp>,
    pub official: Vec<Known>,
    pub tested: bool,
    by_global: BTreeMap<String, u32>,
}

pub struct Member {
    pub name: String,
    pub global: String,
    pub version: String,
    pub from: String,
    pub files: Package,
    pub sources: &'static str,
    pub uses: Vec<(String, u32)>,
    pub public: Vec<String>,
    pub accepted: Vec<String>,
    pub is_vouched_for: bool,
    pub is_experimental: bool,
}

#[derive(Clone, Copy)]
pub enum Reach<'p> {
    Module(&'p str),
    Unlisted(&'p Member),
    Outside,
}

pub enum Place {
    Kept(String),
    Loose(PathBuf),
}

fn first_of(module: &str) -> &str {
    module.split('.').next().unwrap_or(module)
}

impl Packages {
    pub fn new(own: Package, name: String, members: Vec<Member>, uses: Vec<(String, u32)>, stamps: Vec<Stamp>) -> Packages {
        let by_global = members.iter().zip(0..).map(|(m, i)| (m.global.clone(), i)).collect();
        Packages { own, members, uses, name, stamps, official: vec![], tested: false, by_global }
    }
    pub fn moved(&self, old: &str) -> Option<(&'static str, &'static str)> {
        self.official.iter().find_map(|o| o.moved.iter().find(|m| m.0 == old).map(|m| (o.name, m.1)))
    }
    pub fn bringing(&self, what: &str) -> Option<(&'static str, &'static str)> {
        self.official.iter().find_map(|o| o.brings.iter().find(|b| b.0 == what).map(|b| (o.name, b.1)))
    }
    pub fn with_tests(self, tested: bool) -> Packages {
        Packages { tested, ..self }
    }
    pub fn is_alone(&self) -> bool {
        self.members.is_empty()
    }
    pub fn number_of(&self, module: &str) -> Option<usize> {
        if self.is_alone() { None } else { self.by_global.get(first_of(module)).map(|i| *i as usize) }
    }
    pub fn member_of(&self, module: &str) -> Option<&Member> {
        self.number_of(module).map(|i| &self.members[i])
    }
    pub fn files_of(&self, module: &str) -> &Package {
        self.member_of(module).map_or(&self.own, |m| &m.files)
    }
    pub fn reach<'p>(&'p self, from: &str, first: &'p str) -> Reach<'p> {
        if self.is_alone() || first == "std" {
            return Reach::Module(first);
        }
        let of = |uses: &[(String, u32)]| uses.iter().find(|u| u.0 == first).map(|u| &self.members[u.1 as usize]);
        match self.member_of(from) {
            Some(m) if m.name == first => Reach::Module(&m.global),
            Some(m) => of(&m.uses).map_or(Reach::Outside, |m| Reach::Module(&m.global)),
            None => match of(&self.uses) {
                Some(m) => Reach::Module(&m.global),
                None => self.member_of(first).map_or(Reach::Module(first), Reach::Unlisted),
            },
        }
    }
    pub fn package_of(&self, module: &str) -> Option<&str> {
        match self.number_of(module) {
            Some(i) => Some(&self.members[i].global),
            None => Some(&self.name[..]).filter(|n| !n.is_empty() && *n == first_of(module)),
        }
    }
    pub fn sees(&self, from: &str, module: &str) -> bool {
        let Some(m) = self.member_of(module) else { return self.member_of(from).is_none() || first_of(module) == "std" };
        self.member_of(from).is_some_and(|f| f.global == m.global) || matches!(self.reach(from, &m.name), Reach::Module(g) if g == m.global) && m.shows(module)
    }
    pub fn called_from(&self, from: &str, path: &str) -> String {
        match self.member_of(path) {
            Some(m) if self.sees(from, path) || m.name != m.global => format!("{}{}", m.name, &path[m.global.len()..]),
            _ => path.to_owned(),
        }
    }
    pub fn stamps(&self) -> Vec<Stamp> {
        self.read_while_compiling().into_iter().chain(self.stamps.iter().cloned()).collect()
    }
    pub fn read_while_compiling(&self) -> Vec<Stamp> {
        std::iter::once(&self.own).chain(self.members.iter().map(|m| &m.files)).flat_map(Package::stamps).collect()
    }
    pub fn lists_the_same(&self, other: &Packages) -> bool {
        (&self.name, &self.uses, self.members.len()) == (&other.name, &other.uses, other.members.len()) && self.members.iter().zip(&other.members).all(|(a, b)| a.is_the_same(b))
    }
    pub fn forget_contents(&self) {
        std::iter::once(&self.own).chain(self.members.iter().map(|m| &m.files)).for_each(Package::forget_contents);
    }
}

impl Member {
    fn is_the_same(&self, other: &Member) -> bool {
        let known = |m: &Member| [&m.name, &m.global, &m.version, &m.from, m.sources].map(str::to_owned);
        known(self) == known(other) && (&self.uses, &self.public, &self.accepted) == (&other.uses, &other.public, &other.accepted) && self.files.is_at_the_place_of(&other.files)
    }
    pub fn shows(&self, module: &str) -> bool {
        let rest = module.strip_prefix(&self.global[..]).unwrap_or(module);
        self.public.iter().any(|p| p.strip_prefix(&self.name[..]) == Some(rest))
    }
    pub fn place_of(&self, module: &str) -> Place {
        let path = format!("{}{}{}.dream", self.sources, self.name, module[self.global.len()..].replace('.', "/"));
        match self.files.kept() {
            Some(_) => Place::Kept(path),
            None => Place::Loose(self.files.folder().join(path)),
        }
    }
    pub fn kept(&self) -> Option<&Arc<Kept>> {
        self.files.kept()
    }
    pub fn shown(&self, path: &str) -> String {
        format!("{}@{}/{path}", self.name, self.version)
    }
    pub fn title(&self) -> String {
        format!("{} {}", self.name, self.version)
    }
    pub fn folder(&self) -> &Path {
        self.files.folder()
    }
    pub fn modules(&self) -> Vec<String> {
        let global = |path: &str| path.strip_suffix(".dream").filter(|p| !p.contains(".proof")).map(|p| p.replace('/', ".")).filter(|p| p.split('.').next() == Some(&self.name)).map(|p| format!("{}{}", self.global, &p[self.name.len()..]));
        match self.files.kept() {
            Some(k) => k.listing.0.keys().filter_map(|p| p.strip_prefix(self.sources)).filter_map(global).collect(),
            None => crate::package::modules_below(&self.files.folder().join(self.sources)).filter_map(|(m, _)| global(&(m.replace('.', "/") + ".dream"))).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn member(name: &str, global: &str, uses: &[(&str, u32)], public: &[&str]) -> Member {
        let uses = uses.iter().map(|u| (u.0.to_owned(), u.1)).collect();
        Member { name: name.into(), global: global.into(), version: "1.0.0".into(), from: String::new(), files: Package::default(), sources: "src/", uses, public: public.iter().map(|p| p.to_string()).collect(), accepted: vec![], is_vouched_for: false, is_experimental: false }
    }

    #[test]
    fn a_module_sees_what_its_package_lists() {
        let members = vec![member("json", "json@1", &[], &["json"]), member("json", "json", &[], &["json", "json.raw"]), member("web", "web", &[("json", 0)], &["web"])];
        let p = Packages::new(Package::default(), String::new(), members, vec![("json".into(), 1)], vec![]);
        let reach = |from: &str, first: &str| match p.reach(from, first) {
            Reach::Module(m) => m.to_owned(),
            Reach::Unlisted(m) => format!("unlisted {}", m.name),
            Reach::Outside => "outside".into(),
        };
        let seen = [("main", "json", "json"), ("main", "web", "unlisted web"), ("main", "util", "util"), ("web.x", "json", "json@1"), ("web", "web", "web"), ("web", "main", "outside"), ("json@1.raw", "json", "json@1"), ("json@1", "web", "outside"), ("web", "std", "std")];
        for (from, first, to) in seen {
            assert_eq!(reach(from, first), to, "{from} {first}");
        }
        assert!(p.sees("main", "json.raw") && !p.sees("main", "json@1") && !p.sees("web", "json@1.raw") && p.sees("web", "json@1") && p.sees("json@1", "json@1.raw"));
        assert!(!p.sees("web", "main") && p.sees("main", "util.x") && p.sees("json", "std.map") && !p.sees("main", "web"));
        assert_eq!(p.called_from("web", "json@1.f"), "json.f");
    }
}
