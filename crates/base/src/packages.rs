use crate::content::Kept;
use crate::package::{Package, Spellings, Stamp};
use std::borrow::Cow;
use crate::BitSet;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

pub struct Known {
    pub name: &'static str,
    pub moved: &'static [(&'static str, &'static str)],
    pub brings: &'static [(&'static str, &'static str)],
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum GivesBack {
    Nothing,
    #[default]
    WhatNoPointerSaw,
    All,
}

#[derive(Default)]
pub struct Packages {
    pub own: Package,
    pub members: Vec<Member>,
    pub uses: Vec<(String, u32)>,
    pub name: String,
    stamps: Mutex<Vec<Stamp>>,
    pub official: Vec<Known>,
    pub roots: Vec<String>,
    modules_root: PathBuf,
    pub tested: bool,
    pub merged: bool,
    pub gives_back: GivesBack,
    programs: Vec<String>,
    by_global: BTreeMap<String, u32>,
    below: Vec<OnceLock<BitSet>>,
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
    pub gives_back: GivesBack,
    pub is_ours: bool,
    pub is_chosen: bool,
    pub program: Option<Alone>,
}

#[derive(Clone, PartialEq, Eq, Default, Debug)]
pub struct Worlds {
    pub all: Vec<BitSet>,
    meets: Vec<BitSet>,
    around: Vec<BitSet>,
    pub of_std: BTreeMap<String, u32>,
}
impl Worlds {
    pub fn new(packages: usize, of_std: BTreeMap<String, u32>, imports: &BTreeSet<(usize, usize)>) -> Worlds {
        let members = packages + of_std.len();
        let mut around: Vec<BitSet> = (0..members).map(|m| {
            let mut own = BitSet::new(members);
            own.insert(m);
            own
        }).collect();
        while imports.iter().filter(|(from, to)| {
            let more = around[*to].clone();
            around[*from].union_with(&more)
        }).count() > 0 {}
        let mut order: Vec<usize> = (0..members).collect();
        order.sort_by_key(|m| std::cmp::Reverse(around[*m].count()));
        let mut all: Vec<BitSet> = vec![];
        for m in order {
            if !all.iter().any(|w| w.contains(m)) {
                all.push(around[m].clone());
            }
        }
        let mut meets = vec![BitSet::new(members); members];
        for w in &all {
            w.iter().for_each(|m| _ = meets[m].union_with(w));
        }
        Worlds { all, meets, around, of_std }
    }
    pub fn is_one(&self) -> bool {
        self.all.len() < 2
    }
    pub fn members(&self) -> usize {
        self.meets.len()
    }
    pub fn is_of_std(&self, member: u32) -> bool {
        self.of_std.values().any(|m| *m == member)
    }
    pub fn met_by(&self, member: usize) -> &BitSet {
        &self.meets[member]
    }
    pub fn sees(&self, from: Option<u32>, to: Option<u32>) -> bool {
        match (from, to) {
            (Some(a), Some(b)) => self.around.get(a as usize).is_none_or(|m| m.contains(b as usize)),
            _ => true,
        }
    }
    pub fn meet(&self, a: Option<u32>, b: Option<u32>) -> bool {
        match (a, b) {
            (Some(a), Some(b)) => self.meets.get(a as usize).is_none_or(|m| m.contains(b as usize)),
            _ => true,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Default)]
pub struct Alone {
    pub root: String,
    pub taken: Vec<String>,
}

#[derive(Clone)]
pub enum Reach<'p> {
    Module(Cow<'p, str>),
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

const OF_PROGRAM: char = '@';
pub fn global_of_program(id: &str) -> String {
    format!("{OF_PROGRAM}{}", id.replace('.', ","))
}

fn all_below(members: &[Member], member: usize) -> BitSet {
    let mut below = BitSet::new(members.len());
    below.insert(member);
    let mut open = vec![member];
    let mut left = members.len() - 1;
    while let Some(m) = open.pop().filter(|_| left > 0) {
        for (_, next) in &members[m].uses {
            if below.insert(*next as usize) {
                open.push(*next as usize);
                left -= 1;
            }
        }
    }
    below
}

impl Packages {
    pub fn new(own: Package, name: String, members: Vec<Member>, uses: Vec<(String, u32)>, stamps: Vec<Stamp>) -> Packages {
        let by_global = members.iter().zip(0..).map(|(m, i)| (m.global.clone(), i)).collect();
        let below = members.iter().map(|_| OnceLock::new()).collect();
        let mut programs: Vec<String> = members.iter().filter(|m| m.program.is_some()).map(|m| m.global.clone()).collect();
        programs.sort_by_key(|g| std::cmp::Reverse(g.len()));
        Packages { own, members, uses, name, stamps: stamps.into(), official: vec![], roots: vec![], modules_root: PathBuf::new(), tested: false, merged: false, gives_back: GivesBack::default(), programs, by_global, below }
    }
    pub fn moved(&self, old: &str) -> Option<(&'static str, &'static str)> {
        self.official.iter().find_map(|o| o.moved.iter().find(|m| m.0 == old).map(|m| (o.name, m.1)))
    }
    pub fn bringing(&self, from: &str, what: &str) -> Option<(&'static str, &'static str)> {
        self.official.iter().filter(|o| !self.has_another(from, o.name)).find_map(|o| o.brings.iter().find(|b| b.0 == what).map(|b| (o.name, b.1)))
    }
    fn has_another(&self, from: &str, name: &str) -> bool {
        self.member_of(from).is_none() && self.name == name || match self.reach(from, name) {
            Reach::Module(global) => self.member_of(&global).is_some_and(|m| m.program.is_none()),
            Reach::Unlisted(m) => !m.is_vouched_for,
            Reach::Outside => false,
        }
    }
    pub fn begun_by(self, modules_root: &Path, roots: &[String]) -> Packages {
        Packages { modules_root: modules_root.to_owned(), roots: roots.to_vec(), ..self }
    }
    pub fn in_the_way(&self, from: &str, name: &str) -> Option<String> {
        let next = format!("rename it, then `dream fix` writes the imports of the package `{name}`");
        let own_file = |below: &Path, file: PathBuf| Spellings::default().has_file(below, &file).then(|| format!("{} has the name of that package: {next}", crate::system::shown(&file).display()));
        let of_package = |own: &str| (own == name).then(|| format!("the package here has the same name: {next}"));
        match self.member_of(from) {
            Some(m) => match &m.program {
                Some(p) if p.root != name => match m.place_of(&format!("{name}{}", m.global)) {
                    Place::Loose(file) => own_file(m.folder(), file),
                    Place::Kept(_) => None,
                },
                Some(_) => None,
                None => of_package(&m.name),
            },
            None => of_package(&self.name).or_else(|| own_file(&self.modules_root, self.modules_root.join(name).with_added_extension("dream")).filter(|_| !self.roots.iter().any(|r| r == name))),
        }
    }
    pub fn with_tests(self, tested: bool) -> Packages {
        Packages { tested, ..self }
    }
    pub fn giving_back(self, gives_back: GivesBack) -> Packages {
        Packages { gives_back, ..self }
    }
    pub fn as_merged(self) -> Packages {
        Packages { merged: true, ..self }
    }
    pub fn plain<'t>(&self, text: &'t str) -> Cow<'t, str> {
        let mut out = Cow::Borrowed(text);
        for global in self.programs.iter().filter(|_| text.contains(OF_PROGRAM)) {
            if out.contains(&global[..]) {
                out = Cow::Owned(out.replace(&global[..], ""));
            }
        }
        out
    }
    pub fn is_root_of_program(&self, module: &str) -> bool {
        self.member_of(module).is_some_and(|m| m.program.as_ref().is_some_and(|p| module.strip_suffix(&m.global[..]) == Some(&p.root)))
    }
    pub fn has_programs(&self) -> bool {
        !self.programs.is_empty()
    }
    pub fn owns(&self, module: &str) -> bool {
        self.member_of(module).map_or(true, |m| self.merged && m.is_chosen)
    }
    pub fn is_alone(&self) -> bool {
        self.members.is_empty()
    }
    pub fn number_of(&self, module: &str) -> Option<usize> {
        if self.is_alone() {
            return None;
        }
        let first = first_of(module);
        let of_program = || first.find(OF_PROGRAM).and_then(|at| self.by_global.get(&first[at..]));
        self.by_global.get(first).or_else(of_program).map(|i| *i as usize)
    }
    pub fn builds_on(&self, member: usize, other: usize) -> bool {
        member == other || self.below[member].get_or_init(|| all_below(&self.members, member)).contains(other)
    }
    pub fn member_of(&self, module: &str) -> Option<&Member> {
        self.number_of(module).map(|i| &self.members[i])
    }
    pub fn names_for<'t>(&'t self, member: usize, module: &'t str) -> impl Iterator<Item = &'t str> {
        let m = &self.members[member];
        let uses = self.uses.iter().chain(self.members.iter().flat_map(|m| &m.uses));
        uses.filter(move |u| u.1 as usize == member).map(|u| &u.0[..]).chain([&m.name[..], &m.global[..], module.split(OF_PROGRAM).next().unwrap_or(module)])
    }
    pub fn files_of(&self, module: &str) -> &Package {
        self.member_of(module).map_or(&self.own, |m| &m.files)
    }
    pub fn reach<'p>(&'p self, from: &str, first: &'p str) -> Reach<'p> {
        if self.is_alone() || first == "std" {
            return Reach::Module(first.into());
        }
        let module = |m: &'p Member| Reach::Module(m.global[..].into());
        let of = |uses: &[(String, u32)]| uses.iter().find(|u| u.0 == first).map(|u| &self.members[u.1 as usize]);
        match self.member_of(from) {
            Some(m) if m.program.is_some() => match (of(&m.uses), self.member_of(first)) {
                (Some(m), _) => module(m),
                (None, Some(other)) if !other.is_ours && m.program.as_ref().is_some_and(|p| !p.taken.iter().any(|t| t == first)) => Reach::Unlisted(other),
                _ => Reach::Module(format!("{first}{}", m.global).into()),
            },
            Some(m) if m.name == first => module(m),
            Some(m) => of(&m.uses).map_or(Reach::Outside, module),
            None => match of(&self.uses) {
                Some(m) => module(m),
                None => self.member_of(first).map_or(Reach::Module(first.into()), Reach::Unlisted),
            },
        }
    }
    pub fn gives_back(&self, module: &str) -> GivesBack {
        match self.member_of(module) {
            Some(m) => m.gives_back,
            None => self.gives_back,
        }
    }
    pub fn package_of(&self, module: &str) -> Option<&str> {
        match self.number_of(module) {
            Some(i) => Some(&self.members[i]).filter(|m| m.program.is_none()).map(|m| &m.global[..]),
            None => Some(&self.name[..]).filter(|n| !n.is_empty() && *n == first_of(module)),
        }
    }
    pub fn are_of_one_package(&self, a: &str, b: &str) -> bool {
        match (self.number_of(a), self.number_of(b)) {
            (None, None) => (first_of(a) == "std") == (first_of(b) == "std"),
            (a, b) => a == b,
        }
    }
    pub fn sees(&self, from: &str, module: &str) -> bool {
        let Some(m) = self.member_of(module) else { return self.member_of(from).is_none() || first_of(module) == "std" };
        if m.program.is_some() {
            return self.member_of(from).is_some_and(|f| f.global == m.global);
        }
        self.member_of(from).is_some_and(|f| f.global == m.global) || matches!(self.reach(from, &m.name), Reach::Module(g) if g == m.global) && m.shows(module)
    }
    pub fn called_from(&self, from: &str, path: &str) -> String {
        match self.member_of(path) {
            Some(m) if m.program.is_some() => self.plain(path).into_owned(),
            Some(m) if self.sees(from, path) || m.name != m.global => format!("{}{}", m.name, &path[m.global.len()..]),
            _ => path.to_owned(),
        }
    }
    pub fn is_of_compiler(&self, m: &Member) -> bool {
        m.is_vouched_for || m.is_ours && self.official.iter().any(|o| o.name == m.name)
    }
    pub fn named<'t>(&self, module: &'t str) -> Cow<'t, str> {
        let plain = self.plain(module);
        if self.by_global.contains_key(first_of(&plain)) { Cow::Borrowed(module) } else { plain }
    }
    pub fn stamps(&self) -> Vec<Stamp> {
        self.read_while_compiling().into_iter().chain(self.stamps_of_descriptions()).collect()
    }
    pub fn stamps_of_descriptions(&self) -> Vec<Stamp> {
        self.stamps.lock().unwrap().clone()
    }
    pub fn take_stamps_of(&self, now: Packages) {
        *self.stamps.lock().unwrap() = now.stamps.into_inner().unwrap();
    }
    pub fn read_while_compiling(&self) -> Vec<Stamp> {
        std::iter::once(&self.own).chain(self.members.iter().map(|m| &m.files)).flat_map(Package::stamps).collect()
    }
    pub fn reads_the_same(&self, path: &Path) -> bool {
        std::iter::once(&self.own).chain(self.members.iter().map(|m| &m.files)).all(|p| p.reads_the_same(path))
    }
    pub fn lists_the_same(&self, other: &Packages) -> bool {
        self.lists_alike(other, Package::is_at_the_place_of)
    }
    pub fn move_to(&mut self, mut now: Packages) -> bool {
        let is_alike = self.lists_alike(&now, Package::is_the_same_elsewhere) && self.own.is_the_same_elsewhere(&now.own);
        self.stamps = now.stamps;
        is_alike && self.own.move_to(&mut now.own) && self.members.iter_mut().zip(&mut now.members).all(|(m, now)| m.files.move_to(&mut now.files))
    }
    fn lists_alike(&self, other: &Packages, is_there: fn(&Package, &Package) -> bool) -> bool {
        (&self.name, &self.uses, self.gives_back, &self.programs, self.members.len()) == (&other.name, &other.uses, other.gives_back, &other.programs, other.members.len()) && self.members.iter().zip(&other.members).all(|(a, b)| a.is_the_same(b, is_there))
    }
    pub fn forget_contents(&self) {
        std::iter::once(&self.own).chain(self.members.iter().map(|m| &m.files)).for_each(Package::forget_contents);
    }
}

impl Member {
    fn is_the_same(&self, other: &Member, is_there: fn(&Package, &Package) -> bool) -> bool {
        let known = |m: &Member| [&m.name, &m.global, &m.version, &m.from, m.sources].map(str::to_owned);
        known(self) == known(other) && (&self.uses, &self.public, &self.accepted) == (&other.uses, &other.public, &other.accepted) && is_there(&self.files, &other.files) && (self.is_ours, self.is_chosen, self.gives_back, self.is_experimental, self.is_vouched_for, &self.program) == (other.is_ours, other.is_chosen, other.gives_back, other.is_experimental, other.is_vouched_for, &other.program)
    }
    pub fn shows(&self, module: &str) -> bool {
        if self.program.is_some() {
            return true;
        }
        let rest = module.strip_prefix(&self.global[..]).unwrap_or(module);
        self.public.iter().any(|p| p.strip_prefix(&self.name[..]) == Some(rest))
    }
    pub fn place_of(&self, module: &str) -> Place {
        let path = match self.program {
            Some(_) => format!("{}{}.dream", self.sources, module.replacen(&self.global[..], "", 1).replace('.', "/")),
            None => format!("{}{}{}.dream", self.sources, self.name, module[self.global.len()..].replace('.', "/")),
        };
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
        if self.is_ours { self.name.clone() } else { format!("{} {}", self.name, self.version) }
    }
    pub fn root_file(&self) -> Option<(PathBuf, String)> {
        let program = self.program.as_ref()?;
        let module = format!("{}{}", program.root, self.global);
        match self.place_of(&module) {
            Place::Loose(path) => Some((path, module)),
            Place::Kept(_) => None,
        }
    }
    pub fn folder(&self) -> &Path {
        self.files.folder()
    }
    pub fn modules(&self) -> Vec<String> {
        if self.program.is_some() {
            return vec![];
        }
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
        Member { name: name.into(), global: global.into(), version: "1.0.0".into(), from: String::new(), files: Package::default(), sources: "src/", uses, public: public.iter().map(|p| p.to_string()).collect(), accepted: vec![], is_vouched_for: false, is_experimental: false, gives_back: GivesBack::default(), is_ours: false, is_chosen: false, program: None }
    }

    #[test]
    fn a_module_sees_what_its_package_lists() {
        let members = vec![member("json", "json@1", &[], &["json"]), member("json", "json", &[], &["json", "json.raw"]), member("web", "web", &[("json", 0)], &["web"])];
        let p = Packages::new(Package::default(), String::new(), members, vec![("json".into(), 1)], vec![]);
        let reach = |from: &str, first: &str| match p.reach(from, first) {
            Reach::Module(m) => m.into_owned(),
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

    #[test]
    fn a_world_is_all_that_one_program_takes() {
        let [json, web, a, b, alone, set] = [0usize, 1, 2, 3, 4, 5];
        let imports = BTreeSet::from([(web, json), (a, web), (b, json), (a, set), (json, web)]);
        let w = Worlds::new(5, BTreeMap::from([("set".to_owned(), set as u32)]), &imports);
        let mut worlds: Vec<Vec<usize>> = w.all.iter().map(|w| w.iter().collect()).collect();
        worlds.sort();
        assert_eq!(worlds, [vec![json, web, a, set], vec![json, web, b], vec![alone]]);
        let some = |m: usize| Some(m as u32);
        assert!(w.sees(some(a), some(json)) && !w.sees(some(json), some(a)) && w.sees(some(json), some(web)) && w.sees(some(b), None));
        assert!(w.meet(some(json), some(a)) && !w.meet(some(a), some(b)) && !w.meet(some(b), some(set)) && !w.meet(some(alone), some(json)));
        assert_eq!(w.met_by(json).iter().collect::<Vec<_>>(), [json, web, a, b, set]);
        assert!(w.is_of_std(set as u32) && !w.is_of_std(a as u32) && !w.is_one());
        assert!(Worlds::new(2, BTreeMap::new(), &BTreeSet::from([(1, 0)])).is_one());
    }

    #[test]
    fn programs_of_a_workspace_do_not_see_each_other() {
        let program = |id: &str, uses: &[(&str, u32)], taken: &[&str]| Member { is_ours: true, is_chosen: true, program: Some(Alone { root: "main".into(), taken: taken.iter().map(|t| t.to_string()).collect() }), ..member("", &global_of_program(id), uses, &[]) };
        let ours = |m: Member| Member { is_ours: true, is_chosen: true, ..m };
        let members = vec![ours(member("json", "json", &[("web", 1)], &["json"])), ours(member("web", "web", &[("json", 0), ("tls", 4)], &["web"])), program("apps/a", &[("json", 0), ("web", 1)], &[]), program("apps/a.b", &[("web", 1)], &["json"]), member("tls", "tls", &[], &["tls"])];
        let p = Packages::new(Package::default(), String::new(), members, vec![], vec![]).as_merged();
        let reach = |from: &str, first: &str| match p.reach(from, first) {
            Reach::Module(m) => m.into_owned(),
            Reach::Unlisted(m) => format!("unlisted {}", m.name),
            Reach::Outside => "outside".into(),
        };
        let seen = [("main@apps/a", "json", "json"), ("main@apps/a", "util", "util@apps/a"), ("util@apps/a.x", "main", "main@apps/a"), ("main@apps/a,b", "json", "json@apps/a,b"), ("main@apps/a", "tls", "unlisted tls"), ("json", "main", "outside"), ("web", "tls", "tls"), ("main@apps/a", "std", "std")];
        for (from, first, to) in seen {
            assert_eq!(reach(from, first), to, "{from} {first}");
        }
        assert!(p.sees("main@apps/a", "util@apps/a.x") && !p.sees("main@apps/a", "main@apps/a,b") && !p.sees("json", "main@apps/a") && p.sees("main@apps/a,b", "web"));
        assert_eq!(p.plain("`util@apps/a.x.f` and `json@apps/a,b.g`"), "`util.x.f` and `json.g`");
        assert_eq!(["util@apps/a.x", "json@apps/a,b", "json", "std.vec"].map(|m| p.named(m).into_owned()), ["util.x", "json@apps/a,b", "json", "std.vec"]);
        assert_eq!((p.package_of("json.x"), p.package_of("main@apps/a")), (Some("json"), None));
        assert!(p.owns("json.x") && p.owns("main@apps/a") && !p.owns("tls") && p.owns("std.map"));
        let Place::Loose(at) = p.members[2].place_of("util@apps/a.x") else { panic!() };
        assert_eq!(at, Path::new("src/util/x.dream"));
    }
}
