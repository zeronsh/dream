use dream_base::apple::Systems;
use dream_base::known::Known;
use dream_base::located::Located;
use crate::manifest::{Source, is_skipped};
use crate::{DESCRIPTION, Manifest, name};
use dream_base::package::{FileState, Stamp, listed};
use std::collections::{BTreeMap, BTreeSet};
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Package,
    Program,
}

#[derive(Clone, Debug)]
pub struct Part {
    pub name: String,
    pub kind: Kind,
    pub folder: String,
    pub file: String,
    pub manifest: Manifest,
    pub target: Option<String>,
    pub systems: Systems,
}

#[derive(Clone, Debug)]
pub struct Workspace {
    pub root: PathBuf,
    pub manifest: Manifest,
    pub parts: Vec<Part>,
    pub stamps: Vec<Stamp>,
    pub left_out: Vec<String>,
}

const MOST_FOLDERS: usize = 20_000;
const MAINS: [&str; 2] = ["src/main.dream", "main.dream"];

fn above(path: &Path, steps: usize) -> PathBuf {
    let mut at: PathBuf = path.components().filter(|c| *c != Component::CurDir).collect();
    for _ in 0..steps {
        match at.components().next_back() {
            Some(Component::Normal(_)) => _ = at.pop(),
            Some(Component::RootDir | Component::Prefix(_)) => {}
            _ => at.push(".."),
        }
    }
    at
}

fn in_words(path: &Path) -> Option<String> {
    path.iter().map(|p| p.to_str()).collect::<Option<Vec<_>>>().map(|p| p.join("/"))
}

pub fn root_around(folder: &Path) -> Result<Option<(PathBuf, Manifest, String)>, String> {
    Ok(root_above(folder)?.filter(|(_, manifest, within)| manifest.workspace.as_ref().is_some_and(|w| w.holds(within))))
}

type Above = Option<(PathBuf, Manifest, String)>;

pub fn root_above(folder: &Path) -> Result<Above, String> {
    static ABOVE: Known<Above> = Known::new();
    ABOVE.of(folder, || look_above(folder))
}

fn look_above(folder: &Path) -> Result<Above, String> {
    let whole = |p: &Path| dream_base::system::whole(&Path::new(".").join(p)).ok();
    let mut existing = folder;
    let here = loop {
        match whole(existing) {
            Some(found) => break found,
            None => existing = match existing.parent() {
                Some(up) => up,
                None => return Ok(None),
            },
        }
    };
    static NOTHING_ABOVE: Known<()> = Known::new();
    static WORKSPACES: Known<Option<Manifest>> = Known::new();
    for (steps, up) in here.ancestors().enumerate() {
        if NOTHING_ABOVE.get(up).is_some() {
            break;
        }
        let shortened = || Some(above(existing, steps)).filter(|s| whole(s).as_deref() == Some(up)).unwrap_or_else(|| up.to_owned());
        let said_there = || match std::fs::read_to_string(up.join(DESCRIPTION).located()) {
            Ok(text) if text.lines().any(|l| l.trim_start().starts_with("[workspace]")) => Manifest::parse(&text).map(|m| Some(m).filter(|m| m.workspace.is_some())).map_err(|m| m.within(&shortened().join(DESCRIPTION))),
            _ => Ok(None),
        };
        let Some(manifest) = WORKSPACES.of(up, said_there)? else { continue };
        let short = shortened();
        return Ok(here.strip_prefix(up).ok().and_then(in_words).map(|within| (short, manifest, within)));
    }
    here.ancestors().take(2).for_each(|folder| NOTHING_ABOVE.note(folder, ()));
    Ok(None)
}

pub fn is_program(text: &str) -> bool {
    text.lines().any(|l| l.strip_prefix("pub ").unwrap_or(l).starts_with("fn main("))
}

impl Part {
    pub fn id(&self) -> String {
        let of_file = self.file.rsplit('/').next().unwrap_or("");
        match self.kind {
            Kind::Package => self.name.clone(),
            Kind::Program if of_file == "main.dream" => if self.folder.is_empty() { ".".into() } else { self.folder.clone() },
            Kind::Program => self.file.clone(),
        }
    }
    pub fn path_to_name_it(&self) -> String {
        if self.is_loose() { self.file.clone() } else if self.folder.is_empty() { ".".into() } else { self.folder.clone() }
    }
    pub fn is_program(&self) -> bool {
        self.kind == Kind::Program
    }
    pub fn is_loose(&self) -> bool {
        self.is_program() && !self.file.ends_with("/main.dream") && self.file != "main.dream"
    }
    pub fn is_within(&self, folder: &str) -> bool {
        let below = |path: &str| folder.is_empty() || path == folder || path.strip_prefix(folder).is_some_and(|rest| rest.starts_with('/'));
        below(&self.folder) || self.is_loose() && below(&self.file)
    }
}

struct Walk<'a> {
    root: &'a Path,
    with_programs: bool,
    parts: Vec<Part>,
    stamps: Vec<Stamp>,
    left_out: Vec<String>,
    folders: usize,
}

fn joined(folder: &str, name: &str) -> String {
    if folder.is_empty() { name.into() } else { format!("{folder}/{name}") }
}

impl Walk<'_> {
    fn look(&mut self, folder: &str, (target, systems): (Option<&str>, Systems), given: Option<&Manifest>, line: Option<usize>) -> Result<(), String> {
        let place = if folder.is_empty() { self.root.to_owned() } else { self.root.join(folder) };
        let shown = |p: &Path| if p.as_os_str().is_empty() { Path::new(".").to_owned() } else { p.to_owned() };
        self.folders += 1;
        if self.folders > MOST_FOLDERS {
            return Err(format!("there are more than {MOST_FOLDERS} folders below {}: list those with packages and programs in {DESCRIPTION}: `members = [\"packages\", \"apps\"]`", shown(self.root).display()));
        }
        let names = match listed(&shown(&place)) {
            Ok(names) => names,
            Err(e) if line.is_none() && e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) if line.is_none() && e.kind() == ErrorKind::PermissionDenied => {
                self.left_out.push(format!("`{folder}` is left out, with whatever packages and programs are in it: {e}"));
                return Ok(());
            }
            Err(e) => return Err(format!("{}:{}: cannot look into `{folder}`: {e}{}", self.root.join(DESCRIPTION).display(), line.unwrap_or(1), if line.is_none() { "; what it holds would be left out without a word: list the folders with packages and programs, `members = [\"packages\", \"apps\"]`, if it holds none" } else { "" })),
        };
        self.stamps.push(Stamp { path: shown(&place), state: Some(FileState::of_names(&names)) });
        let has = |name: &str| names.binary_search_by(|n| (**n).cmp(name)).is_ok();
        let manifest = match given {
            Some(m) => m.clone(),
            None if has(DESCRIPTION) => {
                self.stamps.push(Stamp::of(&place.join(DESCRIPTION)));
                Manifest::read(&place)?.unwrap_or_default()
            }
            None => Manifest::default(),
        };
        if given.is_none() && manifest.workspace.is_some() {
            return Ok(());
        }
        let target = manifest.target.as_deref().or(target);
        let systems = manifest.systems.within(systems);
        systems.check().map_err(|e| format!("{}: {e}", shown(&place).join(DESCRIPTION).display()))?;
        let part = |name: String, kind: Kind, file: String| Part { name, kind, folder: folder.to_owned(), file, manifest: manifest.clone(), target: target.map(str::to_owned), systems };
        let before = self.parts.len();
        if let Some(name) = &manifest.name {
            let sources = if has("src/") { "src/" } else { "" };
            self.parts.push(part(name.clone(), Kind::Package, joined(folder, &format!("{sources}{name}.dream"))));
        }
        let main = MAINS.into_iter().find(|m| match m.split_once('/') {
            Some(_) if !has("src/") => false,
            Some(_) => {
                let stamp = Stamp::of(&place.join(m));
                let is_there = stamp.is_file() || std::fs::metadata(place.join(m).located()).is_err_and(|e| e.kind() != ErrorKind::NotFound && e.kind() != ErrorKind::NotADirectory);
                self.stamps.push(stamp);
                is_there
            }
            None => has(m),
        });
        if let (Some(main), true) = (main, self.with_programs) {
            let named = match folder.rsplit('/').next().unwrap_or("") {
                "" => dream_base::system::whole(&shown(self.root)).ok().and_then(|d| Some(d.file_name()?.to_str()?.to_owned())).unwrap_or_else(|| "main".into()),
                name => name.to_owned(),
            };
            self.parts.push(part(named, Kind::Program, joined(folder, main)));
        }
        let is_member = main.is_some() || self.parts.len() > before;
        if is_member && !folder.is_empty() {
            return Ok(());
        }
        if self.with_programs && !is_member {
            for name in names.iter().filter(|n| n.ends_with(".dream") && !n.contains(".proof.")) {
                let file = place.join(name);
                self.stamps.push(Stamp::of(&file));
                let holds_a_program = match std::fs::read_to_string(file.located()) {
                    Ok(text) => is_program(&text),
                    Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::InvalidData) => false,
                    Err(e) => return Err(format!("cannot read {}: {e}", dream_base::system::shown(&file).display())),
                };
                if holds_a_program {
                    self.parts.push(part(name.trim_end_matches(".dream").to_owned(), Kind::Program, joined(folder, name)));
                }
            }
        }
        if folder.is_empty() && given.is_some_and(|m| m.workspace.as_ref().is_some_and(|w| w.members.is_some())) {
            return Ok(());
        }
        for below in names.iter().filter_map(|n| n.strip_suffix('/')).filter(|n| !is_skipped(n) && !(is_member && *n == "src")) {
            let is_link = std::fs::symlink_metadata(place.join(below).located()).is_ok_and(|m| m.is_symlink());
            if !is_link {
                self.look(&joined(folder, below), (target, systems), None, None)?;
            }
        }
        Ok(())
    }
}

impl Workspace {
    pub fn around(folder: &Path, with_programs: bool) -> Result<Option<Workspace>, String> {
        root_around(folder)?.map(|(root, manifest, _)| Workspace::at(root, manifest, with_programs)).transpose()
    }
    pub fn with_programs(root: PathBuf, manifest: Manifest) -> Result<Workspace, String> {
        static LISTED: Known<Workspace> = Known::new();
        LISTED.of(&root.clone(), || Workspace::at(root, manifest, true))
    }
    pub fn at(root: PathBuf, manifest: Manifest, with_programs: bool) -> Result<Workspace, String> {
        let mut walk = Walk { root: &root, with_programs, parts: vec![], stamps: vec![Stamp::of(&root.join(DESCRIPTION))], left_out: vec![], folders: 0 };
        walk.look("", (None, Systems::default()), Some(&manifest), None)?;
        for (line, folder) in manifest.workspace.iter().flat_map(|w| w.members.iter().flatten()).filter(|m| !m.1.is_empty()) {
            if !walk.parts.iter().any(|p| p.folder == *folder && !p.is_loose()) {
                walk.look(folder, (manifest.target.as_deref(), manifest.systems), None, Some(*line))?;
            }
        }
        let Walk { mut parts, stamps, left_out, .. } = walk;
        parts.sort_by(|a, b| (a.is_program(), &a.file).cmp(&(b.is_program(), &b.file)));
        parts.dedup_by(|a, b| a.kind == b.kind && a.file == b.file);
        let space = Workspace { root, manifest, parts, stamps, left_out };
        space.judge()?;
        Ok(space)
    }
    pub fn packages(&self) -> impl Iterator<Item = &Part> {
        self.parts.iter().filter(|p| !p.is_program())
    }
    pub fn place(&self, part: &Part) -> PathBuf {
        if part.folder.is_empty() { self.root.clone() } else { self.root.join(&part.folder) }
    }
    fn judge(&self) -> Result<(), String> {
        let shown = |p: &Part| dream_base::system::shown(&self.place(p).join(DESCRIPTION)).to_owned();
        let mut names: BTreeMap<&str, &Part> = BTreeMap::new();
        for p in self.packages() {
            if let Some(other) = names.insert(&p.name, p) {
                return Err(format!("{} and {} are both called `{}`, and a workspace has one package of a name", shown(other).display(), shown(p).display(), p.name));
            }
        }
        let from_outside = || self.manifest.dependencies.iter().map(|d| &d.name[..]).filter(|d| !names.contains_key(d));
        let all: Vec<&str> = names.keys().copied().chain(from_outside()).collect();
        if let Some((a, b)) = name::two_alike(&all) {
            return Err(format!("`{a}` and `{b}` look alike: a workspace cannot have both, since one is taken for the other"));
        }
        for p in self.parts.iter().filter(|p| !p.folder.is_empty()) {
            if let Some(d) = p.manifest.dependencies.iter().find(|d| !names.contains_key(&d.name[..])) {
                let is_listed = self.manifest.dependencies.iter().any(|r| r.name == d.name);
                let hint = match (&d.source, is_listed) {
                    (_, true) => format!("the root lists it already, so this line can go: `use {}` is enough", d.name),
                    (Source::Path(_), _) => format!("there is no package `{}` in the workspace; one from outside of it is listed in {}", d.name, dream_base::system::shown(&self.root.join(DESCRIPTION)).display()),
                    _ => format!("move the line to {}, where all packages and programs of the workspace find it", dream_base::system::shown(&self.root.join(DESCRIPTION)).display()),
                };
                return Err(format!("{}:{}: what comes from outside of a workspace is listed once, at its root: {hint}", shown(p).display(), d.line));
            }
        }
        Ok(())
    }
}

pub fn used_names(text: &str) -> impl Iterator<Item = &str> {
    text.lines().filter_map(|l| {
        let rest = l.strip_prefix("pub ").unwrap_or(l).strip_prefix("use ")?.trim_start();
        let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(rest.len());
        Some(&rest[..end]).filter(|n| !n.is_empty())
    })
}

pub fn used_in(files: &BTreeMap<String, Vec<u8>>) -> BTreeSet<String> {
    let texts = files.iter().filter(|(path, _)| path.ends_with(".dream")).filter_map(|(_, bytes)| std::str::from_utf8(bytes).ok());
    texts.flat_map(used_names).map(str::to_owned).collect()
}

pub struct Descriptions(pub BTreeMap<String, Manifest>);

impl Descriptions {
    fn root_of(&self, folder: &str) -> Option<&str> {
        let is_above = |root: &str| root.is_empty() || folder == root || folder.strip_prefix(root).is_some_and(|rest| rest.starts_with('/'));
        let holds = |root: &str, m: &Manifest| m.workspace.as_ref().is_some_and(|w| w.holds(if root.is_empty() { folder } else { folder[root.len()..].trim_start_matches('/') }));
        self.0.iter().filter(|(root, m)| is_above(root) && m.workspace.is_some()).max_by_key(|(root, _)| root.len()).filter(|(root, m)| holds(root, m)).map(|(root, _)| &root[..])
    }
    pub fn uses(&self, folder: &str, used: &BTreeSet<String>) -> Vec<(String, Source)> {
        let Some(root) = self.root_of(folder) else { return vec![] };
        let own = self.0.get(folder).and_then(|m| m.name.as_deref()).unwrap_or("");
        let listed = |name: &str| self.0[root].dependencies.iter().find(|d| d.name == name).map(|d| (Some(root), &d.source));
        let member = |name: &str| self.0.iter().find(|(f, m)| m.name.as_deref() == Some(name) && self.root_of(f) == Some(root)).map(|(f, _)| f.clone());
        let to = |name: &String| match member(name) {
            Some(there) => Some((name.clone(), Source::Path(from(folder, &there)))),
            None => listed(name).map(|(root, source)| (name.clone(), match source {
                Source::Path(p) => Source::Path(from(folder, &joined(root.unwrap_or(""), p))),
                other => other.clone(),
            })),
        };
        used.iter().filter(|n| *n != own).filter_map(to).collect()
    }
}

fn from(folder: &str, to: &str) -> String {
    let steps = folder.split('/').filter(|p| !p.is_empty()).count();
    if to.starts_with('/') { to.to_owned() } else { format!("{}{to}", "../".repeat(steps)) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_root_is_named_from_here() {
        for (path, steps, up) in [("", 0, ""), ("", 2, "../.."), ("a/b", 1, "a"), ("a/b", 3, ".."), ("./a", 1, ""), ("..", 1, "../.."), ("/x/y", 1, "/x")] {
            assert_eq!(above(Path::new(path), steps), Path::new(up), "{path}");
        }
    }

    #[test]
    fn names_that_are_used_stand_after_use() {
        let text = "use json.lexer\npub use web.{Request, get}\n  use inner\nuse  html as h\nlet use_it = 1\nuse std.map\n";
        assert_eq!(used_names(text).collect::<Vec<_>>(), ["json", "web", "html", "std"]);
    }

    #[test]
    fn a_package_of_another_workspace_names_what_it_uses() {
        let m = |text: &str| Manifest::parse(text).unwrap();
        let all = Descriptions([("", "[workspace]\nmembers = [\"packages\"]\n[dependencies]\nregex = \"0.1.0\"\nvendored = { path = \"vendor/v\" }\n"), ("packages/web", "[package]\nname = \"web\"\n"), ("packages/json", "[package]\nname = \"json\"\n"), ("other/html", "[package]\nname = \"html\"\n")].map(|(f, t)| (f.to_owned(), m(t))).into());
        let used: BTreeSet<String> = ["json", "regex", "std", "web", "html", "vendored"].map(str::to_owned).into();
        let found: Vec<String> = all.uses("packages/web", &used).iter().map(|(n, s)| format!("{n} = {}", s.render())).collect();
        assert_eq!(found, ["json = { path = \"../../packages/json\" }", "regex = \"0.1.0\"", "vendored = { path = \"../../vendor/v\" }"]);
        assert!(all.uses("other/html", &used).is_empty());
    }
}
