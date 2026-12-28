use dream_base::located::Located;
use crate::git::{Address, Commit};
use crate::toml::{self, Entry, Mistake, Value, quoted};
use crate::version::Version;
use crate::{DESCRIPTION, name};
use dream_base::Symbol;
use dream_base::apple::{self, Systems};
use dream_base::packages::GivesBack;
use dream_base::similar::Closest;
use std::fmt;
use std::path::{Component, Path};

#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Source {
    Official(Version),
    Path(String),
    Git { address: Address, commit: Commit, folder: String },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Dependency {
    pub name: String,
    pub source: Source,
    pub line: usize,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Manifest {
    pub name: Option<String>,
    pub version: Option<Version>,
    pub public: Vec<String>,
    pub is_experimental: bool,
    pub gives_back: GivesBack,
    pub dependencies: Vec<Dependency>,
    pub workspace: Option<Folders>,
    pub target: Option<String>,
    pub systems: Systems,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Folders {
    pub members: Option<Vec<(usize, String)>>,
}

const OF_PACKAGE: &[&str] = &["name", "version", "public", "experimental", "gives_back"];
const OF_WORKSPACE: &[&str] = &["members"];
const OF_PROGRAM: &[&str] = &["target", apple::KEYS[0].0, apple::KEYS[1].0, apple::KEYS[2].0, apple::KEYS[3].0];
const SECTIONS: &[&str] = &["package", "dependencies", "workspace", "program", "from_std"];
const OF_DEPENDENCY: &[&str] = &["path", "git", "commit", "folder"];

fn unknown(what: &str, line: usize, known: &[&str], place: &str) -> Mistake {
    let mut closest = Closest::new(what);
    known.iter().for_each(|k| closest.offer(Symbol::intern(k)));
    let guess = closest.get().map_or(String::new(), |c| format!("; did you mean `{c}`?"));
    Mistake::at(line, format!("{place} has no `{what}`, only {}{guess}", known.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(", ")))
}

fn text(e: &Entry) -> Result<&str, Mistake> {
    match &e.value {
        Value::Text(t) => Ok(t),
        _ => Err(Mistake::at(e.line, format!("`{0}` is a text: `{0} = \"..\"`", e.key))),
    }
}

pub fn plain_folder(path: &str) -> Option<String> {
    let mut parts = vec![];
    for part in Path::new(path).components() {
        match part {
            Component::Normal(p) => parts.push(p.to_str()?),
            Component::CurDir => {}
            _ => return None,
        }
    }
    let is_plain = |p: &&str| !p.starts_with('-') && !p.contains(['\\', ':', '\0', '\n']) && !p.eq_ignore_ascii_case(".git");
    parts.iter().all(|p| is_plain(p)).then(|| parts.join("/"))
}

impl Folders {
    fn parse(entries: &[Entry]) -> Result<Folders, Mistake> {
        let mut out = Folders::default();
        for e in entries {
            if e.key != "members" {
                return Err(unknown(&e.key, e.line, OF_WORKSPACE, "`[workspace]`"));
            }
            let Value::List(all) = &e.value else { return Err(Mistake::at(e.line, "`members` lists folders: `members = [\"packages\", \"apps\"]`")) };
            let mut members = vec![];
            for (line, v) in all {
                let Value::Text(t) = v else { return Err(Mistake::at(*line, "`members` lists folders, as in `\"packages\"`")) };
                let folder = plain_folder(t.strip_suffix("/*").unwrap_or(t)).filter(|f| !f.contains('*'));
                members.push((*line, folder.ok_or_else(|| Mistake::at(*line, format!("`{t}` is no folder below this one: name a package or program, or a folder that holds some")))?));
            }
            out.members = Some(members);
        }
        Ok(out)
    }
    pub fn holds(&self, folder: &str) -> bool {
        let is_within = |m: &str| m.is_empty() || folder == m || folder.strip_prefix(m).is_some_and(|rest| rest.starts_with('/'));
        folder.is_empty() || !folder.split('/').any(is_skipped) && self.members.as_ref().is_none_or(|all| all.iter().any(|m| is_within(&m.1)))
    }
}

pub fn is_skipped(folder: &str) -> bool {
    folder.starts_with('.') || matches!(folder, "target" | "node_modules")
}

impl Dependency {
    pub fn parse(e: &Entry) -> Result<Dependency, Mistake> {
        name::check(&e.key).map_err(|m| Mistake::at(e.line, m))?;
        let forms = format!("write `{0} = {{ path = \"../{0}\" }}` or `{0} = {{ git = \"https://..\", commit = \"..\" }}`", e.key);
        let source = match &e.value {
            Value::Text(v) => Source::Official(Version::parse(v).ok_or_else(|| Mistake::at(e.line, format!("`{v}` is no exact version such as `1.2.3`, which names a package that comes with the compiler; {forms}")))?),
            Value::Table(entries) => {
                if let Some(odd) = entries.iter().find(|e| !OF_DEPENDENCY.contains(&&e.key[..])) {
                    let d = unknown(&odd.key, odd.line, OF_DEPENDENCY, &format!("the entry of `{}`", e.key));
                    let more = if matches!(&odd.key[..], "version" | "tag" | "branch" | "rev") { format!(": a package is named by an exact commit, which `dream update {}` finds", e.key) } else { String::new() };
                    return Err(Mistake::at(d.line, d.text + &more));
                }
                let get = |key: &str| entries.iter().find(|e| e.key == key).map(text).transpose();
                match (get("path")?, get("git")?) {
                    (Some(path), None) => {
                        if let Some(odd) = entries.iter().find(|e| e.key != "path") {
                            return Err(Mistake::at(odd.line, format!("`{}` belongs to `git`, not to `path`", odd.key)));
                        }
                        if path.is_empty() || path.contains(['\0', '\n']) {
                            return Err(Mistake::at(e.line, "the path is empty"));
                        }
                        Source::Path(path.to_owned())
                    }
                    (None, Some(git)) => {
                        let address = Address::parse(git).map_err(|m| Mistake::at(e.line, m))?;
                        let commit = get("commit")?.ok_or_else(|| Mistake::at(e.line, format!("`{0}` has no `commit`: `dream update {0}` writes the newest one", e.key)))?;
                        let commit = Commit::parse(commit).ok_or_else(|| Mistake::at(e.line, format!("`{commit}` is no commit: write all 40 digits of it, as `git rev-parse` prints them")))?;
                        let folder = get("folder")?.unwrap_or("");
                        let folder = plain_folder(folder).ok_or_else(|| Mistake::at(e.line, format!("`{folder}` is no folder inside of the repository")))?;
                        Source::Git { address, commit, folder }
                    }
                    (Some(_), Some(_)) => return Err(Mistake::at(e.line, format!("`{}` has `path` and `git`: only one says where it is", e.key))),
                    (None, None) => return Err(Mistake::at(e.line, format!("`{}` does not say where it is; {forms}", e.key))),
                }
            }
            _ => return Err(Mistake::at(e.line, format!("`{}` does not say where it is; {forms}", e.key))),
        };
        Ok(Dependency { name: e.key.clone(), source, line: e.line })
    }
    pub fn render(&self) -> String {
        format!("{} = {}", self.name, self.source.render())
    }
}

impl Source {
    pub fn render(&self) -> String {
        match self {
            Source::Official(v) => quoted(&v.to_string()),
            Source::Path(p) => format!("{{ path = {} }}", quoted(p)),
            Source::Git { address, commit, folder } if folder.is_empty() => format!("{{ git = {}, commit = \"{commit}\" }}", quoted(address.as_str())),
            Source::Git { address, commit, folder } => format!("{{ git = {}, commit = \"{commit}\", folder = {} }}", quoted(address.as_str()), quoted(folder)),
        }
    }
    pub fn is_same_place(&self, other: &Source) -> bool {
        match (self, other) {
            (Source::Official(_), Source::Official(_)) => true,
            (Source::Path(a), Source::Path(b)) => a == b,
            (Source::Git { address: a, folder: f, .. }, Source::Git { address: b, folder: g, .. }) => a == b && f == g,
            _ => false,
        }
    }
}
impl fmt::Display for Source {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Source::Official(v) => write!(f, "the compiler, version {v}"),
            Source::Path(p) => write!(f, "{p}"),
            Source::Git { address, commit, folder } if folder.is_empty() => write!(f, "{address} at {}", commit.short()),
            Source::Git { address, commit, folder } => write!(f, "{address}, folder {folder}, at {}", commit.short()),
        }
    }
}

impl Default for Manifest {
    fn default() -> Manifest {
        Manifest { name: None, version: None, public: vec![], is_experimental: false, gives_back: GivesBack::default(), dependencies: vec![], workspace: None, target: None, systems: Systems::default() }
    }
}

impl Manifest {
    pub fn parse(source: &str) -> Result<Manifest, Mistake> {
        let mut m = Manifest::default();
        for section in toml::parse(source)? {
            match (&section.name[..], section.repeats) {
                ("", _) => {
                    if let Some(e) = section.entries.first() {
                        return Err(Mistake::at(e.line, format!("`{}` stands above every section: `name` and `version` belong below `[package]`, packages below `[dependencies]`", e.key)));
                    }
                }
                ("package", false) => m.describe(&section.entries)?,
                ("dependencies", false) => m.dependencies = section.entries.iter().map(Dependency::parse).collect::<Result<_, _>>()?,
                ("workspace", false) => m.workspace = Some(Folders::parse(&section.entries)?),
                ("program", false) => {
                    for e in &section.entries {
                        match &e.key[..] {
                            "target" => m.target = Some(text(e)?.to_owned()),
                            other if OF_PROGRAM.contains(&other) => _ = m.systems.put(other, text(e)?).and_then(|_| m.systems.check()).map_err(|m| Mistake::at(e.line, m))?,
                            other => return Err(unknown(other, e.line, OF_PROGRAM, "`[program]`")),
                        }
                    }
                }
                ("from_std", false) => {
                    for e in &section.entries {
                        let to = text(e)?;
                        if !m.public.iter().any(|p| p == to) {
                            return Err(Mistake::at(e.line, format!("`std.{}` became `{to}`, which is no public module of this package", e.key)));
                        }
                    }
                }
                (other, _) => return Err(unknown(other, section.line, SECTIONS, DESCRIPTION)),
            }
        }
        for (i, d) in m.dependencies.iter().enumerate() {
            if Some(&d.name) == m.name.as_ref() {
                return Err(Mistake::at(d.line, format!("`{}` cannot depend on itself", d.name)));
            }
            if let Some(other) = m.dependencies[..i].iter().find(|o| name::look_alike(&o.name, &d.name)) {
                return Err(Mistake::at(d.line, format!("`{}` and `{}` look alike: a program cannot have both", other.name, d.name)));
            }
        }
        Ok(m)
    }
    fn describe(&mut self, entries: &[Entry]) -> Result<(), Mistake> {
        for e in entries {
            match &e.key[..] {
                "name" => {
                    name::check(text(e)?).map_err(|m| Mistake::at(e.line, m))?;
                    self.name = Some(text(e)?.to_owned());
                }
                "version" => self.version = Some(Version::parse(text(e)?).ok_or_else(|| Mistake::at(e.line, "a version is three numbers, as in `version = \"1.2.3\"`"))?),
                "public" => {
                    let Value::List(all) = &e.value else { return Err(Mistake::at(e.line, "`public` lists modules: `public = [\"web\", \"web.routes\"]`")) };
                    for (line, v) in all {
                        match v {
                            Value::Text(t) if name::check_module(t) => self.public.push(t.clone()),
                            _ => return Err(Mistake::at(*line, "`public` lists modules by their names, as in `\"web.routes\"`")),
                        }
                    }
                }
                "experimental" => {
                    let Value::Flag(is_so) = e.value else { return Err(Mistake::at(e.line, "`experimental` is `true` or `false`")) };
                    self.is_experimental = is_so;
                }
                "gives_back" => {
                    let Value::Flag(flag) = e.value else { return Err(Mistake::at(e.line, "`gives_back = false` says that the trusted modules of the package free everything by hand, also in functions without raw pointers, and `gives_back = true` that functions without raw pointers own what they hold and that no address of memory stays behind in a number")) };
                    self.gives_back = if flag { GivesBack::All } else { GivesBack::Nothing };
                }
                other => return Err(unknown(other, e.line, OF_PACKAGE, "`[package]`")),
            }
        }
        let of = |key: &str| entries.iter().find(|e| e.key == key).map_or(1, |e| e.line);
        match &self.name {
            None if !self.public.is_empty() => return Err(Mistake::at(of("public"), "a package with public modules needs a `name`")),
            None => {}
            Some(name) => {
                if self.public.is_empty() {
                    self.public.push(name.clone());
                }
                if let Some(odd) = self.public.iter().find(|m| *m != name && !m.strip_prefix(&name[..]).is_some_and(|rest| rest.starts_with('.'))) {
                    return Err(Mistake::at(of("public"), format!("`{odd}` does not belong to `{name}`: its modules are `{name}` and those below it, such as `{name}.{odd}`")));
                }
                self.public.sort();
                self.public.dedup();
            }
        }
        Ok(())
    }
    pub fn read(folder: &Path) -> Result<Option<Manifest>, String> {
        let file = folder.join(DESCRIPTION);
        match std::fs::read_to_string(file.located()) {
            Ok(t) => Manifest::parse(&t).map(Some).map_err(|m| m.within(&file)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("cannot read {}: {e}", file.display())),
        }
    }
    pub fn is_program(&self) -> bool {
        self.name.is_none()
    }
}

pub fn with_dependency(source: &str, d: &Dependency) -> Result<String, Mistake> {
    let sections = toml::parse(source)?;
    let mut lines: Vec<&str> = source.lines().collect();
    let line = d.render();
    match sections.iter().find(|s| s.name == "dependencies") {
        Some(s) => match s.entries.iter().find(|e| e.key == d.name) {
            Some(e) => _ = lines.splice(e.line - 1..e.last_line, [&line[..]]),
            None => {
                let after = s.entries.iter().rfind(|e| e.key < d.name).map_or(s.line, |e| e.last_line);
                lines.insert(after, &line);
            }
        },
        None => {
            if !lines.is_empty() {
                lines.push("");
            }
            lines.extend(["[dependencies]", &line]);
        }
    }
    Ok(lines.join("\n") + "\n")
}

pub fn without_dependency(source: &str, name: &str) -> Result<Option<String>, Mistake> {
    let sections = toml::parse(source)?;
    let found = sections.iter().filter(|s| s.name == "dependencies").flat_map(|s| &s.entries).find(|e| e.key == name);
    Ok(found.map(|e| {
        let mut lines: Vec<&str> = source.lines().collect();
        lines.drain(e.line - 1..e.last_line);
        lines.join("\n") + "\n"
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    const COMMIT: &str = "0123456789012345678901234567890123456789";

    #[test]
    fn a_description_says_name_version_modules_and_packages() {
        let text = format!("[package]\nname = \"web\"\nversion = \"1.4.0\"\npublic = [\"web.routes\", \"web\"]\n\n[dependencies]\nactor = \"1.0.0\"\nhtml = {{ git = \"https://example.com/html\", commit = \"{COMMIT}\", folder = \"packages/html\" }}\njson = {{ path = \"../json\" }}\n");
        let m = Manifest::parse(&text).unwrap();
        assert_eq!((m.name.as_deref(), m.version, &m.public[..]), (Some("web"), Some(Version::new(1, 4, 0)), &["web".to_owned(), "web.routes".into()][..]));
        assert!(matches!(&m.dependencies[1].source, Source::Git { folder, .. } if folder == "packages/html"));
        for d in &m.dependencies {
            assert_eq!(with_dependency(&without_dependency(&text, &d.name).unwrap().unwrap(), d).unwrap(), text);
            assert_eq!(with_dependency(&text, d).unwrap(), text);
        }
        let plain = Manifest::parse("[package]\nname = \"web\"\n").unwrap();
        assert!(plain.public == ["web"] && plain.gives_back == GivesBack::WhatNoPointerSaw);
        for (text, is_said) in [("true", GivesBack::All), ("false", GivesBack::Nothing)] {
            assert_eq!(Manifest::parse(&format!("[package]\nname = \"web\"\ngives_back = {text}\n")).unwrap().gives_back, is_said);
        }
        assert_eq!(with_dependency("", &m.dependencies[0]).unwrap(), "[dependencies]\nactor = \"1.0.0\"\n");
    }

    #[test]
    fn a_workspace_holds_folders() {
        let of = |text: &str| Manifest::parse(text).unwrap().workspace.unwrap();
        let some = of("[workspace]\nmembers = [\"packages/*\", \"apps\", \"tools/x\"]\n");
        assert!(["", "packages/a", "apps", "apps/a/b", "tools/x"].iter().all(|f| some.holds(f)));
        assert!(["tools", "tools/y", "application", "apps/.git", "apps/target/x"].iter().all(|f| !some.holds(f)));
        let all = of("[workspace]\n");
        assert!(all.holds("a/b") && !all.holds("a/.dream") && !all.holds("node_modules/x"));
        assert_eq!(Manifest::parse("[program]\ntarget = \"wasm32-web\"").unwrap().target.as_deref(), Some("wasm32-web"));
    }

    #[test]
    fn mistakes_say_what_to_write() {
        for (text, line, says) in [
            ("name = \"a\"", 1, "below `[package]`"),
            ("[package]\nnaem = \"a\"", 2, "did you mean `name`"),
            ("[package]\nname = \"std\"", 2, "has a meaning"),
            ("[package]\nname = \"Web\"", 2, "small letters"),
            ("[package]\nversion = \"1.2\"", 2, "three numbers"),
            ("[package]\nname = \"web\"\npublic = [\"routes\"]", 3, "`web.routes`"),
            ("[package]\npublic = [\"web\"]", 2, "needs a `name`"),
            ("[package]\nname = \"web\"\nexperimental = \"yes\"", 3, "`true` or `false`"),
            ("[package]\nname = \"web\"\n[dependencies]\nweb = { path = \".\" }", 4, "itself"),
            ("[dependencys]", 1, "did you mean `dependencies`"),
            ("[package]\nname = \"web\"\ngives_back = \"yes\"", 3, "`gives_back = false`"),
            ("[workspaces]", 1, "did you mean `workspace`"),
            ("[workspace]\nmember = [\"a\"]", 2, "did you mean `members`"),
            ("[workspace]\nmembers = \"a\"", 2, "lists folders"),
            ("[workspace]\nmembers = [\"../a\"]", 2, "no folder below"),
            ("[workspace]\nmembers = [\"a/*/b\"]", 2, "no folder below"),
            ("[program]\ntargets = \"wasm32-web\"", 2, "did you mean `target`"),
            ("[program]\nmacos-sdk = \"26.0\"", 2, "did you mean `macos_sdk`"),
            ("[program]\nmacos_sdk = 26", 2, "must stand in quotes"),
            ("[program]\nmacos_sdk = \"26\"", 2, "`macos_sdk = \"26.0\"`"),
            ("[program]\nmacos_sdk = \"260.0\"", 2, "two numbers"),
            ("[program]\nmacos_sdk = \"13.3\"", 2, "SDK of macOS 14.0 or a newer one"),
            ("[program]\nmacos_oldest = \"13.0\"", 2, "has since 14.4"),
            ("[program]\nios_oldest = \"16.0\"", 2, "has since 17.4"),
            ("[program]\nios_sdk = \"18.0\"\nios_oldest = \"18.1\"", 3, "is newer than `ios_sdk = \"18.0\"`"),
            ("[dependencies]\njson = \"^1.0\"", 2, "exact version"),
            ("[dependencies]\njson = { version = \"1\" }", 2, "exact commit"),
            ("[dependencies]\njson = { git = \"https://a.b/c\" }", 2, "`dream update json`"),
            ("[dependencies]\njson = { git = \"https://a.b/c\", commit = \"main\" }", 2, "40 digits"),
            ("[dependencies]\njson = { path = \"x\", commit = \"main\" }", 2, "belongs to `git`"),
            ("[dependencies]\njson = {}", 2, "where it is"),
            ("[package]\nname = \"web\"\n[from_std]\nweb = \"net\"", 4, "no public module"),
            ("[dependencies]\njson = { path = \"a\" }\njs0n = { path = \"b\" }", 3, "look alike"),
        ] {
            let e = Manifest::parse(text).unwrap_err();
            assert!(e.line == line && e.text.contains(says), "{text:?}: {e}");
        }
        for folder in ["../x", "/x", "a/../../b", "-x", ".git", "a/.GIT/b", "a:b"] {
            let text = format!("[dependencies]\njson = {{ git = \"https://a.b/c\", commit = \"{COMMIT}\", folder = \"{folder}\" }}");
            assert!(Manifest::parse(&text).is_err(), "{folder}");
        }
    }
}
