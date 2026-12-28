use dream_base::located::Located;
use crate::manifest::{Dependency, Source};
use crate::toml::{self, Entry, Mistake, Section, Value, quoted};
use crate::{LOCK, Version, name};
use dream_base::content::{digest_of, hex};
use dream_base::sha256::Digest;
use std::collections::BTreeSet;
use std::path::Path;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Locked {
    pub name: String,
    pub version: Version,
    pub source: Source,
    pub content: Option<Digest>,
    pub accepted: BTreeSet<String>,
    pub uses: Vec<(String, Source)>,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Lock {
    pub packages: Vec<Locked>,
    pub replaced: Vec<Locked>,
}

fn text<'e>(s: &'e Section, key: &str) -> Result<&'e str, Mistake> {
    match s.entries.iter().find(|e| e.key == key) {
        Some(Entry { value: Value::Text(t), .. }) => Ok(t),
        _ => Err(Mistake::at(s.line, format!("this entry has no `{key}`"))),
    }
}

impl Lock {
    pub fn parse(source: &str) -> Result<Lock, Mistake> {
        let mut lock = Lock::default();
        for s in toml::parse(source)?.into_iter().filter(|s| !(s.name.is_empty() && s.entries.is_empty())) {
            if !s.repeats || !matches!(&s.name[..], "package" | "replaced") {
                return Err(Mistake::at(s.line, "only `[[package]]` and `[[replaced]]` stand in this file"));
            }
            let name = text(&s, "name")?.to_owned();
            name::check(&name).map_err(|m| Mistake::at(s.line, m))?;
            let version = Version::parse(text(&s, "version")?).ok_or_else(|| Mistake::at(s.line, "its `version` is not three numbers"))?;
            let from = s.entries.iter().find(|e| e.key == "from").ok_or_else(|| Mistake::at(s.line, "this entry has no `from`"))?;
            let source = Dependency::parse(&Entry { key: name.clone(), ..from.clone() })?.source;
            let content = match s.entries.iter().any(|e| e.key == "content") {
                true => Some(digest_of(text(&s, "content")?).ok_or_else(|| Mistake::at(s.line, "its `content` is no digest"))?),
                false => None,
            };
            if content.is_none() && matches!(source, Source::Git { .. }) || content.is_some() && matches!(source, Source::Path(_)) {
                return Err(Mistake::at(s.line, "a package from `git` has a `content`, one with a `path` has none"));
            }
            let content = content.filter(|_| matches!(source, Source::Git { .. }));
            let mut accepted = BTreeSet::new();
            if let Some(Entry { value, line, .. }) = s.entries.iter().find(|e| e.key == "accepted") {
                let Value::List(all) = value else { return Err(Mistake::at(*line, "`accepted` is a list of texts")) };
                for (line, v) in all {
                    let Value::Text(t) = v else { return Err(Mistake::at(*line, "`accepted` is a list of texts")) };
                    accepted.insert(t.clone());
                }
            }
            let mut uses = vec![];
            if let Some(Entry { value, line, .. }) = s.entries.iter().find(|e| e.key == "uses") {
                let Value::Table(all) = value else { return Err(Mistake::at(*line, "`uses` names packages and where they are")) };
                for e in all {
                    let d = Dependency::parse(&Entry { line: *line, ..e.clone() })?;
                    uses.push((d.name, d.source));
                }
            }
            if matches!(source, Source::Official(_)) {
                accepted.clear();
            }
            let list = if s.name == "package" { &mut lock.packages } else { &mut lock.replaced };
            list.push(Locked { name, version, source, content, accepted, uses });
        }
        Ok(lock)
    }
    pub fn render(&self) -> String {
        let mut out = String::new();
        let all = self.packages.iter().map(|p| ("package", p)).chain(self.replaced.iter().map(|p| ("replaced", p)));
        for (kind, p) in all {
            if !out.is_empty() {
                out.push('\n');
            }
            out += &format!("[[{kind}]]\nname = \"{}\"\nversion = \"{}\"\nfrom = {}\n", p.name, p.version, p.source.render());
            if let Some(c) = &p.content {
                out += &format!("content = \"{}\"\n", hex(c));
            }
            if !p.uses.is_empty() {
                out += &format!("uses = {{ {} }}\n", p.uses.iter().map(|(name, from)| format!("{name} = {}", from.render())).collect::<Vec<_>>().join(", "));
            }
            if !p.accepted.is_empty() {
                let lines: String = p.accepted.iter().map(|a| format!("    {},\n", quoted(a))).collect();
                out += &format!("accepted = [\n{lines}]\n");
            }
        }
        out
    }
    pub fn read(folder: &Path) -> Result<Lock, String> {
        let file = folder.join(LOCK);
        match std::fs::read_to_string(file.located()) {
            Ok(t) => Lock::parse(&t).map_err(|m| format!("{}; `dream update` writes the file anew after it was deleted", m.within(&file))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Lock::default()),
            Err(e) => Err(format!("cannot read {}: {e}", file.display())),
        }
    }
    pub fn held(&self, name: &str, source: &Source) -> Option<&Locked> {
        self.packages.iter().chain(&self.replaced).find(|p| p.name == name && p.source == *source)
    }
    pub fn accepted(&self, name: &str, version: Version, source: &Source) -> BTreeSet<String> {
        let mine = |p: &&Locked| p.name == name && p.source.is_same_place(source);
        let of_line = self.packages.iter().filter(mine).find(|p| p.version.line() == version.line());
        of_line.or_else(|| self.packages.iter().filter(mine).max_by_key(|p| p.version)).map_or(BTreeSet::new(), |p| p.accepted.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::git::{Address, Commit};

    #[test]
    fn what_is_written_is_read_again() {
        let git = |commit: &str| Source::Git { address: Address::parse("https://a.b/json").unwrap(), commit: Commit::parse(&commit.repeat(40)).unwrap(), folder: "x/y".into() };
        let entry = |name: &str, source: Source, content| Locked { name: name.into(), version: Version::new(1, 2, 3), source, content, accepted: ["assume json.raw.f: \"x\" \\ y".to_owned(), "trusted json.raw".into()].into(), uses: vec![] };
        let lock = Lock {
            packages: vec![Locked { uses: vec![("html".into(), git("a")), ("tls".into(), Source::Official(Version::new(0, 1, 0)))], ..entry("json", git("a"), Some([7; 32])) }, Locked { accepted: BTreeSet::new(), ..entry("web", Source::Path("../web".into()), None) }, Locked { accepted: BTreeSet::new(), ..entry("actor", Source::Official(Version::new(1, 2, 3)), None) }],
            replaced: vec![entry("json", git("b"), Some([8; 32]))],
        };
        assert_eq!(Lock::parse(&lock.render()).unwrap(), lock);
        assert_eq!(Lock::parse("").unwrap(), Lock::default());
        assert_eq!(lock.held("json", &git("b")).unwrap().content, Some([8; 32]));
        assert!(lock.held("json", &git("c")).is_none());
        assert_eq!(lock.accepted("json", Version::new(1, 9, 0), &git("c")).len(), 2);
        assert!(lock.accepted("json", Version::new(1, 2, 3), &Source::Path("json".into())).is_empty());
        for (wrong, says) in [("a = \"b\"", "only"), ("[[package]]\nname = \"a\"", "version"), (&format!("[[package]]\nname = \"a\"\nversion = \"1.0.0\"\nfrom = {{ git = \"https://a.b/c\", commit = \"{}\" }}\n", "0".repeat(40)), "content"), ("[[package]]\nname = \"../a\"\nversion = \"1.0.0\"", "no name")] {
            assert!(Lock::parse(wrong).unwrap_err().text.contains(says), "{wrong}");
        }
    }
}
