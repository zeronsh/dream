use crate::fetch::Fetcher;
use crate::git::Address;
use crate::manifest::plain_folder;
use crate::version::Line;
use crate::workspace::{Descriptions, Workspace, root_around};
use crate::{Content, DESCRIPTION, Lock, Locked, Manifest, Source, Version, name};
use dream_base::package::Stamp;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Component, Path};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ask {
    pub by: String,
    pub source: Source,
}

#[derive(Clone, Debug)]
pub struct Chosen {
    pub name: String,
    pub global: String,
    pub version: Version,
    pub source: Source,
    pub content: Content,
    pub manifest: Manifest,
    pub uses: Vec<(String, usize)>,
    pub of_workspace: Vec<String>,
    pub accepted: BTreeSet<String>,
}

#[derive(Debug, Default)]
pub struct Graph {
    pub packages: Vec<Chosen>,
    pub uses: Vec<(String, usize)>,
    pub stamps: Vec<Stamp>,
}

struct Node {
    version: Version,
    content: Content,
    manifest: Manifest,
    asks: Vec<(String, Source)>,
    asked: Vec<Ask>,
    of_workspace: Vec<String>,
    derived: Vec<(String, Source)>,
    stamps: Vec<Stamp>,
}

type Key = (String, Source);

pub const PROGRAM: &str = "this program";

fn joined(base: &str, path: &str) -> String {
    let mut parts: Vec<&str> = vec![];
    let is_whole = path.starts_with('/');
    let base = if is_whole { "" } else { base };
    for part in base.split('/').chain(path.split('/')).filter(|p| !p.is_empty() && *p != ".") {
        if part == ".." && parts.last().is_some_and(|p| *p != "..") {
            parts.pop();
        } else if part != ".." || !(is_whole || base.starts_with('/')) {
            parts.push(part);
        }
    }
    let whole = if is_whole || base.starts_with('/') { "/" } else { "" };
    let text = format!("{whole}{}", parts.join("/"));
    if text.is_empty() { ".".into() } else { text }
}

fn seen_from(asker: Option<&Source>, name: &str, source: &Source) -> Result<Source, String> {
    let Source::Path(path) = source else { return Ok(source.clone()) };
    match asker {
        None => Ok(Source::Path(joined("", path))),
        Some(Source::Path(base)) => Ok(Source::Path(joined(base, path))),
        Some(Source::Official(_)) => Err(format!("a package that comes with the compiler names `{name}` by a path")),
        Some(Source::Git { address, commit, folder }) => {
            let inside = !Path::new(path).components().any(|c| matches!(c, Component::RootDir | Component::Prefix(_)));
            let folder = plain_folder(&joined(folder, path)).filter(|_| inside).ok_or_else(|| format!("its `{name}` lies at `{path}`, outside of its repository: a package from git reaches only its own repository by a path"))?;
            Ok(Source::Git { address: address.clone(), commit: commit.clone(), folder })
        }
    }
}

fn who(asks: &[Ask]) -> String {
    asks.iter().map(|a| format!("\n  {} asks for {}", a.by, a.source)).collect()
}

pub struct Resolver<'a> {
    pub root: &'a Path,
    pub manifest: &'a Manifest,
    pub lock: &'a Lock,
    pub fetcher: &'a Fetcher,
    pub ours: &'a BTreeSet<String>,
}

impl Resolver<'_> {
    fn derived(&self, name: &str, source: &Source, content: &Content, manifest: &Manifest, stamps: &mut Vec<Stamp>) -> Result<Vec<(String, Source)>, String> {
        let is_open = |n: &String| n != name && !manifest.dependencies.iter().any(|d| d.name == *n);
        Ok(match source {
            Source::Official(_) => {
                let of_compiler = |n: String| self.fetcher.official.iter().find(|o| o.name == n).map(|o| (n, Source::Official(o.version())));
                self.fetcher.official(name)?.used().into_iter().filter(is_open).filter_map(of_compiler).collect()
            }
            Source::Git { address, commit, folder } => {
                if let Some(held) = self.lock.held(name, source).filter(|l| l.content.is_some()) {
                    return Ok(held.uses.clone());
                }
                let repository = self.fetcher.repository(address)?;
                if !repository.has(commit) {
                    return Ok(vec![]);
                }
                let read = |(path, bytes): (String, Vec<u8>)| Some((path.strip_suffix(DESCRIPTION)?.trim_end_matches('/').to_owned(), Manifest::parse(std::str::from_utf8(&bytes).ok()?).ok()?));
                let all = Descriptions(repository.descriptions(commit)?.into_iter().filter_map(read).collect());
                if all.0.values().all(|m| m.workspace.is_none()) {
                    return Ok(vec![]);
                }
                let used = content.used(stamps)?.into_iter().filter(is_open).collect();
                all.uses(folder, &used).into_iter().map(|(n, s)| Ok((n.clone(), seen_from(Some(source), &n, &s)?))).collect::<Result<_, String>>()?
            }
            Source::Path(path) => {
                let place = content.folder();
                let Some((root, description, within)) = root_around(&place)? else { return Ok(vec![]) };
                let is_ours = root == self.root || root.as_os_str().is_empty() && self.root == Path::new(".");
                let space = if is_ours { None } else { Some(Workspace::at(root, description.clone(), false)?) };
                let mut all: BTreeMap<String, Manifest> = BTreeMap::from([(String::new(), description), (within.clone(), manifest.clone())]);
                if let Some(s) = &space {
                    stamps.extend(s.stamps.iter().cloned());
                    all.extend(s.packages().map(|p| (p.folder.clone(), p.manifest.clone())));
                }
                let used = content.used(stamps)?.into_iter().filter(is_open).filter(|n| !self.ours.contains(n)).collect();
                Descriptions(all).uses(&within, &used).into_iter().map(|(n, s)| Ok((n.clone(), seen_from(Some(&Source::Path(path.clone())), &n, &s)?))).collect::<Result<_, String>>()?
            }
        })
    }

    fn asks(&self, asker: Option<&Source>, by: &str, manifest: &Manifest) -> Result<Vec<(String, Source)>, String> {
        manifest.dependencies.iter().map(|d| Ok((d.name.clone(), seen_from(asker, &d.name, &d.source).map_err(|m| format!("{by}: {m}"))?))).collect()
    }

    fn node(&self, name: &str, source: &Source, ask: &Ask, place: (usize, usize)) -> Result<Node, String> {
        let because = |m: String| format!("{m}\n  asked for by {}", ask.by);
        let held = self.lock.held(name, source).and_then(|l| l.content);
        let content = self.fetcher.content(name, source, self.root, held, place).map_err(because)?;
        let nothing = || because(format!("there is no {DESCRIPTION} in {source}, so it is no package"));
        let manifest = content.manifest().map_err(because)?.ok_or_else(nothing)?;
        match &manifest.name {
            Some(n) if n == name => {}
            Some(n) => return Err(because(format!("the package at {source} is called `{n}`, not `{name}`"))),
            None => return Err(because(format!("{DESCRIPTION} of {source} has no `[package]` with a `name`, so it is a program and no package"))),
        }
        let version = manifest.version.ok_or_else(|| because(format!("{DESCRIPTION} of `{name}` has no `version`: write `version = \"0.1.0\"` below `[package]`")))?;
        let mut asks = self.asks(Some(source), &format!("{name} {version}"), &manifest)?;
        let mut stamps = vec![content.stamp()];
        let derived = self.derived(name, source, &content, &manifest, &mut stamps).map_err(because)?;
        asks.extend(derived.iter().cloned());
        let of_workspace: Vec<String> = asks.iter().map(|a| a.0.clone()).filter(|n| self.ours.contains(n)).collect();
        asks.retain(|a| !self.ours.contains(&a.0));
        Ok(Node { version, content, manifest, asks, asked: vec![], of_workspace, derived, stamps })
    }

    pub fn run(&self) -> Result<(Graph, Lock), String> {
        let own: Vec<(String, Source)> = self.asks(None, PROGRAM, self.manifest)?.into_iter().filter(|a| !self.ours.contains(&a.0)).collect();
        let mut nodes: BTreeMap<Key, Node> = BTreeMap::new();
        let mut open: VecDeque<(String, Source, Ask)> = own.iter().map(|(n, s)| (n.clone(), s.clone(), Ask { by: PROGRAM.into(), source: s.clone() })).collect();
        while let Some((name, source, ask)) = open.pop_front() {
            let key = (name, source);
            if let Some(n) = nodes.get_mut(&key) {
                if !n.asked.contains(&ask) {
                    n.asked.push(ask);
                }
                continue;
            }
            let mut n = self.node(&key.0, &key.1, &ask, (nodes.len() + 1, nodes.len() + 1 + open.len()))?;
            n.asked.push(ask);
            let by = format!("{} {}", key.0, n.version);
            open.extend(n.asks.iter().map(|(m, s)| (m.clone(), s.clone(), Ask { by: by.clone(), source: s.clone() })));
            nodes.insert(key, n);
        }
        self.look_alikes(&nodes)?;
        let mut best: BTreeMap<(String, Line), Key> = BTreeMap::new();
        let mut groups: BTreeMap<(String, Line), Vec<&Key>> = BTreeMap::new();
        for (key, n) in &nodes {
            groups.entry((key.0.clone(), n.version.line())).or_default().push(key);
        }
        for (group, keys) in groups {
            best.insert(group, self.best(&nodes, &keys, &own)?);
        }
        self.choose(nodes, &own, &best)
    }

    fn look_alikes(&self, nodes: &BTreeMap<Key, Node>) -> Result<(), String> {
        let names: BTreeSet<&str> = nodes.keys().map(|k| &k.0[..]).collect();
        let asked = |name: &str| nodes.iter().filter(|(k, _)| k.0 == name).flat_map(|(_, n)| &n.asked).cloned().collect::<Vec<_>>();
        for (i, a) in names.iter().enumerate() {
            if let Some(b) = names.iter().skip(i + 1).find(|b| name::look_alike(a, b)) {
                return Err(format!("`{a}` and `{b}` look alike: a program cannot have both, since one is taken for the other{}{}", who(&asked(a)), who(&asked(b))));
            }
        }
        Ok(())
    }

    fn best(&self, nodes: &BTreeMap<Key, Node>, keys: &[&Key], own: &[(String, Source)]) -> Result<Key, String> {
        let name = &keys[0].0;
        let asks = || keys.iter().flat_map(|k| nodes[*k].asked.iter().cloned()).collect::<Vec<_>>();
        let of_root = keys.iter().copied().find(|k| own.iter().any(|(n, s)| n == &k.0 && *s == k.1));
        let place = of_root.unwrap_or(keys[0]);
        if of_root.is_none() && keys.iter().any(|k| !k.1.is_same_place(&place.1)) {
            return Err(format!("two different packages are called `{name}`, and a program has one of a name; add the one you want to {DESCRIPTION} of the program, and all use it{}", who(&asks())));
        }
        let highest = keys.iter().map(|k| nodes[*k].version).max().unwrap();
        let here: Vec<&Key> = keys.iter().copied().filter(|k| k.1.is_same_place(&place.1)).collect();
        let top = here.iter().map(|k| nodes[*k].version).max().unwrap();
        if top < highest || of_root.is_some_and(|k| nodes[k].version < highest) {
            let mine = of_root.map_or(top, |k| nodes[k].version);
            return Err(format!("this program takes `{name}` {mine}, but {highest} is needed: `dream update {name}`, or name a commit with {highest} in {DESCRIPTION}{}", who(&asks())));
        }
        let tops: Vec<&Key> = here.into_iter().filter(|k| nodes[*k].version == top).collect();
        if of_root.is_none() && tops.iter().any(|k| nodes[*k].content.digest() != nodes[tops[0]].content.digest()) {
            return Err(format!("`{name}` {top} exists with two contents, but a version stands for one; add the one you want to {DESCRIPTION} of the program{}", who(&asks())));
        }
        Ok(of_root.unwrap_or(tops[0]).clone())
    }

    fn choose(&self, mut nodes: BTreeMap<Key, Node>, own: &[(String, Source)], best: &BTreeMap<(String, Line), Key>) -> Result<(Graph, Lock), String> {
        let of = |nodes: &BTreeMap<Key, Node>, ask: &(String, Source)| best[&(ask.0.clone(), nodes[&(ask.0.clone(), ask.1.clone())].version.line())].clone();
        let mut chosen: BTreeSet<Key> = BTreeSet::new();
        let mut open: Vec<Key> = own.iter().map(|a| of(&nodes, a)).collect();
        while let Some(k) = open.pop() {
            if chosen.insert(k.clone()) {
                open.extend(nodes[&k].asks.iter().map(|a| of(&nodes, a)));
            }
        }
        let mut order: Vec<Key> = chosen.iter().cloned().collect();
        order.sort_by(|a, b| (&a.0, nodes[a].version).cmp(&(&b.0, nodes[b].version)));
        let index: BTreeMap<Key, usize> = order.iter().cloned().zip(0..).collect();
        let uses = |asks: &[(String, Source)]| -> Vec<(String, usize)> { asks.iter().map(|a| (a.0.clone(), index[&of(&nodes, a)])).collect() };
        let own_uses = uses(own);
        let edges: Vec<Vec<(String, usize)>> = order.iter().map(|k| uses(&nodes[k].asks)).collect();
        if let Some(circle) = circle(&edges) {
            let names: Vec<String> = circle.iter().map(|i| format!("{} {}", order[*i].0, nodes[&order[*i]].version)).collect();
            return Err(format!("these packages depend on each other in a circle: {}", names.join(" -> ")));
        }
        let plain = |i: usize| {
            let twins: Vec<usize> = (0..order.len()).filter(|j| order[*j].0 == order[i].0).collect();
            let first = twins.iter().find(|j| own_uses.iter().any(|u| u.1 == **j)).or(twins.last()).unwrap();
            *first == i
        };
        let is_plain: Vec<bool> = (0..order.len()).map(plain).collect();
        let mut stamps = vec![];
        let mut lock = Lock::default();
        let mut packages = vec![];
        let written = |source: &Source, derived: Vec<(String, Source)>| if matches!(source, Source::Git { .. }) { derived } else { vec![] };
        for ((key, uses), is_plain) in order.into_iter().zip(edges).zip(is_plain) {
            let n = nodes.remove(&key).unwrap();
            stamps.extend(n.stamps);
            let accepted = self.lock.accepted(&key.0, n.version, &key.1);
            lock.packages.push(Locked { name: key.0.clone(), version: n.version, source: key.1.clone(), content: n.content.digest().filter(|_| matches!(key.1, Source::Git { .. })), accepted: accepted.clone(), uses: written(&key.1, n.derived) });
            let global = if is_plain { key.0.clone() } else { n.version.line().in_name(&key.0) };
            packages.push(Chosen { name: key.0, global, version: n.version, source: key.1, content: n.content, manifest: n.manifest, uses, of_workspace: n.of_workspace, accepted });
        }
        for (key, n) in nodes {
            stamps.extend(n.stamps);
            lock.replaced.push(Locked { name: key.0, version: n.version, content: n.content.digest().filter(|_| matches!(key.1, Source::Git { .. })), uses: written(&key.1, n.derived), source: key.1, accepted: BTreeSet::new() });
        }
        Ok((Graph { packages, uses: own_uses, stamps }, lock))
    }
}

pub fn circle(edges: &[Vec<(String, usize)>]) -> Option<Vec<usize>> {
    let mut done = vec![false; edges.len()];
    for start in 0..edges.len() {
        let mut path: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some((at, next)) = path.last_mut() {
            let at = *at;
            if done[at] {
                path.pop();
                continue;
            }
            match edges[at].get(*next) {
                None => {
                    done[at] = true;
                    path.pop();
                }
                Some((_, to)) => {
                    *next += 1;
                    if let Some(i) = path.iter().position(|p| p.0 == *to) {
                        return Some(path[i..].iter().map(|p| p.0).chain([*to]).collect());
                    }
                    path.push((*to, 0));
                }
            }
        }
    }
    None
}

impl Chosen {
    pub fn address(&self) -> Option<&Address> {
        if let Source::Git { address, .. } = &self.source { Some(address) } else { None }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_are_joined_by_their_text() {
        for (base, path, whole) in [("", "../json", "../json"), ("../a", "../b", "../b"), ("../a", "b", "../a/b"), ("..", "..", "../.."), ("/x/a", "../b", "/x/b"), ("../a", "/x/./b/", "/x/b"), ("a", "..", "."), ("/", "../..", "/")] {
            assert_eq!(joined(base, path), whole, "{base} {path}");
        }
    }

    #[test]
    fn circles_are_found() {
        let to = |all: &[usize]| all.iter().map(|i| (String::new(), *i)).collect::<Vec<_>>();
        assert_eq!(circle(&[to(&[1, 2]), to(&[2]), to(&[])]), None);
        assert_eq!(circle(&[to(&[1]), to(&[2]), to(&[1])]), Some(vec![1, 2, 1]));
    }
}
