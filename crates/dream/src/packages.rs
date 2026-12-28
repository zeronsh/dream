use dream_base::located::Located;
use crate::library::cache_directory;
use dream_base::package::{Package, Stamp};
use crate::analysis::Texts;
use crate::space::Merged;
use dream_base::packages::{Alone, GivesBack, Known, Member, Packages, global_of_program};
use dream_package::fetch::Fetcher;
use dream_package::official::Official;
use dream_package::resolve::Resolver;
use dream_package::{Chosen, Content, DESCRIPTION, Graph, LOCK, Lock, Manifest, Source, Workspace};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

include!(concat!(env!("OUT_DIR"), "/official.rs"));

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Access {
    #[default]
    Look,
    Build,
    Locked,
}

pub fn fetcher(access: Access) -> Fetcher {
    Fetcher { place: cache_directory().unwrap_or_else(|| PathBuf::from(".dream")), may_ask: access == Access::Build, official: OFFICIAL }
}

pub fn root_of(folder: &Path) -> &Path {
    if folder.as_os_str().is_empty() { Path::new(".") } else { folder }
}

pub fn write_lock(folder: &Path, lock: &Lock) -> Result<(), String> {
    let place = folder.join(LOCK);
    let text = lock.render();
    let before = std::fs::read_to_string(place.located()).ok();
    if before.as_deref().unwrap_or("") == text {
        return Ok(());
    }
    if text.is_empty() {
        return std::fs::remove_file(place.located()).map_err(|e| format!("cannot delete {}: {e}", place.display()));
    }
    crate::format::write_whole(&place, &text)
}

pub fn resolve(folder: &Path, manifest: &Manifest, access: Access) -> Result<(Graph, Lock), String> {
    let ours = match &manifest.workspace {
        Some(_) => Workspace::at(folder.to_owned(), manifest.clone(), false)?.packages().map(|p| p.name.clone()).collect(),
        None => BTreeSet::new(),
    };
    resolve_with(folder, manifest, access, &ours)
}
fn resolve_with(folder: &Path, manifest: &Manifest, access: Access, ours: &BTreeSet<String>) -> Result<(Graph, Lock), String> {
    if manifest.dependencies.iter().all(|d| ours.contains(&d.name)) {
        if access == Access::Build && folder.join(LOCK).located().is_file() {
            write_lock(folder, &Lock::default())?;
        }
        return Ok((Graph::default(), Lock::default()));
    }
    let lock = Lock::read(folder)?;
    let (graph, new) = Resolver { root: root_of(folder), manifest, lock: &lock, fetcher: &fetcher(access), ours }.run()?;
    if new != lock {
        match access {
            Access::Look => {}
            Access::Build => write_lock(folder, &new)?,
            Access::Locked => return Err(format!("{} does not fit to {DESCRIPTION}, and `--locked` does not change it: build once without `--locked`{}", folder.join(LOCK).display(), difference(&lock, &new))),
        }
    }
    Ok((graph, new))
}

fn difference(old: &Lock, new: &Lock) -> String {
    let title = |l: &dream_package::Locked| format!("{} {} from {}", l.name, l.version, l.source);
    let missing = new.packages.iter().filter(|p| !old.packages.contains(p)).map(|p| format!("\n  not in it: {}", title(p)));
    let gone = old.packages.iter().filter(|p| !new.packages.contains(p)).map(|p| format!("\n  no longer used: {}", title(p)));
    missing.chain(gone).collect()
}

fn sources_of(content: &Content) -> &'static str {
    let is_below = match content {
        Content::Folder(f) => f.join("src").located().is_dir(),
        Content::Kept(k) => k.listing.below("src").is_some(),
    };
    if is_below { "src/" } else { "" }
}

fn member(c: Chosen, global: String, uses: Vec<(String, u32)>) -> Member {
    let sources = sources_of(&c.content);
    let files = match c.content {
        Content::Folder(f) => Package::new(&f, std::iter::empty()),
        Content::Kept(k) => Package::of_kept(k),
    };
    Member { name: c.name, global, version: c.version.to_string(), from: c.source.to_string(), files, sources, uses, is_experimental: c.manifest.is_experimental, public: c.manifest.public, accepted: c.accepted.into_iter().collect(), is_vouched_for: matches!(c.source, Source::Official(_)), gives_back: c.manifest.gives_back, is_ours: false, is_chosen: false, program: None }
}

fn with_official(mut packages: Packages) -> Packages {
    packages.official = OFFICIAL.iter().map(|o| Known { name: o.name, moved: o.moved, brings: o.brings }).collect();
    packages
}

pub fn open(folder: &Path, modules_root: &Path, roots: &[String], own: Package, access: Access) -> Result<Packages, String> {
    let roots = if roots.len() == 1 { roots } else { &[] };
    let found = match dream_package::workspace::root_around(folder)? {
        Some((root, manifest, _)) => within(Workspace::at(root, manifest, false)?, folder, modules_root, roots, own, access)?,
        None => found(folder, modules_root, roots, own, access)?,
    };
    Ok(with_official(found).begun_by(modules_root, roots))
}

fn is_same_folder(a: &Path, b: &Path) -> bool {
    let whole = |p: &Path| dream_base::system::whole(&Path::new(".").join(p)).ok();
    whole(a).is_some_and(|a| Some(a) == whole(b))
}

struct Shared {
    ours: Vec<Member>,
    fetched: Vec<Member>,
    listed: Vec<(String, u32)>,
    stamps: Vec<Stamp>,
}

fn shared(space: &Workspace, access: Access) -> Result<Shared, String> {
    let names: Vec<&str> = space.packages().map(|p| &p.name[..]).collect();
    let ours: BTreeSet<String> = names.iter().map(|n| n.to_string()).collect();
    let (graph, _) = resolve_with(&space.root, &space.manifest, access, &ours)?;
    let mut stamps = space.stamps.clone();
    stamps.push(Stamp::of(&space.root.join(LOCK)));
    stamps.extend(graph.stamps);
    let count = names.len();
    let number = |name: &str| names.iter().position(|n| *n == name).map(|i| i as u32);
    let listed: Vec<(String, u32)> = names.iter().map(|n| n.to_string()).zip(0..).chain(graph.uses.iter().map(|(n, i)| (n.clone(), (i + count) as u32))).collect();
    let ours = space.packages().map(|p| {
        let folder = space.place(p);
        let sources = if p.file.strip_prefix(&p.folder[..]).unwrap_or(&p.file).trim_start_matches('/').starts_with("src/") { "src/" } else { "" };
        let uses = listed.iter().filter(|u| u.0 != p.name).cloned().collect();
        let version = p.manifest.version.map_or(String::new(), |v| v.to_string());
        Member { name: p.name.clone(), global: p.name.clone(), version, from: if p.folder.is_empty() { ".".into() } else { p.folder.clone() }, files: Package::new(&folder, std::iter::empty()), sources, uses, public: p.manifest.public.clone(), accepted: vec![], is_vouched_for: false, gives_back: p.manifest.gives_back, is_experimental: p.manifest.is_experimental, is_ours: true, is_chosen: false, program: None }
    }).collect();
    let fetched = graph.packages.into_iter().map(|c| {
        let uses = c.uses.iter().map(|(n, i)| (n.clone(), (i + count) as u32)).chain(c.of_workspace.iter().filter_map(|n| Some((n.clone(), number(n)?)))).collect();
        let global = c.global.clone();
        member(c, global, uses)
    }).collect();
    Ok(Shared { ours, fetched, listed, stamps })
}

fn taken(space: &Workspace, modules_root: &Path, stamps: &mut Vec<Stamp>) -> Vec<String> {
    let place = root_of(modules_root);
    let names = dream_base::package::listed(place).unwrap_or_default();
    stamps.push(Stamp::of(place));
    let is_a_part = |folder: &Path| space.parts.iter().any(|p| !p.is_loose() && is_same_folder(&space.place(p), folder));
    let holds_modules = |name: &str| {
        let folder = modules_root.join(name);
        !dream_package::manifest::is_skipped(name) && !is_a_part(&folder) && dream_base::package::modules_below(&folder).next().is_some()
    };
    let own = |n: &String| match n.strip_suffix('/') {
        Some(folder) => Some(folder.to_owned()).filter(|f| space.packages().any(|p| p.name == *f) || space.manifest.dependencies.iter().any(|d| d.name == *f)).filter(|f| holds_modules(f)),
        None => n.strip_suffix(".dream").map(str::to_owned),
    };
    names.iter().filter_map(own).collect()
}

fn within(space: Workspace, folder: &Path, modules_root: &Path, roots: &[String], own: Package, access: Access) -> Result<Packages, String> {
    let Shared { ours, fetched, listed, mut stamps } = shared(&space, access)?;
    let me = space.packages().position(|p| is_same_folder(&space.place(p), folder));
    let name = me.map_or(String::new(), |i| ours[i].name.clone());
    let taken = if me.is_some() { vec![name.clone()] } else { taken(&space, modules_root, &mut stamps) };
    let mut members: Vec<Member> = ours.into_iter().chain(fetched).collect();
    let mut uses: Vec<(String, u32)> = listed.into_iter().filter(|u| !taken.contains(&u.0) || me.is_none() && roots.contains(&u.0)).collect();
    if let Some(me) = me {
        members.remove(me);
        for all in members.iter_mut().map(|m| &mut m.uses).chain([&mut uses]) {
            all.retain(|u| u.1 as usize != me);
            all.iter_mut().filter(|u| u.1 as usize > me).for_each(|u| u.1 -= 1);
        }
    }
    for m in members.iter_mut().filter(|m| taken.contains(&m.global)) {
        m.global = format!("{}@{}", m.name, if m.version.is_empty() { "0" } else { &m.version }).replace('.', ",");
    }
    let gives_back = me.and_then(|me| space.packages().nth(me)).map_or_else(GivesBack::default, |p| p.manifest.gives_back);
    Ok(Packages::new(own, name, members, uses, stamps).giving_back(gives_back))
}

pub fn merged(all: &Merged, access: Access, texts: &Texts) -> Result<Packages, String> {
    let Merged { space, parts } = all;
    let Shared { mut ours, fetched, listed, mut stamps } = shared(space, access)?;
    ours.iter_mut().for_each(|m| m.is_chosen = parts.iter().any(|p| !p.is_program() && p.name == m.name));
    let mut members: Vec<Member> = ours.into_iter().chain(fetched).collect();
    for p in parts.iter().filter(|p| p.is_program()) {
        let file = Path::new(&p.file);
        let sources = file.parent().unwrap_or(Path::new(""));
        let root = file.file_stem().and_then(|s| s.to_str()).unwrap_or("main").to_owned();
        let mut taken = taken(space, &space.root.join(sources), &mut stamps);
        taken.retain(|t| *t != root);
        let uses = listed.iter().filter(|u| !taken.contains(&u.0)).cloned().collect();
        let below = sources.strip_prefix(&p.folder).ok().and_then(|s| s.to_str()).unwrap_or("");
        let open = texts.iter().map(|(p, t)| (p.clone(), t.clone()));
        members.push(Member { name: String::new(), global: global_of_program(&p.id()), version: String::new(), from: p.id(), files: Package::new(&space.place(p), open), sources: if below == "src" { "src/" } else { "" }, uses, public: vec![], accepted: vec![], is_vouched_for: false, is_experimental: false, gives_back: GivesBack::default(), is_ours: true, is_chosen: true, program: Some(Alone { root, taken }) });
    }
    Ok(with_official(Packages::new(Package::new(&space.root, std::iter::empty()), String::new(), members, vec![], stamps)).as_merged())
}

fn found(folder: &Path, modules_root: &Path, roots: &[String], own: Package, access: Access) -> Result<Packages, String> {
    let mut stamps = vec![Stamp::of(&folder.join(DESCRIPTION))];
    let Some(manifest) = Manifest::read(folder)? else {
        return Ok(Packages::new(own, String::new(), vec![], vec![], stamps));
    };
    let name = manifest.name.clone().unwrap_or_default();
    if manifest.dependencies.is_empty() {
        if access == Access::Build && folder.join(LOCK).located().is_file() {
            write_lock(folder, &Lock::default())?;
        }
        return Ok(Packages::new(own, name, vec![], vec![], stamps).giving_back(manifest.gives_back));
    }
    let (graph, _) = resolve(folder, &manifest, access)?;
    stamps.push(Stamp::of(&folder.join(LOCK)));
    let is_direct = |i: usize| graph.uses.iter().any(|u| u.1 == i);
    let mut globals = vec![];
    let spellings = dream_base::package::Spellings::default();
    let mut spelled_otherwise = vec![];
    let mut is_there = |s: &Stamp| s.state.is_some() && spellings.differs_in(modules_root, &s.path).map(|folder| spelled_otherwise.push(folder)).is_none();
    for (i, c) in graph.packages.iter().enumerate() {
        if c.name == name {
            return Err(format!("`{name}` is this package itself, and a package that it uses depends on it: packages cannot depend on each other in a circle"));
        }
        let own_module = Stamp::of(&modules_root.join(&c.name).with_added_extension("dream"));
        let own_folder = Stamp::of(&modules_root.join(&c.name));
        let is_taken = is_there(&own_module) || is_there(&own_folder) && !matches!(&c.content, Content::Folder(f) if dream_base::system::whole(f).ok() == dream_base::system::whole(&own_folder.path).ok());
        let is_root = roots.contains(&c.name);
        if is_direct(i) && is_there(&own_module) && !is_root {
            return Err(format!("{0} and the package `{1}` have the same name, so `use {1}` could mean both: rename the file, and with it the `use {1}` that mean it", own_module.path.display(), c.name));
        }
        stamps.extend([own_module, own_folder]);
        globals.push(if is_taken && (is_root || !is_direct(i)) && !c.global.contains('@') { c.version.line().in_name(&c.name) } else { c.global.clone() });
    }
    stamps.append(&mut spelled_otherwise);
    for c in &graph.packages {
        if let Content::Folder(f) = &c.content {
            stamps.push(Stamp::of(&f.join(DESCRIPTION)));
            stamps.extend(Some(Stamp::of(&f.join("src"))).filter(|s| s.state.is_none()));
        }
    }
    let members = graph.packages.into_iter().zip(globals).map(|(c, g)| {
        let uses = c.uses.iter().map(|(n, i)| (n.clone(), *i as u32)).collect();
        member(c, g, uses)
    }).collect();
    let uses = graph.uses.into_iter().map(|(n, i)| (n, i as u32)).collect();
    Ok(Packages::new(own, name, members, uses, stamps).giving_back(manifest.gives_back))
}

pub fn root_around(file: &Path) -> Option<PathBuf> {
    static OF_FOLDERS: dream_base::known::Known<Option<PathBuf>> = dream_base::known::Known::new();
    let around = |folder: &Path| folder.ancestors().find(|f| f.join(DESCRIPTION).located().is_file()).map(Path::to_owned);
    let folder = file.parent().and_then(|folder| OF_FOLDERS.of(folder, || Ok::<_, std::convert::Infallible>(around(folder))).unwrap_or_default())?;
    root_module(&folder).ok()?.filter(|root| root.parent().is_some_and(|sources| file.starts_with(sources)))
}

pub fn root_module(folder: &Path) -> Result<Option<PathBuf>, String> {
    let Some(name) = Manifest::read(folder)?.and_then(|m| m.name) else { return Ok(None) };
    let sources = if folder.join("src").located().is_dir() { folder.join("src") } else { folder.to_owned() };
    let root = sources.join(&name).with_extension("dream");
    if dream_base::package::Spellings::default().has_file(&sources, &root) {
        return Ok(Some(root));
    }
    let instead = if root.located().is_file() { format!("its file is spelled otherwise: rename it to {}", root.display()) } else { format!("there is no {}", root.display()) };
    Err(format!("the package `{name}` begins with the module `{name}`, but {instead}"))
}

#[cfg(test)]
mod tests {
    use super::OFFICIAL;
    use dream_base::content::Listing;

    #[test]
    fn packages_of_the_compiler_hold_the_digest_of_their_files() {
        for o in OFFICIAL {
            let mut listing = Listing::default();
            o.content().iter().for_each(|(path, text)| listing.add(path, text));
            assert_eq!(listing.digest(), o.digest, "{}", o.name);
        }
    }
}
