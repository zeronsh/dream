use crate::library::cache_directory;
use dream_base::package::{Package, Stamp};
use dream_base::packages::{Known, Member, Packages};
use dream_package::fetch::Fetcher;
use dream_package::official::Official;
use dream_package::resolve::Resolver;
use dream_package::{Chosen, Content, DESCRIPTION, Graph, LOCK, Lock, Manifest, Source};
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
    let before = std::fs::read_to_string(&place).ok();
    if before.as_deref().unwrap_or("") == text {
        return Ok(());
    }
    if text.is_empty() {
        return std::fs::remove_file(&place).map_err(|e| format!("cannot delete {}: {e}", place.display()));
    }
    crate::format::write_whole(&place, &text)
}

pub fn resolve(folder: &Path, manifest: &Manifest, access: Access) -> Result<(Graph, Lock), String> {
    let lock = Lock::read(folder)?;
    let (graph, new) = Resolver { root: root_of(folder), manifest, lock: &lock, fetcher: &fetcher(access) }.run()?;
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
        Content::Folder(f) => f.join("src").is_dir(),
        Content::Kept(k) => k.listing.below("src").is_some(),
    };
    if is_below { "src/" } else { "" }
}

fn member(c: Chosen, global: String) -> Member {
    let sources = sources_of(&c.content);
    let files = match c.content {
        Content::Folder(f) => Package::new(&f, std::iter::empty()),
        Content::Kept(k) => Package::of_kept(k),
    };
    Member { name: c.name, global, version: c.version.to_string(), from: c.source.to_string(), files, sources, uses: c.uses.into_iter().map(|(n, i)| (n, i as u32)).collect(), is_experimental: c.manifest.is_experimental, public: c.manifest.public, accepted: c.accepted.into_iter().collect(), is_vouched_for: matches!(c.source, Source::Official(_)) }
}

pub fn open(folder: &Path, modules_root: &Path, own: Package, access: Access) -> Result<Packages, String> {
    let mut packages = found(folder, modules_root, own, access)?;
    packages.official = OFFICIAL.iter().map(|o| Known { name: o.name, moved: o.moved, brings: o.brings }).collect();
    Ok(packages)
}
fn found(folder: &Path, modules_root: &Path, own: Package, access: Access) -> Result<Packages, String> {
    let mut stamps = vec![Stamp::of(&folder.join(DESCRIPTION))];
    let Some(manifest) = Manifest::read(folder)? else {
        return Ok(Packages::new(own, String::new(), vec![], vec![], stamps));
    };
    let name = manifest.name.clone().unwrap_or_default();
    if manifest.dependencies.is_empty() {
        if access == Access::Build && folder.join(LOCK).is_file() {
            write_lock(folder, &Lock::default())?;
        }
        return Ok(Packages::new(own, name, vec![], vec![], stamps));
    }
    let (graph, _) = resolve(folder, &manifest, access)?;
    stamps.push(Stamp::of(&folder.join(LOCK)));
    let is_direct = |i: usize| graph.uses.iter().any(|u| u.1 == i);
    let mut globals = vec![];
    for (i, c) in graph.packages.iter().enumerate() {
        if c.name == name {
            return Err(format!("`{name}` is this package itself, and a package that it uses depends on it: packages cannot depend on each other in a circle"));
        }
        let own_module = Stamp::of(&modules_root.join(&c.name).with_added_extension("dream"));
        let own_folder = Stamp::of(&modules_root.join(&c.name));
        let is_taken = own_module.state.is_some() || own_folder.state.is_some() && !matches!(&c.content, Content::Folder(f) if dream_base::system::whole(f).ok() == dream_base::system::whole(&own_folder.path).ok());
        if is_direct(i) && own_module.state.is_some() {
            return Err(format!("{} and the package `{}` have the same name, so `use {}` could mean both: rename the file", own_module.path.display(), c.name, c.name));
        }
        stamps.extend([own_module, own_folder]);
        globals.push(if is_taken && !is_direct(i) && !c.global.contains('@') { c.version.line().in_name(&c.name) } else { c.global.clone() });
    }
    for c in &graph.packages {
        if let Content::Folder(f) = &c.content {
            stamps.push(Stamp::of(&f.join(DESCRIPTION)));
            stamps.extend(Some(Stamp::of(&f.join("src"))).filter(|s| s.state.is_none()));
        }
    }
    let members = graph.packages.into_iter().zip(globals).map(|(c, g)| member(c, g)).collect();
    let uses = graph.uses.into_iter().map(|(n, i)| (n, i as u32)).collect();
    Ok(Packages::new(own, name, members, uses, stamps))
}

pub fn root_around(file: &Path) -> Option<PathBuf> {
    let folder = file.ancestors().skip(1).find(|f| f.join(DESCRIPTION).is_file())?;
    root_module(folder).ok()?.filter(|root| root.parent().is_some_and(|sources| file.starts_with(sources)))
}

pub fn root_module(folder: &Path) -> Result<Option<PathBuf>, String> {
    let Some(name) = Manifest::read(folder)?.and_then(|m| m.name) else { return Ok(None) };
    let sources = if folder.join("src").is_dir() { folder.join("src") } else { folder.to_owned() };
    let root = sources.join(&name).with_extension("dream");
    if root.is_file() { Ok(Some(root)) } else { Err(format!("the package `{name}` begins with the module `{name}`, but there is no {}", root.display())) }
}

#[cfg(test)]
mod tests {
    use super::OFFICIAL;
    use dream_base::content::Listing;

    #[test]
    fn packages_of_the_compiler_hold_the_digest_of_their_files() {
        for o in OFFICIAL {
            let mut listing = Listing::default();
            o.files.iter().for_each(|(path, text)| listing.add(path, text));
            assert_eq!(listing.digest(), o.digest, "{}", o.name);
        }
    }
}
