use crate::toml::Mistake;
use crate::{DESCRIPTION, Manifest};
use dream_base::content::{Kept, LISTING, Listing, hex};
use dream_base::package::Stamp;
use dream_base::sha256::Digest;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

#[derive(Clone, Debug)]
pub enum Content {
    Folder(PathBuf),
    Kept(Arc<Kept>),
}

impl Content {
    pub fn manifest(&self) -> Result<Option<Manifest>, String> {
        match self {
            Content::Folder(f) => Manifest::read(f),
            Content::Kept(k) => match k.read(DESCRIPTION)? {
                None => Ok(None),
                Some(bytes) => {
                    let place = k.path(DESCRIPTION);
                    let text = String::from_utf8(bytes).map_err(|_| Mistake::at(1, "this is not UTF-8").within(&place))?;
                    Manifest::parse(&text).map(Some).map_err(|m| m.within(&place))
                }
            },
        }
    }
    pub fn used(&self, stamps: &mut Vec<Stamp>) -> Result<BTreeSet<String>, String> {
        let mut used = BTreeSet::new();
        match self {
            Content::Folder(f) => {
                for (_, file) in dream_base::package::modules_below(f) {
                    stamps.push(Stamp::of(&file));
                    let text = std::fs::read_to_string(&file).unwrap_or_default();
                    used.extend(crate::workspace::used_names(&text).map(str::to_owned));
                }
            }
            Content::Kept(k) => {
                for path in k.listing.0.keys().filter(|p| p.ends_with(".dream")) {
                    let text = k.read(path)?.unwrap_or_default();
                    used.extend(crate::workspace::used_names(&String::from_utf8_lossy(&text)).map(str::to_owned));
                }
            }
        }
        Ok(used)
    }
    pub fn stamp(&self) -> Stamp {
        match self {
            Content::Folder(f) => Stamp::of(&f.join(DESCRIPTION)),
            Content::Kept(k) => k.stamp(),
        }
    }
    pub fn folder(&self) -> PathBuf {
        match self {
            Content::Folder(f) => f.clone(),
            Content::Kept(k) => k.path(""),
        }
    }
    pub fn digest(&self) -> Option<Digest> {
        if let Content::Kept(k) = self { Some(k.digest) } else { None }
    }
}

pub struct Store {
    place: PathBuf,
}

pub(crate) fn unfinished(folder: &Path) -> PathBuf {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    folder.with_extension(format!("{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)))
}

fn write(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    std::fs::create_dir_all(path.parent().unwrap())?;
    std::fs::write(path, bytes)?;
    let mut rights = std::fs::metadata(path)?.permissions();
    rights.set_readonly(true);
    std::fs::set_permissions(path, rights)
}

fn remove_what_is_only_read<'a>(folder: &Path, files: impl Iterator<Item = &'a String>) -> std::io::Result<()> {
    if cfg!(windows) {
        for path in files.map(|f| folder.join("content").join(f)).chain([folder.join(LISTING)]) {
            if let Ok(found) = std::fs::metadata(&path) {
                let mut rights = found.permissions();
                rights.set_readonly(false);
                std::fs::set_permissions(&path, rights)?;
            }
        }
    }
    std::fs::remove_dir_all(folder)
}

impl Store {
    pub fn at(place: PathBuf) -> Store {
        Store { place }
    }
    pub fn open(&self, digest: Digest) -> Result<Option<Kept>, String> {
        match Kept::open(&self.place, digest) {
            Ok(k) => Ok(Some(k)),
            Err(None) => Ok(None),
            Err(Some(message)) => Err(message),
        }
    }
    pub fn keep(&self, files: &BTreeMap<String, Vec<u8>>) -> Result<Kept, String> {
        let mut listing = Listing::default();
        files.iter().for_each(|(path, bytes)| listing.add(path, bytes));
        let digest = listing.digest();
        if let Some(found) = self.open(digest)? {
            return Ok(found);
        }
        let folder = self.place.join(hex(&digest));
        let new = unfinished(&folder);
        let put = || -> std::io::Result<()> {
            let _ = remove_what_is_only_read(&new, files.keys());
            std::fs::create_dir_all(new.join("content"))?;
            for (path, bytes) in files {
                write(&new.join("content").join(path), bytes)?;
            }
            write(&new.join(LISTING), listing.render().as_bytes())?;
            let Err(e) = std::fs::rename(&new, &folder) else { return Ok(()) };
            let _ = remove_what_is_only_read(&new, files.keys());
            if folder.is_dir() { Ok(()) } else { Err(e) }
        };
        put().map_err(|e| format!("cannot keep a package in {}: {e}", self.place.display()))?;
        self.open(digest)?.ok_or_else(|| format!("a package was written to {} and is not there", folder.display()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_package_that_many_threads_keep_at_the_same_time_is_there_as_a_whole() {
        let place = std::env::temp_dir().join(format!("dream-kept-at-once-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&place);
        for round in 0..20 {
            let files: BTreeMap<String, Vec<u8>> = (0..30).map(|n| (format!("src/{n}.dream"), format!("{round} {n}").into_bytes())).collect();
            let store = Store::at(place.join(round.to_string()));
            let all_begin = std::sync::Barrier::new(8);
            std::thread::scope(|s| {
                for _ in 0..8 {
                    s.spawn(|| {
                        all_begin.wait();
                        let kept = store.keep(&files).unwrap();
                        files.iter().for_each(|(path, bytes)| assert_eq!(kept.read(path).unwrap().as_ref(), Some(bytes), "{path}"));
                    });
                }
            });
            let left: Vec<_> = std::fs::read_dir(&store.place).unwrap().map(|e| e.unwrap().path()).collect();
            assert_eq!(left.len(), 1);
            remove_what_is_only_read(&left[0], files.keys()).unwrap();
        }
        std::fs::remove_dir_all(&place).unwrap();
    }
}
