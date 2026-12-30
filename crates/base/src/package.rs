use crate::located::Located;
use crate::content::Kept;
use crate::hash::{Hash128, StableHasher};
use crate::strong::StrongHasher;
use crate::FxHashMap;
use std::borrow::Borrow;
use std::collections::{BTreeMap, VecDeque};
use std::ffi::OsString;
use crate::system::{Facts, open_plain};
use std::path::{Component, Path, PathBuf};
use crate::Text;
use std::sync::{Arc, Mutex};
use std::time::Duration;

pub const LARGEST_FILE: u64 = 1 << 26;
const STRANGE_SEPARATOR: char = if cfg!(windows) { '\\' } else { '\0' };

const FINE_GRANULARITY: Duration = Duration::from_millis(20);
const COARSE_GRANULARITY: Duration = Duration::from_secs(2);

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Stamp {
    pub path: PathBuf,
    pub state: Option<FileState>,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FileState {
    File { modified: (i64, i64), changed: (i64, i64), size: u64, inode: u64 },
    Folder(Hash128),
    Modules(Hash128),
    Unreadable,
}

impl Stamp {
    pub fn of(path: &Path) -> Stamp {
        Stamp { path: path.into(), state: FileState::of(path) }
    }
    pub fn is_file(&self) -> bool {
        matches!(self.state, Some(FileState::File { .. }))
    }
    pub fn again(&self) -> Stamp {
        match self.state {
            Some(FileState::Modules(_)) => Stamp { path: self.path.clone(), state: Modules::of(&self.path).map(|m| m.state()) },
            _ => Stamp::of(&self.path),
        }
    }
    pub fn is_current(&self) -> bool {
        self.state != Some(FileState::Unreadable) && self.again().state == self.state
    }
}

pub fn each_once(mut stamps: Vec<Stamp>) -> Vec<Stamp> {
    let mut known: FxHashMap<&Path, Option<FileState>> = FxHashMap::with_capacity_and_hasher(stamps.len(), Default::default());
    let is_new: Vec<bool> = stamps.iter().map(|s| known.insert(&s.path, s.state) != Some(s.state)).collect();
    let mut is_new = is_new.into_iter();
    stamps.retain(|_| is_new.next().unwrap_or(true));
    stamps
}

pub fn fewest(stamps: Vec<Stamp>) -> Vec<Stamp> {
    let mut is_absent: FxHashMap<PathBuf, bool> = FxHashMap::default();
    let mut out = each_once(stamps);
    for s in out.iter_mut().filter(|s| s.state.is_none()) {
        let Some(folder) = s.path.parent().filter(|f| !f.as_os_str().is_empty()) else { continue };
        if *is_absent.entry(folder.to_owned()).or_insert_with(|| matches!(std::fs::symlink_metadata(folder.located()), Err(e) if e.kind() == std::io::ErrorKind::NotFound)) {
            s.path = folder.to_owned();
        }
    }
    each_once(out)
}

impl FileState {
    pub fn of(path: &Path) -> Option<FileState> {
        let m = Facts::of(path).ok()?;
        if m.is_folder { Some(listed(path).map_or(FileState::Unreadable, |names| FileState::of_names(&names))) } else { FileState::from(&m) }
    }
    pub fn from(m: &Facts) -> Option<FileState> {
        m.is_file.then_some(FileState::File { modified: m.modified, changed: m.changed, size: m.size, inode: m.inode })
    }
    pub fn of_names(names: &[String]) -> FileState {
        let mut h = StableHasher::default();
        h.u64(names.len() as u64);
        names.iter().for_each(|n| _ = h.str(n));
        FileState::Folder(h.finish())
    }
    pub fn is_settled(self, began: Duration) -> bool {
        let long_before = |t: (i64, i64)| Duration::new(t.0.max(0) as u64, t.1 as u32) + if t.1 == 0 { COARSE_GRANULARITY } else { FINE_GRANULARITY } < began;
        match self {
            FileState::File { modified, changed, .. } => long_before(modified) && long_before(changed),
            _ => true,
        }
    }
}

pub struct Modules {
    pub names: Vec<String>,
}
impl Modules {
    pub fn of(folder: &Path) -> Option<Modules> {
        let folder = if folder.as_os_str().is_empty() { Path::new(".") } else { folder };
        let mut names = vec![];
        for e in std::fs::read_dir(folder.located()).ok()?.flatten() {
            let Ok(name) = e.file_name().into_string() else { continue };
            let Ok(kind) = e.file_type() else { continue };
            if name.starts_with('.') {
                continue;
            }
            let of_link = if kind.is_symlink() { std::fs::metadata(e.path()).ok().map(|m| m.file_type()) } else { None };
            let kind = of_link.unwrap_or(kind);
            if kind.is_dir() {
                names.push(name + "/");
            } else if kind.is_file() && name.ends_with(".dream") {
                names.push(name);
            }
        }
        names.sort_unstable();
        Some(Modules { names })
    }
    pub fn state(&self) -> FileState {
        let FileState::Folder(names) = FileState::of_names(&self.names) else { return FileState::Unreadable };
        FileState::Modules(names)
    }
}

pub fn listed(folder: &Path) -> std::io::Result<Vec<String>> {
    const HELD_BY_ANOTHER_PROGRAM: i32 = 32;
    const TURNS: u32 = 9;
    let is_held = |e: &std::io::Error| cfg!(windows) && e.raw_os_error() == Some(HELD_BY_ANOTHER_PROGRAM);
    for turn in 0..TURNS {
        match entries(folder) {
            Err(e) if is_held(&e) => std::thread::sleep(std::time::Duration::from_millis(1 << turn)),
            all => return names_of(all?),
        }
    }
    names_of(entries(folder)?)
}
fn entries(folder: &Path) -> std::io::Result<Entries> {
    let mut all = Entries::default();
    for e in std::fs::read_dir(folder.located())? {
        let e = e?;
        let kind = e.file_type()?;
        let is_folder = if kind.is_symlink() { std::fs::metadata(e.path()).is_ok_and(|m| m.is_dir()) } else { kind.is_dir() };
        all.insert(e.file_name(), is_folder);
    }
    Ok(all)
}
fn names_of(all: impl IntoIterator<Item = (impl Into<OsString>, impl Borrow<bool>)>) -> std::io::Result<Vec<String>> {
    let mut names = vec![];
    for (name, is_folder) in all {
        let name = name.into().into_string().map_err(|n| std::io::Error::other(format!("the name {n:?} is not UTF-8")))?;
        if !name.starts_with('.') {
            names.push(if *is_folder.borrow() { name + "/" } else { name });
        }
    }
    names.sort_unstable();
    Ok(names)
}

type Entries = FxHashMap<OsString, bool>;

#[derive(Default)]
pub struct Spellings(Mutex<BTreeMap<PathBuf, Option<Arc<Entries>>>>);
impl Spellings {
    pub fn is_as_on_disk(&self, folder: &Path, file: &Path) -> bool {
        self.differs_in(folder, file).is_none()
    }
    pub fn differs_in(&self, folder: &Path, file: &Path) -> Option<Stamp> {
        let mut at = folder.to_owned();
        for name in file.strip_prefix(folder).ok()? {
            if let Some(all) = self.entries(&at).filter(|all| !all.contains_key(name)) {
                let state = names_of(all.iter()).map_or(FileState::Unreadable, |names| FileState::of_names(&names));
                return Some(Stamp { path: if at.as_os_str().is_empty() { PathBuf::from(".") } else { at }, state: Some(state) });
            }
            at.push(name);
        }
        None
    }
    pub fn has_file(&self, folder: &Path, file: &Path) -> bool {
        file.located().is_file() && self.is_as_on_disk(folder, file)
    }
    fn entries(&self, folder: &Path) -> Option<Arc<Entries>> {
        let known = self.0.lock().unwrap().get(folder).cloned();
        known.unwrap_or_else(|| {
            let folder_or_here = if folder.as_os_str().is_empty() { Path::new(".") } else { folder };
            let all = entries(folder_or_here).ok().map(Arc::new);
            self.0.lock().unwrap().insert(folder.to_owned(), all.clone());
            all
        })
    }
}

struct Below {
    prefix: String,
    folder: PathBuf,
    through: Vec<PathBuf>,
}
impl Below {
    fn below(&self, name: &str) -> Option<Below> {
        let folder = self.folder.join(name);
        let mut through = self.through.clone();
        if folder.located().is_symlink() {
            let target = std::fs::canonicalize(folder.located()).ok()?;
            if through.contains(&target) || std::fs::canonicalize(self.folder.located()).ok()?.starts_with(&target) {
                return None;
            }
            through.push(target);
        }
        Some(Below { prefix: format!("{}{name}.", self.prefix), folder, through })
    }
}

pub fn modules_below(root: &Path) -> impl Iterator<Item = (String, PathBuf)> {
    let folder = if root.as_os_str().is_empty() { Path::new(".") } else { root }.to_owned();
    let mut folders = VecDeque::from([Below { prefix: String::new(), folder, through: vec![] }]);
    std::iter::from_fn(move || {
        let at = folders.pop_front()?;
        let names = listed(&at.folder).unwrap_or_default();
        folders.extend(names.iter().filter_map(|n| at.below(n.strip_suffix('/')?)));
        let files = names.into_iter().filter(|n| !n.contains(".proof.")).filter_map(|n| Some((n.strip_suffix(".dream")?.to_owned(), n)));
        Some(files.map(|(stem, n)| (format!("{}{stem}", at.prefix), at.folder.join(n))).collect::<Vec<_>>())
    }).flatten()
}

#[derive(Clone)]
enum Content {
    Bytes(Arc<[u8]>),
    Names(Arc<[String]>),
}
impl Content {
    fn hash(&self) -> Hash128 {
        let mut h = StrongHasher::default();
        match self {
            Content::Bytes(b) => _ = h.bytes(b),
            Content::Names(names) => names.iter().for_each(|n| _ = h.str(n)),
        }
        h.finish()
    }
}
#[derive(PartialEq)]
enum Held {
    Something(bool),
    Exactly(Hash128),
    Error,
}
impl Held {
    fn by(content: &Result<Content, String>) -> Held {
        content.as_ref().map_or(Held::Error, |c| Held::Exactly(c.hash()))
    }
}
struct Seen {
    stamp: Stamp,
    held: Held,
    content: Option<Result<Content, String>>,
}

#[derive(Default)]
pub struct Package {
    root: Option<PathBuf>,
    folder: PathBuf,
    kept: Option<Arc<Kept>>,
    open_texts: BTreeMap<PathBuf, Text>,
    seen: Mutex<BTreeMap<(PathBuf, bool), Seen>>,
}

impl Package {
    pub fn is_at_the_place_of(&self, other: &Package) -> bool {
        (&self.root, &self.folder, self.kept.is_some()) == (&other.root, &other.folder, other.kept.is_some())
    }
    pub fn is_the_same_elsewhere(&self, other: &Package) -> bool {
        (&self.folder, self.kept.is_some()) == (&other.folder, other.kept.is_some()) && (self.kept.is_none() || self.root == other.root)
    }
    pub fn move_to(&mut self, other: &mut Package) -> bool {
        let from = std::mem::replace(&mut self.root, other.root.take());
        let seen = std::mem::take(self.seen.get_mut().unwrap());
        let seen = seen.into_iter().map(|((at, as_folder), before)| {
            let at = self.root.as_ref()?.join(at.strip_prefix(from.as_ref()?).ok()?);
            let (stamp, held) = match before.held {
                Held::Something(_) => self.is_there(&at),
                _ => {
                    let (stamp, content) = self.read("", &at, as_folder);
                    (stamp, Held::by(&content))
                }
            };
            let is_as_before = held == before.held && held != Held::Error && stamp.state != Some(FileState::Unreadable);
            is_as_before.then_some(((at, as_folder), Seen { stamp, held, content: None }))
        }).collect::<Option<_>>();
        let is_as_before = seen.is_some();
        self.seen = Mutex::new(seen.unwrap_or_default());
        is_as_before
    }
    pub fn root(&self) -> Option<&Path> {
        self.root.as_deref()
    }
    pub fn new(root: &Path, open_texts: impl Iterator<Item = (PathBuf, Text)>) -> Package {
        let folder = root.to_owned();
        let root = Path::new(".").join(root);
        Package { folder, kept: None, root: crate::system::whole(&root).ok(), open_texts: open_texts.filter_map(|(p, t)| Some((crate::system::whole(&p).ok()?, t))).collect(), seen: Mutex::default() }
    }

    pub fn of_kept(kept: Arc<Kept>) -> Package {
        let root = kept.path("");
        Package { folder: root.clone(), root: Some(root), kept: Some(kept), ..Package::default() }
    }
    pub fn kept(&self) -> Option<&Arc<Kept>> {
        self.kept.as_ref()
    }
    pub fn folder(&self) -> &Path {
        &self.folder
    }

    fn place(&self, source: &Path, path: &str) -> Result<PathBuf, String> {
        let root = self.root.as_deref().ok_or("there is no package to read files from")?;
        if path.is_empty() {
            return Err("the path is empty".into());
        }
        if Path::new(path).components().any(|c| matches!(c, Component::Prefix(_) | Component::RootDir)) || path.contains(['\0', STRANGE_SEPARATOR]) {
            return Err(format!("`{path}` is not a path inside the package: write it from the root of the package, or from this file with `./`"));
        }
        let mut at = root.to_owned();
        if path == "." || path == ".." || path.starts_with("./") || path.starts_with("../") {
            let folder = source.parent().unwrap_or(Path::new(""));
            let of_kept = || Some(folder.to_owned()).filter(|f| self.kept.is_some() && f.starts_with(root));
            at = of_kept().or_else(|| crate::system::whole(&Path::new(".").join(folder)).ok().filter(|f| f.starts_with(root))).ok_or("this source file is not in the package")?;
        }
        for part in Path::new(path).components() {
            match part {
                Component::Normal(name) => at.push(name),
                Component::ParentDir if at != root => _ = at.pop(),
                Component::ParentDir => return Err(format!("`{path}` leads out of the package")),
                _ => {}
            }
        }
        Ok(at)
    }

    fn read(&self, path: &str, at: &Path, as_folder: bool) -> (Stamp, Result<Content, String>) {
        let mut stamp = Stamp::of(at);
        let content = self.content(path, at, as_folder, &mut stamp);
        (stamp, content)
    }
    fn within(&self, at: &Path) -> String {
        at.strip_prefix(&self.folder).unwrap_or(at).iter().map(|p| p.to_string_lossy()).collect::<Vec<_>>().join("/")
    }
    fn content_of_kept(&self, kept: &Kept, path: &str, at: &Path, as_folder: bool) -> Result<Content, String> {
        let within = self.within(at);
        if as_folder {
            return match kept.listing.below(&within) {
                Some(names) => Ok(Content::Names(names.into())),
                None if kept.listing.0.contains_key(&within) => Err(format!("`{path}` is not a folder")),
                None => Err(format!("there is no folder `{path}` in the package")),
            };
        }
        if kept.listing.0.get(&within).is_some_and(|f| f.1 > LARGEST_FILE) {
            return Err(format!("`{path}` is larger than {LARGEST_FILE} bytes, the most that can be read while compiling"));
        }
        match kept.read(&within)? {
            Some(bytes) => Ok(Content::Bytes(bytes.into())),
            None if kept.listing.below(&within).is_some() => Err(format!("`{path}` is a folder")),
            None => Err(format!("there is no file `{path}` in the package")),
        }
    }
    fn content(&self, path: &str, at: &Path, as_folder: bool, stamp: &mut Stamp) -> Result<Content, String> {
        let root = self.root.as_deref().unwrap();
        let reason = |e: std::io::Error| match e.kind() {
            std::io::ErrorKind::NotFound => format!("there is no {} `{path}` in the package", if as_folder { "folder" } else { "file" }),
            std::io::ErrorKind::PermissionDenied => format!("`{path}` may not be read"),
            _ => format!("`{path}` cannot be read: {e}"),
        };
        let real = crate::system::whole(&at).map_err(reason)?;
        if !real.starts_with(root) {
            return Err(format!("`{path}` is a link that leads out of the package"));
        }
        let m = std::fs::metadata(real.located()).map_err(reason)?;
        if as_folder {
            if !m.is_dir() {
                return Err(format!("`{path}` is not a folder"));
            }
            let names = listed(&real).map_err(|e| {
                stamp.state = Some(FileState::Unreadable);
                reason(e)
            })?;
            stamp.state = Some(FileState::of_names(&names));
            return Ok(Content::Names(names.into()));
        }
        if m.is_dir() {
            return Err(format!("`{path}` is a folder"));
        }
        if let Some(text) = self.open_texts.get(&real) {
            return Ok(Content::Bytes(text.as_bytes().into()));
        }
        if !m.is_file() {
            return Err(format!("`{path}` is not an ordinary file"));
        }
        if m.len() > LARGEST_FILE {
            return Err(format!("`{path}` has {} bytes; at most {LARGEST_FILE} can be read while compiling", m.len()));
        }
        let mut read = || {
            use std::io::Read;
            let mut file = open_plain(&real)?;
            stamp.state = FileState::from(&Facts::of_file(&file)?);
            let mut data = Vec::with_capacity(m.len() as usize + 1);
            (&mut file).take(LARGEST_FILE + 1).read_to_end(&mut data)?;
            if data.len() as u64 != m.len() {
                stamp.state = Some(FileState::Unreadable);
            }
            Ok(data)
        };
        let data = read();
        data.map(|d| Content::Bytes(d.into())).map_err(|e| {
            stamp.state = Some(FileState::Unreadable);
            reason(e)
        })
    }

    fn look(&self, source: &Path, path: &str, as_folder: bool) -> Result<Content, String> {
        let at = self.place(source, path)?;
        if let Some(kept) = &self.kept {
            return self.content_of_kept(kept, path, &at, as_folder);
        }
        let key = (at, as_folder);
        let mut seen = self.seen.lock().unwrap();
        if let Some(Seen { content: Some(content), .. }) = seen.get(&key) {
            return content.clone();
        }
        let (stamp, content) = self.read(path, &key.0, as_folder);
        seen.insert(key, Seen { stamp, held: Held::by(&content), content: Some(content.clone()) });
        content
    }
    pub fn bytes(&self, source: &Path, path: &str) -> Result<Arc<[u8]>, String> {
        match self.look(source, path, false)? {
            Content::Bytes(b) => Ok(b),
            Content::Names(_) => unreachable!(),
        }
    }
    pub fn text(&self, source: &Path, path: &str) -> Result<Arc<[u8]>, String> {
        let bytes = self.bytes(source, path)?;
        match std::str::from_utf8(&bytes) {
            Ok(_) => Ok(bytes),
            Err(e) => Err(format!("`{path}` is not text: byte {} is not UTF-8", e.valid_up_to())),
        }
    }
    pub fn shown(&self, source: &Path, path: &str) -> PathBuf {
        let Ok(at) = self.place(source, path) else { return path.into() };
        let within = self.root.as_deref().and_then(|root| at.strip_prefix(root).ok()).unwrap_or(&at);
        if self.kept.is_some() { within.iter().map(|p| p.to_string_lossy()).collect::<Vec<_>>().join("/").into() } else { self.folder.join(within) }
    }
    pub fn list(&self, source: &Path, path: &str) -> Result<Arc<[String]>, String> {
        match self.look(source, path, true)? {
            Content::Names(n) => Ok(n),
            Content::Bytes(_) => unreachable!(),
        }
    }
    pub fn has(&self, source: &Path, path: &str) -> Result<bool, String> {
        let at = self.place(source, path)?;
        if let Some(kept) = &self.kept {
            let within = self.within(&at);
            return Ok(kept.listing.0.contains_key(&within) || kept.listing.below(&within).is_some());
        }
        let (stamp, held) = self.is_there(&at);
        let found = held == Held::Something(true);
        self.seen.lock().unwrap().entry((at, false)).or_insert(Seen { stamp, held, content: None });
        Ok(found)
    }
    fn is_there(&self, at: &Path) -> (Stamp, Held) {
        let stamp = Stamp::of(at);
        let is_inside = crate::system::whole(at).is_ok_and(|real| real.starts_with(self.root.as_deref().unwrap()));
        let found = is_inside && matches!(stamp.state, Some(FileState::File { .. } | FileState::Folder(_)));
        (stamp, Held::Something(found))
    }

    pub fn stamps(&self) -> Vec<Stamp> {
        self.seen.lock().unwrap().values().map(|s| s.stamp.clone()).collect()
    }
    pub fn reads_the_same(&self, path: &Path) -> bool {
        self.seen.lock().unwrap().iter_mut().filter(|((at, _), _)| at == path).all(|((at, as_folder), s)| {
            let (stamp, held) = match s.held {
                Held::Error => return false,
                Held::Something(_) => self.is_there(at),
                Held::Exactly(_) => {
                    let (stamp, content) = self.read("", at, *as_folder);
                    (stamp, Held::by(&content))
                }
            };
            let is_the_same = held == s.held && stamp.state != Some(FileState::Unreadable);
            if is_the_same {
                s.stamp = stamp;
            }
            is_the_same
        })
    }
    pub fn forget_contents(&self) {
        self.seen.lock().unwrap().values_mut().for_each(|s| s.content = None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_is_looked_at_once_and_a_folder_that_is_missing_stands_for_all_in_it() {
        let root = std::env::temp_dir().join(format!("dream-fewest-{}", std::process::id()));
        std::fs::create_dir_all(root.join("there")).unwrap();
        std::fs::write(root.join("there/a"), "").unwrap();
        let of = |names: &[&str]| fewest(names.iter().map(|n| Stamp::of(&root.join(n))).collect());
        let seen = of(&["there/a", "gone/a", "there/b", "there/a", "gone/b", "gone/deep/c", "there/b"]);
        let paths: Vec<_> = seen.iter().map(|s| s.path.strip_prefix(&root).unwrap().to_str().unwrap()).collect();
        assert_eq!(paths, ["there/a", "gone", "there/b", "gone/deep"]);
        assert!(seen.iter().all(Stamp::is_current));
        std::fs::create_dir_all(root.join("gone")).unwrap();
        assert!(!seen[1].is_current());
        let changed = Stamp { state: None, ..seen[0].clone() };
        assert_eq!(each_once(vec![seen[0].clone(), changed.clone(), seen[0].clone(), seen[0].clone()]).len(), 3);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn all_modules_of_many_folders_are_found_and_links_do_not_lead_round() {
        let root = std::env::temp_dir().join(format!("dream-many-folders-{}", std::process::id()));
        for i in 0..500 {
            std::fs::create_dir_all(root.join(format!("f{i}/deep"))).unwrap();
            std::fs::write(root.join(format!("f{i}/deep/a.dream")), "").unwrap();
        }
        #[cfg(unix)]
        for (link, to) in [("f1/up", "f1"), ("f2/other", "f3"), ("f3/other", "f2")] {
            std::os::unix::fs::symlink(root.join(to), root.join(link)).unwrap();
        }
        let found: std::collections::BTreeSet<String> = modules_below(&root).map(|m| m.0).collect();
        std::fs::remove_dir_all(&root).unwrap();
        assert!((0..500).all(|i| found.contains(&format!("f{i}.deep.a"))));
        #[cfg(unix)]
        assert_eq!((found.len(), found.contains("f2.other.deep.a")), (504, true), "{:?}", found.iter().filter(|m| m.split('.').count() > 3).collect::<Vec<_>>());
    }

    #[test]
    fn a_file_that_is_missed_in_the_names_read_before_it_was_written_leaves_a_stamp_that_is_no_longer_current() {
        let root = std::env::temp_dir().join(format!("dream-written-meanwhile-{}", std::process::id()));
        std::fs::create_dir_all(root.join("part")).unwrap();
        std::fs::write(root.join("main.dream"), "").unwrap();
        let spellings = Spellings::default();
        assert!(spellings.differs_in(&root, &root.join("main.dream")).is_none());
        assert!(spellings.differs_in(&root, &root.join("Main.dream")).unwrap().is_current());
        std::fs::write(root.join("later.dream"), "").unwrap();
        let of_folder = spellings.differs_in(&root, &root.join("later.dream")).unwrap();
        assert!(of_folder.path == root && !of_folder.is_current());
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[cfg(windows)]
    #[test]
    fn paths_of_windows_do_not_lead_out() {
        let dir = std::env::temp_dir().join(format!("dream-package-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("app/data")).unwrap();
        std::fs::write(dir.join("app/data/a.txt"), b"a").unwrap();
        std::fs::write(dir.join("secret"), b"secret").unwrap();
        let root = dir.join("app");
        let p = Package::new(&root, std::iter::empty());
        let source = root.join("main.dream");
        assert_eq!(*p.bytes(&source, "data/a.txt").unwrap(), *b"a");
        let whole = dir.join("secret");
        for path in ["../secret", "..\\secret", "data\\a.txt", "C:secret", "C:/Windows/win.ini", "/Windows/win.ini", "//./NUL", "NUL", "data/a.txt:x", whole.to_str().unwrap()] {
            assert!(p.bytes(&source, path).is_err(), "{path}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_file_that_was_just_written_may_still_change_without_a_trace() {
        let path = std::env::temp_dir().join(format!("dream-just-written-{}", std::process::id()));
        std::fs::write(&path, "a").unwrap();
        let Some(state @ FileState::File { modified, changed, size, inode }) = FileState::of(&path) else { panic!() };
        let at = |t: (i64, i64)| Duration::new(t.0 as u64, t.1 as u32);
        let written = at(modified.max(changed));
        assert!(!state.is_settled(written) && !state.is_settled(written + FINE_GRANULARITY));
        assert!(state.is_settled(written + COARSE_GRANULARITY + Duration::from_nanos(1)));
        let coarse = FileState::File { modified: (modified.0, 0), changed: (modified.0, 0), size, inode };
        assert!(!coarse.is_settled(at((modified.0 + 1, 0))) && coarse.is_settled(at((modified.0 + 2, 1))));
        std::fs::remove_file(&path).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn only_what_lies_in_the_package_can_be_read() {
        let dir = std::env::temp_dir().join(format!("dream-package-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let root = dir.join("app");
        std::fs::create_dir_all(root.join("src/pages")).unwrap();
        std::fs::create_dir_all(root.join("data")).unwrap();
        let (dir, root) = (dir.canonicalize().unwrap(), root.canonicalize().unwrap());
        let write = |p: &str, text: &[u8]| std::fs::write(dir.join(p), text).unwrap();
        write("secret", b"secret");
        write("app/data/b.txt", b"b");
        write("app/data/a.txt", b"a");
        write("app/data/.hidden", b"h");
        write("app/data/raw", &[0xff, 0]);
        write("app/src/pages/page.html", b"page");
        let link = |to: &str, at: &str| std::os::unix::fs::symlink(to, dir.join(at)).unwrap();
        link("../../secret", "app/data/out");
        link("../..", "app/data/up");
        link("a.txt", "app/data/inside");
        link("/dev/zero", "app/data/zero");
        link("loop", "app/data/loop");
        assert!(std::process::Command::new("mkfifo").arg(root.join("data/pipe")).status().unwrap().success());
        std::fs::File::create(root.join("data/huge")).unwrap().set_len(LARGEST_FILE + 1).unwrap();

        let p = Package::new(&root, std::iter::empty());
        let source = root.join("src/pages/page.dream");
        let text = |path: &str| p.text(&source, path).map(|t| String::from_utf8(t.to_vec()).unwrap());
        assert_eq!(text("data/a.txt").unwrap(), "a");
        assert_eq!(text("data/inside").unwrap(), "a");
        assert_eq!(text("./page.html").unwrap(), "page");
        assert_eq!(text("../../data/b.txt").unwrap(), "b");
        assert_eq!(text("data/../data/b.txt").unwrap(), "b");
        assert_eq!(*p.bytes(&source, "data/raw").unwrap(), [0xff, 0]);
        let refused = [
            ("", "empty"),
            ("/etc/passwd", "not a path inside"),
            ("../../../secret", "leads out"),
            ("data/../../secret", "leads out"),
            ("data/out", "link that leads out"),
            ("data/up/secret", "link that leads out"),
            ("data/zero", "link that leads out"),
            ("data/loop", "cannot be read"),
            ("data/pipe", "not an ordinary file"),
            ("data/huge", "at most"),
            ("data/raw", "not UTF-8"),
            ("data/none", "there is no file"),
            ("data", "is a folder"),
        ];
        for (path, why) in refused {
            let e = text(path).unwrap_err();
            assert!(e.contains(why), "{path}: {e}");
        }
        assert_eq!(p.list(&source, "src/pages").unwrap()[..], ["page.html"]);
        assert_eq!(p.list(&source, "data").unwrap()[..], ["a.txt", "b.txt", "huge", "inside", "loop", "out", "pipe", "raw", "up/", "zero"]);
        assert!(p.list(&source, "data/up").unwrap_err().contains("leads out"));
        assert!(p.has(&source, "data/a.txt").unwrap() && p.has(&source, "data").unwrap());
        assert!(!p.has(&source, "data/none").unwrap() && !p.has(&source, "data/out").unwrap());

        let stamps = p.stamps();
        let changed = |path: &str| stamps.iter().any(|s| s.path == root.join(path) && !s.is_current());
        assert!(!changed("data/none") && !changed("data") && !changed("data/a.txt"));
        write("app/data/none", b"");
        write("app/data/a.txt", b"longer");
        assert!(changed("data/none") && changed("data") && changed("data/a.txt"));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
