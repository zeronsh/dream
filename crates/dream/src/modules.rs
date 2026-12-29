use dream_base::located::Located;
use dream_base::Text;
use dream_ast::{Ast, FileIdOpt, Sheet, Item, ItemId, ItemKind, UseTree};
use crate::analysis::Texts;
use crate::library::{cache_directory, is_run_by_compilers, written};
use crate::closure::{self, Closure};
use crate::packages::{self, Access};
use crate::reach::{self, Reached, Seen};
use dream_base::content::Kept;
use dream_base::packages::{Member, Packages, Place, Reach};
use dream_base::source::{Squeezed, TEXTS};
use dream_base::par::{par_map, par_map_large};
use dream_base::progress::{Work, counted};
use dream_sema::Unit;
use dream_base::{Diag, FileId, FxHashSet, List, SourceMap, Span, StableHasher};
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub struct Embedded {
    name: &'static str,
    path: &'static str,
    pub text: Squeezed,
}

include!(concat!(env!("OUT_DIR"), "/std_modules.rs"));

pub fn folder_on_disk() -> Option<PathBuf> {
    let mut h = StableHasher::default();
    MODULES.iter().for_each(|m| _ = h.str(m.path).bytes(m.text.bytes()));
    Some(cache_directory()?.join(format!("std-{:?}", h.finish())))
}

pub fn on_disk(embedded: &Path) -> Option<PathBuf> {
    let name = embedded.strip_prefix("std").ok()?;
    let directory = folder_on_disk()?;
    if !directory.located().is_dir() {
        let new = directory.with_extension(std::process::id().to_string());
        for m in &MODULES {
            let file = new.join(Path::new(m.path).strip_prefix("std").ok()?);
            std::fs::create_dir_all(file.parent()?).ok()?;
            std::fs::write(&file, &*m.text).ok()?;
        }
        if std::fs::rename(&new, &directory).is_err() {
            let _ = std::fs::remove_dir_all(&new);
        }
    }
    Some(directory.join(name)).filter(|f| f.located().is_file())
}

pub fn is_other_std(directory: &Path) -> bool {
    MODULES.iter().any(|m| m.path.strip_prefix("std/").is_some_and(|name| std::fs::read_to_string(directory.join(name).located()).is_ok_and(|t| t != *m.text) || !directory.join(name).located().exists()))
}

const READ_AT_MOST: usize = 4;
const WORTH_A_LOOK: usize = 4 << 20;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Partly {
    Never,
    WhereItPays,
    Always,
}

use dream_base::package::Spellings;
pub use dream_base::package::{FileState, Package, Stamp, each_once, fewest};

pub fn proven_by(file: &Path) -> Option<PathBuf> {
    let name = file.file_name()?.to_str()?.strip_suffix(dream_sema::PROOF_FILE)?;
    Some(file.with_file_name(format!("{name}.dream"))).filter(|f| f.located().is_file())
}

#[derive(Clone, Default)]
pub struct Loaded {
    pub sources: SourceMap,
    pub asts: Vec<Sheet>,
    pub diags: Vec<Diag>,
    pub stamps: Vec<Stamp>,
    pub std_is_built_in: bool,
}

impl Loaded {
    fn place_std(&mut self) {
        for m in &MODULES {
            let file = self.sources.add(m.path, m.name, Text::Squeezed(&m.text));
            self.asts.push(Ast { file: FileIdOpt(file), ..Ast::default() }.into());
        }
    }
}

pub struct Loader {
    pub loaded: Loaded,
    root: PathBuf,
    std_override: Option<PathBuf>,
    prebuilt: bool,
    requested: FxHashSet<String>,
    texts: Texts,
    spellings: Spellings,
    access: Option<Access>,
    opened: Option<Arc<Packages>>,
    pub whole_packages: bool,
    pub partly: Partly,
    pub folds: bool,
    parsed: usize,
    #[cfg(test)]
    read: std::sync::Mutex<Vec<String>>,
}

#[derive(Clone)]
pub struct Found {
    pub path: PathBuf,
    pub text: Text,
}

enum Origin<'a> {
    Ready(Text),
    Kept(&'a Kept, String),
    Loose,
}

fn index_of(module: &str) -> Option<usize> {
    MODULES.binary_search_by_key(&module, |m| m.name).ok()
}

pub fn embedded(module: &str) -> Option<&'static Embedded> {
    index_of(module).map(|i| &MODULES[i])
}

fn split(module: &str) -> Vec<String> {
    module.split('.').map(str::to_owned).collect()
}

fn use_paths(ast: &Ast, trees: List<UseTree>, prefix: &mut Vec<&'static str>, out: &mut Vec<Vec<&'static str>>) {
    for tree in &ast.uses[trees] {
        use_path(ast, tree, prefix, out);
    }
}
fn use_path(ast: &Ast, tree: &UseTree, prefix: &mut Vec<&'static str>, out: &mut Vec<Vec<&'static str>>) {
    let depth = prefix.len();
    prefix.extend(ast.idents[tree.path].iter().map(|i| i.sym.as_str()));
    if tree.braced {
        if tree.children.is_empty() {
            out.push(prefix.clone());
        }
        use_paths(ast, tree.children, prefix, out);
    } else {
        out.push(prefix.clone());
    }
    prefix.truncate(depth);
}

pub fn package_of(modules_root: &Path) -> &Path {
    let in_src = modules_root.file_name().is_some_and(|n| n == "src");
    if in_src { modules_root.parent().unwrap_or(Path::new("")) } else { modules_root }
}

impl Loader {
    pub fn new(root: &Path, std_override: Option<PathBuf>, mut loaded: Loaded) -> Loader {
        let prebuilt = !loaded.asts.is_empty();
        loaded.std_is_built_in = std_override.is_none();
        if !prebuilt && loaded.std_is_built_in {
            loaded.place_std();
        }
        Loader { root: root.into(), std_override, prebuilt, requested: Default::default(), texts: Texts::default(), spellings: Spellings::default(), access: None, opened: None, whole_packages: false, partly: Partly::Never, folds: false, parsed: 0, #[cfg(test)] read: Default::default(), loaded }
    }
    pub fn with_packages(self, access: Access) -> Loader {
        Loader { access: Some(access), ..self }
    }
    pub fn within(self, packages: impl Into<Arc<Packages>>) -> Loader {
        Loader { opened: Some(packages.into()), ..self }
    }
    pub fn with_opened(mut self, packages: Arc<Packages>) -> Loader {
        self.loaded.sources.packages = packages;
        self
    }
    pub fn with_texts(self, texts: Texts) -> Loader {
        Loader { texts, ..self }
    }
    fn read(texts: &Texts, path: &Path) -> Result<Text, String> {
        match texts.get(path) {
            Some(text) => Ok(text.clone()),
            None => std::fs::read_to_string(path.located()).map(Into::into).map_err(|e| format!("cannot read {}: {e}", path.display())),
        }
    }

    pub fn load(&mut self, files: &[(PathBuf, String)], modules: &[String]) -> Result<(), String> {
        let read = |(path, module): &(PathBuf, String)| {
            Ok((path.clone(), module.clone(), Loader::read(&self.texts, path)?))
        };
        self.load_texts(files.iter().map(read).collect::<Result<_, String>>()?, modules)
    }

    pub fn load_texts(&mut self, files: Vec<(PathBuf, String, Text)>, modules: &[String]) -> Result<(), String> {
        let texts = self.texts.iter().map(|(p, t)| (p.clone(), t.clone()));
        let folder = package_of(&self.root);
        let own = Package::new(folder, texts);
        self.loaded.sources.packages = Arc::new(match (self.opened.take(), self.access) {
            (Some(opened), _) => return self.load_found(opened, files, modules),
            (None, Some(access)) => packages::open(folder, &self.root, &files.iter().map(|f| f.1.clone()).collect::<Vec<_>>(), own, access)?.with_tests(self.whole_packages),
            (None, None) => Packages::new(own, String::new(), vec![], vec![], vec![]),
        });
        self.load_found(self.loaded.sources.packages.clone(), files, modules)
    }

    fn load_found(&mut self, packages: Arc<Packages>, files: Vec<(PathBuf, String, Text)>, modules: &[String]) -> Result<(), String> {
        self.loaded.sources.packages = packages;
        let mut found = vec![];
        for (path, module, text) in files {
            self.requested.insert(module.clone());
            found.push((module, Found { path, text }));
        }
        let mut wanted: Vec<Vec<String>> = modules.iter().map(|m| split(m)).collect();
        if self.whole_packages {
            wanted.extend(self.loaded.sources.packages.members.iter().flat_map(Member::modules).map(|m| split(&m)));
        }
        if !self.prebuilt {
            wanted.extend(MODULES.iter().map(|m| split(m.name)));
        }
        let partly = if self.texts.is_empty() { self.partly } else { Partly::Never };
        if partly == Partly::WhereItPays {
            let (requested, given) = (self.requested.clone(), found.iter().map(|(module, f)| (module.clone(), f.clone())).collect());
            let Loaded { sources, asts, diags, stamps, .. } = &self.loaded;
            let before = [sources.files.len(), asts.len(), diags.len(), stamps.len()];
            let own: usize = found.iter().map(|f| f.1.text.len()).sum();
            if self.follow(found, wanted.clone(), own + WORTH_A_LOOK)? {
                return Ok(());
            }
            let Loaded { sources, asts, diags, stamps, .. } = &mut self.loaded;
            Arc::make_mut(&mut sources.files).truncate(before[0]);
            asts.truncate(before[1]);
            diags.truncate(before[2]);
            stamps.truncate(before[3]);
            (self.requested, found) = (requested, given);
        }
        if partly != Partly::Never {
            let reached = self.reached(found)?;
            let of_std = self.parse(reached);
            if self.prebuilt && self.loaded.sources.unread.is_a_part {
                return Ok(());
            }
            (found, wanted) = (vec![], [wanted, of_std].concat());
        }
        self.follow(found, wanted, usize::MAX).map(|_| ())
    }

    pub fn reached_again(mut self, files: Vec<(String, Found)>) -> Option<(Vec<(String, Found)>, Loaded)> {
        (self.prebuilt, self.partly) = (true, Partly::Always);
        let found = self.reached(files).ok()?;
        Some((found, self.loaded))
    }

    fn reached(&mut self, given: Vec<(String, Found)>) -> Result<Vec<(String, Found)>, String> {
        let packages = self.loaded.sources.packages.clone();
        for _ in 0..READ_AT_MOST {
            let (files, stamps) = Closure::new(&packages, self.root.clone()).follow(given.iter().map(|(module, f)| (module.clone(), f.path.clone(), f.text.clone())).collect())?;
            let Reached { views, left_out, mut unread, read } = reach::from_main(&packages, &files);
            let pays = self.partly == Partly::Always || left_out > files.iter().map(|f| f.glance.len as usize).sum::<usize>() / 2;
            let texts = files.iter().zip(views).map(|(f, view)| if pays { view } else { Some(f.text().clone()) });
            let seen = files.iter().zip(texts).filter_map(|(f, text)| Some((f.module.clone(), Found { text: text?, path: f.path.clone() }))).collect();
            if closure::has_changed(&files) {
                continue;
            }
            self.loaded.stamps.extend(stamps);
            self.requested.extend(files.iter().map(|f| f.module.clone()));
            if pays {
                unread.hints = Some(Box::new(Seen { files, read }));
                self.loaded.sources.unread = Arc::new(unread);
            }
            return Ok(seen);
        }
        Err("the source files change while they are read".into())
    }

    fn follow(&mut self, mut found: Vec<(String, Found)>, mut wanted: Vec<Vec<String>>, mut most: usize) -> Result<bool, String> {
        loop {
            found.extend(self.find(&wanted)?);
            self.add_proofs(&mut found)?;
            if found.is_empty() {
                return Ok(true);
            }
            let Some(left) = most.checked_sub(found.iter().filter(|f| !f.0.starts_with("std.")).map(|f| f.1.text.len()).sum()) else { return Ok(false) };
            most = left;
            let size: usize = found.iter().map(|f| f.1.text.len() + 1).sum();
            if self.loaded.sources.end() as usize + size >= TEXTS as usize {
                return Err("the source files are larger than 896 MiB together".into());
            }
            wanted = self.parse(std::mem::take(&mut found));
        }
    }

    fn add_proofs(&mut self, found: &mut Vec<(String, Found)>) -> Result<(), String> {
        let mut proofs = vec![];
        for (module, f) in found.iter() {
            let embedded = self.std_override.is_none() && module.starts_with("std.");
            if let Some((kept, before)) = self.loaded.sources.packages.member_of(module).and_then(|m| Some((m.kept()?, m.shown("")))) {
                let within = f.path.strip_prefix(&before).ok().and_then(|p| p.to_str()).and_then(|p| p.strip_suffix(".dream")).filter(|n| !n.contains(".proof"));
                if let Some(proof) = within.map(|n| format!("{n}{}", dream_sema::PROOF_FILE)).filter(|p| kept.listing.0.contains_key(p)) {
                    proofs.push((format!("{module}{}", dream_sema::PROOF), Found { path: format!("{before}{proof}").into(), text: text_of(kept, &proof)? }));
                }
                continue;
            }
            let Some(name) = f.path.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_suffix(".dream")).filter(|n| !embedded && !n.contains(".proof")) else { continue };
            let path = f.path.with_file_name(format!("{name}{}", dream_sema::PROOF_FILE));
            let state = FileState::of(&path);
            self.loaded.stamps.push(Stamp { path: path.clone(), state });
            let is_open = self.texts.contains_key(&path);
            if state.is_some() && !is_open && let Some(other) = self.spellings.differs_in(path.parent().unwrap_or(Path::new("")), &path) {
                self.loaded.stamps.push(other);
                continue;
            }
            if state.is_some() || is_open {
                let text = Loader::read(&self.texts, &path)?;
                proofs.push((format!("{module}{}", dream_sema::PROOF), Found { path, text }));
            }
        }
        found.extend(proofs);
        Ok(())
    }

    fn find(&mut self, wanted: &[Vec<String>]) -> Result<Vec<(String, Found)>, String> {
        let (root, prebuilt, texts) = (&self.root, self.prebuilt, &self.texts);
        let std_override = self.std_override.as_deref();
        let packages = &self.loaded.sources.packages;
        let spellings = &self.spellings;
        let results = par_map(wanted.len(), 4, |i| {
            let mut stamps = vec![];
            let mut segments = &wanted[i][..];
            while !segments.is_empty() {
                let module = segments.join(".");
                let (is_std, shorter) = (segments[0] == "std", &segments[..segments.len() - 1]);
                if is_std && prebuilt {
                    break;
                }
                let member = if is_std { None } else { packages.member_of(&segments[0]) };
                let (folder, path) = match (member.map(|m| m.place_of(&module)), std_override) {
                    (Some(Place::Loose(path)), _) => (member.map_or(root.as_path(), |m| m.folder()), path),
                    (Some(Place::Kept(within)), _) => {
                        let kept = member.and_then(|m| Some((m.shown(&within).into(), m.kept()?))).filter(|k| k.1.listing.0.contains_key(&within));
                        if let Some((path, kept)) = kept {
                            return (stamps, Some((module, path, Origin::Kept(kept, within))));
                        }
                        segments = shorter;
                        continue;
                    }
                    (None, None) if is_std => {
                        if let Some(m) = embedded(&module) {
                            return (stamps, Some((module, m.path.into(), Origin::Ready(Text::Squeezed(&m.text)))));
                        }
                        segments = shorter;
                        continue;
                    }
                    (None, Some(place)) if is_std => (place, place.join(segments[1..].join("/")).with_added_extension("dream")),
                    (None, _) => (root.as_path(), root.join(segments.join("/")).with_added_extension("dream")),
                };
                let stamp = Stamp::of(&path);
                let is_file = stamp.is_file();
                stamps.push(stamp);
                let is_open = texts.contains_key(&path);
                if is_file && !is_open && let Some(other) = spellings.differs_in(folder, &path) {
                    stamps.push(other);
                    segments = shorter;
                    continue;
                }
                if is_file || is_open {
                    return (stamps, Some((module, path, Origin::Loose)));
                }
                segments = shorter;
            }
            (stamps, None)
        });
        let mut new: Vec<(String, PathBuf, Origin)> = vec![];
        for (stamps, module) in results {
            self.loaded.stamps.extend(stamps);
            new.extend(module.filter(|m| self.requested.insert(m.0.clone())));
        }
        let read = |(_, path, origin): &(String, PathBuf, Origin)| match origin {
            Origin::Ready(text) => Ok(text.clone()),
            Origin::Kept(kept, within) => text_of(kept, within),
            Origin::Loose => Loader::read(texts, path),
        };
        let read = par_map(new.len(), 4, |i| read(&new[i]));
        #[cfg(test)]
        self.read.lock().unwrap().extend(new.iter().map(|m| m.0.clone()));
        new.into_iter().zip(read).map(|((module, path, _), text)| Ok((module, Found { path, text: text? }))).collect()
    }

    fn parse(&mut self, found: Vec<(String, Found)>) -> Vec<Vec<String>> {
        let sources = &mut self.loaded.sources;
        let is_placed = !self.prebuilt && self.loaded.std_is_built_in;
        let place_of = |module: &str| index_of(module).filter(|_| is_placed).map(|i| FileId(i as u32));
        let files: Vec<FileId> = found.into_iter().map(|(module, f)| place_of(&module).unwrap_or_else(|| sources.add(f.path, module, f.text))).collect();
        let all = Work { before: self.parsed, names_all: true, ..Work::of(self.parsed + files.len(), "files") };
        self.parsed = all.total;
        let sources = &self.loaded.sources;
        let parsed = counted(all, &|i| sources.file(files[i as usize]).module.clone(), |count| par_map_large(files.len(), |i| {
            let _busy = count.at(i as u32);
            let file = sources.file(files[i]);
            let folds = self.folds && !is_run_by_compilers(&file.module);
            let (mut ast, diags) = if folds { dream_parse::parse_folded(files[i], file) } else { dream_parse::parse_file(files[i], file) };
            let paths = imports(&ast, &ast.root);
            ast.speaks_c &= !file.module.starts_with("std.");
            let sheet = if place_of(&file.module).is_some() { Sheet::as_written(ast, written(sources, files[i])) } else { ast.into() };
            (sheet, diags, reached(&sources.packages, &file.module, paths))
        }));
        let mut all = vec![];
        for (file, (ast, diags, paths)) in files.into_iter().zip(parsed) {
            match self.loaded.asts.get_mut(file.0 as usize) {
                Some(place) => *place = ast,
                None => self.loaded.asts.push(ast),
            }
            self.loaded.diags.extend(diags);
            all.extend(paths);
        }
        self.missing(all)
    }

    fn missing(&self, paths: Vec<Vec<String>>) -> Vec<Vec<String>> {
        let mut seen = FxHashSet::default();
        paths.into_iter().filter(|path| seen.insert(path.clone()) && !self.requested.contains(&path.join("."))).collect()
    }

    pub fn follow_again(&mut self, files: Vec<(String, Found)>, mut imports_of: impl FnMut(&str, &Found) -> Option<Vec<Vec<&'static str>>>) -> Option<Vec<(String, Found)>> {
        self.prebuilt = true;
        self.requested.extend(files.iter().map(|f| f.0.clone()));
        let (mut found, mut all) = (files, vec![]);
        self.add_proofs(&mut found).ok()?;
        while !found.is_empty() {
            let paths: Option<Vec<_>> = found.iter().map(|(module, f)| Some(reached(&self.loaded.sources.packages, module, imports_of(module, f)?))).collect();
            all.append(&mut found);
            let wanted = self.missing(paths?.concat());
            found = self.find(&wanted).ok()?;
            self.add_proofs(&mut found).ok()?;
        }
        Some(all)
    }
}

pub fn text_of(kept: &Kept, within: &str) -> Result<Text, String> {
    let bytes = kept.read(within)?.unwrap_or_default();
    String::from_utf8(bytes).map(Into::into).map_err(|_| format!("cannot read {}: it is not UTF-8", kept.path(within).display()))
}

fn reached(packages: &Packages, from: &str, paths: Vec<Vec<&str>>) -> Vec<Vec<String>> {
    let to = |path: Vec<&str>| match packages.reach(from, path[0]) {
        Reach::Module(first) => Some(std::iter::once(first.into_owned()).chain(path[1..].iter().map(|p| p.to_string())).collect()),
        _ => None,
    };
    paths.into_iter().filter_map(to).collect()
}

pub fn imports(ast: &Ast, items: &[ItemId]) -> Vec<Vec<&'static str>> {
    let mut paths = vec![];
    if ast.speaks_c {
        paths.push(vec!["std", "c"]);
    }
    if items.iter().any(|i| matches!(ast.items[*i].kind, ItemKind::Test { params, .. } if !params.is_empty())) {
        paths.push(vec!["std", "fuzz"]);
    }
    for item in items {
        if let ItemKind::Use(tree) = &ast.items[*item].kind {
            use_path(ast, tree, &mut vec![], &mut paths);
        }
    }
    paths.extend(imports_within(ast, items));
    paths
}

pub fn imports_within(ast: &Ast, items: &[ItemId]) -> Vec<Vec<&'static str>> {
    let is_use = |item: &Item| matches!(item.kind, ItemKind::Use(_));
    let everywhere = ast.items.raw.iter().filter(|i| is_use(i)).count();
    let mut paths = vec![];
    if everywhere == ast.root.iter().filter(|i| is_use(&ast.items[**i])).count() {
        return paths;
    }
    let around: Vec<Span> = items.iter().map(|i| &ast.items[*i]).filter(|i| !is_use(i)).map(|i| i.span).collect();
    for item in &ast.items.raw {
        if let ItemKind::Use(tree) = &item.kind
            && around.iter().any(|a| a.lo <= item.span.lo && item.span.hi <= a.hi)
        {
            use_path(ast, tree, &mut vec![], &mut paths);
        }
    }
    paths
}

pub fn of_units(asts: &[Sheet], units: &[Unit], imports: impl Fn(&Ast, &[ItemId]) -> Vec<Vec<&'static str>>) -> Vec<Vec<&'static str>> {
    let of_one = |units: &[Unit]| imports(&asts[units[0].ast], &units.iter().map(|u| u.item).collect::<Vec<_>>());
    units.chunk_by(|a, b| a.ast == b.ast).flat_map(of_one).collect()
}

pub fn all_of_std() -> Vec<String> {
    MODULES.iter().map(|m| m.name.to_owned()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load(root: &Path, files: &[(PathBuf, String)]) -> Loaded {
        let mut loader = Loader::new(root, None, Loaded::default());
        loader.load(files, &[]).unwrap();
        loader.loaded
    }

    #[test]
    fn the_modules_of_std_are_the_files_they_were_made_of() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for m in &MODULES {
            let text = Text::Squeezed(&m.text);
            assert_eq!(text.len(), std::fs::metadata(root.join(m.path)).unwrap().len() as usize, "{}", m.path);
            assert!(*text == *std::fs::read_to_string(root.join(m.path)).unwrap(), "{}", m.path);
        }
        assert!(MODULES.is_sorted_by(|a, b| a.name < b.name));
    }

    #[test]
    fn follows_uses_to_files() {
        let dir = std::env::temp_dir().join(format!("dream-modules-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("net/http")).unwrap();
        let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
        write("main.dream", "use net.http.{Request, get as fetch}\nuse util\nuse missing.thing\nfn main() {}\n");
        write("util.dream", "use net.http.client.connect\nuse main\n");
        write("net/http.dream", "pub struct Request { a: i32 }\npub fn get() {}\n");
        write("net/http/client.dream", "pub fn connect() {}\n");
        let user_modules = || {
            let loaded = load(&dir, &[(dir.join("main.dream"), "main".into())]);
            let user: Vec<String> = loaded.sources.files.iter().map(|f| f.module.clone()).filter(|m| !m.starts_with("std")).collect();
            assert!(loaded.stamps.iter().any(|s| s.path == dir.join("missing/thing.dream") && s.state.is_none()));
            assert_eq!(loaded.asts.len(), loaded.sources.files.len());
            user
        };
        for _ in 0..20 {
            assert_eq!(user_modules(), ["main", "net.http", "util", "net.http.client"]);
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_std_that_is_not_prepared_has_all_of_its_modules() {
        let dir = std::env::temp_dir().join(format!("dream-all-of-std-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.dream"), "use std.text\nfn main() {}\n").unwrap();
        let loaded = load(&dir, &[(dir.join("main.dream"), "main".into())]);
        std::fs::remove_dir_all(&dir).unwrap();
        let read = loaded.asts.iter().map(|a| loaded.sources.file(a.file.0)).filter(|f| f.module.starts_with("std."));
        let mut names: Vec<&str> = read.map(|f| &*f.module).collect();
        names.sort_unstable();
        assert_eq!(names, all_of_std());
        assert!(loaded.asts.iter().filter(|a| !a.root.is_empty()).count() > names.len() / 2);
    }

    #[test]
    fn a_module_is_found_under_its_own_spelling() {
        let dir = std::env::temp_dir().join(format!("dream-spelling-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("engine")).unwrap();
        let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
        write("main.dream", "use engine.Renderer\nuse engine.{Renderer as R, Other}\nuse Engine.renderer\nfn main() {}\n");
        write("engine.dream", "pub use engine.renderer.Renderer\npub struct Other\n");
        write("engine/renderer.dream", "pub struct Renderer { a: i32 }\n");
        let loaded = load(&dir, &[(dir.join("main.dream"), "main".into())]);
        let user: Vec<&str> = loaded.sources.files.iter().map(|f| &f.module[..]).filter(|m| !m.starts_with("std")).collect();
        assert_eq!(user, ["main", "engine", "engine.renderer"]);

        let spellings = Spellings::default();
        let as_on_disk = |file: &str| spellings.is_as_on_disk(&dir, &dir.join(file));
        assert!(as_on_disk("engine/renderer.dream") && as_on_disk("engine.dream"));
        for other in ["engine/Renderer.dream", "Engine/renderer.dream", "ENGINE.dream", "engine/renderer.Dream"] {
            assert!(!as_on_disk(other), "{other}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_module_of_which_many_names_are_used_is_read_once() {
        let place = std::env::temp_dir().join(format!("dream-read-once-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let names: Vec<String> = (0..30).map(|i| format!("side_{i}")).collect();
        let functions: String = names.iter().map(|n| format!("pub fn {n}() -> i32 {{ 1 }}\n")).collect();
        std::fs::write(place.join("shapes.dream"), functions).unwrap();
        std::fs::write(place.join("lines.dream"), format!("use shapes.{{{}}}\npub fn line() -> i32 {{ side_0() }}\n", names.join(", "))).unwrap();
        std::fs::write(place.join("main.dream"), format!("use lines.line\nuse shapes.{{{}}}\nfn main() {{ _ = line() + side_1() }}\n", names.join(", "))).unwrap();
        let mut loader = Loader::new(&place, None, Loaded::default());
        let loaded = loader.load(&[(place.join("main.dream"), "main".into())], &[]);
        std::fs::remove_dir_all(&place).unwrap();
        loaded.unwrap();
        let mut own = loader.read.into_inner().unwrap();
        own.retain(|m| !m.starts_with("std."));
        own.sort();
        assert_eq!(own, ["lines", "shapes"]);
    }
}
