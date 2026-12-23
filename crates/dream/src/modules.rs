use dream_ast::{Ast, ItemId, ItemKind, UseTree};
use crate::analysis::Texts;
use crate::library::cache_directory;
use dream_base::source::MADE;
use dream_base::par::{par_map, par_map_large};
use dream_base::{Diag, FileId, FxHashSet, List, SourceMap, StableHasher};
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub struct Embedded {
    name: &'static str,
    path: &'static str,
    text: &'static str,
}

include!(concat!(env!("OUT_DIR"), "/std_modules.rs"));

pub fn on_disk(embedded: &Path) -> Option<PathBuf> {
    let name = embedded.strip_prefix("std").ok()?;
    let mut h = StableHasher::default();
    MODULES.iter().for_each(|m| _ = h.str(m.path).str(m.text));
    let directory = cache_directory()?.join(format!("std-{:?}", h.finish()));
    if !directory.is_dir() {
        let new = directory.with_extension(std::process::id().to_string());
        for m in MODULES {
            let file = new.join(Path::new(m.path).strip_prefix("std").ok()?);
            std::fs::create_dir_all(file.parent()?).ok()?;
            std::fs::write(&file, m.text).ok()?;
        }
        if std::fs::rename(&new, &directory).is_err() {
            let _ = std::fs::remove_dir_all(&new);
        }
    }
    Some(directory.join(name)).filter(|f| f.is_file())
}

pub fn is_other_std(directory: &Path) -> bool {
    MODULES.iter().any(|m| m.path.strip_prefix("std/").is_some_and(|name| std::fs::read_to_string(directory.join(name)).is_ok_and(|t| t != m.text) || !directory.join(name).exists()))
}

pub const PRELUDE: &str = "std.prelude";

pub use dream_base::package::{FileState, Package, Stamp};

pub fn proven_by(file: &Path) -> Option<PathBuf> {
    let name = file.file_name()?.to_str()?.strip_suffix(dream_sema::PROOF_FILE)?;
    Some(file.with_file_name(format!("{name}.dream"))).filter(|f| f.is_file())
}

#[derive(Default)]
pub struct Loaded {
    pub sources: SourceMap,
    pub asts: Vec<Ast>,
    pub diags: Vec<Diag>,
    pub stamps: Vec<Stamp>,
}

pub struct Loader {
    pub loaded: Loaded,
    root: PathBuf,
    std_override: Option<PathBuf>,
    prebuilt: bool,
    requested: FxHashSet<String>,
    texts: Texts,
}

pub struct Found {
    pub path: PathBuf,
    pub text: Arc<str>,
}

enum Lookup {
    Module(String, Found),
    Failed(String),
    Absent,
}

fn embedded(module: &str) -> Option<&'static Embedded> {
    MODULES.binary_search_by_key(&module, |m| m.name).ok().map(|i| &MODULES[i])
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
    pub fn new(root: &Path, std_override: Option<PathBuf>, loaded: Loaded) -> Loader {
        Loader { root: root.into(), std_override, prebuilt: !loaded.asts.is_empty(), requested: Default::default(), texts: Texts::default(), loaded }
    }
    pub fn with_texts(self, texts: Texts) -> Loader {
        Loader { texts, ..self }
    }
    fn read(texts: &Texts, path: &Path) -> Result<Arc<str>, String> {
        match texts.get(path) {
            Some(text) => Ok(text.clone()),
            None => std::fs::read_to_string(path).map(Into::into).map_err(|e| format!("cannot read {}: {e}", path.display())),
        }
    }

    pub fn load(&mut self, files: &[(PathBuf, String)], modules: &[String]) -> Result<(), String> {
        let read = |(path, module): &(PathBuf, String)| {
            Ok((path.clone(), module.clone(), Loader::read(&self.texts, path)?))
        };
        self.load_texts(files.iter().map(read).collect::<Result<_, String>>()?, modules)
    }

    pub fn load_texts(&mut self, files: Vec<(PathBuf, String, Arc<str>)>, modules: &[String]) -> Result<(), String> {
        let texts = self.texts.iter().map(|(p, t)| (p.clone(), t.clone()));
        self.loaded.sources.package = Arc::new(Package::new(package_of(&self.root), texts));
        let mut found = vec![];
        for (path, module, text) in files {
            self.requested.insert(module.clone());
            found.push((module, Found { path, text }));
        }
        let mut wanted: Vec<Vec<String>> = modules.iter().map(|m| split(m)).collect();
        if !self.prebuilt {
            wanted.push(split(PRELUDE));
        }
        self.follow(found, wanted)
    }

    fn follow(&mut self, mut found: Vec<(String, Found)>, mut wanted: Vec<Vec<String>>) -> Result<(), String> {
        loop {
            found.extend(self.find(&wanted)?);
            self.add_proofs(&mut found)?;
            if found.is_empty() {
                return Ok(());
            }
            let size: usize = found.iter().map(|f| f.1.text.len() + 1).sum();
            if self.loaded.sources.end() as usize + size >= MADE as usize {
                return Err("the source files are larger than 1 GiB together".into());
            }
            wanted = self.parse(std::mem::take(&mut found));
        }
    }

    fn add_proofs(&mut self, found: &mut Vec<(String, Found)>) -> Result<(), String> {
        let mut proofs = vec![];
        for (module, f) in found.iter() {
            let embedded = self.std_override.is_none() && module.starts_with("std.");
            let Some(name) = f.path.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_suffix(".dream")).filter(|n| !embedded && !n.contains(".proof")) else { continue };
            let path = f.path.with_file_name(format!("{name}{}", dream_sema::PROOF_FILE));
            let state = FileState::of(&path);
            self.loaded.stamps.push(Stamp { path: path.clone(), state });
            if state.is_some() || self.texts.contains_key(&path) {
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
        let results = par_map(wanted.len(), 4, |i| {
            let mut stamps = vec![];
            let mut segments = &wanted[i][..];
            while !segments.is_empty() {
                let is_std = segments[0] == "std";
                if is_std && prebuilt {
                    break;
                }
                let module = segments.join(".");
                let path = match (is_std, std_override) {
                    (true, None) => match embedded(&module) {
                        Some(m) => return (stamps, Lookup::Module(module, Found { path: m.path.into(), text: m.text.into() })),
                        None => {
                            segments = &segments[..segments.len() - 1];
                            continue;
                        }
                    },
                    (true, Some(dir)) => dir.join(segments[1..].join("/")),
                    (false, _) => root.join(segments.join("/")),
                };
                let path = path.with_added_extension("dream");
                let stamp = Stamp::of(&path);
                let is_file = stamp.is_file();
                stamps.push(stamp);
                if is_file || texts.contains_key(&path) {
                    let lookup = match Loader::read(texts, &path) {
                        Ok(text) => Lookup::Module(module, Found { path, text }),
                        Err(message) => Lookup::Failed(message),
                    };
                    return (stamps, lookup);
                }
                segments = &segments[..segments.len() - 1];
            }
            (stamps, Lookup::Absent)
        });
        let mut found = vec![];
        for (stamps, lookup) in results {
            self.loaded.stamps.extend(stamps);
            match lookup {
                Lookup::Module(module, f) if self.requested.insert(module.clone()) => found.push((module, f)),
                Lookup::Failed(message) => return Err(message),
                _ => {}
            }
        }
        Ok(found)
    }

    fn parse(&mut self, found: Vec<(String, Found)>) -> Vec<Vec<String>> {
        let first = self.loaded.sources.files.len();
        for (module, f) in found {
            self.loaded.sources.add(f.path, module, f.text);
        }
        let sources = &self.loaded.sources;
        let parsed = par_map_large(sources.files.len() - first, |i| {
            let id = FileId((first + i) as u32);
            let file = sources.file(id);
            let (mut ast, diags) = dream_parse::parse_file(id, file);
            let paths = imports(&ast, &ast.root);
            ast.speaks_c &= !file.module.starts_with("std.");
            (ast, diags, paths)
        });
        let mut all = vec![];
        for (ast, diags, paths) in parsed {
            self.loaded.asts.push(ast);
            self.loaded.diags.extend(diags);
            all.extend(paths);
        }
        self.missing(all)
    }

    fn missing(&self, paths: Vec<Vec<&'static str>>) -> Vec<Vec<String>> {
        let mut seen = FxHashSet::default();
        let all = paths.into_iter().map(|path| path.into_iter().map(str::to_owned).collect::<Vec<String>>());
        all.filter(|path| seen.insert(path.clone()) && !self.requested.contains(&path.join("."))).collect()
    }

    pub fn follow_again(&mut self, files: Vec<(String, Found)>, mut imports_of: impl FnMut(&str, &Found) -> Option<Vec<Vec<&'static str>>>) -> Option<Vec<(String, Found)>> {
        self.prebuilt = true;
        self.requested.extend(files.iter().map(|f| f.0.clone()));
        let (mut found, mut all) = (files, vec![]);
        self.add_proofs(&mut found).ok()?;
        while !found.is_empty() {
            let paths: Option<Vec<_>> = found.iter().map(|(module, f)| imports_of(module, f)).collect();
            all.append(&mut found);
            let wanted = self.missing(paths?.concat());
            found = self.find(&wanted).ok()?;
            self.add_proofs(&mut found).ok()?;
        }
        Some(all)
    }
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
    paths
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
}
