use dream_ast::token::TokenKind;
use dream_ast::{Ast, ItemId, ItemKind, Token, UseTree};
use dream_base::par::par_map;
use dream_base::{Diag, FileId, FxHashSet, List, SourceMap, Symbol};
use dream_expand::Expanded;
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub struct Embedded {
    name: &'static str,
    path: &'static str,
    text: &'static str,
    tokens: &'static [u8],
    needs: u16,
}

include!(concat!(env!("OUT_DIR"), "/std_modules.rs"));

pub const PRELUDE: &str = "std.prelude";

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Stamp {
    pub path: PathBuf,
    pub state: Option<FileState>,
}
impl Stamp {
    pub fn of(path: &Path) -> Stamp {
        Stamp { path: path.into(), state: FileState::of(path) }
    }
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileState {
    pub modified: (i64, i64),
    pub size: u64,
    pub inode: u64,
}
impl FileState {
    pub fn of(path: &Path) -> Option<FileState> {
        use std::os::unix::fs::MetadataExt;
        let m = std::fs::metadata(path).ok().filter(|m| m.is_file())?;
        Some(FileState { modified: (m.mtime(), m.mtime_nsec()), size: m.size(), inode: m.ino() })
    }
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
    prelude_imports: Vec<ItemId>,
    root: PathBuf,
    std_override: Option<PathBuf>,
    mentions: Vec<u16>,
    optional: u16,
    requested: FxHashSet<String>,
}

struct Found {
    path: PathBuf,
    text: Arc<str>,
    embedded: Option<&'static Embedded>,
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

fn optional_modules(set: u16) -> impl Iterator<Item = &'static str> {
    OPTIONAL.iter().enumerate().filter(move |(i, _)| set >> i & 1 != 0).map(|(_, m)| *m)
}

fn mentions_by_symbol() -> Vec<u16> {
    let mut table = vec![];
    for (name, modules) in MENTIONS {
        let symbol = Symbol::intern(name).0 as usize;
        table.resize(table.len().max(symbol + 1), 0);
        table[symbol] = *modules;
    }
    table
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

impl Loader {
    pub fn new(root: &Path, std: Option<PathBuf>, all_of_std: bool) -> Loader {
        let std_override = std.or_else(|| std::env::var_os("DREAM_STD").map(PathBuf::from));
        let optional = if all_of_std || std_override.is_some() { 0 } else { (1 << OPTIONAL.len()) - 1 };
        Loader { root: root.into(), std_override, mentions: mentions_by_symbol(), optional, requested: Default::default(), loaded: Loaded::default(), prelude_imports: vec![] }
    }

    pub fn load(&mut self, files: &[(PathBuf, String)], modules: &[String]) -> Result<(), String> {
        let read = |(path, module): &(PathBuf, String)| {
            let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            Ok((path.clone(), module.clone(), text.into()))
        };
        self.load_texts(files.iter().map(read).collect::<Result<_, String>>()?, modules)
    }

    pub fn load_texts(&mut self, files: Vec<(PathBuf, String, Arc<str>)>, modules: &[String]) -> Result<(), String> {
        let mut found = vec![];
        for (path, module, text) in files {
            self.requested.insert(module.clone());
            found.push((module, Found { path, text, embedded: None }));
        }
        let mut wanted: Vec<Vec<String>> = modules.iter().map(|m| split(m)).collect();
        wanted.push(split(PRELUDE));
        self.follow(found, wanted)
    }

    pub fn load_mentioned_by(&mut self, generated: &[&[Token]]) -> Result<(), String> {
        let needs = generated.iter().fold(0, |all, tokens| all | mentioned(tokens, &self.mentions)) & self.optional;
        self.optional &= !needs;
        self.follow(vec![], optional_modules(needs).map(split).collect())
    }

    pub fn expand_from(&mut self, first: &mut usize, record: bool) -> Result<Expanded, String> {
        let written: Vec<usize> = self.loaded.asts.iter().map(|a| a.tokens.len()).collect();
        let Loaded { asts, sources, .. } = &mut self.loaded;
        let expanded = dream_expand::expand_with(asts, sources, dream_expand::Options { first: *first, record, ..Default::default() });
        *first = written.len();
        if expanded.count > 0 && !expanded.diags.iter().any(Diag::is_error) {
            let generated: Vec<Vec<Token>> = asts.iter().zip(written).map(|(a, n)| a.tokens[n..].to_vec()).collect();
            self.load_mentioned_by(&generated.iter().map(Vec::as_slice).collect::<Vec<_>>())?;
        }
        Ok(expanded)
    }

    fn follow(&mut self, mut found: Vec<(String, Found)>, mut wanted: Vec<Vec<String>>) -> Result<(), String> {
        loop {
            found.extend(self.find(&wanted)?);
            if found.is_empty() {
                self.drop_unloaded_prelude_imports();
                return Ok(());
            }
            wanted = self.parse(std::mem::take(&mut found));
        }
    }

    fn find(&mut self, wanted: &[Vec<String>]) -> Result<Vec<(String, Found)>, String> {
        let root = &self.root;
        let std_override = self.std_override.as_deref();
        let results = par_map(wanted.len(), 4, |i| {
            let mut stamps = vec![];
            let mut segments = &wanted[i][..];
            while !segments.is_empty() {
                let module = segments.join(".");
                let is_std = segments[0] == "std";
                let path = match (is_std, std_override) {
                    (true, None) => match embedded(&module) {
                        Some(m) => return (stamps, Lookup::Module(module, Found { path: m.path.into(), text: m.text.into(), embedded: Some(m) })),
                        None => {
                            segments = &segments[..segments.len() - 1];
                            continue;
                        }
                    },
                    (true, Some(dir)) => dir.join(segments[1..].join("/")),
                    (false, _) => root.join(segments.join("/")),
                };
                let path = path.with_added_extension("dream");
                let state = FileState::of(&path);
                stamps.push(Stamp { path: path.clone(), state });
                if state.is_some() {
                    let lookup = match std::fs::read_to_string(&path) {
                        Ok(text) => Lookup::Module(module, Found { path, text: text.into(), embedded: None }),
                        Err(e) => Lookup::Failed(format!("cannot read {}: {e}", path.display())),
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
        let mut origins = vec![];
        for (module, f) in found {
            origins.push((module == PRELUDE, f.embedded));
            self.loaded.sources.add(f.path, module, f.text);
        }
        let sources = &self.loaded.sources;
        let (mentions, optional) = (&self.mentions, self.optional);
        let parsed = par_map(sources.files.len() - first, 1, |i| {
            let id = FileId((first + i) as u32);
            let file = sources.file(id);
            let (is_prelude, embedded) = origins[i];
            let (ast, diags) = match embedded.filter(|e| !e.tokens.is_empty()) {
                Some(e) => dream_parse::parse_lexed(id, dream_parse::packed::unpack(e.tokens, file.base), true),
                None => dream_parse::parse_file(id, file),
            };
            let mut paths = vec![];
            for item in &ast.root {
                if let ItemKind::Use(tree) = &ast.items[*item].kind {
                    use_path(&ast, tree, &mut vec![], &mut paths);
                }
            }
            let needs = match embedded {
                Some(e) => e.needs,
                None if is_prelude => 0,
                None => mentioned(&ast.tokens, mentions),
            } & optional;
            if is_prelude {
                paths.retain(|p| !optional_modules(optional).any(|m| is_within(p, m)));
            }
            (ast, diags, paths, needs)
        });
        let mut wanted = vec![];
        let mut seen = FxHashSet::default();
        let mut needs = 0;
        for (ast, diags, paths, needed) in parsed {
            needs |= needed;
            self.loaded.asts.push(ast);
            self.loaded.diags.extend(diags);
            for path in paths {
                let path: Vec<String> = path.into_iter().map(str::to_owned).collect();
                if seen.insert(path.clone()) && !self.requested.contains(&path.join(".")) {
                    wanted.push(path);
                }
            }
        }
        self.optional &= !needs;
        wanted.extend(optional_modules(needs).map(split));
        wanted
    }

    fn drop_unloaded_prelude_imports(&mut self) {
        let Some(prelude) = self.loaded.sources.files.iter().position(|f| f.module == PRELUDE) else { return };
        let ast = &mut self.loaded.asts[prelude];
        if self.prelude_imports.is_empty() {
            self.prelude_imports = ast.root.clone();
        }
        let absent: Vec<&str> = OPTIONAL.iter().copied().filter(|m| !self.requested.contains(*m)).collect();
        let is_loaded = |item: &ItemId| {
            let ItemKind::Use(tree) = &ast.items[*item].kind else { return true };
            let mut paths = vec![];
            use_path(ast, tree, &mut vec![], &mut paths);
            !paths.iter().any(|p| absent.iter().any(|m| is_within(p, m)))
        };
        ast.root = self.prelude_imports.iter().copied().filter(is_loaded).collect();
    }
}

fn is_within(path: &[&str], module: &str) -> bool {
    module.split('.').enumerate().all(|(i, segment)| path.get(i) == Some(&segment))
}

fn mentioned(tokens: &[Token], mentions: &[u16]) -> u16 {
    let of = |t: &Token| match t.kind {
        TokenKind::Ident => mentions.get(t.val as usize).copied().unwrap_or(0),
        TokenKind::Float => FLOAT,
        _ => 0,
    };
    tokens.iter().fold(0, |all, t| all | of(t))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load(root: &Path, all_of_std: bool, files: &[(PathBuf, String)], modules: &[String]) -> Loaded {
        let mut loader = Loader::new(root, None, all_of_std);
        loader.load(files, modules).unwrap();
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
            let loaded = load(&dir, false, &[(dir.join("main.dream"), "main".into())], &[]);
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

    fn std_modules(text: &str, all_of_std: bool) -> Vec<String> {
        static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let file = std::env::temp_dir().join(format!("dream-std-{}-{n}.dream", std::process::id()));
        std::fs::write(&file, text).unwrap();
        let loaded = load(Path::new("."), all_of_std, &[(file.clone(), "main".into())], &[]);
        std::fs::remove_file(&file).unwrap();
        loaded.sources.files.iter().map(|f| f.module.clone()).filter(|m| m.starts_with("std")).collect()
    }

    #[test]
    fn prelude_modules_load_when_something_of_theirs_is_mentioned() {
        assert_eq!(OPTIONAL.len(), 13, "a module that was optional can now be reached without being mentioned");
        let hello = std_modules("fn main() { print(\"hi\") }", false);
        assert!(OPTIONAL.iter().all(|m| !hello.contains(&m.to_string())), "{hello:?}");
        assert!(["std.prelude", "std.str", "std.fmt"].iter().all(|m| hello.contains(&m.to_string())), "{hello:?}");
        let all = std_modules("fn main() {}", true);
        assert!(OPTIONAL.iter().all(|m| all.contains(&m.to_string())));
        for (text, module) in [
            ("let x = 1.5", "std.float"),
            ("let x = regex! { a }", "std.regex"),
            ("let x = html! { a }", "std.html"),
            ("let x = sql! { a }", "std.sql"),
            ("let x: f32 = y", "std.float"),
            ("print(\"{3.to_f64()}\")", "std.float"),
            ("print(\"{a} {b.sin():4}\")", "std.math"),
            ("xs.sort()", "std.sort"),
            ("let m = Map.new()", "std.map"),
            ("x.to_json()", "std.json"),
            ("Fs.read(p)", "std.os"),
            ("Rand.u64()", "std.rand"),
            ("Io.yield()", "std.task"),
            ("xs.par_map(f)", "std.thread"),
        ] {
            let loaded = std_modules(&format!("fn main() {{ {text} }}"), false);
            assert!(loaded.contains(&module.to_string()), "{text}: {loaded:?}");
        }
        assert!(std_modules("@derive(Eq, Debug) struct A { a: i32 }", false).contains(&"std.derive".to_string()));
        assert!(std_modules("@derive(Json) struct A { a: i32 }", false).contains(&"std.json".to_string()));
    }

    #[test]
    fn embedded_tokens_are_present_for_all_of_std() {
        for m in MODULES {
            assert!(!m.tokens.is_empty(), "{} has lexical errors", m.name);
        }
    }

    #[test]
    fn every_std_module_checks_alike_with_and_without_the_optional_ones() {
        let errors = |all_of_std: bool, wanted: &[String]| {
            let loaded = load(Path::new("."), all_of_std, &[], wanted);
            let (_, diags) = dream_sema::check(&loaded.asts, &loaded.sources, dream_sema::Options { check_all: true, ..Default::default() });
            let sources = loaded.sources;
            let located = |d: &Diag| (sources.file(sources.file_of(d.span.lo).unwrap()).module.clone(), sources.loc(d.span.lo).map(|l| (l.line, l.col)), d.msg.clone());
            let mut errors: Vec<_> = diags.iter().map(located).collect();
            errors.sort();
            (sources.files.iter().map(|f| f.module.clone()).collect::<FxHashSet<String>>(), errors)
        };
        let every: Vec<String> = MODULES.iter().map(|m| m.name.to_owned()).collect();
        let (_, expected) = errors(true, &every);
        for m in MODULES {
            let (present, found) = errors(false, &[m.name.to_owned()]);
            let expected: Vec<_> = expected.iter().filter(|e| present.contains(&e.0)).cloned().collect();
            assert_eq!(found, expected, "when only {} is wanted", m.name);
        }
    }

    #[test]
    fn generated_code_brings_in_prelude_modules() {
        let mut loader = Loader::new(Path::new("."), None, false);
        loader.load(&[], &[]).unwrap();
        let imports = |l: &Loader| l.loaded.asts[0].root.len();
        let present = |l: &Loader| l.loaded.sources.files.iter().filter(|f| f.module == "std.map").count();
        let before = imports(&loader);
        assert_eq!(present(&loader), 0);
        let mut sources = SourceMap::default();
        let id = sources.add("generated", "generated", "Map.new()");
        loader.load_mentioned_by(&[&dream_parse::parse_file(id, sources.file(id)).0.tokens]).unwrap();
        let after = imports(&loader);
        assert_eq!(present(&loader), 1);
        assert!(after > before);
        loader.load_mentioned_by(&[]).unwrap();
        assert_eq!(imports(&loader), after);
    }
}
