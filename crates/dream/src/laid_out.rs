use dream_base::located::Located;
use crate::analysis::{Texts, module_name};
use crate::modules::{embedded, package_of, text_of};
use crate::packages::{self, Access, root_around};
use dream_ast::{Ast, ItemKind, UseTree};
use dream_base::packages::{Packages, Place, Reach};
use dream_base::{FileId, FxHashMap, SourceFile, Symbol, Text};
use dream_parse::parse_as_written;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

const HOPS: usize = 8;

pub struct Macros<'t> {
    texts: &'t Texts,
    roots: Mutex<FxHashMap<PathBuf, Arc<Packages>>>,
    known: Mutex<FxHashMap<(PathBuf, String), bool>>,
}

struct Module {
    name: String,
    ast: Ast,
    text: Text,
}

fn may_call(text: &str) -> bool {
    text.match_indices('!').any(|(i, _)| text[i + 1..].trim_start().starts_with('{'))
}

fn meant(ast: &Ast, name: Symbol, only_shown: bool) -> Option<Vec<&'static str>> {
    fn within(ast: &Ast, tree: &UseTree, name: Symbol, before: &[&'static str]) -> Option<Vec<&'static str>> {
        let path: Vec<&str> = before.iter().copied().chain(ast.idents[tree.path].iter().map(|i| i.sym.as_str())).collect();
        match tree.braced && !tree.children.is_empty() {
            true => ast.uses[tree.children].iter().find_map(|t| within(ast, t, name, &path)),
            false => (tree.alias.sym == name).then_some(path),
        }
    }
    ast.items.raw.iter().filter(|i| i.is_pub || !only_shown).find_map(|i| if let ItemKind::Use(tree) = &i.kind { within(ast, tree, name, &[]) } else { None })
}

impl<'t> Macros<'t> {
    pub fn new(texts: &'t Texts) -> Macros<'t> {
        Macros { texts, roots: Default::default(), known: Default::default() }
    }

    pub fn called_by(&self, path: &Path, id: FileId, file: &SourceFile) -> Vec<Symbol> {
        if !may_call(&file.text) {
            return vec![];
        }
        let ast = parse_as_written(id, file).0;
        let is_one = |call: &Vec<Symbol>| {
            let rest = call[1..].iter().map(|s| s.as_str());
            let whole: Vec<&str> = match meant(&ast, call[0], false) {
                Some(used) => used.into_iter().chain(rest).collect(),
                None if call.len() > 1 => call.iter().map(|s| s.as_str()).collect(),
                None => return false,
            };
            self.is_laid_out(path, &whole)
        };
        let spelled = |call: Vec<Symbol>| Symbol::intern(&call.iter().map(|s| s.as_str()).collect::<Vec<_>>().join("."));
        dream_fmt::called(&ast).into_iter().filter(is_one).map(spelled).collect()
    }

    fn is_laid_out(&self, path: &Path, wanted: &[&str]) -> bool {
        let folder = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let Ok(folder) = dream_base::system::whole(folder) else { return false };
        let file = folder.join(path.file_name().unwrap_or_default());
        let root = self.root_of(&file, &folder, wanted[0]);
        let key = (root, wanted.join("."));
        if let Some(known) = self.known.lock().unwrap().get(&key) {
            return *known;
        }
        let packages = self.packages(&key.0);
        let is_one = self.follow(&key.0, &packages, module_name(&key.0, &file), wanted.iter().map(|s| s.to_string()).collect());
        self.known.lock().unwrap().insert(key, is_one);
        is_one
    }

    fn root_of(&self, file: &Path, folder: &Path, first: &str) -> PathBuf {
        if let Some(root) = root_around(file).and_then(|r| r.parent().map(Path::to_owned)) {
            return root;
        }
        let has = |d: &&Path| d.join(first).with_added_extension("dream").located().is_file() || d.join(first).located().is_dir();
        let begins = |d: &&Path| d.join("main.dream").located().is_file();
        folder.ancestors().find(has).or_else(|| folder.ancestors().find(begins)).unwrap_or(folder).to_owned()
    }

    fn packages(&self, root: &Path) -> Arc<Packages> {
        let mut roots = self.roots.lock().unwrap();
        roots.entry(root.to_owned()).or_insert_with(|| Arc::new(packages::open(package_of(root), root, &[], Default::default(), Access::Look).unwrap_or_default())).clone()
    }

    fn follow(&self, root: &Path, packages: &Packages, mut from: String, mut wanted: Vec<String>) -> bool {
        for _ in 0..HOPS {
            let Reach::Module(first) = packages.reach(&from, &wanted[0]) else { return false };
            wanted[0] = first.into_owned();
            let Some(module) = (1..wanted.len()).rev().find_map(|n| self.module(root, packages, &wanted[..n])) else { return false };
            let rest = &wanted[module.name.split('.').count()..];
            let [name] = rest else { return false };
            let name = Symbol::intern(name);
            if dream_fmt::may_lay_out(&module.text) && dream_fmt::laid_out(&module.ast).any(|m| m == name) {
                return true;
            }
            let Some(next) = meant(&module.ast, name, true) else { return false };
            (from, wanted) = (module.name, next.into_iter().map(str::to_owned).collect());
        }
        false
    }

    fn module(&self, root: &Path, packages: &Packages, path: &[String]) -> Option<Module> {
        let name = path.join(".");
        let loose = |file: PathBuf| Some((file.clone(), self.texts.get(&file).cloned().or_else(|| std::fs::read_to_string(file.located()).ok().map(Into::into))?));
        let (path, text) = match packages.member_of(&name) {
            _ if path[0] == "std" => embedded(&name).map(|m| (PathBuf::from(&name), Text::lasting(m.text)))?,
            Some(m) => match m.place_of(&name) {
                Place::Loose(file) => loose(file)?,
                Place::Kept(within) => {
                    let kept = m.kept().filter(|k| k.listing.0.contains_key(&within))?;
                    (m.shown(&within).into(), text_of(kept, &within).ok()?)
                }
            },
            None => loose(root.join(path.join("/")).with_added_extension("dream"))?,
        };
        let id = FileId(0);
        let ast = parse_as_written(id, &SourceFile { path, module: name.clone(), text: text.clone(), base: 0 }).0;
        Some(Module { name, ast, text })
    }
}
