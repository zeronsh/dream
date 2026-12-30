use dream_base::located::Located;
use crate::analysis::{Texts, module_name};
use crate::library::Library;
use crate::modules::{Loaded, Loader, embedded, package_of, text_of};
use crate::packages::{self, Access, root_around};
use dream_ast::{Ast, ItemKind, UseTree};
use dream_base::packages::{Packages, Place, Reach};
use dream_base::par::par_map;
use dream_base::{Diag, FileId, FxHashMap, SourceFile, Symbol, Text};
use dream_expand::{Functions, Known};
use dream_fmt::{Formatted, LIMIT, LaidOut, Lays, Left, Marks};
use dream_parse::parse_as_written;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

const HOPS: usize = 8;

#[derive(Clone)]
enum By {
    Fmt,
    Function(Maker),
}

#[derive(Clone)]
struct Maker {
    module: String,
    function: Symbol,
}

#[derive(Default)]
struct Called {
    marks: Marks,
    makers: Vec<(Symbol, Maker)>,
    root: PathBuf,
    is_own: bool,
}

pub struct Job<'a> {
    pub id: FileId,
    pub file: &'a SourceFile,
    pub range: Option<Range<usize>>,
}

pub struct Done {
    pub formatted: Result<Formatted, Diag>,
    pub left: Vec<Left>,
}

struct Macros<'t> {
    texts: &'t Texts,
    roots: Mutex<FxHashMap<PathBuf, Arc<Packages>>>,
    known: Mutex<FxHashMap<(PathBuf, String), Option<By>>>,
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

fn place_of(path: &Path) -> Option<(PathBuf, PathBuf)> {
    let folder = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let folder = dream_base::system::whole(folder).ok()?;
    Some((folder.join(path.file_name().unwrap_or_default()), folder))
}

pub fn format_all(jobs: &[Job], texts: &Texts, read_again: impl FnOnce() -> std::io::Result<()>) -> Result<Vec<Done>, String> {
    let first = plain_ones(jobs, texts);
    if first.iter().all(Option::is_some) {
        return Ok(first.into_iter().flatten().collect());
    }
    if dream_base::system::has_to_start_again() {
        read_again().map_err(|e| format!("cannot start again: {e}"))?;
        dream_base::system::start_again_at_fixed_addresses();
    }
    dream_base::symbol::forget_all();
    let Library { mut loaded, names, .. } = Library::for_formats()?;
    let macros = Macros::new(texts);
    let mut roots: Vec<(PathBuf, Vec<(usize, Called)>)> = vec![];
    for (i, _) in first.iter().enumerate().filter(|f| f.1.is_none()) {
        let called = macros.called_by(&jobs[i].file.path, jobs[i].id, jobs[i].file);
        match roots.iter_mut().find(|r| r.0 == called.root) {
            Some(r) => r.1.push((i, called)),
            None => roots.push((called.root.clone(), vec![(i, called)])),
        }
    }
    let mut given: FxHashMap<usize, Done> = FxHashMap::default();
    let last = roots.len() - 1;
    for (n, (root, of)) in roots.into_iter().enumerate() {
        let std = if n == last { std::mem::take(&mut loaded) } else { loaded.clone() };
        let called: Vec<(&Job, &Called)> = of.iter().map(|(i, called)| (&jobs[*i], called)).collect();
        given.extend(of.iter().map(|o| o.0).zip(given_by(&macros, std, &names, &root, &called)));
    }
    Ok(first.into_iter().enumerate().map(|(i, f)| f.unwrap_or_else(|| given.remove(&i).unwrap())).collect())
}

fn plain_ones(jobs: &[Job], texts: &Texts) -> Vec<Option<Done>> {
    let macros = Macros::new(texts);
    par_map(jobs.len(), 1, |i| {
        let Job { id, file, ref range } = jobs[i];
        let called = macros.called_by(&file.path, id, file);
        if !called.makers.is_empty() && !dream_parse::parse_as_written(id, file).1.iter().any(Diag::is_error) {
            return None;
        }
        let formatted = match range {
            Some(range) => dream_fmt::format_range(id, file, range.clone(), &called.marks.plain).map(|edits| only(&edits, id, file)),
            None => dream_fmt::format_with(id, file, LIMIT, &called.marks.plain),
        };
        Some(Done { formatted, left: vec![] })
    })
}

pub fn remark(file: &SourceFile, left: &Left) -> String {
    let line = file.text[..left.at].matches('\n').count() + 1;
    format!("{}:{line}: what stands in `{}!` was not laid out: {}", file.path.display(), left.name, left.why)
}

fn only(edits: &[dream_fmt::Edit], id: FileId, file: &SourceFile) -> Formatted {
    Formatted { text: dream_fmt::apply(&file.text, edits), problems: dream_parse::parse_file(id, file).1 }
}

fn given_by(macros: &Macros, std: Loaded, names: &Known, root: &Path, all: &[(&Job, &Called)]) -> Vec<Done> {
    let plainly = |why: &str| {
        let of = |(job, called): &(&Job, &Called)| Done { formatted: dream_fmt::format_with(job.id, job.file, LIMIT, &called.marks.plain), left: called.marks.given.iter().map(|name| Left { name: *name, at: 0, why: why.to_owned() }).collect() };
        all.iter().map(of).collect()
    };
    let own: Vec<(PathBuf, String, Text)> = all.iter().filter(|a| a.1.is_own).filter_map(|(job, _)| Some((job.file.path.clone(), module_name(root, &place_of(&job.file.path)?.0), job.file.text.clone()))).collect();
    let mut modules: Vec<String> = all.iter().flat_map(|a| &a.1.makers).map(|m| m.1.module.clone()).filter(|m| !own.iter().any(|o| o.1 == *m)).collect();
    modules.sort();
    modules.dedup();
    let mut loader = Loader::new(root, None, std).within(macros.packages(root)).with_texts(macros.texts.clone());
    if let Err(why) = loader.load_texts(own, &modules) {
        return plainly(&why);
    }
    let mut loaded = loader.loaded;
    dream_expand::expand_with(&mut loaded.asts, &mut loaded.sources, names, Default::default());
    dream_expand::with_functions(&loaded.asts, &loaded.sources, names, all.len(), |functions, i| {
        let (Job { id, file, range }, called) = all[i];
        let mut lays = lays(functions, called);
        let (formatted, left) = match dream_fmt::format_given(*id, file, LIMIT, &called.marks, &mut *lays) {
            Ok(done) => done,
            Err(d) => return Done { formatted: Err(d), left: vec![] },
        };
        let formatted = match range {
            Some(range) => dream_fmt::only_in(*id, file, range.clone(), &called.marks.plain, &formatted.text).map(|edits| only(&edits, *id, file)),
            None => Ok(formatted),
        };
        Done { formatted, left }
    })
}

fn lays<'a>(functions: &'a Functions, called: &'a Called) -> Box<Lays<'a>> {
    Box::new(move |name, body, width| {
        let maker = &called.makers.iter().find(|m| m.0 == name).ok_or("nobody knows its function")?.1;
        let piece = |text: &str, width: usize, indent: usize| dream_fmt::laid_out_piece(text, width, indent, &called.marks, &mut *lays(functions, called));
        functions.lay_out(&maker.module, maker.function, body, width, &piece).map(|(text, free)| LaidOut { text, free })
    })
}

impl<'t> Macros<'t> {
    fn new(texts: &'t Texts) -> Macros<'t> {
        Macros { texts, roots: Default::default(), known: Default::default() }
    }

    fn called_by(&self, path: &Path, id: FileId, file: &SourceFile) -> Called {
        let mut out = Called::default();
        if !may_call(&file.text) {
            return out;
        }
        let ast = parse_as_written(id, file).0;
        let own: Vec<_> = if dream_fmt::may_lay_out(&file.text) { dream_fmt::laid_out(&ast).filter_map(|(name, by)| Some((name, by?))).collect() } else { vec![] };
        for call in dream_fmt::called(&ast) {
            let rest = call[1..].iter().map(|s| s.as_str());
            let name = Symbol::intern(&call.iter().map(|s| s.as_str()).collect::<Vec<_>>().join("."));
            let of_the_file = own.iter().find(|o| o.0 == name);
            let found = match meant(&ast, call[0], false) {
                _ if of_the_file.is_some() => self.of_the_file(path, of_the_file.unwrap().1),
                Some(used) => self.by(path, &used.into_iter().chain(rest).collect::<Vec<_>>()),
                None if call.len() > 1 => self.by(path, &call.iter().map(|s| s.as_str()).collect::<Vec<_>>()),
                None => None,
            };
            match found {
                Some((_, By::Fmt)) => out.marks.plain.push(name),
                Some((root, By::Function(maker))) if out.makers.is_empty() || out.root == root => {
                    out.is_own |= of_the_file.is_some();
                    out.root = root;
                    out.marks.given.push(name);
                    out.makers.push((name, maker));
                }
                _ => {}
            }
        }
        out
    }

    fn of_the_file(&self, path: &Path, function: Symbol) -> Option<(PathBuf, By)> {
        let (file, folder) = place_of(path)?;
        let root = self.root_of(&file, &folder, None);
        let module = module_name(&root, &file);
        Some((root, By::Function(Maker { module, function })))
    }

    fn by(&self, path: &Path, wanted: &[&str]) -> Option<(PathBuf, By)> {
        let (file, folder) = place_of(path)?;
        let root = self.root_of(&file, &folder, Some(wanted[0]));
        let key = (root, wanted.join("."));
        let known = self.known.lock().unwrap().get(&key).cloned();
        let by = known.unwrap_or_else(|| {
            let by = self.follow(&key.0, &self.packages(&key.0), module_name(&key.0, &file), wanted.iter().map(|s| s.to_string()).collect());
            self.known.lock().unwrap().insert(key.clone(), by.clone());
            by
        });
        Some((key.0, by?))
    }

    fn root_of(&self, file: &Path, folder: &Path, first: Option<&str>) -> PathBuf {
        if let Some(root) = root_around(file).and_then(|r| r.parent().map(Path::to_owned)) {
            return root;
        }
        let has = |d: &&Path| first.is_some_and(|first| d.join(first).with_added_extension("dream").located().is_file() || d.join(first).located().is_dir());
        let begins = |d: &&Path| d.join("main.dream").located().is_file();
        folder.ancestors().find(has).or_else(|| folder.ancestors().find(begins)).unwrap_or(folder).to_owned()
    }

    fn packages(&self, root: &Path) -> Arc<Packages> {
        let mut roots = self.roots.lock().unwrap();
        roots.entry(root.to_owned()).or_insert_with(|| Arc::new(packages::open(package_of(root), root, &[], Default::default(), Access::Look).unwrap_or_default())).clone()
    }

    fn follow(&self, root: &Path, packages: &Packages, mut from: String, mut wanted: Vec<String>) -> Option<By> {
        for _ in 0..HOPS {
            let Reach::Module(first) = packages.reach(&from, &wanted[0]) else { return None };
            wanted[0] = first.into_owned();
            let Some(module) = (1..wanted.len()).rev().find_map(|n| self.module(root, packages, &wanted[..n])) else { return None };
            let rest = &wanted[module.name.split('.').count()..];
            let [name] = rest else { return None };
            let name = Symbol::intern(name);
            if dream_fmt::may_lay_out(&module.text) && let Some((_, by)) = dream_fmt::laid_out(&module.ast).find(|m| m.0 == name) {
                return Some(by.map_or(By::Fmt, |function| By::Function(Maker { module: module.name, function })));
            }
            let Some(next) = meant(&module.ast, name, true) else { return None };
            (from, wanted) = (module.name, next.into_iter().map(str::to_owned).collect());
        }
        None
    }

    fn module(&self, root: &Path, packages: &Packages, path: &[String]) -> Option<Module> {
        let name = path.join(".");
        let loose = |file: PathBuf| Some((file.clone(), self.texts.get(&file).cloned().or_else(|| std::fs::read_to_string(file.located()).ok().map(Into::into))?));
        let (path, text) = match packages.member_of(&name) {
            _ if path[0] == "std" => embedded(&name).map(|m| (PathBuf::from(&name), Text::Squeezed(&m.text)))?,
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
