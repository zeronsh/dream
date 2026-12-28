use dream_base::located::Located;
use dream_base::Text;
use crate::damage::{Damage, Stage};
use crate::driver::Project;
use crate::library::Library;
use crate::modules::{Loaded, package_of};
use crate::space;
use dream_ast::Sheet;
use dream_base::source::is_made;
use dream_base::{Diag, FileId, FxHashMap, SourceFile, SourceMap, Span};
use crate::packages::{Access, root_module};
use dream_highlight::{Meanings, Piece};
use dream_index::Index;
use dream_sema::choices::Choices;
use dream_sema::uses::{Meaning, Uses};
use dream_thir::{DefId, Program};
use std::mem::ManuallyDrop;
use std::ops::Deref;
use std::path::{Path, PathBuf};

pub type Texts = FxHashMap<PathBuf, Text>;

#[derive(Clone, Copy)]
pub enum Look<'a> {
    Everything,
    Names,
    Choices(&'a Path, usize),
}

pub struct Analysis {
    pub choices: Option<Choices>,
    pub diags: Vec<Diag>,
    names: Vec<(u32, Meaning)>,
    moves: Vec<Span>,
    first: DefId,
    main: usize,
    loaded: ManuallyDrop<Loaded>,
    checked: ManuallyDrop<dream_sema::Known>,
}

pub struct Seen<'a> {
    pub known: &'a dream_sema::Known,
    pub asts: &'a [Sheet],
    pub sources: &'a SourceMap,
    pub first_file: usize,
    pub gone: &'a [DefId],
    pub names: Vec<(u32, Meaning)>,
    pub choices: Option<Choices>,
}
impl<'a> Seen<'a> {
    pub fn index(&self) -> Index<'a> {
        Index::new(self.known, self.asts, self.sources, self.first_file).without(self.gone)
    }
    pub fn file(&self, path: &Path) -> Option<&'a SourceFile> {
        self.sources.files[self.first_file..].iter().rfind(|f| f.path == path)
    }
}

const MAIN: &str = "main.dream";

pub fn is_program(text: &str) -> bool {
    text.lines().any(|l| l.strip_prefix("pub ").unwrap_or(l).starts_with("fn main("))
}

pub fn program_around<T: Deref<Target = str>>(file: &Path, text: impl FnOnce() -> T) -> Option<PathBuf> {
    if file.ends_with(MAIN) {
        return None;
    }
    let root = |d: &Path| Some(d.join(MAIN)).filter(|m| m.located().is_file()).or_else(|| root_module(package_of(d)).ok().flatten().filter(|m| m.parent() == Some(d)));
    let root = file.parent()?.ancestors().find_map(root)?;
    (root != file && !is_program(&text())).then_some(root)
}

pub fn module_name(modules_root: &Path, file: &Path) -> String {
    let inside = file.strip_prefix(modules_root).unwrap_or(file).with_extension("");
    inside.iter().map(|part| part.to_string_lossy()).collect::<Vec<_>>().join(".")
}

pub struct Origin {
    pub root: PathBuf,
    pub project: Project,
    pub files: Vec<(PathBuf, String)>,
}
impl Origin {
    pub fn within(program: Option<&Path>, files: &[PathBuf], texts: &Texts) -> Result<Origin, String> {
        let Some(merged) = program.and_then(space::at_root) else { return Origin::of(files, texts) };
        let project = Project::of_all(merged);
        let files = project.merged().map(|m| m.files()).unwrap_or_default();
        Ok(Origin { root: project.home().join(dream_package::DESCRIPTION), project, files })
    }
    pub fn of(files: &[PathBuf], texts: &Texts) -> Result<Origin, String> {
        let mut files: Vec<PathBuf> = files.iter().map(|f| crate::modules::proven_by(f).unwrap_or_else(|| f.clone())).collect();
        files.dedup();
        let first_file = files.first().ok_or("nothing to look at")?.clone();
        let text = || texts.get(&first_file).cloned().or_else(|| std::fs::read_to_string(first_file.located()).ok().map(Into::into)).unwrap_or_default();
        let main = program_around(&first_file, text);
        let root = main.clone().unwrap_or(first_file);
        let project = Project::around(root.parent().unwrap_or(Path::new("")), &root)?;
        let files = root_files(&files, main.or_else(|| root.ends_with(MAIN).then(|| root.clone())), &project);
        Ok(Origin { root, project, files })
    }
}

fn root_files(files: &[PathBuf], main: Option<PathBuf>, project: &Project) -> Vec<(PathBuf, String)> {
    let module = |file: &Path| {
        if project.std.is_some() {
            return format!("std.{}", file.file_stem().unwrap_or_default().display());
        }
        module_name(&project.modules_root, file)
    };
    let mut others: Vec<&PathBuf> = files.iter().filter(|f| Some(*f) != main.as_ref()).collect();
    others.sort();
    main.iter().chain(others).map(|f| (f.clone(), module(f))).collect()
}

impl Analysis {
    pub fn of(files: &[PathBuf], texts: Texts, look: Look) -> Result<Analysis, String> {
        Analysis::after(ManuallyDrop::new(Library::std()?), Origin::of(files, &texts)?, texts, look)
    }
    pub fn after(std: ManuallyDrop<Library>, origin: Origin, texts: Texts, look: Look) -> Result<Analysis, String> {
        let Origin { project, files, .. } = origin;
        let in_std = project.std.is_some();
        let library = if in_std { Library::default() } else { ManuallyDrop::into_inner(std) };
        let names = ManuallyDrop::new(library.names);
        let mut loader = project.loader(library.loaded, Access::Look, &texts)?.with_texts(texts);
        let main = loader.loaded.asts.len();
        loader.load(&files, &[])?;
        let mut loaded = ManuallyDrop::new(loader.loaded);
        let mut damage = Damage::default();
        let mut diags = vec![];
        let mut judge = |stage: Stage, news: Vec<Diag>, all: &[Diag], loaded: &Loaded, damage: &mut Damage| {
            if news.iter().any(Diag::is_error) {
                damage.add(all, stage, &loaded.asts[main..], &loaded.sources);
            }
            diags.extend(news.into_iter().map(|d| d.explained(&loaded.sources)));
        };
        let parsed = std::mem::take(&mut loaded.diags);
        judge(Stage::Parsed, parsed.clone(), &parsed, &loaded, &mut damage);
        let Loaded { asts, sources, .. } = &mut *loaded;
        let expanded = dream_expand::expand_with(asts, sources, &names, Default::default()).diags;
        let circle = if project.merged().is_some() { space::know_imports(&mut loaded, main) } else { None };
        judge(Stage::Parsed, circle.iter().cloned().collect(), circle.as_slice(), &loaded, &mut damage);
        judge(Stage::Expanded, expanded.iter().filter(|d| !damage.caused(d, &loaded.sources)).cloned().collect(), &expanded, &loaded, &mut damage);

        let uses = match look {
            Look::Choices(path, at) => {
                let file = loaded.asts[main..].iter().map(|a| loaded.sources.file(a.file.0)).find(|f| f.path == path).ok_or("the file is not part of the program")?;
                Uses::asking(vec![file.base + at as u32])
            }
            _ => Uses::default(),
        };
        let first = library.checked.program().defs.len();
        let options = dream_sema::Options { tested_files: loaded.asts.len() - main, check_all: in_std, ..Default::default() };
        let (checked, found) = dream_sema::check_noting(library.checked, &loaded.asts, &loaded.sources, options, Some(&uses));
        let mut checked = ManuallyDrop::new(checked);
        let found: Vec<Diag> = found.all().cloned().collect();
        let news = crate::damage::beyond_imports(found.iter().filter(|d| !damage.caused(d, &loaded.sources)).cloned().collect(), &loaded.asts[main..], &loaded.sources);
        judge(Stage::Expanded, dream_sema::arrange(news, &loaded.sources), &found, &loaded, &mut damage);

        let program = checked.program_mut();
        let users: Vec<DefId> = program.defs.ids().skip(first).collect();
        let mut moves = vec![];
        if let Look::Everything = look {
            if !damage.is_empty() {
                damage.leave_out(program, first, None, &loaded.sources);
            }
            let found = dream_borrow::check_places(program, &users);
            judge(Stage::Expanded, found.diags.clone(), &found.diags, &loaded, &mut damage);
            moves = found.moves;
        }
        let declared = |d: &DefId| (program.defs[*d].span.lo, Meaning::Def(*d));
        let choices = uses.take_choices();
        let mut names = uses.sorted();
        names.extend(users.iter().filter(|d| !program.defs[**d].span.is_none()).map(declared));
        names.sort_unstable();
        Ok(Analysis { choices, diags, names, moves, first: DefId(first as u32), main, loaded, checked })
    }

    pub fn sources(&self) -> &SourceMap {
        &self.loaded.sources
    }
    pub fn program(&self) -> &Program {
        self.checked.program()
    }
    pub fn seen(self) -> Seen<'static> {
        let a: &'static mut Analysis = Box::leak(Box::new(self));
        let (mut names, choices) = (std::mem::take(&mut a.names), a.choices.take());
        names.retain(|n| !is_made(n.0));
        Seen { known: &a.checked, asts: &a.loaded.asts, sources: &a.loaded.sources, first_file: a.main, gone: &[], names, choices }
    }
    pub fn names(&self) -> &[(u32, Meaning)] {
        &self.names
    }
    pub fn files(&self) -> impl Iterator<Item = FileId> {
        self.loaded.asts[self.main..].iter().map(|a| a.file.0)
    }
    pub fn file(&self, path: &Path) -> Option<FileId> {
        self.files().find(|f| self.sources().file(*f).path == path)
    }
    pub fn highlight(&self, file: FileId) -> Vec<Piece> {
        let text = self.sources().file(file);
        let (ast, _) = dream_parse::parse_file(file, text);
        let failures = dream_highlight::failures(self.program(), self.program().defs.ids());
        let meanings = Meanings::new(self.program(), &self.names, &self.moves, self.first, &failures);
        dream_highlight::highlight(text, &ast, Some(&meanings))
    }
}
