use crate::damage::{Damage, Stage};
use crate::diagnostics;
use crate::driver::Project;
use crate::library::Library;
use crate::modules::{Loaded, Loader};
use dream_base::{Diag, FileId, FxHashMap, SourceMap, Span};
use dream_highlight::{Meanings, Piece};
use dream_prove::ledger::Ledger;
use dream_index::Index;
use dream_sema::choices::Choices;
use dream_sema::uses::{Meaning, Uses};
use dream_thir::{Assumption, DefId, Program};
use std::mem::ManuallyDrop;
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub type Texts = FxHashMap<PathBuf, Arc<str>>;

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
    damage: Damage,
    ledger: PathBuf,
}

const MAIN: &str = "main.dream";

fn is_program(text: &str) -> bool {
    text.lines().any(|l| l.strip_prefix("pub ").unwrap_or(l).starts_with("fn main("))
}

pub fn program_around(file: &Path, text: &str) -> Option<PathBuf> {
    if file.ends_with(MAIN) || is_program(text) {
        return None;
    }
    file.parent()?.ancestors().map(|d| d.join(MAIN)).find(|m| m.is_file())
}

pub fn module_name(modules_root: &Path, file: &Path) -> String {
    let inside = file.strip_prefix(modules_root).unwrap_or(file).with_extension("");
    inside.iter().map(|part| part.to_string_lossy()).collect::<Vec<_>>().join(".")
}

fn root_files(files: &[PathBuf], main: Option<PathBuf>, project: &Project) -> Vec<(PathBuf, String)> {
    let module = |file: &Path| {
        if project.std.is_some() {
            return format!("std.{}", file.file_stem().unwrap_or_default().display());
        }
        module_name(&project.modules_root, file)
    };
    let others = files.iter().filter(|f| Some(*f) != main.as_ref());
    main.iter().chain(others).map(|f| (f.clone(), module(f))).collect()
}

impl Analysis {
    pub fn of(files: &[PathBuf], texts: Texts, look: Look) -> Result<Analysis, String> {
        Analysis::after(ManuallyDrop::new(Library::std()?), files, texts, look)
    }
    pub fn after(std: ManuallyDrop<Library>, files: &[PathBuf], texts: Texts, look: Look) -> Result<Analysis, String> {
        let mut files: Vec<PathBuf> = files.iter().map(|f| crate::modules::proven_by(f).unwrap_or_else(|| f.clone())).collect();
        files.dedup();
        let first_file = files.first().ok_or("nothing to look at")?;
        let text = texts.get(first_file).cloned().or_else(|| std::fs::read_to_string(first_file).ok().map(Into::into)).unwrap_or_default();
        let main = program_around(first_file, &text);
        let root = main.as_ref().unwrap_or(first_file);
        let project = Project::around(root.parent().unwrap_or(Path::new("")), root)?;
        let in_std = project.std.is_some();
        let library = if in_std { Library::default() } else { ManuallyDrop::into_inner(std) };
        let names = ManuallyDrop::new(library.names);
        let files = root_files(&files, main, &project);
        let ledger = project.modules_root.join("dream.assume");
        let mut loader = Loader::new(&project.modules_root, project.std, library.loaded).with_texts(texts);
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
        judge(Stage::Expanded, expanded.iter().filter(|d| !damage.caused(d, &loaded.sources)).cloned().collect(), &expanded, &loaded, &mut damage);

        let uses = match look {
            Look::Choices(path, at) => {
                let file = loaded.asts[main..].iter().map(|a| loaded.sources.file(a.file.0)).find(|f| f.path == path).ok_or("the file is not part of the program")?;
                Uses::asking(file.base + at as u32)
            }
            _ => Uses::default(),
        };
        let first = library.checked.program().defs.len();
        let options = dream_sema::Options { tested_files: loaded.asts.len() - main, check_all: in_std, ..Default::default() };
        let (checked, found) = dream_sema::check_noting(library.checked, &loaded.asts, &loaded.sources, options, Some(&uses));
        let mut checked = ManuallyDrop::new(checked);
        let found: Vec<Diag> = found.all().cloned().collect();
        let news = found.iter().filter(|d| !damage.caused(d, &loaded.sources)).cloned().collect();
        judge(Stage::Expanded, dream_sema::arrange(news, &loaded.sources), &found, &loaded, &mut damage);

        let program = checked.program_mut();
        let users: Vec<DefId> = program.defs.ids().skip(first).collect();
        if !damage.is_empty() {
            damage.leave_out(program, first, None, &loaded.sources);
        }
        let mut moves = vec![];
        if let Look::Everything = look {
            let found = dream_borrow::check_places(program, &users);
            judge(Stage::Expanded, found.diags.clone(), &found.diags, &loaded, &mut damage);
            moves = found.moves;
        }
        let declared = |d: &DefId| (program.defs[*d].span.lo, Meaning::Def(*d));
        let choices = uses.take_choices();
        let mut names = uses.sorted();
        names.extend(users.iter().filter(|d| !program.defs[**d].span.is_none()).map(declared));
        names.sort_unstable();
        Ok(Analysis { choices, diags, names, moves, first: DefId(first as u32), main, loaded, checked, damage, ledger })
    }

    pub fn prove(&mut self) {
        let program = self.checked.program_mut();
        if !self.damage.is_empty() {
            self.damage.leave_out(program, self.first.0 as usize, None, &self.loaded.sources);
        }
        let options = dream_prove::Options { first: self.first.0 as usize, ..Default::default() };
        let (found, assumptions, _) = dream_prove::prove_all(program, options, None);
        let proven = !found.iter().any(Diag::is_error);
        self.diags.extend(found.into_iter().map(|d| d.explained(&self.loaded.sources)));
        if proven && self.damage.is_empty() {
            self.diags.extend(unrecorded(&self.ledger, self.checked.program(), &assumptions));
            self.diags.extend(dream_lower::check(self.checked.program(), &self.loaded.sources, dream_obj::Target::host()));
        }
    }

    pub fn sources(&self) -> &SourceMap {
        &self.loaded.sources
    }
    pub fn program(&self) -> &Program {
        self.checked.program()
    }
    pub fn index(&self) -> Index<'_> {
        Index::new(&self.checked, &self.loaded.asts, &self.loaded.sources, self.main)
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
    pub fn errors(&self) -> Vec<Diag> {
        diagnostics::arrange(&self.diags)
    }
    pub fn highlight(&self, file: FileId) -> Vec<Piece> {
        let text = self.sources().file(file);
        let (ast, _) = dream_parse::parse_file(file, text);
        let meanings = Meanings::new(self.program(), &self.names, &self.moves, self.first);
        dream_highlight::highlight(text, &ast, Some(&meanings))
    }
}

fn unrecorded(ledger: &Path, program: &Program, assumptions: &[Assumption]) -> Vec<Diag> {
    let text = std::fs::read_to_string(ledger).unwrap_or_default();
    Ledger::parse(&text).update(program, assumptions, false)
}
