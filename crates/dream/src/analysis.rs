use crate::damage::Damage;
use crate::diagnostics;
use crate::driver::{Project, without_owners};
use crate::library::Library;
use crate::modules::{Loaded, Loader};
use dream_base::{Diag, FileId, FxHashMap, SourceMap, Span};
use dream_highlight::{Meanings, Piece};
use dream_prove::ledger::Ledger;
use dream_sema::uses::{Meaning, Uses};
use dream_thir::{Assumption, DefId, Program};
use std::mem::ManuallyDrop;
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub type Texts = FxHashMap<PathBuf, Arc<str>>;

pub struct Analysis {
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

fn root_files(files: &[PathBuf], main: Option<PathBuf>, project: &Project) -> Vec<(PathBuf, String)> {
    let module = |file: &Path| {
        if project.std.is_some() {
            return format!("std.{}", file.file_stem().unwrap_or_default().display());
        }
        let inside = file.strip_prefix(&project.modules_root).unwrap_or(file).with_extension("");
        inside.iter().map(|part| part.to_string_lossy()).collect::<Vec<_>>().join(".")
    };
    let others = files.iter().filter(|f| Some(*f) != main.as_ref());
    main.iter().chain(others).map(|f| (f.clone(), module(f))).collect()
}

impl Analysis {
    pub fn of(files: &[PathBuf], texts: Texts) -> Result<Analysis, String> {
        let first_file = files.first().ok_or("nothing to look at")?;
        let text = texts.get(first_file).cloned().or_else(|| std::fs::read_to_string(first_file).ok().map(Into::into)).unwrap_or_default();
        let main = program_around(first_file, &text);
        let root = main.as_ref().unwrap_or(first_file);
        let project = Project::around(root.parent().unwrap_or(Path::new("")), root)?;
        let library = if project.std.is_some() { Library::default() } else { Library::std()? };
        let names = ManuallyDrop::new(library.names);
        let files = root_files(files, main, &project);
        let ledger = project.modules_root.join("dream.assume");
        let mut loader = Loader::new(&project.modules_root, project.std, library.loaded).with_texts(texts);
        let main = loader.loaded.asts.len();
        loader.load(&files, &[])?;
        let mut loaded = ManuallyDrop::new(loader.loaded);
        let mut damage = Damage::default();
        let mut diags = vec![];
        let mut judge = |news: Vec<Diag>, all: &[Diag], loaded: &Loaded, damage: &mut Damage| {
            if news.iter().any(Diag::is_error) {
                damage.add(all, &loaded.asts[main..], &loaded.sources);
            }
            diags.extend(news);
        };
        let parsed = std::mem::take(&mut loaded.diags);
        judge(parsed.clone(), &parsed, &loaded, &mut damage);
        let Loaded { asts, sources, .. } = &mut *loaded;
        let expanded = dream_expand::expand_with(asts, sources, &names, Default::default()).diags;
        judge(expanded.iter().filter(|d| !damage.caused(d)).cloned().collect(), &expanded, &loaded, &mut damage);

        let uses = Uses::default();
        let first = library.checked.program().defs.len();
        let options = dream_sema::Options { tested_files: loaded.asts.len() - main, ..Default::default() };
        let (checked, found) = dream_sema::check_noting(library.checked, &loaded.asts, &loaded.sources, options, Some(&uses));
        let mut checked = ManuallyDrop::new(checked);
        let found = without_owners(&found);
        let news = found.iter().filter(|d| !damage.caused(d)).cloned().collect();
        judge(dream_sema::arrange(news, &loaded.sources), &found, &loaded, &mut damage);

        let program = checked.program_mut();
        let users: Vec<DefId> = program.defs.ids().skip(first).collect();
        if !damage.is_empty() {
            damage.leave_out(program, users.iter().copied());
        }
        let found = dream_borrow::check_places(program, &users);
        judge(found.diags.clone(), &found.diags, &loaded, &mut damage);
        let declared = |d: &DefId| (program.defs[*d].span.lo, Meaning::Def(*d));
        let mut names = uses.sorted();
        names.extend(users.iter().filter(|d| !program.defs[**d].span.is_none()).map(declared));
        names.sort_unstable();
        Ok(Analysis { diags, names, moves: found.moves, first: DefId(first as u32), main, loaded, checked, damage, ledger })
    }

    pub fn prove(&mut self) {
        let program = self.checked.program_mut();
        if !self.damage.is_empty() {
            let users = (self.first.0..program.defs.len() as u32).map(DefId);
            self.damage.leave_out(program, users);
        }
        let options = dream_prove::Options { first: self.first.0 as usize, ..Default::default() };
        let (found, assumptions, _) = dream_prove::prove_all(program, options, None);
        let proven = !found.iter().any(Diag::is_error);
        self.diags.extend(found);
        if proven && self.damage.is_empty() {
            self.diags.extend(unrecorded(&self.ledger, self.checked.program(), &assumptions));
            self.diags.extend(dream_lower::check_constants(self.checked.program(), &self.loaded.sources));
        }
    }

    pub fn sources(&self) -> &SourceMap {
        &self.loaded.sources
    }
    pub fn program(&self) -> &Program {
        self.checked.program()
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
    Ledger::parse(&text).map_or(vec![], |mut l| l.update(program, assumptions, false))
}
