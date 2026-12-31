use super::tables::Tables;
use crate::cli::{Command, Options};
use crate::driver::{Project, Proofs, lower_options, prove_options};
use crate::library::Library;
use crate::modules::Loader;
use crate::state::{Generated, Lowered};
use dream_base::SourceMap;
use dream_ir::Module;
use dream_lower::Kept;
use dream_obj::Target;
use dream_thir::{DefId, Program};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

static FIRST: Mutex<Option<(PathBuf, First)>> = Mutex::new(None);

pub struct First {
    pub program: &'static Program,
    pub sources: &'static SourceMap,
    pub module: Module,
    pub kept: Kept,
    pub options: dream_lower::Opts,
    pub target: Target,
    pub is_before_avx: bool,
}

pub fn keep(o: &Options, output: &Path, program: &'static Program, sources: &'static SourceMap, lowered: Lowered) {
    if let Lowered::Program(made) = lowered {
        let Generated { module, code, pieces, lowered, optimized } = *made;
        std::mem::forget((code, pieces, optimized));
        *FIRST.lock().unwrap() = Some((output.to_owned(), First::of(o, program, sources, module, lowered)));
    }
}

pub fn is_known(program: &Path) -> bool {
    FIRST.lock().unwrap().as_ref().is_some_and(|f| f.0 == program)
}

pub fn tables(o: &Options, program: &Path) -> Option<Tables> {
    let first = FIRST.lock().unwrap().take_if(|f| f.0 == program);
    let first = first.map(|f| f.1).or_else(|| First::again(o))?;
    Some(Tables::of(first, &super::symbols(program)?))
}

impl First {
    fn of(o: &Options, program: &'static Program, sources: &'static SourceMap, module: Module, kept: Kept) -> First {
        First { program, sources, module, kept, options: lower_options(o, program), target: o.target, is_before_avx: crate::generate::is_before_avx(o) }
    }

    fn again(o: &Options) -> Option<First> {
        let library = Library::std().ok()?;
        let project = Project::locate(o).ok()?;
        let files = project.files(o).ok()?;
        let store = project.store(o);
        let library = if project.reads_std(o) { Library::default() } else { library };
        let own = library.loaded.asts.len();
        let names = Box::leak(Box::new(library.names));
        let mut loader = Loader::new(&project.modules_root, project.std.clone(), library.loaded).with_packages(o.access());
        loader.load(&files, &[]).ok()?;
        let loaded = Box::leak(Box::new(loader.loaded));
        dream_expand::expand_with(&mut loaded.asts, &mut loaded.sources, names, Default::default());
        let sources = &loaded.sources;
        let o = &crate::foreign::formed(o, &loaded.asts[own..], sources).ok()?;
        let first = library.checked.program().defs.len();
        let options = dream_sema::Options { tested_files: if o.command == Command::Test { files.len() } else { 0 }, ..Default::default() };
        let (checked, _) = dream_sema::check_by_owner(library.checked, &loaded.asts, sources, options);
        let checked = Box::leak(Box::new(checked));
        let program = checked.program_mut();
        program.std_is_built_in = loaded.std_is_built_in;
        let users: Vec<DefId> = program.defs.ids().skip(first).collect();
        dream_borrow::check_tracked(program, &users);
        let proofs = store.as_ref().map(Proofs);
        dream_prove::prove_and_keep(program, prove_options(o, loaded, first), &|_, _| false, proofs.as_ref().map(|c| c as _), None);
        let program: &'static Program = program;
        let (module, kept, _) = dream_lower::lower_and_keep(program, &dream_prove::OnDemand::new(program), Default::default(), sources, lower_options(o, program));
        Some(First::of(o, program, sources, module, kept?))
    }
}
