use crate::cli::Options;
use crate::diagnostics;
use crate::driver::Project;
use crate::library::Library;
use crate::modules::{Loaded, Loader, package_of};
use crate::rights::{self, Rights};
use dream_base::SourceMap;
use dream_index::Index;
use std::mem::ManuallyDrop;
use dream_package::DESCRIPTION;
use std::path::{Path, PathBuf};

pub struct Checked {
    pub folder: PathBuf,
    pub errors: usize,
    loaded: ManuallyDrop<Loaded>,
    known: ManuallyDrop<dream_sema::Known>,
    first_user_file: usize,
}

impl Checked {
    pub fn std() -> Result<Checked, String> {
        let library = match std::env::var_os("DREAM_STD") {
            Some(place) => Library::build(Some(place.into()))?,
            None => Library::std()?,
        };
        let first_user_file = library.loaded.asts.len();
        let _ = ManuallyDrop::new(library.names);
        Ok(Checked { folder: PathBuf::new(), errors: 0, loaded: ManuallyDrop::new(library.loaded), known: ManuallyDrop::new(library.checked), first_user_file })
    }

    pub fn program(o: &Options) -> Result<Checked, String> {
        let project = Project::locate(o)?;
        Checked::of(o, &project.modules_root, project.std.clone(), &project.files(o)?, false)
    }
    pub fn with_whole_packages(o: &Options) -> Result<Checked, String> {
        let folder = o.inputs.first().filter(|f| f.is_dir()).cloned().unwrap_or_default();
        match Project::locate(o) {
            Ok(project) => Checked::of(o, &project.modules_root, project.std.clone(), &project.files(o)?, true),
            Err(_) if folder.join(DESCRIPTION).is_file() => Checked::of(o, &folder, None, &[], true),
            Err(e) => Err(e),
        }
    }
    fn of(o: &Options, modules_root: &Path, std: Option<PathBuf>, files: &[(PathBuf, String)], whole_packages: bool) -> Result<Checked, String> {
        let library = Library::std()?;
        let names = ManuallyDrop::new(library.names);
        let mut loader = Loader::new(modules_root, std, library.loaded).with_packages(o.access());
        loader.whole_packages = whole_packages;
        let first_user_file = loader.loaded.asts.len();
        loader.load(files, &[])?;
        let mut loaded = ManuallyDrop::new(loader.loaded);
        let Loaded { asts, sources, diags, .. } = &mut *loaded;
        let mut errors = diags.iter().filter(|d| d.is_error()).count();
        let expanded = dream_expand::expand_with(asts, sources, &names, Default::default());
        errors += expanded.diags.iter().filter(|d| d.is_error()).count();
        let (known, found) = dream_sema::check_after(library.checked, asts, sources, dream_sema::Options { for_wasm: o.target.is_wasm(), lacks: o.target.lacks(), system: o.target.os.name(), ..Default::default() });
        errors += found.iter().filter(|d| d.is_error()).count();
        if errors > 0 {
            diagnostics::remark(&format!("the program has {}, so this may be incomplete; `dream check` shows them", if errors == 1 { "an error".to_owned() } else { format!("{errors} errors") }));
        }
        Ok(Checked { folder: package_of(modules_root).to_owned(), errors, loaded, known: ManuallyDrop::new(known), first_user_file })
    }

    pub fn program_or_std(o: &Options) -> Result<Checked, String> {
        let written = o.inputs.is_empty() && !["src/main.dream", "main.dream"].iter().any(|p| Path::new(p).is_file());
        if written { Checked::std() } else { Checked::program(o) }
    }

    pub fn sources(&self) -> &SourceMap {
        &self.loaded.sources
    }
    pub fn rights(&self) -> Vec<Rights> {
        let p = self.known.program();
        rights::of_packages(p, &self.loaded.sources, &self.loaded.asts, &dream_prove::conditions_of_trusted(p).assumed)
    }
    pub fn has_a_program(&self) -> bool {
        self.loaded.asts.len() > self.first_user_file
    }

    pub fn index(&self) -> Index<'_> {
        Index::new(&self.known, &self.loaded.asts, &self.loaded.sources, self.first_user_file)
    }
}
