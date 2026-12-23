use crate::cli::Options;
use crate::diagnostics;
use crate::driver::Project;
use crate::library::Library;
use crate::modules::{Loaded, Loader};
use dream_index::Index;
use std::mem::ManuallyDrop;
use std::path::Path;

pub struct Checked {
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
        Ok(Checked { loaded: ManuallyDrop::new(library.loaded), known: ManuallyDrop::new(library.checked), first_user_file })
    }

    pub fn program(o: &Options) -> Result<Checked, String> {
        let project = Project::locate(o)?;
        let files = project.files(o)?;
        let library = Library::std()?;
        let names = ManuallyDrop::new(library.names);
        let mut loader = Loader::new(&project.modules_root, project.std.clone(), library.loaded);
        let first_user_file = loader.loaded.asts.len();
        loader.load(&files, &[])?;
        let mut loaded = ManuallyDrop::new(loader.loaded);
        let Loaded { asts, sources, diags, .. } = &mut *loaded;
        let mut errors = diags.iter().filter(|d| d.is_error()).count();
        let expanded = dream_expand::expand_with(asts, sources, &names, Default::default());
        errors += expanded.diags.iter().filter(|d| d.is_error()).count();
        let (known, found) = dream_sema::check_after(library.checked, asts, sources, dream_sema::Options { for_wasm: o.target.is_wasm(), lacks: o.target.lacks(), ..Default::default() });
        errors += found.iter().filter(|d| d.is_error()).count();
        if errors > 0 {
            diagnostics::remark(&format!("the program has {errors} errors, so this may be incomplete; `dream check` shows them"));
        }
        Ok(Checked { loaded, known: ManuallyDrop::new(known), first_user_file })
    }

    pub fn program_or_std(o: &Options) -> Result<Checked, String> {
        let written = o.inputs.is_empty() && !["src/main.dream", "main.dream"].iter().any(|p| Path::new(p).is_file());
        if written { Checked::std() } else { Checked::program(o) }
    }

    pub fn has_a_program(&self) -> bool {
        self.loaded.asts.len() > self.first_user_file
    }

    pub fn index(&self) -> Index<'_> {
        Index::new(&self.known, &self.loaded.asts, &self.loaded.sources, self.first_user_file)
    }
}
