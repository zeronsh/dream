use crate::diagnostics;
use crate::modules::{Loaded, Loader, all_of_std};
use dream_base::image::{self, Saved};
use dream_base::Hash128;
use dream_store::compiler_identity;
use dream_thir::{DefId, FnFlavor};
use std::path::{Path, PathBuf};

#[derive(Default)]
pub struct Library {
    pub loaded: Loaded,
    pub names: dream_expand::Known,
    pub checked: dream_sema::Known,
    pub made: Option<Hash128>,
}

impl Library {
    pub fn std() -> Result<Library, String> {
        let [types, functions] = dream_thir::ty::saved();
        let roots: [&dyn Saved; 3] = [dream_base::symbol::saved(), types, functions];
        let Some(identity) = compiler_identity().filter(|_| dream_base::system::has_fixed_addresses()) else { return Library::build(None) };
        let paths = image_paths();
        if let Some(found) = paths.iter().find_map(|p| image::load(p, identity, &roots).ok()) {
            let library = unsafe { std::ptr::read(found.first as *const Library) };
            return Ok(Library { made: Some(found.made), ..library });
        }
        let (built, recording) = image::record(&roots, || Library::build(None).map(|l| Box::into_raw(Box::new(l))));
        let library = built?;
        if let Some(recording) = recording {
            let _ = paths.iter().find(|p| p.parent().is_some_and(|d| std::fs::create_dir_all(d).is_ok()) && recording.save(p, identity, &roots, library as usize).is_ok());
        }
        Ok(unsafe { std::ptr::read(library) })
    }

    pub fn build(place: Option<PathBuf>) -> Result<Library, String> {
        let mut loader = Loader::new(Path::new(""), place, Loaded::default());
        loader.load(&[], &all_of_std())?;
        let Loaded { mut sources, mut asts, mut diags, stamps } = loader.loaded;
        diags.extend(dream_expand::expand(&mut asts, &mut sources));
        let options = dream_sema::Options { check_all: true, ..Default::default() };
        let (mut checked, found) = dream_sema::check_after(Default::default(), &asts, &sources, options);
        diags.extend(found);
        if !diags.iter().any(|d| d.is_error()) {
            let p = checked.program();
            let runs = |d: &DefId| !p.fns.get(d).is_some_and(|s| matches!(s.flavor, FnFlavor::Comptime | FnFlavor::Macro));
            diags.extend(dream_borrow::Borrow::new(p).check_each(&p.defs.ids().filter(runs).collect::<Vec<_>>()));
            diags.extend(dream_prove::prove_all(checked.program_mut(), dream_prove::Options { optimize: true, ..Default::default() }, None).0);
        }
        if diags.iter().any(|d| d.is_error()) {
            diagnostics::report(&diags, &sources);
            return Err("the standard library in this compiler has errors".into());
        }
        checked.prepare_for_more();
        asts.reserve(asts.len());
        sources.keep_forever();
        sources.files.reserve(sources.files.len());
        let names = dream_expand::Known::new(&asts, &sources);
        dream_base::symbol::gather();
        dream_thir::ty::gather();
        Ok(Library { loaded: Loaded { sources, asts, diags: vec![], stamps }, names, checked, made: None })
    }
}

fn image_paths() -> Vec<PathBuf> {
    let name = if dream_base::word::bits() == 32 { "std32" } else { "std" };
    let beside = std::env::current_exe().ok().map(|p| p.with_extension(name));
    beside.into_iter().chain(cache_directory().map(|c| c.join(name))).collect()
}

pub fn cache_directory() -> Option<PathBuf> {
    let home = || if cfg!(windows) { std::env::var_os("LOCALAPPDATA").map(PathBuf::from) } else { Some(PathBuf::from(std::env::var_os("HOME")?).join(".cache")) };
    let cache = std::env::var_os("XDG_CACHE_HOME").map(PathBuf::from).filter(|p| p.is_absolute()).or_else(home);
    cache.map(|c| c.join("dream"))
}
