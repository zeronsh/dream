use crate::diagnostics;
use crate::modules::{Loaded, Loader, all_of_std};
use dream_base::image::{self, Reserved, Saved, Waits};
use dream_ast::Written;
use dream_base::{FileId, Hash128, SourceMap};
use dream_store::compiler_identity;
use dream_thir::{DefId, FnFlavor};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

pub const WAITS_FOR_STD: &str = "DREAM_WAITS_FOR_STD";
const RUN_BY_COMPILERS: [&str; 10] = ["std.bytes", "std.checksum", "std.derive", "std.json", "std.macros", "std.option", "std.pack", "std.result", "std.simd", "std.traits"];
const TRIED_AGAIN_AFTER: Duration = Duration::from_secs(600);

#[derive(Default)]
pub struct Library {
    pub loaded: Loaded,
    pub names: dream_expand::Known,
    pub checked: dream_sema::Known,
    pub made: Option<Hash128>,
}

impl Library {
    pub fn std() -> Result<Library, String> {
        Library::ready().map_or_else(|| Library::make(Waits::ForOthers), Ok)
    }

    pub fn for_a_program() -> Result<Library, String> {
        if let Some(library) = Library::ready() {
            return Ok(library);
        }
        if std::env::var_os(WAITS_FOR_STD).is_some() {
            return Library::make(Waits::ForOthers);
        }
        make_beside();
        Ok(Library::default())
    }

    pub fn has_names_already() -> bool {
        roots().iter().any(|r| r.address() != 0)
    }

    fn ready() -> Option<Library> {
        let identity = identity()?;
        let found = image_paths().iter().find_map(|p| image::load(p, identity, &roots()).ok())?;
        let library = unsafe { std::ptr::read(found.first as *const Library) };
        Some(Library { made: Some(found.made), ..library })
    }

    pub fn make(waits: Waits) -> Result<Library, String> {
        let Some(identity) = identity() else { return Library::build(None) };
        let place = reserved(waits);
        if let Some(library) = Library::ready() {
            place.into_iter().for_each(Reserved::give_up);
            return Ok(library);
        }
        if place.is_none() && waits == Waits::Never {
            return Ok(Library::default());
        }
        let roots = roots();
        let (built, recording) = image::record(&roots, || Library::build(None).map(|l| &*Box::leak(Box::new(l))), |l| Box::leak(Box::new(l.settled())));
        let library = std::ptr::from_ref(built?);
        if let (Some(recording), Some(place)) = (recording, place) {
            let _ = recording.save(place, identity, &roots, library as usize);
        }
        Ok(unsafe { std::ptr::read(library) })
    }

    fn settled(&self) -> Library {
        let mut checked = self.checked.clone();
        checked.reserve();
        checked.program_mut().worlds = Default::default();
        dream_base::symbol::settle();
        dream_thir::ty::settle();
        let loaded = Loaded { std_is_built_in: self.loaded.std_is_built_in, sources: self.loaded.sources.copied(), asts: dream_base::alloc::with_room(self.loaded.asts.iter().cloned()), diags: vec![], stamps: self.loaded.stamps.clone() };
        Library { loaded, names: self.names.clone(), checked, made: None }
    }

    pub fn build(place: Option<PathBuf>) -> Result<Library, String> {
        let is_embedded = place.is_none();
        let trails = crate::proofs::of_std(place.as_deref());
        let mut loader = Loader::new(Path::new(""), place, Loaded::default());
        loader.load(&[], &all_of_std())?;
        let Loaded { mut sources, mut asts, mut diags, stamps, std_is_built_in } = loader.loaded;
        diags.extend(dream_expand::expand(&mut asts, &mut sources));
        let options = dream_sema::Options { check_all: true, ..Default::default() };
        let (mut checked, found) = dream_sema::check_after(Default::default(), &asts, &sources, options);
        diags.extend(found);
        if !diags.iter().any(|d| d.is_error()) {
            let p = checked.program();
            let runs = |d: &DefId| !p.fns.get(d).is_some_and(|s| matches!(s.flavor, FnFlavor::Comptime | FnFlavor::Macro));
            diags.extend(dream_borrow::Borrow::new(p).check_each(&p.defs.ids().filter(runs).collect::<Vec<_>>()));
            diags.extend(dream_prove::prove_and_keep(checked.program_mut(), dream_prove::Options { optimize: true, ..Default::default() }, &|_, _| false, None, Some(&trails)).diags.into_iter().map(|d| d.1));
        }
        if diags.iter().any(|d| d.is_error()) {
            diagnostics::report(&diags, &sources);
            return Err("the standard library in this compiler has errors".into());
        }
        checked.prepare_for_more(&asts, &sources);
        let names = dream_expand::Known::new(&asts, &sources);
        if is_embedded {
            let files = asts.len();
            asts.iter_mut().filter(|a| !RUN_BY_COMPILERS.contains(&&*sources.file(a.file()).module)).for_each(|a| a.close(written(&sources, a.file()), files));
        }
        Ok(Library { loaded: Loaded { sources, asts, diags: vec![], stamps, std_is_built_in }, names, checked, made: None })
    }
}

fn written(sources: &SourceMap, file: FileId) -> Written {
    let f = sources.file(file);
    Written { file, text: crate::modules::embedded(&f.module).expect("a module of std").text, base: f.base, parse: dream_parse::parse_again }
}

fn identity() -> Option<Hash128> {
    compiler_identity().filter(|_| dream_base::system::has_fixed_addresses())
}

fn roots() -> [&'static dyn Saved; 3] {
    let [types, functions] = dream_thir::ty::saved();
    [dream_base::symbol::saved(), types, functions]
}

fn make_beside() {
    let modified = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
    let made = std::env::current_exe().ok().and_then(|p| modified(&p));
    let is_tried = |new: &Path| modified(new).is_some_and(|t| made.is_none_or(|made| made <= t) && t.elapsed().is_ok_and(|since| since < TRIED_AGAIN_AFTER));
    let places: Vec<PathBuf> = image_paths().iter().map(|p| Reserved::place(p)).collect();
    let is_wanted = identity().is_some() && !places.iter().any(|p| is_tried(p));
    let is_possible = |new: &PathBuf| new.parent().is_some_and(|d| std::fs::create_dir_all(d).is_ok()) && std::fs::File::options().create(true).truncate(false).write(true).open(new).and_then(|f| f.set_modified(SystemTime::now())).is_ok();
    if is_wanted && places.iter().any(is_possible) {
        crate::process::start_maker(&[crate::cli::MAKER, &dream_base::word::bits().to_string()]);
    }
}

fn reserved(waits: Waits) -> Option<Reserved> {
    for path in image_paths() {
        match Reserved::of(&path, waits) {
            Ok(place) => return Some(place),
            Err(e) if e.kind() == ErrorKind::WouldBlock => return None,
            Err(_) => {}
        }
    }
    None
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

#[cfg(test)]
mod tests {
    #[test]
    fn modules_that_compilers_run_are_modules_of_std() {
        super::RUN_BY_COMPILERS.iter().for_each(|m| assert!(crate::modules::embedded(m).is_some(), "{m}"));
    }
}
