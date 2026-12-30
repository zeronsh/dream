use crate::diagnostics;
use crate::modules::{Loaded, Loader, all_of_std};
use dream_base::image::{self, Reserved, Saved, Waits};
use dream_ast::{Sheet, Written};
use dream_base::par::par_convert;
use dream_base::system::Facts;
use dream_base::{FileId, Hash128, SourceMap};
use dream_store::compiler_identity;
use dream_thir::{DefId, FnFlavor, Prepared};
use std::fs::File;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime};

pub const WAITS_FOR_STD: &str = "DREAM_WAITS_FOR_STD";
const FORMATTERS: usize = 4;
const RUN_BY_COMPILERS: [&str; 10] = ["std.bytes", "std.checksum", "std.derive", "std.json", "std.macros", "std.option", "std.pack", "std.result", "std.simd", "std.traits"];
const TRIED_AGAIN_AFTER: Duration = Duration::from_secs(600);
const PAUSES: [Duration; 5] = [Duration::from_millis(1), Duration::from_millis(3), Duration::from_millis(9), Duration::from_millis(27), Duration::ZERO];

#[derive(Default)]
pub struct Library {
    pub loaded: Loaded,
    pub names: dream_expand::Known,
    pub checked: dream_sema::Known,
    pub made: Option<Hash128>,
    pub missed: Option<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Programs,
    Formats,
}

enum Missed {
    NotMade,
    NoAddresses,
    Unusable(std::io::Error),
}
impl Missed {
    fn is_mended_by_a_new_image(&self) -> bool {
        matches!(self, Missed::NotMade)
    }
}
impl std::fmt::Display for Missed {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Missed::NotMade => write!(f, "not prepared yet for this compiler"),
            Missed::NoAddresses => write!(f, "what is prepared cannot be used: this process has no fixed addresses"),
            Missed::Unusable(e) => write!(f, "what is prepared cannot be used: {e}"),
        }
    }
}

impl Library {
    pub fn std() -> Result<Library, String> {
        Library::ready(Use::Programs).map_or_else(|_| Library::make(Waits::ForOthers), Ok)
    }

    pub fn for_a_program() -> Result<Library, String> {
        let why = match Library::ready(Use::Programs) {
            Ok(library) => return Ok(library),
            Err(why) => why,
        };
        if std::env::var_os(WAITS_FOR_STD).is_some() {
            return Library::make(Waits::ForOthers).map(|l| Library { missed: Some(why.to_string()), ..l });
        }
        if why.is_mended_by_a_new_image() {
            make_beside();
        }
        Ok(Library { missed: Some(why.to_string()), ..Library::default() })
    }

    pub fn for_formats() -> Result<Library, String> {
        match Library::ready(Use::Formats).or_else(|_| Library::ready(Use::Programs)) {
            Ok(library) => Ok(library),
            Err(_) => Library::make_in(reserved(Use::Formats, Waits::Never), Use::Formats),
        }
    }

    pub fn has_names_already() -> bool {
        roots().iter().any(|r| r.address() != 0)
    }

    fn ready(of: Use) -> Result<Library, Missed> {
        let identity = identity().ok_or(Missed::NoAddresses)?;
        let mut why = Missed::NotMade;
        for pause in PAUSES {
            why = Missed::NotMade;
            for path in image_paths(of) {
                match image::load(&path, identity, &roots()) {
                    Ok(found) => {
                        let library = unsafe { std::ptr::read(found.first as *const Library) };
                        return Ok(Library { made: Some(found.made), ..library });
                    }
                    Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory | ErrorKind::InvalidData | ErrorKind::UnexpectedEof | ErrorKind::PermissionDenied) => {}
                    Err(e) => why = Missed::Unusable(e),
                }
            }
            if !matches!(why, Missed::Unusable(_)) || Library::has_names_already() {
                break;
            }
            std::thread::sleep(pause);
        }
        Err(why)
    }

    pub fn prepare(given: Option<File>) -> Result<(), String> {
        let place = given.and_then(|file| {
            let own = Facts::of_file(&file).ok()?;
            let path = image_paths(Use::Programs).into_iter().find(|p| Facts::of(&Reserved::place(p)).is_ok_and(|f| (f.device, f.inode) == (own.device, own.inode)))?;
            Reserved::given(&path, file)
        });
        if identity().is_none() {
            return Err("this process has no fixed addresses".into());
        }
        let Some(place) = place.or_else(|| reserved(Use::Programs, Waits::Never)) else { return Ok(()) };
        Library::make_in(Some(place), Use::Programs).map(drop)
    }

    fn make(waits: Waits) -> Result<Library, String> {
        if identity().is_none() || Library::has_names_already() {
            return Library::build(None);
        }
        Library::make_in(reserved(Use::Programs, waits), Use::Programs)
    }

    fn make_in(place: Option<Reserved>, of: Use) -> Result<Library, String> {
        let build = || if of == Use::Formats { Library::build_for_formats() } else { Library::build(None) };
        let why = match Library::ready(of) {
            Ok(library) => {
                place.into_iter().for_each(Reserved::give_up);
                return Ok(library);
            }
            Err(why) => why,
        };
        let Some((identity, place)) = identity().zip(place) else { return build() };
        if !why.is_mended_by_a_new_image() {
            place.give_up();
            return build();
        }
        let roots = roots();
        let (built, recording) = image::record(&roots, || build().map(|l| &*Box::leak(Box::new(l))), |l| Box::leak(Box::new(l.settled())));
        let library = match built {
            Ok(library) => std::ptr::from_ref(library),
            Err(e) => {
                place.fails();
                return Err(e);
            }
        };
        match recording {
            Some(recording) => _ = recording.save(place, identity, &roots, library as usize),
            None => place.fails(),
        }
        Ok(unsafe { std::ptr::read(library) })
    }

    fn settled(&self) -> Library {
        let mut checked = self.checked.clone();
        checked.reserve();
        checked.program_mut().worlds = Default::default();
        let prepared = &mut checked.program_mut().library.prepared;
        *prepared = prepared.as_ref().map(|p| p.copied());
        dream_base::symbol::settle();
        dream_thir::ty::settle();
        let loaded = Loaded { std_is_built_in: self.loaded.std_is_built_in, sources: self.loaded.sources.copied(), asts: dream_base::alloc::with_room(self.loaded.asts.iter().cloned()), diags: vec![], stamps: self.loaded.stamps.clone() };
        Library { loaded, names: self.names.clone(), checked, made: None, missed: None }
    }

    fn build_for_formats() -> Result<Library, String> {
        let mut loader = Loader::new(Path::new(""), None, Loaded::default());
        loader.folds = true;
        dream_base::par::set_threads(dream_base::par::threads().min(FORMATTERS));
        loader.load(&[], &all_of_std())?;
        let mut loaded = loader.loaded;
        dream_expand::expand(&mut loaded.asts, &mut loaded.sources);
        let names = dream_expand::Known::new(&loaded.asts, &loaded.sources);
        close_most(&mut loaded.asts, &loaded.sources);
        Ok(Library { loaded, names, ..Library::default() })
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
        let constants = dream_lower::constants_of_std(checked.program_mut(), &sources, Default::default());
        let shown = dream_borrow::shown_by_std(checked.program());
        let prepared: Arc<dyn Prepared> = Arc::new(dream_lower::prepared(checked.program(), &Default::default()));
        checked.prepare_for_more(&asts, &sources);
        let doings = dream_prove::doings_of_std(checked.program());
        let paths = dream_prove::paths_of_std(checked.program());
        let library = &mut checked.program_mut().library;
        (library.constants, library.shown, library.doings, library.paths, library.prepared) = (constants, shown, doings, paths, Some(prepared));
        let names = dream_expand::Known::new(&asts, &sources);
        if is_embedded {
            close_most(&mut asts, &sources);
        }
        Ok(Library { loaded: Loaded { sources, asts, diags: vec![], stamps, std_is_built_in }, names, checked, made: None, missed: None })
    }
}

pub fn is_run_by_compilers(module: &str) -> bool {
    RUN_BY_COMPILERS.contains(&module)
}

fn close_most(asts: &mut [Sheet], sources: &SourceMap) {
    let files = asts.len();
    let closed: Vec<&mut Sheet> = asts.iter_mut().filter(|a| !is_run_by_compilers(&sources.file(a.file()).module)).collect();
    par_convert(closed, 1, |_, a| a.close(written(sources, a.file()), files));
}

pub fn written(sources: &SourceMap, file: FileId) -> Written {
    let f = sources.file(file);
    Written { file, text: &crate::modules::embedded(&f.module).expect("a module of std").text, base: f.base, parse: dream_parse::parse_again }
}

fn identity() -> Option<Hash128> {
    compiler_identity().filter(|_| dream_base::system::has_fixed_addresses())
}

fn roots() -> [&'static dyn Saved; 3] {
    let [types, functions] = dream_thir::ty::saved();
    [dream_base::symbol::saved(), types, functions]
}

fn make_beside() {
    let made = std::env::current_exe().and_then(|p| std::fs::metadata(p)?.modified()).ok();
    let waits_after = |failed: SystemTime| made.is_none_or(|made| made <= failed) && failed.elapsed().is_ok_and(|since| since < TRIED_AGAIN_AFTER);
    if image_paths(Use::Programs).iter().any(|p| Reserved::has_failed(p).is_some_and(waits_after)) {
        return;
    }
    let Some(place) = reserved(Use::Programs, Waits::Never) else { return };
    if identity().is_some_and(|i| image_paths(Use::Programs).iter().any(|p| image::fits(p, i))) {
        return place.give_up();
    }
    crate::process::start_maker(&[crate::cli::MAKER, &dream_base::word::bits().to_string()], place.hand_over());
}

fn reserved(of: Use, waits: Waits) -> Option<Reserved> {
    for path in image_paths(of) {
        match Reserved::of(&path, waits) {
            Ok(place) => return Some(place),
            Err(e) if e.kind() == ErrorKind::WouldBlock => return None,
            Err(_) => {}
        }
    }
    None
}

fn image_paths(of: Use) -> Vec<PathBuf> {
    let name = match of {
        Use::Formats => "fmt",
        Use::Programs if dream_base::word::bits() == 32 => "std32",
        Use::Programs => "std",
    };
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

    #[test]
    fn what_is_closed_opens_as_it_was() {
        let mut loader = super::Loader::new(super::Path::new(""), None, Default::default());
        loader.folds = true;
        loader.load(&[], &super::all_of_std()).unwrap();
        let super::Loaded { asts, sources, .. } = &mut loader.loaded;
        dream_expand::expand(asts, sources);
        let before = asts.clone();
        super::close_most(asts, sources);
        let mut changed = 0;
        for (now, before) in asts.iter().zip(&before) {
            assert!(now.tokens == before.tokens && now.same_tree(before) && now.small == before.small && now.speaks_c == before.speaks_c, "{}", sources.file(now.file()).module);
            changed += (now.written != now.tokens.len()) as usize;
        }
        assert!(changed > 10 && changed < asts.len() / 2, "{changed} of {}", asts.len());
    }

    #[test]
    fn what_is_kept_of_std_is_the_same_wherever_a_program_runs() {
        use dream_lower::Opts;
        use dream_obj::{Form, Target};
        let mut library = super::Library::build(None).unwrap();
        let kept = std::mem::take(&mut library.checked.program_mut().library.constants);
        assert!(kept.len() > 100);
        let prepared = dream_lower::prepared(library.checked.program(), &Opts::default());
        assert!(prepared.count() > 10_000, "{} functions of std look the same everywhere", prepared.count());
        let hosted = Target { form: Form::Hosted, moves_tasks: true, ..Target::X64_LINUX };
        let targets = [Target::X64_WINDOWS, Target::X64_FREEBSD, Target::A64_LINUX, Target::A64_MACOS, Target::A64_ANDROID, Target::RV64_LINUX, hosted, Target { form: Form::Library, ..Target::X64_LINUX }];
        for target in targets {
            let p = library.checked.program_mut();
            for opts in [Opts { target, ..Opts::default() }, Opts { target, laws: true, shared_blocks: true, contracts: true, choices: true, watched: true, watches_all: true, ..Opts::default() }] {
                let here = dream_lower::constants_of_std(p, &library.loaded.sources, opts);
                let other: Vec<_> = kept.iter().zip(&here).filter(|(a, b)| a != b).map(|(a, _)| p.path(a.def)).collect();
                assert!(prepared == dream_lower::prepared(p, &opts), "{}: a function of std is seen in another way", target.name());
                assert!(here.len() == kept.len() && other.is_empty(), "{}: {} of {} are kept, others have {other:?}", target.name(), here.len(), kept.len());
            }
        }
    }

    #[test]
    fn what_functions_of_std_show_and_do_is_the_same_in_every_program() {
        use dream_base::FxHashMap;
        let library = super::Library::build(None).unwrap();
        let std = library.checked.program();
        let mut kept: FxHashMap<String, Vec<[u32; 3]>> = FxHashMap::default();
        std.library.shown.iter().for_each(|(d, shown)| kept.entry(std.path(*d)).or_default().push(*shown));
        assert!(kept.len() > 1000 && std.library.shown.iter().any(|s| s.1[2] == 0));
        let mut does: FxHashMap<String, Vec<u32>> = FxHashMap::default();
        std.library.doings.iter().for_each(|(d, doing)| does.entry(std.path(*d)).or_default().push(*doing));
        let mut called: FxHashMap<String, usize> = FxHashMap::default();
        std.fns.keys().for_each(|d| *called.entry(std.path(*d)).or_default() += 1);
        let kinds: dream_base::FxHashSet<u32> = std.library.doings.iter().map(|d| d.1 & 255).collect();
        assert!(does.len() > 1000 && kinds.len() > 8, "{} functions of {} kinds", does.len(), kinds.len());
        let tests = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
        let of = |dir: &str| std::fs::read_dir(tests.join(dir)).unwrap().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|e| e == "dream") && p.with_extension("expect").exists());
        let speaks_of_std = |p: &std::path::PathBuf| std::fs::read_to_string(p).is_ok_and(|t| ["\nservice ", "provide ", "\nimpl ", " Ref<", " Lock"].iter().filter(|x| t.contains(**x)).count() > 1);
        let mut programs: Vec<std::path::PathBuf> = ["run", "heaps"].into_iter().flat_map(of).filter(speaks_of_std).collect();
        programs.sort();
        let step = programs.len().div_ceil(24);
        let (mut compared, mut done) = (0, 0);
        for file in programs.iter().step_by(step) {
            let mut loader = crate::modules::Loader::new(file.parent().unwrap(), None, Default::default());
            loader.load(&[(file.clone(), "main".into())], &[]).unwrap();
            let super::Loaded { asts, sources, .. } = &mut loader.loaded;
            dream_expand::expand(asts, sources);
            let (p, _) = dream_sema::check(asts, sources, Default::default());
            for (d, shown) in dream_borrow::shown_by_std(&p) {
                let path = p.path(d);
                let Some(known) = kept.get(&path) else { continue };
                assert!(known.contains(&shown), "{}: {path} shows {shown:?}, {known:?} is kept", file.display());
                compared += 1;
            }
            let found: FxHashMap<_, _> = dream_prove::doings_of_std(&p).into_iter().collect();
            for d in p.fns.keys().filter(|d| p.is_std(**d) && p.body(**d).is_some()) {
                let path = p.path(*d);
                let Some(known) = does.get(&path) else { continue };
                assert!(called[&path] > 1 || found.get(d) == Some(&known[0]), "{}: {path} does {:?}, {known:?} is kept", file.display(), found.get(d));
                assert!(called[&path] > known.len() || found.get(d).is_none_or(|x| known.contains(x)), "{}: {path} does {:?}, {known:?} is kept", file.display(), found.get(d));
                done += 1;
            }
        }
        assert!(compared > 10_000 && done > 10_000, "{compared} {done}");
    }
}
