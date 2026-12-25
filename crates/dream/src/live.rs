use dream_base::Text;
use crate::analysis::{Analysis, Look, Origin, Seen, Texts};
use crate::cli::{self, Cache, Command, Options, Request};
use crate::damage::Damage;
use crate::driver::{Built, Listener, REFRESH, Recorded, SUCCESS, WHOLE_BUILD, Whole, now, refresh_asked};
use crate::front::Judge;
use crate::library::Library;
use crate::modules::Stamp;
use crate::proofs::{Trailed, as_they_are};
use crate::rebuild::{self, Job};
use crate::state::{Found, Loading, Made, Place, Read, Renewed, State};
use crate::timing::Timings;
use crate::{diagnostics, fingerprint, process, space};
use dream_store::Store;
use dream_base::image;
use dream_base::source::is_made;
use dream_base::system::FORKS;
use dream_base::{Diag, SourceFile, SourceMap, Span};
use dream_highlight::{Meanings, Piece};
use dream_sema::uses::{Meaning, Name, Reader, Uses};
use dream_thir::{DefId, Program};
use std::cell::RefCell;
use std::ffi::OsString;
use std::mem::ManuallyDrop;
use std::ops::Range;
use std::path::{Path, PathBuf};

pub trait Reports {
    fn found(&self, diags: Vec<Diag>, sources: &SourceMap, first_file: usize, done: bool);
    fn colored(&self, file: &SourceFile, pieces: &[Piece]);
    fn apart(&self);
    fn lasts(&self);
}

struct Check<'a> {
    o: Options,
    origin: Origin,
    texts: &'a Texts,
    shown: &'a [PathBuf],
}

const EDITOR: &str = "editor";

pub enum Wanted<'a> {
    Names,
    NamesIn(&'a Path),
    Choices(&'a Path, usize),
}

struct Opened<'a> {
    check: Check<'a>,
    library: Library,
    place: Option<Place>,
    refresh: Option<OsString>,
    always: bool,
    whole: bool,
}

impl<'a> Opened<'a> {
    fn new(program: Option<&Path>, files: &'a [PathBuf], texts: &'a Texts, keeps: bool) -> Result<Opened<'a>, String> {
        let origin = Origin::within(program, files, texts)?;
        let Ok(Request::Run(mut o)) = cli::parse([Command::Check.name().into(), OsString::from(&origin.root)].into_iter()) else { return Err("there is nothing to check".into()) };
        if origin.project.merged().is_none() {
            o = space::with_target_of_place(o)?;
        }
        let in_std = origin.project.std.is_some();
        o.check_all = in_std;
        dream_base::word::set_bits(if o.target.is_narrow() { 32 } else { 64 });
        if !keeps {
            o.cache = Cache::Off;
        }
        let library = if in_std { Library::default() } else { Library::for_a_program()? };
        let key = fingerprint::build_key(&o, &origin.root, Path::new(EDITOR)).map(|key| origin.project.merged().map_or(key, |m| m.with_parts(key)));
        let place = library.made.zip(key).zip(origin.project.cache_directory(&o)).and_then(|((made, key), directory)| Place::new(&directory.join("editor"), key, made));
        let (always, refresh) = refresh_asked();
        let whole = unsafe {
            let asked = std::env::var_os(WHOLE_BUILD).is_some();
            std::env::remove_var(WHOLE_BUILD);
            asked || refresh.is_some()
        };
        Ok(Opened { check: Check { o, origin, texts, shown: files }, library, place, refresh, always, whole })
    }
    fn state(&self, asked: &str) -> Result<Option<&'static mut State>, String> {
        let Some(place) = self.place.as_ref().filter(|p| !self.whole && p.is_taken()) else { return Ok(None) };
        let Some(restart) = process::read_again(asked).ok().and_then(|_| process::restart_with(WHOLE_BUILD)) else { return Ok(None) };
        match place.load(restart) {
            Loading::Nothing => Ok(None),
            Loading::Broken => Err(process::start_over(WHOLE_BUILD)),
            Loading::State(state) => Ok(Some(state)),
        }
    }
}

pub fn check(program: Option<&Path>, files: &[PathBuf], texts: &Texts, keeps: bool, asked: &str, reports: &dyn Reports) -> Result<(), String> {
    let opened = Opened::new(program, files, texts, keeps)?;
    if let Some(state) = opened.state(asked)? {
        std::mem::forget(opened.library);
        return if opened.check.again(state, asked, opened.always, reports)? { Ok(()) } else { Err(process::start_over(WHOLE_BUILD)) };
    }
    opened.check.whole(opened.library, opened.place, opened.refresh, asked, reports)
}

pub struct Ready<'a> {
    check: Check<'a>,
    basis: Basis,
}
enum Basis {
    State(&'static mut State),
    Std(ManuallyDrop<Library>),
}

pub fn ready<'a>(program: Option<&Path>, files: &'a [PathBuf], texts: &'a Texts, keeps: bool, asked: &str) -> Result<Ready<'a>, String> {
    let opened = Opened::new(program, files, texts, keeps)?;
    let state = opened.state(asked)?;
    let library = ManuallyDrop::new(opened.library);
    Ok(Ready { check: opened.check, basis: state.map_or(Basis::Std(library), Basis::State) })
}

impl Ready<'_> {
    pub fn look(self, texts: &Texts, wanted: Wanted) -> Result<Seen<'static>, String> {
        let Check { o, origin, shown, .. } = self.check;
        match self.basis {
            Basis::State(state) => Check { o, origin, texts, shown }.seen(state, wanted).ok_or_else(|| process::start_over(WHOLE_BUILD)),
            Basis::Std(library) => {
                let look = match wanted {
                    Wanted::Choices(path, at) => Look::Choices(path, at),
                    _ => Look::Names,
                };
                Ok(Analysis::after(library, origin, texts.clone(), look)?.seen())
            }
        }
    }
}

impl Check<'_> {
    fn job(&self) -> Job<'_> {
        Job { o: &self.o, project: &self.origin.project, files: &self.origin.files, texts: self.texts, ledger: None, store: None, output: Path::new(process::NOWHERE) }
    }
    fn color(&self, reports: &dyn Reports, program: &Program, first: DefId, sources: &SourceMap, read: &Read, before: impl Fn(&Path) -> Option<Range<u32>>) {
        for path in self.shown {
            let Some(id) = sources.files.iter().rposition(|f| f.path == *path) else { continue };
            let file = &sources.files[id];
            let pieces = colors(program, first, sources, read, before(path).unwrap_or(0..0), dream_base::FileId(id as u32));
            reports.colored(file, &pieces);
        }
    }

    fn seen(&self, state: &'static mut State, wanted: Wanted) -> Option<Seen<'static>> {
        let file = |state: &State, path: &Path| state.loaded.sources.files.iter().rposition(|f| f.path == path);
        let within = match wanted {
            Wanted::Names => None,
            Wanted::NamesIn(path) | Wanted::Choices(path, _) => Some(path),
        };
        let before = within.map(|path| file(state, path).map_or(0..0, |f| range_of(&state.loaded.sources.files[f])));
        let cursor = match wanted {
            Wanted::Choices(path, at) => Some((path, at)),
            _ => None,
        };
        let choices = rebuild::look(&self.job(), state, cursor)?;
        let state: &'static State = state;
        let (program, sources, read) = (state.checked.program(), &state.loaded.sources, state.read.as_ref()?);
        let inside = match within {
            Some(path) => Some(range_of(&sources.files[file(state, path)?])),
            None => None,
        };
        let names = names_now(program, program.changeable.first, sources, read, before.unwrap_or(0..u32::MAX), inside);
        Some(Seen { known: &state.checked, asts: &state.loaded.asts, sources, first_file: state.first_file, gone: &read.renewed.gone, names, choices })
    }

    fn again(&self, state: &mut State, asked: &str, always: bool, reports: &dyn Reports) -> Result<bool, String> {
        let began = now();
        let before: Vec<(PathBuf, Range<u32>)> = state.loaded.sources.files[state.first_file..].iter().filter(|f| self.shown.contains(&f.path)).map(|f| (f.path.clone(), range_of(f))).collect();
        let job = Job { ledger: Some(Recorded { project: &self.origin.project, is_kept: false }), ..self.job() };
        let Some(built) = rebuild::rebuild(&job, state, &mut Timings::start(false), &mut vec![])? else { return Ok(false) };
        let succeeded = !matches!(built, Built::Nothing);
        let sources = &state.loaded.sources;
        let diags = diagnostics::take_held().map_or(vec![], |h| h.0);
        let real = sources.as_written();
        reports.found(diags, &real, state.first_file, true);
        if let Some(read) = &state.read {
            self.color(reports, state.checked.program(), state.checked.program().changeable.first, sources, read, |path| before.iter().find(|b| b.0 == path).map(|b| b.1.clone()));
        }
        if (always || state.is_far(began, succeeded))
            && let Ok(input) = process::put_aside(asked)
        {
            process::start_beside(REFRESH, if succeeded { SUCCESS } else { "" }, input);
        }
        Ok(true)
    }

    fn whole(&self, library: Library, place: Option<Place>, refresh: Option<OsString>, asked: &str, reports: &dyn Reports) -> Result<(), String> {
        let Check { o, origin, texts, .. } = self;
        let next = match (&refresh, &place) {
            (Some(_), Some(place)) => {
                dream_base::system::give_way();
                let Some(next) = place.reserve_next() else { return Ok(()) };
                Some(next)
            }
            (Some(_), None) => return Ok(()),
            (None, _) => None,
        };
        let first_one = if FORKS && refresh.is_none() { place.as_ref().and_then(Place::reserve_first) } else { None };
        first_one.iter().for_each(|_| reports.lasts());
        let began = now();
        let stamps: Vec<Stamp> = origin.files.iter().map(|f| Stamp::of(&f.0)).collect();
        image::begin();
        let names = ManuallyDrop::new(library.names);
        let texts_again = || texts.iter().map(|(path, text)| (path.clone(), Text::from(&**text))).collect();
        let mut loader = origin.project.loader(library.loaded, crate::packages::Access::Look, &texts_again())?.with_texts(texts_again());
        let first_file = loader.loaded.asts.len();
        loader.load(&origin.files, &[])?;
        let mut loaded = ManuallyDrop::new(loader.loaded);
        loaded.stamps.extend(stamps.iter().cloned());
        let mut found = Found { parsed: std::mem::take(&mut loaded.diags), ..Found::default() };
        let (asts, sources) = { let l = &mut *loaded; (&mut l.asts, &mut l.sources) };
        let mut expanded = dream_expand::expand_with(asts, sources, &names, Default::default());
        found.expanded = std::mem::take(&mut expanded.diags);
        if origin.project.merged().is_some() {
            found.parsed.extend(space::know_imports(&mut loaded, first_file));
        }
        let sources = &loaded.sources;
        let first = library.checked.program().defs.len();
        let mut judge = Judge { asts: &loaded.asts[first_file..], sources, real: None, first, damage: Damage::default() };
        judge.text(&found);
        let uses = Uses::default();
        let read: RefCell<Option<Read>> = RefCell::new(None);
        let before_proofs = |program: &Program, moves| {
            let new = Read { names: uses.take_names(), errors: dream_highlight::failures(program, program.defs.ids()), moves, renewed: Renewed::default() };
            self.color(reports, program, DefId(first as u32), sources, &new, |path| sources.files.iter().rfind(|f| f.path == path).map(range_of));
            reports.found(diagnostics::held_so_far(), sources, first_file, false);
            read.replace(Some(new));
        };
        let proofs = Trailed::new(o, &origin.project, &loaded.sources.packages);
        let store = origin.project.cache_directory(o).zip(dream_store::compiler_identity()).map(|(d, id)| Store::open(d.join("store"), id));
        let whole = Whole { o, first_file, tested: loaded.asts.len() - first_file, loaded: &loaded, store: store.as_ref(), output: Path::new(process::NOWHERE), keep: place.is_some(), shows_at_once: false, project: Some(&origin.project), lacks_std: false, trails: Some(&proofs.trails) };
        let mut results = None;
        let listener = Listener { uses: Some(&uses), before_proofs: Some(&before_proofs) };
        let built = whole.build(Some(Recorded { project: &self.origin.project, is_kept: false }), library.checked, judge, &mut Timings::start(false), found, &mut results, &listener)?;
        if matches!(built, Built::Apart) {
            reports.apart();
            return Ok(());
        }
        if let (Some(store), None) = (store, &refresh) {
            _ = store.commit();
        }
        let diags = diagnostics::take_held().map_or(vec![], |h| h.0);
        let is_sound = !diags.iter().any(|d| d.code == diagnostics::INTERNAL);
        reports.found(diags, sources, first_file, true);
        if refresh.is_some_and(|wanted| wanted == SUCCESS && matches!(built, Built::Nothing)) {
            return Ok(());
        }
        if let (Some(results), Some(place), true) = (results, place, is_sound) {
            let state = State::of(Made { loaded, names, first_file, expanded, results, began, roots: origin.files.clone(), given: texts.keys().cloned().collect(), trails: as_they_are(&proofs.files), read: read.take() });
            let try_out = |state: &mut State, what| rebuild::try_out(&self.job(), state, what);
            match next {
                Some(next) => place.save_next(next, state, try_out),
                None if FORKS => {
                    drop(first_one);
                    place.save(state, false, try_out);
                }
                None => {
                    place.make_room();
                    let is_free = place.reserve_next().is_some();
                    if is_free && let Ok(input) = process::put_aside(asked) {
                        process::start_beside(REFRESH, state.outcome(), input);
                    }
                }
            }
        }
        Ok(())
    }
}

fn range_of(f: &SourceFile) -> Range<u32> {
    f.base..f.base + f.text.len() as u32 + 1
}

fn names_now(program: &Program, first: DefId, sources: &SourceMap, read: &Read, before: Range<u32>, inside: Option<Range<u32>>) -> Vec<(u32, Meaning)> {
    let Renewed { names, gone, changed, headers, regions, .. } = &read.renewed;
    let place = |at: u32| Some(at).filter(|at| !is_made(*at)).map(|at| sources.settled(at)).filter(|at| inside.as_ref().is_none_or(|i| i.contains(at)));
    let settled = |n: &Name| Some((place(n.at)?, n.meaning));
    let mut now: Vec<(u32, Meaning)> = names.iter().filter_map(settled).collect();
    now.sort_unstable();
    let is_gone = |d: &DefId| gone.binary_search(d).is_ok();
    let stays = |n: &&Name| {
        let of_gone = matches!(n.meaning, Meaning::Def(d) | Meaning::Variant(d, _) | Meaning::Field(d, ..) if is_gone(&d));
        !of_gone && match n.reader {
            Reader::Header(d) => !is_gone(&d) && !headers.contains(&d),
            Reader::Body(d) => !is_gone(&d) && changed.binary_search(&d).is_err(),
            Reader::Import => !regions.iter().any(|r| r.lo <= n.at && n.at < r.hi),
        }
    };
    let old = read.names.partition_point(|n| n.at < before.start)..read.names.partition_point(|n| n.at < before.end);
    let is_new = |at: u32| now.get(now.partition_point(|n| n.0 < at)).is_some_and(|n| n.0 == at);
    let kept: Vec<(u32, Meaning)> = read.names[old].iter().filter(stays).filter_map(|n| settled(n).filter(|s| n.reader != Reader::Import || !is_new(s.0))).collect();
    let all = (first.0..program.defs.len() as u32).map(DefId);
    let own = all.filter(|d| !is_gone(d) && !program.defs[*d].span.is_none()).filter_map(|d| Some((place(program.defs[d].span.lo)?, Meaning::Def(d))));
    now.extend(kept);
    now.extend(own);
    now.sort_unstable();
    now.dedup();
    now
}

fn colors(program: &Program, first: DefId, sources: &SourceMap, read: &Read, before: Range<u32>, id: dream_base::FileId) -> Vec<Piece> {
    let file = sources.file(id);
    let inside = range_of(file);
    let Renewed { gone, changed, borrowed, moves, .. } = &read.renewed;
    let is_gone = |d: &DefId| gone.binary_search(d).is_ok();
    let now = names_now(program, first, sources, read, before, Some(inside.clone()));
    let as_before = read.moves.iter().filter(|m| !is_gone(&m.0) && borrowed.binary_search(&m.0).is_err());
    let moves: Vec<Span> = as_before.chain(moves).filter(|m| !is_made(m.1.lo)).map(|m| sources.settled_span(m.1)).filter(|m| inside.contains(&m.lo)).collect();
    let is_known = |d: &DefId| !is_gone(d) && changed.binary_search(d).is_err();
    let failures: Vec<(DefId, DefId)> = read.errors.iter().filter(|f| is_known(&f.1)).copied().chain(dream_highlight::failures(program, changed.iter().copied())).collect();
    let (ast, _) = dream_parse::parse_file(id, file);
    dream_highlight::highlight(file, &ast, Some(&Meanings::new(program, &now, &moves, first, &failures)))
}
