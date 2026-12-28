use crate::driver::{REFRESH, Results, SUCCESS, now};
use crate::modules::{Loaded, Stamp};
use crate::foreign;
use crate::outline::Outline;
use crate::process::{go_on_apart, start_beside};
use crate::rebuild::{Pretended, Typical};
use dream_base::alloc::with_room;
use dream_base::{Diag, FxHashSet, Hash128, Span, Symbol};
use dream_base::image::{self, Zone};
use dream_base::kept::{self, Belongs, Restart};
use dream_base::system::{FORKS, Facts};
use dream_base::unread::NotChecked;
use dream_ir::Module;
use dream_link::Pieces;
use dream_ast::{ItemId, ItemKind, Sheet};
use dream_sema::uses::Name;
use dream_thir::{Assumption, DefId};
use dream_x64::obj::Code;
use std::fs::File;
use std::mem::ManuallyDrop;
use std::path::{Path, PathBuf};
use std::time::Duration;

#[derive(Default)]
pub struct Found {
    pub parsed: Vec<Diag>,
    pub expanded: Vec<Diag>,
    pub headers: Vec<(DefId, Diag)>,
    pub checked: Vec<(DefId, Diag)>,
    pub borrowed: Vec<(DefId, Diag)>,
    pub proven: Vec<(DefId, Diag)>,
    pub assumptions: Vec<Assumption>,
    pub rights: Option<crate::rights::Known>,
}

pub struct Generated {
    pub module: Module,
    pub code: Vec<Option<Code>>,
    pub pieces: Pieces,
    pub lowered: dream_lower::Kept,
    pub optimized: Option<dream_opt::Kept>,
}

pub enum Lowered {
    Nothing,
    Checked(dream_lower::Checked),
    Program(Box<Generated>),
}

pub struct State {
    pub loaded: ManuallyDrop<Loaded>,
    pub checked: ManuallyDrop<dream_sema::Known>,
    pub first_file: usize,
    pub names: ManuallyDrop<dream_expand::Known>,
    pub macros: Macros,
    pub outlines: Vec<Outline>,
    pub found: Found,
    pub left_out: Vec<DefId>,
    pub unfinished: Vec<DefId>,
    pub borrows: dream_borrow::Kept,
    pub proofs: dream_prove::Kept,
    pub lowered: Lowered,
    pub began: Duration,
    pub took: Duration,
    pub edited: Edited,
    pub is_broken: bool,
    pub is_partly_read: bool,
    pub hints: Option<u64>,
    pub read_in_part: Vec<PathBuf>,
    pub not_checked: NotChecked,
    pub names_cores: Vec<bool>,
    pub typical: Option<Typical>,
    pub ranks: Vec<u128>,
    pub roots: Vec<(PathBuf, String)>,
    pub given: Vec<PathBuf>,
    pub trails: Hash128,
    pub read: Option<Read>,
}

pub struct Read {
    pub names: Vec<Name>,
    pub errors: Vec<(DefId, DefId)>,
    pub moves: Vec<(DefId, Span)>,
    pub renewed: Renewed,
}

#[derive(Default)]
pub struct Renewed {
    pub names: Vec<Name>,
    pub gone: Vec<DefId>,
    pub changed: Vec<DefId>,
    pub headers: Vec<DefId>,
    pub regions: Vec<Span>,
    pub borrowed: Vec<DefId>,
    pub moves: Vec<(DefId, Span)>,
}

#[derive(Default)]
pub struct Edited {
    pub items: usize,
    pub bytes: usize,
}

#[derive(Default)]
pub struct Macros {
    pub looked_into: Vec<(u32, ItemId)>,
    pub missed: Vec<u32>,
    pub called: FxHashSet<Symbol>,
    pub read: FxHashSet<Symbol>,
}

impl Macros {
    fn settle(&mut self, asts: &[Sheet], first_file: usize) {
        self.looked_into.retain(|l| l.0 as usize >= first_file);
        self.missed.sort_unstable();
        self.missed.dedup();
        self.called = asts[first_file..].iter().flat_map(|a| dream_expand::called(a)).collect();
        for (file, item) in &self.looked_into {
            let a = &asts[*file as usize];
            if !matches!(a.items[*item].kind, ItemKind::Fn(_) | ItemKind::Const { .. }) {
                self.missed.push(*file);
            }
            self.read.extend(a.tokens[a.items[*item].tokens.range()].iter().filter(|t| t.kind.can_be_a_name()).map(|t| t.sym()));
        }
    }
}

impl Generated {
    fn settle(&mut self) {
        let Generated { module, code, pieces, lowered, optimized } = self;
        if let Some(optimized) = optimized {
            optimized.settle(module);
        }
        lowered.settle(module);
        module.bodies = Default::default();
        module.homes = Default::default();
        dream_base::alloc::start_afresh();
        lowered.gather();
        module.decls.raw = with_room(module.decls.iter().cloned());
        module.globals.raw = with_room(module.globals.iter().cloned());
        *code = gathered(code);
        pieces.gather();
    }
}

fn gathered(code: &[Option<Code>]) -> Vec<Option<Code>> {
    let mut all = with_room(code.iter().map(|c| c.as_ref().map(|c| Code { bytes: c.bytes.clone(), ..Code::default() })));
    let mut each = |put: fn(&mut Code, &Code)| all.iter_mut().zip(code).filter_map(|(to, c)| Some((to.as_mut()?, c.as_ref()?))).for_each(|(to, c)| put(to, c));
    each(|to, c| to.rodata = c.rodata.clone());
    each(|to, c| (to.relocs, to.rodata_relocs) = (c.relocs.clone(), c.rodata_relocs.clone()));
    each(|to, c| {
        let Code { bytes, rodata, relocs, rodata_relocs, .. } = std::mem::take(to);
        let Code { rodata_align, align_log2, frame_size, prologue, unwind, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, .. } = *c;
        let (traps, lines, unframed, heights, whole, callees, slots) = (c.traps.clone(), c.lines.clone(), c.unframed.clone(), c.heights.clone(), c.whole.clone(), c.callees.clone(), c.slots.clone());
        let endings = c.endings.clone();
        *to = Code { bytes, rodata, relocs, rodata_relocs, rodata_align, align_log2, frame_size, prologue, unwind, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, traps, lines, unframed, heights, whole, callees, slots, endings };
    });
    all
}

pub struct Made {
    pub loaded: ManuallyDrop<Loaded>,
    pub names: ManuallyDrop<dream_expand::Known>,
    pub first_file: usize,
    pub expanded: dream_expand::Expanded,
    pub results: Results,
    pub began: Duration,
    pub roots: Vec<(PathBuf, String)>,
    pub given: Vec<PathBuf>,
    pub trails: Hash128,
    pub read: Option<Read>,
}

impl State {
    pub fn of(made: Made) -> State {
        let Made { loaded, names, first_file, expanded, results, began, roots, given, trails, read } = made;
        let Results { checked, found, left_out, borrows, proofs, lowered } = results;
        let (more, missed) = checked.looked_into();
        let macros = Macros { looked_into: [&expanded.looked_into[..], more].concat(), missed: expanded.missed.iter().chain(missed).copied().filter(|f| *f as usize >= first_file).collect(), read: expanded.looked_up, ..Macros::default() };
        loaded.sources.packages.forget_contents();
        let took = now().saturating_sub(began);
        let is_broken = matches!(lowered, Lowered::Nothing);
        let is_partly_read = loaded.sources.unread.is_a_part;
        let hints = loaded.sources.unread.hints_given();
        let mut read_in_part: Vec<PathBuf> = loaded.sources.unread.written.keys().cloned().collect();
        read_in_part.sort_unstable();
        let not_checked = loaded.sources.unread.not_checked;
        State { loaded, checked, first_file, names, macros, outlines: vec![], found, left_out, unfinished: vec![], borrows, proofs, lowered, began, took, edited: Edited::default(), is_broken, is_partly_read, hints, read_in_part, not_checked, names_cores: vec![], typical: None, ranks: vec![], roots, given, trails, read }
    }
    fn settle(&mut self) {
        dream_base::alloc::start_afresh();
        let State { loaded, checked, macros, .. } = self;
        loaded.stamps = with_room(loaded.stamps.iter().cloned());
        macros.settle(&loaded.asts, self.first_file);
        self.outlines = (self.first_file..loaded.asts.len()).map(|file| {
            let looked_into = self.macros.looked_into.iter().filter(|l| l.0 as usize == file).map(|l| l.1).collect();
            Outline::new(&loaded.asts[file], &loaded.sources, &looked_into, |item| checked.def_of(file, item))
        }).collect();
        checked.index_mentions(&loaded.asts, self.first_file);
        self.unfinished = crate::damage::unfinished(checked.program(), checked.program().changeable.first.0 as usize);
        self.typical = Typical::of(&self.outlines, self.first_file, &loaded.sources);
        self.names_cores = foreign::name_cores(&loaded.asts[self.first_file..], &loaded.sources);
        loaded.sources.keep_forever();
        self.ranks = checked.program().ranks_of_types(checked.program().changeable.first);
        self.borrows.settle();
        self.proofs.settle(checked.program());
        match &mut self.lowered {
            Lowered::Nothing => {}
            Lowered::Checked(kept) => {
                kept.settle();
                dream_base::alloc::start_afresh();
                kept.gather();
            }
            Lowered::Program(generated) => generated.settle(),
        }
    }
    pub fn outcome(&self) -> &'static str {
        if self.is_broken { "" } else { SUCCESS }
    }
    pub fn is_far(&self, now: Duration, succeeded: bool) -> bool {
        let pays = now.saturating_sub(self.began) > (self.took * WORTH_WAITING_FOR).min(LONGEST_WAIT);
        let is_far = self.edited.items > MANY_ITEMS || self.edited.bytes > MANY_BYTES;
        pays && if succeeded { is_far || self.is_broken } else { is_far && self.is_broken }
    }
    pub fn may_have_changed(&self, s: &Stamp) -> bool {
        !s.is_current() || s.state.is_some_and(|f| !f.is_settled(self.began))
    }
}

const UNPACKED_AT_ONCE: &str = "DREAM_UNPACKED_AT_ONCE";
const PREFIX: &str = "state-";
const OTHER_STATES: usize = 15;
const MOST_BYTES: u64 = 512 << 20;
const NEXT: &str = "next";
const TIGHTER: &str = "tighter";
const WORTH_WAITING_FOR: u32 = 4;
const LONGEST_WAIT: Duration = Duration::from_secs(60);
const MANY_ITEMS: usize = 1;
const MANY_BYTES: usize = 64 << 10;

fn forget_old_states(directory: &Path, except: &Path) {
    let states = std::fs::read_dir(directory).into_iter().flatten().flatten().filter(|e| e.file_name().as_encoded_bytes().starts_with(PREFIX.as_bytes()));
    let mut states: Vec<_> = states.filter_map(|e| e.metadata().ok().and_then(|m| Some((m.modified().ok()?, e.path(), m.len())))).filter(|s| s.1 != except).collect();
    states.sort();
    let mut left = MOST_BYTES.saturating_sub(std::fs::metadata(except).map_or(0, |m| m.len()));
    for (i, (_, path, len)) in states.into_iter().rev().enumerate() {
        left = left.saturating_sub(len);
        if i >= OTHER_STATES || left == 0 {
            let _ = std::fs::remove_file(path);
        }
    }
}

pub enum Loading {
    Nothing,
    Broken,
    State(&'static mut State),
}

pub struct Place {
    path: PathBuf,
    belongs: Belongs,
}

pub struct First(PathBuf, File);
impl Drop for First {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
        let _ = self.1.unlock();
    }
}

impl Place {
    pub fn new(directory: &Path, key: Hash128, library: Hash128) -> Option<Place> {
        let identity = dream_store::compiler_identity()?;
        Some(Place { path: directory.join(format!("{PREFIX}{:016x}", key.0)), belongs: Belongs { identity, library, key } })
    }

    pub fn is_taken(&self) -> bool {
        self.path.exists()
    }

    pub fn load(&self, restart: Restart) -> Loading {
        let _ = std::fs::remove_file(self.tighter());
        let Ok(file) = File::open(&self.path) else { return Loading::Nothing };
        if file.lock_shared().is_err() {
            return Loading::Nothing;
        }
        match kept::load_state(&file, &self.belongs, std::env::var_os(UNPACKED_AT_ONCE).is_none(), restart) {
            Ok(at) => Loading::State(unsafe { &mut *(at as *mut State) }),
            Err(_) if image::is_untouched() => Loading::Nothing,
            Err(_) => Loading::Broken,
        }
    }

    pub fn make_room(&self) {
        let directory = self.path.parent().expect("a state lies in a directory");
        let _ = std::fs::create_dir_all(directory);
        let _ = std::fs::remove_file(&self.path);
        forget_old_states(directory, &self.path);
    }

    pub fn save(&self, state: State, process_goes_on: bool, try_out: impl Fn(&mut State, Pretended)) {
        let state = Box::leak(Box::new(state));
        if image::current() != Zone::Kept {
            return;
        }
        self.make_room();
        if !FORKS {
            if let Some(next) = self.reserve_next() {
                start_beside(REFRESH, state.outcome(), next);
            }
            return;
        }
        let Ok(file) = File::options().read(true).write(true).create_new(true).open(&self.path) else { return };
        if file.lock().is_err() {
            return;
        }
        go_on_apart(file, process_goes_on, |file| {
            if self.write(&file, &self.path, state, try_out) {
                self.tighten(&file);
            }
        });
    }

    fn write(&self, file: &File, path: &Path, state: &'static mut State, try_out: impl Fn(&mut State, Pretended)) -> bool {
        state.settle();
        dream_base::alloc::wipe_freed();
        match kept::write_state(file, &self.belongs, &raw const *state as usize) {
            Ok(written) => {
                forget_old_states(path.parent().unwrap_or(Path::new(".")), path);
                if path == self.path {
                    let _ = file.unlock();
                }
                let state = &raw mut *state;
                written.note_what_is_near(file, [Pretended::Body, Pretended::Item].map(|what| {
                    let try_out = &try_out;
                    move || try_out(unsafe { &mut *state }, what)
                }));
                true
            }
            Err(_) => {
                let _ = file.set_len(0);
                let _ = std::fs::remove_file(path);
                false
            }
        }
    }

    fn tighter(&self) -> PathBuf {
        self.path.with_extension(TIGHTER)
    }
    fn tighten(&self, file: &File) {
        if !kept::reads_in_parts() {
            return;
        }
        dream_base::system::give_way();
        let tighter = self.tighter();
        let _ = std::fs::remove_file(&tighter);
        let Ok(new) = File::options().read(true).write(true).create_new(true).open(&tighter) else { return };
        let is_wanted = || Facts::of_file(&new).is_ok_and(|n| n.links > 0);
        let is_current = || Facts::of(&self.path).is_ok_and(|now| Facts::of_file(file).is_ok_and(|f| (f.device, f.inode) == (now.device, now.inode)));
        let is_written = kept::write_tighter(file, &new, &self.belongs, &is_wanted).is_ok();
        if !is_wanted() {
            return;
        }
        if !is_written || !is_current() || std::fs::rename(&tighter, &self.path).is_err() {
            let _ = std::fs::remove_file(&tighter);
        }
    }

    fn next(&self) -> PathBuf {
        self.path.with_extension(NEXT)
    }

    pub fn reserve_first(&self) -> Option<First> {
        std::fs::create_dir_all(self.path.parent()?).ok()?;
        Some(First(self.next(), self.reserve_next().filter(|_| !self.is_taken())?))
    }

    pub fn reserve_next(&self) -> Option<File> {
        let file = File::options().read(true).write(true).create(true).truncate(false).open(self.next()).ok()?;
        file.try_lock().is_ok().then_some(file)
    }

    pub fn save_next(&self, file: File, state: State, try_out: impl Fn(&mut State, Pretended)) {
        let next = self.next();
        if image::current() == Zone::Kept && file.set_len(0).is_ok() && self.write(&file, &next, Box::leak(Box::new(state)), try_out) {
            if std::fs::rename(&next, &self.path).is_ok() {
                self.tighten(&file);
            }
        }
    }
}
