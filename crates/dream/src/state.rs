use dream_base::located::Located;
use crate::cached::{STATE, are_of_user, beside, forget_fronts_of_nobody, make_room, of_other_trees};
use crate::driver::{REFRESH, Results, SUCCESS, now};
use crate::modules::{Loaded, Stamp};
use crate::turns::take_a_free_turn;
use crate::cli::Options;
use crate::{debugger, fingerprint, foreign};
use crate::outline::Outline;
use crate::process::{go_on_apart, start_beside};
use crate::rebuild::{Pretended, Typical};
use dream_base::alloc::with_room;
use dream_base::{Diag, FxHashMap, FxHashSet, Hash128, StrongHasher, Span, Symbol, sym};
use dream_base::image::{self, Zone};
use dream_base::kept::{self, Belongs, Front, Near, Restart};
use dream_base::system::{FORKS, Facts, is_own, own_files};
use dream_base::unread::NotChecked;
use dream_ir::Module;
use dream_link::Pieces;
use dream_expand::InVain;
use dream_ast::{Ast, ItemId, ItemKind, Sheet, UseTree};
use dream_sema::uses::Name;
use dream_thir::{Assumption, DefId};
use dream_x64::obj::Code;
use std::fs::File;
use std::mem::ManuallyDrop;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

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
    pub written: Option<dream_expand::Written>,
    pub macros: Macros,
    pub numbers: Macros,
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
    pub all_roots: Hash128,
    pub given: Vec<PathBuf>,
    pub trails: Hash128,
    pub read: Option<Read>,
    pub is_from_elsewhere: bool,
    pub of_another_mode: Option<Lowered>,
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
    pub only: Option<DefId>,
}

#[derive(Default)]
pub struct Macros {
    pub looked_into: Vec<(u32, ItemId)>,
    pub missed: Vec<u32>,
    pub uses_read: Vec<u32>,
    pub called: FxHashSet<Symbol>,
    pub read: FxHashSet<Symbol>,
    pub in_vain: FxHashSet<InVain>,
    pub named: FxHashSet<Symbol>,
}

impl Macros {
    pub fn looks_at_nothing(&self) -> bool {
        self.looked_into.is_empty() && self.missed.is_empty() && self.in_vain.is_empty()
    }
    fn settle(&mut self, asts: &[Sheet], first_file: usize) {
        self.looked_into.retain(|l| l.0 as usize >= first_file);
        self.missed.sort_unstable();
        self.missed.dedup();
        for (file, item) in &self.looked_into {
            let a = &asts[*file as usize];
            if !matches!(a.items[*item].kind, ItemKind::Fn(_) | ItemKind::Const { .. }) {
                self.missed.push(*file);
            }
            self.read.extend(names_in(a, *item));
        }
        self.read_through_other_names(&asts[first_file..]);
    }

    fn read_through_other_names(&mut self, asts: &[Sheet]) {
        if self.read.is_empty() && self.in_vain.is_empty() && self.named.is_empty() {
            return;
        }
        let mut stands_for: FxHashMap<Symbol, Vec<Symbol>> = FxHashMap::default();
        let (mut imports, mut enums): (Vec<Import>, FxHashSet<Symbol>) = Default::default();
        for a in asts {
            for item in a.items.ids() {
                match a.items[item].kind {
                    ItemKind::Use(tree) => imported(a, &tree, &mut imports),
                    ItemKind::Enum { .. } => _ = enums.insert(a.items[item].name.sym),
                    ItemKind::TypeAlias { .. } => stands_for.entry(a.items[item].name.sym).or_default().extend(names_in(a, item)),
                    _ => {}
                }
            }
        }
        enums.extend(stands_for.keys());
        enums.extend(imports.iter().filter(|i| i.name != i.meant).map(|i| i.name));
        for Import { name, meant, within } in imports {
            stands_for.entry(name).or_default().extend(within.filter(|w| enums.contains(w)).into_iter().chain([meant]));
        }
        let mut last: Vec<InVain> = self.in_vain.iter().copied().collect();
        while !last.is_empty() {
            let named = stands_for.iter().flat_map(|(name, meant)| last.iter().filter(|v| meant.contains(&v.of)).map(|v| InVain { of: *name, ..*v }));
            last = named.filter(|v| self.in_vain.insert(*v)).collect();
        }
        for names in [&mut self.read, &mut self.named] {
            let mut open: Vec<Symbol> = names.iter().copied().collect();
            while let Some(name) = open.pop() {
                open.extend(stands_for.get(&name).into_iter().flatten().filter(|n| names.insert(**n)));
            }
        }
    }
}

struct Import {
    name: Symbol,
    meant: Symbol,
    within: Option<Symbol>,
}

pub fn names_in(a: &Ast, item: ItemId) -> impl Iterator<Item = Symbol> {
    a.tokens[a.items[item].tokens.range()].iter().filter(|t| t.kind.can_be_a_name()).map(|t| t.sym())
}

pub fn imports_of(a: &Ast, tree: &UseTree, before: &mut Vec<Symbol>, each: &mut impl FnMut(Symbol, &[Symbol])) {
    let len = before.len();
    before.extend(a.idents[tree.path].iter().map(|i| i.sym));
    if tree.braced {
        a.uses[tree.children].iter().for_each(|t| imports_of(a, t, before, each));
    } else {
        before.pop_if(|last| *last == sym::SELF_VALUE);
        if let Some(meant) = before.last().copied() {
            each(if tree.alias.sym == sym::SELF_VALUE { meant } else { tree.alias.sym }, before);
        }
    }
    before.truncate(len);
}

fn imported(a: &Ast, tree: &UseTree, out: &mut Vec<Import>) {
    imports_of(a, tree, &mut vec![], &mut |name, path| out.push(Import { name, meant: path[path.len() - 1], within: path.len().checked_sub(2).map(|i| path[i]) }));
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
        let Code { rodata_align, align_log2, frame_size, prologue, unwind, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, knows_slots, .. } = *c;
        let (traps, lines, unframed, heights, whole, callees, slots) = (c.traps.clone(), c.lines.clone(), c.unframed.clone(), c.heights.clone(), c.whole.clone(), c.callees.clone(), c.slots.clone());
        let endings = c.endings.clone();
        *to = Code { bytes, rodata, relocs, rodata_relocs, rodata_align, align_log2, frame_size, prologue, unwind, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, traps, lines, unframed, heights, whole, callees, knows_slots, slots, endings };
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
        let (more, missed, in_vain) = checked.looked_into();
        let own = |files: &[u32]| files.iter().copied().filter(|f| *f as usize >= first_file).collect();
        let numbers = Macros { looked_into: more.to_vec(), missed: own(missed), in_vain: in_vain.iter().copied().collect(), ..Macros::default() };
        let macros = Macros { missed: own(&expanded.missed), uses_read: own(&expanded.uses_read), looked_into: expanded.looked_into, read: expanded.looked_up, named: expanded.named, in_vain: expanded.in_vain.into_iter().collect(), called: Default::default() };
        loaded.sources.packages.forget_contents();
        let took = now().saturating_sub(began);
        let is_broken = matches!(lowered, Lowered::Nothing);
        let is_partly_read = loaded.sources.unread.is_a_part;
        let hints = loaded.sources.unread.hints_given();
        let mut read_in_part: Vec<PathBuf> = loaded.sources.unread.written.keys().cloned().collect();
        read_in_part.sort_unstable();
        let not_checked = loaded.sources.unread.not_checked;
        State { loaded, checked, first_file, names, written: None, macros, numbers, outlines: vec![], found, left_out, unfinished: vec![], borrows, proofs, lowered, began, took, edited: Edited::default(), is_broken, is_partly_read, hints, read_in_part, not_checked, names_cores: vec![], typical: None, ranks: vec![], all_roots: hash_of_roots(&roots), roots, given, trails, read, is_from_elsewhere: false, of_another_mode: None }
    }
    pub fn keep_for_the_debugger(&'static mut self, o: &Options, output: &Path) {
        if !debugger::watches(o) {
            return;
        }
        let lowered = std::mem::replace(&mut self.lowered, Lowered::Nothing);
        let Ok(o) = &foreign::formed(o, &self.loaded.asts[self.first_file..], &self.loaded.sources) else { return };
        debugger::first::keep(o, output, self.checked.program(), &self.loaded.sources, lowered);
    }
    fn begins_with(&self) -> Hash128 {
        let text = self.roots.first().and_then(|(path, _)| self.loaded.sources.files.iter().find(|f| f.path == *path)).map(|f| &*f.text);
        begins_with(&self.roots, text.unwrap_or_default())
    }
    fn settle(&mut self) {
        match self.of_another_mode.take() {
            None => self.settle_the_front(),
            Some(other) => drop(other),
        }
        dream_base::alloc::start_afresh();
        self.proofs.settle(self.checked.program());
        match &mut self.lowered {
            Lowered::Nothing => {}
            Lowered::Checked(kept) => {
                kept.settle();
                dream_base::alloc::start_afresh();
                kept.gather();
            }
            Lowered::Program(generated) => generated.settle(),
        }
        self.fold();
    }
    fn fold(&mut self) {
        self.checked.program_mut().fold_bodies();
        self.loaded.asts[self.first_file..].iter_mut().for_each(Sheet::fold);
    }
    fn settle_the_front(&mut self) {
        dream_base::alloc::start_afresh();
        let State { loaded, checked, macros, numbers, names, written, first_file, .. } = self;
        *written = loaded.asts[*first_file..].iter().any(|a| !a.sites.is_empty()).then(|| dream_expand::Written::new(&loaded.asts, &loaded.sources, names));
        loaded.stamps = with_room(loaded.stamps.iter().cloned());
        macros.called = loaded.asts[*first_file..].iter().flat_map(|a| dream_expand::called(a)).collect();
        [macros, numbers].into_iter().for_each(|m| m.settle(&loaded.asts, *first_file));
        self.outlines = (self.first_file..loaded.asts.len()).map(|file| {
            Outline::new(&loaded.asts[file], &loaded.sources, |item| checked.def_of(file, item))
        }).collect();
        checked.index_mentions(&loaded.asts, self.first_file, &loaded.sources);
        self.unfinished = crate::damage::unfinished(checked.program(), checked.program().changeable.first.0 as usize);
        self.typical = Typical::of(&self.outlines, self.first_file, &loaded.sources);
        self.names_cores = foreign::name_cores(&loaded.asts[self.first_file..], &loaded.sources);
        loaded.sources.keep_forever();
        self.ranks = checked.program().ranks_of_types(checked.program().changeable.first);
        self.borrows.settle();
        self.fold();
    }
    fn has_a_front_for_all_modes(&self) -> bool {
        !self.is_broken && self.left_out.is_empty() && self.read.is_none()
    }
    pub fn outcome(&self) -> &'static str {
        if self.is_broken { "" } else { SUCCESS }
    }
    pub fn is_far(&self, now: Duration, succeeded: bool) -> bool {
        let pays = self.is_from_elsewhere || now.saturating_sub(self.began) > (self.took * WORTH_WAITING_FOR).min(LONGEST_WAIT);
        let is_far = self.edited.items > if self.is_from_elsewhere { 0 } else { MANY_ITEMS } || self.edited.bytes > MANY_BYTES;
        pays && if succeeded { is_far || self.is_broken } else { is_far && self.is_broken }
    }
    pub fn may_have_changed(&self, s: &Stamp) -> bool {
        !s.is_current() || s.state.is_some_and(|f| !f.is_settled(self.began))
    }
}

const UNPACKED_AT_ONCE: &str = "DREAM_UNPACKED_AT_ONCE";
const USED_AGAIN: Duration = Duration::from_secs(60 * 60);
const SHARES: &str = "DREAM_SHARES";
const WORTH_A_FRONT: usize = 8 << 20;
const NEXT: &str = "next";
const TIGHTER: &str = "tighter";
const WORTH_WAITING_FOR: u32 = 4;
const LONGEST_WAIT: Duration = Duration::from_secs(60);
const MANY_ITEMS: usize = 1;
const MANY_BYTES: usize = 64 << 10;

pub enum Loading {
    Nothing,
    Broken,
    State(&'static mut State),
}

pub struct Place {
    path: PathBuf,
    belongs: Belongs,
    others_begin_with: Option<Hash128>,
}

pub fn hash_of_roots(roots: &[(PathBuf, String)]) -> Hash128 {
    begins_with(roots, "")
}

fn begins_with(roots: &[(PathBuf, String)], text: &str) -> Hash128 {
    let mut h = StrongHasher::default();
    roots.iter().for_each(|(path, module)| _ = h.bytes(path.as_os_str().as_encoded_bytes()).str(module));
    h.str(text).finish()
}

pub struct Reserved(PathBuf, File);
impl Drop for Reserved {
    fn drop(&mut self) {
        if lies_at(&self.1, &self.0) {
            let _ = std::fs::remove_file(&self.0);
        }
        let _ = self.1.unlock();
    }
}

fn lies_at(file: &File, path: &Path) -> bool {
    Facts::of(path).is_ok_and(|now| Facts::of_file(file).is_ok_and(|f| (f.device, f.inode) == (now.device, now.inode)))
}

pub fn number_of(only: DefId) -> u64 {
    u64::from(only.0) + 1
}

impl Place {
    pub fn new(directory: &Path, key: Hash128, modes: Option<Hash128>, library: Hash128) -> Option<Place> {
        let identity = dream_store::compiler_identity()?;
        Some(Place { path: directory.located().join(format!("{STATE}{:016x}", key.0 ^ identity.0)), belongs: Belongs { identity, library, key, modes: modes.unwrap_or(Hash128(0, 0)) }, others_begin_with: None })
    }

    pub fn or_of_other_trees(self, roots: &[(PathBuf, String)]) -> Place {
        let is_alone = !self.is_taken() && self.path.parent().is_some_and(are_of_user);
        let text = roots.first().filter(|_| is_alone).and_then(|r| std::fs::read_to_string(r.0.located()).ok());
        Place { others_begin_with: text.map(|text| begins_with(roots, &text)), ..self }
    }

    fn of_another_tree(&self) -> Option<(File, PathBuf)> {
        let begin = self.others_begin_with?;
        of_other_trees(&self.path).into_iter().filter_map(|path| Some((File::open(&path).ok()?, path))).find(|(f, _)| f.lock_shared().is_ok() && kept::begins_alike(f, &self.belongs, begin))
    }

    pub fn is_taken(&self) -> bool {
        self.path.exists()
    }

    pub fn load(&self, restart: Restart) -> Loading {
        let _ = std::fs::remove_file(self.tighter());
        let own = File::open(&self.path).ok().map(|f| (f, self.path.clone()));
        let is_from_elsewhere = own.is_none();
        let Some((file, path)) = own.or_else(|| self.of_another_tree()) else { return Loading::Nothing };
        if file.lock_shared().is_err() || !is_own(&file) {
            return Loading::Nothing;
        }
        if file.metadata().and_then(|m| m.modified()).is_ok_and(|t| t.elapsed().is_ok_and(|unused| unused > USED_AGAIN)) {
            let _ = own_files().append(true).open(&self.path).and_then(|f| f.set_modified(SystemTime::now()));
        }
        match kept::load_state(&file, path.parent().unwrap_or(Path::new("")), &self.belongs, std::env::var_os(UNPACKED_AT_ONCE).is_none(), restart) {
            Ok(at) => {
                let state = unsafe { &mut *(at as *mut State) };
                state.is_from_elsewhere = is_from_elsewhere;
                Loading::State(state)
            }
            Err(_) if image::is_untouched() => Loading::Nothing,
            Err(_) => Loading::Broken,
        }
    }

    pub fn load_another_mode(&self, restart: impl FnOnce() -> Option<Restart>) -> Loading {
        let least = if std::env::var_os(SHARES).is_some_and(|x| x == "always") { 0 } else { WORTH_A_FRONT };
        let is_one = |path: PathBuf| {
            let file = File::open(&path).ok().filter(|f| f.try_lock_shared().is_ok() && is_own(f))?;
            let stamps = kept::is_of_another_mode(&file, &self.belongs, least)?;
            fingerprint::all_current(&stamps).then_some((file, path))
        };
        let found = beside(&self.path).into_iter().find_map(is_one);
        let Some(((file, path), restart)) = found.and_then(|f| Some((f, restart()?))) else { return Loading::Nothing };
        match kept::go_on_from(&file, &path, &self.belongs, restart) {
            Ok(at) => Loading::State(unsafe { &mut *(at as *mut State) }),
            Err(_) if image::is_untouched() => Loading::Nothing,
            Err(_) => Loading::Broken,
        }
    }

    pub fn make_room(&self) {
        let directory = self.path.parent().expect("a state lies in a directory");
        let _ = std::fs::create_dir_all(directory);
        let _ = std::fs::remove_file(&self.path);
    }

    pub fn save(&self, state: State, process_goes_on: bool, try_out: impl Fn(&mut State, Pretended)) {
        self.save_in_its_place(Box::leak(Box::new(state)), process_goes_on, try_out);
    }

    pub fn save_in_its_place(&self, state: &mut State, process_goes_on: bool, try_out: impl Fn(&mut State, Pretended)) {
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
        let Ok(file) = own_files().read(true).write(true).create_new(true).open(&self.path) else { return };
        if file.lock().is_err() {
            return;
        }
        go_on_apart(file, process_goes_on, |file| {
            if let Some(front) = self.write(&file, &self.path, state, try_out)
                && self.path.parent().is_none_or(take_a_free_turn)
            {
                self.tighten(&file, front);
            }
        });
    }

    fn write(&self, file: &File, path: &Path, state: &mut State, try_out: impl Fn(&mut State, Pretended)) -> Option<Option<Front>> {
        kept::goes_on_apart();
        state.settle();
        dream_base::alloc::wipe_freed();
        make_room(path);
        let front = kept::write_front();
        let belongs = Belongs { modes: if state.has_a_front_for_all_modes() { self.belongs.modes } else { Hash128(0, 0) }, ..self.belongs };
        let stamps: Vec<u8> = if belongs.modes == Hash128(0, 0) { vec![] } else { state.loaded.stamps.iter().flat_map(fingerprint::bytes_of).collect() };
        match kept::write_state(file, &belongs, state.begins_with(), &raw const *state as usize, &stamps, front.as_ref()) {
            Ok(written) => {
                if path == self.path {
                    let _ = file.unlock();
                }
                let state = &raw mut *state;
                written.note_what_is_near(file, [Pretended::Body, Pretended::Item].map(|what| {
                    let try_out = &try_out;
                    move || try_out(unsafe { &mut *state }, what)
                }));
                Some(front)
            }
            Err(_) => {
                let _ = file.set_len(0);
                let _ = std::fs::remove_file(path);
                None
            }
        }
    }

    pub fn note_what_was_missed(&self, edited: &Edited) {
        if let Some(of) = edited.only {
            kept::note_what_was_missed(&self.path, number_of(of));
        }
    }

    fn tighter(&self) -> PathBuf {
        self.path.with_extension(TIGHTER)
    }
    fn leave_the_project(&self) {
        if let Some(own) = self.path.parent().filter(|p| p.is_absolute()) {
            let _ = std::env::set_current_dir(own);
        }
    }
    fn tighten(&self, file: &File, front: Option<Front>) {
        self.leave_the_project();
        dream_base::system::give_way();
        let near = if kept::reads_in_parts() { self.pack_tighter(file) } else { None };
        if let Some(front) = front {
            let _ = kept::leave_out_of_the_other(&front, near.as_ref());
        }
        self.path.parent().into_iter().for_each(forget_fronts_of_nobody);
    }
    fn pack_tighter(&self, file: &File) -> Option<Near> {
        let tighter = self.tighter();
        let _ = std::fs::remove_file(&tighter);
        let Ok(new) = own_files().read(true).write(true).create_new(true).open(&tighter) else { return None };
        let is_wanted = || Facts::of_file(&new).is_ok_and(|n| n.links > 0);
        let is_current = || lies_at(file, &self.path);
        let near = kept::write_tighter(file, &new, &self.belongs, &is_wanted).ok();
        if !is_wanted() {
            return near;
        }
        if near.is_none() || !is_current() || std::fs::rename(&tighter, &self.path).is_err() {
            let _ = std::fs::remove_file(&tighter);
        }
        near
    }

    fn next(&self) -> PathBuf {
        self.path.with_extension(NEXT)
    }

    pub fn reserve_first(&self) -> Option<Reserved> {
        std::fs::create_dir_all(self.path.parent()?).ok()?;
        self.fill(self.reserve_next().filter(|_| !self.is_taken())?)
    }

    pub fn fill(&self, next: File) -> Option<Reserved> {
        let path = self.next();
        lies_at(&next, &path).then(|| Reserved(path, next))
    }

    pub fn reserve_next(&self) -> Option<File> {
        let file = own_files().read(true).write(true).create(true).truncate(false).open(self.next()).ok()?;
        (file.try_lock().is_ok() && lies_at(&file, &self.next())).then_some(file)
    }

    pub fn save_next(&self, next: Reserved, state: &'static mut State, try_out: impl Fn(&mut State, Pretended)) {
        let Reserved(path, file) = &next;
        if image::current() == Zone::Kept
            && file.set_len(0).is_ok()
            && let Some(front) = self.write(file, path, state, try_out)
            && lies_at(file, path)
            && std::fs::rename(path, &self.path).is_ok()
        {
            let _ = file.unlock();
            self.tighten(file, front);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    #[test]
    fn who_reserves_a_state_while_another_gives_up_holds_the_file_with_its_name() {
        const EACH: usize = 3000;
        let folder = std::env::temp_dir().join(format!("dream-reserved-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let none = Hash128(0, 0);
        let place = || Place { path: folder.join("state-1"), belongs: Belongs { identity: none, library: none, key: none, modes: none }, others_begin_with: None };
        let (reserved, is_wrong) = (AtomicUsize::new(0), AtomicBool::new(false));
        std::thread::scope(|s| {
            for _ in 0..3 {
                s.spawn(|| {
                    let place = place();
                    let mine = (0..EACH).filter_map(|_| place.reserve_next()).filter_map(|next| {
                        std::thread::yield_now();
                        let held = place.fill(next);
                        is_wrong.fetch_or(held.is_none(), Ordering::Relaxed);
                        held
                    });
                    reserved.fetch_add(mine.count(), Ordering::Relaxed);
                });
            }
        });
        let is_left = place().next().exists();
        let _ = std::fs::remove_dir_all(&folder);
        assert!(!is_wrong.into_inner(), "a file without a name was reserved");
        assert!(!is_left, "a file was left by who gave up");
        let reserved = reserved.into_inner();
        assert!(reserved > EACH / 10, "only {reserved} times a file was reserved");
    }
}
