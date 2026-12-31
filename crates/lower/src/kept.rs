use crate::cx::{ConstKey, Cx, Globals, LangIds, OwnHeap, Part, Roles, Shared, StackNeeds, Standing, Tables};
use crate::grows::{is_growth, told};
use crate::hands::Hands;
use crate::lean::Lean;
use crate::notes::Asking;
use crate::entry::{self, Compiled};
use crate::behind::Pairs;
use crate::crossing;
use crate::scan::Scanned;
use crate::shape::Shapes;
use crate::{Lowered, Opts, Recorded, Warnings, in_order, run_all, warnings_of};
use dream_obj::Target;
use dream_borrow::Answers;
use dream_base::alloc::with_room;
use dream_base::par::par_map;
use dream_base::{BitSet, Diag, FxHashMap, FxHashSet, SourceMap};
use dream_ir::*;
use dream_thir::reads::{Instead, Read, Reads, What, replay, unrecorded};
use dream_thir::{DefId, Program, Ty, TyKind};
use std::sync::Arc;

fn forget_answers(shared: &mut Arc<Shared>) {
    if let Some(s) = Arc::get_mut(shared) {
        s.noticed = Answers::default();
    }
}

pub struct Kept {
    shared: Arc<Shared>,
    lang: LangIds,
    roles: Arc<Roles>,
    t: Tables,
    func: Vec<FuncId>,
    global: Vec<GlobalId>,
    reads: Vec<Reads>,
    uses: Vec<Sym>,
    starts: Vec<u32>,
    defs: Vec<DefId>,
    entries: Vec<FuncId>,
    names: FxHashSet<String>,
    written: FxHashMap<FuncId, usize>,
    twins: Vec<FuncId>,
    twin_names: FxHashSet<String>,
    dependents: Vec<(Read, Dependent)>,
    reached: FxHashSet<DefId>,
    watched: bool,
    heap: OwnHeap,
    warnings: Warnings,
}

pub struct Test {
    pub def: DefId,
    pub functions: Vec<FuncId>,
}
fn tests(p: &Program, t: &Tables, now: impl Fn(FuncId) -> FuncId) -> Vec<Test> {
    let mut all: Vec<Test> = p.tests.iter().filter(|t| dream_thir::Bodies::is_there(p, **t)).map(|t| Test { def: *t, functions: vec![] }).collect();
    let at: FxHashMap<DefId, usize> = all.iter().enumerate().map(|(i, t)| (t.def, i)).collect();
    for shard in &t.insts {
        for (k, f) in shard.lock().unwrap().iter().filter(|x| x.0.part == Part::Fn) {
            if let Some(i) = at.get(&k.def) {
                all[*i].functions.push(now(*f));
            }
        }
    }
    all
}

pub struct Again {
    pub tests: Vec<Test>,
    pub functions: Vec<(FuncId, Function)>,
    pub order: Option<(Vec<FuncId>, Vec<GlobalId>)>,
    pub renamed: bool,
    pub warnings: Vec<Diag>,
}

#[derive(Clone, Copy)]
enum Dependent {
    Unit(FuncId),
    Interface(FuncId),
    Layout(Ty),
    Machine(Ty),
    Boxed(Ty),
    Ending(Ty),
    Places(Ty),
    Shows(Ty),
    Shapes(DefId),
    Constant(ConstKey),
    Note(Asking),
    Summary(DefId, bool),
}

pub(crate) struct Numbering {
    pub func: Vec<FuncId>,
    pub global: Vec<GlobalId>,
    pub reads: Vec<Reads>,
    pub uses: Vec<Sym>,
    pub starts: Vec<u32>,
    pub written: FxHashMap<FuncId, usize>,
}

fn shared_dependents(shared: &Shared, t: &mut Tables, add: &mut impl FnMut(&[Read], Dependent)) {
    for shard in shared.layouts.iter().chain(&t.layouts) {
        shard.lock().unwrap().iter().for_each(|(ty, l)| add(&l.reads, Dependent::Layout(*ty)));
    }
    shared.notes.each(|reads, of| add(reads, Dependent::Note(of)));
    for (summaries, while_compiling) in [(&shared.infos, false), (&shared.infos_while_compiling, true)] {
        summaries.iter().for_each(|(d, s)| add(&s.reads, Dependent::Summary(DefId(d as u32), while_compiling)));
    }
    shared.shapes.iter().flat_map(|s| s.iter()).for_each(|(d, s)| add(s.rests_on(), Dependent::Shapes(DefId(d as u32))));
    t.machines.get_mut().unwrap().iter().for_each(|(ty, m)| add(&m.reads, Dependent::Machine(*ty)));
    t.boxed.get_mut().unwrap().iter().for_each(|(ty, b)| add(b.rests_on(), Dependent::Boxed(*ty)));
    t.ending.get_mut().unwrap().iter().for_each(|(ty, e)| add(e.rests_on(), Dependent::Ending(*ty)));
    t.places.get_mut().unwrap().iter().for_each(|(ty, x)| add(x.rests_on(), Dependent::Places(*ty)));
    t.shows.get_mut().unwrap().iter().for_each(|(ty, x)| add(x.rests_on(), Dependent::Shows(*ty)));
    shared.images.each(|k, reads| add(reads, Dependent::Constant(k)));
    t.consts.get_mut().unwrap().iter().for_each(|(k, c)| add(&c.1, Dependent::Constant(*k)));
}

fn with_summaries(shared: &mut Arc<Shared>, p: &Program, bodies: &dyn crate::Bodies, lang: &LangIds, target: Target, changed: &[Read], only_bodies: bool, dependents: &[(Read, Dependent)]) -> Option<Vec<Read>> {
    let mut all = changed.to_vec();
    let shared = Arc::get_mut(shared)?;
    let is_ours = |r: &Read| matches!(r.what(), What::Body(d) | What::Around(d) if crate::hands::is_ours(p, d));
    let asked = match shared.hands.get() {
        Some(old) if changed.iter().any(is_ours) => {
            let new = if only_bodies {
                let known: Vec<DefId> = changed.iter().filter_map(|r| if let What::Body(d) = r.what() { Some(d) } else { None }).collect();
                old.after(p, bodies, &known)
            } else {
                Hands::of_program(p, bodies)
            };
            let differing = old.differ(&new);
            shared.hands = new.into();
            differing
        }
        _ => vec![],
    };
    let hands = &shared.hands;
    let hands = || hands.get_or_init(|| unrecorded(Instead::ComparedAfterEachEdit, || Hands::of_program(p, bodies)));
    let known = &shared.noticed;
    let noticed = |d: DefId| match known.of(d) {
        Some((n, reads)) => {
            replay(reads);
            n.clone()
        }
        None => Arc::new(dream_borrow::Borrow::with(p, bodies).noticed(d)),
    };
    for (summaries, askers, target, while_compiling) in [(&mut shared.infos, &shared.askers[0], target, false), (&mut shared.infos_while_compiling, &shared.askers[1], Target::for_comptime(target.is_narrow()), true)] {
        let by_hand = askers.after(&asked);
        let rests_on_what_changed = on(dependents, changed).filter_map(|x| if let Dependent::Summary(d, w) = x { (w == while_compiling).then_some(d) } else { None });
        let mut asking: Vec<Read> = rests_on_what_changed.chain(by_hand).map(Read::body).filter(|r| !changed.contains(r)).collect();
        asking.sort_unstable();
        asking.dedup();
        let work: Vec<(&Read, DefId)> = changed.iter().chain(&asking).filter_map(|r| if let What::Body(d) = r.what() { summaries.get(d.0 as usize).map(|_| (r, d)) } else { None }).collect();
        let news = par_map(work.len(), 8, |i| Scanned::of(work[i].1, || crate::scan::scan(p, bodies, &hands, &|| noticed(work[i].1), &|asked| dream_borrow::Borrow::with(p, bodies).texts_that_end_with(work[i].1, asked), lang, target, false, work[i].1)));
        for ((r, d), new) in work.into_iter().zip(news) {
            let Some(old) = summaries.get(d.0 as usize) else { continue };
            if **old == *new {
                summaries.replace(d.0 as usize, new);
                continue;
            }
            if old.face != new.face {
                all.push(Read::summary(d));
            }
            if !old.has_closures_like(&new) {
                all.push(Read::closures(d));
            }
            if asking.contains(r) {
                all.push(*r);
            }
            summaries.replace(d.0 as usize, new);
        }
    }
    let by_others = on(dependents, &all).filter_map(|d| if let Dependent::Shapes(d) = d { Some(d) } else { None });
    let mut again: Vec<DefId> = by_others.chain(all.iter().filter_map(|r| if let What::Body(d) = r.what() { Some(d) } else { None })).collect();
    again.sort_unstable();
    again.dedup();
    for (shapes, summaries) in shared.shapes.iter_mut().zip([&shared.infos, &shared.infos_while_compiling]) {
        for d in &again {
            let Some(old) = shapes.get(d.0 as usize) else { continue };
            let info = summaries.get(d.0 as usize)?;
            let new = Shapes::of(bodies, *d, || info, &|| noticed(*d), &|t| dream_borrow::Borrow::with(p, bodies).may_show(t));
            if !old.look_like(&new) {
                all.push(Read::closures(*d));
            }
            shapes.replace(d.0 as usize, new);
        }
    }
    Some(all)
}

#[derive(Default)]
pub(crate) struct Old {
    changed: FxHashSet<DefId>,
    reshaped: FxHashSet<DefId>,
}

impl Old {
    pub fn of(shared: &Shared, reads: &[Read], headers: &[DefId]) -> Old {
        let differs: FxHashSet<DefId> = reads.iter().filter_map(|r| match r.what() {
            What::Summary(d) if r.is_of_closures() => Some(d),
            What::Around(d) => Some(d),
            _ => None,
        }).chain(headers.iter().copied()).collect();
        let changed: FxHashSet<DefId> = reads.iter().filter_map(|r| if let What::Body(d) | What::Around(d) = r.what() { Some(d) } else { None }).chain(headers.iter().copied()).collect();
        let is_reshaped = |d: &DefId| differs.contains(d) || shared.shapes[0].get(d.0 as usize).is_none();
        Old { reshaped: changed.iter().copied().filter(is_reshaped).collect(), changed }
    }
    pub fn has_changed(&self, d: DefId) -> bool {
        self.changed.contains(&d)
    }
    pub fn is_reshaped(&self, d: DefId) -> bool {
        self.reshaped.contains(&d)
    }
}

fn on<'k>(dependents: &'k [(Read, Dependent)], changed: &'k [Read]) -> impl Iterator<Item = Dependent> + 'k {
    changed.iter().flat_map(|r| {
        let first = dependents.partition_point(|d| d.0 < *r);
        dependents[first..].iter().take_while(move |d| d.0 == *r).map(|d| d.1)
    })
}

fn with_news(cx: &Cx, dependents: &[(Read, Dependent)], mut changed: Vec<Read>) -> Vec<Read> {
    let asking = |changed: &[Read]| on(dependents, changed).filter_map(|d| if let Dependent::Note(of) = d { Some(of) } else { None }).collect();
    changed.extend(cx.news(&changed, asking));
    changed
}

fn forget(cx: &Cx, d: Dependent) {
    match d {
        Dependent::Unit(_) | Dependent::Interface(_) | Dependent::Note(_) | Dependent::Shapes(_) | Dependent::Summary(..) => {}
        Dependent::Layout(ty) => _ = cx.layout_shard(ty).lock().unwrap().remove(&ty),
        Dependent::Machine(ty) => _ = cx.t.machines.lock().unwrap().remove(&ty),
        Dependent::Boxed(ty) => _ = cx.t.boxed.lock().unwrap().remove(&ty),
        Dependent::Ending(ty) => _ = cx.t.ending.lock().unwrap().remove(&ty),
        Dependent::Places(ty) => _ = cx.t.places.lock().unwrap().remove(&ty),
        Dependent::Shows(ty) => _ = cx.t.shows.lock().unwrap().remove(&ty),
        Dependent::Constant(k) => {
            cx.shared.images.forget(&k);
            cx.t.consts.lock().unwrap().remove(&k);
        }
    }
}

pub(crate) fn is_of_old_code(t: Ty, p: &Program, old: &Old) -> bool {
    t.any(&mut |t| names_old_code(t, p, old))
}
fn names_old_code(t: Ty, p: &Program, old: &Old) -> bool {
    match t.kind() {
        TyKind::Closure(d, ..) => d.is_some() && (old.is_reshaped(d) || !p.has_body(d)),
        TyKind::Opaque(d, _) => old.has_changed(d) || !p.has_body(d),
        TyKind::Adt(d, args) => p.adts.get(&d).is_none_or(|a| a.generics.params.len() != args.len()),
        _ => false,
    }
}
pub(crate) fn is_of_no_code(t: Ty, p: &Program, known: &mut FxHashMap<Ty, bool>) -> bool {
    if let Some(is) = known.get(&t) {
        return *is;
    }
    let is = names_old_code(t, p, &Old::default()) || t.any_part(&mut |part| is_of_no_code(part, p, known));
    known.insert(t, is);
    is
}

fn gather<T: Clone>(x: &mut T) {
    *x = x.clone();
}

fn told_with(heap: OwnHeap, all: Vec<Diag>) -> Option<Vec<Diag>> {
    (all.iter().any(is_growth) == (heap == OwnHeap::Always)).then(|| told(all))
}

pub struct Checked {
    shared: Arc<Shared>,
    lang: LangIds,
    roles: Arc<Roles>,
    t: Tables,
    reads: Vec<(FuncId, Reads)>,
    dependents: Vec<(Read, Dependent)>,
    opts: Opts,
    uses: Vec<Sym>,
    starts: Vec<u32>,
    known: Known,
    reached: FxHashSet<DefId>,
    parked: Vec<FuncId>,
}

pub(crate) struct Known {
    pub roots: Vec<FuncId>,
    pub entries: Vec<FuncId>,
    pub of_constants: usize,
    pub warnings: Warnings,
}

impl Known {
    fn reaches_the_same(&self, old: (&[Sym], &[u32]), bodies: &Lowered, roots: &[FuncId]) -> bool {
        let each = |uses: &[Sym]| -> FxHashSet<Sym> { uses.iter().copied().collect() };
        let is_known = |f: FuncId| (f.0 as usize) + 1 < old.1.len();
        roots.iter().all(|f| self.roots.contains(f)) && bodies.iter().all(|(f, c)| is_known(*f) && each(&c.uses) == each(uses_in(old.0, old.1, *f)))
    }
}

fn uses_in<'k>(uses: &'k [Sym], starts: &[u32], f: FuncId) -> &'k [Sym] {
    let i = f.0 as usize;
    if i + 1 >= starts.len() { &[] } else { &uses[starts[i] as usize..starts[i + 1] as usize] }
}

pub(crate) fn all_reached<'k>(cx: &Cx, roots: impl Iterator<Item = FuncId>, gone: &BitSet, uses: impl Fn(FuncId) -> &'k [Sym]) -> Option<BitSet> {
    let (globals, needs) = (cx.t.globals.lock().unwrap(), cx.t.stack_needs.lock().unwrap());
    let (mut functions, mut data) = (BitSet::new(cx.inst_count()), BitSet::new(globals.list.len()));
    let mut work: Vec<Sym> = roots.map(Sym::Func).collect();
    while let Some(s) = work.pop() {
        match s {
            Sym::Func(f) if gone.contains(f.0 as usize) => {
                let key = cx.inst_of(f).key;
                work.push(Sym::Func(*cx.t.insts[Tables::shard(&key)].lock().unwrap().get(&key)?));
            }
            Sym::Func(f) if functions.insert(f.0 as usize) => work.extend_from_slice(uses(f)),
            Sym::Global(g) if data.insert(g.0 as usize) => {
                work.extend(globals.list[g.0 as usize].relocs.iter().map(|r| r.1));
                work.extend(needs.function(g).map(Sym::Func));
            }
            _ => {}
        }
    }
    Some(functions)
}

fn forget_calls(cx: &Cx, gone: &BitSet) -> bool {
    let is_gone = |f: FuncId| {
        let d = cx.inst_of(f).key.def;
        gone.contains(f.0 as usize) || d.is_some() && !cx.p.fns.contains_key(&d)
    };
    let mut behind = cx.t.behind.lock().unwrap();
    behind.lost_one_of(gone) | behind.keep(|f| !is_gone(f), |_| true)
}

fn users<'k>(functions: usize, uses: impl Fn(FuncId) -> &'k [Sym], of: &[GlobalId]) -> Vec<FuncId> {
    if of.is_empty() {
        return vec![];
    }
    (0..functions as u32).map(FuncId).filter(|f| uses(*f).iter().any(|s| matches!(s, Sym::Global(g) if of.contains(g)))).collect()
}

impl Checked {
    pub(crate) fn new(cx: Cx, mut bodies: Lowered, known: Known) -> Checked {
        bodies.sort_unstable_by_key(|b| b.0);
        let (mut uses, mut starts) = (vec![], Vec::with_capacity(cx.inst_count() + 1));
        for (f, c) in &bodies {
            starts.resize(f.0 as usize + 1, uses.len() as u32);
            uses.extend_from_slice(&c.uses);
        }
        starts.resize(cx.inst_count() + 1, uses.len() as u32);
        let Cx { mut shared, t, lang, roles, opts, omits, .. } = cx;
        forget_answers(&mut shared);
        let parked = omits.parked.into_inner().unwrap();
        Checked { shared, lang, roles, t, reads: bodies.into_iter().map(|(f, c)| (f, c.reads)).collect(), dependents: vec![], opts, uses, starts, known, reached: omits.reached, parked }
    }

    fn told_again(cx: &Cx, old: (&[Sym], &[u32]), known: Known, bodies: &mut Lowered, roots: &[FuncId], gone: &BitSet, keeps_data: bool) -> Option<Vec<Diag>> {
        let made = warnings_of(bodies);
        if made.iter().any(|w| w.1.is_error()) || cx.may_show_one_of(made.iter().map(|w| &w.1)) {
            return None;
        }
        if made.is_empty() && known.warnings.is_empty() {
            return Some(vec![]);
        }
        let again: FxHashMap<FuncId, &Compiled> = bodies.iter().map(|(f, c)| (*f, &**c)).collect();
        if keeps_data && gone.iter().next().is_none() && known.reaches_the_same(old, bodies, roots) && made.iter().all(|new| known.warnings.iter().any(|w| w.0 == new.0)) {
            return Some(in_order(known.warnings.into_iter().filter(|w| !again.contains_key(&w.0)).chain(made).map(|w| w.1).collect()));
        }
        let stays = |f: FuncId| !gone.contains(f.0 as usize);
        let roots = known.roots.into_iter().filter(|f| stays(*f)).chain(roots.iter().copied());
        let reached = all_reached(cx, roots, gone, |f| again.get(&f).map_or_else(|| uses_in(old.0, old.1, f), |c| &c.uses))?;
        let (told, unreached): (Warnings, Warnings) = known.warnings.into_iter().filter(|w| stays(w.0) && !again.contains_key(&w.0)).chain(made).partition(|w| reached.contains(w.0.0 as usize));
        let is_certain = known.of_constants == 0 && cx.t.behind.lock().unwrap().is_empty();
        (unreached.is_empty() || is_certain).then(|| in_order(told.into_iter().map(|w| w.1).collect()))
    }

    pub fn only_looked(&self) -> bool {
        !self.opts.splices_small
    }
    pub fn settle(&mut self) {
        let mut all = vec![];
        let mut add = |reads: &[Read], d: Dependent| all.extend(reads.iter().map(|r| (*r, d)));
        std::mem::take(&mut self.reads).iter().for_each(|(f, reads)| add(reads, Dependent::Unit(*f)));
        for (i, inst) in self.t.table.get_mut().unwrap().iter().enumerate() {
            add(&inst.reads, Dependent::Interface(FuncId(i as u32)));
        }
        Arc::get_mut(&mut self.shared).expect("nothing is being compiled").settle();
        shared_dependents(&self.shared, &mut self.t, &mut add);
        all.sort_by_key(|(r, _)| *r);
        self.dependents = all;
    }

    pub fn gather(&mut self) {
        gather(&mut self.dependents);
    }

    pub fn redo(mut self, p: &Program, noticed: Answers, sources: &SourceMap, target: Target, bodies: &[DefId], headers: &[DefId], reads: &[Read], only_bodies: bool) -> Option<Vec<Diag>> {
        let opts = Opts { target, without_program: crate::is_without_program(p), ..self.opts };
        if (crate::with_own_heap(p, opts).heap == OwnHeap::Never) != (opts.heap == OwnHeap::Never) {
            return None;
        }
        let standing = Arc::get_mut(&mut self.shared)?.take_in(p, noticed, sources, opts, only_bodies)?;
        let lean = Lean::new(p, p, &opts);
        let lang = self.lang.again(p);
        let mut changed = with_summaries(&mut self.shared, p, &lean, &lang, target, reads, only_bodies, &self.dependents)?;
        changed.extend(standing.companions.iter().map(|d| Read::summary(*d)));
        changed.extend(headers.iter().map(|d| Read::closures(*d)));
        let mut cx = Cx::with(p, &lean, sources, opts, lang, self.roles.again(p), self.shared, self.t);
        let changed = with_news(&cx, &self.dependents, changed);
        let old = cx.inst_count();
        cx.omits = crate::cx::Omits::of_a_check(self.reached);
        let bodies_read: Vec<Read> = bodies.iter().map(|d| Read::body(*d)).collect();
        let of_old_code = Old::of(&cx.shared, &[&changed[..], &bodies_read].concat(), headers);
        let before = crossing::begin_again(&cx, &of_old_code);
        let lost = cx.t.behind.lock().unwrap().drop_of_old_code(p, &of_old_code);
        let (mut again, mut gone) = (BitSet::new(old), BitSet::new(old));
        cx.t.instances_of(headers).iter().for_each(|f| _ = gone.insert(f.0 as usize));
        let mut constants = vec![];
        for f in users(old, |f| uses_in(&self.uses, &self.starts, f), &lost) {
            again.insert(f.0 as usize);
        }
        for d in on(&self.dependents, &changed) {
            match d {
                Dependent::Unit(f) if cx.inst_of(f).key.part == Part::Early => _ = gone.insert(f.0 as usize),
                Dependent::Unit(f) => _ = again.insert(f.0 as usize),
                Dependent::Interface(f) => _ = gone.insert(f.0 as usize),
                d => forget(&cx, d),
            }
            if let Dependent::Constant(k) = d {
                constants.push(k);
            }
        }
        if opts.heap == OwnHeap::Always && cx.provides_heaps() {
            return None;
        }
        let is_left = |f: &FuncId| {
            let main = cx.inst_of(*f).key.def;
            p.main != Some(main) && !p.mains.contains(&main)
        };
        self.known.entries.iter().filter(|f| is_left(f)).for_each(|f| _ = gone.insert(f.0 as usize));
        let names_old = |i: &usize| {
            let key = cx.inst_of(FuncId(*i as u32)).key;
            let is_inside = matches!(key.part, Part::Closure(_) | Part::OwnedCode(_) | Part::Held { .. } | Part::Next | Part::State);
            let is_deleted = key.def.is_some() && (is_inside || matches!(key.part, Part::Fn | Part::Lent | Part::Chained)) && !p.fns.contains_key(&key.def) && !p.has_body(key.def);
            let is_other = if matches!(key.part, Part::Next | Part::State) { of_old_code.has_changed(key.def) } else { is_inside && of_old_code.is_reshaped(key.def) };
            is_deleted || is_other || key.args.iter().any(|t| is_of_old_code(*t, p, &of_old_code))
        };
        let calls = cx.t.behind.lock().unwrap().calls();
        again.iter().chain(calls.iter().chain(&self.parked).map(|f| f.0 as usize)).filter(names_old).for_each(|i| _ = gone.insert(i));
        for i in gone.iter() {
            let key = cx.inst_of(FuncId(i as u32)).key;
            cx.t.insts[Tables::shard(&key)].lock().unwrap().remove(&key);
        }
        if forget_calls(&cx, &gone) || !lost.is_empty() || !headers.is_empty() {
            cx.t.behind.lock().unwrap().forget_pairs();
        }
        let keeps_data = lost.is_empty() && constants.is_empty();
        constants.retain(|k| k.1.is_empty());
        self.parked.retain(|f| !gone.contains(f.0 as usize));
        *cx.omits.parked.get_mut().unwrap() = self.parked;
        let known = cx.inst_count();
        crate::check_constants(&cx, &crate::constants_of(p, sources, bodies.iter().copied(), &constants), true);
        self.known.of_constants += cx.inst_count() - known;
        let roots = crate::check_instances(&cx, p, sources, bodies.iter().copied());
        again.iter().filter(|i| !gone.contains(*i)).for_each(|i| cx.queue.push(FuncId(i as u32)));
        let mut again = crate::run_apart(&mut cx, &mut if standing.companions.is_empty() { old } else { 0 });
        let is_clean = !cx.is_left() && crossing::is_looked_at(&cx, before) && cx.diags.lock().unwrap().is_empty();
        let told = if is_clean { Checked::told_again(&cx, (&self.uses, &self.starts), self.known, &mut again, &roots, &gone, keeps_data) } else { None };
        std::mem::forget((cx, again));
        told_with(opts.heap, told?)
    }
}

impl Kept {
    pub(crate) fn new(cx: Cx, n: Numbering, warnings: Warnings) -> Kept {
        let Cx { mut shared, t, opts, lang, roles, omits, .. } = cx;
        forget_answers(&mut shared);
        Kept { shared, lang, roles, t, func: n.func, global: n.global, reads: n.reads, uses: n.uses, starts: n.starts, defs: vec![], entries: vec![], names: FxHashSet::default(), written: n.written, twins: vec![], twin_names: FxHashSet::default(), dependents: vec![], reached: omits.reached, watched: opts.watched, heap: opts.heap, warnings }
    }

    pub fn functions(&self, module: &Module) -> Vec<FuncId> {
        let mut all: Vec<FuncId> = module.decls.ids().collect();
        for (i, f) in self.func.iter().enumerate().filter(|f| f.1.is_some()) {
            all[f.0 as usize] = FuncId(i as u32);
        }
        all
    }

    pub fn recorded<'a>(mut self, mut module: Module, p: &'a Program, bodies: &'a dyn crate::Bodies, sources: &'a SourceMap, opts: Opts) -> Recorded<'a> {
        let opts = Opts { record: true, heap: self.heap, ..opts };
        if self.func.is_empty() {
            self.t.take_globals_of(&mut module);
        }
        let lean = Box::leak(Box::new(Lean::new(p, bodies, &opts)));
        let mut cx = Cx::with(p, lean, sources, opts, self.lang.again(p), self.roles.again(p), self.shared, self.t);
        (cx.omits.is_on, cx.omits.parks, cx.omits.reached) = (true, true, self.reached);
        Recorded::new(cx)
    }

    pub fn tests(&self, p: &Program) -> Vec<Test> {
        tests(p, &self.t, |f| if self.func.is_empty() { f } else { self.func[f.0 as usize] })
    }

    pub fn settle(&mut self, module: &Module) {
        let func = std::mem::take(&mut self.func);
        let global = std::mem::take(&mut self.global);
        let of_func = |f: FuncId| func.get(f.0 as usize).copied().filter(|f| f.is_some());
        let of_global = |g: GlobalId| global.get(g.0 as usize).copied().filter(|g| g.is_some());
        let moved = |s: Sym| match s {
            Sym::Func(f) => Sym::Func(func[f.0 as usize]),
            Sym::Global(g) => Sym::Global(global[g.0 as usize]),
        };
        self.uses.iter_mut().for_each(|s| *s = moved(*s));

        let table = self.t.table.get_mut().unwrap();
        let mut settled = vec![None; module.decls.len()];
        for (i, inst) in table.iter().enumerate() {
            if let Some(f) = of_func(FuncId(i as u32)) {
                settled[f.0 as usize] = Some(*inst);
            }
        }
        *table = with_room(settled.into_iter().map(|i| i.expect("every function has an instance")));
        self.defs = table.iter().map(|i| i.key.def).collect();
        self.entries = (0..table.len() as u32).map(FuncId).filter(|f| crate::is_an_entry(table[f.0 as usize])).collect();
        for shard in &mut self.t.insts {
            shard.get_mut().unwrap().retain(|_, id| of_func(*id).inspect(|f| *id = *f).is_some());
        }
        let behind = self.t.behind.get_mut().unwrap();
        behind.renumber(of_func, of_global);
        let globals = self.t.globals.get_mut().unwrap();
        let list = std::mem::take(&mut globals.list);
        let by_content = std::mem::take(&mut globals.by_content);
        for id in by_content.into_values() {
            if let Some(g) = of_global(id) {
                globals.by_content.insert(Globals::content(&behind.codes().with_tables(g, &module.globals[g]), &list[id.0 as usize].name), g);
            }
        }
        self.t.consts.get_mut().unwrap().retain(|_, (id, _)| id.is_none_or(|g| of_global(g).inspect(|g| *id = Some(*g)).is_some()));
        let found = |s: Sym| match s {
            Sym::Func(f) => of_func(f).map(Sym::Func),
            Sym::Global(g) => of_global(g).map(Sym::Global),
        };
        self.t.machines.get_mut().unwrap().retain(|_, m| {
            let m = Arc::get_mut(m).expect("nothing is being compiled");
            crate::renumber(&mut m.f, found).is_some()
        });
        let needs = self.t.stack_needs.get_mut().unwrap();
        let mut moved = StackNeeds::default();
        needs.iter().filter_map(|(f, g)| Some((of_func(f)?, of_global(g)?))).for_each(|(f, g)| moved.add(f, g));
        *needs = moved;

        let own_name = |f: FuncId| &module.decls[f].name[..self.written.get(&f).copied().unwrap_or(module.decls[f].name.len())];
        self.twin_names = self.written.keys().map(|f| own_name(*f).to_owned()).collect();
        self.twins = module.decls.ids().filter(|f| self.twin_names.contains(own_name(*f))).collect();
        self.names = module.decls.ids().map(|f| own_name(f).to_owned()).collect();
        self.depend();
    }

    pub fn gather(&mut self) {
        gather(&mut self.dependents);
        gather(&mut self.uses);
        gather(&mut self.starts);
        gather(&mut self.defs);
        gather(&mut self.names);
        gather(&mut self.twins);
        gather(&mut self.twin_names);
    }

    fn depend(&mut self) {
        let mut all = vec![];
        let mut add = |reads: &[Read], d: Dependent| all.extend(reads.iter().map(|r| (*r, d)));
        for (i, reads) in std::mem::take(&mut self.reads).iter().enumerate() {
            add(reads, Dependent::Unit(FuncId(i as u32)));
        }
        for (i, inst) in self.t.table.get_mut().unwrap().iter().enumerate() {
            add(&inst.reads, Dependent::Interface(FuncId(i as u32)));
        }
        Arc::get_mut(&mut self.shared).expect("nothing is being compiled").settle();
        shared_dependents(&self.shared, &mut self.t, &mut add);
        all.sort_by_key(|(r, _)| *r);
        self.dependents = all;
    }

    pub fn lines(&self) -> impl Iterator<Item = u32> {
        self.dependents.iter().rev().map_while(|(r, _)| match r.what() {
            What::Line(at) => Some(at),
            _ => None,
        })
    }

    fn of(&self, f: FuncId) -> &[Sym] {
        uses_in(&self.uses, &self.starts, f)
    }

    fn fill_again(&self, cx: &Cx, known: usize, visited: &BitSet, seen: &FxHashSet<GlobalId>, made: &mut FxHashMap<FuncId, Box<Compiled>>) -> Option<Vec<FuncId>> {
        let mut moved: FxHashMap<GlobalId, GlobalId> = FxHashMap::default();
        let codes = cx.t.behind.lock().unwrap().codes().clone();
        let tables = cx.contents();
        let (recoded, retold) = cx.t.behind.lock().unwrap().codes().changed_since(&codes);
        for (at, table) in tables {
            let is_same = |old: &Global| (&old.data, &old.relocs) == (&table.data, &table.relocs);
            let is_known = (at.0 as usize) < known;
            if is_known && is_same(&cx.t.globals.lock().unwrap().list[at.0 as usize]) {
                continue;
            }
            let to = if is_known { cx.reserve_global() } else { at };
            cx.fill_global(to, table);
            if to != at {
                moved.insert(at, to);
            }
        }
        cx.move_tables(&moved);
        let is_moved = |s: &Sym| matches!(s, Sym::Global(g) if moved.contains_key(g));
        let is_recoded = |s: &Sym| matches!(s, Sym::Global(g) if recoded.contains(g));
        if !recoded.is_empty() && seen.iter().any(|g| cx.t.globals.lock().unwrap().list[g.0 as usize].relocs.iter().any(|r| is_recoded(&r.1))) {
            return None;
        }
        if !moved.is_empty() {
            if seen.iter().any(|g| !moved.contains_key(g) && cx.t.globals.lock().unwrap().list[g.0 as usize].relocs.iter().any(|r| is_moved(&r.1))) {
                return None;
            }
            cx.t.machines.lock().unwrap().retain(|_, m| !crate::uses_of(&m.f).iter().any(is_moved));
        }
        let behind = |f: FuncId| cx.t.behind.lock().unwrap().is_call(f);
        let uses = |f: FuncId| made.get(&f).map_or_else(|| self.of(f), |c| &c.uses);
        let is_settled_anew = |f: FuncId| !made.contains_key(&f) && (retold.contains(&f) || uses(f).iter().any(is_recoded));
        let again: Vec<FuncId> = visited.iter().map(|f| FuncId(f as u32)).filter(|f| behind(*f) || !moved.is_empty() && uses(*f).iter().any(is_moved) || is_settled_anew(*f)).collect();
        let instances = cx.inst_count();
        again.iter().for_each(|f| cx.queue.push(*f));
        let new = run_all(cx);
        let is_known = |s: &Sym| match s {
            Sym::Func(f) => visited.contains(f.0 as usize),
            Sym::Global(g) => seen.contains(g) || cx.t.behind.lock().unwrap().is_table(*g),
        };
        let is_whole = new.len() == again.len() && cx.inst_count() == instances && cx.diags.lock().unwrap().is_empty() && new.iter().all(|(_, c)| c.uses.iter().all(is_known));
        made.extend(new);
        is_whole.then_some(retold)
    }

    pub fn redo(&mut self, p: &Program, bodies: &dyn crate::Bodies, noticed: Answers, sources: &SourceMap, opts: Opts, module: &mut Module, changed: &[Read], headers: &[DefId], only_bodies: bool, with_order: bool) -> Option<Again> {
        if opts.watched != self.watched || (crate::with_own_heap(p, opts).heap == OwnHeap::Never) != (self.heap == OwnHeap::Never) {
            return None;
        }
        let opts = Opts { heap: self.heap, ..opts };
        let Standing { lawful, companions } = Arc::get_mut(&mut self.shared)?.take_in(p, noticed, sources, opts, only_bodies)?;
        let headers = &[headers, &lawful].concat();
        let lean = Lean::new(p, bodies, &opts);
        let lang = self.lang.again(p);
        let mut changed = with_summaries(&mut self.shared, p, &lean, &lang, opts.target, changed, only_bodies, &self.dependents)?;
        changed.extend(lawful.iter().chain(&companions).map(|d| Read::summary(*d)).chain(headers.iter().map(|d| Read::closures(*d))));
        let mut t = std::mem::take(&mut self.t);
        let old = module.decls.len();
        t.take_globals_of(module);
        let mut cx = Cx::with(p, &lean, sources, opts, lang, self.roles.again(p), self.shared.clone(), t);
        if opts.heap == OwnHeap::Always && cx.provides_heaps() || cx.lends_texts_anew(&changed) {
            return None;
        }
        let changed = with_news(&cx, &self.dependents, changed);
        let before = crossing::begin_again(&cx, &Old::of(&cx.shared, &changed, headers));
        let lost = cx.t.behind.get_mut().unwrap().drop_of_old_code(p, &Old::default());
        cx.omits.is_on = true;
        cx.omits.reached = self.reached.clone();
        let mut reached: FxHashSet<DefId> = FxHashSet::default();
        let mut is_reshaped = false;
        let mut stale = BitSet::new(old);
        let mut gone = BitSet::new(old);
        let mut drop_inst = |cx: &Cx, f: FuncId, stale: &mut BitSet| {
            stale.insert(f.0 as usize);
            gone.insert(f.0 as usize);
            if module.entry != Some(f) {
                self.names.remove(&std::mem::take(&mut module.decls[f].name));
            }
            let key = cx.inst_of(f).key;
            cx.t.insts[Tables::shard(&key)].lock().unwrap().remove(&key);
        };
        for f in cx.t.instances_of(headers) {
            drop_inst(&cx, f, &mut stale);
        }
        for d in on(&self.dependents, &changed) {
            match d {
                Dependent::Unit(f) => _ = stale.insert(f.0 as usize),
                Dependent::Interface(f) => drop_inst(&cx, f, &mut stale),
                d => {
                    is_reshaped |= matches!(d, Dependent::Layout(t) if cx.t.behind.lock().unwrap().holds(t));
                    forget(&cx, d);
                }
            }
        }
        users(old, |f| self.of(f), &lost).into_iter().for_each(|f| _ = stale.insert(f.0 as usize));
        let is_paired_anew = forget_calls(&cx, &gone) || !lost.is_empty() || !headers.is_empty();
        let known_tables = cx.t.globals.get_mut().unwrap().list.len();
        let known_behind = cx.t.behind.get_mut().unwrap().count();
        let mut pairs = Pairs::after(&cx, is_paired_anew);
        let mut is_answered_anew = false;
        let root = module.entry?;
        let entered = cx.inst_of(root).key;
        if entered.part == Part::Entry && p.main != Some(entered.def) {
            let main = p.main?;
            if !cx.enter_by(root, main) {
                return None;
            }
            stale.insert(root.0 as usize);
            self.defs[root.0 as usize] = main;
        }
        let mut made: FxHashMap<FuncId, Box<Compiled>> = FxHashMap::default();
        let mut seen: FxHashSet<GlobalId> = FxHashSet::default();
        let mut visited = BitSet::new(old);
        let mut work = vec![Sym::Func(root)];
        loop {
            let mut wave = vec![];
            while let Some(s) = work.pop() {
                if let Sym::Func(f) = s
                    && let d = self.defs.get(f.0 as usize).copied().unwrap_or_else(|| cx.inst_of(f).key.def)
                    && d.is_some()
                    && cx.shared.companions.contains(d.0 as usize)
                {
                    reached.insert(d);
                }
                let has_gone = |f: FuncId| self.of(f).iter().any(|s| matches!(s, Sym::Func(g) if gone.contains(g.0 as usize)));
                match s {
                    Sym::Func(f) if visited.insert(f.0 as usize) => match made.get(&f) {
                        _ if cx.t.behind.lock().unwrap().is_call(f) => is_answered_anew |= stale.contains(f.0 as usize) || has_gone(f),
                        Some(c) => work.extend_from_slice(&c.uses),
                        None if stale.contains(f.0 as usize) || has_gone(f) => wave.push(f),
                        None => work.extend_from_slice(self.of(f)),
                    },
                    Sym::Global(g) if seen.insert(g) => {
                        if cx.t.behind.lock().unwrap().is_table(g) {
                            continue;
                        }
                        work.extend(cx.t.globals.lock().unwrap().list[g.0 as usize].relocs.iter().map(|r| r.1));
                        work.extend(cx.t.stack_needs.lock().unwrap().function(g).map(Sym::Func));
                    }
                    _ => {}
                }
            }
            if wave.is_empty() {
                let called = |f: FuncId| visited.contains(f.0 as usize);
                let more = pairs.more(&cx, called, |g| seen.contains(&g));
                work.extend(more.into_iter().filter(|a| !called(*a)).map(Sym::Func));
                if work.is_empty() {
                    break;
                }
                made.extend(run_all(&cx));
            }
            wave.iter().for_each(|f| cx.queue.push(*f));
            made.extend(run_all(&cx));
            if *cx.outgrown.get_mut() || !cx.diags.get_mut().unwrap().is_empty() {
                return None;
            }
            for f in &wave {
                work.extend_from_slice(&made.get(f)?.uses);
            }
        }
        cx.compare_what_is_kept();
        if !crossing::is_looked_at(&cx, before) || *cx.outgrown.get_mut() || !cx.diags.get_mut().unwrap().is_empty() {
            return None;
        }
        let is_shorter = cx.t.behind.get_mut().unwrap().keep(|f| visited.contains(f.0 as usize), |g| seen.contains(&g));
        if is_shorter || is_reshaped || is_paired_anew || is_answered_anew || cx.t.behind.get_mut().unwrap().count() != known_behind {
            for f in self.fill_again(&cx, known_tables, &visited, &seen, &mut made)?.into_iter().filter(|f| (f.0 as usize) < old) {
                module.decls[f].attrs.is_told_apart = cx.t.behind.get_mut().unwrap().is_told_apart(f);
            }
        }

        if reached != self.reached {
            return None;
        }
        let is_entered = self.entries.iter().any(|f| visited.contains(f.0 as usize)) || (self.defs.len()..cx.inst_count()).any(|f| visited.contains(f) && crate::is_entry(&cx, FuncId(f as u32)));
        let said = |g: &dream_ir::Global| !g.writable && g.name == dream_ir::ENTERED_BY_C && g.data != [is_entered as u8];
        if cx.t.globals.get_mut().unwrap().list.iter().any(said) {
            return None;
        }

        let count = cx.inst_count();
        let mut clashes = false;
        for i in old..count {
            let inst = cx.inst_of(FuncId(i as u32));
            let name = cx.name_of(&inst.key);
            clashes |= self.twin_names.contains(&name) || !self.names.insert(name.clone());
            let span = p.defs.get(inst.key.def).map_or(dream_base::Span::NONE, |d| d.span);
            module.decls.push(FuncDecl { name, sig: inst.abi.sig.passed_in_halves(dream_ir::Type::MAX_PASSED_BYTES), attrs: cx.attrs_of(FuncId(i as u32), inst), span, given: vec![] });
        }
        let mut order = None;
        let mut renamed = false;
        {
            let globals = &cx.t.globals.lock().unwrap().list;
            let needs = cx.t.stack_needs.lock().unwrap().clone();
            if clashes || with_order || !self.twins.is_empty() {
                let uses = |f: FuncId| made.get(&f).map_or_else(|| self.of(f), |m| &m.uses);
                order = Some(crate::order(root, count, globals, &needs, |f, work| work.extend_from_slice(uses(f))));
            }
            let mut seen: FxHashMap<String, u32> = FxHashMap::default();
            for &f in order.iter().flat_map(|o| &o.0).filter(|f| clashes || self.twins.binary_search(f).is_ok()) {
                let old = &module.decls[f].name;
                let new = entry::number(&mut seen, old[..self.written.get(&f).copied().unwrap_or(old.len())].to_owned());
                if *old != new {
                    module.decls[f].name = new;
                    renamed = true;
                }
            }
        }
        let is_told = |f: FuncId| visited.contains(f.0 as usize);
        let kept = std::mem::take(&mut self.warnings).into_iter().filter(|(f, _)| is_told(*f) && !made.contains_key(f)).map(|w| w.1);
        let new = made.iter().filter(|(f, _)| is_told(**f)).flat_map(|(_, c)| c.warnings.iter().cloned());
        let warnings = told_with(self.heap, in_order(kept.chain(new).collect()))?;
        let mut done: Vec<(FuncId, Function)> = vec![];
        let mut codes = cx.t.behind.get_mut().unwrap().codes().clone();
        let mut sigs: FxHashMap<Sig, SigId> = FxHashMap::default();
        for (f, c) in made {
            if sigs.is_empty() && !c.sigs.is_empty() {
                sigs.extend(module.sigs.iter_enumerated().map(|(id, s)| (s.clone(), id)));
            }
            let ids: Vec<SigId> = c.sigs.into_iter().map(|s| *sigs.entry(s).or_insert_with_key(|s| module.sigs.push(s.clone()))).collect();
            let mut body = c.f;
            codes.settle(f, &mut body);
            crate::callees(&mut body, |c| {
                if let Callee::Indirect(_, s) = c {
                    *s = ids[s.0 as usize];
                }
            });
            done.push((f, body));
        }
        done.sort_by_key(|d| d.0);
        let tests = if opts.tests { tests(p, &cx.t, |f| f) } else { vec![] };
        let mut globals = std::mem::take(&mut cx.t.globals.get_mut().unwrap().list);
        for (f, g) in cx.t.stack_needs.get_mut().unwrap().iter() {
            globals[g.0 as usize].name = crate::need_name(&module.decls[f].name);
        }
        crate::say_who_enters(&mut globals, is_entered);
        codes.put_into(&globals.iter().enumerate().map(|(k, g)| (GlobalId(k as u32), g)).collect::<Vec<_>>());
        codes.name_in(&mut globals);
        *cx.t.behind.get_mut().unwrap().codes_mut() = codes;
        module.globals.raw = globals;
        self.t = std::mem::take(&mut cx.t);
        Some(Again { tests, functions: done, order, renamed, warnings })
    }
}
