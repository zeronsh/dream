use crate::abi::{self, FnAbi};
use crate::fx::Provider;
use crate::made::Within;
use crate::layout::*;
use crate::scan::Scanned;
use crate::shape::Captured;
use crate::turns::cached;
use dream_borrow::Answers;
use dream_base::hash::StableHasher;
use dream_base::par::Queue;
use dream_base::{BitSet, Diag, FxHashMap, FxHashSet, Hash128, SourceMap, Span, Symbol, sym};
use dream_ir::{FuncId, Global, GlobalId, Module, Sym, Type};
use dream_obj::{Arch, EXPORT_PREFIX, EXTERN_PREFIX, Form, Os, Target};
use dream_sema::resolve;
use dream_thir::reads::{Instead, Read, Reads, note, replay, tracked, unrecorded};
use dream_thir::*;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Returning {
    Never,
    Useful,
    Everywhere,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Told {
    Nothing,
    WhatStays,
    WhatMayStay,
}

#[derive(Clone, Copy, Debug)]
pub struct Opts {
    pub small: bool,
    pub target: Target,
    pub tests: bool,
    pub inline: bool,
    pub check_facts: bool,
    pub laws: bool,
    pub shared_blocks: bool,
    pub contracts: bool,
    pub homes: bool,
    pub record: bool,
    pub choices: bool,
    pub watched: bool,
    pub watches_all: bool,
    pub leaks: bool,
    pub tells_leaks: Told,
    pub covered: bool,
    pub ordered: bool,
    pub widens_words: bool,
    pub points: Option<&'static crate::Points>,
    pub returning: Returning,
    pub card: bool,
    pub near: bool,
    pub without_program: bool,
    pub exports_of_std: bool,
    pub before_avx: bool,
    pub for_debug: bool,
    pub closes_what_ended: bool,
    pub closes_every_page: bool,
    pub interpreted: bool,
    pub heap: OwnHeap,
    pub only_uses: bool,
    pub splices_small: bool,
    pub hands_out_code: bool,
    pub asks_ready: Option<Symbol>,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum OwnHeap {
    #[default]
    Never,
    WhenItGrows,
    Always,
}
impl Default for Opts {
    fn default() -> Self {
        Opts { target: Target::X64_LINUX, small: false, tests: false, inline: true, check_facts: false, laws: false, shared_blocks: false, contracts: false, homes: false, record: false, choices: false, watched: false, watches_all: false, leaks: false, tells_leaks: Told::Nothing, covered: false, ordered: false, widens_words: false, points: None, returning: Returning::Useful, card: false, near: false, without_program: false, exports_of_std: false, before_avx: false, for_debug: false, closes_what_ended: false, closes_every_page: false, interpreted: false, heap: OwnHeap::Never, only_uses: false, splices_small: true, hands_out_code: false, asks_ready: None }
    }
}

macro_rules! lang_ids {
    ($($field:ident = $name:expr),* $(,)?) => {
        #[derive(Clone, Copy, Debug)]
        pub struct LangIds { changes: u32, $(pub $field: DefId),* }
        impl LangIds {
            pub fn load(p: &Program) -> LangIds { LangIds { changes: p.lang.changes, $($field: p.lang.get($name).unwrap_or(DefId::NONE)),* } }
            pub fn again(self, p: &Program) -> LangIds { if self.changes == p.lang.changes { self } else { LangIds::load(p) } }
        }
    };
}
lang_ids! {
    option = "Option", result = "Result", vec = "Vec", string = "String", ordering = "Ordering", range_inclusive = "RangeInclusive",
    alloc = "Alloc", heap_alloc = "Heap.alloc", heap_alloc_zeroed = "Heap.alloc_zeroed", heap_grow = "Heap.grow", heap_release = "Heap.release", heap_starts_in = "Heap.starts_in", leaks_made = "leaks.made", leaks_freed = "leaks.freed", leaks_ended = "leaks.ended", heap_free = "Heap.free", heap_free_spoiled = "Heap.free_spoiled", arena = "Arena", arena_has_made = "Arena.has_made", arena_mark = "Arena.mark", arena_mark_in_line = "Arena.mark_in_line", arena_chunks = "Arena.chunks_so_far", arena_take_back = "Arena.take_back", arena_mark_alone = "Arena.mark_alone", arena_take_back_alone = "Arena.take_back_alone", arena_take_back_spoiled = "Arena.take_back_spoiled", shared_arena = "SharedArena", shared_arena_has_made = "SharedArena.has_made", shared_heap = "SharedHeap", lent = "Lent", shared_heap_free = "SharedHeap.free", shared_heap_free_spoiled = "SharedHeap.free_spoiled", heap = "Heap", heap_elsewhere = "HeapElsewhere", heap_elsewhere_free = "HeapElsewhere.free", heap_elsewhere_free_spoiled = "HeapElsewhere.free_spoiled", release = "Release", release_at_end = "ReleaseAtEnd", display = "Display", debug = "Debug", eq = "Eq", ord = "Ord", hash = "Hash", iter = "Iter", map = "Map",
    half_wide = "half.wide", half_near = "half.near", half_near_double = "half.near_double", half_fused = "half.fused", float_rem = "float.rem", fused_single = "float.fused_single", fused_double = "float.fused_double", fused_singles = "float.fused_singles", fmt = "Fmt", fmt_write = "Fmt.write", fmt_pad_left = "Fmt.pad_left", spec = "Spec",
    vec_with_len = "Vec.with_len", vec_zeroed = "Vec.zeroed", vec_drop = "Vec.drop", vec_free = "Vec.free", string_free = "String.free", vec_dispose = "Vec.dispose", map_dispose = "Map.dispose", deque_dispose = "Deque.dispose", slice_dispose = "Slice.dispose", dispose_apart = "dispose_apart", over_apart = "over_apart", map_drop = "Map.drop", deque = "Deque", deque_drop = "Deque.drop", boxed = "Box", box_drop = "Box.drop", box_dispose = "Box.dispose", vec_leak = "Vec.leak", vec_grow_for = "Vec.grow_for", vec_into_iter = "Vec.into_iter", vec_for_count = "Vec.for_count", map_iter = "Map.iter", map_keys = "Map.keys", map_values = "Map.values", map_into_iter = "Map.into_iter", set_iter = "Set.iter", vec_repeat = "Vec.repeat", vec_repeat_clones = "Vec.repeat_clones", vec_resize = "Vec.resize", vec_resize_with_zeros = "Vec.resize_with_zeros", slice_fill = "Slice.fill", array_default = "Array.default",
    fmt_to_string = "fmt.to_string", fmt_texts = "fmt.texts", outside = "thread.outside", threads_start = "Threads.start", threads = "Threads", tasks = "Tasks", tasks_spawn = "Tasks.spawn", io_spawn = "Io.spawn", io_race = "Io.race", io_both = "Io.both", io_race_each = "Io.race_each", io_map = "Io.map", io_scope = "Io.scope", race_and_drop = "race_and_drop", both_or_drop = "both_or_drop", race_each_and_drop = "race_each_and_drop", map_or_drop = "map_or_drop", scope_or_drop = "scope_or_drop", io_within = "Io.within", io_each = "Io.each", within_or_drop = "within_or_drop", each_or_drop = "each_or_drop", tasks_spawn_or_drop = "Tasks.spawn_or_drop", channel_send = "Channel.send", channel_send_or_drop = "Channel.send_or_drop", kept_until_over = "kept_until_over", fmt_check_room = "fmt.check_room", fmt_append = "fmt.append", fmt_append_few = "fmt.append_few", fmt_begin_in = "fmt.begin_in", fmt_end_in = "fmt.end_in", string_push_str = "String.push_str", ghost = "Ghost",
    rt_args = "rt.args", tell_of_libraries = "sys.tell_of_libraries", bare_begin = "bare.begin", rt_trapped = "rt.trapped", attach = "c.attach", detach = "c.detach", ready = "c.ready", through = "c.through", free_stack = "c.free_stack", beside = "c.beside", rt_exit = "rt.exit", report = "rt.report", cut_inside = "str.cut_inside", fail_display = "rt.fail_display", fail_debug = "rt.fail_debug", fail_name = "rt.fail_name",
    host_ticket = "task.host_ticket", wait_for_ticket = "task.wait_for_ticket", has_thrown = "c.has_thrown",
    page_told_display = "c.page_told_display", page_told_debug = "c.page_told_debug", page_told_name = "c.page_told_name", c_region = "c.region",
    held = "host.Held", host_change = "host.change", host_changed = "host.changed", host_look = "host.look", host_look_long = "host.look_long", host_looked_long = "host.looked_long", host_take = "host.take", host_begin = "host.begin", host_keep = "host.keep", host_end = "host.end", host_ended = "host.ended", host_keep_list = "host.keep_list", host_keep_text = "host.keep_text", host_given = "host.given", host_given_text = "host.given_text", host_guard = "host.Guard", host_entered = "host.Entered", host_shut = "host.shut", host_open = "host.open", host_rescue = "host.rescue", host_attach = "host.attach", host_ready = "host.ready",
    rt_panic = "rt.panic", run_tests = "rt.run_tests", refuse_test = "rt.refuse_test", tests_place = "rt.tests_place", expect_failed = "rt.expect_failed", runs_code = "sample.runs_code", says_nothing = "sample.says_nothing", beyond = "sample.beyond", shader = "shader.Shader",
    watch_reads = "watch.reads", watch_writes = "watch.writes", watch_within = "watch.within", watch_aligned = "watch.aligned", watch_apart = "watch.apart", watch_below = "watch.below", watch_owned = "watch.owned", watch_each_below = "watch.each_below",
    watch_alloc = "watch.alloc", watch_grow = "watch.grow", watch_free = "watch.free", watch_alloc_written = "watch.alloc_written", watch_grow_written = "watch.grow_written",
    watch_handed = "watch.handed", watch_handed_written = "watch.handed_written", watch_given_up = "watch.given_up", watch_sum = "watch.sum", watch_carried = "watch.carried", watch_zeros = "watch.zeros",
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Fn,
    Lent,
    Chained,
    Named,
    Behind,
    Closure(u32),
    OwnedCode(u32),
    Interrupt { closure: u32, line: u32 },
    Interrupted { closure: u32, line: u32 },
    Ended { closure: u32, gets_code: bool },
    Held { id: u32, given: u32 },
    Handed,
    ItemCode,
    Next,
    State,
    Entry,
    TestEntry,
    TestTable,
    SomeTests(u32),
    TestsPlace,
    Exports,
    Block(dream_ir::BlockOp),
    Early,
    ConstEval(u32),
    Extern(Symbol, u8),
    Import(Symbol, &'static dream_ir::Sig),
    Called,
    Rescued,
    Served { user: u32, by_address: u32 },
    Attaches(bool, &'static dream_ir::Sig),
    Ready,
    Away(Symbol, &'static dream_ir::Sig),
    AwayOnStack(Symbol, &'static dream_ir::Sig),
    Through(Symbol, &'static dream_ir::Sig),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct InstKey {
    pub def: DefId,
    pub part: Part,
    pub args: Tys,
}

pub struct Inst {
    pub key: InstKey,
    pub abi: &'static FnAbi,
    pub reads: Reads,
}

const SHARDS: usize = 32;
const LARGE: usize = 200;
pub const TEST_TABLE: u32 = 1;
const TESTS_OF_A_GROUP: usize = 64;

pub type ConstKey = (DefId, Tys, u32);
pub type Image = Result<Arc<crate::consts::ConstImage>, Arc<crate::consts::Failure>>;

pub struct Shared {
    pub(crate) noticed: Answers,
    pub(crate) layouts: [Mutex<FxHashMap<Ty, Lay>>; SHARDS],
    lazy: [Mutex<FxHashMap<Ty, Lay>>; SHARDS],
    handlers: BitSet,
    changing_handlers: BitSet,
    pub(crate) companions: BitSet,
    pub(crate) laws: crate::laws::Known,
    pub(crate) infos: dream_base::Slots<crate::scan::Scanned>,
    pub(crate) infos_while_compiling: dream_base::Slots<crate::scan::Scanned>,
    pub(crate) askers: [Askers; 2],
    pub(crate) shapes: [dream_base::Slots<crate::shape::Shapes>; 2],
    pub(crate) hands: OnceLock<crate::hands::Hands>,
    pub(crate) stops: dream_base::Slots<crate::stops::Stops>,
    pub(crate) written_in: dream_base::Slots<bool>,
    pub images: crate::made::Images,
    pub(crate) notes: crate::notes::Notes,
}

#[derive(Default)]
pub(crate) struct Askers {
    after: Vec<(DefId, DefId)>,
}
impl Askers {
    fn of(summaries: &dream_base::Slots<crate::scan::Scanned>) -> Askers {
        let mut found = Askers::default();
        for (d, x) in summaries.iter().map(|(i, x)| (DefId(i as u32), x)) {
            found.after.extend(x.asked.iter().map(|asked| (*asked, d)));
        }
        found.after.sort_unstable();
        found
    }
    pub fn after(&self, asked: &[DefId]) -> Vec<DefId> {
        let of = |d: &DefId| {
            let d = *d;
            self.after[self.after.partition_point(|x| x.0 < d)..].iter().take_while(move |x| x.0 == d).map(|x| x.1)
        };
        let mut found: Vec<DefId> = asked.iter().flat_map(of).collect();
        found.sort_unstable();
        found.dedup();
        found
    }
}

#[derive(Clone, Default)]
pub(crate) struct StackNeeds {
    of: FxHashMap<FuncId, GlobalId>,
    functions: FxHashMap<GlobalId, FuncId>,
}
impl StackNeeds {
    pub fn add(&mut self, f: FuncId, g: GlobalId) {
        self.of.insert(f, g);
        self.functions.insert(g, f);
    }
    pub fn global(&self, f: FuncId) -> Option<GlobalId> {
        self.of.get(&f).copied()
    }
    pub fn function(&self, g: GlobalId) -> Option<FuncId> {
        self.functions.get(&g).copied()
    }
    pub fn iter(&self) -> impl Iterator<Item = (FuncId, GlobalId)> {
        self.of.iter().map(|(f, g)| (*f, *g))
    }
}

#[derive(Default)]
pub struct Tables {
    pub(crate) insts: [Mutex<FxHashMap<InstKey, FuncId>>; SHARDS],
    pub(crate) table: RwLock<Vec<&'static Inst>>,
    pub(crate) globals: Mutex<Globals>,
    pub(crate) consts: Mutex<FxHashMap<ConstKey, (Option<GlobalId>, Arc<Reads>)>>,
    pub(crate) stack_needs: Mutex<StackNeeds>,
    pub(crate) layouts: [Mutex<FxHashMap<Ty, Lay>>; SHARDS],
    pub(crate) machines: Mutex<FxHashMap<Ty, Arc<crate::machine::Machine>>>,
    pub(crate) boxed: crate::turns::Cached<Ty, bool>,
    pub(crate) ending: crate::turns::Cached<Ty, bool>,
    pub(crate) places: crate::turns::Cached<Ty, bool>,
    pub(crate) shows: crate::turns::Cached<Ty, bool>,
    pub(crate) behind: Mutex<crate::behind::Behind>,
    pub(crate) crossings: Mutex<crate::crossing::Crossings>,
    pub(crate) starts_threads: OnceLock<bool>,
    pub(crate) called_by_others: OnceLock<Vec<DefId>>,
}
impl Tables {
    pub(crate) fn shard(key: &InstKey) -> usize {
        (key.def.0 as usize ^ key.args.len()) % SHARDS
    }
    pub(crate) fn take_globals_of(&mut self, module: &mut Module) {
        self.behind.get_mut().unwrap().codes_mut().take_out(&mut module.globals.raw);
        self.globals.get_mut().unwrap().list = std::mem::take(&mut module.globals.raw);
    }
    pub(crate) fn instances_of(&self, defs: &[DefId]) -> Vec<FuncId> {
        if defs.is_empty() {
            return vec![];
        }
        let of = |shard: &Mutex<FxHashMap<InstKey, FuncId>>| shard.lock().unwrap().iter().filter(|(k, _)| defs.contains(&k.def)).map(|(_, f)| *f).collect::<Vec<_>>();
        let mut all = self.insts.iter().flat_map(of).collect::<Vec<_>>();
        all.sort_unstable();
        all
    }
}

pub struct Cx<'a> {
    pub p: &'a Program,
    pub bodies: &'a dyn Bodies,
    pub sources: &'a SourceMap,
    pub opts: Opts,
    pub lang: LangIds,
    pub(crate) roles: Arc<Roles>,
    of_std: Option<&'a crate::ready::OfStd>,
    pub shared: Arc<Shared>,
    pub t: Tables,
    pub queue: Queue<FuncId>,
    pub diags: Mutex<Vec<Diag>>,
    pub turns: Arc<crate::turns::Turns<'a>>,
    pub only_names: bool,
    pub is_child: bool,
    pub(crate) within: Option<Arc<Within>>,
    pub lacks_a_constant: std::sync::atomic::AtomicBool,
    pub built_for: Target,
    pub(crate) everywhere: bool,
    pub(crate) fuel: u64,
    pub(crate) cards: Mutex<FxHashMap<DefId, Option<Arc<crate::card::Card>>>>,
    pub(crate) asked_near: std::sync::atomic::AtomicBool,
    pub(crate) said_on_card: Mutex<FxHashMap<dream_base::Span, String>>,
    pub(crate) omits: Omits,
    pub(crate) leaves_some: std::sync::atomic::AtomicBool,
    has_heaps: std::sync::OnceLock<bool>,
    pub(crate) outgrown: std::sync::atomic::AtomicBool,
    guess: Option<Guess>,
    only_along: Option<Arc<crate::grows::Way>>,
    pub(crate) speaks: std::sync::atomic::AtomicBool,
    pub(crate) parted: std::sync::atomic::AtomicBool,
    open_in_closures: crate::turns::Cached<(DefId, u32, Tys), Arc<[(DefId, Tys)]>>,
}

struct Guess {
    way: Arc<crate::grows::Way>,
    is_refuted: bool,
}

pub type Fill<'f> = dyn Fn(DefId, Tys) -> Option<Tys> + 'f;

#[derive(Default)]
pub struct Globals {
    pub list: Vec<Global>,
    pub(crate) by_content: FxHashMap<Hash128, GlobalId>,
}

impl Globals {
    pub(crate) fn content(g: &Global, name: &str) -> Hash128 {
        let mut h = StableHasher::default();
        if dream_ir::TOLD_AT_THE_END.contains(&name) {
            h.str(name);
            return h.finish();
        }
        h.bytes(&g.data).u64(g.zeroed).u64(g.align_log2 as u64).u64(g.writable as u64).str(if g.writable { name } else { "" });
        for (o, s, a) in &g.relocs {
            h.u32(*o).u64(*a as u64);
            match s {
                Sym::Func(f) => h.u64(1 << 32 | f.0 as u64),
                Sym::Global(g) => h.u64(g.0 as u64),
            };
        }
        h.finish()
    }
}

#[derive(Default)]
pub(crate) struct Omits {
    pub is_on: bool,
    pub parks: bool,
    pub spares_own: bool,
    pub reached: FxHashSet<DefId>,
    pub parked: Mutex<Vec<FuncId>>,
}
impl Omits {
    pub(crate) fn of_a_check(reached: FxHashSet<DefId>) -> Omits {
        Omits { is_on: true, parks: true, spares_own: true, reached, parked: Mutex::default() }
    }
    fn anew(&self) -> Omits {
        Omits { is_on: self.is_on, parks: self.parks, spares_own: self.spares_own, ..Omits::default() }
    }
}

pub enum Word {
    Bytes(u64),
    Symbol(Sym, i64),
}

fn companions(p: &Program) -> BitSet {
    let mut named = BitSet::default();
    p.companions().for_each(|d| _ = named.insert(d.0 as usize));
    named
}

fn only_borrows(p: &Program, d: DefId) -> bool {
    p.adts.get(&d).is_some_and(|a| !a.is_enum && a.variants.iter().flat_map(|v| &v.fields).all(|f| matches!(f.ty.kind(), TyKind::MutRef(_))))
}
fn handlers(p: &Program) -> (BitSet, BitSet) {
    let (mut handlers, mut changing) = (BitSet::default(), BitSet::default());
    let changes = |m: &DefId| p.fns.get(m).is_some_and(|s| s.has_self && s.params[0].mode == Mode::Mut);
    let mut any_type_changes = false;
    for i in p.impls_of_service.values().flatten().map(|i| &p.impls[i]) {
        let is_changed = i.methods.values().any(changes);
        match i.ty.kind() {
            TyKind::Adt(d, _) => {
                handlers.insert(d.0 as usize);
                if is_changed && !only_borrows(p, d) {
                    changing.insert(d.0 as usize);
                }
            }
            _ => any_type_changes |= is_changed,
        }
    }
    if any_type_changes {
        changing = handlers.clone();
    }
    (handlers, changing)
}

impl Shared {
    pub(crate) fn settle(&mut self) {
        self.askers = [Askers::of(&self.infos), Askers::of(&self.infos_while_compiling)];
        self.stops = dream_base::Slots::new(0);
        self.written_in = dream_base::Slots::new(0);
    }
    pub(crate) fn take_in(&mut self, p: &Program, noticed: Answers, sources: &SourceMap, opts: Opts, only_bodies: bool) -> Option<Standing> {
        self.noticed = noticed;
        let mut standing = Standing::default();
        if !only_bodies {
            (self.handlers, self.changing_handlers) = handlers(p);
            let old = std::mem::replace(&mut self.companions, companions(p));
            let differs = |i: &usize| old.contains(*i) != self.companions.contains(*i);
            standing.companions = old.iter().filter(differs).chain(self.companions.iter().filter(|i| !old.contains(*i))).map(|i| DefId(i as u32)).collect();
            if standing.companions.iter().any(|d| *d < p.changeable.first) {
                return None;
            }
        }
        self.infos.grow(p.defs.len());
        self.infos_while_compiling.grow(p.defs.len());
        self.shapes.iter_mut().for_each(|s| s.grow(p.defs.len()));
        self.stops = dream_base::Slots::new(p.defs.len());
        self.written_in = dream_base::Slots::new(p.defs.len());
        if opts.laws {
            let laws = crate::laws::Known::new(p, sources);
            standing.lawful = self.laws.differences(&laws);
            self.laws = laws;
        }
        Some(standing)
    }
}

#[derive(Default)]
pub(crate) struct Standing {
    pub lawful: Vec<DefId>,
    pub companions: Vec<DefId>,
}

pub(crate) struct Roles {
    changes: u32,
    gives_back: Vec<DefId>,
    pub freeing: FxHashMap<DefId, DefId>,
    pub in_place: FxHashMap<DefId, DefId>,
    pub empties_by_and_by: Vec<DefId>,
    pub lets_go_of_the_rest: FxHashMap<DefId, DefId>,
    pub manages: Vec<DefId>,
}
impl Roles {
    pub fn of(p: &Program) -> Arc<Roles> {
        let mut roles = Roles { changes: p.lang.changes, gives_back: p.gives_back.values().copied().collect(), freeing: FxHashMap::default(), in_place: FxHashMap::default(), empties_by_and_by: vec![], lets_go_of_the_rest: FxHashMap::default(), manages: vec![] };
        for (name, d) in &p.lang.items {
            let name = name.as_str();
            if let Some(freed) = name.strip_suffix("_freeing") {
                roles.freeing.extend(p.lang.get(freed).map(|freed| (freed, *d)));
                roles.manages.push(*d);
            } else if let Some(copies) = name.strip_suffix("_in_place") {
                roles.in_place.extend(p.lang.get(copies).map(|copies| (copies, *d)));
            } else if let Some(of) = name.strip_suffix(".dispose_rest") {
                roles.lets_go_of_the_rest.extend(p.lang.get(of).map(|of| (of, *d)));
                roles.manages.push(*d);
            } else if [".drop", ".dispose", "dispose_apart", "over_apart", "kept_until_over"].iter().any(|end| name.ends_with(end)) {
                roles.manages.push(*d);
            } else if name.ends_with(".into_iter") {
                roles.empties_by_and_by.push(*d);
            }
        }
        roles.manages.extend(&roles.gives_back);
        Arc::new(roles)
    }
    pub fn again(self: &Arc<Roles>, p: &Program) -> Arc<Roles> {
        if self.changes == p.lang.changes && self.gives_back.iter().eq(p.gives_back.values()) { self.clone() } else { Roles::of(p) }
    }
}

impl<'a> Cx<'a> {
    pub fn settled(&self, of: DefId, body: &Body, e: ExprId, deeper: u32) -> Option<bool> {
        let of_system = |op: Intrinsic| {
            let is = match op {
                Intrinsic::ForSize => self.opts.for_debug.then_some(true),
                Intrinsic::ForDebug => Some(self.opts.for_debug),
                Intrinsic::ClosesWhatEnded => Some(self.opts.closes_what_ended),
                Intrinsic::ClosesEveryPage => Some(self.opts.closes_every_page),
                Intrinsic::Interpreted => Some(self.opts.interpreted),
                _ => crate::expr::on_target(op, self.target_of(of), self.opts.card),
            };
            is.inspect(|_| self.asks_for_the_target(of))
        };
        let only_look = |def: DefId, args: &[Arg]| args.is_empty() || self.p.is_std(def) && args.iter().all(|a| a.mode == Mode::Read && matches!(body.exprs[a.value].kind, ExprKind::Local(_)));
        match body.exprs[e].kind {
            ExprKind::Unary(UnOp::Not, _, a) => Some(!self.settled(of, body, a, deeper)?),
            ExprKind::Logic(op, a, b) => match (op, self.settled(of, body, a, deeper)?) {
                (LogicOp::And, false) => Some(false),
                (LogicOp::Or, true) | (LogicOp::Implies, false) => Some(true),
                _ => self.settled(of, body, b, deeper),
            },
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => self.settled(of, body, tail, deeper),
            ExprKind::Intrinsic { op, .. } => of_system(op),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => match self.p.fns.get(&def)?.intrinsic {
                Some(op) => of_system(op),
                None if deeper > 0 && only_look(def, &body.args[args]) => {
                    let called = self.bodies.body(def)?;
                    self.settled(def, called, called.value.0, deeper - 1)
                }
                None => None,
            },
            _ => None,
        }
    }
    pub fn new(p: &'a Program, bodies: &'a dyn Bodies, sources: &'a SourceMap, opts: Opts) -> Cx<'a> {
        let (handlers, changing_handlers) = handlers(p);
        Cx::knows(p, bodies, sources, opts, LangIds::load(p), Roles::of(p), [handlers, changing_handlers, companions(p)])
    }
    pub(crate) fn beside(&self, opts: Opts) -> Cx<'a> {
        let known = [&self.shared.handlers, &self.shared.changing_handlers, &self.shared.companions].map(BitSet::clone);
        Cx::knows(self.p, self.bodies, self.sources, opts, self.lang, self.roles.clone(), known)
    }
    fn knows(p: &'a Program, bodies: &'a dyn Bodies, sources: &'a SourceMap, opts: Opts, lang: LangIds, roles: Arc<Roles>, known: [BitSet; 3]) -> Cx<'a> {
        let [handlers, changing_handlers, companions] = known;
        let shared = Shared {
            noticed: Answers::default(),
            layouts: Default::default(),
            lazy: Default::default(),
            handlers,
            changing_handlers,
            companions,
            laws: if opts.laws { crate::laws::Known::new(p, sources) } else { Default::default() },
            infos: dream_base::Slots::new(p.defs.len()),
            infos_while_compiling: dream_base::Slots::new(p.defs.len()),
            askers: Default::default(),
            shapes: [(); 2].map(|()| dream_base::Slots::new(p.defs.len())),
            hands: OnceLock::new(),
            stops: dream_base::Slots::new(p.defs.len()),
            written_in: dream_base::Slots::new(p.defs.len()),
            images: Default::default(),
            notes: Default::default(),
        };
        Cx::with(p, bodies, sources, opts, lang, roles, Arc::new(shared), Tables::default())
    }
    pub(crate) fn knowing(mut self, noticed: Answers) -> Cx<'a> {
        Arc::get_mut(&mut self.shared).unwrap().noticed = noticed;
        self
    }
    fn is_only_looking(&self) -> bool {
        !self.opts.splices_small
    }
    pub(crate) fn may_show_one_of<'d>(&self, warnings: impl Iterator<Item = &'d Diag>) -> bool {
        let mut told = warnings.filter(|d| !crate::grows::is_growth(d)).peekable();
        self.is_only_looking() && told.peek().is_some() && {
            let written = self.sources.as_written();
            told.any(|d| {
                let d = d.clone().settled(self.sources);
                d.is_shown(&written) || written.module_at(d.span.lo).split('.').next() == Some("std")
            })
        }
    }
    pub(crate) fn is_left(&self) -> bool {
        self.outgrown.load(Relaxed) || self.speaks.load(Relaxed)
    }
    fn has_something_to_say(&self, bodies: &crate::Lowered) -> bool {
        self.speaks.load(Relaxed) || self.leaves_some.load(Relaxed) || !self.diags.lock().unwrap().is_empty() || self.may_show_one_of(bodies.iter().flat_map(|b| &b.1.warnings))
    }
    pub(crate) fn says_it_exactly(&mut self, bodies: &crate::Lowered, heap: OwnHeap) -> bool {
        if !self.is_only_looking() || !self.has_something_to_say(bodies) {
            return false;
        }
        let opts = Opts { heap, splices_small: true, ..self.opts };
        let has_failed = !self.diags.get_mut().unwrap().is_empty() || *self.leaves_some.get_mut();
        let again = match has_failed {
            true => Cx::new(self.p, self.bodies, self.sources, opts),
            false => Cx::with(self.p, self.bodies, self.sources, opts, self.lang, self.roles.clone(), self.shared.clone(), Tables::default()),
        };
        self.turns = self.put(again).turns;
        true
    }
    pub(crate) fn guess_the_heap(&mut self) {
        let Some(way) = self.way_to_what_grows() else { return };
        self.opts.heap = OwnHeap::Always;
        self.guess = Some(Guess { way: Arc::new(way), is_refuted: false });
    }
    pub(crate) fn with_no_tables(&mut self) {
        let again = Cx::new(self.p, self.bodies, self.sources, self.opts);
        self.put(again);
    }
    pub(crate) fn takes_back(&mut self, seen: &mut usize) -> bool {
        let new = std::mem::replace(seen, self.inst_count());
        let companions = (new..*seen).map(|f| self.inst_of(FuncId(f as u32)).key.def).filter(|d| d.is_some() && self.shared.companions.contains(d.0 as usize));
        let companions: Vec<DefId> = companions.collect();
        self.omits.reached.extend(companions);
        let parked = std::mem::take(self.omits.parked.get_mut().unwrap());
        let (stay, back): (Vec<_>, Vec<_>) = parked.into_iter().partition(|f| self.leaves_out(&self.inst_of(*f).key));
        *self.omits.parked.get_mut().unwrap() = stay;
        back.iter().for_each(|f| self.queue.push(*f));
        !back.is_empty()
    }
    fn put(&mut self, again: Cx<'a>) -> Cx<'a> {
        let mut old = std::mem::replace(self, again);
        self.guess = old.guess.take();
        if self.guess.is_some() {
            self.opts.heap = OwnHeap::Always;
        }
        self.omits = old.omits.anew();
        old
    }
    pub(crate) fn run_beside_the_proof<T>(&mut self, run: impl FnOnce(&mut Cx<'a>) -> T) -> T {
        let Some(proof) = self.guess.as_ref().filter(|_| self.provides_heaps() || self.opts.target.os == Os::Android).map(|g| self.along(&g.way)) else { return run(self) };
        let (out, grows) = dream_base::par::both(|| run(self), || {
            proof.p.main.iter().chain(&proof.p.mains).for_each(|def| _ = proof.inst(InstKey { def: *def, part: Part::Entry, args: &[] }));
            crate::run_all(&proof);
            proof.outgrown.load(Relaxed)
        });
        self.guess.as_mut().unwrap().is_refuted = !grows;
        out
    }
    fn along(&self, way: &Arc<crate::grows::Way>) -> Cx<'a> {
        let opts = Opts { heap: OwnHeap::WhenItGrows, ..self.opts };
        let omits = self.omits.anew();
        Cx { only_along: Some(way.clone()), omits, turns: self.turns.clone(), ..Cx::with(self.p, self.bodies, self.sources, opts, self.lang, self.roles.clone(), self.shared.clone(), Tables::default()) }
    }
    fn is_asked_for(&self, key: &InstKey) -> bool {
        let Some(way) = &self.only_along else { return true };
        way.contains(&key.def) || key.args.iter().any(|t| t.any(&mut |t| matches!(t.kind(), TyKind::Closure(d, ..) if way.contains(&d))))
    }
    pub(crate) fn begins_again(&mut self, bodies: &crate::Lowered) -> bool {
        let grows = || bodies.iter().any(|b| b.1.warnings.iter().any(crate::grows::is_growth));
        let is_wrong = !*self.speaks.get_mut() && self.guess.as_ref().is_some_and(|g| g.is_refuted || self.parted.load(Relaxed) || !grows());
        if is_wrong {
            self.guess = None;
        }
        let heap = match self.opts.heap {
            _ if is_wrong => OwnHeap::WhenItGrows,
            OwnHeap::WhenItGrows if *self.outgrown.get_mut() => OwnHeap::Always,
            OwnHeap::Always if *self.parted.get_mut() => OwnHeap::Never,
            _ => return false,
        };
        let opts = Opts { heap, ..self.opts };
        let again = Cx::with(self.p, self.bodies, self.sources, opts, self.lang, self.roles.clone(), self.shared.clone(), Tables::default());
        let old = std::mem::replace(self, again);
        self.turns = old.turns;
        self.omits = old.omits.anew();
        true
    }
    pub(crate) fn child(cx: &Cx<'a>, only_names: bool, within: Within) -> Cx<'a> {
        let opts = Opts { target: Target::for_comptime(cx.opts.target.is_narrow()), returning: Returning::Never, leaks: false, only_uses: false, splices_small: true, ..cx.opts };
        Cx { only_names, is_child: true, within: Some(Arc::new(within)), built_for: cx.built_for, everywhere: cx.everywhere, fuel: cx.fuel, ..Cx::with(cx.p, cx.bodies, cx.sources, opts, cx.lang, cx.roles.clone(), cx.shared.clone(), Tables::default()) }
    }
    pub(crate) fn with(p: &'a Program, bodies: &'a dyn Bodies, sources: &'a SourceMap, opts: Opts, lang: LangIds, roles: Arc<Roles>, shared: Arc<Shared>, t: Tables) -> Cx<'a> {
        assert_eq!(opts.target.is_narrow(), dream_base::word::bits() == 32, "the types of this process have words of another size than {}", opts.target);
        Cx {
            p,
            bodies,
            sources,
            opts,
            lang,
            roles,
            of_std: crate::ready::OfStd::of(p).filter(|_| !opts.check_facts),
            shared,
            t,
            queue: Queue::default(),
            diags: Mutex::default(),
            turns: Arc::new(crate::turns::Turns::new(p, bodies)),
            only_names: false,
            is_child: false,
            within: None,
            lacks_a_constant: Default::default(),
            built_for: opts.target,
            everywhere: false,
            fuel: crate::consts::FUEL,
            cards: Mutex::default(),
            asked_near: Default::default(),
            said_on_card: Mutex::default(),
            omits: Omits::default(),
            leaves_some: Default::default(),
            has_heaps: std::sync::OnceLock::new(),
            outgrown: Default::default(),
            guess: None,
            only_along: None,
            speaks: Default::default(),
            parted: Default::default(),
            open_in_closures: Default::default(),
        }
    }
    pub fn pointer(&self) -> Type {
        dream_ir::pointer(self.opts.target.is_narrow())
    }
    pub fn word(&self) -> i64 {
        self.pointer().bytes() as i64
    }
    pub fn error_once(&self, d: Diag) {
        let mut all = self.diags.lock().unwrap();
        if !all.iter().any(|x| x.span == d.span && x.msg == d.msg) {
            all.push(d);
        }
    }
    pub fn error(&self, code: &'static str, span: Span, msg: impl Into<String>) {
        self.diags.lock().unwrap().push(Diag::error(code, span, msg));
    }

    pub fn error_of_a_program(&self, code: &'static str, span: Span, msg: impl Into<String>) {
        match self.opts.without_program {
            true => self.leaves_some.store(true, std::sync::atomic::Ordering::Relaxed),
            false if self.p.mains.is_empty() || self.is_child => self.error(code, span, msg),
            false => crate::told::tell(Diag::error(code, span, msg)),
        }
    }

    pub fn global(&self, g: Global) -> GlobalId {
        debug_assert!(g.relocs.is_sorted_by_key(|r| r.0));
        let key = Globals::content(&g, &g.name);
        let mut t = self.t.globals.lock().unwrap();
        if let Some(id) = t.by_content.get(&key) {
            return *id;
        }
        let id = GlobalId(t.list.len() as u32);
        t.list.push(g);
        t.by_content.insert(key, id);
        id
    }
    pub fn global_word(&self, g: GlobalId, off: usize, len: usize) -> Option<Word> {
        let t = self.t.globals.lock().unwrap();
        let g = t.list.get(g.0 as usize)?;
        if g.writable {
            return None;
        }
        let k = g.relocs.partition_point(|r| (r.0 as usize) + self.word() as usize <= off);
        if let Some(r) = g.relocs.get(k)
            && (r.0 as usize) < off + len
        {
            return (r.0 as usize == off && len == self.word() as usize).then_some(Word::Symbol(r.1, r.2));
        }
        let mut w = [0; 8];
        w[..len].copy_from_slice(g.data.get(off..off + len)?);
        Some(Word::Bytes(u64::from_le_bytes(w)))
    }
    pub fn reserve_global(&self) -> GlobalId {
        let mut t = self.t.globals.lock().unwrap();
        t.list.push(Global { writable: true, ..Global::default() });
        GlobalId(t.list.len() as u32 - 1)
    }
    pub fn fill_global(&self, id: GlobalId, g: Global) {
        debug_assert!(g.relocs.is_sorted_by_key(|r| r.0));
        self.t.globals.lock().unwrap().list[id.0 as usize] = g;
    }
    pub fn stack_need(&self, f: FuncId) -> GlobalId {
        let mut needs = self.t.stack_needs.lock().unwrap();
        if let Some(g) = needs.global(f) {
            return g;
        }
        let g = self.reserve_global();
        self.fill_global(g, Global { data: vec![0; self.word() as usize], align_log2: self.word().trailing_zeros() as u8, writable: true, ..Global::default() });
        needs.add(f, g);
        g
    }
    pub fn bytes_global(&self, b: &[u8]) -> GlobalId {
        self.global(Global { name: String::new(), data: b.to_vec(), ..Global::default() })
    }

    pub fn cached_const(&self, k: ConstKey) -> Option<Option<GlobalId>> {
        let known = self.t.consts.lock().unwrap();
        let (v, reads) = known.get(&k)?;
        replay(reads);
        Some(*v)
    }
    pub fn store_const(&self, k: ConstKey, v: Option<GlobalId>, reads: Arc<Reads>) -> Option<GlobalId> {
        self.t.consts.lock().unwrap().entry(k).or_insert((v, reads)).0
    }

    pub fn inst(&self, key: InstKey) -> (FuncId, &'static FnAbi) {
        let shard = &self.t.insts[Tables::shard(&key)];
        let known = shard.lock().unwrap().get(&key).copied();
        if let Some(id) = known {
            let inst = self.inst_of(id);
            replay(&inst.reads);
            return (id, inst.abi);
        }
        let inst = self.made(key);
        let abi = inst.abi;
        let mut s = shard.lock().unwrap();
        if let Some(id) = s.get(&key) {
            return (*id, self.inst_of(*id).abi);
        }
        let id = {
            let mut t = self.t.table.write().unwrap();
            t.push(inst);
            FuncId(t.len() as u32 - 1)
        };
        s.insert(key, id);
        drop(s);
        if endless(key.args) {
            let d = &self.p.defs[key.def];
            let msg = format!("compiling `{}` never ends: it keeps calling itself with ever larger types", d.name);
            self.diags.lock().unwrap().push(Diag::error("E0905", d.span, msg).note("a function that calls itself with a new closure or a wrapped type needs a new copy of itself each time; pass the same callback on, or take a `move fn(..)`"));
            self.queue.stop();
            return (id, abi);
        }
        if self.dispatches(&key) {
            self.called_behind(id);
        } else if !matches!(key.part, Part::Extern(..) | Part::Import(..)) {
            if self.omits.parks && self.leaves_out(&key) {
                self.omits.parked.lock().unwrap().push(id);
            } else if self.is_asked_for(&key) {
                let size = self.p.bodies.get(key.def).and_then(|b| b.as_ref()).map_or(0, |b| b.exprs.len());
                if size >= LARGE { self.queue.push_urgent(size, id) } else { self.queue.push(id) }
            }
        }
        (id, abi)
    }
    fn made(&self, key: InstKey) -> &'static Inst {
        let (mut abi, reads) = tracked(|| {
            self.lacks_a_header(key.def);
            abi::of(self, key)
        });
        abi.attrs.small = self.opts.small || key.def.is_some() && self.p.defs[self.p.module_of(key.def)].small;
        Box::leak(Box::new(Inst { key, abi: Box::leak(Box::new(abi)), reads }))
    }
    pub(crate) fn enter_by(&self, entry: FuncId, main: DefId) -> bool {
        let old = self.inst_of(entry);
        let inst = self.made(InstKey { def: main, ..old.key });
        self.t.table.write().unwrap()[entry.0 as usize] = inst;
        self.t.insts[Tables::shard(&old.key)].lock().unwrap().remove(&old.key);
        self.t.insts[Tables::shard(&inst.key)].lock().unwrap().insert(inst.key, entry);
        inst.abi.attrs.small == old.abi.attrs.small
    }
    pub fn inst_of(&self, id: FuncId) -> &'static Inst {
        self.t.table.read().unwrap()[id.0 as usize]
    }
    pub fn inst_count(&self) -> usize {
        self.t.table.read().unwrap().len()
    }
    pub(crate) fn is_child(&self) -> bool {
        self.is_child
    }
    pub(crate) fn leaves_out(&self, key: &InstKey) -> bool {
        self.omits.is_on && matches!(key.part, Part::Fn | Part::Chained) && self.p.fns.get(&key.def).is_some_and(|s| !s.only_with.is_empty() && !s.only_with.iter().any(|d| self.omits.reached.contains(d))) && !(self.omits.spares_own && crate::is_users(self.p, self.sources, key.def))
    }
    pub(crate) fn attrs_of(&self, of: FuncId, inst: &Inst) -> dream_ir::FuncAttrs {
        let given = dream_ir::FuncAttrs { is_told_apart: self.t.behind.lock().unwrap().is_told_apart(of), ..inst.abi.attrs };
        if self.leaves_out(&inst.key) { dream_ir::FuncAttrs { inline: dream_ir::Inline::Always, cold: false, ..given } } else { given }
    }
    pub fn whole(&self, def: DefId, args: Tys) -> InstKey {
        InstKey { def, part: if self.face(def).jumps { Part::Chained } else { Part::Fn }, args }
    }
    pub fn info(&self, d: DefId) -> &crate::scan::Info {
        self.p.changeable.note(d);
        self.scanned(d)
    }
    pub(crate) fn is_companion(&self, d: DefId) -> bool {
        self.p.changeable.note_summary(d);
        self.shared.companions.contains(d.0 as usize)
    }
    pub fn face(&self, d: DefId) -> &crate::scan::Face {
        self.p.changeable.note_summary(d);
        &self.scanned(d).face
    }
    pub(crate) fn scanned(&self, d: DefId) -> &crate::scan::Info {
        if let Some(known) = self.of_std.and_then(|s| s.info(d)) {
            return known;
        }
        let infos = if self.runs_while_compiling(d) { &self.shared.infos_while_compiling } else { &self.shared.infos };
        let hands = || self.shared.hands.get_or_init(|| unrecorded(Instead::ComparedAfterEachEdit, || crate::hands::Hands::of_program(self.p, self.bodies)));
        infos.get_or_init(d.0 as usize, || Scanned::of(d, || crate::scan::scan(self.p, self.bodies, &hands, &|| self.noticed(d), &|asked| self.texts_that_end_with(d, asked), &self.lang, self.target_of(d), self.opts.card, d)))
    }
    pub(crate) fn runs_while_compiling(&self, d: DefId) -> bool {
        self.is_child && (d.is_none() || self.always_runs_while_compiling(d))
    }
    pub(crate) fn always_runs_while_compiling(&self, d: DefId) -> bool {
        self.p.is_std(d) && self.p.fns.contains_key(&d) && !self.is_default(d)
    }
    fn is_default(&self, d: DefId) -> bool {
        matches!(self.p.defs[self.p.defs[d].parent].kind, DefKind::Struct | DefKind::Enum | DefKind::Fn)
    }
    pub(crate) fn lacks_a_header(&self, d: DefId) -> bool {
        if !self.everywhere || !self.p.fns.get(&d).is_some_and(FnSig::has_errors) {
            return false;
        }
        _ = self.p.body(d);
        self.lacks_a_constant.store(true, std::sync::atomic::Ordering::Relaxed);
        true
    }
    pub(crate) fn asks_for_the_target(&self, d: DefId) {
        if self.everywhere && !self.runs_while_compiling(d) {
            self.lacks_a_constant.store(true, std::sync::atomic::Ordering::Relaxed);
        }
    }
    pub(crate) fn asks_for_the_size(&self, of: Ty) {
        const PLACES_IN_A_POINTER: usize = 255;
        fn may_vary(p: &Program, t: Ty, seen: &mut FxHashSet<Ty>) -> bool {
            seen.insert(t)
                && match t.kind() {
                    TyKind::Array(x, _) | TyKind::View(x) => may_vary(p, x, seen),
                    TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|x| may_vary(p, *x, seen)),
                    TyKind::Adt(d, args) => p.adts.get(&d).is_none_or(|a| a.variants.len() >= PLACES_IN_A_POINTER || a.variants.iter().flat_map(|v| &v.fields).any(|f| may_vary(p, f.ty.subst(args), seen))),
                    TyKind::Closure(..) | TyKind::Opaque(..) => true,
                    _ => false,
                }
        }
        if self.everywhere && may_vary(self.p, of, &mut FxHashSet::default()) {
            self.lacks_a_constant.store(true, std::sync::atomic::Ordering::Relaxed);
        }
    }
    pub fn target_of(&self, d: DefId) -> Target {
        if self.runs_while_compiling(d) { self.opts.target } else { self.built_for }
    }

    pub(crate) fn laid_out(&self) -> Vec<Lay> {
        self.shared.layouts.iter().chain(&self.t.layouts).flat_map(|shard| shard.lock().unwrap().values().copied().collect::<Vec<_>>()).collect()
    }
    pub(crate) fn layout_shard(&self, ty: Ty) -> &Mutex<FxHashMap<Ty, Lay>> {
        let may_hold_a_state = ty.has(flags::OPAQUE | flags::CLOSURE);
        let of = if may_hold_a_state { &self.t.layouts } else { &self.shared.layouts };
        &of[ty.0 as usize % SHARDS]
    }
    pub fn layout(&self, ty: Ty) -> Lay {
        let shard = self.layout_shard(ty);
        let known = shard.lock().unwrap().get(&ty).copied();
        if let Some(l) = known {
            replay(&l.reads);
            return l;
        }
        let (l, reads) = tracked(|| self.compute_layout(ty));
        let l: Lay = Box::leak(Box::new(Layout { reads, size: l.size.min(TOO_LARGE), endless: l.is_endless(), ..l }));
        shard.lock().unwrap().entry(ty).or_insert(l)
    }

    pub fn unsized_layout(&self, ty: Ty) -> Lay {
        let shard = &self.shared.lazy[ty.0 as usize % SHARDS];
        let mut s = shard.lock().unwrap();
        s.entry(ty).or_insert_with(|| Box::leak(Box::new(Layout { size: u64::MAX, align: 1, ssa: false, ..empty(ty, false) })))
    }
    pub fn param_layout(&self, ty: Ty) -> Lay {
        if matches!(ty.kind(), TyKind::Opaque(..)) { self.unsized_layout(ty) } else { self.layout(ty) }
    }
    pub fn keep_machine(&self, ty: Ty, m: crate::machine::Machine) -> Arc<crate::machine::Machine> {
        self.t.machines.lock().unwrap().entry(ty).or_insert_with(|| Arc::new(m)).clone()
    }
    pub fn lacks_handlers(&self, d: DefId, args: Tys) -> bool {
        args.len() < self.generic_count(d) + self.needs(d, args).len() || self.p.sig(d).generator.is_none()
    }
    pub fn known_machine(&self, ty: Ty) -> Option<Arc<crate::machine::Machine>> {
        let m = self.t.machines.lock().unwrap().get(&ty).cloned()?;
        replay(&m.reads);
        m.warnings.iter().cloned().for_each(crate::told::tell);
        Some(m)
    }
    pub fn machine(&self, ty: Ty) -> Arc<crate::machine::Machine> {
        let laid_out = self.layout(ty);
        let m = self.known_machine(ty).unwrap_or_else(|| {
            self.keep_machine(ty, crate::machine::alone(ty, || crate::machine::build(self, ty)));
            self.known_machine(ty).expect("it was just kept")
        });
        let has_room = (laid_out.size, laid_out.align) == (m.lay.size, m.lay.align) || self.is_boxed(ty) || !self.diags.lock().unwrap().is_empty();
        assert!(has_room, "the state of `{ty:?}` has {} bytes, and its code uses {}", laid_out.size, m.lay.size);
        m
    }
    pub(crate) fn lay_out_again(&self) {
        if !dream_base::crash::checks_itself() || self.is_left() || !self.diags.lock().unwrap().is_empty() {
            return;
        }
        let fresh = Cx { only_names: self.only_names, is_child: self.is_child, within: self.within.clone(), built_for: self.built_for, everywhere: self.everywhere, fuel: self.fuel, ..Cx::with(self.p, self.bodies, self.sources, self.opts, self.lang, self.roles.clone(), self.shared.clone(), Tables::default()) };
        let mut known = FxHashMap::default();
        for old in self.laid_out().into_iter().filter(|l| !crate::kept::is_of_no_code(l.ty, self.p, &mut known)) {
            let holds_no_state = !old.ty.has(flags::OPAQUE | flags::CLOSURE);
            let computed;
            let new = if holds_no_state {
                computed = fresh.compute_layout(old.ty);
                &computed
            } else {
                fresh.layout(old.ty)
            };
            assert!(old.is_like(new), "`{:?}` was laid out in one way when it was first asked for and in another way now\nfirst: {old:?}\nnow: {new:?}", old.ty);
        }
    }
    pub fn tests(&self) -> Vec<DefId> {
        note(Read::tests());
        self.wanted(&self.p.tests)
    }
    pub fn groups_of_tests(&self) -> impl Iterator<Item = Vec<DefId>> {
        note(Read::tests());
        self.p.tests.chunks(TESTS_OF_A_GROUP).map(|group| self.wanted(group))
    }
    pub fn some_tests(&self, group: u32) -> Vec<DefId> {
        note(Read::tests());
        self.p.tests.chunks(TESTS_OF_A_GROUP).nth(group as usize).map_or(vec![], |group| self.wanted(group))
    }
    fn wanted(&self, tests: &[DefId]) -> Vec<DefId> {
        tests.iter().copied().filter(|t| self.is_wanted(*t)).collect()
    }
    pub fn has_tests(&self) -> bool {
        note(Read::tests());
        self.p.tests.iter().any(|t| self.is_wanted(*t))
    }
    pub fn name_of_test(&self, test: DefId) -> String {
        let (name, packages) = (self.p.defs[test].name, &self.sources.packages);
        match packages.member_of(&self.p.path(self.p.module_of(test))).filter(|_| packages.merged) {
            Some(m) => format!("{}: {name}", if m.program.is_some() { &m.from } else { &m.name }),
            None => name.as_str().to_owned(),
        }
    }
    fn is_wanted(&self, test: DefId) -> bool {
        let wanted: &[&str] = match self.opts {
            Opts { covered: true, .. } => &["std.fuzz.run", "std.sim.each_seed"],
            Opts { ordered: true, .. } => &["std.orders.every_order"],
            _ => return self.bodies.is_there(test),
        };
        self.bodies.body(test).is_some_and(|b| b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Call { callee: Callee::Fn { def, .. }, .. } if wanted.contains(&self.p.path(def).as_str()))))
    }
    pub fn placed(&self, span: Span) -> Span {
        if self.opts.record { span } else { self.sources.in_texts(span).unwrap_or_else(|| self.sources.called(span)) }
    }
    pub fn place_of(&self, span: Span) -> String {
        if !self.p.changeable.first.is_none() {
            note(Read::line(span.lo));
        }
        let span = self.sources.in_texts(span).unwrap_or(span);
        self.sources.loc(span.lo).map_or(String::new(), |l| format!("{}:{}", self.sources.path_in_program(l.file), l.line))
    }
    pub fn item_type(&self, d: DefId, args: Tys) -> Ty {
        self.mono(self.p.sig(d).generator.unwrap_or_else(|| self.p.opaque[&d].item), args)
    }
    pub fn next_result(&self, d: DefId, args: Tys) -> Ty {
        self.option_of(self.item_type(d, args))
    }

    fn check_closed(&self, holder: Ty, held: &[Ty]) {
        for t in held {
            let TyKind::Opaque(def, _) = t.kind() else { continue };
            if self.lacks_handlers_of(*t) {
                continue;
            }
            self.layout(*t);
            if self.closes(*t) {
                let what = match holder.kind() {
                    TyKind::Adt(d, _) => format!("a `{}`", self.p.defs[d].name),
                    _ => "a callback".to_string(),
                };
                self.error("E0900", self.p.defs[def].span, format!("an iterator from `{}` has a `defer` or `provide` that ends when it is left, so it can only be looped over or kept in a variable, also as a part of a struct, tuple or array; {what} that holds one is not part of this compiler yet", self.p.path(def)));
            }
        }
    }
    fn lacks_handlers_of(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Opaque(d, args) if self.lacks_handlers(d, args))
    }
    fn compute_layout(&self, ty: Ty) -> Layout {
        let pointer = |niche| scalar(ty, self.pointer(), niche);
        match ty.kind() {
            TyKind::Bool => plain(ty, Type::B1, Some((2, 1, 254))),
            TyKind::Char => plain(ty, Type::I32, Some((0x11_0000, 1, 1 << 20))),
            TyKind::Int(i) => plain(ty, Type::int_of_bytes(i.bits() / 8), None),
            TyKind::Float(FloatTy::F16) => plain(ty, Type::I16, None),
            TyKind::Float(FloatTy::F32) => plain(ty, Type::F32, None),
            TyKind::Float(FloatTy::F64) => plain(ty, Type::F64, None),
            TyKind::Str | TyKind::Slice(_) => fat(ty, self.pointer()),
            TyKind::MutRef(t) if matches!(t.kind(), TyKind::Slice(_)) => fat(ty, self.pointer()),
            TyKind::MutRef(t) if t.is_lent_behind() => code_and_env(ty, self.pointer()),
            TyKind::MutRef(_) => pointer(NONNULL),
            TyKind::Ptr(_) => {
                let l = pointer(if self.built_for.has_libc() { NONNULL } else { RAW });
                Layout { niche: l.niche.map(|n| Niche { is_raw: true, ..n }), ..l }
            }
            TyKind::View(t) => {
                let l = self.layout(t);
                if !l.ssa {
                    return pointer(NONNULL);
                }
                Layout { ty, size: l.size, align: l.align, ssa: true, dead: l.dead, comps: l.comps.clone(), niche: l.niche, kind: l.kind.clone(), reads: Reads::default(), endless: false }
            }
            TyKind::Never => empty(ty, true),
            TyKind::Array(t, n) => {
                let count = n.as_const().unwrap_or(0) as u64;
                let most = if self.word() == 4 { i32::MAX as u64 } else { MOST_ELEMENTS };
                array(ty, self.layout(t), if count > most { u64::MAX } else { count })
            }
            TyKind::Simd(t, n) => {
                let lanes = n.as_const().unwrap_or(1);
                let laned = matches!(t.kind(), TyKind::Int(_) | TyKind::Float(FloatTy::F32 | FloatTy::F64));
                if !laned || !matches!(lanes, 2 | 4 | 8 | 16 | 32 | 64) || self.layout(t).size * lanes as u64 > WIDEST_VECTOR {
                    return Layout { size: WIDEST_VECTOR + 1, ..scalar(ty, Type::I8.vec(WIDEST_VECTOR as u32), None) };
                }
                let (e, lanes) = (self.layout(t), lanes as u32);
                let s = if e.comps[0].ty == Type::B1 { Type::I8 } else { e.comps[0].ty };
                let mut l = scalar(ty, s.vec(lanes), None);
                l.niche = None;
                l
            }
            TyKind::Tuple(ts) => {
                structure(ty, &ts.iter().map(|t| self.layout(*t)).collect::<Vec<_>>())
            }
            TyKind::Adt(d, args) => {
                for (i, t) in args.iter().enumerate().filter(|a| a.1.has(flags::OPAQUE)) {
                    if !self.holds_inside(d, i) {
                        self.check_closed(ty, &[*t]);
                    }
                }
                let a = &self.p.adts[&d];
                let vs: Vec<Vec<Lay>> = a.variants.iter().map(|v| v.fields.iter().map(|f| self.layout(self.mono(f.ty, args))).collect()).collect();
                let is_address = [sym::CSTR, sym::WSTR, sym::C_FUNCTION].iter().any(|s| self.p.lang.items.get(s) == Some(&d));
                match a.is_enum {
                    false if is_address => Layout { niche: NONNULL.map(|(first, step, count)| Niche { ty: Type::int_of_bytes(self.word() as u32), off: 0, first, step, count, is_raw: false }), ..structure(ty, &vs[0]) },
                    true => enumeration(ty, &vs, Tagging::Any),
                    false if d == self.lang.vec => holding(Holds::Header, structure(ty, &vs[0])),
                    false if let Some(kind) = a.c => {
                        if self.built_for.os == dream_obj::Os::Windows && a.variants[0].fields.iter().any(|f| f.name.as_str().ends_with(dream_base::word::OTHER_BITS_ON_WINDOWS)) {
                            let d = &self.p.defs[d];
                            self.error("E0718", d.span, format!("C on Windows puts the bits of `{}` elsewhere than C on other systems, and the compiler only knows the others", d.name));
                        }
                        as_in_c(ty, &vs[0], kind, a.align)
                    }
                    false if a.ordered || a.align > 1 => arranged(ty, &vs[0], a.ordered, a.align),
                    false if self.p.lang.items.get(&sym::LOOSE) == Some(&d) => opaque_bytes(ty, vs[0][0].size, 1),
                    false if self.p.lang.items.get(&sym::BLANK) == Some(&d) => opaque_bytes(ty, vs[0][0].size, vs[0][0].align),
                    false if self.p.lang.items.get(&sym::BESIDE) == Some(&d) => {
                        let is_text = args[0] == Ty::STR || args[0].as_adt().is_some_and(|x| x.0 == self.lang.string);
                        if is_text { opaque_bytes(ty, 8, 8) } else { opaque_bytes(ty, 0, 1) }
                    }
                    false => structure(ty, &vs[0]),
                }
            }
            TyKind::Fn(f) if f.kind == FnKind::Address => pointer(NONNULL),
            TyKind::Fn(_) | TyKind::Any(_) => code_and_env(ty, self.pointer()),
            TyKind::ErrorSet(ts) => {
                let vs: Vec<Vec<Lay>> = ts.iter().map(|t| vec![self.layout(*t)]).collect();
                match ts.len() {
                    0 => empty(ty, true),
                    1 => enumeration(ty, &vs, Tagging::Any),
                    _ => {
                        let tags: Vec<i64> = ts.iter().map(|t| self.error_tag(*t)).collect();
                        let mut s = tags.clone();
                        s.sort();
                        s.dedup();
                        assert!(s.len() == tags.len(), "two error types have the same tag");
                        enumeration(ty, &vs, Tagging::Fixed(&tags))
                    }
                }
            }
            TyKind::Closure(d, id, args) => {
                if d.is_none() {
                    return if id == TEST_TABLE { structure(ty, &[]) } else { self.handler_layout(ty, args) };
                }
                let fields = self.closure_fields(d, id, args);
                self.check_closed(ty, &fields);
                structure(ty, &fields.iter().map(|t| self.layout(*t)).collect::<Vec<_>>())
            }
            TyKind::Opaque(..) => crate::machine::frame_layout(self, ty),
            TyKind::Error if self.everywhere => empty(ty, false),
            TyKind::Error | TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Infer(_) | TyKind::ConstInt(_) | TyKind::Service(..) => {
                panic!("no layout for {}", self.p.ty_str(ty))
            }
        }
    }
    fn handler_layout(&self, ty: Ty, args: Tys) -> Layout {
        let mut fields = vec![self.layout(args[0])];
        fields.extend(args[1..].iter().map(|h| if self.layout(*h).zero() { self.layout(Ty::UNIT) } else { self.layout(Ty::mut_ref(*h)) }));
        structure(ty, &fields)
    }
    pub fn closure_fields(&self, d: DefId, id: u32, args: Tys) -> Vec<Ty> {
        let mut out: Vec<Ty> = self.shape(d, id).captures.iter().map(|c| self.capture_type(d, id, c, args)).collect();
        let outer = self.outer_allocs_of_closure(d, id, args).into_iter().map(|o| o.0);
        out.extend(outer.chain(self.closure_services(d, id, args).into_iter().map(|s| s.1)).map(|h| if self.layout(h).zero() { Ty::UNIT } else { Ty::mut_ref(h) }));
        out
    }
    pub fn capture_type(&self, d: DefId, id: u32, c: &Captured, args: Tys) -> Ty {
        if c.ghost {
            return Ty::UNIT;
        }
        let t = self.mono_in_closure(d, id, c.ty, args);
        if c.mode == Mode::Mut && c.ty.as_adt().is_some_and(|x| x.0 == self.lang.ghost) {
            return t;
        }
        if c.mode == Mode::Mut && c.is_replaced || c.mode == Mode::Read && self.is_changed_beside(d, id, c, args) { slot(t) } else if self.goes_along_with_it(d, id, c) { t } else { self.held_type(c.mode, c.ty, t) }
    }
    fn goes_along_with_it(&self, d: DefId, id: u32, c: &Captured) -> bool {
        c.mode == Mode::Read && matches!(c.ty.kind(), TyKind::Closure(of, ..) if of == d) && self.shape(d, id).goes_along
    }
    fn is_changed_beside(&self, d: DefId, id: u32, c: &Captured, args: Tys) -> bool {
        c.may_be_lent && {
            let others = self.shape(d, id).captures.iter().filter(|q| !q.ghost && !std::ptr::eq(*q, c));
            others.map(|q| self.mono_in_closure(d, id, q.ty, args)).any(|t| dream_borrow::may_change_what_others_name(self.p, t))
        }
    }
    pub fn held_type(&self, mode: Mode, declared: Ty, t: Ty) -> Ty {
        match mode {
            Mode::Move => t,
            Mode::Mut if !matches!(declared.kind(), TyKind::Slice(_)) => slot(t),
            Mode::Mut => Ty::mut_ref(t),
            Mode::Read if self.layout(t).ssa || matches!(t.kind(), TyKind::Closure(..)) && !self.shows_a_place_in_it(t) => t,
            Mode::Read => Ty::mut_ref(t),
        }
    }
    fn shows_a_place_in_it(&self, t: Ty) -> bool {
        self.has_a_place_in_it(t) && self.shows_what_it_holds(t)
    }
    pub(crate) fn shows_what_it_holds(&self, t: Ty) -> bool {
        let shows = |d, id, args| self.shape(d, id).shows || self.closure_fields(d, id, args).into_iter().any(|t| self.shows_what_it_holds(t));
        t.any(&mut |t| matches!(t.kind(), TyKind::Closure(d, id, args) if d.is_some() && cached(&self.t.shows, t, || shows(d, id, args))))
    }
    pub(crate) fn has_a_place_in_it(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Closure(d, id, args) if d.is_some() => cached(&self.t.places, t, || self.closure_fields(d, id, args).into_iter().any(|t| self.has_a_place_in_it(t))),
            _ => !self.layout(t).ssa,
        }
    }
    pub fn error_tag(&self, t: Ty) -> i64 {
        let mut h = StableHasher::default();
        t.stable_hash(&mut h, &|d| self.path_hash(d));
        h.finish().0 as i32 as i64
    }
    pub fn path_hash(&self, d: DefId) -> Hash128 {
        let mut h = StableHasher::default();
        let mut c = d;
        while c.is_some() {
            let def = &self.p.defs[c];
            h.u64(def.name.stable_hash());
            c = def.parent;
        }
        h.finish()
    }

    pub fn generic_count(&self, d: DefId) -> usize {
        let mut c = d;
        while c.is_some() {
            if let Some(s) = self.p.fns.get(&c) {
                return s.generics.params.len();
            }
            if let Some(i) = self.p.impls.get(&c) {
                return i.generics.params.len();
            }
            if let Some(t) = self.p.traits.get(&c) {
                return t.generics.params.len();
            }
            if let Some(a) = self.p.adts.get(&c) {
                return a.generics.params.len();
            }
            c = self.p.defs[c].parent;
        }
        0
    }

    pub fn mono(&self, t: Ty, args: Tys) -> Ty {
        self.mono_with(t, args, &|_, _| None)
    }
    pub fn facts_hold(&self, d: DefId, args: Tys) -> bool {
        let Some(sig) = self.p.fns.get(&d) else { return true };
        let promising = |b: &&Bound| self.p.promises_something(b.trait_.def);
        let is_given = |b: &Bound| self.is_lawful(self.mono_inside(d, b.ty, args), self.promised_trait(b.trait_, &|t| self.mono_inside(d, t, args)), 0);
        let mut promised = sig.generics.bounds.iter().filter(promising).peekable();
        let own = promised.peek().is_none() || args.iter().all(|t| self.p.is_lawful(*t)) && promised.all(is_given);
        own && (args.len() <= self.generic_count(d) || self.needs(d, args).into_iter().zip(&args[self.generic_count(d)..]).all(|(s, h)| self.handles_lawfully(s, *h, 0)))
    }
    pub fn lawless(&self, args: Tys) -> Option<Ty> {
        let t = *args.iter().find(|t| !self.p.is_lawful(**t))?;
        Some(if let TyKind::Closure(DefId::NONE, _, [handler, ..]) = t.kind() { *handler } else { t })
    }
    fn promised_trait(&self, of: TraitRef, mono: &dyn Fn(Ty) -> Ty) -> TraitRef {
        TraitRef { def: of.def, args: intern_tys(&of.args.iter().map(|t| mono(*t)).collect::<Vec<_>>()) }
    }
    fn is_lawful(&self, t: Ty, of: TraitRef, depth: usize) -> bool {
        const DEEPEST: usize = 8;
        let Some(tr) = self.p.traits.get(&of.def).filter(|_| self.p.promises_something(of.def)) else { return true };
        if depth == DEEPEST || !self.p.is_lawful(t) || !of.args.iter().all(|t| self.p.is_lawful(*t)) {
            return false;
        }
        let given = intern_tys(&[&[t], of.args].concat());
        let inside = |t: Ty| self.mono(t, given);
        resolve::find_impl(self.p, of.def, t, of.args).is_none_or(|(im, iargs)| self.is_impl_lawful(im, iargs, depth))
            && tr.supers.iter().all(|s| self.is_lawful(t, self.promised_trait(*s, &inside), depth + 1))
            && tr.promises.iter().all(|(name, promised)| {
                let part = self.mono(Ty::new(TyKind::Assoc { of: t, trait_: of.def, args: of.args, name: *name }), &[]);
                self.is_lawful(part, self.promised_trait(*promised, &inside), depth + 1)
            })
    }
    pub fn breaks_what_nobody_can_ask(&self, of: Ty, to: Ty) -> Option<DefId> {
        let p = self.p;
        let mut open: Vec<TraitRef> = dream_sema::any::meets(p, dream_sema::any::of(to)?).map(|(t, _)| t).collect();
        let mut seen = 0;
        while let Some(t) = open.get(seen).copied() {
            seen += 1;
            let Some(tr) = p.traits.get(&t.def) else { continue };
            let given = intern_tys(&[&[of], t.args].concat());
            for s in &tr.supers {
                let s = self.promised_trait(*s, &|x| self.mono(x, given));
                if !open.contains(&s) {
                    open.push(s);
                }
            }
            let is_kept = || resolve::find_impl(p, t.def, of, t.args).is_none_or(|(im, args)| self.is_impl_lawful(im, args, 0));
            if tr.methods.iter().any(|m| self.promises_what_nobody_can_ask(m.1)) && !is_kept() {
                return Some(t.def);
            }
        }
        None
    }
    fn promises_what_nobody_can_ask(&self, method: DefId) -> bool {
        let Some(b) = self.p.fns.get(&method).filter(|s| s.has_contracts).and_then(|_| self.bodies.contract(method)) else { return false };
        let given_away: Vec<LocalId> = b.params.iter().zip(&self.p.fns[&method].params).filter(|(_, p)| p.mode == Mode::Move).map(|(l, _)| *l).collect();
        b.ensures.iter().any(|e| given_away.iter().any(|l| crate::scan::mentions(b, *e, *l)) || !crate::scan::can_be_asked(self.p, self.bodies, b, *e, method))
    }
    fn is_impl_lawful(&self, im: DefId, args: Tys, depth: usize) -> bool {
        self.p.impls[&im].generics.bounds.iter().filter(|b| self.p.promises_something(b.trait_.def)).all(|b| self.is_lawful(self.mono(b.ty, args), self.promised_trait(b.trait_, &|t| self.mono(t, args)), depth + 1))
    }
    fn handles_lawfully(&self, service: Ty, record: Ty, depth: usize) -> bool {
        const DEEPEST: usize = 8;
        let TyKind::Closure(_, _, [handler, inner @ ..]) = record.kind() else { return true };
        if !self.p.service_promises(service) {
            return true;
        }
        let Some((im, args)) = resolve::find_handler(self.p, &[], service, *handler) else { return true };
        depth < DEEPEST && self.is_impl_lawful(im, args, 0) && self.handler_needs(service, *handler).into_iter().zip(inner).all(|(s, r)| self.handles_lawfully(s, *r, depth + 1))
    }
    pub fn mono_inside(&self, d: DefId, t: Ty, args: Tys) -> Ty {
        self.mono_with(t, args, &|i, a| self.held_handlers(d, args, i, a))
    }
    fn held_handlers(&self, d: DefId, args: Tys, iterator: DefId, generics: Tys) -> Option<Tys> {
        let own = self.needs(d, args);
        let handlers = args.get(self.generic_count(d)..)?;
        let of = |s: &Ty| own.iter().zip(handlers).find(|o| o.0 == s).map(|o| *o.1);
        let more: Option<Vec<Ty>> = self.needs(iterator, generics).iter().map(of).collect();
        Some(intern_tys(&[generics, &more?].concat()))
    }
    pub fn mono_with(&self, t: Ty, args: Tys, fill: &Fill) -> Ty {
        const OPEN: u16 = flags::PARAM | flags::ASSOC | flags::OPAQUE | flags::CLOSURE | flags::VIEW | flags::SINGLE;
        if !t.has(OPEN) {
            return t;
        }
        match t.kind() {
            TyKind::Param(i, _) => args.get(i as usize).copied().unwrap_or_else(|| panic!("type parameter {i} is not bound: {}", self.p.ty_str(t))),
            TyKind::Assoc { of, trait_, args: a, name } => {
                let of = self.mono_with(of, args, fill);
                let a = self.mono_list_with(a, args, fill);
                let n = Ty::new(TyKind::Assoc { of, trait_, args: a, name });
                let r = resolve::normalize(self.p, n);
                if r.has(flags::ASSOC) && r.has(flags::PARAM) {
                    return r;
                }
                assert!(!r.has(flags::ASSOC), "cannot resolve {}", self.p.ty_str(n));
                self.mono_with(r, args, fill)
            }
            TyKind::Opaque(d, a) => {
                let a = self.mono_list_with(a, args, fill);
                let (d, a) = self.iterator_of(d, a);
                let open = a.len() == self.generic_count(d) && !self.needs(d, a).is_empty();
                let a = if open { fill(d, a).unwrap_or(a) } else { self.below_what_is_told(d, a, fill) };
                match self.bodies.hidden(d) {
                    Some(h) => self.mono_inside(d, h, a),
                    None => Ty::new(TyKind::Opaque(d, self.args_when_kept(d, a))),
                }
            }
            TyKind::Closure(d, id, a) if d.is_some() => {
                let n = self.generic_count(d);
                let full = self.mono_list_with(a, args, fill);
                if a.len() > n {
                    return Ty::new(TyKind::Closure(d, id, full));
                }
                let mut held = vec![];
                for (iterator, generics) in self.open_iterators(d, id, args).iter().copied() {
                    match fill(iterator, generics) {
                        Some(all) => held.extend_from_slice(&all[generics.len()..]),
                        None => {
                            held.clear();
                            break;
                        }
                    }
                }
                if held.is_empty() && !self.runs_with_handlers(d, id) {
                    return Ty::new(TyKind::Closure(d, id, full));
                }
                let handlers = if args.len() == n { &[] } else { &args[n..n + self.count_of_handlers(d, args)] };
                let within = self.shape(d, id).given_within as usize;
                let handed = args.len().checked_sub(within).filter(|at| *at >= n + handlers.len()).map_or(&[][..], |at| &args[at..]);
                Ty::new(TyKind::Closure(d, id, intern_tys(&[full, handlers, &held, handed].concat())))
            }
            TyKind::View(x) => {
                let x = self.mono_with(x, args, fill);
                if resolve::is_copy(self.p, x) { x } else { Ty::view(x) }
            }
            TyKind::MutRef(x) if !x.lies_apart() => slot(self.mono_with(x, args, fill)),
            TyKind::Fn(f) if f.kind == FnKind::Single => self.mono_with(Ty::func_like(FnKind::Owned, f.params, f.ret, f.needs, f.fails, f.from, f.like), args, fill),
            _ => t.map(&mut |t| self.mono_with(t, args, fill)),
        }
    }
    fn below_what_is_told(&self, d: DefId, args: Tys, fill: &Fill) -> Tys {
        let n = self.generic_count(d);
        let Some(told) = args.get(n..).filter(|t| t.first().is_some_and(|t| matches!(t.kind(), TyKind::Service(..)))) else { return args };
        let own = intern_tys(&args[..n]);
        let handler = |t: &Ty| {
            let TyKind::Service(service, of) = t.kind() else { return None };
            let k = self.p.services[&service].generics.params.len();
            of.get(k).map(|h| self.handler_type(Ty::new(TyKind::Service(service, intern_tys(&of[..k]))), *h, &|_| None))
        };
        let known: Vec<Option<Ty>> = told.iter().map(handler).chain([None]).take(self.needs_of_iterator(d, args).len()).collect();
        let others = if known.iter().any(|k| k.is_none()) { fill(d, args) } else { Some(args) };
        let Some(others) = others else { return own };
        intern_tys(&own.iter().copied().chain(known.iter().enumerate().map(|(i, k)| k.unwrap_or_else(|| others[args.len() + i]))).collect::<Vec<_>>())
    }
    pub fn needs_of_iterator(&self, d: DefId, args: Tys) -> Vec<Ty> {
        self.needs(d, intern_tys(&args[..self.generic_count(d)]))
    }
    fn iterator_of(&self, d: DefId, args: Tys) -> (DefId, Tys) {
        if args.len() != self.generic_count(d) || !self.p.traits.contains_key(&self.p.defs[d].parent) {
            return (d, args);
        }
        if let TyKind::View(t) = args[0].kind()
            && resolve::resolve_method(self.p, d, args).is_none()
        {
            return self.iterator_of(d, intern_tys(&[&[t], &args[1..]].concat()));
        }
        resolve::resolve_method(self.p, d, args).unwrap_or((d, args))
    }
    pub fn is_ghost(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Adt(d, _) if d == self.lang.ghost)
    }
    pub fn holds_views(&self, t: Ty) -> bool {
        self.finds_views(t, &mut vec![])
    }
    fn finds_views(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        match t.kind() {
            TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) => false,
            TyKind::Ptr(x) | TyKind::Array(x, _) => self.finds_views(x, open),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|x| self.finds_views(*x, open)),
            TyKind::Adt(d, args) => {
                if open.contains(&t) {
                    return false;
                }
                if open.len() > 40 {
                    return true;
                }
                open.push(t);
                self.p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| self.finds_views(self.mono(f.ty, args), open))
            }
            _ => true,
        }
    }
    pub fn mono_list(&self, ts: Tys, args: Tys) -> Tys {
        self.mono_list_with(ts, args, &|_, _| None)
    }
    pub fn mono_list_with(&self, ts: Tys, args: Tys, fill: &Fill) -> Tys {
        if ts.iter().all(|t| !t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE | flags::CLOSURE | flags::VIEW | flags::SINGLE)) {
            return ts;
        }
        intern_tys(&ts.iter().map(|t| self.mono_with(*t, args, fill)).collect::<Vec<_>>())
    }
    pub fn env_of_closure(&self, d: DefId, id: u32) -> &[(Ty, crate::scan::EnvSource)] {
        self.p.changeable.note_closures(d);
        &self.scanned(d).closure_env[id as usize]
    }
    pub fn closure_handlers(&self, d: DefId, id: u32, args: Tys) -> Vec<Ty> {
        self.p.changeable.note_closures(d);
        let info = self.scanned(d);
        info.closure_env[id as usize].iter().filter_map(|(service, src)| self.handler_in_closure((d, id, args), self.mono(*service, args), src)).collect()
    }
    pub fn closure_services(&self, d: DefId, id: u32, args: Tys) -> Vec<(Ty, Ty)> {
        let handlers = self.closure_handlers(d, id, args);
        let info = self.scanned(d);
        let mut out: Vec<(Ty, Ty)> = info.closure_env[id as usize].iter().map(|e| self.mono(e.0, args)).zip(handlers).collect();
        if let Some(given) = self.alloc_of_closure(d, id) {
            let alloc = self.alloc_service();
            let record = self.handler_in_closure((d, id, args), alloc, &given.from);
            out.extend(record.and_then(|h| self.seen_in_closure((d, id, args), h, given)).map(|h| (alloc, h)));
        }
        out
    }
    pub fn outer_allocs_of_closure(&self, d: DefId, id: u32, args: Tys) -> Vec<(Ty, Provider)> {
        self.p.changeable.note_closures(d);
        let info = self.scanned(d);
        if info.outer_allocs[id as usize].is_empty() {
            return vec![];
        }
        let service = self.alloc_service();
        let is_there = |e: ClosureId, by: Provider| {
            let has_its_own = || info.closure_env[e.0 as usize].iter().any(|s| self.is_alloc(s.0)) || self.closure_services(d, e.0, args).iter().any(|s| s.0 == service);
            if info.provides_for[e.0 as usize] == by { has_its_own() } else { self.outer_allocs_of_closure(d, e.0, args).iter().any(|o| o.1 == by) }
        };
        let taken = &self.shape(d, id).taken_by_outer;
        let is_taken = |t: &Ty| self.owns_in_place(self.mono_in_closure(d, id, *t, args));
        let record = |o: &crate::scan::OuterAlloc| {
            let record = self.handler_in_closure((d, id, args), service, &o.given.from).filter(|h| self.takes_single_values_back(*h))?;
            self.seen_in_closure((d, id, args), record, &o.given)
        };
        info.outer_allocs[id as usize].iter().zip(taken).filter(|(o, taken)| taken.iter().any(is_taken) && o.through.is_none_or(|e| is_there(e, o.by))).filter_map(|(o, _)| Some((record(o)?, o.by))).collect()
    }
    pub fn alloc_out_of_reach(&self, d: DefId, id: u32, args: Tys) -> Option<Ty> {
        let given = self.alloc_of_closure(d, id)?;
        let record = self.handler_in_closure((d, id, args), self.alloc_service(), &given.from)?;
        (self.takes_single_values_back(record) && self.seen_in_closure((d, id, args), record, given).is_none()).then_some(record)
    }
    fn seen_in_closure(&self, of: (DefId, u32, Tys), alloc: Ty, given: &crate::scan::GivenAlloc) -> Option<Ty> {
        if self.may_be_used_in_closure(of, alloc, given) {
            return Some(alloc);
        }
        self.allocator(alloc).is_some_and(|d| d == self.lang.heap || d == self.lang.heap_elsewhere).then(|| self.elsewhere_record())
    }
    pub fn elsewhere_record(&self) -> Ty {
        Ty::new(TyKind::Closure(DefId::NONE, 0, intern_tys(&[Ty::adt(self.lang.heap_elsewhere, &[])])))
    }
    fn may_be_used_in_closure(&self, (d, id, args): (DefId, u32, Tys), alloc: Ty, given: &crate::scan::GivenAlloc) -> bool {
        let beside = self.closures_that_run_beside(d);
        let mut beside = beside.iter().filter(|r| given.across.contains(&r.closure)).peekable();
        if beside.peek().is_none() {
            return true;
        }
        let service = self.alloc_service();
        if !self.takes_single_values_back(alloc) {
            return false;
        }
        if crate::crossing::may_be_used_by_all(self, service, alloc) {
            return true;
        }
        let stays_here = beside.all(|r| r.stays && !(r.is_named && given.may_change_io));
        let io = || self.p.lang.items.get(&Symbol::intern("Io")).map(|io| Ty::new(TyKind::Service(*io, &[])));
        stays_here && given.io.as_ref().zip(io()).and_then(|(src, io)| self.handler_in_closure((d, id, args), io, src)).is_some_and(|io| crate::crossing::keeps_tasks_here(self, io))
    }
    pub(crate) fn alloc_of_closure(&self, d: DefId, id: u32) -> Option<&crate::scan::GivenAlloc> {
        self.p.changeable.note_closures(d);
        let all = &self.scanned(d).closure_alloc;
        let given = all[id as usize].as_ref()?;
        let takes_out = |c: ClosureId| {
            all[c.0 as usize].as_ref().is_some_and(|g| g.gets_memory) || self.shape(d, c.0).captures.iter().any(|q| !q.ghost && self.hands_memory_out(q.declared))
        };
        given.across.iter().all(|c| takes_out(*c)).then_some(given)
    }
    fn handler_in_closure(&self, (d, id, args): (DefId, u32, Tys), want: Ty, src: &crate::scan::EnvSource) -> Option<Ty> {
        let n = self.generic_count(d);
        match src {
            crate::scan::EnvSource::Local(provides) => {
                let provides: Vec<(Ty, Ty)> = provides.iter().map(|(s, h)| (self.mono(*s, args), self.mono(*h, args))).collect();
                let given = |need: Ty| self.needs(d, args).into_iter().zip(args[n..].iter().copied()).find(|e| e.0 == need).map(|e| e.1);
                let handed = &args[args.len() - self.scanned(d).given_within[id as usize] as usize..];
                Some(self.handler_among(want, &provides, &given, handed).unwrap_or_else(|| panic!("no handler for {} in a closure", self.p.ty_str(want))))
            }
            crate::scan::EnvSource::Need(k) => Some(args[n + *k as usize]),
            crate::scan::EnvSource::Lent => self.is_lent_an_alloc(d, args).then(|| args[args.len() - 1]),
        }
    }

    fn handler_among(&self, want: Ty, provides: &[(Ty, Ty)], given: &dyn Fn(Ty) -> Option<Ty>, handed: Tys) -> Option<Ty> {
        match provides.iter().rposition(|p| p.0 == want) {
            Some(i) if let TyKind::ConstInt(k) = provides[i].1.kind() => handed.get(k as usize).copied(),
            Some(i) => Some(self.handler_type(want, provides[i].1, &|need| self.handler_among(need, &provides[..i], given, handed))),
            None => given(want),
        }
    }

    pub fn mono_in_closure(&self, d: DefId, id: u32, t: Ty, args: Tys) -> Ty {
        if !t.has(flags::OPAQUE | flags::CLOSURE) {
            return self.mono(t, args);
        }
        let held = self.held_in_closure(d, id, args);
        self.mono_with(t, args, &|iterator, generics| held.iter().find(|h| h.0 == (iterator, generics)).map(|h| h.1))
    }
    pub fn held_in_closure(&self, d: DefId, id: u32, args: Tys) -> Vec<((DefId, Tys), Tys)> {
        let declared = self.generic_count(d) + self.declared_needs(d, args).len();
        if args.len() <= declared {
            return vec![];
        }
        let open = self.open_iterators(d, id, args);
        let counts: Vec<usize> = open.iter().map(|(iterator, generics)| self.needs_of_iterator(*iterator, generics).len()).collect();
        let handed = self.shape(d, id).given_within as usize;
        let Some(mut at) = args.len().checked_sub(handed + counts.iter().sum::<usize>()).filter(|at| *at >= declared) else { return vec![] };
        let own = |(k, n): ((DefId, Tys), usize)| {
            at += n;
            (k, intern_tys(&[k.1, &args[at - n..at]].concat()))
        };
        open.iter().copied().zip(counts).map(own).collect()
    }
    fn runs_with_handlers(&self, d: DefId, id: u32) -> bool {
        let (mut left, mut seen) = (vec![id], FxHashSet::from_iter([id]));
        while let Some(id) = left.pop() {
            if !self.env_of_closure(d, id).is_empty() || self.alloc_of_closure(d, id).is_some() || !self.scanned(d).outer_allocs[id as usize].is_empty() {
                return true;
            }
            for q in &self.shape(d, id).captures {
                q.ty.any(&mut |t| {
                    left.extend(if let TyKind::Closure(o, i, _) = t.kind() { Some(i).filter(|i| o == d && seen.insert(*i)) } else { None });
                    false
                });
            }
        }
        false
    }
    fn open_iterators(&self, d: DefId, id: u32, args: Tys) -> Arc<[(DefId, Tys)]> {
        let c = self.shape(d, id);
        let mentioned = || c.captures.iter().map(|q| q.ty).chain(c.params.iter().map(|q| q.ty)).chain([c.ret]).filter(|t| t.has(flags::OPAQUE | flags::CLOSURE));
        if mentioned().next().is_none() {
            return Arc::default();
        }
        crate::turns::cached(&self.open_in_closures, (d, id, args), || {
            let found = std::cell::RefCell::new(vec![]);
            for t in mentioned() {
                self.mono_with(t, args, &|iterator, generics| {
                    let mut found = found.borrow_mut();
                    if !found.contains(&(iterator, generics)) {
                        found.push((iterator, generics));
                    }
                    None
                });
            }
            found.into_inner().into()
        })
    }

    pub fn handler_needs(&self, service: Ty, h: Ty) -> Vec<Ty> {
        let Some((im, iargs)) = resolve::find_handler(self.p, &[], service, h) else {
            panic!("{} does not handle {}", self.p.ty_str(h), self.p.ty_str(service));
        };
        let mut out = vec![];
        let mut add = |d: DefId, args: Tys, by_caller: &[Ty]| {
            for n in &self.p.sig(d).needs {
                let n = self.mono(*n, args);
                if !out.contains(&n) && !by_caller.contains(&n) {
                    out.push(n);
                }
            }
        };
        let TyKind::Service(sd, _) = service.kind() else { unreachable!() };
        for (name, _) in &self.p.services[&sd].methods {
            if let Some(d) = self.p.impls[&im].methods.get(name) {
                add(*d, iargs, &self.needs_of_caller(service, *d));
            }
        }
        if let Some((m, a)) = self.release_method(h, false) {
            add(m, a, &[]);
        }
        out
    }
    pub fn needs_of_caller(&self, service: Ty, method: DefId) -> Vec<Ty> {
        let TyKind::Service(d, args) = service.kind() else { unreachable!() };
        let declared = self.p.services[&d].methods.iter().find(|m| m.0 == self.p.defs[method].name);
        declared.map_or(vec![], |m| self.p.sig(m.1).needs.iter().map(|n| self.mono(*n, args)).collect())
    }
    pub fn allocator(&self, record: Ty) -> Option<DefId> {
        let TyKind::Closure(_, _, [handler, ..]) = record.kind() else { return None };
        let TyKind::Adt(d, _) = handler.kind() else { return None };
        Some(d)
    }
    pub fn is_arena(&self, record: Ty) -> bool {
        self.allocator(record).is_some_and(|d| d == self.lang.arena || d == self.lang.shared_arena)
    }
    pub fn is_own_arena(&self, record: Ty) -> bool {
        self.allocator(record) == Some(self.lang.arena)
    }
    pub fn heap_record(&self) -> (Ty, Ty) {
        let service = Ty::new(TyKind::Service(self.lang.alloc, &[]));
        (service, self.handler_type(service, Ty::adt(self.lang.heap, &[]), &|_| None))
    }
    pub fn provides_heaps(&self) -> bool {
        *self.has_heaps.get_or_init(|| self.p.defs.ids().skip(self.p.library.defs).filter(|d| !self.p.is_std(*d)).filter_map(|d| self.p.bodies.get(d)?.as_ref()).any(|b| self.has_a_heap_of_its_own(b)))
    }
    pub(crate) fn has_a_heap_of_its_own(&self, b: &Body) -> bool {
        b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Provide { value, .. } if matches!(b.exprs[value].ty.kind(), TyKind::Adt(d, _) if self.is_of_a_heap(d))))
    }
    pub fn is_heap(&self, record: Ty) -> bool {
        self.allocator(record) == Some(self.lang.heap)
    }
    pub fn is_shared(&self, record: Ty) -> bool {
        self.allocator(record).is_some_and(|d| d == self.lang.shared_arena || d == self.lang.shared_heap)
    }
    pub fn grows_by_itself(&self, record: Ty) -> bool {
        let Some(d) = self.allocator(record) else { return false };
        [self.lang.arena, self.lang.shared_arena].contains(&d) || self.opts.heap == OwnHeap::Always && self.is_of_a_heap(d)
    }
    pub fn is_a_heap(&self, record: Ty) -> bool {
        self.allocator(record).is_some_and(|d| self.is_of_a_heap(d))
    }
    fn is_of_a_heap(&self, d: DefId) -> bool {
        d == self.lang.heap || d == self.lang.shared_heap
    }
    pub fn takes_single_values_back(&self, record: Ty) -> bool {
        let Some(d) = self.allocator(record) else { return false };
        if self.is_of_a_heap(d) || self.is_arena(record) {
            return self.is_of_a_heap(d);
        }
        let TyKind::Closure(_, _, [handler, ..]) = record.kind() else { return false };
        let service = Ty::new(TyKind::Service(self.lang.alloc, &[]));
        let Some((im, _)) = resolve::find_handler(self.p, &[], service, *handler) else { return false };
        let free = self.p.impls[&im].methods.get(&Symbol::intern("free")).copied();
        free.and_then(|f| self.bodies.body(f)).is_some_and(|b| b.value.0.is_some() && !matches!(b.exprs[b.value.0].kind, ExprKind::Block { stmts, tail, .. } if b.stmts[stmts].is_empty() && tail.is_none()))
    }
    pub fn declared_needs(&self, d: DefId, args: Tys) -> Vec<Ty> {
        let Some(sig) = self.p.fns.get(&d) else { return vec![] };
        let mut out: Vec<Ty> = sig.needs.iter().map(|n| self.mono(*n, args)).collect();
        let parent = self.p.defs[d].parent;
        if parent.is_some()
            && let Some(s) = self.p.services.get(&parent)
        {
            let own = Ty::new(TyKind::Service(parent, intern_tys(&args[..s.generics.params.len()])));
            if !out.contains(&own) {
                out.push(own);
            }
        }
        out
    }
    pub fn release_method(&self, h: Ty, at_end: bool) -> Option<(DefId, Tys)> {
        let method = |of: DefId, name: &str| {
            let (im, args) = resolve::find_impl(self.p, of, h, &[]).filter(|_| of.is_some())?;
            Some((*self.p.impls[&im].methods.get(&Symbol::intern(name))?, args))
        };
        let last = if at_end { method(self.lang.release_at_end, "release_at_end") } else { None };
        last.or_else(|| method(self.lang.release, "release"))
    }
    pub fn lent_record(&self) -> Ty {
        Ty::new(TyKind::Closure(DefId::NONE, 0, intern_tys(&[Ty::adt(self.lang.lent, &[])])))
    }
    pub fn args_when_kept(&self, d: DefId, args: Tys) -> Tys {
        let own = self.generic_count(d);
        if !self.is_generator(d) || self.has_its_own_alloc(d) || args.len() < own || args.len() != own + self.declared_needs(d, args).len() || !self.lets_go(d, intern_tys(&args[..own])) {
            return args;
        }
        intern_tys(&[args, &[self.lent_record()]].concat())
    }

    pub fn handler_type(&self, service: Ty, h: Ty, env: &dyn Fn(Ty) -> Option<Ty>) -> Ty {
        let mut v = vec![h];
        for n in self.handler_needs(service, h) {
            v.push(env(n).unwrap_or_else(|| panic!("handler {} needs {}, which is not in scope", self.p.ty_str(h), self.p.ty_str(n))));
        }
        Ty::new(TyKind::Closure(DefId::NONE, 0, intern_tys(&v)))
    }

    pub fn handler_changes(&self, service: Ty, record: Ty) -> bool {
        let TyKind::Closure(_, _, [handler, ..]) = record.kind() else { unreachable!() };
        let Some((im, _)) = resolve::find_handler(self.p, &[], service, *handler) else { return false };
        self.p.impls[&im].methods.values().any(|m| self.p.fns.get(m).is_some_and(|s| s.has_self && s.params[0].mode == Mode::Mut))
    }
    pub fn stays_when_changed(&self, handler: Ty) -> bool {
        matches!(handler.kind(), TyKind::Adt(d, _) if only_borrows(self.p, d))
    }
    pub fn stays_as_provided(&self, handler: Ty) -> bool {
        matches!(handler.kind(), TyKind::Adt(d, _) if self.shared.handlers.contains(d.0 as usize) && !self.shared.changing_handlers.contains(d.0 as usize))
    }
    pub fn handles_service(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Adt(d, _) if self.shared.handlers.contains(d.0 as usize))
    }
    pub fn keeps_copy(&self, generator: DefId, p: &Param) -> bool {
        p.mode == Mode::Read && resolve::is_copy_in(self.p, &self.p.sig(generator).generics.bounds, p.ty)
    }
    pub fn is_generator(&self, d: DefId) -> bool {
        self.p.fns.get(&d).is_some_and(|s| s.generator.is_some())
    }
    pub fn option_of(&self, t: Ty) -> Ty {
        Ty::adt(self.lang.option, &[t])
    }

    pub fn exported(&self, d: DefId) -> Option<Symbol> {
        let asks = self.p.system_of_export(d).map(|s| s.as_str() == self.opts.target.os.name());
        let is_wanted = if self.p.is_std(d) { self.opts.exports_of_std && asks == Some(true) } else { asks != Some(false) };
        self.p.export(d).filter(|_| is_wanted).filter(|_| self.opts.target.form == Form::Library || self.opts.target.is_wasm() && !self.opts.tests)
    }
    pub fn rescues(&self) -> bool {
        self.opts.target.form == Form::Library && self.exports().any(|(d, _)| !self.p.sig(d).fails.is_empty())
    }
    pub fn exports(&self) -> impl Iterator<Item = (DefId, Symbol)> {
        self.p.of_c().filter_map(|(d, _)| Some((d, self.exported(d)?)))
    }
    pub fn places(&self) -> impl Iterator<Item = (DefId, Symbol)> {
        let is_library = self.opts.target.form == Form::Library;
        self.p.of_c().filter_map(move |(d, _)| Some((d, self.p.shown_place(d).filter(|_| is_library)?)))
    }
    pub fn is_open_on_a_page(&self, sig: &FnSig) -> bool {
        self.opts.target.arch == Arch::Wasm32 && matches!(sig.ret.kind(), TyKind::Adt(d, _) if d == self.lang.shader)
    }
    pub fn comes_with_the_compiler(&self, d: DefId) -> bool {
        self.p.is_std(d) || self.sources.packages.member_of(&self.p.path(self.p.module_of(d))).is_some_and(|m| self.sources.packages.is_of_compiler(m))
    }
    pub fn name_of(&self, k: &InstKey) -> String {
        let mut s = if k.def.is_some() { self.p.path(k.def) } else { String::new() };
        let n = if k.def.is_some() { self.generic_count(k.def) } else { 0 };
        if k.part == Part::Behind {
            return self.name_of(&InstKey { def: k.def, part: Part::Fn, args: intern_tys(&k.args[1..]) }) + &format!(".behind<{}>", self.p.ty_str(k.args[0])).replace(' ', "_");
        }
        if k.args.len() > 0 && n > 0 {
            s += &format!("<{}>", k.args[..n.min(k.args.len())].iter().map(|t| self.p.ty_str(*t)).collect::<Vec<_>>().join(", "));
        }
        match k.part {
            Part::Fn | Part::Behind => {}
            Part::Lent => s += ".lent",
            Part::Chained => s += ".link",
            Part::Named => s += ".named",
            Part::Closure(i) => s += &format!(".closure{i}"),
            Part::OwnedCode(i) => s += &format!(".callback{i}"),
            Part::Interrupt { closure, line } => s += &format!(".callback{closure}.entry{line}"),
            Part::Interrupted { closure, line } => s += &format!(".callback{closure}.interrupt{line}"),
            Part::Ended { closure, gets_code } => s += &format!(".callback{closure}.{}", if gets_code { "ended_with_code" } else { "ended" }),
            Part::Held { id, .. } => s += &format!(".handler{id}"),
            Part::Handed => s = format!("call<{}>", self.p.ty_str(k.args[0])).replace(' ', "_"),
            Part::ItemCode => s += ".callback",
            Part::Next => s += ".next",
            Part::State => s += ".state",
            Part::Entry => s = "start".into(),
            Part::TestEntry => s = "start_tests".into(),
            Part::Exports => s = "exports".into(),
            Part::TestTable => s = "run_test".into(),
            Part::SomeTests(group) => s = format!("run_test.{group}"),
            Part::TestsPlace => s = format!("{EXPORT_PREFIX}tests"),
            Part::Block(op) => s = format!("bytes.{op}"),
            Part::Early => s += ".early",
            Part::ConstEval(i) => s += &format!(".const{i}"),
            Part::Called => match self.exported(k.def) {
                Some(name) => s = format!("{EXPORT_PREFIX}{name}"),
                None => s += ".called",
            },
            Part::Rescued => s += ".rescued",
            Part::Away(name, _) => s = format!("{name}.away"),
            Part::AwayOnStack(name, _) => s = format!("{name}.on_stack"),
            Part::Through(name, _) => s = format!("{name}.through"),
            Part::Attaches(..) => s = "called.first".into(),
            Part::Ready => s = format!("{EXPORT_PREFIX}{}", self.opts.asks_ready.unwrap()),
            Part::Served { user, by_address } => s = format!("{}.served{user}.{by_address}", self.p.ty_str(k.args[0])),
            Part::Import(name, _) if dream_asm::Template::is_name(name.as_str()) => s = name.to_string(),
            Part::Import(name, _) if self.opts.card => s = name.to_string(),
            Part::Import(name, _) if self.opts.target.os == Os::FreeBsd => s = format!("{EXTERN_PREFIX}{}", crate::freebsd::with_its_library(name.as_str())),
            Part::Import(name, _) => s = format!("{EXTERN_PREFIX}{name}"),
            Part::Extern(name, _) => s = format!("{EXTERN_PREFIX}{name}"),
        }
        s.chars().map(|c| if c.is_whitespace() { '_' } else { c }).collect()
    }
}

pub(crate) fn slot(t: Ty) -> Ty {
    Ty::mut_ref(if matches!(t.kind(), TyKind::Slice(_)) { Ty::new(TyKind::View(t)) } else { t.as_kept_behind() })
}
pub(crate) fn endless(args: Tys) -> bool {
    const DEPTH: u32 = 64;
    const SIZE: u32 = 1 << 16;
    fn walk(t: Ty, depth: u32, left: &mut u32) -> bool {
        if depth == 0 || *left == 0 {
            return true;
        }
        *left -= 1;
        let mut over = false;
        let mut part = |x: Ty| over = over || walk(x, depth - 1, left);
        match t.kind() {
            TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::View(x) | TyKind::Ptr(x) | TyKind::Array(x, _) | TyKind::Simd(x, _) => part(x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) | TyKind::Adt(_, ts) | TyKind::Closure(_, _, ts) | TyKind::Opaque(_, ts) | TyKind::Service(_, ts) | TyKind::Any(ts) => ts.iter().copied().for_each(part),
            TyKind::Fn(f) => f.params.iter().map(|p| p.1).chain([f.ret]).chain(f.fails.iter().copied()).for_each(part),
            _ => {}
        }
        over
    }
    let mut left = SIZE;
    args.iter().any(|t| walk(*t, DEPTH, &mut left))
}
