use crate::cx::{ConstKey, Cx, Globals, LangIds, Part, Roles, Shared, StackNeeds, Tables};
use crate::hands::Hands;
use crate::entry::{self, Compiled};
use crate::{Opts, run_queue};
use dream_obj::Target;
use dream_base::alloc::with_room;
use dream_base::{BitSet, FxHashMap, FxHashSet, SourceMap};
use dream_ir::*;
use dream_thir::reads::{Read, Reads, What};
use dream_thir::{DefId, Program, Ty, TyKind};
use std::sync::Arc;

pub struct Kept {
    shared: Arc<Shared>,
    lang: LangIds,
    t: Tables,
    func: Vec<FuncId>,
    global: Vec<GlobalId>,
    reads: Vec<Reads>,
    uses: Vec<Sym>,
    starts: Vec<u32>,
    names: FxHashSet<String>,
    written: FxHashMap<FuncId, usize>,
    twins: Vec<FuncId>,
    twin_names: FxHashSet<String>,
    dependents: Vec<(Read, Dependent)>,
    reached: FxHashSet<DefId>,
    watched: bool,
}

pub struct Test {
    pub def: DefId,
    pub functions: Vec<FuncId>,
}
fn tests(p: &Program, t: &Tables, now: impl Fn(FuncId) -> FuncId) -> Vec<Test> {
    let mut all: Vec<Test> = p.tests.iter().filter(|t| p.body(**t).is_some()).map(|t| Test { def: *t, functions: vec![] }).collect();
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
}

#[derive(Clone, Copy)]
enum Dependent {
    Unit(FuncId),
    Interface(FuncId),
    Layout(Ty),
    Machine(Ty),
    Boxed(Ty),
    Constant(ConstKey),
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
    for shard in &shared.layouts {
        shard.lock().unwrap().iter().for_each(|(ty, l)| add(&l.reads, Dependent::Layout(*ty)));
    }
    t.machines.get_mut().unwrap().iter().for_each(|(ty, m)| add(&m.reads, Dependent::Machine(*ty)));
    t.boxed.get_mut().unwrap().iter().for_each(|(ty, b)| add(&b.1, Dependent::Boxed(*ty)));
    shared.images.lock().unwrap().iter().for_each(|(k, i)| add(&i.1, Dependent::Constant(*k)));
    t.consts.get_mut().unwrap().iter().for_each(|(k, c)| add(&c.1, Dependent::Constant(*k)));
}

fn with_summaries(shared: &mut Arc<Shared>, p: &Program, target: Target, changed: &[Read]) -> Option<Vec<Read>> {
    let mut all = changed.to_vec();
    let shared = Arc::get_mut(shared)?;
    let is_ours = |r: &Read| matches!(r.what(), What::Body(d) | What::Around(d) if crate::hands::is_ours(p, d));
    let asked = match shared.hands.get() {
        Some(old) if changed.iter().any(is_ours) => {
            let new = Hands::of_program(p);
            let differing = old.differ(&new);
            shared.hands = new.into();
            differing
        }
        _ => vec![],
    };
    let hands = &shared.hands;
    let hands = || hands.get_or_init(|| Hands::of_program(p));
    for (summaries, target) in [(&mut shared.infos, target), (&mut shared.infos_while_compiling, Target::for_comptime(target.is_narrow()))] {
        let asking: Vec<Read> = if asked.is_empty() { vec![] } else { summaries.iter().filter(|(_, x)| asked.iter().any(|d| x.asked.contains(d))).map(|x| Read::body(DefId(x.0 as u32))).filter(|r| !changed.contains(r)).collect() };
        for r in changed.iter().chain(&asking) {
            if let What::Body(d) = r.what()
                && let Some(old) = summaries.get(d.0 as usize)
            {
                let new = crate::scan::scan(p, p, &hands, target, false, d);
                if !old.looks_like(&new) {
                    all.push(Read::summary(d));
                }
                if *old != new && asking.contains(r) {
                    all.push(*r);
                }
                if *old != new {
                    summaries.replace(d.0 as usize, new);
                }
            }
        }
    }
    Some(all)
}

fn on<'k>(dependents: &'k [(Read, Dependent)], changed: &'k [Read]) -> impl Iterator<Item = Dependent> + 'k {
    changed.iter().flat_map(|r| {
        let first = dependents.partition_point(|d| d.0 < *r);
        dependents[first..].iter().take_while(move |d| d.0 == *r).map(|d| d.1)
    })
}

fn forget(cx: &Cx, d: Dependent) {
    match d {
        Dependent::Unit(_) | Dependent::Interface(_) => {}
        Dependent::Layout(ty) => _ = cx.shared.layout_shard(ty).lock().unwrap().remove(&ty),
        Dependent::Machine(ty) => _ = cx.t.machines.lock().unwrap().remove(&ty),
        Dependent::Boxed(ty) => _ = cx.t.boxed.lock().unwrap().remove(&ty),
        Dependent::Constant(k) => {
            cx.shared.images.lock().unwrap().remove(&k);
            cx.t.consts.lock().unwrap().remove(&k);
        }
    }
}

fn is_of_old_code(t: Ty, p: &Program, changed: &FxHashSet<DefId>) -> bool {
    t.any(&mut |t| match t.kind() {
        TyKind::Closure(d, ..) => d.is_some() && (changed.contains(&d) || !p.has_body(d)),
        TyKind::Opaque(d, _) => changed.contains(&d) || !p.has_body(d),
        TyKind::Adt(d, args) => p.adts.get(&d).is_none_or(|a| a.generics.params.len() != args.len()),
        _ => false,
    })
}

fn gather<T: Clone>(x: &mut T) {
    *x = x.clone();
}

pub struct Checked {
    shared: Arc<Shared>,
    lang: LangIds,
    t: Tables,
    reads: Vec<(FuncId, Reads)>,
    dependents: Vec<(Read, Dependent)>,
    opts: Opts,
}

fn calls_what_is_gone(cx: &Cx) -> bool {
    let is_gone = |f| Some(cx.inst_of(f).key.def).is_some_and(|d| d.is_some() && !cx.p.fns.contains_key(&d));
    cx.t.behind.lock().unwrap().calls().any(is_gone)
}

impl Checked {
    pub(crate) fn new(cx: Cx, units: Vec<(FuncId, Reads)>) -> Checked {
        let Cx { shared, t, lang, opts, .. } = cx;
        Checked { shared, lang, t, reads: units, dependents: vec![], opts }
    }

    pub fn settle(&mut self) {
        let mut all = vec![];
        let mut add = |reads: &[Read], d: Dependent| all.extend(reads.iter().map(|r| (*r, d)));
        std::mem::take(&mut self.reads).iter().for_each(|(f, reads)| add(reads, Dependent::Unit(*f)));
        for (i, inst) in self.t.table.get_mut().unwrap().iter().enumerate() {
            add(&inst.reads, Dependent::Interface(FuncId(i as u32)));
        }
        shared_dependents(&self.shared, &mut self.t, &mut add);
        all.sort_by_key(|(r, _)| *r);
        self.dependents = all;
    }

    pub fn gather(&mut self) {
        gather(&mut self.dependents);
    }

    pub fn redo(mut self, p: &Program, sources: &SourceMap, target: Target, bodies: &[DefId], headers: &[DefId], reads: &[Read]) -> Option<()> {
        let behind = self.t.behind.get_mut().unwrap();
        if !headers.is_empty() && !behind.is_empty() || behind.made_in(bodies) {
            return None;
        }
        let opts = Opts { target, without_program: p.main.is_none(), ..self.opts };
        Arc::get_mut(&mut self.shared)?.take_in(p, sources, opts);
        let changed = with_summaries(&mut self.shared, p, target, reads)?;
        let cx = Cx::with(p, p, sources, opts, self.lang.again(p), Roles::of(p), self.shared, self.t);
        let old = cx.inst_count();
        cx.t.crossings.lock().unwrap().go_on(cx.t.behind.lock().unwrap().count_shown());
        let (mut again, mut gone) = (BitSet::new(old), BitSet::new(old));
        cx.t.instances_of(headers).iter().for_each(|f| _ = gone.insert(f.0 as usize));
        let mut constants = vec![];
        for d in on(&self.dependents, &changed) {
            match d {
                Dependent::Unit(f) => _ = again.insert(f.0 as usize),
                Dependent::Interface(f) => _ = gone.insert(f.0 as usize),
                d => forget(&cx, d),
            }
            if let Dependent::Constant(k) = d {
                constants.push(k);
            }
        }
        if calls_what_is_gone(&cx) {
            return None;
        }
        let changed_defs: FxHashSet<DefId> = headers.iter().chain(bodies).copied().collect();
        let names_old = |i: &usize| {
            let key = cx.inst_of(FuncId(*i as u32)).key;
            let is_inside = matches!(key.part, Part::Closure(_) | Part::OwnedCode(_) | Part::Held { .. } | Part::Next | Part::State);
            let is_deleted = key.def.is_some() && (is_inside || matches!(key.part, Part::Fn | Part::Chained)) && !p.fns.contains_key(&key.def) && !p.has_body(key.def);
            is_deleted || is_inside && changed_defs.contains(&key.def) || key.args.iter().any(|t| is_of_old_code(*t, p, &changed_defs))
        };
        again.iter().filter(names_old).for_each(|i| _ = gone.insert(i));
        for i in gone.iter() {
            let key = cx.inst_of(FuncId(i as u32)).key;
            cx.t.insts[Tables::shard(&key)].lock().unwrap().remove(&key);
        }
        constants.retain(|k| k.1.is_empty());
        crate::check_constants(&cx, &crate::constants_of(p, sources, bodies.iter().copied(), &constants), true);
        crate::check_instances(&cx, p, sources, bodies.iter().copied());
        again.iter().filter(|i| !gone.contains(*i)).for_each(|i| cx.queue.push(FuncId(i as u32)));
        run_queue(&cx);
        let is_clean = cx.diags.lock().unwrap().is_empty() && !cx.t.crossings.lock().unwrap().miss(cx.t.behind.lock().unwrap().count_shown());
        std::mem::forget(cx);
        is_clean.then_some(())
    }
}

impl Kept {
    pub(crate) fn new(cx: Cx, n: Numbering) -> Kept {
        let Cx { shared, t, opts, lang, omits, .. } = cx;
        Kept { shared, lang, t, func: n.func, global: n.global, reads: n.reads, uses: n.uses, starts: n.starts, names: FxHashSet::default(), written: n.written, twins: vec![], twin_names: FxHashSet::default(), dependents: vec![], reached: omits.reached, watched: opts.watched }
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
        for shard in &mut self.t.insts {
            shard.get_mut().unwrap().retain(|_, id| of_func(*id).inspect(|f| *id = *f).is_some());
        }
        let globals = self.t.globals.get_mut().unwrap();
        let list = std::mem::take(&mut globals.list);
        let by_content = std::mem::take(&mut globals.by_content);
        for id in by_content.into_values() {
            if let Some(g) = of_global(id) {
                globals.by_content.insert(Globals::content(&module.globals[g], &list[id.0 as usize].name), g);
            }
        }
        self.t.consts.get_mut().unwrap().retain(|_, (id, _)| id.is_none_or(|g| of_global(g).inspect(|g| *id = Some(*g)).is_some()));
        let found = |s: Sym| match s {
            Sym::Func(f) => of_func(f).map(Sym::Func),
            Sym::Global(g) => of_global(g).map(Sym::Global),
        };
        self.t.behind.get_mut().unwrap().renumber(of_func, of_global);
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
        let i = f.0 as usize;
        if i + 1 >= self.starts.len() {
            return &[];
        }
        &self.uses[self.starts[i] as usize..self.starts[i + 1] as usize]
    }

    pub fn redo(&mut self, p: &Program, bodies: &dyn crate::Bodies, sources: &SourceMap, opts: Opts, module: &mut Module, changed: &[Read], headers: &[DefId], with_order: bool) -> Option<Again> {
        if opts.watched != self.watched {
            return None;
        }
        let lawful = Arc::get_mut(&mut self.shared)?.take_in(p, sources, opts);
        let headers = &[headers, &lawful].concat();
        let known_behind = self.t.behind.get_mut().unwrap().count();
        let shown = self.t.behind.get_mut().unwrap().count_shown();
        self.t.crossings.get_mut().unwrap().go_on(shown);
        if !headers.is_empty() && known_behind != (0, 0) {
            return None;
        }
        let mut changed = with_summaries(&mut self.shared, p, opts.target, changed)?;
        changed.extend(lawful.iter().map(|d| Read::summary(*d)));
        let t = std::mem::take(&mut self.t);
        let old = module.decls.len();
        t.globals.lock().unwrap().list = std::mem::take(&mut module.globals.raw);
        let mut cx = Cx::with(p, bodies, sources, opts, self.lang.again(p), Roles::of(p), self.shared.clone(), t);
        if calls_what_is_gone(&cx) || cx.lends_texts_anew(&changed) {
            return None;
        }
        cx.omits.is_on = true;
        cx.omits.reached = self.reached.clone();
        let mut reached: FxHashSet<DefId> = FxHashSet::default();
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
                Dependent::Layout(t) if cx.t.behind.lock().unwrap().holds(t) => return None,
                d => forget(&cx, d),
            }
        }
        let root = module.entry?;
        let mut made: FxHashMap<FuncId, Box<Compiled>> = FxHashMap::default();
        let mut seen: FxHashSet<GlobalId> = FxHashSet::default();
        let mut visited = BitSet::new(old);
        let mut work = vec![Sym::Func(root)];
        loop {
            let mut wave = vec![];
            while let Some(s) = work.pop() {
                if let Sym::Func(f) = s
                    && let d = cx.inst_of(f).key.def
                    && d.is_some()
                    && cx.shared.companions.contains(d.0 as usize)
                {
                    reached.insert(d);
                }
                let used = |f: FuncId, of: &[Sym]| {
                    let behind = cx.t.behind.lock().unwrap();
                    of.iter().copied().filter(|s| !behind.only_compares(f, *s)).collect::<Vec<_>>()
                };
                match s {
                    Sym::Func(f) if visited.insert(f.0 as usize) => match made.get(&f) {
                        Some(c) => work.extend(used(f, &c.uses)),
                        None if stale.contains(f.0 as usize) || self.of(f).iter().any(|s| matches!(s, Sym::Func(g) if gone.contains(g.0 as usize))) => wave.push(f),
                        None => work.extend(used(f, self.of(f))),
                    },
                    Sym::Global(g) if seen.insert(g) => {
                        if known_behind != (0, 0) && cx.t.behind.lock().unwrap().is_table(g) {
                            continue;
                        }
                        work.extend(cx.t.globals.lock().unwrap().list[g.0 as usize].relocs.iter().map(|r| r.1));
                        work.extend(cx.t.stack_needs.lock().unwrap().function(g).map(Sym::Func));
                    }
                    _ => {}
                }
            }
            if wave.is_empty() {
                let behind = cx.t.behind.get_mut().unwrap();
                let (called, taken) = (|f: FuncId| visited.contains(f.0 as usize), |g: GlobalId| seen.contains(&g));
                work.extend(behind.reached(called, taken).filter(|a| !called(*a)).map(Sym::Func));
                if !work.is_empty() {
                    continue;
                }
                if !behind.is_all_used(called, taken) {
                    return None;
                }
                break;
            }
            wave.iter().for_each(|f| cx.queue.push(*f));
            made.extend(run_queue(&cx));
            if !cx.diags.get_mut().unwrap().is_empty() || cx.t.behind.get_mut().unwrap().count() != known_behind || cx.t.crossings.get_mut().unwrap().miss(cx.t.behind.get_mut().unwrap().count_shown()) {
                return None;
            }
            for f in &wave {
                let behind = cx.t.behind.lock().unwrap();
                work.extend(made.get(f)?.uses.iter().filter(|s| !behind.only_compares(*f, **s)));
            }
        }

        if reached != self.reached {
            return None;
        }
        let is_entered = visited.iter().any(|f| crate::is_entry(&cx, FuncId(f as u32)));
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
            module.decls.push(FuncDecl { name, sig: inst.abi.sig.passed_in_halves(dream_ir::Type::MAX_PASSED_BYTES), attrs: inst.abi.attrs, span, given: vec![] });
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
        let mut done: Vec<(FuncId, Function)> = vec![];
        let mut sigs: FxHashMap<Sig, SigId> = FxHashMap::default();
        for (f, c) in made {
            if sigs.is_empty() && !c.sigs.is_empty() {
                sigs.extend(module.sigs.iter_enumerated().map(|(id, s)| (s.clone(), id)));
            }
            let ids: Vec<SigId> = c.sigs.into_iter().map(|s| *sigs.entry(s).or_insert_with_key(|s| module.sigs.push(s.clone()))).collect();
            let mut body = c.f;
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
        module.globals.raw = globals;
        Some(Again { tests, functions: done, order, renamed })
    }

}
