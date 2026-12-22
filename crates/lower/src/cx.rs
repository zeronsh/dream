use crate::abi::{self, FnAbi};
use crate::layout::*;
use dream_base::hash::StableHasher;
use dream_base::{BitSet, Diag, FxHashMap, Hash128, SourceMap, Span, Symbol};
use dream_ir::{FuncId, Global, GlobalId, Sym, Type};
use dream_sema::resolve;
use dream_thir::*;
use std::sync::{Arc, Condvar, Mutex, RwLock};

#[derive(Clone, Copy, Debug)]
pub struct Opts {
    pub tests: bool,
    pub inline: bool,
    pub check_facts: bool,
}
impl Default for Opts {
    fn default() -> Self {
        Opts { tests: false, inline: true, check_facts: false }
    }
}

macro_rules! lang_ids {
    ($($field:ident = $name:expr),* $(,)?) => {
        #[derive(Clone, Copy, Debug)]
        pub struct LangIds { $(pub $field: DefId),* }
        impl LangIds {
            pub fn load(p: &Program) -> LangIds { LangIds { $($field: p.lang.get($name).unwrap_or(DefId::NONE)),* } }
        }
    };
}
lang_ids! {
    option = "Option", result = "Result", vec = "Vec", string = "String", ordering = "Ordering", range_inclusive = "RangeInclusive",
    alloc = "Alloc", release = "Release", display = "Display", debug = "Debug", eq = "Eq", ord = "Ord", hash = "Hash", iter = "Iter",
    float_rem = "float.rem", fmt = "Fmt", fmt_write = "Fmt.write", spec = "Spec",
    vec_with_len = "Vec.with_len", vec_repeat = "Vec.repeat", vec_repeat_clones = "Vec.repeat_clones",
    fmt_to_string = "fmt.to_string",
    rt_args = "rt.args", rt_exit = "rt.exit", report = "rt.report", fail_display = "rt.fail_display", fail_debug = "rt.fail_debug", fail_name = "rt.fail_name",
    run_tests = "rt.run_tests", expect_failed = "rt.expect_failed",
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Part {
    Fn,
    Closure(u32),
    OwnedCode(u32),
    ItemCode,
    Next,
    Entry,
    TestEntry,
    TestTable,
    ConstEval(u32),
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
}

pub struct Queue {
    items: Mutex<(Vec<FuncId>, usize)>,
    wake: Condvar,
    stopped: std::sync::atomic::AtomicBool,
}

const SHARDS: usize = 32;
pub const TEST_TABLE: u32 = 1;

type ConstKey = (DefId, Tys, u32);

pub struct Shared {
    layouts: [Mutex<FxHashMap<Ty, Lay>>; SHARDS],
    lazy: [Mutex<FxHashMap<Ty, Lay>>; SHARDS],
    handlers: BitSet,
    infos: Vec<std::sync::OnceLock<crate::scan::Info>>,
    pub images: Mutex<FxHashMap<ConstKey, Option<Arc<crate::consts::ConstImage>>>>,
}

pub struct Cx<'a> {
    pub p: &'a Program,
    pub bodies: &'a dyn Bodies,
    pub sources: &'a SourceMap,
    pub opts: Opts,
    pub lang: LangIds,
    pub shared: Arc<Shared>,
    insts: [Mutex<FxHashMap<InstKey, FuncId>>; SHARDS],
    table: RwLock<Vec<&'static Inst>>,
    pub queue: Queue,
    globals: Mutex<Globals>,
    consts: Mutex<FxHashMap<ConstKey, Option<GlobalId>>>,
    pub stack_needs: Mutex<Vec<(FuncId, GlobalId)>>,
    machines: Mutex<FxHashMap<Ty, Arc<crate::machine::Machine>>>,
    pub diags: Mutex<Vec<Diag>>,
}

pub type Fill<'f> = dyn Fn(DefId, Tys) -> Option<Tys> + 'f;

#[derive(Default)]
pub struct Globals {
    pub list: Vec<Global>,
    by_content: FxHashMap<Hash128, GlobalId>,
}

pub enum Word {
    Bytes(u64),
    Symbol(Sym, i64),
}

impl<'a> Cx<'a> {
    pub fn new(p: &'a Program, bodies: &'a dyn Bodies, sources: &'a SourceMap, opts: Opts) -> Cx<'a> {
        let mut handlers = BitSet::default();
        for i in p.impls.values() {
            if let (ImplOf::Service(..), TyKind::Adt(d, _)) = (i.of, i.ty.kind()) {
                handlers.insert(d.0 as usize);
            }
        }
        let shared = Shared {
            layouts: Default::default(),
            lazy: Default::default(),
            handlers,
            infos: (0..p.defs.len()).map(|_| std::sync::OnceLock::new()).collect(),
            images: Mutex::default(),
        };
        Cx::with(p, bodies, sources, opts, LangIds::load(p), Arc::new(shared))
    }
    pub fn child(cx: &Cx<'a>) -> Cx<'a> {
        Cx::with(cx.p, cx.bodies, cx.sources, cx.opts, cx.lang, cx.shared.clone())
    }
    fn with(p: &'a Program, bodies: &'a dyn Bodies, sources: &'a SourceMap, opts: Opts, lang: LangIds, shared: Arc<Shared>) -> Cx<'a> {
        Cx {
            p,
            bodies,
            sources,
            opts,
            lang,
            shared,
            insts: Default::default(),
            table: RwLock::default(),
            queue: Queue { items: Mutex::default(), wake: Condvar::new(), stopped: false.into() },
            globals: Mutex::default(),
            consts: Mutex::default(),
            stack_needs: Mutex::default(),
            machines: Mutex::default(),
            diags: Mutex::default(),
        }
    }
    pub fn error(&self, code: &'static str, span: Span, msg: impl Into<String>) {
        self.diags.lock().unwrap().push(Diag::error(code, span, msg));
    }

    pub fn global(&self, g: Global) -> GlobalId {
        let mut h = StableHasher::default();
        h.bytes(&g.data).u64(g.zeroed).u64(g.align_log2 as u64).u64(g.writable as u64).str(if g.writable { &g.name } else { "" });
        for (o, s, a) in &g.relocs {
            h.u32(*o).u64(*a as u64);
            match s {
                Sym::Func(f) => h.u64(1 << 32 | f.0 as u64),
                Sym::Global(g) => h.u64(g.0 as u64),
            };
        }
        let key = h.finish();
        let mut t = self.globals.lock().unwrap();
        if let Some(id) = t.by_content.get(&key) {
            return *id;
        }
        let id = GlobalId(t.list.len() as u32);
        t.list.push(g);
        t.by_content.insert(key, id);
        id
    }
    pub fn global_snapshot(&self) -> Vec<Global> {
        self.globals.lock().unwrap().list.clone()
    }
    pub fn global_word(&self, g: GlobalId, off: usize, len: usize) -> Option<Word> {
        let t = self.globals.lock().unwrap();
        let g = t.list.get(g.0 as usize)?;
        if g.writable {
            return None;
        }
        let k = g.relocs.partition_point(|r| (r.0 as usize) + 8 <= off);
        if let Some(r) = g.relocs.get(k)
            && (r.0 as usize) < off + len
        {
            return (r.0 as usize == off && len == 8).then_some(Word::Symbol(r.1, r.2));
        }
        let mut w = [0; 8];
        w[..len].copy_from_slice(g.data.get(off..off + len)?);
        Some(Word::Bytes(u64::from_le_bytes(w)))
    }
    pub fn reserve_global(&self) -> GlobalId {
        let mut t = self.globals.lock().unwrap();
        t.list.push(Global { writable: true, ..Global::default() });
        GlobalId(t.list.len() as u32 - 1)
    }
    pub fn fill_global(&self, id: GlobalId, g: Global) {
        self.globals.lock().unwrap().list[id.0 as usize] = g;
    }
    pub fn stack_need(&self, f: FuncId) -> GlobalId {
        let mut needs = self.stack_needs.lock().unwrap();
        if let Some(n) = needs.iter().find(|n| n.0 == f) {
            return n.1;
        }
        let g = self.reserve_global();
        self.fill_global(g, Global { data: vec![0; 8], align_log2: 3, writable: true, ..Global::default() });
        needs.push((f, g));
        g
    }
    pub fn bytes_global(&self, b: &[u8]) -> GlobalId {
        self.global(Global { name: String::new(), data: b.to_vec(), ..Global::default() })
    }

    pub fn cached_const(&self, k: ConstKey) -> Option<Option<GlobalId>> {
        self.consts.lock().unwrap().get(&k).copied()
    }
    pub fn store_const(&self, k: ConstKey, v: Option<GlobalId>) -> Option<GlobalId> {
        *self.consts.lock().unwrap().entry(k).or_insert(v)
    }

    pub fn inst(&self, key: InstKey) -> (FuncId, &'static FnAbi) {
        let shard = &self.insts[(key.def.0 as usize ^ key.args.len()) % SHARDS];
        let known = shard.lock().unwrap().get(&key).copied();
        if let Some(id) = known {
            return (id, self.inst_of(id).abi);
        }
        let abi: &'static FnAbi = Box::leak(Box::new(abi::of(self, key)));
        let mut s = shard.lock().unwrap();
        if let Some(id) = s.get(&key) {
            return (*id, self.inst_of(*id).abi);
        }
        let id = {
            let mut t = self.table.write().unwrap();
            t.push(Box::leak(Box::new(Inst { key, abi })));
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
        self.queue.push(id);
        (id, abi)
    }
    pub fn inst_of(&self, id: FuncId) -> &'static Inst {
        self.table.read().unwrap()[id.0 as usize]
    }
    pub fn inst_count(&self) -> usize {
        self.table.read().unwrap().len()
    }
    pub fn info(&self, d: DefId) -> &crate::scan::Info {
        self.shared.infos[d.0 as usize].get_or_init(|| crate::scan::scan(self.p, self.bodies, d))
    }

    pub fn layout(&self, ty: Ty) -> Lay {
        let shard = &self.shared.layouts[ty.0 as usize % SHARDS];
        if let Some(l) = shard.lock().unwrap().get(&ty) {
            return l;
        }
        let l: Lay = Box::leak(Box::new(self.compute_layout(ty)));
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
        self.machines.lock().unwrap().entry(ty).or_insert_with(|| Arc::new(m)).clone()
    }
    pub fn lacks_handlers(&self, d: DefId, args: Tys) -> bool {
        args.len() < self.generic_count(d) + self.needs(d, args).len()
    }
    pub fn known_machine(&self, ty: Ty) -> Option<Arc<crate::machine::Machine>> {
        self.machines.lock().unwrap().get(&ty).cloned()
    }
    pub fn machine(&self, ty: Ty) -> Arc<crate::machine::Machine> {
        self.layout(ty);
        self.known_machine(ty).unwrap_or_else(|| self.keep_machine(ty, crate::machine::build(self, ty)))
    }
    pub fn tests(&self) -> Vec<DefId> {
        self.p.tests.iter().copied().filter(|t| self.bodies.body(*t).is_some()).collect()
    }
    pub fn place_of(&self, span: Span) -> String {
        self.sources.loc(span.lo).map_or(String::new(), |l| format!("{}:{}", l.file.path.display(), l.line))
    }
    pub fn item_type(&self, d: DefId, args: Tys) -> Ty {
        self.mono(self.p.sig(d).generator.unwrap(), args)
    }
    pub fn next_result(&self, d: DefId, args: Tys) -> Ty {
        self.option_of(self.item_type(d, args))
    }

    fn compute_layout(&self, ty: Ty) -> Layout {
        let pointer = |niche| scalar(ty, Type::PTR, niche);
        match ty.kind() {
            TyKind::Bool => scalar(ty, Type::B1, Some((2, 1, 254))),
            TyKind::Char => scalar(ty, Type::I32, Some((0x11_0000, 1, 1 << 20))),
            TyKind::Int(i) => scalar(ty, Type::int_of_bytes(i.bits() / 8), None),
            TyKind::Float(FloatTy::F32) => scalar(ty, Type::F32, None),
            TyKind::Float(FloatTy::F64) => scalar(ty, Type::F64, None),
            TyKind::Str | TyKind::Slice(_) => fat(ty),
            TyKind::MutRef(t) if matches!(t.kind(), TyKind::Slice(_)) => fat(ty),
            TyKind::MutRef(_) => pointer(NONNULL),
            TyKind::Ptr(_) => pointer(RAW),
            TyKind::View(t) => {
                let l = self.layout(t);
                if !l.ssa {
                    return pointer(NONNULL);
                }
                Layout { ty, size: l.size, align: l.align, ssa: true, dead: l.dead, comps: l.comps.clone(), niche: l.niche, kind: l.kind.clone() }
            }
            TyKind::Never => empty(ty, true),
            TyKind::Array(t, n) => array(ty, self.layout(t), n.as_const().unwrap_or(0) as u64),
            TyKind::Simd(t, n) => {
                let e = self.layout(t);
                let lanes = n.as_const().unwrap_or(1) as u32;
                let s = if e.comps[0].ty == Type::B1 { Type::I8 } else { e.comps[0].ty };
                let mut l = scalar(ty, s.vec(lanes), None);
                l.niche = None;
                l
            }
            TyKind::Tuple(ts) => structure(ty, &ts.iter().map(|t| self.layout(*t)).collect::<Vec<_>>()),
            TyKind::Adt(d, args) => {
                let a = &self.p.adts[&d];
                let vs: Vec<Vec<Lay>> = a.variants.iter().map(|v| v.fields.iter().map(|f| self.layout(self.mono(f.ty, args))).collect()).collect();
                if a.is_enum { enumeration(ty, &vs, Tagging::Any) } else { structure(ty, &vs[0]) }
            }
            TyKind::Fn(_) => code_and_env(ty),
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
                structure(ty, &fields.iter().map(|t| self.layout(*t)).collect::<Vec<_>>())
            }
            TyKind::Opaque(..) => crate::machine::frame_layout(self, ty),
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
        let c = &self.bodies.body(d).unwrap().closures[ClosureId(id)];
        let n = self.generic_count(d);
        let mut out: Vec<Ty> = c.captures.iter().map(|c| self.capture_type(c, args)).collect();
        out.extend(args[n..].iter().map(|h| if self.layout(*h).zero() { Ty::UNIT } else { Ty::mut_ref(*h) }));
        out
    }
    fn capture_type(&self, c: &Capture, args: Tys) -> Ty {
        self.held_type(c.mode, self.mono(c.ty, args))
    }
    pub fn held_type(&self, mode: Mode, t: Ty) -> Ty {
        match mode {
            Mode::Move => t,
            Mode::Mut => Ty::mut_ref(t),
            Mode::Read if self.layout(t).ssa => t,
            Mode::Read => Ty::mut_ref(t),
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
        const OPEN: u8 = flags::PARAM | flags::ASSOC | flags::OPAQUE | flags::CLOSURE;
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
                assert!(!r.has(flags::ASSOC), "cannot resolve {}", self.p.ty_str(n));
                self.mono_with(r, args, fill)
            }
            TyKind::Opaque(d, a) => {
                let a = self.mono_list_with(a, args, fill);
                let open = a.len() == self.generic_count(d) && !self.needs(d, a).is_empty();
                let a = if open { fill(d, a).unwrap_or(a) } else { a };
                match self.bodies.hidden(d) {
                    Some(h) => self.mono_inside(d, h, a),
                    None => Ty::new(TyKind::Opaque(d, a)),
                }
            }
            TyKind::Closure(d, id, a) if d.is_some() => {
                let n = self.generic_count(d);
                let full = self.mono_list_with(a, args, fill);
                if a.len() > n {
                    return Ty::new(TyKind::Closure(d, id, full));
                }
                let handlers = self.closure_handlers(d, id, args);
                if handlers.is_empty() {
                    return Ty::new(TyKind::Closure(d, id, full));
                }
                let mut v = full.to_vec();
                v.extend(handlers);
                Ty::new(TyKind::Closure(d, id, intern_tys(&v)))
            }
            _ => t.map(&mut |t| self.mono_with(t, args, fill)),
        }
    }
    pub fn mono_list(&self, ts: Tys, args: Tys) -> Tys {
        self.mono_list_with(ts, args, &|_, _| None)
    }
    pub fn mono_list_with(&self, ts: Tys, args: Tys, fill: &Fill) -> Tys {
        if ts.iter().all(|t| !t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE | flags::CLOSURE)) {
            return ts;
        }
        intern_tys(&ts.iter().map(|t| self.mono_with(*t, args, fill)).collect::<Vec<_>>())
    }
    fn closure_handlers(&self, d: DefId, id: u32, args: Tys) -> Vec<Ty> {
        let info = self.info(d);
        let n = self.generic_count(d);
        info.closure_env[id as usize]
            .iter()
            .map(|(service, src)| match src {
                crate::scan::EnvSource::Local(provides) => {
                    let mut env: Vec<(Ty, Ty)> = self.needs(d, args).into_iter().zip(args[n..].iter().copied()).collect();
                    for (s, h) in provides {
                        let s = self.mono(*s, args);
                        let h = self.mono(*h, args);
                        let t = self.handler_type(s, h, &|need| env.iter().rev().find(|e| e.0 == need).map(|e| e.1));
                        env.push((s, t));
                    }
                    let want = self.mono(*service, args);
                    env.iter().rev().find(|e| e.0 == want).map(|e| e.1).unwrap_or_else(|| panic!("no handler for {} in a closure", self.p.ty_str(want)))
                }
                crate::scan::EnvSource::Need(k) => args[n + *k as usize],
            })
            .collect()
    }

    pub fn handler_needs(&self, service: Ty, h: Ty) -> Vec<Ty> {
        let Some((im, iargs)) = resolve::find_handler(self.p, service, h) else {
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
        if let Some((m, a)) = self.release_method(h) {
            add(m, a, &[]);
        }
        out
    }
    pub fn needs_of_caller(&self, service: Ty, method: DefId) -> Vec<Ty> {
        let TyKind::Service(d, args) = service.kind() else { unreachable!() };
        let declared = self.p.services[&d].methods.iter().find(|m| m.0 == self.p.defs[method].name);
        declared.map_or(vec![], |m| self.p.sig(m.1).needs.iter().map(|n| self.mono(*n, args)).collect())
    }
    pub fn needs(&self, d: DefId, args: Tys) -> Vec<Ty> {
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
    pub fn release_method(&self, h: Ty) -> Option<(DefId, Tys)> {
        if self.lang.release.is_none() {
            return None;
        }
        let (im, args) = resolve::find_impl(self.p, self.lang.release, h, &[])?;
        Some((*self.p.impls[&im].methods.get(&Symbol::intern("release"))?, args))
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
        let Some((im, _)) = resolve::find_handler(self.p, service, *handler) else { return false };
        self.p.impls[&im].methods.values().any(|m| self.p.fns.get(m).is_some_and(|s| s.has_self && s.params[0].mode == Mode::Mut))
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

    pub fn name_of(&self, k: &InstKey) -> String {
        let mut s = if k.def.is_some() { self.p.path(k.def) } else { String::new() };
        let n = if k.def.is_some() { self.generic_count(k.def) } else { 0 };
        if k.args.len() > 0 && n > 0 {
            s += &format!("<{}>", k.args[..n.min(k.args.len())].iter().map(|t| self.p.ty_str(*t)).collect::<Vec<_>>().join(", "));
        }
        match k.part {
            Part::Fn => {}
            Part::Closure(i) => s += &format!(".closure{i}"),
            Part::OwnedCode(i) => s += &format!(".callback{i}"),
            Part::ItemCode => s += ".callback",
            Part::Next => s += ".next",
            Part::Entry => s = "start".into(),
            Part::TestEntry => s = "start_tests".into(),
            Part::TestTable => s = "run_test".into(),
            Part::ConstEval(i) => s += &format!(".const{i}"),
        }
        s.chars().map(|c| if c.is_whitespace() { '_' } else { c }).collect()
    }
}

fn endless(args: Tys) -> bool {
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
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) | TyKind::Adt(_, ts) | TyKind::Closure(_, _, ts) | TyKind::Opaque(_, ts) | TyKind::Service(_, ts) => ts.iter().copied().for_each(part),
            TyKind::Fn(f) => f.params.iter().map(|p| p.1).chain([f.ret]).chain(f.fails.iter().copied()).for_each(part),
            _ => {}
        }
        over
    }
    let mut left = SIZE;
    args.iter().any(|t| walk(*t, DEPTH, &mut left))
}

impl Queue {
    pub fn push(&self, f: FuncId) {
        if self.stopped.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        let mut g = self.items.lock().unwrap();
        g.0.push(f);
        drop(g);
        self.wake.notify_one();
    }
    pub fn stop(&self) {
        self.stopped.store(true, std::sync::atomic::Ordering::Relaxed);
        self.items.lock().unwrap().0.clear();
    }
    pub fn run(&self, mut work: impl FnMut(FuncId)) {
        let mut g = self.items.lock().unwrap();
        loop {
            if let Some(f) = g.0.pop() {
                g.1 += 1;
                drop(g);
                work(f);
                g = self.items.lock().unwrap();
                g.1 -= 1;
                if g.1 == 0 && g.0.is_empty() {
                    self.wake.notify_all();
                }
            } else if g.1 == 0 {
                self.wake.notify_all();
                return;
            } else {
                g = self.wake.wait(g).unwrap();
            }
        }
    }
}
