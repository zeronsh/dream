use std::cell::Cell;
use std::cell::RefCell;
use crate::abi::{FnAbi, Word as Whole};
use crate::cx::{Cx, Word};
use crate::layout::*;
use crate::scan::{Info, Until};
use crate::ssa::*;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::*;
use dream_thir::reads::{Told, replay};
use dream_thir::{Body, ClosureId, DefId, ExprId, ExprKind, LocalId, LoopId, Mode, PatId, Ty, TyKind, Tys, flags};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Base {
    Slot(Slot),
    Ptr(Value),
    Global(GlobalId),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Addr {
    pub base: Base,
    pub off: i32,
    pub temp: bool,
    pub header: bool,
    pub refilled: bool,
    pub loose: bool,
    pub alias: AliasId,
}
impl Addr {
    pub fn ptr(v: Value) -> Addr {
        Addr { base: Base::Ptr(v), off: 0, temp: false, header: false, refilled: false, loose: false, alias: AliasId::NONE }
    }
    pub fn slot(s: Slot) -> Addr {
        Addr { base: Base::Slot(s), off: 0, temp: true, header: false, refilled: false, loose: false, alias: AliasId::NONE }
    }
    pub fn global(g: GlobalId) -> Addr {
        Addr { base: Base::Global(g), off: 0, temp: false, header: false, refilled: false, loose: false, alias: AliasId::NONE }
    }
    pub fn add(self, off: u32) -> Addr {
        Addr { off: self.off + off as i32, ..self }
    }
    pub fn kept(self) -> Addr {
        Addr { temp: false, ..self }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Piece {
    pub var: Var,
    pub shift: u8,
    pub ty: Type,
}

#[derive(Clone, Copy, Debug)]
pub enum Place {
    Val(Vals),
    Mem(Addr),
    Vars(Var),
    Packed(u32, u32),
    Known(u32),
}

impl Place {
    pub fn is_refilled(self) -> bool {
        matches!(self, Place::Mem(a) if a.refilled)
    }
    pub fn is_constant(self) -> bool {
        matches!(self, Place::Mem(Addr { base: Base::Global(_), .. }))
    }
}

#[derive(Clone)]
pub enum Binds {
    All(Vec<Option<Bind>>),
    Some(FxHashMap<LocalId, Bind>),
}
impl Binds {
    pub fn of_whole(locals: usize) -> Binds {
        Binds::All(vec![None; locals])
    }
    pub fn of_part(locals: usize) -> Binds {
        if locals <= FEW_LOCALS { Self::of_whole(locals) } else { Binds::Some(FxHashMap::default()) }
    }
    #[inline]
    pub fn get(&self, l: LocalId) -> Option<&Bind> {
        match self {
            Binds::All(v) => v[l.0 as usize].as_ref(),
            Binds::Some(m) => m.get(&l),
        }
    }
    pub fn first(&self, is: impl Fn(&Bind) -> bool) -> Option<LocalId> {
        match self {
            Binds::All(v) => v.iter().position(|b| b.as_ref().is_some_and(&is)).map(|i| LocalId(i as u32)),
            Binds::Some(m) => m.iter().filter(|(_, b)| is(b)).map(|(l, _)| *l).min_by_key(|l| l.0),
        }
    }
    #[inline]
    pub fn set(&mut self, l: LocalId, b: Bind) {
        match self {
            Binds::All(v) => v[l.0 as usize] = Some(b),
            Binds::Some(m) => {
                m.insert(l, b);
            }
        }
    }
}
const FEW_LOCALS: usize = 64;

#[derive(Clone, Copy, Debug)]
pub struct Bind {
    pub place: Place,
    pub lay: Lay,
}

#[derive(Clone, Debug)]
pub enum Known {
    Closure { frame: usize, id: ClosureId, env: u32, ty: Ty },
    Iter { def: DefId, args: Tys, params: Vec<(Bind, Mode)>, env: u32, ours: Option<(usize, u32)>, lent: Option<EnvNode>, near: Option<EnvNode>, arena: Option<EnvNode>, made_at: Span },
}

#[derive(Clone, Copy, Debug)]
pub struct EnvNode {
    pub service: Ty,
    pub ty: Ty,
    pub addr: Option<Addr>,
    pub parent: u32,
    pub by: Provider,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Provider {
    Caller,
    Turn,
    Handler(LocalId),
    Other,
}

#[derive(Clone)]
pub struct Frame<'a> {
    pub def: DefId,
    pub body: &'a Body,
    pub info: &'a Info,
    pub args: Tys,
    pub is_lent: bool,
    pub out_of_reach: Option<Ty>,
    pub holds_iterators: bool,
    pub binds: Binds,
    pub mono: FxHashMap<Ty, Ty>,
    pub mono_below: FxHashMap<(Ty, u32), Ty>,
    pub held: RefCell<FxHashMap<(DefId, Tys), Vec<(u32, Tys)>>>,
    pub nameless: RefCell<FxHashMap<ExprId, bool>>,
    pub env: u32,
    pub ret: usize,
    pub fail: usize,
    pub out: usize,
    pub proven: bool,
    pub facts: std::cell::OnceCell<&'a [u8]>,
    pub frees_by_itself: std::cell::OnceCell<bool>,
    pub states: bool,
    pub beyond: Option<JoinId>,
    pub site: dream_base::Span,
    pub yields: Option<YieldTo>,
    pub given: Option<Var>,
    pub visit: u32,
    pub kept: u32,
    pub homes: Option<crate::homes::Kept>,
    pub alive: FxHashMap<LocalId, Var>,
    pub parts: Vec<Kept>,
    pub names: Vec<crate::names::Name>,
    pub awaited: Vec<LocalId>,
    pub rests: Vec<Rest>,
    pub closures_bound: FxHashMap<LocalId, u32>,
    pub closures_made: FxHashMap<ClosureId, u32>,
    pub ends: Vec<crate::parts::End>,
}

#[derive(Clone, Copy, Debug)]
pub struct Rest {
    pub local: LocalId,
    pub is_left: Var,
    pub at: Addr,
    pub lay: Lay,
    pub before: Var,
    pub named: Var,
    pub env: u32,
}

#[derive(Clone, Debug)]
pub struct Kept {
    pub local: LocalId,
    pub path: Vec<u32>,
    pub alive: Var,
}

#[derive(Clone, Copy, Debug)]
pub struct Visit {
    pub frame: usize,
    pub from: u32,
    pub at: dream_base::Span,
    pub callback: bool,
    pub ret: usize,
    pub mark: crate::homes::Mark,
}

#[derive(Clone, Copy, Debug)]
pub enum YieldTo {
    Body { frame: usize, env: u32, id: LoopId, pat: PatId, body: ExprId, cost: u32, ours: bool, of: Option<u32> },
    Collect { items: Addr, stride: u32, count: Var, want: u32, room: u32, scope: usize },
    State,
}

#[derive(Clone, Copy, Debug)]
pub struct Loose {
    pub frame: usize,
    pub env: u32,
    pub depth: usize,
    pub until: Until,
    pub action: Action,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Exit {
    Break(usize),
    Continue(usize),
    Return(usize),
    Fail(usize),
    Jump(usize, u32),
}
impl Exit {
    fn target(self) -> usize {
        let (Exit::Break(t) | Exit::Continue(t) | Exit::Return(t) | Exit::Fail(t) | Exit::Jump(t, _)) = self;
        t
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Action {
    Expr(ExprId),
    Release { ty: Ty, addr: Addr },
    Drop(LocalId),
    GiveBack(Bind),
    Dispose(Bind),
    EndIfMade { made: Var, value: Bind },
    EndBoxIfMade { made: Var, value: Bind, of: Ty, is_empty: bool },
    TellIfMade { made: Var, of: LocalId, ty: Ty },
    EndLeftOf { of: LocalId, made: Var },
    DisposeUnlessBegun { mark: Bind, closure: Bind },
    DisposeRest { list: Bind, from: Var },
    DisposeTaken { by: ClosureId },
    DisposeCaptured(Bind),
    DisposeHeld(Bind),
    DisposeSeen(Bind),
    TellKept { e: ExprId, ty: Ty },
    Close { ty: Ty, addr: Addr },
    EndState { frame: Value, size: u64, align: u32 },
    TakeBack { from: crate::turns::Stand, when: crate::turns::When, fails: bool },
    EndTurn { at: Value, own: Addr, ty: Ty },
}

#[derive(Clone, Copy)]
pub struct MadeInBranch {
    pub frame: usize,
    pub e: ExprId,
    pub made: Var,
    pub value: Bind,
    pub changes: bool,
}

pub enum Scope {
    Body { join: Option<JoinId>, dst: Option<Addr>, lay: Lay },
    Loop { frame: usize, id: LoopId, brk: Option<JoinId>, cont: Option<JoinId>, dst: Option<Addr>, lay: Lay },
    Catch { join: JoinId, set: Ty, lay: Lay, dst: Option<Addr>, next: usize },
    Defer { frame: usize, env: u32, action: Action, base: BaseMark, exits: Vec<(Exit, JoinId)> },
    Scratch { start: Value, apart: Option<Addr> },
}

pub struct Writeback {
    pub from: Addr,
    pub to: Place,
    pub lay: Lay,
}

const LAYS_AT_ONCE: usize = 128;

#[derive(Default)]
pub struct Cache {
    lays: Vec<Option<Box<[Option<Lay>; LAYS_AT_ONCE]>>>,
    lawful: FxHashMap<(DefId, Tys), Told<bool>>,
}
impl Cache {
    #[inline]
    fn lay(&self, t: Ty) -> Option<Lay> {
        let (part, at) = (t.0 as usize / LAYS_AT_ONCE, t.0 as usize % LAYS_AT_ONCE);
        self.lays.get(part)?.as_ref()?[at]
    }
    fn set_lay(&mut self, t: Ty, l: Lay) {
        let (part, at) = (t.0 as usize / LAYS_AT_ONCE, t.0 as usize % LAYS_AT_ONCE);
        if self.lays.len() <= part {
            self.lays.resize_with(part + 1, || None);
        }
        self.lays[part].get_or_insert_with(|| Box::new([None; LAYS_AT_ONCE]))[at] = Some(l);
    }
}

#[derive(Clone, Copy, Default)]
pub struct AllocOfEnv {
    pub record: Option<Ty>,
    pub takes_back: bool,
    pub is_of_std: bool,
    pub an_outer_one_takes_back: bool,
    pub is_the_callers: bool,
}

pub struct Fx<'a, 'c> {
    pub cx: &'c Cx<'a>,
    pub b: Ssa,
    pub cache: &'c mut Cache,
    pub frames: Vec<Frame<'a>>,
    pub fr: usize,
    pub scopes: Vec<Scope>,
    pub known: Vec<Known>,
    pub envs: Vec<EnvNode>,
    pub alloc_of_env: Cell<(u32, AllocOfEnv)>,
    pub may_tell_leaks: bool,
    pub pieces: Vec<Piece>,
    pub abi: &'static FnAbi,
    pub outs: Vec<Bind>,
    pub whole: Option<Addr>,
    pub jumps: Vec<dream_ir::Callee>,
    pub jumping: bool,
    pub in_turns: Vec<(usize, ExprId, DefId, u32)>,
    pub lending: bool,
    pub lent_to_a_generator: Option<EnvNode>,
    pub near_a_generator: Option<EnvNode>,
    pub arena_of_a_generator: Option<EnvNode>,
    pub lent: Vec<(usize, ExprId)>,
    pub cleared: FxHashSet<(usize, ExprId)>,
    pub taken_late: Vec<(usize, ClosureId)>,
    pub handed_by: Option<ExprId>,
    pub texts: Vec<(usize, ExprId)>,
    pub takes_apart: Option<(usize, ExprId)>,
    pub is_apart: bool,
    pub laid: Option<ExprId>,
    pub ending: bool,
    pub jumped: (ExprId, usize),
    pub errors: u32,
    pub splices: u32,
    pub splices_in_small: u32,
    pub depth_in_small: u32,
    pub unrolled: u32,
    pub spliced: FxHashSet<(DefId, Tys)>,
    pub small_splices: u32,
    pub small_depth: u32,
    pub placed_depth: u32,
    pub active: Vec<DefId>,
    pub sigs: Vec<Sig>,
    pub raw_views: FxHashMap<DefId, Vec<LocalId>>,
    pub replaced_as_a_whole: Option<(usize, ExprId)>,
    pub writebacks: Vec<Writeback>,
    pub loose: Vec<Loose>,
    pub made_in_branches: Vec<MadeInBranch>,
    pub run_elsewhere: Vec<(DefId, ClosureId)>,
    pub lent_as_nothing: Option<FxHashSet<u32>>,
    pub ending_what_a_closure_took: Option<usize>,
    pub keeps_next_ways: bool,
    pub ignores_errors: bool,
    pub suspends: crate::machine::Suspends,
    pub apart: u16,
    pub in_memory: bool,
    pub frame_moves: bool,
    pub starts_over: bool,
    pub ends_program: bool,
    pub enters_the_program: bool,
    pub keeps_homes: bool,
    pub found: Vec<crate::homes::Home>,
    pub visits: Vec<Visit>,
    pub domains: u32,
    pub places: FxHashMap<(AliasId, u32, Option<crate::names::Inside>), AliasId>,
}

pub const NO_ENV: u32 = u32::MAX;

impl<'a, 'c> Fx<'a, 'c>
where
    'c: 'a,
{
    pub fn new(cx: &'c Cx<'a>, cache: &'c mut Cache, abi: &'static FnAbi) -> Self {
        Fx {
            may_tell_leaks: cx.may_tell_leaks(),
            cx,
            b: Ssa::new(abi.sig.clone(), abi.attrs).widening_words(cx.opts.widens_words),
            cache,
            frames: vec![],
            fr: 0,
            scopes: vec![],
            known: vec![],
            envs: vec![],
            alloc_of_env: Cell::new((NO_ENV, AllocOfEnv::default())),
            pieces: vec![],
            abi,
            outs: vec![],
            whole: None,
            jumps: vec![],
            jumping: false,
            in_turns: vec![],
            lending: false,
            lent_to_a_generator: None,
            near_a_generator: None,
            arena_of_a_generator: None,
            lent: vec![],
            cleared: FxHashSet::default(),
            taken_late: vec![],
            handed_by: None,
            texts: vec![],
            takes_apart: None,
            is_apart: false,
            laid: None,
            ending: false,
            jumped: (ExprId::NONE, 0),
            errors: 0,
            splices: 0,
            splices_in_small: 0,
            depth_in_small: 0,
            unrolled: 0,
            spliced: Default::default(),
            small_splices: 0,
            small_depth: 0,
            placed_depth: 0,
            active: vec![],
            sigs: vec![],
            raw_views: FxHashMap::default(),
            replaced_as_a_whole: None,
            writebacks: vec![],
            loose: vec![],
            made_in_branches: vec![],
            run_elsewhere: vec![],
            lent_as_nothing: None,
            ending_what_a_closure_took: None,
            keeps_next_ways: false,
            ignores_errors: false,
            suspends: Default::default(),
            keeps_homes: cx.opts.homes,
            found: vec![],
            visits: vec![],
            domains: 0,
            places: FxHashMap::default(),
            apart: if abi.sig.params.iter().any(|p| p.has(Param::CTX)) { Mem::APART } else { 0 },
            in_memory: false,
            frame_moves: false,
            starts_over: false,
            ends_program: false,
            enters_the_program: false,
        }
    }

    pub fn unsupported(&mut self, what: &str) {
        let span = self.b.span;
        self.errors += 1;
        self.cx.error("E0900", span, format!("{what} is not part of this compiler yet"));
        self.b.trap(TrapCode::Unreachable);
    }

    pub fn start_over_in_memory(&mut self) {
        assert!(!self.in_memory, "a variable in memory has an address");
        self.starts_over = true;
        self.b.trap(TrapCode::Unreachable);
    }

    fn too_large(&mut self, l: Lay) {
        let t = self.cx.p.ty_str(l.ty);
        if l.endless {
            self.errors += 1;
            self.cx.error("E0222", self.b.span, format!("`{t}` holds an array of more than {MOST_ELEMENTS} elements"));
            return self.b.trap(TrapCode::Unreachable);
        }
        self.unsupported(&format!("`{t}`, a type of 2 GiB or more,"));
    }
    pub fn wrong_vector(&mut self, what: &str) {
        let span = self.b.span;
        self.errors += 1;
        self.cx.error("E0906", span, what.to_string());
        self.b.trap(TrapCode::Unreachable);
    }
    pub fn unsupported_vector(&mut self, l: Lay) {
        if matches!(l.ty.kind(), TyKind::Simd(t, _) if crate::half::is_half(t)) {
            return self.wrong_vector("there are no vectors of `f16`: read them into a vector of `f32`, or write a loop over `[f16]`");
        }
        let span = self.b.span;
        self.errors += 1;
        self.cx.error("E0906", span, format!("there is no vector `{}`: a vector has 2, 4, 8, 16, 32 or 64 numbers and at most {WIDEST_VECTOR} bytes", self.cx.p.ty_str(l.ty)));
        self.b.trap(TrapCode::Unreachable);
    }

    pub fn go(&mut self, frame: usize) {
        self.fr = frame;
        self.b.site = self.frames[frame].visit;
    }
    pub fn enter(&mut self, s: dream_base::Span) -> dream_base::Span {
        let s = self.cx.placed(s);
        let site = self.frames[self.fr].site;
        std::mem::replace(&mut self.b.span, if site.is_none() { s } else { site })
    }
    pub fn body(&self) -> &'a Body {
        self.frames[self.fr].body
    }
    pub fn kind(&self, e: ExprId) -> ExprKind {
        self.body().exprs[e].kind
    }
    pub fn fact(&self, e: ExprId, f: u8) -> bool {
        let frame = &self.frames[self.fr];
        frame.proven && dream_thir::holds(frame.facts.get_or_init(|| self.cx.bodies.facts(frame.def)), e, f)
    }
    pub fn guard(&mut self, e: ExprId, f: u8, code: TrapCode) -> Option<TrapCode> {
        match self.fact(e, f) {
            false => {
                self.reach(e.0, crate::Event::Checked(f));
                Some(code)
            }
            true => self.cx.opts.check_facts.then_some(TrapCode::Unreachable),
        }
    }
    #[inline]
    pub fn mono(&mut self, t: Ty) -> Ty {
        if t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE | flags::CLOSURE) { self.mono_of(t) } else { t }
    }
    fn mono_of(&mut self, t: Ty) -> Ty {
        if let Some(m) = self.frames[self.fr].mono.get(&t) {
            return *m;
        }
        let here = self.frames[self.fr].env;
        if let Some(m) = self.frames[self.fr].mono_below.get(&(t, here)) {
            return *m;
        }
        let (is_whole, is_kept) = (std::cell::Cell::new(true), std::cell::Cell::new(true));
        let m = self.cx.mono_with(t, self.frames[self.fr].args, &|d, a| {
            is_whole.set(false);
            is_kept.set(is_kept.get() && self.kept_iterator(d, a).is_some());
            self.held_iterator(d, a)
        });
        if is_whole.get() {
            self.frames[self.fr].mono.insert(t, m);
        } else if is_kept.get() {
            self.frames[self.fr].mono_below.insert((t, here), m);
        }
        m
    }
    pub fn mono_list(&mut self, ts: Tys) -> Tys {
        self.cx.mono_list_with(ts, self.frames[self.fr].args, &|d, a| self.held_iterator(d, a))
    }
    fn kept_iterator(&self, d: DefId, generics: Tys) -> Option<Tys> {
        let held = self.frames[self.fr].held.borrow();
        let kept = held.get(&(d, generics))?;
        let mut env = self.frames[self.fr].env;
        loop {
            if let Some(k) = kept.iter().find(|k| k.0 == env) {
                return Some(k.1);
            }
            if env == NO_ENV {
                return None;
            }
            env = self.envs[env as usize].parent;
        }
    }
    fn held_iterator(&self, d: DefId, generics: Tys) -> Option<Tys> {
        if let Some(full) = self.kept_iterator(d, generics) {
            return Some(full);
        }
        let more: Option<Vec<Ty>> = self.cx.needs_of_iterator(d, generics).iter().map(|s| self.env_look(*s).map(|n| n.ty)).collect();
        Some(dream_thir::intern_tys(&[generics, &more?].concat()))
    }
    fn keep_iterators_of(&self, t: Ty) {
        if !t.has(flags::OPAQUE | flags::CLOSURE) {
            return;
        }
        let f = &self.frames[self.fr];
        self.cx.mono_with(t, f.args, &|d, a| {
            let full = self.held_iterator(d, a)?;
            if self.kept_iterator(d, a).is_none() {
                f.held.borrow_mut().entry((d, a)).or_default().push((f.env, full));
            }
            Some(full)
        });
    }
    pub fn is_made_as(&self, p: Place, l: Lay) -> bool {
        let Place::Known(k) = p else { return true };
        match &self.known[k as usize] {
            Known::Iter { def, args, .. } => l.ty == Ty::new(TyKind::Opaque(*def, self.cx.args_when_kept(*def, *args))),
            Known::Closure { .. } => true,
        }
    }
    pub fn same_iterator(&mut self, made: Ty, l: Lay, made_at: Span) {
        if matches!(l.ty.kind(), TyKind::Opaque(..) | TyKind::Closure(..)) && l.ty != made && !self.b.dead() {
            self.cx.parted.store(true, std::sync::atomic::Ordering::Relaxed);
            let what = "keeping iterators of one function as values under different handlers is not part of this compiler yet";
            let here = self.b.span;
            let at = if here.lo <= made_at.lo && made_at.hi <= here.hi { made_at } else { here };
            self.errors += 1;
            self.cx.diags.lock().unwrap().push(dream_base::Diag::error("E0900", at, what).note("one place holds iterators of one handler: loop over each of them where it is made, or collect their items into a `Vec`"));
            self.b.trap(TrapCode::Unreachable);
        }
    }
    pub fn lay(&mut self, t: Ty) -> Lay {
        if let Some(l) = self.cache.lay(t) {
            replay(&l.reads);
            if l.size == TOO_LARGE {
                self.b.trap(TrapCode::Unreachable);
            }
            return l;
        }
        let l = if matches!(t.kind(), TyKind::Opaque(..)) { self.cx.unsized_layout(t) } else { self.cx.layout(t) };
        self.cache.set_lay(t, l);
        if l.size == TOO_LARGE {
            self.too_large(l);
        }
        l
    }
    pub fn facts_hold(&mut self, d: DefId, args: Tys) -> bool {
        if args.is_empty() {
            return self.cx.facts_hold(d, args);
        }
        *self.cache.lawful.entry((d, args)).or_insert_with(|| Told::by(|| self.cx.facts_hold(d, args))).tell()
    }
    pub fn type_of(&mut self, e: ExprId) -> Ty {
        let t = self.body().exprs[e].ty;
        let t = self.mono(t);
        if self.ends_here(e) { Ty::new(TyKind::View(t)) } else { t }
    }
    pub fn lay_of(&mut self, e: ExprId) -> Lay {
        let t = self.type_of(e);
        self.lay(t)
    }

    pub fn solid(&mut self, l: Lay) -> Lay {
        if !l.lazy() {
            return l;
        }
        let l = self.cx.layout(l.ty);
        if l.size == TOO_LARGE {
            self.too_large(l);
        }
        l
    }
    pub fn solid_lay(&mut self, t: Ty) -> Lay {
        let l = self.lay(t);
        self.solid(l)
    }
    pub fn temp(&mut self, l: Lay) -> Addr {
        let l = self.solid(l);
        if l.size == TOO_LARGE {
            return Addr::ptr(Value::NONE);
        }
        Addr::slot(self.b.slot(l.size, l.align))
    }
    pub fn base_of(&mut self, a: Addr) -> (Value, i32) {
        match a.base {
            Base::Slot(s) => (self.b.slot_addr(s, 0), a.off),
            Base::Ptr(v) => (v, a.off),
            Base::Global(g) => (self.b.ins(Inst::GlobalAddr(g, a.off)), 0),
        }
    }
    pub fn pointer(&mut self, a: Addr) -> Value {
        if a.loose && !self.b.dead() {
            let span = self.b.span;
            self.errors += 1;
            self.cx.error("E0721", span, "a field of a `@packed` struct may lie at any address, and what is done here needs one that is aligned: copy it into a variable, and back if it changes".to_string());
        }
        self.start_of(a)
    }
    fn start_of(&mut self, a: Addr) -> Value {
        match a.base {
            Base::Slot(s) => self.b.slot_addr(s, a.off),
            Base::Ptr(v) => self.b.addr(v, Value::NONE, 1, a.off),
            Base::Global(g) => self.b.ins(Inst::GlobalAddr(g, a.off)),
        }
    }
    fn load_word(&mut self, a: Addr, w: &Whole) -> Value {
        self.load(Addr { loose: true, ..a.add(w.off) }, w.ty)
    }
    pub fn store_words(&mut self, a: Addr, words: &[Whole], v: &[Value]) {
        for (w, v) in words.iter().zip(v) {
            self.store(Addr { loose: true, ..a.add(w.off) }, *v);
        }
    }
    pub fn load(&mut self, a: Addr, ty: Type) -> Value {
        self.load_as(a, ty, Holds::Anything)
    }
    fn load_as(&mut self, a: Addr, ty: Type, holds: Holds) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        if let Base::Global(g) = a.base
            && !ty.is_vector()
            && let Some(w) = self.cx.global_word(g, a.off as usize, ty.bytes() as usize)
        {
            return match w {
                Word::Bytes(v) if ty.is_float() => self.b.fconst(ty, v),
                Word::Bytes(v) => self.b.iconst(ty, v as i64),
                Word::Symbol(s, add) => {
                    let p = match s {
                        dream_ir::Sym::Global(g) => self.b.ins(Inst::GlobalAddr(g, add as i32)),
                        dream_ir::Sym::Func(f) => self.b.ins(Inst::FuncAddr(f)),
                    };
                    if ty.is_ptr() {
                        return p;
                    }
                    let bits = self.b.number_of(p);
                    if ty.is_float() { self.b.cast(dream_ir::CastOp::Bitcast, ty, bits) } else { bits }
                }
            };
        }
        let (p, off) = self.base_of(a);
        let header = if a.header || holds == Holds::Header { Mem::HEADER } else { 0 };
        let how = if a.loose { Mem::align(1) } else { Mem::natural(ty) };
        self.b.load(ty, p, off, how.with(self.apart | header).alias(a.alias))
    }
    pub fn store(&mut self, a: Addr, v: Value) {
        self.store_as(a, v, Holds::Anything);
    }
    pub fn store_as(&mut self, a: Addr, v: Value, holds: Holds) {
        if self.b.dead() {
            return;
        }
        let ty = self.b.ty(v);
        let (p, off) = self.base_of(a);
        let plain = if !a.header && holds == Holds::Plain { Mem::PLAIN } else { 0 };
        let how = if a.loose { Mem::align(1) } else { Mem::natural(ty) };
        self.b.store(v, p, off, how.with(self.apart | plain).alias(a.alias));
    }
    pub fn load_all(&mut self, a: Addr, l: Lay) -> Vals {
        l.comps.iter().map(|c| self.load_as(a.add(c.off), c.ty, c.holds)).collect()
    }
    pub fn store_all(&mut self, a: Addr, l: Lay, v: &[Value]) {
        for (c, v) in l.comps.iter().zip(v) {
            self.store_as(a.add(c.off), *v, c.holds);
        }
    }
    pub fn own(&mut self, p: Place, l: Lay) -> Place {
        match p {
            Place::Mem(a) if matches!(a.base, Base::Global(_)) => {
                let t = self.temp(l);
                self.copy(t, a, l, false);
                Place::Mem(t)
            }
            _ => p,
        }
    }
    pub fn copy(&mut self, dst: Addr, src: Addr, l: Lay, may_overlap: bool) {
        let align = self.solid(l).align;
        self.copy_as(dst, src, l, align, may_overlap);
    }
    pub fn copy_as(&mut self, dst: Addr, src: Addr, l: Lay, align: u32, may_overlap: bool) {
        let l = self.solid(l);
        if l.zero() || self.b.dead() || (dst.base, dst.off) == (src.base, src.off) {
            return;
        }
        let align = if dst.loose || src.loose { 1 } else { align };
        let (d, s) = (self.start_of(dst), self.start_of(src));
        let n = self.b.i64(l.size as i64);
        let a = align.trailing_zeros() as u8;
        self.b.emit(if may_overlap { Inst::MemMove(d, s, n, a) } else { Inst::MemCopy(d, s, n, a) });
    }

    fn unpack(&mut self, v: Value, shift: u8, ty: Type) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        let slot = self.b.ty(v);
        if slot == ty && shift == 0 {
            return v;
        }
        let v = self.to_int(v);
        let v = if shift > 0 {
            let n = self.b.iconst(self.b.ty(v), shift as i64);
            self.b.bin(BinOp::LShr, v, n)
        } else {
            v
        };
        let int = if ty == Type::B1 { Type::B1 } else { Type::int_of_bytes(ty.bytes()) };
        let v = self.b.resize(v, int, false);
        self.from_int(v, ty)
    }
    fn to_int(&mut self, v: Value) -> Value {
        let ty = self.b.ty(v);
        match ty {
            t if t.is_ptr() => self.b.number_of(v),
            t if t.is_float() => self.b.cast(CastOp::Bitcast, Type::int_of_bytes(t.bytes()), v),
            _ => v,
        }
    }
    fn from_int(&mut self, v: Value, ty: Type) -> Value {
        match ty {
            t if t.is_ptr() => self.b.pointer_at(v),
            t if t.is_float() => self.b.cast(CastOp::Bitcast, ty, v),
            _ => v,
        }
    }
    fn shifted(&mut self, v: Value, slot: Type, shift: u8) -> Value {
        let v = self.to_int(v);
        let int = Type::int_of_bytes(slot.bytes());
        let v = self.b.resize(v, int, false);
        if shift == 0 {
            return v;
        }
        let n = self.b.iconst(int, shift as i64);
        self.b.bin(BinOp::Shl, v, n)
    }
    fn insert(&mut self, old: Value, shift: u8, v: Value) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        let (slot, bits) = (self.b.ty(old), self.b.ty(v).bytes() * 8);
        let new = self.shifted(v, slot, shift);
        let old = self.to_int(old);
        let mask = self.b.iconst(self.b.ty(old), !(((1i64 << bits) - 1) << shift));
        let kept = self.b.bin(BinOp::And, old, mask);
        let all = self.b.bin(BinOp::Or, kept, new);
        self.from_int(all, slot)
    }
    pub fn zero_of(&mut self, ty: Type) -> Value {
        if ty.is_vector() {
            return self.b.vconst(ty, &vec![0; ty.bytes() as usize]);
        }
        if ty.is_float() { self.b.fconst(ty, 0) } else { self.b.iconst(ty, 0) }
    }

    pub fn read(&mut self, p: Place, l: Lay) -> Vals {
        if self.b.dead() {
            return Vals::dead(l.n());
        }
        match p {
            Place::Val(v) => v,
            Place::Mem(a) => self.load_all(a, l),
            Place::Vars(v) => (0..l.n() as u32).map(|i| self.b.get(v + i)).collect(),
            Place::Packed(s, n) => (s..s + n)
                .map(|i| {
                    let p = self.pieces[i as usize];
                    let v = self.b.get(p.var);
                    self.unpack(v, p.shift, p.ty)
                })
                .collect(),
            Place::Known(_) => {
                let m = self.settle(p, l);
                self.read(m, l)
            }
        }
    }
    pub fn write(&mut self, p: Place, l: Lay, v: &[Value]) {
        match p {
            Place::Mem(a) => self.store_all(a, l, v),
            Place::Vars(x) => v.iter().enumerate().for_each(|(i, v)| self.b.set(x + i as u32, *v)),
            Place::Packed(s, n) => {
                for (i, v) in (s..s + n).zip(v) {
                    let p = self.pieces[i as usize];
                    let old = self.b.get(p.var);
                    let slot = self.b.var_type(p.var);
                    let new = if p.ty.bytes() == slot.bytes() { self.unpack(*v, 0, slot) } else { self.insert(old, p.shift, *v) };
                    self.b.set(p.var, new);
                }
            }
            Place::Val(_) | Place::Known(_) => debug_assert!(l.n() == 0 || self.b.dead(), "write to a value"),
        }
    }
    fn project(&mut self, p: Place, leaves: &[Leaf], off: u32, first: Option<u8>) -> Place {
        match p {
            Place::Mem(a) => Place::Mem(a.add(off)),
            Place::Val(v) => match first {
                _ if self.b.dead() => Place::Val(Vals::dead(leaves.len())),
                Some(f) => Place::Val(Vals::of(&v[f as usize..f as usize + leaves.len()])),
                None => Place::Val(leaves.iter().map(|l| self.unpack(v[l.comp as usize], l.shift, l.ty)).collect()),
            },
            Place::Vars(v) => match first {
                Some(f) => Place::Vars(v + f as u32),
                None => {
                    let s = self.pieces.len() as u32;
                    self.pieces.extend(leaves.iter().map(|l| Piece { var: v + l.comp as u32, shift: l.shift, ty: l.ty }));
                    Place::Packed(s, leaves.len() as u32)
                }
            },
            Place::Packed(s, _) => match first {
                Some(f) => Place::Packed(s + f as u32, leaves.len() as u32),
                None => {
                    let n = self.pieces.len() as u32;
                    for l in leaves {
                        let b = self.pieces[(s + l.comp as u32) as usize];
                        self.pieces.push(Piece { var: b.var, shift: b.shift + l.shift, ty: l.ty });
                    }
                    Place::Packed(n, leaves.len() as u32)
                }
            },
            Place::Known(_) => panic!("projection of an unmaterialized value"),
        }
    }
    pub fn field(&mut self, p: Place, l: Lay, i: u32) -> (Place, Lay) {
        let f = &l.fields()[i as usize];
        let p = match p {
            Place::Mem(a) if f.is_loose_in(l) => Place::Mem(Addr { loose: true, ..a }),
            Place::Mem(a) if matches!(l.ty.kind(), TyKind::Adt(d, _) if d == self.cx.lang.vec) => Place::Mem(Addr { header: true, ..a }),
            _ => p,
        };
        (self.project(p, &f.leaves, f.off, Some(f.first)), f.lay)
    }
    pub fn variant_field(&mut self, p: Place, l: Lay, v: u32, i: u32) -> (Place, Lay) {
        let f = &l.variant(v).fields[i as usize];
        let direct = matches!(l.kind, Kind::Enum { tag: Tag::None { .. }, .. });
        (self.project(p, &f.leaves, f.off, direct.then(|| f.leaves.first().map_or(0, |l| l.comp))), f.lay)
    }
    pub fn through(&mut self, p: Place, l: Lay) -> (Place, Lay) {
        self.through_to(p, l, None)
    }
    pub fn through_to(&mut self, p: Place, l: Lay, want: Option<Ty>) -> (Place, Lay) {
        let inner = match l.ty.kind() {
            _ if want == Some(l.ty) => return (p, l),
            TyKind::MutRef(t) if t.lies_apart() => return (p, self.lay(t)),
            TyKind::View(t) => {
                let i = self.lay(t);
                if i.ssa {
                    return (p, i);
                }
                i
            }
            TyKind::MutRef(t) => self.lay(t),
            _ => return (p, l),
        };
        let v = self.read(p, l);
        self.through_to(Place::Mem(Addr::ptr(v.first().copied().unwrap_or(Value::NONE))), inner, want)
    }

    pub fn tag_of(&mut self, p: Place, l: Lay) -> Value {
        let Kind::Enum { tag, .. } = &l.kind else { panic!("{:?} is not an enum", l.ty) };
        if self.b.dead() {
            return Value::NONE;
        }
        match (*tag, p) {
            (Tag::None { .. }, _) => Value::NONE,
            (Tag::Direct { ty }, Place::Mem(a)) => self.load(a, ty),
            (Tag::Direct { ty }, _) => {
                let q = self.project(p, &[Leaf { comp: 0, shift: 0, ty }], 0, None);
                self.read_one(q)
            }
            (Tag::Niche { ty, off, .. }, Place::Mem(a)) => self.load(a.add(off), ty),
            (Tag::Niche { leaf, .. }, _) => {
                let q = self.project(p, &[leaf], 0, None);
                self.read_one(q)
            }
        }
    }
    fn read_one(&mut self, p: Place) -> Value {
        match p {
            Place::Val(v) => v[0],
            Place::Packed(s, _) => {
                let p = self.pieces[s as usize];
                let v = self.b.get(p.var);
                self.unpack(v, p.shift, p.ty)
            }
            _ => unreachable!(),
        }
    }
    pub fn switch_variant(&mut self, p: Place, l: Lay, wanted: &[(u32, JoinId)], default: Option<JoinId>) {
        if self.b.dead() {
            return;
        }
        let Kind::Enum { tag, variants } = &l.kind else { panic!("{:?} is not an enum", l.ty) };
        let find = |v: u32| wanted.iter().find(|w| w.0 == v).map(|w| w.1).or(default);
        match *tag {
            Tag::None { only } => match find(only) {
                Some(j) if only != u32::MAX => self.b.goto(j, &[]),
                _ => self.b.unreachable(),
            },
            Tag::Direct { .. } => {
                let live: Vec<_> = wanted.iter().filter(|w| !variants[w.0 as usize].absent).copied().collect();
                let all = live.len() == variants.iter().filter(|v| !v.absent).count();
                let cases: Vec<(i64, JoinId)> = live.iter().map(|w| (variants[w.0 as usize].tag, w.1)).collect();
                let t = self.tag_of(p, l);
                self.b.switch(t, &cases, if all { None } else { default });
            }
            Tag::Niche { dataful, ty, .. } => {
                let t = self.tag_of(p, l);
                let rest = find(dataful);
                let explicit = wanted.iter().any(|w| w.0 == dataful);
                let cases: Vec<(i64, JoinId)> = (0..variants.len() as u32)
                    .filter(|v| *v != dataful && !variants[*v as usize].absent)
                    .filter(|v| explicit || wanted.iter().any(|w| w.0 == *v))
                    .filter_map(|v| find(v).map(|j| (variants[v as usize].tag, j)))
                    .collect();
                if cases.is_empty() {
                    match rest {
                        Some(j) => self.b.goto(j, &[]),
                        None => self.b.unreachable(),
                    }
                } else {
                    let several = cases.len() + rest.is_some() as usize > 2;
                    let t = if several && ty.is_ptr() { self.b.number_of(t) } else { t };
                    self.b.switch(t, &cases, rest);
                }
            }
        }
    }

    pub fn set_tag(&mut self, a: Addr, l: Lay, v: u32) {
        let Kind::Enum { tag, variants } = &l.kind else { panic!("{:?} is not an enum", l.ty) };
        let k = variants[v as usize].tag;
        match *tag {
            Tag::None { .. } => {}
            Tag::Direct { ty } => {
                let c = self.b.iconst(ty, k);
                self.store(a, c);
            }
            Tag::Niche { dataful, .. } if dataful == v => {}
            Tag::Niche { ty, off, .. } => {
                let c = self.b.iconst(ty, k);
                self.store(a.add(off), c);
            }
        }
    }
    pub fn pack_variant(&mut self, l: Lay, v: u32, fields: &[Vals]) -> Vals {
        if self.b.dead() {
            return Vals::dead(l.n());
        }
        let Kind::Enum { tag, variants } = &l.kind else { panic!("{:?} is not an enum", l.ty) };
        let va = &variants[v as usize];
        let mut out: Vec<Option<Value>> = vec![None; l.n()];
        for (f, vals) in va.fields.iter().zip(fields) {
            for (leaf, x) in f.leaves.iter().zip(vals.iter()) {
                self.pack_into(&mut out, l, *leaf, *x);
            }
        }
        match *tag {
            Tag::None { .. } => {}
            Tag::Direct { ty } => out[0] = Some(self.b.iconst(ty, va.tag)),
            Tag::Niche { dataful, .. } if dataful == v => {}
            Tag::Niche { leaf, .. } => {
                let c = self.b.iconst(leaf.ty, va.tag);
                self.pack_into(&mut out, l, leaf, c);
            }
        }
        self.packed(&out, l)
    }
    fn packed(&mut self, out: &[Option<Value>], l: Lay) -> Vals {
        out.iter()
            .zip(&l.comps)
            .map(|(o, c)| match o {
                Some(v) if self.b.ty(*v) != c.ty => self.from_int(*v, c.ty),
                Some(v) => *v,
                None => self.zero_of(c.ty),
            })
            .collect()
    }
    fn pack_into(&mut self, out: &mut [Option<Value>], l: Lay, leaf: Leaf, x: Value) {
        let k = leaf.comp as usize;
        let slot = l.comps[k].ty;
        out[k] = Some(match out[k] {
            _ if leaf.ty.bytes() == slot.bytes() => self.unpack(x, 0, slot),
            Some(o) => {
                let v = self.shifted(x, slot, leaf.shift);
                self.b.bin(BinOp::Or, o, v)
            }
            None => self.shifted(x, slot, leaf.shift),
        });
    }

    pub fn widen(&mut self, p: Place, from: Lay, to: Lay, dst: Option<Addr>) -> Place {
        if from.ty == to.ty || self.b.dead() {
            return p;
        }
        let TyKind::ErrorSet(b) = to.ty.kind() else { panic!("widening {:?} to {:?}", from.ty, to.ty) };
        let single = match from.ty.kind() {
            TyKind::ErrorSet([one]) => Some((*one, self.variant_field(p, from, 0, 0))),
            TyKind::ErrorSet(_) => None,
            _ => Some((from.ty, (p, from))),
        };
        if let Some((one, (inner, il))) = single {
            let k = b.iter().position(|t| *t == one).expect("error type is not in the wider set") as u32;
            if to.ssa {
                let v = self.read(inner, il);
                return Place::Val(self.pack_variant(to, k, &[v]));
            }
            let d = dst.unwrap_or_else(|| self.temp(to));
            let off = to.variant(k).fields[0].off;
            self.put(d.add(off), inner, il);
            self.set_tag(d, to, k);
            return Place::Mem(d);
        }
        let homes = if to.ssa && from.ssa { homes_of(to, from) } else { None };
        if to.ssa && homes.is_none() {
            let d = self.temp(to);
            self.put(d, p, from);
            return Place::Val(self.load_all(d, to));
        }
        if let Some(homes) = homes {
            let v = self.read(p, from);
            let mut out: Vec<Option<Value>> = vec![None; to.n()];
            for (home, x) in homes.into_iter().zip(v.iter()) {
                self.pack_into(&mut out, to, home, *x);
            }
            return Place::Val(self.packed(&out, to));
        }
        let d = dst.unwrap_or_else(|| self.temp(to));
        self.put(d, p, from);
        Place::Mem(d)
    }
    pub fn narrow_errors(&mut self, p: Place, from: Lay, to: Lay) -> Place {
        let p = self.settle(p, from);
        if matches!(p, Place::Mem(_)) || self.b.dead() {
            return p;
        }
        if to.ssa && let Some(leaves) = homes_of(from, to) {
            return self.project(p, &leaves, 0, None);
        }
        let d = self.temp(from);
        self.put(d, p, from);
        Place::Mem(d)
    }
    pub fn put(&mut self, dst: Addr, src: Place, l: Lay) {
        match src {
            Place::Mem(a) if !l.ssa => self.copy(dst, a, l, false),
            _ => {
                let v = self.read(src, l);
                self.store_all(dst, l, &v);
            }
        }
    }

    pub fn new_vars(&mut self, l: Lay, v: &[Value]) -> Place {
        if self.in_memory && !l.zero() {
            let home = self.temp(l).kept();
            self.store_all(home, l, v);
            return Place::Mem(home);
        }
        let first = self.b.var_count();
        for (i, c) in l.comps.iter().enumerate() {
            self.b.new_var(c.ty, v.get(i).copied().unwrap_or(Value::NONE));
        }
        Place::Vars(first)
    }
    pub fn bind_of(&mut self, l: LocalId) -> Bind {
        match self.frames[self.fr].binds.get(l) {
            Some(b) => *b,
            None if self.b.dead() => {
                let t = self.body().locals[l].ty;
                let t = self.mono(t);
                let lay = self.lay(t);
                Bind { place: if lay.ssa { Place::Val(Vals::dead(lay.n())) } else { Place::Mem(Addr::ptr(Value::NONE)) }, lay }
            }
            None => panic!("local `{}` has no value", self.body().locals[l].name),
        }
    }
    pub fn set_bind(&mut self, l: LocalId, place: Place, lay: Lay) {
        let place = match place {
            Place::Mem(a) if self.frames[self.fr].info.refilled.contains(l.0 as usize) => Place::Mem(Addr { refilled: true, ..a }),
            _ => place,
        };
        self.frames[self.fr].binds.set(l, Bind { place, lay });
        self.keep_iterators_of(self.body().locals[l].ty);
        if self.frames[self.fr].homes.is_some() && !self.b.dead() {
            self.keep_home(l, place, lay);
        }
    }

    pub fn declare(&mut self, l: LocalId, src: Place, lay: Lay, moved: bool) {
        use dream_thir::LocalKind::*;
        let local = &self.body().locals[l];
        let pinned = self.frames[self.fr].info.pinned.contains(l.0 as usize);
        let place = match (local.kind, src) {
            (_, Place::Known(_)) if !local.mutable && !pinned => src,
            (MutBorrow, Place::Val(v)) => self.new_vars(lay, &v),
            (MutBorrow, _) => src,
            (Borrow, Place::Mem(_)) if !lay.ssa || lay.n() > 2 => src,
            (Borrow, _) if lay.ssa => Place::Val(self.read(src, lay)),
            (Param(Mode::Mut), _) if !matches!(src, Place::Val(_)) => src,
            (Param(Mode::Read), Place::Mem(_)) if !lay.ssa => src,
            _ if pinned || !lay.ssa => {
                let src = self.settle(src, lay);
                match src {
                    Place::Mem(a) if (a.temp || moved) && !(matches!(a.base, Base::Global(_)) && (local.mutable || pinned)) => Place::Mem(a.kept()),
                    _ => {
                        let d = self.temp(lay).kept();
                        self.put(d, src, lay);
                        Place::Mem(d)
                    }
                }
            }
            _ => {
                let v = self.read(src, lay);
                if local.mutable || matches!(local.kind, Param(Mode::Mut)) { self.new_vars(lay, &v) } else { Place::Val(v) }
            }
        };
        let place = if let Place::Mem(a) = place { Place::Mem(a.kept()) } else { place };
        self.set_bind(l, place, lay);
    }

    pub fn exit(&mut self, ex: Exit, args: &[Value]) {
        if self.b.dead() {
            return;
        }
        let target = ex.target();
        let stays = matches!(ex, Exit::Jump(..));
        self.settle_loose();
        for s in (target + 1..self.scopes.len()).rev() {
            if !stays {
                self.leave_loose(s + 1);
            }
            match &mut self.scopes[s] {
                Scope::Scratch { start, apart } => {
                    let (start, apart) = (*start, *apart);
                    self.end_texts(start, apart);
                }
                Scope::Defer { action: Action::TakeBack { fails: true, .. }, .. } if !matches!(ex, Exit::Fail(_)) => {}
                Scope::Defer { base, exits, .. } => {
                    let j = match exits.iter().find(|x| x.0 == ex) {
                        Some(x) => x.1,
                        None => {
                            let j = self.b.join_at(args.len(), base);
                            exits.push((ex, j));
                            if matches!(ex, Exit::Fail(_)) {
                                self.b.set_cold(j);
                            }
                            j
                        }
                    };
                    return self.b.goto(j, args);
                }
                _ => {}
            }
        }
        if !stays {
            self.leave_loose(target + 1);
        }
        match (ex, &self.scopes[target]) {
            (Exit::Break(_), Scope::Loop { brk: Some(j), .. }) | (Exit::Continue(_), Scope::Loop { cont: Some(j), .. }) => self.b.goto(*j, args),
            (Exit::Return(_), Scope::Body { join: Some(j), .. }) => self.b.goto(*j, args),
            (Exit::Fail(_), Scope::Catch { join, .. }) => self.b.goto(*join, args),
            (Exit::Return(_), Scope::Body { join: None, .. }) => self.leave(args, false),
            (Exit::Jump(_, k), Scope::Body { join: None, .. }) => self.leave_for(k, args),
            (Exit::Fail(_), Scope::Body { join: None, .. }) => self.leave(args, true),
            _ => panic!("exit to the wrong scope"),
        }
    }
    pub fn push_scope(&mut self, scope: Scope) {
        self.settle_loose();
        self.scopes.push(scope);
    }
    fn settle_loose(&mut self) {
        let depth = self.scopes.len();
        self.loose.iter_mut().rev().take_while(|x| x.depth > depth).for_each(|x| x.depth = depth);
    }
    pub fn loosen(&mut self, until: Until, action: Action) {
        let (frame, env, depth) = (self.fr, self.frames[self.fr].env, self.scopes.len());
        self.settle_loose();
        self.loose.push(Loose { frame, env, depth, until, action });
    }
    fn leave_loose(&mut self, depth: usize) {
        let here = self.b.span;
        for k in (0..self.loose.len()).rev() {
            let x = self.loose[k];
            if x.depth < depth || self.b.dead() {
                break;
            }
            if x.depth == depth && matches!(x.action, Action::Dispose(_) | Action::DisposeCaptured(_) | Action::DisposeHeld(_) | Action::DisposeSeen(_) | Action::TellKept { .. } | Action::DisposeTaken { .. } | Action::GiveBack(_) | Action::EndIfMade { .. } | Action::EndBoxIfMade { .. }) {
                self.run_action(x.frame, x.env, x.action);
            }
        }
        self.b.span = here;
    }
    fn leave(&mut self, args: &[Value], fail: bool) {
        if fail {
            self.end_machine();
        }
        let mut v = args.to_vec();
        if let Some(a) = self.whole.filter(|_| !fail) {
            let abi = self.abi;
            v.extend(abi.ret_words.iter().map(|w| self.load_word(a, w)));
        }
        for i in 0..self.outs.len() {
            let o = self.outs[i];
            v.extend(self.read(o.place, o.lay).iter());
        }
        if self.b.dead() {
            return;
        }
        if fail { self.b.fail(&v) } else { self.b.ret(&v) }
    }

    pub fn error_target(&self, t: usize) -> (Ty, Option<Lay>, Option<Addr>) {
        match &self.scopes[t] {
            Scope::Catch { set, lay, dst, .. } => (*set, Some(lay), *dst),
            Scope::Body { join: None, .. } => match self.abi.errs {
                Some(e) => (e.ty, Some(e), self.abi.err_ptr.map(|i| Addr::ptr(self.b.param(i as usize)))),
                None => (Ty::error_set(&[]), None, None),
            },
            _ => panic!("not an error target"),
        }
    }
    pub fn raise(&mut self, p: Place, from: Lay, target: usize) {
        if self.b.dead() {
            return;
        }
        let TyKind::ErrorSet(have) = from.ty.kind() else { panic!("raising {:?}", from.ty) };
        let (set, lay, dst) = self.error_target(target);
        let TyKind::ErrorSet(want) = set.kind() else { unreachable!() };
        let inside: Vec<u32> = (0..have.len() as u32).filter(|i| want.contains(&have[*i as usize])).collect();
        if inside.len() == have.len() {
            let to = lay.unwrap();
            let r = self.widen(p, from, to, dst);
            let args = match (r, dst) {
                (r, None) => self.read(r, to),
                (r, Some(d)) => {
                    self.put(d, r, to);
                    Vals::EMPTY
                }
            };
            self.keep_failures(p, from, target);
            return self.exit(Exit::Fail(target), &args);
        }
        let Scope::Catch { next, .. } = self.scopes[target] else {
            panic!("{} is not handled by {}", self.cx.p.ty_str(from.ty), self.cx.p.ty_str(set));
        };
        if inside.is_empty() {
            return self.raise(p, from, next);
        }
        let joins: Vec<(u32, JoinId)> = (0..have.len() as u32).map(|i| (i, self.b.join(0))).collect();
        self.switch_variant(p, from, &joins, None);
        for (i, j) in joins.into_iter().rev() {
            self.b.seal(j);
            let (inner, _) = self.variant_field(p, from, i, 0);
            let one = Ty::error_set(&[have[i as usize]]);
            let one = self.lay(one);
            self.raise(inner, one, if inside.contains(&i) { target } else { next });
        }
    }

    pub fn env_find(&self, service: Ty) -> EnvNode {
        self.env_look(service).unwrap_or_else(|| panic!("no handler for {} in scope", self.cx.p.ty_str(service)))
    }
    pub fn env_look(&self, service: Ty) -> Option<EnvNode> {
        let mut e = self.frames[self.fr].env;
        while e != NO_ENV {
            let n = self.envs[e as usize];
            if n.service == service {
                return Some(n);
            }
            e = n.parent;
        }
        None
    }
    pub fn env_push(&mut self, parent: u32, service: Ty, ty: Ty, addr: Option<Addr>) -> u32 {
        self.env_push_by(Provider::Caller, parent, service, ty, addr)
    }
    pub fn env_push_by(&mut self, by: Provider, parent: u32, service: Ty, ty: Ty, addr: Option<Addr>) -> u32 {
        self.envs.push(EnvNode { service, ty, addr, parent, by });
        self.envs.len() as u32 - 1
    }
}

fn homes_of(set: Lay, inside: Lay) -> Option<Vec<Leaf>> {
    inside.comps.iter().map(|c| {
        let k = set.comps.iter().position(|s| s.off <= c.off && c.off + c.ty.bytes() <= s.off + s.ty.bytes())?;
        Some(Leaf { comp: k as u8, shift: ((c.off - set.comps[k].off) * 8) as u8, ty: c.ty })
    }).collect()
}
