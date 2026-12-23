use crate::memory::*;
use crate::pure::{active_lanes, eval, natural, offset, whole};
use crate::sem;
use crate::val::*;
use dream_base::{FxHashMap, FxHashSet, List, Span};
use dream_ir::*;

#[derive(Clone, PartialEq, Debug)]
pub enum Event {
    Syscall(Vec<i64>, i64),
    Extern(FuncId, Vec<u64>),
    Volatile(bool, Type, Words),
}

pub trait Host {
    fn cycle_count(&mut self, steps: i64) -> i64 {
        steps
    }
    fn syscall(&mut self, _mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        Err(Stop::Unsupported(format!("syscall {} without a host", args[0])))
    }
    fn call(&mut self, _mem: &mut dyn HostMem, _f: FuncId, name: &str, _args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        Err(Stop::Unsupported(match name.strip_prefix("extern.").map(|n| n.split_once('#').map_or(n, |n| n.0)) {
            Some(function) => match function.split_once('@') {
                Some((function, library)) => format!("the program calls the C function `{function}` of the library `{library}`, which only a compiled program can do"),
                None => format!("the program calls the C function `{function}`, which only a compiled program can do"),
            },
            None => format!("call of @{name}, which has no body"),
        }))
    }
}
pub struct NoHost;
impl Host for NoHost {}

struct Frame {
    func: FuncId,
    block: Block,
    ip: usize,
    regs: usize,
    uid: u64,
    slots: Vec<Val>,
    guarded: Vec<u32>,
    alias_log: FxHashMap<(u32, u64), u32>,
    pure_before: u64,
    closed: u64,
    growing: Option<Growing>,
}
struct Growing {
    old: Val,
    len: u64,
    cap: u64,
    least: u64,
    size: u64,
    held: (Vec<u8>, Vec<u8>),
    written_since: usize,
}
const MANY_READERS: u32 = u32::MAX;

enum Fiber {
    Running,
    Parked(Vec<Frame>, Vec<Val>),
    Resumed,
}

pub struct Machine<'m> {
    m: &'m Module,
    pub mem: Memory,
    pub limits: Limits,
    pub fuel: u64,
    pub trace: Vec<Event>,
    host: Box<dyn Host + 'm>,
    hooked: FxHashSet<FuncId>,
    globals: Vec<Val>,
    frames: Vec<Frame>,
    stopped: Vec<(FuncId, Span)>,
    regs: Vec<Val>,
    fibers: Vec<Fiber>,
    fiber: usize,
    uid: u64,
    thread: Option<Val>,
    cycles: i64,
    replaced: Option<(FuncId, &'m Function)>,
    pub watch_pointers: bool,
    pub wanted: Vec<(u32, u32)>,
}

enum Flow {
    Next,
    Enter(FuncId, Vec<Val>),
}

impl<'m> Machine<'m> {
    pub fn new(m: &'m Module) -> Machine<'m> {
        Machine::with(m, Limits::default(), Box::new(NoHost)).expect("globals exceed the default memory limit")
    }
    pub fn with(m: &'m Module, limits: Limits, host: Box<dyn Host + 'm>) -> Res<Machine<'m>> {
        let mut mem = Memory::new(limits.memory, m.narrow);
        mem.track_stamps = m.bodies.iter().flatten().any(|f| f.insts.iter().any(|n| matches!(n.op, Inst::Load(.., a) | Inst::MaskLoad(.., a) if a.has(Mem::INVARIANT))));
        let mut globals = vec![];
        for (g, d) in m.globals.iter_enumerated() {
            let p = mem.allocate(Kind::Global(g), d.data.len() as u64 + d.zeroed, d.align_log2, d.writable)?;
            if !d.data.is_empty() {
                mem.poke(p.w[0], &d.data)?;
            }
            globals.push(p);
        }
        for (g, d) in m.globals.iter_enumerated() {
            for &(off, sym, add) in &d.relocs {
                let mut v = match sym {
                    Sym::Func(f) => Val::pointer(m.narrow, func_addr(m.narrow, f)),
                    Sym::Global(t) => globals[t.0 as usize],
                };
                v.w[0] = v.w[0].wrapping_add(add as u64);
                mem.poke_ptr(globals[g.0 as usize].w[0] + off as u64, &v)?;
            }
        }
        Ok(Machine {
            m,
            mem,
            limits,
            fuel: limits.fuel,
            trace: vec![],
            host,
            hooked: FxHashSet::default(),
            globals,
            frames: vec![],
            stopped: vec![],
            regs: vec![],
            fibers: vec![Fiber::Running],
            fiber: 0,
            uid: 0,
            thread: None,
            cycles: 0,
            replaced: None,
            watch_pointers: false,
            wanted: vec![],
        })
    }
    pub fn replace(&mut self, id: FuncId, f: &'m Function) {
        self.replaced = Some((id, f));
        self.mem.track_stamps = true;
    }
    pub fn hook(&mut self, f: FuncId) {
        self.hooked.insert(f);
    }
    pub fn global(&self, g: GlobalId) -> Val {
        self.globals[g.0 as usize]
    }
    pub fn buffer(&mut self, bytes: &[u8], align: u32) -> Res<Val> {
        let p = self.mem.allocate(Kind::Host, bytes.len() as u64, align.trailing_zeros() as u8, true)?;
        if !bytes.is_empty() {
            self.mem.poke(p.w[0], bytes)?;
        }
        Ok(p)
    }
    pub fn read(&self, p: Val, len: u64) -> Res<(Vec<u8>, Vec<u8>)> {
        if len == 0 { Ok((vec![], vec![])) } else { self.mem.peek(p.w[0], len) }
    }

    pub fn call(&mut self, f: FuncId, args: &[Val]) -> Outcome {
        self.call_located(f, args).0
    }
    pub fn call_located(&mut self, f: FuncId, args: &[Val]) -> (Outcome, String) {
        let r = self.run(f, args.to_vec());
        let at = if r.is_ok() { String::new() } else { self.position() };
        let span = self.current_span();
        self.stopped = (0..self.frames.len()).rev().map(|i| (self.frames[i].func, self.span_in(i))).collect();
        self.frames.clear();
        self.regs.clear();
        self.fibers = vec![Fiber::Running];
        self.fiber = 0;
        self.mem.fiber = 0;
        self.mem.pure_since = u64::MAX;
        let o = match r {
            Ok(o) => o,
            Err(Stop::Trap(c)) => Outcome::Trapped(c, span),
            Err(Stop::Ub(s)) => Outcome::UndefinedBehaviour(s),
            Err(Stop::Fuel) => Outcome::OutOfFuel,
            Err(Stop::Memory) => Outcome::OutOfMemory,
            Err(Stop::Unsupported(s)) => Outcome::Unsupported(s),
        };
        (o, at)
    }
    fn position(&self) -> String {
        let Some(fr) = self.frames.last() else { return String::new() };
        let bd = &self.body(fr.func).blocks[fr.block];
        let what = match bd.insts.get(fr.ip) {
            Some(i) => format!("{:?}", self.body(fr.func).insts[*i].op),
            None => format!("{:?}", bd.term),
        };
        format!("at @{} {} #{}: {what}", self.m.decls[fr.func].name, fr.block, fr.ip)
    }
    pub fn stack(&self) -> &[(FuncId, Span)] {
        &self.stopped
    }
    fn current_span(&self) -> Span {
        self.frames.len().checked_sub(1).map_or(Span::NONE, |i| self.span_in(i))
    }
    fn span_in(&self, i: usize) -> Span {
        let fr = &self.frames[i];
        let f = self.body(fr.func);
        match f.blocks[fr.block].insts.get(fr.ip) {
            Some(&i) => f.spans[i],
            None => f.blocks[fr.block].term_span,
        }
    }
    fn body_of(&self, f: FuncId) -> Option<&'m Function> {
        match self.replaced {
            Some((id, b)) if id == f => Some(b),
            _ => self.m.bodies[f].as_ref(),
        }
    }
    fn body(&self, f: FuncId) -> &'m Function {
        self.body_of(f).unwrap()
    }

    fn enter(&mut self, id: FuncId, mut args: Vec<Val>) -> Res<Option<Result<Vec<Val>, Vec<Val>>>> {
        let f = match self.body_of(id) {
            Some(f) if !self.hooked.contains(&id) => f,
            _ => {
                let d = &self.m.decls[id];
                self.trace.push(Event::Extern(id, args.iter().filter(|a| !a.ty.is_ptr()).flat_map(|a| a.w).collect()));
                let r = self.host.call(&mut self.mem, id, &d.name, &args)?;
                let (vals, tys) = match &r {
                    Ok(v) => (v, &d.sig.rets),
                    Err(v) => (v, d.sig.errs.as_ref().unwrap_or(&d.sig.rets)),
                };
                if !vals.iter().map(|v| v.ty).eq(tys.iter().copied()) {
                    return Err(Stop::Unsupported(format!("the host returned the wrong types from @{}", d.name)));
                }
                return Ok(Some(r));
            }
        };
        if self.frames.len() as u32 >= self.limits.depth {
            return Err(Stop::Trap(TrapCode::StackOverflow));
        }
        if f.values.iter().any(|v| v.ty.bytes() > MAX_VALUE_BYTES) {
            return Err(Stop::Unsupported(format!("@{} uses vectors wider than {MAX_VALUE_BYTES} bytes", self.m.decls[id].name)));
        }
        self.uid += 1;
        self.mem.now = self.uid;
        let mut guarded = vec![];
        for (a, p) in args.iter_mut().zip(&f.sig.params) {
            a.ty = p.ty;
            if !p.ty.is_ptr() {
                continue;
            }
            if p.flags & (Param::NONNULL | Param::NOALIAS | Param::READONLY) != 0 && a.is_undef() {
                return ub("uninitialized pointer passed to an attributed parameter");
            }
            if p.has(Param::NONNULL) && a.w[0] == 0 {
                return ub("null passed to a nonnull parameter");
            }
            if a.w[0] & ((1 << p.pointer_align_log2()) - 1) != 0 {
                return ub("misaligned pointer passed to an aligned parameter");
            }
            if p.deref > 0 {
                self.mem.check_deref(a, p.deref as u64, p.align_log2)?;
            }
            if p.has(Param::NOALIAS | Param::READONLY | Param::CTX) {
                guarded.extend(self.mem.protect(self.uid, a, p.flags, p.deref)?);
            }
        }
        let regs = self.regs.len();
        let pure_before = self.mem.pure_since;
        if f.attrs.pure_ && pure_before == u64::MAX {
            self.mem.pure_since = self.uid;
        }
        let mut slots = Vec::with_capacity(f.slots.len());
        for s in f.slots.iter() {
            slots.push(self.mem.allocate(Kind::Slot, s.size as u64, s.align_log2, true)?);
        }
        let growing = if f.attrs.grows == 0 { None } else { self.growing(f.attrs.grows as u64, &args)? };
        let closed = if f.attrs.inline == Inline::Never { self.uid } else { self.frames.last().map_or(0, |fr| fr.closed) };
        self.regs.resize(regs + f.values.len(), Val::new(Type::B1, 0));
        for (v, a) in f.blocks[Function::ENTRY].params.iter().zip(&args) {
            self.regs[regs + v.0 as usize] = *a;
        }
        self.frames.push(Frame { func: id, block: Function::ENTRY, ip: 0, regs, uid: self.uid, slots, guarded, alias_log: FxHashMap::default(), pure_before, closed, growing });
        self.mem.closed = closed;
        Ok(None)
    }
    fn growing(&mut self, size: u64, args: &[Val]) -> Res<Option<Growing>> {
        let [_, old, len, cap, more] = *args else { return ub("a function that grows takes other parameters") };
        if [old, len, cap, more].iter().any(|v| v.is_undef()) {
            return ub("a function that grows is given an uninitialized value");
        }
        let (len, cap) = (len.w[0], cap.w[0]);
        let (Some(least), Some(bytes)) = (len.checked_add(more.w[0]), len.checked_mul(size)) else { return Ok(None) };
        let held = if bytes == 0 { (vec![], vec![]) } else { self.mem.peek(old.w[0], bytes)? };
        let written_since = self.mem.start_growing();
        Ok(Some(Growing { old, len, cap, least, size, held, written_since }))
    }
    fn grown(&mut self, rets: &[Val]) -> Res<()> {
        let Some(g) = self.frames.last_mut().unwrap().growing.take() else { return Ok(()) };
        let kept = self.keeps_what_it_promised(&g, rets);
        self.mem.end_growing();
        kept
    }
    fn keeps_what_it_promised(&mut self, g: &Growing, rets: &[Val]) -> Res<()> {
        let [new, len, cap] = *rets else { return ub("a function that grows returns other values") };
        if [new, len, cap].iter().any(|v| v.is_undef()) || len.w[0] != g.len || cap.w[0] < g.least {
            return ub("a function that grows returns a length or a capacity it has not promised");
        }
        let Some(bytes) = cap.w[0].checked_mul(g.size) else { return ub("a function that grows returns more than there is") };
        if bytes == 0 {
            return Ok(());
        }
        self.mem.check_deref(&new, bytes, 0)?;
        if !self.mem.writable(&new, 0) {
            return ub("a function that grows returns read-only memory");
        }
        let (data, undef) = self.mem.peek(new.w[0], g.held.0.len() as u64)?;
        if (0..data.len()).any(|k| g.held.1[k] == 0 && (undef[k] != 0 || data[k] != g.held.0[k])) {
            return ub("a function that grows returns other elements");
        }
        if new.w[0] != g.old.w[0] && g.cap != 0 {
            self.mem.forget(&g.old, g.cap.saturating_mul(g.size), g.written_since)?;
        }
        Ok(())
    }
    fn leave(&mut self) -> Res<()> {
        let fr = self.frames.pop().unwrap();
        if fr.growing.is_some() {
            self.mem.end_growing();
        }
        for id in &fr.guarded {
            self.mem.unprotect(fr.uid, *id);
        }
        for s in &fr.slots {
            self.mem.release(s.w[0])?;
        }
        self.mem.pure_since = fr.pure_before;
        self.mem.closed = self.frames.last().map_or(0, |fr| fr.closed);
        self.regs.truncate(fr.regs);
        Ok(())
    }

    #[inline]
    fn get(&self, v: Value) -> Val {
        self.regs[self.frames.last().unwrap().regs + v.0 as usize]
    }
    #[inline]
    fn set(&mut self, v: Value, x: Val) {
        let base = self.frames.last().unwrap().regs;
        self.regs[base + v.0 as usize] = x;
    }
    fn list(&self, f: &Function, l: List<Value>) -> Vec<Val> {
        f.vals[l].iter().map(|v| self.get(*v)).collect()
    }
    fn goto(&mut self, f: &'m Function, t: Target, mut lead: Vec<Val>) {
        lead.extend(f.vals[t.args].iter().map(|v| self.get(*v)));
        for (p, v) in f.blocks[t.block].params.iter().zip(lead) {
            self.set(*p, v);
        }
        let fr = self.frames.last_mut().unwrap();
        fr.block = t.block;
        fr.ip = 0;
    }
    fn deliver(&mut self, r: Result<Vec<Val>, Vec<Val>>) -> Res<Option<Outcome>> {
        let Some(fr) = self.frames.last() else {
            if self.fiber != 0 {
                return ub("the entry function of a switched stack returned");
            }
            return Ok(Some(match r {
                Ok(v) => Outcome::Returned(v),
                Err(v) => Outcome::Failed(v),
            }));
        };
        let f = self.body(fr.func);
        let bd = &f.blocks[fr.block];
        if let Some(&i) = bd.insts.get(fr.ip) {
            self.frames.last_mut().unwrap().ip += 1;
            let Ok(vals) = r else { return ub("a called function failed without an invoke") };
            let mut vals = vals.into_iter();
            for d in f.insts[i].results() {
                let v = vals.next().unwrap_or_else(|| Val::uninit(f.values[d].ty));
                self.set(d, v);
            }
        } else {
            let Term::Invoke { ok, err, .. } = bd.term else { return ub("a return arrived at a block that was not calling") };
            match r {
                Ok(v) => self.goto(f, ok, v),
                Err(v) => self.goto(f, err, v),
            }
        }
        Ok(None)
    }

    fn run(&mut self, f: FuncId, args: Vec<Val>) -> Res<Outcome> {
        if !args.iter().map(|a| a.ty).eq(self.m.decls[f].sig.params.iter().map(|p| p.ty)) {
            return Err(Stop::Unsupported(format!("wrong argument types for @{}", self.m.decls[f].name)));
        }
        if let Some(r) = self.enter(f, args)? {
            return Ok(match r {
                Ok(v) => Outcome::Returned(v),
                Err(v) => Outcome::Failed(v),
            });
        }
        loop {
            self.burn(1)?;
            let fr = self.frames.last().unwrap();
            let f = self.body(fr.func);
            let bd = &f.blocks[fr.block];
            if let Some(&i) = bd.insts.get(fr.ip) {
                match self.step(f, i)? {
                    Flow::Next => {
                        let fr = self.frames.last_mut().unwrap();
                        fr.ip = fr.ip.wrapping_add(1);
                    }
                    Flow::Enter(id, args) => {
                        if let Some(r) = self.enter(id, args)? {
                            self.deliver(r)?;
                        }
                    }
                }
                continue;
            }
            match bd.term {
                Term::None => return ub("unterminated block"),
                Term::Jump(t) => self.goto(f, t, vec![]),
                Term::Br { cond, then, els, .. } => {
                    let c = self.get(cond);
                    if c.is_undef() {
                        return ub("branch on an uninitialized value");
                    }
                    self.goto(f, if c.w[0] != 0 { then } else { els }, vec![]);
                }
                Term::Switch { val, cases, default } => {
                    let v = self.get(val);
                    if v.is_undef() {
                        return ub("switch on an uninitialized value");
                    }
                    let m = sem::mask(v.ty.scalar_bits());
                    let t = f.cases[cases].iter().find(|(c, _)| *c as u64 & m == v.w[0]).map_or(default, |(_, t)| *t);
                    self.goto(f, t, vec![]);
                }
                Term::Ret(l) => {
                    let v = self.list(f, l);
                    self.grown(&v)?;
                    self.leave()?;
                    if let Some(o) = self.deliver(Ok(v))? {
                        return Ok(o);
                    }
                }
                Term::Fail(l) => {
                    let v = self.list(f, l);
                    self.leave()?;
                    if let Some(o) = self.deliver(Err(v))? {
                        return Ok(o);
                    }
                }
                Term::Invoke { callee, args, .. } => {
                    let id = self.resolve(callee)?;
                    let args = self.list(f, args);
                    if let Some(r) = self.enter(id, args)? {
                        self.deliver(r)?;
                    }
                }
                Term::TailCall(callee, args) => {
                    let id = self.resolve(callee)?;
                    let args = self.list(f, args);
                    self.leave()?;
                    if let Some(r) = self.enter(id, args)? {
                        if let Some(o) = self.deliver(r)? {
                            return Ok(o);
                        }
                    }
                }
                Term::Trap(c) => return Err(Stop::Trap(c)),
                Term::Unreachable => return ub("reached `unreachable`"),
            }
        }
    }
    fn burn(&mut self, n: u64) -> Res<()> {
        self.cycles += n as i64;
        match self.fuel.checked_sub(n) {
            Some(f) => {
                self.fuel = f;
                Ok(())
            }
            None => {
                self.fuel = 0;
                Err(Stop::Fuel)
            }
        }
    }
    fn resolve(&self, c: Callee) -> Res<FuncId> {
        match c {
            Callee::Func(f) => Ok(f),
            Callee::Indirect(v, s) => {
                let p = self.get(v);
                if p.is_undef() {
                    return ub("call through an uninitialized pointer");
                }
                let Some(f) = addr_func(self.m.narrow, p.w[0]).filter(|f| (f.0 as usize) < self.m.decls.len()) else { return ub("call through a pointer that is not a function") };
                let (d, s) = (&self.m.decls[f].sig, &self.m.sigs[s]);
                if !can_be_called_as(d, s) {
                    return ub("indirect call with a signature that differs from the callee's");
                }
                Ok(f)
            }
        }
    }

    fn alias(&mut self, f: &Function, mem: Mem, p: &Val, off: i64, len: u64, write: bool) -> Res<()> {
        if mem.has(Mem::APART)
            && let Some(k) = f.sig.params.iter().position(|p| p.has(Param::CTX))
        {
            let context = self.mem.absolute(&self.get(f.blocks[Function::ENTRY].params[k]), 0);
            let at = self.mem.absolute(p, off);
            if at < context + f.sig.params[k].deref as u64 && context < at + len {
                return ub("an access that is apart from the context touches it");
            }
        }
        if mem.alias.is_none() {
            return Ok(());
        }
        if f.alias_chain(mem.alias).any(|c| c.owned) && !self.mem.writable(p, off) {
            return ub("an access of an owned class touches read-only memory");
        }
        let at = self.mem.absolute(p, off);
        let log = &mut self.frames.last_mut().unwrap().alias_log;
        for class in f.alias_chain(mem.alias).filter(|c| c.depth == 0) {
            let entry = class.class << 1 | write as u32;
            for a in at..at + len {
                let e = log.entry((class.domain, a)).or_insert(entry);
                let same = *e != MANY_READERS && *e >> 1 == class.class;
                if same {
                    *e |= write as u32;
                } else if write || (*e != MANY_READERS && *e & 1 != 0) {
                    return ub("alias classes violated: disjoint classes of one domain access the same memory");
                } else {
                    *e = MANY_READERS;
                }
            }
        }
        Ok(())
    }
    fn write_as(&mut self, f: &Function, mem: Mem, p: &Val, off: i64, len: u64) -> Res<()> {
        self.alias(f, mem, p, off, len, true)?;
        if mem.has(Mem::PLAIN) { self.mem.mark_plain(p, off, len) } else { Ok(()) }
    }
    fn read_as(&mut self, f: &Function, mem: Mem, p: &Val, off: i64, len: u64) -> Res<bool> {
        self.alias(f, mem, p, off, len, false)?;
        if mem.has(Mem::INVARIANT) {
            let fr = self.frames.last_mut().unwrap();
            let id = self.mem.mark_invariant(fr.uid, p, off, len)?;
            if !fr.guarded.contains(&id) {
                fr.guarded.push(id);
            }
        }
        if !mem.has(Mem::HEADER) || !self.mem.is_plain(p, off, len)? {
            return Ok(true);
        }
        if mem.has(Mem::AHEAD) { Ok(false) } else { ub("the header of an owner is read where a plain value was written") }
    }
    fn masked(&self, mask: &Val, p: &Val, off: i32, mem: Mem) -> Res<impl Iterator<Item = (u32, i64)> + use<>> {
        let active = active_lanes(mask)?;
        if active != 0 && self.mem.absolute(p, off as i64) & ((1 << mem.align_log2) - 1) != 0 {
            return ub("misaligned masked access");
        }
        let (n, off) = (mask.ty.scalar_bytes() as i64, off as i64);
        Ok((0..mask.ty.lanes()).filter(move |k| active >> k & 1 != 0).map(move |k| (k, off + k as i64 * n)))
    }
    fn len(v: Val) -> Res<u64> {
        if v.is_undef() { ub("uninitialized length") } else { Ok(v.w[0]) }
    }

    fn step(&mut self, f: &'m Function, i: InstId) -> Res<Flow> {
        use Inst::*;
        let n = &f.insts[i];
        let r = n.first;
        let ty = if n.count > 0 { f.ty(r) } else { Type::B1 };
        let out = match n.op {
            Nop | Prefetch(_) | Pause | Fence(_) => return Ok(Flow::Next),
            GlobalAddr(g, o) => offset(self.globals[g.0 as usize], o as i64),
            FuncAddr(g) => Val::pointer(self.m.narrow, func_addr(self.m.narrow, g)),
            SlotAddr(s, o) => offset(self.frames.last().unwrap().slots[s.0 as usize], o as i64),
            ThreadPtr => self.thread_block()?,
            Check(c, code) => {
                let c = self.get(c);
                if c.is_undef() {
                    return ub("check of an uninitialized value");
                }
                if c.w[0] == 0 {
                    return Err(Stop::Trap(code));
                }
                return Ok(Flow::Next);
            }
            Assume(c) => {
                let c = self.get(c);
                if c.is_undef() || c.w[0] == 0 {
                    return ub("assumption violated");
                }
                return Ok(Flow::Next);
            }
            Cast(CastOp::Exact, _, x) if !self.get(x).is_undef() && self.get(x).w[0] > u32::MAX as u64 => {
                return ub("a value of more than 32 bits taken for exactly 32");
            }
            Valid(p, n, size) => {
                let (p, n) = (self.get(p), self.get(n));
                if n.is_undef() {
                    return ub("uninitialized length in `valid`");
                }
                let Some(bytes) = n.w[0].checked_mul(size as u64) else {
                    return ub("more valid elements than there can be");
                };
                if bytes != 0 {
                    self.mem.claim(&p, bytes)?;
                }
                return Ok(Flow::Next);
            }
            Load(ty, p, o, m) => {
                let p = self.get(p);
                let mut v = self.mem.load(ty, &p, o as i64, m.align_log2, m.has(Mem::AHEAD))?;
                if self.watch_pointers && ty.is_ptr() && v.prov == 0 {
                    if let Some(at) = self.mem.unwritten_input(&p, o as i64) {
                        self.wanted.push(at);
                        return Err(Stop::Unsupported("a pointer of the input is needed".into()));
                    }
                }
                if !self.read_as(f, m, &p, o as i64, ty.bytes() as u64)? {
                    v.undef = [u64::MAX; WORDS];
                }
                if m.has(Mem::VOLATILE) {
                    self.trace.push(Event::Volatile(false, ty, if ty.is_ptr() { [0; WORDS] } else { v.w }));
                }
                v
            }
            Store(v, p, o, m) => {
                let (v, p) = (self.get(v), self.get(p));
                self.mem.store(&v, &p, o as i64, m.align_log2)?;
                self.write_as(f, m, &p, o as i64, v.ty.bytes() as u64)?;
                if m.has(Mem::VOLATILE) {
                    self.trace.push(Event::Volatile(true, v.ty, if v.ty.is_ptr() { [0; WORDS] } else { v.w }));
                }
                return Ok(Flow::Next);
            }
            MaskLoad(ty, k, p, o, m) => {
                let (k, p) = (self.get(k), self.get(p));
                let mut v = Val::new(ty, 0);
                for (lane, at) in self.masked(&k, &p, o, m)? {
                    let x = self.mem.load(ty.scalar(), &p, at, 0, m.has(Mem::AHEAD))?;
                    v.set_lane(lane, x.w[0]);
                    let known = self.read_as(f, m, &p, at, ty.scalar_bytes() as u64)?;
                    v.set_lane_undef(lane, if known { x.undef[0] } else { u64::MAX });
                }
                v
            }
            MaskStore(v, k, p, o, m) => {
                let (v, k, p) = (self.get(v), self.get(k), self.get(p));
                for (lane, at) in self.masked(&k, &p, o, m)? {
                    let one = v.ty.scalar();
                    let x = Val::build(one, |_| (v.lane(lane), v.lane_undef(lane)));
                    self.mem.store(&x, &p, at, 0)?;
                    self.write_as(f, m, &p, at, one.bytes() as u64)?;
                }
                return Ok(Flow::Next);
            }
            MemCopy(d, s, l, al) | MemMove(d, s, l, al) => {
                let l = Self::len(self.get(l))?;
                self.burn(l / 32)?;
                self.mem.copy(&self.get(d), &self.get(s), l, al, matches!(n.op, MemMove(..)))?;
                return Ok(Flow::Next);
            }
            MemSet(d, b, l, al) => {
                let l = Self::len(self.get(l))?;
                self.burn(l / 32)?;
                self.mem.fill(&self.get(d), &self.get(b), l, al)?;
                return Ok(Flow::Next);
            }
            MemEq(a, b, l) => {
                let l = Self::len(self.get(l))?;
                self.burn(l / 32)?;
                match self.mem.compare(&self.get(a), &self.get(b), l)? {
                    Some(o) => Val::b1(o.is_eq()),
                    None => Val::uninit(Type::B1),
                }
            }
            MemCmp(a, b, l) => {
                let l = Self::len(self.get(l))?;
                self.burn(l / 32)?;
                match self.mem.compare(&self.get(a), &self.get(b), l)? {
                    Some(o) => Val::i32(o as i32),
                    None => Val::uninit(Type::I32),
                }
            }
            Call(c, args) => return Ok(Flow::Enter(self.resolve(c)?, self.list(f, args))),
            AtomicLoad(ty, p, _) => self.mem.load(ty, &self.get(p), 0, natural(ty), false)?,
            AtomicStore(v, p, _) => {
                let v = self.get(v);
                self.mem.store(&v, &self.get(p), 0, natural(v.ty))?;
                return Ok(Flow::Next);
            }
            AtomicRmw(op, p, v, _) => {
                let (p, v) = (self.get(p), self.get(v));
                let old = self.mem.load(ty, &p, 0, natural(ty), false)?;
                let u = whole(ty, old.undef[0] | v.undef[0]);
                let mut new = Val::build(ty, |_| (sem::rmw(op, ty.scalar_bits(), old.w[0], v.w[0]), if op == RmwOp::Xchg { v.undef[0] } else { u }));
                if op == RmwOp::Xchg {
                    new.prov = v.prov;
                }
                self.mem.store(&new, &p, 0, natural(ty))?;
                old
            }
            CmpXchg(p, e, x, _) => {
                let (p, e, x) = (self.get(p), self.get(e), self.get(x));
                let old = self.mem.load(ty, &p, 0, natural(ty), false)?;
                if old.is_undef() || e.is_undef() {
                    return ub("cmpxchg on an uninitialized value");
                }
                let hit = old.w[0] == e.w[0];
                self.mem.store(if hit { &x } else { &old }, &p, 0, natural(ty))?;
                self.set(Value(r.0 + 1), Val::b1(hit));
                old
            }
            Syscall(l) => {
                let args = self.list(f, l);
                if args.iter().any(|a| a.is_undef()) {
                    return ub("uninitialized syscall argument");
                }
                let nums: Vec<i64> = args.iter().map(|a| a.w[0] as i64).collect();
                let v = self.host.syscall(&mut self.mem, &nums)?;
                let shown = args.iter().map(|a| if a.ty.is_ptr() { 0 } else { a.w[0] as i64 }).collect();
                self.trace.push(Event::Syscall(shown, v));
                Val::i64(v)
            }
            CycleCount => Val::i64(self.host.cycle_count(self.cycles)),
            SwitchStack { to, .. } if self.m.narrow && self.get(to).w[0] == 0 => Val::i64(0),
            SwitchStack { save, to, arg, block } => {
                if block.is_some() {
                    self.thread = Some(self.get(block));
                }
                self.switch_stack(self.get(save), self.get(to), self.get(arg))?;
                return Ok(Flow::Next);
            }
            _ => {
                let (a, b) = eval(f, &n.op, ty, |v| self.get(v))?;
                if n.count == 2 {
                    self.set(Value(r.0 + 1), b);
                }
                a
            }
        };
        self.set(r, out);
        Ok(Flow::Next)
    }

    pub fn thread_block(&mut self) -> Res<Val> {
        if let Some(t) = self.thread {
            return Ok(t);
        }
        let scratch = scratch_size(self.limits.memory);
        let t = self.mem.allocate(Kind::Thread, dream_ir::THREAD_BLOCK_WORDS as u64 * 8, 6, true)?;
        let s = self.mem.allocate(Kind::Thread, scratch, 6, true)?;
        let half = offset(s, scratch as i64 / 2);
        let word = if self.m.narrow { 4 } else { 8 };
        for (k, v) in [(0, t), (1, s), (2, offset(s, scratch as i64)), (6, half), (11, s), (12, half)] {
            self.mem.poke_ptr(t.w[0] + k * word, &v)?;
        }
        self.thread = Some(t);
        Ok(t)
    }

    fn switch_stack(&mut self, save: Val, to: Val, arg: Val) -> Res<()> {
        let narrow = self.m.narrow;
        let (pointer, int, word, align) = if narrow { (Type::PTR32, Type::I32, 4, 2) } else { (Type::PTR, Type::I64, 8, 3) };
        self.mem.store(&Val::pointer(narrow, cont_addr(narrow, self.fiber as u32)), &save, 0, align)?;
        let frames = std::mem::take(&mut self.frames);
        let regs = std::mem::take(&mut self.regs);
        let from = std::mem::replace(&mut self.fibers[self.fiber], Fiber::Parked(frames, regs));
        debug_assert!(matches!(from, Fiber::Running));
        if to.is_undef() {
            return ub("switch to an uninitialized stack pointer");
        }
        if let Some(n) = addr_cont(narrow, to.w[0]) {
            let Some(slot) = self.fibers.get_mut(n as usize) else { return ub("switch to an unknown stack") };
            let Fiber::Parked(frames, regs) = std::mem::replace(slot, Fiber::Resumed) else { return ub("switch to a stack that is not suspended") };
            *slot = Fiber::Running;
            self.frames = frames;
            self.regs = regs;
            self.fiber = n as usize;
            let fr = self.frames.last().unwrap();
            (self.mem.fiber, self.mem.closed) = (self.fiber, fr.closed);
            let f = self.body(fr.func);
            let result = f.insts[f.blocks[fr.block].insts[fr.ip]].first;
            self.set(result, Val { ty: Type::I64, ..arg });
            return Ok(());
        }
        let mut entry = self.mem.load(pointer, &to, word, align, false)?;
        let arm = !entry.is_undef() && entry.w[0] != 0;
        for k in (0..if arm { 20 } else { 6 }).filter(|k| !arm || *k != 1) {
            let w = self.mem.load(int, &to, k * word, align, false)?;
            if w.is_undef() || w.w[0] != 0 {
                return ub("switch to a stack that was not prepared");
            }
        }
        if !arm {
            entry = self.mem.load(pointer, &to, 6 * word, align, false)?;
        }
        let Some(f) = addr_func(narrow, entry.w[0]).filter(|f| !entry.is_undef() && (f.0 as usize) < self.m.decls.len()) else { return ub("a prepared stack does not hold a function address") };
        let ps = &self.m.decls[f].sig.params;
        let [p] = &ps[..] else { return ub("the entry function of a switched stack takes one argument") };
        self.fiber = self.fibers.len();
        self.fibers.push(Fiber::Running);
        self.mem.fiber = self.fiber;
        if self.enter(f, vec![Val { ty: p.ty, prov: 0, ..arg }])?.is_some() {
            return Err(Stop::Unsupported("a switched stack enters a function without a body".into()));
        }
        self.frames.last_mut().unwrap().ip = usize::MAX;
        Ok(())
    }
}

