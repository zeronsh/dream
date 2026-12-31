use crate::hidden;
use crate::memory::*;
use crate::pure::{active_lanes, eval, natural, quick, whole};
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
            Some(function) if let Some(variable) = function.strip_suffix("@variables_of_the_program") => format!("the program uses the variable `{variable}`, which exists only while it runs"),
            Some(function) => match function.split_once('@') {
                Some((function, library)) => format!("the program calls the C function `{function}` of the library `{library}`, which only a compiled program can do"),
                None => format!("the program calls the C function `{function}`, which only a compiled program can do"),
            },
            None if name.starts_with("asm.") => "the program runs the instructions of an `asm` function, which only a compiled program can do".to_string(),
            None => format!("call of @{name}, which has no body"),
        }))
    }
}
pub struct NoHost;
impl Host for NoHost {}

const NARROW: u32 = u32::MAX;

struct Plan {
    wide: Vec<u32>,
    wides: usize,
    is_too_wide: bool,
}
impl Plan {
    fn new(f: &Function) -> Plan {
        let mut wides = 0;
        let place = |v: &ValueData| {
            if v.ty.bytes() <= 8 {
                return NARROW;
            }
            wides += 1;
            wides - 1
        };
        let wide: Vec<u32> = f.values.iter().map(place).collect();
        Plan { wide, wides: wides as usize, is_too_wide: f.values.iter().any(|v| v.ty.bytes() > MAX_VALUE_BYTES) }
    }
}

#[derive(Clone, Copy)]
struct Upper {
    w: [u64; WORDS - 1],
    undef: [u64; WORDS - 1],
}
impl Upper {
    const ZERO: Upper = Upper { w: [0; WORDS - 1], undef: [0; WORDS - 1] };
    fn of(v: &Val) -> Upper {
        Upper { w: v.w[1..].try_into().unwrap(), undef: v.undef[1..].try_into().unwrap() }
    }
    fn under(&self, low: Small) -> Val {
        let mut v = low.val();
        v.w[1..].copy_from_slice(&self.w);
        v.undef[1..].copy_from_slice(&self.undef);
        v
    }
}

#[derive(Default)]
struct Moved {
    low: Vec<Small>,
    high: Vec<(u32, Upper)>,
}
impl Moved {
    fn clear(&mut self) {
        self.low.clear();
        self.high.clear();
    }
    fn push(&mut self, v: &Val) {
        if v.ty.bytes() > 8 {
            self.high.push((self.low.len() as u32, Upper::of(v)));
        }
        self.low.push(v.small());
    }
    fn high(&self, k: usize) -> Upper {
        self.high.iter().find(|h| h.0 == k as u32).map_or(Upper::ZERO, |h| h.1)
    }
    fn vals(&self) -> Vec<Val> {
        self.low.iter().enumerate().map(|(k, low)| if low.ty().bytes() > 8 { self.high(k).under(*low) } else { low.val() }).collect()
    }
}

#[derive(Default)]
struct Stack {
    frames: Vec<Frame>,
    regs: Vec<Small>,
    wide: Vec<Upper>,
    slots: Vec<Small>,
    guarded: Vec<u32>,
}

struct Frame {
    func: FuncId,
    block: Block,
    ip: usize,
    regs: usize,
    wide: usize,
    slots: usize,
    guarded: usize,
    has_wide: bool,
    uid: u64,
    alias_log: FxHashMap<(u32, u64), u32>,
    pure_before: u64,
    closed: u64,
    growing: Option<Box<Growing>>,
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
    Parked(Stack),
    Resumed,
}

pub struct Machine<'m> {
    pub(crate) m: &'m Module,
    pub mem: Memory,
    pub limits: Limits,
    pub fuel: u64,
    pub trace: Vec<Event>,
    host: Box<dyn Host + 'm>,
    hooked: FxHashSet<FuncId>,
    globals: Vec<Val>,
    stack: Stack,
    moved: Moved,
    plans: Vec<Option<Box<Plan>>>,
    stopped: Vec<(FuncId, Span)>,
    fibers: Vec<Fiber>,
    fiber: usize,
    uid: u64,
    thread: Option<Val>,
    replaced: Option<(FuncId, &'m Function)>,
    pub watch_pointers: bool,
    pub(crate) hides: bool,
    pub wanted: Vec<(u32, u32)>,
}

enum Flow {
    Next,
    Enter(FuncId),
    Switched,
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
            stack: Stack::default(),
            moved: Moved::default(),
            plans: m.decls.iter().map(|_| None).collect(),
            stopped: vec![],
            fibers: vec![Fiber::Running],
            fiber: 0,
            uid: 0,
            thread: None,
            replaced: None,
            watch_pointers: false,
            hides: false,
            wanted: vec![],
        })
    }
    pub fn replace(&mut self, id: FuncId, f: &'m Function) {
        self.replaced = Some((id, f));
        self.plans[id.0 as usize] = None;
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
        let r = self.run(f, args);
        let at = if r.is_ok() { String::new() } else { self.position() };
        let span = self.current_span();
        self.stopped = (0..self.stack.frames.len()).rev().map(|i| (self.stack.frames[i].func, self.span_in(i))).collect();
        self.stack = Stack::default();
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
        let Some(fr) = self.stack.frames.last() else { return String::new() };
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
        self.stack.frames.len().checked_sub(1).map_or(Span::NONE, |i| self.span_in(i))
    }
    fn span_in(&self, i: usize) -> Span {
        let fr = &self.stack.frames[i];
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

    fn by_host(&mut self, id: FuncId) -> Res<bool> {
        let args = self.moved.vals();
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
        self.moved.clear();
        vals.iter().for_each(|v| self.moved.push(v));
        Ok(r.is_ok())
    }

    fn enter(&mut self, id: FuncId) -> Res<Option<bool>> {
        let f = match self.body_of(id) {
            Some(f) if self.hooked.is_empty() || !self.hooked.contains(&id) => f,
            _ => return self.by_host(id).map(Some),
        };
        if self.stack.frames.len() as u32 >= self.limits.depth {
            return Err(Stop::Trap(TrapCode::StackOverflow));
        }
        let plan = self.plans[id.0 as usize].get_or_insert_with(|| Box::new(Plan::new(f)));
        if plan.is_too_wide {
            return Err(Stop::Unsupported(format!("@{} uses vectors wider than {MAX_VALUE_BYTES} bytes", self.m.decls[id].name)));
        }
        let Stack { regs, wide, slots, guarded, .. } = &mut self.stack;
        let (first_reg, first_wide, first_slot, first_guarded) = (regs.len(), wide.len(), slots.len(), guarded.len());
        self.uid += 1;
        self.mem.now = self.uid;
        for (a, p) in self.moved.low.iter_mut().zip(&f.sig.params) {
            *a = a.typed(p.ty);
            if !p.ty.is_ptr() {
                continue;
            }
            if p.flags & (Param::NONNULL | Param::NOALIAS | Param::READONLY) != 0 && a.is_undef() {
                return ub("uninitialized pointer passed to an attributed parameter");
            }
            if p.has(Param::NONNULL) && a.w == 0 {
                return ub("null passed to a nonnull parameter");
            }
            if a.w & ((1 << p.pointer_align_log2()) - 1) != 0 {
                return ub("misaligned pointer passed to an aligned parameter");
            }
            if p.deref > 0 {
                self.mem.check_deref(a, p.deref as u64, p.align_log2)?;
            }
            if p.has(Param::NOALIAS | Param::READONLY | Param::CTX) {
                guarded.extend(self.mem.protect(self.uid, a, p.flags, p.deref)?);
            }
        }
        let pure_before = self.mem.pure_since;
        if f.attrs.pure_ && pure_before == u64::MAX {
            self.mem.pure_since = self.uid;
        }
        for s in f.slots.iter() {
            slots.push(self.mem.allocate(Kind::Slot, s.size as u64, s.align_log2, true)?.small());
        }
        regs.resize(first_reg + f.values.len(), Small::ZERO);
        wide.resize(first_wide + plan.wides, Upper::ZERO);
        for (k, (v, a)) in f.blocks[Function::ENTRY].params.iter().zip(&self.moved.low).enumerate() {
            regs[first_reg + v.0 as usize] = *a;
            if plan.wide[v.0 as usize] != NARROW {
                wide[first_wide + plan.wide[v.0 as usize] as usize] = self.moved.high(k);
            }
        }
        let has_wide = plan.wides > 0;
        let growing = if f.attrs.grows == 0 { None } else { self.growing(f.attrs.grows as u64, &self.moved.vals())?.map(Box::new) };
        let closed = if f.attrs.inline == Inline::Never { self.uid } else { self.stack.frames.last().map_or(0, |fr| fr.closed) };
        self.stack.frames.push(Frame {
            func: id,
            block: Function::ENTRY,
            ip: 0,
            regs: first_reg,
            wide: first_wide,
            slots: first_slot,
            guarded: first_guarded,
            has_wide,
            uid: self.uid,
            alias_log: FxHashMap::default(),
            pure_before,
            closed,
            growing,
        });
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
    fn grown(&mut self) -> Res<()> {
        let Some(g) = self.stack.frames.last_mut().unwrap().growing.take() else { return Ok(()) };
        let kept = self.keeps_what_it_promised(&g, &self.moved.vals());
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
        let fr = self.stack.frames.pop().unwrap();
        if fr.growing.is_some() {
            self.mem.end_growing();
        }
        for id in self.stack.guarded.drain(fr.guarded..) {
            self.mem.unprotect(fr.uid, id);
        }
        for s in self.stack.slots.drain(fr.slots..) {
            self.mem.release(s.w)?;
        }
        self.mem.pure_since = fr.pure_before;
        self.mem.closed = self.stack.frames.last().map_or(0, |fr| fr.closed);
        self.stack.regs.truncate(fr.regs);
        self.stack.wide.truncate(fr.wide);
        Ok(())
    }

    #[inline]
    pub(crate) fn small(&self, v: Value) -> Small {
        self.stack.regs[self.stack.frames.last().unwrap().regs + v.0 as usize]
    }
    #[inline]
    pub(crate) fn set_small(&mut self, v: Value, x: Small) {
        let base = self.stack.frames.last().unwrap().regs;
        self.stack.regs[base + v.0 as usize] = x;
    }
    #[inline]
    fn upper(&self, v: Value) -> Option<usize> {
        let fr = self.stack.frames.last().unwrap();
        if !fr.has_wide {
            return None;
        }
        let place = self.plans[fr.func.0 as usize].as_ref().unwrap().wide[v.0 as usize];
        (place != NARROW).then(|| fr.wide + place as usize)
    }
    fn get(&self, v: Value) -> Val {
        let low = self.small(v);
        match self.upper(v) {
            Some(place) => self.stack.wide[place].under(low),
            None => low.val(),
        }
    }
    fn set(&mut self, v: Value, x: Val) {
        if let Some(place) = self.upper(v) {
            self.stack.wide[place] = Upper::of(&x);
        }
        self.set_small(v, x.small());
    }
    #[inline]
    fn gather(&mut self, f: &Function, l: List<Value>) {
        let fr = self.stack.frames.last().unwrap();
        let regs = &self.stack.regs[fr.regs..];
        if !fr.has_wide {
            self.moved.low.extend(f.vals[l].iter().map(|v| regs[v.0 as usize]));
            return;
        }
        for &v in &f.vals[l] {
            if let Some(place) = self.upper(v) {
                self.moved.high.push((self.moved.low.len() as u32, self.stack.wide[place]));
            }
            self.moved.low.push(regs[v.0 as usize]);
        }
    }
    fn collect(&mut self, f: &Function, l: List<Value>) {
        self.moved.clear();
        self.gather(f, l);
    }
    fn put(&mut self, k: usize, v: Value) {
        self.set_small(v, self.moved.low[k]);
        if let Some(place) = self.upper(v) {
            self.stack.wide[place] = self.moved.high(k);
        }
    }
    #[inline]
    fn goto(&mut self, f: &'m Function, t: Target) {
        let fr = self.stack.frames.last_mut().unwrap();
        if !fr.has_wide {
            let regs = &mut self.stack.regs[fr.regs..];
            let params = &f.blocks[t.block].params;
            match (&f.vals[t.args], &params[..]) {
                ([], _) | (_, []) => {}
                ([a, ..], [p]) | ([a], [p, ..]) => regs[p.0 as usize] = regs[a.0 as usize],
                (args, params) => {
                    self.moved.low.clear();
                    self.moved.low.extend(args.iter().map(|v| regs[v.0 as usize]));
                    params.iter().zip(&self.moved.low).for_each(|(p, v)| regs[p.0 as usize] = *v);
                }
            }
            fr.block = t.block;
            fr.ip = 0;
            return;
        }
        self.moved.clear();
        self.goto_with(f, t);
    }
    fn goto_with(&mut self, f: &'m Function, t: Target) {
        self.gather(f, t.args);
        let params = &f.blocks[t.block].params;
        let fr = self.stack.frames.last_mut().unwrap();
        if fr.has_wide {
            for (k, p) in params.iter().take(self.moved.low.len()).enumerate() {
                self.put(k, *p);
            }
        } else {
            let regs = &mut self.stack.regs[fr.regs..];
            params.iter().zip(&self.moved.low).for_each(|(p, v)| regs[p.0 as usize] = *v);
        }
        let fr = self.stack.frames.last_mut().unwrap();
        fr.block = t.block;
        fr.ip = 0;
    }
    fn deliver(&mut self, is_ok: bool) -> Res<Option<Outcome>> {
        let Some(fr) = self.stack.frames.last() else {
            if self.fiber != 0 {
                return ub("the entry function of a switched stack returned");
            }
            return Ok(Some(self.outcome(is_ok)));
        };
        let f = self.body(fr.func);
        let bd = &f.blocks[fr.block];
        if let Some(&i) = bd.insts.get(fr.ip) {
            self.stack.frames.last_mut().unwrap().ip += 1;
            if !is_ok {
                return ub("a called function failed without an invoke");
            }
            for (k, d) in f.insts[i].results().enumerate() {
                if k < self.moved.low.len() {
                    self.put(k, d);
                } else {
                    self.set(d, Val::uninit(f.values[d].ty));
                }
            }
        } else {
            let Term::Invoke { ok, err, .. } = bd.term else { return ub("a return arrived at a block that was not calling") };
            self.goto_with(f, if is_ok { ok } else { err });
        }
        Ok(None)
    }
    fn outcome(&self, is_ok: bool) -> Outcome {
        if is_ok { Outcome::Returned(self.moved.vals()) } else { Outcome::Failed(self.moved.vals()) }
    }

    fn run(&mut self, f: FuncId, args: &[Val]) -> Res<Outcome> {
        if !args.iter().map(|a| a.ty).eq(self.m.decls[f].sig.params.iter().map(|p| p.ty)) {
            return Err(Stop::Unsupported(format!("wrong argument types for @{}", self.m.decls[f].name)));
        }
        self.moved.clear();
        args.iter().for_each(|a| self.moved.push(a));
        if let Some(is_ok) = self.enter(f)? {
            return Ok(self.outcome(is_ok));
        }
        loop {
            if let Some(end) = if self.hides { self.stretch::<true>()? } else { self.stretch::<false>()? } {
                return Ok(end);
            }
        }
    }
    fn stretch<const HIDES: bool>(&mut self) -> Res<Option<Outcome>> {
        let fr = self.stack.frames.last().unwrap();
        let (f, base) = (self.body(fr.func), fr.regs);
        loop {
            let fr = self.stack.frames.last().unwrap();
            let bd = &f.blocks[fr.block];
            let mut ip = fr.ip;
            while let Some(&i) = bd.insts.get(ip) {
                let done = self.burn(1).and_then(|_| if HIDES && self.kept_hidden(f, i)? { Ok(true) } else { self.directly(f, i, base) });
                if matches!(done, Ok(true)) {
                    ip += 1;
                    continue;
                }
                self.stack.frames.last_mut().unwrap().ip = ip;
                done?;
                match self.step(f, i)? {
                    Flow::Next => ip += 1,
                    Flow::Switched => {
                        let fr = self.stack.frames.last_mut().unwrap();
                        fr.ip = fr.ip.wrapping_add(1);
                        return Ok(None);
                    }
                    Flow::Enter(id) => {
                        let Some(is_ok) = self.enter(id)? else { return Ok(None) };
                        self.deliver(is_ok)?;
                        ip += 1;
                    }
                }
            }
            self.stack.frames.last_mut().unwrap().ip = ip;
            self.burn(1)?;
            if HIDES && self.chooses_by_an_address(f, &bd.term) {
                return hidden::decides();
            }
            match bd.term {
                Term::None => return ub("unterminated block"),
                Term::Jump(t) => self.goto(f, t),
                Term::Br { cond, then, els, .. } => {
                    let c = self.small(cond);
                    if c.is_undef() {
                        return ub("branch on an uninitialized value");
                    }
                    self.goto(f, if c.w != 0 { then } else { els });
                }
                Term::Switch { val, cases, default } => {
                    let v = self.small(val);
                    if v.is_undef() {
                        return ub("switch on an uninitialized value");
                    }
                    let m = sem::mask(v.ty().scalar_bits());
                    let t = f.cases[cases].iter().find(|(c, _)| *c as u64 & m == v.w).map_or(default, |(_, t)| *t);
                    self.goto(f, t);
                }
                Term::Ret(l) => {
                    self.collect(f, l);
                    self.grown()?;
                    self.leave()?;
                    return self.deliver(true);
                }
                Term::Fail(l) => {
                    self.collect(f, l);
                    self.leave()?;
                    return self.deliver(false);
                }
                Term::Invoke { callee, args, .. } => {
                    let id = self.resolve(callee)?;
                    self.collect(f, args);
                    let Some(is_ok) = self.enter(id)? else { return Ok(None) };
                    self.deliver(is_ok)?;
                }
                Term::TailCall(callee, args) => {
                    let id = self.resolve(callee)?;
                    self.collect(f, args);
                    self.leave()?;
                    return match self.enter(id)? {
                        Some(is_ok) => self.deliver(is_ok),
                        None => Ok(None),
                    };
                }
                Term::Trap(c) => return Err(Stop::Trap(c)),
                Term::Unreachable => return ub("reached `unreachable`"),
            }
        }
    }
    #[inline]
    fn burn(&mut self, n: u64) -> Res<()> {
        if self.fuel < n {
            self.fuel = 0;
            return Err(Stop::Fuel);
        }
        self.fuel -= n;
        Ok(())
    }
    fn resolve(&self, c: Callee) -> Res<FuncId> {
        match c {
            Callee::Func(f) => Ok(f),
            Callee::Indirect(v, s) => {
                let p = self.small(v);
                if p.is_undef() {
                    return ub("call through an uninitialized pointer");
                }
                let Some(f) = addr_func(self.m.narrow, p.w).filter(|f| (f.0 as usize) < self.m.decls.len()) else { return ub("call through a pointer that is not a function") };
                let (d, s) = (&self.m.decls[f].sig, &self.m.sigs[s]);
                if !can_be_called_as(d, s) {
                    return ub("indirect call with a signature that differs from the callee's");
                }
                Ok(f)
            }
        }
    }

    fn alias(&mut self, f: &Function, mem: Mem, p: &Small, off: i64, len: u64, write: bool) -> Res<()> {
        if mem.has(Mem::APART)
            && let Some(k) = f.sig.params.iter().position(|p| p.has(Param::CTX))
        {
            let context = self.mem.absolute(&self.small(f.blocks[Function::ENTRY].params[k]), 0);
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
        let log = &mut self.stack.frames.last_mut().unwrap().alias_log;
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
    fn write_as(&mut self, f: &Function, mem: Mem, p: &Small, off: i64, len: u64) -> Res<()> {
        self.alias(f, mem, p, off, len, true)?;
        if mem.has(Mem::PLAIN) { self.mem.mark_plain(p, off, len) } else { Ok(()) }
    }
    fn read_as(&mut self, f: &Function, mem: Mem, p: &Small, off: i64, len: u64) -> Res<bool> {
        self.alias(f, mem, p, off, len, false)?;
        if mem.has(Mem::INVARIANT) {
            let fr = self.stack.frames.last().unwrap();
            let id = self.mem.mark_invariant(fr.uid, p, off, len)?;
            if !self.stack.guarded[fr.guarded..].contains(&id) {
                self.stack.guarded.push(id);
            }
        }
        if !mem.has(Mem::HEADER) || !self.mem.is_plain(p, off, len)? {
            return Ok(true);
        }
        if mem.has(Mem::AHEAD) { Ok(false) } else { ub("the header of an owner is read where a plain value was written") }
    }
    fn masked(&self, mask: &Val, p: &Small, off: i32, mem: Mem) -> Res<impl Iterator<Item = (u32, i64)> + use<>> {
        let active = active_lanes(mask)?;
        if active != 0 && self.mem.absolute(p, off as i64) & ((1 << mem.align_log2) - 1) != 0 {
            return ub("misaligned masked access");
        }
        let (n, off) = (mask.ty.scalar_bytes() as i64, off as i64);
        Ok((0..mask.ty.lanes()).filter(move |k| active >> k & 1 != 0).map(move |k| (k, off + k as i64 * n)))
    }
    fn len(v: Small) -> Res<u64> {
        if v.is_undef() { ub("uninitialized length") } else { Ok(v.w) }
    }

    #[inline(always)]
    fn directly(&mut self, f: &'m Function, i: InstId, base: usize) -> Res<bool> {
        use Inst::*;
        let n = &f.insts[i];
        let regs = &mut self.stack.regs[base..];
        let reg = |v: Value| regs[v.0 as usize];
        let out = match n.op {
            Check(c, code) => {
                let c = reg(c);
                if c.is_undef() {
                    return ub("check of an uninitialized value");
                }
                if c.w == 0 {
                    return Err(Stop::Trap(code));
                }
                return Ok(true);
            }
            GlobalAddr(g, o) => self.globals[g.0 as usize].small().moved(o as i64),
            SlotAddr(s, o) => self.stack.slots[self.stack.frames.last().unwrap().slots + s.0 as usize].moved(o as i64),
            Load(ty, p, o, m) if !ty.is_vector() && !m.has(Mem::VOLATILE) && !m.reads_beyond_in_page() && !self.watch_pointers => {
                let p = reg(p);
                let mut v = self.mem.load_small(ty, p, o as i64, m.align_log2, m.has(Mem::AHEAD))?;
                if (m.flags & (Mem::INVARIANT | Mem::HEADER | Mem::APART) != 0 || !m.alias.is_none()) && !self.read_as(f, m, &p, o as i64, ty.bytes() as u64)? {
                    v.undef = u64::MAX;
                }
                v
            }
            Store(v, p, o, m) if !f.ty(v).is_vector() && !m.has(Mem::VOLATILE) => {
                let (v, p) = (reg(v), reg(p));
                self.mem.store_small(v, p, o as i64, m.align_log2)?;
                if m.flags & (Mem::PLAIN | Mem::APART) != 0 || !m.alias.is_none() {
                    self.write_as(f, m, &p, o as i64, v.ty().bytes() as u64)?;
                }
                return Ok(true);
            }
            _ if n.count == 0 => return Ok(false),
            _ => return quick(&n.op, f.ty(n.first), n.first, regs),
        };
        self.stack.regs[base + n.first.0 as usize] = out;
        Ok(true)
    }

    fn step(&mut self, f: &'m Function, i: InstId) -> Res<Flow> {
        use Inst::*;
        let n = &f.insts[i];
        let r = n.first;
        let ty = if n.count > 0 { f.ty(r) } else { Type::B1 };
        let out = match n.op {
            Nop | Prefetch(_) | Pause | Fence(_) => return Ok(Flow::Next),
            FuncAddr(g) => Val::pointer(self.m.narrow, func_addr(self.m.narrow, g)),
            ThreadPtr => self.thread_block()?,
            Assume(c) => {
                let c = self.small(c);
                if c.is_undef() || c.w == 0 {
                    return ub("assumption violated");
                }
                return Ok(Flow::Next);
            }
            Cast(CastOp::Exact, _, x) if !self.small(x).is_undef() && self.small(x).w > u32::MAX as u64 => {
                return ub("a value of more than 32 bits taken for exactly 32");
            }
            Valid(p, n, size) => {
                let (p, n) = (self.small(p), self.small(n));
                if n.is_undef() {
                    return ub("uninitialized length in `valid`");
                }
                let Some(bytes) = n.w.checked_mul(size as u64) else {
                    return ub("more valid elements than there can be");
                };
                if bytes != 0 {
                    self.mem.claim(&p, bytes)?;
                }
                return Ok(Flow::Next);
            }
            Load(ty, p, o, m) if m.has(Mem::ASKS) => {
                let v = self.mem.load(ty, &self.small(p), o as i64, m.align_log2, false)?;
                Val::new(ty, !v.is_undef() as u64)
            }
            Load(ty, p, o, m) if m.reads_beyond_in_page() => self.mem.load_in_page(ty, self.small(p), o as i64)?,
            Load(ty, p, o, m) => {
                let p = self.small(p);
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
                let (v, p) = (self.get(v), self.small(p));
                self.mem.store(&v, &p, o as i64, m.align_log2)?;
                self.write_as(f, m, &p, o as i64, v.ty.bytes() as u64)?;
                if m.has(Mem::VOLATILE) {
                    self.trace.push(Event::Volatile(true, v.ty, if v.ty.is_ptr() { [0; WORDS] } else { v.w }));
                }
                return Ok(Flow::Next);
            }
            MaskLoad(ty, k, p, o, m) => {
                let (k, p) = (self.get(k), self.small(p));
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
                let (v, k, p) = (self.get(v), self.get(k), self.small(p));
                for (lane, at) in self.masked(&k, &p, o, m)? {
                    let one = v.ty.scalar();
                    let x = Val::build(one, |_| (v.lane(lane), v.lane_undef(lane)));
                    self.mem.store(&x, &p, at, 0)?;
                    self.write_as(f, m, &p, at, one.bytes() as u64)?;
                }
                return Ok(Flow::Next);
            }
            MemCopy(d, s, l, al) | MemMove(d, s, l, al) => {
                let l = Self::len(self.small(l))?;
                self.burn(l / 32)?;
                self.mem.copy(&self.small(d), &self.small(s), l, al, matches!(n.op, MemMove(..)))?;
                return Ok(Flow::Next);
            }
            MemSet(d, b, l, al) => {
                let l = Self::len(self.small(l))?;
                self.burn(l / 32)?;
                self.mem.fill(&self.small(d), self.small(b), l, al)?;
                return Ok(Flow::Next);
            }
            MemEq(a, b, l) => {
                let l = Self::len(self.small(l))?;
                self.burn(l / 32)?;
                match self.mem.compare(&self.small(a), &self.small(b), l)? {
                    Some(o) => Val::b1(o.is_eq()),
                    None => Val::uninit(Type::B1),
                }
            }
            MemCmp(a, b, l) => {
                let l = Self::len(self.small(l))?;
                self.burn(l / 32)?;
                match self.mem.compare(&self.small(a), &self.small(b), l)? {
                    Some(o) => Val::i32(o as i32),
                    None => Val::uninit(Type::I32),
                }
            }
            Call(c, args) => {
                let id = self.resolve(c)?;
                self.collect(f, args);
                return Ok(Flow::Enter(id));
            }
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
                self.collect(f, l);
                let args = self.moved.vals();
                if args.iter().any(|a| a.is_undef()) {
                    return ub("uninitialized syscall argument");
                }
                let nums: Vec<i64> = args.iter().map(|a| a.w[0] as i64).collect();
                let v = self.host.syscall(&mut self.mem, &nums)?;
                let shown = args.iter().map(|a| if a.ty.is_ptr() { 0 } else { a.w[0] as i64 }).collect();
                self.trace.push(Event::Syscall(shown, v));
                Val::i64(v)
            }
            Privileged(..) => return ub("an instruction that only a program without an operating system may use"),
            CycleCount => Val::i64(self.host.cycle_count((self.limits.fuel - self.fuel) as i64)),
            SwitchStack { to, .. } if self.m.narrow && self.small(to).w == 0 => Val::i64(0),
            SwitchStack { save, to, arg, block } => {
                if block.is_some() {
                    self.thread = Some(self.get(block));
                }
                self.switch_stack(self.get(save), self.get(to), self.get(arg))?;
                return Ok(Flow::Switched);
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
        let at = |by: u64| s.small().moved(by as i64).val();
        let half = at(scratch / 2);
        let word = if self.m.narrow { 4 } else { 8 };
        for (k, v) in [(0, t), (WRITE_WORD, s), (END_WORD, at(scratch)), (OTHER_WORD, half), (MIDDLE_WORD, half), (SCRATCH_START_WORD, s)] {
            self.mem.poke_ptr(t.w[0] + k as u64 * word, &v)?;
        }
        self.thread = Some(t);
        Ok(t)
    }

    fn switch_stack(&mut self, save: Val, to: Val, arg: Val) -> Res<()> {
        let narrow = self.m.narrow;
        let (pointer, word, align) = if narrow { (Type::PTR32, 4, 2) } else { (Type::PTR, 8, 3) };
        self.mem.store(&Val::pointer(narrow, cont_addr(narrow, self.fiber as u32)), &save, 0, align)?;
        let stack = std::mem::take(&mut self.stack);
        let from = std::mem::replace(&mut self.fibers[self.fiber], Fiber::Parked(stack));
        debug_assert!(matches!(from, Fiber::Running));
        if to.is_undef() {
            return ub("switch to an uninitialized stack pointer");
        }
        if let Some(n) = addr_cont(narrow, to.w[0]) {
            let Some(slot) = self.fibers.get_mut(n as usize) else { return ub("switch to an unknown stack") };
            let Fiber::Parked(stack) = std::mem::replace(slot, Fiber::Resumed) else { return ub("switch to a stack that is not suspended") };
            *slot = Fiber::Running;
            self.stack = stack;
            self.fiber = n as usize;
            let fr = self.stack.frames.last().unwrap();
            (self.mem.fiber, self.mem.closed) = (self.fiber, fr.closed);
            let f = self.body(fr.func);
            let result = f.insts[f.blocks[fr.block].insts[fr.ip]].first;
            self.set(result, Val { ty: Type::I64, ..arg });
            return Ok(());
        }
        let mut entry = self.mem.load(pointer, &to, 0, align, false)?;
        for k in 1..WORDS_OF_NEW_STACK as i64 {
            if !entry.is_undef() && entry.w[0] == 0 {
                entry = self.mem.load(pointer, &to, k * word, align, false)?;
            }
        }
        let Some(f) = addr_func(narrow, entry.w[0]).filter(|f| !entry.is_undef() && (f.0 as usize) < self.m.decls.len()) else { return ub("a prepared stack does not hold a function address") };
        let ps = &self.m.decls[f].sig.params;
        let [p] = &ps[..] else { return ub("the entry function of a switched stack takes one argument") };
        self.fiber = self.fibers.len();
        self.fibers.push(Fiber::Running);
        self.mem.fiber = self.fiber;
        self.moved.clear();
        self.moved.push(&Val { ty: p.ty, prov: 0, ..arg });
        if self.enter(f)?.is_some() {
            return Err(Stop::Unsupported("a switched stack enters a function without a body".into()));
        }
        self.stack.frames.last_mut().unwrap().ip = usize::MAX;
        Ok(())
    }
}

