use crate::memory::*;
use crate::sem;
use crate::val::*;
use dream_base::{FxHashMap, FxHashSet, List, Span};
use dream_ir::*;

#[derive(Clone, PartialEq, Debug)]
pub enum Event {
    Syscall(Vec<i64>, i64),
    Extern(FuncId, Vec<u64>),
    Volatile(bool, Type, [u64; 4]),
}

pub trait Host {
    fn syscall(&mut self, _mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        Err(Stop::Unsupported(format!("syscall {} without a host", args[0])))
    }
    fn call(&mut self, _mem: &mut dyn HostMem, _f: FuncId, name: &str, _args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        Err(Stop::Unsupported(format!("call of @{name}, which has no body")))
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
    regs: Vec<Val>,
    fibers: Vec<Fiber>,
    fiber: usize,
    uid: u64,
    thread: Option<Val>,
    cycles: i64,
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
        let mut mem = Memory::new(limits.memory);
        mem.track_stamps = m.bodies.iter().flatten().any(|f| f.insts.iter().any(|n| matches!(n.op, Inst::Load(.., a) if a.has(Mem::INVARIANT))));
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
                    Sym::Func(f) => Val::ptr(func_addr(f)),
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
            regs: vec![],
            fibers: vec![Fiber::Running],
            fiber: 0,
            uid: 0,
            thread: None,
            cycles: 0,
        })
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
        self.frames.clear();
        self.regs.clear();
        self.fibers = vec![Fiber::Running];
        self.fiber = 0;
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
    fn current_span(&self) -> Span {
        let Some(fr) = self.frames.last() else { return Span::NONE };
        let f = self.body(fr.func);
        match f.blocks[fr.block].insts.get(fr.ip) {
            Some(&i) => f.spans[i],
            None => f.blocks[fr.block].term_span,
        }
    }
    fn body(&self, f: FuncId) -> &'m Function {
        self.m.bodies[f].as_ref().unwrap()
    }

    fn enter(&mut self, id: FuncId, mut args: Vec<Val>) -> Res<Option<Result<Vec<Val>, Vec<Val>>>> {
        let f = match &self.m.bodies[id] {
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
            if !p.ty.is_ptr() {
                continue;
            }
            if p.flags & (Param::NONNULL | Param::NOALIAS | Param::READONLY) != 0 && a.is_undef() {
                return ub("uninitialized pointer passed to an attributed parameter");
            }
            if p.has(Param::NONNULL) && a.w[0] == 0 {
                return ub("null passed to a nonnull parameter");
            }
            if p.align_log2 > 0 && a.w[0] & ((1 << p.align_log2) - 1) != 0 {
                return ub("misaligned pointer passed to an aligned parameter");
            }
            if p.deref > 0 {
                self.mem.check_deref(a, p.deref as u64, p.align_log2)?;
            }
            if p.flags & (Param::NOALIAS | Param::READONLY) != 0 {
                guarded.extend(self.mem.protect(self.uid, a, p.has(Param::NOALIAS), p.has(Param::READONLY), p.deref));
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
        self.regs.resize(regs + f.values.len(), Val::new(Type::B1, 0));
        for (v, a) in f.blocks[Function::ENTRY].params.iter().zip(&args) {
            self.regs[regs + v.0 as usize] = *a;
        }
        self.frames.push(Frame { func: id, block: Function::ENTRY, ip: 0, regs, uid: self.uid, slots, guarded, alias_log: FxHashMap::default(), pure_before });
        Ok(None)
    }
    fn leave(&mut self) -> Res<()> {
        let fr = self.frames.pop().unwrap();
        for id in &fr.guarded {
            self.mem.unprotect(fr.uid, *id);
        }
        for s in &fr.slots {
            self.mem.release(s.w[0])?;
        }
        self.mem.pure_since = fr.pure_before;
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
        let Some(fr) = self.frames.last_mut() else {
            if self.fiber != 0 {
                return ub("the entry function of a switched stack returned");
            }
            return Ok(Some(match r {
                Ok(v) => Outcome::Returned(v),
                Err(v) => Outcome::Failed(v),
            }));
        };
        let f = self.m.bodies[fr.func].as_ref().unwrap();
        let bd = &f.blocks[fr.block];
        if let Some(&i) = bd.insts.get(fr.ip) {
            fr.ip += 1;
            let Ok(vals) = r else { return ub("a called function failed without an invoke") };
            for (d, v) in f.insts[i].results().zip(vals) {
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
                let Some(f) = addr_func(p.w[0]).filter(|f| (f.0 as usize) < self.m.decls.len()) else { return ub("call through a pointer that is not a function") };
                let (d, s) = (&self.m.decls[f].sig, &self.m.sigs[s]);
                if !d.params.iter().map(|p| p.ty).eq(s.params.iter().map(|p| p.ty)) || d.rets != s.rets || d.errs != s.errs {
                    return ub("indirect call with a signature that differs from the callee's");
                }
                Ok(f)
            }
        }
    }

    fn alias(&mut self, f: &Function, mem: Mem, p: &Val, off: i64, len: u64, write: bool) -> Res<()> {
        if mem.alias.is_none() {
            return Ok(());
        }
        let domain = f.alias[mem.alias];
        let at = self.mem.absolute(p, off);
        let log = &mut self.frames.last_mut().unwrap().alias_log;
        let entry = mem.alias.0 << 1 | write as u32;
        for a in at..at + len {
            let e = log.entry((domain, a)).or_insert(entry);
            let same = *e != MANY_READERS && *e >> 1 == mem.alias.0;
            if same {
                *e |= write as u32;
            } else if write || (*e != MANY_READERS && *e & 1 != 0) {
                return ub("alias classes violated: disjoint classes of one domain access the same memory");
            } else {
                *e = MANY_READERS;
            }
        }
        Ok(())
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
            Nop | Prefetch(_) | Fence(_) => return Ok(Flow::Next),
            Iconst(ty, v) => Val::new(ty, v as u64 & sem::mask(ty.scalar_bits())),
            Fconst(ty, b) => Val::new(ty, b & sem::mask(ty.scalar_bits())),
            Vconst(ty, c) => Val::from_bytes(ty, &f.consts[c]),
            GlobalAddr(g, o) => offset(self.globals[g.0 as usize], o as i64),
            FuncAddr(g) => Val::ptr(func_addr(g)),
            SlotAddr(s, o) => offset(self.frames.last().unwrap().slots[s.0 as usize], o as i64),
            ThreadPtr => self.thread_block()?,
            Bin(op, a, b) => bin(op, self.get(a), self.get(b))?,
            Un(op, a) => un(op, self.get(a)),
            Cast(op, ty, a) => cast(op, ty, self.get(a)),
            Cmp(cc, a, b) => cmp(cc, ty, self.get(a), self.get(b)),
            Fcmp(cc, a, b) => fcmp(cc, ty, self.get(a), self.get(b)),
            Select(c, a, b) => select(self.get(c), self.get(a), self.get(b))?,
            Fma(a, b, c) => {
                let (a, b, c) = (self.get(a), self.get(b), self.get(c));
                Val::build(ty, |i| (sem::fma(ty, a.lane(i), b.lane(i), c.lane(i)), whole(ty, a.lane_undef(i) | b.lane_undef(i) | c.lane_undef(i))))
            }
            Ck(op, a, b) => {
                let (a, b) = (self.get(a), self.get(b));
                if a.is_undef() || b.is_undef() {
                    return ub("checked arithmetic on an uninitialized value");
                }
                let (v, o) = sem::ovf(op, ty.scalar_bits(), a.w[0], b.w[0]);
                if o {
                    return Err(Stop::Trap(TrapCode::Overflow));
                }
                Val::new(ty, v)
            }
            Ovf(op, a, b) => {
                let (a, b) = (self.get(a), self.get(b));
                let u = a.is_undef() || b.is_undef();
                let (v, o) = sem::ovf(op, ty.scalar_bits(), a.w[0], b.w[0]);
                self.set(Value(r.0 + 1), if u { Val::uninit(Type::B1) } else { Val::b1(o) });
                Val::build(ty, |_| (v, sem::bin_undef(op.wrapping(), ty, a.w[0], a.undef[0], b.w[0], b.undef[0])))
            }
            MulWide(s, a, b) => {
                let (a, b) = (self.get(a), self.get(b));
                let (lo, hi) = sem::mul_wide(s, a.w[0], b.w[0]);
                let u = a.is_undef() || b.is_undef();
                self.set(Value(r.0 + 1), if u { Val::uninit(Type::I64) } else { Val::i64(hi as i64) });
                Val::build(ty, |_| (lo, sem::bin_undef(BinOp::Mul, ty, a.w[0], a.undef[0], b.w[0], b.undef[0])))
            }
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
            Valid(p, n) => {
                let (p, n) = (self.get(p), self.get(n));
                if n.is_undef() {
                    return ub("uninitialized length in `valid`");
                }
                if n.w[0] != 0 {
                    self.mem.check_deref(&p, n.w[0], 0)?;
                }
                return Ok(Flow::Next);
            }
            Addr { base, index, scale, disp } => {
                let mut p = self.get(base);
                let mut d = disp as i64 as u64;
                if index.is_some() {
                    let ix = self.get(index);
                    d = d.wrapping_add(ix.w[0].wrapping_mul(scale as u64));
                    if ix.is_undef() {
                        p.undef[0] = u64::MAX;
                    }
                }
                offset(p, d as i64)
            }
            Load(ty, p, o, m) => {
                let p = self.get(p);
                let v = self.mem.load(ty, &p, o as i64, m.align_log2)?;
                self.alias(f, m, &p, o as i64, ty.bytes() as u64, false)?;
                if m.has(Mem::INVARIANT) {
                    let fr = self.frames.last_mut().unwrap();
                    let id = self.mem.mark_invariant(fr.uid, &p, o as i64, ty.bytes() as u64)?;
                    if !fr.guarded.contains(&id) {
                        fr.guarded.push(id);
                    }
                }
                if m.has(Mem::VOLATILE) {
                    self.trace.push(Event::Volatile(false, ty, if ty.is_ptr() { [0; 4] } else { v.w }));
                }
                v
            }
            Store(v, p, o, m) => {
                let (v, p) = (self.get(v), self.get(p));
                self.mem.store(&v, &p, o as i64, m.align_log2)?;
                self.alias(f, m, &p, o as i64, v.ty.bytes() as u64, true)?;
                if m.has(Mem::VOLATILE) {
                    self.trace.push(Event::Volatile(true, v.ty, if v.ty.is_ptr() { [0; 4] } else { v.w }));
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
            Splat(ty, a) => {
                let a = self.get(a);
                Val::build(ty, |_| (a.w[0], a.undef[0]))
            }
            Extract(a, l) => {
                let a = self.get(a);
                Val::build(ty, |_| (a.lane(l as u32), a.lane_undef(l as u32)))
            }
            Insert(a, x, l) => {
                let (mut a, x) = (self.get(a), self.get(x));
                a.set_lane(l as u32, x.w[0]);
                a.set_lane_undef(l as u32, x.undef[0]);
                a
            }
            Shuffle(a, b, c) => {
                let (a, b) = (self.get(a), self.get(b));
                let lanes = a.ty.lanes();
                Val::build(ty, |i| {
                    let k = f.consts[c][i as usize] as u32;
                    if k < lanes { (a.lane(k), a.lane_undef(k)) } else { (b.lane(k - lanes), b.lane_undef(k - lanes)) }
                })
            }
            ShuffleBytes(a, ix) => {
                let (a, ix) = (self.get(a), self.get(ix));
                Val::build(ty, |i| {
                    let (k, u) = (ix.lane(i), ix.lane_undef(i));
                    let from = i & !15 | (k & 15) as u32;
                    if u != 0 {
                        (0, 0xff)
                    } else if k & 0x80 != 0 {
                        (0, 0)
                    } else {
                        (a.lane(from), a.lane_undef(from))
                    }
                })
            }
            Reduce(op, a) => reduce(op, self.get(a)),
            AtomicLoad(ty, p, _) => self.mem.load(ty, &self.get(p), 0, natural(ty))?,
            AtomicStore(v, p, _) => {
                let v = self.get(v);
                self.mem.store(&v, &self.get(p), 0, natural(v.ty))?;
                return Ok(Flow::Next);
            }
            AtomicRmw(op, p, v, _) => {
                let (p, v) = (self.get(p), self.get(v));
                let old = self.mem.load(ty, &p, 0, natural(ty))?;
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
                let old = self.mem.load(ty, &p, 0, natural(ty))?;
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
            CycleCount => Val::i64(self.cycles),
            BlackBox(a) => self.get(a),
            SwitchStack { save, to, arg } => {
                self.switch_stack(self.get(save), self.get(to), self.get(arg))?;
                return Ok(Flow::Next);
            }
        };
        self.set(r, out);
        Ok(Flow::Next)
    }

    fn thread_block(&mut self) -> Res<Val> {
        if let Some(t) = self.thread {
            return Ok(t);
        }
        const SCRATCH: u64 = 1 << 20;
        let t = self.mem.allocate(Kind::Thread, 128, 6, true)?;
        let s = self.mem.allocate(Kind::Thread, SCRATCH, 6, true)?;
        self.mem.poke_ptr(t.w[0], &t)?;
        self.mem.poke_ptr(t.w[0] + 8, &s)?;
        self.mem.poke_ptr(t.w[0] + 16, &offset(s, SCRATCH as i64))?;
        self.thread = Some(t);
        Ok(t)
    }

    fn switch_stack(&mut self, save: Val, to: Val, arg: Val) -> Res<()> {
        self.mem.store(&Val::ptr(cont_addr(self.fiber as u32)), &save, 0, 3)?;
        let frames = std::mem::take(&mut self.frames);
        let regs = std::mem::take(&mut self.regs);
        let from = std::mem::replace(&mut self.fibers[self.fiber], Fiber::Parked(frames, regs));
        debug_assert!(matches!(from, Fiber::Running));
        if to.is_undef() {
            return ub("switch to an uninitialized stack pointer");
        }
        if let Some(n) = addr_cont(to.w[0]) {
            let Some(slot) = self.fibers.get_mut(n as usize) else { return ub("switch to an unknown stack") };
            let Fiber::Parked(frames, regs) = std::mem::replace(slot, Fiber::Resumed) else { return ub("switch to a stack that is not suspended") };
            *slot = Fiber::Running;
            self.frames = frames;
            self.regs = regs;
            self.fiber = n as usize;
            let fr = self.frames.last().unwrap();
            let f = self.body(fr.func);
            let result = f.insts[f.blocks[fr.block].insts[fr.ip]].first;
            self.set(result, Val { ty: Type::I64, ..arg });
            return Ok(());
        }
        for k in 0..6 {
            let w = self.mem.load(Type::I64, &to, k * 8, 3)?;
            if w.is_undef() || w.w[0] != 0 {
                return ub("switch to a stack that was not prepared");
            }
        }
        let entry = self.mem.load(Type::PTR, &to, 48, 3)?;
        let Some(f) = addr_func(entry.w[0]).filter(|f| !entry.is_undef() && (f.0 as usize) < self.m.decls.len()) else { return ub("a prepared stack does not hold a function address") };
        let ps = &self.m.decls[f].sig.params;
        let [p] = &ps[..] else { return ub("the entry function of a switched stack takes one argument") };
        self.fiber = self.fibers.len();
        self.fibers.push(Fiber::Running);
        if self.enter(f, vec![Val { ty: p.ty, prov: 0, ..arg }])?.is_some() {
            return Err(Stop::Unsupported("a switched stack enters a function without a body".into()));
        }
        self.frames.last_mut().unwrap().ip = usize::MAX;
        Ok(())
    }
}

pub fn natural(ty: Type) -> u8 {
    ty.bytes().trailing_zeros() as u8
}
fn whole(ty: Type, u: u64) -> u64 {
    if u == 0 { 0 } else { sem::mask(ty.scalar_bits()) }
}
fn offset(mut p: Val, d: i64) -> Val {
    p.w[0] = p.w[0].wrapping_add(d as u64);
    p
}

pub fn bin(op: BinOp, a: Val, b: Val) -> Res<Val> {
    let ty = a.ty;
    if op.is_div() {
        for i in 0..ty.lanes() {
            let n = ty.scalar_bits();
            let signed = matches!(op, BinOp::SDiv | BinOp::SRem);
            let maybe_min = a.lane_undef(i) != 0 || a.lane(i) == 1 << (n - 1);
            if b.lane_undef(i) != 0 || b.lane(i) == 0 || signed && maybe_min && b.lane(i) == sem::mask(n) {
                return ub(format!("undefined division: {op} {:?}, {:?}", a, b));
            }
        }
    }
    Ok(Val::build(ty, |i| {
        let (x, y) = (a.lane(i), b.lane(i));
        (sem::bin(op, ty, x, y).unwrap_or(0), sem::bin_undef(op, ty, x, a.lane_undef(i), y, b.lane_undef(i)))
    }))
}
pub fn un(op: UnOp, a: Val) -> Val {
    if op == UnOp::MoveMask {
        let top = a.ty.scalar_bits() - 1;
        let bits = |get: &dyn Fn(u32) -> u64| (0..a.ty.lanes()).fold(0, |m, i| m | (get(i) >> top & 1) << i);
        return Val::build(Type::I32, |_| (bits(&|i| a.lane(i)), bits(&|i| a.lane_undef(i))));
    }
    Val::build(a.ty, |i| (sem::un(op, a.ty, a.lane(i)), sem::un_undef(op, a.ty, a.lane_undef(i))))
}
pub fn cast(op: CastOp, to: Type, a: Val) -> Val {
    if op == CastOp::Bitcast {
        return Val { ty: to, prov: 0, w: a.w, undef: a.undef };
    }
    Val::build(to, |i| (sem::cast(op, a.ty, to, a.lane(i)), sem::cast_undef(op, a.ty, to, a.lane_undef(i))))
}
pub fn cmp(cc: Cc, ty: Type, a: Val, b: Val) -> Val {
    let m = sem::mask(ty.scalar_bits());
    let bits = a.ty.scalar_bits();
    Val::build(ty, |i| {
        let (x, y) = (a.lane(i), b.lane(i));
        let u = sem::cmp_undef(cc, x, a.lane_undef(i), y, b.lane_undef(i));
        (if sem::cmp(cc, bits, x, y) { m } else { 0 }, if u { m } else { 0 })
    })
}
pub fn fcmp(cc: Fcc, ty: Type, a: Val, b: Val) -> Val {
    let m = sem::mask(ty.scalar_bits());
    Val::build(ty, |i| (if sem::fcmp(cc, a.ty, a.lane(i), b.lane(i)) { m } else { 0 }, whole(ty, a.lane_undef(i) | b.lane_undef(i))))
}
pub fn select(c: Val, a: Val, b: Val) -> Res<Val> {
    if c.ty == Type::B1 {
        if c.is_undef() {
            return Ok(Val::uninit(a.ty));
        }
        return Ok(if c.w[0] != 0 { a } else { b });
    }
    let m = sem::mask(c.ty.scalar_bits());
    if (0..c.ty.lanes()).any(|i| c.lane_undef(i) == 0 && c.lane(i) != 0 && c.lane(i) != m) {
        return ub("vector select with a mask lane that is neither all ones nor zero");
    }
    Ok(Val::build(a.ty, |i| {
        if c.lane_undef(i) != 0 {
            (0, sem::mask(a.ty.scalar_bits()))
        } else if c.lane(i) != 0 {
            (a.lane(i), a.lane_undef(i))
        } else {
            (b.lane(i), b.lane_undef(i))
        }
    }))
}
pub fn reduce(op: RedOp, a: Val) -> Val {
    let (ty, op) = (a.ty.scalar(), sem::red(op));
    let mut v: Vec<(u64, u64)> = (0..a.ty.lanes()).map(|i| (a.lane(i), a.lane_undef(i))).collect();
    while v.len() > 1 {
        let h = v.len() / 2;
        v = (0..h).map(|i| (sem::bin(op, ty, v[i].0, v[i + h].0).unwrap(), sem::bin_undef(op, ty, v[i].0, v[i].1, v[i + h].0, v[i + h].1))).collect();
    }
    Val::build(ty, |_| v[0])
}
