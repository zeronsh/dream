pub mod decode;
mod exec;
pub mod mem;
mod vector;

use crate::machine::{Host, NoHost};
use crate::memory::{Kind, WORDS_OF_NEW_STACK, addr_cont, addr_func, cont_addr};
use crate::val::*;
use decode::{Code, Op, decode, words};
use dream_base::alloc::Transient;
use dream_base::{FxHashSet, Span};
use dream_ir::*;
use mem::FastMem;

#[derive(Clone, Copy)]
struct Frame {
    pc: *const Op,
    r: *mut u64,
    sp: u64,
    code: *const Code,
    dst: u32,
    invoke: bool,
}
struct Stack {
    regs: Transient,
    region: u64,
    frames: Vec<Frame>,
    parked: Option<Parked>,
}
#[derive(Clone, Copy)]
struct Parked {
    pc: *const Op,
    r: *mut u64,
    sp: u64,
    code: *const Code,
    dst: u32,
}

pub struct Vm<'m> {
    m: &'m Module,
    codes: Vec<Option<Box<Code>>>,
    table: Vec<*const Code>,
    pub mem: FastMem,
    globals: Vec<u64>,
    pub limits: Limits,
    pub fuel: u64,
    pub stopped_at: Span,
    host: Box<dyn Host + 'm>,
    hooked: FxHashSet<FuncId>,
    stacks: Vec<Stack>,
    stack: usize,
    thread: u64,
    skipped: u32,
}

pub enum Target {
    Data { global: Option<GlobalId>, region: u32, offset: u64 },
    Func(FuncId),
    Null,
    Transient,
    Invalid,
}

impl<'m> Vm<'m> {
    pub fn new(m: &'m Module) -> Vm<'m> {
        Vm::with(m, Limits::default(), Box::new(NoHost))
    }
    pub fn with(m: &'m Module, limits: Limits, host: Box<dyn Host + 'm>) -> Vm<'m> {
        let n = m.decls.len();
        Vm {
            m,
            codes: (0..n).map(|_| None).collect(),
            table: vec![std::ptr::null(); n],
            mem: FastMem::new(limits.memory, m.narrow),
            globals: vec![0; m.globals.len()],
            limits,
            fuel: limits.fuel,
            stopped_at: Span::NONE,
            host,
            hooked: FxHashSet::default(),
            stacks: vec![],
            stack: 0,
            thread: 0,
            skipped: 0,
        }
    }
    pub fn put_elsewhere(&mut self) {
        const PLACES: u32 = 7;
        self.mem.leave_out(PLACES as usize);
        self.skipped = PLACES;
    }
    fn function_at(&self, addr: u64) -> Option<FuncId> {
        addr_func(self.m.narrow, addr).and_then(|f| f.0.checked_sub(self.skipped)).map(FuncId)
    }
    pub fn hook(&mut self, f: FuncId) {
        self.hooked.insert(f);
        self.table[f.0 as usize] = std::ptr::null();
    }
    pub fn buffer(&mut self, bytes: &[u8]) -> Res<Val> {
        let p = self.mem.allocate(Kind::Host, bytes.len() as u64, true)?;
        self.mem.slice_mut(p, bytes.len() as u64)?.copy_from_slice(bytes);
        Ok(Val::pointer(self.m.narrow, p))
    }
    pub fn read(&self, p: Val, len: u64) -> Res<&[u8]> {
        self.mem.slice(p.w[0], len)
    }
    pub fn global(&mut self, g: GlobalId) -> Res<u64> {
        materialize(self.m, self.skipped, &mut self.globals, &mut self.mem, g)
    }
    pub fn resolve(&self, addr: u64) -> Target {
        if addr == 0 {
            return Target::Null;
        }
        if let Some(f) = self.function_at(addr) {
            return if (f.0 as usize) < self.m.decls.len() { Target::Func(f) } else { Target::Invalid };
        }
        if addr_cont(self.m.narrow, addr).is_some() {
            return Target::Invalid;
        }
        let (region, offset) = self.mem.split(addr);
        match self.mem.kind(region) {
            Some(Kind::Slot | Kind::Thread) => Target::Transient,
            Some(k) if self.mem.len(region) >= offset && region != 0 => {
                let global = if let Kind::Global(g) = k { Some(g) } else { None };
                Target::Data { global, region, offset }
            }
            _ => Target::Invalid,
        }
    }

    fn prepare(&mut self, f: FuncId) -> Res<*const Code> {
        let k = f.0 as usize;
        if self.codes[k].is_none() {
            let body = self.m.bodies[f].as_ref().unwrap();
            let Vm { m, globals, mem, skipped, .. } = self;
            let mut failed = None;
            let code = decode(m, *skipped, f, body, &mut |g| match materialize(m, *skipped, globals, mem, g) {
                Ok(a) => a,
                Err(e) => {
                    failed = Some(e);
                    0
                }
            });
            if let Some(e) = failed {
                return Err(e);
            }
            self.codes[k] = Some(Box::new(code.map_err(|e| Stop::Unsupported(format!("@{}: {e}", m.decls[f].name)))?));
        }
        let p: *const Code = &**self.codes[k].as_ref().unwrap();
        self.table[k] = p;
        Ok(p)
    }
    fn reg_words(&self) -> usize {
        self.limits.stack as usize / 4 + 1024
    }
    fn new_stack(&mut self) -> Res<usize> {
        let region = self.mem.allocate(Kind::Slot, self.limits.stack, true)?;
        self.stacks.push(Stack { regs: Transient::zeroed(self.reg_words() * 8), region, frames: Vec::with_capacity(64), parked: None });
        Ok(self.stacks.len() - 1)
    }

    pub fn call(&mut self, f: FuncId, args: &[Val]) -> Outcome {
        self.call_spanned(f, args).0
    }
    fn call_spanned(&mut self, f: FuncId, args: &[Val]) -> (Outcome, Span) {
        let mut at = Span::NONE;
        let r = self.start(f, args, &mut at);
        self.stacks.iter_mut().for_each(|s| s.frames.clear());
        let o = match r {
            Ok(Ok(v)) => Outcome::Returned(v),
            Ok(Err(v)) => Outcome::Failed(v),
            Err(Stop::Trap(c)) => Outcome::Trapped(c, at),
            Err(Stop::Ub(s)) => Outcome::UndefinedBehaviour(s),
            Err(Stop::Fuel) => Outcome::OutOfFuel,
            Err(Stop::Memory) => Outcome::OutOfMemory,
            Err(Stop::Unsupported(s)) => Outcome::Unsupported(s),
        };
        self.stopped_at = at;
        (o, at)
    }
    fn start(&mut self, f: FuncId, args: &[Val], at: &mut Span) -> Res<Result<Vec<Val>, Vec<Val>>> {
        let sig = &self.m.decls[f].sig;
        if !args.iter().map(|a| a.ty).eq(sig.params.iter().map(|p| p.ty)) {
            return Err(Stop::Unsupported(format!("wrong argument types for @{}", self.m.decls[f].name)));
        }
        if self.is_external(f) {
            return self.host.call(&mut self.mem, f, &self.m.decls[f].name, args);
        }
        let code = self.prepare(f)?;
        if self.stacks.is_empty() {
            self.new_stack()?;
        }
        self.stack = 0;
        if args.iter().map(|a| words(a.ty) as usize).sum::<usize>() > self.reg_words() {
            return Err(Stop::Trap(TrapCode::StackOverflow));
        }
        let mut k = 0;
        for a in args {
            let n = words(a.ty) as usize;
            unsafe { self.stacks[0].regs.start().cast::<u64>().add(k).copy_from_nonoverlapping(a.w[..n].as_ptr(), n) };
            k += n;
        }
        self.execute(code, at)
    }
    fn is_external(&self, f: FuncId) -> bool {
        self.m.bodies[f].is_none() || self.hooked.contains(&f)
    }
    fn external(&mut self, f: FuncId, args: &[u64]) -> Res<(bool, Vec<u64>)> {
        let d = &self.m.decls[f];
        let mut at = 0;
        let vals: Vec<Val> = d
            .sig
            .params
            .iter()
            .map(|p| {
                let n = words(p.ty) as usize;
                at += n;
                val_of(p.ty, &args[at - n..at])
            })
            .collect();
        let r = self.host.call(&mut self.mem, f, &d.name, &vals)?;
        let (failed, vals, tys) = match r {
            Ok(v) => (false, v, &d.sig.rets),
            Err(v) => (true, v, d.sig.errs.as_ref().unwrap_or(&d.sig.rets)),
        };
        if !vals.iter().map(|v| v.ty).eq(tys.iter().copied()) || failed && d.sig.errs.is_none() {
            return Err(Stop::Unsupported(format!("the host returned the wrong types from @{}", d.name)));
        }
        Ok((failed, vals.iter().flat_map(|v| v.w[..words(v.ty) as usize].to_vec()).collect()))
    }
    fn thread_block(&mut self) -> Res<u64> {
        if self.thread == 0 {
            let scratch = crate::memory::scratch_size(self.limits.memory);
            let t = self.mem.allocate(Kind::Thread, dream_ir::THREAD_BLOCK_WORDS as u64 * 8, true)?;
            let s = self.mem.allocate(Kind::Thread, scratch, true)?;
            let half = s + scratch / 2;
            for (k, v) in [(0, t), (WRITE_WORD, s), (END_WORD, s + scratch), (OTHER_WORD, half), (MIDDLE_WORD, half), (SCRATCH_START_WORD, s)] {
                self.mem.write_word(t + k as u64 * self.mem.word(), v)?;
            }
            self.thread = t;
        }
        Ok(self.thread)
    }
    fn find_stack(&mut self, to: u64) -> Res<Result<usize, FuncId>> {
        if let Some(n) = addr_cont(self.m.narrow, to) {
            let ok = self.stacks.get(n as usize).is_some_and(|s| s.parked.is_some());
            return if ok { Ok(Ok(n as usize)) } else { ub("switch to a stack that is not suspended") };
        }
        let mut entry = 0;
        for k in 0..WORDS_OF_NEW_STACK {
            if entry == 0 {
                entry = self.mem.read_word(to + k * self.mem.word())?;
            }
        }
        match self.function_at(entry) {
            Some(f) if (f.0 as usize) < self.m.decls.len() && !self.is_external(f) => Ok(Err(f)),
            _ => ub("switch to a stack that was not prepared"),
        }
    }
    fn park(&mut self, p: Parked) -> u64 {
        self.stacks[self.stack].parked = Some(p);
        cont_addr(self.m.narrow, self.stack as u32)
    }
}

pub(crate) fn val_of(ty: Type, w: &[u64]) -> Val {
    let mut v = Val::new(ty, 0);
    v.w[..w.len()].copy_from_slice(w);
    let bytes = ty.bytes() as usize;
    if bytes < w.len() * 8 && ty.is_vector() {
        let b = v.to_bytes();
        v = Val::from_bytes(ty, &b[..bytes]);
    }
    v
}

fn materialize(m: &Module, skipped: u32, map: &mut [u64], mem: &mut FastMem, g: GlobalId) -> Res<u64> {
    let mut work = vec![g];
    while let Some(&g) = work.last() {
        let d = &m.globals[g];
        let fresh = map[g.0 as usize] == 0;
        if fresh {
            let p = mem.allocate(Kind::Global(g), d.data.len() as u64 + d.zeroed, true)?;
            map[g.0 as usize] = p;
            mem.slice_mut(p, d.data.len() as u64)?.copy_from_slice(&d.data);
        }
        let before = work.len();
        for (_, s, _) in &d.relocs {
            if let Sym::Global(t) = s {
                if map[t.0 as usize] == 0 {
                    work.push(*t);
                }
            }
        }
        if work.len() > before {
            continue;
        }
        work.pop();
        let p = map[g.0 as usize];
        if mem.is_sealed(p) && !d.writable {
            continue;
        }
        for (off, s, add) in &d.relocs {
            let to = match s {
                Sym::Func(f) => crate::memory::func_addr(m.narrow, FuncId(f.0 + skipped)),
                Sym::Global(t) => map[t.0 as usize],
            };
            mem.write_word(p + *off as u64, to.wrapping_add(*add as u64))?;
        }
        if !d.writable {
            mem.seal(p);
        }
    }
    Ok(map[g.0 as usize])
}
