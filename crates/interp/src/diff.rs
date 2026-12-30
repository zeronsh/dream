use crate::fast::Vm;
use crate::fuzz::{Case, Config, MEM_ALIGN, generate, machine_hashes, machine_knows};
use crate::{arms, corners, doubles, edges, guarded, holders, kernels, lanes, lawful, rare, rings, scanners, turns};
use crate::machine::{Event, Host, Machine, NoHost};
use crate::memory::{HostMem, Kind};
use crate::mutate::mutate;
use crate::narrow::narrowed;
use crate::reduce::reduce;
use crate::rng::Rng;
use crate::memory::{ANY_READ, Shows, another};
use crate::val::*;
use dream_base::par;
use dream_ir::parse::parse_module;
use dream_base::Span;
use dream_ir::{BinOp, Mem, Order, Param, SlotData, Sym, Term, CastOp, FuncId, Function, Global, Inst, Module, TrapCode, Type, Value, verify};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

pub const FUZZ_LIMITS: Limits = Limits { fuel: 2_000_000, memory: 64 << 20, depth: 200, stack: 1 << 16 };
const WILD_LIMITS: Limits = Limits { fuel: 50_000, ..FUZZ_LIMITS };

const BEFORE_THE_SLOTS: u32 = 1_000_003;
const BETWEEN: u32 = 500_000;
const OTHER_ALIGN_LOG2: u8 = 10;

#[derive(Clone, Copy, PartialEq)]
enum Lies<'a> {
    First,
    Apart,
    Last,
    Shared(Shows<'a>),
}

#[derive(Clone, Debug)]
pub struct Run {
    pub outcome: Outcome,
    pub mem: Vec<u8>,
    pub undef: Vec<u8>,
    pub trace: Vec<Event>,
    pub at: String,
    pub steps: u64,
    pub loaded_undefined: bool,
    pub split_nan: bool,
    pub last_seen: Vec<u8>,
    pub reads: Vec<u32>,
}

pub const MISSING_SYSCALL: i64 = 1 << 20;
const NO_SUCH_CALL: i64 = if cfg!(target_os = "freebsd") { -78 } else { -38 };
struct NoCalls;
impl Host for NoCalls {
    fn syscall(&mut self, mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        if args[0] >= MISSING_SYSCALL { Ok(NO_SUCH_CALL) } else { NoHost.syscall(mem, args) }
    }
}

pub fn run(m: &Module, f: FuncId, mem: &[u8], limits: Limits) -> Run {
    run_with(m, f, mem, limits, Lies::First)
}
fn run_with(m: &Module, f: FuncId, mem: &[u8], limits: Limits, input: Lies) -> Run {
    let mut k = match Machine::with(m, limits, Box::new(NoCalls)) {
        Ok(k) => k,
        Err(_) => return Run { outcome: Outcome::OutOfMemory, mem: vec![], undef: vec![], trace: vec![], at: String::new(), steps: 0, loaded_undefined: false, split_nan: false, last_seen: vec![], reads: vec![] },
    };
    if input != Lies::First {
        k.mem.leave_out(BEFORE_THE_SLOTS);
    }
    let p = if input == Lies::Last {
        let p = k.mem.allocate_as(BEFORE_THE_SLOTS + BETWEEN, Kind::Host, mem.len() as u64, OTHER_ALIGN_LOG2, true).unwrap();
        k.mem.poke(p.w[0], mem).unwrap();
        p
    } else {
        k.buffer(mem, MEM_ALIGN).unwrap()
    };
    if let Lies::Shared(shows) = input {
        k.mem.is_shared(&p, mem.len() as u64, shows).unwrap();
    }
    if input == Lies::Apart {
        k.mem.leave_out(77);
    }
    let (outcome, at) = k.call_located(f, &[p]);
    let (last_seen, reads) = k.mem.seen();
    let (mem, undef) = k.read(p, mem.len() as u64).unwrap();
    Run { outcome, mem, undef, trace: std::mem::take(&mut k.trace), at, steps: limits.fuel - k.fuel, loaded_undefined: k.mem.loaded_undefined, split_nan: k.mem.split_nan, last_seen, reads }
}

pub fn val_refines(b: &Val, a: &Val) -> bool {
    b.ty == a.ty
        && (0..b.ty.lanes()).all(|i| {
            let keep = !b.lane_undef(i);
            a.lane_undef(i) & keep & crate::sem::mask(b.ty.scalar_bytes() * 8) == 0 && (a.lane(i) ^ b.lane(i)) & keep == 0
                || b.ty.is_float() && crate::sem::is_nan(b.ty, b.lane(i)) && crate::sem::is_nan(a.ty, a.lane(i)) && a.lane_undef(i) == 0
        })
}

fn bytes_refine(b: &Run, a: &Run) -> Option<usize> {
    let same = |i: usize| a.undef[i] & !b.undef[i] == 0 && (a.mem[i] ^ b.mem[i]) & !b.undef[i] == 0;
    let nan = |i: usize, ty: Type| {
        let n = ty.bytes() as usize;
        let s = i / n * n;
        s + n <= b.mem.len()
            && [b, a].iter().all(|r| r.undef[s..s + n].iter().all(|u| *u == 0) && crate::sem::is_nan(ty, Val::from_bytes(ty, &r.mem[s..s + n]).w[0]))
    };
    (0..b.mem.len()).find(|&i| !same(i) && !nan(i, Type::F64) && !nan(i, Type::F32))
}

pub fn refines(before: &Run, after: &Run) -> Result<(), String> {
    refines_for(AfterTrap::NobodyLooks, before, after)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AfterTrap {
    NobodyLooks,
    MemoryIsSeen,
}

pub fn refines_for(after_trap: AfterTrap, before: &Run, after: &Run) -> Result<(), String> {
    use Outcome::*;
    if before.outcome.is_ub() || before.outcome.is_inconclusive() || after.outcome == OutOfFuel && before.steps * 8 > FUZZ_LIMITS.fuel {
        return Ok(());
    }
    let vals = |b: &[Val], a: &[Val]| b.len() == a.len() && b.iter().zip(a).all(|(b, a)| val_refines(b, a));
    let same = match (&before.outcome, &after.outcome) {
        (Returned(b), Returned(a)) | (Failed(b), Failed(a)) => vals(b, a),
        (Trapped(b, at), Trapped(a, now)) => b == a && (!b.tells_its_place() || at == now),
        _ => false,
    };
    if !same {
        return Err(format!("outcome changed\n  before: {:?} {}\n  after:  {:?} {}", before.outcome, before.at, after.outcome, after.at));
    }
    if before.trace != after.trace {
        return Err(format!("observable events changed\n  before: {:?}\n  after:  {:?}", before.trace, after.trace));
    }
    if after_trap == AfterTrap::NobodyLooks && matches!(before.outcome, Trapped(..)) {
        return Ok(());
    }
    match bytes_refine(before, after) {
        Some(i) => {
            let s = i / 8 * 8;
            let e = (s + 8).min(before.mem.len());
            Err(format!("memory differs at byte {i}\n  before: {:02x?} (undefined bits {:02x?})\n  after:  {:02x?} (undefined bits {:02x?})", &before.mem[s..e], &before.undef[s..e], &after.mem[s..e], &after.undef[s..e]))
        }
        None => Ok(()),
    }
}

pub fn guarded<T>(what: &str, f: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|e| {
        let s = e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
        format!("{what} panicked: {s}")
    })
}

pub fn well_defined(c: &Case) -> Result<Run, String> {
    well_defined_within(c, FUZZ_LIMITS)
}
fn well_defined_within(c: &Case, limits: Limits) -> Result<Run, String> {
    verify::module(&c.module)?;
    let r = run(&c.module, c.entry, &c.mem, limits);
    match &r.outcome {
        Outcome::UndefinedBehaviour(s) => Err(format!("undefined behaviour: {s} {}", r.at)),
        o if o.is_inconclusive() => Err(format!("{o:?}")),
        _ => Ok(r),
    }
}

pub fn check_transform(c: &Case, f: &dyn Fn(&mut Module)) -> Result<(), String> {
    check_transform_of(Source::Programs, c, f)
}
fn is_read_once(f: &mut Function) {
    for b in f.blocks.ids() {
        let mut insts = vec![];
        let old = std::mem::take(&mut f.blocks[b].insts);
        for (k, &i) in old.iter().enumerate() {
            insts.push(i);
            let is_fenced = old.get(k + 1).is_some_and(|n| matches!(f.insts[*n].op, Inst::Fence(Order::Relaxed)));
            match &mut f.insts[i].op {
                Inst::Load(.., m) => m.flags |= Mem::ONCE,
                Inst::MemCopy(..) | Inst::MemMove(..) if !is_fenced => insts.push(f.make_inst(Inst::Fence(Order::Relaxed), &[], Span::NONE)),
                _ => {}
            }
        }
        f.blocks[b].insts = insts;
    }
}
pub fn on_a_lent_copy(c: &Case) -> Case {
    on_a_lent_copy_given_back(c, || true)
}

pub fn on_a_lent_copy_given_back(c: &Case, mut is_given_back: impl FnMut() -> bool) -> Case {
    let mut c = c.clone();
    let f = c.module.bodies[c.entry].as_mut().unwrap();
    let align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let slot = f.slots.push(SlotData { size: c.mem.len() as u32, align_log2, lent: true });
    let ptr = f.pointer();
    let given = f.blocks[Function::ENTRY].params[0];
    let [at, len] = [(Inst::SlotAddr(slot, 0), ptr), (Inst::Iconst(Type::I64, c.mem.len() as i64), Type::I64)].map(|(op, ty)| f.make_inst(op, &[ty], Span::NONE));
    let [own, len_is] = [at, len].map(|i| f.insts[i].first);
    for b in f.blocks.ids() {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| if v == given { own } else { v });
        }
        f.map_term_operands(b, |v| if v == given { own } else { v });
        if matches!(f.blocks[b].term, Term::Ret(_)) && is_given_back() {
            let back = f.make_inst(Inst::MemCopy(given, own, len_is, align_log2), &[], Span::NONE);
            f.blocks[b].insts.push(back);
        }
    }
    let take = [Inst::MemCopy(own, given, len_is, align_log2), Inst::Fence(Order::Relaxed)].map(|op| f.make_inst(op, &[], Span::NONE));
    f.blocks[Function::ENTRY].insts.splice(0..0, [at, len, take[0], take[1]]);
    c
}

const BYTES_BY_OTHERS: [u8; 4] = [0x35, 0x01, 0x80, 0xfb];
const MOST_STEPS_READ_ONCE: u64 = 20_000;
pub fn check_reads_once(c: &Case, f: &dyn Fn(&mut Module)) -> Result<bool, String> {
    let run = |m: &Module, shows: Shows| run_with(m, c.entry, &c.mem, FUZZ_LIMITS, Lies::Shared(shows));
    let before = run_with(&c.module, c.entry, &c.mem, Limits { fuel: MOST_STEPS_READ_ONCE * 4, ..FUZZ_LIMITS }, Lies::Shared(Shows::AnotherEachTime));
    if before.steps > MOST_STEPS_READ_ONCE || before.reads.iter().any(|n| *n > 1) || before.outcome.is_ub() || before.outcome.is_inconclusive() {
        return Ok(false);
    }
    let mut m = c.module.clone();
    m.bodies.iter_mut().flatten().for_each(is_read_once);
    let sigs = m.decls.iter_mut().map(|d| &mut d.sig).chain(m.bodies.iter_mut().flatten().map(|f| &mut f.sig)).chain(m.sigs.iter_mut());
    sigs.flat_map(|s| &mut s.params).for_each(|p| p.flags &= !(Param::UNSHARED | Param::NOALIAS));
    f(&mut m);
    let after = run(&m, Shows::AnotherEachTime);
    if refines(&before, &after).is_ok() || refines(&run(&c.module, Shows::Always(&after.last_seen)), &after).is_ok() {
        return Ok(true);
    }
    let none = vec![0; c.mem.len()];
    let (before, after) = (run(&c.module, Shows::Always(&none)), run(&m, Shows::Always(&none)));
    refines(&before, &after)?;
    let counts_only = |which: &[u32]| refines(&before, &run(&m, Shows::Only(which))).is_ok();
    let first = after.reads.iter().map(|n| if *n > 1 { 0 } else { ANY_READ }).collect::<Vec<u32>>();
    let last = after.reads.iter().map(|n| if *n > 1 { n - 1 } else { ANY_READ }).collect::<Vec<u32>>();
    if counts_only(&last) || counts_only(&first) {
        return Ok(true);
    }
    let as_if_once = |byte: usize, n: u32, by: u8| {
        let after = run(&m, Shows::AnotherAt(byte, by));
        let mut seen = none.clone();
        (0..n).any(|_| {
            let mut before = run(&c.module, Shows::Always(&seen));
            let is_as_others_left_it = after.mem.get(byte) == Some(&c.mem[byte]) && before.mem.get(byte) == Some(&(c.mem[byte] ^ seen[byte]));
            if is_as_others_left_it {
                before.mem[byte] = after.mem[byte];
            }
            let is_same = before.reads[byte] > 1 || refines(&before, &after).is_ok();
            seen[byte] = another(seen[byte], by);
            is_same
        })
    };
    for (byte, n) in after.reads.iter().enumerate().filter(|x| *x.1 > 1) {
        let mut which = vec![ANY_READ; c.mem.len()];
        let counts_once = (0..*n).any(|nth| {
            which[byte] = nth;
            counts_only(&which)
        });
        if !counts_once && !BYTES_BY_OTHERS.iter().all(|by| as_if_once(byte, *n, *by)) {
            return Err(format!("byte {byte} is read {n} times, and more than one of them counts"));
        }
    }
    Ok(true)
}
pub fn check_transform_of(source: Source, c: &Case, f: &dyn Fn(&mut Module)) -> Result<(), String> {
    check_transform_for(AfterTrap::NobodyLooks, source, c, f)
}
pub fn check_transform_for(after_trap: AfterTrap, source: Source, c: &Case, f: &dyn Fn(&mut Module)) -> Result<(), String> {
    let Ok(before) = source.expected(c) else { return Ok(()) };
    let m = guarded("the transformation", || {
        let mut m = c.module.clone();
        f(&mut m);
        m
    })?;
    verify::module(&m).map_err(|e| format!("the transformed module is malformed: {e}"))?;
    source.compare_for(after_trap, &before, &m, c)
}

#[derive(Clone, Debug, PartialEq)]
pub enum Native {
    Returned(i64),
    Trapped(Option<TrapCode>),
    Ended(Option<TrapCode>),
    Crashed(String),
}

pub type Execute<'a> = &'a dyn Fn(&Module, FuncId, &mut [u8]) -> Native;

pub fn check_native(c: &Case, exec: Execute) -> Result<(), String> {
    check_natives(c, &[exec])
}
pub fn check_natives(c: &Case, execs: &[Execute]) -> Result<(), String> {
    let Ok(want) = well_defined(c) else { return Ok(()) };
    execs.iter().try_for_each(|exec| check_native_of(c, &want, *exec))
}
pub fn check_native_of(c: &Case, want: &Run, exec: Execute) -> Result<(), String> {
    if want.split_nan { Ok(()) } else { matches_native(c, want, exec) }
}
pub fn check_natives_after(c: &Case, f: &dyn Fn(&mut Module), execs: &[Execute]) -> Result<(), String> {
    if well_defined(c).is_ok_and(|r| r.split_nan) {
        return Ok(());
    }
    let mut c = c.clone();
    guarded("the transformation", || f(&mut c.module))?;
    check_natives(&c, execs)
}
pub fn means_the_same_here(m: &Module) -> bool {
    let fits = |f: &Function| {
        let orders: Vec<Value> = f.insts.iter().filter(|n| matches!(n.op, Inst::MemCmp(..))).map(|n| n.first).collect();
        let mut sizes = false;
        let here = f.insts.iter().all(|n| {
            let is_sign = matches!(n.op, Inst::Cmp(_, _, k) if f.as_iconst(k) == Some(0));
            f.operands(&n.op, |v| sizes |= !is_sign && orders.contains(&v));
            match n.op {
                Inst::Digest(op, x, _) => machine_knows(op, f.ty(x)),
                Inst::Sha(op, ..) => machine_hashes().contains(&op),
                _ => true,
            }
        });
        f.blocks.iter().for_each(|b| f.term_operands(&b.term, |v| sizes |= orders.contains(&v)));
        here && !sizes
    };
    !sees_addresses(m) && m.bodies.iter().flatten().all(fits)
}
fn sees_addresses(m: &Module) -> bool {
    m.bodies.iter().flatten().any(|f| {
        let mut numbers = vec![false; f.values.len()];
        let global = |v: Value| if let Some(Inst::GlobalAddr(g, _)) = f.def_inst(v) { Some(g) } else { None };
        let mut seen = f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(f.insts[*i].op, Inst::Store(v, to, ..) if global(v).is_some() && global(v) == global(to)));
        for _ in 0..2 {
            for b in f.blocks.iter() {
                for i in &b.insts {
                    let node = &f.insts[*i];
                    let mut from = 0;
                    f.operands(&node.op, |v| from += numbers[v.0 as usize] as u32);
                    let moves = matches!(node.op, Inst::Bin(BinOp::Add | BinOp::Sub, ..)) && from == 1;
                    seen |= from > 0 && !moves && !matches!(node.op, Inst::Cast(CastOp::IntToPtr, ..));
                    if moves || matches!(node.op, Inst::Cast(CastOp::PtrToInt, ..)) {
                        numbers[node.first.0 as usize] = true;
                    }
                }
                f.term_operands(&b.term, |v| seen |= numbers[v.0 as usize]);
            }
        }
        seen
    })
}
fn matches_native(c: &Case, want: &Run, exec: Execute) -> Result<(), String> {
    let mut buf = vec![0u8; c.mem.len() + MEM_ALIGN as usize];
    let skip = buf.as_ptr().align_offset(MEM_ALIGN as usize);
    let mem = &mut buf[skip..skip + c.mem.len()];
    mem.copy_from_slice(&c.mem);
    let got = guarded("the backend", || exec(&c.module, c.entry, mem))?;
    let ok = match (&want.outcome, &got) {
        (Outcome::Returned(v), Native::Returned(x)) => v.first().is_none_or(|v| val_refines(v, &Val::i64(*x))),
        (Outcome::Trapped(c, _), Native::Trapped(g) | Native::Ended(g)) => g.is_none_or(|g| g == *c),
        _ => false,
    };
    if !ok {
        return Err(format!("outcome differs\n  interpreter: {:?} {}\n  native:      {got:?}", want.outcome, want.at));
    }
    if matches!(got, Native::Ended(_)) {
        return Ok(());
    }
    let after = Run { outcome: want.outcome.clone(), undef: vec![0; mem.len()], mem: mem.to_vec(), trace: vec![], at: String::new(), steps: 0, loaded_undefined: false, split_nan: false, last_seen: vec![], reads: vec![] };
    match bytes_refine(want, &after) {
        Some(i) => Err(format!("memory differs at byte {i}: interpreter {:02x?}, native {:02x?}", &want.mem[i / 8 * 8..i / 8 * 8 + 8], &after.mem[i / 8 * 8..i / 8 * 8 + 8])),
        None => Ok(()),
    }
}

pub fn run_fast(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    run_fast_with(m, f, mem, FUZZ_LIMITS.fuel * 100)
}
pub fn run_fast_with(m: &Module, f: FuncId, mem: &mut [u8], fuel: u64) -> Native {
    let mut vm = Vm::with(m, Limits { fuel, ..FUZZ_LIMITS }, Box::new(NoCalls));
    let p = vm.buffer(mem).unwrap();
    let r = match vm.call(f, &[p]) {
        Outcome::Returned(v) => Native::Returned(v.first().map_or(0, |v| v.as_i64())),
        Outcome::Trapped(c, _) => Native::Trapped(Some(c)),
        o => Native::Crashed(format!("{o:?}")),
    };
    mem.copy_from_slice(vm.read(p, mem.len() as u64).unwrap());
    r
}

#[derive(Clone, Debug)]
pub struct Failure {
    pub seed: u64,
    pub message: String,
    pub reduced: Case,
    pub reduced_message: String,
}
impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "seed {}: {}\nreduced to:\n{}\nwhich fails with: {}", self.seed, self.message, self.reduced.module, self.reduced_message)
    }
}

pub fn failure_kind(message: &str) -> String {
    let end = message.find(|c: char| c.is_ascii_digit() || c == '\n').unwrap_or(message.len());
    message[..end].chars().take(60).collect()
}

pub fn programs_in(directory: &std::path::Path) -> Vec<(String, Case)> {
    let mut paths: Vec<_> = std::fs::read_dir(directory).unwrap().map(|e| e.unwrap().path()).collect();
    paths.sort();
    let mem: Vec<u8> = (0..512u32).map(|i| (i / 8 * 7 + 1) as u8 * (i % 8 == 0) as u8).collect();
    let read = |path: &std::path::PathBuf| {
        let name = path.file_stem().unwrap().to_str().unwrap().to_string();
        let module = parse_module(&std::fs::read_to_string(path).unwrap()).unwrap_or_else(|e| panic!("{name}: {e}"));
        verify::module(&module).unwrap_or_else(|e| panic!("{name}: {e}"));
        let entry = module.find("main").unwrap_or_else(|| panic!("{name}: no @main"));
        (name, Case { module, entry, mem: mem.clone() })
    };
    paths.iter().map(read).collect()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Source {
    Programs,
    Kernels,
    Edges,
    Corners,
    Guarded,
    Mutants,
    Native,
    Laws,
    Rings,
    Tangles,
    Turns,
    Arms,
    Scanners,
    Doubles,
    Rare,
    Lanes,
    Holders,
}

impl Source {
    fn is_wild(self) -> bool {
        matches!(self, Source::Corners | Source::Mutants)
    }
    pub fn expected(self, c: &Case) -> Result<Run, String> {
        let r = well_defined_within(c, if self.is_wild() { WILD_LIMITS } else { FUZZ_LIMITS })?;
        if self.is_wild() {
            if matches!(r.outcome, Outcome::Trapped(TrapCode::StackOverflow, _)) {
                return Err("the stack overflows".into());
            }
            if r.loaded_undefined {
                return Err("memory is read before it is written".into());
            }
            let mut m = c.module.clone();
            for g in m.globals.iter_mut() {
                g.relocs.iter_mut().for_each(|r| {
                    if let Sym::Global(t) = &mut r.1 {
                        t.0 += 1;
                    }
                });
            }
            m.globals.raw.insert(0, Global { name: String::new(), data: vec![0; 4096], zeroed: 0, align_log2: 6, writable: false, relocs: vec![] });
            for f in m.bodies.iter_mut().flatten() {
                f.slots.raw.reverse();
                let last = f.slots.len() as u32;
                for i in f.insts.iter_mut() {
                    match &mut i.op {
                        Inst::SlotAddr(s, _) => s.0 = last - 1 - s.0,
                        Inst::GlobalAddr(g, _) => g.0 += 1,
                        _ => {}
                    }
                }
            }
            for input in [Lies::Apart, Lies::Last] {
                let moved = run_with(&m, c.entry, &c.mem, FUZZ_LIMITS, input);
                if moved.outcome != r.outcome || moved.mem != r.mem {
                    return Err("the result depends on where the memory lies".into());
                }
            }
        }
        Ok(r)
    }
    pub fn compare(self, before: &Run, after: &Module, c: &Case) -> Result<(), String> {
        self.compare_for(AfterTrap::NobodyLooks, before, after, c)
    }
    pub fn compare_for(self, after_trap: AfterTrap, before: &Run, after: &Module, c: &Case) -> Result<(), String> {
        let r = run(after, c.entry, &c.mem, FUZZ_LIMITS);
        if let Outcome::Trapped(code, _) = before.outcome
            && r.outcome == Outcome::OutOfFuel
            && r.trace == before.trace
        {
            let fuel = if self.is_wild() { 100_000_000 } else { 40_000_000_000 };
            match run_fast_with(after, c.entry, &mut c.mem.clone(), fuel) {
                Native::Trapped(Some(late)) if late == code => return Ok(()),
                Native::Crashed(_) if self.is_wild() => return Ok(()),
                _ => {}
            }
        }
        refines_for(after_trap, before, &r)
    }
}

const LONGEST_REDUCTION: Duration = Duration::from_secs(120);

#[derive(Clone, Debug)]
pub struct Campaign {
    pub first: u64,
    pub count: u64,
    pub max_failures: usize,
    pub reduce: bool,
    pub config: Option<Config>,
    pub source: Source,
    pub known: Vec<Case>,
    pub narrow: bool,
}
impl Campaign {
    pub fn new(first: u64, count: u64) -> Campaign {
        Campaign { first, count, max_failures: 5, reduce: true, config: None, source: Source::Programs, known: vec![], narrow: false }
    }
    pub fn kernels(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Kernels, ..Campaign::new(first, count) }
    }
    pub fn edges(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Edges, ..Campaign::new(first, count) }
    }
    pub fn laws(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Laws, ..Campaign::new(first, count) }
    }
    pub fn rings(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Rings, ..Campaign::new(first, count) }
    }
    pub fn holders(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Holders, ..Campaign::new(first, count) }
    }
    pub fn corners(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Corners, ..Campaign::new(first, count) }
    }
    pub fn guarded(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Guarded, ..Campaign::new(first, count) }
    }
    pub fn mutants(first: u64, count: u64, known: Vec<Case>) -> Campaign {
        Campaign { source: Source::Mutants, known, ..Campaign::new(first, count) }
    }
    pub fn native(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Native, ..Campaign::new(first, count) }
    }
    pub fn tangles(first: u64, count: u64) -> Campaign {
        Campaign { source: Source::Tangles, ..Campaign::new(first, count) }
    }
    pub fn of(source: Source, first: u64, count: u64) -> Campaign {
        Campaign { source, ..Campaign::new(first, count) }
    }
    pub fn narrow(self) -> Campaign {
        Campaign { narrow: true, ..self }
    }
    pub fn case(&self, seed: u64) -> Case {
        let mut case = self.wide_case(seed);
        if self.narrow {
            case.module = narrowed(case.module);
        }
        case
    }
    fn wide_case(&self, seed: u64) -> Case {
        match self.source {
            Source::Programs => generate(seed, &self.config.clone().unwrap_or_else(|| Config::varied(seed))),
            Source::Kernels => kernels::generate(seed),
            Source::Edges => edges::generate(seed),
            Source::Laws => lawful::generate(seed),
            Source::Rings => rings::generate(seed),
            Source::Holders => holders::generate(seed),
            Source::Corners => corners::generate(seed),
            Source::Turns => turns::generate(seed),
            Source::Doubles => doubles::generate(seed),
            Source::Rare => rare::generate(seed),
            Source::Lanes => lanes::generate(seed),
            Source::Arms => arms::generate(seed),
            Source::Scanners => scanners::generate(seed),
            Source::Guarded => guarded::generate(seed),
            Source::Mutants => {
                let mut r = Rng::new(seed ^ 0x6d75_7461);
                let mut c = self.known[r.below(self.known.len())].clone();
                let changes = r.range(1, 6);
                mutate(&mut c.module, &mut r, changes);
                c
            }
            Source::Tangles => generate(seed, &self.config.clone().unwrap_or_else(|| Config::tangled(seed))),
            Source::Native => generate(seed, &self.config.clone().unwrap_or_else(|| Config::native(seed))),
        }
    }
    pub fn run(&self, test: &(dyn Fn(&Case) -> Result<(), String> + Sync)) -> Vec<Failure> {
        self.run_by_seed(&|_, c| test(c))
    }
    pub fn run_by_seed(&self, test: &(dyn Fn(u64, &Case) -> Result<(), String> + Sync)) -> Vec<Failure> {
        let found = Mutex::new(vec![]);
        let count = AtomicU64::new(0);
        let until = OnceLock::new();
        par::par_for(self.count as usize, 16, |i| {
            if count.load(Ordering::Relaxed) >= self.max_failures as u64 {
                return;
            }
            let seed = self.first + i as u64;
            let c = self.case(seed);
            let r = verify::module(&c.module).and_then(|_| guarded("the test", || test(seed, &c)).and_then(|r| r));
            if let Err(message) = r {
                if count.fetch_add(1, Ordering::Relaxed) >= self.max_failures as u64 {
                    return;
                }
                let reduces = self.reduce && self.source != Source::Laws;
                if reduces {
                    eprintln!("seed {seed} fails and is made smaller for at most {} s: {}", LONGEST_REDUCTION.as_secs(), message.lines().next().unwrap_or_default());
                }
                let fails = |c: &Case| guarded("the test", || test(seed, c)).and_then(|r| r).err();
                let kind = failure_kind(&message);
                let reduced = if reduces { reduce(&c, *until.get_or_init(|| Instant::now() + LONGEST_REDUCTION), &|c| fails(c).is_some_and(|m| failure_kind(&m) == kind)) } else { c };
                let reduced_message = fails(&reduced).unwrap_or_default();
                found.lock().unwrap().push(Failure { seed, message, reduced, reduced_message });
            }
        });
        let mut v = found.into_inner().unwrap();
        v.sort_by_key(|f| f.seed);
        v
    }
    pub fn expect_clean(&self, test: &(dyn Fn(&Case) -> Result<(), String> + Sync)) {
        self.expect_clean_by_seed(&|_, c| test(c));
    }
    pub fn expect_clean_by_seed(&self, test: &(dyn Fn(u64, &Case) -> Result<(), String> + Sync)) {
        let f = self.run_by_seed(test);
        if !f.is_empty() {
            panic!("{} failing programs\n\n{}", f.len(), f.iter().map(|f| f.to_string()).collect::<Vec<_>>().join("\n\n"));
        }
    }
}
