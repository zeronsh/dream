mod a64;
mod check;
mod color;
mod dump;
mod emit;
mod emitted;
mod moved;
mod expand;
mod flags;
mod flow;
mod frame;
mod held;
mod homes;
mod isel;
mod layout;
mod live;
mod machine;
mod magic;
mod mir;
mod needs;
mod plain;
mod residents;
mod resolve;
mod rodata;
mod rv64;
mod sched;
mod texts;
mod spill;
#[cfg(test)]
mod tests;
mod timing;
mod turns;
mod unseen;
mod walks;
mod ways;
mod words;
mod x64;

use dream_base::par::beside;
use dream_cpu::{Cpu, Feature, Features};
use dream_ir::{Conv, FuncId, Function, Inst, Module, verify};
use dream_obj::{Arch, Code, Target};
use machine::Machine;
use mir::MFunc;
use std::any::Any;

pub use timing::LoopEstimate;

pub struct Ctx<'a> {
    pub clobbers: &'a (dyn Fn(FuncId) -> Option<u64> + Sync),
    pub tell: &'a (dyn Fn(u64) + Sync),
    pub check: bool,
    pub cpu: &'a Cpu,
    pub small: bool,
    pub withheld_registers: u32,
    pub target: Target,
    pub scalar_calls: bool,
}
impl Default for Ctx<'_> {
    fn default() -> Self {
        Ctx { clobbers: &|_| None, tell: &|_| (), check: cfg!(debug_assertions), cpu: Cpu::baseline(), small: false, withheld_registers: 0, target: Target::X64_LINUX, scalar_calls: false }
    }
}

const SHRINK_LIMIT: u32 = 6;

impl<'a> Ctx<'a> {
    fn of(&self, f: &Function) -> Ctx<'a> {
        Ctx { cpu: if f.attrs.newer { self.cpu.newer() } else { self.cpu }, scalar_calls: self.scalar_calls || !self.cpu.has_vectors(), small: self.small || f.attrs.is_small(), ..*self }
    }
    pub fn native() -> Self {
        Ctx::for_target(Target::host())
    }
    pub fn for_target(target: Target) -> Self {
        Ctx { cpu: target.baseline(), target, ..Ctx::default() }
    }
}

pub fn vectors_of(arch: Arch) -> u64 {
    match arch {
        Arch::A64 => dream_a64::abi::VECTORS.0,
        Arch::Rv64 => dream_rv64::abi::FLOATS.0 | dream_rv64::abi::SOME_VECTORS,
        _ => dream_x64::RegSet::VECTORS.0 | dream_x64::RegSet::MASKS.0,
    }
}

pub fn expand(f: &Function, cx: &Ctx) -> Option<Function> {
    let cx = &cx.of(f);
    let cpu = cx.cpu;
    match cx.target.arch {
        Arch::X64 => expand_with::<x64::X64>(f, cpu, x64::plain_way(cpu)),
        Arch::A64 => expand_with::<a64::A64>(f, cpu, 0),
        Arch::Rv64 => expand_with::<rv64::Rv64>(f, cpu, rv64::keeps_vectors(f, cx, false) as u8),
        Arch::Wasm32 => None,
    }
}
fn expand_with<M: Machine>(f: &Function, cpu: &Cpu, way: u8) -> Option<Function> {
    let in_words = f.attrs.scalar.then(|| plain::in_words(f)).flatten();
    let f = in_words.as_ref().unwrap_or(f);
    let compared = ways::of_comparing(f);
    M::expand(compared.as_ref().unwrap_or(f), cpu, way).or(compared).or(in_words)
}

pub struct Ahead(Box<dyn Any + Send>);

pub fn ahead(m: &Module, id: FuncId, f: &Function, cx: &Ctx) -> Option<Ahead> {
    let _within = dream_base::crash::within(&m.decls[id].name, "code");
    if f.sig.conv == Conv::Interrupt || f.frame_never_fits() {
        return None;
    }
    match cx.target.arch {
        Arch::X64 => ahead_with::<x64::X64>(m, id, f, cx),
        Arch::A64 => ahead_with::<a64::A64>(m, id, f, cx),
        Arch::Rv64 => ahead_with::<rv64::Rv64>(m, id, f, cx),
        Arch::Wasm32 => None,
    }
}
fn is_valid(m: &Module, id: FuncId, f: &Function) {
    verify::function(m, f).unwrap_or_else(|e| panic!("the optimizer made invalid IR of @{}: {e}", m.decls[id].name));
}
fn ahead_with<M: Machine>(m: &Module, id: FuncId, f: &Function, cx: &Ctx) -> Option<Ahead>
where
    for<'a> isel::Isel<'a, M>: isel::Select<M>,
{
    let cx = &cx.of(f);
    if M::may_gain_by_masks(f, cx.cpu) {
        return None;
    }
    is_valid(m, id, f);
    let way = M::ways(m, f, cx)[0];
    Some(Ahead(Box::new((way, begin::<M>(m, f, &m.decls[id].given, cx, way)))))
}

pub fn compile(m: &Module, id: FuncId, f: &Function, cx: &Ctx) -> Code {
    compile_begun(m, id, f, cx, None)
}
pub fn compile_begun(m: &Module, id: FuncId, f: &Function, cx: &Ctx, begun: Option<Ahead>) -> Code {
    let _within = dream_base::crash::within(&m.decls[id].name, "code");
    code_of(m, id, f, cx, begun).at_a_multiple_of(f.attrs.align_log2, f.attrs.cold)
}

fn code_of(m: &Module, id: FuncId, f: &Function, cx: &Ctx, begun: Option<Ahead>) -> Code {
    assert_eq!(cx.cpu.arch, cx.target.arch, "{} is no CPU of {}", cx.cpu.name, cx.target);
    if f.sig.conv == Conv::Interrupt {
        let widest = match cx.cpu.vector_width() {
            _ if cx.cpu.features.has(Feature::Avx512f) => dream_x64::L::Z,
            dream_cpu::Width::B16 => dream_x64::L::X,
            _ => dream_x64::L::Y,
        };
        let answer = f.answers_interrupt().expect("the verifier has seen that it only calls");
        let clobbers = (cx.clobbers)(answer.target).unwrap_or(u64::MAX);
        return match cx.target.arch {
            Arch::A64 => dream_a64::interrupt::entry(answer, clobbers),
            Arch::Rv64 | Arch::Wasm32 => unreachable!("no program for {} answers interrupts by itself", cx.target),
            Arch::X64 => dream_x64::interrupt::entry(answer, clobbers, widest),
        };
    }
    match cx.target.arch {
        Arch::X64 => compile_with::<x64::X64>(m, id, f, cx, begun),
        Arch::A64 => compile_with::<a64::A64>(m, id, f, cx, begun),
        Arch::Rv64 => compile_with::<rv64::Rv64>(m, id, f, cx, begun),
        Arch::Wasm32 => unreachable!("a WebAssembly module is not written by this part of the compiler"),
    }
}

const CLEARLY: f64 = 0.95;

fn compile_with<M: Machine>(m: &Module, id: FuncId, f: &Function, cx: &Ctx, begun: Option<Ahead>) -> Code
where
    for<'a> isel::Isel<'a, M>: isel::Select<M>,
    for<'a> emit::Emitter<'a, M>: emit::Emit<M>,
{
    let cx = &cx.of(f);
    if f.frame_never_fits() {
        return compile_with::<M>(m, id, &f.overflowing(), cx, None);
    }
    if begun.is_none() {
        is_valid(m, id, f);
    }
    let mut best: Option<(f32, MFunc<M>, flow::Flow, resolve::Allocation)> = None;
    let mut failure = String::new();
    let masked = M::may_gain_by_masks(f, cx.cpu) && {
        let [plain, masked] = [0, 1].map(|way| {
            let s = select::<M>(m, f, &m.decls[id].given, cx, way);
            timing::estimate(&s.f, &s.fl, cx.cpu).iter().map(|l| l.cycles * s.f.blocks[mir::MBlock(l.block)].freq as f64).sum::<f64>()
        });
        masked < plain * CLEARLY
    };
    let mut begun = begun.and_then(|a| a.0.downcast::<(u8, Selected<M>)>().ok());
    for &way in if masked { &[1] } else { M::ways(m, f, cx) } {
        let s = match begun.take() {
            Some(begun) if begun.0 == way => begun.1.finish(cx),
            _ => select::<M>(m, f, &m.decls[id].given, cx, way),
        };
        let wanted = spill::callee_saved_wanted(&s.f, &s.pressure);
        match allocate(&s.f, &s.fl, &s.live, &s.pressure, wanted, cx) {
            Ok(a) => {
                let fits = way <= 1 || a.keeps_vectors(&s.f);
                let work = if best.is_some() || !fits { a.work(&s.f) } else { 0.0 };
                if best.as_ref().is_none_or(|b| work < b.0) {
                    best = Some((work, s.f, s.fl, a));
                }
                if fits {
                    break;
                }
            }
            Err(e) => failure = e,
        }
    }
    let (_, mf, fl, allocation) = best.unwrap_or_else(|| panic!("register allocation of @{} failed: {failure}", m.decls[id].name));
    M::idle().with_borrow_mut(|asm| {
        M::set_target(asm, cx.target);
        let code = emit::emit(&mf, &fl, &allocation, cx.cpu, cx.small, f.attrs.cold, cx.check, cx.tell, asm);
        let looks_outside = code.asks_system || !mf.machined.is_empty() || f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(f.insts[*i].op, Inst::Syscall(_) | Inst::Privileged(..) | Inst::CycleCount));
        Code { makes_no_texts: texts::makes_none(f), looks_outside, ..code }
    })
}

struct Selected<M: Machine> {
    f: MFunc<M>,
    fl: flow::Flow,
    live: live::Live,
    pressure: spill::Pressure,
}

impl<M: Machine> Selected<M> {
    fn finish(mut self, cx: &Ctx) -> Selected<M> {
        for call in &mut self.f.calls {
            if let Some(changed) = call.target.and_then(cx.clobbers) {
                call.clobbers = M::heard(changed).union(call.also_lost);
            }
        }
        self.pressure.count_calls(&self.f);
        self.live.distances(&self.f, &self.fl);
        self
    }
}

fn select<M: Machine>(m: &Module, f: &Function, given: &[u8], cx: &Ctx, way: u8) -> Selected<M>
where
    for<'a> isel::Isel<'a, M>: isel::Select<M>,
{
    begin::<M>(m, f, given, cx, way).finish(cx)
}

fn begin<M: Machine>(m: &Module, f: &Function, given: &[u8], cx: &Ctx, way: u8) -> Selected<M>
where
    for<'a> isel::Isel<'a, M>: isel::Select<M>,
{
    let expanded = expand_with::<M>(f, cx.cpu, way);
    let mut f = isel::select(m, f, expanded.as_ref().unwrap_or(f), given, way, cx);
    M::share(&mut f);
    let fl = flow::Flow::compute(&mut f);
    let live = live::Live::compute(&f, &fl);
    let mut pressure = spill::pressure(&f, &live);
    let vectors = mir::Class::Vec as usize;
    f.high |= M::has_high_vectors(cx.cpu) && pressure.block.iter().any(|n| n[vectors] > M::PRESSURE[vectors]);
    if sched::schedule(&mut f, &fl, &live, &pressure, cx.cpu, cx.small) {
        pressure = spill::pressure(&f, &live);
    }
    M::settle(&mut f, &fl);
    if f.high {
        f.low = f.low_registers();
    }
    Selected { f, fl, live, pressure }
}

pub fn features_used(arch: Arch, has: Features) -> Features {
    let used = match arch {
        Arch::X64 => x64::timing::USED,
        Arch::A64 => a64::timing::USED,
        Arch::Rv64 => rv64::timing::USED,
        Arch::Wasm32 => Features::NONE,
    };
    has.minus(has.minus(used))
}

pub fn estimate_loops(m: &Module, f: &Function, cx: &Ctx) -> Vec<LoopEstimate> {
    match cx.target.arch {
        Arch::X64 => estimate::<x64::X64>(m, f, cx),
        Arch::A64 => estimate::<a64::A64>(m, f, cx),
        Arch::Rv64 => estimate::<rv64::Rv64>(m, f, cx),
        Arch::Wasm32 => vec![],
    }
}
fn estimate<M: Machine>(m: &Module, f: &Function, cx: &Ctx) -> Vec<LoopEstimate>
where
    for<'a> isel::Isel<'a, M>: isel::Select<M>,
{
    let cx = &cx.of(f);
    let s = select::<M>(m, f, &[], cx, M::ways(m, f, cx)[0]);
    timing::estimate(&s.f, &s.fl, cx.cpu)
}

fn allocate<M: Machine>(f: &MFunc<M>, fl: &flow::Flow, live: &live::Live, pressure: &spill::Pressure, wanted: usize, cx: &Ctx) -> Result<resolve::Allocation, String> {
    let most = M::CALLEE_ORDER.len();
    let first = (wanted, cx.withheld_registers);
    let mut attempts = vec![first];
    attempts.extend((0..=SHRINK_LIMIT).map(|s| (most, s)).filter(|a| *a != first));
    let (cpu, small) = (cx.cpu, cx.small);
    let high: &[bool] = if f.high { &[true, false] } else { &[false] };
    for (high, (saved, shrink)) in high.iter().flat_map(|h| attempts.iter().map(|a| (*h, *a))) {
        let avail = spill::available::<M>(saved, f.ctx.is_some(), high, f.way).union(f.given);
        let attempt = |idle: &[(mir::MBlock, mir::VReg)], residents: &residents::Residents| spill::plan(f, fl, live, pressure, avail, [shrink, shrink, shrink.min(3)], idle, residents);
        let nobody = residents::Residents::default();
        let Some(mut plan) = attempt(&[], &nobody) else { continue };
        let idle = plan.idle_in_loops(f, fl);
        if !idle.is_empty() {
            plan = attempt(&idle, &nobody).filter(|other| other.fetches(f, fl) < plan.fetches(f, fl)).unwrap_or(plan);
        }
        if (saved, shrink) == first && saved < most && plan.worth_more_registers(f, most - saved) {
            continue;
        }
        let finish = |mut plan: spill::Plan| {
            let colors = color::color(f, fl, &plan, cpu, small)?;
            Some(resolve::resolve(f, live, &mut plan, &colors))
        };
        let mut residents = residents::Residents::choose(f, fl, live, pressure, &plan);
        let (first, other) = if residents.is_empty() {
            (finish(plan), None)
        } else {
            let before = residents::fetched(f, fl, &plan);
            let with_residents = || {
                let mut other = attempt(&[], &residents);
                if let Some(o) = &other && !residents.keep_where(fl, &before, &residents::fetched(f, fl, o), 1.0) {
                    other = if residents.is_empty() { None } else { attempt(&[], &residents) };
                }
                other.and_then(finish)
            };
            beside(|| finish(plan), with_residents)
        };
        let Some(mut a) = first else { continue };
        if let Some(other) = other {
            if residents.keep_where(fl, &a.moves_by_block(f), &other.moves_by_block(f), residents::CLEARLY) {
                a = other;
            } else if !residents.is_empty() && let Some(other) = attempt(&[], &residents).and_then(finish) {
                a = other;
            }
        }
        let found = needs::check(f, fl, &a, avail);
        if cx.check {
            let other = check::check(f, fl, live, &a, avail);
            assert!(found.is_ok() == other.is_ok(), "two checks of the registers disagree: {found:?} {other:?}\n{}", dump::dump(f, Some(&a)));
            #[cfg(test)]
            tests::both_find_what_is_spoiled(f, fl, live, &a, avail);
        }
        found.map_err(|e| if cx.check { format!("{e}\n{}", dump::dump(f, Some(&a))) } else { e })?;
        return Ok(a);
    }
    Err("no assignment found".into())
}
