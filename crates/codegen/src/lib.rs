mod check;
mod color;
mod dump;
mod expand;
mod flow;
mod frame;
mod isel;
mod layout;
mod live;
mod machine;
mod magic;
mod mir;
mod resolve;
mod rodata;
mod sched;
mod spill;
mod timing;
mod x64;

pub use expand::expand;

use dream_cpu::{Cpu, Features};
use dream_ir::{FuncId, Function, Module};
use dream_x64::abi::{CALLER_SAVED, RegSet};
use dream_x64::asm::Asm;
use dream_x64::obj::Code;
use std::cell::RefCell;
use machine::Machine;
use x64::{MFunc, X64, emit, timing::USED};

pub use timing::LoopEstimate;

pub struct Ctx<'a> {
    pub clobbers: &'a (dyn Fn(FuncId) -> RegSet + Sync),
    pub check: bool,
    pub cpu: &'a Cpu,
    pub withheld_registers: u32,
}
impl Default for Ctx<'_> {
    fn default() -> Self {
        Ctx { clobbers: &|_| CALLER_SAVED, check: cfg!(debug_assertions), cpu: Cpu::baseline(), withheld_registers: 0 }
    }
}

thread_local!(static ASM: RefCell<Asm> = RefCell::new(Asm::new()));
const SHRINK_LIMIT: u32 = 6;

pub fn compile(m: &Module, id: FuncId, f: &Function, cx: &Ctx) -> Code {
    if f.frame_never_fits() {
        return compile(m, id, &f.overflowing(), cx);
    }
    let Selected { f: mf, fl, live, pressure } = select(m, f, cx);
    let wanted = spill::callee_saved_wanted(&mf, &pressure);
    let allocation = allocate(&mf, &fl, &live, &pressure, wanted, cx).unwrap_or_else(|e| panic!("register allocation of @{} failed: {e}", m.decls[id].name));
    ASM.with_borrow_mut(|asm| emit::emit(&mf, &fl, &allocation, cx.cpu, asm))
}

struct Selected {
    f: MFunc,
    fl: flow::Flow,
    live: live::Live,
    pressure: spill::Pressure,
}

fn select(m: &Module, f: &Function, cx: &Ctx) -> Selected {
    let expanded = expand(f, cx.cpu);
    let mut f = isel::select(m, expanded.as_ref().unwrap_or(f), cx);
    let fl = flow::Flow::compute(&mut f);
    let mut live = live::Live::compute(&f, &fl);
    let mut pressure = spill::pressure(&f, &live);
    if sched::schedule(&mut f, &fl, &live, &pressure, cx.cpu) {
        pressure = spill::pressure(&f, &live);
    }
    live.distances(&f, &fl);
    Selected { f, fl, live, pressure }
}

pub fn features_used(cpu: &Cpu) -> Features {
    cpu.features.minus(cpu.features.minus(USED))
}

pub fn estimate_loops(m: &Module, f: &Function, cx: &Ctx) -> Vec<LoopEstimate> {
    let s = select(m, f, cx);
    timing::estimate(&s.f, &s.fl, cx.cpu)
}

fn allocate(f: &MFunc, fl: &flow::Flow, live: &live::Live, pressure: &spill::Pressure, wanted: usize, cx: &Ctx) -> Result<resolve::Allocation, String> {
    let most = X64::CALLEE_ORDER.len();
    let first = (wanted, cx.withheld_registers);
    let mut attempts = vec![first];
    attempts.extend((0..=SHRINK_LIMIT).map(|s| (most, s)).filter(|a| *a != first));
    for (saved, shrink) in attempts {
        let avail = spill::available::<X64>(saved, f.ctx.is_some());
        let Some(plan) = spill::plan(f, fl, live, pressure, avail, [shrink, shrink]) else { continue };
        if (saved, shrink) == first && saved < most && plan.worth_more_registers(f, most - saved) {
            continue;
        }
        let Some(colors) = color::color(f, fl, &plan) else { continue };
        let a = resolve::resolve(f, live, &plan, &colors);
        if cx.check {
            check::check(f, fl, &a, avail).map_err(|e| format!("{e}\n{}", dump::dump(f, Some(&a))))?;
        }
        return Ok(a);
    }
    Err("no assignment found".into())
}
