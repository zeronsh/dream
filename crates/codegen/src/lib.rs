mod check;
mod color;
mod dump;
mod emit;
mod expand;
mod flow;
mod isel;
mod isel_mem;
mod isel_scalar;
mod isel_shuffle;
mod isel_vec;
mod layout;
mod live;
mod magic;
mod mir;
mod resolve;
mod rodata;
mod sched;
mod spill;

use dream_ir::{FuncId, Function, Module};
use dream_x64::abi::{CALLER_SAVED, RegSet};
use dream_x64::asm::Asm;
use dream_x64::obj::Code;
use std::cell::RefCell;

pub struct Ctx<'a> {
    pub clobbers: &'a (dyn Fn(FuncId) -> RegSet + Sync),
    pub check: bool,
    pub withheld_registers: u32,
}
impl Default for Ctx<'_> {
    fn default() -> Self {
        Ctx { clobbers: &|_| CALLER_SAVED, check: cfg!(debug_assertions), withheld_registers: 0 }
    }
}

thread_local!(static ASM: RefCell<Asm> = RefCell::new(Asm::new()));
const SHRINK_LIMIT: u32 = 6;

pub fn compile(m: &Module, id: FuncId, f: &Function, cx: &Ctx) -> Code {
    let expanded = expand::expand(f);
    let mut mf = isel::select(m, expanded.as_ref().unwrap_or(f), cx);
    let fl = flow::Flow::compute(&mut mf);
    let mut live = live::Live::compute(&mf, &fl);
    let mut pressure = spill::pressure(&mf, &live);
    if sched::schedule(&mut mf, &fl, &mut live, &pressure) {
        pressure = spill::pressure(&mf, &live);
    }
    let wanted = spill::callee_saved_wanted(&mf, &pressure);
    let allocation = allocate(&mf, &fl, &live, &pressure, wanted, cx).unwrap_or_else(|e| panic!("register allocation of @{} failed: {e}", m.decls[id].name));
    ASM.with_borrow_mut(|asm| emit::emit(&mf, &fl, &allocation, asm))
}

fn allocate(f: &mir::MFunc, fl: &flow::Flow, live: &live::Live, pressure: &spill::Pressure, wanted: usize, cx: &Ctx) -> Result<resolve::Allocation, String> {
    let first = (wanted, cx.withheld_registers);
    let mut attempts = vec![first];
    attempts.extend((0..=SHRINK_LIMIT).map(|s| (6, s)).filter(|a| *a != first));
    for (saved, shrink) in attempts {
        let avail = spill::available(saved, f.ctx.is_some());
        let Some(plan) = spill::plan(f, fl, live, pressure, avail, [shrink, shrink]) else { continue };
        let Some(colors) = color::color(f, fl, &plan) else { continue };
        let a = resolve::resolve(f, live, &plan, &colors);
        if cx.check {
            check::check(f, fl, &a, avail).map_err(|e| format!("{e}\n{}", dump::dump(f, Some(&a))))?;
        }
        return Ok(a);
    }
    Err("no assignment found".into())
}
