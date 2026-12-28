use crate::mir::*;
use crate::{Ctx, compile};
use dream_base::BitSet;
use dream_cpu::Cpu;
use dream_interp::fuzz::{Config, generate};
use dream_interp::rng::Rng;
use dream_ir::Module;
use dream_obj::Target;
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

const PLACES: [(Target, &str); 3] = [(Target::X64_LINUX, "x86-64-v3"), (Target::X64_LINUX, "znver5"), (Target::A64_LINUX, "armv8-a")];

thread_local! {
    static LEFT_OUT: Cell<Option<u64>> = const { Cell::new(None) };
}

pub fn leave_one_out<M: Machine>(f: &MFunc<M>, again: &mut BitSet) {
    let Some(seed) = LEFT_OUT.get() else { return };
    let compares: Vec<usize> = (0..f.insts.len()).filter(|i| M::only_compares(&f.insts[*i]) && !again.contains(*i)).collect();
    LEFT_OUT.set(None);
    if !compares.is_empty() {
        again.insert(compares[Rng::new(seed).below(compares.len())]);
        LEFT_OUT.set(Some(seed));
    }
}

fn program(seed: u64) -> Module {
    let how = if seed % 5 == 4 { Config::tangled(seed) } else { Config::varied(seed) };
    generate(seed, &Config { digests: false, newer: false, stacks: false, ..how }).module
}

#[test]
fn a_comparison_that_is_missing_stops_the_compiler() {
    for (target, name) in PLACES {
        let (mut refused, mut taken) = (0, 0);
        for seed in 0..40 {
            let m = program(seed);
            for (id, body) in m.bodies.iter_enumerated().filter_map(|(id, b)| Some((id, b.as_ref()?))) {
                LEFT_OUT.set(Some(seed));
                let done = catch_unwind(AssertUnwindSafe(|| compile(&m, id, body, &Ctx { cpu: Cpu::named(name).unwrap(), target, ..Ctx::default() })));
                if LEFT_OUT.take().is_some() {
                    *(if done.is_err() { &mut refused } else { &mut taken }) += 1;
                }
            }
        }
        println!("{name}: {refused} refused, {taken} taken");
        assert!(refused > 50 && taken * 20 < refused, "{name}: {refused} refused, {taken} taken");
    }
}
