use dream_codegen::{Ctx, compile};
use dream_cpu::Cpu;
use dream_interp::diff::Campaign;
use dream_interp::fuzz::{Config, generate};
use dream_ir::Conv;
use dream_ir::parse::parse_module;
use dream_obj::{Arch, Target};
use std::panic::{AssertUnwindSafe, catch_unwind};

const PLACES: [(Target, &str); 6] = [(Target::X64_LINUX, "x86-64-v3"), (Target::X64_LINUX, "znver5"), (Target::A64_LINUX, "armv8-a"), (Target::A64_LINUX, "neoverse-v2"), (Target::RV64_LINUX, "rv64gc"), (Target::RV64_LINUX, "rva23")];

#[test]
fn random_programs_are_compiled_for_every_machine() {
    let mut wrong = vec![];
    let mut compiled = [0; PLACES.len()];
    for seed in 0..1200 {
        let (target, name) = PLACES[seed as usize % PLACES.len()];
        let cpu = Cpu::named(name).unwrap();
        let small = seed / 6 % 2 == 0;
        let mut m = if seed / 12 % 2 == 0 { generate(seed, &Config { digests: false, stacks: false, ..Config::native(seed) }) } else { Campaign::kernels(seed, 1).case(seed) }.module;
        if target.arch == Arch::Rv64 && m.decls.iter().any(|d| !matches!(d.sig.conv, Conv::Dream | Conv::Chain)) {
            continue;
        }
        compiled[seed as usize % PLACES.len()] += 1;
        if seed / 24 % 4 != 0 {
            dream_opt::optimize(&mut m, &dream_opt::Opts { cpu, small, ..dream_opt::Opts::default() });
        }
        for (id, f) in m.bodies.iter_enumerated().filter_map(|(id, f)| Some((id, f.as_ref()?))) {
            let cx = Ctx { cpu, check: true, target, small, withheld_registers: seed as u32 / 6 % 13, ..Ctx::default() };
            if catch_unwind(AssertUnwindSafe(|| compile(&m, id, f, &cx))).is_err() {
                wrong.push(format!("seed {seed} for {name}: @{}", m.decls[id].name));
            }
        }
    }
    assert!(compiled.iter().all(|n| *n > 60), "{compiled:?}");
    assert!(wrong.is_empty(), "{} functions are not compiled\n{}", wrong.len(), wrong.iter().take(20).cloned().collect::<Vec<_>>().join("\n"));
}

#[test]
fn a_function_starts_with_the_address_of_its_thread_on_every_machine() {
    let m = parse_module("func @main() -> i64 {\nb0:\n  v0 = threadptr\n  v1 = load.i64 v0 + 80 align 8\n  v2 = load.i64 v0 + 8 align 8\n  v3 = add v1, v2\n  store v3, v0 + 8 align 8\n  ret v3\n}\n").unwrap();
    let main = m.find("main").unwrap();
    for (target, name) in PLACES {
        let cx = Ctx { cpu: Cpu::named(name).unwrap(), check: true, target, ..Ctx::default() };
        assert!(!compile(&m, main, m.bodies[main].as_ref().unwrap(), &cx).bytes.is_empty(), "{name}");
    }
}
