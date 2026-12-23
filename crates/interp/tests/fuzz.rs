use dream_interp::diff::*;
use dream_interp::fuzz::{Case, mutate};
use dream_ir::{BinOp, Inst, Module};

fn survives_text(c: &Case) -> Result<(), String> {
    let r = well_defined(c)?;
    let mut m = c.module.clone();
    m.bodies.iter_mut().flatten().for_each(|f| f.compact());
    let text = m.to_string();
    let back = dream_ir::parse::parse_module(&text).map_err(|e| format!("does not parse: {e}"))?;
    refines(&r, &run(&back, c.entry, &c.mem, FUZZ_LIMITS))
}

#[test]
fn generated_programs_are_defined() {
    Campaign::new(0, 3000).expect_clean(&survives_text);
}

#[test]
fn generated_loops_are_valid() {
    for seed in 0..6000 {
        let c = Campaign::kernels(seed, 1).case(seed);
        dream_ir::verify::module(&c.module).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
    }
}
#[test]
fn native_programs_are_defined() {
    Campaign::native(0, 3000).expect_clean(&survives_text);
}

#[test]
fn generation_is_deterministic() {
    for seed in 0..50 {
        for c in [Campaign::new(0, 0), Campaign::native(0, 0)] {
            assert_eq!(c.case(seed).module.to_string(), c.case(seed).module.to_string());
        }
    }
}

#[test]
fn miscompiles_are_found_and_reduced() {
    let broken = |m: &mut Module| {
        for f in m.bodies.iter_mut().flatten() {
            for n in f.insts.iter_mut() {
                if let Inst::Bin(op @ BinOp::AShr, ..) = &mut n.op {
                    *op = BinOp::LShr;
                }
            }
        }
    };
    let mut c = Campaign::new(0, 1000);
    c.max_failures = 8;
    let f = c.run(&|c| check_transform(c, &broken));
    assert!(f.len() == 8);
    let size = |m: &Module| m.bodies.iter().flatten().map(|f| f.live_insts()).sum::<usize>();
    let large: Vec<_> = f.iter().filter(|x| size(&x.reduced.module) >= 20).collect();
    assert!(large.len() <= 1, "{} are not reduced far enough\n{}", large.len(), large[0]);
}

#[test]
fn compact_preserves_meaning() {
    Campaign::new(5000, 1000).expect_clean(&|c| check_transform(c, &|m| m.bodies.iter_mut().flatten().for_each(|f| f.compact())));
}

#[test]
fn both_engines_agree() {
    Campaign::new(20_000, 3000).expect_clean(&|c| check_native(c, &run_fast));
    Campaign::native(20_000, 3000).expect_clean(&|c| check_native(c, &run_fast));
}

#[test]
fn fast_engine_survives_broken_programs() {
    Campaign::new(40_000, 2000).expect_clean(&|c| {
        let mut k = c.clone();
        mutate(k.mem[8] as u64 | (k.mem[17] as u64) << 8, &mut k.module);
        run_fast_with(&k.module, k.entry, &mut k.mem.clone(), 1_000_000);
        check_native(&k, &run_fast)
    });
}

#[test]
fn native_differences_are_found() {
    let c = Campaign { max_failures: 1, reduce: false, ..Campaign::new(0, 50) };
    let wrong_memory = |m: &Module, f, mem: &mut [u8]| {
        let r = run_fast(m, f, mem);
        mem[900] ^= 1;
        r
    };
    assert!(!c.run(&|c| check_native(c, &wrong_memory)).is_empty());
}
