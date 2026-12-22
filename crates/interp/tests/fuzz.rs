use dream_interp::diff::*;
use dream_ir::{BinOp, Inst, Module};

#[test]
fn generated_programs_are_defined() {
    let c = Campaign::new(0, 3000);
    c.expect_clean(&|c| {
        let r = well_defined(c)?;
        let mut m = c.module.clone();
        m.bodies.iter_mut().flatten().for_each(|f| f.compact());
        let text = m.to_string();
        let back = dream_ir::parse::parse_module(&text).map_err(|e| format!("does not parse: {e}"))?;
        refines(&r, &run(&back, c.entry, &c.mem, FUZZ_LIMITS))
    });
}

#[test]
fn generation_is_deterministic() {
    for seed in 0..50 {
        let c = Campaign::new(0, 0);
        assert_eq!(c.case(seed).module.to_string(), c.case(seed).module.to_string());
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
    let mut c = Campaign::new(0, 400);
    c.max_failures = 1;
    let f = c.run(&|c| check_transform(c, &broken));
    assert!(!f.is_empty());
    let size: usize = f[0].reduced.module.bodies.iter().flatten().map(|f| f.live_insts()).sum();
    assert!(size < 20, "{}", f[0]);
}

#[test]
fn compact_preserves_meaning() {
    Campaign::new(5000, 1000).expect_clean(&|c| check_transform(c, &|m| m.bodies.iter_mut().flatten().for_each(|f| f.compact())));
}
