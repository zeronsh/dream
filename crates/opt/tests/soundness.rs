use dream_cpu::{Arch, Cpu};
use dream_interp::diff::{check_transform, programs_in, well_defined};
use dream_opt::{Opts, optimize, optimize_with, pipeline};
use std::path::Path;

#[test]
fn every_pass_keeps_the_meaning_of_hard_programs() {
    let mut failures = vec![];
    for (name, c) in programs_in(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness")) {
        if let Err(e) = well_defined(&c) {
            failures.push(format!("{name}: the program itself is not well defined: {e}"));
            continue;
        }
        for small in [false, true] {
            let opts = Opts { verify: true, small, ..Opts::default() };
            for pass in pipeline::ALL {
                if let Err(e) = check_transform(&c, &|m| drop(optimize_with(m, &opts, &[*pass, *pass]))) {
                    failures.push(format!("{name}, {}{}: {e}", pass.name, if small { " made for size" } else { "" }));
                }
            }
            if let Err(e) = check_transform(&c, &|m| drop(optimize(m, &opts))) {
                failures.push(format!("{name}, the whole pipeline{}: {e}", if small { " made for size" } else { "" }));
            }
        }
        for cpu in [Arch::X64, Arch::A64, Arch::Rv64].into_iter().flat_map(Cpu::all) {
            if let Err(e) = check_transform(&c, &|m| drop(optimize(m, &Opts { verify: true, cpu, ..Opts::default() }))) {
                failures.push(format!("{name}, the whole pipeline for {}: {e}", cpu.name));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
