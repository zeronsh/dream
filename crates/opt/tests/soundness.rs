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
        let opts = Opts { verify: true, ..Opts::default() };
        for pass in pipeline::ALL {
            if let Err(e) = check_transform(&c, &|m| drop(optimize_with(m, &opts, &[*pass, *pass]))) {
                failures.push(format!("{name}, {}: {e}", pass.name));
            }
        }
        if let Err(e) = check_transform(&c, &|m| drop(optimize(m, &opts))) {
            failures.push(format!("{name}, the whole pipeline: {e}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
