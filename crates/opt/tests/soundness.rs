use dream_interp::diff::{check_transform, well_defined};
use dream_interp::fuzz::Case;
use dream_ir::parse::parse_module;
use dream_opt::{Opts, optimize, optimize_with, pipeline};
use std::path::Path;

fn case(name: &str, text: &str) -> Case {
    let module = parse_module(text).unwrap_or_else(|e| panic!("{name}: {e}"));
    dream_ir::verify::module(&module).unwrap_or_else(|e| panic!("{name}: {e}"));
    let entry = module.find("main").unwrap_or_else(|| panic!("{name}: no @main"));
    let mem = (0..512u32).map(|i| (i / 8 * 7 + 1) as u8 * (i % 8 == 0) as u8).collect();
    Case { module, entry, mem }
}

#[test]
fn every_pass_keeps_the_meaning_of_hard_programs() {
    let mut paths: Vec<_> = std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness")).unwrap().map(|e| e.unwrap().path()).collect();
    paths.sort();
    let mut failures = vec![];
    for path in &paths {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let c = case(name, &std::fs::read_to_string(path).unwrap());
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
