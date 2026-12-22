use dream_opt::{Opts, optimize_with, pass_named};
use std::path::{Path, PathBuf};

fn files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    v.sort();
    v
}

#[test]
fn passes_produce_the_expected_ir() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/passes");
    let bless = std::env::var_os("DREAM_BLESS").is_some();
    let mut failures = vec![];
    for dir in files(&root) {
        let pass = pass_named(dir.file_name().unwrap().to_str().unwrap()).unwrap_or_else(|| panic!("no pass for {}", dir.display()));
        for path in files(&dir).into_iter().filter(|p| p.extension().is_some_and(|e| e == "ir")) {
            let mut m = dream_ir::parse::parse_module(&std::fs::read_to_string(&path).unwrap()).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[pass]);
            for f in m.bodies.iter_mut().flatten() {
                f.compact();
            }
            let got = m.to_string();
            let expect = path.with_extension("expect");
            if bless {
                std::fs::write(&expect, &got).unwrap();
            } else if std::fs::read_to_string(&expect).unwrap_or_default() != got {
                failures.push(format!("{}:\n{got}", path.display()));
            }
        }
    }
    assert!(failures.is_empty(), "{} cases changed\n{}", failures.len(), failures.join("\n"));
}
