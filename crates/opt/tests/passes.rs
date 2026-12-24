use dream_opt::{Opts, optimize, optimize_with, pass_named};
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
        let name = dir.file_name().unwrap().to_str().unwrap();
        let opts = Opts { verify: true, ..Opts::default() };
        for path in files(&dir).into_iter().filter(|p| p.extension().is_some_and(|e| e == "ir")) {
            let mut m = dream_ir::parse::parse_module(&std::fs::read_to_string(&path).unwrap()).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            if name == "pipeline" {
                optimize(&mut m, &opts);
            } else {
                optimize_with(&mut m, &opts, &[pass_named(name).unwrap_or_else(|| panic!("no pass called {name}"))]);
            }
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

#[test]
fn what_follows_a_long_way_is_not_rare() {
    use std::fmt::Write;
    let mut text = "func @slow(v0: i64) -> i64 noinline cold {\nb0:\n  ret v0\n}\n\nfunc @long(v0: i64) -> i64 export {\nb0:\n  v1 = iconst.i64 10\n  jump b1(v0)\n".to_string();
    let turns = 200;
    for k in 0..turns {
        let (b, v) = (1 + 3 * k, 10 + 10 * k);
        write!(text, "b{b}(v{v}: i64):\n  v{} = cmp.ult v{v}, v1\n  br v{}, b{}, b{}(v{v})\nb{}:\n  v{} = call @slow(v{v})\n  jump b{}(v{})\nb{}(v{}: i64):\n  v{} = mul v{}, v{}\n  jump b{}(v{})\n", v + 1, v + 1, b + 1, b + 2, b + 1, v + 2, b + 2, v + 2, b + 2, v + 3, v + 4, v + 3, v + 3, b + 3, v + 4).unwrap();
    }
    let (b, v) = (1 + 3 * turns, 10 + 10 * turns);
    write!(text, "b{b}(v{v}: i64):\n  v{} = call @slow(v{v})\n  v{} = cmp.eq v{}, v1\n  br v{}, b{}, b{}\nb{}:\n  ret v1\nb{}:\n  ret v{}\n}}\n", v + 1, v + 2, v + 1, v + 2, b + 1, b + 2, b + 1, b + 2, v + 1).unwrap();
    let mut m = dream_ir::parse::parse_module(&text).unwrap();
    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[pass_named("clean-cfg").unwrap()]);
    let f = m.bodies[m.find("long").unwrap()].as_ref().unwrap();
    let cfg = dream_ir::cfg::Cfg::compute(f);
    let rare = cfg.rpo.iter().filter(|b| f.blocks[**b].cold).count();
    assert_eq!(rare, turns, "{m}");
}
