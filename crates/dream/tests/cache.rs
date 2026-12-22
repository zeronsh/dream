use dream_base::par::par_for;
use dream_interp::fuzz::{Config, generate, mutate};
use dream_ir::Module;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Bench {
    dir: PathBuf,
    mode: &'static str,
}

impl Bench {
    fn compile(&self, module: &str, cache: &str) -> Vec<u8> {
        let source = self.dir.join("module.ir");
        let output = self.dir.join("program");
        std::fs::write(&source, module).unwrap();
        let _ = std::fs::remove_file(&output);
        let run = Command::new(env!("CARGO_BIN_EXE_dream")).arg("ir").arg(&source).args([self.mode, cache, "-o"]).arg(&output).output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        std::fs::read(&output).unwrap()
    }
}

fn exported(mut m: Module, entry: dream_ir::FuncId) -> Module {
    m.entry = Some(entry);
    for id in m.bodies.ids() {
        m.decls[id].attrs.export = true;
        if let Some(f) = &mut m.bodies[id] {
            f.attrs.export = true;
        }
    }
    m
}

#[test]
fn cached_builds_are_byte_identical_to_clean_ones() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache");
    let _ = std::fs::remove_dir_all(&root);
    par_for(48, 1, |i| {
        let seed = i as u64;
        let bench = Bench { dir: root.join(i.to_string()), mode: ["--opt", "--opt", "--fast"][i % 3] };
        std::fs::create_dir_all(&bench.dir).unwrap();
        let cache = format!("--cache={}", bench.dir.join("store").display());
        let case = generate(seed, &Config { functions: 8, shuffle_blocks: false, ..Config::varied(seed) });
        let original = exported(case.module, case.entry);
        let mut edited = original.clone();
        mutate(seed, &mut edited);
        let original = original.to_string();
        let renumbered = format!("global $first align 1 x01\nfunc @first() export {{\nb0:\n  ret\n}}\n{original}");
        for module in [&original, &original, &edited.to_string(), &renumbered, &original] {
            let clean = bench.compile(module, "--no-cache");
            assert!(bench.compile(module, &cache) == clean, "seed {seed} {}", bench.mode);
        }
        std::fs::remove_dir_all(&bench.dir).unwrap();
    });
}
