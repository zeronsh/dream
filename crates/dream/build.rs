use std::fmt::Write;
use std::path::{Path, PathBuf};

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    println!("cargo::rerun-if-changed={}", dir.display());
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for path in entries.flatten().map(|e| e.path()) {
        if path.is_dir() {
            collect(&path, out);
        } else if path.extension().is_some_and(|e| e == "dream") {
            out.push(path);
        }
    }
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let root = Path::new(&std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("../..").canonicalize().unwrap();
    let mut files = vec![];
    collect(&root.join("std"), &mut files);
    let mut modules: Vec<(String, String, PathBuf)> = files
        .into_iter()
        .map(|f| {
            let relative = f.strip_prefix(&root).unwrap().to_str().unwrap().to_owned();
            (relative.trim_end_matches(".dream").replace('/', "."), relative, f)
        })
        .collect();
    modules.sort();
    let mut table = String::from("pub static MODULES: &[(&str, &str, &str)] = &[\n");
    for (module, relative, file) in &modules {
        writeln!(table, "({module:?}, {relative:?}, include_str!({:?})),", file.to_str().unwrap()).unwrap();
    }
    table += "];\n";
    std::fs::write(Path::new(&std::env::var("OUT_DIR").unwrap()).join("std_modules.rs"), table).unwrap();
}
