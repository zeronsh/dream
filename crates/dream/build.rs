use std::fmt::Write;
use std::path::{Path, PathBuf};

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    println!("cargo::rerun-if-changed={}", dir.display());
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for path in entries.flatten().map(|e| e.path()) {
        if path.is_dir() {
            collect(&path, out);
        } else if path.extension().is_some_and(|e| e == "dream") {
            println!("cargo::rerun-if-changed={}", path.display());
            out.push(path);
        }
    }
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    if std::env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "linux") {
        println!("cargo::rustc-link-arg-bins=-no-pie");
        for registration in ["__register_frame_info", "__deregister_frame_info"] {
            println!("cargo::rustc-link-arg-bins=-Wl,--wrap={registration}");
        }
    }
    let is_msvc = std::env::var("CARGO_CFG_TARGET_ENV").is_ok_and(|env| env == "msvc");
    if std::env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "windows") {
        let options: &[&str] = if is_msvc { &["/DYNAMICBASE:NO", "/FIXED"] } else { &["-Wl,--disable-dynamicbase"] };
        options.iter().for_each(|option| println!("cargo::rustc-link-arg-bins={option}"));
    }
    let root = Path::new(&std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("../..").canonicalize().unwrap();
    let mut files = vec![];
    collect(&root.join("std"), &mut files);
    let mut modules: Vec<(String, String, PathBuf)> = files
        .into_iter()
        .map(|file| {
            let relative = file.strip_prefix(&root).unwrap().to_str().unwrap().replace('\\', "/");
            (relative.trim_end_matches(".dream").replace('/', "."), relative, file)
        })
        .collect();
    modules.sort();
    let mut table = String::from("static MODULES: &[Embedded] = &[\n");
    for (name, relative, file) in &modules {
        writeln!(table, "Embedded {{ name: {name:?}, path: {relative:?}, text: include_str!({file:?}) }},").unwrap();
    }
    table += "];\n";
    let directory = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    std::fs::write(directory.join("std_modules.rs"), table).unwrap();
}
