use std::path::{Path, PathBuf};

fn collect(folder: &Path, out: &mut Vec<PathBuf>) {
    println!("cargo::rerun-if-changed={}", folder.display());
    for path in std::fs::read_dir(folder).unwrap().map(|e| e.unwrap().path()).filter(|p| !["testing", "judge", "trails.rs", "report.rs"].iter().any(|n| p.ends_with(n))) {
        if path.is_dir() { collect(&path, out) } else { out.push(path) }
    }
}

fn main() {
    let mut files = vec![];
    collect(Path::new("src"), &mut files);
    files.sort();
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for f in files {
        println!("cargo::rerun-if-changed={}", f.display());
        for b in std::fs::read(f).unwrap().into_iter().filter(|b| *b != b'\r') {
            h = (h ^ b as u64).wrapping_mul(0x100_0000_01b3);
        }
    }
    std::fs::write(Path::new(&std::env::var("OUT_DIR").unwrap()).join("prover.rs"), h.to_string()).unwrap();
}
