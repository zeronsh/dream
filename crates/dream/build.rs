use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

#[path = "../base/src/sha256.rs"]
mod sha256;
use sha256::{Digest, sha256};
#[path = "../base/src/squeezed.rs"]
#[allow(dead_code)]
mod squeezed;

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

fn all_below(folder: &Path, out: &mut Vec<PathBuf>) {
    println!("cargo::rerun-if-changed={}", folder.display());
    let mut entries: Vec<PathBuf> = std::fs::read_dir(folder).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for path in entries.into_iter().filter(|p| !p.file_name().unwrap().to_string_lossy().starts_with('.') && !p.ends_with("dream.lock")) {
        if path.is_dir() {
            all_below(&path, out);
        } else {
            println!("cargo::rerun-if-changed={}", path.display());
            out.push(path);
        }
    }
}

fn camel(name: &str) -> String {
    name.split('_').map(|w| w[..1].to_uppercase() + &w[1..]).collect()
}

fn brought(folder: &Path, public: &str, out: &mut Vec<(String, String)>) {
    let text = std::fs::read_to_string(folder.join("src").join(public.replace('.', "/")).with_extension("dream")).unwrap_or_else(|e| panic!("{public}: {e}"));
    let name_after = |line: &str, start: &str| line.strip_prefix(start).and_then(|l| l.split('(').next()).map(str::to_owned);
    for line in text.lines() {
        if let Some(name) = name_after(line, "pub macro ") {
            let is_attribute = line.contains(": Item)");
            out.push((if is_attribute { format!("@{name}") } else { format!("{name}!") }, format!("{public}.{name}")));
        }
        if let Some(name) = name_after(line, "pub comptime fn derive_") {
            out.push((format!("derive_{name}"), format!("{public}.{}", camel(&name))));
        }
    }
}

fn digest(files: &BTreeMap<String, PathBuf>) -> Digest {
    let mut listing = String::new();
    for (relative, file) in files {
        let text = std::fs::read(file).unwrap();
        sha256(&text).iter().for_each(|b| write!(listing, "{b:02x}").unwrap());
        writeln!(listing, " {} {relative}", text.len()).unwrap();
    }
    sha256(listing.as_bytes())
}

fn official(packages: &Path, out: &Path) -> String {
    println!("cargo::rerun-if-changed={}", packages.display());
    let mut folders: Vec<PathBuf> = std::fs::read_dir(packages).unwrap().map(|e| e.unwrap().path()).filter(|p| p.join("dream.toml").is_file()).collect();
    folders.sort();
    let names: Vec<String> = folders.iter().map(|f| f.file_name().unwrap().to_str().unwrap().to_owned()).collect();
    let mut table = String::from("pub static OFFICIAL: &[Official] = &[\n");
    for folder in folders {
        let description = std::fs::read_to_string(folder.join("dream.toml")).unwrap();
        let of = |key: &str| description.lines().find_map(|l| l.strip_prefix(key)?.trim().strip_prefix('=')?.trim().strip_prefix('"')?.strip_suffix('"').map(str::to_owned)).unwrap_or_else(|| panic!("{} has no {key}", folder.display()));
        let below = |head: &str| description.split_once(&format!("[{head}]\n")).map_or("", |d| d.1.split("\n[").next().unwrap()).to_owned();
        let moved: Vec<(String, String)> = below("from_std").lines().filter_map(|l| l.split_once('=')).map(|(old, new)| (format!("std.{}", old.trim()), new.trim().trim_matches('"').into())).collect();
        let public = description.lines().find_map(|l| l.strip_prefix("public = [")).map_or(vec![of("name")], |l| l.trim_end_matches(']').split(',').map(|m| m.trim().trim_matches('"').to_owned()).collect());
        let mut brings = vec![];
        public.iter().for_each(|m| brought(&folder, m, &mut brings));
        let mut files = vec![];
        all_below(&folder, &mut files);
        let mut uses: Vec<String> = vec![];
        for text in files.iter().filter(|f| f.extension().is_some_and(|e| e == "dream")).map(|f| std::fs::read_to_string(f).unwrap()) {
            uses.extend(names.iter().filter(|n| text.lines().filter_map(|l| l.strip_prefix("pub ").unwrap_or(l).strip_prefix("use ")).any(|l| l.strip_prefix(&n[..]).is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')))).cloned());
        }
        uses.sort();
        uses.dedup();
        uses.retain(|n| *n != of("name"));
        let files: BTreeMap<String, PathBuf> = files.into_iter().map(|f| (f.strip_prefix(&folder).unwrap().to_str().unwrap().replace('\\', "/"), f)).collect();
        writeln!(table, "Official {{ name: {:?}, version: {:?}, moved: &{moved:?}, brings: &{brings:?}, uses: &{uses:?}, digest: {:?}, files: &[", of("name"), of("version"), digest(&files)).unwrap();
        let mut all = vec![];
        for (relative, file) in files {
            let text = std::fs::read(file).unwrap();
            write!(table, "({relative:?}, {}), ", text.len()).unwrap();
            all.extend(text);
        }
        let squeezed = out.join(of("name")).with_added_extension("squeezed");
        std::fs::write(&squeezed, squeezed::squeeze(&all)).unwrap();
        writeln!(table, "], squeezed: include_bytes!({squeezed:?}) }},").unwrap();
    }
    table + "];\n"
}

fn version(root: &Path, out: &Path) -> String {
    let version = std::env::var("CARGO_PKG_VERSION").unwrap();
    let is_shown = version.contains('-') && out.components().any(|c| c.as_os_str() == "release") && root.join(".git").exists();
    let git = |args: &[&str]| {
        let done = std::process::Command::new("git").arg("-C").arg(root).args(args).output().ok().filter(|done| done.status.success())?;
        Some(String::from_utf8(done.stdout).ok()?.trim().to_owned())
    };
    let commit = || {
        let moves = root.join(git(&["rev-parse", "--git-path", "logs/HEAD"])?);
        moves.is_file().then(|| println!("cargo::rerun-if-changed={}", moves.display()))?;
        git(&["rev-parse", "--short=8", "HEAD"])
    };
    match is_shown.then(commit).flatten() {
        Some(commit) => format!("{version} ({commit})"),
        None => version,
    }
}

fn links_with_lld() -> bool {
    let of = |name: &str| std::env::var(name).unwrap_or_default();
    let is_usual = of("TARGET") == "x86_64-unknown-linux-gnu" && of("HOST") == of("TARGET") && of("RUSTC_LINKER").is_empty() && !of("CARGO_ENCODED_RUSTFLAGS").contains("fuse-ld");
    let toolchain = || std::process::Command::new(of("RUSTC")).args(["--print", "sysroot"]).output().ok().and_then(|o| String::from_utf8(o.stdout).ok());
    is_usual && toolchain().is_some_and(|t| Path::new(t.trim()).join("lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld/ld.lld").exists())
}

fn leave_out_what_never_runs(directory: &Path) {
    if !links_with_lld() {
        return;
    }
    println!("cargo::rustc-link-arg-bins=-Wl,--icf=all");
    if directory.components().any(|c| c.as_os_str() == "release") {
        let script = directory.join("without_tables_to_unwind.ld");
        std::fs::write(&script, "SECTIONS { /DISCARD/ : { *(.eh_frame) } } INSERT AFTER .text;\n").unwrap();
        println!("cargo::rustc-link-arg-bins=-Wl,--no-eh-frame-hdr,-T,{}", script.display());
    }
}

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-changed=../base/src/sha256.rs");
    println!("cargo::rerun-if-changed=../base/src/squeezed.rs");
    if std::env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "linux" || os == "freebsd") {
        println!("cargo::rustc-link-arg-bins=-no-pie");
    }
    if std::env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "linux") {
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
    let mut table = format!("static MODULES: [Embedded; {}] = [\n", modules.len());
    let directory = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    for (name, relative, file) in &modules {
        let text = std::fs::read_to_string(file).unwrap();
        let [squeezed, lines] = ["squeezed", "lines"].map(|what| directory.join(name).with_added_extension(what));
        std::fs::write(&squeezed, squeezed::squeeze(text.as_bytes())).unwrap();
        std::fs::write(&lines, squeezed::lengths_of_lines(&text)).unwrap();
        writeln!(table, "Embedded {{ name: {name:?}, path: {relative:?}, text: Squeezed::new(include_bytes!({squeezed:?}), {}, include_bytes!({lines:?})) }},", text.len()).unwrap();
    }
    table += "];\n";
    leave_out_what_never_runs(&directory);
    println!("cargo::rustc-env=VERSION_OF_DREAM={}", version(&root, &directory));
    std::fs::write(directory.join("std_modules.rs"), table).unwrap();
    std::fs::write(directory.join("official.rs"), official(&root.join("packages"), &directory)).unwrap();
}
