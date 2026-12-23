use super::Folders;
use dream_link::{LIBC, SharedLibrary};
use dream_obj::{Arch, Target};
use std::path::{Path, PathBuf};

const FOLDERS: [&str; 5] = ["/usr/local/lib", "/lib64", "/usr/lib64", "/usr/lib", "/lib"];
const FOLDERS_OF_X64: [&str; 3] = ["/usr/local/lib/x86_64-linux-gnu", "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu"];
const FOLDERS_OF_ARM: [&str; 4] = ["/usr/local/lib/aarch64-linux-gnu", "/lib/aarch64-linux-gnu", "/usr/lib/aarch64-linux-gnu", "/usr/aarch64-linux-gnu/lib"];
const FOLDERS_OF_RISCV: [&str; 4] = ["/usr/local/lib/riscv64-linux-gnu", "/lib/riscv64-linux-gnu", "/usr/lib/riscv64-linux-gnu", "/usr/riscv64-linux-gnu/lib"];
const NUMBER_OF_MACHINE: usize = 18;
const KNOWN_FILES: [(&str, &str); 1] = [(LIBC, "libc.so.6")];

fn number_of(file: &str, start: &str) -> Option<Vec<u64>> {
    let rest = file.strip_prefix(start)?;
    rest.split('.').skip(1).map(|n| n.parse().ok()).collect()
}

fn is_elf(path: &Path, arch: Arch) -> bool {
    use std::io::Read;
    let number = match arch {
        Arch::A64 => 183u16,
        Arch::Rv64 => 243,
        _ => 62,
    };
    let mut head = [0; NUMBER_OF_MACHINE + 2];
    std::fs::File::open(path).is_ok_and(|mut f| f.read_exact(&mut head).is_ok() && head.starts_with(b"\x7fELF") && head[NUMBER_OF_MACHINE..] == number.to_le_bytes())
}

pub fn find(folders: Folders<'_>, name: &str, target: Target) -> Option<PathBuf> {
    let arch = target.arch;
    let known = KNOWN_FILES.iter().find(|k| k.0 == name).map(|k| k.1);
    let start = file_of(name);
    let own = match arch {
        Arch::A64 => &FOLDERS_OF_ARM[..],
        Arch::Rv64 => &FOLDERS_OF_RISCV,
        _ => &FOLDERS_OF_X64,
    };
    for folder in folders.iter().map(PathBuf::as_path).chain(own.iter().chain(&FOLDERS).map(Path::new)) {
        let named = folder.join(known.unwrap_or(&start));
        if is_elf(&named, arch) {
            return Some(named);
        }
        let Ok(entries) = std::fs::read_dir(folder) else { continue };
        let versions = entries.flatten().filter_map(|e| {
            let number = number_of(e.file_name().to_str()?, &start)?;
            Some((number, e.path()))
        });
        let mut versions: Vec<_> = versions.collect();
        versions.sort();
        if let Some((_, path)) = versions.into_iter().rev().find(|v| is_elf(&v.1, arch)) {
            return Some(path);
        }
    }
    None
}

fn file_of(name: &str) -> String {
    if name.contains(".so") { name.to_owned() } else { format!("lib{name}.so") }
}

pub fn library(folders: Folders<'_>, name: &str, target: Target) -> Result<SharedLibrary, String> {
    if let Some(path) = find(folders, name, target) {
        let bytes = std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let file = path.file_name().and_then(|f| f.to_str()).ok_or("the file of a library needs a name in UTF-8")?;
        return SharedLibrary::read(name, file, &bytes, target.arch).ok_or_else(|| format!("{} is no shared library for this target", path.display()));
    }
    if target != Target::host() {
        let known = KNOWN_FILES.iter().find(|k| k.0 == name).map(|k| k.1.to_owned());
        return Ok(SharedLibrary::unchecked(name, &known.unwrap_or_else(|| file_of(name))));
    }
    Err(format!("the library `{name}` is not installed: there is no `{}` in the folders of the system; `--library-path=FOLDER` names another one", file_of(name)))
}

pub fn folder_at_start(folder: &str) -> Option<String> {
    (folder.starts_with('/') || folder == "$ORIGIN" || folder.starts_with("$ORIGIN/")).then(|| folder.to_owned())
}
