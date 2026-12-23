use super::Folders;
use crate::cli::Options;
use dream_link::SharedLibrary;
use dream_obj::{Arch, Form, Target};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const KITS: [&str; 3] = [
    "/var/db/xcode_select_link/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk",
    "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk",
    "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk",
];
const FRAMEWORKS: &str = "System/Library/Frameworks";
const PARTS_OF_THE_SYSTEM: [&str; 6] = ["c", "m", "pthread", "dl", "System", "rt"];
const NUMBERED: [(&str, &str); 9] = [
    ("System", "libSystem.B.dylib"),
    ("objc", "libobjc.A.dylib"),
    ("c++", "libc++.1.dylib"),
    ("z", "libz.1.dylib"),
    ("iconv", "libiconv.2.dylib"),
    ("xml2", "libxml2.2.dylib"),
    ("curl", "libcurl.4.dylib"),
    ("bz2", "libbz2.1.0.dylib"),
    ("ncurses", "libncurses.5.4.dylib"),
];
const DEEPEST: usize = 4;

fn kit() -> Option<&'static Path> {
    static KIT: OnceLock<Option<PathBuf>> = OnceLock::new();
    let given = || std::env::var_os("SDKROOT").map(PathBuf::from);
    KIT.get_or_init(|| given().into_iter().chain(KITS.map(PathBuf::from)).find(|k| k.join("usr/lib/libSystem.tbd").is_file())).as_deref()
}

fn known(name: &str) -> &str {
    if PARTS_OF_THE_SYSTEM.contains(&name) { "System" } else { name }
}
fn framework(name: &str) -> Option<&str> {
    let whole = name.strip_suffix(".framework")?;
    Some(whole.rsplit_once('/').map_or(whole, |w| w.1))
}
fn is_library(path: &PathBuf) -> bool {
    path.is_file()
}

pub fn find(folders: Folders<'_>, name: &str, _: Arch) -> Option<PathBuf> {
    let name = known(name);
    let in_kit = |folder: &str| kit().map(|k| k.join(folder));
    if let Some(short) = framework(name) {
        let folders = folders.iter().cloned().chain(in_kit(FRAMEWORKS)).chain([PathBuf::from("/Library/Frameworks")]);
        return folders.flat_map(|f| [f.join(name).join(format!("{short}.tbd")), f.join(name).join(short)]).find(is_library);
    }
    let files = if name.contains(".dylib") { [name.to_owned(), name.replace(".dylib", ".tbd")] } else { [format!("lib{name}.dylib"), format!("lib{name}.tbd")] };
    let folders = folders.iter().cloned().chain(in_kit("usr/lib")).chain([PathBuf::from("/usr/local/lib")]);
    folders.flat_map(|f| files.clone().map(|file| f.join(file))).find(is_library)
}

fn read(name: &str, path: &Path) -> Result<SharedLibrary, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let file = path.file_name().and_then(|f| f.to_str()).ok_or("the file of a library needs a name in UTF-8")?;
    let found = if bytes.starts_with(b"---") { String::from_utf8(bytes).ok().and_then(|t| SharedLibrary::of_stubs(name, t)) } else { SharedLibrary::read(name, file, &bytes, Arch::A64) };
    let mut library = found.ok_or_else(|| format!("{} is no shared library for macOS on ARM", path.display()))?;
    if !library.file.starts_with(['/', '@']) {
        library.file = format!("@rpath/{}", library.file.rsplit('/').next().unwrap_or(file));
    }
    Ok(library)
}

fn with_reexported(mut library: SharedLibrary, depth: usize) -> SharedLibrary {
    if depth == DEEPEST {
        return library;
    }
    for file in std::mem::take(&mut library.reexported) {
        let in_kit = kit().map(|k| k.join(format!("{}.tbd", file.trim_start_matches('/').trim_end_matches(".dylib"))));
        let found = in_kit.into_iter().chain([PathBuf::from(&file)]).find(is_library).and_then(|p| read(&file, &p).ok());
        library.also.extend(found.map(|l| with_reexported(l, depth + 1)));
    }
    library
}

fn names_in_the_system(name: &str) -> Vec<String> {
    let name = known(name);
    if let Some(short) = framework(name) {
        return vec![format!("/{FRAMEWORKS}/{name}/Versions/A/{short}"), format!("/{FRAMEWORKS}/{name}/{short}")];
    }
    if let Some((_, file)) = NUMBERED.iter().find(|n| n.0 == name) {
        return vec![format!("/usr/lib/{file}")];
    }
    vec![if name.contains(".dylib") { format!("/usr/lib/{name}") } else { format!("/usr/lib/lib{name}.dylib") }]
}

#[cfg(target_os = "macos")]
fn loaded(name: &str) -> Option<SharedLibrary> {
    use std::ffi::{CStr, CString, c_char, c_int, c_void};
    unsafe extern "C" {
        fn dlopen(file: *const c_char, how: c_int) -> *mut c_void;
        fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
        fn _dyld_image_count() -> u32;
        fn _dyld_get_image_name(index: u32) -> *const c_char;
    }
    const LAZY: c_int = 1;
    const ONLY_IF_LOADED: c_int = 0x10;
    fn has(library: usize, symbol: &str) -> bool {
        CString::new(symbol).is_ok_and(|s| !unsafe { dlsym(library as *mut c_void, s.as_ptr()) }.is_null())
    }
    names_in_the_system(name).into_iter().find_map(|file| {
        let handle = unsafe { dlopen(CString::new(&*file).ok()?.as_ptr(), LAZY) };
        if handle.is_null() {
            return None;
        }
        let own = (0..unsafe { _dyld_image_count() }).rev().map(|i| unsafe { _dyld_get_image_name(i) }).find(|n| !n.is_null() && unsafe { dlopen(*n, LAZY | ONLY_IF_LOADED) } == handle);
        let own = own.and_then(|n| unsafe { CStr::from_ptr(n) }.to_str().ok().map(str::to_owned));
        Some(SharedLibrary::asked(name, &own.unwrap_or(file), handle as usize, has))
    })
}
#[cfg(not(target_os = "macos"))]
fn loaded(_: &str) -> Option<SharedLibrary> {
    None
}

pub fn library(folders: Folders<'_>, name: &str, target: Target) -> Result<SharedLibrary, String> {
    if let Some(path) = find(folders, name, target.arch) {
        return Ok(with_reexported(read(name, &path)?, 0).named(name));
    }
    if target != Target::host() {
        let is_of_system = framework(name).is_some() || NUMBERED.iter().any(|n| n.0 == known(name));
        let file = if is_of_system { names_in_the_system(name).swap_remove(0) } else { format!("@rpath/{}", if name.contains(".dylib") { name.to_owned() } else { format!("lib{name}.dylib") }) };
        return Ok(SharedLibrary::unchecked(name, &file));
    }
    let looked_for = if framework(name).is_some() { name.to_owned() } else { format!("lib{name}.dylib") };
    loaded(name).ok_or_else(|| format!("the library `{name}` is not installed: there is no `{looked_for}` in the folders of the system; `--library-path=FOLDER` names another one"))
}

pub fn folder_at_start(folder: &str) -> Option<String> {
    for (word, own) in [("$ORIGIN", "@loader_path"), ("@loader_path", "@loader_path"), ("@executable_path", "@executable_path")] {
        if let Some(rest) = folder.strip_prefix(word)
            && (rest.is_empty() || rest.starts_with('/'))
        {
            return Some(format!("{own}{rest}"));
        }
    }
    folder.starts_with('/').then(|| folder.to_owned())
}

pub fn check_places(libraries: &[SharedLibrary], o: &Options) -> Result<(), String> {
    if o.target.form != Form::Hosted || !super::search(o)?.is_empty() {
        return Ok(());
    }
    match libraries.iter().find(|l| l.file.starts_with("@rpath/")) {
        Some(l) => Err(format!("the library `{}` is loaded as `{}`, and the program names no folder where that is; `--rpath=@loader_path` is the folder of the program, `--rpath=/FOLDER` another one", l.name, l.file)),
        None => Ok(()),
    }
}
