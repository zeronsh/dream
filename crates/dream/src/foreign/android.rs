use dream_base::located::Located;
use super::{Folders, Wanted};
use dream_link::{LIBC, SharedLibrary};
use dream_obj::Target;
use std::path::PathBuf;

pub const OLDEST: u32 = 29;
const FUNCTIONS: &str = include_str!("../android.txt");
const PARTS_BESIDE_LIBC: [&str; 2] = ["dl", "log"];
const PARTS_OF_LIBC: [&str; 2] = ["pthread", "rt"];

fn file_of(name: &str) -> String {
    match name {
        n if PARTS_OF_LIBC.contains(&n) => file_of(LIBC),
        n if n.ends_with(".so") => n.to_owned(),
        n => format!("lib{n}.so"),
    }
}

fn functions_of(file: &str) -> Option<impl Iterator<Item = (&'static str, u32)>> {
    let start = FUNCTIONS.lines().position(|l| l == file)?;
    let own = FUNCTIONS.lines().skip(start + 1).take_while(|l| !l.ends_with(".so"));
    Some(own.map(|l| l.split_once(' ').map_or((l, OLDEST), |(name, since)| (name, since.parse().expect("a level of Android is a number")))))
}

pub fn find(folders: Folders<'_>, name: &str, _: Target) -> Option<PathBuf> {
    let file = file_of(name);
    folders.iter().map(|f| f.join(&file)).find(|p| p.located().is_file())
}

pub fn library(folders: Folders<'_>, name: &str, target: Target) -> Result<SharedLibrary, String> {
    let file = file_of(name);
    if let Some(path) = find(folders, name, target) {
        let bytes = std::fs::read(path.located()).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        return SharedLibrary::read(name, &file, &bytes, target.arch).ok_or_else(|| format!("{} is no shared library for {target}", path.display()));
    }
    let known = functions_of(&file).ok_or_else(|| format!("Android has no library `{name}` that an app may use, and there is no `{file}` in the folders of `--library-path`"))?;
    let mut found = SharedLibrary::with_functions(name, &file, known.filter(|f| f.1 <= OLDEST).map(|f| f.0));
    if name == LIBC {
        for part in PARTS_BESIDE_LIBC {
            found.also.push(library(&[], part, target)?);
        }
    }
    Ok(found)
}

pub fn check_functions(libraries: &[SharedLibrary], imports: &[Wanted<'_>]) -> Result<(), String> {
    for (symbol, from, may_miss) in imports {
        let file = &libraries.iter().find(|l| l.name == *from).expect("every library was looked for").file;
        let since = functions_of(file).into_iter().flatten().find(|f| f.0 == *symbol).map(|f| f.1);
        if let Some(since) = since.filter(|s| *s > OLDEST && !may_miss) {
            return Err(format!("`{symbol}` is in `{from}` ({file}) since level {since} of Android, and this compiler makes programs for level {OLDEST} and later: mark the function `@optional` and ask whether it is there"));
        }
    }
    Ok(())
}

pub fn folder_at_start(folder: &str) -> Option<String> {
    (folder == "$ORIGIN" || folder.starts_with("$ORIGIN/")).then(|| folder.to_owned())
}
