use crate::cli::Options;
use crate::modules::Stamp;
use dream_ast::{Ast, ItemKind};
use dream_base::similar::Closest;
use dream_base::{FxHashSet, Symbol};
use dream_ir::Module;
use dream_link::{ATTACH, LIBC, Needs, SharedLibrary};
use dream_obj::{Arch, Form, Os, Target, extern_of};
use std::path::{Path, PathBuf};

const FOLDERS: [&str; 8] = ["/usr/local/lib/x86_64-linux-gnu", "/usr/local/lib", "/lib/x86_64-linux-gnu", "/usr/lib/x86_64-linux-gnu", "/lib64", "/usr/lib64", "/usr/lib", "/lib"];
const KNOWN_FILES: [(&str, &str); 1] = [(LIBC, "libc.so.6")];
const MOST_NAMED: usize = 8;

pub fn is_archive(output: &Path) -> bool {
    output.extension().is_some_and(|e| e == "a")
}
pub fn is_library(output: &Path) -> bool {
    output.extension().is_some_and(|e| e == "so" || e == "a")
}

pub fn form(o: &Options, asts: &[Ast]) -> Form {
    if o.target.os != Os::Linux {
        return Form::Static;
    }
    if o.output.as_deref().is_some_and(is_library) {
        return Form::Library;
    }
    if asts.iter().any(|a| a.speaks_c) { Form::Hosted } else { Form::Static }
}

pub fn formed(o: &Options, asts: &[Ast]) -> Result<Options, String> {
    let form = form(o, asts);
    let is_missing = o.target.os == Os::Windows && asts.iter().any(|a| a.speaks_c);
    if is_missing || form != Form::Static && o.target.arch != Arch::X64 {
        return Err(format!("programs for {} cannot use or be libraries of C yet", o.target));
    }
    Ok(Options { target: o.target.with(form), ..o.clone() })
}

pub fn libraries(asts: &[Ast]) -> Vec<Symbol> {
    let named = asts.iter().flat_map(|a| a.items.iter()).filter_map(|i| if let ItemKind::Foreign { library, alone: false, .. } = i.kind { Some(library) } else { None });
    let mut all: Vec<Symbol> = named.collect();
    all.sort_by_key(|s| s.as_str());
    all.dedup();
    all
}

pub fn stamps(o: &Options, asts: &[Ast]) -> Vec<Stamp> {
    if form(o, asts) == Form::Static || o.target.with(Form::Static) != Target::host() {
        return vec![];
    }
    let found = |name: Symbol| find(o, name.as_str());
    let mut all: Vec<Stamp> = libraries(asts).into_iter().chain([Symbol::intern(LIBC)]).filter_map(found).map(|p| Stamp::of(&p)).collect();
    all.extend(o.library_path.iter().map(|d| Stamp::of(d)));
    all
}

fn number_of(file: &str, start: &str) -> Option<Vec<u64>> {
    let rest = file.strip_prefix(start)?;
    rest.split('.').skip(1).map(|n| n.parse().ok()).collect()
}

fn is_elf(path: &Path) -> bool {
    use std::io::Read;
    let mut head = [0; 4];
    std::fs::File::open(path).is_ok_and(|mut f| f.read_exact(&mut head).is_ok() && head == *b"\x7fELF")
}

fn find(o: &Options, name: &str) -> Option<PathBuf> {
    let known = KNOWN_FILES.iter().find(|k| k.0 == name).map(|k| k.1);
    let start = if name.contains(".so") { name.to_owned() } else { format!("lib{name}.so") };
    for folder in o.library_path.iter().map(PathBuf::as_path).chain(FOLDERS.map(Path::new)) {
        let named = folder.join(known.unwrap_or(&start));
        if is_elf(&named) {
            return Some(named);
        }
        let Ok(entries) = std::fs::read_dir(folder) else { continue };
        let versions = entries.flatten().filter_map(|e| {
            let number = number_of(e.file_name().to_str()?, &start)?;
            Some((number, e.path()))
        });
        let mut versions: Vec<_> = versions.collect();
        versions.sort();
        if let Some((_, path)) = versions.into_iter().rev().find(|v| is_elf(&v.1)) {
            return Some(path);
        }
    }
    None
}

#[derive(Default)]
pub struct Linked {
    libraries: Vec<SharedLibrary>,
    search: Vec<String>,
    name: Option<String>,
}

impl Linked {
    pub fn of(o: &Options, module: &Module, output: &Path) -> Result<Linked, String> {
        if o.target.form == Form::Static {
            return Ok(Linked::default());
        }
        let imports: Vec<(&str, &str)> = module.decls.iter().filter_map(|d| extern_of(&d.name)).filter_map(|(symbol, from)| Some((symbol, from.unwrap_or(LIBC))).filter(|i| i.0 != ATTACH || !i.1.is_empty())).collect();
        let mut names: Vec<&str> = imports.iter().map(|i| i.1).chain([LIBC]).collect();
        names.sort_unstable();
        names.dedup();
        let mut libraries = vec![];
        for name in names {
            libraries.push(match find(o, name) {
                Some(path) => {
                    let bytes = std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
                    let file = path.file_name().and_then(|f| f.to_str()).ok_or("the file of a library needs a name in UTF-8")?;
                    SharedLibrary::read(name, file, &bytes).ok_or_else(|| format!("{} is no shared library for {}", path.display(), o.target))?
                }
                None if o.target.with(Form::Static) != Target::host() => {
                    let known = KNOWN_FILES.iter().find(|k| k.0 == name).map(|k| k.1.to_owned());
                    SharedLibrary::unchecked(name, &known.unwrap_or_else(|| if name.contains(".so") { name.to_owned() } else { format!("lib{name}.so") }))
                }
                None => return Err(format!("the library `{name}` is not installed: there is no `lib{name}.so` in the folders of the system; `--library-path=FOLDER` names another one")),
            });
        }
        missing(&libraries, &imports)?;
        let name = output.file_name().filter(|_| o.target.form == Form::Library).map(|n| n.to_string_lossy().into_owned());
        Ok(Linked { libraries, search: search(o)?, name })
    }
    pub fn needs(&self) -> Needs<'_> {
        Needs { libraries: &self.libraries, search: &self.search, name: self.name.as_deref() }
    }
}

fn missing(libraries: &[SharedLibrary], imports: &[(&str, &str)]) -> Result<(), String> {
    let mut told = FxHashSet::default();
    let mut all = vec![];
    for (symbol, from) in imports {
        let library = libraries.iter().find(|l| l.name == *from).expect("every library was looked for");
        if library.find(symbol).is_some() || !told.insert((symbol, from)) {
            continue;
        }
        let mut text = format!("the library `{from}` ({}) has no function `{symbol}`", library.file);
        if let Some(other) = libraries.iter().find(|l| l.is_checked() && l.find(symbol).is_some()) {
            text += &format!("; `{}` has it", other.name);
        } else {
            let mut closest = Closest::new(symbol);
            library.functions().for_each(|f| closest.offer(Symbol::intern(f)));
            if let Some(near) = closest.get() {
                text += &format!("; did you mean `{near}`?");
            }
        }
        all.push(text);
    }
    if all.is_empty() {
        return Ok(());
    }
    let more = all.len().saturating_sub(MOST_NAMED);
    all.truncate(MOST_NAMED);
    if more > 0 {
        all.push(format!("and {more} more"));
    }
    Err(all.join("\n"))
}

fn search(o: &Options) -> Result<Vec<String>, String> {
    use crate::cli::Command;
    let mut all = vec![];
    for folder in &o.rpath {
        if !(folder.starts_with('/') || folder == "$ORIGIN" || folder.starts_with("$ORIGIN/")) || folder.contains(':') {
            return Err(format!("`--rpath={folder}` would load whatever lies in the folder where the program is started; name a folder from `/`, or from `$ORIGIN`, where the program is"));
        }
        all.push(folder.clone());
    }
    if matches!(o.command, Command::Run | Command::Test | Command::Bench) {
        let whole = |p: &PathBuf| p.canonicalize().ok().and_then(|p| Some(p.to_str()?.to_owned())).filter(|p| !p.contains(':'));
        all.extend(o.library_path.iter().filter_map(whole));
    }
    Ok(all)
}
