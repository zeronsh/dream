pub mod android;
mod linux;
mod macos;
mod windows;

use dream_base::located::Located;
use crate::{apk, bundle};
use crate::cli::Options;
use crate::modules::{Stamp, imports};
use dream_ast::{Ast, Sheet, ItemId, ItemKind};
use dream_base::apple::Systems;
use dream_base::similar::Closest;
use dream_base::{FxHashSet, SourceMap, Symbol};
use dream_ir::Module;
use dream_link::{ATTACH, LIBC, Needs, Seal, SharedLibrary};
use dream_obj::{Form, Os, Target, extern_of, may_be_missing};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

const MOST_NAMED: usize = 8;

type Folders<'a> = &'a [PathBuf];

pub fn is_archive(output: &Path) -> bool {
    output.extension().is_some_and(|e| e == "a")
}
pub use windows::{add_folders_of_libraries, tell_of_another_kind, written_beside};

pub fn goes_into_a_host(target: Target, output: &Path) -> bool {
    target.os == Os::Windows && (windows::is_archive(output) || is_object(output))
}

pub fn is_object(output: &Path) -> bool {
    output.extension().is_some_and(|e| e.eq_ignore_ascii_case("obj") || e.eq_ignore_ascii_case("o"))
}

pub fn is_library(target: Target, output: &Path) -> bool {
    windows::is_library(output) || goes_into_a_host(target, output) || output.extension().is_some_and(|e| e == "so" || e == "a" || e == "dylib")
}

pub fn form(o: &Options, asts: &[Sheet]) -> Form {
    if apk::is_app(o) || o.output.as_deref().is_some_and(|f| is_library(o.target, f)) {
        return Form::Library;
    }
    if !o.target.is_wasm() && !o.target.is_bare() && asts.iter().any(|a| a.speaks_c) || o.target.os == Os::Android { Form::Hosted } else { Form::Static }
}

pub fn formed(o: &Options, asts: &[Sheet], sources: &SourceMap) -> Result<Options, String> {
    let form = form(o, asts);
    if form != Form::Static && ![Target::X64_LINUX, Target::A64_LINUX, Target::RV64_LINUX, Target::X64_FREEBSD, Target::A64_FREEBSD, Target::X64_WINDOWS, Target::A64_MACOS, Target::A64_IOS, Target::A64_IOS_SIMULATOR, Target::A64_ANDROID, Target::X64_ANDROID].contains(&o.target.plain()) {
        return Err(format!("programs for {} that use or are libraries of C are not part of this compiler yet", o.target));
    }
    let moves_tasks = moves_tasks(asts, sources);
    if moves_tasks && !o.target.can_move_tasks() {
        return Err(format!("tasks cannot move between the cores of {} yet: leave `std.cores` out and use `TaskIo`", o.target));
    }
    let speaks_java = !apk::is_app(o) && asts.iter().any(|a| names(a, &a.root, sources, &["std", "jni"]));
    Ok(Options { exports_of_std: speaks_java, ..with_form(o, form, moves_tasks) })
}

pub fn with_form(o: &Options, form: Form, moves_tasks: bool) -> Options {
    let into_host = form == Form::Library && o.output.as_deref().is_some_and(|f| goes_into_a_host(o.target, f));
    Options { target: Target { form, moves_tasks, into_host, ..o.target }, ..o.clone() }
}

fn moves_tasks(asts: &[Sheet], sources: &SourceMap) -> bool {
    asts.iter().any(|a| names_cores(a, &a.root, sources))
}

pub fn name_cores(asts: &[Sheet], sources: &SourceMap) -> Vec<bool> {
    asts.iter().map(|a| names_cores(a, &a.root, sources)).collect()
}

pub fn names_cores(ast: &Ast, items: &[ItemId], sources: &SourceMap) -> bool {
    names(ast, items, sources, &["std", "cores"])
}

fn names(ast: &Ast, items: &[ItemId], sources: &SourceMap, module: &[&str]) -> bool {
    let is_of_std = sources.files.get(ast.file.0.0 as usize).is_some_and(|f| f.module.starts_with("std."));
    !is_of_std && imports(ast, items).iter().any(|path| path.starts_with(module))
}

pub fn libraries(asts: &[Sheet]) -> Vec<Symbol> {
    let named = asts.iter().flat_map(|a| a.items.iter()).filter_map(|i| if let ItemKind::Foreign { library, alone: false, .. } = i.kind { Some(library) } else { None });
    let mut all: Vec<Symbol> = named.collect();
    all.sort_by_key(|s| s.as_str());
    all.dedup();
    all
}

pub fn stamps(o: &Options, asts: &[Sheet]) -> Vec<Stamp> {
    let of_bundle = bundle::stamps(o).into_iter().chain(apk::stamps(o)).collect();
    if form(o, asts) == Form::Static || o.target.plain() != Target::host() && !o.target.os.is_ios() && o.target.os != Os::Android {
        return of_bundle;
    }
    let find = match o.target.os {
        Os::MacOs | Os::Ios | Os::IosSimulator => macos::find,
        Os::Windows => windows::find,
        Os::Android => android::find,
        _ => linux::find,
    };
    let found = |name: Symbol| find(&o.library_path, name.as_str(), o.target);
    let mut all: Vec<Stamp> = libraries(asts).into_iter().chain([Symbol::intern(LIBC)]).filter_map(found).map(|p| Stamp::of(&p)).collect();
    all.extend(o.library_path.iter().map(|d| Stamp::of(d)));
    all.extend(of_bundle);
    all
}

#[derive(Default)]
pub struct Linked {
    libraries: Vec<SharedLibrary>,
    search: Vec<String>,
    name: Option<String>,
    seal: Option<Seal>,
    systems: Systems,
}

impl Linked {
    pub fn of(o: &Options, module: &Module, output: &Path) -> Result<Linked, String> {
        let seal = bundle::prepare(o, output)?;
        if o.target.form == Form::Static || o.target.is_wasm() {
            return Ok(Linked { seal, systems: o.systems, ..Linked::default() });
        }
        let imports = module.decls.iter().filter_map(|d| Some((extern_of(&d.name)?, may_be_missing(&d.name))));
        let imports: Vec<Wanted> = imports.map(|((symbol, from), may_miss)| (symbol, from.unwrap_or(LIBC), may_miss)).filter(|i| i.0 != ATTACH || !i.1.is_empty()).collect();
        let is_macos = o.target.os.is_apple();
        let library = match o.target.os {
            Os::MacOs | Os::Ios | Os::IosSimulator => macos::library,
            Os::Windows => windows::library,
            Os::Android => android::library,
            _ => linux::library,
        };
        let mut names: Vec<&str> = imports.iter().map(|i| i.1).chain(o.target.os.has_elf_programs().then_some(LIBC)).collect();
        names.sort_unstable();
        names.dedup();
        let mut libraries = vec![];
        for name in names {
            libraries.push(library(&o.library_path, name, o.target.plain())?);
        }
        if is_macos {
            macos::check_places(&libraries, o)?;
        }
        if o.target.os == Os::Windows {
            windows::check_functions(&imports)?;
        }
        if o.target.os == Os::Android {
            android::check_functions(&libraries, &imports)?;
        }
        missing(&libraries, &imports)?;
        let own = if apk::is_app(o) { Some(OsStr::new(apk::PROGRAM)) } else { output.file_name() };
        let name = own.filter(|_| o.target.form == Form::Library).map(|n| n.to_string_lossy().into_owned());
        Ok(Linked { libraries, search: search(o)?, name, seal, systems: o.systems })
    }
    pub fn needs(&self) -> Needs<'_> {
        Needs { libraries: &self.libraries, search: &self.search, name: self.name.as_deref(), seal: self.seal.as_ref(), systems: self.systems }
    }
}

type Wanted<'a> = (&'a str, &'a str, bool);

fn missing(libraries: &[SharedLibrary], imports: &[Wanted<'_>]) -> Result<(), String> {
    let mut told = FxHashSet::default();
    let mut all = vec![];
    for (symbol, from, may_miss) in imports {
        let library = libraries.iter().find(|l| l.name == *from).expect("every library was looked for");
        if *may_miss && !library.knows_all() || library.find(symbol).is_some() || !told.insert((symbol, from)) {
            continue;
        }
        let mut text = format!("the library `{from}` ({}) has no function `{symbol}`", library.file);
        if windows::is_written_in_headers(library, symbol) {
            text += ": on Windows the headers of C hold its code";
        } else if let Some(other) = libraries.iter().find(|l| l.is_checked() && l.find(symbol).is_some()) {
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
    if o.target.os == Os::Windows {
        return if o.rpath.is_empty() { Ok(all) } else { Err("programs for Windows find their libraries in the folder of the program, in the folders of the system and in PATH; `--rpath` cannot add a folder".into()) };
    }
    let (allowed, here): (fn(&str) -> Option<String>, _) = match o.target.os {
        Os::Android => (android::folder_at_start, "$ORIGIN"),
        os if os.is_apple() => (macos::folder_at_start, "@loader_path"),
        _ => (linux::folder_at_start, "$ORIGIN"),
    };
    for folder in &o.rpath {
        let known = allowed(folder).filter(|f| !f.contains(':'));
        all.push(known.ok_or_else(|| format!("`--rpath={folder}` would load whatever lies in the folder where the program is started; name a folder from `/`, or from `{here}`, where the program is"))?);
    }
    if matches!(o.command, Command::Run | Command::Test | Command::Bench) {
        let whole = |p: &PathBuf| p.located().canonicalize().ok().and_then(|p| Some(p.to_str()?.to_owned())).filter(|p| !p.contains(':'));
        all.extend(o.library_path.iter().filter_map(whole));
    }
    Ok(all)
}
