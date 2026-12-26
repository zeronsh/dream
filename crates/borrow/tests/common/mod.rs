use dream_ast::Sheet;
use dream_base::packages::{Member, Packages};
use dream_base::{Diag, FileId, SourceMap};
use dream_thir::Program;
use std::path::{Path, PathBuf};

pub fn dream_files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    v.sort();
    v
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn add_std(sources: &mut SourceMap) {
    for f in dream_files(&root().join("std")) {
        let name = format!("std.{}", f.file_stem().unwrap().to_str().unwrap());
        sources.add(f.clone(), name, std::fs::read_to_string(&f).unwrap());
    }
}

fn modules_below(folder: &Path, before: &str, found: &mut Vec<(PathBuf, String)>) {
    found.extend(dream_files(folder).into_iter().map(|f| (f.clone(), format!("{before}{}", f.file_stem().unwrap().to_str().unwrap()))));
    let mut folders: Vec<PathBuf> = std::fs::read_dir(folder).unwrap().map(|f| f.unwrap().path()).filter(|p| p.is_dir()).collect();
    folders.sort();
    for f in folders {
        modules_below(&f, &format!("{before}{}.", f.file_name().unwrap().to_str().unwrap()), found);
    }
}

#[allow(dead_code)]
pub fn compile_with_packages() -> (Program, SourceMap, Vec<Diag>, Vec<Sheet>) {
    let mut sources = SourceMap::default();
    add_std(&mut sources);
    let mut names: Vec<String> = std::fs::read_dir(root().join("packages")).unwrap().map(|p| p.unwrap()).filter(|p| p.path().join("dream.toml").is_file()).map(|p| p.file_name().into_string().unwrap()).collect();
    names.sort();
    let uses: Vec<(String, u32)> = names.iter().cloned().zip(0..).collect();
    let mut members = vec![];
    for name in names {
        let mut modules = vec![];
        modules_below(&root().join("packages").join(&name).join("src"), "", &mut modules);
        let public = modules.iter().map(|m| m.1.clone()).collect();
        for (file, module) in modules {
            sources.add(file.clone(), module, std::fs::read_to_string(&file).unwrap());
        }
        members.push(Member { global: name.clone(), name, version: String::new(), from: String::new(), files: Default::default(), sources: "src", uses: uses.clone(), public, accepted: vec![], is_vouched_for: true, is_experimental: false, gives_back: Default::default(), is_ours: false, is_chosen: false, program: None });
    }
    sources.packages = std::sync::Arc::new(Packages::new(Default::default(), String::new(), members, uses, vec![]));
    finish(sources)
}

#[allow(dead_code)]
pub fn compile_texts(user: Vec<(String, String)>) -> (Program, SourceMap, Vec<Diag>, Vec<Sheet>) {
    let mut sources = SourceMap::default();
    add_std(&mut sources);
    for (module, text) in user {
        sources.add(PathBuf::from(format!("{module}.dream")), module, text);
    }
    finish(sources)
}

#[allow(dead_code)]
pub fn compile(user: &[PathBuf]) -> (Program, SourceMap, Vec<Diag>, Vec<Sheet>) {
    let mut sources = SourceMap::default();
    add_std(&mut sources);
    for f in user {
        sources.add(f.clone(), f.file_stem().unwrap().to_str().unwrap().to_owned(), std::fs::read_to_string(f).unwrap());
    }
    finish(sources)
}

fn finish(mut sources: SourceMap) -> (Program, SourceMap, Vec<Diag>, Vec<Sheet>) {
    let mut asts = vec![];
    let mut diags = vec![];
    for i in 0..sources.files.len() {
        let id = FileId(i as u32);
        let (a, d) = dream_parse::parse_file(id, sources.file(id));
        asts.push(a.into());
        diags.extend(d);
    }
    diags.extend(dream_expand::expand(&mut asts, &mut sources));
    let (p, d) = dream_sema::check(&asts, &sources, dream_sema::Options { check_all: true, ..Default::default() });
    diags.extend(d);
    (p, sources, diags, asts)
}
