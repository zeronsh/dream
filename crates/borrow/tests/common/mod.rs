use dream_ast::Ast;
use dream_base::{Diag, FileId, SourceMap};
use dream_thir::Program;
use std::path::{Path, PathBuf};

pub fn dream_files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    v.sort();
    v
}

pub fn compile(user: &[PathBuf]) -> (Program, SourceMap, Vec<Diag>, Vec<Ast>) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut sources = SourceMap::default();
    for f in dream_files(&root.join("std")) {
        let name = format!("std.{}", f.file_stem().unwrap().to_str().unwrap());
        sources.add(f.clone(), name, std::fs::read_to_string(&f).unwrap());
    }
    for f in user {
        sources.add(f.clone(), f.file_stem().unwrap().to_str().unwrap().to_owned(), std::fs::read_to_string(f).unwrap());
    }
    let mut asts = vec![];
    let mut diags = vec![];
    for i in 0..sources.files.len() {
        let id = FileId(i as u32);
        let (a, d) = dream_parse::parse_file(id, sources.file(id));
        asts.push(a);
        diags.extend(d);
    }
    diags.extend(dream_expand::expand(&mut asts, &mut sources));
    let (p, d) = dream_sema::check(&asts, &sources, dream_sema::Options { check_all: true, ..Default::default() });
    diags.extend(d);
    (p, sources, diags, asts)
}
