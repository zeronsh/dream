use dream_base::{Diag, FileId, SourceMap};
use dream_thir::{DefId, DefKind, Program};
use std::path::{Path, PathBuf};

fn dream_files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    v.sort();
    v
}

fn compile(user: &[PathBuf]) -> (Program, SourceMap, Vec<Diag>) {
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
    diags.extend(dream_expand::expand(&mut asts, &sources));
    let (p, d) = dream_sema::check(&asts, &sources, dream_sema::Options { check_all: true, ..Default::default() });
    diags.extend(d);
    (p, sources, diags)
}

fn code_in(name: &str) -> Option<String> {
    let code = name.get(..5)?.to_uppercase();
    (code.starts_with(['E', 'W']) && code[1..].bytes().all(|b| b.is_ascii_digit())).then_some(code)
}

#[test]
fn cases() {
    let files = dream_files(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases"));
    let (p, sources, diags) = compile(&files);
    let user_from = sources.files[sources.files.len() - files.len()].base;
    let show = |d: &Diag| d.render(&sources, false);
    let mut failures = vec![];
    for d in diags.iter().filter(|d| d.is_error() && d.span.lo >= user_from) {
        failures.push(format!("not accepted by the front end:\n{}", show(d)));
    }
    let found = dream_borrow::check(&p);
    let wanted = std::env::var("CASE").unwrap_or_default();
    let mut fns: Vec<DefId> = p.defs.iter_enumerated().filter(|(id, d)| d.span.lo >= user_from && d.kind == DefKind::Fn && p.body(*id).is_some()).map(|x| x.0).collect();
    fns.sort_by_key(|f| p.defs[*f].span.lo);
    let owner = |d: &Diag| fns[..fns.partition_point(|f| p.defs[*f].span.lo <= d.span.lo)].last().copied();
    failures.extend(found.iter().filter(|d| d.span.lo >= user_from && owner(d).is_none()).map(|d| format!("outside of every function:\n{}", show(d))));
    for id in &fns {
        let name = p.defs[*id].name.as_str();
        if !name.contains(&wanted) {
            continue;
        }
        let expected = code_in(name).or_else(|| code_in(&p.impls.get(&p.defs[*id].parent).map_or(String::new(), |i| p.ty_str(i.ty))));
        let mine: Vec<&Diag> = found.iter().filter(|d| d.span.lo >= user_from && owner(d) == Some(*id)).collect();
        let mut codes: Vec<&str> = mine.iter().map(|d| d.code).collect();
        codes.dedup();
        let ok = match &expected {
            Some(c) => codes == [c.as_str()],
            None => codes.is_empty(),
        };
        if !ok {
            failures.push(format!("{name}: expected {}, found {codes:?}\n{}", expected.as_deref().unwrap_or("nothing"), mine.iter().map(|d| show(d)).collect::<String>()));
        }
    }
    assert!(failures.is_empty(), "{} failures\n\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn std_is_clean() {
    let (p, sources, diags) = compile(&[]);
    let found: Vec<String> = diags.iter().chain(&dream_borrow::check(&p)).map(|d| d.render(&sources, false)).collect();
    assert!(found.is_empty(), "{} errors in std\n\n{}", found.len(), found.join("\n"));
}
