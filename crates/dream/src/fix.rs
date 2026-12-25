use crate::format::write_whole;
use crate::{diagnostics, process};
use dream_base::{Diag, FileId, SourceFile, SourceMap, Span};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

const ROUND: &str = "DREAM_FIX_ROUND";
const MOST_ROUNDS: usize = 30;

struct Edit {
    span: Span,
    text: String,
    code: &'static str,
}

fn chosen(diags: &[Diag], sources: &SourceMap) -> Vec<Edit> {
    let on_disk = |s: Span| sources.file_of(s.lo).is_some_and(|f| !sources.file(f).module.starts_with("std") && sources.file(f).path.is_file());
    let mut taken: Vec<Edit> = vec![];
    for d in diags.iter().filter(|d| !d.fix.is_empty() && d.fix.iter().all(|f| on_disk(f.0))) {
        let is_taken = |f: &(Span, String)| taken.iter().any(|t| t.span == f.0 && t.text == f.1);
        let free = |s: Span| taken.iter().all(|t| s.hi < t.span.lo || t.span.hi < s.lo);
        if d.fix.iter().all(|f| free(f.0) || f.0.lo == f.0.hi && is_taken(f)) {
            let new: Vec<_> = d.fix.iter().filter(|f| !is_taken(f)).collect();
            taken.extend(new.into_iter().map(|(span, text)| Edit { span: *span, text: text.clone(), code: d.code }));
        }
    }
    taken.sort_by_key(|e| e.span);
    taken
}

fn shown(path: &str, text: &str, at: usize, edit: &Edit) -> String {
    let line = text[..at].matches('\n').count() + 1;
    let from = text[..at].rfind('\n').map_or(0, |p| p + 1);
    let end = at + edit.text.len();
    let to = text[end..].find('\n').map_or(text.len(), |p| end + p);
    let written: Vec<&str> = text[from..to].split_whitespace().collect();
    format!("{path}:{line}: {} {}\n", edit.code, written.join(" "))
}

fn imported(file: &SourceFile, text: &str) -> BTreeMap<String, usize> {
    let new = SourceFile { text: text.into(), base: 1, ..file.clone() };
    let ast = dream_parse::parse_file(FileId::NONE, &new).0;
    let mut first: BTreeMap<String, usize> = BTreeMap::new();
    for path in crate::modules::imports(&ast, &ast.root) {
        *first.entry(path[0].to_owned()).or_default() += 1;
    }
    first
}

fn newly_imported(file: &SourceFile, text: &str) -> Vec<&'static str> {
    let (before, now) = (imported(file, &file.text), imported(file, text));
    crate::packages::OFFICIAL.iter().map(|o| o.name).filter(|name| now.get(*name) > before.get(*name)).collect()
}

fn tell_nothing(round: usize, compiled: bool) {
    if round == 0 && compiled {
        println!("nothing to repair");
    }
}

pub fn apply(folder: &Path, compiled: bool) -> Result<(), String> {
    let round: usize = std::env::var(ROUND).ok().and_then(|n| n.parse().ok()).unwrap_or(0);
    let Some((diags, sources)) = diagnostics::take_held() else {
        tell_nothing(round, compiled);
        return Ok(());
    };
    let edits = if round < MOST_ROUNDS { chosen(&diagnostics::arrange(&diags, &sources), &sources) } else { vec![] };
    if edits.is_empty() {
        if !diagnostics::hold(diags, &sources) {
            tell_nothing(round, compiled);
        }
        return Ok(());
    }
    let mut by_file: BTreeMap<u32, Vec<Edit>> = BTreeMap::new();
    for e in edits {
        by_file.entry(sources.file_of(e.span.lo).expect("a place in a file").0).or_default().push(e);
    }
    let mut names: BTreeMap<PathBuf, BTreeSet<&str>> = BTreeMap::new();
    let mut written = vec![];
    for (file, edits) in by_file {
        let file = &sources.files[file as usize];
        let (mut text, mut from, mut places) = (String::new(), 0, vec![]);
        for e in &edits {
            text += &file.text[from..(e.span.lo - file.base) as usize];
            places.push(text.len());
            text += &e.text;
            from = (e.span.hi - file.base) as usize;
        }
        text += &file.text[from..];
        let lister = match sources.packages.member_of(&file.module) {
            Some(m) if !m.is_ours => m.folder(),
            _ => folder,
        };
        names.entry(lister.to_owned()).or_default().extend(newly_imported(file, &text));
        written.push((file, edits, places, text));
    }
    let mut listed = vec![];
    for (folder, names) in names {
        listed.extend(crate::manage::list_official(&folder, &names.into_iter().collect::<Vec<_>>())?);
    }
    for (file, edits, places, text) in written {
        write_whole(&file.path, &text)?;
        let path = file.path.display().to_string();
        let mut lines: Vec<String> = edits.iter().zip(places).map(|(e, at)| shown(&path, &text, at, e)).collect();
        lines.dedup();
        print!("{}", lines.concat());
    }
    listed.iter().for_each(|line| println!("{line}"));
    Err(process::start_over_as(ROUND, &(round + 1).to_string()))
}
