use crate::format::write_whole;
use crate::{diagnostics, process};
use dream_base::{Diag, SourceMap, Span};
use std::collections::BTreeMap;
use std::path::Path;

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
        let free = |s: Span| taken.iter().all(|t| s.hi < t.span.lo || t.span.hi < s.lo);
        if d.fix.iter().all(|f| free(f.0)) {
            taken.extend(d.fix.iter().map(|(span, text)| Edit { span: *span, text: text.clone(), code: d.code }));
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

fn official_in(text: &str) -> Option<&'static str> {
    let first = text.strip_prefix("use ").unwrap_or(text).split(['.', '\n']).next()?;
    crate::packages::OFFICIAL.iter().map(|o| o.name).find(|n| *n == first)
}

pub fn apply(folder: &Path) -> Result<(), String> {
    let round: usize = std::env::var(ROUND).ok().and_then(|n| n.parse().ok()).unwrap_or(0);
    let Some((diags, sources)) = diagnostics::take_held() else { return Ok(()) };
    let edits = if round < MOST_ROUNDS { chosen(&diagnostics::arrange(&diags, &sources), &sources) } else { vec![] };
    if edits.is_empty() {
        diagnostics::hold(diags, &sources);
        return Ok(());
    }
    let mut names: Vec<&str> = edits.iter().filter_map(|e| official_in(&e.text)).collect();
    names.sort();
    names.dedup();
    let mut by_file: BTreeMap<u32, Vec<Edit>> = BTreeMap::new();
    for e in edits {
        by_file.entry(sources.file_of(e.span.lo).expect("a place in a file").0).or_default().push(e);
    }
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
        write_whole(&file.path, &text)?;
        let path = file.path.display().to_string();
        let mut lines: Vec<String> = edits.iter().zip(places).map(|(e, at)| shown(&path, &text, at, e)).collect();
        lines.dedup();
        print!("{}", lines.concat());
    }
    for line in crate::manage::list_official(folder, &names)? {
        println!("{line}");
    }
    Err(process::start_over_as(ROUND, &(round + 1).to_string()))
}
