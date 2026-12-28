use dream_base::located::Located;
use crate::format::write_whole;
use crate::{diagnostics, process};
use dream_base::{Diag, FileId, SourceFile, SourceMap, Span};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

const ROUND: &str = "DREAM_FIX_ROUND";
const MOST_ROUNDS: usize = 30;
const MADE_OWNED: &str = "DREAM_FIX_MADE_OWNED";
const OWNED: &str = " Owned";
const TAKES_NOTHING: &str = " from ()";
const ABOUT_VIEWS: [&str; 5] = ["E0200", "E0502", "E0503", "E0504", "E0505"];
const MOST_KEPT: usize = 60_000;
const MOST_KNOWN: usize = 2_000;

#[derive(Clone)]
struct Signature {
    code: String,
    path: String,
    old: String,
    new: String,
}

impl PartialEq for Signature {
    fn eq(&self, other: &Signature) -> bool {
        (&self.path, &self.old, &self.new) == (&other.path, &other.old, &other.new)
    }
}

impl Signature {
    fn names(&self, text: &str) -> Vec<String> {
        let named = |rest: &str| rest.split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap_or("").to_owned();
        match ["fn ", "struct ", "enum "].iter().find_map(|k| self.old.strip_prefix(k)) {
            Some(rest) => vec![named(rest)],
            None => item_at(text, text.find(&self.new).unwrap_or(0)).split("fn ").skip(1).map(named).filter(|n| !n.is_empty()).collect(),
        }
    }
    fn is_about_a_callback(&self) -> bool {
        self.new.matches(TAKES_NOTHING).count() > self.old.matches(TAKES_NOTHING).count()
    }
    fn may_cause(&self, d: &Diag) -> bool {
        if self.is_about_a_callback() {
            return ABOUT_VIEWS.contains(&d.code);
        }
        !self.new.contains(OWNED) || self.old.contains(OWNED) || d.code == "E0240" && d.msg.ends_with("does not implement `Owned`") && !d.notes.iter().any(|n| n.contains("Owned"))
    }
}

#[derive(Default)]
struct MadeOwned {
    known: BTreeSet<String>,
    changed: Vec<Signature>,
    refused: Vec<Signature>,
}

impl MadeOwned {
    fn read() -> MadeOwned {
        let text = std::env::var(MADE_OWNED).unwrap_or_default();
        let mut made = MadeOwned::default();
        for line in text.split('\x1e') {
            match line.split('\x1f').collect::<Vec<_>>()[..] {
                ["known", error] => _ = made.known.insert(error.into()),
                [kind, code, path, old, new] => {
                    let signature = Signature { code: code.into(), path: path.into(), old: old.into(), new: new.into() };
                    if kind == "changed" { &mut made.changed } else { &mut made.refused }.push(signature);
                }
                _ => {}
            }
        }
        made
    }
    fn text(&self) -> String {
        let signatures = |kind: &'static str, all: &[Signature]| all.iter().map(|s| [kind, &s.code, &s.path, &s.old, &s.new].join("\x1f")).collect::<Vec<_>>();
        let known = self.known.iter().map(|e| format!("known\x1f{e}"));
        known.chain(signatures("changed", &self.changed)).chain(signatures("refused", &self.refused)).collect::<Vec<_>>().join("\x1e")
    }
}

fn asks_callers(d: &Diag) -> bool {
    d.code == "E0504" && d.fix.iter().any(|f| f.1 == "String" || f.1 == "Vec<") || d.fix.iter().any(|f| f.1.ends_with(OWNED) || f.1 == TAKES_NOTHING)
}

fn signature(d: &Diag, sources: &SourceMap) -> Option<Signature> {
    let file = sources.file(sources.file_of(d.fix[0].0.lo)?);
    let at = |place: u32| (place - file.base) as usize;
    let before = &file.text[..at(d.fix[0].0.lo)];
    let from = ["fn ", "impl", "struct ", "enum "].iter().filter_map(|k| before.rfind(k)).max()?;
    let (mut new, mut last) = (String::new(), from);
    for (span, text) in &d.fix {
        new += &file.text[last..at(span.lo)];
        new += text;
        last = at(span.hi);
    }
    let rest = file.text[last..].lines().next().filter(|_| !file.text[from..].starts_with("fn ")).unwrap_or("");
    new += rest;
    last += rest.len();
    Some(Signature { code: d.code.into(), path: file.path.display().to_string(), old: file.text[from..last].into(), new })
}

fn key(d: &Diag, sources: &SourceMap) -> String {
    let line = sources.loc(d.span.lo).map_or(String::new(), |l| format!("{} {}", l.file.path.display(), l.file.text.lines().nth(l.line as usize - 1).unwrap_or("").trim()));
    format!("{:x}", dream_base::hash::hash_bytes([d.code, &d.msg, &line].join("\n").as_bytes()))
}

fn around<'a>(d: &Diag, sources: &'a SourceMap) -> &'a str {
    let Some(file) = sources.file_of(d.span.lo).map(|f| sources.file(f)) else { return "" };
    item_at(&file.text, (d.span.lo - file.base) as usize)
}

fn item_at(text: &str, at: usize) -> &str {
    let starts = |line: &str| line.starts_with(|c: char| c.is_alphabetic() || c == '@');
    let (mut from, mut to, mut here) = (0, text.len(), 0);
    for line in text.split_inclusive('\n') {
        if starts(line) && here <= at {
            from = here;
        } else if starts(line) {
            to = to.min(here);
        }
        here += line.len();
    }
    &text[from..to]
}

fn calls(text: &str, name: &str) -> bool {
    text.match_indices(name).any(|(at, _)| !text[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_') && !text[..at].ends_with("fn ") && {
        let rest = &text[at + name.len()..];
        rest.starts_with(['(', '<', '.']) || rest.starts_with(" {") && name.starts_with(char::is_uppercase)
    })
}

fn take_back(made: &mut MadeOwned, diags: &[Diag], sources: &SourceMap) -> Result<bool, String> {
    let new = diags.iter().filter(|d| d.is_error() && d.fix.is_empty() && !made.known.contains(&key(d, sources)));
    let texts: Vec<(&Diag, &str)> = new.map(|d| (d, around(d, sources))).collect();
    let blames = |s: &Signature| {
        let names = sources.files.iter().find(|f| f.path.display().to_string() == s.path).map_or(vec![], |f| s.names(&f.text));
        texts.iter().find(|(d, text)| s.may_cause(d) && (names.iter().any(|n| calls(text, n)) || s.is_about_a_callback() && text.contains(&s.new))).map(|t| t.0)
    };
    let (fitting, others): (Vec<_>, Vec<_>) = std::mem::take(&mut made.changed).into_iter().partition(|s| blames(s).is_none());
    made.changed = fitting;
    let mut some = false;
    for s in others.into_iter().rev() {
        let Some(file) = sources.files.iter().find(|f| f.path.display().to_string() == s.path) else { continue };
        let text = std::fs::read_to_string(file.path.located()).map_err(|e| format!("cannot read {}: {e}", s.path))?;
        if text.matches(&s.new).count() == 1 {
            write_whole(&file.path, &text.replacen(&s.new, &s.old, 1))?;
            let why = blames(&s).and_then(|d| sources.loc(d.span.lo));
            let line = text[..text.find(&s.new).unwrap_or(0)].matches('\n').count() + 1;
            let caller = why.map_or(String::new(), |l| format!("{}:{}", l.file.path.display(), l.line));
            println!("{}:{line}: {} taken back, its caller at {caller} does not fit: {}", s.path, s.code, s.old.split_whitespace().collect::<Vec<_>>().join(" "));
            made.refused.push(s);
            some = true;
        }
    }
    Ok(some)
}

struct Edit {
    span: Span,
    text: String,
    code: &'static str,
}

fn chosen(diags: &[Diag], sources: &SourceMap, made: &mut MadeOwned) -> Vec<Edit> {
    let on_disk = |s: Span| sources.file_of(s.lo).is_some_and(|f| !sources.file(f).module.starts_with("std") && sources.file(f).path.located().is_file());
    let mut taken: Vec<Edit> = vec![];
    for d in diags.iter().filter(|d| !d.fix.is_empty() && d.fix.iter().all(|f| on_disk(f.0))) {
        let is_taken = |f: &(Span, String)| taken.iter().any(|t| t.span == f.0 && t.text == f.1);
        let free = |s: Span| taken.iter().all(|t| s.hi < t.span.lo || t.span.hi < s.lo);
        if d.fix.iter().all(|f| free(f.0) || f.0.lo == f.0.hi && is_taken(f)) {
            if asks_callers(d) {
                let Some(s) = signature(d, sources).filter(|s| !made.refused.contains(s) && made.known.len() < MOST_KNOWN && made.text().len() < MOST_KEPT) else { continue };
                made.changed.push(s);
            }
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
    let Some((mut diags, sources)) = diagnostics::take_held() else {
        tell_nothing(round, compiled);
        return Ok(());
    };
    let mut made = MadeOwned::read();
    let arranged = diagnostics::arrange(&diags, &sources);
    let start_over = |made: &MadeOwned| {
        unsafe { std::env::set_var(MADE_OWNED, made.text()) };
        Err(process::start_over_as(ROUND, &(round + 1).to_string()))
    };
    if take_back(&mut made, &arranged, &sources)? {
        return start_over(&made);
    }
    made.known.extend(arranged.iter().filter(|d| d.is_error() && d.fix.is_empty()).map(|d| key(d, &sources)));
    let edits = if round < MOST_ROUNDS { chosen(&arranged, &sources, &mut made) } else { vec![] };
    if made.changed.is_empty() {
        made.known.clear();
    }
    if edits.is_empty() {
        for d in diags.iter_mut().filter(|d| asks_callers(d)) {
            if signature(d, &sources).is_some_and(|s| made.refused.contains(&s)) {
                d.fix.clear();
            }
        }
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
        let file = sources.file(FileId(file));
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
    start_over(&made)
}
