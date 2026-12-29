use crate::format::write_whole;
use crate::{diagnostics, process};
use dream_base::json::Json;
use dream_base::located::Located;
use dream_base::{Diag, FileId, SourceFile, SourceMap, Span};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, ExitCode, Stdio};

const WATCHED: &str = "DREAM_FIX_IS_WATCHED";
const MARK: char = '\x1e';
const SHOW: &str = "show";
const END: &str = "end";
const MOST_ROUNDS: usize = 30;
const MOST_CHECKS: usize = 80;

pub fn is_watched() -> bool {
    std::env::var_os(WATCHED).is_some()
}

fn place(span: Span, sources: &SourceMap) -> Option<Json> {
    let file = sources.file(sources.file_of(span.lo)?);
    Some(Json::object([("path", file.path.display().to_string().into()), ("from", (span.lo - file.base).into()), ("to", (span.hi - file.base).into())]))
}

pub fn tell(folder: &Path, compiled: bool) {
    let held = diagnostics::take_held();
    let arranged = held.as_ref().map_or(vec![], |(diags, sources)| diagnostics::arrange(diags, sources));
    let mut files = BTreeMap::new();
    let mut told = vec![];
    if let Some((_, sources)) = &held {
        let on_disk = |s: Span| sources.file_of(s.lo).is_some_and(|f| !sources.file(f).module.starts_with("std") && sources.file(f).path.located().is_file());
        for d in &arranged {
            let is_sure = d.fix.iter().all(|f| on_disk(f.0));
            for file in d.fix.iter().filter(|_| is_sure).filter_map(|f| sources.file_of(f.0.lo)).map(|f| sources.file(f)) {
                let lister = match sources.packages.member_of(&file.module) {
                    Some(m) if !m.is_ours => m.folder(),
                    _ => folder,
                };
                files.insert(file.path.display().to_string(), (file.module.clone(), lister.display().to_string()));
            }
            let fix = d.fix.iter().filter(|_| is_sure).filter_map(|(s, text)| Some(Json::object([("at", place(*s, sources)?), ("text", text.as_str().into())])));
            told.push(Json::object([("is_error", d.is_error().into()), ("code", d.code.into()), ("msg", d.msg.as_str().into()), ("at", place(d.span, sources).unwrap_or(Json::Null)), ("fix", fix.collect::<Vec<_>>().into())]));
        }
    }
    let files: Vec<Json> = files.into_iter().map(|(path, (module, lister))| Json::object([("path", path.into()), ("module", module.into()), ("lister", lister.into())])).collect();
    println!("{MARK}{}", Json::object([("compiled", compiled.into()), ("files", files.into()), ("told", told.into())]));
    let mut answer = String::new();
    let _ = std::io::stdin().read_line(&mut answer);
    let Some(refused) = answer.trim_end().strip_prefix(SHOW) else { dream_base::system::leave(0) };
    let Some((mut diags, sources)) = held else { return };
    let refused: Vec<&Diag> = refused.split_whitespace().filter_map(|n| arranged.get(n.parse::<usize>().ok()?)).collect();
    diags.iter_mut().filter(|d| refused.iter().any(|r| (r.span, r.code) == (d.span, d.code))).for_each(|d| d.fix.clear());
    diagnostics::hold(diags, &sources);
}

#[derive(Clone, PartialEq)]
struct Place {
    path: String,
    from: usize,
    to: usize,
}

impl Place {
    fn read(j: &Json) -> Option<Place> {
        Some(Place { path: j.get("path").text()?.into(), from: j.get("from").index()? as usize, to: j.get("to").index()? as usize })
    }
    fn meets(&self, other: &Place) -> bool {
        self.path == other.path && self.from <= other.to && other.from <= self.to
    }
}

#[derive(Clone, PartialEq)]
struct Edit {
    at: Place,
    text: String,
}

#[derive(Clone, PartialEq)]
struct Told {
    is_error: bool,
    code: String,
    msg: String,
    at: Option<Place>,
    fix: Vec<Edit>,
    since: usize,
    is_revealed: bool,
}

impl Told {
    fn read(j: &Json) -> Option<Told> {
        let fix = j.get("fix").list().iter().map(|e| Some(Edit { at: Place::read(e.get("at"))?, text: e.get("text").text()?.into() })).collect::<Option<_>>()?;
        Some(Told { is_error: *j.get("is_error") == Json::Bool(true), code: j.get("code").text()?.into(), msg: j.get("msg").text()?.into(), at: Place::read(j.get("at")), fix, since: 0, is_revealed: false })
    }
    fn is_like(&self, other: &Told) -> bool {
        (self.is_error, &self.code, &self.msg) == (other.is_error, &other.code, &other.msg) && self.at.as_ref().map(|p| &p.path) == other.at.as_ref().map(|p| &p.path)
    }
    fn stage(&self) -> Stage {
        match self.code.as_bytes().get(2) {
            _ if !self.is_error => Stage::Remark,
            Some(b'0') => Stage::Text,
            Some(b'1') => Stage::Names,
            Some(b'2'..=b'4') => Stage::Types,
            Some(b'5' | b'6') => Stage::Views,
            _ => Stage::Proofs,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Stage {
    Text,
    Names,
    Types,
    Views,
    Proofs,
    Remark,
}

struct Report {
    compiled: bool,
    files: BTreeMap<String, (String, String)>,
    told: Vec<Told>,
}

struct Check {
    child: Child,
    output: BufReader<ChildStdout>,
    report: Option<Report>,
}

impl Check {
    fn start() -> Result<Check, String> {
        let program = std::env::current_exe().unwrap_or_default();
        let mut command = Command::new(&program);
        command.args(std::env::args_os().skip(1)).env(WATCHED, "1").envs(crate::progress::for_a_restart(dream_base::progress::has_a_line()));
        let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().map_err(|e| format!("cannot run {}: {e}", program.display()))?;
        let mut check = Check { output: BufReader::new(child.stdout.take().expect("it is piped")), child, report: None };
        let mut line = vec![];
        while check.output.read_until(b'\n', &mut line).is_ok_and(|n| n > 0) {
            let text = String::from_utf8_lossy(&line);
            if let Some(said) = text.strip_prefix(MARK) {
                check.report = Json::parse(said.trim_end()).ok().and_then(|j| Report::read(&j));
                break;
            }
            print!("{text}");
            line.clear();
        }
        Ok(check)
    }
    fn answer(&mut self, text: &str) -> Result<ExitCode, String> {
        if let Some(mut input) = self.child.stdin.take() {
            let _ = writeln!(input, "{text}");
        }
        let _ = std::io::copy(&mut self.output, &mut std::io::stdout());
        let status = self.child.wait().map_err(|e| format!("cannot wait for a check: {e}"))?;
        Ok(ExitCode::from(process::status_of(status) as u8))
    }
}

impl Report {
    fn read(j: &Json) -> Option<Report> {
        let file = |f: &Json| Some((f.get("path").text()?.to_owned(), (f.get("module").text()?.to_owned(), f.get("lister").text()?.to_owned())));
        Some(Report { compiled: *j.get("compiled") == Json::Bool(true), files: j.get("files").list().iter().map(file).collect::<Option<_>>()?, told: j.get("told").list().iter().map(Told::read).collect::<Option<_>>()? })
    }
}

struct Round {
    before: Vec<Told>,
    applied: Vec<Told>,
    kept: Vec<(PathBuf, String)>,
    edits: Vec<Edit>,
    lines: Vec<String>,
}

impl Round {
    fn moved(&self, p: &Place) -> Place {
        let to = |at: usize, is_end: bool| {
            let mut by = 0isize;
            for e in self.edits.iter().filter(|e| e.at.path == p.path) {
                if e.at.to <= at && !(is_end && e.at.from == at) {
                    by += e.text.len() as isize - (e.at.to - e.at.from) as isize;
                } else if e.at.from < at {
                    by += e.at.from as isize - at as isize + if is_end { e.text.len() as isize } else { 0 };
                }
            }
            (at as isize + by) as usize
        };
        Place { path: p.path.clone(), from: to(p.from, false), to: to(p.to, true) }
    }
    fn written(&self) -> Vec<Place> {
        let mut by: BTreeMap<&str, isize> = BTreeMap::new();
        self.edits.iter().map(|e| {
            let by = by.entry(&e.at.path).or_default();
            let from = (e.at.from as isize + *by) as usize;
            *by += e.text.len() as isize - (e.at.to - e.at.from) as isize;
            Place { path: e.at.path.clone(), from, to: from + e.text.len() }
        }).collect()
    }
}

fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(Path::new(path).located()).map_err(|e| format!("cannot read {path}: {e}"))
}

fn item_at(text: &str, at: usize) -> std::ops::Range<usize> {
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
    from..to
}

fn calls(text: &str, name: &str) -> bool {
    text.match_indices(name).any(|(at, _)| !text[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_') && !text[..at].ends_with("fn ") && {
        let rest = &text[at + name.len()..];
        rest.starts_with(['(', '<', '.']) || rest.starts_with(" {") && name.starts_with(char::is_uppercase)
    })
}

fn declared_at(text: &str, at: usize) -> &str {
    let before = &text[..at.min(text.len())];
    let start = ["fn ", "struct ", "enum "].iter().filter_map(|k| Some(before.rfind(k)? + k.len())).max().unwrap_or(text.len());
    text[start..].split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap_or("")
}

fn line_of(text: &str, at: usize) -> usize {
    text[..at.min(text.len())].matches('\n').count() + 1
}

fn shown(text: &str, at: usize, edit: &Edit, code: &str) -> String {
    let from = text[..at].rfind('\n').map_or(0, |p| p + 1);
    let end = at + edit.text.len();
    let to = text[end..].find('\n').map_or(text.len(), |p| end + p);
    let written: Vec<&str> = text[from..to].split_whitespace().collect();
    format!("{}:{}: {code} {}", edit.at.path, line_of(text, at), written.join(" "))
}

fn imported(path: &str, module: &str, text: &str) -> BTreeMap<String, usize> {
    let file = SourceFile { path: path.into(), module: module.into(), text: text.into(), base: 1 };
    let ast = dream_parse::parse_file(FileId::NONE, &file).0;
    let mut first: BTreeMap<String, usize> = BTreeMap::new();
    for path in crate::modules::imports(&ast, &ast.root) {
        *first.entry(path[0].to_owned()).or_default() += 1;
    }
    first
}

struct Refused {
    key: String,
    told: String,
}

#[derive(Default)]
struct Watch {
    rounds: Vec<Round>,
    stays: Vec<usize>,
    refused: Vec<Refused>,
    files: BTreeMap<String, (String, String)>,
    texts: BTreeMap<String, String>,
    listed: Vec<(usize, String)>,
    most: usize,
    checks: usize,
    has_ended: bool,
}

impl Watch {
    fn text(&self, path: &str) -> &str {
        self.texts.get(path).map_or("", |t| t)
    }
    fn look_at(&mut self, now: &[Told]) {
        self.texts.clear();
        let paths = now.iter().flat_map(|t| t.at.iter().chain(t.fix.iter().map(|e| &e.at))).map(|p| p.path.clone()).collect::<BTreeSet<_>>();
        self.texts.extend(paths.into_iter().filter_map(|p| Some((read(&p).ok()?, p))).map(|(text, p)| (p, text)));
    }
    fn key(&self, t: &Told) -> String {
        let parts = t.fix.iter().map(|e| {
            let text = self.text(&e.at.path);
            let line = text.lines().nth(line_of(text, e.at.from) - 1).unwrap_or("").trim();
            [&e.at.path, line, text.get(e.at.from..e.at.to).unwrap_or(""), &e.text].join("\n")
        });
        std::iter::once(t.code.clone()).chain(parts).collect::<Vec<_>>().join("\n")
    }
    fn is_refused(&self, t: &Told) -> bool {
        !t.fix.is_empty() && self.refused.iter().any(|r| r.key == self.key(t))
    }
    fn may_be_tried(&self, t: &Told) -> bool {
        !self.has_ended && !t.fix.is_empty() && !self.is_refused(t)
    }

    fn chosen(&self, now: &[Told]) -> (Vec<Told>, Vec<Edit>) {
        let step = |t: &Told| match t.stage() {
            Stage::Text | Stage::Names => 0,
            Stage::Types => 1,
            _ => 2,
        };
        let open: Vec<&Told> = now.iter().filter(|t| self.may_be_tried(t)).collect();
        let first = open.iter().map(|t| step(t)).min();
        let (mut applied, mut taken) = (vec![], Vec::<Edit>::new());
        for t in open.into_iter().filter(|t| Some(step(t)) == first).take(self.most) {
            let is_free = |e: &Edit| taken.iter().all(|x| !x.at.meets(&e.at));
            if t.fix.iter().all(|e| is_free(e) || e.at.from == e.at.to && taken.contains(e)) {
                taken.extend(t.fix.iter().filter(|e| !taken.contains(e)).cloned().collect::<Vec<_>>());
                applied.push(t.clone());
            }
        }
        taken.sort_by(|a, b| (&a.at.path, a.at.from, a.at.to).cmp(&(&b.at.path, b.at.from, b.at.to)));
        (applied, taken)
    }

    fn apply(&mut self, before: Vec<Told>, applied: Vec<Told>, edits: Vec<Edit>) -> Result<(), String> {
        let mut by_file: BTreeMap<String, Vec<Edit>> = BTreeMap::new();
        for e in &edits {
            by_file.entry(e.at.path.clone()).or_default().push(e.clone());
        }
        let (mut written, mut names, mut kept, mut lines) = (vec![], BTreeMap::<PathBuf, BTreeSet<&str>>::new(), vec![], vec![]);
        for (path, edits) in by_file {
            let old = read(&path)?;
            let (mut text, mut from, mut places) = (String::new(), 0, vec![]);
            for e in &edits {
                text += old.get(from..e.at.from).ok_or_else(|| format!("{path} was changed by somebody else"))?;
                places.push(text.len());
                text += &e.text;
                from = e.at.to;
            }
            text += old.get(from..).ok_or_else(|| format!("{path} was changed by somebody else"))?;
            if let Some((module, lister)) = self.files.get(&path) {
                let (was, is) = (imported(&path, module, &old), imported(&path, module, &text));
                names.entry(lister.into()).or_default().extend(crate::packages::OFFICIAL.iter().map(|o| o.name).filter(|name| is.get(*name) > was.get(*name)));
            }
            let code = |e: &Edit| applied.iter().find(|t| t.fix.contains(e)).map_or("", |t| &t.code);
            let mut new: Vec<String> = edits.iter().zip(places).map(|(e, at)| shown(&text, at, e, code(e))).collect();
            new.dedup();
            lines.extend(new);
            written.push((PathBuf::from(&path), old, text));
        }
        let round = self.rounds.len();
        for (folder, names) in names.into_iter().filter(|n| !n.1.is_empty()) {
            let description = folder.join(dream_package::DESCRIPTION);
            let old = std::fs::read_to_string(description.located()).ok();
            self.listed.extend(crate::manage::list_official(&folder, &names.into_iter().collect::<Vec<_>>())?.into_iter().map(|line| (round, line)));
            kept.extend(old.map(|old| (description, old)));
        }
        for (path, old, text) in written {
            write_whole(&path, &text)?;
            kept.push((path, old));
        }
        self.rounds.push(Round { before, applied, kept, edits, lines });
        Ok(())
    }

    fn undo(&mut self, to: usize) -> Result<Vec<Told>, String> {
        let mut before = vec![];
        for round in self.rounds.drain(to..).rev() {
            for (path, text) in &round.kept {
                write_whole(path, text)?;
            }
            before = round.before;
        }
        self.listed.retain(|l| l.0 < to);
        self.stays.clear();
        Ok(before)
    }

    fn settle(&mut self, now: &mut [Told]) {
        let count = self.rounds.len();
        let Some(round) = self.rounds.last() else { return };
        let is_at = |old: &Told, new: &Told| match (&old.at, &new.at) {
            (Some(a), Some(b)) => round.moved(a).from == b.from && a.path == b.path,
            (None, None) => true,
            _ => false,
        };
        let is_near = |old: &Told, new: &Told| matches!((&old.at, &new.at), (Some(a), Some(b)) if round.moved(a).meets(b));
        let mut left: Vec<&Told> = round.before.iter().filter(|t| !round.applied.contains(t)).collect();
        let mut new: Vec<usize> = (0..now.len()).collect();
        let ways: [&dyn Fn(&Told, &Told) -> bool; 3] = [&|a, b| a.is_like(b) && is_at(a, b), &|a, b| a.is_like(b), &|a, b| a.code == b.code && is_at(a, b)];
        for fits in ways {
            new.retain(|n| {
                let Some(i) = left.iter().position(|old| fits(old, &now[*n])) else { return true };
                let old = left.remove(i);
                (now[*n].since, now[*n].is_revealed) = (old.since, old.is_revealed);
                false
            });
        }
        let like = |all: &[Told], t: &Told| all.iter().filter(|x| x.is_like(t)).count();
        self.stays = (0..round.applied.len()).filter(|i| like(now, &round.applied[*i]) + like(&round.applied, &round.applied[*i]) > like(&round.before, &round.applied[*i]) && now.iter().any(|t| t.is_like(&round.applied[*i]) && is_near(&round.applied[*i], t))).collect();
        let written = round.written();
        for n in new {
            let e = &now[n];
            let is_shown_by = |d: &Told| match d.stage() {
                Stage::Text | Stage::Names => true,
                Stage::Types => e.stage() >= Stage::Types && matches!((&d.at, &e.at), (Some(d), Some(e)) if d.path == e.path && item_at(self.text(&e.path), e.from).contains(&round.moved(d).from)),
                _ => false,
            };
            let is_revealed = e.at.as_ref().is_some_and(|p| !written.iter().any(|w| w.meets(p))) && round.applied.iter().any(is_shown_by);
            (now[n].since, now[n].is_revealed) = (count, is_revealed);
        }
    }

    fn blamed(&self, now: &[Told]) -> Option<(usize, Vec<(usize, String)>)> {
        if !self.stays.is_empty() {
            return Some((self.rounds.len() - 1, self.stays.iter().map(|i| (*i, "taken back, it does not help".to_owned())).collect()));
        }
        let e = now.iter().filter(|t| t.is_error && t.since > 0 && !t.is_revealed && !self.may_be_tried(t)).min_by_key(|t| t.since)?;
        let (at, later) = self.rounds[e.since - 1..].split_first()?;
        let mut places = at.written();
        for round in later {
            places.iter_mut().for_each(|p| *p = round.moved(p));
        }
        let of = |i: usize| at.edits.iter().zip(&places).filter(move |(e, _)| at.applied[i].fix.contains(e)).map(|x| x.1);
        let Some(here) = &e.at else { return Some((e.since - 1, vec![])) };
        let text = self.text(&here.path);
        let spot = format!("{}:{}", here.path, line_of(text, here.from));
        let it_brings = format!("taken back, it brings {} at {spot}", e.code);
        let around = &text[item_at(text, here.from)];
        let is_caller = |i: &usize| of(*i).any(|p| {
            let name = declared_at(self.text(&p.path), p.from);
            !name.is_empty() && calls(around, name)
        });
        let only = |all: Vec<usize>| if all.len() == 1 { Some(all[0]) } else { None };
        let all = 0..at.applied.len();
        let culprit = only(all.clone().filter(|i| of(*i).any(|p| p.meets(here))).collect()).map(|i| (i, it_brings.clone())).or_else(|| only(all.clone().filter(is_caller).collect()).map(|i| (i, format!("taken back, its caller at {spot} does not fit")))).or_else(|| only(all.collect()).map(|i| (i, it_brings)));
        Some((e.since - 1, culprit.into_iter().collect()))
    }

    fn take_back(&mut self, round: usize, culprits: Vec<(usize, String)>) -> Result<Vec<Told>, String> {
        let applied = self.rounds[round].applied.clone();
        let before = self.undo(round)?;
        self.look_at(&before);
        self.most = (applied.len() / 2).max(1);
        for (i, why) in culprits {
            let t = &applied[i];
            let first = &t.fix[0].at;
            let text = self.text(&first.path);
            let line = line_of(text, first.from);
            let told = format!("{}:{line}: {} {why}: {}", first.path, t.code, text.lines().nth(line - 1).unwrap_or("").trim());
            self.refused.push(Refused { key: self.key(t), told });
            self.most = usize::MAX;
        }
        Ok(before)
    }
}

pub fn watch() -> Result<ExitCode, String> {
    let mut w = Watch { most: usize::MAX, checks: 1, ..Watch::default() };
    let mut check = Check::start()?;
    let Some(first) = check.report.take() else { return check.answer(SHOW) };
    let (mut now, mut compiled, mut is_current) = (first.told, first.compiled, true);
    w.files = first.files;
    loop {
        w.look_at(&now);
        if let Some((round, culprits)) = w.blamed(&now) {
            now = w.take_back(round, culprits)?;
            if is_current {
                let _ = check.answer(END)?;
                is_current = false;
            }
            continue;
        }
        let (applied, edits) = w.chosen(&now);
        if edits.is_empty() {
            break;
        }
        if is_current {
            let _ = check.answer(END)?;
        }
        w.apply(std::mem::take(&mut now), applied, edits)?;
        check = Check::start()?;
        w.checks += 1;
        w.has_ended |= w.checks >= MOST_CHECKS || w.rounds.len() >= MOST_ROUNDS;
        let Some(report) = check.report.take() else {
            let _ = check.answer(END)?;
            is_current = false;
            let last = w.rounds.len() - 1;
            let alone = if w.rounds[last].applied.len() == 1 { vec![(0, "taken back, the compiler does not get through with it".to_owned())] } else { vec![] };
            now = w.take_back(last, alone)?;
            continue;
        };
        (now, compiled, is_current) = (report.told, report.compiled, true);
        w.files.extend(report.files);
        w.look_at(&now);
        w.settle(&mut now);
        w.most = w.most.saturating_mul(2);
    }
    if !is_current {
        check = Check::start()?;
        if let Some(report) = check.report.take() {
            (now, compiled) = (report.told, report.compiled);
            w.look_at(&now);
        }
    }
    w.rounds.iter().flat_map(|r| &r.lines).chain(w.refused.iter().map(|r| &r.told)).chain(w.listed.iter().map(|l| &l.1)).for_each(|line| println!("{line}"));
    if w.rounds.is_empty() && compiled && !now.iter().any(|t| t.is_error) {
        println!("nothing to repair");
    }
    let refused = (0..now.len()).filter(|i| w.is_refused(&now[*i])).map(|i| format!(" {i}"));
    let answer = format!("{SHOW}{}", refused.collect::<String>());
    let _ = std::io::stdout().flush();
    check.answer(&answer)
}
