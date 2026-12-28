use dream_base::Text;
use super::answers::Answers;
use super::complete::complete;
use super::outline::outline;
use super::text::{Lines, Units, position_of, range_of};
use crate::analysis::Texts;
use crate::laid_out::{self, Job};
use crate::library::Library;
use crate::{diagnostics, process};
use crate::live::{self, Reports, Wanted};
use dream_base::json::Json;
use dream_base::{Diag, FxHashMap, SourceFile, SourceMap, Span};
use dream_highlight::{Class, Piece};
use std::fmt::Write as _;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

pub fn token_types() -> Vec<&'static str> {
    let mut names: Vec<&str> = vec![];
    for name in Class::ALL.iter().map(|c| c.token_type()).filter(|n| !n.is_empty()) {
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

fn tokens(text: &str, units: Units, pieces: &[Piece]) -> String {
    let types = token_types();
    let kind = |c: Class| types.iter().position(|t| *t == c.token_type());
    let kinds: Vec<Option<usize>> = Class::ALL.iter().map(|c| kind(*c)).collect();
    let lines = Lines::new(text, units);
    let mut out = String::from("[");
    let (mut line, mut column) = (0, 0);
    for p in pieces {
        let Some(kind) = kinds[p.class as usize] else { continue };
        for ((l, c), length) in lines.within(p.range.clone()) {
            if out.len() > 1 {
                out.push(',');
            }
            let _ = write!(out, "{},{},{length},{kind},{}", l - line, if l == line { c - column } else { c }, p.modifiers.0);
            (line, column) = (l, c);
        }
    }
    out + "]"
}

fn send(line: &str) {
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(line.as_bytes()).and_then(|_| out.write_all(b"\n")).and_then(|_| out.flush());
}

struct Places<'a> {
    sources: &'a SourceMap,
    units: Units,
    lines: FxHashMap<u32, Lines<'a>>,
}
impl<'a> Places<'a> {
    fn place(&mut self, span: Span) -> Option<(&'a Path, Json)> {
        let id = self.sources.file_of(span.lo).filter(|_| !span.is_none())?;
        let file = self.sources.file(id);
        let lines = self.lines.entry(id.0).or_insert_with(|| Lines::new(&file.text, self.units));
        let lo = (span.lo - file.base) as usize;
        Some((&file.path, lines.range(lo..(span.hi.saturating_sub(file.base) as usize).max(lo))))
    }
}

fn diagnostic(places: &mut Places, d: &Diag, main: &Path) -> Json {
    let (path, range) = places.place(d.span).unwrap_or((main, Lines::new("", places.units).range(0..0)));
    let mut message = d.msg.clone();
    let mut related = vec![];
    for (span, text) in &d.labels {
        match places.place(*span) {
            Some((_, _)) if text.is_empty() => {}
            Some((_, _)) if *span == d.span => message += &format!("\n{text}"),
            Some((file, range)) if file.is_absolute() => related.push(Json::object([("path", (*file.to_string_lossy()).into()), ("range", range), ("message", text[..].into())])),
            _ => message += &format!("\n{text}"),
        }
    }
    if let Some(g) = &d.generated {
        let text = g.lines.iter().flat_map(|l| std::iter::once(l.text.as_str()).chain(l.marks.iter().map(|m| &*m.text).filter(|t| !t.is_empty()))).collect::<Vec<_>>().join("\n");
        match places.place(g.origin) {
            Some((file, range)) if file.is_absolute() => related.push(Json::object([("path", (*file.to_string_lossy()).into()), ("range", range), ("message", format!("in the code made by {}:\n{text}", g.by).into())])),
            _ => message += &format!("\nin the code made by {}:\n{text}", g.by),
        }
    }
    message.extend(d.notes.iter().map(|n| format!("\n{n}")));
    let edits = d.fix.iter().filter_map(|(span, text)| {
        let (file, range) = places.place(*span)?;
        Some(Json::object([("path", (*file.to_string_lossy()).into()), ("range", range), ("newText", text[..].into()), ("old", places.sources.text(*span).into())]))
    });
    let edits: Vec<Json> = edits.collect();
    Json::object([
        ("path", (*path.to_string_lossy()).into()),
        ("range", range),
        ("severity", if d.is_error() { 1u32 } else { 2 }.into()),
        ("code", d.code.into()),
        ("message", message.into()),
        ("related", related.into()),
        ("fix", edits.into()),
    ])
}

struct Answer<'a> {
    units: Units,
    main: &'a Path,
}
impl Reports for Answer<'_> {
    fn found(&self, diags: Vec<Diag>, sources: &SourceMap, first_file: usize, done: bool) {
        let mut places = Places { sources, units: self.units, lines: Default::default() };
        let found: Vec<Json> = diagnostics::arrange(&diags, sources).iter().map(|d| diagnostic(&mut places, d, self.main)).collect();
        let files: Vec<Json> = sources.files[first_file..].iter().chain(sources.texts.iter()).map(|f| (*f.path.to_string_lossy()).into()).collect();
        let read: Vec<Json> = sources.packages.stamps().iter().map(|s| (*s.path.to_string_lossy()).into()).collect();
        send(&Json::object([("diagnostics", found.into()), ("files", files.into()), ("read", read.into()), ("done", done.into())]).to_string());
    }
    fn lasts(&self) {
        send(&Json::object([("lasts", true.into())]).to_string());
    }
    fn apart(&self) {
        send(&Json::object([("apart", true.into())]).to_string());
    }
    fn colored(&self, file: &SourceFile, pieces: &[Piece]) {
        send(&Json::object([("tokens", (*file.path.to_string_lossy()).into())]).to_string());
        send(&tokens(&file.text, self.units, pieces));
    }
}

struct Question<'a> {
    task: &'a str,
    job: &'a Json,
    asked: &'a str,
    program: Option<&'a Path>,
    files: &'a [PathBuf],
    units: Units,
}

fn answer(q: Question, texts: Texts) -> Result<Json, String> {
    let Question { task, job, asked, program, files, units } = q;
    let path = files[0].as_path();
    let keeps = job.get("cache") != &Json::Bool(false);
    let text = texts.get(path).cloned().unwrap_or_default();
    let at = position_of(job.get("position")).map_or(0, |p| Lines::new(&text, units).offset(p));
    if task == "completion" {
        return complete(program, files, texts, at, job.get("snippets") == &Json::Bool(true), keeps, asked);
    }
    let wanted = if task == "references" { Wanted::Names } else { Wanted::NamesIn(path) };
    let seen = live::ready(program, files, &texts, keeps, asked)?.look(&texts, wanted)?;
    let at = seen.file(path).ok_or("the file is not part of the program")?.base + at as u32;
    let answers = Answers::new(&seen);
    Ok(match task {
        "hover" => answers.hover(at, units),
        "definition" => answers.definition(at, units),
        "highlight" => answers.references(at, units, true, Some(path)),
        _ => answers.references(at, units, job.get("declaration") == &Json::Bool(true), None),
    })
}

fn format(path: &Path, texts: &Texts, text: Text, range: &Json, units: Units, std: Option<Library>, asked: &str) -> Result<Json, String> {
    let mut sources = SourceMap::default();
    let id = sources.add(path, "", text);
    let file = sources.file(id);
    let lines = Lines::new(&file.text, units);
    let range = range_of(range).map(|(from, to)| lines.offset(from)..lines.offset(to));
    let start_again = || process::read_again(asked).map_or_else(|e| e.to_string(), |()| process::start_over(laid_out::WITH_STD));
    let done = laid_out::format_all(&[Job { id, file, range }], texts, std, start_again)?.pop().unwrap();
    done.left.iter().for_each(|l| eprintln!("{}", laid_out::remark(file, l)));
    let edits = dream_fmt::edits(&file.text, &done.formatted.map_err(|d| d.msg)?.text);
    Ok(edits.into_iter().map(|e| Json::object([("range", lines.range(e.range)), ("newText", e.text.into())])).collect::<Vec<_>>().into())
}

pub fn run() -> ExitCode {
    if crate::driver::refresh_asked().1.is_some() {
        dream_base::system::give_way();
        if !crate::turns::wait_for_a_turn(&crate::cli::Cache::Project) {
            return ExitCode::SUCCESS;
        }
    }
    let std = laid_out::std_first();
    diagnostics::configure(None, crate::cli::Color::Never);
    let mut input = String::new();
    let _ = std::io::stdin().read_to_string(&mut input);
    let job = Json::parse(&input).unwrap_or_default();
    let units = if job.get("units").text() == Some("utf-8") { Units::Utf8 } else { Units::Utf16 };
    let documents: Vec<(PathBuf, Text)> = job.get("documents").list().iter().filter_map(|d| Some((d.get("path").text()?.into(), d.get("text").text()?.into()))).collect();
    let Some((path, text)) = documents.first().cloned() else { return ExitCode::from(crate::EXIT_USAGE) };
    let files: Vec<PathBuf> = documents.iter().map(|d| d.0.clone()).collect();
    let others = job.get("others").list().iter().filter_map(|d| Some((d.get("path").text()?.into(), d.get("text").text()?.into())));
    let texts: Texts = documents.into_iter().chain(others).collect();
    let program = job.get("program").text().map(Path::new);
    let failed = match job.get("task").text() {
        Some("analyze") => live::check(program, &files, &texts, job.get("cache") != &Json::Bool(false), &input, &Answer { units, main: &files[0] }).err(),
        Some(task @ ("hover" | "definition" | "references" | "highlight" | "completion")) => answer(Question { task, job: &job, asked: &input, program, files: &files, units }, texts).map(|a| send(&a.to_string())).err(),
        Some("outline") => {
            send(&outline(&path, text, units).to_string());
            None
        }
        Some("lenses") => {
            send(&super::runs::lenses(&path, text, units).to_string());
            None
        }
        Some("tokens") => {
            send(&tokens(&text, units, &crate::highlight::from_tokens(&path, text.clone())));
            None
        }
        _ => match format(&path, &texts, text, job.get("range"), units, std, &input) {
            Ok(edits) => {
                send(&edits.to_string());
                None
            }
            Err(why) => Some(why),
        },
    };
    match failed {
        None => ExitCode::SUCCESS,
        Some(message) => {
            eprintln!("{message}");
            ExitCode::from(crate::EXIT_FAILURE)
        }
    }
}
