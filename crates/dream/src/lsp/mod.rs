mod actions;
mod answers;
mod complete;
mod outline;
mod runs;
mod text;
mod wire;
pub mod worker;

use dream_base::Text;
use dream_base::alloc::on_a_heap_that_stays;
use dream_base::par::with_the_room_of_helpers;
use dream_base::stack::{beside_or_here, start};
use crate::analysis::{is_program, program_around};
use crate::space;
use crate::cli::WORKER;
use dream_base::json::Json;
use dream_base::{FxHashMap, FxHashSet};
use dream_highlight::Modifiers;
use std::io::{self, BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitCode, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::time::{Duration, Instant};
use text::{Position, Units};

const MAIN: &str = "main.dream";
const PAUSE_WHILE_TYPING: Duration = Duration::from_millis(40);
const WAIT_FOR_PROOFS: Duration = Duration::from_millis(250);
const LONGEST_WAIT_FOR_TOKENS: Duration = Duration::from_millis(1500);

enum Event {
    Message(String),
    Closed,
    Line(u64, String),
    Ended(u64, String),
}

struct Document {
    uri: String,
    path: PathBuf,
    version: Json,
    text: Text,
    revision: u64,
    home: Option<PathBuf>,
    program: PathBuf,
    tokens: Option<(u64, String)>,
}

#[derive(Default)]
struct Program {
    due: Option<Instant>,
    typed: Option<Instant>,
    job: Option<u64>,
    revisions: FxHashMap<PathBuf, u64>,
    files: FxHashSet<PathBuf>,
    read: FxHashSet<PathBuf>,
    found: Vec<Json>,
    early: Option<Early>,
}

struct Early {
    at: Instant,
    revisions: FxHashMap<PathBuf, u64>,
    found: Json,
}

enum Task {
    Analyze { program: PathBuf, revisions: FxHashMap<PathBuf, u64>, tokens_of: Option<PathBuf> },
    Tokens { path: PathBuf, revision: u64 },
    Answer { id: Json, kind: Kind, path: PathBuf, revision: u64, others: FxHashMap<PathBuf, u64>, answer: Option<String> },
    Tests { id: Json, path: PathBuf, revision: Option<u64>, lines: Vec<String> },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Format,
    Hover,
    Definition,
    References,
    Highlight,
    Completion,
    Outline,
    Lenses,
}
const QUESTIONS: [(&str, &str, Kind); 7] = [
    ("textDocument/hover", "hover", Kind::Hover),
    ("textDocument/definition", "definition", Kind::Definition),
    ("textDocument/references", "references", Kind::References),
    ("textDocument/documentHighlight", "highlight", Kind::Highlight),
    ("textDocument/completion", "completion", Kind::Completion),
    ("textDocument/documentSymbol", "outline", Kind::Outline),
    ("textDocument/codeLens", "lenses", Kind::Lenses),
];

struct Job {
    child: Option<Child>,
    task: Task,
    lasts: bool,
}
impl Drop for Job {
    fn drop(&mut self) {
        let Some(mut child) = self.child.take() else { return };
        if self.lasts {
            let _ = start(std::thread::Builder::new(), move || _ = on_a_heap_that_stays(|| child.wait()));
            return;
        }
        let _ = child.kill();
        let _ = child.wait();
    }
}

struct Waiting {
    id: Json,
    path: PathBuf,
    range: Option<(Position, Position)>,
    until: Option<Instant>,
}

#[derive(Default)]
struct Abilities {
    refresh_tokens: bool,
    watch_files: bool,
    related: bool,
    versioned: bool,
    snippets: bool,
}

struct Server<W> {
    out: W,
    events: Sender<Event>,
    compiler: PathBuf,
    units: Units,
    can: Abilities,
    initialized: bool,
    shut_down: bool,
    documents: FxHashMap<PathBuf, Document>,
    programs: FxHashMap<PathBuf, Program>,
    jobs: FxHashMap<u64, Job>,
    waiting: Vec<Waiting>,
    published: FxHashMap<PathBuf, String>,
    tested: FxHashMap<PathBuf, Vec<Json>>,
    strangers: FxHashSet<PathBuf>,
    count: u64,
}

fn listen(mut input: impl BufRead, events: Sender<Event>) {
    while input.fill_buf().is_ok_and(|b| !b.is_empty()) {
        let is_passed_on = on_a_heap_that_stays(|| match wire::read(&mut input) {
            Ok(Some(body)) => events.send(Event::Message(body)).is_ok(),
            _ => false,
        });
        if !is_passed_on {
            break;
        }
    }
    let _ = events.send(Event::Closed);
}

pub fn run() -> Result<ExitCode, String> {
    let (events, inbox) = channel();
    let compiler = std::env::current_exe().map_err(|e| format!("cannot find the compiler itself: {e}"))?;
    let from_editor = events.clone();
    start(std::thread::Builder::new(), move || listen(io::stdin().lock(), from_editor)).map_err(|e| format!("cannot start the thread that listens to the editor: {e}"))?;
    let mut server = Server {
        out: io::stdout().lock(),
        events,
        compiler,
        units: Units::Utf16,
        can: Abilities::default(),
        initialized: false,
        shut_down: false,
        documents: Default::default(),
        programs: Default::default(),
        jobs: Default::default(),
        waiting: vec![],
        published: Default::default(),
        tested: Default::default(),
        strangers: Default::default(),
        count: 0,
    };
    match server.serve(inbox) {
        Err(e) if e.kind() != io::ErrorKind::BrokenPipe => Err(format!("the editor cannot be reached: {e}")),
        _ => Ok(ExitCode::from(if server.shut_down { 0 } else { crate::EXIT_FAILURE })),
    }
}

fn legend() -> Json {
    let modifiers: Vec<&str> = Modifiers::ALL.iter().map(|m| m.2).collect();
    Json::object([("tokenTypes", worker::token_types().into()), ("tokenModifiers", modifiers.into())])
}

fn clip(tokens: &str, (from, to): (Position, Position)) -> String {
    let mut out = String::from("[");
    let (mut line, mut column) = (0, 0);
    let mut last = (0, 0);
    let numbers: Vec<u32> = tokens.trim_matches(['[', ']']).split(',').filter_map(|n| n.parse().ok()).collect();
    for t in numbers.chunks_exact(5) {
        (line, column) = (line + t[0], if t[0] == 0 { column + t[1] } else { t[1] });
        if (line, column + t[2]) <= from || (line, column) >= to {
            continue;
        }
        let across = if line == last.0 { column - last.1 } else { column };
        out += &format!("{}{},{across},{},{},{}", if out.len() > 1 { "," } else { "" }, line - last.0, t[2], t[3], t[4]);
        last = (line, column);
    }
    out + "]"
}

impl<W: Write> Server<W> {
    fn serve(&mut self, inbox: Receiver<Event>) -> io::Result<()> {
        loop {
            let next = self.programs.values().flat_map(|p| [p.due, p.early.as_ref().map(|e| e.at)]).flatten().chain(self.waiting.iter().filter_map(|w| w.until)).min();
            let event = match next {
                Some(at) => inbox.recv_timeout(at.saturating_duration_since(Instant::now())),
                None => inbox.recv().map_err(|_| RecvTimeoutError::Disconnected),
            };
            if on_a_heap_that_stays(|| self.take(event))? {
                return Ok(());
            }
        }
    }
    fn take(&mut self, event: Result<Event, RecvTimeoutError>) -> io::Result<bool> {
        match event {
            Ok(Event::Message(body)) => {
                if self.message(&body)? {
                    return Ok(true);
                }
            }
            Ok(Event::Line(job, line)) => self.line(job, line)?,
            Ok(Event::Ended(job, problems)) => self.ended(job, &problems)?,
            Err(RecvTimeoutError::Timeout) => {}
            Ok(Event::Closed) | Err(RecvTimeoutError::Disconnected) => return Ok(true),
        }
        self.start_what_is_due()?;
        Ok(false)
    }
    fn send(&mut self, body: &str) -> io::Result<()> {
        wire::write(&mut self.out, body)
    }
    fn notify(&mut self, method: &str, params: Json) -> io::Result<()> {
        self.send(&wire::notify(method, &params))
    }
    fn ask(&mut self, method: &str, params: Json) -> io::Result<()> {
        self.count += 1;
        let id = format!("dream-{}", self.count);
        self.send(&Json::object([("jsonrpc", "2.0".into()), ("id", id.into()), ("method", method.into()), ("params", params)]).to_string())
    }

    fn message(&mut self, body: &str) -> io::Result<bool> {
        let message = match Json::parse(body) {
            Ok(m) => m,
            Err(e) => {
                self.send(&wire::refuse(&Json::Null, wire::PARSE_ERROR, &e))?;
                return Ok(false);
            }
        };
        let (id, params) = (message.get("id"), message.get("params"));
        let Some(method) = message.get("method").text() else {
            if message.get("result").is_null() && message.get("error").is_null() && !message.get("id").text().is_some_and(|id| id.starts_with("dream-")) {
                self.send(&wire::refuse(id, wire::INVALID_REQUEST, "a message needs a `method`"))?;
            }
            return Ok(false);
        };
        if method == "exit" {
            return Ok(true);
        }
        if !id.is_null() {
            self.request(id, method, params)?;
        } else if self.initialized {
            self.notification(method, params)?;
        }
        Ok(false)
    }

    fn request(&mut self, id: &Json, method: &str, params: &Json) -> io::Result<()> {
        if method == "initialize" && !self.initialized {
            self.initialized = true;
            let result = self.initialize(params);
            return self.send(&wire::reply(id, &result.to_string()));
        }
        if !self.initialized {
            return self.send(&wire::refuse(id, wire::NOT_INITIALIZED, "the first request must be `initialize`"));
        }
        if self.shut_down {
            return self.send(&wire::refuse(id, wire::INVALID_REQUEST, "the server is shutting down"));
        }
        let path = params.at("textDocument.uri").text().map(wire::path_of);
        let document = path.as_ref().and_then(|p| self.documents.get(p));
        let question = QUESTIONS.iter().find(|q| q.0 == method);
        if let (Some((_, task, kind)), Some(d)) = (question, document) {
            let (same, others): (Vec<&Document>, Vec<&Document>) = self.documents.values().filter(|o| o.path != d.path).partition(|o| o.program == d.program);
            let documents = std::iter::once(d).chain(same).map(shown).collect();
            let others = others.into_iter().map(shown).collect();
            let fields = [
                ("task", (*task).into()),
                ("units", self.units_name().into()),
                ("program", (*d.program.to_string_lossy()).into()),
                ("documents", Json::List(documents)),
                ("others", Json::List(others)),
                ("position", params.get("position").clone()),
                ("declaration", params.at("context.includeDeclaration").clone()),
                ("snippets", self.can.snippets.into()),
            ];
            let others = if matches!(kind, Kind::Definition | Kind::References) { self.revisions() } else { Default::default() };
            let task = Task::Answer { id: id.clone(), kind: *kind, path: d.path.clone(), revision: d.revision, others, answer: None };
            return self.start(task, Json::object(fields));
        }
        let problem = match (method, document) {
            _ if question.is_some() => (wire::INVALID_PARAMS, "this document is not open".to_owned()),
            ("shutdown", _) => {
                self.shut_down = true;
                self.jobs.clear();
                self.programs.clear();
                self.waiting.clear();
                return self.send(&wire::reply(id, "null"));
            }
            ("textDocument/semanticTokens/full" | "textDocument/semanticTokens/range", Some(d)) => {
                let range = text::range_of(params.get("range"));
                let path = d.path.clone();
                self.waiting.push(Waiting { id: id.clone(), path, range, until: Some(Instant::now() + LONGEST_WAIT_FOR_TOKENS) });
                return self.answer_tokens();
            }
            ("textDocument/formatting" | "textDocument/rangeFormatting", Some(d)) => {
                let task = Task::Answer { id: id.clone(), kind: Kind::Format, path: d.path.clone(), revision: d.revision, others: Default::default(), answer: None };
                let range = if method == "textDocument/rangeFormatting" { params.get("range").clone() } else { Json::Null };
                let others = self.documents.values().filter(|o| o.path != d.path && (o.text.contains("macro ") || o.text.contains("pub use "))).map(shown).collect();
                let input = Json::object([("task", "format".into()), ("units", self.units_name().into()), ("documents", vec![shown(d)].into()), ("others", Json::List(others)), ("range", range)]);
                return self.start(task, input);
            }
            ("textDocument/codeAction", Some(d)) => {
                let program = self.programs.get(&d.program).filter(|p| p.revisions.get(&d.path) == Some(&d.revision));
                let found = program.map_or(&[][..], |p| &p.found);
                let actions = actions::for_range(found, d, params, &|path| self.uri(path));
                return self.send(&wire::reply(id, &Json::List(actions).to_string()));
            }
            ("textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" | "textDocument/formatting" | "textDocument/rangeFormatting" | "textDocument/codeAction", None) => (wire::INVALID_PARAMS, "this document is not open".to_owned()),
            ("workspace/executeCommand", _) if params.get("command").text() == Some(runs::COMMAND) => {
                let given: Vec<&str> = params.get("arguments").list().iter().filter_map(|a| a.text()).collect();
                match given[..] {
                    [file, name, how] if runs::arguments_for(how).is_some() => return self.run_tests(id, file, name, runs::arguments_for(how).unwrap()),
                    _ => (wire::INVALID_PARAMS, format!("`{}` takes a file, the name of a test or nothing, and how: run, fuzz, orders, seeds or coverage", runs::COMMAND)),
                }
            }
            ("workspace/executeCommand", _) => (wire::INVALID_PARAMS, "there is no such command".to_owned()),
            ("initialize", _) => (wire::INVALID_REQUEST, "`initialize` comes only once".to_owned()),
            _ => (wire::METHOD_NOT_FOUND, format!("there is no request `{method}`")),
        };
        self.send(&wire::refuse(id, problem.0, &problem.1))
    }

    fn initialize(&mut self, params: &Json) -> Json {
        let can = |path: &str| params.get("capabilities").at(path) == &Json::Bool(true);
        self.can = Abilities {
            refresh_tokens: can("workspace.semanticTokens.refreshSupport"),
            watch_files: can("workspace.didChangeWatchedFiles.dynamicRegistration"),
            related: can("textDocument.publishDiagnostics.relatedInformation"),
            versioned: can("textDocument.publishDiagnostics.versionSupport"),
            snippets: can("textDocument.completion.completionItem.snippetSupport"),
        };
        let offered = params.at("capabilities.general.positionEncodings").list();
        if offered.iter().any(|e| e.text() == Some("utf-8")) {
            self.units = Units::Utf8;
        }
        let sync = Json::object([("openClose", true.into()), ("change", 2u32.into()), ("save", true.into())]);
        let tokens = Json::object([("legend", legend()), ("full", true.into()), ("range", true.into())]);
        let kinds = Json::object([("codeActionKinds", vec!["quickfix", "source.fixAll"].into())]);
        let capabilities = Json::object([
            ("positionEncoding", self.units_name().into()),
            ("textDocumentSync", sync),
            ("semanticTokensProvider", tokens),
            ("documentFormattingProvider", true.into()),
            ("documentRangeFormattingProvider", true.into()),
            ("codeActionProvider", kinds),
            ("hoverProvider", true.into()),
            ("definitionProvider", true.into()),
            ("referencesProvider", true.into()),
            ("documentHighlightProvider", true.into()),
            ("documentSymbolProvider", true.into()),
            ("codeLensProvider", Json::object([("resolveProvider", false.into())])),
            ("executeCommandProvider", Json::object([("commands", vec![runs::COMMAND].into())])),
            ("completionProvider", Json::object([("triggerCharacters", vec!["."].into())])),
        ]);
        let info = Json::object([("name", "dream".into()), ("version", env!("VERSION_OF_DREAM").into())]);
        Json::object([("capabilities", capabilities), ("serverInfo", info)])
    }
    fn units_name(&self) -> &'static str {
        if self.units == Units::Utf8 { "utf-8" } else { "utf-16" }
    }

    fn notification(&mut self, method: &str, params: &Json) -> io::Result<()> {
        let path = params.at("textDocument.uri").text().map(wire::path_of);
        match (method, path) {
            ("initialized", _) if self.can.watch_files => {
                let watchers = Json::object([("watchers", vec![Json::object([("globPattern", "**/*".into())])].into())]);
                let registration = Json::object([("id", "files".into()), ("method", "workspace/didChangeWatchedFiles".into()), ("registerOptions", watchers)]);
                self.ask("client/registerCapability", Json::object([("registrations", vec![registration].into())]))
            }
            ("textDocument/didOpen", Some(path)) => {
                let d = params.get("textDocument");
                let text: Text = d.get("text").text().unwrap_or("").into();
                self.count += 1;
                let home = space::home_of_document(&path);
                let program = self.program_of(&path, &text, home.as_deref());
                let uri = d.get("uri").text().unwrap_or("").to_owned();
                let document = Document { uri, path: path.clone(), version: d.get("version").clone(), text, revision: self.count, home, program, tokens: None };
                self.documents.insert(path.clone(), document);
                self.schedule_all_if_only_typed(&path);
                self.changed(&path, Duration::ZERO)
            }
            ("textDocument/didChange", Some(path)) => {
                let units = self.units;
                let Some(d) = self.documents.get(&path) else { return Ok(()) };
                let text = text::changed(&d.text, params.get("contentChanges").list(), units);
                let program = self.program_of(&path, &text, d.home.as_deref());
                self.count += 1;
                let Some(d) = self.documents.get_mut(&path) else { return Ok(()) };
                (d.text, d.version, d.revision) = (text.into(), params.at("textDocument.version").clone(), self.count);
                let before = std::mem::replace(&mut d.program, program.clone());
                if before != program {
                    self.left(&before)?;
                }
                self.overtaken(&path)?;
                self.changed(&path, PAUSE_WHILE_TYPING)
            }
            ("textDocument/didClose", Some(path)) => {
                let Some(d) = self.documents.remove(&path) else { return Ok(()) };
                for w in std::mem::take(&mut self.waiting) {
                    if w.path == path { self.send(&wire::refuse(&w.id, wire::CONTENT_MODIFIED, "the document was closed"))? } else { self.waiting.push(w) }
                }
                self.left(&d.program)?;
                self.schedule_others(&path, &d.program, Duration::ZERO);
                self.schedule_all_if_only_typed(&path);
                Ok(())
            }
            ("workspace/didChangeWatchedFiles", _) if !self.concerned(params.get("changes").list()) => Ok(()),
            ("textDocument/didSave", Some(_)) | ("workspace/didChangeWatchedFiles", _) => {
                self.strangers.clear();
                self.group_again()?;
                let programs: Vec<PathBuf> = self.programs.keys().cloned().collect();
                programs.iter().for_each(|p| self.schedule(p, PAUSE_WHILE_TYPING));
                Ok(())
            }
            ("$/cancelRequest", _) => self.cancel(params.get("id")),
            _ => Ok(()),
        }
    }

    fn concerned(&self, changes: &[Json]) -> bool {
        changes.is_empty() || changes.iter().filter_map(|c| c.get("uri").text()).any(|u| self.concerns(&wire::path_of(u)))
    }
    fn concerns(&self, changed: &Path) -> bool {
        let folder = changed.parent().unwrap_or(changed);
        let is_ours = changed.ends_with(dream_package::DESCRIPTION) || changed.extension().is_some_and(|e| e == "dream");
        is_ours || self.programs.values().any(|p| p.read.contains(changed) || p.read.contains(folder))
    }

    fn cancel(&mut self, id: &Json) -> io::Result<()> {
        let count = self.waiting.len() + self.jobs.len();
        self.waiting.retain(|w| w.id != *id);
        self.jobs.retain(|_, j| !matches!(&j.task, Task::Answer { id: i, .. } | Task::Tests { id: i, .. } if i == id));
        if self.waiting.len() + self.jobs.len() < count { self.send(&wire::refuse(id, wire::REQUEST_CANCELLED, "cancelled")) } else { Ok(()) }
    }

    fn revisions(&self) -> FxHashMap<PathBuf, u64> {
        self.documents.values().map(|d| (d.path.clone(), d.revision)).collect()
    }
    fn overtaken(&mut self, path: &Path) -> io::Result<()> {
        let is_late = |j: &Job| match &j.task {
            Task::Answer { kind, path: p, .. } => p == path && *kind != Kind::Completion,
            Task::Tokens { path: p, .. } => p == path,
            _ => false,
        };
        let late: Vec<u64> = self.jobs.iter().filter(|j| is_late(j.1)).map(|j| *j.0).collect();
        for job in late {
            if let Some(Task::Answer { id, .. }) = self.jobs.remove(&job).map(|mut j| std::mem::replace(&mut j.task, Task::Tokens { path: PathBuf::new(), revision: 0 })) {
                self.send(&wire::refuse(&id, wire::CONTENT_MODIFIED, "the document has changed"))?;
            }
        }
        for w in self.waiting.iter_mut().filter(|w| w.path == path && w.until.is_none()) {
            w.until = Some(Instant::now());
        }
        Ok(())
    }
    fn changed(&mut self, path: &Path, pause: Duration) -> io::Result<()> {
        let Some(program) = self.documents.get(path).map(|d| d.program.clone()) else { return Ok(()) };
        self.programs.entry(program.clone()).or_default();
        self.tested.remove(path);
        let now = Instant::now();
        let last = self.programs.get_mut(&program).and_then(|p| p.typed.replace(now));
        let pause = if last.is_some_and(|at| now - at < pause) { pause } else { Duration::ZERO };
        self.schedule(&program, pause);
        self.schedule_others(path, &program, pause);
        Ok(())
    }
    fn schedule_others(&mut self, path: &Path, than: &Path, pause: Duration) {
        let others: Vec<PathBuf> = self.programs.iter().filter(|p| p.0 != than && p.1.files.contains(path)).map(|p| p.0.clone()).collect();
        others.iter().for_each(|other| self.schedule(other, pause));
    }
    fn schedule_all_if_only_typed(&mut self, path: &Path) {
        if !path.is_file() {
            self.programs.keys().cloned().collect::<Vec<_>>().iter().for_each(|p| self.schedule(p, Duration::ZERO));
        }
    }
    fn saw_other_texts(&self, program: &Program) -> bool {
        program.files.iter().any(|f| self.documents.get(f).map(|d| d.revision) != program.revisions.get(f).copied())
    }
    fn program_of(&self, path: &Path, text: &str, home: Option<&Path>) -> PathBuf {
        let is_a_part = !self.strangers.contains(path) && (path.ends_with(MAIN) || !is_program(text) || path.parent().is_some_and(|d| !d.join(MAIN).is_file()));
        match home.filter(|_| is_a_part) {
            Some(home) => home.to_owned(),
            None => program_around(path, || text).unwrap_or_else(|| path.to_owned()),
        }
    }
    fn group_again(&mut self) -> io::Result<()> {
        for path in self.documents.keys().cloned().collect::<Vec<_>>() {
            let home = space::home_of_document(&path);
            let Some(program) = self.documents.get(&path).map(|d| self.program_of(&path, &d.text, home.as_deref())) else { continue };
            let Some(d) = self.documents.get_mut(&path) else { continue };
            d.home = home;
            let before = std::mem::replace(&mut d.program, program.clone());
            if before != program {
                self.left(&before)?;
                self.changed(&path, Duration::ZERO)?;
            }
        }
        Ok(())
    }
    fn note_strangers(&mut self, program: &Path) -> io::Result<()> {
        let Some(p) = self.programs.get(program).filter(|_| program.ends_with(dream_package::DESCRIPTION)) else { return Ok(()) };
        let strangers: Vec<PathBuf> = self.documents.values().filter(|d| d.home.as_deref() == Some(program) && !p.files.contains(&d.path)).map(|d| d.path.clone()).collect();
        let known: Vec<PathBuf> = self.strangers.iter().filter(|s| p.files.contains(*s)).cloned().collect();
        if known.is_empty() && strangers.iter().all(|s| self.strangers.contains(s)) {
            return Ok(());
        }
        known.iter().for_each(|k| _ = self.strangers.remove(k));
        self.strangers.extend(strangers);
        self.group_again()
    }
    fn schedule(&mut self, program: &Path, pause: Duration) {
        let Some(p) = self.programs.get_mut(program) else { return };
        p.due = Some(Instant::now() + pause);
        p.early = None;
        p.revisions.clear();
        if let Some(job) = p.job.take() {
            self.jobs.remove(&job);
        }
    }
    fn left(&mut self, program: &Path) -> io::Result<()> {
        if self.documents.values().any(|d| d.program == program) {
            self.schedule(program, Duration::ZERO);
            return Ok(());
        }
        let Some(p) = self.programs.remove(program) else { return Ok(()) };
        if let Some(job) = p.job {
            self.jobs.remove(&job);
        }
        self.publish(p.files)
    }

    fn run_tests(&mut self, id: &Json, file: &str, name: &str, how: &[&str]) -> io::Result<()> {
        let path = PathBuf::from(file);
        self.jobs.retain(|_, j| !matches!(&j.task, Task::Tests { path: p, .. } if *p == path));
        let mut given: Vec<&str> = vec!["test", "--json"];
        given.extend(how);
        given.extend([file].into_iter().chain((!name.is_empty()).then_some(name)));
        let revision = self.documents.get(&path).map(|d| d.revision);
        self.start_with(&given, Task::Tests { id: id.clone(), path, revision, lines: vec![] }, Json::Null)
    }
    fn start(&mut self, task: Task, input: Json) -> io::Result<()> {
        self.start_with(&[WORKER], task, input)
    }
    fn start_with(&mut self, given: &[&str], task: Task, input: Json) -> io::Result<()> {
        let exists = self.compiler.exists();
        let compiler = if exists { self.compiler.clone() } else { dream_base::system::own_executable()? };
        let mut command = Command::new(&compiler);
        command.args(given).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        self.count += 1;
        let job = self.count;
        let mut child = match with_the_room_of_helpers(|| command.spawn()) {
            Ok(child) => child,
            Err(e) => return self.log(&format!("cannot start {}: {e}", self.compiler.display())),
        };
        let (mut to, from, mut problems) = (child.stdin.take().unwrap(), child.stdout.take().unwrap(), child.stderr.take().unwrap());
        let events = self.events.clone();
        let talk = move || {
            let _ = to.write_all(input.to_string().as_bytes());
            drop((to, input));
            for line in io::BufReader::new(from).lines().map_while(Result::ok) {
                let _ = events.send(Event::Line(job, line));
            }
            let mut text = vec![];
            let _ = problems.read_to_end(&mut text);
            let _ = events.send(Event::Ended(job, String::from_utf8_lossy(&text).trim().to_owned()));
        };
        beside_or_here(move || on_a_heap_that_stays(talk));
        if let Task::Analyze { program, .. } = &task
            && let Some(p) = self.programs.get_mut(program)
        {
            (p.job, p.due) = (Some(job), None);
        }
        self.jobs.insert(job, Job { child: Some(child), task, lasts: false });
        Ok(())
    }
    fn start_what_is_due(&mut self) -> io::Result<()> {
        let now = Instant::now();
        let due: Vec<PathBuf> = self.programs.iter().filter(|p| p.1.due.is_some_and(|at| at <= now)).map(|p| p.0.clone()).collect();
        for program in due {
            let (mine, others): (Vec<&Document>, Vec<&Document>) = self.documents.values().partition(|d| d.program == program);
            let revisions = self.revisions();
            let list = |ds: Vec<&Document>| Json::List(ds.into_iter().map(shown).collect());
            let input = Json::object([("task", "analyze".into()), ("units", self.units_name().into()), ("program", (*program.to_string_lossy()).into()), ("documents", list(mine)), ("others", list(others))]);
            self.start(Task::Analyze { program, revisions, tokens_of: None }, input)?;
        }
        let early: Vec<PathBuf> = self.programs.iter().filter(|p| p.1.early.as_ref().is_some_and(|e| e.at <= now)).map(|p| p.0.clone()).collect();
        for program in early {
            self.report_early(&program)?;
        }
        for i in 0..self.waiting.len() {
            if self.waiting[i].until.is_some_and(|at| at <= now) {
                self.waiting[i].until = None;
                let path = self.waiting[i].path.clone();
                self.guess_tokens(&path)?;
            }
        }
        Ok(())
    }
    fn report_early(&mut self, program: &Path) -> io::Result<()> {
        let Some(early) = self.programs.get_mut(program).and_then(|p| p.early.take()) else { return Ok(()) };
        self.reported(program, early.revisions, &early.found)
    }
    fn guess_tokens(&mut self, path: &Path) -> io::Result<()> {
        let Some(d) = self.documents.get(path) else { return Ok(()) };
        let input = Json::object([("task", "tokens".into()), ("units", self.units_name().into()), ("documents", vec![shown(d)].into())]);
        self.start(Task::Tokens { path: path.to_owned(), revision: d.revision }, input)
    }

    fn line(&mut self, job: u64, line: String) -> io::Result<()> {
        let Some(j) = self.jobs.get_mut(&job) else { return Ok(()) };
        match &mut j.task {
            Task::Answer { answer, .. } => *answer = Some(line),
            Task::Tests { lines, .. } => lines.push(line),
            Task::Tokens { path, revision } => {
                let (path, revision) = (path.clone(), *revision);
                if self.documents.get(&path).is_some_and(|d| d.revision == revision) {
                    self.send_tokens(&path, &line)?;
                }
            }
            Task::Analyze { revisions, tokens_of, program } => {
                if let Some(path) = tokens_of.take() {
                    let revision = revisions.get(&path).copied().unwrap_or(0);
                    return self.colored(&path, revision, line);
                }
                let found = Json::parse(&line).unwrap_or_default();
                if let Some(path) = found.get("tokens").text() {
                    *tokens_of = Some(path.into());
                    return Ok(());
                }
                let (program, revisions) = (program.clone(), revisions.clone());
                let Some(p) = self.programs.get_mut(&program) else { return Ok(()) };
                p.early = None;
                if found.get("lasts") == &Json::Bool(true) {
                    j.lasts = true;
                    return Ok(());
                }
                if found.get("apart") == &Json::Bool(true) {
                    return self.group_again();
                }
                if found.get("done") == &Json::Bool(true) {
                    return self.reported(&program, revisions, &found);
                }
                p.early = Some(Early { at: Instant::now() + WAIT_FOR_PROOFS, revisions, found });
            }
        }
        Ok(())
    }
    fn colored(&mut self, path: &Path, revision: u64, tokens: String) -> io::Result<()> {
        let Some(d) = self.documents.get_mut(path).filter(|d| d.revision == revision) else { return Ok(()) };
        let old = d.tokens.replace((revision, tokens));
        let same_text = old.as_ref().is_some_and(|o| o.0 == revision);
        let other_colors = same_text && old.map(|o| o.1) != d.tokens.as_ref().map(|t| t.1.clone());
        self.answer_tokens()?;
        if other_colors && self.can.refresh_tokens { self.ask("workspace/semanticTokens/refresh", Json::Null) } else { Ok(()) }
    }
    fn answer_tokens(&mut self) -> io::Result<()> {
        let ready = |s: &Self, w: &Waiting| s.documents.get(&w.path).is_some_and(|d| d.tokens.as_ref().is_some_and(|t| t.0 == d.revision));
        let paths: Vec<PathBuf> = self.waiting.iter().filter(|w| ready(self, w)).map(|w| w.path.clone()).collect();
        for path in paths {
            let Some(tokens) = self.documents.get(&path).and_then(|d| d.tokens.as_ref()).map(|t| t.1.clone()) else { continue };
            self.send_tokens(&path, &tokens)?;
        }
        Ok(())
    }
    fn send_tokens(&mut self, path: &Path, tokens: &str) -> io::Result<()> {
        for w in std::mem::take(&mut self.waiting) {
            if w.path != path {
                self.waiting.push(w);
                continue;
            }
            let clipped = w.range.map(|r| clip(tokens, r));
            self.send(&wire::reply(&w.id, &format!("{{\"data\":{}}}", clipped.as_deref().unwrap_or(tokens))))?;
        }
        Ok(())
    }

    fn reported(&mut self, program: &Path, revisions: FxHashMap<PathBuf, u64>, found: &Json) -> io::Result<()> {
        let Some(p) = self.programs.get_mut(program) else { return Ok(()) };
        let files: FxHashSet<PathBuf> = found.get("files").list().iter().filter_map(|f| Some(f.text()?.into())).collect();
        let new = found.get("diagnostics").list().to_vec();
        p.read = found.get("read").list().iter().filter_map(|f| Some(f.text()?.into())).collect();
        let touched = p.files.union(&files).cloned().collect();
        (p.found, p.files, p.revisions) = (new, files, revisions);
        self.publish(touched)?;
        if self.programs.get(program).is_some_and(|p| self.saw_other_texts(p)) {
            self.schedule(program, Duration::ZERO);
        }
        self.note_strangers(program)
    }
    fn failed(&mut self, program: &Path, reason: &str) -> io::Result<()> {
        let Some(p) = self.programs.get_mut(program) else { return Ok(()) };
        let start = text::range_json(((0, 0), (0, 0)));
        p.found = vec![Json::object([("path", (*program.to_string_lossy()).into()), ("range", start), ("severity", 1u32.into()), ("code", Json::Null), ("message", reason.into())])];
        p.files.insert(program.to_owned());
        let files = p.files.clone();
        self.publish(files)
    }
    fn publish(&mut self, paths: FxHashSet<PathBuf>) -> io::Result<()> {
        for path in paths {
            let Some(uri) = self.uri(&path) else { continue };
            let mut found: Vec<Json> = vec![];
            for d in self.programs.values().flat_map(|p| &p.found).chain(self.tested.values().flatten()).filter(|d| d.get("path").text().is_some_and(|p| Path::new(p) == path)) {
                let shown = self.diagnostic(d);
                if !found.contains(&shown) {
                    found.push(shown);
                }
            }
            let mut params = Json::object([("uri", uri.into()), ("diagnostics", found.into())]);
            let list = params.get("diagnostics").to_string();
            let version = self.documents.get(&path).map(|d| d.version.clone());
            let before = self.published.insert(path, list.clone());
            if version.is_none() && before.as_deref().unwrap_or("[]") == list {
                continue;
            }
            if let (Json::Object(fields), Some(version), true) = (&mut params, version, self.can.versioned) {
                fields.push(("version".into(), version));
            }
            self.notify("textDocument/publishDiagnostics", params)?;
        }
        Ok(())
    }
    fn uri(&self, path: &Path) -> Option<String> {
        self.documents.get(path).map(|d| d.uri.clone()).or_else(|| path.is_absolute().then(|| wire::uri_of(path)))
    }
    fn diagnostic(&self, d: &Json) -> Json {
        let mut message = d.get("message").text().unwrap_or("").to_owned();
        let mut related = vec![];
        for r in d.get("related").list() {
            let (path, text) = (Path::new(r.get("path").text().unwrap_or("")), r.get("message").clone());
            match self.uri(path).filter(|_| self.can.related) {
                Some(uri) => related.push(Json::object([("location", Json::object([("uri", uri.into()), ("range", r.get("range").clone())])), ("message", text)])),
                None => {
                    let line = r.at("range.start.line").index().unwrap_or(0) + 1;
                    message += &format!("\nline {line}: {}", text.text().unwrap_or(""));
                }
            }
        }
        let mut fields = vec![("range", d.get("range").clone()), ("severity", d.get("severity").clone()), ("source", "dream".into()), ("message", message.into())];
        if !d.get("code").is_null() {
            fields.push(("code", d.get("code").clone()));
        }
        if !d.get("tags").is_null() {
            fields.push(("tags", d.get("tags").clone()));
        }
        if !related.is_empty() {
            fields.push(("relatedInformation", related.into()));
        }
        Json::Object(fields.into_iter().map(|(n, x)| (n.to_owned(), x)).collect())
    }
    fn with_uris(&self, kind: Kind, found: &str) -> String {
        if matches!(kind, Kind::Hover | Kind::Completion | Kind::Outline | Kind::Lenses) {
            return found.to_owned();
        }
        let found = Json::parse(found).unwrap_or_default();
        let place = |f: &Json| {
            let range = ("range", f.get("range").clone());
            if kind == Kind::Highlight {
                return Some(Json::object([range]));
            }
            let uri = self.uri(Path::new(f.get("path").text()?))?;
            Some(Json::object([("uri", uri.into()), range]))
        };
        Json::List(found.list().iter().filter_map(place).collect()).to_string()
    }
    fn log(&mut self, message: &str) -> io::Result<()> {
        self.notify("window/logMessage", Json::object([("type", 2u32.into()), ("message", message.into())]))
    }

    fn ended(&mut self, job: u64, problems: &str) -> io::Result<()> {
        let Some(mut j) = self.jobs.remove(&job) else { return Ok(()) };
        let status = j.child.take().and_then(|mut c| c.wait().ok());
        let worked = status.is_some_and(|s| s.success());
        if !worked && !matches!(j.task, Task::Tests { .. }) {
            let reason = if problems.is_empty() { "the compiler stopped working on this document" } else { problems };
            self.log(reason)?;
        }
        if worked && !problems.is_empty() && matches!(j.task, Task::Answer { kind: Kind::Format, .. }) {
            self.log(problems)?;
        }
        match &mut j.task {
            Task::Answer { id, kind, path, revision, others, answer } => {
                let is_now = |path: &PathBuf, revision: &u64| self.documents.get(path).is_some_and(|d| d.revision == *revision);
                let current = *kind == Kind::Completion || is_now(path, revision) && others.iter().all(|(path, revision)| is_now(path, revision));
                let reply = match answer.take() {
                    _ if !current => wire::refuse(id, wire::CONTENT_MODIFIED, "the document has changed"),
                    Some(edits) if worked && *kind == Kind::Format => wire::reply(id, &edits),
                    Some(found) if worked => wire::reply(id, &self.with_uris(*kind, &found)),
                    _ if *kind != Kind::Format => wire::reply(id, "null"),
                    _ => wire::refuse(id, wire::REQUEST_FAILED, if problems.is_empty() { "this document cannot be formatted" } else { problems }),
                };
                self.send(&reply)
            }
            Task::Tests { id, path, revision, lines } => {
                let results = runs::results(path, lines, problems);
                let answer = Json::object([("passed", results.worked.into()), ("said", results.said[..].into()), ("results", results.all.into())]);
                self.send(&wire::reply(id, &answer.to_string()))?;
                let kind = if results.worked { 3u32 } else { 1 };
                self.notify("window/showMessage", Json::object([("type", kind.into()), ("message", results.said.into())]))?;
                if self.documents.get(path).map(|d| d.revision) != *revision {
                    return Ok(());
                }
                let is_in = |found: &[Json]| found.iter().filter_map(|d| d.get("path").text()).map(PathBuf::from).collect::<Vec<_>>();
                let mut touched: FxHashSet<PathBuf> = is_in(&results.found).into_iter().collect();
                let before = self.tested.insert(path.clone(), results.found);
                touched.extend(before.iter().flat_map(|b| is_in(b)));
                self.publish(touched)
            }
            Task::Analyze { program, .. } => {
                if let Some(p) = self.programs.get_mut(&*program).filter(|p| p.job == Some(job)) {
                    p.job = None;
                }
                let program = program.clone();
                self.report_early(&program)?;
                if !problems.is_empty() && status.is_some_and(|s| s.code() == Some(crate::EXIT_FAILURE.into())) {
                    self.failed(&program, problems)?;
                }
                let paths: Vec<PathBuf> = self.waiting.iter().map(|w| w.path.clone()).filter(|p| self.documents.get(p).is_some_and(|d| d.program == program)).collect();
                for path in paths.into_iter().filter(|_| !worked).collect::<FxHashSet<_>>() {
                    self.guess_tokens(&path)?;
                }
                Ok(())
            }
            Task::Tokens { path, .. } if !worked => {
                let path = path.clone();
                self.send_tokens(&path, "[]")
            }
            Task::Tokens { .. } => Ok(()),
        }
    }
}

fn shown(d: &Document) -> Json {
    Json::object([("path", (*d.path.to_string_lossy()).into()), ("text", (*d.text).into())])
}
