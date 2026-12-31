use dream_base::located::Located;
use crate::cli::{Color, Style};
use dream_base::packages::Member;
use dream_base::unread::NotChecked;
use dream_base::{Diag, FxHashSet, SourceMap, Span, StableHasher, render};
use std::collections::BTreeSet;
use std::io::{IsTerminal, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{LazyLock, Mutex, TryLockError};

const MOST_SHOWN: usize = 100;
const MOST_SHOWN_BRIEFLY: usize = 25;
const MOST_PLACES: usize = 40;
const LEAK: &str = "W0526";
pub const INTERNAL: &str = "E0999";

#[derive(Default)]
struct State {
    style: Style,
    color: bool,
    hidden: usize,
    fixable: usize,
    errors: usize,
    warnings: usize,
    first_error: Option<&'static str>,
    internal: bool,
    shown: String,
    left: NotChecked,
    std: Option<PathBuf>,
    std_is_used: bool,
    std_fails: bool,
    of_others: BTreeSet<String>,
}

#[derive(Clone, Default, PartialEq, Debug)]
pub struct Shown {
    pub failed: bool,
    pub text: String,
}

struct Held {
    diags: Vec<Diag>,
    sources: SourceMap,
}
static HELD: Mutex<Vec<Option<Held>>> = Mutex::new(vec![]);

pub fn hold(mut diags: Vec<Diag>, sources: &SourceMap) -> bool {
    diags.retain(|d| d.is_shown(sources));
    let failed = diags.iter().any(Diag::is_error);
    if !diags.is_empty() {
        let mut all = held();
        if all.is_empty() {
            all.push(None);
        }
        let last = all.last_mut().expect("there is one now");
        last.get_or_insert_with(|| Held { diags: vec![], sources: sources.clone() }).diags.extend(diags.into_iter().map(|d| plain(d.explained(sources), sources)));
    }
    failed
}

pub fn plain(d: Diag, sources: &SourceMap) -> Diag {
    if sources.packages.has_programs() { d.reworded(|t| sources.packages.plain(t).into_owned()) } else { d }
}

fn held() -> std::sync::MutexGuard<'static, Vec<Option<Held>>> {
    HELD.lock().unwrap_or_else(|e| e.into_inner())
}

pub fn separate() {
    let mut all = held();
    if all.last().is_some_and(Option::is_some) {
        all.push(None);
    }
}

pub fn held_so_far() -> Vec<Diag> {
    held().iter().flatten().flat_map(|h| h.diags.iter().cloned()).collect()
}

pub fn take_held() -> Option<(Vec<Diag>, SourceMap)> {
    let all = std::mem::take(&mut *held());
    all.into_iter().flatten().reduce(|mut all, more| {
        all.diags.extend(more.diags);
        all
    }).map(|h| (h.diags, h.sources))
}

pub fn release() -> bool {
    let all = std::mem::take(&mut *held());
    let mut text = String::new();
    let mut failed = false;
    for Held { diags, sources } in all.into_iter().flatten() {
        failed |= describe(&diags, &sources, &mut text);
    }
    if !text.is_empty() {
        write(&text);
    }
    failed
}

const FRESH: State = State { style: Style::Text, color: false, hidden: 0, fixable: 0, errors: 0, warnings: 0, first_error: None, internal: false, std: None, std_is_used: false, std_fails: false, shown: String::new(), of_others: BTreeSet::new(), left: NotChecked { items: 0, files: 0 } };
static STATE: Mutex<State> = Mutex::new(FRESH);
static STATE_OF_A_CRASH: Mutex<State> = Mutex::new(FRESH);
const TRIES_OF_A_CRASH: u32 = 100;

fn state() -> std::sync::MutexGuard<'static, State> {
    if std::thread::panicking() {
        for _ in 0..TRIES_OF_A_CRASH {
            match STATE.try_lock() {
                Ok(s) => return s,
                Err(TryLockError::Poisoned(e)) => return e.into_inner(),
                Err(TryLockError::WouldBlock) => std::thread::sleep(std::time::Duration::from_millis(1)),
            }
        }
        return STATE_OF_A_CRASH.lock().unwrap_or_else(|e| e.into_inner());
    }
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

pub fn configure(style: Option<Style>, color: Color) {
    let asked = || std::env::var("DREAM_DIAGNOSTICS").ok().and_then(|name| Style::named(&name));
    let style = style.or_else(asked).unwrap_or(if std::io::stderr().is_terminal() { Style::Text } else { Style::Brief });
    let mut s = state();
    s.style = style;
    s.color = color.wanted(std::io::stderr().is_terminal()) && style != Style::Json;
}

pub const ALREADY_TOLD: &str = "DREAM_ALREADY_TOLD";
static TOLD: Mutex<Vec<u64>> = Mutex::new(vec![]);

pub fn told_so_far() -> String {
    TOLD.lock().unwrap_or_else(|e| e.into_inner()).iter().map(|h| format!("{h:x} ")).collect()
}

fn was_told_before(text: &str) -> bool {
    static BEFORE: LazyLock<Vec<u64>> = LazyLock::new(|| std::env::var(ALREADY_TOLD).map_or(vec![], |all| all.split(' ').filter_map(|h| u64::from_str_radix(h, 16).ok()).collect()));
    let own = StableHasher::default().str(text).finish().0;
    TOLD.lock().unwrap_or_else(|e| e.into_inner()).push(own);
    BEFORE.contains(&own)
}

fn write(text: &str) {
    if !text.is_empty() && !was_told_before(text) {
        crate::progress::tell(text);
    }
}

pub fn failure(message: &str) {
    let s = state();
    if s.style == Style::Json {
        return write(&(render::json_message("error", message) + "\n"));
    }
    let (red, off) = if s.color { ("\x1b[1;31m", "\x1b[0m") } else { ("", "") };
    write(&format!("{red}error{off}: {message}\n"));
}

pub fn warning(message: &str) {
    let s = state();
    if s.style == Style::Json {
        return write(&(render::json_message("warning", message) + "\n"));
    }
    let (yellow, off) = if s.color { ("\x1b[1;33m", "\x1b[0m") } else { ("", "") };
    write(&format!("{yellow}warning{off}: {message}\n"));
}

pub fn warn(message: &str) {
    write(&if state().style == Style::Json { render::json_message("warning", message) + "\n" } else { format!("warning: {message}\n") });
}

pub fn remark(message: &str) {
    write(&if state().style == Style::Json { render::json_message("note", message) + "\n" } else { format!("note: {message}\n") });
}

pub fn arrange(diags: &[Diag], sources: &SourceMap) -> Vec<Diag> {
    let mut diags: Vec<Diag> = diags.iter().cloned().map(Diag::without_marks).collect();
    let file_of_std = |d: &Diag| sources.file_of(d.span.lo).map(|f| sources.file(f)).filter(|f| f.module == "std" || f.module.starts_with("std.")).map(|f| f.path.clone());
    diags.sort_by_cached_key(|d| (file_of_std(d), d.span, d.severity, d.code, d.msg.clone()));
    diags.dedup_by(|a, b| (a.span, a.code, &a.msg) == (b.span, b.code, &b.msg));
    let unknown: Vec<Span> = diags.iter().filter(|d| matches!(d.code, "E0111" | "E0112")).map(|d| d.span).collect();
    let is_told = |d: &Diag| d.code == "E0310" && d.msg.ends_with("is not available at compile time") && d.labels.iter().any(|(at, _)| unknown.iter().any(|u| at.lo <= u.lo && u.hi <= at.hi));
    diags.retain(|d| !is_told(d));
    diags
}

pub fn report(diags: &[Diag], sources: &SourceMap) -> bool {
    let mut text = String::new();
    let failed = describe(diags, sources, &mut text);
    if !text.is_empty() {
        write(&text);
    }
    failed
}

fn fetched(d: &Diag, sources: &SourceMap) -> Option<String> {
    let Member { name, version, from, files, .. } = sources.packages.member_of(sources.module_at(d.span.lo)).filter(|m| d.is_error() && !m.is_vouched_for)?;
    let folder = files.kept()?.path("");
    Some(format!("{name} {version} is somebody else's, fetched from {from}, so `dream fix` leaves it alone: `dream update` takes a newer version if there is one; to repair it yourself, copy {} to a folder of yours, write `{name} = {{ path = \"FOLDER\" }}` below `[dependencies]` in `dream.toml`, and `dream fix` works on it", folder.display()))
}

fn describe(diags: &[Diag], sources: &SourceMap, text: &mut String) -> bool {
    if diags.is_empty() {
        return false;
    }
    let sources = &*sources.with_whole_texts();
    let mut diags = arrange(diags, sources);
    diags.sort_by_key(|d| d.code != LEAK);
    let mut s = state();
    for d in &mut diags {
        if let Some(told) = fetched(d, sources) {
            d.fix.clear();
            if s.style == Style::Json { d.notes.push(told) } else { _ = s.of_others.insert(told) }
        }
    }
    let mut out = String::new();
    let most = match s.style {
        Style::Brief => MOST_SHOWN_BRIEFLY,
        Style::Text => MOST_SHOWN,
        Style::Json => usize::MAX,
    };
    let mut told = FxHashSet::default();
    let repeats: Vec<bool> = diags.iter().map(|d| s.style == Style::Brief && !told.insert((d.code, &d.msg, &d.notes))).collect();
    let mut blocks = [s.errors + s.warnings, s.errors];
    let failed = s.style == Style::Brief && diags.iter().any(|d| d.is_error());
    for (i, d) in diags.iter().enumerate() {
        if d.is_error() {
            s.errors += 1;
            s.first_error.get_or_insert(d.code);
            s.internal |= d.code == INTERNAL;
            s.std_fails |= s.std_is_used && sources.loc(d.span.lo).is_some_and(|l| Path::new(&*l.file.path).located().canonicalize().is_ok_and(|p| s.std.as_ref().is_some_and(|std| p.starts_with(std))));
        } else {
            s.warnings += 1;
        }
        if failed && !d.is_error() {
            continue;
        }
        s.fixable += !d.fix.is_empty() as usize;
        if repeats[i] {
            continue;
        }
        if d.code != LEAK && blocks[d.is_error() as usize] >= most {
            s.hidden += 1;
            continue;
        }
        blocks[0] += 1;
        blocks[1] += d.is_error() as usize;
        match s.style {
            Style::Json => out += &d.json(sources),
            Style::Text => out += &d.render(sources, s.color),
            Style::Brief => {
                out += &d.brief(sources);
                let mut alike = diags[i + 1..].iter().filter(|e| (d.code, &d.msg, &d.notes) == (e.code, &e.msg, &e.notes));
                let mut named = sources.loc(d.span.lo).map(|l| &l.file.path);
                let place = |e: &Diag| {
                    let l = sources.loc(e.span.lo)?;
                    let is_named = named.replace(&l.file.path) == Some(&l.file.path);
                    Some(if is_named { format!("{}:{}", l.line, l.col) } else { format!("{}:{}:{}", l.file.path.display(), l.line, l.col) })
                };
                let others: Vec<String> = alike.by_ref().filter_map(place).take(if d.code == LEAK { usize::MAX } else { MOST_PLACES }).collect();
                if !others.is_empty() {
                    let more = alike.count();
                    let rest = if more > 0 { format!(" and {more} more places") } else { String::new() };
                    out += &format!("  also at {}{rest}\n", others.join(", "));
                }
                continue;
            }
        }
        out.push('\n');
    }
    text.push_str(&out);
    s.shown += &out;
    diags.iter().any(|d| d.is_error())
}

pub fn is_for_programs() -> bool {
    state().style == Style::Json
}

pub fn style() -> u64 {
    let s = state();
    s.style as u64 | (s.color as u64) << 2
}

pub fn is_holding() -> bool {
    held().iter().any(Option::is_some)
}

pub fn shown(failed: bool) -> Shown {
    let s = state();
    Shown { failed, text: format!("{}{}", s.shown, summary(&s, "")) }
}

pub fn shown_with(left: NotChecked, failed: bool) -> Shown {
    let told = std::mem::replace(&mut state().left, left);
    let shown = shown(failed);
    state().left = told;
    shown
}

pub fn show_again(shown: &Shown) {
    write(&shown.text);
}

fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

pub fn count_anew() {
    let s = &mut *state();
    (s.hidden, s.fixable, s.errors, s.warnings) = (0, 0, 0, 0);
    s.shown.clear();
    s.of_others.clear();
}

pub fn summarize() {
    let s = state();
    let took = crate::progress::time_it_took().filter(|_| s.errors > 0).map_or(String::new(), |t| format!(" in {t}"));
    write(&summary(&s, &took));
}

pub fn left_unchecked(left: NotChecked) {
    state().left = left;
}

fn told_of_the_rest(s: &State) -> String {
    let NotChecked { items, files } = s.left;
    if items == 0 || s.errors > 0 {
        return String::new();
    }
    let are = if items == 1 { "is not reached from `main` and was" } else { "are not reached from `main` and were" };
    let told = format!("{} in {} {are} not checked: `dream check` looks at all of them", count(items as usize, "item"), count(files as usize, "file"));
    if s.style == Style::Json { render::json_message("note", &told) + "\n" } else { format!("note: {told}\n") }
}

fn summary(s: &State, took: &str) -> String {
    let total = s.errors + s.warnings;
    let rest = told_of_the_rest(s);
    if s.style == Style::Json || total == 0 {
        return rest;
    }
    let hidden = match s.hidden {
        0 => String::new(),
        n if s.style == Style::Brief => format!("... and {n} more\n"),
        n => format!("... and {n} more\n\n"),
    };
    let counts = match (s.errors, s.warnings) {
        (0, w) => count(w, "warning"),
        (e, 0) => count(e, "error"),
        (e, w) => format!("{}, {}", count(e, "error"), count(w, "warning")),
    };
    let fixes = if s.fixable == 0 || s.style == Style::Text { String::new() } else { format!("; `dream fix` repairs {}", s.fixable) };
    let more = s.first_error.map_or(String::new(), |code| format!("; `dream explain {code}` tells more"));
    let std = if s.std_fails || s.internal { other_std(s) } else { None }.map_or(String::new(), |told| format!("note: {told}\n"));
    let others: String = s.of_others.iter().map(|told| format!("note: {told}\n")).collect();
    format!("{hidden}{counts}{took}{fixes}{more}\n{others}{std}{rest}")
}

pub fn std_is_at(directory: &Path, is_used: bool) {
    let mut s = state();
    (s.std, s.std_is_used) = (Some(directory.to_owned()), is_used);
}

fn other_std(s: &State) -> Option<String> {
    let std = s.std.as_ref().filter(|d| crate::modules::is_other_std(d))?;
    Some(format!("the standard library in {} is not the one this compiler was built with; a compiler and its library belong together: build the compiler again, or leave `DREAM_STD` out", std.display()))
}

pub fn why_nothing_is_written(panic: &str) -> Option<std::io::Error> {
    let why = panic.strip_prefix("failed printing to std")?;
    let code = why.rsplit_once("(os error ")?.1.strip_suffix(')')?;
    Some(std::io::Error::from_raw_os_error(code.parse().ok()?))
}

pub fn print_text(text: &str) -> ExitCode {
    let mut out = std::io::stdout();
    match out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
        Err(why) if why.kind() != std::io::ErrorKind::BrokenPipe => {
            failure(&format!("the output cannot be written: {why}"));
            ExitCode::from(crate::EXIT_FAILURE)
        }
        _ => ExitCode::SUCCESS,
    }
}

pub fn whose_mistake() -> String {
    other_std(&state()).unwrap_or("this is a bug in the compiler, not in your program".into())
}

pub fn internal_error(what: &str) {
    failure(&format!("internal compiler error: {what}\n\n{}", whose_mistake()));
}

pub fn crashed(what: &str) {
    let found_errors = release() || state().errors > 0;
    let rest = if found_errors { "; it may come only with the errors shown here, so put those right first" } else { "" };
    internal_error(&format!("{what}{rest}"));
    if found_errors {
        summarize();
    }
}

pub fn found_internal_error() -> bool {
    state().internal
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::Span;

    #[test]
    fn errors_have_one_order_whenever_std_was_loaded() {
        const FILES: [(&str, &str); 4] = [("std/a.dream", "std.a"), ("std/z.dream", "std.z"), ("main.dream", "main"), ("other.dream", "other")];
        let told = |order: [usize; 4]| {
            let mut sources = SourceMap::default();
            let mut diags = vec![];
            for i in order {
                let file = sources.add(FILES[i].0, FILES[i].1, "let a = 1\n");
                let base = sources.file(file).base;
                diags.extend([4, 0].map(|at| Diag::error("E0900", Span::new(base + at, base + at + 1), "refused")));
            }
            let place = |d: &Diag| sources.loc(d.span.lo).map(|l| format!("{}:{}", l.file.path.display(), l.col)).unwrap();
            arrange(&diags, &sources).iter().map(place).collect::<Vec<_>>()
        };
        let first = told([0, 1, 2, 3]);
        assert_eq!(first, ["main.dream:1", "main.dream:5", "other.dream:1", "other.dream:5", "std/a.dream:1", "std/a.dream:5", "std/z.dream:1", "std/z.dream:5"]);
        assert_eq!(told([2, 3, 1, 0]), first);
        assert_eq!(told([1, 2, 0, 3]), first);
    }

    #[test]
    fn a_crash_while_an_error_is_written_is_told() {
        struct Told(std::sync::mpsc::Sender<bool>);
        impl Drop for Told {
            fn drop(&mut self) {
                let _ = self.0.send(state().internal);
            }
        }
        let (told, answer) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _held = state();
            let _told = Told(told);
            panic!("while an error is written");
        });
        assert_eq!(answer.recv_timeout(std::time::Duration::from_secs(600)), Ok(false));
    }

    #[test]
    fn errors_are_shown_behind_more_warnings_than_are_shown() {
        let mut sources = SourceMap::default();
        let file = sources.add("main.dream", "main", "let a = 1\n".repeat(2 * MOST_SHOWN));
        let base = sources.file(file).base;
        let at = |k: usize| Span::new(base + 10 * k as u32, base + 10 * k as u32 + 1);
        let warnings: Vec<Diag> = (0..MOST_SHOWN + 1).map(|k| Diag::warning("W0520", at(k), format!("warning {k}"))).collect();
        let (mut before, mut after) = (String::new(), String::new());
        assert!(!describe(&warnings, &sources, &mut before));
        assert!(describe(&[Diag::error("E0911", at(MOST_SHOWN + 5), "refused")], &sources, &mut after));
        assert!(before.contains("warning 1") && !before.contains(&format!("warning {MOST_SHOWN}")));
        assert!(after.contains("refused"), "{after}");
        count_anew();
        let leaks = (MOST_SHOWN..2 * MOST_SHOWN).map(|k| Diag::warning(LEAK, at(k), format!("kept {k}")));
        let mut told = String::new();
        describe(&warnings.into_iter().chain(leaks).collect::<Vec<_>>(), &sources, &mut told);
        assert!((MOST_SHOWN..2 * MOST_SHOWN).all(|k| told.contains(&format!("kept {k}"))), "{told}");
        assert!(told.find("kept").unwrap() < told.find("warning 1").unwrap_or(usize::MAX), "{told}");
        count_anew();
    }
}
