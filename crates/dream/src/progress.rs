use crate::cli::{Command, Engine, Options, Progress};
use crate::diagnostics;
use crate::driver::now;
use dream_base::progress::{self, Look, Mode, Told};
use dream_obj::Target;
use std::io::IsTerminal as _;
use std::path::Path;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

pub use dream_base::progress::{duration, stop, tell};

const BEGAN: &str = "DREAM_BEGAN";
const HAS_A_LINE: &str = "+";
const WORTH_A_WORD: Duration = Duration::from_millis(500);

static START: OnceLock<Duration> = OnceLock::new();
static ALL_WAS_KNOWN: AtomicBool = AtomicBool::new(false);

fn wanted(o: &Options) -> Mode {
    let is_shown = matches!(o.command, Command::Build | Command::Run | Command::Check | Command::Test | Command::Bench | Command::Fix);
    let is_read = diagnostics::is_for_programs() || !o.emit.is_empty() || crate::driver::refresh_asked().1.is_some();
    match o.progress {
        _ if !is_shown || is_read => Mode::Off,
        Progress::Never => Mode::Off,
        Progress::Plain => Mode::Plain,
        Progress::Always => Mode::Line,
        Progress::Auto if !std::io::stderr().is_terminal() => Mode::Off,
        Progress::Auto if std::env::var_os("TERM").is_some_and(|t| t == "dumb") => Mode::LastLine,
        Progress::Auto => Mode::Line,
    }
}

pub fn begin(o: &Options) {
    let before = std::env::var(BEGAN).ok();
    if before.is_some() {
        unsafe { std::env::remove_var(BEGAN) };
    }
    let mode = wanted(o);
    if mode == Mode::Off {
        return;
    }
    let before = before.unwrap_or_default();
    let has_a_line = before.ends_with(HAS_A_LINE);
    let began = before.trim_end_matches(HAS_A_LINE).parse().ok().map(Duration::from_nanos).filter(|b| *b <= now());
    let began = *START.get_or_init(|| began.unwrap_or_else(now));
    progress::begin(Look { mode, color: o.color.wanted(std::io::stderr().is_terminal()), gone: now().saturating_sub(began), has_a_line });
}

pub fn for_a_restart(has_a_line: bool) -> Option<(&'static str, String)> {
    let began = START.get().filter(|_| progress::is_told())?;
    Some((BEGAN, format!("{}{}", began.as_nanos(), if has_a_line { HAS_A_LINE } else { "" })))
}

pub fn enter(phase: &str) {
    if !progress::is_told() {
        return;
    }
    let (word, told) = match phase {
        "std" => ("Preparing the standard library", Told::Never),
        "load" => ("Loading what is known", Told::Never),
        "compare" => ("Looking for changes", Told::Never),
        "parse" => ("Reading", Told::WithItsCount),
        "expand" => ("Expanding macros", Told::Never),
        "check" => ("Checking", Told::WithItsCount),
        "borrow" => ("Checking borrows", Told::WithItsCount),
        "prove" => ("Proving", Told::WithItsCount),
        "lower" => ("Translating", Told::WithItsCount),
        "optimize" => ("Optimizing", Told::WithItsCount),
        "codegen" => ("Generating code", Told::WithItsCount),
        "pauses" => ("Finding where functions wait", Told::Never),
        "orders" => ("Preparing the threads", Told::Never),
        "validate" => ("Validating", Told::WithItsCount),
        "index" => ("Linking", Told::Never),
        "link" => ("Linking", Told::AtOnce),
        "package" => ("Packing", Told::AtOnce),
        "write" => ("Writing", Told::Never),
        "keep" => ("Saving for the next build", Told::Never),
        "plan" => ("Planning", Told::Never),
        "programs" => ("Building", Told::WithItsCount),
        "tests" => ("Comparing tests", Told::Never),
        _ => return,
    };
    progress::step(word, "", told);
}

pub fn all_was_known() {
    ALL_WAS_KNOWN.store(true, Ordering::Relaxed);
}

fn spent() -> Option<Duration> {
    Some(now().saturating_sub(*START.get().filter(|_| progress::mode() != Mode::Off)?))
}

pub fn time_it_took() -> Option<String> {
    spent().filter(|_| !ALL_WAS_KNOWN.load(Ordering::Relaxed)).map(duration)
}

pub fn before_running() {
    stop();
    if let Some(time) = spent().filter(|t| *t > WORTH_A_WORD) {
        tell(&format!("Built in {}\n", duration(time)));
    }
}

fn size(bytes: u64) -> String {
    match bytes {
        b if b < 1000 => format!("{b} bytes"),
        b if b < 9950 => format!("{:.1} KB", b as f64 / 1e3),
        b if b < 999_500 => format!("{:.0} KB", b as f64 / 1e3),
        b => format!("{:.1} MB", b as f64 / 1e6),
    }
}

pub fn finish(o: &Options, name: &str, made: Option<&Path>) {
    stop();
    let Some(time) = spent() else { return };
    let verb = if o.command == Command::Build { "Built" } else { "Checked" };
    let mut text = verb.to_owned();
    if !name.is_empty() {
        text += &format!(" {name}");
    }
    if o.command == Command::Build {
        let way = match o.engine {
            Engine::Optimizing if o.small => "small",
            Engine::Optimizing => "release",
            _ => "debug",
        };
        let target = if o.target.plain() == Target::host() { String::new() } else { format!(", {}", o.target) };
        text += &format!(" ({way}{target})");
    }
    text += &format!(" in {}", duration(time));
    if ALL_WAS_KNOWN.load(Ordering::Relaxed) {
        text += ", all from the cache";
    }
    if let Some(path) = made {
        let bytes = std::fs::metadata(path).map_or(0, |m| m.len());
        text += &format!(", {} -> {}", size(bytes), path.display());
    }
    tell(&(text + "\n"));
}

#[cfg(test)]
mod tests {
    #[test]
    fn sizes_are_short() {
        assert_eq!([812, 1234, 16_400, 384_200, 1_250_000].map(super::size), ["812 bytes", "1.2 KB", "16 KB", "384 KB", "1.2 MB"]);
    }
}
