use crate::cli::{Engine, Options};
use crate::{diagnostics, own_program, process};
use dream_base::{crash, par, progress};
use std::ffi::OsString;
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{LazyLock, Mutex};

pub const CAREFUL: &str = "DREAM_CAREFUL";
pub const IS_ASKED: &str = "DREAM_TELLS_A_MISTAKE";
pub const AFTER_A_MISTAKE: i32 = 71;
const EACH_FUNCTION: &str = dream_opt::WHOLE;
const MOST_FUNCTIONS: usize = 16;
const MOST_NAMED: usize = 3;
const MOST_OF_A_REASON: usize = 240;
const PLACE_TO_TELL: &str = "https://github.com/zeronsh/dream/issues";

struct Careful {
    first: String,
    plain: Vec<(String, String)>,
}
impl Careful {
    fn read(text: &str) -> Careful {
        let mut lines = text.lines();
        let first = lines.next().unwrap_or_default().to_owned();
        Careful { first, plain: lines.filter_map(|l| l.split_once('\t')).map(|(f, why)| (f.to_owned(), why.to_owned())).collect() }
    }
    fn written(&self) -> String {
        self.plain.iter().fold(self.first.clone(), |all, (f, why)| format!("{all}\n{f}\t{why}"))
    }
    fn has(&self, function: &str) -> bool {
        self.plain.iter().any(|(f, _)| f == function || f == EACH_FUNCTION)
    }
}

static NOW: LazyLock<Option<Careful>> = LazyLock::new(|| std::env::var(CAREFUL).ok().map(|text| Careful::read(&text)));
static IS_ALLOWED: AtomicBool = AtomicBool::new(false);
static IS_WATCHED: AtomicBool = AtomicBool::new(false);
static IS_GOING: AtomicBool = AtomicBool::new(false);
static HAD_A_MISTAKE: AtomicBool = AtomicBool::new(false);
static OF_A_PROGRAM: Mutex<Option<(Vec<OsString>, String)>> = Mutex::new(None);

pub fn allow(is_allowed: bool) {
    IS_ALLOWED.store(is_allowed && crash::is_for_users(), SeqCst);
}

pub fn note_a_mistake() {
    HAD_A_MISTAKE.store(true, SeqCst);
}

pub fn had_a_mistake() -> bool {
    is_careful() || HAD_A_MISTAKE.load(SeqCst)
}

pub fn as_told(code: ExitCode) -> ExitCode {
    if code == ExitCode::SUCCESS && is_careful() && std::env::var_os(IS_ASKED).is_some() { ExitCode::from(AFTER_A_MISTAKE as u8) } else { code }
}

pub fn is_careful() -> bool {
    NOW.is_some()
}

pub fn has_plain_functions() -> bool {
    NOW.as_ref().is_some_and(|c| !c.plain.is_empty())
}

pub fn is_plain(function: &str) -> bool {
    NOW.as_ref().is_some_and(|c| c.has(function))
}

pub fn is_all_plain() -> bool {
    is_plain(EACH_FUNCTION)
}

pub fn builds_a_part(args: Vec<OsString>, step: &str) {
    *OF_A_PROGRAM.lock().unwrap_or_else(|e| e.into_inner()) = Some((args, step.to_owned()));
}

pub fn watched<T>(o: &Options, run: impl FnOnce() -> T) -> T {
    if o.engine != Engine::Optimizing || !o.emit.is_empty() || o.validate || !IS_ALLOWED.load(SeqCst) {
        return run();
    }
    let threads = is_careful().then(par::threads);
    if threads.is_some() {
        par::set_threads(1);
    }
    let outer = IS_WATCHED.swap(true, SeqCst);
    let made = run();
    IS_WATCHED.store(outer, SeqCst);
    threads.into_iter().for_each(par::set_threads);
    made
}

pub fn in_a_line(what: &str) -> String {
    let words: Vec<&str> = what.lines().take(2).flat_map(str::split_whitespace).collect();
    words.join(" ").chars().take(MOST_OF_A_REASON).collect()
}

pub fn build_again(what: &str) {
    if !IS_WATCHED.load(SeqCst) {
        return;
    }
    if IS_GOING.swap(true, SeqCst) {
        loop {
            std::thread::park();
        }
    }
    let why = in_a_line(what);
    let next = match &*NOW {
        None => Careful { first: why, plain: vec![] },
        Some(c) => {
            let function = crash::blamed().filter(|_| c.plain.len() < MOST_FUNCTIONS).unwrap_or(EACH_FUNCTION.into());
            if c.has(&function) {
                return;
            }
            Careful { first: c.first.clone(), plain: c.plain.iter().cloned().chain([(function, why)]).collect() }
        }
    };
    let mut command = Command::new(std::env::current_exe().unwrap_or_default());
    match of_a_part() {
        Some((args, step)) => _ = as_a_part(&mut command, args, &step),
        None => _ = command.args(std::env::args_os().skip(1)),
    }
    if !dream_base::system::FORKS {
        own_program::tell_who_holds(&mut command);
    }
    let error = process::go_on_as(command.env(CAREFUL, next.written()).env(diagnostics::ALREADY_TOLD, diagnostics::told_so_far()));
    diagnostics::remark(&format!("the build cannot be tried again: {error}"));
}

fn of_a_part() -> Option<(Vec<OsString>, String)> {
    OF_A_PROGRAM.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

fn as_a_part<'c>(command: &'c mut Command, args: Vec<OsString>, step: &str) -> &'c mut Command {
    own_program::tell_who_holds(command.args(args).env(crate::space::STEP, step).env(IS_ASKED, "1"))
}

pub fn start_a_part_over() {
    if let Some((args, step)) = of_a_part()
        && dream_base::image::is_loaded()
        && !IS_GOING.swap(true, SeqCst)
    {
        let mut command = Command::new(std::env::current_exe().unwrap_or_default());
        process::go_on_as(as_a_part(&mut command, args, &step).env(crate::driver::WHOLE_BUILD, "1"));
    }
}

fn named(plain: &[(String, String)]) -> String {
    let mut names: Vec<String> = plain.iter().map(|(f, _)| format!("`{}`", progress::plain(f))).collect();
    names.dedup();
    let more = names.len().saturating_sub(MOST_NAMED);
    names.truncate(MOST_NAMED);
    if more > 0 {
        return format!("{} and {more} more", names.join(", "));
    }
    match names.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => names.concat(),
    }
}

pub fn tell() {
    let Some(Careful { first, plain }) = &*NOW else { return };
    let (what, why) = match &plain[..] {
        [] => ("the compiler made a mistake while it optimized this program, and none when it tried again: the program is whole".to_owned(), first),
        all if all.iter().any(|f| f.0 == EACH_FUNCTION) => ("the compiler made a mistake while it optimized this program, so the program is built without optimizations: it does the same, but slower".to_owned(), &all[0].1),
        all => {
            let one = all.len() == 1;
            let (is, does) = if one { ("this function is", "it does") } else { ("these functions are", "they do") };
            (format!("the compiler made a mistake while it optimized {}, so {is} built without optimizations: {does} the same, but slower", named(all)), &all[0].1)
        }
    };
    diagnostics::warning(&format!("{what}. Please report it at {PLACE_TO_TELL} ({why})"));
}
