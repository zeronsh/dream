use crate::system::terminal;
use std::cell::Cell;
use std::fmt::Write as _;
use std::io::Write as _;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicUsize, Ordering::*};
use std::sync::{Condvar, Mutex, MutexGuard, OnceLock};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

const PATIENCE: Duration = Duration::from_millis(150);
const PACE: Duration = Duration::from_millis(100);
const LONG: Duration = Duration::from_secs(1);
pub const USUAL_COLUMNS: usize = 80;
const STACK: usize = 1 << 20;
const ROOM_FOR_AN_ECHOED_KEY: usize = 3;
const LEAST_BESIDE_A_TIME: usize = 16;
const MOST_WORKERS: usize = 256;
const NOTHING: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Mode {
    Off,
    LastLine,
    Plain,
    Line,
}

static MODE: AtomicU8 = AtomicU8::new(Mode::Off as u8);
pub fn mode() -> Mode {
    [Mode::Off, Mode::LastLine, Mode::Plain, Mode::Line][MODE.load(Relaxed) as usize]
}
pub fn is_told() -> bool {
    mode() >= Mode::Plain
}

#[repr(align(128))]
struct Worker {
    item: AtomicU32,
    done: AtomicU32,
}
static WORKERS: [Worker; MOST_WORKERS] = [const { Worker { item: AtomicU32::new(NOTHING), done: AtomicU32::new(0) } }; MOST_WORKERS];
static KNOWN: AtomicUsize = AtomicUsize::new(0);
thread_local!(static MINE: Cell<Option<&'static Worker>> = const { Cell::new(None) });

fn workers() -> &'static [Worker] {
    &WORKERS[..KNOWN.load(Relaxed).min(MOST_WORKERS)]
}
fn mine() -> &'static Worker {
    MINE.get().unwrap_or_else(|| {
        let worker = &WORKERS[KNOWN.fetch_add(1, Relaxed) % MOST_WORKERS];
        MINE.set(Some(worker));
        worker
    })
}

pub struct Counter(bool);
pub struct Busy(Option<&'static Worker>);
impl Counter {
    #[inline]
    pub fn at(&self, item: u32) -> Busy {
        if !self.0 {
            return Busy(None);
        }
        let worker = mine();
        worker.item.store(item, Relaxed);
        Busy(Some(worker))
    }
    pub fn at_place(&self, place: usize, item: u32) -> Busy {
        let Some(worker) = WORKERS.get(place).filter(|_| self.0) else { return Busy(None) };
        KNOWN.fetch_max(place + 1, Relaxed);
        worker.item.store(item, Relaxed);
        Busy(Some(worker))
    }
}
impl Drop for Busy {
    #[inline]
    fn drop(&mut self) {
        if let Some(worker) = self.0 {
            worker.done.store(worker.done.load(Relaxed) + 1, Relaxed);
            worker.item.store(NOTHING, Relaxed);
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct Work {
    pub unit: &'static str,
    pub before: usize,
    pub total: usize,
    pub rounds: usize,
    pub names_all: bool,
}
impl Work {
    pub const UNKNOWN: usize = usize::MAX;
    pub fn of(total: usize, unit: &'static str) -> Work {
        Work { unit, before: 0, total, rounds: 1, names_all: false }
    }
}

type Names<'a> = dyn Fn(u32) -> String + Sync + 'a;
struct Lent(*const Names<'static>);
unsafe impl Send for Lent {}

struct Now {
    word: &'static str,
    what: String,
    work: Work,
    names: Option<Lent>,
    number: u32,
    is_told: bool,
    ends: bool,
}
static NOW: Mutex<Now> = Mutex::new(Now { word: "", what: String::new(), work: Work { unit: "", before: 0, total: 0, rounds: 1, names_all: false }, names: None, number: 0, is_told: false, ends: false });
static ENDS: Condvar = Condvar::new();
static IS_COUNTED: AtomicBool = AtomicBool::new(false);
static WRITER: Mutex<Option<JoinHandle<()>>> = Mutex::new(None);
static WRITER_IS_UP: AtomicBool = AtomicBool::new(true);

fn now() -> MutexGuard<'static, Now> {
    NOW.lock().unwrap_or_else(|e| e.into_inner())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Told {
    Never,
    AtOnce,
    WithItsCount,
}

pub fn step(word: &'static str, what: &str, told: Told) {
    if !is_told() || word.is_empty() {
        return;
    }
    let mut now = now();
    now.word = word;
    now.what.clear();
    now.what.push_str(what);
    (now.work, now.is_told) = (Work::default(), told != Told::WithItsCount);
    if told == Told::AtOnce && mode() == Mode::Plain && is_time_to_tell() {
        terminal::put(format!("{}\n", [word, what].join(" ").trim_end()).as_bytes());
    }
}

pub fn meanwhile<T>(word: &'static str, what: &str, run: impl FnOnce() -> T) -> T {
    if !is_told() {
        return run();
    }
    let (outer, of_outer) = {
        let now = now();
        (now.word, now.what.clone())
    };
    step(word, what, Told::AtOnce);
    let result = run();
    step(outer, &of_outer, Told::WithItsCount);
    result
}

struct Counted;
impl Drop for Counted {
    fn drop(&mut self) {
        let mut now = now();
        now.names = None;
        now.work.before += workers().iter().map(|w| w.done.swap(0, Relaxed) as usize).sum::<usize>();
        IS_COUNTED.store(false, Relaxed);
    }
}

pub fn counted<T>(work: Work, names: &Names<'_>, run: impl FnOnce(&Counter) -> T) -> T {
    if !is_told() || work.total == 0 || IS_COUNTED.swap(true, Relaxed) {
        return run(&Counter(false));
    }
    for w in workers() {
        w.item.store(NOTHING, Relaxed);
        w.done.store(0, Relaxed);
    }
    let mut now = now();
    let before = if work.total == Work::UNKNOWN && now.work.total == Work::UNKNOWN { now.work.before } else { work.before };
    (now.work, now.number) = (Work { before, ..work }, now.number.wrapping_add(1));
    now.names = Some(Lent(unsafe { std::mem::transmute::<*const Names<'_>, *const Names<'static>>(names) }));
    if mode() == Mode::Plain && is_time_to_tell() && !std::mem::replace(&mut now.is_told, true) {
        let total = if work.total == Work::UNKNOWN { String::new() } else { format!("{} ", work.total / work.rounds.max(1)) };
        terminal::put(format!("{} {total}{}\n", now.word, work.unit).as_bytes());
    }
    drop(now);
    let _counted = Counted;
    run(&Counter(true))
}

struct Seen {
    number: u32,
    item: u32,
    since: Instant,
}

pub fn plain(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    let mut is_mark = false;
    for c in path.chars() {
        is_mark = c == '@' || is_mark && (c.is_ascii_alphanumeric() || c == '_');
        if !is_mark {
            out.push(c);
        }
    }
    out
}
fn module_in(path: &str) -> &str {
    let is_module = |part: &&str| part.starts_with(|c: char| c.is_ascii_lowercase() || c == '_');
    let modules: usize = path.split('.').take_while(is_module).map(|part| part.len() + 1).sum();
    match path.get(..modules.saturating_sub(1)) {
        Some(all) if all.len() == path.len() => path.rsplit_once('.').map_or("", |p| p.0),
        within => within.unwrap_or(""),
    }
}

pub fn duration(d: Duration) -> String {
    match d.as_millis().max(1) {
        ms if ms < 100 => format!("{ms} ms"),
        ms if ms < 9950 => format!("{:.1} s", ms as f64 / 1e3),
        ms if ms < 59_500 => format!("{:.0} s", ms as f64 / 1e3),
        ms => format!("{} min {} s", ms.div_ceil(1000) / 60, ms.div_ceil(1000) % 60),
    }
}

impl Now {
    fn describe(&self, seen: &mut Vec<Seen>, at: Instant, line: &mut String, time: &mut String) {
        let Work { unit, before, total, rounds, names_all } = self.work;
        line.push_str(self.word);
        let done = before + if self.names.is_some() { workers().iter().map(|w| w.done.load(Relaxed) as usize).sum() } else { 0 };
        _ = match total {
            0 => Ok(()),
            Work::UNKNOWN => write!(line, " {done} {unit}"),
            _ => write!(line, " {}/{} {unit}", done.min(total) / rounds.max(1), total / rounds.max(1)),
        };
        if !self.what.is_empty() {
            let _ = write!(line, " {}", self.what);
        }
        let Some(names) = &self.names else { return };
        let mut first = None;
        let mut slowest: Option<(Duration, u32)> = None;
        for (i, w) in workers().iter().enumerate() {
            let item = w.item.load(Relaxed);
            if seen.len() <= i {
                seen.push(Seen { number: self.number, item: NOTHING, since: at });
            }
            let s = &mut seen[i];
            if (s.number, s.item) != (self.number, item) {
                *s = Seen { number: self.number, item, since: at };
            }
            if item != NOTHING {
                first = first.or(Some(item));
                slowest = slowest.max(Some((at - s.since, item)));
            }
        }
        let name = |item: u32| plain(&unsafe { &*names.0 }(item));
        match (slowest.filter(|s| s.0 >= LONG), first) {
            (Some((spent, item)), _) => {
                let _ = write!(line, "  {}", name(item));
                let _ = write!(time, " ({} s)", spent.as_secs());
            }
            (None, Some(item)) => {
                let name = name(item);
                let shown = if names_all { &name } else { module_in(&name) };
                if !shown.is_empty() {
                    let _ = write!(line, "  {shown}");
                }
            }
            _ => {}
        }
    }
}

struct Screen {
    color: bool,
    part: String,
}
static SCREEN: Mutex<Screen> = Mutex::new(Screen { color: false, part: String::new() });
static SHOWN: AtomicBool = AtomicBool::new(false);
static WRITING: AtomicBool = AtomicBool::new(false);
static OVER: AtomicBool = AtomicBool::new(false);
static IS_BELOW_A_LINE: AtomicBool = AtomicBool::new(false);

fn screen() -> MutexGuard<'static, Screen> {
    SCREEN.lock().unwrap_or_else(|e| e.into_inner())
}

fn put(text: &[u8], shown: bool) {
    WRITING.store(true, SeqCst);
    if !OVER.load(SeqCst) {
        SHOWN.store(shown, SeqCst);
        terminal::put(text);
    }
    WRITING.store(false, SeqCst);
}

const WIPE: &[u8] = b"\r\x1b[K";

pub(crate) fn leave_no_line() {
    OVER.store(true, SeqCst);
    let mut patience = 100;
    while WRITING.load(SeqCst) && patience > 0 {
        patience -= 1;
        std::thread::sleep(Duration::from_millis(1));
    }
    if SHOWN.swap(false, SeqCst) {
        terminal::put(WIPE);
    }
}

fn wide(c: char) -> usize {
    match c as u32 {
        0..0x300 => 1,
        0x300..0x370 | 0x200b..0x2010 => 0,
        0x1100..0x1160 | 0x2e80..0xa4d0 | 0xac00..0xd7a4 | 0xf900..0xfb00 | 0xfe30..0xfe70 | 0xff00..0xff61 | 0x1f300..0x1fb00 | 0x20000.. => 2,
        _ => 1,
    }
}
fn cut(line: &str, columns: usize) -> &str {
    let mut left = columns;
    for (i, c) in line.char_indices() {
        let w = wide(c);
        if w > left {
            return &line[..i];
        }
        left -= w;
    }
    line
}

fn fitted(mut line: String, time: &str, columns: usize) -> String {
    let keeps_time = columns >= LEAST_BESIDE_A_TIME + time.len();
    let kept = cut(&line, if keeps_time { columns - time.len() } else { columns }).len();
    line.truncate(kept);
    if keeps_time {
        line.push_str(time);
    }
    line
}

impl Screen {
    fn show(&mut self, line: &str, time: &str, columns: usize) {
        let line = &fitted(format!("{}{line}", self.part), time, columns.saturating_sub(ROOM_FOR_AN_ECHOED_KEY));
        let (part, line) = line.split_at(self.part.len().min(line.len()));
        let mut out = format!("\r{part}");
        let word = line.len() - line.trim_start_matches(|c: char| c != ' ' && !c.is_ascii_digit()).len();
        match self.color {
            true => _ = write!(out, "\x1b[1;36m{}\x1b[0m{}", &line[..word], &line[word..]),
            false => out.push_str(line),
        }
        out.push_str("\x1b[K");
        put(out.as_bytes(), true);
    }
    fn wipe(&mut self) {
        if SHOWN.load(Relaxed) {
            put(WIPE, false);
        }
    }
}

pub fn wipe_after_a_program() {
    terminal::put(WIPE);
}

pub fn wipe() {
    if mode() == Mode::Line {
        screen().wipe();
    }
}

pub fn above_the_line(write: impl FnOnce()) {
    if mode() == Mode::Line {
        let mut screen = screen();
        screen.wipe();
        write();
    } else {
        if IS_BELOW_A_LINE.load(Relaxed) {
            terminal::put(WIPE);
        }
        write();
    }
}

pub fn tell(text: &str) {
    above_the_line(|| _ = std::io::stderr().write_all(text.as_bytes()));
}

fn write_lines(mut wait: Duration) {
    WRITER_IS_UP.store(true, Release);
    let (mut seen, mut line, mut time) = (vec![], String::new(), String::new());
    let mut held = now();
    loop {
        held = ENDS.wait_timeout_while(held, wait, |n| !n.ends).unwrap_or_else(|e| e.into_inner()).0;
        if held.ends {
            return;
        }
        line.clear();
        time.clear();
        held.describe(&mut seen, Instant::now(), &mut line, &mut time);
        drop(held);
        if !line.is_empty() && terminal::is_in_front() {
            screen().show(&line, &time, terminal::columns().unwrap_or(USUAL_COLUMNS));
        }
        held = now();
        wait = PACE;
    }
}

pub struct Look {
    pub mode: Mode,
    pub color: bool,
    pub gone: Duration,
    pub has_a_line: bool,
    pub is_asked_for: bool,
    pub part: String,
}

static FIRST_WORD: OnceLock<Instant> = OnceLock::new();
fn is_time_to_tell() -> bool {
    FIRST_WORD.get().is_none_or(|at| Instant::now() >= *at)
}

pub fn begin(look: Look) {
    MODE.store(look.mode as u8, Relaxed);
    let wait = PATIENCE.saturating_sub(look.gone);
    if look.mode != Mode::Line {
        if !look.is_asked_for {
            let _ = FIRST_WORD.set(Instant::now() + wait);
        }
        return;
    }
    *screen() = Screen { color: look.color, part: look.part };
    SHOWN.store(look.has_a_line, Relaxed);
    terminal::notice_ends();
    WRITER_IS_UP.store(false, Relaxed);
    match crate::stack::start(std::thread::Builder::new().name("progress".into()).stack_size(STACK), move || write_lines(wait)) {
        Ok(writer) => *WRITER.lock().unwrap_or_else(|e| e.into_inner()) = Some(writer),
        Err(_) => WRITER_IS_UP.store(true, Relaxed),
    }
}

pub fn has_a_line() -> bool {
    SHOWN.load(Relaxed)
}

pub fn stop() {
    if mode() != Mode::Line {
        if mode() == Mode::Plain {
            MODE.store(Mode::LastLine as u8, Relaxed);
        }
        return;
    }
    now().ends = true;
    ENDS.notify_all();
    if let Some(writer) = WRITER.lock().unwrap_or_else(|e| e.into_inner()).take() {
        let _ = writer.join();
    }
    screen().wipe();
    MODE.store(Mode::LastLine as u8, Relaxed);
    terminal::notice_ends_no_more();
}

pub(crate) fn wait_for_the_writer() {
    while !WRITER_IS_UP.load(Acquire) {
        std::thread::yield_now();
    }
}
pub(crate) fn leave_it_to_the_parent() {
    IS_BELOW_A_LINE.store(mode() == Mode::Line, Relaxed);
    MODE.store(Mode::Off as u8, Relaxed);
    SHOWN.store(false, Relaxed);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_is_shown_as_it_is_written() {
        assert_eq!(plain("http@1a2b.client.get"), "http.client.get");
        assert_eq!(plain("app.main"), "app.main");
        for (path, module) in [("physics.world.step", "physics.world"), ("physics.World.step", "physics"), ("main", ""), ("a.b.T", "a.b"), ("T.x", ""), ("", "")] {
            assert_eq!(module_in(path), module, "{path}");
        }
    }

    #[test]
    fn a_line_is_cut_before_the_edge() {
        assert_eq!(cut("Checking 1/2", 8), "Checking");
        assert_eq!(cut("Checking", 80), "Checking");
        assert_eq!(cut("a漢字", 2), "a");
        assert_eq!(cut("a漢字", 3), "a漢");
        assert_eq!(cut("", 0), "");
        let fitted = |columns| fitted("Proving 1/2 functions  a.name".into(), " (12 s)", columns);
        assert_eq!([fitted(80), fitted(30), fitted(22)], ["Proving 1/2 functions  a.name (12 s)", "Proving 1/2 functions   (12 s)", "Proving 1/2 functions "]);
    }

    #[test]
    fn times_are_short() {
        let told = |ms| duration(Duration::from_millis(ms));
        assert_eq!([told(4), told(140), told(1234), told(12_400), told(59_600), told(185_000)], ["4 ms", "0.1 s", "1.2 s", "12 s", "1 min 0 s", "3 min 5 s"]);
    }

    #[test]
    fn who_counts_is_counted_once() {
        MODE.store(Mode::Line as u8, Relaxed);
        step("Checking", "", Told::WithItsCount);
        let text = |seen: &mut Vec<Seen>, at| {
            let (mut line, mut time) = (String::new(), String::new());
            now().describe(seen, at, &mut line, &mut time);
            line + &time
        };
        let start = Instant::now();
        let mut seen = vec![];
        counted(Work::of(3, "functions"), &|i| format!("app.part.f{i}"), |c| {
            drop(c.at(0));
            let _busy = c.at(1);
            counted(Work::of(9, "others"), &|_| String::new(), |inner| drop(inner.at(7)));
            assert_eq!(text(&mut seen, start), "Checking 1/3 functions  app.part");
            assert_eq!(text(&mut seen, start + Duration::from_millis(2500)), "Checking 1/3 functions  app.part.f1 (2 s)");
        });
        assert_eq!(text(&mut seen, start), "Checking 2/3 functions");
        step("Translating", "", Told::WithItsCount);
        for _ in 0..2 {
            counted(Work::of(Work::UNKNOWN, "functions"), &|_| String::new(), |c| (0..3).for_each(|i| drop(c.at(i))));
        }
        assert_eq!(text(&mut seen, start), "Translating 6 functions");
        MODE.store(Mode::Off as u8, Relaxed);
        counted(Work::of(3, "functions"), &|_| unreachable!(), |c| drop(c.at(1)));
        assert_eq!(workers().iter().map(|w| w.done.load(Relaxed)).sum::<u32>(), 0);
    }
}
