mod breaks;
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
mod elf;
#[cfg_attr(target_arch = "x86_64", path = "x64.rs")]
#[cfg_attr(target_arch = "aarch64", path = "a64.rs")]
#[cfg_attr(target_arch = "riscv64", path = "rv64.rs")]
mod machine;
mod report;
#[cfg_attr(target_os = "linux", path = "linux.rs")]
#[cfg_attr(target_os = "macos", path = "macos.rs")]
#[cfg_attr(target_os = "freebsd", path = "freebsd.rs")]
#[cfg_attr(windows, path = "windows.rs")]
mod system;
mod tables;
mod trace;
mod tracee;

pub use trace::MOST_LINES;

use crate::cli::{Command, Engine, Options};
use crate::library::Library;
use dream_obj::Target;
use breaks::Breaks;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use tables::Tables;
use trace::Trace;
use machine::{PAST_BREAK, return_address};
use system::{Memory, registers, slide, symbols};
use tracee::{Stepped, Watcher};

const EXISTS: bool = cfg!(any(all(target_os = "linux", not(target_arch = "riscv64")), windows, all(target_os = "freebsd", target_arch = "x86_64"), all(target_os = "macos", target_arch = "aarch64")));
const CHECK_FAILED: &str = "rt.expect_failed";
const CHANGED: &str = "the source has changed since the program was built, so its stack cannot be shown\n";

fn say(text: &str) {
    let _ = std::io::stderr().write_all(text.as_bytes());
}

pub fn watches(o: &Options) -> bool {
    EXISTS && o.target.plain() == Target::host() && !o.strip && o.engine == Engine::Fast && matches!(o.command, Command::Run | Command::Test)
}

pub fn check(o: &Options) -> Result<(), String> {
    if o.trace.is_empty() || watches(o) {
        return Ok(());
    }
    Err(if !EXISTS {
        format!("`--trace` does not exist for {} yet", Target::host())
    } else if o.target != Target::host() {
        format!("`--trace` watches programs for this machine ({}), not one for {}", Target::host(), o.target)
    } else {
        "`--trace` reads the program as it was written, so it needs a debug build: leave out `-O`".into()
    })
}

pub fn run(o: &Options, program: &Path) -> Result<ExitCode, String> {
    if !watches(o) {
        return crate::process::end_as(o, program);
    }
    let mut observer = Observer { o, program: program.into(), tables: None, breaks: Breaks::default(), checks: None, waiting: vec![], reports: vec![], trace: None, main: 0 };
    if !o.trace.is_empty() {
        let Some(t) = observer.tables() else { return Err("the sources have changed while the program was built, so it cannot be traced".into()) };
        observer.trace = Some(Trace::new(t, &o.trace, o.limit)?);
    }
    match system::watch(program, &o.program_args, &mut observer) {
        Some(end) => {
            if crate::progress::tests_are_told() {
                crate::progress::after_tests(end.code());
            }
            crate::process::forget_program(o, program);
            if let Some(t) = &observer.trace {
                t.finish();
            }
            Ok(end.finish())
        }
        None if observer.trace.is_some() => Err("the program could not be started under the control of `dream` (ptrace)".into()),
        None => crate::process::end_as(o, program),
    }
}

pub fn tell_crash(o: &Options) -> Result<ExitCode, String> {
    let told = o.crash.as_ref().and_then(|c| {
        let (registers, memory) = system::handed_over(&c.registers)?;
        let tables = Tables::of(o, &symbols(&c.program)?)?;
        report::stack(&tables, &registers, &memory)
    });
    let Some(told) = told else { return Ok(ExitCode::FAILURE) };
    print!("{told}");
    Ok(ExitCode::SUCCESS)
}

struct Observer<'a> {
    o: &'a Options,
    program: PathBuf,
    tables: Option<Option<&'static Tables>>,
    breaks: Breaks,
    checks: Option<u64>,
    waiting: Vec<(i32, u64, String)>,
    reports: Vec<(i32, String)>,
    trace: Option<Trace>,
    main: i32,
}

impl Observer<'_> {
    fn tables(&mut self) -> Option<&'static Tables> {
        let (o, program) = (self.o, &self.program);
        *self.tables.get_or_insert_with(|| {
            let made = dream_base::crash::catch(|| Tables::of(o, &symbols(program)?)).ok().flatten();
            made.map(|t| &*Box::leak(Box::new(t)))
        })
    }

    fn tell(&self, pid: i32, text: &str) {
        system::tell(pid, text, self.o.command == Command::Test);
    }

    fn check_failed(&mut self, pid: i32, memory: &Memory) {
        let r = registers(pid);
        let Some(t) = self.tables() else { return };
        let mut r = r;
        r.set_pc(r.pc() - PAST_BREAK);
        if let (Some(text), Some(back)) = (report::behind_check(t, &r, memory), return_address(&r, memory)) {
            self.waiting.push((pid, back, text));
            self.breaks.set(back, memory);
        }
    }
}

impl Watcher for Observer<'_> {
    fn started(&mut self, pid: i32) {
        self.main = pid;
        let Some(memory) = Memory::of(pid) else { return };
        if self.o.command == Command::Test {
            self.checks = symbols(&self.program).and_then(|all| all.into_iter().find(|s| s.0.ends_with(CHECK_FAILED))).map(|s| s.1.wrapping_add(slide()));
        }
        if let Some(t) = &mut self.trace {
            t.slide(slide());
        }
        let traced = self.trace.iter().flat_map(|t| t.stops.keys().copied());
        for at in traced.chain(self.checks) {
            self.breaks.set(at, &memory);
        }
    }

    #[cfg(any(windows, target_os = "macos"))]
    fn started_again(&mut self, pid: i32) {
        if let Some(memory) = Memory::of(pid) {
            self.breaks.set_all_again(&memory);
        }
    }

    fn crashed(&mut self, pid: i32, _signal: i32) {
        let Some(memory) = Memory::of(pid) else { return };
        let r = registers(pid);
        let beside = if self.tables.is_none() && Library::has_names_already() { system::told_beside(&self.program, &r, &memory) } else { None };
        let Some(text) = beside.or_else(|| Some(report::stack(self.tables()?, &r, &memory).unwrap_or(CHANGED.into()))) else { return };
        self.reports.push((pid, text));
    }

    fn trapped(&mut self, pid: i32) -> Option<Stepped> {
        let mut r = registers(pid);
        let at = r.pc().wrapping_sub(PAST_BREAK);
        if !self.breaks.is_set(at) {
            return None;
        }
        let memory = Memory::of(pid)?;
        if self.checks == Some(at) {
            self.check_failed(pid, &memory);
        }
        let mut again = self.checks == Some(at);
        if let Some(i) = self.waiting.iter().position(|w| (w.0, w.1) == (pid, at)) {
            let text = self.waiting.swap_remove(i).2;
            self.tell(pid, &text);
        }
        if let Some(tables) = self.tables.flatten()
            && let Some(trace) = &mut self.trace
            && !trace.is_over
            && trace.stops.contains_key(&at)
        {
            let mut there = r;
            there.set_pc(at);
            if let [frame] = &tables.first_frames(&there, &memory, 1)[..] {
                trace.hit(tables, pid, frame, at, &memory);
            }
            again |= !trace.is_over;
        }
        Some(self.breaks.pass(pid, at, &mut r, &memory, again))
    }

    fn leaving(&mut self, pid: i32) {
        self.waiting.retain(|w| w.0 != pid);
        let (now, later) = std::mem::take(&mut self.reports).into_iter().partition(|r: &(i32, String)| r.0 == pid);
        self.reports = later;
        let _: &Vec<(i32, String)> = &now;
        now.iter().for_each(|r| self.tell(pid, &r.1));
    }
}
