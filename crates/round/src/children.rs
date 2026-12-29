use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::time::{Duration, Instant};

pub struct Ended {
    pub how: Result<(), String>,
    pub worked: f64,
}

const MARK: &str = "DREAM_PART_OF_A_ROUND";
const LOOKS_AT_ITS_WORK_EVERY: u32 = 30;
const SHARE_OF_WHO_ONLY_LOOKS: u128 = 100;
const MILLISECONDS_OF_A_TICK: u128 = 10;

static IS_ASKED_TO_STOP: AtomicBool = AtomicBool::new(false);

pub fn listen() {
    system::listen();
}

pub fn starts_alone(command: &mut Command) -> std::io::Result<Child> {
    system::alone(command);
    command.spawn()
}

pub fn end_with_its_own(child: &mut Child) {
    system::end(child);
    _ = child.wait();
}

pub fn is_asked_to_stop() -> bool {
    IS_ASKED_TO_STOP.load(Ordering::Relaxed)
}

#[cfg(unix)]
mod system {
    use super::Ended;
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::{Child, Command, ExitStatus};

    const LATER: i32 = 1;
    const KILL: i32 = 9;
    const IGNORED_IN_THE_BACKGROUND: [i32; 3] = [1, 2, 3];
    const ENDS_A_ROUND: [i32; 3] = [1, 2, 15];
    const AS_USUAL: usize = 0;
    const BEHIND: i32 = 5;

    #[repr(C)]
    #[derive(Default)]
    struct Usage {
        user: [i64; 2],
        system: [i64; 2],
        rest: [i64; 14],
    }

    unsafe extern "C" {
        fn wait4(pid: i32, status: *mut i32, options: i32, usage: *mut Usage) -> i32;
        fn kill(pid: i32, signal: i32) -> i32;
        fn signal(number: i32, handler: usize) -> usize;
        fn nice(by: i32) -> i32;
    }

    pub fn behind_others(command: &mut Command) {
        unsafe {
            command.pre_exec(|| {
                nice(BEHIND);
                Ok(())
            });
        }
    }

    extern "C" fn stops(_: i32) {
        super::IS_ASKED_TO_STOP.store(true, super::Ordering::Relaxed);
    }

    pub fn listen() {
        ENDS_A_ROUND.iter().for_each(|s| _ = unsafe { signal(*s, stops as extern "C" fn(i32) as usize) });
    }

    pub fn alone(command: &mut Command) {
        command.process_group(0);
        unsafe {
            command.pre_exec(|| {
                IGNORED_IN_THE_BACKGROUND.iter().for_each(|s| _ = signal(*s, AS_USUAL));
                Ok(())
            });
        }
    }

    pub fn ended(child: &mut Child) -> Option<Ended> {
        let (mut status, mut usage) = (0, Usage::default());
        match unsafe { wait4(child.id() as i32, &mut status, LATER, &mut usage) } {
            0 => None,
            id if id < 0 => Some(Ended { how: Err("was lost".into()), worked: 0.0 }),
            _ => {
                let status = ExitStatus::from_raw(status);
                let seconds = |t: [i64; 2]| t[0] as f64 + (t[1] & 0xffff_ffff) as f64 / 1e6;
                let how = if status.success() { Ok(()) } else { Err(status.signal().map_or(format!("exit {}", status.code().unwrap_or(-1)), |s| format!("signal {s}"))) };
                Some(Ended { how, worked: seconds(usage.user) + seconds(usage.system) })
            }
        }
    }

    pub fn end(child: &mut Child) {
        unsafe { kill(-(child.id() as i32), KILL) };
    }
}

#[cfg(not(unix))]
mod system {
    use super::Ended;
    use std::process::{Child, Command};

    pub fn listen() {}

    pub fn alone(_: &mut Command) {}

    pub fn behind_others(_: &mut Command) {}

    pub fn ended(child: &mut Child) -> Option<Ended> {
        let status = child.try_wait().ok()??;
        Some(Ended { how: if status.success() { Ok(()) } else { Err(status.to_string()) }, worked: 0.0 })
    }

    pub fn end(child: &mut Child) {
        _ = Command::new("taskkill").args(["/T", "/F", "/PID", &child.id().to_string()]).output();
    }
}

#[derive(Default)]
struct Trace {
    said: u64,
    worked: BTreeMap<u32, u64>,
    since: u64,
}
impl Trace {
    fn takes(&mut self, said: u64, worked: BTreeMap<u32, u64>, rest: Duration) -> bool {
        self.since += worked.iter().map(|(process, now)| now.saturating_sub(self.worked.get(process).copied().unwrap_or(0))).sum::<u64>();
        let is_new = said != self.said || self.since as u128 * MILLISECONDS_OF_A_TICK > rest.as_millis() / SHARE_OF_WHO_ONLY_LOOKS;
        (self.said, self.worked) = (said, worked);
        if is_new {
            self.since = 0;
        }
        is_new
    }
}

#[cfg(target_os = "linux")]
fn worked(mark: &str) -> Option<BTreeMap<u32, u64>> {
    let mark = format!("{MARK}={mark}");
    let work_of = |process: u32| {
        let all = std::fs::read(format!("/proc/{process}/environ")).ok()?;
        let stat = all.split(|b| *b == 0).any(|e| e == mark.as_bytes()).then(|| std::fs::read_to_string(format!("/proc/{process}/stat")).ok())??;
        Some((process, stat.rsplit(')').next()?.split_whitespace().skip(11).take(4).filter_map(|n| n.parse::<u64>().ok()).sum()))
    };
    let all: BTreeMap<u32, u64> = std::fs::read_dir("/proc").ok()?.flatten().filter_map(|e| work_of(e.file_name().to_str()?.parse().ok()?)).collect();
    Some(all).filter(|a| !a.is_empty())
}

#[cfg(not(target_os = "linux"))]
fn worked(_: &str) -> Option<BTreeMap<u32, u64>> {
    None
}

pub struct Limits {
    pub whole: Duration,
    pub rest: Duration,
}

pub struct Running {
    child: Child,
    began: Instant,
    limits: Limits,
    log: PathBuf,
    mark: String,
    trace: Trace,
    changed: Instant,
    looked: Instant,
    stopped: Option<String>,
}

impl Running {
    pub fn start(mut command: Command, limits: Limits, log: &Path, is_behind: bool) -> std::io::Result<Running> {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let mark = format!("{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        command.env(MARK, &mark);
        if is_behind {
            system::behind_others(&mut command);
        }
        let (child, now) = (starts_alone(&mut command)?, Instant::now());
        Ok(Running { child, began: now, limits, log: log.to_owned(), mark, trace: Trace::default(), changed: now, looked: now, stopped: None })
    }
    pub fn stop(mut self) {
        end_with_its_own(&mut self.child);
    }
    pub fn seconds(&self) -> f64 {
        self.began.elapsed().as_secs_f64()
    }
    fn stands_still(&mut self) -> bool {
        if self.looked.elapsed() < self.limits.rest / LOOKS_AT_ITS_WORK_EVERY {
            return false;
        }
        self.looked = Instant::now();
        let said = std::fs::metadata(&self.log).map_or(0, |m| m.len());
        if worked(&self.mark).is_none_or(|worked| self.trace.takes(said, worked, self.limits.rest)) {
            self.changed = self.looked;
        }
        self.changed.elapsed() > self.limits.rest
    }
    pub fn ended(&mut self) -> Option<Ended> {
        if self.stopped.is_none() {
            self.stopped = if self.began.elapsed() > self.limits.whole {
                Some(format!("was stopped after {} s", self.limits.whole.as_secs()))
            } else if self.stands_still() {
                Some(format!("was stopped: for {} s it hardly worked and said nothing", self.limits.rest.as_secs()))
            } else {
                None
            };
            if self.stopped.is_some() {
                system::end(&mut self.child);
            }
        }
        let mut ended = system::ended(&mut self.child)?;
        system::end(&mut self.child);
        if let Some(why) = self.stopped.take() {
            ended.how = Err(why);
        }
        Some(ended)
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    fn how_it_ends(name: &str, does: &str) -> Result<(), String> {
        let log = std::env::temp_dir().join(format!("dream-round-{name}-{}", std::process::id()));
        let file = std::fs::File::create(&log).unwrap();
        let mut command = Command::new("sh");
        command.args(["-c", does]).stdin(std::process::Stdio::null()).stdout(file);
        let limits = Limits { whole: Duration::from_secs(60), rest: Duration::from_secs(2) };
        let mut running = Running::start(command, limits, &log, false).unwrap();
        let ended = std::iter::repeat_with(|| (std::thread::sleep(Duration::from_millis(10)), running.ended()).1).find_map(|e| e).unwrap();
        std::fs::remove_file(log).unwrap();
        ended.how
    }

    #[test]
    fn a_part_is_stopped_when_nothing_of_it_works_and_never_while_something_does() {
        let works = "k=0; until [ $(($(date +%s) - began)) -ge 5 ]; do k=$((k + 1)); done";
        let cases = [
            ("waits", "exec sleep 50".to_owned(), false),
            ("waits_for_a_child", "sleep 50; true".to_owned(), false),
            ("only_looks", "while sleep 0.5; do :; done".to_owned(), false),
            ("works", format!("began=$(date +%s); {works}"), true),
            ("speaks", "for i in 1 2 3 4 5; do sleep 1; echo $i; done".to_owned(), true),
            ("works_elsewhere", format!("began=$(date +%s); export began; setsid sh -c '{works}' & sleep 5.5"), true),
        ];
        std::thread::scope(|threads| {
            for (name, does, is_right) in &cases {
                threads.spawn(move || {
                    let how = how_it_ends(name, does);
                    let stood_still = Err("was stopped: for 2 s it hardly worked and said nothing".to_owned());
                    assert_eq!(how, if *is_right { Ok(()) } else { stood_still }, "{name}");
                });
            }
        });
    }
}
