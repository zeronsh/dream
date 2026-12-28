#![allow(dead_code)]
#[cfg(target_os = "linux")]
#[path = "ended.rs"]
mod ended;

use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::sync::LazyLock;
use std::time::Duration;

const MOST_WORK: Duration = Duration::from_secs(600);
const LONGEST_REST: Duration = Duration::from_secs(120);

pub const OWN_TEMPORARY_FOLDER: &str = "DREAM_TEMPORARY_FOLDER";

pub fn on_windows(program: impl AsRef<Path>) -> Command {
    let program = program.as_ref();
    if cfg!(windows) {
        return Command::new(program);
    }
    let mut c = Command::new("wine");
    let place = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign/wine");
    c.arg(program).stdin(Stdio::null()).env("WINEPREFIX", place).env(OWN_TEMPORARY_FOLDER, r"C:\windows\temp").env("WINEDEBUG", "-all").env("WINEDLLOVERRIDES", "winedbg.exe=d").env_remove("DISPLAY").env_remove("WAYLAND_DISPLAY");
    c
}

pub fn ran(command: &mut Command) -> Output {
    ran_within(command, MOST_WORK, LONGEST_REST)
}

#[cfg(not(target_os = "linux"))]
pub fn ran_within(command: &mut Command, _: Duration, _: Duration) -> Output {
    command.output().unwrap()
}

#[cfg(target_os = "linux")]
pub fn ran_within(command: &mut Command, most_work: Duration, longest_rest: Duration) -> Output {
    use std::io::Read;
    use std::os::unix::process::ExitStatusExt;
    use std::sync::atomic::{AtomicU32, Ordering};
    const MARK: &str = "DREAM_RUN_OF_A_TEST";
    const LOOKS_EVERY: Duration = Duration::from_millis(500);
    const NOT_ENDED: i32 = 124 << 8;
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let mark = format!("{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
    let program = Path::new(command.get_args().next().unwrap()).file_name().unwrap().to_str().unwrap().to_owned();
    let mut front = command.env(MARK, &mark).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let (mut out, mut err) = (front.stdout.take().unwrap(), front.stderr.take().unwrap());
    let (mut stdout, mut stderr) = (vec![], vec![]);
    let (status, why) = std::thread::scope(|threads| {
        threads.spawn(|| out.read_to_end(&mut stdout).unwrap());
        threads.spawn(|| err.read_to_end(&mut stderr).unwrap());
        let (mut worked, mut rested, mut slept) = (Duration::ZERO, Duration::ZERO, Duration::ZERO);
        loop {
            if let Some(status) = front.try_wait().unwrap() {
                return (status, None);
            }
            let pause = Duration::from_millis(2);
            std::thread::sleep(pause);
            slept += pause;
            if slept < LOOKS_EVERY {
                continue;
            }
            slept = Duration::ZERO;
            let all = ended::Started::all_marked((MARK, &mark), &program);
            let now = all.iter().map(ended::Started::worked).sum::<Duration>();
            rested = if now == worked { rested + LOOKS_EVERY } else { Duration::ZERO };
            worked = now;
            if worked > most_work || rested > longest_rest {
                let why = if worked > most_work { format!("it did not end after {most_work:?} of work") } else { format!("it did not end, and nothing of it worked for {longest_rest:?}") };
                all.iter().for_each(|p| _ = p.tell(ended::KILL));
                let _ = front.kill();
                front.wait().unwrap();
                return (std::process::ExitStatus::from_raw(NOT_ENDED), Some(why));
            }
        }
    });
    if let Some(why) = why {
        stderr.extend(format!("\n{program}: {why}\n").bytes());
    }
    Output { status, stdout, stderr }
}

pub fn runs_windows() -> bool {
    static RUNS: LazyLock<bool> = LazyLock::new(|| {
        let has_wine = !cfg!(windows) && Command::new("wine").arg("--version").output().is_ok_and(|o| o.status.success());
        if has_wine {
            std::fs::create_dir_all(Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign")).unwrap();
            let started = ran(on_windows("cmd").args(["/c", "exit"]));
            assert!(started.status.success(), "wine does not start: {started:?}");
            for name in ["TMP", "TEMP"] {
                let taken = format!("%{OWN_TEMPORARY_FOLDER}%");
                let set = ran(on_windows("reg").args(["add", r"HKCU\Environment", "/v", name, "/t", "REG_EXPAND_SZ", "/d", &taken, "/f"]));
                assert!(set.status.success(), "wine keeps no setting: {set:?}");
            }
        }
        cfg!(windows) || has_wine
    });
    *RUNS
}
