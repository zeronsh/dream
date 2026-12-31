#![allow(dead_code)]
#[cfg(target_os = "linux")]
#[path = "ended.rs"]
mod ended;

use std::io::Write;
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

const SERVER_WAS_JUST_ENDING: &str = "wine client error:0: recvmsg: Connection reset by peer";

pub fn ran(command: &mut Command) -> Output {
    let first = ran_within(command, MOST_WORK, LONGEST_REST);
    if !was_not_started(&first) {
        return first;
    }
    let what = command.get_args().next().unwrap_or(command.get_program()).to_string_lossy().into_owned();
    _ = std::io::stderr().write_all(format!("\nREPEATED ONCE: {what}: wine did not start it: {SERVER_WAS_JUST_ENDING}\n").as_bytes());
    ran_within(command, MOST_WORK, LONGEST_REST)
}

fn was_not_started(ran: &Output) -> bool {
    !ran.status.success() && ran.stdout.is_empty() && String::from_utf8_lossy(&ran.stderr).trim() == SERVER_WAS_JUST_ENDING
}

#[cfg(target_os = "linux")]
#[test]
fn only_what_wine_did_not_start_is_repeated_and_only_once() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("repeated-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let error = format!("echo '{SERVER_WAS_JUST_ENDING}' >&2");
    let cases = [
        ("starts_at_the_second_try", format!("[ $(wc -l < runs) = 1 ] && {{ {error}; exit 1; }}; echo done"), 2, true),
        ("never_starts", format!("{error}; exit 1"), 2, false),
        ("has_written", format!("echo some; {error}; exit 1"), 1, false),
        ("says_more", format!("{error}; echo more >&2; exit 1"), 1, false),
        ("fails", "echo other >&2; exit 1".into(), 1, false),
        ("succeeds", error.clone(), 1, true),
    ];
    for (name, body, runs, is_right) in cases {
        let place = folder.join(name);
        std::fs::create_dir_all(&place).unwrap();
        std::fs::write(place.join("runs"), "").unwrap();
        std::fs::write(place.join("program"), format!("echo run >> runs\n{body}\n")).unwrap();
        let ran = ran(Command::new("sh").arg("program").current_dir(&place).stdin(Stdio::null()));
        let counted = std::fs::read_to_string(place.join("runs")).unwrap().lines().count();
        assert_eq!((counted, ran.status.success()), (runs, is_right), "{name}: {ran:?}");
    }
    std::fs::remove_dir_all(&folder).unwrap();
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
                let why = if worked > most_work { format!("it did not end after {most_work:?} of work") } else { format!("it did not end, and nothing of it worked for {longest_rest:?}; it stood at\n{}", stands_at(&program)) };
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

#[cfg(target_os = "linux")]
fn debugged(asked: &str, process: Option<&str>) -> String {
    const LONGEST_LOOK: &str = "60";
    let usual = on_windows("winedbg");
    let mut look = Command::new("timeout");
    look.args(["-k5", LONGEST_LOOK, "wine", "winedbg", "--command", asked]).args(process).stdin(Stdio::null());
    for (name, value) in usual.get_envs() {
        match value {
            Some(value) => look.env(name, value),
            None => look.env_remove(name),
        };
    }
    look.env_remove("WINEDLLOVERRIDES").output().map_or_else(|e| e.to_string(), |o| String::from_utf8_lossy(&o.stdout).into_owned())
}

#[cfg(target_os = "linux")]
fn stands_at(program: &str) -> String {
    const MOST_STACKS: usize = 20;
    let all = debugged("info proc", None);
    let Some(process) = all.lines().find(|l| l.ends_with(&format!("'{program}'"))).and_then(|l| l.trim_start_matches(['=', '>', ' ']).split(' ').next()) else {
        return format!("winedbg knows no {program}:\n{all}");
    };
    let told = debugged("bt all", Some(&format!("0x{process}")));
    let mut stacks: Vec<(Vec<&str>, &str, usize)> = vec![];
    for stack in told.split("Backtracing for thread ").filter(|s| s.lines().next().unwrap_or("").contains(program)) {
        let stack = stack.split("\n\n").next().unwrap();
        let key: Vec<&str> = stack.lines().filter_map(|l| l.trim_start_matches("=>").trim_start().split_once(" 0x")?.1.split(' ').next()).collect();
        match stacks.iter_mut().find(|s| s.0 == key) {
            Some(same) => same.2 += 1,
            None => stacks.push((key, stack, 1)),
        }
    }
    if stacks.is_empty() {
        return format!("winedbg shows no stack:\n{told}");
    }
    stacks.sort_by_key(|s| std::cmp::Reverse(s.2));
    let shown: String = stacks.iter().take(MOST_STACKS).map(|(_, stack, count)| format!("{count} like thread {stack}\n")).collect();
    format!("{shown}{} stacks of {} threads", stacks.len(), stacks.iter().map(|s| s.2).sum::<usize>())
}

fn keep_the_server() {
    const SECONDS_AFTER_THE_LAST_PROGRAM: &str = "-p10";
    let place = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign/wine");
    std::fs::create_dir_all(&place).unwrap();
    let mut server = Command::new("wineserver");
    _ = server.arg(SECONDS_AFTER_THE_LAST_PROGRAM).env("WINEPREFIX", place).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status();
}

pub fn runs_windows() -> bool {
    static RUNS: LazyLock<bool> = LazyLock::new(|| {
        let has_wine = !cfg!(windows) && Command::new("wine").arg("--version").output().is_ok_and(|o| o.status.success());
        if has_wine {
            keep_the_server();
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
