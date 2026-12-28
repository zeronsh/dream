use crate::behaviour::{Behaviour, End};
use crate::isolate::{LIMIT_CPU, LIMIT_FILE, Limit, SIGXFSZ, ends_within, memory_file, prlimit};
use crate::pipeline::target;
use dream_obj::{Arch, Target};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::fd::AsRawFd;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::LazyLock;
use std::time::Duration;

pub const PROCESSOR_TIME: u64 = 3;
pub const PROCESSOR_TIME_TO_COMPARE: u64 = 4 * PROCESSOR_TIME;
const WAIT_AT_MOST: u32 = 5;
const STILL: Duration = Duration::from_secs(5);
const MOST_LOOKS: u32 = 12;
const MOST_OUTPUT: u64 = 8 << 20;
const SIGXCPU: i32 = 24;
const SIGKILL: i32 = 9;

fn sleeps(process: u32) -> bool {
    let worked = || std::fs::read_to_string(format!("/proc/{process}/schedstat")).ok().and_then(|s| s.split(' ').next().map(str::to_owned));
    let mut before = worked();
    for _ in 0..MOST_LOOKS {
        if ends_within(process, STILL) {
            return false;
        }
        let now = worked();
        if now == before {
            return true;
        }
        before = now;
    }
    true
}

pub fn emulator() -> Option<&'static Path> {
    static FOUND: LazyLock<Option<PathBuf>> = LazyLock::new(|| {
        let name = match target().arch {
            other if other == Target::host().arch => return None,
            Arch::A64 => "qemu-aarch64",
            Arch::Rv64 => "qemu-riscv64",
            _ => return None,
        };
        if Path::new("/proc/sys/fs/binfmt_misc").join(name).exists() {
            return None;
        }
        std::env::split_paths(&std::env::var_os("PATH")?).map(|folder| folder.join(name)).find(|path| path.is_file())
    });
    FOUND.as_deref()
}

pub fn run(image: &[u8], processor_time: u64) -> Behaviour {
    let mut writer = memory_file();
    writer.write_all(image).expect("the program fits into memory");
    let program = File::open(format!("/proc/self/fd/{}", writer.as_raw_fd())).expect("a file in memory can be opened again");
    drop(writer);
    let (stdout, stderr) = (memory_file(), memory_file());
    let share = |f: &File| Stdio::from(f.try_clone().expect("a file can be shared"));
    let mut command = match emulator() {
        Some(emulator) => {
            let mut command = Command::new(emulator);
            command.args(["-0", "program"]).arg(format!("/proc/{}/fd/{}", std::process::id(), program.as_raw_fd()));
            command
        }
        None => {
            let mut command = Command::new(format!("/proc/self/fd/{}", program.as_raw_fd()));
            command.arg0("program");
            command
        }
    };
    let mut child = command.env_clear().stdin(Stdio::null()).stdout(share(&stdout)).stderr(share(&stderr)).spawn().expect("the program starts");
    for (what, most) in [(LIMIT_CPU, processor_time), (LIMIT_FILE, MOST_OUTPUT)] {
        unsafe { prlimit(child.id() as i32, what, &Limit { soft: most, hard: most + 1 }, std::ptr::null_mut()) };
    }
    let waits = !ends_within(child.id(), WAIT_AT_MOST * Duration::from_secs(processor_time)) && sleeps(child.id());
    if waits {
        child.kill().expect("the program can be stopped");
    }
    let status = child.wait().expect("the program can be waited for");
    let content = |mut f: File| {
        let mut all = vec![];
        f.seek(SeekFrom::Start(0)).and_then(|_| f.read_to_end(&mut all)).expect("the output can be read");
        all
    };
    let end = match (status.code(), status.signal()) {
        _ if waits => End::Waits,
        (Some(status), _) => End::Exit(status as u8),
        (_, Some(SIGXCPU | SIGXFSZ | SIGKILL)) => End::TooLong,
        (_, signal) => End::Crash(format!("signal {}", signal.unwrap_or(0))),
    };
    Behaviour { stdout: content(stdout), stderr: content(stderr), end }
}
