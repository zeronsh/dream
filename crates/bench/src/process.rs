use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

struct Spent {
    status: i32,
    user: Duration,
    system: Duration,
    peak_kilobytes: i64,
}

#[cfg(unix)]
fn wait(child: std::process::Child) -> std::io::Result<Spent> {
    #[repr(C)]
    #[derive(Default)]
    struct Usage {
        user: [i64; 2],
        system: [i64; 2],
        peak: i64,
        rest: [i64; 13],
    }
    const PEAK_IN_A_KILOBYTE: i64 = if cfg!(target_os = "macos") { 1024 } else { 1 };
    unsafe extern "C" {
        fn wait4(process: i32, status: *mut i32, options: i32, usage: *mut Usage) -> i32;
    }
    let (mut status, mut usage) = (0, Usage::default());
    while unsafe { wait4(child.id() as i32, &mut status, 0, &mut usage) } < 0 {
        let error = std::io::Error::last_os_error();
        if error.kind() != std::io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
    let time = |t: [i64; 2]| Duration::new(t[0] as u64, t[1] as u32 * 1000);
    Ok(Spent { status, user: time(usage.user), system: time(usage.system), peak_kilobytes: usage.peak / PEAK_IN_A_KILOBYTE })
}

#[cfg(windows)]
fn wait(mut child: std::process::Child) -> std::io::Result<Spent> {
    use std::os::windows::io::AsRawHandle;
    #[repr(C)]
    #[derive(Default)]
    struct Memory {
        size: u32,
        faults: u32,
        peak: usize,
        rest: [usize; 7],
    }
    unsafe extern "system" {
        fn GetProcessTimes(process: *mut std::ffi::c_void, created: *mut u64, ended: *mut u64, system: *mut u64, user: *mut u64) -> i32;
        fn K32GetProcessMemoryInfo(process: *mut std::ffi::c_void, memory: *mut Memory, size: u32) -> i32;
    }
    let status = child.wait()?.code().unwrap_or(-1);
    let size = size_of::<Memory>() as u32;
    let (mut created, mut ended, mut system, mut user, mut memory) = (0, 0, 0, 0, Memory { size, ..Memory::default() });
    let process = child.as_raw_handle();
    let is_known = unsafe { GetProcessTimes(process, &mut created, &mut ended, &mut system, &mut user) != 0 && K32GetProcessMemoryInfo(process, &mut memory, size) != 0 };
    if !is_known {
        return Err(std::io::Error::last_os_error());
    }
    let time = |t: u64| Duration::from_nanos(t * 100);
    Ok(Spent { status, user: time(user), system: time(system), peak_kilobytes: (memory.peak / 1024) as i64 })
}

#[derive(Clone, Copy)]
pub struct Cost {
    pub wall: Duration,
    pub user: Duration,
    pub total: Duration,
    pub peak_kilobytes: i64,
}

impl Cost {
    pub fn least(self, other: Cost) -> Cost {
        Cost { wall: self.wall.min(other.wall), user: self.user.min(other.user), total: self.total.min(other.total), peak_kilobytes: self.peak_kilobytes.max(other.peak_kilobytes) }
    }
}

pub fn run(command: &mut Command, output: &Path) -> Result<Cost, String> {
    let shown = format!("{command:?}");
    let file = std::fs::File::create(output).map_err(|e| format!("cannot write {}: {e}", output.display()))?;
    command.stdin(Stdio::null()).stdout(file);
    let start = Instant::now();
    let child = command.spawn().map_err(|e| format!("cannot run {shown}: {e}"))?;
    let Spent { status, user, system, peak_kilobytes } = wait(child).map_err(|e| format!("cannot wait for {shown}: {e}"))?;
    let wall = start.elapsed();
    if status != 0 {
        return Err(format!("{shown} ended with status {status:#x}"));
    }
    Ok(Cost { wall, user, total: user + system, peak_kilobytes })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_costs_memory_and_no_more_time_than_passed() {
        let output = std::env::temp_dir().join(format!("dream-bench-process-{}", std::process::id()));
        let itself = std::env::current_exe().unwrap();
        let cost = run(Command::new(&itself).arg("--list"), &output).unwrap();
        assert!(std::fs::read_to_string(&output).unwrap().contains("a_program_costs_memory"));
        assert!((if cfg!(target_os = "freebsd") { 0 } else { 100 }..1_000_000).contains(&cost.peak_kilobytes), "{} kB", cost.peak_kilobytes);
        assert!(cost.user <= cost.total && cost.wall < Duration::from_secs(60));
        let failed = run(Command::new(&itself).arg("--no-such-option"), &output).err().unwrap();
        assert!(failed.contains("ended with status"), "{failed}");
        std::fs::remove_file(output).unwrap();
    }
}
