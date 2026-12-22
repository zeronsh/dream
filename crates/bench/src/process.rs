use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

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
    let (mut status, mut usage) = (0, Usage::default());
    while unsafe { wait4(child.id() as i32, &mut status, 0, &mut usage) } < 0 {
        let error = std::io::Error::last_os_error();
        if error.kind() != std::io::ErrorKind::Interrupted {
            return Err(format!("cannot wait for {shown}: {error}"));
        }
    }
    let wall = start.elapsed();
    if status != 0 {
        return Err(format!("{shown} ended with status {status:#x}"));
    }
    let time = |t: [i64; 2]| Duration::new(t[0] as u64, t[1] as u32 * 1000);
    let user = time(usage.user);
    Ok(Cost { wall, user, total: user + time(usage.system), peak_kilobytes: usage.peak / PEAK_IN_A_KILOBYTE })
}
