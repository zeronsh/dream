use std::process::{Child, Command};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

pub struct Ended {
    pub how: Result<(), String>,
    pub worked: f64,
}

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

pub struct Running {
    child: Child,
    began: Instant,
    limit: Duration,
    is_late: bool,
}

impl Running {
    pub fn start(mut command: Command, limit: Duration, is_behind: bool) -> std::io::Result<Running> {
        if is_behind {
            system::behind_others(&mut command);
        }
        Ok(Running { child: starts_alone(&mut command)?, began: Instant::now(), limit, is_late: false })
    }
    pub fn stop(mut self) {
        end_with_its_own(&mut self.child);
    }
    pub fn seconds(&self) -> f64 {
        self.began.elapsed().as_secs_f64()
    }
    pub fn ended(&mut self) -> Option<Ended> {
        if !self.is_late && self.began.elapsed() > self.limit {
            self.is_late = true;
            system::end(&mut self.child);
        }
        let mut ended = system::ended(&mut self.child)?;
        system::end(&mut self.child);
        if self.is_late {
            ended.how = Err(format!("was stopped after {} s", self.limit.as_secs()));
        }
        Some(ended)
    }
}
