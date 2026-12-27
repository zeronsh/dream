#[cfg(unix)]
pub use signals::kill;

#[cfg(unix)]
mod signals {
    unsafe extern "C" {
        pub safe fn kill(pid: i32, signal: i32) -> i32;
        safe fn getpid() -> i32;
    }
    pub fn die_of(signal: i32) {
        super::super::system::set_handler(signal, 0, 0);
        kill(getpid(), signal);
    }
}

pub enum Stepped {
    Done(Option<i32>),
    Crashed(i32),
    #[cfg_attr(unix, allow(dead_code))]
    Gone(i32),
}

pub trait Watcher {
    fn started(&mut self, _pid: i32) {}
    #[cfg(any(windows, target_os = "macos"))]
    fn started_again(&mut self, _pid: i32) {}
    fn crashed(&mut self, _pid: i32, _signal: i32) {}
    fn trapped(&mut self, _pid: i32) -> Option<Stepped> {
        None
    }
    fn leaving(&mut self, _pid: i32) {}
}

pub enum End {
    Exit(i32),
    #[cfg(unix)]
    Signal(i32),
}

impl End {
    pub fn code(&self) -> Option<i32> {
        match self {
            End::Exit(code) => Some(*code),
            #[cfg(unix)]
            End::Signal(_) => None,
        }
    }
    pub fn finish(self) -> std::process::ExitCode {
        match self {
            End::Exit(code) => crate::process::code_of(code),
            #[cfg(unix)]
            End::Signal(signal) => {
                signals::die_of(signal);
                ((128 + signal) as u8).into()
            }
        }
    }
}
