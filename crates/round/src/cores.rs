use std::process::Command;

pub struct Cores {
    free: Vec<usize>,
}

impl Cores {
    pub fn first(count: Option<usize>) -> Cores {
        let mut free = allowed();
        free.truncate(count.unwrap_or(free.len()).max(1));
        Cores { free }
    }
    pub fn free(&self) -> usize {
        self.free.len()
    }
    pub fn take(&mut self, count: usize) -> Vec<usize> {
        self.free.sort_unstable();
        let run = (0..=self.free.len() - count).min_by_key(|at| self.free[at + count - 1] - self.free[*at]).unwrap_or(0);
        self.free.drain(run..run + count).collect()
    }
    pub fn give_back(&mut self, cores: Vec<usize>) {
        self.free.extend(cores);
    }
}

#[cfg(any(target_os = "linux", target_os = "freebsd"))]
mod system {
    use std::os::unix::process::CommandExt;
    use std::process::Command;

    const WORDS: usize = 16;

    unsafe extern "C" {
        fn sched_getaffinity(pid: i32, size: usize, cores: *mut u64) -> i32;
        fn sched_setaffinity(pid: i32, size: usize, cores: *const u64) -> i32;
    }

    pub fn allowed() -> Vec<usize> {
        let mut allowed = [0u64; WORDS];
        assert!(unsafe { sched_getaffinity(0, size_of_val(&allowed), allowed.as_mut_ptr()) } >= 0, "the system does not say which cores there are");
        (0..WORDS * 64).filter(|c| allowed[c / 64] >> (c % 64) & 1 == 1).collect()
    }

    pub fn stay_on(command: &mut Command, cores: &[usize]) {
        let mut chosen = [0u64; WORDS];
        cores.iter().for_each(|c| chosen[c / 64] |= 1 << (c % 64));
        unsafe {
            command.pre_exec(move || if sched_setaffinity(0, size_of_val(&chosen), chosen.as_ptr()) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
        }
    }
}

#[cfg(not(any(target_os = "linux", target_os = "freebsd")))]
mod system {
    use std::process::Command;

    pub fn allowed() -> Vec<usize> {
        (0..dream_base::system::processors()).collect()
    }

    pub fn stay_on(command: &mut Command, cores: &[usize]) {
        command.env("DREAM_CPUS", cores.len().to_string());
    }
}

pub fn allowed() -> Vec<usize> {
    system::allowed()
}

pub fn stay_on(command: &mut Command, cores: &[usize]) {
    system::stay_on(command, cores);
}
