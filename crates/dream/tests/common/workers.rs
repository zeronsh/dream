use std::process::Command;

#[cfg(target_os = "macos")]
pub fn with_workers(command: &mut Command, count: usize) -> bool {
    command.env("DREAM_CPUS", count.to_string());
    true
}

#[cfg(any(target_os = "linux", target_os = "freebsd"))]
pub fn with_workers(command: &mut Command, count: usize) -> bool {
    use std::os::unix::process::CommandExt;

    unsafe extern "C" {
        fn sched_getaffinity(pid: i32, size: usize, cores: *mut u64) -> i32;
        fn sched_setaffinity(pid: i32, size: usize, cores: *const u64) -> i32;
    }
    let mut allowed = [0u64; 16];
    assert!(unsafe { sched_getaffinity(0, size_of_val(&allowed), allowed.as_mut_ptr()) } >= 0);
    let mut chosen = [0u64; 16];
    let cores = (0..1024).filter(|core| allowed[core / 64] >> (core % 64) & 1 == 1).take(count);
    let found = cores.map(|core| chosen[core / 64] |= 1 << (core % 64)).count();
    unsafe {
        command.pre_exec(move || if sched_setaffinity(0, size_of_val(&chosen), chosen.as_ptr()) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    found == count
}
