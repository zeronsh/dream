use std::ffi::c_ulong;
use std::fs::File;
use std::io::Write as _;
use std::mem::ManuallyDrop;
use std::os::fd::FromRawFd;

const ERRORS: i32 = 2;
const SIZE_OF_WINDOW: c_ulong = if cfg!(target_os = "linux") { 0x5413 } else { 0x4008_7468 };
const ENDS: [i32; 3] = [1, 2, 15];
const AS_USUAL: usize = 0;
const IGNORED: usize = 1;

unsafe extern "C" {
    fn ioctl(file: i32, request: c_ulong, ...) -> i32;
    fn tcgetpgrp(file: i32) -> i32;
    safe fn getpgrp() -> i32;
    fn signal(signal: i32, handler: usize) -> usize;
    fn raise(signal: i32) -> i32;
}

pub fn columns() -> Option<usize> {
    let mut size = [0u16; 4];
    let told = unsafe { ioctl(ERRORS, SIZE_OF_WINDOW, size.as_mut_ptr()) };
    Some(size[1] as usize).filter(|n| told == 0 && *n > 0)
}

pub fn is_in_front() -> bool {
    let front = unsafe { tcgetpgrp(ERRORS) };
    front < 0 || front == getpgrp()
}

pub fn knows_escapes() -> bool {
    std::env::var_os("TERM").is_none_or(|t| t != "dumb")
}

pub fn put(text: &[u8]) {
    let mut errors = ManuallyDrop::new(unsafe { File::from_raw_fd(ERRORS) });
    let _ = errors.write_all(text);
}

extern "C" fn on_an_end(number: i32) {
    crate::progress::leave_no_line();
    unsafe {
        signal(number, AS_USUAL);
        raise(number);
    }
}

pub fn notice_ends() {
    for number in ENDS {
        unsafe {
            let before = signal(number, on_an_end as *const () as usize);
            if before == IGNORED {
                signal(number, IGNORED);
            }
        }
    }
}
pub fn notice_ends_no_more() {
    for number in ENDS {
        unsafe {
            if signal(number, AS_USUAL) == IGNORED {
                signal(number, IGNORED);
            }
        }
    }
}
