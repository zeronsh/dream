use std::cell::UnsafeCell;
use std::ffi::c_ulong;
use std::fs::File;
use std::io::Write as _;
use std::mem::ManuallyDrop;
use std::os::fd::FromRawFd;
use std::sync::atomic::{AtomicI32, Ordering};

const ERRORS: i32 = 2;
const IS_LINUX: bool = cfg!(target_os = "linux");
const SIZE_OF_WINDOW: c_ulong = if IS_LINUX { 0x5413 } else { 0x4008_7468 };
const ENDS: [i32; 4] = [1, 2, 3, 15];
const CRASHES: [i32; 3] = [6, if IS_LINUX { 7 } else { 10 }, 11];
const SENT_BY_A_PROCESS: i32 = 0x10001;
const PLACE_OF_A_FAULT_ON_MACOS: usize = 24;
const AS_USUAL: usize = 0;
const IGNORED: usize = 1;
const FLAGS: i32 = if IS_LINUX { 0x0800_0004 } else { 0x41 };

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
#[repr(C)]
pub(super) struct Action {
    pub handler: usize,
    pub mask: [u64; 16],
    pub flags: i32,
    pub restorer: usize,
}
#[cfg(target_os = "linux")]
pub(super) const NO_ACTION: Action = Action { handler: AS_USUAL, mask: [0; 16], flags: 0, restorer: 0 };
#[cfg(target_os = "macos")]
#[derive(Clone, Copy)]
#[repr(C)]
struct Action {
    handler: usize,
    mask: u32,
    flags: i32,
}
#[cfg(target_os = "macos")]
const NO_ACTION: Action = Action { handler: AS_USUAL, mask: 0, flags: 0 };
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
#[derive(Clone, Copy)]
#[repr(C)]
struct Action {
    handler: usize,
    flags: i32,
    mask: [u32; 4],
}
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
const NO_ACTION: Action = Action { handler: AS_USUAL, flags: 0, mask: [0; 4] };

struct Before(UnsafeCell<[Action; 16]>);
unsafe impl Sync for Before {}
static BEFORE: Before = Before(UnsafeCell::new([NO_ACTION; 16]));

unsafe extern "C" {
    fn ioctl(file: i32, request: c_ulong, ...) -> i32;
    fn tcgetpgrp(file: i32) -> i32;
    safe fn getpgrp() -> i32;
    pub(super) fn sigaction(signal: i32, new: *const Action, old: *mut Action) -> i32;
    safe fn raise(signal: i32) -> i32;
    safe fn kill(process: i32, signal: i32) -> i32;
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

pub fn takes_escapes() -> bool {
    true
}
pub fn put_back() {}
pub fn take_again() {}

pub fn put(text: &[u8]) {
    let mut errors = ManuallyDrop::new(unsafe { File::from_raw_fd(ERRORS) });
    let _ = errors.write_all(text);
}

unsafe fn as_before(signal: i32) {
    unsafe { sigaction(signal, BEFORE.0.get().cast::<Action>().add(signal as usize), std::ptr::null_mut()) };
}

unsafe fn sender(about: *const i32) -> i32 {
    unsafe { *about.add(if IS_LINUX { 4 } else { 3 }) }
}
unsafe fn is_sent(about: *const i32) -> bool {
    let how = unsafe { *about.add(2) };
    let has_no_fault = cfg!(target_os = "macos") && unsafe { sender(about) != 0 || *about.byte_add(PLACE_OF_A_FAULT_ON_MACOS).cast::<usize>() == 0 };
    if IS_LINUX { how <= 0 } else { how >= SENT_BY_A_PROCESS || has_no_fault }
}

unsafe extern "C" fn on_an_end(signal: i32, about: *const i32, _: *const u8) {
    crate::progress::leave_no_line();
    unsafe {
        as_before(signal);
        let is_sent = is_sent(about);
        if is_sent && CRASHES.contains(&signal) {
            sigaction(signal, &NO_ACTION, std::ptr::null_mut());
        }
        if is_sent || ENDS.contains(&signal) {
            raise(signal);
        }
    }
}

pub fn notice_ends() {
    let ours = Action { handler: on_an_end as *const () as usize, flags: FLAGS, ..NO_ACTION };
    for signal in ENDS.into_iter().chain(CRASHES) {
        unsafe {
            let before = BEFORE.0.get().cast::<Action>().add(signal as usize);
            if sigaction(signal, &ours, before) == 0 && (*before).handler == IGNORED {
                as_before(signal);
            }
        }
    }
}
pub fn notice_ends_no_more() {
    ENDS.into_iter().for_each(|signal| unsafe { as_before(signal) });
}

static PROGRAM: AtomicI32 = AtomicI32::new(0);

unsafe extern "C" fn pass_on(signal: i32, about: *const i32, _: *const u8) {
    let program = PROGRAM.load(Ordering::Relaxed);
    let sender = unsafe { sender(about) };
    if program > 0 && sender > 0 && sender != program && unsafe { is_sent(about) } {
        kill(program, signal);
    }
}

pub fn leave_ends_to_a_program() {
    let passing = Action { handler: pass_on as *const () as usize, flags: FLAGS, ..NO_ACTION };
    for signal in ENDS {
        unsafe {
            let before = BEFORE.0.get().cast::<Action>().add(signal as usize);
            if sigaction(signal, &passing, before) == 0 && (*before).handler == IGNORED {
                as_before(signal);
            }
        }
    }
}
pub fn it_is(program: u32) {
    PROGRAM.store(program as i32, Ordering::Relaxed);
}
pub fn take_ends_again() {
    PROGRAM.store(0, Ordering::Relaxed);
    notice_ends_no_more();
}
pub fn end_of(signal: i32) {
    unsafe { sigaction(signal, &NO_ACTION, std::ptr::null_mut()) };
    raise(signal);
}
