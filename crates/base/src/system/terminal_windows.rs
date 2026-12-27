use std::ffi::c_void;
use std::io::Write as _;
use std::ptr::null_mut;

type Handle = *mut c_void;
type Bool = i32;

#[repr(C)]
#[derive(Default)]
struct Screen {
    size: [i16; 2],
    cursor: [i16; 2],
    attributes: u16,
    window: [i16; 4],
    largest: [i16; 2],
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn GetStdHandle(which: u32) -> Handle;
    fn GetConsoleMode(console: Handle, mode: *mut u32) -> Bool;
    fn SetConsoleMode(console: Handle, mode: u32) -> Bool;
    fn GetConsoleScreenBufferInfo(console: Handle, into: *mut Screen) -> Bool;
    fn SetConsoleCtrlHandler(handler: Option<unsafe extern "system" fn(u32) -> Bool>, add: Bool) -> Bool;
}

const ERRORS: u32 = -12i32 as u32;
const PROCESSES_ESCAPES: u32 = 0x4 | 0x1;

pub fn columns() -> Option<usize> {
    let mut screen = Screen::default();
    let told = unsafe { GetConsoleScreenBufferInfo(GetStdHandle(ERRORS), &mut screen) };
    let [left, _, right, _] = screen.window;
    Some((right - left) as usize + 1).filter(|_| told != 0 && right > left)
}

pub fn is_in_front() -> bool {
    true
}

pub fn knows_escapes() -> bool {
    if std::env::var_os("TERM").is_some_and(|t| t == "dumb") {
        return false;
    }
    unsafe {
        let console = GetStdHandle(ERRORS);
        let mut mode = 0;
        if console == null_mut() || GetConsoleMode(console, &mut mode) == 0 {
            return true;
        }
        mode & PROCESSES_ESCAPES == PROCESSES_ESCAPES || SetConsoleMode(console, mode | PROCESSES_ESCAPES) != 0
    }
}

pub fn put(text: &[u8]) {
    let _ = std::io::stderr().write_all(text);
}

unsafe extern "system" fn on_an_end(_: u32) -> Bool {
    crate::progress::leave_no_line();
    0
}

pub fn notice_ends() {
    unsafe { SetConsoleCtrlHandler(Some(on_an_end), 1) };
}
pub fn notice_ends_no_more() {
    unsafe { SetConsoleCtrlHandler(Some(on_an_end), 0) };
}
