use std::ffi::c_void;
use std::io::Write as _;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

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
const OUTPUT: u32 = -11i32 as u32;
const TAKES: u32 = 0x4 | 0x1;
const UNCHANGED: u32 = u32::MAX;

pub fn columns() -> Option<usize> {
    let mut screen = Screen::default();
    let told = unsafe { GetConsoleScreenBufferInfo(GetStdHandle(ERRORS), &mut screen) };
    let [left, _, right, _] = screen.window;
    Some((right - left) as usize + 1).filter(|_| told != 0 && right > left)
}

pub fn is_in_front() -> bool {
    true
}

fn own_console() -> Option<(Handle, u32)> {
    [ERRORS, OUTPUT].into_iter().find_map(|which| {
        let mut mode = 0;
        let console = unsafe { GetStdHandle(which) };
        let is_console = unsafe { GetConsoleMode(console, &mut mode) } != 0;
        is_console.then_some((console, mode))
    })
}

static TAKES_ESCAPES: OnceLock<bool> = OnceLock::new();
static BEFORE: AtomicU32 = AtomicU32::new(UNCHANGED);

pub fn takes_escapes() -> bool {
    *TAKES_ESCAPES.get_or_init(|| {
        let Some((console, mode)) = own_console() else { return true };
        if mode & TAKES == TAKES {
            return true;
        }
        let is_changed = unsafe { SetConsoleMode(console, mode | TAKES) } != 0;
        if is_changed {
            BEFORE.store(mode, Ordering::SeqCst);
        }
        is_changed
    })
}
pub fn put_back() {
    let before = BEFORE.load(Ordering::SeqCst);
    set(before, before);
}
pub fn take_again() {
    let before = BEFORE.load(Ordering::SeqCst);
    set(before, before | TAKES);
}
fn set(before: u32, mode: u32) {
    if before != UNCHANGED
        && let Some((console, _)) = own_console()
    {
        unsafe { SetConsoleMode(console, mode) };
    }
}

pub fn put(text: &[u8]) {
    let _ = std::io::stderr().write_all(text);
}

unsafe extern "system" fn on_an_end(_: u32) -> Bool {
    crate::progress::leave_no_line();
    put_back();
    0
}

pub fn notice_ends() {
    unsafe { SetConsoleCtrlHandler(Some(on_an_end), 1) };
}
pub fn notice_ends_no_more() {
    unsafe { SetConsoleCtrlHandler(Some(on_an_end), 0) };
}

unsafe extern "system" fn is_not_for_us(_: u32) -> Bool {
    1
}
pub fn leave_ends_to_a_program() {
    unsafe { SetConsoleCtrlHandler(Some(is_not_for_us), 1) };
}
pub fn it_is(_program: u32) {}
pub fn take_ends_again() {
    unsafe { SetConsoleCtrlHandler(Some(is_not_for_us), 0) };
}
