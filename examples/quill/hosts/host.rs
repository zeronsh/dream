use std::ffi::{CStr, c_char, c_void};
use std::sync::Mutex;
use std::time::Instant;

#[repr(C)]
struct HostCall {
    call: extern "C" fn(*const f64, usize, *mut c_void) -> f64,
    user: *mut c_void,
}

#[link(name = "quill")]
unsafe extern "C" {
    fn quill_new() -> *mut c_void;
    fn quill_free(q: *mut c_void);
    fn quill_load(q: *mut c_void, source: *const u8, len: usize) -> i32;
    fn quill_show(q: *mut c_void, source: *const u8, len: usize, result: *mut *const u8, result_len: *mut usize) -> i32;
    fn quill_call(q: *mut c_void, name: *const u8, len: usize, given: *const f64, count: usize, result: *mut f64) -> i32;
    fn quill_define(q: *mut c_void, name: *const u8, len: usize, takes: u32, call: HostCall);
    fn quill_problem(q: *const c_void, len: *mut usize) -> *const u8;
    fn quill_on_panic(tell: Option<extern "C" fn(*const c_char)>);
}

static HEARD: Mutex<String> = Mutex::new(String::new());

extern "C" fn hear(text: *const c_char) {
    HEARD.lock().unwrap().push_str(&unsafe { CStr::from_ptr(text) }.to_string_lossy());
}

extern "C" fn rounded(given: *const f64, count: usize, user: *mut c_void) -> f64 {
    assert_eq!(count, 1);
    unsafe { *user.cast::<u32>() += 1 };
    (unsafe { *given } + 0.5).floor()
}

struct Quill {
    at: *mut c_void,
}

unsafe impl Send for Quill {}

impl Quill {
    fn new() -> Quill {
        Quill { at: unsafe { quill_new() } }
    }
    fn check(&self, code: i32) -> Result<(), String> {
        match code {
            0 => Ok(()),
            -1 => Err("given up".into()),
            _ => {
                let mut len = 0;
                let at = unsafe { quill_problem(self.at, &mut len) };
                Err(String::from_utf8(unsafe { std::slice::from_raw_parts(at, len) }.to_vec()).unwrap())
            }
        }
    }
    fn load(&mut self, text: &str) -> Result<(), String> {
        self.check(unsafe { quill_load(self.at, text.as_ptr(), text.len()) })
    }
    fn show(&mut self, text: &str) -> Result<&str, String> {
        let (mut at, mut len) = (std::ptr::null(), 0);
        self.check(unsafe { quill_show(self.at, text.as_ptr(), text.len(), &mut at, &mut len) })?;
        Ok(std::str::from_utf8(unsafe { std::slice::from_raw_parts(at, len) }).unwrap())
    }
    fn call(&mut self, name: &str, given: &[f64]) -> Result<f64, String> {
        let mut answer = 0.0;
        self.check(unsafe { quill_call(self.at, name.as_ptr(), name.len(), given.as_ptr(), given.len(), &mut answer) })?;
        Ok(answer)
    }
}

impl Drop for Quill {
    fn drop(&mut self) {
        unsafe { quill_free(self.at) }
    }
}

fn main() {
    let script = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    unsafe { quill_on_panic(Some(hear)) };
    let mut rounds = 0u32;
    let mut q = Quill::new();
    unsafe { quill_define(q.at, "round".as_ptr(), 5, 1, HostCall { call: rounded, user: (&raw mut rounds).cast() }) };
    q.load(&script).unwrap();
    assert_eq!(q.call("fib", &[20.0]), Ok(6765.0));
    assert_eq!(q.call("area", &[2.5, 1.7]), Ok(4.3));
    assert_eq!(q.show("greeting + \" Zoë\""), Ok("hello Zoë"));
    assert_eq!(q.load("1 +"), Err("line 1: the text ends too early".into()));

    let several: Vec<_> = (0..4u32)
        .map(|i| {
            let mut own = Quill::new();
            std::thread::spawn(move || {
                own.load(&format!("fn times(n) {{ n * {i} }}")).unwrap();
                (0..1000).map(|n| own.call("times", &[n as f64]).unwrap()).sum::<f64>()
            })
        })
        .collect();
    for (i, thread) in several.into_iter().enumerate() {
        assert_eq!(thread.join().unwrap(), 499_500.0 * i as f64);
    }
    assert!(std::panic::catch_unwind(|| panic!("of the host")).is_err());
    assert_eq!(*HEARD.lock().unwrap(), "");

    q.load("fn one() { 1 }").unwrap();
    let begun = Instant::now();
    for _ in 0..1_000_000 {
        q.call("one", &[]).unwrap();
    }
    eprintln!("Rust: a call {} ns", begun.elapsed().as_millis());
    drop(q);
    assert_eq!(rounds, 1);
    println!("ok");
}
