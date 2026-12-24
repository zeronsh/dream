use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

#[repr(C)]
pub struct Tally { _hidden: [u8; 0] }

#[link(name = "tally")]
unsafe extern "C" {
    fn tally_new() -> *mut Tally;
    fn tally_add(t: *mut Tally, word: *const u8, word_len: usize, result: *mut u64) -> i32;
    fn tally_word(t: *const Tally, i: usize, result_len: *mut usize) -> *const u8;
    fn tally_risky(t: *mut Tally, at: usize, result: *mut u64) -> i32;
    fn tally_on_panic(tell: Option<unsafe extern "C" fn(*const std::ffi::c_char)>);
    fn tally_free(t: *mut Tally);
}

static HEARD: AtomicUsize = AtomicUsize::new(0);
unsafe extern "C" fn hear(text: *const std::ffi::c_char) {
    let text = unsafe { std::ffi::CStr::from_ptr(text) }.to_str().unwrap();
    assert!(text.starts_with("panic: "), "{text}");
    HEARD.fetch_add(1, Relaxed);
}

struct Owned(*mut Tally);
impl Owned {
    fn add(&mut self, word: &str) -> Result<u64, i32> {
        let mut n = 0;
        match unsafe { tally_add(self.0, word.as_ptr(), word.len(), &mut n) } {
            0 => Ok(n),
            code => Err(code),
        }
    }
    fn risky(&mut self, at: usize) -> Result<u64, i32> {
        let mut n = 0;
        match unsafe { tally_risky(self.0, at, &mut n) } {
            0 => Ok(n),
            code => Err(code),
        }
    }
    fn word(&self, i: usize) -> &str {
        let mut len = 0;
        unsafe {
            let at = tally_word(self.0, i, &mut len);
            std::str::from_utf8(std::slice::from_raw_parts(at, len)).unwrap()
        }
    }
}
impl Drop for Owned {
    fn drop(&mut self) {
        unsafe { tally_free(self.0) }
    }
}

fn main() {
    let mut t = Owned(unsafe { tally_new() });
    for i in 0..3000 {
        assert_eq!(t.add(&format!("word{}", i % 30)), Ok(i / 30 + 1));
    }
    assert_eq!(t.add(""), Err(1));
    assert_eq!(t.word(29), "word29");
    unsafe { tally_on_panic(Some(hear)) }
    std::thread::scope(|all| {
        for _ in 0..4 {
            all.spawn(|| {
                for _ in 0..200 {
                    let mut t = Owned(unsafe { tally_new() });
                    t.add("one").unwrap();
                    assert_eq!(t.risky(0), Ok(1));
                    assert_eq!(t.risky(9), Err(-1));
                    assert_eq!(t.add("two"), Err(-1));
                }
            });
        }
    });
    assert_eq!(HEARD.load(Relaxed), 1600);
    println!("ok");
}
