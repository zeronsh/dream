use std::cell::RefCell;
use std::panic::{AssertUnwindSafe, PanicHookInfo, catch_unwind};
use std::sync::Mutex;

thread_local! {
    static CAUGHT: RefCell<Option<String>> = const { RefCell::new(None) };
}

type LastResort = Box<dyn FnOnce() + Send>;
static LAST_RESORT: Mutex<Option<LastResort>> = Mutex::new(None);

pub fn on_crash(f: impl FnOnce() + Send + 'static) {
    *LAST_RESORT.lock().unwrap_or_else(|e| e.into_inner()) = Some(Box::new(f));
}
pub fn last_resort() -> Option<LastResort> {
    LAST_RESORT.lock().unwrap_or_else(|e| e.into_inner()).take()
}

pub fn catch<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    let outer = CAUGHT.replace(Some(String::new()));
    let r = catch_unwind(AssertUnwindSafe(f));
    let why = CAUGHT.replace(outer).unwrap_or_default();
    r.map_err(|_| why)
}

pub fn note(info: &PanicHookInfo) -> bool {
    if cfg!(panic = "abort") {
        return false;
    }
    CAUGHT.with_borrow_mut(|c| {
        if let Some(why) = c {
            *why = info.to_string();
        }
        c.is_some() && cfg!(panic = "unwind")
    })
}

pub fn checks_itself() -> bool {
    static ANSWER: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ANSWER.get_or_init(|| match std::env::var("DREAM_VERIFY").as_deref() {
        Err(_) | Ok("") => cfg!(debug_assertions),
        Ok(v) => v != "0",
    })
}
