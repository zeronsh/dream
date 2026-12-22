use std::cell::RefCell;
use std::panic::{AssertUnwindSafe, PanicHookInfo, catch_unwind};

thread_local! {
    static CAUGHT: RefCell<Option<String>> = const { RefCell::new(None) };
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
