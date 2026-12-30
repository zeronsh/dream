use std::cell::{Cell, RefCell};
use std::marker::PhantomData;
use std::panic::{AssertUnwindSafe, PanicHookInfo, catch_unwind};
use std::sync::{Mutex, OnceLock};

thread_local! {
    static CAUGHT: RefCell<Option<String>> = const { RefCell::new(None) };
}

type LastResort = Box<dyn FnOnce(&str) + Send>;
static LAST_RESORT: Mutex<Option<LastResort>> = Mutex::new(None);

pub fn on_crash(f: impl FnOnce(&str) + Send + 'static) {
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

type Worked = (*const str, &'static str);
thread_local!(static WITHIN: Cell<Option<Worked>> = const { Cell::new(None) });
static BROKEN: OnceLock<Option<(String, String)>> = OnceLock::new();

pub struct Within<'a>(Option<Worked>, PhantomData<&'a str>);
impl Drop for Within<'_> {
    #[inline]
    fn drop(&mut self) {
        WITHIN.set(self.0);
    }
}

#[inline]
pub fn within<'a>(function: &'a str, stage: &'static str) -> Within<'a> {
    let lent = Within(WITHIN.replace(Some((function, stage))), PhantomData);
    if let Some((broken, at)) = BROKEN.get_or_init(broken_on_purpose) {
        assert!(broken != function || at != stage, "`{function}` is broken on purpose at `{stage}`");
    }
    lent
}

fn broken_on_purpose() -> Option<(String, String)> {
    let asked = std::env::var("DREAM_BREAK").ok()?;
    let (stage, function) = asked.split_once(':')?;
    Some((function.into(), stage.into()))
}

#[derive(Clone, Copy)]
pub struct Lent(Option<Worked>);
unsafe impl Send for Lent {}
impl Lent {
    pub fn here() -> Lent {
        Lent(WITHIN.get())
    }
    pub fn within<T>(self, run: impl FnOnce() -> T) -> T {
        let _before = Within(WITHIN.replace(self.0), PhantomData);
        run()
    }
}

pub fn blamed() -> Option<String> {
    WITHIN.get().map(|(function, _)| unsafe { &*function }.to_owned())
}

pub fn is_for_users() -> bool {
    !cfg!(debug_assertions) && std::env::var_os("DREAM_VERIFY").is_none_or(|v| v.is_empty())
}

pub fn checks_itself() -> bool {
    static ANSWER: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ANSWER.get_or_init(|| match std::env::var("DREAM_VERIFY").as_deref() {
        Err(_) | Ok("") => cfg!(debug_assertions),
        Ok(v) => v != "0",
    })
}
