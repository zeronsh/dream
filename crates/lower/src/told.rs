use dream_base::Diag;
use std::cell::RefCell;

thread_local! {
    static TOLD: RefCell<Option<Vec<Diag>>> = const { RefCell::new(None) };
}

struct Before(Option<Vec<Diag>>);
impl Drop for Before {
    fn drop(&mut self) {
        TOLD.set(self.0.take());
    }
}

pub fn tell(d: Diag) {
    TOLD.with_borrow_mut(|told| {
        if let Some(all) = told
            && !all.iter().any(|x| x.span == d.span && x.msg == d.msg)
        {
            all.push(d);
        }
    });
}

pub fn was_told(code: &str) -> bool {
    TOLD.with_borrow(|told| told.iter().flatten().any(|x| x.code == code))
}

pub fn apart<T>(f: impl FnOnce() -> T) -> (T, Vec<Diag>) {
    let _before = Before(TOLD.replace(Some(vec![])));
    let out = f();
    (out, TOLD.take().unwrap_or_default())
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_base::Span;

    #[test]
    fn a_warning_belongs_to_the_innermost_function_that_is_lowered() {
        let warning = |at: u32| Diag::warning("W0526", Span::new(at, at + 1), "stays");
        let places = |all: &[Diag]| all.iter().map(|d| d.span.lo).collect::<Vec<_>>();
        tell(warning(1));
        let (inner, outer) = apart(|| {
            tell(warning(2));
            let ((), inner) = apart(|| [3, 4, 3].into_iter().for_each(|at| tell(warning(at))));
            tell(warning(5));
            inner
        });
        assert_eq!((places(&inner), places(&outer)), (vec![3, 4], vec![2, 5]));
        let crashed = std::panic::catch_unwind(|| apart(|| if places(&[]).is_empty() { std::panic::resume_unwind(Box::new(())) }));
        assert!(crashed.is_err() && TOLD.take().is_none());
    }
}
