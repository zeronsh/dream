use crate::FxHashMap;
use crate::alloc::apart;
use crate::lock::Lock;
use std::ffi::OsString;
use std::hash::BuildHasherDefault;
use std::path::Path;
use std::sync::atomic::{AtomicU32, Ordering};

const CLOSED: u32 = 0;
static ROUND: AtomicU32 = AtomicU32::new(CLOSED);
static ROUNDS: AtomicU32 = AtomicU32::new(CLOSED);

pub struct WhileOpen(());
impl Drop for WhileOpen {
    fn drop(&mut self) {
        ROUND.store(CLOSED, Ordering::SeqCst);
    }
}

#[must_use]
pub fn while_nobody_edits_the_project() -> WhileOpen {
    ROUND.store(ROUNDS.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
    WhileOpen(())
}

pub struct Known<V>(Lock<(u32, FxHashMap<OsString, V>)>);

impl<V: Clone> Known<V> {
    pub const fn new() -> Known<V> {
        Known(Lock::new((CLOSED, FxHashMap::with_hasher(BuildHasherDefault::new()))))
    }
    pub fn of<E>(&self, path: &Path, look: impl FnOnce() -> Result<V, E>) -> Result<V, E> {
        if let Some(known) = self.get(path) {
            return Ok(known);
        }
        let found = look()?;
        self.note(path, found.clone());
        Ok(found)
    }
    pub fn get(&self, path: &Path) -> Option<V> {
        let all = self.0.lock();
        all.1.get(path.as_os_str()).filter(|_| all.0 == ROUND.load(Ordering::SeqCst)).cloned()
    }
    pub fn note(&self, path: &Path, found: V) {
        let round = ROUND.load(Ordering::SeqCst);
        if round == CLOSED {
            return;
        }
        apart(|| {
            let mut all = self.0.lock();
            if all.0 != round {
                *all = (round, FxHashMap::default());
            }
            all.1.insert(path.as_os_str().to_owned(), found);
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_path_is_looked_at_once_while_it_is_open_and_each_time_otherwise() {
        static LENGTHS: Known<usize> = Known::new();
        let mut looks = 0;
        let mut ask = |path: &str, answer: Result<usize, ()>| {
            let mut looked = false;
            let said = LENGTHS.of(Path::new(path), || {
                looked = true;
                answer
            });
            looks += looked as usize;
            (said, looks)
        };
        assert_eq!([ask("a", Ok(1)), ask("a", Ok(2))], [(Ok(1), 1), (Ok(2), 2)]);
        let open = while_nobody_edits_the_project();
        assert_eq!([ask("a", Err(())), ask("a", Ok(3)), ask("a", Ok(4)), ask("b", Ok(5))], [(Err(()), 3), (Ok(3), 4), (Ok(3), 4), (Ok(5), 5)]);
        drop(open);
        assert_eq!(ask("a", Ok(6)), (Ok(6), 6));
        let _open = while_nobody_edits_the_project();
        assert_eq!([ask("a", Ok(7)), ask("a", Ok(8))], [(Ok(7), 7), (Ok(7), 7)]);
    }
}
