use crate::cx::{ConstKey, Image};
use dream_base::{FxHashMap, FxHashSet};
use dream_thir::reads::Reads;
use std::sync::{Arc, Condvar, Mutex};

type Made = (Image, Arc<Reads>);

pub(crate) struct Within {
    pub key: ConstKey,
    pub is_owner: bool,
    pub above: Option<Arc<Within>>,
}
fn chain(from: Option<&Within>) -> impl Iterator<Item = &Within> {
    std::iter::successors(from, |w| w.above.as_deref())
}
fn owned(from: Option<&Within>) -> impl Iterator<Item = ConstKey> {
    chain(from).filter(|w| w.is_owner).map(|w| w.key)
}
pub(crate) fn is_within(from: Option<&Within>, key: ConstKey) -> bool {
    chain(from).any(|w| w.key == key)
}

#[derive(Default)]
struct State {
    done: FxHashMap<ConstKey, Made>,
    needs: FxHashMap<ConstKey, Vec<ConstKey>>,
}
impl State {
    fn would_wait_for_itself(&self, from: ConstKey, within: Option<&Within>) -> bool {
        let own: FxHashSet<ConstKey> = owned(within).collect();
        let (mut seen, mut open) = (FxHashSet::from_iter([from]), vec![from]);
        while let Some(at) = open.pop() {
            if own.contains(&at) {
                return true;
            }
            open.extend(self.needs.get(&at).into_iter().flatten().filter(|k| seen.insert(**k)));
        }
        false
    }
    fn begin(&mut self, asks: Option<ConstKey>, key: ConstKey) {
        if let Some(needs) = asks.and_then(|k| self.needs.get_mut(&k)) {
            needs.push(key);
        }
    }
    fn end(&mut self, asks: Option<ConstKey>, key: ConstKey) {
        if let Some(needs) = asks.and_then(|k| self.needs.get_mut(&k))
            && let Some(at) = needs.iter().rposition(|k| *k == key)
        {
            needs.swap_remove(at);
        }
    }
}

#[derive(Default)]
pub struct Images {
    state: Mutex<State>,
    made: Condvar,
}

struct Making<'a> {
    images: &'a Images,
    asks: Option<ConstKey>,
    key: ConstKey,
    is_owner: bool,
}
impl Drop for Making<'_> {
    fn drop(&mut self) {
        let mut state = self.images.state.lock().unwrap();
        state.end(self.asks, self.key);
        if self.is_owner {
            state.needs.remove(&self.key);
            self.images.made.notify_all();
        }
    }
}

impl Images {
    pub fn each(&self, mut see: impl FnMut(ConstKey, &Reads)) {
        self.state.lock().unwrap().done.iter().for_each(|(k, i)| see(*k, &i.1));
    }
    pub fn forget(&self, key: &ConstKey) {
        self.state.lock().unwrap().done.remove(key);
    }
    pub(crate) fn get_or_make(&self, within: Option<&Within>, key: ConstKey, make: impl FnOnce(bool) -> Made) -> (Made, bool) {
        let mut state = self.state.lock().unwrap();
        if let Some(known) = state.done.get(&key) {
            return (known.clone(), true);
        }
        let asks = owned(within).next();
        while state.needs.contains_key(&key) && !state.would_wait_for_itself(key, within) {
            state.begin(asks, key);
            state = self.made.wait(state).unwrap();
            state.end(asks, key);
            if let Some(known) = state.done.get(&key) {
                return (known.clone(), true);
            }
        }
        let is_owner = !state.needs.contains_key(&key);
        if is_owner {
            state.needs.insert(key, vec![]);
        }
        state.begin(asks, key);
        drop(state);
        let making = Making { images: self, asks, key, is_owner };
        let new = make(is_owner);
        let made = self.state.lock().unwrap().done.entry(key).or_insert(new).clone();
        drop(making);
        (made, false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_thir::DefId;
    use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

    fn key(n: u32) -> ConstKey {
        (DefId(n), &[], 0)
    }
    fn nothing() -> Made {
        (Ok(Arc::default()), Arc::default())
    }

    #[test]
    fn what_several_threads_ask_for_is_made_once() {
        for _ in 0..50 {
            let (images, made) = (Images::default(), AtomicU32::new(0));
            std::thread::scope(|s| {
                for _ in 0..6 {
                    s.spawn(|| {
                        images.get_or_make(None, key(1), |_| {
                            std::thread::yield_now();
                            made.fetch_add(1, Relaxed);
                            nothing()
                        })
                    });
                }
            });
            assert_eq!(made.load(Relaxed), 1);
        }
    }

    #[test]
    fn constants_that_need_each_other_do_not_wait_for_each_other() {
        fn make(images: &Images, within: Option<&Arc<Within>>, n: u32) {
            if is_within(within.map(|w| &**w), key(n)) {
                return;
            }
            _ = images.get_or_make(within.map(|w| &**w), key(n), |is_owner| {
                let here = Arc::new(Within { key: key(n), is_owner, above: within.cloned() });
                std::thread::yield_now();
                std::thread::scope(|s| _ = s.spawn(|| make(images, Some(&here), (n + 1) % 5)));
                nothing()
            });
        }
        for _ in 0..50 {
            let images = Images::default();
            std::thread::scope(|s| (0..5).for_each(|n| _ = s.spawn({ let images = &images; move || make(images, None, n) })));
            assert!(images.state.lock().unwrap().needs.is_empty());
        }
    }

    #[test]
    fn a_long_chain_is_known_by_its_last_link_only() {
        fn make(images: &Images, within: Option<&Arc<Within>>, n: u32) {
            _ = images.get_or_make(within.map(|w| &**w), key(n), |is_owner| {
                assert!(images.state.lock().unwrap().needs.values().all(|n| n.len() < 2));
                let here = Arc::new(Within { key: key(n), is_owner, above: within.cloned() });
                if n < 60 {
                    make(images, Some(&here), n + 1);
                }
                nothing()
            });
        }
        let images = Images::default();
        make(&images, None, 0);
        assert_eq!(images.state.lock().unwrap().done.len(), 61);
        assert!(images.state.lock().unwrap().needs.is_empty());
    }

    #[test]
    fn who_waits_goes_on_when_the_other_one_fails() {
        let images = Images::default();
        std::thread::scope(|s| {
            let failed = s.spawn(|| images.get_or_make(None, key(1), |_| panic!("on purpose")).1);
            assert!(failed.join().is_err());
            assert!(!s.spawn(|| images.get_or_make(None, key(1), |_| nothing()).1).join().unwrap());
        });
    }
}
