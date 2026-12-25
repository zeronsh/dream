use crate::hash::hash_bytes;
use crate::{FxHashMap, FxHashSet, Symbol, Text};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Clone, Copy)]
pub enum Hint {
    Member { of: Symbol },
    Name { module: u64 },
    Anywhere { name: Symbol },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Sort {
    Type,
    Value,
    Any,
}

pub trait Hints: Send + Sync {
    fn offer(&self, hint: Hint, to: &mut dyn FnMut(&str, Symbol, Sort));
    fn fingerprint(&self) -> u64;
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct NotChecked {
    pub items: u32,
    pub files: u32,
}

#[derive(Default)]
pub struct Unread {
    pub hints: Option<Box<dyn Hints>>,
    pub is_a_part: bool,
    pub makes_more: bool,
    pub written: FxHashMap<PathBuf, Text>,
    names: FxHashSet<u64>,
    members: FxHashSet<u64>,
    modules: FxHashSet<u64>,
    absent: FxHashSet<u64>,
    with_impls: FxHashSet<u64>,
    pub not_checked: NotChecked,
    is_missed: AtomicBool,
    is_asked: AtomicBool,
}

fn both(a: u64, b: u64) -> u64 {
    (a ^ b.rotate_left(23)).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

impl Unread {
    pub fn of_a_part(written: FxHashMap<PathBuf, Text>, not_checked: NotChecked) -> Unread {
        Unread { is_a_part: true, written, not_checked, ..Unread::default() }
    }
    pub fn name(&mut self, module: u64, name: u64) {
        self.names.insert(both(module, name));
        self.modules.insert(module);
    }
    pub fn member(&mut self, of: u64, name: u64) {
        self.members.insert(both(of, name));
    }
    pub fn has_impls(&mut self, module: u64) {
        self.with_impls.insert(module);
    }
    pub fn module(&mut self, path: &str) {
        let ends = path.match_indices('.').map(|(i, _)| i).chain([path.len()]);
        self.absent.extend(ends.map(|i| hash_bytes(&path.as_bytes()[..i])));
    }
    pub fn may_hold(&self, module: &str, site: &str) -> bool {
        let name = |x: &str| hash_bytes(x.split(['<', ' ']).next().unwrap_or(x).as_bytes());
        let module = hash_bytes(module.as_bytes());
        let mut parts = site.split('.');
        let first = name(parts.next().unwrap_or(""));
        let last = parts.last();
        let is_unknown = self.is_a_part && self.hints.is_none();
        let is_within = |last: &str| self.with_impls.contains(&module) || self.members.contains(&both(first, name(last)));
        is_unknown || self.absent.contains(&module) || self.names.contains(&both(module, first)) || last.is_some_and(is_within)
    }
    pub fn is_missed(&self) -> bool {
        self.is_missed.load(Ordering::Relaxed)
    }
    pub fn hints_given(&self) -> Option<u64> {
        self.hints.as_ref().filter(|_| self.is_asked.load(Ordering::Relaxed)).map(|h| h.fingerprint())
    }
    fn note(&self, is_missed: bool) {
        if is_missed {
            self.is_missed.store(true, Ordering::Relaxed);
        }
    }
    pub fn offer(&self, hint: Hint, mut to: impl FnMut(&str, Symbol, Sort)) {
        if let Some(hints) = &self.hints {
            self.is_asked.store(true, Ordering::Relaxed);
            hints.offer(hint, &mut to);
        }
    }
    #[inline]
    pub fn looked_up(&self, module: u64, name: Symbol) {
        if !self.names.is_empty() {
            self.note(self.names.contains(&both(module, name.stable_hash())));
        }
    }
    pub fn asked_for_module(&self, path: &str) {
        self.note(self.absent.contains(&hash_bytes(path.as_bytes())));
    }
    #[inline]
    pub fn asked_for_member(&self, of: Symbol, name: Symbol) {
        if !self.members.is_empty() {
            self.note(self.members.contains(&both(of.stable_hash(), name.stable_hash())));
        }
    }
    pub fn looked_for_everywhere(&self) {
        self.note(self.is_a_part);
    }
    pub fn listed(&self, module: &str) {
        self.note(self.modules.contains(&hash_bytes(module.as_bytes())));
    }
}
