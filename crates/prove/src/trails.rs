use crate::recall::{Effort, PROVER, Trail};
use dream_base::{FxHashSet, Hash128, StableHasher};
use dream_thir::{DefId, Program};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::sync::{Arc, LazyLock, Mutex};

const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const WORTH_KEEPING: u64 = 20_000;
const WORTH_A_CHANGE: u64 = 1 << 24;
const EACH_BYTE: u64 = 1 << 8;
const NARROW: &str = " 32";

pub(crate) fn write_digits(data: &[u8]) -> String {
    let mut out = String::with_capacity(data.len() * 4 / 3 + 3);
    for c in data.chunks(3) {
        let v = (c[0] as u32) << 16 | (c.get(1).copied().unwrap_or(0) as u32) << 8 | c.get(2).copied().unwrap_or(0) as u32;
        (0..=c.len()).for_each(|i| out.push(DIGITS[(v >> (18 - 6 * i) & 63) as usize] as char));
    }
    out
}
pub(crate) fn read_digits(text: &str) -> Option<Vec<u8>> {
    let value = |b: u8| match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'-' => Some(62),
        b'_' => Some(63),
        _ => None,
    };
    let mut out = Vec::with_capacity(text.len() * 3 / 4);
    for c in text.as_bytes().chunks(4) {
        let v = c.iter().try_fold(0u32, |v, b| Some(v << 6 | value(*b)? as u32))? << (6 * (4 - c.len()));
        out.extend((0..c.len() - 1).map(|i| (v >> (16 - 8 * i)) as u8));
    }
    Some(out)
}

type Text = LazyLock<Arc<str>, Box<dyn FnOnce() -> Arc<str> + Send>>;

struct Kept {
    text: Text,
    module: String,
    is_named: String,
}
impl Kept {
    fn of(&self, path: &str) -> Option<Trail> {
        let rest = path.strip_prefix(&self.module)?;
        if !self.module.is_empty() && !rest.starts_with('.') {
            return None;
        }
        Trail::decode(&read_digits(line_of(&self.text, &format!("{}{rest}", self.is_named))?)?)
    }
}

fn line_of<'t>(text: &'t str, name: &str) -> Option<&'t str> {
    let (mut low, mut high) = (0, text.len());
    while low < high {
        let middle = (low + high) / 2;
        let start = text.as_bytes()[..middle].iter().rposition(|b| *b == b'\n').map_or(0, |i| i + 1);
        let end = text.as_bytes()[start..].iter().position(|b| *b == b'\n').map_or(text.len(), |i| start + i);
        let (at, trail) = text.get(start..end)?.rsplit_once(' ')?;
        match at.cmp(name) {
            std::cmp::Ordering::Equal => return Some(trail),
            std::cmp::Ordering::Less => low = end + 1,
            std::cmp::Ordering::Greater => high = start,
        }
    }
    None
}

pub struct Trails {
    pub is_narrow: bool,
    pub worth: u64,
    pub worth_a_change: u64,
    pub around: u64,
    pub sees_all: bool,
    kept: Vec<Kept>,
    found: Mutex<BTreeMap<String, (Trail, u64)>>,
    present: Mutex<(FxHashSet<String>, FxHashSet<String>)>,
    #[cfg(test)]
    pub led: Mutex<Vec<(String, bool)>>,
}

impl Default for Trails {
    fn default() -> Trails {
        Trails { is_narrow: dream_base::word::bits() == 32, worth: WORTH_KEEPING, worth_a_change: WORTH_A_CHANGE, sees_all: true, around: 0, kept: vec![], found: Mutex::default(), present: Mutex::default(), #[cfg(test)] led: Mutex::default() }
    }
}

impl Trails {
    pub fn add(&mut self, module: &str, is_named: &str, text: impl FnOnce() -> Arc<str> + Send + 'static) {
        self.kept.push(Kept { text: LazyLock::new(Box::new(text)), module: module.into(), is_named: is_named.into() });
    }
    fn name(&self, mut path: String) -> String {
        path += if self.is_narrow { NARROW } else { "" };
        path
    }
    pub(crate) fn guard(&self, key: Hash128) -> u32 {
        StableHasher::default().hash(key).u64(PROVER).u64(self.around).finish().0 as u32
    }
    pub fn of(&self, p: &Program, d: DefId) -> Trail {
        if self.kept.is_empty() { Trail::default() } else { self.named(&p.path(d)) }
    }
    fn named(&self, path: &str) -> Trail {
        let name = self.name(path.to_owned());
        self.kept.iter().find_map(|k| k.of(&name)).unwrap_or_default()
    }
    pub(crate) fn found(&self, p: &Program, d: DefId, known: &Trail, (new, effort): (&Trail, Effort), mark: u8) {
        let left = known.without(mark).and(new.clone());
        if left != *known {
            let answers = new.won.len() + new.lost.len();
            let news = effort.searched / answers.max(1) as u64 * left.not_in(known) as u64 + if left.has_another_course(known) { effort.wasted } else { 0 };
            self.found.lock().unwrap().insert(self.name(p.path(d)), (left, news));
        }
    }
    pub(crate) fn note_what_is_there(&self, p: &Program) {
        if self.found.lock().unwrap().is_empty() {
            return;
        }
        let mut present = self.present.lock().unwrap();
        for d in p.with_bodies().filter(|d| !(p.std_is_built_in && p.is_std(*d))) {
            present.0.insert(p.path(d));
            if self.sees_all {
                present.1.insert(p.path(p.module_of(d)));
            }
        }
    }
    pub fn render(self, before: &str, is_own: impl Fn(&str) -> bool) -> Option<String> {
        let mut lines: BTreeMap<&str, String> = before.lines().filter_map(|l| l.rsplit_once(' ')).map(|(at, t)| (at, t.to_owned())).collect();
        let least = if self.worth_a_change == 0 { 0 } else { self.worth_a_change + before.len() as u64 * EACH_BYTE };
        let (found, (present, modules)) = (self.found.into_inner().unwrap(), self.present.into_inner().unwrap());
        let mut news = 0;
        for (at, (trail, new)) in found.iter().filter(|f| is_own(f.0)) {
            news += new;
            if trail.is_empty() { lines.remove(&at[..]) } else { lines.insert(at, write_digits(&trail.encode())) };
        }
        if news < least {
            return None;
        }
        lines.retain(|at, _| present.contains(at.trim_end_matches(NARROW)) || !module_of(at, &modules).is_some_and(|m| modules.contains(m)));
        let mut out = String::new();
        lines.iter().for_each(|(at, digits)| writeln!(out, "{at} {digits}").unwrap());
        (out != before).then_some(out)
    }
}

fn module_of<'a>(path: &'a str, modules: &FxHashSet<String>) -> Option<&'a str> {
    let ends = path.match_indices('.').map(|m| &path[..m.0]);
    let known = ends.filter(|m| modules.contains(*m)).last()?;
    let rest = &path[known.len() + 1..];
    let is_deeper = rest.starts_with(|c: char| c.is_lowercase()) && rest.split('<').next().unwrap().contains('.');
    (!is_deeper).then_some(known)
}
