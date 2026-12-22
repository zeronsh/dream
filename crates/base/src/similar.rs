use crate::symbol::{Symbol, sym};

pub struct Closest<'a> {
    want: &'a str,
    best: Option<(usize, Symbol)>,
}
impl<'a> Closest<'a> {
    pub fn new(want: &'a str) -> Closest<'a> {
        Closest { want, best: None }
    }
    pub fn offer(&mut self, s: Symbol) {
        if s.as_str().contains('#') {
            return;
        }
        let limit = self.want.len() / 3;
        let d = edit_distance(self.want, s.as_str(), limit);
        if d <= limit && s != sym::EMPTY && s.as_str() != self.want && self.best.is_none_or(|(b, t)| d < b || d == b && s.as_str() < t.as_str()) {
            self.best = Some((d, s));
        }
    }
    pub fn get(&self) -> Option<Symbol> {
        self.best.map(|b| b.1)
    }
}
fn edit_distance(a: &str, b: &str, limit: usize) -> usize {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len().abs_diff(b.len()) > limit {
        return limit + 1;
    }
    if a.eq_ignore_ascii_case(b) {
        return 0;
    }
    let mut prev2: Vec<usize> = vec![0; b.len() + 1];
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut cur = vec![i; b.len() + 1];
        for j in 1..=b.len() {
            cur[j] = (prev[j] + 1).min(cur[j - 1] + 1).min(prev[j - 1] + (a[i - 1] != b[j - 1]) as usize);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                cur[j] = cur[j].min(prev2[j - 2] + 1);
            }
        }
        prev2 = std::mem::replace(&mut prev, cur);
    }
    prev[b.len()]
}
