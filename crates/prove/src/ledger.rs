use crate::Assumption;
use dream_base::{Diag, FxHashSet, Symbol};
use dream_thir::Program;
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Default, PartialEq, Eq, Debug)]
pub struct Ledger {
    pub sites: BTreeMap<String, Vec<Symbol>>,
    pub of_std: bool,
}

impl Ledger {
    pub fn parse(text: &str) -> Ledger {
        let mut sites: BTreeMap<String, Vec<Symbol>> = BTreeMap::new();
        for (site, what) in text.lines().filter_map(|l| l.split_once(": ")) {
            sites.entry(site.trim().to_owned()).or_default().push(Symbol::intern(what.trim()));
        }
        Ledger { sites, of_std: false }
    }
    pub fn render(&self) -> String {
        self.sites.iter().flat_map(|(site, all)| all.iter().map(move |what| (site, what))).fold(String::new(), |mut out, (site, what)| {
            let _ = writeln!(out, "{site}: {what}");
            out
        })
    }
    pub fn update(&mut self, p: &Program, assumptions: &[Assumption], accept: bool) -> Vec<Diag> {
        let mut found: BTreeMap<String, Vec<&Assumption>> = BTreeMap::new();
        for a in assumptions.iter().filter(|a| p.path(a.owner).starts_with("std.") == self.of_std) {
            found.entry(p.path(a.owner)).or_default().push(a);
        }
        if self.sites.keys().any(|site| !found.contains_key(site)) {
            let known: FxHashSet<String> = p.defs.iter_enumerated().map(|(d, _)| d).filter(|d| p.body(*d).is_none()).map(|d| p.path(d)).collect();
            self.sites.retain(|site, _| found.contains_key(site) || known.contains(site));
        }
        let mut diags = vec![];
        for (site, all) in found {
            let mut left = self.sites.get(&site).cloned().unwrap_or_default();
            let new: Vec<&&Assumption> = all.iter().filter(|a| left.iter().position(|x| *x == a.what).map(|i| left.remove(i)).is_none()).collect();
            if !new.is_empty() && !accept {
                let instead = left.first().map_or(String::new(), |x| format!(", where `{x}` is recorded"));
                diags.extend(new.iter().map(|a| {
                    let d = Diag::error("E0709", a.span, "this assumption is not in `dream.assume`");
                    d.note(format!("`{site}` assumes `{}`{instead}: prove it, or run with `--accept-assume` to record it", a.what))
                }));
            } else {
                let mut all: Vec<Symbol> = all.iter().map(|a| a.what).collect();
                all.sort_by_key(|x| x.as_str());
                self.sites.insert(site, all);
            }
        }
        diags
    }
}
