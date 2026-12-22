use crate::Assumption;
use dream_base::{Diag, FxHashSet};
use dream_thir::Program;
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Default, PartialEq, Eq, Debug)]
pub struct Ledger {
    pub sites: BTreeMap<String, usize>,
    pub of_std: bool,
}

impl Ledger {
    pub fn parse(text: &str) -> Result<Ledger, usize> {
        let mut sites = BTreeMap::new();
        for (i, line) in text.lines().enumerate().filter(|l| !l.1.trim().is_empty()) {
            let (site, count) = line.trim().rsplit_once(' ').ok_or(i + 1)?;
            sites.insert(site.trim().to_owned(), count.parse().map_err(|_| i + 1)?);
        }
        Ok(Ledger { sites, of_std: false })
    }
    pub fn render(&self) -> String {
        self.sites.iter().fold(String::new(), |mut out, (site, count)| {
            let _ = writeln!(out, "{site} {count}");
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
            let recorded = self.sites.get(&site).copied().unwrap_or(0);
            if all.len() > recorded && !accept {
                diags.extend(all[recorded..].iter().map(|a| Diag::error("E0709", a.span, "this assumption is not in `dream.assume`").note(format!("`{site}` has {recorded} recorded: prove it, or run with `--accept-assume` to record it"))));
            } else {
                self.sites.insert(site, all.len());
            }
        }
        diags
    }
}
