use crate::Assumption;
use dream_base::{Diag, FxHashSet, Symbol};
use dream_sema::only_through_mut;
use dream_thir::Program;
use std::collections::BTreeMap;
use std::fmt::Write;

pub const OUTSIDE: &str = "outside ";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Seen {
    NoSuchModule,
    Read,
    NotRead,
}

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
    pub fn update(&mut self, p: &Program, assumptions: &[Assumption], accept: bool, is_whole: bool, shown: &dyn Fn(&str) -> String, state_of: impl Fn(&str, &str) -> Seen) -> Vec<Diag> {
        let mut found: BTreeMap<String, Vec<Assumption>> = BTreeMap::new();
        for a in assumptions.iter().filter(|a| p.path(a.owner).starts_with("std.") == self.of_std) {
            match a.outside.filter(|_| self.of_std) {
                None => found.entry(shown(&p.path(a.owner))).or_default().push(*a),
                Some(what) => {
                    let all = found.entry(format!("{OUTSIDE}{}", shown(&p.path(p.module_of(a.owner))))).or_default();
                    if all.iter().all(|b| b.what != what) {
                        all.push(Assumption { what, ..*a });
                    }
                }
            }
        }
        if is_whole && self.sites.keys().any(|site| !found.contains_key(site)) {
            let known: FxHashSet<String> = p.defs.ids().filter(|d| !p.has_body(*d)).map(|d| shown(&p.path(d))).collect();
            let was_seen = |site: &str| site.rmatch_indices('.').map(|(i, _)| state_of(&site[..i], &site[i + 1..])).find(|s| *s != Seen::NoSuchModule);
            self.sites.retain(|site, _| found.contains_key(site) || known.contains(site) || was_seen(site) == Some(Seen::NotRead));
        }
        let mut diags = vec![];
        for (site, all) in found {
            let mut left = self.sites.get(&site).cloned().unwrap_or_default();
            let new: Vec<&Assumption> = all.iter().filter(|a| left.iter().position(|x| *x == a.what).map(|i| left.remove(i)).is_none()).collect();
            if !new.is_empty() && !accept {
                let instead = left.first().map_or(String::new(), |x| format!(", where `{x}` is recorded"));
                diags.extend(new.iter().map(|a| {
                    if a.what.as_str() == only_through_mut::PROMISE {
                        let d = unproven(a, "E0714", format!("`{site}` needs `{}`, which is not proven{instead}", a.what));
                        let d = only_through_mut::breaches(p, a.owner).iter().take(2).fold(d, |d, b| d.label(b.at, only_through_mut::said(p, a.owner, b)));
                        return d.note("`@exclusive` needs no word of anybody where each change goes through `mut` and each value gets memory that was just allocated for it alone; where it is true for another reason, run with `--accept-assume` to record it in `dream.assume` as an assumption");
                    }
                    if a.raw {
                        let state = if a.what.as_str().contains("keeps `parts(") { "with `requires` of a function, as a value cannot keep parts of a word" } else { "with `requires` or in the `invariant` of a type" };
                        return unproven(a, "E0714", format!("`{site}` needs `{}`, which is not proven{instead}", a.what)).note(format!("state it {state}, or run with `--accept-assume` to record it in `dream.assume` as an assumption"));
                    }
                    let d = Diag::error("E0709", a.span, "this assumption is not in `dream.assume`");
                    d.note(format!("`{site}` assumes `{}`{instead}: prove it, or run with `--accept-assume` to record it", a.what))
                }));
            } else {
                let not_seen = if is_whole { vec![] } else { left };
                let mut all: Vec<Symbol> = all.iter().map(|a| a.what).chain(not_seen).collect();
                all.sort_by_key(|x| x.as_str());
                self.sites.insert(site, all);
            }
        }
        diags
    }
}

const MEANINGS: &[(&str, &str)] = &[
    ("within(", "the places of the pointer up to there belong to one object that is alive"),
    ("inside(", "the places belong to one object that is alive and may be written now: nobody holds a view of them"),
    ("ready(", "the places belong to one object that is alive, and hold values of this type"),
    ("lasting(", "the places are never given back while anything that knows them is in use, hold values of this type and may be written"),
    ("standing(", "the places are never given back while anything that knows them is in use, and may be written; what they hold is not known"),
    ("room(", "for the time of the call the places are alive and nobody else uses them, whatever else is called; what they hold is not known"),
    ("lent(", "for the time of the call the places are alive, hold values of this type and may be written, whatever else is called"),
    ("guards(", "only atomic operations touch the word, and whoever changes it takes over what the rule says of the old value and hands over what it says of the new one"),
    ("guarded(", "what the rule of the word says of this value belongs to whoever is told so"),
    ("held(", "the word has held this value, and everything was seen that whoever wrote it had done"),
    ("fixed(", "the places are never given back while anything that knows them is in use, and hold values of this type that nobody changes any more"),
    ("parts(", "this many of the parts that the word hands out, of so many in all, are held here and by nobody else"),
    ("parted(", "the places are never given back while anything that knows them is in use; whoever holds a part of the word may read them, and whoever holds all of them is alone with them"),
    ("mine(", "nobody else has the bytes: they may be written, divided, and given to somebody"),
    ("owned(", "the memory was allocated with this size and is not freed yet"),
    ("apart(", "the two parts of memory have no place in common"),
    ("alone(", "nobody else reads or writes the places while they are lent"),
    ("aligned(", "the address is a multiple of what the type needs"),
    ("carried(", "the memory holds what the other one held"),
    ("is_text(", "the bytes are UTF-8"),
    ("agreed(", "the declaration is true, which nobody can check: of a function of C all that the header of its library says, the types, who frees what, what C keeps and what a result points into; of an `asm` function what its instructions do"),
];
fn unproven(a: &Assumption, code: &'static str, message: String) -> Diag {
    let mut d = Diag::error(code, a.span, message);
    for (name, meaning) in MEANINGS.iter().filter(|m| a.what.as_str().contains(m.0)) {
        d = d.note(format!("`{})` says that {meaning}", name.trim_end_matches('(').to_owned() + "(..."));
    }
    d
}

pub fn refused(p: &Program, assumptions: &[Assumption], modules: &[String]) -> Vec<Diag> {
    let within = |a: &&Assumption| {
        let path = p.path(a.owner);
        !path.starts_with("std.") && (modules.is_empty() || modules.iter().any(|m| path.strip_prefix(m.as_str()).is_some_and(|rest| rest.starts_with('.'))))
    };
    assumptions.iter().filter(within).map(|a| unproven(a, "E0715", format!("`{}` rests on `{}`, which is not proven, and this build allows no assumptions", p.path(a.owner), a.what))).collect()
}
