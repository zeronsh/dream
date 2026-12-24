use crate::cli::Options;
use crate::frontend::Checked;
use crate::manage::Whole;
use dream_package::DESCRIPTION;
use dream_base::{FxHashMap, similar::Closest};
use dream_thir::Assumption;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;

#[derive(Default)]
struct Module<'a> {
    stated: usize,
    proven: usize,
    open: Vec<&'a Assumption>,
    outside: BTreeMap<&'static str, usize>,
}

fn row(out: &mut String, name: &str, width: usize, numbers: [&dyn std::fmt::Display; 4]) {
    let [stated, proven, open, outside] = numbers;
    let _ = writeln!(out, "{name:width$}  {stated:>7}  {proven:>7}  {open:>7}  {outside:>7}");
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let is_about_std = o.inputs.is_empty() && !["src/main.dream", "main.dream", DESCRIPTION].iter().any(|p| Path::new(p).is_file());
    let whole = if is_about_std { None } else { Some(Whole::of(o)?) };
    let of_packages = whole.as_ref().filter(|w| w.uses_packages() && (o.accept || o.words.iter().any(|n| w.members().iter().any(|m| !m.is_ours && m.name == *n))));
    if let Some(whole) = of_packages {
        if let Some(odd) = o.words.iter().find(|n| !whole.members().iter().any(|m| !m.is_ours && m.name == **n)) {
            return Err(format!("this program uses no package `{odd}`"));
        }
        whole.show(&o.words, o.accept)?;
        return Ok(ExitCode::SUCCESS);
    }
    if o.accept {
        return Err("this program uses no packages, so there is nothing to accept".into());
    }
    let checked = match &whole {
        Some(whole) => &whole.checked,
        None => &Checked::std()?,
    };
    let index = checked.index();
    let p = index.program;
    let own = checked.has_a_program();
    let mut all = if own { dream_prove::conditions_of_trusted(p) } else { dream_prove::conditions_of_std(p) };
    all.assumed.extend(dream_prove::assumed_by_word(p, (0..p.defs.len() as u32).map(dream_thir::DefId).filter(|d| p.is_std(*d) != own)));
    let mut modules: BTreeMap<String, Module> = BTreeMap::new();
    for (name, [stated, proven]) in &all.by_module {
        let packages = &index.sources.packages;
        let of_program = packages.member_of(name).filter(|m| packages.merged && m.program.is_some()).map_or(String::new(), |m| format!(" of {}", m.from));
        let m = modules.entry(packages.plain(name).into_owned() + &of_program).or_default();
        (m.stated, m.proven) = (*stated, *proven);
    }
    for a in &all.assumed {
        let m = modules.entry(index.path_and_program(p.module_of(a.owner))).or_default();
        match a.outside {
            Some(what) => *m.outside.entry(what.as_str()).or_default() += 1,
            None => m.open.push(a),
        }
    }
    if modules.is_empty() && (o.words.is_empty() || whole.as_ref().is_none_or(|w| !w.uses_packages())) {
        println!("nothing in this program is `@trusted`: all of it is checked");
        if let Some(whole) = whole.filter(|w| w.uses_packages()) {
            println!();
            whole.show(&[], false)?;
        }
        return Ok(ExitCode::SUCCESS);
    }
    let mut out = String::new();
    for name in &o.words {
        let Some(m) = modules.get(name).or_else(|| modules.get(&format!("std.{name}"))) else {
            let mut closest = Closest::new(name);
            modules.keys().for_each(|m| closest.offer(dream_base::Symbol::intern(m)));
            let guess = closest.get().map_or(String::new(), |c| format!("; did you mean `{c}`?"));
            return Err(format!("no module `{name}` states conditions of memory{guess}"));
        };
        let mut by_function: Vec<(String, Vec<String>)> = vec![];
        let mut at: FxHashMap<String, usize> = FxHashMap::default();
        for a in &m.open {
            let owner = index.path_and_program(a.owner);
            let i = *at.entry(owner.clone()).or_insert_with(|| {
                by_function.push((owner, vec![]));
                by_function.len() - 1
            });
            by_function[i].1.push(format!("  {}: {}\n", crate::query::place(&index, a.span), a.what));
        }
        for (function, lines) in by_function {
            let _ = write!(out, "{function}\n{}", lines.concat());
        }
        if !m.outside.is_empty() {
            let _ = writeln!(out, "promised from outside: {}", m.outside.keys().copied().collect::<Vec<_>>().join(", "));
        }
    }
    if o.words.is_empty() {
        let width = modules.keys().map(|m| m.len()).max().unwrap_or(0).max("module".len());
        row(&mut out, "module", width, [&"stated", &"proven", &"open", &"outside"]);
        let mut rows: Vec<(&String, &Module)> = modules.iter().collect();
        rows.sort_by_key(|(name, m)| (std::cmp::Reverse(m.open.len()), *name));
        for (name, m) in &rows {
            row(&mut out, name, width, [&m.stated, &m.proven, &m.open.len(), &m.outside.len()]);
        }
        let sum = |f: &dyn Fn(&Module) -> usize| rows.iter().map(|(_, m)| f(m)).sum::<usize>();
        let outside: BTreeSet<&str> = rows.iter().flat_map(|(_, m)| m.outside.keys().copied()).collect();
        row(&mut out, "all", width, [&sum(&|m| m.stated), &sum(&|m| m.proven), &sum(&|m| m.open.len()), &outside.len()]);
    }
    print!("{out}");
    if let Some(whole) = whole.filter(|w| o.words.is_empty() && w.uses_packages()) {
        println!();
        whole.show(&[], false)?;
    }
    Ok(ExitCode::SUCCESS)
}
