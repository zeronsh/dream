use dream_interp::diff::{Campaign, Source, failure_kind};
use dream_interp::validate::{Report, prove};
use dream_ir::{FuncId, Function, Module, parse, print};
use dream_opt::{Opts, optimize};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::time::Instant;

type Reasons = BTreeMap<(String, String), (u64, String)>;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let show = args.iter().any(|a| a == "-v");
    let only = std::env::var("PASS").ok();
    let numbers: Vec<u64> = args.iter().filter_map(|a| a.parse().ok()).collect();
    let files: Vec<&String> = args.iter().filter(|a| a.ends_with(".ir")).collect();
    let report = Report::default();
    let reasons: Mutex<Reasons> = Mutex::default();
    let slow: Mutex<Vec<(u128, String)>> = Mutex::default();
    let check = |m: &Module, id: FuncId, pass: &str, before: &Function, after: &Function| {
        if only.as_ref().is_some_and(|p| p != pass) {
            return Ok(());
        }
        let start = Instant::now();
        if show {
            let r = prove(m, before, after);
            if start.elapsed().as_millis() > 400 {
                eprintln!("{pass} @{} {} instructions {}ms {:?}", m.decls[id].name, before.live_insts(), start.elapsed().as_millis(), r.as_ref().err().map(|e| failure_kind(e)));
            }
            if let Err(e) = r {
                let name = &m.decls[id].name;
                let text = format!("{e}\n{}\n=>\n{}", print::function(Some(m), name, before), print::function(Some(m), name, after));
                let mut r = reasons.lock().unwrap();
                let entry = r.entry((pass.to_string(), failure_kind(&e))).or_insert((0, text.clone()));
                entry.0 += 1;
                if text.len() < entry.1.len() {
                    entry.1 = text;
                }
            }
        }
        slow.lock().unwrap().push((start.elapsed().as_micros(), pass.to_string()));
        if let Err(e) = report.check(m, id, pass, before, after)
            && !e.contains("before: Trapped(StackOverflow")
        {
            let name = &m.decls[id].name;
            let text = format!("{e}\n{}\n=>\n{}", print::function(Some(m), name, before), print::function(Some(m), name, after));
            let mut r = reasons.lock().unwrap();
            let entry = r.entry((pass.to_string(), format!("WRONG {}", failure_kind(&e)))).or_insert((0, text.clone()));
            entry.0 += 1;
            if text.len() < entry.1.len() {
                entry.1 = text;
            }
        }
        Ok(())
    };
    let opts = Opts { verify: true, validate: Some(&check), ..Opts::from_env() };
    let start = Instant::now();
    let mut failed = 0;
    if files.is_empty() {
        let source = match std::env::var("SOURCE").as_deref() {
            Ok("corners") => Source::Corners,
            Ok("kernels") => Source::Kernels,
            Ok("edges") => Source::Edges,
            _ => Source::Programs,
        };
        let c = Campaign { reduce: false, source, ..Campaign::new(numbers.get(1).copied().unwrap_or(0), numbers.first().copied().unwrap_or(100)) };
        let failures = c.run(&|c| {
            optimize(&mut c.module.clone(), &opts);
            Ok(())
        });
        failed = failures.len();
        for f in failures {
            println!("seed {}: {}", f.seed, f.message);
        }
    }
    for f in files {
        let text = std::fs::read_to_string(f).unwrap_or_else(|e| panic!("{f}: {e}"));
        optimize(&mut parse::parse_module(&text).unwrap_or_else(|e| panic!("{f}: {e}")), &opts);
    }
    let mut list: Vec<_> = reasons.into_inner().unwrap().into_iter().collect();
    list.sort_by_key(|(_, (n, _))| *n);
    for ((pass, _), (n, text)) in &list {
        println!("==== {pass}: {n} times\n{text}");
    }
    for ((pass, kind), (n, _)) in &list {
        println!("{n:>6} {pass:<16} {kind}");
    }
    let mut slow = slow.into_inner().unwrap();
    slow.sort();
    println!("{report}{:.1}s, slowest proofs: {:?}", start.elapsed().as_secs_f64(), slow.iter().rev().take(4).collect::<Vec<_>>());
    std::process::exit((failed > 0 || list.iter().any(|((_, kind), _)| kind.starts_with("WRONG"))) as i32)
}
