mod behaviour;
mod campaign;
mod cases;
mod corners;
mod corpus;
mod damage;
mod dice;
#[cfg_attr(windows, path = "nowhere.rs")]
mod execute;
mod grow;
mod helpers;
mod interpret;
#[cfg_attr(not(target_os = "linux"), path = "elsewhere.rs")]
mod isolate;
mod judge;
mod laws;
mod library;
mod model;
mod pipeline;
mod probes;
mod promises;
mod records;
mod reduce;
mod strides;
mod system;
mod vectors;
mod grids;

use behaviour::{Behaviour, End};
use campaign::Plan;
use cases::{Bench, Kind};
use dream_base::alloc::ThreadHeap;
use judge::{Verdict, alone};
use std::process::ExitCode;

#[global_allocator]
static HEAP: ThreadHeap = ThreadHeap;

const USAGE: &str = "dreamfuzz FILES
dreamfuzz run valid|damaged|probed [count] [first seed] [jobs] [seconds] [folder] [seconds to reduce a failure]
dreamfuzz print valid|damaged|probed SEED
dreamfuzz write FOLDER FIRST COUNT
dreamfuzz raw SEED
dreamfuzz case valid|damaged|probed SEED
dreamfuzz reduce valid|damaged SEED [seconds]
dreamfuzz shrink valid|damaged FILE [seconds]
dreamfuzz probe ROUNDS FIRST FILES
dreamfuzz check FILES
dreamfuzz survive FILES";

fn show(name: &str, v: &Verdict) -> bool {
    match v {
        Verdict::Agreed { end, .. } => println!("{name}: agreed, {end}"),
        Verdict::Endless => println!("{name}: does not end"),
        Verdict::Discarded => println!("{name}: discarded"),
        Verdict::Rejected(f) => println!("{name}: rejected, {}\n{}", f.signature, f.detail),
        Verdict::Failed(f) => println!("{name}: failed, {}: {}", f.signature, f.detail),
    }
    !matches!(v, Verdict::Rejected(_) | Verdict::Failed(_))
}

fn beside(name: &str) -> Option<Behaviour> {
    let stdout = std::fs::read(std::path::Path::new(name).with_extension("output")).ok()?;
    Some(Behaviour { stdout, stderr: vec![], end: End::Exit(0) })
}

fn files(names: &[&str], judged: impl Fn(&Bench, &str, Option<Behaviour>) -> Verdict) -> bool {
    isolate::prepare();
    let bench = Bench::new();
    let mut fine = true;
    for name in names {
        let bytes = std::fs::read(name).unwrap_or_else(|e| panic!("cannot read {name}: {e}"));
        let text = String::from_utf8_lossy(&bytes);
        fine &= show(name, &alone(|| judged(&bench, &text, beside(name))));
    }
    fine
}

fn main() -> ExitCode {
    dream_base::par::on_large_stack(run)
}

fn run() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let number = |i: usize, default: u64| words.get(i).map_or(default, |w| w.parse().unwrap_or_else(|_| panic!("`{w}` is not a number")));
    let kind = words.get(1).and_then(|w| Kind::named(w));
    let processors = std::thread::available_parallelism().map_or(4, |n| n.get() as u64);
    let fine = match (words.first(), kind) {
        (Some(file), _) if file.ends_with(".dream") => files(&words, |bench, text, wanted| bench.of_text(text, wanted, 1, None)),
        (Some(&"check"), _) => files(&words[1..], |bench, text, wanted| bench.of_text(text, wanted, 1, None)),
        (Some(&"survive"), _) => files(&words[1..], |bench, text, _| bench.damaged(text, 1, None)),
        (Some(&"probe"), _) => {
            let (rounds, first) = (number(1, 1).max(1), number(2, 1));
            files(&words[3..], |bench, text, _| (first..first + rounds).map(|seed| bench.probed(text, seed)).reduce(|worst, v| if matches!(worst, Verdict::Failed(_)) { worst } else { v }).expect("there is a round"))
        }
        (Some(&"run"), Some(kind)) => {
            isolate::prepare();
            campaign::run(&Plan { kind, count: number(2, 10_000), from: number(3, 1), jobs: number(4, processors), seconds: number(5, u32::MAX as u64), out: words.get(6).unwrap_or(&"target/dreamfuzz").into(), reducing: number(7, 60) })
        }
        (Some(&"worker"), Some(kind)) => {
            isolate::prepare();
            campaign::work(kind, number(2, 1), number(3, 1), number(4, 2), number(5, 60));
            true
        }
        (Some(&"print"), Some(kind)) => {
            isolate::prepare();
            print!("{}", campaign::text_of(&Bench::new(), kind, number(2, 1)));
            true
        }
        (Some(&"write"), _) => {
            let folder = std::path::Path::new(words[1]);
            for seed in number(2, 1)..number(2, 1) + number(3, 1) {
                let p = grow::program(seed);
                let Some(b) = cases::expected(&p) else { continue };
                let end = match b.end {
                    End::Trap(code) => format!("101 panic: {}", behaviour::reason(code)),
                    End::Exit(code) => format!("{code} {}", String::from_utf8_lossy(&b.stderr).lines().next().unwrap_or_default()),
                    _ => continue,
                };
                for (kind, text) in [("dream", model::print::program(&p).into_bytes()), ("output", b.stdout), ("end", end.into_bytes())] {
                    std::fs::write(folder.join(format!("{seed}.{kind}")), text).unwrap_or_else(|e| panic!("cannot write: {e}"));
                }
            }
            true
        }
        (Some(&"raw"), _) => {
            print!("{}", model::print::program(&grow::unrepaired(number(1, 1)).p));
            true
        }
        (Some(&"case"), Some(kind)) => {
            isolate::prepare();
            show(words[2], &Bench::new().case(kind, number(2, 1)))
        }
        (Some(&"shrink"), Some(kind)) => {
            isolate::prepare();
            let until = std::time::Instant::now() + std::time::Duration::from_secs(number(3, 45));
            let text = String::from_utf8_lossy(&std::fs::read(words[2]).unwrap_or_else(|e| panic!("cannot read {}: {e}", words[2]))).into_owned();
            let bench = Bench::new();
            println!("{}", if let Kind::Valid = kind { reduce::valid_text(&bench, &text, until) } else { reduce::text(&bench, &text, 0, until) });
            true
        }
        (Some(&"reduce"), Some(kind)) => {
            isolate::prepare();
            println!("{}", campaign::reduced(kind, number(2, 1), number(3, 120)));
            true
        }
        _ => {
            println!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    if fine { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
