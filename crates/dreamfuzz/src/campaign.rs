use crate::cases::{Bench, Kind};
use crate::damage;
use crate::isolate::say;
use crate::judge::{Failure, Verdict};
use crate::{grow, model, reduce};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const BETWEEN_COUNTS: Duration = Duration::from_millis(500);
const BETWEEN_REPORTS: Duration = Duration::from_secs(60);
const REDUCED_GROUPS: usize = 40;
const LONGEST_REDUCTION: Duration = Duration::from_secs(120);

pub struct Plan {
    pub kind: Kind,
    pub from: u64,
    pub count: u64,
    pub jobs: u64,
    pub seconds: u64,
    pub out: PathBuf,
    pub reducing: u64,
}

#[derive(Default, Clone, Copy)]
struct Counts {
    agreed: u64,
    trapped: u64,
    endless: u64,
    discarded: u64,
    rejected: u64,
    failed: u64,
}
impl Counts {
    fn total(&self) -> u64 {
        self.agreed + self.endless + self.discarded + self.rejected + self.failed
    }
    fn words(&self) -> [u64; 6] {
        [self.agreed, self.trapped, self.endless, self.discarded, self.rejected, self.failed]
    }
    fn add(&mut self, w: &[u64]) {
        for (mine, more) in [&mut self.agreed, &mut self.trapped, &mut self.endless, &mut self.discarded, &mut self.rejected, &mut self.failed].into_iter().zip(w) {
            *mine += more;
        }
    }
}

pub fn work(kind: Kind, from: u64, stride: u64, until: u64, seconds: u64) {
    let bench = Bench::new();
    let end = Instant::now() + Duration::from_secs(seconds);
    let mut counts = Counts::default();
    let mut told = Instant::now();
    let mut seed = from;
    while seed < until && Instant::now() < end {
        let one_line = |s: &str| s.chars().take(3000).collect::<String>().replace('\n', "\\n").replace('\t', " ");
        match bench.case(kind, seed) {
            Verdict::Agreed { trapped, .. } => {
                counts.agreed += 1;
                counts.trapped += trapped as u64;
            }
            Verdict::Endless => counts.endless += 1,
            Verdict::Discarded => counts.discarded += 1,
            Verdict::Rejected(f) => {
                counts.rejected += 1;
                say(&format!("rejected\t{seed}\t{}\t{}", f.signature, if kind != Kind::Damaged { one_line(&f.detail) } else { String::new() }));
            }
            Verdict::Failed(f) => {
                counts.failed += 1;
                say(&format!("failed\t{seed}\t{}\t{}", f.signature, one_line(&f.detail)));
            }
        }
        seed += stride;
        if told.elapsed() > BETWEEN_COUNTS || seed >= until {
            tell(&mut counts);
            told = Instant::now();
        }
    }
    tell(&mut counts);
}

fn tell(counts: &mut Counts) {
    say(&format!("counts\t{}", counts.words().map(|n| n.to_string()).join("\t")));
    *counts = Counts::default();
}

#[derive(Default)]
struct Group {
    times: u64,
    seed: u64,
    failure: Option<Failure>,
}
#[derive(Default)]
struct Tally {
    counts: Counts,
    rejected: BTreeMap<String, Group>,
    failed: BTreeMap<String, Group>,
}

const SHOWN_OF_A_KIND: u64 = 20;

pub fn text_of(bench: &Bench, kind: Kind, seed: u64) -> String {
    match kind {
        Kind::Valid | Kind::Probed => model::print::program(&grow::program(seed)),
        Kind::Damaged => damage::text(seed, &bench.corpus),
    }
}

fn note(all: &mut BTreeMap<String, Group>, seed: u64, signature: &str, detail: &str, at_once: bool) {
    let g = all.entry(signature.to_owned()).or_default();
    g.times += 1;
    if g.times <= SHOWN_OF_A_KIND && at_once {
        println!("seed {seed}: {signature}: {}", detail.chars().take(200).collect::<String>());
    }
    if g.failure.is_none() || seed < g.seed {
        g.seed = seed;
        g.failure = Some(Failure { signature: signature.to_owned(), detail: detail.replace("\\n", "\n") });
    }
}

fn myself(words: &[String]) -> Command {
    let mut c = Command::new(std::env::current_exe().expect("this program has a path"));
    c.args(words).stdin(Stdio::null());
    c
}

fn follow(plan: &Plan, k: u64, tally: &Mutex<Tally>) {
    let words = ["worker".to_owned(), plan.kind.name().to_owned(), (plan.from + k).to_string(), plan.jobs.to_string(), (plan.from + plan.count).to_string(), plan.seconds.to_string()];
    let mut worker = myself(&words).stdout(Stdio::piped()).spawn().expect("a worker starts");
    for line in BufReader::new(worker.stdout.take().expect("the output is piped")).lines().map_while(Result::ok) {
        let parts: Vec<&str> = line.splitn(4, '\t').collect();
        let mut t = tally.lock().expect("no thread panics");
        match parts[..] {
            ["counts", ..] => t.counts.add(&line.split('\t').skip(1).map(|w| w.parse().unwrap_or(0)).collect::<Vec<_>>()),
            ["rejected", seed, signature, detail] => note(&mut t.rejected, seed.parse().unwrap_or(0), signature, detail, plan.kind != Kind::Damaged),
            ["failed", seed, signature, detail] => note(&mut t.failed, seed.parse().unwrap_or(0), signature, detail, true),
            _ => println!("a worker says: {line}"),
        }
    }
    let status = worker.wait().expect("the worker can be waited for");
    if !status.success() {
        println!("a worker ended with {status}");
        note(&mut tally.lock().expect("no thread panics").failed, plan.from + k, "worker", &status.to_string(), true);
    }
}

pub fn run(plan: &Plan) -> bool {
    drop(Bench::new());
    let begun = Instant::now();
    let tally = Mutex::new(Tally::default());
    std::thread::scope(|s| {
        let workers: Vec<_> = (0..plan.jobs).map(|k| s.spawn({ let tally = &tally; move || follow(plan, k, tally) })).collect();
        let mut told = Instant::now();
        while workers.iter().any(|w| !w.is_finished()) {
            std::thread::sleep(Duration::from_millis(200));
            if told.elapsed() > BETWEEN_REPORTS {
                told = Instant::now();
                println!("{}", tally.lock().expect("no thread panics").summary(plan, begun));
            }
        }
    });
    let t = tally.into_inner().expect("no thread panics");
    println!("{}", t.summary(plan, begun));
    let show = |what: &str, all: &BTreeMap<String, Group>, most: usize| {
        let mut sorted: Vec<_> = all.iter().collect();
        sorted.sort_by_key(|(_, g)| std::cmp::Reverse(g.times));
        println!("{what}: {} in {} groups", all.values().map(|g| g.times).sum::<u64>(), all.len());
        for (signature, g) in sorted.iter().take(most) {
            println!("{:7} seed {:<9} {signature}", g.times, g.seed);
        }
    };
    show("rejected", &t.rejected, if plan.kind != Kind::Damaged { 60 } else { 12 });
    show("failed", &t.failed, 80);
    keep(plan, &t.failed);
    if plan.kind != Kind::Damaged {
        keep(plan, &t.rejected);
    }
    t.failed.is_empty() && (plan.kind == Kind::Damaged || t.rejected.is_empty())
}

impl Tally {
    fn summary(&self, plan: &Plan, begun: Instant) -> String {
        let (c, seconds) = (&self.counts, begun.elapsed().as_secs_f64());
        let rate = c.total() as f64 / seconds;
        format!("{} {} in {seconds:.0} s, {rate:.0} a second: {} agreed ({} of them trapped), {} endless, {} rejected, {} failed, {} discarded", c.total(), plan.kind.name(), c.agreed, c.trapped, c.endless, c.rejected, c.failed, c.discarded)
    }
}

fn keep(plan: &Plan, all: &BTreeMap<String, Group>) {
    if all.is_empty() {
        return;
    }
    std::fs::create_dir_all(&plan.out).expect("the output folder can be made");
    let write = |path: &Path, text: &[u8]| std::fs::write(path, text).unwrap_or_else(|e| panic!("cannot write {}: {e}", path.display()));
    let printed = |seed: u64| myself(&["print".to_owned(), plan.kind.name().to_owned(), seed.to_string()]).output().expect("the printer starts").stdout;
    let mut waiting = vec![];
    for (signature, g) in all {
        let name = plan.out.join(format!("{}-{}", plan.kind.name(), g.seed));
        write(&name.with_extension("dream"), &printed(g.seed));
        write(&name.with_extension("txt"), format!("{signature}\n\n{}\n", g.failure.as_ref().map_or("", |f| &f.detail)).as_bytes());
        waiting.push((std::cmp::Reverse(g.times), g.seed, name));
    }
    waiting.sort();
    waiting.truncate(if plan.reducing > 0 { REDUCED_GROUPS } else { 0 });
    let waiting = Mutex::new(waiting.into_iter().rev().collect::<Vec<_>>());
    let until = Instant::now() + LONGEST_REDUCTION;
    std::thread::scope(|s| {
        for _ in 0..plan.jobs {
            s.spawn(|| {
                while let Some((_, seed, name)) = { let next = waiting.lock().expect("no thread panics").pop(); next } {
                    let left = until.saturating_duration_since(Instant::now()).as_secs().min(plan.reducing);
                    if left == 0 {
                        break;
                    }
                    let words = ["reduce".to_owned(), plan.kind.name().to_owned(), seed.to_string(), left.to_string()];
                    let done = myself(&words).output().expect("the reducer starts");
                    let _ = std::fs::write(name.with_extension("small.dream"), done.stdout);
                }
            });
        }
    });
}

pub fn reduced(kind: Kind, seed: u64, seconds: u64) -> String {
    let bench = Bench::new();
    let until = Instant::now() + Duration::from_secs(seconds);
    match kind {
        Kind::Valid => reduce::tree(&bench, seed, until),
        Kind::Probed => text_of(&bench, kind, seed),
        Kind::Damaged => reduce::text(&bench, &damage::text(seed, &bench.corpus), seed, until),
    }
}
