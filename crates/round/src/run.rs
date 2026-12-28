use crate::children::Running;
use crate::cores::{self, Cores};
use crate::parts::Part;
use crate::times::{Times, Took};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const SHARES_OF_A_ROUND: f64 = 4.0;
const MOST_CORES_OF_A_PART: usize = 8;
const LEAST_LIMIT: f64 = 900.0;
const LIMIT_OF_UNKNOWN: f64 = 3600.0;
const RUNS_TWO_AT_ONCE: &str = "dream.fuzzing";
const TIMES_AS_LONG: f64 = 5.0;
const LINES_OF_A_REASON: usize = 8;
const LETTERS_OF_A_REASON: usize = 300;
const LOOKS_EVERY: Duration = Duration::from_millis(10);

pub struct Done {
    pub part: Part,
    pub how: Result<(), String>,
    pub took: Took,
    pub red: Vec<String>,
    pub reasons: BTreeMap<String, String>,
    pub ignored: usize,
    pub skipped: BTreeMap<String, BTreeSet<String>>,
    pub tests: Vec<(String, f64)>,
    pub log: PathBuf,
}

pub fn share(part: &Part, times: &Times, all_cores: usize, all_work: f64) -> usize {
    let goal = (all_work / all_cores as f64 / SHARES_OF_A_ROUND).max(1.0);
    let wanted = (part.work / goal).ceil() as usize;
    let useful = times.parts.get(&part.name).filter(|t| t.lasted > 1.0 && t.cores > 1).map_or(MOST_CORES_OF_A_PART, |t| {
        let busy = t.worked / t.lasted;
        if busy < t.cores as f64 * 0.7 { busy.ceil() as usize } else { t.cores * 2 }
    });
    let least = if part.program.name == RUNS_TWO_AT_ONCE { 2.min(all_cores) } else { 1 };
    wanted.min(useful).clamp(least, MOST_CORES_OF_A_PART.min(all_cores))
}

fn command_of(part: &Part, tests: Option<&BTreeSet<String>>, cores: &[usize], log: &Path) -> std::io::Result<Command> {
    let mut command = Command::new(&part.program.file);
    let threads = cores.len().max(2).to_string();
    command.args(["--test-threads", &threads, "-Zunstable-options", "--report-time"]);
    match tests {
        Some(some) => _ = command.arg("--exact").args(some),
        None if !part.is_whole => _ = command.arg("--exact").args(&part.tests),
        None => {}
    }
    if !part.about.is_empty() {
        command.env("DREAM_TEST", part.about.join(",")).env("DREAM_WASM_ALL", "1");
    }
    let file = std::fs::File::create(log)?;
    command.stdin(Stdio::null()).stdout(file.try_clone()?).stderr(file).current_dir(&part.program.folder).env("CARGO_MANIFEST_DIR", &part.program.folder).env("RUSTC_BOOTSTRAP", "1");
    if std::env::var_os("DREAM_VERIFY").is_none() {
        command.env("DREAM_VERIFY", "1");
    }
    cores::stay_on(&mut command, cores);
    Ok(command)
}

pub fn read(said: &str, tests: &BTreeSet<String>) -> (BTreeSet<String>, usize, Vec<(String, f64)>) {
    let mut missing = tests.clone();
    let (mut ignored, mut times) = (0, vec![]);
    for line in said.lines() {
        let Some((name, how)) = line.strip_prefix("test ").and_then(|l| l.split_once(" ... ")) else { continue };
        let name = name.split(" - should panic").next().unwrap_or(name);
        if how.starts_with("ignored") {
            ignored += 1;
        } else if !how.starts_with("ok") {
            continue;
        }
        missing.remove(name);
        if let Some(seconds) = how.split_once('<').and_then(|t| t.1.strip_suffix("s>")?.parse().ok()) {
            times.push((name.to_owned(), seconds));
        }
    }
    (missing, ignored, times)
}

pub fn reason(said: &str, test: &str) -> String {
    let begins = format!("---- {test} stdout ----");
    let of_test = said.lines().skip_while(|l| *l != begins).skip(1).take_while(|l| !l.starts_with("---- ") && *l != "failures:");
    let told = of_test.filter(|l| !l.trim().is_empty() && !l.starts_with("note: run with `RUST_BACKTRACE"));
    told.take(LINES_OF_A_REASON).flat_map(|l| ["\n    ".into(), l.chars().take(LETTERS_OF_A_REASON).collect::<String>()]).collect()
}

pub fn left_out(said: &str) -> BTreeMap<String, BTreeSet<String>> {
    let mut all: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for line in said.lines() {
        let Some(told) = line.strip_prefix("SKIPPED: ").or(line.starts_with("NOT MEASURED: ").then_some(line)) else { continue };
        let (why, test) = told.strip_suffix(']').and_then(|t| t.rsplit_once(" [")).map_or((told, None), |(why, test)| (why, Some(test)));
        all.entry(why.to_owned()).or_default().extend(test.map(str::to_owned));
    }
    all
}

pub struct Round<'a> {
    pub logs: PathBuf,
    pub times: &'a Times,
    pub limit: Option<f64>,
    pub until: Option<f64>,
}

struct Seat {
    part: Part,
    tests: BTreeSet<String>,
    cores: Vec<usize>,
    running: Running,
    log: PathBuf,
}

impl Round<'_> {
    fn limit(&self, part: &Part) -> Duration {
        let known = self.times.parts.get(&part.name).map_or(LIMIT_OF_UNKNOWN, |t| (t.worked.max(t.lasted) * TIMES_AS_LONG).max(LEAST_LIMIT));
        Duration::from_secs_f64(self.limit.unwrap_or(known))
    }

    fn seat(&self, part: Part, only: Option<BTreeSet<String>>, cores: Vec<usize>, suffix: &str, is_behind: bool) -> Result<Seat, String> {
        let log = self.logs.join(format!("{}{suffix}", part.name.replace(['/', ':', '<', '>'], "_")));
        let running = command_of(&part, only.as_ref(), &cores, &log).and_then(|c| Running::start(c, self.limit(&part), is_behind));
        let running = running.map_err(|e| format!("{} does not start: {e}", part.name))?;
        let tests = only.unwrap_or_else(|| part.tests.iter().cloned().collect());
        Ok(Seat { part, tests, cores, running, log })
    }

    pub fn together(&self, all_work: f64, mut cores: Cores, began: Instant, left_out: &mut Vec<String>, mut more: impl FnMut() -> Result<Option<Vec<Part>>, String>, mut tell: impl FnMut(&Done)) -> Result<Vec<Done>, String> {
        let all_cores = cores.free();
        let mut waiting: Vec<(Part, usize)> = vec![];
        let await_turn = |waiting: &mut Vec<(Part, usize)>, parts: Vec<Part>| {
            waiting.extend(parts.into_iter().map(|p| (share(&p, self.times, all_cores, all_work), p)).map(|(cores, p)| (p, cores)));
            if self.until.is_none() {
                waiting.sort_by(|a, b| (b.0.work / b.1 as f64).total_cmp(&(a.0.work / a.1 as f64)));
            }
        };
        let (mut seats, mut done, mut is_built): (Vec<Seat>, Vec<Done>, bool) = (vec![], vec![], false);
        while !is_built || !waiting.is_empty() || !seats.is_empty() {
            if !is_built {
                match more() {
                    Ok(Some(parts)) if parts.is_empty() => {}
                    Ok(Some(parts)) => await_turn(&mut waiting, parts),
                    Ok(None) => is_built = true,
                    Err(why) => {
                        seats.into_iter().for_each(|s| s.running.stop());
                        return Err(why);
                    }
                }
            }
            if self.until.is_some_and(|s| began.elapsed().as_secs_f64() > s) {
                left_out.extend(waiting.drain(..).map(|(p, _)| format!("{} (no time)", p.name)));
            }
            while let Some(next) = waiting.iter().position(|w| w.1 <= cores.free()).filter(|_| cores.free() > 0) {
                let (part, share) = waiting.remove(next);
                seats.push(self.seat(part, None, cores.take(share), "", !is_built)?);
            }
            std::thread::sleep(LOOKS_EVERY);
            let mut i = 0;
            while i < seats.len() {
                let lasted = seats[i].running.seconds();
                let Some(ended) = seats[i].running.ended() else {
                    i += 1;
                    continue;
                };
                let seat = seats.swap_remove(i);
                let ended = finish(&seat, ended.how, Took { worked: ended.worked, lasted, cores: seat.cores.len() });
                cores.give_back(seat.cores);
                tell(&ended);
                done.push(ended);
            }
        }
        Ok(done)
    }

    pub fn alone(&self, part: &Part, only: Option<BTreeSet<String>>, cores: Vec<usize>, suffix: &str) -> Result<Done, String> {
        let mut seat = self.seat(part.clone(), only, cores, suffix, false)?;
        loop {
            std::thread::sleep(LOOKS_EVERY);
            let lasted = seat.running.seconds();
            if let Some(ended) = seat.running.ended() {
                return Ok(finish(&seat, ended.how, Took { worked: ended.worked, lasted, cores: seat.cores.len() }));
            }
        }
    }
}

fn finish(seat: &Seat, how: Result<(), String>, took: Took) -> Done {
    let said = String::from_utf8_lossy(&std::fs::read(&seat.log).unwrap_or_default()).into_owned();
    let (missing, ignored, tests) = read(&said, &seat.tests);
    let how = if how.is_ok() && !missing.is_empty() { Err(format!("ended without {} of its tests", missing.len())) } else { how };
    let red = if how.is_ok() { vec![] } else { missing.into_iter().collect() };
    let reasons = red.iter().map(|t: &String| (t.clone(), reason(&said, t))).collect();
    let skipped = left_out(&said);
    Done { part: seat.part.clone(), how, took, red, reasons, ignored, skipped, tests, log: seat.log.clone() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_long_part_gets_the_cores_that_it_can_use() {
        let program = crate::parts::Program { name: "k.long".into(), krate: "k".into(), folder: "k".into(), source: "k/a.rs".into(), file: "a".into() };
        let part = Part { name: "k.long".into(), program, tests: vec![], about: vec![], is_whole: true, is_alone: false, work: 600.0 };
        let given = |worked, lasted, cores| {
            let mut times = Times::default();
            times.parts.insert("k.long".into(), Took { worked, lasted, cores });
            share(&part, &times, 26, 10_400.0)
        };
        assert_eq!([given(600.0, 610.0, 1), given(600.0, 155.0, 4), given(600.0, 310.0, 2), given(600.0, 600.0, 4)], [6, 6, 4, 1]);
        assert_eq!(share(&part, &Times::default(), 2, 10_400.0), 1);
    }

    #[test]
    fn what_a_program_said_is_read() {
        let tests: BTreeSet<String> = ["a", "b::c", "d", "e"].map(str::to_owned).into();
        let said = "\nrunning 4 tests\ntest a ... ok <1.250s>\ntest b::c - should panic ... ok <0.001s>\ntest d ... FAILED <3.000s>\ntest e ... ignored, long\n";
        let (red, ignored, times) = read(said, &tests);
        assert_eq!((red.into_iter().collect::<Vec<_>>(), ignored), (vec!["d".to_owned()], 1));
        assert_eq!(times, [("a".to_owned(), 1.25), ("b::c".to_owned(), 0.001)]);
        assert_eq!(read("test a ... ok\n", &tests).0.len(), 3);
        let said = "failures:\n\n---- a stdout ----\n\nthread 'a' panicked at x.rs:1:2:\nround 8\nnote: run with `RUST_BACKTRACE=1` to see more\n\n---- b::c stdout ----\nno\n\n\nfailures:\n    a\n";
        assert_eq!(["a", "b::c", "d"].map(|t| reason(said, t)), ["\n    thread 'a' panicked at x.rs:1:2:\n    round 8", "\n    no", ""]);
        let said = "\nSKIPPED: programs for ARM: there is no emulator [a]\ntest a ... ok\nSKIPPED: programs for ARM: there is no emulator [b::c]\nSKIPPED: a run: too old\n";
        let told: Vec<(String, Vec<String>)> = left_out(said).into_iter().map(|(why, tests)| (why, tests.into_iter().collect())).collect();
        assert_eq!(told, [("a run: too old".to_owned(), vec![]), ("programs for ARM: there is no emulator".to_owned(), vec!["a".to_owned(), "b::c".to_owned()])]);
    }
}
