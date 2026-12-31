use crate::children::{Limits, Running, is_asked_to_stop};
use crate::cores::{self, Cores};
use crate::parts::{Part, STOPPED};
use crate::times::{Times, Took};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const SHARES_OF_A_ROUND: f64 = 4.0;
const MOST_CORES_OF_A_PART: usize = 8;
const LEAST_LIMIT: f64 = 900.0;
const LONGEST_REST: Duration = Duration::from_secs(900);
const LIMIT_OF_UNKNOWN: f64 = 3600.0;
const NEED_CORES: [(&str, usize); 2] = [("dream.fuzzing", 2), ("dream.under_wine", 4)];
const TIMES_AS_LONG: f64 = 5.0;
const SHORT: f64 = 10.0;
const SHORT_FOR_WHAT_CHANGED: f64 = 60.0;
const LINES_OF_A_REASON: usize = 8;
const LETTERS_OF_A_REASON: usize = 300;
const LOOKS_EVERY: Duration = Duration::from_millis(10);

pub struct Done {
    pub part: Part,
    pub how: Result<(), String>,
    pub took: Took,
    pub red: Vec<String>,
    pub reasons: BTreeMap<String, String>,
    pub ignored: BTreeMap<String, String>,
    pub skipped: BTreeMap<String, BTreeSet<String>>,
    pub counted: BTreeSet<String>,
    pub run_again: Vec<String>,
    pub for_others: Vec<(String, String)>,
    pub tests: Vec<(String, f64)>,
    pub log: PathBuf,
}

fn least(part: &Part, all_cores: usize) -> usize {
    NEED_CORES.iter().find(|n| part.program.name == n.0).map_or(1, |n| n.1.min(all_cores))
}

pub fn share(part: &Part, times: &Times, all_cores: usize, all_work: f64) -> usize {
    let goal = (all_work / all_cores as f64 / SHARES_OF_A_ROUND).max(1.0);
    let wanted = (part.work / goal).ceil() as usize;
    let useful = times.parts.get(&part.name).filter(|t| t.lasted > 1.0 && t.cores > 1).map_or(MOST_CORES_OF_A_PART, |t| {
        let busy = t.worked / t.lasted;
        if busy < t.cores as f64 * 0.7 { busy.ceil() as usize } else { t.cores * 2 }
    });
    wanted.min(useful).min(MOST_CORES_OF_A_PART.min(all_cores)).max(least(part, all_cores))
}

fn given(work: f64, (least, wanted): (usize, usize), free: usize, left: f64) -> Option<usize> {
    let given = wanted.min(free);
    (given == wanted || given >= least && work / given as f64 <= left).then_some(given)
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
    if part.is_ignored {
        command.arg("--ignored");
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

pub fn read(said: &str, tests: &BTreeSet<String>) -> (BTreeSet<String>, BTreeMap<String, String>, Vec<(String, f64)>) {
    let mut missing = tests.clone();
    let (mut ignored, mut times) = (BTreeMap::new(), vec![]);
    for line in said.lines() {
        let Some((name, how)) = line.strip_prefix("test ").and_then(|l| l.split_once(" ... ")) else { continue };
        let name = name.split(" - should panic").next().unwrap_or(name);
        if let Some(why) = how.strip_prefix("ignored") {
            ignored.insert(name.to_owned(), why.trim_start_matches([',', ' ']).to_owned());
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

pub fn counted(said: &str) -> BTreeSet<String> {
    said.lines().filter_map(|l| l.strip_prefix("COUNTED: ")).map(str::to_owned).collect()
}

pub fn run_again(said: &str) -> Vec<String> {
    said.lines().filter_map(|l| l.strip_prefix("RUN AGAIN: ")).map(str::to_owned).collect()
}

pub fn for_others(said: &str) -> Vec<(String, String)> {
    said.lines().filter_map(|l| l.strip_prefix("RAN FOR ANOTHER SYSTEM: ")?.split_once(' ')).map(|(krate, test)| (format!("{krate}.elsewhere"), test.to_owned())).collect()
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

fn put_in_turn(waiting: &mut [(Part, usize)], may_run_out_of_time: bool) {
    if may_run_out_of_time {
        waiting.sort_by_key(|w| w.0.work > if w.0.about.is_empty() { SHORT } else { SHORT_FOR_WHAT_CHANGED });
    } else {
        waiting.sort_by(|a, b| (b.0.work / b.1 as f64).total_cmp(&(a.0.work / a.1 as f64)));
    }
}

impl Round<'_> {
    fn limits(&self, part: &Part) -> Limits {
        let known = self.times.parts.get(&part.name).map_or(LIMIT_OF_UNKNOWN, |t| (t.worked.max(t.lasted) * TIMES_AS_LONG).max(LEAST_LIMIT));
        Limits { whole: Duration::from_secs_f64(self.limit.unwrap_or(known)), rest: LONGEST_REST }
    }

    fn seat(&self, part: Part, only: Option<BTreeSet<String>>, cores: Vec<usize>, suffix: &str, is_behind: bool) -> Result<Seat, String> {
        let log = self.logs.join(format!("{}{suffix}", part.name.replace(['/', ':', '<', '>'], "_")));
        let running = command_of(&part, only.as_ref(), &cores, &log).and_then(|c| Running::start(c, self.limits(&part), &log, is_behind));
        let running = running.map_err(|e| format!("{} does not start: {e}", part.name))?;
        let tests = only.unwrap_or_else(|| part.tests.iter().cloned().collect());
        Ok(Seat { part, tests, cores, running, log })
    }

    pub fn together(&self, all_work: f64, mut cores: Cores, began: Instant, left_out: &mut Vec<String>, mut more: impl FnMut() -> Result<Option<Vec<Part>>, String>, mut tell: impl FnMut(&Done)) -> Result<Vec<Done>, String> {
        let all_cores = cores.free();
        let mut waiting: Vec<(Part, usize)> = vec![];
        let await_turn = |waiting: &mut Vec<(Part, usize)>, parts: Vec<Part>| {
            waiting.extend(parts.into_iter().map(|p| (share(&p, self.times, all_cores, all_work), p)).map(|(cores, p)| (p, cores)));
            put_in_turn(waiting, self.until.is_some());
        };
        let (mut seats, mut done, mut is_built): (Vec<Seat>, Vec<Done>, bool) = (vec![], vec![], false);
        while !is_built || !waiting.is_empty() || !seats.is_empty() {
            if is_asked_to_stop() {
                seats.into_iter().for_each(|s| s.running.stop());
                return Err(STOPPED.into());
            }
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
                left_out.extend(waiting.extract_if(.., |w| !w.0.is_owed).map(|(p, _)| p.left_out()));
            }
            while cores.free() > 0 && !waiting.is_empty() {
                let begun: f64 = seats.iter().map(|s| (s.part.work - s.running.seconds() * s.cores.len() as f64).max(0.0)).sum();
                let known = begun + waiting.iter().map(|w| w.0.work).sum::<f64>();
                let to_come = if is_built { 0.0 } else { all_work - done.iter().map(|d| d.part.work).sum::<f64>() };
                let given = |w: &(Part, usize)| given(w.0.work, (least(&w.0, all_cores), w.1), cores.free(), known.max(to_come) / all_cores as f64);
                let may_pass = if self.until.is_some() { waiting.len() } else { 1 };
                let Some((next, given)) = waiting[..may_pass].iter().enumerate().find_map(|(i, w)| Some((i, given(w)?))) else { break };
                let (part, _) = waiting.remove(next);
                seats.push(self.seat(part, None, cores.take(given), "", !is_built)?);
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
            if is_asked_to_stop() {
                seat.running.stop();
                return Err(STOPPED.into());
            }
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
    let was_running = |t: &String| said.contains(&format!("test {t} has been running for over ")).then(|| "\n    it was running".to_owned());
    let reasons = red.iter().map(|t: &String| (t.clone(), Some(reason(&said, t)).filter(|r| !r.is_empty()).or_else(|| was_running(t)).unwrap_or_default())).collect();
    let (skipped, counted, for_others) = (left_out(&said), counted(&said), for_others(&said));
    Done { part: seat.part.clone(), how, took, red, reasons, ignored, skipped, counted, run_again: run_again(&said), for_others, tests, log: seat.log.clone() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_long_part_gets_the_cores_that_it_can_use() {
        let program = crate::parts::Program { name: "k.long".into(), krate: "k".into(), folder: "k".into(), source: "k/a.rs".into(), file: "a".into(), runs_binaries: false };
        let part = Part { name: "k.long".into(), program, tests: vec![], about: vec![], is_whole: true, is_ignored: false, is_alone: false, is_owed: false, work: 600.0 };
        let given = |worked, lasted, cores| {
            let mut times = Times::default();
            times.parts.insert("k.long".into(), Took { worked, lasted, cores });
            share(&part, &times, 26, 10_400.0)
        };
        assert_eq!([given(600.0, 610.0, 1), given(600.0, 155.0, 4), given(600.0, 310.0, 2), given(600.0, 600.0, 4)], [6, 6, 4, 1]);
        assert_eq!(share(&part, &Times::default(), 2, 10_400.0), 1);
        for (name, cores) in NEED_CORES {
            let program = crate::parts::Program { name: name.into(), ..part.program.clone() };
            let part = Part { name: format!("{name}/one_of_its_tests"), program, work: 1.0, ..part.clone() };
            assert_eq!([26, 1].map(|all| (share(&part, &Times::default(), all, 10_400.0), least(&part, all))), [(cores, cores), (1, 1)], "{name}");
        }
    }

    #[test]
    fn what_is_short_runs_before_anything_long_where_the_time_may_run_out() {
        let part = |name: &str, work| {
            let program = crate::parts::Program { name: name.into(), krate: "k".into(), folder: "k".into(), source: "k/a.rs".into(), file: "a".into(), runs_binaries: false };
            let about = if name.starts_with("new") { vec!["tests/run/new.dream".into()] } else { vec![] };
            (Part { name: name.into(), program, tests: vec![], about, is_whole: true, is_ignored: false, is_alone: false, is_owed: work == 180.0, work }, 1)
        };
        let order = |waiting: &[(Part, usize)]| waiting.iter().map(|w| w.0.name.clone()).collect::<Vec<_>>();
        let mut waiting = vec![part("weighed", 180.0), part("proved", 580.0), part("scripts", 1.0), part("emitted", 5.0)];
        put_in_turn(&mut waiting, true);
        assert_eq!(order(&waiting), ["scripts", "emitted", "weighed", "proved"]);
        waiting.extend([part("run", 90.0), part("of_linux", 2.0), part("new_on_wasm", 24.0), part("new_everywhere", 400.0)]);
        put_in_turn(&mut waiting, true);
        assert_eq!(order(&waiting), ["scripts", "emitted", "of_linux", "new_on_wasm", "weighed", "proved", "run", "new_everywhere"]);
        put_in_turn(&mut waiting, false);
        assert_eq!(order(&waiting), ["proved", "new_everywhere", "weighed", "run", "new_on_wasm", "emitted", "of_linux", "scripts"]);
    }

    #[test]
    fn what_needs_cores_is_there() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        for (name, _) in NEED_CORES {
            assert!(root.join(name.replacen('.', "/tests/", 1)).with_extension("rs").is_file(), "there is no {name}");
        }
    }

    #[test]
    fn a_long_part_never_waits_until_the_small_ones_are_through() {
        assert_eq!([given(895.0, (1, 7), 26, 520.0), given(895.0, (1, 7), 3, 520.0), given(895.0, (1, 7), 1, 520.0), given(895.0, (1, 7), 1, 900.0), given(10.0, (1, 1), 1, 0.0)], [Some(7), Some(3), None, Some(1), Some(1)]);
        assert_eq!([given(10.0, (2, 2), 1, 900.0), given(10.0, (2, 2), 2, 0.0), given(10.0, (4, 7), 3, 900.0), given(10.0, (4, 7), 4, 900.0)], [None, Some(2), None, Some(4)]);
        let parts: Vec<(f64, usize)> = [(895.0, 7), (600.0, 5)].into_iter().chain((0..400).map(|i| (i as f64 / 6.0, 1))).collect();
        let (mut waiting, mut seats, mut free, mut now, mut begun) = (parts.clone(), vec![], 26usize, 0.0f64, 0.0f64);
        waiting.sort_by(|a, b| (b.0 / b.1 as f64).total_cmp(&(a.0 / a.1 as f64)));
        while !waiting.is_empty() || !seats.is_empty() {
            while let Some((work, wanted)) = waiting.first().copied().filter(|_| free > 0) {
                let left = (seats.iter().map(|s: &(f64, usize)| (s.0 - now) * s.1 as f64).sum::<f64>() + waiting.iter().map(|w| w.0).sum::<f64>()) / 26.0;
                let Some(cores) = given(work, (1, wanted), free, left) else { break };
                waiting.remove(0);
                free -= cores;
                seats.push((now + work / cores as f64, cores));
                begun = if wanted > 1 { now } else { begun };
            }
            let next = (0..seats.len()).min_by(|a, b| seats[*a].0.total_cmp(&seats[*b].0)).unwrap();
            let ended = seats.swap_remove(next);
            (now, free) = (ended.0, free + ended.1);
        }
        let least = parts.iter().map(|p| p.0).sum::<f64>() / 26.0;
        assert!(now < least * 1.1 && begun < least / 2.0, "{now} s instead of {least}, the last long part began after {begun}");
    }

    #[test]
    fn what_a_program_said_is_read() {
        let tests: BTreeSet<String> = ["a", "b::c", "d", "e"].map(str::to_owned).into();
        let said = "\nrunning 4 tests\ntest a ... ok <1.250s>\ntest b::c - should panic ... ok <0.001s>\ntest d ... FAILED <3.000s>\ntest e ... ignored, long\n";
        let (red, ignored, times) = read(said, &tests);
        assert_eq!((red.into_iter().collect::<Vec<_>>(), ignored), (vec!["d".to_owned()], [("e".to_owned(), "long".to_owned())].into()));
        assert_eq!(times, [("a".to_owned(), 1.25), ("b::c".to_owned(), 0.001)]);
        assert_eq!(read("test a ... ok\n", &tests).0.len(), 3);
        let said = "failures:\n\n---- a stdout ----\n\nthread 'a' panicked at x.rs:1:2:\nround 8\nnote: run with `RUST_BACKTRACE=1` to see more\n\n---- b::c stdout ----\nno\n\n\nfailures:\n    a\n";
        assert_eq!(["a", "b::c", "d"].map(|t| reason(said, t)), ["\n    thread 'a' panicked at x.rs:1:2:\n    round 8", "\n    no", ""]);
        let said = "\nSKIPPED: programs for ARM: there is no emulator [a]\ntest a ... ok\nSKIPPED: programs for ARM: there is no emulator [b::c]\nSKIPPED: a run: too old\n";
        let told: Vec<(String, Vec<String>)> = left_out(said).into_iter().map(|(why, tests)| (why, tests.into_iter().collect())).collect();
        assert_eq!(told, [("a run: too old".to_owned(), vec![]), ("programs for ARM: there is no emulator".to_owned(), vec!["a".to_owned(), "b::c".to_owned()])]);
    }
}
