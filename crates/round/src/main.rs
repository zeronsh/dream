mod children;
mod cores;
#[path = "../../dream/tests/common/instructions.rs"]
mod instructions;
mod near;
mod parts;
mod reach;
mod run;
mod times;

use cores::Cores;
use parts::{Building, Part};
use run::{Done, Round};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;
use times::Times;

const USAGE: &str = "usage: cargo round [--profile NAME] [--cores N] [--part K[-L]/N] [--changed[=COMMIT]] [--seconds N] [--limit SECONDS] [--list] [--keep-times] [NAME..]
       cargo round near [--changed=COMMIT] [--seconds N] [--list]

Builds all tests, runs them side by side, each part on cores of its own, and repeats alone what is red.
`near` runs in minutes, before a push, what a change most often leaves out: lists, budgets, sizes, the new programs
on every target, and the tests of the crates that were changed; it says what it left out.
  --profile NAME     build the tests and the compiler with this profile of cargo
  --cores N          use N cores (default: all this process may use)
  --part K-L/N       only the parts K to L of N, for several machines on the same commit
  --changed=COMMIT   only what the files changed since COMMIT (default origin/main) can reach; says what is left out
  --seconds N        begin nothing more after N seconds; says what is left out
  --limit SECONDS    end a part after so long (default: five times what it took before)
  --list             show the parts and run nothing
  --keep-times       write the times of this round into crates/round/times
  NAME               only parts whose names have NAME in them";

#[derive(Default)]
struct Wanted {
    profile: Option<String>,
    cores: Option<usize>,
    machine: Option<(usize, usize, usize)>,
    changed: Option<String>,
    seconds: Option<f64>,
    limit: Option<f64>,
    lists: bool,
    keeps_times: bool,
    is_near: bool,
    names: Vec<String>,
}

fn machine(text: &str) -> Option<(usize, usize, usize)> {
    let (which, of) = text.split_once('/')?;
    let (first, last) = which.split_once('-').unwrap_or((which, which));
    let (first, last, of) = (first.parse().ok()?, last.parse().ok()?, of.parse().ok()?);
    (0 < first && first <= last && last <= of).then_some((first, last, of))
}

fn wanted(args: impl Iterator<Item = String>) -> Result<Wanted, String> {
    let mut w = Wanted::default();
    let mut args = args.flat_map(|a| match a.split_once('=') {
        Some((name, value)) if a.starts_with("--") && name != "--changed" => vec![name.to_owned(), value.to_owned()],
        _ => vec![a],
    });
    while let Some(arg) = args.next() {
        let mut number = || args.next().and_then(|n| n.parse::<f64>().ok()).filter(|n| *n > 0.0).ok_or(format!("`{arg}` needs a number"));
        match &*arg {
            "--cores" => w.cores = Some(number()? as usize),
            "--seconds" => w.seconds = Some(number()?),
            "--limit" => w.limit = Some(number()?),
            "--profile" => w.profile = Some(args.next().ok_or("`--profile` needs a name")?),
            "--part" => w.machine = Some(args.next().as_deref().and_then(machine).ok_or("`--part` needs K/N or K-L/N")?),
            "--changed" => w.changed = Some("origin/main".into()),
            "--list" => w.lists = true,
            "--keep-times" => w.keeps_times = true,
            "near" => w.is_near = true,
            _ if arg.starts_with("--changed=") => w.changed = Some(arg["--changed=".len()..].into()),
            _ if arg.starts_with('-') => return Err(format!("`{arg}` is unknown\n{USAGE}")),
            _ => w.names.push(arg),
        }
    }
    if w.is_near {
        w.changed.get_or_insert("origin/main".into());
        w.profile.get_or_insert(near::PROFILE.into());
    }
    Ok(w)
}

fn skipped_tests(done: &Done) -> BTreeSet<&String> {
    done.skipped.values().flatten().filter(|t| done.part.tests.contains(t)).collect()
}

fn told(done: &Done) -> String {
    let how = done.how.as_ref().map_or_else(|why| format!("RED ({why})"), |_| "ok".into());
    let skipped = match skipped_tests(done).len() {
        0 if done.skipped.is_empty() => String::new(),
        0 => ", some of it SKIPPED".into(),
        n => format!(", {n} SKIPPED"),
    };
    format!("{how:3} {:7.1} s on {} {:8.1} s of work  {} ({} tests{skipped})", done.took.lasted, done.took.cores, done.took.worked, done.part.name, done.part.tests.len())
}

fn round(w: Wanted) -> Result<bool, String> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().map_err(|e| e.to_string())?;
    let began = Instant::now();
    let target = std::env::current_exe().ok().and_then(|e| Some(e.parent()?.parent()?.to_owned())).unwrap_or(root.join("target"));
    if let Some(warned) = w.is_near.then(|| near::little_room(&target)).flatten() {
        println!("{warned}");
    }
    let reach = w.changed.as_deref().map(|since| reach::Reach::since(&root, since)).transpose()?;
    if let Some(reach) = &reach {
        println!("{}", reach.told());
    }
    let mut red = reach.as_ref().filter(|_| w.is_near).map(near::forgotten).unwrap_or_default();
    red.iter().for_each(|r| println!("{r}"));
    let which = reach.as_ref().map(|r| if w.is_near { near::to_build(r) } else { vec![r.to_build()] }).unwrap_or(vec![vec![]]);
    if reach.as_ref().is_some_and(|r| r.is_nothing()) {
        println!("no test is reached");
        return Ok(true);
    }
    let mut programs = vec![];
    let mut building = if reach.is_none() && w.machine.is_none() && w.seconds.is_none() && w.names.is_empty() && !w.lists { Some(Building::begin(&root, &[], w.profile.as_deref())?) } else { None };
    let is_built = || println!("built in {:.0} s", began.elapsed().as_secs_f64());
    if building.is_none() {
        for some in &which {
            programs.extend(parts::build(&root, some, w.profile.as_deref())?);
        }
        is_built();
    }
    let place = target.join("round");
    let logs = place.join("logs");
    let earlier = place.join("logs.earlier");
    _ = std::fs::remove_dir_all(&earlier);
    _ = std::fs::rename(&logs, &earlier);
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    let times = if w.machine.is_some() { Times::of_the_repository() } else { Times::at(&place.join("times")) };
    let mut left_out: Vec<String> = vec![];
    let mut all = match &reach {
        Some(reach) if w.is_near => near::parts(reach, &programs, &times, instructions::are_counted(), &mut left_out),
        _ => parts::parts(&programs, &times),
    };
    let count = all.len();
    if let Some((first, last, of)) = w.machine {
        let listed: String = all.iter().flat_map(|p| [&*p.name, "\n"]).collect();
        let list = dream_base::content::hex(&dream_base::sha256::sha256(listed.as_bytes()));
        all = parts::of_machine(all, first, last, of);
        println!("parts {first} to {last} of {of}: {} of {count}, list {}", all.len(), &list[..8]);
    }
    if let Some(reach) = reach.as_ref().filter(|_| !w.is_near) {
        all.retain(|p| reach.reaches(&p.program) || { left_out.push(format!("{} (not reached)", p.name)); false });
        all.sort_by_key(|p| reach.distance(&p.program));
    }
    if !w.names.is_empty() {
        all.retain(|p| w.names.iter().any(|n| p.name.contains(&**n)) || { left_out.push(format!("{} (not named)", p.name)); false });
    }
    if w.lists {
        all.iter().for_each(|p| println!("{:8.1} s of work  {} ({} tests)", p.work, p.name, p.tests.len()));
        return Ok(true);
    }
    let left_for_near = || (near::SECONDS - began.elapsed().as_secs_f64()).max(near::LEAST_SECONDS);
    let until = w.seconds.or_else(|| w.is_near.then(left_for_near));
    let cores = Cores::first(w.cores);
    let every = Cores::first(w.cores).take(cores.free());
    let all_work = if building.is_some() { times.parts.values().map(|t| t.worked).sum() } else { all.iter().map(|p| p.work).sum() };
    let (mut alone, together): (Vec<Part>, Vec<Part>) = all.into_iter().partition(|p| p.is_alone);
    let mut known = Some(together);
    let more = || {
        if let Some(parts) = known.take() {
            return Ok(Some(parts));
        }
        let Some(so_far) = &mut building else { return Ok(None) };
        let found = if so_far.is_over() { building.take().map_or(Ok(vec![]), Building::end).inspect(|_| is_built())? } else { so_far.found() };
        let (last, now): (Vec<Part>, Vec<Part>) = parts::parts(&found, &times).into_iter().partition(|p| p.is_alone);
        alone.extend(last);
        Ok(Some(now))
    };
    let run = Round { logs, times: &times, limit: w.limit, until };
    let started = Instant::now();
    let mut done = run.together(all_work, cores, started, &mut left_out, more, |d| println!("{}", told(d)))?;
    for part in alone {
        if until.is_some_and(|s| started.elapsed().as_secs_f64() > s) {
            left_out.push(format!("{} (no time)", part.name));
            continue;
        }
        let ended = run.alone(&part, None, every.clone(), "")?;
        println!("{}", told(&ended));
        done.push(ended);
    }
    let lasted = started.elapsed().as_secs_f64();
    if !w.is_near {
        let mut newer = Times::default();
        for d in done.iter().filter(|d| d.how.is_ok()) {
            newer.parts.insert(d.part.name.clone(), d.took);
            newer.tests.extend(d.tests.iter().map(|(t, s)| (format!("{}@{t}", d.part.program.name), *s)));
        }
        let mut kept = Times::at(&place.join("times"));
        kept.forget(&newer);
        kept.add(newer);
        _ = std::fs::write(place.join("times"), kept.render());
        if w.keeps_times {
            std::fs::write(root.join("crates/round/times"), kept.render()).map_err(|e| e.to_string())?;
        }
    }
    for d in done.iter().filter(|d| d.how.is_err()) {
        let again = run.alone(&d.part, Some(d.red.iter().cloned().collect()).filter(|_| !d.red.is_empty()), every.clone(), ".again")?;
        for test in if d.red.is_empty() { vec!["?".to_owned()] } else { d.red.clone() } {
            let still = again.how.is_err() && (again.red.contains(&test) || again.red.is_empty());
            let why = |d: &Done| d.how.as_ref().err().cloned().unwrap_or_default();
            red.push(format!("RED {} {test}: {} in the round, {}; {}", d.part.program.name, why(d), if still { format!("{} alone", why(&again)) } else { "ok alone".into() }, if still { again.log.display() } else { d.log.display() }) + d.reasons.get(&test).map_or("", |r| r));
        }
    }
    let (tests, ignored) = (done.iter().map(|d| d.part.tests.len()).sum::<usize>(), done.iter().map(|d| d.ignored).sum::<usize>());
    let mut skipped: BTreeMap<&String, Vec<String>> = BTreeMap::new();
    for (d, (why, tests)) in done.iter().flat_map(|d| d.skipped.iter().map(move |s| (d, s))) {
        skipped.entry(why).or_default().extend(tests.iter().map(|t| format!("{} {t}", d.part.program.name)));
    }
    skipped.iter().for_each(|(why, tests)| println!("SKIPPED {why}{}", tests.iter().map(|t| format!("\n  {t}")).collect::<String>()));
    let left = done.iter().filter(|d| d.how.is_ok()).map(|d| skipped_tests(d).len()).sum::<usize>();
    if !left_out.is_empty() {
        println!("LEFT OUT {} parts:\n  {}", left_out.len(), left_out.join("\n  "));
    }
    red.iter().for_each(|r| println!("{r}"));
    let worked: f64 = done.iter().map(|d| d.took.worked).sum();
    println!("{} parts, {tests} tests: {} ok, {} red, {left} SKIPPED at least in part, {ignored} ignored; {lasted:.0} s on {} cores, {worked:.0} s of work", done.len(), tests.saturating_sub(ignored + red.len() + left), red.len(), every.len());
    Ok(red.is_empty())
}

fn main() -> ExitCode {
    if std::env::args().skip(1).any(|a| a == "--help" || a == "-h") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    match wanted(std::env::args().skip(1)).and_then(round) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("{why}");
            ExitCode::from(2)
        }
    }
}
