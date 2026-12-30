#[path = "common/patient.rs"]
mod patient;

use std::io::{BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};

const DREAM: &str = env!("CARGO_BIN_EXE_dream");

fn folder(name: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("beside").join(name);
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

fn write(place: &Path, text: &str) {
    std::fs::create_dir_all(place.parent().unwrap()).unwrap();
    let new = place.with_extension("new");
    std::fs::write(&new, text).unwrap();
    while let Err(e) = std::fs::rename(&new, place) {
        assert!(cfg!(windows) && e.kind() == std::io::ErrorKind::PermissionDenied, "{e}");
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
}

fn says(word: &str) -> String {
    format!("fn main()\n    needs Out\n{{\n    Out.println(\"{word}\")\n}}\n\nfn own() -> str {{ \"{word}\" }}\n\ntest \"{word}\" {{\n    assert own() == \"{word}\"\n}}\n")
}

fn waits(word: &str) -> String {
    format!("fn main()\n    needs Alloc, In, Out\n    fails IoError\n{{\n    Out.println(\"{word}\")\n    Out.flush()\n    var line: String = \"\"\n    let _ = In.read_line(mut line)?\n    Out.println(\"{word} again\")\n}}\n")
}

fn dream(folder: &Path, args: &[&str]) -> Command {
    let mut c = Command::new(DREAM);
    c.args(args).current_dir(folder).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    c
}

fn text(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr)
}

fn first_line(child: &mut Child) -> (String, BufReader<std::process::ChildStdout>) {
    let out = BufReader::new(child.stdout.take().unwrap());
    let (line, out) = patient::line(child, out);
    (line.trim_end().into(), out)
}

fn programs_below(folder: &Path) -> Vec<String> {
    let mut all = vec![];
    for entry in std::fs::read_dir(folder).into_iter().flatten().map(|e| e.unwrap()) {
        if entry.path().is_dir() {
            all.extend(programs_below(&entry.path()));
        } else {
            all.push(entry.file_name().to_string_lossy().trim_end_matches(".exe").to_owned());
        }
    }
    all.sort();
    all
}

#[test]
fn what_is_measured_stays_the_program_that_was_built() {
    let place = folder("measured");
    let source = place.join("app/main.dream");
    write(&source, "use std.time.millis\n\nfn main()\n    needs Io\n{\n    Io.sleep(millis(60)) else {}\n}\n");
    let bench = || dream(&place, &["bench", "app"]);
    let mut first = bench().spawn().unwrap();
    while first.try_wait().unwrap().is_none() && programs_below(&place.join("app/.dream/bench")).is_empty() {
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    std::thread::sleep(std::time::Duration::from_millis(100));
    write(&source, "fn main()\n    needs Proc\n{\n    Proc.exit(7)\n}\n");
    for _ in 0..3 {
        let second = bench().output().unwrap();
        assert!(text(&second).contains("the program failed with exit status 7"), "{}", text(&second));
    }
    let first = patient::output(first);
    assert!(first.status.success(), "{}", text(&first));
}

#[test]
fn a_program_that_runs_keeps_its_place_and_the_place_beside_it_is_cleared() {
    let place = folder("running");
    let source = place.join("app/main.dream");
    let run = || {
        let done = dream(&place, &["run", "--release", "app"]).output().unwrap();
        assert!(done.status.success(), "{}", text(&done));
        text(&done)
    };
    write(&source, &waits("one"));
    let mut first = dream(&place, &["run", "--release", "app"]).stdin(Stdio::piped()).spawn().unwrap();
    let (said, rest) = first_line(&mut first);
    assert_eq!(said, "one");
    write(&source, &waits("two"));
    let mut second = dream(&place, &["run", "--release", "app"]).stdin(Stdio::piped()).spawn().unwrap();
    assert_eq!(first_line(&mut second).0, "two");
    second.kill().unwrap();
    second.wait().unwrap();
    write(&source, &says("three"));
    assert_eq!(run(), "three\n");
    assert_eq!(run(), "three\n");
    first.stdin.take().unwrap().write_all(b"go\n").unwrap();
    let (last, _rest) = patient::line(&mut first, rest);
    assert_eq!((last.trim_end(), patient::status(&mut first).success()), ("one again", true));
    write(&source, &says("four"));
    assert_eq!(run(), "four\n");
    if !cfg!(windows) {
        assert_eq!(programs_below(&place.join("app/.dream/run")), ["app"]);
    }
}

#[test]
fn runs_at_the_same_time_each_give_their_own_answer() {
    const WORKERS: usize = 8;
    const ROUNDS: usize = 24;
    let place = folder("together");
    let ways: [&[&str]; 5] = [&["run", "--debug"], &["run", "--release"], &["test", "--debug"], &["test", "--release"], &["run", "--debug", "-o", "named"]];
    let wrong: Vec<String> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..WORKERS).map(|w| {
            let place = &place;
            s.spawn(move || {
                let mut wrong = vec![];
                for round in 0..ROUNDS {
                    let word = format!("w{w}r{}", round / 2);
                    let of = format!("w{w}/app");
                    write(&place.join(&of).join("main.dream"), &says(&word));
                    let way = ways[(round + w / 2) % ways.len()];
                    let done = dream(place, &[way, &["--cache", "kept", &of]].concat()).output().unwrap();
                    let said = text(&done);
                    if !done.status.success() || !said.contains(&word) && !said.contains("passed") || said.contains("w") && !said.contains(&word) {
                        wrong.push(format!("{way:?} of {word}: {said}"));
                    }
                }
                wrong
            })
        }).collect();
        workers.into_iter().flat_map(|w| w.join().unwrap()).collect()
    });
    assert!(wrong.is_empty(), "{} wrong:\n{}", wrong.len(), wrong.join("\n"));
    for command in ["run", "test"] {
        write(&place.join("w0/app/main.dream"), &says("last"));
        assert!(dream(&place, &[command, "--cache", "kept", "w0/app"]).output().unwrap().status.success());
    }
}

#[test]
fn runs_that_write_one_named_program_never_wait_for_themselves() {
    const WORKERS: usize = 8;
    const ROUNDS: usize = 30;
    const STANDS_STILL: std::time::Duration = std::time::Duration::from_secs(600);
    let place = folder("one_name");
    let wrong: Vec<String> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..WORKERS).map(|w| {
            let place = &place;
            s.spawn(move || {
                let of = format!("w{w}/app");
                for round in 0..ROUNDS {
                    let word = format!("w{w}r{round}");
                    write(&place.join(&of).join("main.dream"), &says(&word));
                    let mut run = dream(place, &["run", "--debug", "-o", "named", "--cache", "kept", &of]).spawn().unwrap();
                    let begin = std::time::Instant::now();
                    while run.try_wait().unwrap().is_none() {
                        if begin.elapsed() > STANDS_STILL {
                            run.kill().unwrap();
                            run.wait().unwrap();
                            return Some(format!("{word} stands still"));
                        }
                        std::thread::sleep(std::time::Duration::from_millis(1));
                    }
                    let said = text(&patient::output(run));
                    if said != format!("{word}\n") {
                        return Some(format!("{word}: {said}"));
                    }
                }
                None
            })
        }).collect();
        workers.into_iter().filter_map(|w| w.join().unwrap()).collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_run_after_a_change_never_answers_for_the_text_before_it() {
    const WORKERS: usize = 6;
    const ROUNDS: usize = 40;
    let place = folder("changed");
    let wrong: Vec<String> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..WORKERS).map(|w| {
            let place = place.join(format!("w{w}"));
            s.spawn(move || {
                let source = place.join("app/main.dream");
                let mut wrong = vec![];
                for round in 0..ROUNDS {
                    let [old, new] = ["old", "new"].map(|x| format!("{x}{round:02}"));
                    write(&source, &says(&old));
                    let first = dream(&place, &["run", "app"]).spawn().unwrap();
                    std::thread::sleep(std::time::Duration::from_millis((round % 14) as u64));
                    write(&source, &says(&new));
                    let second = text(&dream(&place, &["run", "app"]).output().unwrap());
                    let first = text(&patient::output(first));
                    if second != format!("{new}\n") || first != format!("{old}\n") && first != format!("{new}\n") {
                        wrong.push(format!("round {round}: {first}{second}"));
                    }
                }
                write(&source, &says("last"));
                assert_eq!(text(&dream(&place, &["run", "app"]).output().unwrap()), "last\n");
                let left = programs_below(&place.join("app/.dream/run"));
                assert!(cfg!(windows) || left == ["app"], "{left:?}");
                wrong
            })
        }).collect();
        workers.into_iter().flat_map(|w| w.join().unwrap()).collect()
    });
    assert!(wrong.is_empty(), "{} of {} wrong:\n{}", wrong.len(), WORKERS * ROUNDS, wrong.join("\n"));
}

#[test]
fn a_change_right_after_a_change_is_never_answered_with_the_program_before() {
    let place = folder("quick");
    let source = place.join("app/main.dream");
    for i in 0..40 {
        let word = format!("v{i:02}");
        write(&source, &says(&word));
        let mode = if i % 3 == 0 { "--release" } else { "--debug" };
        let done = dream(&place, &["run", mode, "app"]).output().unwrap();
        assert_eq!(text(&done), format!("{word}\n"), "{mode}");
    }
}

#[test]
fn a_workspace_built_in_two_ways_at_once_never_keeps_the_other_ones_programs() {
    let place = folder("workspace");
    write(&place.join("dream.toml"), "[workspace]\nmembers = [\"apps\"]\n");
    let programs = ["one", "two"];
    let change = |i: usize| programs.iter().for_each(|p| write(&place.join("apps").join(p).join("main.dream"), &says(&format!("{p} {i:03}"))));
    let build = |mode: &str| dream(&place, &["build", mode]);
    let sizes = || programs.map(|p| std::fs::metadata(place.join(".dream/build").join(format!("{p}{}", std::env::consts::EXE_SUFFIX))).unwrap().len());
    let alone = |mode: &str| {
        let done = build(mode).output().unwrap();
        assert!(done.status.success(), "{}", text(&done));
        sizes()
    };
    change(0);
    let wanted = ["--debug", "--release"].map(|mode| (mode, alone(mode)));
    assert_ne!(wanted[0].1, wanted[1].1);
    for i in 1..=20 {
        change(i);
        std::thread::sleep(std::time::Duration::from_millis(30));
        let both = wanted.map(|w| build(w.0).spawn().unwrap());
        both.into_iter().for_each(|b| assert!(patient::output(b).status.success()));
        for (mode, size) in &wanted {
            assert_eq!(alone(mode), *size, "round {i}: {mode}");
        }
    }
}

#[test]
fn packages_added_at_the_same_time_are_all_listed() {
    let place = folder("added");
    let names: Vec<String> = (0..4).map(|i| format!("pack{i}")).collect();
    for name in &names {
        write(&place.join(name).join("dream.toml"), &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"));
        write(&place.join(name).join("src").join(format!("{name}.dream")), "pub fn one() -> u32 { 1 }\n");
    }
    let app = place.join("app");
    for _ in 0..6 {
        let _ = std::fs::remove_dir_all(&app);
        write(&app.join("src/main.dream"), "fn main() {}\n");
        write(&app.join("dream.toml"), "[dependencies]\n");
        let all: Vec<Child> = names.iter().map(|n| dream(&app, &["add", &format!("../{n}")]).spawn().unwrap()).collect();
        all.into_iter().map(|c| patient::output(c)).for_each(|o| assert!(o.status.success(), "{}", text(&o)));
        for file in ["dream.toml", "dream.lock"] {
            let listed = std::fs::read_to_string(app.join(file)).unwrap();
            assert!(names.iter().all(|n| listed.contains(n.as_str())), "{file}:\n{listed}");
        }
    }
}

#[test]
#[cfg(target_os = "linux")]
fn who_waits_for_one_that_works_is_not_ended() {
    use std::time::Duration;
    let rests = |script: &str| {
        let mut child = Command::new("sh").args(["-c", script]).spawn().unwrap();
        let mut rest = patient::Rest::of(&child, Duration::from_secs(2));
        let looks = (0..30).map(|_| (std::thread::sleep(Duration::from_millis(250)), rest.is_too_long()).1);
        let why = looks.flatten().next();
        assert!(child.try_wait().unwrap().is_none(), "{script} ended by itself");
        child.kill().unwrap();
        child.wait().unwrap();
        why
    };
    let works = "while [ -e /proc/$$ ]; do :; done";
    let [child, grandchild] = [format!("sh -c \"{works}\"; true"), format!("sh -c \"sh -c '{works}'; true\"; true")];
    let resting = ["sleep 20; true", "sh -c 'sleep 20; true'; true"];
    std::thread::scope(|s| {
        for script in [works, &child, &grandchild] {
            s.spawn(move || assert_eq!(rests(script), None, "{script}"));
        }
        for script in resting {
            s.spawn(move || assert!(rests(script).is_some_and(|why| why.ends_with("it did not work")), "{script}"));
        }
    });
}
