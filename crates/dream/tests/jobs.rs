use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const DREAM: &str = env!("CARGO_BIN_EXE_dream");
const FUNCTIONS: usize = 1500;

fn place(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("jobs").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let each: String = (0..FUNCTIONS).map(|k| format!("fn f{k}(a: [u32], n: u32) -> u32 {{\n    var x = n\n    for i in 0..a.len {{ if a[i] > {k} {{ x = x *% a[i] ^ {k} }} else {{ x = x +% a[i] }} }}\n    x\n}}\n\n")).collect();
    let calls: String = (0..FUNCTIONS).map(|k| format!("    x = f{k}([x, {k}], x)\n")).collect();
    std::fs::write(dir.join("main.dream"), format!("{each}fn all(n: u32) -> u32 {{\n    var x = n\n{calls}    x\n}}\n\ntest \"all\" {{ expect all(1) == all(1) }}\n\nfn main() needs Out {{ Out.println(\"{{all(1) == all(1)}}\") }}\n")).unwrap();
    dir
}

fn dream(compiler: &Path, dir: &Path, jobs: Option<&str>, args: &[&str]) -> Command {
    let mut c = Command::new(compiler);
    c.args(args).current_dir(dir).env("XDG_CACHE_HOME", dir.join("cache")).env("DREAM_WAITS_FOR_STD", "1").env("NO_COLOR", "1").env_remove("DREAM_JOBS").stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::piped());
    jobs.into_iter().for_each(|n| _ = c.env("DREAM_JOBS", n));
    c
}

#[cfg(target_os = "linux")]
fn most_threads(command: &mut Command) -> usize {
    let mut child = command.spawn().unwrap();
    let tasks = format!("/proc/{}/task", child.id());
    let mut most = 0;
    while child.try_wait().unwrap().is_none() {
        most = most.max(std::fs::read_dir(&tasks).map_or(0, Iterator::count));
        std::thread::sleep(std::time::Duration::from_micros(200));
    }
    let Output { status, stderr, .. } = child.wait_with_output().unwrap();
    assert!(status.success(), "{command:?}: {}", String::from_utf8_lossy(&stderr));
    most
}

#[cfg(target_os = "linux")]
#[test]
fn every_command_uses_as_many_threads_as_the_environment_says_unless_it_is_told_otherwise() {
    let dir = place("threads");
    let its_own = dir.join("dream");
    std::fs::hard_link(DREAM, &its_own).or_else(|_| std::fs::copy(DREAM, &its_own).map(drop)).unwrap();
    assert!(dream(DREAM.as_ref(), &dir, None, &["check", "main.dream"]).status().unwrap().success());
    let commands: [(&[&str], bool); 7] = [
        (&["check", "--no-cache", "main.dream"], true),
        (&["build", "--no-cache", "-o", "out", "main.dream"], true),
        (&["build", "-O", "--no-cache", "-o", "out", "main.dream"], true),
        (&["run", "--no-cache", "main.dream"], true),
        (&["test", "--no-cache", "main.dream"], true),
        (&["query", "all", "--no-cache", "main.dream"], true),
        (&["make-std", "64"], false),
    ];
    for (args, takes_jobs) in commands {
        let most = |jobs, more: &[&str]| {
            let mut command = dream(if takes_jobs { DREAM.as_ref() } else { &its_own }, &dir, Some(jobs), &[&args[..1], more, &args[1..]].concat());
            if !takes_jobs {
                let _ = std::fs::remove_file(its_own.with_extension("std"));
            }
            most_threads(&mut command)
        };
        let (one, many) = (most("1", &[]), most("12", &[]));
        assert!(one <= 3 && many >= 8, "{args:?}: {one} threads with DREAM_JOBS=1, {many} with 12");
        if takes_jobs {
            let (one, many) = (most("12", &["-j1"]), most("1", &["-j12"]));
            assert!(one <= 3 && many >= 8, "{args:?}: {one} threads with -j1 and DREAM_JOBS=12, {many} with -j12 and DREAM_JOBS=1");
        }
    }
}

#[test]
fn a_number_of_jobs_that_is_none_is_refused_unless_another_is_given() {
    let dir = place("refused");
    for wrong in ["0", "-2", "many", "1.5"] {
        let o = dream(DREAM.as_ref(), &dir, Some(wrong), &["check", "main.dream"]).output().unwrap();
        let said = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.code() == Some(2) && said.contains(&format!("`DREAM_JOBS` needs a positive number, not `{wrong}`")), "{said}");
        assert!(dream(DREAM.as_ref(), &dir, Some(wrong), &["check", "-j2", "main.dream"]).status().unwrap().success());
    }
    assert!(dream(DREAM.as_ref(), &dir, Some(""), &["check", "main.dream"]).status().unwrap().success());
}
