use crate::behaviour::{Behaviour, End};
use crate::pipeline::{self, Rejected};
use dream::cli::Engine;

const FUEL: u64 = 1 << 27;

pub struct Failure {
    pub signature: String,
    pub detail: String,
}

pub enum Verdict {
    Agreed(Behaviour),
    Rejected(Failure),
    Failed(Failure),
}

pub fn signature(kind: &str, message: &str) -> String {
    let mut out = format!("{kind}: ");
    let mut last = ' ';
    for c in message.lines().next().unwrap_or_default().chars().take(220) {
        let c = if c.is_ascii_digit() { '#' } else { c };
        if c != '#' || last != '#' {
            out.push(c);
        }
        last = c;
    }
    out
}

fn failure(kind: &str, message: String) -> Failure {
    Failure { signature: signature(kind, &message), detail: format!("{kind}: {message}") }
}

fn rejected(r: Rejected) -> Verdict {
    let first = r.errors().next().map(|d| d.msg.clone()).unwrap_or_default();
    Verdict::Rejected(Failure { signature: signature(r.phase, &first), detail: r.render() })
}

pub fn judge(text: &str) -> Verdict {
    let lowered = pipeline::check(text).and_then(|mut c| {
        c.prove(false)?;
        let plain = c.lower(false)?;
        c.prove(true)?;
        let assumed = c.lower(false)?;
        Ok((plain, assumed, c.lower(true).ok()))
    });
    let (plain, assumed, checked) = match lowered {
        Ok(modules) => modules,
        Err(r) => return rejected(r),
    };
    let debug = pipeline::run_native(&plain, Engine::Fast);
    if let Some(checked) = checked {
        let tested = pipeline::run_interpreted(&checked, FUEL);
        if let (End::Exit(_) | End::Trap(_), Some(difference)) = (&tested.end, tested.difference(&debug)) {
            return Verdict::Failed(failure("facts", difference));
        }
    }
    let interpreted = pipeline::run_interpreted(&assumed, FUEL);
    match &interpreted.end {
        End::Undefined(why) => return Verdict::Failed(failure("undefined", why.clone())),
        End::Crash(why) => return Verdict::Failed(failure("interpreter", why.clone())),
        End::TooLong => return Verdict::Failed(failure("interpreter", "ran out of fuel".into())),
        End::Exit(_) | End::Trap(_) => {}
    }
    let optimized = pipeline::run_native(&pipeline::optimized(&assumed), Engine::Optimizing);
    for (kind, other) in [("debug", &debug), ("optimized", &optimized)] {
        if let Some(difference) = interpreted.difference(other) {
            return Verdict::Failed(failure(kind, difference));
        }
    }
    Verdict::Agreed(interpreted)
}

#[cfg(all(test, target_arch = "x86_64", target_os = "linux"))]
mod tests {
    use super::*;
    use dream_base::par::par_for;
    use std::path::{Path, PathBuf};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn a_panic_ends_a_program_the_same_way_everywhere() {
        for main in ["fn main() needs Out {", "fn main(args: [str]) needs Out { Out.println(\"{args.len}\")"] {
            let text = format!("{main}\n    Out.println(\"before\")\n    panic(\"over\") }}\n");
            match judge(&text) {
                Verdict::Agreed(b) => assert!(matches!(b.end, End::Trap(_)) && b.stdout.ends_with(b"before\n") && b.stderr.starts_with(b"panic: over"), "{b:?}"),
                Verdict::Rejected(f) | Verdict::Failed(f) => panic!("{}", f.detail),
            }
        }
    }

    const NEEDS_THE_STACK_OF_A_PROCESS: [&str; 1] = ["frames_past_the_guard_page"];

    fn programs_in(folder: &Path, found: &mut Vec<PathBuf>) {
        for path in std::fs::read_dir(folder).unwrap().map(|e| e.unwrap().path()) {
            if path.is_dir() {
                programs_in(&path, found);
            } else if path.extension().is_some_and(|e| e == "dream") {
                found.push(path);
            }
        }
    }

    #[test]
    fn programs_behave_the_same_everywhere() {
        let mut programs = vec![];
        programs_in(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run"), &mut programs);
        let agreed = AtomicUsize::new(0);
        let wrong = Mutex::new(vec![]);
        par_for(programs.len(), 1, |i| {
            let name = programs[i].file_stem().unwrap().to_str().unwrap();
            match judge(&std::fs::read_to_string(&programs[i]).unwrap()) {
                Verdict::Agreed(b) => {
                    agreed.fetch_add(1, Ordering::Relaxed);
                    let written = std::fs::read(programs[i].with_extension("expect")).unwrap_or_default();
                    if matches!(b.end, End::Exit(0)) && !written.starts_with(b"== ") && written != b.stdout {
                        wrong.lock().unwrap().push(format!("{name}: other output than expected"));
                    }
                }
                Verdict::Failed(f) if f.detail.contains("Unsupported(\"system call") || f.detail.contains("ran out of fuel") => {}
                Verdict::Failed(_) if NEEDS_THE_STACK_OF_A_PROCESS.contains(&name) => {}
                Verdict::Rejected(f) | Verdict::Failed(f) => wrong.lock().unwrap().push(format!("{name}: {}", f.detail)),
            }
        });
        let wrong = wrong.into_inner().unwrap();
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        let agreed = agreed.into_inner();
        assert!(agreed * 10 > programs.len() * 8, "only {agreed} of {} programs could be judged", programs.len());
    }
}
