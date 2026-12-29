use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const WITHOUT_LOOPS_IN_ONE_INSTRUCTION: &str = "glibc.cpu.x86_rep_movsb_threshold=1000000000:glibc.cpu.x86_rep_stosb_threshold=1000000000";

const BY_VALGRIND_PER_MILLE: u64 = 1_019;

#[derive(Clone, Copy, PartialEq)]
enum Counts {
    Processor,
    Valgrind,
    Nothing,
}

pub struct Compiler {
    path: PathBuf,
    counts: Counts,
    place: PathBuf,
    _place_is_taken: File,
}

fn has_valgrind() -> bool {
    Command::new("valgrind").arg("--version").output().is_ok_and(|v| v.status.success())
}

impl Compiler {
    pub fn with_std_prepared(path: &Path, place: &Path) -> Compiler {
        let counts = match () {
            _ if !cfg!(all(target_os = "linux", target_arch = "x86_64")) => Counts::Nothing,
            _ if super::instructions::are_counted() => Counts::Processor,
            _ if has_valgrind() => Counts::Valgrind,
            _ => panic!("nothing counts the work of the compiler here: `sysctl kernel.perf_event_paranoid=1` allows it to the processor, the package `valgrind` does it without"),
        };
        let by = match counts {
            Counts::Processor => "the processor",
            Counts::Valgrind => "valgrind, which counts up to 1.9 percent more: the limits are higher by that",
            Counts::Nothing => "nothing",
        };
        _ = std::io::Write::write_all(&mut std::io::stderr(), format!("\nCOUNTED: instructions of the compiler by {by}\n").as_bytes());
        let (place, taken) = super::taken::that_nobody_uses(place);
        let _ = std::fs::remove_dir_all(&place);
        std::fs::create_dir_all(&place).unwrap();
        let program = place.join("nothing.dream");
        std::fs::write(&program, "fn main() {}\n").unwrap();
        let prepared = |compiler: Compiler| {
            let done = compiler.command(&["--instr-atstart=no"], &["check", "--no-cache", program.to_str().unwrap()]).env("DREAM_WAITS_FOR_STD", "1").output().unwrap();
            assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
            compiler
        };
        let compiler = prepared(Compiler { path: path.to_owned(), counts: if counts == Counts::Valgrind { Counts::Nothing } else { counts }, place: place.clone(), _place_is_taken: taken });
        if counts != Counts::Valgrind {
            return compiler;
        }
        let own = place.join("dream");
        std::fs::copy(path, &own).unwrap();
        prepared(Compiler { path: own, counts, ..compiler })
    }

    pub fn place(&self) -> &Path {
        &self.place
    }

    pub fn may_take(&self, by_the_processor: u64) -> u64 {
        if self.counts == Counts::Valgrind { by_the_processor * BY_VALGRIND_PER_MILLE / 1000 } else { by_the_processor }
    }

    pub fn loads_a_state_in_parts(&self) -> bool {
        self.counts != Counts::Valgrind && super::instructions::memory_can_be_filled_on_demand()
    }

    fn command(&self, how: &[&str], args: &[&str]) -> Command {
        let mut command = match self.counts {
            Counts::Valgrind => {
                let mut c = Command::new("valgrind");
                c.args(["--tool=callgrind", "--callgrind-out-file=/dev/null"]).args(how).arg(&self.path);
                c
            }
            _ => Command::new(&self.path),
        };
        if cfg!(target_os = "linux") {
            let is_kept = |name: &str| ["PATH", "HOME", "TMPDIR", "XDG_CACHE_HOME"].contains(&name) || name.starts_with("DREAM_");
            command.env_clear().envs(std::env::vars_os().filter(|(name, _)| name.to_str().is_some_and(is_kept)));
        }
        command.args(args).env("DREAM_VERIFY", "0").env("GLIBC_TUNABLES", WITHOUT_LOOPS_IN_ONE_INSTRUCTION);
        command
    }

    pub fn run(&self, args: &[&str]) -> (Output, Option<u64>) {
        self.run_after(args, || {})
    }
    pub fn run_after(&self, args: &[&str], mut prepare: impl FnMut()) -> (Output, Option<u64>) {
        let args = [args, &["--time"]].concat();
        let mut run = || {
            prepare();
            self.command(&[], &args).output().unwrap()
        };
        let (done, processor) = if self.counts == Counts::Processor { super::instructions::counted(&mut run) } else { (run(), None) };
        let told = String::from_utf8_lossy(&done.stderr);
        if done.status.success() {
            let std = told.lines().find(|l| l.starts_with("std "));
            assert!(std.is_none_or(|std| std.split_whitespace().count() == 3), "std was read again within what is counted: {std:?}");
        }
        let count = match self.counts {
            Counts::Processor => processor,
            Counts::Valgrind => Some(told.lines().find_map(|l| l.split_once("Collected :")?.1.trim().parse().ok()).unwrap_or_else(|| panic!("valgrind counts nothing\n{told}"))),
            Counts::Nothing => None,
        };
        (done, count)
    }
}
