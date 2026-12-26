use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const WITHOUT_LOOPS_IN_ONE_INSTRUCTION: &str = "glibc.cpu.x86_rep_movsb_threshold=1000000000:glibc.cpu.x86_rep_stosb_threshold=1000000000";

const COUNTING: [&str; 4] = ["--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null", "--vex-iropt-register-updates=allregs-at-mem-access"];

#[derive(Clone, Copy, PartialEq)]
enum Counts {
    Processor,
    Valgrind,
    Nothing,
}

pub struct Compiler {
    path: PathBuf,
    counts: Counts,
}

fn has_valgrind() -> bool {
    Command::new("valgrind").arg("--version").output().is_ok_and(|v| v.status.success())
}

fn counted_by_valgrind(line: &str) -> Option<u64> {
    let (before, count) = line.split_once("refs:")?;
    let is_of_instructions = before.trim_end().ends_with(" I");
    is_of_instructions.then(|| count.trim().replace(',', "").parse().ok())?
}

impl Compiler {
    pub fn with_std_prepared(path: &Path, place: &Path) -> Compiler {
        let counts = match () {
            _ if !cfg!(all(target_os = "linux", target_arch = "x86_64")) => Counts::Nothing,
            _ if super::instructions::are_counted() => Counts::Processor,
            _ if has_valgrind() => Counts::Valgrind,
            _ => panic!("nothing counts the work of the compiler here: `sysctl kernel.perf_event_paranoid=1` allows it to the processor, the package `valgrind` does it without"),
        };
        let _ = std::fs::remove_dir_all(place);
        std::fs::create_dir_all(place).unwrap();
        let program = place.join("nothing.dream");
        std::fs::write(&program, "fn main() {}\n").unwrap();
        let prepared = |compiler: Compiler| {
            let done = compiler.command(&["check", "--no-cache", program.to_str().unwrap()]).env("DREAM_WAITS_FOR_STD", "1").output().unwrap();
            assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
            compiler
        };
        let compiler = prepared(Compiler { path: path.to_owned(), counts: if counts == Counts::Valgrind { Counts::Nothing } else { counts } });
        if counts != Counts::Valgrind {
            return compiler;
        }
        let own = place.join("dream");
        std::fs::copy(path, &own).unwrap();
        prepared(Compiler { path: own, counts })
    }

    fn command(&self, args: &[&str]) -> Command {
        let mut command = match self.counts {
            Counts::Valgrind => {
                let mut c = Command::new("valgrind");
                c.args(COUNTING).arg(&self.path).env("DREAM_UNPACKED_ON_SIGNALS", "1");
                c
            }
            _ => Command::new(&self.path),
        };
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
            self.command(&args).output().unwrap()
        };
        let (done, processor) = if self.counts == Counts::Processor { super::instructions::counted(&mut run) } else { (run(), None) };
        let told = String::from_utf8_lossy(&done.stderr);
        if done.status.success() {
            let std = told.lines().find(|l| l.starts_with("std "));
            assert!(std.is_none_or(|std| std.split_whitespace().count() == 3), "std was read again within what is counted: {std:?}");
        }
        let count = match self.counts {
            Counts::Processor => processor,
            Counts::Valgrind => Some(told.lines().find_map(counted_by_valgrind).unwrap_or_else(|| panic!("valgrind counts nothing\n{told}"))),
            Counts::Nothing => None,
        };
        (done, count)
    }
}
