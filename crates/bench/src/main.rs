mod process;
mod toolchain;

use process::{Cost, run};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Duration;
use toolchain::{TOOLCHAINS, Toolchain};

struct Options {
    dream: PathBuf,
    runs: usize,
    compiles: usize,
    instructions: bool,
    accept: bool,
    chosen: Vec<String>,
}

const USAGE: &str = "usage: dream-bench [--dream PATH] [--runs N] [--compiles N] [--instructions] [--accept] [PROGRAM]..

  --dream PATH      the compiler to measure (default: next to this program)
  --runs N          run every program N times, taking turns (default 7)
  --compiles N      also compile with every toolchain N times and compare time, size and memory
  --instructions    count instructions with callgrind on the small inputs of bench/small instead of timing
  --accept          write the expected outputs
";

fn options() -> Result<Options, String> {
    let beside = std::env::current_exe().map_err(|e| e.to_string())?.with_file_name("dream");
    let mut o = Options { dream: beside, runs: 7, compiles: 0, instructions: false, accept: false, chosen: vec![] };
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut value = || args.next().ok_or(format!("`{a}` needs a value"));
        let number = |v: String| v.parse().map_err(|_| format!("`{v}` is not a number"));
        match &*a {
            "--dream" => o.dream = value()?.into(),
            "--runs" => o.runs = number(value()?)?,
            "--compiles" => o.compiles = number(value()?)?,
            "--instructions" => o.instructions = true,
            "--accept" => o.accept = true,
            _ if a.starts_with('-') => return Err(USAGE.into()),
            _ => o.chosen.push(a),
        }
    }
    Ok(o)
}

struct Row {
    program: String,
    costs: Vec<Cost>,
    sizes: Vec<u64>,
}

struct Bench {
    options: Options,
    programs: PathBuf,
    out: PathBuf,
}

fn milliseconds(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

fn geometric_mean(ratios: &[f64]) -> f64 {
    (ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len().max(1) as f64).exp()
}

impl Bench {
    fn binary(&self, program: &str, toolchain: &Toolchain) -> PathBuf {
        self.out.join(format!("{program}.{}", toolchain.name))
    }
    fn compile(&self, program: &str, toolchain: &Toolchain) -> Result<Cost, String> {
        let source = toolchain.source(&self.programs, program);
        run(&mut toolchain.compile(&self.options.dream, &source, &self.binary(program, toolchain)), &self.out.join("messages"))
    }
    fn check(&self, program: &str, toolchain: &Toolchain, output: &Path) -> Result<(), String> {
        let expected = self.programs.join(program).with_extension("expect");
        let found = std::fs::read(output).map_err(|e| e.to_string())?;
        if self.options.accept && toolchain.name == "clang-O3" {
            return std::fs::write(&expected, &found).map_err(|e| e.to_string());
        }
        let wanted = std::fs::read(&expected).map_err(|_| format!("{} is missing; write it with --accept", expected.display()))?;
        if wanted == found { Ok(()) } else { Err(format!("{program}: the output of {} is wrong: {}", toolchain.name, String::from_utf8_lossy(&found))) }
    }
    fn run_all(&self, program: &str) -> Result<Row, String> {
        let contenders: Vec<&Toolchain> = TOOLCHAINS.iter().filter(|t| t.measured).collect();
        let output = self.out.join(format!("{program}.output"));
        let mut costs: Vec<Option<Cost>> = vec![None; contenders.len()];
        for _ in 0..self.options.runs {
            for turn in 0..contenders.len() {
                let i = if self.options.accept { (turn + 1) % contenders.len() } else { turn };
                let cost = run(&mut Command::new(self.binary(program, contenders[i])), &output)?;
                self.check(program, contenders[i], &output)?;
                costs[i] = Some(costs[i].map_or(cost, |c| c.least(cost)));
            }
        }
        let sizes = contenders.iter().map(|t| std::fs::metadata(self.binary(program, t)).map_or(0, |m| m.len())).collect();
        Ok(Row { program: program.into(), costs: costs.into_iter().flatten().collect(), sizes })
    }
    fn instructions(&self, program: &str, small: &str) -> Result<Vec<u64>, String> {
        let mut counts = vec![];
        for t in TOOLCHAINS.iter().filter(|t| t.measured) {
            let mut c = Command::new("valgrind");
            c.args(["--tool=callgrind", "--callgrind-out-file=/dev/null"]).arg(self.binary(program, t)).args(small.split(' '));
            let done = c.output().map_err(|e| format!("cannot run valgrind: {e}"))?;
            let text = String::from_utf8_lossy(&done.stderr).into_owned();
            let count = text.lines().find_map(|l| l.split_once("Collected :")?.1.trim().parse().ok());
            counts.push(count.ok_or(format!("{program}: no instruction count for {}: {text}", t.name))?);
        }
        Ok(counts)
    }
    fn count_instructions(&self, programs: &[String]) -> Result<(), String> {
        let list = std::fs::read_to_string(self.programs.with_file_name("small")).map_err(|e| format!("bench/small: {e}"))?;
        println!("{:<16} {:>12} {:>12} {:>12} {:>7}", "instructions", "dream", "clang-O3", "rustc-O", "ratio");
        let mut ratios = vec![];
        for p in programs {
            let small = list.lines().find_map(|l| l.strip_prefix(&**p)?.strip_prefix(' ')).ok_or(format!("bench/small has no size for {p}"))?;
            let n = self.instructions(p, small)?;
            ratios.push(n[0] as f64 / n[1].min(n[2]) as f64);
            println!("{p:<16} {:>12} {:>12} {:>12} {:>7.2}", n[0], n[1], n[2], ratios[ratios.len() - 1]);
        }
        println!("{:<16} {:>46.2}", "geometric mean", geometric_mean(&ratios));
        Ok(())
    }
    fn time_runs(&self, programs: &[String]) -> Result<(), String> {
        println!("{:<16} {:>8} {:>8} {:>8} {:>6} | {:>8} {:>8} {:>8} | {:>7} {:>7} {:>7} | {:>7} {:>7} {:>7}", "user ms", "dream", "clang", "rustc", "ratio", "+system", "clang", "rustc", "peak MB", "clang", "rustc", "size kB", "clang", "rustc");
        let mut ratios = vec![];
        for p in programs {
            let Row { program, costs, sizes } = self.run_all(p)?;
            let user: Vec<f64> = costs.iter().map(|c| milliseconds(c.user)).collect();
            let total: Vec<f64> = costs.iter().map(|c| milliseconds(c.total)).collect();
            let peak: Vec<f64> = costs.iter().map(|c| c.peak_kilobytes as f64 / 1024.0).collect();
            let size: Vec<f64> = sizes.iter().map(|s| *s as f64 / 1000.0).collect();
            let ratio = user[0] / user[1].min(user[2]);
            ratios.push(ratio);
            print!("{program:<16} {:>8.1} {:>8.1} {:>8.1} {ratio:>6.2}", user[0], user[1], user[2]);
            print!(" | {:>8.1} {:>8.1} {:>8.1}", total[0], total[1], total[2]);
            println!(" | {:>7.1} {:>7.1} {:>7.1} | {:>7.1} {:>7.1} {:>7.1}", peak[0], peak[1], peak[2], size[0], size[1], size[2]);
        }
        println!("{:<16} {:>33.2}", "geometric mean", geometric_mean(&ratios));
        Ok(())
    }
    fn time_compilers(&self, programs: &[String]) -> Result<(), String> {
        print!("\n{:<16}", "compile, wall ms");
        TOOLCHAINS.iter().for_each(|t| print!(" {:>11}", t.name));
        println!();
        let mut sums = [0.0; TOOLCHAINS.len()];
        for p in programs {
            let mut least = [Duration::MAX; TOOLCHAINS.len()];
            for _ in 0..self.options.compiles {
                for (i, t) in TOOLCHAINS.iter().enumerate() {
                    least[i] = least[i].min(self.compile(p, t)?.wall);
                }
            }
            print!("{p:<16}");
            for (sum, d) in sums.iter_mut().zip(least) {
                *sum += milliseconds(d);
                print!(" {:>11.1}", milliseconds(d));
            }
            println!();
        }
        print!("{:<16}", "sum");
        sums.iter().for_each(|s| print!(" {s:>11.1}"));
        println!();
        Ok(())
    }
}

fn bench() -> Result<(), String> {
    let options = options()?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../bench");
    let programs = root.join("programs");
    let mut names: Vec<String> = std::fs::read_dir(&programs)
        .map_err(|e| e.to_string())?
        .flatten()
        .filter_map(|e| Some(e.file_name().to_str()?.strip_suffix(".dream")?.to_owned()))
        .filter(|n| !n.is_empty() && (options.chosen.is_empty() || options.chosen.iter().any(|c| n.contains(&**c))))
        .collect();
    names.sort();
    if names.is_empty() {
        return Err("no such program".into());
    }
    let out = std::env::temp_dir().join(format!("dream-bench-{}", std::process::id()));
    std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    let b = Bench { options, programs, out };
    let done = (|| {
        for p in &names {
            std::thread::scope(|s| {
                let jobs: Vec<_> = TOOLCHAINS.iter().filter(|t| t.measured).map(|t| s.spawn(|| b.compile(p, t))).collect();
                jobs.into_iter().try_for_each(|j| j.join().unwrap().map(|_| ()))
            })?;
        }
        if b.options.instructions {
            return b.count_instructions(&names);
        }
        b.time_runs(&names)?;
        if b.options.compiles > 0 { b.time_compilers(&names) } else { Ok(()) }
    })();
    let _ = std::fs::remove_dir_all(&b.out);
    done
}

fn main() -> ExitCode {
    match bench() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
