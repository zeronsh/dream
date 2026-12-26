use crate::process::{self, Used};
use std::ffi::OsString;
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

const FEWEST_RUNS: usize = 5;
const MOST_RUNS: usize = 1000;
const TIME_LIMIT: Duration = Duration::from_secs(3);

struct Run {
    wall: Duration,
    user: Duration,
    system: Duration,
    peak_kilobytes: i64,
}

fn measure(command: &mut Command) -> Result<Run, String> {
    let start = Instant::now();
    let child = process::when_written(|| command.spawn()).map_err(|e| format!("cannot run {}: {e}", command.get_program().display()))?;
    let Used { user, system, peak_kilobytes } = process::wait_and_measure(child)?;
    Ok(Run { wall: start.elapsed(), user, system, peak_kilobytes })
}

fn row(name: &str, mut times: Vec<Duration>) -> String {
    times.sort();
    let ms = |d: Duration| d.as_secs_f64() * 1e3;
    format!("{name:<8} {:>10.3} {:>10.3} {:>10.3}\n", ms(times[0]), ms(times[times.len() / 2]), ms(times[times.len() - 1]))
}

pub fn run(program: &Path, args: &[OsString]) -> Result<ExitCode, String> {
    let mut command = process::command(program, args);
    command.stdin(Stdio::null()).stdout(Stdio::null());
    let start = Instant::now();
    let mut runs = vec![];
    while runs.len() < FEWEST_RUNS || (runs.len() < MOST_RUNS && start.elapsed() < TIME_LIMIT) {
        runs.push(measure(&mut command)?);
    }
    let column = |f: fn(&Run) -> Duration| runs.iter().map(f).collect::<Vec<_>>();
    print!("{} runs of {}\nms              min     median        max\n", runs.len(), program.display());
    print!("{}{}{}", row("wall", column(|r| r.wall)), row("user", column(|r| r.user)), row("system", column(|r| r.system)));
    println!("memory   {:>10.1} MB at most", runs.iter().map(|r| r.peak_kilobytes).max().unwrap_or(0) as f64 / 1024.0);
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn measures_a_process_and_reports_failures() {
        let shell = |script: &str| measure(Command::new("/bin/sh").args(["-c", script]));
        let run = shell("sleep 0.05").unwrap();
        assert!(run.wall >= Duration::from_millis(50) && run.user < run.wall && (run.peak_kilobytes > 100 || cfg!(target_os = "freebsd")));
        assert_eq!(shell("exit 3").err().unwrap(), "the program failed with exit status 3");
        assert_eq!(shell("kill -9 $$").err().unwrap(), "the program was killed by signal 9");
    }
}
