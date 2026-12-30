#![allow(dead_code)]
use std::collections::HashMap;
use std::io::{BufRead, Read};
use std::process::{Child, ExitStatus, Output};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

pub const LONGEST_REST: Duration = Duration::from_secs(300);
const LONGEST: Duration = Duration::from_secs(3600);
const SHARE_OF_WHO_ONLY_LOOKS: u32 = 100;
const TIMES_AS_LONG_WHERE_WORK_IS_NOT_SEEN: u32 = 4;
const FIRST_LOOK: Duration = Duration::from_micros(50);
const LOOKS_EVERY: Duration = Duration::from_millis(20);

pub struct Rest {
    process: u32,
    longest: Duration,
    began: Instant,
    since: Instant,
    worked: Option<Worked>,
    is_moved: bool,
}

impl Rest {
    pub fn of(child: &Child, longest: Duration) -> Rest {
        let now = Instant::now();
        Rest { process: child.id(), longest, began: now, since: now, worked: worked(child.id()), is_moved: false }
    }
    pub fn moves(&mut self) {
        (self.since, self.is_moved) = (Instant::now(), true);
    }
    pub fn is_too_long(&mut self) -> Option<String> {
        if self.began.elapsed() > LONGEST {
            return Some(format!("it did not end within {LONGEST:?}"));
        }
        if std::mem::take(&mut self.is_moved) {
            self.worked = worked(self.process);
        }
        let rested = self.since.elapsed();
        if rested < self.longest {
            return None;
        }
        let Some((before, now)) = self.worked.as_ref().zip(worked(self.process)) else {
            return (rested > self.longest * TIMES_AS_LONG_WHERE_WORK_IS_NOT_SEEN).then(|| format!("nothing came from it for {rested:?}"));
        };
        if since_then(before, &now) >= rested / SHARE_OF_WHO_ONLY_LOOKS {
            self.moves();
            return None;
        }
        Some(format!("nothing came from it for {rested:?}, and it did not work"))
    }
}

type Worked = HashMap<(u32, u64), u64>;

#[cfg(target_os = "linux")]
fn worked(process: u32) -> Option<Worked> {
    let mut found = Worked::new();
    let mut open = vec![process];
    while let Some(one) = open.pop() {
        let Ok(status) = std::fs::read_to_string(format!("/proc/{one}/stat")) else { continue };
        let numbers: Vec<u64> = status.rsplit(')').next()?.split_whitespace().skip(1).map(|n| n.parse().unwrap_or(0)).collect();
        if found.insert((one, *numbers.get(18)?), numbers[10..14].iter().sum()).is_some() {
            continue;
        }
        for thread in std::fs::read_dir(format!("/proc/{one}/task")).into_iter().flatten().flatten() {
            let children = std::fs::read_to_string(thread.path().join("children")).unwrap_or_default();
            open.extend(children.split_whitespace().filter_map(|n| n.parse::<u32>().ok()));
        }
    }
    (!found.is_empty()).then_some(found)
}

#[cfg(not(target_os = "linux"))]
fn worked(_: u32) -> Option<Worked> {
    None
}

fn since_then(before: &Worked, now: &Worked) -> Duration {
    let ticks: u64 = now.iter().map(|(who, ticks)| ticks.saturating_sub(before.get(who).copied().unwrap_or(0))).sum();
    Duration::from_millis(ticks * 10)
}

fn pieces(mut from: impl Read + Send + 'static) -> Receiver<Vec<u8>> {
    let (tell, told) = channel();
    std::thread::spawn(move || {
        let mut buffer = vec![0; 65536];
        while let Ok(n) = from.read(&mut buffer)
            && n > 0
            && tell.send(buffer[..n].to_vec()).is_ok()
        {}
    });
    told
}

#[track_caller]
fn gives_up(child: &mut Child, what: &str, why: &str, said: [&[u8]; 2]) -> ! {
    let _ = child.kill();
    let _ = child.wait();
    let [out, err] = said.map(String::from_utf8_lossy);
    panic!("{what} was ended: {why}; it said\n{out}\n{err}");
}

#[track_caller]
pub fn status(child: &mut Child) -> ExitStatus {
    status_within(child, "it", LONGEST_REST)
}

#[track_caller]
pub fn status_within(child: &mut Child, what: &str, longest: Duration) -> ExitStatus {
    let (mut rest, mut pause) = (Rest::of(child, longest), FIRST_LOOK);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return status;
        }
        if let Some(why) = rest.is_too_long() {
            gives_up(child, what, &why, [&[], &[]]);
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(LOOKS_EVERY);
    }
}

#[track_caller]
pub fn output(child: Child) -> Output {
    output_within(child, "it", LONGEST_REST)
}

#[track_caller]
pub fn output_within(mut child: Child, what: &str, longest: Duration) -> Output {
    drop(child.stdin.take());
    let mut rest = Rest::of(&child, longest);
    let ends = [child.stdout.take().map(pieces), child.stderr.take().map(pieces)];
    let mut said = [vec![], vec![]];
    for this in [0, 1] {
        while let Some(end) = &ends[this] {
            let one = match end.recv_timeout(Duration::from_secs(1).min(longest)) {
                Ok(piece) => Some(piece),
                Err(RecvTimeoutError::Disconnected) => break,
                Err(RecvTimeoutError::Timeout) => None,
            };
            let other = ends[1].iter().filter(|_| this == 0).flat_map(|e| e.try_iter()).collect::<Vec<_>>().concat();
            if one.is_some() || !other.is_empty() {
                rest.moves();
            } else if let Some(why) = rest.is_too_long() {
                gives_up(&mut child, what, &why, [&said[0], &said[1]]);
            }
            said[1].extend(other);
            said[this].extend(one.unwrap_or_default());
        }
    }
    let status = status_within(&mut child, what, longest);
    let [stdout, stderr] = said;
    Output { status, stdout, stderr }
}

#[track_caller]
pub fn line<R: BufRead + Send + 'static>(child: &mut Child, mut from: R) -> (String, R) {
    let mut rest = Rest::of(child, LONGEST_REST);
    let (tell, told) = channel();
    std::thread::spawn(move || {
        let mut line = String::new();
        let read = from.read_line(&mut line);
        let _ = tell.send((read.map(|_| line), from));
    });
    loop {
        match told.recv_timeout(Duration::from_secs(1)) {
            Ok((line, from)) => return (line.unwrap(), from),
            Err(RecvTimeoutError::Disconnected) => panic!("its words are not read"),
            Err(RecvTimeoutError::Timeout) => {}
        }
        if let Some(why) = rest.is_too_long() {
            gives_up(child, "it", &why, [&[], &[]]);
        }
    }
}
