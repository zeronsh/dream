#![allow(dead_code)]
use std::collections::HashMap;
use std::io::{BufRead, Read};
use std::process::{Child, ExitStatus, Output};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

#[cfg(target_os = "linux")]
#[path = "ended.rs"]
mod ended;

pub const LONGEST_REST: Duration = Duration::from_secs(300);
const SHOWN_AFTER: Duration = Duration::from_secs(60);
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
    stood: Option<String>,
    is_at_rest: bool,
}

impl Rest {
    pub fn of(child: &Child, longest: Duration) -> Rest {
        let now = Instant::now();
        Rest { process: child.id(), longest, began: now, since: now, worked: worked(child.id()), is_moved: false, stood: None, is_at_rest: false }
    }
    pub fn moves(&mut self) {
        (self.since, self.is_moved, self.stood) = (Instant::now(), true, None);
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
            if rested >= SHOWN_AFTER && self.stood.is_none() {
                self.stood = Some(stands_at(self.process));
                let did_not_work = self.worked.as_ref().zip(worked(self.process)).is_some_and(|(before, now)| since_then(before, &now) < rested / SHARE_OF_WHO_ONLY_LOOKS);
                if did_not_work && stands_in_the_emulator(self.process).is_some() {
                    return self.rests(rested);
                }
            }
            return None;
        }
        let Some((before, now)) = self.worked.as_ref().zip(worked(self.process)) else {
            return (rested > self.longest * TIMES_AS_LONG_WHERE_WORK_IS_NOT_SEEN).then(|| format!("nothing came from it for {rested:?}"));
        };
        if since_then(before, &now) >= rested / SHARE_OF_WHO_ONLY_LOOKS {
            self.moves();
            return None;
        }
        self.rests(rested)
    }
    fn rests(&mut self, rested: Duration) -> Option<String> {
        self.is_at_rest = true;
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

fn is_of_the_emulator(maps: &str, address: u64) -> bool {
    let mut end_of_it = 0;
    for line in maps.lines() {
        let mut parts = line.split_whitespace();
        let Some((from, to)) = parts.next().and_then(|r| r.split_once('-')) else { continue };
        let (Ok(from), Ok(to)) = (u64::from_str_radix(from, 16), u64::from_str_radix(to, 16)) else { continue };
        let name = parts.nth(4);
        if name.is_some_and(|n| n.rsplit('/').next().unwrap().starts_with("qemu-")) || name.is_none() && from == end_of_it {
            end_of_it = to;
            if (from..to).contains(&address) {
                return true;
            }
        }
    }
    false
}

pub fn waits_for_the_emulator(maps: &str, call: &str) -> bool {
    const FUTEX: &str = if cfg!(target_arch = "x86_64") { "202" } else { "98" };
    let mut words = call.split_whitespace();
    words.next() == Some(FUTEX) && words.next().and_then(|a| u64::from_str_radix(a.strip_prefix("0x")?, 16).ok()).is_some_and(|a| is_of_the_emulator(maps, a))
}

fn stands_in_the_emulator(process: u32) -> Option<u32> {
    let read = |one: u32, name: &str| std::fs::read_to_string(format!("/proc/{one}/{name}")).unwrap_or_default();
    let threads = |one: u32| std::fs::read_dir(format!("/proc/{one}/task")).map_or(0, |all| all.count());
    let parent = |one: u32| read(one, "stat").rsplit(')').next()?.split_whitespace().nth(1)?.parse::<u32>().ok();
    let is_still_a_copy = |one: u32| parent(one).is_some_and(|above| !read(one, "cmdline").is_empty() && read(one, "cmdline") == read(above, "cmdline"));
    let below = worked(process)?.into_keys().map(|k| k.0).filter(|one| *one != process && is_still_a_copy(*one));
    below.filter(|one| (1..=2).contains(&threads(*one))).find(|one| waits_for_the_emulator(&read(*one, "maps"), &read(*one, "syscall")))
}

fn stands_at(process: u32) -> String {
    let mut text = String::new();
    let read = |place: String| std::fs::read(place).map_or("?".into(), |b| String::from_utf8_lossy(&b).replace('\0', " ").trim().to_string());
    let mut each: Vec<u32> = worked(process).unwrap_or_default().into_keys().map(|k| k.0).collect();
    each.sort_unstable();
    let in_the_emulator = stands_in_the_emulator(process);
    for one in each {
        text += &format!("process {one}: {:.300}\n", read(format!("/proc/{one}/cmdline")));
        let threads: Vec<_> = std::fs::read_dir(format!("/proc/{one}/task")).into_iter().flatten().flatten().collect();
        if in_the_emulator == Some(one) {
            text += "  it waits for a lock of the emulator itself, which qemu-user copies in a fork while another thread holds it: a fault of qemu, not of the program\n";
        }
        for thread in threads {
            let of = |name: &str| read(thread.path().join(name).display().to_string());
            let stat = of("stat");
            let state = stat.rsplit(')').next().unwrap_or("?").trim().chars().next().unwrap_or('?');
            text += &format!("  thread {}: {state} in {}, system call {}\n", thread.file_name().display(), of("wchan"), of("syscall"));
        }
        for file in std::fs::read_dir(format!("/proc/{one}/fd")).into_iter().flatten().flatten() {
            let to = std::fs::read_link(file.path()).map_or("?".into(), |p| p.display().to_string());
            text += &format!("  file {} is {to}\n", file.file_name().display());
        }
    }
    text
}

pub struct Stood {
    pub said: String,
    pub is_of_the_emulator: bool,
}

fn gives_up(child: &mut Child, rest: &Rest, what: &str, why: &str, said: [&[u8]; 2]) -> Stood {
    let place = stands_at(child.id());
    let earlier = rest.stood.as_ref().filter(|stood| **stood != place).map_or(String::new(), |stood| format!("and after {SHOWN_AFTER:?} at\n{stood}"));
    let is_of_the_emulator = rest.is_at_rest && stands_in_the_emulator(child.id()).is_some();
    #[cfg(target_os = "linux")]
    let below = if is_of_the_emulator { ended::Started::below(child, &worked(child.id()).unwrap_or_default().into_keys().map(|k| k.0).collect::<Vec<_>>()) } else { vec![] };
    let _ = child.kill();
    #[cfg(target_os = "linux")]
    below.iter().for_each(|one| _ = one.tell(ended::KILL));
    let _ = child.wait();
    let [out, err] = said.map(String::from_utf8_lossy);
    Stood { said: format!("{what} was ended: {why}; it stood at\n{place}{earlier}it said\n{out}\n{err}"), is_of_the_emulator }
}

#[track_caller]
pub fn status(child: &mut Child) -> ExitStatus {
    status_within(child, "it", LONGEST_REST)
}

#[track_caller]
pub fn status_within(child: &mut Child, what: &str, longest: Duration) -> ExitStatus {
    status_or_where_it_stood(child, what, longest).unwrap_or_else(|stood| panic!("{}", stood.said))
}

fn status_or_where_it_stood(child: &mut Child, what: &str, longest: Duration) -> Result<ExitStatus, Stood> {
    let (mut rest, mut pause) = (Rest::of(child, longest), FIRST_LOOK);
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return Ok(status);
        }
        if let Some(why) = rest.is_too_long() {
            return Err(gives_up(child, &rest, what, &why, [&[], &[]]));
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
pub fn output_within(child: Child, what: &str, longest: Duration) -> Output {
    output_or_where_it_stood(child, what, longest).unwrap_or_else(|stood| panic!("{}", stood.said))
}

pub fn output_or_where_it_stood(mut child: Child, what: &str, longest: Duration) -> Result<Output, Stood> {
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
                return Err(gives_up(&mut child, &rest, what, &why, [&said[0], &said[1]]));
            }
            said[1].extend(other);
            said[this].extend(one.unwrap_or_default());
        }
    }
    let status = status_or_where_it_stood(&mut child, what, longest)?;
    let [stdout, stderr] = said;
    Ok(Output { status, stdout, stderr })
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
            panic!("{}", gives_up(child, &rest, "it", &why, [&[], &[]]).said);
        }
    }
}
