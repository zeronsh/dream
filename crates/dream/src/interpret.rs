use dream_base::{SourceMap, Span};
use dream_interp::{Host, HostMem, Limits, Machine, Outcome, Res, Stop, Val};
use dream_ir::Module;
use std::cell::{Cell, RefCell};
use std::ffi::OsString;
use std::process::ExitCode;
use std::rc::Rc;

const READ_AT_ONCE: usize = 32;
const READ: i64 = 0;
const WRITE: i64 = 1;
const CLOSE: i64 = 3;
const FSTAT: i64 = 5;
const SEEK: i64 = 8;
const MMAP: i64 = 9;
const MOST_OF_A_BLOCK: i64 = 1 << 31;
const NO_MEMORY: i64 = -12;
const MPROTECT: i64 = 10;
const MUNMAP: i64 = 11;
const IOCTL: i64 = 16;
const SET_ATTRIBUTE: i64 = 188;
const GET_ATTRIBUTE: i64 = 191;
const LIST_ATTRIBUTES: i64 = 194;
const REMOVE_ATTRIBUTE: i64 = 197;
const FUTEX: i64 = 202;
const WAIT_OR_WAKE: i64 = 1;
const WAIT: i64 = 0;
const CHANGED_BEFORE: i64 = -11;
const TIME_IS_UP: i64 = -110;
const SIGNAL_ACTION: i64 = 13;
const CUT_FILE: i64 = 7;
const PREAD: i64 = 17;
const PWRITE: i64 = 18;
const WRITEV: i64 = 20;
const MREMAP: i64 = 25;
const MINCORE: i64 = 27;
const MADVISE: i64 = 28;
const DONTNEED: i64 = 4;
const INSTALLS_A_GUARD: i64 = 102;
const MOVES_AND_LEAVES: i64 = 5;
const MADVISE_OF_MANY: i64 = 440;
const NANOSLEEP: i64 = 35;
const GETPID: i64 = 39;
const SENDFILE: i64 = 40;
const MODULE_OF_PANICS: &str = "std.rt";
const FORK: i64 = 57;
const SET_TIMER: i64 = 38;
const EXIT: i64 = 60;
const WAIT_FOR_CHILD: i64 = 61;
const FCNTL: i64 = 72;
const FLOCK: i64 = 73;
const FSYNC: i64 = 74;
const FDATASYNC: i64 = 75;
const FTRUNCATE: i64 = 77;
const GETCWD: i64 = 79;
const RENAME: i64 = 82;
const MKDIR: i64 = 83;
const RMDIR: i64 = 84;
const LINK: i64 = 86;
const UNLINK: i64 = 87;
const FCHMOD: i64 = 91;
const FCHOWN: i64 = 93;
const STATFS: i64 = 137;
const AFFINITY: i64 = 204;
const GETDENTS: i64 = 217;
const CLOCK_GETTIME: i64 = 228;
const EXIT_GROUP: i64 = 231;
const OPENAT: i64 = 257;
const FCHOWNAT: i64 = 260;
const NEWFSTATAT: i64 = 262;
const UNLINKAT: i64 = 263;
const LINKAT: i64 = 265;
const SYMLINKAT: i64 = 266;
const READLINKAT: i64 = 267;
const FCHMODAT: i64 = 268;
const UTIMENSAT: i64 = 280;
const FALLOCATE: i64 = 285;
const PWRITEV: i64 = 296;
const PWRITEV2: i64 = 328;
const LIMITS: i64 = 302;
const RENAMEAT2: i64 = 316;
const GETRANDOM: i64 = 318;
const MEMFD_CREATE: i64 = 319;
const COPY_FILE_RANGE: i64 = 326;
const RING_SETUP: i64 = 425;
const OPENAT2: i64 = 437;
const FACCESSAT2: i64 = 439;
const SIZE_OF_STAT: i64 = 144;
const SIZE_OF_SPACE: i64 = 120;
const SIZE_OF_TIME: i64 = 16;
const SIZE_OF_PART: i64 = 16;
const PAST_THE_CACHE: i64 = 0o40000;
const ABOUT_THE_INTERPRETER: &[u8] = b"/proc/self/";
const LIMIT_OF_FILES: i64 = 7;
const SIZE_OF_LIMITS: i64 = 16;
const LIMIT_OF_ADDRESSES: i64 = 9;
const NOT_THERE: i64 = -2;
const NOT_OFFERED: i64 = -38;
const NOT_ANSWERED: i64 = i64::MIN;
const NO_CHILDREN: i64 = -10;
const NOT_A_TERMINAL: i64 = -25;
const OPENS_THE_OTHER_SIDE: i64 = 0x4004_5431;
const PENDING_WORD: u64 = 7;
const SAID_WORD: u64 = 227;
const ENTRY_STACK_WORD: u64 = 10;
const PAGE: u64 = 4096;
const LONGEST_PATH: u64 = 4096;
const TRAPPED: u8 = 101;
const UNDEFINED: u8 = 102;
const MOST_CALLS: usize = 10;
const MAP_SHARED: i64 = 1;
const WRITABLE: i64 = 2;
const NOT_FOR_TESTS: u64 = u64::MAX;
const SHARED_ROOM: usize = 4096;
const SHARED_PER_TEST: usize = 32;
const SHARED_HEAD: usize = 64;
const SHARED_LOGS: usize = 24;
const TEST_RUNNING: u8 = 1;
const TEST_FAILED: u8 = 3;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use here::really;
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
use elsewhere::really;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod here;
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
mod elsewhere;

struct Terminal {
    exit: Rc<Cell<Option<u8>>>,
    open_line: Rc<Cell<bool>>,
    shared: Rc<RefCell<Shared>>,
    closed: std::collections::HashSet<i64>,
    args: Vec<String>,
}

struct Shared {
    at: u64,
    bytes: Vec<u8>,
}

impl Shared {
    fn go_on(&mut self, machine: &Machine) -> bool {
        let Some(tests) = self.bytes.len().checked_sub(SHARED_ROOM).map(|n| n / SHARED_PER_TEST) else { return false };
        let Ok(now) = machine.read(Val::ptr(std::mem::take(&mut self.at)), self.bytes.len() as u64) else { return false };
        self.bytes = now.0;
        let first = SHARED_HEAD + tests * SHARED_LOGS;
        let states = &mut self.bytes[first..first + tests];
        let running = states.iter().position(|s| *s == TEST_RUNNING);
        running.is_some_and(|i| {
            states[i] = TEST_FAILED;
            true
        })
    }
}

fn path(mem: &mut dyn HostMem, at: i64) -> Res<Vec<u8>> {
    let mut found = vec![];
    for i in 0..LONGEST_PATH {
        found.extend(mem.read(at as u64 + i, 1)?);
        if found.last() == Some(&0) {
            break;
        }
    }
    Ok(found)
}

fn into(mem: &mut dyn HostMem, at: i64, size: i64, call: impl FnOnce(i64) -> i64) -> Res<i64> {
    let mut bytes = vec![0u8; size.max(0) as usize];
    let n = call(bytes.as_mut_ptr() as i64);
    if n > 0 {
        mem.write(at as u64, &bytes[..(n as usize).min(bytes.len())])?;
    }
    Ok(n)
}

fn asked(mem: &mut dyn HostMem, at: i64, size: i64, call: impl FnOnce(i64) -> i64) -> Res<i64> {
    if size > 0 { into(mem, at, size, call) } else { Ok(call(0)) }
}

fn facts(mem: &mut dyn HostMem, at: i64, size: i64, call: impl FnOnce(i64) -> i64) -> Res<i64> {
    let mut bytes = vec![0u8; size as usize];
    let n = call(bytes.as_mut_ptr() as i64);
    if n == 0 {
        mem.write(at as u64, &bytes)?;
    }
    Ok(n)
}

fn what_it_is(call: i64) -> &'static str {
    match call {
        41..=55 | 288 | 299 | 307 => " for the network",
        22 | 293 => " for a pipe",
        56..=59 | 247 | 434 => " for another process",
        13 | 14 | 62 | 131 | 282 | 289 => " for signals",
        72 => " that locks a part of a file",
        7 | 23 | 232 | 233 | 270 | 271 | 281 | 291 | 426 | 427 | 441 => " that waits for several files",
        _ => "",
    }
}

impl Terminal {
    fn written(&mut self, fd: i64, bytes: &[u8]) -> i64 {
        if fd == 2 {
            self.open_line.set(!bytes.ends_with(b"\n"));
        }
        really(WRITE, &[fd, bytes.as_ptr() as i64, bytes.len() as i64])
    }
    fn on_web(&mut self, mem: &mut dyn HostMem, name: &str, args: &[Val]) -> Option<Res<Vec<Val>>> {
        let nanos = |clock: i64| {
            let mut parts = [0i64; 2];
            really(CLOCK_GETTIME, &[clock, parts.as_mut_ptr() as i64]);
            vec![Val::f64(parts[0] as f64 * 1e3 + parts[1] as f64 / 1e6)]
        };
        let mut act = || {
            Ok(match name {
                "write" => {
                    let bytes = mem.read(args[1].w[0], args[2].w[0])?;
                    self.written(args[0].w[0] as i64, &bytes);
                    vec![]
                }
                "now" => nanos(1),
                "wall" => nanos(0),
                "random" => {
                    let mut bytes = vec![0; args[1].w[0] as usize];
                    really(GETRANDOM, &[bytes.as_mut_ptr() as i64, bytes.len() as i64, 0]);
                    mem.write(args[0].w[0], &bytes)?;
                    vec![]
                }
                "wake_at" => {
                    let at = f64::from_bits(args[0].w[0]);
                    if at < 0.0 {
                        return Err(Stop::Unsupported("the program waits for the page, which only a compiled program can do".into()));
                    }
                    let now = f64::from_bits(nanos(1)[0].w[0]);
                    std::thread::sleep(std::time::Duration::from_secs_f64((at - now).max(0.0) / 1e3));
                    vec![]
                }
                "args" => {
                    let bytes: Vec<u8> = self.args.iter().flat_map(|a| a.bytes().chain([0])).collect();
                    if args[1].w[0] >= bytes.len() as u64 {
                        mem.write(args[0].w[0], &bytes)?;
                    }
                    vec![Val::new(dream_ir::Type::I32, bytes.len() as u64)]
                }
                "exit" => {
                    self.exit.set(Some(args[0].w[0] as u8));
                    return Err(Stop::Unsupported("exit".into()));
                }
                _ => return Err(Stop::Unsupported(format!("the program calls the function `{name}` of the page, which only a compiled program can do"))),
            })
        };
        Some(act())
    }
}

impl Host for Terminal {
    fn call(&mut self, mem: &mut dyn HostMem, f: dream_ir::FuncId, name: &str, args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        if let Some(answer) = dream_interp::wasm::memory(mem, name, args) {
            return answer.map(Ok);
        }
        let of_page = dream_interp::wasm::plain(name).strip_prefix("extern.").and_then(|n| n.strip_suffix("@dream"));
        match of_page.and_then(|n| self.on_web(mem, n, args)) {
            Some(answer) => answer.map(Ok),
            None => dream_interp::NoHost.call(mem, f, name, args),
        }
    }
    fn syscall(&mut self, mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        let mut all = [0; 7];
        all.iter_mut().zip(args).for_each(|(a, b)| *a = *b);
        let [n, a, b, c, d, e, f] = all;
        let lacks = |n: i64| Err(Stop::Unsupported(format!("the program makes the system call {n}{}, which the interpreter does not have", what_it_is(n))));
        let answer = match n {
            READ | PREAD | GETDENTS => into(mem, b, c, |p| really(n, &[a, p, c, d]))?,
            GETRANDOM => into(mem, a, b, |p| really(n, &[p, b, c]))?,
            GETCWD => into(mem, a, b, |p| really(n, &[p, b]))?,
            FSTAT => facts(mem, b, SIZE_OF_STAT, |p| really(n, &[a, p]))?,
            CLOCK_GETTIME => facts(mem, b, SIZE_OF_TIME, |p| really(n, &[a, p]))?,
            WRITE | PWRITE => {
                let bytes = mem.read(b as u64, c as u64)?;
                if a == 2 {
                    self.open_line.set(!bytes.ends_with(b"\n"));
                }
                really(n, &[a, bytes.as_ptr() as i64, c, d])
            }
            WRITEV | PWRITEV => {
                let mut bytes = vec![];
                for part in 0..c {
                    let at = (b + part * SIZE_OF_PART) as u64;
                    let start = u64::from_le_bytes(mem.read(at, 8)?.try_into().unwrap());
                    let size = u64::from_le_bytes(mem.read(at + 8, 8)?.try_into().unwrap());
                    bytes.extend(mem.read(start, size)?);
                }
                really(if n == WRITEV { WRITE } else { PWRITE }, &[a, bytes.as_ptr() as i64, bytes.len() as i64, d])
            }
            NANOSLEEP => {
                let time = mem.read(a as u64, SIZE_OF_TIME as u64)?;
                really(n, &[time.as_ptr() as i64])
            }
            FUTEX if b & WAIT_OR_WAKE != WAIT => 0,
            FUTEX if mem.read(a as u64, 4)? != (c as u32).to_le_bytes() => CHANGED_BEFORE,
            FUTEX if d != 0 => {
                let time = mem.read(d as u64, SIZE_OF_TIME as u64)?;
                really(NANOSLEEP, &[time.as_ptr() as i64]);
                TIME_IS_UP
            }
            OPENAT => {
                let name = path(mem, b)?;
                if name.starts_with(ABOUT_THE_INTERPRETER) {
                    return Ok(NOT_THERE);
                }
                really(n, &[a, name.as_ptr() as i64, c & !PAST_THE_CACHE, d])
            }
            NEWFSTATAT => {
                let name = path(mem, b)?;
                facts(mem, c, SIZE_OF_STAT, |p| really(n, &[a, name.as_ptr() as i64, p, d]))?
            }
            UNLINK | MKDIR | RMDIR => {
                let name = path(mem, a)?;
                really(n, &[name.as_ptr() as i64, b])
            }
            RENAME => {
                let (from, to) = (path(mem, a)?, path(mem, b)?);
                really(n, &[from.as_ptr() as i64, to.as_ptr() as i64])
            }
            STATFS => {
                let name = path(mem, a)?;
                facts(mem, b, SIZE_OF_SPACE, |p| really(n, &[name.as_ptr() as i64, p]))?
            }
            GET_ATTRIBUTE => {
                let (file, name) = (path(mem, a)?, path(mem, b)?);
                asked(mem, c, d, |p| really(n, &[file.as_ptr() as i64, name.as_ptr() as i64, p, d]))?
            }
            LIST_ATTRIBUTES => {
                let file = path(mem, a)?;
                asked(mem, b, c, |p| really(n, &[file.as_ptr() as i64, p, c]))?
            }
            SET_ATTRIBUTE => {
                let (file, name, value) = (path(mem, a)?, path(mem, b)?, if d > 0 { mem.read(c as u64, d as u64)? } else { vec![] });
                really(n, &[file.as_ptr() as i64, name.as_ptr() as i64, value.as_ptr() as i64, d, e])
            }
            REMOVE_ATTRIBUTE => {
                let (file, name) = (path(mem, a)?, path(mem, b)?);
                really(n, &[file.as_ptr() as i64, name.as_ptr() as i64])
            }
            UNLINKAT => {
                let name = path(mem, b)?;
                really(n, &[a, name.as_ptr() as i64, c])
            }
            FCHOWNAT => {
                let name = path(mem, b)?;
                really(n, &[a, name.as_ptr() as i64, c, d, e])
            }
            RENAMEAT2 => {
                let (from, to) = (path(mem, b)?, path(mem, d)?);
                really(n, &[a, from.as_ptr() as i64, c, to.as_ptr() as i64, e])
            }
            FACCESSAT2 => {
                let name = path(mem, b)?;
                really(n, &[a, name.as_ptr() as i64, c, d])
            }
            SENDFILE if c == 0 => really(n, &[a, b, c, d]),
            COPY_FILE_RANGE if b == 0 && d == 0 => really(n, &[a, b, c, d, e, f]),
            FCHMODAT => {
                let name = path(mem, b)?;
                really(n, &[a, name.as_ptr() as i64, c, d])
            }
            UTIMENSAT => {
                let (name, times) = (path(mem, b)?, mem.read(c as u64, 2 * SIZE_OF_TIME as u64)?);
                really(n, &[a, name.as_ptr() as i64, times.as_ptr() as i64, d])
            }
            READLINKAT => {
                let name = path(mem, b)?;
                into(mem, c, d, |p| really(n, &[a, name.as_ptr() as i64, p, d]))?
            }
            SYMLINKAT => {
                let (target, name) = (path(mem, a)?, path(mem, c)?);
                really(n, &[target.as_ptr() as i64, b, name.as_ptr() as i64])
            }
            LINKAT => {
                let (from, to) = (path(mem, b)?, path(mem, d)?);
                really(LINK, &[from.as_ptr() as i64, to.as_ptr() as i64])
            }
            CLOSE | SEEK | GETPID | FLOCK | FCHMOD | FCHOWN | FCNTL | FSYNC | FDATASYNC | FTRUNCATE | FALLOCATE => really(n, &[a, b, c, d]),
            MMAP if b >= MOST_OF_A_BLOCK => NO_MEMORY,
            MMAP if e as i32 != -1 && d & MAP_SHARED != 0 && c & WRITABLE != 0 => return Err(Stop::Unsupported("the program changes a file through memory it shares, which the interpreter does not have".into())),
            MMAP if a != 0 && c == 0 => {
                mem.unmap(a as u64, b as u64)?;
                self.closed.insert(a);
                a
            }
            MUNMAP if self.closed.remove(&a) => 0,
            MMAP => {
                let at = mem.alloc(b as u64, PAGE)?;
                if e as i32 != -1 {
                    into(mem, at as i64, b, |to| really(PREAD, &[e, to, b, f]))?;
                } else if d & MAP_SHARED != 0 {
                    let mut shared = self.shared.borrow_mut();
                    if shared.at == 0 {
                        shared.at = at;
                        shared.bytes.resize(b as usize, 0);
                        mem.write(at, &shared.bytes)?;
                    }
                }
                at as i64
            }
            MREMAP => {
                let at = mem.alloc(c as u64, PAGE)?;
                mem.carry(a as u64, at, b.min(c) as u64)?;
                if d == MOVES_AND_LEAVES {
                    mem.write(a as u64, &vec![0; b as usize])?;
                } else {
                    mem.free(a as u64)?;
                }
                at as i64
            }
            MUNMAP => {
                mem.unmap(a as u64, b as u64)?;
                0
            }
            MINCORE => {
                mem.write(c as u64, &vec![1; b as usize / PAGE as usize])?;
                0
            }
            MADVISE if c == DONTNEED => {
                mem.write(a as u64, &vec![0; b as usize])?;
                0
            }
            MADVISE if c == INSTALLS_A_GUARD => NOT_OFFERED,
            MPROTECT | MADVISE => 0,
            AFFINITY => {
                mem.write(c as u64, &1u64.to_le_bytes())?;
                8
            }
            LIMITS if b == LIMIT_OF_ADDRESSES && c == 0 => {
                mem.write(d as u64, &[0xff; 16])?;
                0
            }
            LIMITS if a == 0 && b == LIMIT_OF_FILES => {
                let wanted = if c != 0 { mem.read(c as u64, SIZE_OF_LIMITS as u64)? } else { vec![] };
                let wanted = if c != 0 { wanted.as_ptr() as i64 } else { 0 };
                if d != 0 { facts(mem, d, SIZE_OF_LIMITS, |p| really(n, &[0, b, wanted, p]))? } else { really(n, &[0, b, wanted, 0]) }
            }
            LIMITS => NOT_OFFERED,
            SIGNAL_ACTION if a == CUT_FILE && c == 0 => 0,
            IOCTL if b == OPENS_THE_OTHER_SIDE => return Err(Stop::Unsupported("the program makes a terminal, which the interpreter does not have".into())),
            IOCTL => NOT_A_TERMINAL,
            WAIT_FOR_CHILD => NO_CHILDREN,
            FORK | SET_TIMER | MEMFD_CREATE | RING_SETUP | COPY_FILE_RANGE | PWRITEV2 | OPENAT2 | MADVISE_OF_MANY => NOT_OFFERED,
            EXIT | EXIT_GROUP => {
                self.exit.set(Some(a as u8));
                return Err(Stop::Unsupported("exit".into()));
            }
            n => return lacks(n),
        };
        if answer == NOT_ANSWERED { lacks(n) } else { Ok(answer) }
    }
}

fn start_block(machine: &mut Machine, program: &str, args: &[OsString]) -> Res<Val> {
    let mut words = vec![args.len() as u64 + 1];
    let mut place = |bytes: &[u8]| -> Res<u64> {
        let mut bytes = [bytes, &[0]].concat();
        bytes.resize(bytes.len().next_multiple_of(READ_AT_ONCE), 0);
        Ok(machine.buffer(&bytes, READ_AT_ONCE as u32)?.w[0])
    };
    words.push(place(program.as_bytes())?);
    for a in args {
        words.push(place(a.as_encoded_bytes())?);
    }
    words.push(0);
    for (name, value) in std::env::vars_os().filter(|v| !v.0.as_encoded_bytes().starts_with(b"=")) {
        words.push(place(&[name.as_encoded_bytes(), b"=", value.as_encoded_bytes()].concat())?);
    }
    words.extend([0; 8]);
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    machine.buffer(&bytes, 16)
}

fn word_at(machine: &Machine, at: u64) -> Option<u64> {
    let mut word = [0; 8];
    let n = dream_base::word::bytes() as usize;
    word[..n].copy_from_slice(&machine.read(Val::ptr(at), n as u64).ok()?.0);
    Some(u64::from_le_bytes(word))
}

fn said_by(machine: &Machine, thread: u64) -> Option<String> {
    let word = |n: u64| word_at(machine, thread + n * dream_base::word::bytes() as u64);
    if dream_base::word::bytes() != 4 || word(PENDING_WORD)? != 1 {
        return None;
    }
    let bytes = machine.read(Val::ptr(word(SAID_WORD)?), word(SAID_WORD + 1)?).ok()?.0;
    Some(String::from_utf8_lossy(&bytes).into_owned())
}

fn write_pending(machine: &Machine, base: u64) -> Option<()> {
    if base <= 1 {
        return Some(());
    }
    let word = |at: u64| word_at(machine, at);
    let next = dream_base::word::bytes() as u64;
    write_pending(machine, word(base)?)?;
    let pending = word(base + next)?;
    let bytes = machine.read(Val::ptr(word(pending)?), word(pending + next)?).ok()?.0;
    really(WRITE, &[1, bytes.as_ptr() as i64, bytes.len() as i64]);
    Some(())
}

fn is_seen(sources: &SourceMap, at: Span) -> bool {
    !at.is_none() && sources.file_of(at.lo).is_some_and(|f| sources.file(f).module != MODULE_OF_PANICS)
}

fn is_of_program(sources: &SourceMap, at: Span) -> bool {
    !at.is_none() && sources.file_of(at.lo).is_some_and(|f| !sources.file(f).module.starts_with("std."))
}

fn calls(machine: &Machine, module: &Module, sources: &SourceMap, name: &dyn Fn(Span) -> Option<String>) -> String {
    let mut out = String::new();
    let mut all: Vec<_> = machine.stack().iter().filter(|s| is_of_program(sources, s.1) && Some(s.0) != module.entry).collect();
    all.dedup_by_key(|s| s.1);
    for (f, at) in all.into_iter().take(MOST_CALLS) {
        let Some(l) = sources.loc(at.lo) else { continue };
        let line = l.file.text.lines().nth(l.line as usize - 1).unwrap_or("").trim();
        let own = &*module.decls[*f].name;
        let own = own.split_once('.').map_or(own, |o| o.1);
        let shown = name(*at);
        out += &format!("in {} at {}:{}:{}\n    {line}\n", shown.as_deref().unwrap_or(own), l.file.path.display(), l.line, l.col);
        if shown.is_some_and(|s| s != own) {
            out += &format!("in {own}\n");
        }
    }
    out
}

pub fn run(module: &Module, sources: &SourceMap, args: &[OsString], tests: bool, name: &dyn Fn(Span) -> Option<String>) -> Result<ExitCode, String> {
    let shared = Rc::new(RefCell::new(Shared { at: if tests { 0 } else { NOT_FOR_TESTS }, bytes: vec![] }));
    let mut undefined = false;
    loop {
        let (status, goes_on) = run_once(module, sources, args, &shared, name)?;
        undefined |= status == UNDEFINED;
        if !(tests && goes_on) {
            return Ok(ExitCode::from(if undefined { UNDEFINED } else { status }));
        }
    }
}

fn run_once(module: &Module, sources: &SourceMap, args: &[OsString], shared: &Rc<RefCell<Shared>>, name: &dyn Fn(Span) -> Option<String>) -> Result<(u8, bool), String> {
    let entry = module.entry.ok_or("the module has no entry function")?;
    let exit = Rc::new(Cell::new(None));
    let open_line = Rc::new(Cell::new(false));
    let limits = Limits { fuel: u64::MAX, memory: 1 << 32, ..Limits::default() };
    let failed = |e: Stop| format!("cannot set up the interpreter: {e:?}");
    let mut machine = Machine::with(module, limits, Box::new(Terminal { exit: exit.clone(), open_line: open_line.clone(), shared: shared.clone(), closed: Default::default(), args: std::iter::once("program".into()).chain(args.iter().map(|a| a.to_string_lossy().into_owned())).collect() })).map_err(failed)?;
    let given = match module.decls[entry].sig.params.len() {
        0 => vec![],
        _ => vec![machine.buffer(&[0; 64], 16).map_err(failed)?],
    };
    let start = start_block(&mut machine, "program", args).map_err(failed)?;
    let thread = machine.thread_block().map_err(failed)?;
    if !module.narrow {
        machine.mem.poke(thread.w[0] + ENTRY_STACK_WORD * 8, &start.w[0].to_le_bytes()).map_err(failed)?;
    }
    let outcome = machine.call(entry, &given);
    if let Some(status) = exit.get() {
        return Ok((status, false));
    }
    let where_from = calls(&machine, module, sources, name);
    if matches!(outcome, Outcome::Trapped(..) | Outcome::UndefinedBehaviour(_)) {
        let base = word_at(&machine, thread.w[0] + PENDING_WORD * dream_base::word::bytes() as u64).unwrap_or(0);
        write_pending(&machine, base);
    }
    let stopped = match outcome {
        Outcome::Trapped(code, at) => {
            let at = [at].into_iter().chain(machine.stack().iter().map(|s| s.1)).find(|at| is_seen(sources, *at)).unwrap_or(at);
            let place = sources.loc(at.lo).map_or(String::new(), |l| format!(" at {}:{}:{}", l.file.path.display(), l.line, l.col));
            let said = if open_line.get() { String::new() } else { format!("panic: {}", said_by(&machine, thread.w[0]).as_deref().unwrap_or(code.reason())) };
            eprint!("{said}{place}\n{where_from}");
            TRAPPED
        }
        Outcome::UndefinedBehaviour(what) => {
            eprint!("undefined behaviour: {what}\n{where_from}");
            UNDEFINED
        }
        Outcome::Returned(values) => {
            println!("returned {values:?}");
            0
        }
        Outcome::Unsupported(what) => return Err(what),
        other => return Err(format!("{other:?}")),
    };
    Ok((stopped, shared.borrow_mut().go_on(&machine)))
}
