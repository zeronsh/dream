#![allow(dead_code)]
#[path = "reach.rs"]
mod reach;

use super::cases::{Ran, execute_with};
use std::io::{BufRead, BufReader};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

const PROCESSORS: [&str; 5] = ["cortex-a53", "cortex-a72", "neoverse-n1", "neoverse-v1", "max"];
const USUAL: [&str; 1] = ["max"];
const OLDEST: &str = "cortex-a53";
const STORES_THE_FEATURES: [u8; 4] = 0xf900_436bu32.to_le_bytes();
const STORES_NONE: [u8; 4] = 0xf900_437fu32.to_le_bytes();
const OPTIONAL: [(&str, u32, u32); 7] = [
    ("AES", 0xff3e_0c00, 0x4e28_0800),
    ("a carry-less product", 0xbfe0_fc00, 0x0ee0_e000),
    ("SHA-1 or SHA-256", 0xffe0_8c00, 0x5e00_0000),
    ("SHA-1 or SHA-256", 0xff3e_0c00, 0x5e28_0800),
    ("CRC-32", 0x7fe0_f000, 0x1ac0_4000),
    ("CRC-32C", 0x7fe0_f000, 0x1ac0_5000),
    ("SHA-512, SHA-3 or SM", 0xff00_0000, 0xce00_0000),
];

unsafe extern "C" {
    fn sched_getcpu() -> i32;
    fn sched_setaffinity(pid: i32, size: usize, cores: *const u64) -> i32;
}

pub fn in_the_order_of_one_core(command: &mut Command) {
    let mut cores = [0u64; 16];
    let core = unsafe { sched_getcpu() } as usize;
    cores[core / 64] = 1 << (core % 64);
    unsafe {
        command.pre_exec(move || if sched_setaffinity(0, size_of_val(&cores), cores.as_ptr()) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
}

fn emulated(program: &Path, args: &[&str], stdin: &str, variables: &[(&str, &str)]) -> Ran {
    execute_with(program, args, stdin, |command| in_the_order_of_one_core(command.envs(variables.iter().copied())))
}

pub fn optional(word: u32) -> Option<&'static str> {
    OPTIONAL.iter().find(|(_, mask, bits)| word & mask == *bits).map(|o| o.0)
}

fn without_features(program: &Path) -> Option<std::path::PathBuf> {
    let mut bytes = std::fs::read(program).unwrap();
    let mut places = (0..bytes.len() / 4).map(|i| i * 4).filter(|at| bytes[*at..][..4] == STORES_THE_FEATURES);
    let at = places.next()?;
    assert!(places.next().is_none(), "{}: the features of the processor are stored at one place only", program.display());
    bytes[at..at + 4].copy_from_slice(&STORES_NONE);
    let changed = program.with_extension("without");
    std::fs::write(&changed, bytes).unwrap();
    std::fs::set_permissions(&changed, std::fs::metadata(program).unwrap().permissions()).unwrap();
    Some(changed)
}

pub fn executed(log: &Path, mut each: impl FnMut(u64, u32)) {
    let mut at = 0;
    for line in BufReader::new(std::fs::File::open(log).unwrap()).lines().map_while(Result::ok) {
        if let Some(address) = line.strip_prefix("0x").and_then(|l| l.split(':').next()) {
            at = u64::from_str_radix(address, 16).unwrap();
        } else if let Some(code) = line.strip_prefix("OBJD-T: ") {
            for word in code.trim().as_bytes().chunks_exact(8) {
                each(at, u32::from_str_radix(std::str::from_utf8(word).unwrap(), 16).unwrap().swap_bytes());
                at += 4;
            }
        }
    }
}

pub fn on_a_processor_with_nothing(program: &Path, judge: &dyn Fn(&str, &dyn Fn(&[&str], &str) -> Ran) -> Result<(), String>) -> Result<(), String> {
    let Some(changed) = without_features(program) else { return Ok(()) };
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let logs = program.with_extension(format!("{}.logs", NEXT.fetch_add(1, Ordering::Relaxed)));
    let _ = std::fs::remove_dir_all(&logs);
    std::fs::create_dir(&logs).unwrap();
    let one_of_each_process = logs.join("%d");
    let variables = [("QEMU_CPU", OLDEST), ("QEMU_LOG", "in_asm"), ("QEMU_LOG_FILENAME", one_of_each_process.to_str().unwrap())];
    let mut result = judge("a processor without optional instructions", &|args, stdin| emulated(&changed, args, stdin, &variables));
    let written: Vec<_> = std::fs::read_dir(&logs).unwrap().map(|e| e.unwrap().path()).collect();
    for log in &written {
        executed(log, |at, word| {
            if let (Ok(()), Some(what)) = (&result, optional(word)) {
                result = Err(format!("{}: {what} at {at:#x} is executed although the processor does not have it", program.display()));
            }
        });
    }
    if written.is_empty() && result.is_ok() {
        result = Err(format!("{}: the emulator wrote no log", program.display()));
    }
    std::fs::remove_dir_all(&logs).unwrap();
    std::fs::remove_file(&changed).unwrap();
    result
}

pub fn reached_without_a_question(program: &Path) -> Result<(), String> {
    let found = reach::unasked(&std::fs::read(program).unwrap(), &optional);
    found.first().map_or(Ok(()), |why| Err(format!("{}: {why}", program.display())))
}

pub fn on_every_processor(program: &Path, judge: impl Fn(&str, &dyn Fn(&[&str], &str) -> Ran) -> Result<(), String> + Sync) -> Result<(), String> {
    let all: &[&str] = if std::env::var_os("DREAM_EVERY_PROCESSOR").is_some() { &PROCESSORS } else if reach::asks_the_processor(&std::fs::read(program).unwrap()) { &USUAL } else { &[] };
    reached_without_a_question(program)?;
    std::thread::scope(|s| {
        let others: Vec<_> = all.iter().map(|processor| s.spawn(|| judge(processor, &|args, stdin| emulated(program, args, stdin, &[("QEMU_CPU", processor)])))).collect();
        let first = on_a_processor_with_nothing(program, &judge);
        others.into_iter().map(|o| o.join().unwrap()).fold(first, Result::and)
    })
}
