use std::collections::HashMap;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};

pub const ARM: &str = "qemu-aarch64";
#[allow(dead_code)]
pub const X86_64: &str = "qemu-x86_64";

#[derive(Default)]
struct Block {
    shown: u64,
    code: Vec<u8>,
    length: Option<u64>,
}

impl Block {
    fn length(&mut self, emulator: &str) -> u64 {
        *self.length.get_or_insert_with(|| {
            let of_code = if emulator == ARM { self.code.len() / 4 } else { dream_x64::decode::disassemble(&self.code).map_or(self.code.len() / 4, |all| all.len()) };
            self.shown + of_code as u64
        })
    }
}

pub fn is_there(emulator: &str) -> bool {
    Command::new(emulator).arg("--version").output().is_ok()
}

fn number(text: &str) -> Option<u64> {
    u64::from_str_radix(text.trim_start_matches("0x"), 16).ok()
}

pub fn instructions(emulator: &str, cpu: &str, program: &Path, args: &[&str]) -> u64 {
    let mut run = Command::new(emulator);
    run.env_clear().envs(std::env::var_os("PATH").map(|path| ("PATH", path)));
    run.args(["-cpu", cpu, "-d", "nochain,exec,in_asm", "-0"]).arg(program.file_name().unwrap()).arg(program).args(args).stdout(Stdio::null()).stderr(Stdio::piped());
    let mut child = run.spawn().unwrap();
    let (mut blocks, mut block, mut total) = (HashMap::<u64, Block>::new(), 0, 0);
    for line in BufReader::new(child.stderr.take().unwrap()).split(b'\n') {
        let line = line.unwrap();
        let line = String::from_utf8_lossy(&line);
        if line.starts_with("IN:") {
            block = 0;
        } else if line.starts_with("0x") {
            let (at, shown) = line.split_once(':').unwrap();
            if block == 0 {
                block = number(at).unwrap();
                blocks.insert(block, Block::default());
            }
            blocks.get_mut(&block).unwrap().shown += !shown.trim().is_empty() as u64;
        } else if let Some(code) = line.strip_prefix("OBJD-T: ") {
            let bytes = code.trim().as_bytes().chunks_exact(2).map(|b| u8::from_str_radix(std::str::from_utf8(b).unwrap(), 16).unwrap());
            blocks.get_mut(&block).unwrap().code.extend(bytes);
        } else if line.starts_with("Trace") {
            let at = line.split('/').nth(1).and_then(number).unwrap();
            total += blocks.get_mut(&at).unwrap().length(emulator);
        }
    }
    let status = child.wait().unwrap();
    assert!(status.success(), "{} {args:?}: {status}", program.display());
    total
}
