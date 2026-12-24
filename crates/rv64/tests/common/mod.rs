#![allow(dead_code)]
#[path = "../../../dream/tests/common/skipped.rs"]
mod told;

use std::process::Command;
use told::skipped;

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    pub fn below(&mut self, n: u32) -> u32 {
        (self.next() >> 32) as u32 % n
    }
}

const MACHINE: u16 = 243;
const COMPRESSED_AND_DOUBLES: u32 = 5;

fn object(text: &[u8]) -> Vec<u8> {
    let names = b"\0.text\0.shstrtab\0";
    let size = text.len() as u64;
    let sections = (64 + size + names.len() as u64).next_multiple_of(8);
    let mut o = b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0\x01\0".to_vec();
    o.extend(MACHINE.to_le_bytes());
    o.extend(1u32.to_le_bytes());
    [0, 0, sections].iter().for_each(|v: &u64| o.extend(v.to_le_bytes()));
    o.extend(COMPRESSED_AND_DOUBLES.to_le_bytes());
    o.extend([64, 0, 0, 0, 0, 0, 64, 0, 3, 0, 2, 0]);
    o.extend(text);
    o.extend(names);
    o.resize(sections as usize, 0);
    let mut section = |name: u32, kind: u32, v: [u64; 7]| {
        o.extend(name.to_le_bytes());
        o.extend(kind.to_le_bytes());
        v.iter().for_each(|v| o.extend(v.to_le_bytes()));
    };
    section(0, 0, [0; 7]);
    section(1, 1, [6, 0, 64, size, 0, 4, 0]);
    section(7, 3, [0, 0, 64 + size, names.len() as u64, 0, 1, 0]);
    o
}

const EXTENSIONS: &str = "--mattr=+m,+a,+f,+d,+c,+zba,+zbb,+zbs,+zfh,+zfa,+zcb,+v,+zihintpause,+zicond,+zvbb";

pub fn objdump(name: &str, text: &[u8], aliases: bool) -> Option<Vec<String>> {
    let path = std::env::temp_dir().join(format!("dream-rv64-{name}-{}.o", std::process::id()));
    std::fs::write(&path, object(text)).unwrap();
    let names = if aliases { "numeric" } else { "no-aliases,numeric" };
    let out = Command::new("llvm-objdump").args(["-d", EXTENSIONS, "-M", names, "--no-show-raw-insn", "--no-leading-addr", "--no-print-imm-hex"]).arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let Ok(out) = out else {
        skipped(&format!("the reading of {name}"), "this system has no llvm-objdump");
        return None;
    };
    let text = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<String> = text.lines().filter(|l| l.starts_with(['\t', ' '])).map(tidy).collect();
    assert!(out.status.success() && !lines.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
    Some(lines)
}
fn tidy(line: &str) -> String {
    let line = line.split(" <").next().unwrap();
    line.split_whitespace().collect::<Vec<_>>().join(" ")
}
