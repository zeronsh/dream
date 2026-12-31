#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

#[path = "common/cases.rs"]
#[allow(dead_code)]
mod cases;

use dream_x64::abi::Reg;
use dream_x64::asm::Alu;
use dream_x64::decode::{Arg, Op, decode};
use std::collections::{BTreeMap, HashMap};
use std::path::Path;

const RSP: u64 = 7;
const RBP: u64 = 6;
const RETURN_ADDRESS: u64 = 16;
const CONTEXT: u64 = 15;
const NUMBERS: [u64; 16] = [0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15];
const KEPT: [u64; 5] = [3, 6, 12, 13, 14];

#[derive(Clone, Debug, PartialEq)]
struct Row {
    base: u64,
    depth: i64,
    own_stack: bool,
    ends: bool,
    saved: BTreeMap<u64, i64>,
}

struct Bytes<'a>(&'a [u8]);
impl Bytes<'_> {
    fn take<const N: usize>(&mut self) -> [u8; N] {
        let (first, rest) = self.0.split_first_chunk().unwrap();
        self.0 = rest;
        *first
    }
    fn byte(&mut self) -> u8 {
        self.take::<1>()[0]
    }
    fn number(&mut self, signed: bool) -> i64 {
        let (mut v, mut shift) = (0i64, 0);
        loop {
            let b = self.byte();
            v |= (b as i64 & 127) << shift;
            shift += 7;
            if b & 128 == 0 {
                return if signed && b & 64 != 0 { v | -1 << shift } else { v };
            }
        }
    }
}

struct Program {
    text: Vec<u8>,
    address: u64,
    functions: Vec<(u64, u64, BTreeMap<u64, Row>)>,
}

fn number(b: &[u8], at: usize, size: usize) -> u64 {
    b[at..at + size].iter().rev().fold(0, |v, b| v << 8 | *b as u64)
}

fn rows(program: &mut Bytes, first: Row, start: u64) -> BTreeMap<u64, Row> {
    let (mut now, mut at, mut out, mut remembered) = (first, start, BTreeMap::new(), vec![]);
    while !program.0.is_empty() {
        out.insert(at, now.clone());
        let op = program.byte();
        match (op >> 6, op & 63) {
            (1, n) => at += n as u64,
            (2, r) => drop(now.saved.insert(r as u64, program.number(false) * 8)),
            (3, r) => drop(now.saved.remove(&(r as u64))),
            (_, 0) => {}
            (_, 2) => at += program.byte() as u64,
            (_, 4) => at += u32::from_le_bytes(program.take()) as u64,
            (_, 6) => match program.number(false) as u64 {
                RETURN_ADDRESS => now.ends = false,
                r => drop(now.saved.remove(&r)),
            },
            (_, 7) => now.ends |= program.number(false) as u64 == RETURN_ADDRESS,
            (_, 10) => remembered.push(now.clone()),
            (_, 11) => now = remembered.pop().unwrap(),
            (_, 12) => (now.base, now.depth, now.own_stack) = (program.number(false) as u64, program.number(false), false),
            (_, 13) => now.base = program.number(false) as u64,
            (_, 14) => now.depth = program.number(false),
            (_, 15) => {
                program.number(false);
                now.base = program.byte() as u64 - 0x70;
                now.depth = program.number(true) + 8;
                now.own_stack = true;
                assert_eq!(program.take(), [6, 0x23, 8]);
            }
            (_, 16) => {
                let r = program.number(false) as u64;
                program.number(false);
                program.byte();
                now.saved.insert(r, now.depth - program.number(true));
            }
            (_, op) => panic!("a rule of kind {op}"),
        }
    }
    assert!(remembered.is_empty());
    out.insert(at, now);
    out
}

fn header<'a>(file: &'a [u8], name: &str) -> &'a [u8] {
    let table = number(file, 40, 8) as usize;
    let count = number(file, 60, 2) as usize;
    let header = |i: usize| &file[table + 64 * i..][..64];
    let names = &file[number(header(count - 1), 24, 8) as usize..];
    (1..count).map(header).find(|h| names[number(h, 0, 4) as usize..].starts_with(format!("{name}\0").as_bytes())).unwrap()
}
fn section<'a>(file: &'a [u8], name: &str) -> &'a [u8] {
    let h = header(file, name);
    &file[number(h, 24, 8) as usize..][..number(h, 32, 8) as usize]
}

fn read(file: &[u8]) -> Program {
    let mut frames = Bytes(section(file, ".debug_frame"));
    let mut functions = vec![];
    while !frames.0.is_empty() {
        let size = u32::from_le_bytes(frames.take()) as usize;
        let (entry, rest) = frames.0.split_at(size);
        frames.0 = rest;
        if number(entry, 0, 4) == 0 {
            let (start, size) = (number(entry, 4, 8), number(entry, 12, 8));
            let first = Row { base: RSP, depth: 8, own_stack: false, ends: false, saved: BTreeMap::new() };
            functions.push((start, start + size, rows(&mut Bytes(&entry[20..]), first, start)));
        }
    }
    functions.sort_by_key(|f| f.0);
    Program { text: section(file, ".text").to_vec(), address: number(header(file, ".text"), 16, 8), functions }
}

#[derive(Clone, Debug)]
struct Stack {
    depth: Option<i64>,
    frame: Option<i64>,
    pushed: Vec<(u64, i64)>,
}

impl Program {
    fn row(&self, at: u64) -> Option<&Row> {
        let f = &self.functions[..self.functions.partition_point(|f| f.0 <= at)].last().filter(|f| at < f.1)?;
        f.2.range(..=at).next_back().map(|r| r.1)
    }
    fn agrees(&self, at: u64, stack: &Stack) -> Result<(), String> {
        let Some(row) = self.row(at).filter(|r| !r.ends) else { return Ok(()) };
        let known = if row.base == RBP { stack.frame } else { stack.depth };
        let first = |r: &u64| stack.pushed.iter().find(|p| p.0 == *r).map(|p| p.1);
        let saved = row.saved.iter().all(|(r, d)| first(r) == Some(*d)) && KEPT.iter().all(|r| first(r) == row.saved.get(r).copied());
        if known == Some(row.depth) && saved { Ok(()) } else { Err(format!("{at:#x}: {row:?} but {stack:?}")) }
    }
    fn follow(&self, start: u64, end: u64) -> Result<usize, String> {
        let mut seen: HashMap<u64, ()> = HashMap::new();
        let mut work = vec![(start, Stack { depth: Some(8), frame: None, pushed: vec![] })];
        while let Some((at, mut s)) = work.pop() {
            self.agrees(at, &s)?;
            if !(start..end).contains(&at) || seen.insert(at, ()).is_some() {
                continue;
            }
            let i = decode(&self.text, (at - self.address) as u32)?;
            let next = at + i.len as u64;
            let args: Vec<Arg> = i.args().iter().map(|a| a.0).collect();
            let mut goes_on = true;
            match (i.op, &args[..]) {
                (Op::Push, [pushed, ..]) => {
                    s.depth = s.depth.map(|d| d + 8);
                    let is_kept = |r: u64| KEPT.contains(&r) || r == CONTEXT;
                    if let (Arg::R(r), Some(depth)) = (pushed, s.depth)
                        && s.pushed.iter().all(|p| is_kept(p.0))
                    {
                        s.pushed.push((NUMBERS[r.0 as usize], depth));
                    }
                }
                (Op::Pop, [Arg::R(Reg::RSP)]) => s.depth = Some(8),
                (Op::Pop, _) => s.depth = s.depth.map(|d| d - 8),
                (Op::Alu(Alu::Sub), [Arg::R(Reg::RSP), Arg::I(n)]) => s.depth = s.depth.map(|d| d + n),
                (Op::Alu(Alu::Add), [Arg::R(Reg::RSP), Arg::I(n)]) => s.depth = s.depth.map(|d| d - n),
                (Op::Alu(Alu::And), [Arg::R(Reg::RSP), _]) => s.depth = None,
                (Op::Lea, [Arg::R(Reg::RSP), Arg::M(m)]) if m.base == Some(Reg::RSP) => s.depth = s.depth.map(|d| d - m.disp as i64),
                (Op::Lea, [Arg::R(Reg::RSP), _]) => s.depth = Some(8),
                (Op::Mov, [Arg::R(Reg::RBP), Arg::R(Reg::RSP)]) => s.frame = s.depth,
                (Op::Mov, [Arg::R(Reg::RSP), Arg::R(Reg::RBP)]) => s.depth = s.frame,
                (Op::Mov, [Arg::R(Reg::RSP), _]) => goes_on = false,
                (Op::Call, [Arg::Code(to)]) => {
                    let to = self.address.wrapping_add_signed(*to);
                    if to > start && to < end {
                        work.push((to, Stack { depth: s.depth.map(|d| d + 8), ..s.clone() }));
                    }
                }
                (Op::Jmp | Op::Jcc(_), [Arg::Code(to)]) => {
                    work.push((self.address.wrapping_add_signed(*to), s.clone()));
                    goes_on = i.op != Op::Jmp;
                }
                (Op::Jmp | Op::Ret | Op::Ud2, _) => goes_on = false,
                _ => {}
            }
            s.pushed.retain(|p| s.depth.or(s.frame).is_none_or(|d| p.1 <= d));
            if goes_on {
                work.push((next, s));
            }
        }
        Ok(seen.len())
    }
}

fn lines(file: &[u8]) -> Vec<Vec<(u64, i64)>> {
    let mut program = Bytes(section(file, ".debug_line"));
    let header = number(program.0, 6, 4) as usize;
    program.0 = &program.0[10 + header..];
    let (mut all, mut rows, mut at, mut line) = (vec![], vec![], 0u64, 1i64);
    while !program.0.is_empty() {
        match program.byte() {
            0 => {
                program.byte();
                match program.byte() {
                    1 => {
                        rows.push((at, 0));
                        all.push(std::mem::take(&mut rows));
                        line = 1;
                    }
                    2 => at = u64::from_le_bytes(program.take()),
                    op => panic!("an operation of kind {op}"),
                }
            }
            1 => rows.push((at, line)),
            2 => at += program.number(false) as u64,
            3 => line += program.number(true),
            4 | 5 => drop(program.number(false)),
            op => {
                at += (op as u64 - 13) / 14;
                line += (op as i64 - 13) % 14 - 5;
                rows.push((at, line));
            }
        }
    }
    all
}

const PROGRAMS: [&str; 13] = [
    "text_in_loops_and_generators",
    "handlers_with_two_ways",
    "buffers_through_channels",
    "closures_inside_closures",
    "a_format_behind_associated_types",
    "a_heap_frees_what_is_behind_a_trait",
    "vector_lanes",
    "twenty_thousand_tasks_at_once",
    "ghost_state",
    "checked_requirements",
    "output_handlers_inside_each_other",
    "an_error_among_more",
    "calls_that_are_seldom_made",
];

fn follows(name: &str, source: &Path, mode: &[&str], says: Option<&str>) -> (Vec<String>, usize) {
    let program = cases::scratch().join("debug-information").join(name);
    std::fs::create_dir_all(program.parent().unwrap()).unwrap();
    let ran = cases::compiler(&[&["build", "-g", source.to_str().unwrap(), "-o", program.to_str().unwrap()][..], mode].concat());
    let file = std::fs::read(&program).unwrap_or_else(|e| panic!("{name} {mode:?}: {e}: {}", ran.stderr));
    let p = read(&file);
    let (mut wrong, mut followed) = (vec![], 0);
    for (start, end, _) in p.functions.iter().filter(|f| !f.2.values().all(|r| r.ends)) {
        match p.follow(*start, *end) {
            Ok(n) => followed += n,
            Err(e) => wrong.push(format!("{name} {mode:?} {e}")),
        }
    }
    if let Some(says) = says {
        assert_eq!(cases::execute(&program, &[], "").stdout, says, "{name} {mode:?}");
    }
    std::fs::remove_file(&program).unwrap();
    (wrong, followed)
}

const MODES: [&[&str]; 3] = [&[], &["-O"], &["-O", "--small"]];

fn none_is_wrong(wrong: &[String]) {
    assert!(wrong.is_empty(), "{} are wrong:\n{}", wrong.len(), wrong[..wrong.len().min(20)].join("\n"));
}

#[test]
fn frames_are_told_at_every_instruction() {
    let (mut wrong, mut followed) = (vec![], 0);
    for name in PROGRAMS {
        for mode in MODES {
            let (w, n) = follows(name, &cases::repository().join("tests/run").join(format!("{name}.dream")), mode, None);
            wrong.extend(w);
            followed += n;
        }
    }
    none_is_wrong(&wrong);
    assert!(followed > 100_000, "only {followed} instructions were followed");
}

#[test]
fn frames_with_an_alignment_are_told_around_a_change_of_stacks() {
    let dir = cases::scratch().join("aligned-flows");
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("flows_with_aligned_frames.dream");
    std::fs::write(&source, include_str!("data/flows_with_aligned_frames.dream")).unwrap();
    for mode in MODES {
        let says = "[838.5, 687.03125, 747.78125, 882.8125, 984.75, 1554.109375] 6396.796875\n";
        none_is_wrong(&follows("flows_with_aligned_frames", &source, &[mode, &["--accept-assume"]].concat(), Some(says)).0);
    }
}

#[test]
fn a_check_that_fails_has_the_line_it_is_written_on() {
    let dir = cases::scratch().join("lines-of-traps");
    std::fs::create_dir_all(&dir).unwrap();
    let (source, program) = (dir.join("a.dream"), dir.join("a"));
    let text = "fn pick(xs: [i64], at: usize, n: i64) -> i64 {\n    let a = xs[at]\n    let b = a * n\n    let c = b / (n - 3)\n    let d = c + 9223372036854775807\n    d - 1\n}\n\nfn main()\n    needs Out\n{\n    let xs = [1, 2, 3, 4]\n    var total = 0\n    for i in 0..5 { total = total ^ pick(xs[..], i, 0 - i as i64) }\n    Out.println(\"{total}\")\n}\n";
    std::fs::write(&source, text).unwrap();
    for mode in [&[][..], &["-O"], &["-O", "--small"]] {
        cases::compiler(&[&["build", "-g", source.to_str().unwrap(), "-o", program.to_str().unwrap()][..], mode].concat());
        let file = std::fs::read(&program).unwrap();
        let p = read(&file);
        let all = lines(&file);
        for rows in &all {
            assert!(rows.windows(2).all(|r| r[0].0 < r[1].0), "{mode:?}: a row without code: {rows:x?}");
        }
        let failing = |line: i64| {
            all.iter().flat_map(|rows| rows.windows(2)).filter(|r| r[0].1 == line).any(|r| p.text[(r[0].0 - p.address) as usize..(r[1].0 - p.address) as usize].windows(2).any(|w| w == [0x0f, 0x0b]))
        };
        for line in [2, 5] {
            assert!(failing(line), "{mode:?}: no trap has line {line}: {all:x?}");
        }
    }
}

type Code = Vec<(u64, Vec<u8>)>;

fn code_of(file: &[u8]) -> Code {
    let part = |address: u64, at: u64, size: u64| (address, file[at as usize..][..size as usize].to_vec());
    if file.starts_with(b"\x7fELF") {
        let headers = file[number(file, 32, 8) as usize..].chunks(56).take(number(file, 56, 2) as usize);
        return headers.filter(|h| number(h, 0, 4) == 1 && number(h, 4, 4) & 1 != 0).map(|h| part(number(h, 16, 8), number(h, 8, 8), number(h, 32, 8))).collect();
    }
    if file.starts_with(b"MZ") {
        let start = number(file, 60, 4) as usize;
        let sections = file[start + 24 + number(file, start + 20, 2) as usize..].chunks(40).take(number(file, start + 6, 2) as usize);
        return sections.filter(|s| number(s, 36, 4) & 0x2000_0000 != 0).map(|s| part(number(s, 12, 4), number(s, 20, 4), number(s, 16, 4))).collect();
    }
    if file.starts_with(b"\0asm") {
        let (mut at, mut all) = (8, vec![]);
        while at < file.len() {
            let (kind, digits) = (file[at], file[at + 1..].iter().position(|b| *b < 128).unwrap() + 1);
            let size = file[at + 1..][..digits].iter().rev().fold(0, |n, b| n << 7 | (*b & 127) as u64);
            at += 1 + digits;
            if kind != 0 {
                all.push(part(kind as u64, at as u64, size));
            }
            at += size as usize;
        }
        return all;
    }
    let mut at = 32;
    let mut all = vec![];
    for _ in 0..number(file, 16, 4) {
        let command = &file[at..at + number(file, at + 4, 4) as usize];
        if number(command, 0, 4) == 0x19 {
            all.extend(command[72..].chunks(80).filter(|s| s.starts_with(b"__text\0")).map(|s| part(number(s, 32, 8), number(s, 48, 4), number(s, 40, 8))));
        }
        at += command.len();
    }
    all
}

#[test]
fn debug_information_changes_no_code_and_no_address() {
    let dir = cases::scratch().join("same-code");
    std::fs::create_dir_all(&dir).unwrap();
    let mut wrong = vec![];
    for target in ["x86_64-linux", "aarch64-linux", "riscv64-linux", "aarch64-macos", "x86_64-windows", "wasm32-wasi"] {
        for mode in [&["-O"][..], &["-O", "--small"], &["--debug"]] {
            for name in &PROGRAMS[..4] {
                let source = cases::repository().join("tests/run").join(format!("{name}.dream"));
                let of = |more: &[&str]| {
                    let program = dir.join("program");
                    let to = format!("--target={target}");
                    let ran = cases::compiler(&[&["build", &to, source.to_str().unwrap(), "-o", program.to_str().unwrap()][..], mode, more].concat());
                    let made = [program.clone(), program.with_extension("exe")].into_iter().find(|p| p.exists()).unwrap_or_else(|| panic!("{name} {target} {mode:?}: {}", ran.stderr));
                    let file = std::fs::read(&made).unwrap();
                    std::fs::remove_file(&made).unwrap();
                    code_of(&file)
                };
                let plain = of(&["--no-debug"]);
                assert!(plain.iter().map(|c| c.1.len()).sum::<usize>() > 1000);
                for more in [&["-g"][..], &["--strip"]] {
                    if of(more) != plain {
                        wrong.push(format!("{name} {target} {mode:?} {more:?}"));
                    }
                }
            }
        }
    }
    none_is_wrong(&wrong);
}
