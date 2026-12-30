#[path = "../../tests/common/mod.rs"]
mod common;

use common::run_code;
use dream_codegen::{Ctx, compile, features_used};
use dream_cpu::{Arch, Cpu, Features};
use dream_fast::jit::Edge;
use dream_interp::diff::{Campaign, Execute, Native, Source, check_natives, check_natives_after, well_defined};
use dream_interp::fuzz::{Case, Config, Family, Machine, generate_for};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use dream_ir::{FuncId, GlobalId, Inst, Module, Sym, TrapCode};
use dream_base::Span;
use dream_obj::{Code, Reloc, RelocKind, RelocTarget, Target};
use dream_opt::ipo::CallGraph;
use std::cell::RefCell;
use std::io::{Read, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

#[derive(Default)]
struct Out(Vec<u8>);
impl Out {
    fn word(&mut self, w: u64) {
        self.0.extend(w.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.word(b.len() as u64);
        self.0.extend(b);
    }
    fn relocs(&mut self, all: &[Reloc]) {
        self.word(all.len() as u64);
        for r in all {
            let (kind, number) = match r.target {
                RelocTarget::Sym(Sym::Func(f)) => (0, f.0),
                RelocTarget::Sym(Sym::Global(g)) => (1, g.0),
                RelocTarget::Rodata(at) => (2, at),
                RelocTarget::Code(at) => (3, at),
                RelocTarget::ThreadSlot => (4, 0),
                RelocTarget::TrapOfLibrary => (5, 0),
            };
            let how = RelocKind::ALL.iter().position(|k| *k == r.kind).unwrap();
            [r.offset as u64, how as u64, kind, number as u64, r.addend as u64].iter().for_each(|w| self.word(*w));
        }
    }
    fn code(&mut self, c: &Code) {
        self.bytes(&c.bytes);
        self.bytes(&c.rodata);
        [c.rodata_align as u64, c.align_log2 as u64, c.clobbers].iter().for_each(|w| self.word(*w));
        self.relocs(&c.relocs);
        self.relocs(&c.rodata_relocs);
        self.word(c.traps.len() as u64);
        for t in &c.traps {
            self.word(t.0 as u64);
            self.word(t.1 as u64);
        }
    }
    fn send(self, to: &mut impl Write) -> std::io::Result<()> {
        to.write_all(&(self.0.len() as u64).to_le_bytes())?;
        to.write_all(&self.0)?;
        to.flush()
    }
}

struct In {
    all: Vec<u8>,
    at: usize,
}
impl In {
    fn receive(from: &mut impl Read) -> std::io::Result<In> {
        let mut size = [0; 8];
        from.read_exact(&mut size)?;
        let mut all = vec![0; u64::from_le_bytes(size) as usize];
        from.read_exact(&mut all)?;
        Ok(In { all, at: 0 })
    }
    fn word(&mut self) -> u64 {
        self.at += 8;
        u64::from_le_bytes(self.all[self.at - 8..self.at].try_into().unwrap())
    }
    fn bytes(&mut self) -> Vec<u8> {
        let n = self.word() as usize;
        self.at += n;
        self.all[self.at - n..self.at].to_vec()
    }
    fn relocs(&mut self) -> Vec<Reloc> {
        let n = self.word();
        let one = |_| {
            let [offset, how, kind, number, addend] = std::array::from_fn(|_| self.word());
            let number = number as u32;
            let target = match kind {
                0 => RelocTarget::Sym(Sym::Func(FuncId(number))),
                1 => RelocTarget::Sym(Sym::Global(GlobalId(number))),
                2 => RelocTarget::Rodata(number),
                3 => RelocTarget::Code(number),
                4 => RelocTarget::ThreadSlot,
                _ => RelocTarget::TrapOfLibrary,
            };
            Reloc { offset: offset as u32, kind: RelocKind::ALL[how as usize], target, addend: addend as i64 }
        };
        (0..n).map(one).collect()
    }
    fn code(&mut self) -> Code {
        let (bytes, rodata) = (self.bytes(), self.bytes());
        let [align, log2, clobbers] = std::array::from_fn(|_| self.word());
        let (relocs, rodata_relocs) = (self.relocs(), self.relocs());
        let n = self.word();
        let traps = (0..n).map(|_| (self.word() as u32, TrapCode::ALL[self.word() as usize], Span::NONE)).collect();
        Code { bytes, rodata, rodata_align: align as u32, align_log2: log2 as u8, clobbers, relocs, rodata_relocs, traps, ..Code::default() }
    }
}

fn serve() {
    let (mut from, mut to) = (std::io::stdin().lock(), std::io::stdout().lock());
    while let Ok(mut m) = In::receive(&mut from) {
        let module = parse_module(&String::from_utf8(m.bytes()).unwrap()).unwrap();
        let n = m.word();
        let code: Vec<Option<Code>> = (0..n).map(|_| (m.word() != 0).then(|| m.code())).collect();
        let f = FuncId(m.word() as u32);
        let edge = if m.word() != 0 { Edge::Start } else { Edge::End };
        let mut mem = m.bytes();
        let got = catch_unwind(AssertUnwindSafe(|| run_code(&module, &code, f, &mut mem, edge))).unwrap_or_else(|_| Native::Crashed("the runner panicked".into()));
        let mut answer = Out::default();
        match got {
            Native::Returned(v) => {
                answer.word(0);
                answer.word(v as u64);
            }
            Native::Trapped(c) | Native::Ended(c) => {
                answer.word(1);
                answer.word(c.map_or(u64::MAX, |c| c as u64));
            }
            Native::Crashed(s) => {
                answer.word(2);
                answer.bytes(s.as_bytes());
            }
        }
        answer.bytes(&mem);
        answer.send(&mut to).unwrap();
    }
}

fn setting(name: &str) -> Option<String> {
    std::env::var(name).ok()
}
fn models() -> &'static [&'static Cpu] {
    static FOUND: OnceLock<Vec<&'static Cpu>> = OnceLock::new();
    FOUND.get_or_init(|| {
        let plain = setting("FAR_PLAIN").is_some();
        let none = |c: &Cpu| features_used(c.arch, c.features).minus(Features::default()).is_empty();
        Cpu::all(Arch::A64).filter(|c| !plain || none(c)).collect()
    })
}
fn target(m: &Module) -> Target {
    let of_linux = m.bodies.iter().flatten().any(|b| b.insts.iter().any(|i| matches!(i.op, Inst::Syscall(_))));
    if setting("FAR_APPLE").is_some() && !of_linux { Target::A64_MACOS } else { Target::A64_LINUX }
}

thread_local!(static RUNNER: RefCell<Option<Child>> = const { RefCell::new(None) });

fn start() -> Child {
    let line = setting("FAR").expect("FAR is the command that runs this program with `serve` on the other machine");
    let mut words = line.split_whitespace();
    Command::new(words.next().unwrap()).args(words).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap()
}

fn ask(out: Out, mem: &mut [u8]) -> Native {
    RUNNER.with_borrow_mut(|runner| {
        let child = runner.get_or_insert_with(start);
        let sent = out.send(child.stdin.as_mut().unwrap());
        let answer = sent.and_then(|_| In::receive(child.stdout.as_mut().unwrap()));
        let Ok(mut answer) = answer else {
            let mut child = runner.take().unwrap();
            _ = child.kill();
            return Native::Crashed(format!("the runner ended with {:?}", child.wait()));
        };
        let got = match answer.word() {
            0 => Native::Returned(answer.word() as i64),
            1 => Native::Trapped(TrapCode::ALL.get(answer.word() as usize).copied()),
            _ => Native::Crashed(String::from_utf8_lossy(&answer.bytes()).into()),
        };
        mem.copy_from_slice(&answer.bytes());
        got
    })
}

static FUNCTIONS: AtomicU64 = AtomicU64::new(0);

fn compile_far(m: &Module, cpu: &Cpu, withheld_registers: u32, debug: &dyn Fn(FuncId) -> bool) -> Vec<Option<Code>> {
    let mut plain = m.clone();
    if m.bodies.ids().any(debug) {
        plain.decls.iter_mut().for_each(|d| d.given.clear());
    }
    let m = &plain;
    let mut done: Vec<Option<Code>> = vec![None; m.bodies.len()];
    let target = target(m);
    let components = CallGraph::build(m).components();
    for &id in (0..components.len()).flat_map(|c| components.members(c)) {
        let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(|c| c.as_ref()).map(|c| c.clobbers);
        let body = m.bodies[id].as_ref().unwrap();
        let cx = Ctx { small: id.0 % 4 == 3, clobbers: &clobbers, check: true, cpu, withheld_registers, target, ..Ctx::default() };
        let code = if debug(id) { dream_fast::compile_for(target, m, id, body) } else { compile(m, id, body, &cx) };
        done[id.0 as usize] = Some(code);
        FUNCTIONS.fetch_add(1, Ordering::Relaxed);
    }
    done
}
fn run_there(m: &Module, code: &[Option<Code>], f: FuncId, mem: &mut [u8]) -> Native {
    let mut head = m.clone();
    head.bodies.iter_mut().for_each(|b| *b = None);
    head.entry = None;
    let mut out = Out::default();
    out.bytes(head.to_string().as_bytes());
    out.word(code.len() as u64);
    for c in code {
        out.word(c.is_some() as u64);
        if let Some(c) = c {
            out.code(c);
        }
    }
    out.word(f.0 as u64);
    out.word(size(m).is_multiple_of(4) as u64);
    out.bytes(mem);
    ask(out, mem)
}
fn run_far(m: &Module, f: FuncId, mem: &mut [u8], cpu: &Cpu, withheld_registers: u32, debug: &dyn Fn(FuncId) -> bool) -> Native {
    run_there(m, &compile_far(m, cpu, withheld_registers, debug), f, mem)
}
fn size(m: &Module) -> u32 {
    m.bodies.iter().flatten().map(|b| b.insts.len()).sum::<usize>() as u32
}
fn chosen(m: &Module, turn: u32) -> &'static Cpu {
    models()[(size(m) / 7 + turn) as usize % models().len()]
}
fn withheld(m: &Module) -> u32 {
    let size = size(m);
    if size.is_multiple_of(3) { size / 3 % 19 } else { 0 }
}
fn optimized(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    run_far(m, f, mem, chosen(m, 0), withheld(m), &|_| false)
}
fn mixed(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    let size = size(m);
    run_far(m, f, mem, chosen(m, 3), withheld(m), &|f| size.wrapping_add(f.0).wrapping_mul(0x9e37_79b9) >> 31 == 0)
}
fn debug(m: &Module, f: FuncId, mem: &mut [u8]) -> Native {
    run_far(m, f, mem, models()[0], 0, &|_| true)
}
const WAYS: [Execute<'static>; 3] = [&optimized, &mixed, &debug];
const SOURCES: [Source; 8] = [Source::Native, Source::Rings, Source::Native, Source::Edges, Source::Programs, Source::Kernels, Source::Native, Source::Edges];

fn campaign(seed: u64, turn: u64, pressure: bool) -> Campaign {
    if pressure && turn.is_multiple_of(2) {
        Campaign { config: Some(Config { pressure: true, long_signatures: true, ..Config::native(seed) }), ..Campaign::native(seed, 1) }
    } else {
        Campaign { source: SOURCES[turn as usize / 2 % SOURCES.len()], ..Campaign::new(seed, 1) }
    }
}

fn soak(limit: Duration, first: u64, threads: usize, pressure: bool) {
    let started = Instant::now();
    let (next, failures) = (AtomicU64::new(0), Mutex::new(0));
    let one = || {
        while started.elapsed() < limit && *failures.lock().unwrap() < 5 {
            let turn = next.fetch_add(1, Ordering::Relaxed);
            let c = campaign(first + turn, turn, pressure);
            let options = || dream_opt::Opts { cpu: models()[turn as usize / 16 % models().len()], ..Default::default() };
            let mut found = c.run(&|c| check_natives(c, &WAYS));
            if turn.is_multiple_of(3) {
                found.extend(c.run(&|c| check_natives_after(c, &|m| _ = dream_opt::optimize(m, &options()), &WAYS)));
            }
            for f in found {
                println!("{:?} {f}\n", c.source);
                *failures.lock().unwrap() += 1;
            }
        }
    };
    std::thread::scope(|s| (0..threads).for_each(|_| _ = s.spawn(one)));
    println!("{} programs, {} compiled functions, {} failures", next.into_inner(), FUNCTIONS.load(Ordering::Relaxed), failures.into_inner().unwrap());
}

fn memories(seed: u64, count: usize) -> Vec<Vec<u8>> {
    const EDGES: [u64; 12] = [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0x7fff_ffff, 0x8000_0000, i64::MAX as u64, i64::MIN as u64];
    let mut rng = Rng::new(seed);
    let mut word = |k: usize| {
        let (r, s) = (rng.next(), rng.next());
        let edge = |r: u64| EDGES[r as usize % EDGES.len()];
        match k % 4 {
            0 => r,
            1 => r >> (s % 64),
            2 => edge(r).wrapping_sub(s % 3),
            _ => edge(r) << 32 | edge(s) & 0xffff_ffff,
        }
    };
    (0..count).map(|k| (0..128).flat_map(|_| word(k).to_le_bytes()).collect()).collect()
}

#[derive(Default)]
struct Sum {
    programs: usize,
    runs: usize,
    undefined: usize,
    failures: usize,
}

fn check_text(text: &str, count: usize, optimized: bool, sum: &mut Sum) -> Result<(), String> {
    let mut module = parse_module(text).map_err(|e| format!("no program: {e}"))?;
    dream_ir::verify::module(&module).map_err(|e| format!("no program: {e}"))?;
    let entry = module.find("main").ok_or("no program: `main` is missing")?;
    if optimized {
        dream_opt::optimize(&mut module, &dream_opt::Opts { cpu: models()[0], ..Default::default() });
    }
    let mut c = Case { module, entry, mem: vec![] };
    let compiled = catch_unwind(AssertUnwindSafe(|| {
        let each = models().iter().flat_map(|cpu| [0, 9].map(|held| (format!("{} without {held} registers", cpu.name), compile_far(&c.module, cpu, held, &|_| false))));
        each.chain([("the debug backend".into(), compile_far(&c.module, models()[0], 0, &|_| true))]).collect::<Vec<_>>()
    }));
    let mut ways = compiled.map_err(|_| "the backend panicked")?;
    let bytes = |all: &[Option<Code>]| all.iter().flatten().flat_map(|c| [&c.bytes[..], &c.rodata].concat()).collect::<Vec<u8>>();
    ways.dedup_by(|a, b| bytes(&a.1) == bytes(&b.1));
    sum.programs += 1;
    for (n, mem) in memories(sum.programs as u64, count).into_iter().enumerate() {
        c.mem = mem;
        if well_defined(&c).is_err() {
            sum.undefined += 1;
            continue;
        }
        for (way, code) in &ways {
            sum.runs += 1;
            check_natives(&c, &[&|m, f, mem| run_there(m, code, f, mem)]).map_err(|e| format!("memory {n}, {way}: {e}"))?;
        }
    }
    Ok(())
}
fn check_texts(files: &[String], count: usize, optimized: bool) {
    let texts: Vec<(String, String)> = files.iter().flat_map(|f| std::fs::read_to_string(f).unwrap().split("\n===\n").enumerate().filter(|t| !t.1.trim().is_empty()).map(|(k, t)| (format!("{f}:{k}"), t.to_string())).collect::<Vec<_>>()).collect();
    let next = AtomicU64::new(0);
    let one = || {
        let mut sum = Sum::default();
        while let Some((name, text)) = texts.get(next.fetch_add(1, Ordering::Relaxed) as usize) {
            if let Err(e) = check_text(text, count, optimized, &mut sum) {
                println!("{name}: {e}");
                sum.failures += 1;
            }
        }
        sum
    };
    let sums: Vec<Sum> = std::thread::scope(|s| (0..2).map(|_| s.spawn(one)).collect::<Vec<_>>().into_iter().map(|t| t.join().unwrap()).collect());
    let all = |of: fn(&Sum) -> usize| sums.iter().map(of).sum::<usize>();
    println!("{} programs, {} runs, {} undefined, {} failures", all(|s| s.programs), all(|s| s.runs), all(|s| s.undefined), all(|s| s.failures));
}

pub fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().unwrap());
    let action = args.first().map(|s| s.as_str());
    if action != Some("serve") {
        dream_base::par::set_threads(1);
        let digests = setting("FAR_PLAIN").is_none();
        generate_for(Machine { family: Family::A64, digests, newer: true, sha512: digests });
    }
    match action {
        Some("serve") => serve(),
        Some("check") => {
            let optimized = args.last().is_some_and(|a| a == "opt");
            check_texts(&args[2..args.len() - optimized as usize], num(1, 8) as usize, optimized);
        }
        Some("soak") => {
            soak(Duration::from_secs(num(1, 60)), num(2, 0), num(3, 4) as usize, args.last().is_some_and(|a| a == "pressure"));
        }
        _ => println!("usage: FAR='COMMAND serve' far soak SECONDS FIRST THREADS [pressure] | far check MEMORIES FILE.. [opt] | far serve"),
    }
}
