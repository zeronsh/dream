#![allow(dead_code)]
use dream_base::SourceMap;
use dream_interp::diff::{Execute, FUZZ_LIMITS, Native, Run, check_native, check_native_of, run, well_defined};
use dream_interp::fuzz::{Case, MEM_ALIGN};
use dream_cpu::{Cpu, CpuName};
use dream_ir::parse::parse_module;
use dream_ir::{BinOp, Builder, Callee, CastOp, Conv, FuncAttrs, FuncId, Function, Inst, Module, Param, Sig, TrapCode, Type, Value};
use dream_wasm::{Options, Program, TRAPPED, write};
use std::cell::RefCell;
use std::io::{Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{LazyLock, OnceLock};
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;

pub const BACKEND: &str = "wasm";
const IN_NODE: &[Execute<'static>] = &[&baseline, &optimizing];
const IN_WASMTIME: &[Execute<'static>] = &[&alone];
const LIMIT: Duration = Duration::from_secs(20);
const TIERS: [&[&str]; 2] = [&["--liftoff-only"], &["--no-liftoff", "--no-wasm-lazy-compilation"]];

struct Engine {
    child: Child,
    input: ChildStdin,
    answers: Receiver<Option<(u8, i64, Vec<u8>)>>,
}
impl Drop for Engine {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
fn answer(from: &mut ChildStdout) -> Option<(u8, i64, Vec<u8>)> {
    let mut head = [0; 13];
    from.read_exact(&mut head).ok()?;
    let mut bytes = vec![0; u32::from_le_bytes(head[9..].try_into().unwrap()) as usize];
    from.read_exact(&mut bytes).ok()?;
    Some((head[0], i64::from_le_bytes(head[1..9].try_into().unwrap()), bytes))
}
impl Engine {
    fn start(tier: usize) -> Engine {
        let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/run.js");
        let node = std::env::var("DREAM_NODE").unwrap_or("node".into());
        let mut child = Command::new(node).args(TIERS[tier]).arg(script).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().expect("node runs the tests of WebAssembly");
        let input = child.stdin.take().unwrap();
        let mut output = child.stdout.take().unwrap();
        let (tell, answers) = channel();
        std::thread::spawn(move || {
            while let Some(a) = answer(&mut output) {
                if tell.send(Some(a)).is_err() {
                    return;
                }
            }
            let _ = tell.send(None);
        });
        Engine { child, input, answers }
    }
}

fn wasmtime() -> Option<&'static str> {
    static PATH: LazyLock<Option<String>> = LazyLock::new(|| std::env::var("DREAM_WASMTIME").ok());
    PATH.as_deref()
}
pub fn backends() -> &'static [Execute<'static>] {
    if wasmtime().is_some() { IN_WASMTIME } else { IN_NODE }
}

thread_local! {
    static ENGINES: RefCell<[Option<Engine>; 2]> = const { RefCell::new([None, None]) };
}

fn joined(m: &Module, entry: FuncId, frame: &str) -> Module {
    let (mut m, head) = (m.clone(), if m.narrow { "narrow\n" } else { "" });
    let ptr = if m.narrow { "ptr32" } else { "ptr" };
    let answer = if m.decls[entry].sig.rets.is_empty() { "" } else { " -> i64" };
    let mut frame = parse_module(&format!("{head}declare @tried({ptr}){answer}\n{}", frame.replace("PTR", ptr))).unwrap();
    let (functions, globals) = (m.decls.next_id().0 - 1, m.globals.next_id().0);
    let moved = |f: FuncId| if f.0 == 0 { entry } else { FuncId(functions + f.0) };
    for g in frame.globals.iter() {
        m.globals.push(g.clone());
    }
    for (f, d) in frame.decls.iter_enumerated().skip(1) {
        m.decls.push(d.clone());
        m.bodies.push(frame.bodies[f].take().map(|mut b| {
            for n in b.insts.iter_mut() {
                match &mut n.op {
                    Inst::Call(Callee::Func(f), _) => *f = moved(*f),
                    Inst::GlobalAddr(g, _) => g.0 += globals,
                    _ => {}
                }
            }
            b
        }));
    }
    m.entry = frame.entry.map(moved);
    m
}

pub static LEVEL: OnceLock<&'static Cpu> = OnceLock::new();

pub fn level() -> &'static Cpu {
    LEVEL.get_or_init(|| CpuName::WASM.get())
}

fn finished(m: &mut Module, small: bool) -> Result<Vec<u8>, String> {
    if m.narrow {
        dream_opt::pause::make_pausable(m, false);
    }
    write(&Program { module: m, sources: &SourceMap::default() }, Options { features: level().features, small, map: small.then_some("module.map"), ..Options::default() }).map(|w| w.module)
}

pub fn assembled(m: &Module, entry: FuncId, room: usize) -> Result<Vec<u8>, String> {
    assembled_as(m, entry, room, false)
}
fn assembled_as(m: &Module, entry: FuncId, room: usize, small: bool) -> Result<Vec<u8>, String> {
    let frame = format!(
        r#"global $room align {MEM_ALIGN} writable x zero {room}
declare @"extern.trapped@dream"(PTR)
func @{TRAPPED}(v0: PTR) {{
b0:
  call @"extern.trapped@dream"(v0)
  ret
}}
func @"{}room"() -> i32 {{
b0:
  v0 = global $room+0
  v1 = ptrtoint.i64 v0
  v2 = trunc.i32 v1
  ret v2
}}
"#,
        dream_obj::EXPORT_PREFIX
    );
    let mut m = joined(m, entry, &frame);
    let entries = if m.decls[entry].name == WHOLE { 0..entry.0 } else { entry.0..entry.0 + 1 };
    for (k, f) in entries.enumerate() {
        m.decls[FuncId(f)].name = format!("{}main{k}", dream_obj::EXPORT_PREFIX);
    }
    finished(&mut m, small)
}

const WHOLE: &str = "whole";
const FIRST_TRAP: i32 = 64;

fn assembled_alone(m: &Module, entry: FuncId, mem: &[u8]) -> Result<Vec<u8>, String> {
    let call = if m.decls[entry].sig.rets.is_empty() { "call @tried(v0)\n  v17 = iconst.i64 0" } else { "v17 = call @tried(v0)" };
    let (room, bytes) = (mem.len(), mem.iter().map(|b| format!("{b:02x}")).collect::<String>());
    let frame = format!(
        r#"global $room align {MEM_ALIGN} writable x{bytes}
global $answer align 8 writable x zero 8
global $parts align 8 writable x zero 24
declare @"extern.fd_write@wasi_snapshot_preview1"(i32, PTR, i32, PTR) wasm -> i32
declare @"extern.proc_exit@wasi_snapshot_preview1"(i32) wasm

func @{TRAPPED}(v0: PTR) {{
b0:
  v1 = load.i32 v0 + 4 align 4
  v2 = iconst.i32 28
  v3 = lshr v1, v2
  v4 = iconst.i32 {FIRST_TRAP}
  v5 = add v3, v4
  call @"extern.proc_exit@wasi_snapshot_preview1"(v5)
  ret
}}

func @alone() export {{
b0:
  v0 = global $room+0
  v1 = global $answer+0
  v2 = global $parts+0
  v3 = ptrtoint.i64 v0
  v4 = trunc.i32 v3
  v5 = ptrtoint.i64 v1
  v6 = trunc.i32 v5
  v7 = iconst.i32 {room}
  v8 = iconst.i32 8
  v10 = iconst.i32 1
  store v4, v2 + 8 align 4
  store v7, v2 + 12 align 4
  v12 = global $parts+8
  v13 = global $parts+16
  {call}
  store v17, v1 + 0 align 8
  store v6, v2 + 0 align 4
  store v8, v2 + 4 align 4
  v11 = call @"extern.fd_write@wasi_snapshot_preview1"(v10, v2, v10, v13)
  v18 = call @"extern.fd_write@wasi_snapshot_preview1"(v10, v12, v10, v13)
  ret
}}
entry @alone
"#
    );
    finished(&mut joined(m, entry, &frame), false)
}

pub fn alone(m: &Module, entry: FuncId, mem: &mut [u8]) -> Native {
    let bytes = match assembled_alone(m, entry, mem) {
        Ok(bytes) => bytes,
        Err(why) => return Native::Crashed(why),
    };
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let name = format!("dream-wasm-{}-{}.wasm", std::process::id(), COUNT.fetch_add(1, Relaxed));
    let module = std::env::temp_dir().join(name);
    std::fs::write(&module, bytes).unwrap();
    let out = Command::new(wasmtime().unwrap())
        .args(["run", "-C", "cache=n", "-C", "parallel-compilation=n", "-W", "timeout=20s", "--invoke", "start"])
        .arg(&module)
        .stdin(Stdio::null())
        .output()
        .expect("wasmtime runs the tests of WebAssembly");
    let _ = std::fs::remove_file(&module);
    match out.status.code() {
        Some(0) if out.stdout.len() == 8 + mem.len() => {
            mem.copy_from_slice(&out.stdout[8..]);
            Native::Returned(i64::from_le_bytes(out.stdout[..8].try_into().unwrap()))
        }
        Some(code) if code >= FIRST_TRAP && ((code - FIRST_TRAP) as usize) < TrapCode::ALL.len() => Native::Trapped(Some(TrapCode::ALL[(code - FIRST_TRAP) as usize])),
        code => Native::Crashed(format!("{code:?}: {}", String::from_utf8_lossy(&out.stderr))),
    }
}

pub fn is_refused(why: &str) -> bool {
    ["has no instruction in WebAssembly", "makes no system calls", "cannot count cycles", "cannot switch stacks", "yet"].iter().any(|w| why.contains(w))
}

fn run_in(tier: usize, m: &Module, entry: FuncId, mem: &mut [u8]) -> Native {
    let bytes = match assembled_as(m, entry, mem.len(), tier == 0) {
        Ok(bytes) => bytes,
        Err(why) => return Native::Crashed(why),
    };
    let (native, after) = asked(tier, &bytes, &[(0, mem)]).pop().unwrap();
    if let Native::Returned(_) = native {
        mem.copy_from_slice(&after);
    }
    native
}

fn asked(tier: usize, module: &[u8], runs: &[(u32, &[u8])]) -> Vec<(Native, Vec<u8>)> {
    ENGINES.with(|engines| {
        let mut engines = engines.borrow_mut();
        let engine = engines[tier].get_or_insert_with(|| Engine::start(tier));
        let mut all = vec![];
        for n in [module.len() as u32, runs.len() as u32, runs.iter().map(|r| r.1.len()).max().unwrap() as u32, MEM_ALIGN] {
            all.extend_from_slice(&n.to_le_bytes());
        }
        all.extend_from_slice(module);
        for (entry, mem) in runs {
            all.extend_from_slice(&entry.to_le_bytes());
            all.extend_from_slice(&(mem.len() as u32).to_le_bytes());
            all.extend_from_slice(mem);
        }
        let mut sent = engine.input.write_all(&all).and_then(|_| engine.input.flush()).is_ok();
        let one = |_: &(u32, &[u8])| match if sent { engine.answers.recv_timeout(LIMIT).ok().flatten() } else { None } {
            Some((0, value, after)) => (Native::Returned(value), after),
            Some((1, code, _)) => (Native::Trapped(Some(TrapCode::ALL[code as usize])), vec![]),
            Some((_, _, why)) => (Native::Crashed(String::from_utf8_lossy(&why).into_owned()), vec![]),
            None => {
                sent = false;
                (Native::Crashed("no answer from the engine".into()), vec![])
            }
        };
        let answers = runs.iter().map(one).collect();
        if !sent {
            engines[tier] = None;
        }
        answers
    })
}
pub fn baseline(m: &Module, entry: FuncId, mem: &mut [u8]) -> Native {
    run_in(0, m, entry, mem)
}
pub fn optimizing(m: &Module, entry: FuncId, mem: &mut [u8]) -> Native {
    let tier = if cfg!(target_arch = "aarch64") && m.bodies.iter().flatten().any(v8_moves_wrong_lanes_on_arm) { 0 } else { 1 };
    run_in(tier, m, entry, mem)
}
fn v8_moves_wrong_lanes_on_arm(f: &Function) -> bool {
    let unmoved = |mut v: Value| {
        while let Some(i) = f.def_inst(v) {
            v = match i {
                Inst::Cast(CastOp::Bitcast, _, a) => a,
                Inst::Bin(BinOp::Shl | BinOp::LShr | BinOp::AShr, a, k) if is_zero(f, k) => a,
                Inst::Shuffle(a, b, mask) if f.ty(a) == f.ty(v) => match f.consts[mask].iter().enumerate().map(|(i, &l)| l as usize ^ i).reduce(|x, y| if x == y { x } else { usize::MAX }) {
                    Some(0) => a,
                    Some(n) if n == f.ty(a).lanes() as usize => b,
                    _ => return v,
                },
                _ => return v,
            };
        }
        v
    };
    f.insts.iter().any(|i| matches!(i.op, Inst::Shuffle(a, b, _) if a != b && unmoved(a) == unmoved(b)))
}
fn is_zero(f: &Function, k: Value) -> bool {
    matches!(f.def_inst(k), Some(Inst::Vconst(_, c)) if f.consts[c].iter().all(|b| *b == 0))
}

fn is_one_function(m: &Module) -> bool {
    m.decls.len() == 1 && m.globals.is_empty() && m.sigs.is_empty()
}

fn shows_high_half_of_an_address(m: &Module) -> bool {
    m.bodies.iter().flatten().any(|f| f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::Bitcast, to, a) if f.ty(a) == Type::PTR && to != Type::PTR)))
}

pub fn can_run(c: &Case) -> bool {
    !shows_high_half_of_an_address(&c.module) && !assembled(&c.module, c.entry, c.mem.len()).is_err_and(|why| is_refused(&why))
}

pub fn agree(module: Module, entry: FuncId, mem: Vec<u8>) -> Result<(), String> {
    agree_alone(&Case { module, entry, mem })
}
fn agree_alone(c: &Case) -> Result<(), String> {
    if can_run(c) {
        for backend in backends() {
            if let Err(e) = check_native(c, backend) {
                let r = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
                panic!("{}\n{e}\ninputs {:02x?}\nexpected {:02x?}", c.module, &c.mem[..96], r.mem.get(256..352));
            }
        }
    }
    well_defined(c).map(|_| ())
}

pub fn agree_on_all(programs: Vec<(Module, FuncId, Vec<Vec<u8>>)>) -> usize {
    let (mut whole, mut entries) = (Module::default(), 0);
    let mut together: Vec<(u32, Case, Run)> = vec![];
    let mut agreed = 0;
    for (module, entry, memories) in programs {
        let joins = wasmtime().is_none() && is_one_function(&module) && !shows_high_half_of_an_address(&module) && !(cfg!(target_arch = "aarch64") && module.bodies.iter().flatten().any(v8_moves_wrong_lanes_on_arm));
        for mem in memories {
            let c = Case { module: module.clone(), entry, mem };
            if !joins {
                agreed += agree_alone(&c).is_ok() as usize;
            } else if let Ok(want) = well_defined(&c) {
                agreed += 1;
                if !want.split_nan {
                    together.push((entries, c, want));
                }
            }
        }
        if joins {
            whole.narrow = module.narrow;
            whole.decls.push(module.decls[entry].clone());
            whole.bodies.push(module.bodies[entry].clone());
            entries += 1;
        }
    }
    if together.is_empty() {
        return agreed;
    }
    let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![], errs: None, conv: Conv::Dream };
    let mut nothing = Function { sig: sig.clone(), ..Default::default() };
    let mut b = Builder::start(&mut nothing);
    b.param(0);
    b.ret(&[]);
    let last = whole.declare(WHOLE, sig, FuncAttrs::default());
    whole.define(last, nothing);
    let room = together.iter().map(|(_, c, _)| c.mem.len()).max().unwrap();
    let runs: Vec<(u32, &[u8])> = together.iter().map(|(k, c, _)| (*k, &c.mem[..])).collect();
    for tier in 0..TIERS.len() {
        let Ok(module) = assembled_as(&whole, last, room, tier == 0) else {
            together.iter().for_each(|(_, c, _)| agree_alone(c).unwrap());
            break;
        };
        for ((_, c, want), (native, after)) in together.iter().zip(asked(tier, &module, &runs)) {
            let given = |_: &Module, _: FuncId, mem: &mut [u8]| {
                if let Native::Returned(_) = native {
                    mem.copy_from_slice(&after);
                }
                native.clone()
            };
            if let Err(e) = check_native_of(c, want, &given) {
                let _ = agree_alone(c);
                panic!("{}\n{e}\nbeside other programs only", c.module);
            }
        }
    }
    agreed
}

pub fn valid(_: &Module) {}
