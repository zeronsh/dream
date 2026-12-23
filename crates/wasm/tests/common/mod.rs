#![allow(dead_code)]
use dream_base::SourceMap;
use dream_interp::diff::{Execute, FUZZ_LIMITS, Native, check_native, run, well_defined};
use dream_interp::fuzz::{Case, MEM_ALIGN};
use dream_ir::parse::parse_module;
use dream_ir::{BinOp, CastOp, FuncId, Function, Inst, Module, TrapCode, Type, Value};
use dream_wasm::{Options, Program, TRAPPED, write};
use std::cell::RefCell;
use std::io::{Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;

pub const BACKEND: &str = "wasm";
pub const BACKENDS: &[Execute<'static>] = &[&baseline, &optimizing];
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

thread_local! {
    static ENGINES: RefCell<[Option<Engine>; 2]> = const { RefCell::new([None, None]) };
}

pub fn assembled(m: &Module, entry: FuncId) -> Result<Vec<u8>, String> {
    let mut m = m.clone();
    m.decls[entry].name = format!("{}main", dream_obj::EXPORT_PREFIX);
    if m.narrow {
        dream_opt::pause::make_pausable(&mut m, false);
    }
    let (head, ptr) = if m.narrow { ("narrow\n", "ptr32") } else { ("", "ptr") };
    let told = parse_module(&format!("{head}declare @\"extern.trapped@dream\"({ptr})\nfunc @{TRAPPED}(v0: {ptr}) {{\nb0:\n  call @\"extern.trapped@dream\"(v0)\n  ret\n}}\n")).unwrap();
    let first = m.decls.next_id();
    for (d, b) in told.decls.iter().zip(told.bodies.iter()) {
        m.decls.push(d.clone());
        m.bodies.push(b.clone());
    }
    for n in m.bodies[FuncId(first.0 + 1)].as_mut().unwrap().insts.iter_mut() {
        if let dream_ir::Inst::Call(dream_ir::Callee::Func(f), _) = &mut n.op {
            *f = first;
        }
    }
    write(&Program { module: &m, sources: &SourceMap::default() }, Options::default()).map(|w| w.module)
}

pub fn is_refused(why: &str) -> bool {
    ["has no instruction in WebAssembly", "makes no system calls", "cannot count cycles", "cannot switch stacks", "yet"].iter().any(|w| why.contains(w))
}

fn run_in(tier: usize, m: &Module, entry: FuncId, mem: &mut [u8]) -> Native {
    let bytes = match assembled(m, entry) {
        Ok(bytes) => bytes,
        Err(why) => return Native::Crashed(why),
    };
    ENGINES.with(|engines| {
        let mut engines = engines.borrow_mut();
        let engine = engines[tier].get_or_insert_with(|| Engine::start(tier));
        let mut all = vec![];
        for n in [bytes.len() as u32, mem.len() as u32, MEM_ALIGN] {
            all.extend_from_slice(&n.to_le_bytes());
        }
        all.extend_from_slice(&bytes);
        all.extend_from_slice(mem);
        let sent = engine.input.write_all(&all).and_then(|_| engine.input.flush());
        let got = if sent.is_ok() { engine.answers.recv_timeout(LIMIT).ok().flatten() } else { None };
        match got {
            Some((0, value, after)) => {
                mem.copy_from_slice(&after);
                Native::Returned(value)
            }
            Some((1, code, _)) => Native::Trapped(Some(TrapCode::ALL[code as usize])),
            Some((_, _, why)) => Native::Crashed(String::from_utf8_lossy(&why).into_owned()),
            None => {
                engines[tier] = None;
                Native::Crashed("no answer from the engine".into())
            }
        }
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

fn shows_high_half_of_an_address(m: &Module) -> bool {
    m.bodies.iter().flatten().any(|f| f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::Bitcast, to, a) if f.ty(a) == Type::PTR && to != Type::PTR)))
}

pub fn can_run(c: &Case) -> bool {
    !shows_high_half_of_an_address(&c.module) && !assembled(&c.module, c.entry).is_err_and(|why| is_refused(&why))
}

pub fn agree(module: Module, entry: FuncId, mem: Vec<u8>) -> Result<(), String> {
    let c = Case { module, entry, mem };
    if can_run(&c) {
        for backend in BACKENDS {
            if let Err(e) = check_native(&c, backend) {
                let r = run(&c.module, c.entry, &c.mem, FUZZ_LIMITS);
                panic!("{}\n{e}\ninputs {:02x?}\nexpected {:02x?}", c.module, &c.mem[..96], r.mem.get(256..352));
            }
        }
    }
    well_defined(&c).map(|_| ())
}

pub fn valid(_: &Module) {}
