use dream_interp::{Host, HostMem, Limits, Machine, Outcome, Res, Stop, Val};
use dream_ir::Module;
use std::cell::Cell;
use std::io::{Read, Write};
use std::os::fd::FromRawFd;
use std::process::ExitCode;
use std::rc::Rc;

const READ: i64 = 0;
const WRITE: i64 = 1;
const MMAP: i64 = 9;
const MUNMAP: i64 = 11;
const EXIT: i64 = 60;
const EXIT_GROUP: i64 = 231;
const BAD_FILE: i64 = -9;
const TRAPPED: u8 = 101;

struct Terminal {
    exit: Rc<Cell<Option<u8>>>,
}

fn descriptor(fd: i64) -> Option<std::mem::ManuallyDrop<std::fs::File>> {
    (0..=2).contains(&fd).then(|| std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(fd as i32) }))
}
fn result(r: std::io::Result<usize>) -> i64 {
    r.map_or_else(|e| -(e.raw_os_error().unwrap_or(5) as i64), |n| n as i64)
}

impl Host for Terminal {
    fn syscall(&mut self, mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        let arg = |i: usize| args.get(i).copied().unwrap_or(0);
        Ok(match arg(0) {
            WRITE => {
                let bytes = mem.read(arg(2) as u64, arg(3) as u64)?;
                descriptor(arg(1)).map_or(BAD_FILE, |mut f| result(f.write(&bytes)))
            }
            READ => {
                let mut bytes = vec![0; arg(3) as usize];
                let n = descriptor(arg(1)).map_or(BAD_FILE, |mut f| result(f.read(&mut bytes)));
                mem.write(arg(2) as u64, &bytes[..n.max(0) as usize])?;
                n
            }
            MMAP if arg(5) as i32 == -1 => {
                let at = mem.alloc(arg(2) as u64, 4096)?;
                mem.write(at, &vec![0; arg(2) as usize])?;
                at as i64
            }
            MUNMAP => {
                mem.free(arg(1) as u64)?;
                0
            }
            EXIT | EXIT_GROUP => {
                self.exit.set(Some(arg(1) as u8));
                return Err(Stop::Unsupported("exit".into()));
            }
            n => return Err(Stop::Unsupported(format!("system call {n} is not available in the interpreter"))),
        })
    }
}

pub fn run(module: &Module) -> Result<ExitCode, String> {
    let entry = module.entry.ok_or("the module has no entry function")?;
    let exit = Rc::new(Cell::new(None));
    let limits = Limits { fuel: u64::MAX, ..Limits::default() };
    let mut machine = Machine::with(module, limits, Box::new(Terminal { exit: exit.clone() })).map_err(|e| format!("cannot set up the interpreter: {e:?}"))?;
    let args: Vec<Val> = match module.decls[entry].sig.params.len() {
        0 => vec![],
        _ => vec![machine.buffer(&[0; 64], 16).map_err(|e| format!("cannot set up the interpreter: {e:?}"))?],
    };
    let outcome = machine.call(entry, &args);
    if let Some(status) = exit.get() {
        return Ok(ExitCode::from(status));
    }
    match outcome {
        Outcome::Trapped(code, _) => {
            eprintln!("panic: {code}");
            Ok(ExitCode::from(TRAPPED))
        }
        Outcome::Returned(values) => {
            println!("returned {values:?}");
            Ok(ExitCode::SUCCESS)
        }
        other => Err(format!("{other:?}")),
    }
}
