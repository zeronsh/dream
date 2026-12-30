#[path = "../../tests/common/mod.rs"]
mod common;

use dream_cpu::Cpu;
use dream_interp::diff::{Campaign, Execute, Source, check_natives, check_natives_after};
use dream_interp::fuzz::{Case, Config};
use dream_ir::parse::parse_module;
use dream_obj::Target;
use std::process::Command;
use std::time::{Duration, Instant};

const BACKENDS: [Execute<'static>; 3] = [&common::execute, &common::execute_debug, &common::execute_mixed];
const SOURCES: [Source; 8] = [Source::Native, Source::Rings, Source::Native, Source::Native, Source::Programs, Source::Kernels, Source::Rings, Source::Edges];

fn soak(limit: Duration, first: u64, step: u64, pressure: bool) {
    let started = Instant::now();
    let (mut programs, mut functions, mut failures) = (0u64, 0usize, 0);
    let functions_of = |c: &Case| c.module.bodies.iter().flatten().count() * BACKENDS.len();
    for k in 0.. {
        if started.elapsed() > limit || failures == 5 {
            break;
        }
        let seed = first + k * step;
        let campaign = if pressure {
            Campaign { config: Some(Config { pressure: true, long_signatures: true, ..Config::native(seed) }), ..Campaign::native(seed, 1) }
        } else {
            Campaign { source: SOURCES[k as usize % SOURCES.len()], ..Campaign::new(seed, 1) }
        };
        let mut c = campaign.case(campaign.first);
        programs += 1;
        functions += functions_of(&c);
        let mut failed = campaign.run(&|c| check_natives(c, &BACKENDS));
        if k % 2 == 0 {
            dream_opt::optimize(&mut c.module, &options());
            functions += functions_of(&c);
            failed.extend(campaign.run(&|c| check_natives_after(c, &|m| _ = dream_opt::optimize(m, &options()), &BACKENDS)));
        }
        for f in &failed {
            println!("{:?} {f}\n", campaign.source);
        }
        failures += failed.len();
    }
    println!("{programs} programs, {functions} compiled functions, {failures} failures");
}

fn disassembled(code: &[u8]) -> String {
    if cfg!(target_arch = "riscv64") {
        return dream_rv64::decode::disassemble(code).iter().map(|(at, line)| format!("{at:6x}: {line}\n")).collect();
    }
    let path = std::env::temp_dir().join(format!("dream-tool-{}", std::process::id()));
    let printed = |c: &mut Command| String::from_utf8(c.output().unwrap().stdout).unwrap();
    let (text, skipped) = if cfg!(target_arch = "aarch64") {
        let words: String = code.as_chunks::<4>().0.iter().map(|w| format!(".inst {}\n", u32::from_le_bytes(*w))).collect();
        let source = path.with_extension("s");
        std::fs::write(&source, words).unwrap();
        printed(Command::new("cc").args(["-c", "-o"]).arg(&path).arg(&source));
        std::fs::remove_file(source).unwrap();
        (printed(Command::new("objdump").args(["-d", "--no-show-raw-insn"]).arg(&path)), 6)
    } else {
        std::fs::write(&path, code).unwrap();
        (printed(Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn"]).arg(&path)), 7)
    };
    std::fs::remove_file(path).unwrap();
    text.lines().skip(skipped).map(|l| format!("{l}\n")).collect()
}

fn chosen() -> &'static Cpu {
    Cpu::named(&std::env::var("DREAM_CPU").unwrap_or(Target::host().baseline().name.to_owned())).expect("DREAM_CPU names a known CPU")
}

fn options() -> dream_opt::Opts<'static> {
    dream_opt::Opts { cpu: chosen(), ..dream_opt::Opts::from_env() }
}

pub fn main() {
    let cpu = chosen();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().unwrap());
    match args.first().map(|s| s.as_str()) {
        Some("fuzz") => {
            let has = |s: &str| args.iter().any(|a| a == s);
            let source = if has("rings") { Source::Rings } else if has("kernels") { Source::Kernels } else if has("edges") { Source::Edges } else if has("native") { Source::Native } else { Source::Programs };
            let mut c = Campaign { max_failures: num(3, 3) as usize, source, ..Campaign::new(num(1, 0), num(2, 1000)) };
            if has("all") {
                c.config = Some(dream_interp::fuzz::Config::default());
            }
            if has("scalar") {
                c.config = Some(dream_interp::fuzz::Config::default().scalar());
            }
            let f = c.run(&|c| match has("opt") {
                true => check_natives_after(c, &|m| _ = dream_opt::optimize(m, &options()), &BACKENDS),
                false => check_natives(c, &BACKENDS),
            });
            f.iter().for_each(|f| println!("{f}\n"));
            println!("{} failures", f.len());
        }
        Some("soak") => soak(Duration::from_secs(num(1, 60)), num(2, 0), num(3, 1), args.iter().any(|a| a == "pressure")),
        Some("asm") => {
            let mut m = parse_module(&std::fs::read_to_string(&args[1]).unwrap()).unwrap();
            if args.last().is_some_and(|a| a == "opt") {
                dream_opt::optimize(&mut m, &options());
            }
            if args.last().is_some_and(|a| a == "ir") {
                dream_opt::optimize(&mut m, &options());
                print!("{m}");
                return;
            }
            if args.last().is_some_and(|a| a == "expanded") {
                for b in m.bodies.iter_mut().flatten() {
                    *b = dream_codegen::expand(b, &dream_codegen::Ctx { cpu, target: dream_obj::Target::host(), ..Default::default() }).unwrap_or(b.clone());
                }
                print!("{m}");
                dream_ir::verify::module(&m).unwrap();
                return;
            }
            let wanted = |name: &str| args.len() < 4 || args[2..args.len() - 1].iter().any(|a| a == name);
            for (i, c) in common::compile_all(&m, cpu, std::env::var("DREAM_WITHHELD").map_or(0, |k| k.parse().unwrap())).iter().enumerate() {
                let name = &m.decls[dream_ir::FuncId(i as u32)].name;
                let Some(c) = c.as_ref().filter(|_| wanted(name)) else { continue };
                println!("@{} frame {} clobbers {:x}", name, c.frame_size, c.clobbers);
                print!("{}", disassembled(&c.bytes));
                c.relocs.iter().for_each(|r| println!("  {:x} {:?} {:?} {}", r.offset, r.kind, r.target, r.addend));
            }
        }
        _ => println!("usage: soak SECONDS FIRST STEP [pressure] | fuzz FIRST COUNT MAX [scalar|all] [kernels|edges|native|rings] [opt] | asm FILE [FUNCTION.. opt|ir|expanded]"),
    }
}
