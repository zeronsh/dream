#[path = "../tests/common/mod.rs"]
mod common;

use dream_cpu::Cpu;
use dream_interp::diff::{Campaign, Source, check_native};
use dream_ir::parse::parse_module;

fn main() {
    let cpu = Cpu::named(&std::env::var("DREAM_CPU").unwrap_or("x86-64-v3".into())).expect("DREAM_CPU names a known CPU");
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().unwrap());
    match args.first().map(|s| s.as_str()) {
        Some("fuzz") => {
            let has = |s: &str| args.iter().any(|a| a == s);
            let source = if has("kernels") { Source::Kernels } else if has("edges") { Source::Edges } else { Source::Programs };
            let mut c = Campaign { max_failures: num(3, 3) as usize, source, ..Campaign::new(num(1, 0), num(2, 1000)) };
            if has("all") {
                c.config = Some(dream_interp::fuzz::Config::default());
            }
            if has("scalar") {
                c.config = Some(dream_interp::fuzz::Config::default().scalar());
            }
            let f = c.run(&|c| {
                let mut c = c.clone();
                if has("opt") {
                    dream_opt::optimize(&mut c.module, &dream_opt::Opts::default());
                }
                check_native(&c, &common::execute)
            });
            f.iter().for_each(|f| println!("{f}\n"));
            println!("{} failures", f.len());
        }
        Some("asm") => {
            let mut m = parse_module(&std::fs::read_to_string(&args[1]).unwrap()).unwrap();
            if args.last().is_some_and(|a| a == "opt") {
                dream_opt::optimize(&mut m, &dream_opt::Opts::default());
            }
            if args.last().is_some_and(|a| a == "ir") {
                dream_opt::optimize(&mut m, &dream_opt::Opts::default());
                print!("{m}");
                return;
            }
            let wanted = |name: &str| args.len() < 4 || args[2..args.len() - 1].iter().any(|a| a == name);
            for (i, c) in common::compile_all(&m, cpu, 0).iter().enumerate() {
                let name = &m.decls[dream_ir::FuncId(i as u32)].name;
                let Some(c) = c.as_ref().filter(|_| wanted(name)) else { continue };
                let path = std::env::temp_dir().join(format!("dream-tool-{}.bin", std::process::id()));
                std::fs::write(&path, &c.bytes).unwrap();
                println!("@{} frame {} clobbers {:x}", name, c.frame_size, c.clobbers.0);
                let out = std::process::Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn"]).arg(&path).output().unwrap();
                String::from_utf8_lossy(&out.stdout).lines().skip(7).for_each(|l| println!("{l}"));
                c.relocs.iter().for_each(|r| println!("  {:x} {:?} {:?} {}", r.offset, r.kind, r.target, r.addend));
                std::fs::remove_file(path).unwrap();
            }
        }
        _ => println!("usage: fuzz FIRST COUNT MAX [scalar|all] [kernels|edges] [opt] | asm FILE [FUNCTION.. opt|ir]"),
    }
}
