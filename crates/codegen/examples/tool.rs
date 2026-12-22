#[path = "../tests/common/mod.rs"]
mod common;

use dream_interp::diff::{Campaign, check_native};
use dream_ir::parse::parse_module;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().unwrap());
    match args.first().map(|s| s.as_str()) {
        Some("fuzz") => {
            let mut c = Campaign::new(num(1, 0), num(2, 1000));
            c.max_failures = num(3, 3) as usize;
            if args.get(4).is_some_and(|a| a == "all") {
                c.config = Some(dream_interp::fuzz::Config::default());
            }
            if args.get(4).is_some_and(|a| a == "scalar") {
                c.config = Some(dream_interp::fuzz::Config::default().scalar());
            }
            let f = c.run(&|c| check_native(c, &common::execute));
            f.iter().for_each(|f| println!("{f}\n"));
            println!("{} failures", f.len());
        }
        Some("asm") => {
            let m = parse_module(&std::fs::read_to_string(&args[1]).unwrap()).unwrap();
            for (i, c) in common::compile_all(&m).iter().enumerate() {
                let Some(c) = c else { continue };
                let path = std::env::temp_dir().join(format!("dream-tool-{}.bin", std::process::id()));
                std::fs::write(&path, &c.bytes).unwrap();
                println!("@{} frame {} clobbers {:x}", m.decls[dream_ir::FuncId(i as u32)].name, c.frame_size, c.clobbers.0);
                let out = std::process::Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn"]).arg(&path).output().unwrap();
                String::from_utf8_lossy(&out.stdout).lines().skip(7).for_each(|l| println!("{l}"));
                c.relocs.iter().for_each(|r| println!("  {:x} {:?} {:?} {}", r.offset, r.kind, r.target, r.addend));
                std::fs::remove_file(path).unwrap();
            }
        }
        _ => println!("usage: fuzz FIRST COUNT MAX [scalar] | asm FILE"),
    }
}
