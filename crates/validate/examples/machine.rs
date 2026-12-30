use dream_interp::diff::{Campaign, Source, guarded};
use dream_ir::{FuncId, Module};
use dream_opt::ipo::CallGraph;
use dream_validate::{Report, Target, Verdict, lifted, source};
use dream_x64::abi::{CALLER_SAVED, RegSet};
use dream_x64::obj::Code;

fn cpu() -> &'static dream_cpu::Cpu {
    dream_cpu::Cpu::named(&std::env::var("DREAM_CPU").unwrap_or("x86-64-v3".into())).expect("DREAM_CPU names a known CPU")
}
fn codegen(m: &Module) -> Vec<Option<Code>> {
    let mut done: Vec<Option<Code>> = vec![None; m.bodies.len()];
    let components = CallGraph::build(m).components();
    for &id in (0..components.len()).flat_map(|c| components.members(c)) {
        let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(|c| c.as_ref()).map(|c| c.clobbers);
        let code = dream_codegen::compile(m, id, m.bodies[id].as_ref().unwrap(), &dream_codegen::Ctx { clobbers: &clobbers, cpu: cpu(), ..Default::default() });
        done[id.0 as usize] = Some(code);
    }
    done
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let has = |s: &str| args.iter().any(|a| a == s);
    let fast = has("fast");
    let show = has("show");
    let backend = if fast { "fast" } else { "optimizing" };
    let report = Report::default();
    let helpers = dream_fast::helpers(false);
    let check = |m: &Module| -> Result<(), String> {
        let code = if fast { m.bodies.iter_enumerated().map(|(i, b)| b.as_ref().map(|b| dream_fast::compile(m, i, b))).collect() } else { codegen(m) };
        let clobbers = |f: FuncId| code.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(CALLER_SAVED, |c| RegSet::from_bits(c.clobbers));
        for (id, b) in m.bodies.iter_enumerated() {
            let (Some(b), Some(c)) = (b, &code[id.0 as usize]) else { continue };
            if args.iter().find_map(|a| a.strip_prefix("fn=")).is_some_and(|n| n != m.decls[id].name) {
                continue;
            }
            let expanded = if fast { None } else { dream_codegen::expand(b, &dream_codegen::Ctx { cpu: cpu(), ..Default::default() }) };
            if let Some(e) = &expanded {
                let v = report.check_expansion(m, id, b, e);
                if show {
                    println!("expanded @{}: {v:?}", m.decls[id].name);
                    if has("ir") {
                        let mut n = m.clone();
                        n.bodies.iter_mut().for_each(|b| *b = None);
                        n.bodies[id] = Some(e.clone());
                        println!("{n}");
                    }
                }
                if let Verdict::Failed(why) = v {
                    return Err(format!("@{}: {why}", m.decls[id].name));
                }
            }
            let began = std::time::Instant::now();
            if has("time") {
                eprintln!("checking @{}", m.decls[id].name);
            }
            let t = Target { m, id, f: source(b, expanded.as_ref()), code: c, clobbers: &clobbers, helpers: &helpers, system: dream_x64::obj::Target::host().os, before_avx: false };
            let v = if has("lift") {
                match lifted(&t) {
                    Err(dream_validate::Stop::Bad(why)) => Verdict::Failed(why),
                    _ => Verdict::Proven,
                }
            } else {
                report.check(backend, &t)
            };
            if has("time") && began.elapsed().as_millis() > 1000 {
                println!("@{} took {:.1} s: {}", m.decls[id].name, began.elapsed().as_secs_f64(), format!("{v:?}").chars().take(160).collect::<String>());
            }
            if show {
                println!("@{}: {v:?}", m.decls[id].name);
                if has("code") {
                    dream_x64::decode::disassemble(&c.bytes).unwrap().iter().for_each(|d| println!("  {:4x}  {d}", d.at));
                    println!("frame {} slots {:?}", c.frame_size, c.slots);
                }
                if let (true, Ok(f)) = (has("ir"), lifted(&t)) {
                    let mut n = m.clone();
                    n.bodies.iter_mut().for_each(|b| *b = None);
                    n.bodies[id] = Some(f);
                    println!("{n}");
                }
            }
            let only = args.iter().find_map(|a| a.strip_prefix("only="));
            if only.is_some_and(|o| !matches!(&v, Verdict::Failed(why) | Verdict::Inconclusive(why) | Verdict::Tested(_, why) if why.contains(o))) {
                continue;
            }
            if let Verdict::Failed(why) = v {
                let code = dream_x64::decode::disassemble(&c.bytes).map_or_else(|e| format!("{e} in {:02x?}\n", c.bytes), |l| l.iter().map(|d| format!("  {:4x}  {d}\n", d.at)).collect::<String>());
                return Err(format!("@{}: {why}\n{code}frame {} slots {:?}", m.decls[id].name, c.frame_size, c.slots));
            }
            if let (Verdict::Tested(_, why) | Verdict::Inconclusive(why), true) = (v, has("strict")) {
                return Err(format!("@{}: {why}", m.decls[id].name));
            }
        }
        Ok(())
    };
    if let Some(p) = args.iter().find(|a| a.ends_with(".ir")) {
        let mut m = dream_ir::parse::parse_module(&std::fs::read_to_string(p).unwrap()).unwrap();
        if has("opt") {
            dream_opt::optimize(&mut m, &dream_opt::Opts::default());
        }
        println!("{:?}", check(&m));
    } else {
        let nums: Vec<u64> = args.iter().filter_map(|a| a.parse().ok()).collect();
        let source = if has("kernels") { Source::Kernels } else if has("edges") { Source::Edges } else if has("native") { Source::Native } else { Source::Programs };
        let c = Campaign { source, reduce: !has("whole"), max_failures: nums.get(2).map_or(3, |n| *n as usize), ..Campaign::new(nums.first().copied().unwrap_or(0), nums.get(1).copied().unwrap_or(100)) };
        let f = c.run(&|c| {
            let mut m = c.module.clone();
            if has("opt") {
                guarded("the optimizer", || dream_opt::optimize(&mut m, &dream_opt::Opts::default()))?;
            }
            check(&m)
        });
        f.iter().for_each(|f| println!("{f}\n"));
        println!("{} failures", f.len());
    }
    println!("{report}");
    report.reasons().iter().take(40).for_each(|(why, n)| println!("{n:7} {}", why.chars().take(400).collect::<String>()));
}
