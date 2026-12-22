use dream_ir::{FuncId, Function, Module, parse, print, verify};
use dream_opt::loops;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let stage = std::env::var("STAGE").unwrap_or_default();
    let text = std::fs::read_to_string(&args[0]).expect("cannot read the input");
    let mut m = parse::parse_module(&text).unwrap_or_else(|e| panic!("{e}"));
    verify::module(&m).unwrap_or_else(|e| panic!("{e}"));
    for id in m.bodies.ids() {
        if args.len() > 1 && !args[1..].contains(&m.decls[id].name) {
            m.bodies[id] = None;
            continue;
        }
        let Some(mut f) = m.bodies[id].take() else { continue };
        match &stage[..] {
            "canon" => loops::canon::run(&mut f, &mut Default::default()),
            "early" => loops::early(&mut f, &mut Default::default(), &m),
            "twice" => loops::optimize(&mut f, &m) | loops::optimize(&mut f, &m),
            _ => loops::optimize_for(&mut f, &m, dream_opt::Opts::from_env().cpu),
        };
        valid(&m, id, &f);
        f.compact();
        valid(&m, id, &f);
        m.bodies[id] = Some(f);
    }
    println!("{m}");
    if let Some(id) = m.find("main").filter(|_| std::env::var_os("RUN").is_some()) {
        let r = dream_interp::diff::run(&m, id, &[0; 1024], dream_interp::diff::FUZZ_LIMITS);
        println!("{:?} after {} steps", r.outcome, r.steps);
    }
}

fn valid(m: &Module, id: FuncId, f: &Function) {
    if let Err(e) = verify::function(m, f) {
        panic!("{e}\n{}", print::function(Some(m), &m.decls[id].name, f));
    }
}
