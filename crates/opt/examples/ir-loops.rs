use dream_opt::loops;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let text = std::fs::read_to_string(&args[0]).expect("cannot read the input");
    let mut m = dream_ir::parse::parse_module(&text).unwrap_or_else(|e| panic!("{e}"));
    dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("{e}"));
    for id in m.bodies.ids() {
        if args.len() > 1 && !args[1..].contains(&m.decls[id].name) {
            m.bodies[id] = None;
            continue;
        }
        let Some(mut f) = m.bodies[id].take() else { continue };
        loops::optimize(&mut f, &m);
        dream_ir::verify::function(&m, &f).unwrap_or_else(|e| panic!("{e}\n{}", dream_ir::print::function(Some(&m), &m.decls[id].name, &f)));
        f.compact();
        if let Err(e) = dream_ir::verify::function(&m, &f) {
            panic!("{e}\n{}", dream_ir::print::function(Some(&m), &m.decls[id].name, &f));
        }
        println!("{}", dream_ir::print::function(Some(&m), &m.decls[id].name, &f));
    }
}
