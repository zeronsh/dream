use dream_base::SourceMap;
use dream_ir::parse::parse_module;
use dream_ir::{Builder, Callee, Conv, FuncAttrs, Function, Inst, Module, Param, Sig, Term, Type};
use dream_wasm::{Options, Program, TRAPPED, write};

fn ask_the_host(m: &mut Module) {
    let (long, ptr) = (Param::new(Type::I64), Param::new(Type::PTR));
    let hosts = [("syscall", vec![long; 7]), ("clock", vec![]), ("switch", vec![ptr, ptr, long]), ("ready", vec![ptr])];
    let [system, clock, switch, ready] = hosts.map(|(name, params)| m.declare(&format!("extern.{name}@linux"), Sig { params, rets: if name == "ready" { vec![] } else { vec![Type::I64] }, errs: None, conv: Conv::System }, FuncAttrs::default()));
    for f in m.bodies.iter_mut().flatten() {
        for i in f.insts.ids() {
            let to = match f.insts[i].op {
                Inst::Syscall(l) => (system, l),
                Inst::CycleCount => (clock, Default::default()),
                Inst::SwitchStack { save, to, arg, .. } => (switch, f.vals.extend([save, to, arg])),
                Inst::Digest(_, a, _) | Inst::Sha(_, a, ..) => {
                    f.insts[i].op = Inst::BlackBox(a);
                    continue;
                }
                _ => continue,
            };
            f.insts[i].op = Inst::Call(Callee::Func(to.0), to.1);
        }
    }
    if let Some(start) = m.entry.and_then(|e| m.bodies[e].as_mut()) {
        let entry = &mut start.blocks[Function::ENTRY];
        let rest = std::mem::take(&mut entry.insts);
        let term = std::mem::replace(&mut entry.term, Term::None);
        let mut b = Builder::at(start, Function::ENTRY);
        let block = b.ins(Inst::ThreadPtr);
        b.call(Callee::Func(ready), &[], &[block]);
        let entry = &mut start.blocks[Function::ENTRY];
        entry.insts.extend(rest);
        entry.term = term;
    }
}

fn tell_of_traps(m: &mut Module) {
    let sig = Sig { params: vec![Param::new(m.pointer())], ..Sig::default() };
    let host = m.declare("extern.trapped@linux", Sig { conv: Conv::System, ..sig.clone() }, FuncAttrs::default());
    let mut f = Function { sig: sig.clone(), ..Function::default() };
    let mut b = Builder::start(&mut f);
    let record = b.param(0);
    b.call(Callee::Func(host), &[], &[record]);
    b.ret(&[]);
    let id = m.declare(TRAPPED, sig, FuncAttrs { cold: true, ..FuncAttrs::default() });
    m.bodies[id] = Some(f);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [from, to, rest @ ..] = &args[..] else { panic!("assemble FROM.ir TO.wasm [opt] [linux] [traps]") };
    let mut m = parse_module(&std::fs::read_to_string(from).unwrap()).unwrap();
    if rest.iter().any(|a| a == "opt") {
        dream_opt::optimize(&mut m, &dream_opt::Opts::default());
    }
    if rest.iter().any(|a| a == "linux") {
        ask_the_host(&mut m);
    }
    if rest.iter().any(|a| a == "traps") {
        tell_of_traps(&mut m);
    }
    if let Some(start) = m.entry.take().or(m.find("main")) {
        m.decls[start].name = format!("{}main", dream_obj::EXPORT_PREFIX);
    }
    let bytes = write(&Program { module: &m, sources: &SourceMap::default() }, Options::default()).unwrap().module;
    std::fs::write(to, bytes).unwrap();
}
