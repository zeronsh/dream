use dream_base::SourceMap;
use dream_ir::parse::parse_module;
use dream_wasm::{Options, Program, write};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [from, to, rest @ ..] = &args[..] else { panic!("assemble FROM.ir TO.wasm [opt]") };
    let mut m = parse_module(&std::fs::read_to_string(from).unwrap()).unwrap();
    if rest.iter().any(|a| a == "opt") {
        dream_opt::optimize(&mut m, &dream_opt::Opts::default());
    }
    if m.entry.is_none() && let Some(main) = m.find("main") {
        m.decls[main].name = format!("{}main", dream_obj::EXPORT_PREFIX);
    }
    let bytes = write(&Program { module: &m, sources: &SourceMap::default() }, Options::default()).unwrap();
    std::fs::write(to, bytes).unwrap();
}
