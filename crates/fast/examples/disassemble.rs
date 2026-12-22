use dream_interp::diff::Campaign;
use std::process::Command;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [input, rest @ ..] = &args[..] else { panic!("usage: disassemble FILE|SEED [FUNCTION]") };
    let m = match input.parse() {
        Ok(seed) => Campaign::new(seed, 1).case(seed).module,
        Err(_) => dream_ir::parse::parse_module(&std::fs::read_to_string(input).unwrap()).unwrap(),
    };
    let dir = std::env::temp_dir().join(format!("disassemble-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (id, f) in m.bodies.iter_enumerated() {
        let name = &m.decls[id].name;
        let Some(f) = f else { continue };
        if rest.first().is_some_and(|r| r != name) {
            continue;
        }
        let code = dream_fast::compile(&m, id, f);
        println!("@{name}: {} bytes, frame {}", code.bytes.len(), code.frame_size);
        let path = dir.join("code");
        std::fs::write(&path, &code.bytes).unwrap();
        let out = Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel"]).arg(&path).output().unwrap();
        for l in String::from_utf8(out.stdout).unwrap().lines().skip(7) {
            println!("{l}");
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
