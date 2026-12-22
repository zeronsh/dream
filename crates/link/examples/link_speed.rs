use dream_base::{SourceMap, Span};
use dream_ir::{FuncAttrs, FuncId, Module, Sig, Sym, TrapCode};
use dream_link::{CodeRef, Options, Program, link, write_executable};
use dream_x64::obj::{Code, Reloc, RelocKind, RelocTarget};
use std::time::Instant;

fn program(functions: usize, size: usize) -> (Module, Vec<Code>, SourceMap) {
    let mut m = Module::default();
    let mut sources = SourceMap::default();
    sources.add("big.dream", "big", "let x = some + expression\n".repeat(functions * 10));
    let mut code = vec![];
    for i in 0..functions {
        m.declare(format!("module.function_{i}"), Sig::default(), FuncAttrs::default());
        let calls = size / 50;
        let callee = |k: usize| FuncId(((i * 2 + k % 2 + 1).min(functions - 1)) as u32);
        let span = |k: usize| Span::new((i * 260 + k * 20 + 1) as u32, (i * 260 + k * 20 + 4) as u32);
        code.push(Code {
            bytes: if i == 0 { vec![0xbf, 0, 0, 0, 0, 0xb8, 231, 0, 0, 0, 0x0f, 0x05].into_iter().chain(vec![0x90; size]).collect() } else { vec![0x90; size] },
            relocs: (0..calls).map(|k| Reloc { offset: (k * 50 + 20) as u32, kind: RelocKind::Pc32, target: RelocTarget::Sym(Sym::Func(callee(k))), addend: -4 }).collect(),
            traps: (0..size / 80).map(|k| ((k * 80 + 40) as u32, TrapCode::Bounds, span(k))).collect(),
            lines: (0..size / 16).map(|k| ((k * 16) as u32, span(k))).collect(),
            frame_size: 8,
            ..Default::default()
        });
    }
    m.entry = Some(FuncId(0));
    (m, code, sources)
}

fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| "/tmp/dream-link-speed".into());
    for (functions, size) in [(1, 100), (100, 400), (2_500, 400), (25_000, 400)] {
        let (module, code, sources) = program(functions, size);
        let refs: Vec<_> = code.iter().map(|c| Some(CodeRef::from(c))).collect();
        let p = Program { module: &module, code: &refs, sources: &sources };
        for options in [Options { symbols: true, debug_info: false, ..Options::default() }, Options { symbols: true, debug_info: true, ..Options::default() }] {
            let (mut fastest_link, mut fastest_write, mut len) = (f64::MAX, f64::MAX, 0);
            for _ in 0..30 {
                let start = Instant::now();
                let image = link(&p, options).unwrap();
                fastest_link = fastest_link.min(start.elapsed().as_secs_f64());
                let start = Instant::now();
                write_executable(path.as_ref(), &image).unwrap();
                fastest_write = fastest_write.min(start.elapsed().as_secs_f64());
                len = image.len();
            }
            println!("{functions:>6} functions, debug info {:<5} {:>9} bytes: link {:>7.3} ms, write {:>7.3} ms", options.debug_info, len, fastest_link * 1e3, fastest_write * 1e3);
        }
    }
}
