use dream_base::{SourceMap, Span};
use dream_ir::{FuncAttrs, FuncId, Module, Sig, Sym, TrapCode};
use dream_link::{Options, Program, link, write_executable};
use dream_obj::{Arch, Code, Reloc, RelocKind, RelocTarget, Target};
use std::time::Instant;

fn body(size: usize) -> Vec<u8> {
    match Target::host().arch {
        Arch::X64 => vec![0x90; size],
        Arch::A64 => 0xd503_201f_u32.to_le_bytes().repeat(size / 4),
    }
}

fn program(functions: usize, size: usize) -> (Module, Vec<Code>, SourceMap) {
    let mut m = Module::default();
    let mut sources = SourceMap::default();
    sources.add("big.dream", "big", "let x = some + expression\n".repeat(functions * 10));
    let mut code = vec![];
    let (call, addend) = match Target::host().arch {
        Arch::X64 => (RelocKind::Pc32, -4),
        Arch::A64 => (RelocKind::Branch26, 0),
    };
    for i in 0..functions {
        m.declare(format!("module.function_{i}"), Sig::default(), FuncAttrs::default());
        let calls = size / 52;
        let callee = |k: usize| FuncId(((i * 2 + k % 2 + 1).min(functions - 1)) as u32);
        let span = |k: usize| Span::new((i * 260 + k * 20 + 1) as u32, (i * 260 + k * 20 + 4) as u32);
        code.push(Code {
            bytes: body(size),
            relocs: (0..calls).map(|k| Reloc { offset: (k * 52 + 20) as u32, kind: call, target: RelocTarget::Sym(Sym::Func(callee(k))), addend }).collect(),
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
        let refs: Vec<_> = code.iter().map(|c| Some(c.clone())).collect();
        let p = Program { target: Target::host(), module: &module, code: &refs, sources: &sources, needs: Default::default() };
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
