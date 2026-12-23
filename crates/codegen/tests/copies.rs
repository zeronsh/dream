mod common;

use common::*;
use dream_fast::jit::Edge;
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;

const ROOM: usize = 3200;

#[test]
fn copies_and_fills_touch_what_they_should_wherever_they_begin() {
    let edges = [0, 1, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 159, 160, 191, 192, 193, 223, 224, 319, 320, 351, 352, 353, 383, 384, 511, 512];
    for cpu in runnable() {
        for (which, op) in ["memcopy v5, v6, v4 align 1", "memmove v5, v6, v4 align 1", "memset v5, v7, v4 align 1"].iter().enumerate() {
            let text = format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = load.i64 v0 + 8 align 8\n  v4 = load.i64 v0 + 16 align 8\n  v5 = addr v0 + v1 * 1\n  v6 = addr v0 + v2 * 1\n  v7 = trunc.i8 v2\n  {op}\n  ret v4\n}}\n");
            let m = parse_module(&text).unwrap();
            valid(&m);
            let main = m.find("main").unwrap();
            let code = compile_all(&m, cpu, 0);
            let mut r = Rng::new(which as u64 + 1);
            for turn in 0..600 {
                let n = if turn < 2 * edges.len() { edges[turn / 2] + turn % 2 * r.below(3) } else { r.below([80, 400, 1400][turn % 3]) };
                let near = 24 + r.below(200);
                let d = match (which, r.below(3)) {
                    (0, _) => near + n + r.below(100),
                    (_, 0) => near + r.below(n + 100),
                    (_, 1) => near + r.below(70),
                    _ => (near.saturating_sub(r.below(100))).max(24),
                };
                let (d, s) = if which == 0 && r.below(2) == 0 { (near, d) } else { (d, near) };
                let mut mem: Vec<u8> = (0..ROOM).map(|k| (k * 7 + k / 251 + turn) as u8).collect();
                for (k, v) in [d, s, n].iter().enumerate() {
                    mem[8 * k..8 * k + 8].copy_from_slice(&(*v as u64).to_le_bytes());
                }
                let mut wanted = mem.clone();
                if which < 2 { wanted.copy_within(s..s + n, d) } else { wanted[d..d + n].fill(s as u8) }
                let edge = if turn % 2 == 0 { Edge::Start } else { Edge::End };
                run_code(&m, &code, main, &mut mem, edge);
                assert!(mem == wanted, "{op} on {}: {n} bytes from {s} to {d}", cpu.name);
            }
        }
    }
}
