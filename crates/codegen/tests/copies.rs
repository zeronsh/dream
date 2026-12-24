#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;

use common::*;
use dream_fast::jit::Edge;
use dream_interp::diff::Native;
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

#[test]
fn what_is_shorter_than_a_vector_needs_no_code_for_more() {
    for cpu in runnable() {
        for (which, op) in ["memcopy v5, v6, v4 align 1", "memmove v5, v6, v4 align 1", "memset v5, v7, v4 align 1", "v11 = memeq v5, v6, v4"].iter().enumerate() {
            let given = if which == 3 { "  v12 = zext.i64 v11\n  ret v12\n" } else { "  ret v4\n" };
            let sizes = ["32", "33"].map(|most| {
                let text = format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = load.i64 v0 + 8 align 8\n  v4 = load.i64 v0 + 16 align 8\n  v5 = addr v0 + v1 * 1\n  v6 = addr v0 + v2 * 1\n  v7 = trunc.i8 v2\n  v8 = iconst.i64 {most}\n  v9 = cmp.ult v4, v8\n  br v9, b1, b2\nb1:\n  {op}\n{given}b2:\n  v10 = iconst.i64 77\n  ret v10\n}}\n");
                let m = parse_module(&text).unwrap();
                valid(&m);
                let main = m.find("main").unwrap();
                let code = compile_all(&m, cpu, 0);
                for n in 0..34usize {
                    for equal in [false, true] {
                        let (d, s) = (100, 200);
                        let mut mem: Vec<u8> = (0..ROOM).map(|k| (k * 7 + k / 251 + n) as u8).collect();
                        if equal {
                            mem.copy_within(s..s + n, d);
                        }
                        for (k, v) in [d, s, n].iter().enumerate() {
                            mem[8 * k..8 * k + 8].copy_from_slice(&(*v as u64).to_le_bytes());
                        }
                        let mut wanted = mem.clone();
                        let within = n < most.parse().unwrap();
                        match which {
                            0 | 1 if within => wanted.copy_within(s..s + n, d),
                            2 if within => wanted[d..d + n].fill(s as u8),
                            _ => {}
                        }
                        let answer = if !within { 77 } else if which == 3 { (n == 0 || equal) as i64 } else { n as i64 };
                        let given = run_code(&m, &code, main, &mut mem, Edge::End);
                        assert!(mem == wanted && given == Native::Returned(answer), "{op} on {}: {n} bytes, {given:?}", cpu.name);
                    }
                }
                code[main.0 as usize].as_ref().unwrap().bytes.len()
            });
            assert!(sizes[0] + 60 < sizes[1], "{op} on {}: {sizes:?}", cpu.name);
        }
    }
}

#[test]
fn bytes_are_compared_up_to_the_last_one_before_the_end_of_memory() {
    for cpu in runnable() {
        for (which, op) in ["v8 = memeq v5, v6, v4", "v8 = memcmp v5, v6, v4"].iter().enumerate() {
            let given = ["  v9 = zext.i64 v8\n  ret v9\n", "  v9 = iconst.i32 0\n  v10 = cmp.sgt v8, v9\n  v11 = cmp.slt v8, v9\n  v12 = zext.i64 v10\n  v13 = zext.i64 v11\n  v14 = sub v12, v13\n  ret v14\n"][which];
            let text = format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = load.i64 v0 + 8 align 8\n  v4 = load.i64 v0 + 16 align 8\n  v5 = addr v0 + v1 * 1\n  v6 = addr v0 + v2 * 1\n  {op}\n{given}}}\n");
            let m = parse_module(&text).unwrap();
            valid(&m);
            let main = m.find("main").unwrap();
            let code = compile_all(&m, cpu, 0);
            let mut r = Rng::new(which as u64 + 9);
            for turn in 0..3000 {
                let n = if turn < 200 { turn / 2 } else { r.below([34, 70, 300][turn % 3]) };
                let (first, last) = (24 + r.below(70), ROOM - n - if r.below(2) == 0 { 0 } else { r.below(40) });
                let (p, q) = [(first, last), (last, first), (first, first + n + r.below(9))][r.below(3)];
                let mut mem: Vec<u8> = (0..ROOM).map(|_| r.below(256) as u8).collect();
                mem.copy_within(p..p + n, q);
                if n > 0 && r.below(4) > 0 {
                    for _ in 0..1 + r.below(2) {
                        mem[q + r.below(n)] ^= 1 << r.below(8);
                    }
                }
                for (k, v) in [p, q, n].iter().enumerate() {
                    mem[8 * k..8 * k + 8].copy_from_slice(&(*v as u64).to_le_bytes());
                }
                let order = mem[p..p + n].cmp(&mem[q..q + n]) as i64;
                let edge = if turn % 2 == 0 { Edge::Start } else { Edge::End };
                let given = match run_code(&m, &code, main, &mut mem, edge) {
                    Native::Returned(v) => v,
                    other => panic!("{op} on {}: {n} bytes at {p} and {q}: {other:?}", cpu.name),
                };
                let wanted = if which == 1 { order } else { (order == 0) as i64 };
                assert!(given == wanted, "{op} on {}: {n} bytes at {p} and {q}: {given}", cpu.name);
            }
        }
    }
}
