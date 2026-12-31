import concurrent.futures as cf
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-registers-of-callers-"))
SEARCHED = os.environ.get("SEARCHED") or "registers"
HEAD = """@trusted

use std.intrinsics.{PRESERVED, addr_of, addr_of_mut, black_box, int_to_ptr, preserved_registers}
use std.time.millis

const BOTTOM: usize = 0
const MASK: usize = 1
const COUNT: usize = 2
const ASLEEP: usize = 3
const MISSING: usize = 4
const ROUNDS: usize = 5
const OPEN: usize = 680
const FROM: usize = 8
const TO: usize = 32
const WANTED: usize = 64

struct Two { first: u64, second: f64 }

fn value(seed: u64, k: u64) -> u64 { black_box((seed *% 0x9e37_79b9_7f4a_7c15 +% k *% 0xbf58_476d_1ce4_e5b9) >> 2 | 1) }

fn real(seed: u64, k: u64) -> f64 { black_box(f64.from_bits(value(seed, k))) }

@noinline
fn want(h: ptr<u64>, v: u64) {
    let n = h.add(COUNT).load() as usize
    h.add(WANTED + n).store(v ^ h.add(MASK).load())
    h.add(COUNT).store(n as u64 + 1)
}

fn lies_in(from: usize, to: usize, hidden: u64, mask: u64) -> bool {
    var at = from & ~7usize
    while at < to {
        if int_to_ptr<u64>(at).load() ^ mask == hidden { return true }
        at += 8
    }
    false
}

@noinline
fn search(h: ptr<u64>, registers: view [usize; PRESERVED], from: usize) {
    let mask = h.add(MASK).load()
    h.add(ROUNDS).store(h.add(ROUNDS).load() + 1)
    for i in 0..h.add(COUNT).load() as usize {
        let hidden = h.add(WANTED + i).load()
        var found = lies_in(from, h.add(BOTTOM).load() as usize, hidden, mask)
        for r in SEARCHED { if r as u64 ^ mask == hidden { found = true } }
        for k in 0..h.add(ASLEEP).load() as usize {
            if !found { found = lies_in(h.add(FROM + k).load() as usize, h.add(TO + k).load() as usize, hidden, mask) }
        }
        if !found { h.add(MISSING).store(h.add(MISSING).load() + 1) }
    }
}

@noinline
fn look(h: ptr<u64>) -> u64 {
    let registers = preserved_registers()
    let above = addr_of(registers).address() + 8 * PRESERVED
    search(h, registers, above)
    black_box(h.add(ROUNDS).load())
}

INLINE
fn sleeps_from(h: ptr<u64>, to: u64) -> u64 {
    let here = 0usize
    let k = h.add(ASLEEP).load() as usize
    h.add(FROM + k).store((addr_of(here).address() -% 6000) as u64)
    h.add(TO + k).store(to)
    h.add(ASLEEP).store(k as u64 + 1)
    k as u64
}

@noinline
fn through(g: fn() -> u64) -> u64 { g() +% 1 }

@noinline
fn apart(g: fn() -> u64) -> u64 { g() }

@noinline
fn on_a_new_stack(h: ptr<u64>, g: fn() -> u64) -> u64 {
    let bottom = 0usize
    let before = h.add(BOTTOM).load()
    h.add(BOTTOM).store(addr_of(bottom).address() as u64)
    let n = apart(g)
    h.add(BOTTOM).store(before)
    n
}
"""
RUN_BY = {"": [], "aarch64-linux": ["qemu-aarch64"], "riscv64-linux": ["qemu-riscv64"]}
TARGETS = [t for t, by in RUN_BY.items() if not by or shutil.which(by[0])]
MODES = [("--debug",), ("-O",), ("--small",), ("-O", "--fast")]
KINDS = {
    "u64": ("let {n} = value(seed, {k})", ["{n}"], "{n}"),
    "f64": ("let {n} = real(seed, {k})", ["{n}.to_bits()"], "{n}.to_bits()"),
    "ptr": ("let {n}: ptr<u8> = int_to_ptr(value(seed, {k}) as usize)", ["{n}.address() as u64"], "{n}.address() as u64"),
    "i64": ("let {n} = value(seed, {k}) as i64", ["{n} as u64"], "{n} as u64"),
    "Two": ("let {n} = Two {{ first: value(seed, {k}), second: real(seed, {k} + 100) }}", ["{n}.first", "{n}.second.to_bits()"], "{n}.first +% {n}.second.to_bits()"),
}


def level(r, i, last):
    kinds = [r.choice(["u64", "u64", "f64", "ptr", "i64", "Two"]) for _ in range(r.randint(1, 14))]
    if r.random() < 0.3:
        kinds = [r.choice(["f64", kinds[0]]) for _ in kinds]
    lines = ["let had = h.add(COUNT).load()"]
    for k, kind in enumerate(kinds):
        lines.append(KINDS[kind][0].format(n=f"x{k}", k=k))
    for k in r.sample(range(len(kinds)), len(kinds)):
        lines += [f"want(h, {w.format(n=f'x{k}')})" for w in KINDS[kinds[k]][1]]
    lines.append("var sum = seed")
    call = "sum +%= look(h)" if i == last else f"sum +%= level{i + 1}(h, seed +% {r.randint(1, 1 << 40)})"
    value = "look(h)" if i == last else f"level{i + 1}(h, seed +% {r.randint(1, 1 << 40)})"
    way = r.choice(["call", "call", "call", "loop", "branch", "closure", "closure that holds", "task", "beside"])
    if way == "call":
        lines.append(call)
    elif way == "loop":
        lines.append(f"for i in 0..2 {{ sum +%= i as u64; {call} }}".replace("; ", "\n"))
    elif way == "branch":
        lines.append(f"if seed != 5 {{ {call} }} else {{ sum *%= 3 }}")
    elif way == "closure":
        lines.append(f"sum +%= through(|| {value})")
    elif way == "closure that holds":
        lines.append(f"sum +%= through(|| ({KINDS[kinds[0]][2].format(n='x0')}) ^ {value})")
    elif way == "task":
        lines += ["let k = sleeps_from(h, h.add(BOTTOM).load())", f"let t = Io.spawn(move || on_a_new_stack(h, || {value}))", "sum +%= Io.wait(move t)", "h.add(ASLEEP).store(k)"]
    else:
        lines += [f"let own = seed ^ {r.randint(1, 1 << 40)}", "let slept = h.add(ASLEEP).load()", f"h.add(OPEN + {i}).store(0)", f"let t = Io.spawn(move || resting{i}(h, own))", "Io.sleep(millis(1)) else {}", call, f"h.add(OPEN + {i}).store(1)", "sum +%= Io.wait(move t)"]
    order = r.sample(range(len(kinds)), len(kinds))
    lines += [f"sum = sum *% 31 ^ {'(' + KINDS[kinds[k]][2].format(n=f'x{k}') + ')'}" for k in order]
    lines += ["h.add(COUNT).store(had)", "sum"] if way != "beside" else ["h.add(COUNT).store(had)", "h.add(ASLEEP).store(slept)", "sum"]
    made = f"@noinline\nfn level{i}(h: ptr<u64>, seed: u64) -> u64\n    needs Alloc, Io\n{{\n" + "\n".join(lines) + "\n}\n"
    if i > 0 and r.random() < 0.3:
        made = made.replace("@noinline\n", "")
    if way == "beside":
        made = resting(r, i) + made
    return made, way


def resting(r, i):
    kinds = [r.choice(["u64", "f64", "ptr"]) for _ in range(r.randint(1, 12))]
    lines = [KINDS[kind][0].format(n=f"x{k}", k=k) for k, kind in enumerate(kinds)]
    lines += [f"want(h, {w.format(n=f'x{k}')})" for k, kind in enumerate(kinds) for w in KINDS[kind][1]]
    lines += ["sleeps_from(h, bottom as u64)", f"while black_box(h.add(OPEN + {i}).load()) == 0 {{ Io.sleep(millis(1)) else {{}} }}", "var sum = seed"]
    lines += [f"sum = sum *% 31 ^ ({KINDS[kind][2].format(n=f'x{k}')})" for k, kind in enumerate(kinds)]
    return f"@noinline\nfn rests{i}(h: ptr<u64>, seed: u64, bottom: usize) -> u64\n    needs Io\n{{\n" + "\n".join(lines) + "\nsum\n}\n" + f"@noinline\nfn resting{i}(h: ptr<u64>, seed: u64) -> u64\n    needs Io\n{{\nlet bottom = 0usize\nrests{i}(h, seed, addr_of(bottom).address())\n}}\n"


def program(seed):
    r = random.Random(seed)
    count = r.randint(1, 7)
    levels = [level(r, i, count - 1) for i in range(count)]
    main = """
fn main(args: [str])
    needs Out, Alloc, Io
{
    let bottom = 0usize
    var hunt = [0u64; 700]
    hunt[BOTTOM] = addr_of(bottom).address() as u64 + 8
    hunt[MASK] = black_box(0xffff_ffff_ffff_ffff)
    let h = addr_of_mut(mut hunt).cast<u64>()
    var sum = 0u64
    for i in 0..3 { sum +%= level0(h, black_box(args.len + i) as u64) }
    if h.add(MISSING).load() == 0 && h.add(ROUNDS).load() > 0 { Out.println("done") } else { Out.println("{h.add(MISSING).load()} missing in {h.add(ROUNDS).load()} rounds") }
    if sum == 1 { Out.println("sum") }
}
"""
    head = HEAD.replace("SEARCHED", SEARCHED).replace("INLINE", r.choice(["@noinline", "@inline"]))
    return head + "\n" + "\n".join(made for made, _ in reversed(levels)) + main


def one(seed):
    folder = KEEP / f"{seed}"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "main.dream").write_text(program(seed))
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    wrong, target = [], TARGETS[seed % len(TARGETS)]
    for mode in MODES:
        made = subprocess.run([DREAM, "build", "--accept-assume", *mode, *([f"--target={target}"] if target else []), "--no-cache", "main.dream", "-o", "made"], cwd=folder, capture_output=True, env=env)
        said = (made.stdout + made.stderr).decode(errors="replace")
        if made.returncode or "mistake" in said:
            wrong.append(f"{' '.join(mode)}: {' '.join(said.split())[:300]}")
            continue
        ran = subprocess.run([*RUN_BY[target], folder / "made"], capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
        if ran.stdout != b"done\n" or ran.returncode:
            wrong.append(f"{target} {' '.join(mode)}: {ran.returncode} {' '.join((ran.stdout + ran.stderr).decode(errors='replace').split(chr(10)))[:300]}")
    return seed, wrong


def main():
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(int(sys.argv[2])))
        return
    first, count = int(os.environ.get("SEED") or 0), int(os.environ.get("COUNT") or 600)
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    seeds = range(first, first + count)[part::of]
    KEEP.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 4)) as pool:
        found = [x for x in pool.map(one, seeds) if x[1]]
    print(f"{len(seeds) - len(found)} of {len(seeds)} programs are right")
    for seed, wrong in found[: int(os.environ.get("SHOW") or 10)]:
        print("WRONG", seed, "; ".join(wrong))
    sys.exit(bool(found) or not seeds)


if __name__ == "__main__":
    main()
