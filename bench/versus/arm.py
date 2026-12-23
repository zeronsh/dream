import concurrent.futures, os, pathlib, shutil, subprocess, sys

import programs
from build import DREAM, ENDINGS, ENV, HERE, LLVM, RUST, blood
from kits import KITS
from measure import Row
from setup import PLACE, TOOLS, tools

FOLDER = PLACE / "arm"
KINDS = ["loads", "stores", "branches", "vector", "floats", "rest"]
CPU = "cortex-a76"
FILES = "/usr/aarch64-linux-gnu"
CROSS = "aarch64-linux-gnu-gcc"
QEMU = [TOOLS / "qemu/qemu-aarch64", "-L", FILES, "-cpu", CPU]
LEAST = 1.1
MOVED = 0xAAAAAAAA0000


def commands(who, source, out):
    if who == "dream":
        return [[DREAM, "build", "--no-cache", "--release", "--target=aarch64-linux", f"--cpu={CPU}", source, "-o", out]]
    if who == "clang":
        return [[LLVM / "clang", "-w", "--target=aarch64-linux-gnu", f"-mcpu={CPU}", "-O3", "-static", source, "-o", out, "-lm"]]
    if who == "rust" and "crates" in source.parts:
        folder = PLACE / "cargo-built/arm"
        cargo = ["cargo", "build", "--quiet", "--release", "--target", "aarch64-unknown-linux-gnu", "--manifest-path", HERE / "crates/Cargo.toml", "--target-dir", folder, "--locked", "--bin", source.stem]
        return [cargo, ["cp", folder / "aarch64-unknown-linux-gnu/release" / source.stem, out]]
    if who == "rust":
        how = ["-Copt-level=3", "-Ccodegen-units=1", "-Clto=fat", f"-Ctarget-cpu={CPU}", "-Ctarget-feature=+crt-static", f"-Clinker={CROSS}"]
        return [[RUST / "rustc", "--edition=2024", "-Awarnings", "--target=aarch64-unknown-linux-gnu", *how, source, "-o", out]]
    if who == "zig":
        return [[TOOLS / "zig/zig", "build-exe", "-OReleaseFast", "-target", "aarch64-linux", f"-mcpu={CPU.replace('-', '_')}", source, f"-femit-bin={out}"]]
    if who == "odin":
        how = ["-o:speed", "-target:linux_arm64", f"-microarch:{CPU}", "-build-mode:obj"]
        return [[TOOLS / "odin/odin", "build", source, "-file", *how, f"-out:{out}.o"], [CROSS, "-static", f"{out}.o", "-o", out, "-lm"]]
    return [[*blood(source, out, "release", {})[0], "--target", "aarch64-linux-gnu"]]


def linker():
    link = FOLDER / "bin/aarch64-unknown-linux-gnu-ld"
    link.parent.mkdir(parents=True, exist_ok=True)
    link.unlink(missing_ok=True)
    link.symlink_to(shutil.which("aarch64-linux-gnu-ld"))


def make(job):
    who, source, out = job
    out.parent.mkdir(parents=True, exist_ok=True)
    out.unlink(missing_ok=True)
    env = {**ENV, "PATH": f"{FOLDER}/bin:{ENV['PATH']}"}
    env["CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER"] = CROSS
    env["RUSTFLAGS"] = f"-Ctarget-cpu={CPU} -Ctarget-feature=+crt-static"
    if who == "blood":
        env["HOME"] = str(PLACE / "home")
    for one in commands(who, source, out):
        done = subprocess.run([str(x) for x in one], capture_output=True, text=True, env=env, cwd=f"{out}.package" if who == "blood" else out.parent)
        if done.returncode:
            return f"{who}: {source.name} is not built for ARM\n{(done.stdout + done.stderr)[:600]}"
    return None


def counter():
    out = FOLDER / "count.so"
    source = HERE / "arm/count.c"
    flags = subprocess.run(["pkg-config", "--cflags", "glib-2.0"], capture_output=True, text=True).stdout.split()
    subprocess.run(["cc", "-O2", "-shared", "-fPIC", f"-I{TOOLS}/qemu", *flags, source, "-o", out], check=True)
    return out


def count(path, args=(), hot=None):
    kept = pathlib.Path(".".join([str(path), *map(str, args), "count"]))
    kept.unlink(missing_ok=True)
    plugin = f"{FOLDER}/count.so,out={kept}" + (f",hot={hot}" if hot else "")
    done = subprocess.run([str(x) for x in [*QEMU, "-plugin", plugin, path, *args]], capture_output=True, text=True, timeout=600)
    if done.returncode:
        raise RuntimeError(f"{path} {args}: ended with {done.returncode}: {done.stderr[-300:]}")
    found = dict(line.split() for line in kept.read_text().splitlines())
    return [int(found[k]) for k in KINDS], done.stdout, done.stderr


def check():
    out = FOLDER / "loop"
    subprocess.run([CROSS, "-O2", "-static", HERE / "arm/loop.c", "-o", out], check=True)
    few, many = (count(out, [n])[0] for n in (1_000, 1_001_000))
    grown = [round((b - a) / 1e6, 3) for a, b in zip(few, many)]
    if grown != [2, 1, 1, 1, 1, 2]:
        sys.exit(f"the counter is wrong: {dict(zip(KINDS, grown))} for a loop of 2 loads, 1 store, 1 branch, 1 vector, 1 float, 2 others")


def hottest(path, args, most=3):
    kept = pathlib.Path(f"{path}.hot")
    count(path, args, kept)
    blocks = [(int(a, 16), int(n), int(r)) for a, n, r in (line.split() for line in kept.read_text().splitlines())]
    whole = sum(n * r for _, n, r in blocks)
    said = []
    for at, n, runs in sorted(blocks, key=lambda b: -b[1] * b[2])[:most]:
        at -= MOVED if at >= MOVED else 0
        job = [LLVM / "llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={at}", f"--stop-address={at + 4 * n}", path]
        text = subprocess.run([str(x) for x in job], capture_output=True, text=True).stdout
        code = [line.split(":", 1)[1].strip().expandtabs(1) for line in text.splitlines() if line.startswith((" ", "\t")) and ":" in line]
        said.append(f"  {100 * n * runs / whole:.0f}% {n} instructions, {runs} times\n" + "\n".join(f"    {c}" for c in code))
    return "\n".join(said)


def run(o):
    if not shutil.which(CROSS):
        print("arm: skipped, the package gcc-aarch64-linux-gnu is missing")
        return []
    tools(["qemu", "rust-arm"])
    linker()
    counter()
    check()
    who = [w for w in o.who if w != "gcc"]
    work = {("start", "start"): []}
    work |= {("programs", n): [programs.SMALL[n]] if programs.SMALL[n] else [] for n in programs.names(o.row)}
    work |= {("patterns", p): [p] for p in KITS["patterns"][1] if programs.re.search(o.row, p)}
    files = {}
    for (kind, name), args in work.items():
        for w in who:
            if kind == "programs":
                files[kind, name, w] = programs.source(w, name)
            else:
                source = HERE / f"{kind}/{kind}{ENDINGS[w]}"
                files[kind, name, w] = source if source.exists() else HERE / f"crates/src/bin/{kind}.rs"
    outs = {key: FOLDER / (f"programs-{key[1]}" if key[0] == "programs" else key[0]) / key[2] for key in files}
    jobs = {outs[key]: (key[2], source, outs[key]) for key, source in files.items()}
    bad = set()
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for out, wrong in zip(jobs, pool.map(make, jobs.values())):
            if wrong:
                print(wrong, file=sys.stderr, flush=True)
                bad.add(out)
        tasks = {key: pool.submit(count, outs[key], work[key[:2]]) for key in files if outs[key] not in bad}
        found = {}
        for key, task in tasks.items():
            try:
                found[key] = task.result()
            except (RuntimeError, subprocess.TimeoutExpired) as e:
                print(e, file=sys.stderr, flush=True)
    starts = {w: found["start", "start", w][0] for w in who if ("start", "start", w) in found}
    print("instructions executed on ARM, " + CPU + ": work, not time; the start of each language is subtracted")
    print("  start: " + ", ".join(f"{w} {sum(c):,}" for w, c in starts.items()))
    print(f"  {'':<26}{'millions':>10}" + "".join(f"{k:>10}" for k in KINDS))
    rows, more = [], []
    for kind, name in list(work)[1:]:
        row = Row("arm", name, "Minsn", 1, 3)
        said = {}
        for w in starts:
            if (kind, name, w) not in found:
                continue
            counts, out, err = found[kind, name, w]
            said[w] = out if kind == "programs" else err
            net = [max(0, a - b) for a, b in zip(counts, starts[w])]
            row.add(w, sum(net) / 1e6)
            print(f"  {name:<18}{w:<8}{sum(net) / 1e6:>10.2f}" + "".join(f"{n / 1e6:>10.2f}" for n in net))
        if "dream" in said:
            for w, text in said.items():
                if text != said["dream"] and not programs.near(text, said["dream"]):
                    print(f"  {name}: {w} says {text.strip()[:60]!r}, dream {said['dream'].strip()[:60]!r}")
        if row.verdict() == "lost" and row.ratio(row.best()) >= LEAST:
            more.append((row.ratio(row.best()), kind, name, row.best()))
        rows.append(row)
    if o.hot:
        for ratio, kind, name, best in sorted(more, reverse=True):
            print(f"\n{name}: {ratio:.2f} times the instructions of {best}")
            for w in ("dream", best):
                print(f" {w}\n{hottest(outs[kind, name, w], work[kind, name])}")
    return rows
