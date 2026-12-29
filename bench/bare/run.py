import os, pathlib, re, subprocess, sys, tempfile, time
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
RUNS = int(sys.argv[2]) if len(sys.argv) > 2 else 20
DREAM = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[1] / "target/release/dream"
C = ["-ffreestanding", "-fno-pic", "-static", "-nostdlib", "-mno-red-zone", "-mgeneral-regs-only", "-fno-stack-protector", "-fno-asynchronous-unwind-tables"]


def run(*command):
    subprocess.run([str(c) for c in command], check=True, cwd=HERE, stdout=subprocess.DEVNULL)


def link(start, code, out):
    run("ld", "-nostdlib", "-static", "--gc-sections", "-T", HERE / "kernel.ld", start, code, "-o", out)
    run("strip", out)


def build(folder):
    start = folder / "start.o"
    run("gcc", "-c", HERE / "start.s", "-o", start)
    images = {}
    for name, level in [("C -O2", "-O2"), ("C -Os", "-Os")]:
        code, out = folder / f"c{level}.o", folder / f"c{level}"
        run("gcc", level, *C, "-c", HERE / "ticks.c", "-o", code)
        link(start, code, out)
        images[name] = out
    for name, level in [("Rust -O3", "3"), ("Rust -Os", "s")]:
        code, out = folder / f"rust{level}.o", folder / f"rust{level}"
        run("rustc", "--edition=2021", "--target=x86_64-unknown-none", f"-Copt-level={level}", "-Cpanic=abort", "-Crelocation-model=static", "--crate-type=staticlib", "-Clto=fat", HERE / "ticks.rs", "-o", code)
        link(start, code, out)
        images[name] = out
    for name, level in [("Dream --release", "--release"), ("Dream --small", "--small")]:
        out = folder / f"dream{level}"
        run(DREAM, "build", HERE / "ticks.dream", "--target=x86_64-none", level, "--no-cache", "-o", out)
        images[name] = out
    return images


def boot(image):
    command = ["qemu-system-x86_64", "-enable-kvm", "-cpu", "host", "-m", "128", "-display", "none", "-no-reboot", "-serial", "stdio", "-monitor", "none", "-kernel", str(image)]
    start = time.perf_counter()
    ran = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=20)
    wall = time.perf_counter() - start
    said = re.search(r"\d+ ticks, begun at (\d+)", ran.stdout)
    assert said, f"{image}: {ran.stdout}{ran.stderr}"
    return wall, int(said.group(1))


with tempfile.TemporaryDirectory() as folder:
    images = build(pathlib.Path(folder))
    seen = {name: [] for name in images}
    for _ in range(RUNS):
        for name, image in images.items():
            seen[name].append(boot(image))
    print(f"{'':16}{'bytes':>8}{'cycles to main':>18}{'ms in qemu':>12}")
    for name, image in images.items():
        print(f"{name:16}{image.stat().st_size:8}{min(s[1] for s in seen[name]):18}{1000 * min(s[0] for s in seen[name]):12.1f}")
