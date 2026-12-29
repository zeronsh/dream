import argparse, concurrent.futures, glob, math, os, pathlib, platform, re, shutil, subprocess, sys, tempfile
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MACOS = sys.platform == "darwin"
EVENTS = ["instructions:u", "cycles:u", "branch-misses:u"]


def find_perf():
    if MACOS:
        return None
    found = [os.environ.get("PERF"), *sorted(glob.glob("/usr/lib/linux-tools*/*/perf")), *sorted(glob.glob("/usr/lib/linux-tools*/perf")), shutil.which("perf")]
    for perf in found:
        if perf and "cycles" in subprocess.run([perf, "stat", "-x,", "-e", "cycles:u", "true"], capture_output=True, text=True).stderr:
            return perf
    sys.exit("no working perf: set PERF, and sysctl kernel.perf_event_paranoid=1")


def build(name, out, dream):
    main = f"{name}/main.dream" if name.endswith("_raw") else f"{name}.dream"
    c = name.removesuffix("_raw")
    jobs = [
        ["clang", "-O3", "-mcpu=native" if MACOS else "-march=native", "-ffp-contract=off", "-pthread", f"{c}.c", "-o", f"{out}/{name}.c"],
        [dream, "build", "--release", "--no-cache", "--cpu=native", main, "-o", f"{out}/{name}.dream"],
    ]
    for job in jobs:
        done = subprocess.run(job, cwd=HERE, capture_output=True, text=True)
        if done.returncode:
            sys.exit(f"{' '.join(job)}\n{done.stdout}{done.stderr}")


def measure_on_macos(program, args):
    with open(program + ".out", "wb") as out:
        done = subprocess.run(["/usr/bin/time", "-l", program, *args], stdout=out, stderr=subprocess.PIPE, text=True)
    if done.returncode:
        sys.exit(f"{program} ended with {done.returncode}")
    count = lambda what: int(re.search(rf"(\d+)\s+{what}", done.stderr)[1])
    return [count("instructions retired"), count("cycles elapsed"), 0, count("maximum resident set size") / (1 << 20)]


def measure(perf, program, args=()):
    if MACOS:
        return measure_on_macos(program, args)
    pid = os.posix_spawn(perf, [perf, "stat", "-x,", "-o", program + ".stat", "-e", ",".join(EVENTS), program, *args], os.environ,
                         file_actions=[(os.POSIX_SPAWN_OPEN, 1, program + ".out", os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)])
    _, status, usage = os.wait4(pid, 0)
    if status:
        sys.exit(f"{program} ended with {status}")
    text = pathlib.Path(program + ".stat").read_text()
    counts = [int(re.search(rf"^(\d+),[^\n]*{event}", text, re.M).group(1)) for event in EVENTS]
    return counts + [usage.ru_maxrss / 1024]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("pattern", nargs="?", default="")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--dream", default=str(ROOT / "target/fastrel/dream"))
    options = p.parse_args()
    names = [n for n in sorted([f.stem for f in HERE.glob("*.c") if f.with_suffix(".dream").exists()] + [f.name for f in HERE.glob("*_raw")]) if re.search(options.pattern, n)]
    if platform.machine() == "arm64":
        names = [n for n in names if not re.search(r"immintrin\.h|__builtin_ia32", (HERE / f"{n.removesuffix('_raw')}.c").read_text())]
    perf = find_perf()
    with tempfile.TemporaryDirectory() as out:
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(lambda n: build(n, out, options.dream), names))
        print(f"{'program':<16}{'M instr':>9}{'C':>9}{'':>7}{'M cycles':>10}{'C':>9}{'':>7}{'misses':>9}{'C':>8}{'MB':>9}{'C':>8}")
        ratios = []
        for n in names:
            best = {}
            for _ in range(options.rounds):
                for kind in ["dream", "c"]:
                    found = measure(perf, f"{out}/{n}.{kind}")
                    best[kind] = [min(a, b) for a, b in zip(best.get(kind, found), found)]
            if pathlib.Path(f"{out}/{n}.dream.out").read_bytes() != pathlib.Path(f"{out}/{n}.c.out").read_bytes():
                sys.exit(f"{n}: the results differ")
            d, c = best["dream"], best["c"]
            ratios.append((d[0] / c[0], d[1] / c[1]))
            print(f"{n:<16}{d[0] / 1e6:>9.0f}{c[0] / 1e6:>9.0f}{ratios[-1][0]:>7.2f}{d[1] / 1e6:>10.0f}{c[1] / 1e6:>9.0f}{ratios[-1][1]:>7.2f}"
                  f"{d[2] / 1e6:>9.2f}{c[2] / 1e6:>8.2f}{d[3]:>9.1f}{c[3]:>8.1f}", flush=True)
        means = [math.exp(sum(math.log(r[i]) for r in ratios) / len(ratios)) for i in (0, 1)]
        print(f"geometric mean: instructions {means[0]:.2f}, cycles {means[1]:.2f}")


if __name__ == "__main__":
    main()
