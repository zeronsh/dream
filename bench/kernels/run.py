import argparse, concurrent.futures, glob, math, os, pathlib, platform, re, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
MACOS = sys.platform == "darwin"
LANGUAGES = ["dream", "clang", "rustc"] if MACOS else ["dream", "native", "clang", "avx2", "rustc"]
PAIRS = [("dream", "clang"), ("dream", "rustc")] if MACOS else [("native", "clang"), ("dream", "avx2"), ("dream", "rustc")]
CPU = "-mcpu=native" if platform.machine() == "arm64" else "-march=native"


def find_perf():
    if MACOS:
        return None
    found = [os.environ.get("PERF"), *sorted(glob.glob("/usr/lib/linux-tools*/*/perf")), *sorted(glob.glob("/usr/lib/linux-tools*/perf")), shutil.which("perf")]
    for perf in found:
        if perf and "cycles" in subprocess.run([perf, "stat", "-x,", "-e", "cycles:u", "true"], capture_output=True, text=True).stderr:
            return perf
    sys.exit("no working perf: set PERF, and sysctl kernel.perf_event_paranoid=1")


def kernels(group):
    return re.findall(r'(?:VALUE|EFFECT)\("(\w+)"', (HERE / f"{group}.c").read_text().replace('"none"', ""))


def compile_all(groups, out, dream):
    jobs = []
    for g in groups:
        made = [
            [dream, "build", "--release", "--no-cache", f"{g}.dream", "-o", f"{out}/{g}.dream"],
            [dream, "build", "--release", "--no-cache", "--cpu=native", f"{g}.dream", "-o", f"{out}/{g}.native"],
            ["clang", "-O3", CPU, "-ffp-contract=off", f"{g}.c", "-o", f"{out}/{g}.clang"],
            ["clang", "-O3", "-march=x86-64-v3", "-ffp-contract=off", f"{g}.c", "-o", f"{out}/{g}.avx2"],
            ["rustc", "--edition", "2024", "-O", f"{g}.rs", "-o", f"{out}/{g}.rustc"],
        ]
        jobs += [j for j in made if j[-1].rpartition(".")[2] in LANGUAGES]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for job, done in zip(jobs, pool.map(lambda j: subprocess.run(j, cwd=HERE, capture_output=True, text=True), jobs)):
            if done.returncode:
                sys.exit(f"{' '.join(job)}\n{done.stdout}{done.stderr}")


def run(program, name, reps, size):
    done = subprocess.run([program, name, str(reps), str(size)], capture_output=True, text=True)
    return done.stdout.strip() if done.returncode == 0 else f"exit {done.returncode}: {done.stderr.strip()}"


def cycles(perf, program, name, reps, size, core):
    if MACOS:
        told = subprocess.run(["/usr/bin/time", "-l", program, name, str(reps), str(size)], capture_output=True, text=True).stderr
        return int(re.search(r"(\d+)\s+cycles elapsed", told)[1])
    command = ["taskset", "-c", str(core), perf, "stat", "-x,", "-e", "cycles:u", program, name, str(reps), str(size)]
    line = next(x for x in subprocess.run(command, capture_output=True, text=True).stderr.splitlines() if "cycles" in x)
    return int(line.split(",")[0])


def measure(perf, programs, name, options, core):
    def cost(program, reps, rounds):
        whole = min(cycles(perf, program, name, reps, options.size, core) for _ in range(rounds))
        empty = min(cycles(perf, program, "none", reps, options.size, core) for _ in range(rounds))
        return max(1.0, (whole - empty) / reps)

    fastest = max(50.0, min(cost(program, 200, 3) for program in programs))
    reps = max(20, int(options.budget / fastest))
    return [cost(program, reps, options.rounds) for program in programs]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("pattern", nargs="?", default="")
    p.add_argument("--size", type=int, default=4096)
    p.add_argument("--rounds", type=int, default=4)
    p.add_argument("--budget", type=float, default=2e7)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--dream", default=str(ROOT / "target/fastrel/dream"))
    p.add_argument("--only-check", action="store_true")
    options = p.parse_args()
    groups = sorted(f.stem for f in HERE.glob("*.c"))
    wanted = [(g, k) for g in groups for k in kernels(g) if re.search(options.pattern, f"{g}/{k}")]
    with tempfile.TemporaryDirectory() as out:
        compile_all(sorted({g for g, _ in wanted}), out, options.dream)
        wrong = 0
        for g, k in wanted:
            results = {x: run(f"{out}/{g}.{x}", k, 5, options.size) for x in LANGUAGES}
            if len(set(results.values())) != 1:
                wrong += 1
                print(f"{g}/{k}: results differ: {results}")
        if wrong or options.only_check:
            print(f"{len(wanted) - wrong} of {len(wanted)} kernels agree")
            sys.exit(wrong != 0)
        perf = find_perf()
        cores = list(range(0, os.cpu_count(), 2))[:options.jobs]

        def row(job):
            core = cores.pop()
            try:
                g, k = job
                return measure(perf, [f"{out}/{g}.{x}" for x in LANGUAGES], k, options, core)
            finally:
                cores.append(core)

        print(f"{'kernel':<28}" + "".join(f"{x:>10}" for x in LANGUAGES) + "".join(f"{a + '/' + b:>14}" for a, b in PAIRS))
        ratios = []
        with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
            for (g, k), found in zip(wanted, pool.map(row, wanted)):
                cycles_of = dict(zip(LANGUAGES, found))
                ratios.append([cycles_of[a] / cycles_of[b] for a, b in PAIRS])
                marks = "".join(f" >{b}" for (_, b), r in zip(PAIRS, ratios[-1]) if r > 1.05)
                print(f"{g + '/' + k:<28}" + "".join(f"{x:>10.0f}" for x in found) + "".join(f"{x:>14.2f}" for x in ratios[-1]) + marks, flush=True)
        for i, (a, b) in enumerate(PAIRS):
            xs = [r[i] for r in ratios]
            mean = math.exp(sum(map(math.log, xs)) / len(xs))
            print(f"{a} against {b}: geometric mean {mean:.3f}, {sum(x > 1.05 for x in xs)} of {len(xs)} slower by over 5%")


main()
