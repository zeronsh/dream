import argparse, concurrent.futures, glob, math, os, pathlib, re, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LANGUAGES = ["dream", "clang", "avx2", "rustc"]


def find_perf():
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
        jobs += [
            [dream, "build", "--release", "--no-cache", f"{g}.dream", "-o", f"{out}/{g}.dream"],
            ["clang", "-O3", "-march=native", "-ffp-contract=off", f"{g}.c", "-o", f"{out}/{g}.clang"],
            ["clang", "-O3", "-march=x86-64-v3", "-ffp-contract=off", f"{g}.c", "-o", f"{out}/{g}.avx2"],
            ["rustc", "--edition", "2024", "-O", f"{g}.rs", "-o", f"{out}/{g}.rustc"],
        ]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for job, done in zip(jobs, pool.map(lambda j: subprocess.run(j, cwd=HERE, capture_output=True, text=True), jobs)):
            if done.returncode:
                sys.exit(f"{' '.join(job)}\n{done.stdout}{done.stderr}")


def run(program, name, reps, size):
    done = subprocess.run([program, name, str(reps), str(size)], capture_output=True, text=True)
    return done.stdout.strip() if done.returncode == 0 else f"exit {done.returncode}: {done.stderr.strip()}"


def cycles(perf, program, name, reps, size, core):
    command = ["taskset", "-c", str(core), perf, "stat", "-x,", "-e", "cycles:u", program, name, str(reps), str(size)]
    line = next(x for x in subprocess.run(command, capture_output=True, text=True).stderr.splitlines() if "cycles" in x)
    return int(line.split(",")[0])


def measure(perf, program, name, options, core):
    probe = max(1, (cycles(perf, program, name, 200, options.size, core) - cycles(perf, program, name, 0, options.size, core)) / 200)
    reps = max(20, int(options.budget / probe))
    whole, empty = [], []
    for _ in range(options.rounds):
        whole.append(cycles(perf, program, name, reps, options.size, core))
        empty.append(cycles(perf, program, "none", reps, options.size, core))
    return max(1.0, (min(whole) - min(empty)) / reps)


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
        cores = list(range(options.jobs))

        def row(job):
            core = cores.pop()
            try:
                g, k = job
                return [measure(perf, f"{out}/{g}.{x}", k, options, core) for x in LANGUAGES]
            finally:
                cores.append(core)

        print(f"{'kernel':<28}" + "".join(f"{x:>10}" for x in LANGUAGES) + "".join(f"{'/' + x:>8}" for x in LANGUAGES[1:]))
        ratios = []
        with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
            for (g, k), found in zip(wanted, pool.map(row, wanted)):
                ratios.append([found[0] / x for x in found[1:]])
                marks = "".join(f" >{x}" for x, r in zip(LANGUAGES[1:], ratios[-1]) if r > 1.05)
                print(f"{g + '/' + k:<28}" + "".join(f"{x:>10.0f}" for x in found) + "".join(f"{x:>8.2f}" for x in ratios[-1]) + marks, flush=True)
        for i, name in enumerate(["clang -O3 -march=native", "clang -O3 -march=x86-64-v3", "rustc -O"]):
            xs = [r[i] for r in ratios]
            mean = math.exp(sum(map(math.log, xs)) / len(xs))
            print(f"against {name}: geometric mean {mean:.3f}, {sum(x > 1.05 for x in xs)} of {len(xs)} slower by over 5%")


main()
