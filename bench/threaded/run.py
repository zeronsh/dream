import concurrent.futures, os, pathlib, platform, re, shutil, subprocess, sys, time
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / "bench/out/threaded"
MACOS = sys.platform == "darwin"
CPU = "-mcpu=native" if platform.machine() == "arm64" else "-march=native"
TURNS = 20_000_000
STEPS = 8
LOOPS = ["raw", "rest", "direct", "chain", "match", "c_direct", "c_tail_none", "c_tail", "c_switch"]
FLOOR = ["nothing_shared", "nothing", "adds_shared", "adds", "ones_shared", "ones", "twos", "threes", "ones_last", "twos_last", "threes_last"]
FLOOR_TURNS = 8_000_000
FLOOR_STEPS = 25
DESIGNS = ["single", "held", "fused", "fused_held", "fused_first"]
DESIGN_STEPS = 12
MACHINES = ["bytecode_vm", "threaded_vm"]
SCRIPTS = [("calls", 32), ("properties", 20_000_000), ("doubles", 20_000_000), ("trees", 300)]


def clang():
    asked = os.environ.get("CLANG")
    found = [asked] if asked else [f"clang-{n}" for n in range(24, 18, -1)] + ["clang"]
    return next((c for c in found if shutil.which(c)), None) or sys.exit("no clang")


def compile_all(dream, cc):
    build = [dream, "build", "--release", "--no-cache", "--cpu=native"]
    c = [cc, "-O3", CPU]
    jobs = [([*build, f"{n}.dream", "-o", OUT / n], HERE) for n in ["rest", "direct", "chain", "match"]]
    jobs += [([*build, "--accept-assume", "raw.dream", "-o", OUT / "raw"], HERE / "raw"), ([*build, "--accept-assume", "main.dream", "-o", OUT / "script"], HERE / "script")]
    jobs += [([*build, "--accept-assume", "main.dream", "-o", OUT / "floor"], HERE / "floor"), ([*c, "floor/floor.c", "-o", OUT / "c_floor"], HERE)]
    jobs += [([*build, "--accept-assume", "main.dream", "-o", OUT / "design"], HERE / "design")]
    jobs += [([*build, "bytecode_vm.dream", "-o", OUT / "bytecode_vm"], ROOT / "examples"), ([*build, "threaded_vm.dream", "-o", OUT / "threaded_vm"], ROOT / "examples")]
    jobs += [([*c, "switch.c", "-o", OUT / "c_switch"], HERE), ([*c, "tail.c", "-o", OUT / "c_tail"], HERE), ([*c, "-DNONE", "-DBRANCH", "tail.c", "-o", OUT / "c_tail_none"], HERE)]
    jobs += [([*c, "direct.c", "-o", OUT / "c_direct"], HERE), ([*c, "script/core.c", "-lm", "-o", OUT / "c_script"], HERE)]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for (job, _), done in zip(jobs, pool.map(lambda j: subprocess.run(j[0], cwd=j[1], capture_output=True, text=True), jobs)):
            if done.returncode:
                sys.exit(f"{' '.join(map(str, job))}\n{done.stdout}{done.stderr}")


def one_run_on_macos(command):
    began = time.perf_counter()
    done = subprocess.run(["/usr/bin/time", "-l", *command], capture_output=True, text=True)
    ns = (time.perf_counter() - began) * 1e9
    counted = [float(re.search(rf"(\d+)\s+{what}", done.stderr)[1]) for what in ("cycles elapsed", "instructions retired")]
    return [*counted, ns], done.stdout.strip()


def measured(program, args, runs):
    if MACOS:
        found = [one_run_on_macos([program, *map(str, args)]) for _ in range(runs)]
        return min(numbers for numbers, _ in found), found[-1][1]
    command = ["taskset", "-c", "3", "perf", "stat", "-x,", "-e", "cycles:u,instructions:u,duration_time", program, *map(str, args)]
    best = None
    for _ in range(runs):
        done = subprocess.run(command, capture_output=True, text=True)
        numbers = [float(line.split(",")[0]) for line in done.stderr.splitlines() if line.count(",") > 3]
        best = min(best or numbers, numbers)
    return best, done.stdout.strip()


def main():
    dream = sys.argv[1] if len(sys.argv) > 1 else ROOT / "target/release/dream"
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    OUT.mkdir(parents=True, exist_ok=True)
    compile_all(pathlib.Path(dream).resolve(), clang())
    answers = set()
    for name in LOOPS:
        (cycles, instructions, ns), told = measured(OUT / name, [TURNS], runs)
        answers.add(told)
        n = TURNS * STEPS
        print(f"{name:<12} {ns / n:6.3f} ns {cycles / n:6.2f} cycles {instructions / n:6.2f} instructions a step", flush=True)
    if len(answers) != 1:
        sys.exit(f"the loops do not agree: {answers}")
    for name in FLOOR:
        (ours, _, ns), a = measured(OUT / "floor", [name, FLOOR_TURNS], runs)
        (theirs, _, c_ns), b = measured(OUT / "c_floor", [name, FLOOR_TURNS], runs)
        if a != b:
            sys.exit(f"{name}: {a} and {b}")
        n = FLOOR_TURNS * FLOOR_STEPS
        print(f"{name:<15} {ns / n:6.3f} ns {ours / n:5.2f} cycles  C {c_ns / n:6.3f} ns {theirs / n:5.2f} cycles a step", flush=True)
    answers = set()
    for name in DESIGNS:
        (cycles, instructions, ns), told = measured(OUT / "design", [name, TURNS], runs)
        answers.add(told)
        n = TURNS * DESIGN_STEPS
        print(f"design {name:<12} {ns / n:6.3f} ns {cycles / n:6.2f} cycles {instructions / n:6.2f} instructions a step", flush=True)
    if len(answers) != 1:
        sys.exit(f"the designs do not agree: {answers}")
    for name in MACHINES:
        (cycles, instructions, ns), _ = measured(OUT / name, ["benchmark"], runs)
        print(f"{name:<15} {ns / 1e6:7.1f} ms {cycles / 1e6:8.1f} M cycles {instructions / 1e6:8.1f} M instructions", flush=True)
    for name, size in SCRIPTS:
        (ours, _, ns), a = measured(OUT / "script", [name, size], runs)
        (theirs, _, c_ns), b = measured(OUT / "c_script", [name, size], runs)
        if a != b:
            sys.exit(f"{name}: {a} and {b}")
        print(f"{name:<12} {ns / 1e6:7.1f} ms  C {c_ns / 1e6:7.1f} ms  {ours / theirs:5.2f} of the cycles", flush=True)


main()
